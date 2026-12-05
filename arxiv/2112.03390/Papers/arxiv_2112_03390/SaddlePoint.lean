module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Seshadri, Stephen Becker, "On the
   computation of a non-parametric estimator by convex optimization", arXiv:2112.03390,
   https://arxiv.org/abs/2112.03390v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted from Akshay Seshadri and Stephen Becker, "On the computation of a non-parametric estimator
by convex optimization", arXiv:2112.03390 (v1, 2021-12-06), https://arxiv.org/abs/2112.03390v1.
Copyright © 2021 Akshay Seshadri and Stephen Becker; licensed under Creative Commons Attribution
4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legal code at
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties per Section 5
(Disclaimer of Warranties and Limitation of Liability). This Lean 4 file is an AI-generated
formalization adapted and modified from the source preprint; no endorsement by the original authors
is implied.
-/

public import Papers.arxiv_2112_03390.GoodPair
public import Mathlib.Order.SaddlePoint
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sion

/-!
# Saddle-Point Structure, Coercivity, and Dual Characterization

This module formalizes the saddle-point objectives $\Phi_r$, $\overline{\Phi}_r$, $\Phi_*$,
$\Phi_r^\alpha$, $\Theta^{x, y}$, and canonical dual choice $\phi_*$ from `arXiv:2112.03390v1`,
their convexity/concavity and continuity properties, Sion–Kakutani minimax duality, Cauchy–Schwarz
equality rigidity, coercivity modulo $\mathbb{P}$-almost-everywhere constants, and saddle-point
existence and characterization.

## Main declarations

* `Papers.arxiv_2112_03390.thetaObj`, `Papers.arxiv_2112_03390.phiAlphaObj`,
  `Papers.arxiv_2112_03390.phiObj`, `Papers.arxiv_2112_03390.phiBarObj`,
  `Papers.arxiv_2112_03390.phiStar`, `Papers.arxiv_2112_03390.canonicalPhi`:
  the saddle-point objectives $\Theta^{x,y}$, $\Phi_r^\alpha$, $\Phi_r$, $\overline{\Phi}_r$,
  value $\Phi_*(r)$, and canonical estimator $\phi_* = \frac{\alpha}{2} \ln(p_{A(x^*)}/p_{A(y^*)})$,
  with membership and Hellinger evaluation identities.
* `Papers.arxiv_2112_03390.concaveOn_phiAlphaObj_xy`,
  `Papers.arxiv_2112_03390.continuousOn_phiAlphaObj_xy`,
  `Papers.arxiv_2112_03390.exists_isMaxOn_phiObj_xy`,
  `Papers.arxiv_2112_03390.convexOn_phiObj_phi_alpha`,
  `Papers.arxiv_2112_03390.continuousOn_phiObj_phi_alpha`,
  `Papers.arxiv_2112_03390.two_mul_alpha_mul_r_le_phiObj_diag`,
  `Papers.arxiv_2112_03390.phiBarObj_nonneg`, `Papers.arxiv_2112_03390.phiStar_nonneg`,
  `Papers.arxiv_2112_03390.exists_bernoulli_phiObj_neg`,
  `Papers.arxiv_2112_03390.sSup_sInf_ereal_phiObj_eq_two_mul_phiStar`,
  `Papers.arxiv_2112_03390.phiStar_eq_half_sSup_sInf`: concavity/continuity in $(x, y)$,
  attainment of the inner maximum, joint convexity/continuity in $(\phi, \alpha)$, diagonal and
  minimax nonnegativity, the pointwise-nonnegativity counterexample, and minimax value equality.
* `Papers.arxiv_2112_03390.aeConstSubmodule`, `Papers.arxiv_2112_03390.thetaObj_add_aeConst`,
  `Papers.arxiv_2112_03390.phiAlphaObj_add_aeConst`,
  `Papers.arxiv_2112_03390.thetaObj_eq_two_mul_log_hellingerAffinity_iff`,
  `Papers.arxiv_2112_03390.tendsto_thetaObj_cocompact_of_isCompl`,
  `Papers.arxiv_2112_03390.tendsto_phiAlphaObj_cocompact_of_isCompl`,
  `Papers.arxiv_2112_03390.not_tendsto_thetaObj_cocompact`,
  `Papers.arxiv_2112_03390.not_tendsto_phiAlphaObj_cocompact`: shift invariance modulo
  $\mathbb{P}$-a.e. constants, Cauchy–Schwarz equality characterization, coercivity on any linear
  complement of `aeConstSubmodule`, and failure of coercivity on the full space $\mathcal{F}$.
* `Papers.arxiv_2112_03390.exists_isSaddlePointOn_phiAlphaObj`,
  `Papers.arxiv_2112_03390.eq_canonicalPhi_add_const_ae_of_isSaddlePointOn`,
  `Papers.arxiv_2112_03390.isSaddlePointOn_canonicalPhi_of_isSaddlePointOn`,
  `Papers.arxiv_2112_03390.isSaddlePointOn_canonicalPhi_of_isMaxOn`: existence of a saddle point
  of $\Phi_r^\alpha$ on $\mathcal{F} \times (\mathcal{X} \times \mathcal{X})$ and canonical choice
  $\phi_*$ for any maximizing pair $(x^*, y^*)$.

## Source correspondence

* `arXiv:2112.03390v1`, Section 1:
  * Eq. `\label{eqn:Phi_r}` (`\Phi_r`), line 121 (`\overline{\Phi}_r`), and Eq.
    `\label{eqn:Phi_r_saddle_point}` (`\Phi_*`): `Papers.arxiv_2112_03390.phiObj`,
    `Papers.arxiv_2112_03390.phiBarObj`, `Papers.arxiv_2112_03390.phiStar`,
    `Papers.arxiv_2112_03390.concaveOn_phiAlphaObj_xy`,
    `Papers.arxiv_2112_03390.continuousOn_phiAlphaObj_xy`,
    `Papers.arxiv_2112_03390.exists_isMaxOn_phiObj_xy`,
    `Papers.arxiv_2112_03390.convexOn_phiObj_phi_alpha`,
    `Papers.arxiv_2112_03390.continuousOn_phiObj_phi_alpha`,
    `Papers.arxiv_2112_03390.phiBarObj_nonneg`, `Papers.arxiv_2112_03390.phiStar_nonneg`,
    `Papers.arxiv_2112_03390.phiStar_eq_half_sSup_sInf`.
* `arXiv:2112.03390v1`, Section 2:
  * Eq. `\label{eqn:canonical_phi}`: `Papers.arxiv_2112_03390.canonicalPhi`,
    `Papers.arxiv_2112_03390.IsGoodPair.canonicalPhi_mem`,
    `Papers.arxiv_2112_03390.phiAlphaObj_canonicalPhi_self`.
  * Lemma 1, Eq. `\label{eqn:Phi_alpha_r}`, and
    $\Theta^{x,y}$: `Papers.arxiv_2112_03390.thetaObj`, `Papers.arxiv_2112_03390.phiAlphaObj`,
    `Papers.arxiv_2112_03390.thetaObj_eq_two_mul_log_hellingerAffinity_iff`,
    `Papers.arxiv_2112_03390.tendsto_thetaObj_cocompact_of_isCompl`,
    `Papers.arxiv_2112_03390.tendsto_phiAlphaObj_cocompact_of_isCompl`,
    `Papers.arxiv_2112_03390.exists_isSaddlePointOn_phiAlphaObj`,
    `Papers.arxiv_2112_03390.isSaddlePointOn_canonicalPhi_of_isSaddlePointOn`,
    `Papers.arxiv_2112_03390.isSaddlePointOn_canonicalPhi_of_isMaxOn`.

## Formalization Notes

* `arXiv:2112.03390v1`, Section 1, line 107 states that $\Phi_r \ge 0$ globally on
  $(\mathcal{X} \times \mathcal{X}) \times (\mathcal{F} \times \mathbb{R}_+)$ for $r \ge 0$. This
  inequality fails off the diagonal whenever $g^T x < g^T y$ and $\phi = 0$ for small $\alpha > 0$
  (`Papers.arxiv_2112_03390.exists_bernoulli_phiObj_neg`); only the diagonal
  $\Phi_r(x, x; \phi, \alpha) \ge 2\alpha r \ge 0$, the inner maximum $\overline{\Phi}_r \ge 0$,
  and the saddle-point value $\Phi_*(r) \ge 0$ hold
  (`Papers.arxiv_2112_03390.two_mul_alpha_mul_r_le_phiObj_diag`,
  `Papers.arxiv_2112_03390.phiBarObj_nonneg`, `Papers.arxiv_2112_03390.phiStar_nonneg`).
* `arXiv:2112.03390v1`, Section 2, lines 238–242 states that $\Theta^{x,y}$ and $\Phi_r^\alpha(x,
  y; \cdot)$ are coercive on the full estimator space $\mathcal{F}$. Because $\mathcal{F}$ contains
  all constant functions and both functionals are invariant under $\mathbb{P}$-almost-everywhere
  constant shifts, neither tends to $+\infty$ along `Filter.cocompact ℱ`
  (`Papers.arxiv_2112_03390.not_tendsto_thetaObj_cocompact`,
  `Papers.arxiv_2112_03390.not_tendsto_phiAlphaObj_cocompact`). Coercivity holds on any linear
  complement of `aeConstSubmodule P ℱ`
  (`Papers.arxiv_2112_03390.tendsto_thetaObj_cocompact_of_isCompl`,
  `Papers.arxiv_2112_03390.tendsto_phiAlphaObj_cocompact_of_isCompl`), which suffices for
  saddle-point existence.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2112_03390

/-! ### Core saddle-point objectives -/

section CoreObjectives

section AddCommGroupObjectives

variable {Ω E M : Type*} [MeasurableSpace Ω] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup M] [Module ℝ M]

/-- The unscaled log-moment-generating sum
$\Theta^{x, y}(\phi) = \ln \int \exp(-\phi) p_{A(x)} \, d\mathbb{P}
  + \ln \int \exp(\phi) p_{A(y)} \, d\mathbb{P}$
for a reference measure `P`, parametric density family `p`, affine map `A`, states `x, y`, and
estimator `φ`. -/
noncomputable def thetaObj (P : Measure Ω) (p : M → Ω → ℝ) (A : E →ᵃ[ℝ] M)
    (x y : E) (φ : Ω → ℝ) : ℝ :=
  logMgf P p (-φ) (A x) + logMgf P p φ (A y)

/-- Definitional unfolding of `thetaObj`. -/
theorem thetaObj_def (P : Measure Ω) (p : M → Ω → ℝ) (A : E →ᵃ[ℝ] M) (x y : E) (φ : Ω → ℝ) :
    thetaObj P p A x y φ = logMgf P p (-φ) (A x) + logMgf P p φ (A y) := by rfl

@[simp, grind =]
theorem thetaObj_zero_left (p : M → Ω → ℝ) (A : E →ᵃ[ℝ] M) (x y : E) (φ : Ω → ℝ) :
    thetaObj (0 : Measure Ω) p A x y φ = 0 := by simp [thetaObj_def]

@[simp, grind =]
theorem thetaObj_zero_of_isProbabilityDensity {P : Measure Ω} {p : M → Ω → ℝ} {A : E →ᵃ[ℝ] M}
    {x y : E} (hx : IsProbabilityDensity P (p (A x))) (hy : IsProbabilityDensity P (p (A y))) :
    thetaObj P p A x y 0 = 0 := by simp [thetaObj_def, hx, hy]

/-- Almost-everywhere invariance of `thetaObj` when `φ₁ =ᵐ[P] φ₂`. -/
theorem thetaObj_congr_ae {P : Measure Ω} {p : M → Ω → ℝ} {A : E →ᵃ[ℝ] M} {x y : E}
    {φ₁ φ₂ : Ω → ℝ} (hφ : φ₁ =ᵐ[P] φ₂) :
    thetaObj P p A x y φ₁ = thetaObj P p A x y φ₂ := by
  rw [thetaObj_def, thetaObj_def, logMgf_congr_ae (A x) hφ.neg, logMgf_congr_ae (A y) hφ]

omit [MeasurableSpace Ω] in
/-- The canonical $\phi$-component of a saddle point at $(x^*, y^*)$ and scale $\alpha$,
$\phi_*(\omega) =
  \frac{\alpha}{2} \ln\left(\frac{p_{A(x^*)}(\omega)}{p_{A(y^*)}(\omega)}\right)$. -/
noncomputable def canonicalPhi (p : M → Ω → ℝ) (A : E →ᵃ[ℝ] M) (α : ℝ)
    (xStar yStar : E) (ω : Ω) : ℝ :=
  (α / 2) * Real.log (p (A xStar) ω / p (A yStar) ω)

omit [MeasurableSpace Ω] in
/-- Definitional unfolding of `canonicalPhi`. -/
theorem canonicalPhi_def (p : M → Ω → ℝ) (A : E →ᵃ[ℝ] M) (α : ℝ) (xStar yStar : E) (ω : Ω) :
    canonicalPhi p A α xStar yStar ω =
      (α / 2) * Real.log (p (A xStar) ω / p (A yStar) ω) := by rfl

omit [MeasurableSpace Ω] in
@[simp, grind =]
theorem canonicalPhi_self (p : M → Ω → ℝ) (A : E →ᵃ[ℝ] M) (α : ℝ) (xStar : E) :
    canonicalPhi p A α xStar xStar = 0 := by
  ext ω; rw [canonicalPhi_def, Pi.zero_apply]
  rcases eq_or_ne (p (A xStar) ω) 0 with h0 | hne <;> [simp [h0]; simp [div_self hne]]

omit [MeasurableSpace Ω] in
@[simp, grind =]
theorem canonicalPhi_zero_alpha (p : M → Ω → ℝ) (A : E →ᵃ[ℝ] M) (xStar yStar : E) :
    canonicalPhi p A 0 xStar yStar = 0 := by ext ω; simp [canonicalPhi_def]

/-- Evaluating `logMgf P p (fun ω ↦ -canonicalPhi p A α xStar yStar ω / α) (A xStar)` yields
`Real.log (hellingerAffinity P p (A xStar) (A yStar))` when `α ≠ 0` and densities are positive. -/
theorem logMgf_neg_canonicalPhi_div {P : Measure Ω} {p : M → Ω → ℝ} {A : E →ᵃ[ℝ] M}
    {α : ℝ} {xStar yStar : E} (hα : α ≠ 0)
    (hx : ∀ ω, 0 < p (A xStar) ω) (hy : ∀ ω, 0 < p (A yStar) ω) :
    logMgf P p (fun ω ↦ -canonicalPhi p A α xStar yStar ω / α) (A xStar) =
      Real.log (hellingerAffinity P p (A xStar) (A yStar)) := by
  have heq : (fun ω ↦ -canonicalPhi p A α xStar yStar ω / α) =
      -halfLogRatio p (A xStar) (A yStar) := by
    ext ω; rw [canonicalPhi_def, Pi.neg_apply, halfLogRatio_def]; field_simp [hα]
  exact heq ▸ logMgf_neg_halfLogRatio hx hy

/-- Evaluating `logMgf P p (fun ω ↦ canonicalPhi p A α xStar yStar ω / α) (A yStar)` yields
`Real.log (hellingerAffinity P p (A xStar) (A yStar))` when `α ≠ 0` and densities are positive. -/
theorem logMgf_canonicalPhi_div {P : Measure Ω} {p : M → Ω → ℝ} {A : E →ᵃ[ℝ] M}
    {α : ℝ} {xStar yStar : E} (hα : α ≠ 0)
    (hx : ∀ ω, 0 < p (A xStar) ω) (hy : ∀ ω, 0 < p (A yStar) ω) :
    logMgf P p (fun ω ↦ canonicalPhi p A α xStar yStar ω / α) (A yStar) =
      Real.log (hellingerAffinity P p (A xStar) (A yStar)) := by
  have heq : (fun ω ↦ canonicalPhi p A α xStar yStar ω / α) =
      halfLogRatio p (A xStar) (A yStar) := by
    ext ω; rw [canonicalPhi_def, halfLogRatio_def]; field_simp [hα]
  exact heq ▸ logMgf_halfLogRatio hx hy

end AddCommGroupObjectives

section InnerProductObjectives

variable {Ω E M : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup M] [Module ℝ M]

/-- The fixed-scale saddle-point objective
$\Phi_r^\alpha(x, y; \phi) = \langle g, x \rangle - \langle g, y \rangle +
  \alpha \big(F_{-\phi/\alpha}(A(x)) + F_{\phi/\alpha}(A(y))\big) + 2 \alpha r$. -/
noncomputable def phiAlphaObj (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M) (p : M → Ω → ℝ)
    (r α : ℝ) (x y : E) (φ : Ω → ℝ) : ℝ :=
  ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ +
    α * (logMgf P p (fun ω ↦ -φ ω / α) (A x) + logMgf P p (fun ω ↦ φ ω / α) (A y)) +
    2 * α * r

/-- Definitional unfolding of `phiAlphaObj`. -/
theorem phiAlphaObj_def (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M) (p : M → Ω → ℝ)
    (r α : ℝ) (x y : E) (φ : Ω → ℝ) :
    phiAlphaObj P g A p r α x y φ = ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ +
      α * (logMgf P p (fun ω ↦ -φ ω / α) (A x) + logMgf P p (fun ω ↦ φ ω / α) (A y)) +
      2 * α * r := by rfl

@[simp, grind =]
theorem phiAlphaObj_zero_alpha (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M) (p : M → Ω → ℝ)
    (r : ℝ) (x y : E) (φ : Ω → ℝ) :
    phiAlphaObj P g A p r 0 x y φ = ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ := by simp [phiAlphaObj_def]

/-- Bridge expressing `phiAlphaObj` in terms of `thetaObj` at the scaled estimator `φ / α`. -/
theorem phiAlphaObj_eq_add_thetaObj (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M) (p : M → Ω → ℝ)
    (r α : ℝ) (x y : E) (φ : Ω → ℝ) :
    phiAlphaObj P g A p r α x y φ =
      ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ + α * thetaObj P p A x y (fun ω ↦ φ ω / α) + 2 * α * r := by
  rw [phiAlphaObj_def, thetaObj_def,
    show (-(fun ω ↦ φ ω / α)) = fun ω ↦ -φ ω / α from funext fun _ ↦ (neg_div _ _).symm]

/-- Almost-everywhere invariance of `phiAlphaObj` when `φ₁ =ᵐ[P] φ₂`. -/
theorem phiAlphaObj_congr_ae {P : Measure Ω} {g : E} {A : E →ᵃ[ℝ] M} {p : M → Ω → ℝ}
    {r α : ℝ} {x y : E} {φ₁ φ₂ : Ω → ℝ} (hφ : φ₁ =ᵐ[P] φ₂) :
    phiAlphaObj P g A p r α x y φ₁ = phiAlphaObj P g A p r α x y φ₂ := by
  rw [phiAlphaObj_eq_add_thetaObj, phiAlphaObj_eq_add_thetaObj,
    thetaObj_congr_ae (hφ.mono fun _ hω ↦ congrArg (· / α) hω)]

/-- The Juditsky–Nemirovski saddle-point function
$\Phi_r(x, y; \phi, \alpha) = \Phi_r^\alpha(x, y; \phi)$. -/
noncomputable def phiObj (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M) (p : M → Ω → ℝ)
    (r : ℝ) (x y : E) (φ : Ω → ℝ) (α : ℝ) : ℝ := phiAlphaObj P g A p r α x y φ

/-- Definitional unfolding of `phiObj`. -/
theorem phiObj_def (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M) (p : M → Ω → ℝ)
    (r : ℝ) (x y : E) (φ : Ω → ℝ) (α : ℝ) :
    phiObj P g A p r x y φ α = phiAlphaObj P g A p r α x y φ := by rfl

@[simp, grind =]
theorem phiObj_zero_alpha (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M) (p : M → Ω → ℝ)
    (r : ℝ) (x y : E) (φ : Ω → ℝ) :
    phiObj P g A p r x y φ 0 = ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ := by simp [phiObj_def]

/-- The outer convex objective
$\overline{\Phi}_r(\phi, \alpha) = \sup_{x, y \in \mathcal{X}} \Phi_r(x, y; \phi, \alpha)$. -/
noncomputable def phiBarObj (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (r : ℝ) (φ : Ω → ℝ) (α : ℝ) : ℝ :=
  sSup ((fun xy : E × E ↦ phiObj P g A p r xy.1 xy.2 φ α) '' (𝒳 ×ˢ 𝒳))

/-- Definitional unfolding of `phiBarObj`. -/
theorem phiBarObj_def (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (r : ℝ) (φ : Ω → ℝ) (α : ℝ) : phiBarObj P 𝒳 g A p r φ α =
      sSup ((fun xy : E × E ↦ phiObj P g A p r xy.1 xy.2 φ α) '' (𝒳 ×ˢ 𝒳)) := by rfl

@[simp, grind =]
theorem phiBarObj_empty (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M) (p : M → Ω → ℝ)
    (r : ℝ) (φ : Ω → ℝ) (α : ℝ) :
    phiBarObj P (∅ : Set E) g A p r φ α = 0 := by simp [phiBarObj_def]

/-- Half the saddle-point value
$\Phi_*(r) =
  \frac{1}{2} \inf_{\phi \in \mathcal{F}, \alpha > 0} \overline{\Phi}_r(\phi, \alpha)$. -/
noncomputable def phiStar (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (ℱ : Submodule ℝ (Ω → ℝ)) (r : ℝ) : ℝ := (1 / 2 : ℝ) *
  sInf ((fun φα : ℱ × ℝ ↦ phiBarObj P 𝒳 g A p r φα.1.1 φα.2) '' (Set.univ ×ˢ Set.Ioi 0))

/-- Definitional unfolding of `phiStar`. -/
theorem phiStar_def (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (ℱ : Submodule ℝ (Ω → ℝ)) (r : ℝ) :
    phiStar P 𝒳 g A p ℱ r = (1 / 2 : ℝ) *
      sInf ((fun φα : ℱ × ℝ ↦ phiBarObj P 𝒳 g A p r φα.1.1 φα.2) '' (Set.univ ×ˢ Set.Ioi 0)) := by
  rfl

@[simp, grind =]
theorem phiStar_empty (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M) (p : M → Ω → ℝ)
    (ℱ : Submodule ℝ (Ω → ℝ)) (r : ℝ) :
    phiStar P (∅ : Set E) g A p ℱ r = 0 := by
  rw [phiStar_def, show ((fun φα : ℱ × ℝ ↦ phiBarObj P (∅ : Set E) g A p r φα.1.1 φα.2) ''
      (Set.univ ×ˢ Set.Ioi 0)) = {0} by
    ext y; simp only [mem_image, mem_prod, mem_univ, mem_Ioi, true_and, phiBarObj_empty,
      mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨(0, 1), zero_lt_one, hy.symm⟩⟩,
    csInf_singleton, mul_zero]

/-- Evaluation of `phiAlphaObj` at `(xStar, yStar)` and `canonicalPhi p A α xStar yStar`. -/
theorem phiAlphaObj_canonicalPhi_self {P : Measure Ω} {g : E} {A : E →ᵃ[ℝ] M}
    {p : M → Ω → ℝ} {r α : ℝ} {xStar yStar : E} (hα : α ≠ 0)
    (hx : ∀ ω, 0 < p (A xStar) ω) (hy : ∀ ω, 0 < p (A yStar) ω) :
    phiAlphaObj P g A p r α xStar yStar (canonicalPhi p A α xStar yStar) =
      ⟪g, xStar⟫_ℝ - ⟪g, yStar⟫_ℝ +
        2 * α * Real.log (hellingerAffinity P p (A xStar) (A yStar)) + 2 * α * r := by
  rw [phiAlphaObj_def, logMgf_neg_canonicalPhi_div hα hx hy, logMgf_canonicalPhi_div hα hx hy]; ring

end InnerProductObjectives

section CanonicalPhiGoodPair

variable {Ω E M : Type*} [MeasurableSpace Ω] [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ]

/-- For a good pair, `canonicalPhi p A α xStar yStar ∈ ℱ` whenever `A xStar ∈ ℳ` and
`A yStar ∈ ℳ`. -/
theorem IsGoodPair.canonicalPhi_mem (hGP : IsGoodPair P ℳ p ℱ)
    {A : E →ᵃ[ℝ] M} {xStar yStar : E} (hxStar : A xStar ∈ ℳ) (hyStar : A yStar ∈ ℳ) (α : ℝ) :
    canonicalPhi p A α xStar yStar ∈ ℱ := by
  have heq : canonicalPhi p A α xStar yStar =
      (α / 2 : ℝ) • fun ω ↦ Real.log (p (A xStar) ω / p (A yStar) ω) :=
    funext fun ω ↦ canonicalPhi_def p A α xStar yStar ω
  exact heq ▸ ℱ.smul_mem (α / 2) (hGP.log_div_mem (A xStar) hxStar (A yStar) hyStar)

end CanonicalPhiGoodPair

end CoreObjectives

/-! ### Convexity, continuity, nonnegativity, and minimax duality of $\Phi_r$ -/

section PhiProperties

private lemma convexOn_perspective {V : Type*} [AddCommGroup V] [Module ℝ V] {f : V → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (fun vt : V × ℝ ↦ vt.2 * f (vt.2⁻¹ • vt.1)) := by
  refine ⟨convex_univ.prod (convex_Ioi 0), fun vt₁ hvt₁ vt₂ hvt₂ a b ha hb hab ↦ ?_⟩
  have ht₁ : 0 < vt₁.2 := hvt₁.2; have ht₂ : 0 < vt₂.2 := hvt₂.2
  have ht : 0 < a * vt₁.2 + b * vt₂.2 := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simpa [show b = 1 by linarith] using ht₂
    · linarith [mul_pos ha_pos ht₁, mul_nonneg hb ht₂.le]
  set t : ℝ := a * vt₁.2 + b * vt₂.2
  let l₁ : ℝ := a * vt₁.2 / t; let l₂ : ℝ := b * vt₂.2 / t
  have hl_sum : l₁ + l₂ = 1 := by dsimp [l₁, l₂]; field_simp [ht.ne']; rfl
  have hsmul : t⁻¹ • (a • vt₁ + b • vt₂).1 = l₁ • (vt₁.2⁻¹ • vt₁.1) + l₂ • (vt₂.2⁻¹ • vt₂.1) := by
    change t⁻¹ • (a • vt₁.1 + b • vt₂.1) = l₁ • (vt₁.2⁻¹ • vt₁.1) + l₂ • (vt₂.2⁻¹ • vt₂.1)
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> [dsimp [l₁]; dsimp [l₂]] <;> field_simp [ht.ne', ht₁.ne', ht₂.ne']
  have hconv := hsmul ▸ hf.2 (x := vt₁.2⁻¹ • vt₁.1) trivial (y := vt₂.2⁻¹ • vt₂.1) trivial
    (div_nonneg (mul_nonneg ha ht₁.le) ht.le) (div_nonneg (mul_nonneg hb ht₂.le) ht.le) hl_sum
  have hmul := mul_le_mul_of_nonneg_left hconv ht.le
  change t * f (t⁻¹ • (a • vt₁ + b • vt₂).1) ≤
    a * (vt₁.2 * f (vt₁.2⁻¹ • vt₁.1)) + b * (vt₂.2 * f (vt₂.2⁻¹ • vt₂.1))
  calc t * f (t⁻¹ • (a • vt₁ + b • vt₂).1)
      ≤ t * (l₁ * f (vt₁.2⁻¹ • vt₁.1) + l₂ * f (vt₂.2⁻¹ • vt₂.1)) := hmul
    _ = a * (vt₁.2 * f (vt₁.2⁻¹ • vt₁.1)) + b * (vt₂.2 * f (vt₂.2⁻¹ • vt₂.1)) := by
        dsimp [l₁, l₂]; field_simp [ht.ne']

section Regularity

variable {Ω E M : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ]
  {𝒳 : Set E} {g : E} {A : E →ᵃ[ℝ] M}

omit [FiniteDimensional ℝ E] in
private lemma div_mem_submodule {Ω : Type*} {ℱ : Submodule ℝ (Ω → ℝ)}
    {φ : Ω → ℝ} (hφ : φ ∈ ℱ) (α : ℝ) : (fun ω ↦ φ ω / α) ∈ ℱ :=
  (show (fun ω ↦ φ ω / α) = α⁻¹ • φ by ext ω; simp [div_eq_inv_mul]) ▸ ℱ.smul_mem α⁻¹ hφ

omit [FiniteDimensional ℝ E] in
private lemma neg_div_mem_submodule {Ω : Type*} {ℱ : Submodule ℝ (Ω → ℝ)}
    {φ : Ω → ℝ} (hφ : φ ∈ ℱ) (α : ℝ) : (fun ω ↦ -φ ω / α) ∈ ℱ :=
  (show (fun ω ↦ -φ ω / α) = (-α⁻¹) • φ by
    ext ω; change -φ ω / α = (-α⁻¹) * φ ω; rw [div_eq_inv_mul]; ring) ▸ ℱ.smul_mem (-α⁻¹) hφ

/-- Joint continuity of `(x, y) ↦ phiAlphaObj P g A p r α x y φ` on `𝒳 ×ˢ 𝒳` whenever `A` maps
`𝒳` into `ℳ` and `φ ∈ ℱ`. -/
theorem continuousOn_phiAlphaObj_xy (hGP : IsGoodPair P ℳ p ℱ) (hA : Set.MapsTo A 𝒳 ℳ)
    (r α : ℝ) {φ : Ω → ℝ} (hφ : φ ∈ ℱ) :
    ContinuousOn (fun xy : E × E ↦ phiAlphaObj P g A p r α xy.1 xy.2 φ) (𝒳 ×ˢ 𝒳) := by
  have hcontA : Continuous A := A.continuous_of_finiteDimensional
  have h1 : ContinuousOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ) (𝒳 ×ˢ 𝒳) :=
    ((continuous_const.inner (𝕜 := ℝ) continuous_fst).sub
      (continuous_const.inner (𝕜 := ℝ) continuous_snd)).continuousOn
  have h2 : ContinuousOn (fun xy : E × E ↦ logMgf P p (fun ω ↦ -φ ω / α) (A xy.1)) (𝒳 ×ˢ 𝒳) :=
    (hGP.continuousOn_logMgf (neg_div_mem_submodule hφ α)).comp
      (hcontA.comp continuous_fst).continuousOn fun xy hxy ↦ hA hxy.1
  have h3 : ContinuousOn (fun xy : E × E ↦ logMgf P p (fun ω ↦ φ ω / α) (A xy.2)) (𝒳 ×ˢ 𝒳) :=
    (hGP.continuousOn_logMgf (div_mem_submodule hφ α)).comp
      (hcontA.comp continuous_snd).continuousOn fun xy hxy ↦ hA hxy.2
  exact ((h1.add (continuousOn_const.mul (h2.add h3))).add continuousOn_const).congr
    fun _ _ ↦ by rw [phiAlphaObj_def]; rfl

omit [FiniteDimensional ℝ E] in
/-- Joint concavity of `(x, y) ↦ phiAlphaObj P g A p r α x y φ` on `𝒳 ×ˢ 𝒳` when `𝒳` is convex,
`A` maps `𝒳` into `ℳ`, `φ ∈ ℱ`, and `0 ≤ α`. -/
theorem concaveOn_phiAlphaObj_xy (hGP : IsGoodPair P ℳ p ℱ) (h𝒳_conv : Convex ℝ 𝒳)
    (hA : Set.MapsTo A 𝒳 ℳ) (r : ℝ) {α : ℝ} (hα : 0 ≤ α) {φ : Ω → ℝ} (hφ : φ ∈ ℱ) :
    ConcaveOn ℝ (𝒳 ×ˢ 𝒳) (fun xy : E × E ↦ phiAlphaObj P g A p r α xy.1 xy.2 φ) := by
  have hconv_prod : Convex ℝ (𝒳 ×ˢ 𝒳) := h𝒳_conv.prod h𝒳_conv
  let L : E × E →ₗ[ℝ] ℝ := (innerSL ℝ g).toLinearMap.comp (LinearMap.fst ℝ E E) -
    (innerSL ℝ g).toLinearMap.comp (LinearMap.snd ℝ E E)
  have hAx : ConcaveOn ℝ (𝒳 ×ˢ 𝒳) (fun xy : E × E ↦ logMgf P p (fun ω ↦ -φ ω / α) (A xy.1)) :=
    ((hGP.concaveOn_logMgf _ (neg_div_mem_submodule hφ α)).comp_affineMap
      (A.comp (LinearMap.fst ℝ E E).toAffineMap)).subset (fun _ hxy ↦ hA hxy.1) hconv_prod
  have hAy : ConcaveOn ℝ (𝒳 ×ˢ 𝒳) (fun xy : E × E ↦ logMgf P p (fun ω ↦ φ ω / α) (A xy.2)) :=
    ((hGP.concaveOn_logMgf _ (div_mem_submodule hφ α)).comp_affineMap
      (A.comp (LinearMap.snd ℝ E E).toAffineMap)).subset (fun _ hxy ↦ hA hxy.2) hconv_prod
  exact (((L.concaveOn hconv_prod).add ((hAx.add hAy).smul hα)).add
    (concaveOn_const (2 * α * r) hconv_prod)).congr fun _ _ ↦ by rw [phiAlphaObj_def]; dsimp [L]

/-- For a nonempty compact state set `𝒳`, the supremum defining `phiBarObj P 𝒳 g A p r φ α` is
attained at some `(x, y) ∈ 𝒳 ×ˢ 𝒳` whenever `A` maps `𝒳` into `ℳ` and `φ ∈ ℱ`. -/
theorem exists_isMaxOn_phiObj_xy (hGP : IsGoodPair P ℳ p ℱ) (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_comp : IsCompact 𝒳) (hA : Set.MapsTo A 𝒳 ℳ) (r α : ℝ) {φ : Ω → ℝ} (hφ : φ ∈ ℱ) :
    ∃ x ∈ 𝒳, ∃ y ∈ 𝒳,
      IsMaxOn (fun xy : E × E ↦ phiObj P g A p r xy.1 xy.2 φ α) (𝒳 ×ˢ 𝒳) (x, y) ∧
        phiBarObj P 𝒳 g A p r φ α = phiObj P g A p r x y φ α := by
  have hcont : ContinuousOn (fun xy : E × E ↦ phiObj P g A p r xy.1 xy.2 φ α) (𝒳 ×ˢ 𝒳) := by
    simpa only [phiObj_def] using continuousOn_phiAlphaObj_xy (g := g) hGP hA r α hφ
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ := (h𝒳_comp.prod h𝒳_comp).exists_isMaxOn (h𝒳_ne.prod h𝒳_ne) hcont
  exact ⟨x, hxy.1, y, hxy.2, hmax, by
    rw [phiBarObj_def]; exact (hmax.isLUB hxy).csSup_eq ((h𝒳_ne.prod h𝒳_ne).image _)⟩

omit [FiniteDimensional ℝ E] in
/-- Joint convexity of `(φ, α) ↦ phiObj P g A p r x y φ.1 α` on `Set.univ ×ˢ Set.Ioi (0 : ℝ)`
whenever `A x ∈ ℳ` and `A y ∈ ℳ`. -/
theorem convexOn_phiObj_phi_alpha (hGP : IsGoodPair P ℳ p ℱ) {x y : E}
    (hx : A x ∈ ℳ) (hy : A y ∈ ℳ) (r : ℝ) :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
      (fun φα : ℱ × ℝ ↦ phiObj P g A p r x y φα.1.1 φα.2) := by
  have hf_neg : ConvexOn ℝ Set.univ (fun φ : ℱ ↦ logMgf P p (-φ.1) (A x)) :=
    ((hGP.convexOn_logMgf_subspace hx).comp_linearMap (-LinearMap.id : ℱ →ₗ[ℝ] ℱ)).congr
      fun _ _ ↦ by simp
  have hpersp := convexOn_perspective (hf_neg.add (hGP.convexOn_logMgf_subspace hy))
  have hdom : Convex ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ) : Set (ℱ × ℝ)) :=
    convex_univ.prod (convex_Ioi 0)
  have hlin : ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ) : Set (ℱ × ℝ))
      (fun φα : ℱ × ℝ ↦ 2 * φα.2 * r) :=
    (((2 * r) • LinearMap.snd ℝ ℱ ℝ).convexOn hdom).congr fun φα _ ↦ by simp; ring
  refine (((convexOn_const (⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ) hdom).add hpersp).add hlin).congr fun φα _ ↦ ?_
  rw [phiObj_def, phiAlphaObj_def]
  have h1 : (-(φα.2⁻¹ • φα.1)).1 = fun ω ↦ -φα.1.1 ω / φα.2 := by
    ext ω; change -(φα.2⁻¹ * φα.1.1 ω) = -φα.1.1 ω / φα.2; rw [div_eq_inv_mul]; ring
  have h2 : (φα.2⁻¹ • φα.1).1 = fun ω ↦ φα.1.1 ω / φα.2 := by
    ext ω; change φα.2⁻¹ * φα.1.1 ω = φα.1.1 ω / φα.2; rw [div_eq_inv_mul]
  change (⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ + φα.2 * (logMgf P p (-(φα.2⁻¹ • φα.1 : ℱ)).1 (A x) +
    logMgf P p (φα.2⁻¹ • φα.1 : ℱ).1 (A y))) + 2 * φα.2 * r = _; rw [h1, h2]

omit [FiniteDimensional ℝ E] in
/-- Joint continuity of `(φ, α) ↦ phiObj P g A p r x y φ.1 α` on `Set.univ ×ˢ Set.Ioi (0 : ℝ)`
whenever `A x ∈ ℳ` and `A y ∈ ℳ`. -/
theorem continuousOn_phiObj_phi_alpha (hGP : IsGoodPair P ℳ p ℱ) {x y : E}
    (hx : A x ∈ ℳ) (hy : A y ∈ ℳ) (r : ℝ) :
    ContinuousOn (fun φα : ℱ × ℝ ↦ phiObj P g A p r x y φα.1.1 φα.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have hsmul : ContinuousOn (fun φα : ℱ × ℝ ↦ φα.2⁻¹ • φα.1) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    ((continuousOn_snd (α := ℱ) (β := ℝ)).inv₀
      fun _ (hφα : _ ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) ↦ hφα.2.ne').smul continuousOn_fst
  have hlog₁ := (hGP.continuous_logMgf_subspace hx).comp_continuousOn hsmul.neg
  have hlog₂ := (hGP.continuous_logMgf_subspace hy).comp_continuousOn hsmul
  have hsum : ContinuousOn (fun φα : ℱ × ℝ ↦ ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ + φα.2 *
      (logMgf P p (-(φα.2⁻¹ • φα.1)).1 (A x) + logMgf P p (φα.2⁻¹ • φα.1).1 (A y)) +
      2 * φα.2 * r) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    (continuousOn_const.add (continuousOn_snd.mul (hlog₁.add hlog₂))).add
      ((continuousOn_const.mul continuousOn_snd).mul continuousOn_const)
  refine hsum.congr fun φα _ ↦ ?_; dsimp only; rw [phiObj_def, phiAlphaObj_def]
  rw [show (-(φα.2⁻¹ • φα.1)).1 = fun ω ↦ -φα.1.1 ω / φα.2 by
        ext ω; change -(φα.2⁻¹ * φα.1.1 ω) = -φα.1.1 ω / φα.2; rw [div_eq_inv_mul]; ring,
      show (φα.2⁻¹ • φα.1).1 = fun ω ↦ φα.1.1 ω / φα.2 by
        ext ω; change φα.2⁻¹ * φα.1.1 ω = φα.1.1 ω / φα.2; rw [div_eq_inv_mul]]

omit [FiniteDimensional ℝ E] in
/-- Diagonal lower bound: for `x ∈ 𝒳` (with `A x ∈ ℳ`), `φ ∈ ℱ`, and `0 ≤ α`,
`2 * α * r ≤ phiObj P g A p r x x φ α`. -/
theorem two_mul_alpha_mul_r_le_phiObj_diag (hGP : IsGoodPair P ℳ p ℱ) {x : E} (hx : A x ∈ ℳ)
    {φ : Ω → ℝ} (hφ : φ ∈ ℱ) {α : ℝ} (hα : 0 ≤ α) (r : ℝ) :
    2 * α * r ≤ phiObj P g A p r x x φ α := by
  have hlb := two_mul_log_hellingerAffinity_le_add_logMgf hGP (div_mem_submodule hφ α) hx hx
  rw [hellingerAffinity_self_of_isProbabilityDensity (hGP.isProbabilityDensity _ hx),
    Real.log_one, mul_zero] at hlb
  have hmul := mul_nonneg hα hlb; rw [phiObj_def, phiAlphaObj_def, sub_self, zero_add]
  rw [show (-(fun ω ↦ φ ω / α)) = fun ω ↦ -φ ω / α by ext ω; simp [neg_div]] at hmul; linarith

/-- Nonnegativity of `phiBarObj P 𝒳 g A p r φ α` when `𝒳` is nonempty, `𝒳` is compact,
`A` maps `𝒳` into `ℳ`, `φ ∈ ℱ`, `0 ≤ α`, and `0 ≤ r`. -/
theorem phiBarObj_nonneg (hGP : IsGoodPair P ℳ p ℱ) (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_comp : IsCompact 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {r α : ℝ} (hr : 0 ≤ r) (hα : 0 ≤ α) {φ : Ω → ℝ} (hφ : φ ∈ ℱ) :
    0 ≤ phiBarObj P 𝒳 g A p r φ α := by
  obtain ⟨x₀, hx₀⟩ := h𝒳_ne
  obtain ⟨_, _, _, _, hmax, heq⟩ :=
    exists_isMaxOn_phiObj_xy (g := g) hGP ⟨x₀, hx₀⟩ h𝒳_comp hA r α hφ
  exact heq ▸ ((mul_nonneg (mul_nonneg zero_le_two hα) hr).trans
    (two_mul_alpha_mul_r_le_phiObj_diag (g := g) hGP (hA hx₀) hφ hα r)).trans
    (isMaxOn_iff.mp hmax (x₀, x₀) ⟨hx₀, hx₀⟩)

/-- Nonnegativity of `phiStar P 𝒳 g A p ℱ r` when `𝒳` is nonempty and compact, `A` maps `𝒳` into
`ℳ`, and `0 ≤ r`. -/
theorem phiStar_nonneg (hGP : IsGoodPair P ℳ p ℱ) (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_comp : IsCompact 𝒳) (hA : Set.MapsTo A 𝒳 ℳ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ phiStar P 𝒳 g A p ℱ r :=
  mul_nonneg (by positivity) (le_csInf ⟨_, ⟨(0, 1), ⟨trivial, zero_lt_one⟩, rfl⟩⟩
    fun _ ⟨⟨φ, α⟩, ⟨_, hα⟩, h⟩ ↦ h ▸ phiBarObj_nonneg hGP h𝒳_ne h𝒳_comp hA hr hα.le φ.2)

/-- Counterexample to global nonnegativity of $\Phi_r$: on the Bernoulli good pair over
$[1/4, 3/4]$ with $g = 1$ and $A = \mathrm{id}$, for every $r \ge 0$ there exist $x, y \in
[1/4, 3/4]$, $\phi \in \top$, and $\alpha > 0$ such that $\Phi_r(x, y; \phi, \alpha) < 0$. -/
theorem exists_bernoulli_phiObj_neg {r : ℝ} (hr : 0 ≤ r) :
    ∃ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ), ∃ y ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ),
      ∃ φ ∈ (⊤ : Submodule ℝ (Bool → ℝ)), ∃ α : ℝ, 0 < α ∧
        phiObj (Measure.count : Measure Bool) (1 : ℝ) (AffineMap.id ℝ ℝ)
          (fun (μ : ℝ) (b : Bool) ↦ if b then μ else 1 - μ) r x y φ α < 0 := by
  let α : ℝ := 1 / (8 * (r + 1)); have hr1 : 0 < r + 1 := by linarith
  refine ⟨1 / 4, by norm_num, 3 / 4, by norm_num, 0, Submodule.mem_top, α, by positivity, ?_⟩
  have hpx := isGoodPair_bernoulli_Ioo.isProbabilityDensity _ (by simp; norm_num :
    (AffineMap.id ℝ ℝ) (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  have hpy := isGoodPair_bernoulli_Ioo.isProbabilityDensity _ (by simp; norm_num :
    (AffineMap.id ℝ ℝ) (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  rw [phiObj_def, phiAlphaObj_def, show (fun ω : Bool ↦ -(0 : Bool → ℝ) ω / α) = 0 by ext; simp,
    show (fun ω : Bool ↦ (0 : Bool → ℝ) ω / α) = 0 by ext; simp,
    logMgf_zero_of_isProbabilityDensity hpx, logMgf_zero_of_isProbabilityDensity hpy,
    show ⟪(1 : ℝ), (1 / 4 : ℝ)⟫_ℝ = 1 / 4 by simp, show ⟪(1 : ℝ), (3 / 4 : ℝ)⟫_ℝ = 3 / 4 by simp]
  have h2ar : 2 * α * r < 1 / 2 := by
    rw [show 2 * α * r = r / (4 * (r + 1)) by dsimp [α]; field_simp [hr1.ne']; ring,
      div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

private lemma neg_sSup_ereal {S : Set EReal} : -(sSup S) = sInf (Neg.neg '' S) := by
  refine le_antisymm (le_sInf fun _ ⟨x, hx, h⟩ ↦ h ▸ EReal.neg_le_neg_iff.mpr (le_sSup hx)) ?_
  rw [← EReal.neg_le_neg_iff, neg_neg]; refine sSup_le fun x hx ↦ ?_
  rw [← EReal.neg_le_neg_iff, neg_neg]; exact sInf_le ⟨x, hx, rfl⟩

private lemma neg_sInf_ereal {S : Set EReal} : -(sInf S) = sSup (Neg.neg '' S) := by
  have h := congrArg (- ·) (neg_sSup_ereal (S := Neg.neg '' S))
  rw [neg_neg, show Neg.neg '' (Neg.neg '' S) = S by ext; simp] at h; exact h.symm

/-- Extended-real Sion minimax identity for `phiObj` over `(𝒳 ×ˢ 𝒳)` and
`Set.univ ×ˢ Set.Ioi (0 : ℝ)`. -/
theorem sSup_sInf_ereal_phiObj_eq_sInf_sSup (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳)
    (hA : Set.MapsTo A 𝒳 ℳ) (r : ℝ) :
    sSup ((fun xy : E × E ↦
        sInf ((fun φα : ℱ × ℝ ↦ (phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2 : EReal)) ''
          (Set.univ ×ˢ Set.Ioi 0))) '' (𝒳 ×ˢ 𝒳)) =
      sInf ((fun φα : ℱ × ℝ ↦
        sSup ((fun xy : E × E ↦ (phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2 : EReal)) ''
          (𝒳 ×ˢ 𝒳))) '' (Set.univ ×ˢ Set.Ioi 0)) := by
  let X : Set (E × E) := 𝒳 ×ˢ 𝒳; let Y : Set (ℱ × ℝ) := Set.univ ×ˢ Set.Ioi 0
  let f : (E × E) → (ℱ × ℝ) → EReal :=
    fun xy φα ↦ -((phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2 : ℝ) : EReal)
  have hfy : ∀ φα ∈ Y, LowerSemicontinuousOn (fun xy ↦ f xy φα) X := fun φα _ ↦ by
    have hc : ContinuousOn (fun xy : E × E ↦ phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2) X := by
      simpa only [phiObj_def] using continuousOn_phiAlphaObj_xy (g := g) hGP hA r φα.2 φα.1.2
    exact (continuous_coe_real_ereal.comp_continuousOn hc).neg.lowerSemicontinuousOn
  have hfy' : ∀ φα ∈ Y, QuasiconvexOn ℝ X (fun xy ↦ f xy φα) := fun φα hφα c ↦ by
    have hconc : ConcaveOn ℝ X (fun xy : E × E ↦ phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2) := by
      simpa only [phiObj_def] using
        concaveOn_phiAlphaObj_xy (g := g) hGP h𝒳_conv hA r hφα.2.le φα.1.2
    simpa [f, EReal.coe_neg] using
      hconc.neg.quasiconvexOn.monotone_comp (g := ((↑) : ℝ → EReal)) EReal.coe_strictMono.monotone c
  have hfx : ∀ xy ∈ X, UpperSemicontinuousOn (fun φα ↦ f xy φα) Y := fun xy hxy ↦
    ((continuous_coe_real_ereal.comp_continuousOn (continuousOn_phiObj_phi_alpha (g := g) hGP
      (hA hxy.1) (hA hxy.2) r)).neg).upperSemicontinuousOn
  have hfx' : ∀ xy ∈ X, QuasiconcaveOn ℝ Y (fun φα ↦ f xy φα) := fun xy hxy c ↦ by
    have hcv := (convexOn_phiObj_phi_alpha (g := g) hGP (hA hxy.1) (hA hxy.2) r).neg
    simpa [f, Y, EReal.coe_neg] using
      hcv.quasiconcaveOn.monotone_comp (g := ((↑) : ℝ → EReal)) EReal.coe_strictMono.monotone c
  let supY : (E × E) → EReal := fun xy ↦ sSup ((fun φα ↦ f xy φα) '' Y)
  let infX : (ℱ × ℝ) → EReal := fun φα ↦ sInf ((fun xy ↦ f xy φα) '' X)
  have hneg := congrArg (- ·) (Sion.minimax (h𝒳_ne.prod h𝒳_ne) (h𝒳_comp.prod h𝒳_comp) hfy hfy'
    (convex_univ.prod (convex_Ioi 0)) hfx hfx' (h𝒳_conv.prod h𝒳_conv) supY (fun _ _ ↦ isLUB_sSup _)
    (sInf (supY '' X)) (isGLB_sInf _) infX (fun _ _ ↦ isGLB_sInf _) (sSup (infX '' Y))
    (isLUB_sSup _))
  have hlhs_img : Neg.neg '' (supY '' X) = (fun xy : E × E ↦ sInf ((fun φα : ℱ × ℝ ↦
      (phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2 : EReal)) '' Y)) '' X := by
    ext z; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨xy, hxy, h1⟩, h2⟩ ↦ ⟨xy, hxy, by
        rw [← h2, ← h1]; dsimp only [supY]; rw [neg_sSup_ereal]; congr 1; ext w; simp [f]⟩,
      fun ⟨xy, hxy, h⟩ ↦ ⟨supY xy, ⟨xy, hxy, rfl⟩, by
        rw [← h]; dsimp only [supY]; rw [neg_sSup_ereal]; congr 1; ext w; simp [f]⟩⟩
  have hrhs_img : Neg.neg '' (infX '' Y) = (fun φα : ℱ × ℝ ↦ sSup ((fun xy : E × E ↦
      (phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2 : EReal)) '' X)) '' Y := by
    ext z; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨φα, hφα, h1⟩, h2⟩ ↦ ⟨φα, hφα, by
        rw [← h2, ← h1]; dsimp only [infX]; rw [neg_sInf_ereal]; congr 1; ext w; simp [f]⟩,
      fun ⟨φα, hφα, h⟩ ↦ ⟨infX φα, ⟨φα, hφα, rfl⟩, by
        rw [← h]; dsimp only [infX]; rw [neg_sInf_ereal]; congr 1; ext w; simp [f]⟩⟩
  rw [neg_sInf_ereal, neg_sSup_ereal, hlhs_img, hrhs_img] at hneg; exact hneg

/-- For `r ≥ 0`, the extended-real minimax value of `phiObj` equals
`((2 * phiStar P 𝒳 g A p ℱ r : ℝ) : EReal)`. -/
theorem sSup_sInf_ereal_phiObj_eq_two_mul_phiStar (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳)
    (hA : Set.MapsTo A 𝒳 ℳ) {r : ℝ} (hr : 0 ≤ r) :
    sSup ((fun xy : E × E ↦
        sInf ((fun φα : ℱ × ℝ ↦ (phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2 : EReal)) ''
          (Set.univ ×ˢ Set.Ioi 0))) '' (𝒳 ×ˢ 𝒳)) =
      ((2 * phiStar P 𝒳 g A p ℱ r : ℝ) : EReal) := by
  rw [sSup_sInf_ereal_phiObj_eq_sInf_sSup (g := g) hGP h𝒳_ne h𝒳_comp h𝒳_conv hA r]
  have hinner : ∀ φα ∈ (Set.univ ×ˢ Set.Ioi (0 : ℝ) : Set (ℱ × ℝ)),
      sSup ((fun xy : E × E ↦ (phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2 : EReal)) '' (𝒳 ×ˢ 𝒳)) =
        ((phiBarObj P 𝒳 g A p r φα.1.1 φα.2 : ℝ) : EReal) := fun φα _ ↦ by
    obtain ⟨x, hx, y, hy, hmax, heq⟩ :=
      exists_isMaxOn_phiObj_xy (g := g) hGP h𝒳_ne h𝒳_comp hA r φα.2 φα.1.2
    exact heq ▸ le_antisymm
      (sSup_le (by rintro _ ⟨xy, hxy, rfl⟩; exact EReal.coe_le_coe_iff.2 (hmax hxy)))
      (le_sSup ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
  let S : Set ℝ :=
    (fun φα : ℱ × ℝ ↦ phiBarObj P 𝒳 g A p r φα.1.1 φα.2) '' (Set.univ ×ˢ Set.Ioi 0)
  have hS_ne : S.Nonempty := ⟨_, ⟨(0, 1), ⟨trivial, zero_lt_one⟩, rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨⟨φ, α⟩, ⟨_, hα⟩, rfl⟩
                                     exact phiBarObj_nonneg hGP h𝒳_ne h𝒳_comp hA hr hα.le φ.2⟩
  have hS_ereal : sInf ((fun φα : ℱ × ℝ ↦
      sSup ((fun xy : E × E ↦ (phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2 : EReal)) ''
        (𝒳 ×ˢ 𝒳))) '' (Set.univ ×ˢ Set.Ioi 0)) = sInf (((↑) : ℝ → EReal) '' S) := by
    congr 1; ext z; simp only [mem_image, S]
    exact ⟨fun ⟨φα, hφα, h⟩ ↦ ⟨_, ⟨φα, hφα, rfl⟩, by rw [← h, hinner φα hφα]⟩,
      fun ⟨w, ⟨φα, hφα, hw⟩, h⟩ ↦ ⟨φα, hφα, by rw [← h, ← hw, hinner φα hφα]⟩⟩
  rw [hS_ereal, show 2 * phiStar P 𝒳 g A p ℱ r = sInf S by rw [phiStar_def]; ring]
  let m : EReal := sInf (((↑) : ℝ → EReal) '' S)
  have hm_bot : m ≠ ⊥ := let ⟨b, hb⟩ := hS_bdd; ne_of_gt ((EReal.bot_lt_coe b).trans_le
    (le_sInf (by rintro _ ⟨w, hw, rfl⟩; exact EReal.coe_le_coe_iff.2 (hb hw))))
  have hm_top : m ≠ ⊤ := let ⟨w₀, hw₀⟩ := hS_ne; ne_of_lt
    ((sInf_le (s := (((↑) : ℝ → EReal) '' S)) ⟨w₀, hw₀, rfl⟩).trans_lt (EReal.coe_lt_top w₀))
  refine le_antisymm ?_
    (le_sInf (by rintro _ ⟨w, hw, rfl⟩; exact EReal.coe_le_coe_iff.2 (csInf_le hS_bdd hw)))
  change m ≤ (sInf S : ℝ); rw [← EReal.coe_toReal hm_top hm_bot, EReal.coe_le_coe_iff]
  exact le_csInf hS_ne fun w hw ↦ EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hm_top hm_bot).symm ▸
    sInf_le (s := (((↑) : ℝ → EReal) '' S)) ⟨w, hw, rfl⟩)

/-- Saddle-point value equality in `ℝ` (for `r ≥ 0`):
$\Phi_*(r) = \frac{1}{2} \sup_{x, y \in \mathcal{X}} \inf_{\phi \in \mathcal{F}, \alpha > 0}
  \Phi_r(x, y; \phi, \alpha)$. -/
theorem phiStar_eq_half_sSup_sInf (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳)
    (hA : Set.MapsTo A 𝒳 ℳ) {r : ℝ} (hr : 0 ≤ r) :
    phiStar P 𝒳 g A p ℱ r = (1 / 2 : ℝ) *
      sSup ((fun xy : E × E ↦
        sInf ((fun φα : ℱ × ℝ ↦ phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2) ''
          (Set.univ ×ˢ Set.Ioi 0))) '' (𝒳 ×ˢ 𝒳)) := by
  have hm := sSup_sInf_ereal_phiObj_eq_two_mul_phiStar (g := g) hGP h𝒳_ne h𝒳_comp h𝒳_conv hA hr
  let innerR : E × E → ℝ := fun xy ↦
    sInf ((fun φα : ℱ × ℝ ↦ phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2) '' (Set.univ ×ˢ Set.Ioi 0))
  let innerE : E × E → EReal := fun xy ↦
    sInf ((fun φα : ℱ × ℝ ↦ (phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2 : EReal)) ''
      (Set.univ ×ˢ Set.Ioi 0))
  have hmem_le : ∀ z ∈ innerR '' (𝒳 ×ˢ 𝒳), z ≤ 2 * phiStar P 𝒳 g A p ℱ r := by
    rintro _ ⟨xy, hxy, rfl⟩
    by_cases hbdd : BddBelow
        ((fun φα : ℱ × ℝ ↦ phiObj P g A p r xy.1 xy.2 φα.1.1 φα.2) '' (Set.univ ×ˢ Set.Ioi 0))
    · refine EReal.coe_le_coe_iff.1 ((le_sInf ?_).trans
        (by rw [← hm]; exact le_sSup ⟨xy, hxy, rfl⟩))
      rintro _ ⟨φα, hφα, rfl⟩; exact EReal.coe_le_coe_iff.2 (csInf_le hbdd ⟨φα, hφα, rfl⟩)
    · rw [show innerR xy = 0 from Real.sInf_of_not_bddBelow hbdd]
      linarith [phiStar_nonneg (g := g) hGP h𝒳_ne h𝒳_comp hA hr]
  have hle_rhs : sSup (innerR '' (𝒳 ×ˢ 𝒳)) ≤ 2 * phiStar P 𝒳 g A p ℱ r :=
    csSup_le ((h𝒳_ne.prod h𝒳_ne).image _) hmem_le
  have hbdd_above : BddAbove (innerR '' (𝒳 ×ˢ 𝒳)) := ⟨2 * phiStar P 𝒳 g A p ℱ r, hmem_le⟩
  have hrhs_le : 2 * phiStar P 𝒳 g A p ℱ r ≤ sSup (innerR '' (𝒳 ×ˢ 𝒳)) := by
    rcases (phiStar_nonneg (g := g) hGP h𝒳_ne h𝒳_comp hA hr).eq_or_lt with h0 | _
    · obtain ⟨x₀, hx₀⟩ := h𝒳_ne
      have hdiag_le : 0 ≤ innerR (x₀, x₀) := le_csInf ⟨_, ⟨(0, 1), ⟨trivial, zero_lt_one⟩, rfl⟩⟩
        (by rintro _ ⟨φα, hφα, rfl⟩; exact (mul_nonneg (mul_nonneg zero_le_two hφα.2.le) hr).trans
              (two_mul_alpha_mul_r_le_phiObj_diag (g := g) hGP (hA hx₀) φα.1.2 hφα.2.le r))
      linarith [le_csSup hbdd_above ⟨(x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩]
    · refine le_of_forall_lt fun t ht ↦ ?_; obtain ⟨t', htt', ht'lt⟩ := exists_between ht
      obtain ⟨_, ⟨xy, hxy, rfl⟩, hlt_xy⟩ := lt_sSup_iff.1 (hm ▸ EReal.coe_lt_coe_iff.2 ht'lt)
      have hle_t : t' ≤ innerR xy := le_csInf ⟨_, ⟨(0, 1), ⟨trivial, zero_lt_one⟩, rfl⟩⟩
        (by rintro _ ⟨φα, hφα, rfl⟩
            exact EReal.coe_le_coe_iff.1 (hlt_xy.le.trans (sInf_le ⟨φα, hφα, rfl⟩)))
      exact htt'.trans_le (hle_t.trans (le_csSup hbdd_above ⟨xy, hxy, rfl⟩))
  linarith [le_antisymm hrhs_le hle_rhs]

end Regularity

end PhiProperties

/-! ### Cauchy–Schwarz rigidity and coercivity modulo $P$-a.e. constants -/

section RigidityAndCoercivity

section ShiftInvariance

variable {Ω E M : Type*} [MeasurableSpace Ω] [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ] {A : E →ᵃ[ℝ] M}

/-- The submodule of estimators in `ℱ` that are `P`-almost-everywhere constant. -/
def aeConstSubmodule (P : Measure Ω) (ℱ : Submodule ℝ (Ω → ℝ)) : Submodule ℝ ℱ where
  carrier := {ψ : ℱ | ∃ c : ℝ, (ψ : Ω → ℝ) =ᵐ[P] Function.const Ω c}
  zero_mem' := ⟨0, Filter.EventuallyEq.rfl⟩
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨c₁ + c₂, by filter_upwards [h₁, h₂] with ω h1 h2; simp [h1, h2]⟩
  smul_mem' := by rintro a ψ ⟨c, h⟩; exact ⟨a * c, by filter_upwards [h] with ω hω; simp [hω]⟩

/-- Membership characterization of `aeConstSubmodule P ℱ`. -/
@[simp, grind =]
theorem mem_aeConstSubmodule_iff {P : Measure Ω} {ℱ : Submodule ℝ (Ω → ℝ)} {ψ : ℱ} :
    ψ ∈ aeConstSubmodule P ℱ ↔ ∃ c : ℝ, (ψ : Ω → ℝ) =ᵐ[P] Function.const Ω c := Iff.rfl

/-- Definitional characterization of the carrier of `aeConstSubmodule P ℱ`. -/
theorem aeConstSubmodule_def (P : Measure Ω) (ℱ : Submodule ℝ (Ω → ℝ)) :
    (aeConstSubmodule P ℱ : Set ℱ) =
      {ψ : ℱ | ∃ c : ℝ, (ψ : Ω → ℝ) =ᵐ[P] Function.const Ω c} := by
  ext ψ; exact mem_aeConstSubmodule_iff

/-- Invariance of `thetaObj` under adding any `ψ ∈ aeConstSubmodule P ℱ`. -/
theorem thetaObj_add_aeConst (hGP : IsGoodPair P ℳ p ℱ) {x y : E}
    (hx : A x ∈ ℳ) (hy : A y ∈ ℳ) {φ : Ω → ℝ} (hφ : φ ∈ ℱ) {ψ : ℱ}
    (hψ : ψ ∈ aeConstSubmodule P ℱ) :
    thetaObj P p A x y (φ + ψ.1) = thetaObj P p A x y φ := by
  obtain ⟨c, hc⟩ := mem_aeConstSubmodule_iff.1 hψ
  have hneg : (-(φ + ψ.1)) =ᵐ[P] fun ω ↦ (-φ) ω + (-c) := by
    filter_upwards [hc] with ω hω
    change -(φ ω + ψ.1 ω) = -φ ω + -c; rw [hω, Function.const_apply]; ring
  have hpos : (φ + ψ.1) =ᵐ[P] fun ω ↦ φ ω + c := by
    filter_upwards [hc] with ω hω; change φ ω + ψ.1 ω = φ ω + c; rw [hω, Function.const_apply]
  rw [thetaObj_def, thetaObj_def, logMgf_congr_ae (A x) hneg, logMgf_congr_ae (A y) hpos,
    hGP.logMgf_add_const (ℱ.neg_mem hφ) hx (-c), hGP.logMgf_add_const hφ hy c]; ring

end ShiftInvariance

section PhiAlphaShiftInvariance

variable {Ω E M : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ] {g : E} {A : E →ᵃ[ℝ] M}

/-- Invariance of `phiAlphaObj` under adding any `ψ ∈ aeConstSubmodule P ℱ`. -/
theorem phiAlphaObj_add_aeConst (hGP : IsGoodPair P ℳ p ℱ) {x y : E}
    (hx : A x ∈ ℳ) (hy : A y ∈ ℳ) (r α : ℝ) {φ : Ω → ℝ} (hφ : φ ∈ ℱ) {ψ : ℱ}
    (hψ : ψ ∈ aeConstSubmodule P ℱ) :
    phiAlphaObj P g A p r α x y (φ + ψ.1) = phiAlphaObj P g A p r α x y φ := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · rw [phiAlphaObj_eq_add_thetaObj, phiAlphaObj_eq_add_thetaObj]
    have hsum : (fun ω ↦ (φ + ψ.1) ω / α) = (fun ω ↦ φ ω / α) + (α⁻¹ • ψ).1 := by
      ext ω; change (φ ω + ψ.1 ω) / α = φ ω / α + α⁻¹ * ψ.1 ω
      rw [add_div, div_eq_inv_mul, div_eq_inv_mul]
    rw [hsum, thetaObj_add_aeConst hGP hx hy (div_mem_submodule hφ α)
      ((aeConstSubmodule P ℱ).smul_mem α⁻¹ hψ)]

end PhiAlphaShiftInvariance

section Rigidity

variable {Ω E M : Type*} [MeasurableSpace Ω] [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ] {A : E →ᵃ[ℝ] M}

/-- Cauchy–Schwarz equality characterization: `thetaObj P p A x y φ` equals its minimum
`2 * Real.log (hellingerAffinity P p (A x) (A y))` if and only if `φ` agrees `P`-almost
everywhere with `halfLogRatio p (A x) (A y) + s` for some constant `s : ℝ`. -/
theorem thetaObj_eq_two_mul_log_hellingerAffinity_iff (hGP : IsGoodPair P ℳ p ℱ)
    {x y : E} (hx : A x ∈ ℳ) (hy : A y ∈ ℳ) {φ : Ω → ℝ} (hφ : φ ∈ ℱ) :
    thetaObj P p A x y φ = 2 * Real.log (hellingerAffinity P p (A x) (A y)) ↔
      ∃ s : ℝ, φ =ᵐ[P] fun ω ↦ halfLogRatio p (A x) (A y) ω + s := by
  constructor
  · intro heq
    let u : Ω → ℝ := fun ω ↦ Real.exp (-φ ω / 2) * √(p (A x) ω)
    let v : Ω → ℝ := fun ω ↦ Real.exp (φ ω / 2) * √(p (A y) ω)
    have hu_sq : (fun ω ↦ u ω ^ 2) = fun ω ↦ Real.exp ((-φ) ω) * p (A x) ω := by
      ext ω; dsimp [u]; rw [mul_pow, Real.sq_sqrt (hGP.density_pos _ hx ω).le, ← Real.exp_nat_mul]
      congr 2; simp; ring
    have hv_sq : (fun ω ↦ v ω ^ 2) = fun ω ↦ Real.exp (φ ω) * p (A y) ω := by
      ext ω; dsimp [v]; rw [mul_pow, Real.sq_sqrt (hGP.density_pos _ hy ω).le, ← Real.exp_nat_mul]
      congr 2; simp; ring
    have huv : (fun ω ↦ u ω * v ω) = fun ω ↦ √(p (A x) ω * p (A y) ω) := by
      ext ω; dsimp [u, v]; rw [mul_mul_mul_comm, ← Real.exp_add, show -φ ω / 2 + φ ω / 2 = 0 by
        ring, Real.exp_zero, one_mul, ← Real.sqrt_mul (hGP.density_pos _ hx ω).le]
    have hu_int := hu_sq ▸ hGP.integrable_exp_mul (-φ) (ℱ.neg_mem hφ) (A x) hx
    have hv_int := hv_sq ▸ hGP.integrable_exp_mul φ hφ (A y) hy
    have huv_int := huv ▸ integrable_sqrt_mul_of_isProbabilityDensity
      (hGP.isProbabilityDensity _ hx) (hGP.isProbabilityDensity _ hy)
    let Ia : ℝ := ∫ ω, u ω ^ 2 ∂P; let Ib : ℝ := ∫ ω, v ω ^ 2 ∂P
    have hIa_pos : 0 < Ia := by
      dsimp [Ia]; rw [hu_sq]; exact hGP.integral_exp_mul_pos (ℱ.neg_mem hφ) hx
    have hIb_pos : 0 < Ib := by dsimp [Ib]; rw [hv_sq]; exact hGP.integral_exp_mul_pos hφ hy
    have haff_pos := hGP.hellingerAffinity_pos hx hy
    have hlog_prod : Real.log (Ia * Ib) = Real.log (hellingerAffinity P p (A x) (A y) ^ 2) := by
      rw [Real.log_mul hIa_pos.ne' hIb_pos.ne', Real.log_pow, thetaObj_def, logMgf_def, logMgf_def]
        at *
      · dsimp [Ia, Ib]; rw [hu_sq, hv_sq]; simpa [Nat.cast_ofNat] using heq
    have hsqrt_eq : √Ia * √Ib = ∫ ω, u ω * v ω ∂P := by
      have hprod : Ia * Ib = hellingerAffinity P p (A x) (A y) ^ 2 := by
        rw [← Real.exp_log (mul_pos hIa_pos hIb_pos), hlog_prod,
          Real.exp_log (sq_pos_of_pos haff_pos)]
      rw [← Real.sqrt_mul hIa_pos.le, hprod, Real.sqrt_sq haff_pos.le, hellingerAffinity_def, ← huv]
    let w : Ω → ℝ := fun ω ↦ (u ω / √Ia - v ω / √Ib) ^ 2
    have hw_eq : w = fun ω ↦ u ω ^ 2 / Ia - (2 / (√Ia * √Ib)) * (u ω * v ω) + v ω ^ 2 / Ib := by
      ext ω; dsimp [w]
      rw [sub_sq, div_pow, div_pow, Real.sq_sqrt hIa_pos.le, Real.sq_sqrt hIb_pos.le]; ring
    have hw_int : Integrable w P := by
      rw [hw_eq]; exact ((hu_int.div_const Ia).sub (huv_int.const_mul _)).add (hv_int.div_const Ib)
    have hw_zero : ∫ ω, w ω ∂P = 0 := by
      have hint : ∫ ω, w ω ∂P = (∫ ω, u ω ^ 2 / Ia ∂P) -
          (∫ ω, (2 / (√Ia * √Ib)) * (u ω * v ω) ∂P) + ∫ ω, v ω ^ 2 / Ib ∂P := by
        rw [hw_eq]; exact (integral_add ((hu_int.div_const Ia).sub (huv_int.const_mul _))
          (hv_int.div_const Ib)).trans
          (congrArg (· + _) (integral_sub (hu_int.div_const Ia) (huv_int.const_mul _)))
      rw [hint, integral_div, integral_div, integral_const_mul]
      change Ia / Ia - 2 / (√Ia * √Ib) * (∫ ω, u ω * v ω ∂P) + Ib / Ib = 0
      rw [← hsqrt_eq, div_self hIa_pos.ne', div_self hIb_pos.ne',
        div_mul_cancel₀ _ (mul_pos (Real.sqrt_pos.2 hIa_pos) (Real.sqrt_pos.2 hIb_pos)).ne']; ring
    have hae_w := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hw_int).1 hw_zero
    refine ⟨Real.log (√Ib / √Ia), ?_⟩; filter_upwards [hae_w] with ω hω
    have huv_div : u ω / √Ia = v ω / √Ib := sub_eq_zero.1 (sq_eq_zero_iff.1 hω)
    have hexp_eq : Real.exp (φ ω) = √(p (A x) ω / p (A y) ω) * (√Ib / √Ia) := by
      have hA_pos := Real.sqrt_pos.2 hIa_pos; have hB_pos := Real.sqrt_pos.2 hIb_pos
      dsimp [u, v] at huv_div
      have hcross : Real.exp (φ ω / 2) * √(p (A y) ω) * √Ia =
          Real.exp (-(φ ω / 2)) * √(p (A x) ω) * √Ib := by
        have hm := congrArg (· * (√Ia * √Ib)) huv_div
        field_simp [hA_pos.ne', hB_pos.ne'] at hm; linarith
      rw [show φ ω = φ ω / 2 - (-φ ω / 2) by ring, Real.exp_sub,
        Real.sqrt_div (hGP.density_pos _ hx ω).le]
      field_simp [(Real.sqrt_pos.2 (hGP.density_pos _ hy ω)).ne', hA_pos.ne',
        (Real.exp_pos (-φ ω / 2)).ne']; exact hcross
    have hlog := congrArg Real.log hexp_eq
    have hdiv_pos := div_pos (hGP.density_pos _ hx ω) (hGP.density_pos _ hy ω)
    have hratio_pos := div_pos (Real.sqrt_pos.2 hIb_pos) (Real.sqrt_pos.2 hIa_pos)
    rw [Real.log_exp] at hlog; rw [Real.log_mul (Real.sqrt_pos.2 hdiv_pos).ne' hratio_pos.ne',
      Real.log_sqrt hdiv_pos.le] at hlog; rw [halfLogRatio_def]; linarith
  · rintro ⟨s, hs⟩
    rw [thetaObj_def, logMgf_congr_ae (A x) hs.neg, logMgf_congr_ae (A y) hs]
    have hneg_eq : (-(fun ω ↦ halfLogRatio p (A x) (A y) ω + s)) =
        fun ω ↦ (-halfLogRatio p (A x) (A y)) ω + (-s) := by ext ω; simp [Pi.neg_apply]; ring
    rw [hneg_eq, hGP.logMgf_add_const (ℱ.neg_mem (hGP.halfLogRatio_mem hx hy)) hx (-s),
      hGP.logMgf_add_const (hGP.halfLogRatio_mem hx hy) hy s,
      logMgf_neg_halfLogRatio (hGP.density_pos _ hx) (hGP.density_pos _ hy),
      logMgf_halfLogRatio (hGP.density_pos _ hx) (hGP.density_pos _ hy)]; ring

end Rigidity

section Coercivity

private lemma absolutelyContinuous_densityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ ω, 0 < f ω) :
    P ≪ densityMeasure P f := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hQS ↦ ?_
  rw [densityMeasure_apply hS, setLIntegral_eq_zero_iff hS hf_meas.ennreal_ofReal] at hQS
  exact measure_mono_null (show S ⊆ {ω | ¬ (ω ∈ S → ENNReal.ofReal (f ω) = 0)} from
    fun ω hω h ↦ (ENNReal.ofReal_pos.2 (hf_pos ω)).ne' (h hω)) (ae_iff.1 hQS)

private lemma exists_two_levels_pos_measure {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {f : Ω → ℝ} (hnot : ¬ ∃ c : ℝ, f =ᵐ[Q] Function.const Ω c) :
    ∃ a b : ℝ, a < b ∧ 0 < Q {ω | f ω ≤ a} ∧ 0 < Q {ω | b ≤ f ω} := by
  by_contra! hcontra
  let A : Set ℝ := {a : ℝ | 0 < Q {ω | f ω ≤ a}}; let B : Set ℝ := {b : ℝ | 0 < Q {ω | b ≤ f ω}}
  have hA_ne : A.Nonempty := by
    by_contra hAe; have hQ0 : Q Set.univ = 0 := (show (Set.univ : Set Ω) =
      ⋃ n : ℕ, {ω | f ω ≤ (n : ℝ)} from by ext ω; simpa using exists_nat_ge (f ω)) ▸
      measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (not_lt.1 fun h ↦ hAe ⟨n, h⟩)
    simp at hQ0
  have hB_ne : B.Nonempty := by
    by_contra hBe; have hQ0 : Q Set.univ = 0 := (show (Set.univ : Set Ω) =
      ⋃ n : ℕ, {ω | -(n : ℝ) ≤ f ω} from by ext ω; simpa [neg_le] using exists_nat_ge (-f ω)) ▸
      measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (not_lt.1 fun h ↦ hBe ⟨-(n : ℝ), h⟩)
    simp at hQ0
  have hA_bdd : BddBelow A := let ⟨b₀, _⟩ := hB_ne
    ⟨b₀, fun a ha ↦ by by_contra hlt; exact (hcontra a b₀ (not_le.1 hlt) ha).not_gt ‹_›⟩
  let c : ℝ := sInf A
  have hlt_null : Q {ω | f ω < c} = 0 := by
    have hsub : {ω | f ω < c} = ⋃ n : ℕ, {ω | f ω ≤ c - 1 / ((n : ℝ) + 1)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hlt ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt); ⟨n, by linarith⟩,
        fun ⟨n, hn⟩ ↦ ?_⟩
      linarith [div_pos (one_pos : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < n + 1)]
    exact hsub ▸ measure_iUnion_null fun n ↦
      nonpos_iff_eq_zero.1 (not_lt.1 (notMem_of_lt_csInf (sub_lt_self c (by positivity)) hA_bdd))
  have hgt_null : Q {ω | c < f ω} = 0 := by
    have hsub : {ω | c < f ω} = ⋃ n : ℕ, {ω | c + 1 / ((n : ℝ) + 1) ≤ f ω} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hlt ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt); ⟨n, by linarith⟩,
        fun ⟨n, hn⟩ ↦ ?_⟩
      linarith [div_pos (one_pos : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < n + 1)]
    refine hsub ▸ measure_iUnion_null fun n ↦ ?_
    obtain ⟨a, ha, ha_lt⟩ := exists_lt_of_csInf_lt hA_ne
      (lt_add_of_pos_right c (div_pos one_pos (by positivity : (0 : ℝ) < n + 1)))
    exact nonpos_iff_eq_zero.1 (hcontra a (c + 1 / ((n : ℝ) + 1)) ha_lt ha)
  refine hnot ⟨c, ?_⟩; rw [Filter.EventuallyEq, ae_iff]
  exact (show {ω | ¬ f ω = Function.const Ω c ω} = {ω | f ω < c} ∪ {ω | c < f ω} from
    by ext ω; exact ne_iff_lt_or_gt) ▸ measure_union_null hlt_null hgt_null

private lemma add_log_densityMeasure_le_logMgf {Ω M : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
    {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ] (hGP : IsGoodPair P ℳ p ℱ)
    {μ : M} (hμ : μ ∈ ℳ) {ψ : Ω → ℝ} (hψ : ψ ∈ ℱ) {S : Set Ω} (hS : MeasurableSet S)
    {k : ℝ} (hk : ∀ ω ∈ S, k ≤ ψ ω) (hpos : 0 < (densityMeasure P (p μ)).real S) :
    k + Real.log ((densityMeasure P (p μ)).real S) ≤ logMgf P p ψ μ := by
  rw [logMgf_def, ← Real.log_exp k, ← Real.log_mul (Real.exp_pos k).ne' hpos.ne']
  refine Real.log_le_log (mul_pos (Real.exp_pos k) hpos) ?_
  rw [show Real.exp k * (densityMeasure P (p μ)).real S = ∫ ω in S, Real.exp k * p μ ω ∂P by
    rw [integral_const_mul, (hGP.isProbabilityDensity _ hμ).real_densityMeasure_apply hS]]
  have hint := hGP.integrable_exp_mul ψ hψ μ hμ
  exact (setIntegral_mono_on
    ((hGP.isProbabilityDensity _ hμ).integrable.const_mul (Real.exp k)).integrableOn
    hint.integrableOn hS fun ω hω ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hk ω hω)) (hGP.density_pos _ hμ ω).le).trans
    (setIntegral_le_integral hint (Filter.Eventually.of_forall fun ω ↦
      mul_nonneg (Real.exp_pos _).le (hGP.density_pos _ hμ ω).le))

private lemma exists_pos_thetaObj_gt_one {Ω E M : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
    {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ] {A : E →ᵃ[ℝ] M}
    (hGP : IsGoodPair P ℳ p ℱ) {ℱ₀ : Submodule ℝ ℱ}
    (hcompl : IsCompl (aeConstSubmodule P ℱ) ℱ₀) {x y : E} (hx : A x ∈ ℳ) (hy : A y ∈ ℳ)
    {η : ℱ₀} (hη : η ≠ 0) : ∃ t : ℝ, 0 < t ∧ 1 < thetaObj P p A x y (t • η.1.1) := by
  have hnot_const : ¬ ∃ c : ℝ, (η.1.1 : Ω → ℝ) =ᵐ[P] Function.const Ω c := fun hc ↦ by
    have hb : η.1 ∈ aeConstSubmodule P ℱ ⊓ ℱ₀ := ⟨mem_aeConstSubmodule_iff.2 hc, η.2⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hb; exact hη (Subtype.ext hb)
  let Qx := densityMeasure P (p (A x)); let Qy := densityMeasure P (p (A y))
  have hQx_prob := (hGP.isProbabilityDensity _ hx).isProbabilityMeasure
  have hQy_prob := (hGP.isProbabilityDensity _ hy).isProbabilityMeasure
  have hP_ac_Qx := absolutelyContinuous_densityMeasure (P := P)
    (hGP.isProbabilityDensity _ hx).measurable (hGP.density_pos _ hx)
  have hP_ac_Qy := absolutelyContinuous_densityMeasure (P := P)
    (hGP.isProbabilityDensity _ hy).measurable (hGP.density_pos _ hy)
  obtain ⟨a, b, hab, ha_pos, hb_pos⟩ := exists_two_levels_pos_measure (Q := Qx) (f := η.1.1)
    fun ⟨c, hc⟩ ↦ hnot_const ⟨c, hP_ac_Qx.ae_eq hc⟩
  let S₁ : Set Ω := {ω | η.1.1 ω ≤ a}; let S₂ : Set Ω := {ω | b ≤ η.1.1 ω}
  have hS₁ : MeasurableSet S₁ := measurableSet_le (hGP.measurable_mem η.1.1 η.1.2) measurable_const
  have hS₂ : MeasurableSet S₂ := measurableSet_le measurable_const (hGP.measurable_mem η.1.1 η.1.2)
  have hQy_S₂_pos : 0 < Qy S₂ := by
    by_contra! h0
    exact hb_pos.ne' (densityMeasure_absolutelyContinuous P _ (hP_ac_Qy (nonpos_iff_eq_zero.1 h0)))
  have hQx_rpos : 0 < Qx.real S₁ := ENNReal.toReal_pos ha_pos.ne' (measure_ne_top Qx S₁)
  have hQy_rpos : 0 < Qy.real S₂ := ENNReal.toReal_pos hQy_S₂_pos.ne' (measure_ne_top Qy S₂)
  let C : ℝ := Real.log (Qx.real S₁) + Real.log (Qy.real S₂)
  obtain ⟨t, ht_pos, ht_gt⟩ : ∃ t : ℝ, 0 < t ∧ 1 < t * (b - a) + C :=
    ⟨(|C| + 2) / (b - a), div_pos (by positivity) (sub_pos.2 hab), by
      rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne']; linarith [neg_abs_le C]⟩
  refine ⟨t, ht_pos, ht_gt.trans_le ?_⟩
  have hlb₁ := add_log_densityMeasure_le_logMgf hGP hx (ℱ.neg_mem (ℱ.smul_mem t η.1.2)) hS₁
    (k := -t * a) (fun ω hω ↦ by
      change -t * a ≤ -(t * η.1.1 ω); nlinarith [show η.1.1 ω ≤ a from hω]) hQx_rpos
  have hlb₂ := add_log_densityMeasure_le_logMgf hGP hy (ℱ.smul_mem t η.1.2) hS₂ (k := t * b)
    (fun ω hω ↦ by change t * b ≤ t * η.1.1 ω; nlinarith [show b ≤ η.1.1 ω from hω]) hQy_rpos
  rw [thetaObj_def]; dsimp [C]; linarith

private lemma tendsto_cocompact_of_convex_ray {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hcont : Continuous h) (hconv : ConvexOn ℝ Set.univ h) (h0 : h 0 = 0)
    (hray : ∀ u ∈ Metric.sphere (0 : Fin d → ℝ) 1, ∃ t : ℝ, 0 < t ∧ 1 < h (t • u)) :
    Filter.Tendsto h (Filter.cocompact (Fin d → ℝ)) Filter.atTop := by
  by_cases hd : d = 0
  · subst hd; rw [Filter.cocompact_eq_bot]; exact Filter.tendsto_bot
  have hopen : ∀ u ∈ Metric.sphere (0 : Fin d → ℝ) 1, ∃ t : ℝ, 0 < t ∧
      ∃ U : Set (Fin d → ℝ), IsOpen U ∧ u ∈ U ∧ ∀ v ∈ U, 1 < h (t • v) := fun u hu ↦
    let ⟨t, ht, htu⟩ := hray u hu
    ⟨t, ht, (fun v ↦ h (t • v)) ⁻¹' Set.Ioi 1,
      isOpen_Ioi.preimage (hcont.comp (continuous_const_smul t)), htu, fun _ hv ↦ hv⟩
  choose t_of ht_of U_of hU_open huU hU_gt using fun u (hu : u ∈ Metric.sphere (0 : Fin d → ℝ) 1) ↦
    hopen u hu
  obtain ⟨F, hF_cov⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).elim_finite_subcover
    (fun u : Metric.sphere (0 : Fin d → ℝ) 1 ↦ U_of u.1 u.2)
    (fun u ↦ hU_open u.1 u.2) fun u hu ↦ Set.mem_iUnion.2 ⟨⟨u, hu⟩, huU u hu⟩
  let R : ℝ := if hF : F.Nonempty then max 1 (F.sup' hF fun u ↦ t_of u.1 u.2) else 1
  have hR_pos : 0 < R := by
    dsimp [R]; split_ifs <;> [exact lt_of_lt_of_le zero_lt_one (le_max_left _ _); exact zero_lt_one]
  have hR_sph : ∀ v ∈ Metric.sphere (0 : Fin d → ℝ) 1, 1 < h (R • v) := by
    intro v hv; obtain ⟨u, huF, hvU⟩ := Set.mem_iUnion₂.1 (hF_cov hv)
    have ht_le_R : t_of u.1 u.2 ≤ R := by
      simp only [R, show F.Nonempty from ⟨u, huF⟩, ↓reduceDIte]
      exact (Finset.le_sup' (fun u ↦ t_of u.1 u.2) huF).trans (le_max_right _ _)
    let lam : ℝ := t_of u.1 u.2 / R
    have hlam_nn : 0 ≤ lam := div_nonneg (ht_of u.1 u.2).le hR_pos.le
    have hlam_le : lam ≤ 1 := div_le_one_of_le₀ ht_le_R hR_pos.le
    have hc := hconv.2 (x := R • v) trivial (y := 0) trivial hlam_nn (sub_nonneg.2 hlam_le)
      (add_sub_cancel _ _)
    rw [show lam • (R • v) + (1 - lam) • 0 = t_of u.1 u.2 • v by
        rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hR_pos.ne'],
      h0, smul_zero, add_zero] at hc
    have hmul := (hU_gt u.1 u.2 v hvU).trans_le hc; rw [smul_eq_mul] at hmul
    by_contra! hle
    have : lam * h (R • v) ≤ 1 := by
      rcases le_or_gt (h (R • v)) 0 with hneg | hpos
      · exact (mul_nonpos_of_nonneg_of_nonpos hlam_nn hneg).trans zero_le_one
      · exact (mul_le_of_le_one_left hpos.le hlam_le).trans hle
    linarith
  have hnorm_tendsto : Filter.Tendsto (fun w : Fin d → ℝ ↦ ‖w‖ / R)
      (Filter.cocompact (Fin d → ℝ)) Filter.atTop := by
    have hdist := tendsto_dist_right_cocompact_atTop (0 : Fin d → ℝ)
    simp only [dist_zero_right] at hdist; exact hdist.atTop_div_const hR_pos
  refine Filter.tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [Filter.tendsto_atTop.1 hnorm_tendsto (max b 1)] with w hw
  have hRw : R ≤ ‖w‖ := (one_le_div hR_pos).1 ((le_max_right b 1).trans hw)
  have hw_pos : 0 < ‖w‖ := hR_pos.trans_le hRw
  let v : Fin d → ℝ := ‖w‖⁻¹ • w
  have hv_mem : v ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hw_pos.le,
      inv_mul_cancel₀ hw_pos.ne']
  have hc := hconv.2 (x := w) trivial (y := 0) trivial (div_nonneg hR_pos.le hw_pos.le)
    (sub_nonneg.2 (div_le_one_of_le₀ hRw hw_pos.le)) (add_sub_cancel _ _)
  rw [show (R / ‖w‖) • w + (1 - R / ‖w‖) • 0 = R • v by
      dsimp [v]; rw [smul_zero, add_zero, smul_smul, div_eq_mul_inv],
    h0, smul_zero, add_zero] at hc
  have hlt := (hR_sph v hv_mem).trans_le hc
  rw [smul_eq_mul, div_mul_eq_mul_div, one_lt_div hw_pos] at hlt
  exact ((le_max_left b 1).trans hw).trans ((div_lt_iff₀ hR_pos).2 (by linarith)).le

/-- Coercivity of `thetaObj P p A x y` on any linear complement `ℱ₀` of
`aeConstSubmodule P ℱ` in `ℱ`. -/
theorem tendsto_thetaObj_cocompact_of_isCompl {Ω E M : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
    {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ] {A : E →ᵃ[ℝ] M}
    (hGP : IsGoodPair P ℳ p ℱ) {ℱ₀ : Submodule ℝ ℱ}
    (hcompl : IsCompl (aeConstSubmodule P ℱ) ℱ₀) {x y : E} (hx : A x ∈ ℳ) (hy : A y ∈ ℳ) :
    Filter.Tendsto (fun ψ : ℱ₀ ↦ thetaObj P p A x y ψ.1.1) (Filter.cocompact ℱ₀) Filter.atTop := by
  let e : ℱ₀ ≃L[ℝ] (Fin (Module.finrank ℝ ℱ₀) → ℝ) := (Module.finBasis ℝ ℱ₀).equivFunL
  let h : (Fin (Module.finrank ℝ ℱ₀) → ℝ) → ℝ := fun v ↦ thetaObj P p A x y (e.symm v).1.1
  have hcont_theta : Continuous (fun φ : ℱ ↦ thetaObj P p A x y φ.1) :=
    (((hGP.continuous_logMgf_subspace hx).comp continuous_neg).add
      (hGP.continuous_logMgf_subspace hy)).congr fun φ ↦ by simp [thetaObj_def]
  have hconv_theta : ConvexOn ℝ Set.univ (fun φ : ℱ ↦ thetaObj P p A x y φ.1) :=
    ((((hGP.convexOn_logMgf_subspace hx).comp_linearMap (-LinearMap.id : ℱ →ₗ[ℝ] ℱ)).congr
      fun _ _ ↦ rfl).add (hGP.convexOn_logMgf_subspace hy)).congr
      fun φ _ ↦ by simp [thetaObj_def]
  have h0 : h 0 = 0 := by
    dsimp [h]; simp only [map_zero, ZeroMemClass.coe_zero]
    exact thetaObj_zero_of_isProbabilityDensity
      (hGP.isProbabilityDensity _ hx) (hGP.isProbabilityDensity _ hy)
  have hray : ∀ u ∈ Metric.sphere (0 : Fin (Module.finrank ℝ ℱ₀) → ℝ) 1,
      ∃ t : ℝ, 0 < t ∧ 1 < h (t • u) := fun u hu ↦ by
    have hη_ne : e.symm u ≠ 0 := fun h0η ↦ by
      have : u = 0 := e.symm.injective (h0η.trans (map_zero _).symm)
      rw [this, Metric.mem_sphere, dist_self] at hu; norm_num at hu
    obtain ⟨t, ht, hgt⟩ := exists_pos_thetaObj_gt_one hGP hcompl hx hy hη_ne
    exact ⟨t, ht, by dsimp [h]; rwa [map_smul]⟩
  have htend := tendsto_cocompact_of_convex_ray
    (hcont_theta.comp (continuous_subtype_val.comp e.symm.continuous))
    ((hconv_theta.comp_linearMap (ℱ₀.subtype.comp e.symm.toLinearMap)).congr fun _ _ ↦ rfl) h0 hray
  have hcomp : (fun ψ : ℱ₀ ↦ thetaObj P p A x y ψ.1.1) = h ∘ e.toHomeomorph := by ext ψ; simp [h]
  rw [hcomp]; exact htend.comp (by rw [← e.toHomeomorph.map_cocompact]; exact Filter.tendsto_map)

/-- Coercivity of `phiAlphaObj P g A p r α x y` on any linear complement `ℱ₀` of
`aeConstSubmodule P ℱ` in `ℱ` for `0 < α`. -/
theorem tendsto_phiAlphaObj_cocompact_of_isCompl {Ω E M : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
    {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ] {g : E} {A : E →ᵃ[ℝ] M}
    (hGP : IsGoodPair P ℳ p ℱ) {ℱ₀ : Submodule ℝ ℱ}
    (hcompl : IsCompl (aeConstSubmodule P ℱ) ℱ₀) {x y : E} (hx : A x ∈ ℳ) (hy : A y ∈ ℳ)
    (r : ℝ) {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun ψ : ℱ₀ ↦ phiAlphaObj P g A p r α x y ψ.1.1)
      (Filter.cocompact ℱ₀) Filter.atTop := by
  let S : ℱ₀ ≃ₜ ℱ₀ :=
    { toFun := fun ψ ↦ α⁻¹ • ψ, invFun := fun ψ ↦ α • ψ
      left_inv := fun ψ ↦ smul_inv_smul₀ hα.ne' ψ, right_inv := fun ψ ↦ inv_smul_smul₀ hα.ne' ψ
      continuous_toFun := continuous_const_smul α⁻¹, continuous_invFun := continuous_const_smul α }
  have htendS := (tendsto_thetaObj_cocompact_of_isCompl hGP hcompl hx hy).comp
    (Filter.tendsto_map.mono_right S.map_cocompact.le)
  have hscaled : Filter.Tendsto (fun ψ : ℱ₀ ↦
      ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ + α * thetaObj P p A x y (S ψ).1.1 + 2 * α * r)
      (Filter.cocompact ℱ₀) Filter.atTop :=
    ((tendsto_const_nhds (x := ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ)).add_atTop
      (htendS.const_mul_atTop hα)).atTop_add tendsto_const_nhds
  refine hscaled.congr fun ψ ↦ ?_; rw [phiAlphaObj_eq_add_thetaObj]
  rw [show (S ψ).1.1 = fun ω ↦ ψ.1.1 ω / α by
    ext ω; change α⁻¹ * ψ.1.1 ω = ψ.1.1 ω / α; rw [div_eq_inv_mul]]

private lemma not_tendsto_of_const_subspace {Ω : Type*} (_hne : Nonempty Ω)
    {ℱ : Submodule ℝ (Ω → ℝ)} (hconst : ∀ c : ℝ, Function.const Ω c ∈ ℱ)
    {f : ℱ → ℝ} {c : ℝ} (hf : ∀ s : ℝ, f ⟨Function.const Ω s, hconst s⟩ = c) :
    ¬ Filter.Tendsto f (Filter.cocompact ℱ) Filter.atTop := by
  intro htend
  let L : ℝ →ₗ[ℝ] ℱ :=
    { toFun := fun s ↦ ⟨Function.const Ω s, hconst s⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext; simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext; simp) }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.2 fun _ _ hab ↦ by
    simpa [L] using congrArg (fun φ : ℱ ↦ φ.1 (Classical.arbitrary Ω)) hab
  have htend_R : Filter.Tendsto (fun _ : ℝ ↦ c) (Filter.cocompact ℝ) Filter.atTop :=
    (htend.comp (LinearMap.isClosedEmbedding_of_injective hker).tendsto_cocompact).congr hf
  have hne_bot : (Filter.cocompact ℝ).NeBot := (Filter.atTop_neBot).mono _root_.atTop_le_cocompact
  obtain ⟨_, hcontra⟩ := (Filter.tendsto_atTop.1 htend_R (c + 1)).exists; linarith

/-- Failure of coercivity on the full space `ℱ`: `thetaObj P p A x y` never tends to `atTop`
along `Filter.cocompact ℱ` whenever `A x ∈ ℳ` and `A y ∈ ℳ`. -/
theorem not_tendsto_thetaObj_cocompact {Ω E M : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
    {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ] {A : E →ᵃ[ℝ] M}
    (hGP : IsGoodPair P ℳ p ℱ) {x y : E} (hx : A x ∈ ℳ) (hy : A y ∈ ℳ) :
    ¬ Filter.Tendsto (fun φ : ℱ ↦ thetaObj P p A x y φ.1) (Filter.cocompact ℱ) Filter.atTop := by
  refine not_tendsto_of_const_subspace (hGP.isProbabilityDensity _ hx).nonempty
    hGP.const_mem (c := 0) fun s ↦ ?_
  have h0 := thetaObj_add_aeConst hGP hx hy ℱ.zero_mem (ψ := ⟨_, hGP.const_mem s⟩)
    ⟨s, Filter.EventuallyEq.rfl⟩
  rw [zero_add] at h0; rw [h0, thetaObj_zero_of_isProbabilityDensity
    (hGP.isProbabilityDensity _ hx) (hGP.isProbabilityDensity _ hy)]

/-- Failure of coercivity on the full space `ℱ`: `phiAlphaObj P g A p r α x y` never tends to
`atTop` along `Filter.cocompact ℱ` whenever `A x ∈ ℳ` and `A y ∈ ℳ`. -/
theorem not_tendsto_phiAlphaObj_cocompact {Ω E M : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
    {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ] {g : E} {A : E →ᵃ[ℝ] M}
    (hGP : IsGoodPair P ℳ p ℱ) {x y : E} (hx : A x ∈ ℳ) (hy : A y ∈ ℳ) (r α : ℝ) :
    ¬ Filter.Tendsto (fun φ : ℱ ↦ phiAlphaObj P g A p r α x y φ.1)
      (Filter.cocompact ℱ) Filter.atTop := by
  refine not_tendsto_of_const_subspace (hGP.isProbabilityDensity _ hx).nonempty
    hGP.const_mem (c := ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ + 2 * α * r) fun s ↦ ?_
  have h0 := phiAlphaObj_add_aeConst (g := g) hGP hx hy r α ℱ.zero_mem
    (ψ := ⟨_, hGP.const_mem s⟩) ⟨s, Filter.EventuallyEq.rfl⟩
  rw [zero_add] at h0; rw [h0, phiAlphaObj_def]
  rw [show (fun ω ↦ -(0 : Ω → ℝ) ω / α) = 0 by ext; simp,
    show (fun ω ↦ (0 : Ω → ℝ) ω / α) = 0 by ext; simp,
    logMgf_zero_of_isProbabilityDensity (hGP.isProbabilityDensity _ hx),
    logMgf_zero_of_isProbabilityDensity (hGP.isProbabilityDensity _ hy)]; ring

/-- Explicit specialization of `not_tendsto_thetaObj_cocompact` on `isGoodPair_bernoulli_Ioo`. -/
theorem not_tendsto_thetaObj_cocompact_bernoulli :
    ¬ Filter.Tendsto (fun φ : (⊤ : Submodule ℝ (Bool → ℝ)) ↦
        thetaObj (Measure.count : Measure Bool)
          (fun (μ : ℝ) (b : Bool) ↦ if b then μ else 1 - μ) (AffineMap.id ℝ ℝ)
          (1 / 4 : ℝ) (3 / 4 : ℝ) φ.1)
      (Filter.cocompact (⊤ : Submodule ℝ (Bool → ℝ))) Filter.atTop :=
  not_tendsto_thetaObj_cocompact isGoodPair_bernoulli_Ioo
    (by simp; norm_num) (by simp; norm_num)

/-- Explicit specialization of `not_tendsto_phiAlphaObj_cocompact` on `isGoodPair_bernoulli_Ioo`. -/
theorem not_tendsto_phiAlphaObj_cocompact_bernoulli (r α : ℝ) :
    ¬ Filter.Tendsto (fun φ : (⊤ : Submodule ℝ (Bool → ℝ)) ↦
        phiAlphaObj (Measure.count : Measure Bool) (1 : ℝ) (AffineMap.id ℝ ℝ)
          (fun (μ : ℝ) (b : Bool) ↦ if b then μ else 1 - μ) r α
          (1 / 4 : ℝ) (3 / 4 : ℝ) φ.1)
      (Filter.cocompact (⊤ : Submodule ℝ (Bool → ℝ))) Filter.atTop :=
  not_tendsto_phiAlphaObj_cocompact isGoodPair_bernoulli_Ioo
    (by simp; norm_num) (by simp; norm_num) r α

end Coercivity

end RigidityAndCoercivity

/-! ### Saddle-point existence and canonical choice (Lemma 1) -/

section SaddlePointExistence

variable {Ω E M : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ]
  {𝒳 : Set E} {g : E} {A : E →ᵃ[ℝ] M}

omit [FiniteDimensional ℝ E] in
private lemma isLeast_phiAlphaObj_phi (hGP : IsGoodPair P ℳ p ℱ) {x y : E}
    (hx : A x ∈ ℳ) (hy : A y ∈ ℳ) (r : ℝ) {α : ℝ} (hα : 0 < α) :
    IsLeast ((fun φ : ℱ ↦ phiAlphaObj P g A p r α x y φ.1) '' Set.univ)
      (⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ + 2 * α * Real.log (hellingerAffinity P p (A x) (A y)) + 2 * α * r) := by
  refine ⟨⟨⟨canonicalPhi p A α x y, hGP.canonicalPhi_mem hx hy α⟩, trivial,
    phiAlphaObj_canonicalPhi_self hα.ne' (hGP.density_pos _ hx) (hGP.density_pos _ hy)⟩, ?_⟩
  rintro _ ⟨φ, -, rfl⟩; dsimp only; rw [phiAlphaObj_eq_add_thetaObj, thetaObj_def]
  have hmul := mul_le_mul_of_nonneg_left
    (two_mul_log_hellingerAffinity_le_add_logMgf hGP (div_mem_submodule φ.2 α) hx hy) hα.le
  linarith

/-- Continuity of the reduced Hellinger objective
`(x, y) ↦ ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ + 2 * α * Real.log (hellingerAffinity P p (A x) (A y))`
on `𝒳 ×ˢ 𝒳`. -/
theorem continuousOn_hellingerObj (hGP : IsGoodPair P ℳ p ℱ)
    (hA : Set.MapsTo A 𝒳 ℳ) (α : ℝ) :
    ContinuousOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * α * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) := by
  have h1 : ContinuousOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ) (𝒳 ×ˢ 𝒳) :=
    ((continuous_const.inner (𝕜 := ℝ) continuous_fst).sub
      (continuous_const.inner (𝕜 := ℝ) continuous_snd)).continuousOn
  have h2 : ContinuousOn (fun xy : E × E ↦ Real.log (hellingerAffinity P p (A xy.1) (A xy.2)))
      (𝒳 ×ˢ 𝒳) :=
    hGP.continuousOn_log_hellingerAffinity.comp
      ((A.continuous_of_finiteDimensional.comp continuous_fst).prodMk
        (A.continuous_of_finiteDimensional.comp continuous_snd)).continuousOn
      fun _ hxy ↦ ⟨hA hxy.1, hA hxy.2⟩
  exact (h1.add (continuousOn_const.mul h2)).congr fun _ _ ↦ rfl

/-- Fixed-scale saddle-point existence together with value equality and maximization of the
Hellinger objective at `(xStar, yStar)`. -/
theorem exists_saddle_fixed_alpha (hGP : IsGoodPair P ℳ p ℱ) (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    (r : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ xStar ∈ 𝒳, ∃ yStar ∈ 𝒳, ∃ φStar : ℱ,
      IsSaddlePointOn Set.univ (𝒳 ×ˢ 𝒳)
        (fun (φ : ℱ) (xy : E × E) ↦ phiAlphaObj P g A p r α xy.1 xy.2 φ.1)
        φStar (xStar, yStar) ∧
      phiBarObj P 𝒳 g A p r φStar.1 α =
        ⟪g, xStar⟫_ℝ - ⟪g, yStar⟫_ℝ +
          2 * α * Real.log (hellingerAffinity P p (A xStar) (A yStar)) + 2 * α * r ∧
      IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
          2 * α * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (xStar, yStar) ∧
      ∀ φ : ℱ, ⟪g, xStar⟫_ℝ - ⟪g, yStar⟫_ℝ +
          2 * α * Real.log (hellingerAffinity P p (A xStar) (A yStar)) + 2 * α * r ≤
          phiBarObj P 𝒳 g A p r φ.1 α := by
  obtain ⟨ℱ₀, hcompl⟩ := Submodule.exists_isCompl (aeConstSubmodule P ℱ)
  let G : ℱ₀ → ℝ := fun ψ ↦ phiBarObj P 𝒳 g A p r ψ.1.1 α
  have hdecomp : ∀ φ : ℱ, ∃ ψ₀ : ℱ₀, ∀ x ∈ 𝒳, ∀ y ∈ 𝒳,
      phiAlphaObj P g A p r α x y φ.1 = phiAlphaObj P g A p r α x y ψ₀.1.1 := fun φ ↦ by
    obtain ⟨ψc, hψc, ψ₀, hψ₀, hsum⟩ := Submodule.mem_sup.1
      (hcompl.sup_eq_top ▸ Submodule.mem_top : φ ∈ aeConstSubmodule P ℱ ⊔ ℱ₀)
    exact ⟨⟨ψ₀, hψ₀⟩, fun x hx y hy ↦ (show φ.1 = ψ₀.1 + ψc.1 by rw [← hsum, add_comm]; rfl) ▸
      phiAlphaObj_add_aeConst (g := g) hGP (hA hx) (hA hy) r α ψ₀.2 hψc⟩
  have hbar_eq : ∀ φ : ℱ, ∃ ψ₀ : ℱ₀, phiBarObj P 𝒳 g A p r φ.1 α = G ψ₀ := fun φ ↦ by
    obtain ⟨ψ₀, hψ₀⟩ := hdecomp φ; refine ⟨ψ₀, ?_⟩
    dsimp only [G]; rw [phiBarObj_def, phiBarObj_def]; congr 1; ext z; simp only [mem_image,
      phiObj_def]
    exact ⟨fun ⟨xy, hxy, h⟩ ↦ ⟨xy, hxy, hψ₀ xy.1 hxy.1 xy.2 hxy.2 ▸ h⟩,
      fun ⟨xy, hxy, h⟩ ↦ ⟨xy, hxy, (hψ₀ xy.1 hxy.1 xy.2 hxy.2).symm ▸ h⟩⟩
  have hcont_eval : ∀ xy ∈ 𝒳 ×ˢ 𝒳,
      Continuous (fun ψ : ℱ₀ ↦ phiObj P g A p r xy.1 xy.2 ψ.1.1 α) := fun xy hxy ↦
    continuousOn_univ.1 ((continuousOn_phiObj_phi_alpha (g := g) hGP (hA hxy.1) (hA hxy.2) r).comp
      ((continuous_subtype_val.prodMk continuous_const).continuousOn :
        ContinuousOn (fun ψ : ℱ₀ ↦ (ψ.1, α)) Set.univ) fun _ _ ↦ ⟨trivial, hα⟩)
  have hG_lsc : LowerSemicontinuous G := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]; intro b
    have hpre : G ⁻¹' Set.Ioi b =
        ⋃ xy ∈ 𝒳 ×ˢ 𝒳, (fun ψ : ℱ₀ ↦ phiObj P g A p r xy.1 xy.2 ψ.1.1 α) ⁻¹' Set.Ioi b := by
      ext ψ; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, exists_prop, G]
      refine ⟨fun hlt ↦ ?_, fun ⟨⟨x, y⟩, ⟨hx, hy⟩, hlt⟩ ↦ ?_⟩
      · obtain ⟨x, hx, y, hy, _, heq⟩ :=
          exists_isMaxOn_phiObj_xy (g := g) hGP h𝒳_ne h𝒳_comp hA r α ψ.1.2
        exact ⟨(x, y), ⟨hx, hy⟩, heq ▸ hlt⟩
      · obtain ⟨_, _, _, _, hmax, heq⟩ :=
          exists_isMaxOn_phiObj_xy (g := g) hGP h𝒳_ne h𝒳_comp hA r α ψ.1.2
        exact hlt.trans_le (heq ▸ isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩)
    exact hpre ▸ isOpen_biUnion fun xy hxy ↦ isOpen_Ioi.preimage (hcont_eval xy hxy)
  have h𝒳_ne' := h𝒳_ne; obtain ⟨x₀, hx₀⟩ := h𝒳_ne'
  have hG_coercive : Filter.Tendsto G (Filter.cocompact ℱ₀) Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun ψ ↦ ?_)
      (tendsto_phiAlphaObj_cocompact_of_isCompl (g := g) hGP hcompl (hA hx₀) (hA hx₀) r hα)
    obtain ⟨_, _, _, _, hmax, heq⟩ :=
      exists_isMaxOn_phiObj_xy (g := g) hGP h𝒳_ne h𝒳_comp hA r α ψ.1.2
    have hle := isMaxOn_iff.mp hmax (x₀, x₀) ⟨hx₀, hx₀⟩; dsimp only at hle
    rw [phiObj_def] at hle heq; exact hle.trans_eq heq.symm
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    Filter.mem_cocompact.1 (Filter.tendsto_atTop.1 hG_coercive (G 0 + 1))
  have h0K : (0 : ℱ₀) ∈ K := by
    by_contra h0nK; have h := hK_sub h0nK; dsimp only [Set.mem_ofPred_eq] at h; linarith
  obtain ⟨φ₀, -, hφ₀_min⟩ := (hG_lsc.lowerSemicontinuousOn K).exists_isMinOn ⟨0, h0K⟩ hK_comp
  have hG_min : ∀ ψ : ℱ₀, G φ₀ ≤ G ψ := fun ψ ↦ by
    by_cases hψK : ψ ∈ K
    · exact isMinOn_iff.mp hφ₀_min ψ hψK
    · have h := hK_sub hψK; dsimp only [Set.mem_ofPred_eq] at h
      exact (isMinOn_iff.mp hφ₀_min 0 h0K).trans (by linarith)
  let H : E × E → ℝ := fun xy ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
    2 * α * Real.log (hellingerAffinity P p (A xy.1) (A xy.2)) + 2 * α * r
  obtain ⟨⟨xStar, yStar⟩, hxyStar, hmax_H⟩ := (h𝒳_comp.prod h𝒳_comp).exists_isMaxOn
    (h𝒳_ne.prod h𝒳_ne) (continuousOn_hellingerObj (g := g) hGP hA α)
  let f : (E × E) → ℱ₀ → ℝ := fun xy ψ ↦ -phiAlphaObj P g A p r α xy.1 xy.2 ψ.1.1
  have hsupY : ∀ xy ∈ 𝒳 ×ˢ 𝒳, IsLUB {z | ∃ ψ ∈ (Set.univ : Set ℱ₀), f xy ψ = z} (-H xy) := by
    intro xy hxy
    have hleast := isLeast_phiAlphaObj_phi (g := g) hGP (hA hxy.1) (hA hxy.2) r hα
    refine ⟨by rintro _ ⟨ψ, -, rfl⟩; exact neg_le_neg (hleast.2 ⟨ψ.1, trivial, rfl⟩), fun _ hb ↦ ?_⟩
    obtain ⟨ψ₀, hψ₀⟩ := hdecomp ⟨canonicalPhi p A α xy.1 xy.2,
      hGP.canonicalPhi_mem (hA hxy.1) (hA hxy.2) α⟩
    have hcan : f xy ψ₀ = -H xy := by
      dsimp only [f, H]; rw [← hψ₀ xy.1 hxy.1 xy.2 hxy.2, phiAlphaObj_canonicalPhi_self hα.ne'
        (hGP.density_pos _ (hA hxy.1)) (hGP.density_pos _ (hA hxy.2))]
    exact hcan ▸ hb ⟨ψ₀, trivial, rfl⟩
  have hinfSup : IsGLB {z | ∃ xy ∈ 𝒳 ×ˢ 𝒳, -H xy = z} (-H (xStar, yStar)) :=
    ⟨by rintro _ ⟨xy, hxy, rfl⟩; exact neg_le_neg (by
          have hle := isMaxOn_iff.mp hmax_H xy hxy; dsimp only [H] at hle ⊢; linarith),
     fun _ hb ↦ hb ⟨(xStar, yStar), hxyStar, rfl⟩⟩
  have hinfX : ∀ ψ ∈ (Set.univ : Set ℱ₀), IsGLB {z | ∃ xy ∈ 𝒳 ×ˢ 𝒳, f xy ψ = z} (-G ψ) := by
    intro ψ _; obtain ⟨x', hx', y', hy', hmax, heq⟩ :=
      exists_isMaxOn_phiObj_xy (g := g) hGP h𝒳_ne h𝒳_comp hA r α ψ.1.2
    refine ⟨(by rintro _ ⟨xy, hxy, rfl⟩
                exact neg_le_neg ((isMaxOn_iff.mp hmax xy hxy).trans_eq heq.symm)),
            fun _ hb ↦ by
              have hb' := hb ⟨(x', y'), ⟨hx', hy'⟩, rfl⟩; dsimp only [f] at hb'
              rw [← phiObj_def, ← heq] at hb'; exact hb'⟩
  have hsupInf : IsLUB {z | ∃ ψ ∈ (Set.univ : Set ℱ₀), -G ψ = z} (-G φ₀) :=
    ⟨by rintro _ ⟨ψ, -, rfl⟩; exact neg_le_neg (hG_min ψ), fun _ hb ↦ hb ⟨φ₀, trivial, rfl⟩⟩
  have hfx' : ∀ xy ∈ 𝒳 ×ˢ 𝒳, QuasiconcaveOn ℝ Set.univ (fun ψ ↦ f xy ψ) := fun xy hxy ↦
    (((((convexOn_phiObj_phi_alpha (g := g) hGP (hA hxy.1) (hA hxy.2) r).comp_affineMap
      (ℱ₀.subtype.toAffineMap.prod (AffineMap.const ℝ ℱ₀ α))).subset
      (fun _ _ ↦ ⟨trivial, hα⟩) convex_univ).neg).congr
      (fun _ _ ↦ by simp [f, phiObj_def])).quasiconcaveOn
  have hminimax := Sion.minimax (h𝒳_ne.prod h𝒳_ne) (h𝒳_comp.prod h𝒳_comp)
    (fun ψ _ ↦ (continuousOn_phiAlphaObj_xy (g := g) hGP hA r α ψ.1.2).neg.lowerSemicontinuousOn)
    (fun ψ _ ↦ (concaveOn_phiAlphaObj_xy (g := g) hGP h𝒳_conv hA r hα.le ψ.1.2).neg.quasiconvexOn)
    convex_univ (fun xy hxy ↦ (hcont_eval xy hxy).neg.continuousOn.upperSemicontinuousOn) hfx'
    (h𝒳_conv.prod h𝒳_conv) (fun xy ↦ -H xy) hsupY (-H (xStar, yStar)) hinfSup
    (fun ψ ↦ -G ψ) hinfX (-G φ₀) hsupInf
  have hval : G φ₀ = H (xStar, yStar) := by linarith
  refine ⟨xStar, hxyStar.1, yStar, hxyStar.2, φ₀.1, ?_, hval, hmax_H, fun φ ↦ ?_⟩
  · intro φ _ xy hxy
    obtain ⟨_, _, _, _, hmax', heq'⟩ :=
      exists_isMaxOn_phiObj_xy (g := g) hGP h𝒳_ne h𝒳_comp hA r α φ₀.1.2
    have hle₁ : phiAlphaObj P g A p r α xy.1 xy.2 φ₀.1.1 ≤ G φ₀ := by
      change phiObj P g A p r xy.1 xy.2 φ₀.1.1 α ≤ phiBarObj P 𝒳 g A p r φ₀.1.1 α
      rw [heq']; exact isMaxOn_iff.mp hmax' xy hxy
    have hle₂ := (isLeast_phiAlphaObj_phi (g := g) hGP (hA hxyStar.1) (hA hxyStar.2) r hα).2
      ⟨φ, trivial, rfl⟩
    dsimp only at hle₂; linarith
  · obtain ⟨ψ₀, hψ₀⟩ := hbar_eq φ; rw [hψ₀]; change H (xStar, yStar) ≤ G ψ₀; rw [← hval]
    exact hG_min ψ₀

/-- **Lemma 1** (saddle-point existence): for every fixed `α > 0`, `phiAlphaObj P g A p r α`
admits a saddle point `(φStar, (xStar, yStar))` on `ℱ × (𝒳 ×ˢ 𝒳)` whenever `(p, ℱ)` is a good
pair, `𝒳` is nonempty, compact, and convex, and `A` maps `𝒳` into `ℳ`. -/
theorem exists_isSaddlePointOn_phiAlphaObj (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳)
    (hA : Set.MapsTo A 𝒳 ℳ) (r : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ xStar ∈ 𝒳, ∃ yStar ∈ 𝒳, ∃ φStar : ℱ,
      IsSaddlePointOn Set.univ (𝒳 ×ˢ 𝒳)
        (fun (φ : ℱ) (xy : E × E) ↦ phiAlphaObj P g A p r α xy.1 xy.2 φ.1)
        φStar (xStar, yStar) :=
  let ⟨x, hx, y, hy, φ, hsp, _⟩ :=
    exists_saddle_fixed_alpha (g := g) hGP h𝒳_ne h𝒳_comp h𝒳_conv hA r hα
  ⟨x, hx, y, hy, φ, hsp⟩

omit [FiniteDimensional ℝ E] in
/-- Any `φ₀ : ℱ` forming a saddle point of `phiAlphaObj P g A p r α` with `(xStar, yStar) ∈ 𝒳 ×ˢ 𝒳`
agrees `P`-almost everywhere with `canonicalPhi p A α xStar yStar + s` for some constant `s : ℝ`. -/
theorem eq_canonicalPhi_add_const_ae_of_isSaddlePointOn (hGP : IsGoodPair P ℳ p ℱ)
    (hA : Set.MapsTo A 𝒳 ℳ) {r α : ℝ} (hα : 0 < α) {xStar yStar : E}
    (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳) {φ₀ : ℱ}
    (hsp : IsSaddlePointOn Set.univ (𝒳 ×ˢ 𝒳)
      (fun (φ : ℱ) (xy : E × E) ↦ phiAlphaObj P g A p r α xy.1 xy.2 φ.1) φ₀ (xStar, yStar)) :
    ∃ s : ℝ, (φ₀ : Ω → ℝ) =ᵐ[P] fun ω ↦ canonicalPhi p A α xStar yStar ω + s := by
  have hcan := hsp ⟨canonicalPhi p A α xStar yStar, hGP.canonicalPhi_mem (hA hxStar) (hA hyStar) α⟩
    trivial (xStar, yStar) ⟨hxStar, hyStar⟩
  have hge := (isLeast_phiAlphaObj_phi (g := g) hGP (hA hxStar) (hA hyStar) r hα).2
    ⟨φ₀, trivial, rfl⟩
  dsimp only at hcan hge
  rw [phiAlphaObj_canonicalPhi_self hα.ne'
    (hGP.density_pos _ (hA hxStar)) (hGP.density_pos _ (hA hyStar))] at hcan
  have htheta : thetaObj P p A xStar yStar (fun ω ↦ φ₀.1 ω / α) =
      2 * Real.log (hellingerAffinity P p (A xStar) (A yStar)) := by
    rw [phiAlphaObj_eq_add_thetaObj] at hcan hge; exact mul_left_cancel₀ hα.ne' (by linarith)
  obtain ⟨s', hs'⟩ := (thetaObj_eq_two_mul_log_hellingerAffinity_iff hGP (hA hxStar) (hA hyStar)
    (div_mem_submodule φ₀.2 α)).1 htheta
  refine ⟨α * s', ?_⟩
  filter_upwards [hs'] with ω hω
  have hmul := congrArg (α * ·) hω
  rw [mul_div_cancel₀ _ hα.ne', mul_add] at hmul
  rw [hmul, canonicalPhi_def, halfLogRatio_def]; ring

omit [FiniteDimensional ℝ E] in
/-- If `(xStar, yStar) ∈ 𝒳 ×ˢ 𝒳` admits some `φ₀ : ℱ` forming a saddle point of
`phiAlphaObj P g A p r α`, then `canonicalPhi p A α xStar yStar` also forms a saddle point with
`(xStar, yStar)`. -/
theorem isSaddlePointOn_canonicalPhi_of_isSaddlePointOn (hGP : IsGoodPair P ℳ p ℱ)
    (hA : Set.MapsTo A 𝒳 ℳ) {r α : ℝ} (hα : 0 < α) {xStar yStar : E}
    (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳)
    (hsp : ∃ φ₀ : ℱ, IsSaddlePointOn Set.univ (𝒳 ×ˢ 𝒳)
      (fun (φ : ℱ) (xy : E × E) ↦ phiAlphaObj P g A p r α xy.1 xy.2 φ.1) φ₀ (xStar, yStar)) :
    IsSaddlePointOn Set.univ (𝒳 ×ˢ 𝒳)
      (fun (φ : ℱ) (xy : E × E) ↦ phiAlphaObj P g A p r α xy.1 xy.2 φ.1)
      ⟨canonicalPhi p A α xStar yStar, hGP.canonicalPhi_mem (hA hxStar) (hA hyStar) α⟩
      (xStar, yStar) := by
  obtain ⟨φ₀, hsp₀⟩ := hsp
  obtain ⟨s, hs⟩ :=
    eq_canonicalPhi_add_const_ae_of_isSaddlePointOn (g := g) hGP hA hα hxStar hyStar hsp₀
  have hshift : ∀ x ∈ 𝒳, ∀ y ∈ 𝒳,
      phiAlphaObj P g A p r α x y (canonicalPhi p A α xStar yStar) =
        phiAlphaObj P g A p r α x y φ₀.1 := fun x hx y hy ↦
    (phiAlphaObj_add_aeConst (g := g) hGP (hA hx) (hA hy) r α
      (hGP.canonicalPhi_mem (hA hxStar) (hA hyStar) α) (ψ := ⟨Function.const Ω s, hGP.const_mem s⟩)
      ⟨s, Filter.EventuallyEq.rfl⟩).symm.trans
      (phiAlphaObj_congr_ae (P := P) (g := g) (A := A) (p := p) (r := r) (α := α) hs).symm
  intro φ _ xy hxy; dsimp only; rw [hshift xy.1 hxy.1 xy.2 hxy.2]; exact hsp₀ φ trivial xy hxy

/-- For any `(xStar, yStar) ∈ 𝒳 ×ˢ 𝒳` maximizing
`(x, y) ↦ ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ + 2 * α * Real.log (hellingerAffinity P p (A x) (A y))`,
`canonicalPhi p A α xStar yStar` forms a saddle point of `phiAlphaObj P g A p r α` with
`(xStar, yStar)`. -/
theorem isSaddlePointOn_canonicalPhi_of_isMaxOn (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    (r : ℝ) {α : ℝ} (hα : 0 < α) {xStar yStar : E} (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳)
    (hmax : IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
        2 * α * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (xStar, yStar)) :
    IsSaddlePointOn Set.univ (𝒳 ×ˢ 𝒳)
      (fun (φ : ℱ) (xy : E × E) ↦ phiAlphaObj P g A p r α xy.1 xy.2 φ.1)
      ⟨canonicalPhi p A α xStar yStar, hGP.canonicalPhi_mem (hA hxStar) (hA hyStar) α⟩
      (xStar, yStar) := by
  refine isSaddlePointOn_canonicalPhi_of_isSaddlePointOn (g := g) hGP hA hα hxStar hyStar ?_
  obtain ⟨x₀, hx₀, y₀, hy₀, φ₀, hsp₀, -⟩ :=
    exists_saddle_fixed_alpha (g := g) hGP ⟨xStar, hxStar⟩ h𝒳_comp h𝒳_conv hA r hα
  refine ⟨φ₀, fun φ _ xy hxy ↦ ?_⟩
  have h1 := hsp₀ φ₀ trivial xy hxy
  have hsp_can := hsp₀ ⟨canonicalPhi p A α x₀ y₀, hGP.canonicalPhi_mem (hA hx₀) (hA hy₀) α⟩
    trivial (x₀, y₀) ⟨hx₀, hy₀⟩; dsimp only at hsp_can
  rw [phiAlphaObj_canonicalPhi_self hα.ne' (hGP.density_pos _ (hA hx₀))
    (hGP.density_pos _ (hA hy₀))] at hsp_can
  have h2 := isMaxOn_iff.mp hmax (x₀, y₀) ⟨hx₀, hy₀⟩
  have h3 := (isLeast_phiAlphaObj_phi (g := g) hGP (hA hxStar) (hA hyStar) r hα).2
    ⟨φ, trivial, rfl⟩; dsimp only at h1 h2 h3 ⊢; linarith

end SaddlePointExistence

end Papers.arxiv_2112_03390
