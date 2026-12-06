module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Krunić, Marko Nedeljkov, "Shadow wave
   solutions for a scalar two-flux conservation law with Rankine-Hugoniot deficit",
   arXiv:2105.14297 (v1), https://arxiv.org/abs/2105.14297. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConservationLaw.DeltaLimit
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundational Objects for Scalar Two-Flux Shadow Wave Conservation Laws

This module develops, under standard Lean axioms, the analytical, calculus, and distributional
foundations for the scalar two-flux conservation law
$$\partial_t u + \partial_x f(x, u) = 0, \qquad
  f(x, u) = H(x) f_r(u) + (1 - H(x)) f_l(u),$$
on positive-time spacetime $\mathbb{R} \times (0, \infty)$ when the interface Rankine--Hugoniot
condition $f_l(u^-) = f_r(u^+)$ fails at $x = 0$.

We formalize convex-type and concave-type fluxes, prove via compact-interval extreme values that
the unique local extremum is automatically a strict global extremum with strict half-line
monotonicity and signed derivatives, verify the four model Rankine--Hugoniot-free flux pairs,
establish $\varepsilon \to 0^+$ power-scaling asymptotics, construct ray-supported Dirac
distributions in $\mathcal{D}'(\omega, \mathbb{R})$, and develop shadow waves, delta shock waves,
and singular shock waves.

## Main declarations

* `Papers.arxiv_2105_14297.upperHalfPlane`, `Papers.arxiv_2105_14297.firstQuadrant`,
  `Papers.arxiv_2105_14297.twoFlux`, `Papers.arxiv_2105_14297.riemannInitial`,
  `Papers.arxiv_2105_14297.IsRankineHugoniotPair`, `Papers.arxiv_2105_14297.IsOvercompressive`,
  `Papers.arxiv_2105_14297.rhDeficit`: spacetime domains, two-flux, Riemann profile, and deficit.
* `Papers.arxiv_2105_14297.IsConvexTypeFluxOn`, `Papers.arxiv_2105_14297.IsConcaveTypeFluxOn`,
  `Papers.arxiv_2105_14297.IsConvexTypeFlux`, `Papers.arxiv_2105_14297.IsConcaveTypeFlux`,
  `Papers.arxiv_2105_14297.convexFluxMin`, `Papers.arxiv_2105_14297.concaveFluxMax`,
  `Papers.arxiv_2105_14297.IsPointwiseSeparatedFluxPair`,
  `Papers.arxiv_2105_14297.IsUniformlySeparatedFluxPair`: flux types, global extrema, separation,
  and model pairs `fig1CaseA*`--`fig1CaseD*`.
* `Papers.arxiv_2105_14297.HasPowerGrowthAtTop`,
  `Papers.arxiv_2105_14297.HasSignedPowerGrowthAtTop`,
  `Papers.arxiv_2105_14297.HasFilterPowerScale`, `Papers.arxiv_2105_14297.rayMeasure`,
  `Papers.arxiv_2105_14297.rayDirac`, `Papers.arxiv_2105_14297.TendstoDist`,
  `Papers.arxiv_2105_14297.DistEquiv`, `Papers.arxiv_2105_14297.conservationResidual`,
  `Papers.arxiv_2105_14297.IsDistributionalNetSolution`: power asymptotics and distributions.
* `Papers.arxiv_2105_14297.shadowProfile`, `Papers.arxiv_2105_14297.shadowStrength`,
  `Papers.arxiv_2105_14297.ShadowWaveNet`, `Papers.arxiv_2105_14297.IsMajorExponent`,
  `Papers.arxiv_2105_14297.IsMinorExponent`,
  `Papers.arxiv_2105_14297.ShadowWaveNet.HasDeltaLimit`,
  `Papers.arxiv_2105_14297.ShadowWaveNet.IsDeltaShockWave`,
  `Papers.arxiv_2105_14297.ShadowWaveNet.IsSingularShockWave`: shadow wave nets and sharp
  characterizations of delta shock waves versus singular shock waves.

## Source correspondence

Source file: `KrunicNedeljkovShadowWaves.tex` (`arXiv:2105.14297v1`,
Section 1 and Section 1.1: Equations (1)--(6), Figure 1,
Definition 1.1, Assumption 1, power asymptotics and $\approx$, and
Definitions 1.2--1.3.

## Formalization Notes

In `arXiv:2105.14297v1`, Section 1.1, Assumption 1 states pointwise dominance $f_l(u) > f_r(u)$ for
all $u \in \Omega$ while the text treats Assumption 1 as implying global absence of solutions to
$f_l(u^-) = f_r(u^+)$ and $\kappa = f_l(u_0) - f_r(u_1) > 0$. When $\theta_l \neq \theta_r$ (e.g.,
$f_l(u) = (u - 2)^2$ and $f_r(u) = -(u + 2)^2 + 1$), pointwise dominance allows $\min f_l <
\max f_r$. We formalize both `IsPointwiseSeparatedFluxPair` and `IsUniformlySeparatedFluxPair`
($f_r(\theta_r) < f_l(\theta_l)$), proving that the latter guarantees $\kappa > 0$.
-/

public section
noncomputable section
namespace Papers.arxiv_2105_14297
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

/-! ### 1. Spacetime Open Domains -/

/-- Open upper half-plane $\{(x, t) \in \mathbb{R}^2 \mid 0 < t\}$. -/
@[expose] def upperHalfPlane : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩
/-- Membership in `upperHalfPlane` is equivalent to $0 < t$. -/
@[simp, grind =]
theorem mem_upperHalfPlane {p : ℝ × ℝ} : p ∈ upperHalfPlane ↔ 0 < p.2 := Iff.rfl
/-- Open first quadrant $\{(x, t) \in \mathbb{R}^2 \mid 0 < x \text{ and } 0 < t\}$. -/
@[expose] def firstQuadrant : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2},
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)⟩
/-- Membership in `firstQuadrant` is equivalent to $0 < x$ and $0 < t$. -/
@[simp, grind =]
theorem mem_firstQuadrant {p : ℝ × ℝ} : p ∈ firstQuadrant ↔ 0 < p.1 ∧ 0 < p.2 := Iff.rfl
/-- Inclusion `firstQuadrant ≤ upperHalfPlane`. -/
theorem firstQuadrant_le_upperHalfPlane : firstQuadrant ≤ upperHalfPlane := fun _ hp ↦ hp.2

/-! ### 2. Two-Flux Conservation Law Objects -/

/-- Spatially discontinuous two-flux $f(x, u) = H(x) f_r(u) + (1 - H(x)) f_l(u)$. -/
def twoFlux (fₗ fᵣ : ℝ → ℝ) (x u : ℝ) : ℝ :=
  ConservationLaw.heavisideStep 0 1 x * fᵣ u + (1 - ConservationLaw.heavisideStep 0 1 x) * fₗ u
/-- Unfolding identity for `twoFlux`. -/
theorem twoFlux_def (fₗ fᵣ : ℝ → ℝ) (x u : ℝ) :
    twoFlux fₗ fᵣ x u =
      ConservationLaw.heavisideStep 0 1 x * fᵣ u +
        (1 - ConservationLaw.heavisideStep 0 1 x) * fₗ u := by rfl
/-- On $x < 0$, `twoFlux` evaluates to $f_l(u)$. -/
@[simp, grind =]
theorem twoFlux_of_lt {fₗ fᵣ : ℝ → ℝ} {x u : ℝ} (hx : x < 0) : twoFlux fₗ fᵣ x u = fₗ u := by
  simp [twoFlux_def, ConservationLaw.heavisideStep_of_lt hx]
/-- On $0 \le x$, `twoFlux` evaluates to $f_r(u)$. -/
@[simp, grind =]
theorem twoFlux_of_ge {fₗ fᵣ : ℝ → ℝ} {x u : ℝ} (hx : 0 ≤ x) : twoFlux fₗ fᵣ x u = fᵣ u := by
  simp [twoFlux_def, ConservationLaw.heavisideStep_of_ge hx]
/-- Conditional representation of `twoFlux` across $x = 0$. -/
theorem twoFlux_eq_ite (fₗ fᵣ : ℝ → ℝ) (x u : ℝ) :
    twoFlux fₗ fᵣ x u = if x < 0 then fₗ u else fᵣ u := by
  by_cases hx : x < 0 <;>
    [rw [twoFlux_of_lt hx, ite_eq_left hx]; rw [twoFlux_of_ge (not_lt.mp hx), ite_eq_right hx]]
/-- Two-state Riemann initial profile taking $u_0$ for $x < 0$ and $u_1$ for $0 \le x$. -/
def riemannInitial (u₀ u₁ x : ℝ) : ℝ := ConservationLaw.heavisideStep u₀ u₁ x
/-- Unfolding identity for `riemannInitial`. -/
theorem riemannInitial_def (u₀ u₁ x : ℝ) :
    riemannInitial u₀ u₁ x = ConservationLaw.heavisideStep u₀ u₁ x := by rfl
/-- On $x < 0$, `riemannInitial` evaluates to $u_0$. -/
@[simp, grind =]
theorem riemannInitial_of_lt {u₀ u₁ x : ℝ} (hx : x < 0) : riemannInitial u₀ u₁ x = u₀ :=
  ConservationLaw.heavisideStep_of_lt hx
/-- On $0 \le x$, `riemannInitial` evaluates to $u_1$. -/
@[simp, grind =]
theorem riemannInitial_of_ge {u₀ u₁ x : ℝ} (hx : 0 ≤ x) : riemannInitial u₀ u₁ x = u₁ :=
  ConservationLaw.heavisideStep_of_ge hx

private lemma locallyIntegrableOn_of_measurable_bdd {ω : Opens (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {C : ℝ}
    (hg : Measurable g) (hC : ∀ p : ℝ × ℝ, |g p| ≤ C) : LocallyIntegrableOn g ω volume := by
  refine (locallyIntegrableOn_const (max C 0)).mono hg.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)]
  exact (hC p).trans (le_max_left C 0)
/-- Local integrability of $(x, t) \mapsto u_{\mathrm{init}}(x)$ on any open set $\omega$. -/
theorem locallyIntegrableOn_riemannInitial_fst (ω : Opens (ℝ × ℝ)) (u₀ u₁ : ℝ) :
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ riemannInitial u₀ u₁ p.1) ω volume :=
  locallyIntegrableOn_of_measurable_bdd
    ((ConservationLaw.measurable_heavisideStep u₀ u₁).comp measurable_fst)
    (fun p ↦ ConservationLaw.abs_heavisideStep_le u₀ u₁ p.1)
/-- Local integrability of $(x, t) \mapsto u_{\mathrm{init}}(x - c t)$ on any open set $\omega$. -/
theorem locallyIntegrableOn_riemannInitial_sub (ω : Opens (ℝ × ℝ)) (u₀ u₁ c : ℝ) :
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ riemannInitial u₀ u₁ (p.1 - c * p.2)) ω volume :=
  locallyIntegrableOn_of_measurable_bdd
    ((ConservationLaw.measurable_heavisideStep u₀ u₁).comp
      (measurable_fst.sub (measurable_const.mul measurable_snd)))
    (fun p ↦ ConservationLaw.abs_heavisideStep_le u₀ u₁ (p.1 - c * p.2))
/-- Stationary Rankine--Hugoniot interface jump condition $f_l(u^-) = f_r(u^+)$ across $x = 0$. -/
def IsRankineHugoniotPair (fₗ fᵣ : ℝ → ℝ) (uMinus uPlus : ℝ) : Prop := fₗ uMinus = fᵣ uPlus
/-- Unfolding identity for `IsRankineHugoniotPair`. -/
theorem isRankineHugoniotPair_def (fₗ fᵣ : ℝ → ℝ) (uMinus uPlus : ℝ) :
    IsRankineHugoniotPair fₗ fᵣ uMinus uPlus = (fₗ uMinus = fᵣ uPlus) := by rfl
/-- Equivalence characterization of `IsRankineHugoniotPair`. -/
@[simp, grind =]
theorem isRankineHugoniotPair_iff {fₗ fᵣ : ℝ → ℝ} {uMinus uPlus : ℝ} :
    IsRankineHugoniotPair fₗ fᵣ uMinus uPlus ↔ fₗ uMinus = fᵣ uPlus := Iff.rfl
/-- Overcompressibility admissibility condition $f_l'(u_0) \ge 0 \ge f_r'(u_1)$ at $x = 0$. -/
def IsOvercompressive (fₗ fᵣ : ℝ → ℝ) (u₀ u₁ : ℝ) : Prop := 0 ≤ deriv fₗ u₀ ∧ deriv fᵣ u₁ ≤ 0
/-- Unfolding identity for `IsOvercompressive`. -/
theorem isOvercompressive_def (fₗ fᵣ : ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsOvercompressive fₗ fᵣ u₀ u₁ = (0 ≤ deriv fₗ u₀ ∧ deriv fᵣ u₁ ≤ 0) := by rfl
/-- Equivalence characterization of `IsOvercompressive`. -/
@[simp, grind =]
theorem isOvercompressive_iff {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ : ℝ} :
    IsOvercompressive fₗ fᵣ u₀ u₁ ↔ 0 ≤ deriv fₗ u₀ ∧ deriv fᵣ u₁ ≤ 0 := Iff.rfl
/-- Rankine--Hugoniot interface flux deficit $\kappa = f_l(u_0) - f_r(u_1)$ at $x = 0$. -/
def rhDeficit (fₗ fᵣ : ℝ → ℝ) (u₀ u₁ : ℝ) : ℝ := fₗ u₀ - fᵣ u₁
/-- Unfolding identity for `rhDeficit`. -/
theorem rhDeficit_def (fₗ fᵣ : ℝ → ℝ) (u₀ u₁ : ℝ) : rhDeficit fₗ fᵣ u₀ u₁ = fₗ u₀ - fᵣ u₁ := by rfl
/-- Failure of the Rankine--Hugoniot condition is equivalent to nonzero deficit. -/
theorem not_isRankineHugoniotPair_iff_rhDeficit_ne_zero {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ : ℝ} :
    ¬ IsRankineHugoniotPair fₗ fᵣ u₀ u₁ ↔ rhDeficit fₗ fᵣ u₀ u₁ ≠ 0 := by
  rw [isRankineHugoniotPair_iff, rhDeficit_def, sub_ne_zero]

/-! ### 3. Convex-Type and Concave-Type Fluxes and Model Geometries -/

/-- Convex-type flux on $\Omega$: $C^1$ on $\Omega$ with a unique local minimum and no local
maximum on $\Omega$. -/
def IsConvexTypeFluxOn (Ω : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f Ω ∧ (∃! θ : ℝ, θ ∈ Ω ∧ IsLocalMinOn f Ω θ) ∧ ∀ u ∈ Ω, ¬ IsLocalMaxOn f Ω u
/-- Unfolding identity for `IsConvexTypeFluxOn`. -/
theorem isConvexTypeFluxOn_def (Ω : Set ℝ) (f : ℝ → ℝ) :
    IsConvexTypeFluxOn Ω f =
      (ContDiffOn ℝ 1 f Ω ∧ (∃! θ : ℝ, θ ∈ Ω ∧ IsLocalMinOn f Ω θ) ∧
        ∀ u ∈ Ω, ¬ IsLocalMaxOn f Ω u) := by rfl
/-- Equivalence characterization of `IsConvexTypeFluxOn`. -/
@[simp, grind =]
theorem isConvexTypeFluxOn_iff {Ω : Set ℝ} {f : ℝ → ℝ} :
    IsConvexTypeFluxOn Ω f ↔
      ContDiffOn ℝ 1 f Ω ∧ (∃! θ : ℝ, θ ∈ Ω ∧ IsLocalMinOn f Ω θ) ∧
        ∀ u ∈ Ω, ¬ IsLocalMaxOn f Ω u := Iff.rfl
/-- Concave-type flux on $\Omega$: $C^1$ on $\Omega$ with a unique local maximum and no local
minimum on $\Omega$. -/
def IsConcaveTypeFluxOn (Ω : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f Ω ∧ (∃! θ : ℝ, θ ∈ Ω ∧ IsLocalMaxOn f Ω θ) ∧ ∀ u ∈ Ω, ¬ IsLocalMinOn f Ω u
/-- Unfolding identity for `IsConcaveTypeFluxOn`. -/
theorem isConcaveTypeFluxOn_def (Ω : Set ℝ) (f : ℝ → ℝ) :
    IsConcaveTypeFluxOn Ω f =
      (ContDiffOn ℝ 1 f Ω ∧ (∃! θ : ℝ, θ ∈ Ω ∧ IsLocalMaxOn f Ω θ) ∧
        ∀ u ∈ Ω, ¬ IsLocalMinOn f Ω u) := by rfl
/-- Equivalence characterization of `IsConcaveTypeFluxOn`. -/
@[simp, grind =]
theorem isConcaveTypeFluxOn_iff {Ω : Set ℝ} {f : ℝ → ℝ} :
    IsConcaveTypeFluxOn Ω f ↔
      ContDiffOn ℝ 1 f Ω ∧ (∃! θ : ℝ, θ ∈ Ω ∧ IsLocalMaxOn f Ω θ) ∧
        ∀ u ∈ Ω, ¬ IsLocalMinOn f Ω u := Iff.rfl
/-- Whole-line convex-type flux: $f \in C^1(\mathbb{R})$ with a unique local minimum and no local
maximum on $\mathbb{R}$. -/
def IsConvexTypeFlux (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ (∃! θ : ℝ, IsLocalMin f θ) ∧ ∀ u : ℝ, ¬ IsLocalMax f u
/-- Unfolding identity for `IsConvexTypeFlux`. -/
theorem isConvexTypeFlux_def (f : ℝ → ℝ) :
    IsConvexTypeFlux f =
      (ContDiff ℝ 1 f ∧ (∃! θ : ℝ, IsLocalMin f θ) ∧ ∀ u : ℝ, ¬ IsLocalMax f u) := by rfl
/-- Equivalence characterization of `IsConvexTypeFlux`. -/
@[simp, grind =]
theorem isConvexTypeFlux_iff {f : ℝ → ℝ} :
    IsConvexTypeFlux f ↔
      ContDiff ℝ 1 f ∧ (∃! θ : ℝ, IsLocalMin f θ) ∧ ∀ u : ℝ, ¬ IsLocalMax f u := Iff.rfl
/-- Whole-line concave-type flux: $f \in C^1(\mathbb{R})$ with a unique local maximum and no local
minimum on $\mathbb{R}$. -/
def IsConcaveTypeFlux (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ (∃! θ : ℝ, IsLocalMax f θ) ∧ ∀ u : ℝ, ¬ IsLocalMin f u
/-- Unfolding identity for `IsConcaveTypeFlux`. -/
theorem isConcaveTypeFlux_def (f : ℝ → ℝ) :
    IsConcaveTypeFlux f =
      (ContDiff ℝ 1 f ∧ (∃! θ : ℝ, IsLocalMax f θ) ∧ ∀ u : ℝ, ¬ IsLocalMin f u) := by rfl
/-- Equivalence characterization of `IsConcaveTypeFlux`. -/
@[simp, grind =]
theorem isConcaveTypeFlux_iff {f : ℝ → ℝ} :
    IsConcaveTypeFlux f ↔
      ContDiff ℝ 1 f ∧ (∃! θ : ℝ, IsLocalMax f θ) ∧ ∀ u : ℝ, ¬ IsLocalMin f u := Iff.rfl

/-- On $\Omega = \mathbb{R}$, `IsConvexTypeFluxOn` coincides with `IsConvexTypeFlux`. -/
theorem isConvexTypeFluxOn_univ_iff {f : ℝ → ℝ} :
    IsConvexTypeFluxOn univ f ↔ IsConvexTypeFlux f := by
  simp only [IsConvexTypeFluxOn, IsConvexTypeFlux, contDiffOn_univ, mem_univ, true_and,
    forall_const, isLocalMinOn_univ_iff, isLocalMaxOn_univ_iff]
/-- On $\Omega = \mathbb{R}$, `IsConcaveTypeFluxOn` coincides with `IsConcaveTypeFlux`. -/
theorem isConcaveTypeFluxOn_univ_iff {f : ℝ → ℝ} :
    IsConcaveTypeFluxOn univ f ↔ IsConcaveTypeFlux f := by
  simp only [IsConcaveTypeFluxOn, IsConcaveTypeFlux, contDiffOn_univ, mem_univ, true_and,
    forall_const, isLocalMaxOn_univ_iff, isLocalMinOn_univ_iff]

private lemma isLocalMax_iff_isLocalMin_neg {f : ℝ → ℝ} {θ : ℝ} :
    IsLocalMax f θ ↔ IsLocalMin (-f) θ := ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩
private lemma isLocalMin_iff_isLocalMax_neg {f : ℝ → ℝ} {θ : ℝ} :
    IsLocalMin f θ ↔ IsLocalMax (-f) θ := ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩
private lemma deriv_neg_apply (f : ℝ → ℝ) (u : ℝ) : deriv (-f) u = -deriv f u := by
  change deriv (fun x ↦ -f x) u = -deriv f u; exact deriv.neg

/-- Negation duality: $f$ is of concave type if and only if $-f$ is of convex type. -/
theorem isConcaveTypeFlux_iff_neg {f : ℝ → ℝ} :
    IsConcaveTypeFlux f ↔ IsConvexTypeFlux (-f) := by
  rw [isConcaveTypeFlux_iff, isConvexTypeFlux_iff]
  refine and_congr ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩ (and_congr ?_ ?_)
  · simp only [isLocalMax_iff_isLocalMin_neg]
  · simp only [isLocalMin_iff_isLocalMax_neg]
/-- Negation duality: $f$ is of convex type if and only if $-f$ is of concave type. -/
theorem isConvexTypeFlux_iff_neg {f : ℝ → ℝ} :
    IsConvexTypeFlux f ↔ IsConcaveTypeFlux (-f) := by rw [isConcaveTypeFlux_iff_neg, neg_neg]
/-- Negation of a convex-type flux is a concave-type flux. -/
theorem IsConvexTypeFlux.neg {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) : IsConcaveTypeFlux (-f) :=
  isConvexTypeFlux_iff_neg.mp hf
/-- Negation of a concave-type flux is a convex-type flux. -/
theorem IsConcaveTypeFlux.neg {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) : IsConvexTypeFlux (-f) :=
  isConcaveTypeFlux_iff_neg.mp hf

private lemma isLocalMin_of_deriv_sign {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (θ : ℝ)
    (hneg : ∀ u < θ, deriv f u < 0) (hpos : ∀ u > θ, 0 < deriv f u) :
    StrictAntiOn f (Iic θ) ∧ StrictMonoOn f (Ici θ) ∧ IsLocalMin f θ := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hanti : StrictAntiOn f (Iic θ) :=
    strictAntiOn_of_deriv_neg (convex_Iic θ) hdiff.continuous.continuousOn fun u hu ↦
      hneg u (by rwa [interior_Iic] at hu)
  have hmono : StrictMonoOn f (Ici θ) :=
    strictMonoOn_of_deriv_pos (convex_Ici θ) hdiff.continuous.continuousOn fun u hu ↦
      hpos u (by rwa [interior_Ici] at hu)
  refine ⟨hanti, hmono, Filter.Eventually.of_forall fun u ↦ ?_⟩
  rcases le_total u θ with hu | hu
  · exact hanti.antitoneOn hu (mem_Iic.mpr le_rfl) hu
  · exact hmono.monotoneOn (mem_Ici.mpr le_rfl) hu hu

/-- Derivative-sign constructor for convex-type fluxes around $\theta$. -/
theorem isConvexTypeFlux_of_deriv_sign {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (θ : ℝ)
    (hneg : ∀ u < θ, deriv f u < 0) (hpos : ∀ u > θ, 0 < deriv f u) :
    IsConvexTypeFlux f := by
  obtain ⟨_, hmono, hmin⟩ := isLocalMin_of_deriv_sign hf θ hneg hpos
  refine ⟨hf, ⟨θ, hmin, fun u hu ↦ ?_⟩, fun u hu ↦ ?_⟩
  · rcases lt_trichotomy u θ with hlt | heq | hgt
    · exact absurd hu.deriv_eq_zero (hneg u hlt).ne
    · exact heq
    · exact absurd hu.deriv_eq_zero (hpos u hgt).ne'
  · rcases lt_trichotomy u θ with hlt | heq | hgt
    · exact (hneg u hlt).ne hu.deriv_eq_zero
    · subst heq
      obtain ⟨δ, hδ, hle⟩ := Metric.eventually_nhds_iff.mp hu
      have hx : u < u + δ / 2 := by linarith
      have hdist : dist (u + δ / 2) u < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
      exact not_lt_of_ge (hle hdist) (hmono (mem_Ici.mpr le_rfl) hx.le hx)
    · exact (hpos u hgt).ne' hu.deriv_eq_zero

/-- Derivative-sign constructor for concave-type fluxes around $\theta$. -/
theorem isConcaveTypeFlux_of_deriv_sign {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (θ : ℝ)
    (hpos : ∀ u < θ, 0 < deriv f u) (hneg : ∀ u > θ, deriv f u < 0) :
    IsConcaveTypeFlux f := by
  rw [isConcaveTypeFlux_iff_neg]
  exact isConvexTypeFlux_of_deriv_sign hf.neg θ
    (fun u hu ↦ by rw [deriv_neg_apply]; exact neg_lt_zero.mpr (hpos u hu))
    (fun u hu ↦ by rw [deriv_neg_apply]; exact neg_pos.mpr (hneg u hu))

/-- Canonical minimum point $\theta_l$ of a convex-type flux, defaulting to $0$. -/
def convexFluxMin (f : ℝ → ℝ) : ℝ := by
  classical exact if h : ∃! θ : ℝ, IsLocalMin f θ then h.choose else 0
/-- Unfolding identity for `convexFluxMin`. -/
theorem convexFluxMin_def (f : ℝ → ℝ) :
    convexFluxMin f =
      have := Classical.propDecidable (∃! θ : ℝ, IsLocalMin f θ)
      if h : ∃! θ : ℝ, IsLocalMin f θ then h.choose else 0 := by classical rfl
/-- Canonical maximum point $\theta_r$ of a concave-type flux, defaulting to $0$. -/
def concaveFluxMax (f : ℝ → ℝ) : ℝ := by
  classical exact if h : ∃! θ : ℝ, IsLocalMax f θ then h.choose else 0
/-- Unfolding identity for `concaveFluxMax`. -/
theorem concaveFluxMax_def (f : ℝ → ℝ) :
    concaveFluxMax f =
      have := Classical.propDecidable (∃! θ : ℝ, IsLocalMax f θ)
      if h : ∃! θ : ℝ, IsLocalMax f θ then h.choose else 0 := by classical rfl

/-- A convex-type flux is $C^1$ on $\mathbb{R}$. -/
theorem IsConvexTypeFlux.contDiff {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) : ContDiff ℝ 1 f := hf.1
/-- A convex-type flux is differentiable on $\mathbb{R}$. -/
theorem IsConvexTypeFlux.differentiable {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) :
    Differentiable ℝ f := hf.contDiff.differentiable one_ne_zero
/-- A convex-type flux is continuous on $\mathbb{R}$. -/
theorem IsConvexTypeFlux.continuous {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) : Continuous f :=
  hf.contDiff.continuous
/-- A convex-type flux has continuous derivative on $\mathbb{R}$. -/
theorem IsConvexTypeFlux.continuous_deriv {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) :
    Continuous (deriv f) := hf.contDiff.continuous_deriv le_rfl
/-- A convex-type flux attains a local minimum at `convexFluxMin f`. -/
theorem IsConvexTypeFlux.isLocalMin_convexFluxMin {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) :
    IsLocalMin f (convexFluxMin f) := by
  classical
  rw [convexFluxMin_def]; split_ifs with h <;> [exact h.choose_spec.1; exact absurd hf.2.1 h]
/-- Any local minimum of a convex-type flux coincides with `convexFluxMin f`. -/
theorem IsConvexTypeFlux.eq_convexFluxMin_of_isLocalMin {f : ℝ → ℝ} (hf : IsConvexTypeFlux f)
    {θ : ℝ} (hθ : IsLocalMin f θ) : θ = convexFluxMin f :=
  hf.2.1.unique hθ hf.isLocalMin_convexFluxMin
/-- Identification of `convexFluxMin f` from strict derivative signs around $\theta$. -/
theorem convexFluxMin_eq_of_deriv_sign {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (θ : ℝ)
    (hneg : ∀ u < θ, deriv f u < 0) (hpos : ∀ u > θ, 0 < deriv f u) : convexFluxMin f = θ :=
  ((isConvexTypeFlux_of_deriv_sign hf θ hneg hpos).eq_convexFluxMin_of_isLocalMin
    (isLocalMin_of_deriv_sign hf θ hneg hpos).2.2).symm

private lemma strict_max_principle_Ioo {f : ℝ → ℝ} (hf : Continuous f)
    (hnomax : ∀ u : ℝ, ¬ IsLocalMax f u) {a b x : ℝ} (hx : x ∈ Ioo a b) :
    f x < max (f a) (f b) := by
  obtain ⟨c, hc_mem, hc_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hx.1.trans hx.2).le) hf.continuousOn
  have hc_end : c = a ∨ c = b := by
    by_contra hnot; push Not at hnot
    have hc_ioo : c ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hc_mem.1 hnot.1.symm, lt_of_le_of_ne hc_mem.2 hnot.2⟩
    exact hnomax c (Filter.eventually_of_mem (Ioo_mem_nhds hc_ioo.1 hc_ioo.2) fun _ hy ↦
      hc_max (Ioo_subset_Icc_self hy))
  have hfc_le : f c ≤ max (f a) (f b) := by
    rcases hc_end with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
  by_contra hge
  exact hnomax x (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
    (hc_max (Ioo_subset_Icc_self hy)).trans (hfc_le.trans (not_lt.mp hge)))

/-- Every convex-type flux is strictly increasing on $[\theta_l, \infty)$. -/
theorem IsConvexTypeFlux.strictMonoOn_Ici {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) :
    StrictMonoOn f (Ici (convexFluxMin f)) := by
  set θ := convexFluxMin f
  obtain ⟨δ, hδ, hmin⟩ := Metric.eventually_nhds_iff.mp hf.isLocalMin_convexFluxMin
  have hgt : ∀ b > θ, f θ < f b := fun b hb ↦ by
    set s := min (δ / 2) ((b - θ) / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hb))
    have hx_ioo : θ + s ∈ Ioo θ b :=
      ⟨by linarith, by linarith [min_le_right (δ / 2) ((b - θ) / 2)]⟩
    have hx_dist : dist (θ + s) θ < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hlt_max := lt_of_le_of_lt (hmin hx_dist)
      (strict_max_principle_Ioo hf.continuous hf.2.2 hx_ioo)
    rcases max_choice (f θ) (f b) with hm | hm <;> rw [hm] at hlt_max
    · exact absurd hlt_max (lt_irrefl _)
    · exact hlt_max
  intro a ha b _ hab
  rcases eq_or_lt_of_le (mem_Ici.mp ha) with rfl | hθa
  · exact hgt b hab
  · have hmax := strict_max_principle_Ioo hf.continuous hf.2.2 ⟨hθa, hab⟩
    rcases max_choice (f θ) (f b) with hm | hm <;> rw [hm] at hmax
    · exact absurd ((hgt a hθa).trans hmax) (lt_irrefl _)
    · exact hmax

/-- Every convex-type flux is strictly decreasing on $(-\infty, \theta_l]$. -/
theorem IsConvexTypeFlux.strictAntiOn_Iic {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) :
    StrictAntiOn f (Iic (convexFluxMin f)) := by
  set θ := convexFluxMin f
  obtain ⟨δ, hδ, hmin⟩ := Metric.eventually_nhds_iff.mp hf.isLocalMin_convexFluxMin
  have hgt : ∀ a < θ, f θ < f a := fun a ha ↦ by
    set s := min (δ / 2) ((θ - a) / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos (sub_pos.mpr ha))
    have hx_ioo : θ - s ∈ Ioo a θ :=
      ⟨by linarith [min_le_right (δ / 2) ((θ - a) / 2)], by linarith⟩
    have hx_dist : dist (θ - s) θ < δ := by
      rw [Real.dist_eq, show θ - s - θ = -s by ring, abs_neg, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hlt_max := lt_of_le_of_lt (hmin hx_dist)
      (strict_max_principle_Ioo hf.continuous hf.2.2 hx_ioo)
    rcases max_choice (f a) (f θ) with hm | hm <;> rw [hm] at hlt_max
    · exact hlt_max
    · exact absurd hlt_max (lt_irrefl _)
  intro a _ b hb hab
  rcases eq_or_lt_of_le (mem_Iic.mp hb) with rfl | hbθ
  · exact hgt a hab
  · have hmax := strict_max_principle_Ioo hf.continuous hf.2.2 ⟨hab, hbθ⟩
    rcases max_choice (f a) (f θ) with hm | hm <;> rw [hm] at hmax
    · exact hmax
    · exact absurd ((hgt b hbθ).trans hmax) (lt_irrefl _)

/-- The minimum point `convexFluxMin f` of a convex-type flux is a strict global minimum. -/
theorem IsConvexTypeFlux.lt_of_ne {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) {u : ℝ}
    (hu : u ≠ convexFluxMin f) : f (convexFluxMin f) < f u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · exact hf.strictAntiOn_Iic hlt.le (mem_Iic.mpr le_rfl) hlt
  · exact hf.strictMonoOn_Ici (mem_Ici.mpr le_rfl) hgt.le hgt
/-- Global lower bound $f(\theta_l) \le f(u)$ for a convex-type flux on $\mathbb{R}$. -/
theorem IsConvexTypeFlux.min_le {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) (u : ℝ) :
    f (convexFluxMin f) ≤ f u := by
  by_cases hu : u = convexFluxMin f <;> [rw [hu]; exact (hf.lt_of_ne hu).le]
/-- Stationarity $f'(\theta_l) = 0$ at the canonical minimum of a convex-type flux. -/
theorem IsConvexTypeFlux.deriv_convexFluxMin {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) :
    deriv f (convexFluxMin f) = 0 := hf.isLocalMin_convexFluxMin.deriv_eq_zero

/-- Nonnegativity of $f'(u)$ for $u \ge \theta_l$ on a convex-type flux. -/
theorem IsConvexTypeFlux.deriv_nonneg_of_ge {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) {u : ℝ}
    (hu : convexFluxMin f ≤ u) : 0 ≤ deriv f u := by
  have hsub : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun _ ht ↦ ne_of_gt ht
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (u + t) - f u)) (𝓝[>] 0) (𝓝 (deriv f u)) := by
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (hf.differentiable u).hasDerivAt).mono_left
        (nhdsWithin_mono 0 hsub)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact mul_nonneg (inv_nonneg.mpr ht.le)
    (sub_nonneg.mpr (hf.strictMonoOn_Ici hu (hu.trans (by linarith)) (by linarith)).le)

/-- Nonpositivity of $f'(u)$ for $u \le \theta_l$ on a convex-type flux. -/
theorem IsConvexTypeFlux.deriv_nonpos_of_le {f : ℝ → ℝ} (hf : IsConvexTypeFlux f) {u : ℝ}
    (hu : u ≤ convexFluxMin f) : deriv f u ≤ 0 := by
  have hsub : Iio (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun _ ht ↦ ne_of_lt ht
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (u + t) - f u)) (𝓝[<] 0) (𝓝 (deriv f u)) := by
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (hf.differentiable u).hasDerivAt).mono_left
        (nhdsWithin_mono 0 hsub)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  have hgt := hf.strictAntiOn_Iic ((by linarith : u + t < u).le.trans hu) hu (by linarith)
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.le) (sub_nonneg.mpr hgt.le)

/-- A concave-type flux is $C^1$ on $\mathbb{R}$. -/
theorem IsConcaveTypeFlux.contDiff {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) : ContDiff ℝ 1 f := hf.1
/-- A concave-type flux is differentiable on $\mathbb{R}$. -/
theorem IsConcaveTypeFlux.differentiable {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) :
    Differentiable ℝ f := hf.contDiff.differentiable one_ne_zero
/-- A concave-type flux is continuous on $\mathbb{R}$. -/
theorem IsConcaveTypeFlux.continuous {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) : Continuous f :=
  hf.contDiff.continuous
/-- A concave-type flux has continuous derivative on $\mathbb{R}$. -/
theorem IsConcaveTypeFlux.continuous_deriv {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) :
    Continuous (deriv f) := hf.contDiff.continuous_deriv le_rfl
/-- A concave-type flux attains a local maximum at `concaveFluxMax f`. -/
theorem IsConcaveTypeFlux.isLocalMax_concaveFluxMax {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) :
    IsLocalMax f (concaveFluxMax f) := by
  classical
  rw [concaveFluxMax_def]; split_ifs with h <;> [exact h.choose_spec.1; exact absurd hf.2.1 h]
/-- Any local maximum of a concave-type flux coincides with `concaveFluxMax f`. -/
theorem IsConcaveTypeFlux.eq_concaveFluxMax_of_isLocalMax {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f)
    {θ : ℝ} (hθ : IsLocalMax f θ) : θ = concaveFluxMax f :=
  hf.2.1.unique hθ hf.isLocalMax_concaveFluxMax
/-- Negation duality relating `concaveFluxMax f` and `convexFluxMin (-f)`. -/
theorem IsConcaveTypeFlux.concaveFluxMax_eq_convexFluxMin_neg {f : ℝ → ℝ}
    (hf : IsConcaveTypeFlux f) : concaveFluxMax f = convexFluxMin (-f) :=
  hf.neg.eq_convexFluxMin_of_isLocalMin
    (isLocalMax_iff_isLocalMin_neg.mp hf.isLocalMax_concaveFluxMax)
/-- Identification of `concaveFluxMax f` from strict derivative signs around $\theta$. -/
theorem concaveFluxMax_eq_of_deriv_sign {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (θ : ℝ)
    (hpos : ∀ u < θ, 0 < deriv f u) (hneg : ∀ u > θ, deriv f u < 0) : concaveFluxMax f = θ := by
  rw [(isConcaveTypeFlux_of_deriv_sign hf θ hpos hneg).concaveFluxMax_eq_convexFluxMin_neg]
  exact convexFluxMin_eq_of_deriv_sign (f := -f) hf.neg θ
    (fun u hu ↦ by rw [deriv_neg_apply]; exact neg_lt_zero.mpr (hpos u hu))
    (fun u hu ↦ by rw [deriv_neg_apply]; exact neg_pos.mpr (hneg u hu))

/-- Every concave-type flux is strictly increasing on $(-\infty, \theta_r]$. -/
theorem IsConcaveTypeFlux.strictMonoOn_Iic {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) :
    StrictMonoOn f (Iic (concaveFluxMax f)) := fun _ ha _ hb hab ↦ by
  rw [hf.concaveFluxMax_eq_convexFluxMin_neg] at ha hb
  exact neg_lt_neg_iff.mp (hf.neg.strictAntiOn_Iic ha hb hab)
/-- Every concave-type flux is strictly decreasing on $[\theta_r, \infty)$. -/
theorem IsConcaveTypeFlux.strictAntiOn_Ici {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) :
    StrictAntiOn f (Ici (concaveFluxMax f)) := fun _ ha _ hb hab ↦ by
  rw [hf.concaveFluxMax_eq_convexFluxMin_neg] at ha hb
  exact neg_lt_neg_iff.mp (hf.neg.strictMonoOn_Ici ha hb hab)
/-- The maximum point `concaveFluxMax f` of a concave-type flux is a strict global maximum. -/
theorem IsConcaveTypeFlux.lt_of_ne {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) {u : ℝ}
    (hu : u ≠ concaveFluxMax f) : f u < f (concaveFluxMax f) := by
  rw [hf.concaveFluxMax_eq_convexFluxMin_neg] at hu ⊢
  exact neg_lt_neg_iff.mp (hf.neg.lt_of_ne hu)
/-- Global upper bound $f(u) \le f(\theta_r)$ for a concave-type flux on $\mathbb{R}$. -/
theorem IsConcaveTypeFlux.le_max {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) (u : ℝ) :
    f u ≤ f (concaveFluxMax f) := by
  rw [hf.concaveFluxMax_eq_convexFluxMin_neg]; exact neg_le_neg_iff.mp (hf.neg.min_le u)
/-- Stationarity $f'(\theta_r) = 0$ at the canonical maximum of a concave-type flux. -/
theorem IsConcaveTypeFlux.deriv_concaveFluxMax {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) :
    deriv f (concaveFluxMax f) = 0 := hf.isLocalMax_concaveFluxMax.deriv_eq_zero
/-- Nonnegativity of $f'(u)$ for $u \le \theta_r$ on a concave-type flux. -/
theorem IsConcaveTypeFlux.deriv_nonneg_of_le {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) {u : ℝ}
    (hu : u ≤ concaveFluxMax f) : 0 ≤ deriv f u := by
  rw [hf.concaveFluxMax_eq_convexFluxMin_neg] at hu
  have h := hf.neg.deriv_nonpos_of_le hu; rw [deriv_neg_apply] at h; linarith
/-- Nonpositivity of $f'(u)$ for $u \ge \theta_r$ on a concave-type flux. -/
theorem IsConcaveTypeFlux.deriv_nonpos_of_ge {f : ℝ → ℝ} (hf : IsConcaveTypeFlux f) {u : ℝ}
    (hu : concaveFluxMax f ≤ u) : deriv f u ≤ 0 := by
  rw [hf.concaveFluxMax_eq_convexFluxMin_neg] at hu
  have h := hf.neg.deriv_nonneg_of_ge hu; rw [deriv_neg_apply] at h; linarith
/-- Overcompressibility of any state pair with $u_0 \ge \theta_l$ and $u_1 \ge \theta_r$. -/
theorem isOvercompressive_of_ge_extrema {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ : ℝ}
    (hl : IsConvexTypeFlux fₗ) (hr : IsConcaveTypeFlux fᵣ)
    (hu₀ : convexFluxMin fₗ ≤ u₀) (hu₁ : concaveFluxMax fᵣ ≤ u₁) :
    IsOvercompressive fₗ fᵣ u₀ u₁ :=
  ⟨hl.deriv_nonneg_of_ge hu₀, hr.deriv_nonpos_of_ge hu₁⟩

/-- Pointwise convex-concave flux separation: $f_l$ convex type, $f_r$ concave type, and
$f_r(u) < f_l(u)$ for all $u \in \mathbb{R}$. -/
@[expose] def IsPointwiseSeparatedFluxPair (fₗ fᵣ : ℝ → ℝ) : Prop :=
  IsConvexTypeFlux fₗ ∧ IsConcaveTypeFlux fᵣ ∧ ∀ u : ℝ, fᵣ u < fₗ u
/-- Unfolding identity for `IsPointwiseSeparatedFluxPair`. -/
theorem isPointwiseSeparatedFluxPair_def (fₗ fᵣ : ℝ → ℝ) :
    IsPointwiseSeparatedFluxPair fₗ fᵣ =
      (IsConvexTypeFlux fₗ ∧ IsConcaveTypeFlux fᵣ ∧ ∀ u : ℝ, fᵣ u < fₗ u) := by rfl
/-- Equivalence characterization of `IsPointwiseSeparatedFluxPair`. -/
@[simp, grind =]
theorem isPointwiseSeparatedFluxPair_iff {fₗ fᵣ : ℝ → ℝ} :
    IsPointwiseSeparatedFluxPair fₗ fᵣ ↔
      IsConvexTypeFlux fₗ ∧ IsConcaveTypeFlux fᵣ ∧ ∀ u : ℝ, fᵣ u < fₗ u := Iff.rfl

/-- Uniform convex-concave range separation: $f_l$ convex type, $f_r$ concave type, and
$f_r(\theta_r) < f_l(\theta_l)$. -/
@[expose] def IsUniformlySeparatedFluxPair (fₗ fᵣ : ℝ → ℝ) : Prop :=
  IsConvexTypeFlux fₗ ∧ IsConcaveTypeFlux fᵣ ∧ fᵣ (concaveFluxMax fᵣ) < fₗ (convexFluxMin fₗ)
/-- Unfolding identity for `IsUniformlySeparatedFluxPair`. -/
theorem isUniformlySeparatedFluxPair_def (fₗ fᵣ : ℝ → ℝ) :
    IsUniformlySeparatedFluxPair fₗ fᵣ =
      (IsConvexTypeFlux fₗ ∧ IsConcaveTypeFlux fᵣ ∧
        fᵣ (concaveFluxMax fᵣ) < fₗ (convexFluxMin fₗ)) := by rfl
/-- Equivalence characterization of `IsUniformlySeparatedFluxPair`. -/
@[simp, grind =]
theorem isUniformlySeparatedFluxPair_iff {fₗ fᵣ : ℝ → ℝ} :
    IsUniformlySeparatedFluxPair fₗ fᵣ ↔
      IsConvexTypeFlux fₗ ∧ IsConcaveTypeFlux fᵣ ∧
        fᵣ (concaveFluxMax fᵣ) < fₗ (convexFluxMin fₗ) := Iff.rfl

/-- Global dominance $f_r(v) < f_l(u)$ under `IsUniformlySeparatedFluxPair`. -/
theorem IsUniformlySeparatedFluxPair.lt_all {fₗ fᵣ : ℝ → ℝ}
    (h : IsUniformlySeparatedFluxPair fₗ fᵣ) (u v : ℝ) : fᵣ v < fₗ u :=
  (h.2.1.le_max v).trans_lt (h.2.2.trans_le (h.1.min_le u))
/-- Uniform range separation implies pointwise separation. -/
theorem IsUniformlySeparatedFluxPair.toPointwise {fₗ fᵣ : ℝ → ℝ}
    (h : IsUniformlySeparatedFluxPair fₗ fᵣ) : IsPointwiseSeparatedFluxPair fₗ fᵣ :=
  ⟨h.1, h.2.1, fun u ↦ h.lt_all u u⟩
/-- Strict positivity of `rhDeficit` under `IsUniformlySeparatedFluxPair`. -/
theorem IsUniformlySeparatedFluxPair.rhDeficit_pos {fₗ fᵣ : ℝ → ℝ}
    (h : IsUniformlySeparatedFluxPair fₗ fᵣ) (u₀ u₁ : ℝ) : 0 < rhDeficit fₗ fᵣ u₀ u₁ :=
  sub_pos.mpr (h.lt_all u₀ u₁)
/-- Global absence of Rankine--Hugoniot pairs under `IsUniformlySeparatedFluxPair`. -/
theorem IsUniformlySeparatedFluxPair.not_isRankineHugoniotPair {fₗ fᵣ : ℝ → ℝ}
    (h : IsUniformlySeparatedFluxPair fₗ fᵣ) (uMinus uPlus : ℝ) :
    ¬ IsRankineHugoniotPair fₗ fᵣ uMinus uPlus :=
  not_isRankineHugoniotPair_iff_rhDeficit_ne_zero.mpr (h.rhDeficit_pos uMinus uPlus).ne'

/-! #### Concrete Model Flux Geometries -/

/-- Left model flux $f_l(u) = u^2 + 1$ for Geometry A. -/
def fig1CaseALeft (u : ℝ) : ℝ := u ^ 2 + 1
/-- Right model flux $f_r(u) = \frac{1}{2(u^2 + 1)}$ for Geometry A. -/
def fig1CaseARight (u : ℝ) : ℝ := 1 / (2 * (u ^ 2 + 1))
/-- Left model flux $f_l(u) = u^2 + 1$ for Geometry B. -/
def fig1CaseBLeft (u : ℝ) : ℝ := u ^ 2 + 1
/-- Right model flux $f_r(u) = \frac{-1}{u^2 + 1}$ for Geometry B. -/
def fig1CaseBRight (u : ℝ) : ℝ := -1 / (u ^ 2 + 1)
/-- Left model flux $f_l(u) = \frac{1}{u^2 + 1}$ for Geometry C. -/
def fig1CaseCLeft (u : ℝ) : ℝ := 1 / (u ^ 2 + 1)
/-- Right model flux $f_r(u) = -\frac{1}{u^2 + 1}$ for Geometry C. -/
def fig1CaseCRight (u : ℝ) : ℝ := -(1 / (u ^ 2 + 1))
/-- Left model flux $f_l(u) = -(u^2 + 1)$ for Geometry D. -/
def fig1CaseDLeft (u : ℝ) : ℝ := -(u ^ 2 + 1)
/-- Right model flux $f_r(u) = \frac{1}{u^2 + 1}$ for Geometry D. -/
def fig1CaseDRight (u : ℝ) : ℝ := 1 / (u ^ 2 + 1)

private lemma contDiff_sq_add_one : ContDiff ℝ 1 (fun u : ℝ ↦ u ^ 2 + 1) :=
  (contDiff_fun_id.pow 2).add contDiff_const
private lemma hasDerivAt_sq_add_one (u : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * u) u := by
  simpa using (hasDerivAt_pow 2 u).add_const (1 : ℝ)
private lemma contDiff_inv_sq_add_one : ContDiff ℝ 1 (fun u : ℝ ↦ 1 / (u ^ 2 + 1)) :=
  contDiff_const.div contDiff_sq_add_one fun u ↦ by positivity
private lemma hasDerivAt_inv_sq_add_one (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) (-(2 * u) / (u ^ 2 + 1) ^ 2) u := by
  have hpos : u ^ 2 + 1 ≠ 0 := by positivity
  have h := (hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_sq_add_one u) hpos
  simp only [zero_mul, one_mul, zero_sub] at h; exact h

/-- `fig1CaseALeft` ($u \mapsto u^2 + 1$) is a convex-type flux. -/
theorem isConvexTypeFlux_fig1CaseALeft : IsConvexTypeFlux fig1CaseALeft :=
  isConvexTypeFlux_of_deriv_sign contDiff_sq_add_one 0
    (fun u hu ↦ by
      change deriv (fun x : ℝ ↦ x ^ 2 + 1) u < 0; rw [(hasDerivAt_sq_add_one u).deriv]; linarith)
    (fun u hu ↦ by
      change 0 < deriv (fun x : ℝ ↦ x ^ 2 + 1) u; rw [(hasDerivAt_sq_add_one u).deriv]; linarith)
/-- Canonical minimum of `fig1CaseALeft` equals $0$. -/
theorem convexFluxMin_fig1CaseALeft : convexFluxMin fig1CaseALeft = 0 :=
  convexFluxMin_eq_of_deriv_sign contDiff_sq_add_one 0
    (fun u hu ↦ by
      change deriv (fun x : ℝ ↦ x ^ 2 + 1) u < 0; rw [(hasDerivAt_sq_add_one u).deriv]; linarith)
    (fun u hu ↦ by
      change 0 < deriv (fun x : ℝ ↦ x ^ 2 + 1) u; rw [(hasDerivAt_sq_add_one u).deriv]; linarith)
/-- `fig1CaseCLeft` ($u \mapsto \frac{1}{u^2 + 1}$) is a concave-type flux. -/
theorem isConcaveTypeFlux_fig1CaseCLeft : IsConcaveTypeFlux fig1CaseCLeft :=
  isConcaveTypeFlux_of_deriv_sign contDiff_inv_sq_add_one 0
    (fun u hu ↦ by
      change 0 < deriv (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) u
      rw [(hasDerivAt_inv_sq_add_one u).deriv]; exact div_pos (by linarith) (by positivity))
    (fun u hu ↦ by
      change deriv (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) u < 0
      rw [(hasDerivAt_inv_sq_add_one u).deriv]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity))
/-- Canonical maximum of `fig1CaseCLeft` equals $0$. -/
theorem concaveFluxMax_fig1CaseCLeft : concaveFluxMax fig1CaseCLeft = 0 :=
  concaveFluxMax_eq_of_deriv_sign contDiff_inv_sq_add_one 0
    (fun u hu ↦ by
      change 0 < deriv (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) u
      rw [(hasDerivAt_inv_sq_add_one u).deriv]; exact div_pos (by linarith) (by positivity))
    (fun u hu ↦ by
      change deriv (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) u < 0
      rw [(hasDerivAt_inv_sq_add_one u).deriv]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity))

private lemma fig1CaseARight_eq_half_mul :
    fig1CaseARight = fun u : ℝ ↦ (1 / 2 : ℝ) * (1 / (u ^ 2 + 1)) := by
  ext u; simp only [fig1CaseARight]; field_simp

/-- `fig1CaseARight` ($u \mapsto \frac{1}{2(u^2 + 1)}$) is a concave-type flux. -/
theorem isConcaveTypeFlux_fig1CaseARight : IsConcaveTypeFlux fig1CaseARight := by
  rw [fig1CaseARight_eq_half_mul]
  refine isConcaveTypeFlux_of_deriv_sign (contDiff_const.mul contDiff_inv_sq_add_one) 0
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [((hasDerivAt_inv_sq_add_one u).const_mul (1 / 2 : ℝ)).deriv]
    exact mul_pos (by norm_num) (div_pos (by linarith) (by positivity))
  · rw [((hasDerivAt_inv_sq_add_one u).const_mul (1 / 2 : ℝ)).deriv]
    exact mul_neg_of_pos_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by linarith) (by positivity))
/-- Canonical maximum of `fig1CaseARight` equals $0$. -/
theorem concaveFluxMax_fig1CaseARight : concaveFluxMax fig1CaseARight = 0 := by
  rw [fig1CaseARight_eq_half_mul]
  refine concaveFluxMax_eq_of_deriv_sign (contDiff_const.mul contDiff_inv_sq_add_one) 0
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [((hasDerivAt_inv_sq_add_one u).const_mul (1 / 2 : ℝ)).deriv]
    exact mul_pos (by norm_num) (div_pos (by linarith) (by positivity))
  · rw [((hasDerivAt_inv_sq_add_one u).const_mul (1 / 2 : ℝ)).deriv]
    exact mul_neg_of_pos_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by linarith) (by positivity))

/-- Geometry A satisfies uniform convex-concave range separation. -/
theorem isUniformlySeparatedFluxPair_fig1CaseA :
    IsUniformlySeparatedFluxPair fig1CaseALeft fig1CaseARight := by
  refine ⟨isConvexTypeFlux_fig1CaseALeft, isConcaveTypeFlux_fig1CaseARight, ?_⟩
  rw [concaveFluxMax_fig1CaseARight, convexFluxMin_fig1CaseALeft]
  norm_num [fig1CaseALeft, fig1CaseARight]
/-- Geometry A admits no Rankine--Hugoniot state pair. -/
theorem not_isRankineHugoniotPair_fig1CaseA (uMinus uPlus : ℝ) :
    ¬ IsRankineHugoniotPair fig1CaseALeft fig1CaseARight uMinus uPlus :=
  isUniformlySeparatedFluxPair_fig1CaseA.not_isRankineHugoniotPair uMinus uPlus
/-- `fig1CaseBLeft` ($u \mapsto u^2 + 1$) is a convex-type flux. -/
theorem isConvexTypeFlux_fig1CaseBLeft : IsConvexTypeFlux fig1CaseBLeft :=
  isConvexTypeFlux_fig1CaseALeft
/-- `fig1CaseBRight` ($u \mapsto \frac{-1}{u^2 + 1}$) is a convex-type flux. -/
theorem isConvexTypeFlux_fig1CaseBRight : IsConvexTypeFlux fig1CaseBRight := by
  have heq : fig1CaseBRight = -fig1CaseCLeft := by
    ext u; simp only [fig1CaseBRight, fig1CaseCLeft, Pi.neg_apply, neg_div]
  rw [heq]; exact isConcaveTypeFlux_fig1CaseCLeft.neg
/-- Geometry B (convex-convex with disjoint ranges) admits no Rankine--Hugoniot state pair. -/
theorem not_isRankineHugoniotPair_fig1CaseB (uMinus uPlus : ℝ) :
    ¬ IsRankineHugoniotPair fig1CaseBLeft fig1CaseBRight uMinus uPlus := by
  rw [isRankineHugoniotPair_iff]
  have hl : 0 < fig1CaseBLeft uMinus := by simp only [fig1CaseBLeft]; positivity
  have hr : fig1CaseBRight uPlus < 0 := by
    simp only [fig1CaseBRight]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith
/-- `fig1CaseCRight` ($u \mapsto -\frac{1}{u^2 + 1}$) is a convex-type flux. -/
theorem isConvexTypeFlux_fig1CaseCRight : IsConvexTypeFlux fig1CaseCRight :=
  isConcaveTypeFlux_fig1CaseCLeft.neg
/-- Geometry C (concave-convex with disjoint ranges) admits no Rankine--Hugoniot state pair. -/
theorem not_isRankineHugoniotPair_fig1CaseC (uMinus uPlus : ℝ) :
    ¬ IsRankineHugoniotPair fig1CaseCLeft fig1CaseCRight uMinus uPlus := by
  rw [isRankineHugoniotPair_iff]
  have hl : 0 < fig1CaseCLeft uMinus := by simp only [fig1CaseCLeft]; positivity
  have hr : fig1CaseCRight uPlus < 0 := by
    simp only [fig1CaseCRight]; exact neg_lt_zero.mpr (by positivity)
  linarith
/-- `fig1CaseDLeft` ($u \mapsto -(u^2 + 1)$) is a concave-type flux. -/
theorem isConcaveTypeFlux_fig1CaseDLeft : IsConcaveTypeFlux fig1CaseDLeft :=
  isConvexTypeFlux_fig1CaseALeft.neg
/-- `fig1CaseDRight` ($u \mapsto \frac{1}{u^2 + 1}$) is a concave-type flux. -/
theorem isConcaveTypeFlux_fig1CaseDRight : IsConcaveTypeFlux fig1CaseDRight :=
  isConcaveTypeFlux_fig1CaseCLeft
/-- Geometry D (concave-concave with disjoint ranges) admits no Rankine--Hugoniot state pair. -/
theorem not_isRankineHugoniotPair_fig1CaseD (uMinus uPlus : ℝ) :
    ¬ IsRankineHugoniotPair fig1CaseDLeft fig1CaseDRight uMinus uPlus := by
  rw [isRankineHugoniotPair_iff]
  have hl : fig1CaseDLeft uMinus < 0 := by
    simp only [fig1CaseDLeft]; exact neg_lt_zero.mpr (by positivity)
  have hr : 0 < fig1CaseDRight uPlus := by simp only [fig1CaseDRight]; positivity
  linarith

/-! ### 4. Power Growth at Infinity and Filter Power Scaling -/

/-- Power-growth asymptotic $f(u) \sim u^\nu$ as $u \to +\infty$. -/
def HasPowerGrowthAtTop (f : ℝ → ℝ) (ν : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun u : ℝ ↦ f u / Real.rpow u ν) atTop (𝓝 c)
/-- Unfolding identity for `HasPowerGrowthAtTop`. -/
theorem hasPowerGrowthAtTop_def (f : ℝ → ℝ) (ν : ℝ) :
    HasPowerGrowthAtTop f ν =
      (∃ c : ℝ, 0 < c ∧ Tendsto (fun u : ℝ ↦ f u / Real.rpow u ν) atTop (𝓝 c)) := by rfl
/-- Equivalence characterization of `HasPowerGrowthAtTop`. -/
@[simp, grind =]
theorem hasPowerGrowthAtTop_iff {f : ℝ → ℝ} {ν : ℝ} :
    HasPowerGrowthAtTop f ν ↔
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun u : ℝ ↦ f u / Real.rpow u ν) atTop (𝓝 c) := Iff.rfl

/-- Signed power-growth asymptotic $f(u) \sim \chi u^\nu$ as $u \to +\infty$. -/
def HasSignedPowerGrowthAtTop (f : ℝ → ℝ) (χ ν : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun u : ℝ ↦ f u / (χ * Real.rpow u ν)) atTop (𝓝 c)
/-- Unfolding identity for `HasSignedPowerGrowthAtTop`. -/
theorem hasSignedPowerGrowthAtTop_def (f : ℝ → ℝ) (χ ν : ℝ) :
    HasSignedPowerGrowthAtTop f χ ν =
      (∃ c : ℝ, 0 < c ∧ Tendsto (fun u : ℝ ↦ f u / (χ * Real.rpow u ν)) atTop (𝓝 c)) := by rfl
/-- Equivalence characterization of `HasSignedPowerGrowthAtTop`. -/
@[simp, grind =]
theorem hasSignedPowerGrowthAtTop_iff {f : ℝ → ℝ} {χ ν : ℝ} :
    HasSignedPowerGrowthAtTop f χ ν ↔
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun u : ℝ ↦ f u / (χ * Real.rpow u ν)) atTop (𝓝 c) := Iff.rfl
/-- For $\chi = 1$, signed power growth coincides with positive power growth. -/
theorem hasSignedPowerGrowthAtTop_one_iff {f : ℝ → ℝ} {ν : ℝ} :
    HasSignedPowerGrowthAtTop f 1 ν ↔ HasPowerGrowthAtTop f ν := by
  simp [HasSignedPowerGrowthAtTop, HasPowerGrowthAtTop]
/-- For $\chi = -1$, signed power growth of $f$ coincides with positive power growth of $-f$. -/
theorem hasSignedPowerGrowthAtTop_neg_one_iff {f : ℝ → ℝ} {ν : ℝ} :
    HasSignedPowerGrowthAtTop f (-1) ν ↔ HasPowerGrowthAtTop (-f) ν := by
  simp only [HasSignedPowerGrowthAtTop, HasPowerGrowthAtTop, Pi.neg_apply]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  have heq : (fun u : ℝ ↦ f u / (-1 * Real.rpow u ν)) = fun u : ℝ ↦ -f u / Real.rpow u ν := by
    ext u; ring
  rw [heq]

/-- Right-sided small-parameter power scaling $w(\varepsilon) \sim \varepsilon^{-\alpha}$ as
$\varepsilon \to 0^+$. -/
def HasFilterPowerScale (w : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun ε : ℝ ↦ w ε / Real.rpow ε (-α)) (𝓝[>] 0) (𝓝 c)
/-- Unfolding identity for `HasFilterPowerScale`. -/
theorem hasFilterPowerScale_def (w : ℝ → ℝ) (α : ℝ) :
    HasFilterPowerScale w α =
      (∃ c : ℝ, 0 < c ∧ Tendsto (fun ε : ℝ ↦ w ε / Real.rpow ε (-α)) (𝓝[>] 0) (𝓝 c)) := by rfl
/-- Equivalence characterization of `HasFilterPowerScale`. -/
@[simp, grind =]
theorem hasFilterPowerScale_iff {w : ℝ → ℝ} {α : ℝ} :
    HasFilterPowerScale w α ↔
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun ε : ℝ ↦ w ε / Real.rpow ε (-α)) (𝓝[>] 0) (𝓝 c) := Iff.rfl

/-- Pure power profile $w(\varepsilon) = \xi \varepsilon^{-\alpha}$ ($\xi > 0$) satisfies
`HasFilterPowerScale w α`. -/
theorem hasFilterPowerScale_const_mul_rpow {ξ α : ℝ} (hξ : 0 < ξ) :
    HasFilterPowerScale (fun ε : ℝ ↦ ξ * Real.rpow ε (-α)) α := by
  refine ⟨ξ, hξ, (tendsto_const_nhds (x := ξ)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (mul_div_cancel_right₀ ξ (Real.rpow_pos_of_pos hε (-α)).ne').symm

private lemma tendsto_rpow_pos_nhdsGT_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ε : ℝ ↦ Real.rpow ε β) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hβ)).inv_tendsto_atTop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  change (ε ^ (-β))⁻¹ = ε ^ β
  rw [Real.rpow_neg hε.le, inv_inv]

/-- Perturbed power profile $w(\varepsilon) = u_0 + \xi \varepsilon^{-\alpha}$ ($\xi, \alpha > 0$)
satisfies `HasFilterPowerScale w α`. -/
theorem hasFilterPowerScale_add_const_mul_rpow (u₀ : ℝ) {ξ α : ℝ} (hξ : 0 < ξ) (hα : 0 < α) :
    HasFilterPowerScale (fun ε : ℝ ↦ u₀ + ξ * Real.rpow ε (-α)) α := by
  refine ⟨ξ, hξ, ?_⟩
  have hsum : Tendsto (fun ε : ℝ ↦ u₀ * Real.rpow ε α + ξ) (𝓝[>] 0) (𝓝 (u₀ * 0 + ξ)) :=
    ((tendsto_rpow_pos_nhdsGT_zero hα).const_mul u₀).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hpos : 0 < ε ^ (-α) := Real.rpow_pos_of_pos hε (-α)
  simp only [Real.rpow_eq_pow]
  rw [add_div, mul_div_cancel_right₀ ξ hpos.ne', Real.rpow_neg hε.le, div_inv_eq_mul]

/-- Eventual strict positivity under `HasFilterPowerScale w α`. -/
theorem HasFilterPowerScale.eventually_pos {w : ℝ → ℝ} {α : ℝ} (hw : HasFilterPowerScale w α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < w ε := by
  obtain ⟨c, hc, hlim⟩ := hw
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (Ioi_mem_nhds hc)] with ε (hε : 0 < ε) hquot
  have hrpow : 0 < Real.rpow ε (-α) := Real.rpow_pos_of_pos hε (-α)
  rw [(div_mul_cancel₀ (w ε) hrpow.ne').symm]; exact mul_pos hquot hrpow
/-- Eventual identity $|w(\varepsilon)| = w(\varepsilon)$ under `HasFilterPowerScale w α`. -/
theorem HasFilterPowerScale.eventually_abs_eq {w : ℝ → ℝ} {α : ℝ} (hw : HasFilterPowerScale w α) :
    (fun ε : ℝ ↦ |w ε|) =ᶠ[𝓝[>] 0] w := hw.eventually_pos.mono fun _ hε ↦ abs_of_pos hε

/-- Divergence $w(\varepsilon) \to +\infty$ as $\varepsilon \to 0^+$ when $\alpha > 0$. -/
theorem HasFilterPowerScale.tendsto_atTop_of_pos {w : ℝ → ℝ} {α : ℝ}
    (hw : HasFilterPowerScale w α) (hα : 0 < α) : Tendsto w (𝓝[>] 0) atTop := by
  obtain ⟨c, hc, hlim⟩ := hw
  refine (Filter.Tendsto.pos_mul_atTop hc hlim
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hα))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact div_mul_cancel₀ (w ε) (Real.rpow_pos_of_pos hε (-α)).ne'
/-- Divergence $|w(\varepsilon)| \to +\infty$ as $\varepsilon \to 0^+$ when $\alpha > 0$. -/
theorem HasFilterPowerScale.tendsto_abs_atTop_of_pos {w : ℝ → ℝ} {α : ℝ}
    (hw : HasFilterPowerScale w α) (hα : 0 < α) : Tendsto (fun ε : ℝ ↦ |w ε|) (𝓝[>] 0) atTop :=
  tendsto_atTop_mono (fun ε ↦ le_abs_self (w ε)) (hw.tendsto_atTop_of_pos hα)
/-- Finite positive limit of $w(\varepsilon)$ as $\varepsilon \to 0^+$ when $\alpha = 0$. -/
theorem HasFilterPowerScale.exists_tendsto_nhds_of_eq_zero {w : ℝ → ℝ} {α : ℝ}
    (hw : HasFilterPowerScale w α) (hα : α = 0) :
    ∃ c : ℝ, 0 < c ∧ Tendsto w (𝓝[>] 0) (𝓝 c) := by
  subst hα; obtain ⟨c, hc, hlim⟩ := hw; exact ⟨c, hc, by simpa using hlim⟩

/-- Vanishing mass $\varepsilon w(\varepsilon) \to 0$ as $\varepsilon \to 0^+$ when $\alpha < 1$. -/
theorem HasFilterPowerScale.tendsto_mul_zero_of_lt_one {w : ℝ → ℝ} {α : ℝ}
    (hw : HasFilterPowerScale w α) (hα : α < 1) :
    Tendsto (fun ε : ℝ ↦ ε * w ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, _, hlim⟩ := hw
  have hprod := hlim.mul (tendsto_rpow_pos_nhdsGT_zero (sub_pos.mpr hα))
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hpos : 0 < ε ^ (-α) := Real.rpow_pos_of_pos hε (-α)
  simp only [Real.rpow_eq_pow]; rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one]
  calc
    w ε / ε ^ (-α) * (ε * ε ^ (-α)) = ε * (w ε / ε ^ (-α) * ε ^ (-α)) := by ring
    _ = ε * w ε := by rw [div_mul_cancel₀ (w ε) hpos.ne']
/-- Vanishing $\varepsilon |w(\varepsilon)| \to 0$ as $\varepsilon \to 0^+$ when $\alpha < 1$. -/
theorem HasFilterPowerScale.tendsto_mul_abs_zero_of_lt_one {w : ℝ → ℝ} {α : ℝ}
    (hw : HasFilterPowerScale w α) (hα : α < 1) :
    Tendsto (fun ε : ℝ ↦ ε * |w ε|) (𝓝[>] 0) (𝓝 0) :=
  (hw.tendsto_mul_zero_of_lt_one hα).congr'
    (hw.eventually_abs_eq.symm.mono fun _ hε ↦ congrArg _ hε)
/-- Positive finite limit of $\varepsilon w(\varepsilon)$ as $\varepsilon \to 0^+$ when
$\alpha = 1$. -/
theorem HasFilterPowerScale.exists_tendsto_mul_nhds_of_eq_one {w : ℝ → ℝ} {α : ℝ}
    (hw : HasFilterPowerScale w α) (hα : α = 1) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun ε : ℝ ↦ ε * w ε) (𝓝[>] 0) (𝓝 c) := by
  subst hα; obtain ⟨c, hc, hlim⟩ := hw; refine ⟨c, hc, hlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
  simp only [Real.rpow_eq_pow, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
/-- Divergence of $\varepsilon w(\varepsilon)$ to $+\infty$ when $1 < \alpha$. -/
theorem HasFilterPowerScale.tendsto_mul_atTop_of_one_lt {w : ℝ → ℝ} {α : ℝ}
    (hw : HasFilterPowerScale w α) (hα : 1 < α) :
    Tendsto (fun ε : ℝ ↦ ε * w ε) (𝓝[>] 0) atTop := by
  obtain ⟨c, hc, hlim⟩ := hw
  refine (Filter.Tendsto.pos_mul_atTop hc hlim
    (tendsto_rpow_neg_nhdsGT_zero (sub_lt_zero.mpr hα))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hpos : 0 < ε ^ (-α) := Real.rpow_pos_of_pos hε (-α)
  simp only [Real.rpow_eq_pow]; rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one]
  calc
    w ε / ε ^ (-α) * (ε * ε ^ (-α)) = ε * (w ε / ε ^ (-α) * ε ^ (-α)) := by ring
    _ = ε * w ε := by rw [div_mul_cancel₀ (w ε) hpos.ne']

/-! ### 5. Spacetime Distributions, Ray-Supported Dirac Measure, and Conservation Residual -/

/-- One-dimensional Lebesgue pushforward measure along the spacetime ray $t \mapsto (c t, t)$. -/
def rayMeasure (c : ℝ) : Measure (ℝ × ℝ) := Measure.map (fun t : ℝ ↦ (c * t, t)) volume
/-- Unfolding identity for `rayMeasure`. -/
theorem rayMeasure_def (c : ℝ) :
    rayMeasure c = Measure.map (fun t : ℝ ↦ (c * t, t)) volume := by rfl
private lemma measurable_rayEmbed (c : ℝ) : Measurable (fun t : ℝ ↦ (c * t, t)) :=
  (measurable_const.mul measurable_id).prodMk measurable_id

/-- `rayMeasure c` assigns finite mass to every compact subset of $\mathbb{R}^2$. -/
theorem isFiniteMeasureOnCompacts_rayMeasure (c : ℝ) :
    IsFiniteMeasureOnCompacts (rayMeasure c) where
  lt_top_of_isCompact K hK := by
    rw [rayMeasure_def, Measure.map_apply (measurable_rayEmbed c) hK.isClosed.measurableSet]
    have hsub : (fun t : ℝ ↦ (c * t, t)) ⁻¹' K ⊆ Prod.snd '' K := fun t ht ↦ ⟨(c * t, t), ht, rfl⟩
    exact lt_of_le_of_lt (measure_mono hsub) (hK.image continuous_snd).measure_lt_top

/-- Local integrability of continuous time weights $(x, t) \mapsto k(t)$ against `rayMeasure c`. -/
theorem locallyIntegrableOn_rayMeasure_snd (ω : Opens (ℝ × ℝ)) (c : ℝ) {k : ℝ → ℝ}
    (hk : Continuous k) : LocallyIntegrableOn (fun p : ℝ × ℝ ↦ k p.2) ω (rayMeasure c) := by
  let _ : IsFiniteMeasureOnCompacts (rayMeasure c) := isFiniteMeasureOnCompacts_rayMeasure c
  rw [locallyIntegrableOn_iff ω.isOpen.isLocallyClosed]
  exact fun _ _ hK ↦ (hk.comp continuous_snd).continuousOn.integrableOn_compact hK

/-- Weighted Dirac distribution $k(t) \delta(x - c t)$ supported on the ray $x = c t$. -/
def rayDirac (ω : Opens (ℝ × ℝ)) (c : ℝ) (k : ℝ → ℝ) : Distribution ω ℝ ⊤ :=
  Distribution.ofFun ω (fun p : ℝ × ℝ ↦ k p.2) (rayMeasure c) ⊤
/-- Unfolding identity for `rayDirac`. -/
theorem rayDirac_def (ω : Opens (ℝ × ℝ)) (c : ℝ) (k : ℝ → ℝ) :
    rayDirac ω c k = Distribution.ofFun ω (fun p : ℝ × ℝ ↦ k p.2) (rayMeasure c) ⊤ := by rfl
/-- Evaluation of `rayDirac ω c k` on a test function $\varphi$ for continuous $k$. -/
theorem rayDirac_apply {ω : Opens (ℝ × ℝ)} {c : ℝ} {k : ℝ → ℝ} (hk : Continuous k)
    (φ : TestFunction ω ℝ ⊤) : rayDirac ω c k φ = ∫ t : ℝ, k t * φ (c * t, t) := by
  rw [rayDirac_def, Distribution.ofFun_apply (locallyIntegrableOn_rayMeasure_snd ω c hk),
    rayMeasure_def]
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p • k p.2)
      (Measure.map (fun t : ℝ ↦ (c * t, t)) volume) :=
    (φ.continuous.smul (hk.comp continuous_snd)).aestronglyMeasurable
  rw [integral_map (measurable_rayEmbed c).aemeasurable hmeas]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [smul_eq_mul, mul_comm])
/-- On `upperHalfPlane`, `rayDirac` integrates over positive times $t \in (0, \infty)$. -/
theorem rayDirac_upperHalfPlane_apply {c : ℝ} {k : ℝ → ℝ} (hk : Continuous k)
    (φ : TestFunction upperHalfPlane ℝ ⊤) :
    rayDirac upperHalfPlane c k φ = ∫ t in Ioi (0 : ℝ), k t * φ (c * t, t) := by
  rw [rayDirac_apply hk φ]; symm
  refine setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun t ht ↦ ?_)
  have hnot : (c * t, t) ∉ (upperHalfPlane : Set (ℝ × ℝ)) := by simpa [mem_upperHalfPlane] using ht
  have hz : φ (c * t, t) = 0 := φ.zero_on_compl hnot; simp [hz]

/-- Weak-star convergence of a net of distributions in $\mathcal{D}'(\omega, \mathbb{R})$ to $S$
as $\varepsilon \to 0^+$. -/
@[expose] def TendstoDist {ω : Opens (ℝ × ℝ)} (T : ℝ → Distribution ω ℝ ⊤)
    (S : Distribution ω ℝ ⊤) : Prop :=
  ∀ φ : TestFunction ω ℝ ⊤, Tendsto (fun ε : ℝ ↦ T ε φ) (𝓝[>] 0) (𝓝 (S φ))
/-- Unfolding identity for `TendstoDist`. -/
theorem tendstoDist_def {ω : Opens (ℝ × ℝ)} (T : ℝ → Distribution ω ℝ ⊤)
    (S : Distribution ω ℝ ⊤) :
    TendstoDist T S =
      (∀ φ : TestFunction ω ℝ ⊤, Tendsto (fun ε : ℝ ↦ T ε φ) (𝓝[>] 0) (𝓝 (S φ))) := by rfl
/-- Equivalence characterization of `TendstoDist`. -/
@[simp, grind =]
theorem tendstoDist_iff {ω : Opens (ℝ × ℝ)} {T : ℝ → Distribution ω ℝ ⊤}
    {S : Distribution ω ℝ ⊤} :
    TendstoDist T S ↔
      ∀ φ : TestFunction ω ℝ ⊤, Tendsto (fun ε : ℝ ↦ T ε φ) (𝓝[>] 0) (𝓝 (S φ)) := Iff.rfl
/-- Addition of distributionally convergent nets. -/
theorem TendstoDist.add {ω : Opens (ℝ × ℝ)} {T₁ T₂ : ℝ → Distribution ω ℝ ⊤}
    {S₁ S₂ : Distribution ω ℝ ⊤} (h₁ : TendstoDist T₁ S₁) (h₂ : TendstoDist T₂ S₂) :
    TendstoDist (fun ε ↦ T₁ ε + T₂ ε) (S₁ + S₂) := fun φ ↦ (h₁ φ).add (h₂ φ)
/-- Subtraction of distributionally convergent nets. -/
theorem TendstoDist.sub {ω : Opens (ℝ × ℝ)} {T₁ T₂ : ℝ → Distribution ω ℝ ⊤}
    {S₁ S₂ : Distribution ω ℝ ⊤} (h₁ : TendstoDist T₁ S₁) (h₂ : TendstoDist T₂ S₂) :
    TendstoDist (fun ε ↦ T₁ ε - T₂ ε) (S₁ - S₂) := fun φ ↦ (h₁ φ).sub (h₂ φ)
/-- Uniqueness of distributional limits as $\varepsilon \to 0^+$. -/
theorem TendstoDist.unique {ω : Opens (ℝ × ℝ)} {T : ℝ → Distribution ω ℝ ⊤}
    {S₁ S₂ : Distribution ω ℝ ⊤} (h₁ : TendstoDist T S₁) (h₂ : TendstoDist T S₂) : S₁ = S₂ := by
  ext φ; exact tendsto_nhds_unique (h₁ φ) (h₂ φ)

/-- Distributional asymptotic equivalence $T_1 \approx T_2$ of nets in
$\mathcal{D}'(\omega, \mathbb{R})$ as $\varepsilon \to 0^+$. -/
def DistEquiv {ω : Opens (ℝ × ℝ)} (T₁ T₂ : ℝ → Distribution ω ℝ ⊤) : Prop :=
  TendstoDist (fun ε ↦ T₁ ε - T₂ ε) 0
/-- Unfolding identity for `DistEquiv`. -/
theorem distEquiv_def {ω : Opens (ℝ × ℝ)} (T₁ T₂ : ℝ → Distribution ω ℝ ⊤) :
    DistEquiv T₁ T₂ = TendstoDist (fun ε ↦ T₁ ε - T₂ ε) 0 := by rfl
/-- Test-function characterization of `DistEquiv`. -/
theorem distEquiv_iff_forall {ω : Opens (ℝ × ℝ)} {T₁ T₂ : ℝ → Distribution ω ℝ ⊤} :
    DistEquiv T₁ T₂ ↔
      ∀ φ : TestFunction ω ℝ ⊤, Tendsto (fun ε : ℝ ↦ T₁ ε φ - T₂ ε φ) (𝓝[>] 0) (𝓝 0) := Iff.rfl
/-- Reflexivity of `DistEquiv`. -/
@[refl]
theorem DistEquiv.refl {ω : Opens (ℝ × ℝ)} (T : ℝ → Distribution ω ℝ ⊤) : DistEquiv T T := by
  intro φ; simp
/-- Symmetry of `DistEquiv`. -/
@[symm]
theorem DistEquiv.symm {ω : Opens (ℝ × ℝ)} {T₁ T₂ : ℝ → Distribution ω ℝ ⊤}
    (h : DistEquiv T₁ T₂) : DistEquiv T₂ T₁ := by
  rw [distEquiv_iff_forall] at h ⊢; exact fun φ ↦ by simpa using (h φ).neg
/-- Transitivity of `DistEquiv`. -/
@[trans]
theorem DistEquiv.trans {ω : Opens (ℝ × ℝ)} {T₁ T₂ T₃ : ℝ → Distribution ω ℝ ⊤}
    (h₁₂ : DistEquiv T₁ T₂) (h₂₃ : DistEquiv T₂ T₃) : DistEquiv T₁ T₃ := by
  rw [distEquiv_iff_forall] at h₁₂ h₂₃ ⊢
  intro φ; have hsum := (h₁₂ φ).add (h₂₃ φ); rw [add_zero] at hsum
  exact hsum.congr fun _ ↦ by ring
/-- Two convergent distributional nets are `DistEquiv` if and only if their limits coincide. -/
theorem distEquiv_iff_same_limit {ω : Opens (ℝ × ℝ)} {T₁ T₂ : ℝ → Distribution ω ℝ ⊤}
    {S₁ S₂ : Distribution ω ℝ ⊤} (h₁ : TendstoDist T₁ S₁) (h₂ : TendstoDist T₂ S₂) :
    DistEquiv T₁ T₂ ↔ S₁ = S₂ := by
  refine ⟨fun heq ↦ sub_eq_zero.mp ((h₁.sub h₂).unique heq), fun hS ↦ ?_⟩
  subst hS; rw [distEquiv_def, ← sub_self S₁]; exact h₁.sub h₂

/-- Distributional conservation-law residual $\partial_t u + \partial_x f(x, u)$ in
$\mathcal{D}'(\omega, \mathbb{R})$. -/
def conservationResidual (ω : Opens (ℝ × ℝ)) (fₗ fᵣ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    Distribution ω ℝ ⊤ :=
  Distribution.lineDerivCLM (0, 1) (Distribution.ofFun ω u volume ⊤) +
    Distribution.lineDerivCLM (1, 0)
      (Distribution.ofFun ω (fun p ↦ twoFlux fₗ fᵣ p.1 (u p)) volume ⊤)
/-- Unfolding identity for `conservationResidual`. -/
theorem conservationResidual_def (ω : Opens (ℝ × ℝ)) (fₗ fᵣ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    conservationResidual ω fₗ fᵣ u =
      Distribution.lineDerivCLM (0, 1) (Distribution.ofFun ω u volume ⊤) +
        Distribution.lineDerivCLM (1, 0)
          (Distribution.ofFun ω (fun p ↦ twoFlux fₗ fᵣ p.1 (u p)) volume ⊤) := by rfl
/-- Evaluation of `conservationResidual` when $u$ and $(x, t) \mapsto f(x, u(x, t))$ are locally
integrable on $\omega$. -/
theorem conservationResidual_apply {ω : Opens (ℝ × ℝ)} {fₗ fᵣ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : LocallyIntegrableOn u ω volume)
    (hfu : LocallyIntegrableOn (fun p ↦ twoFlux fₗ fᵣ p.1 (u p)) ω volume)
    (φ : TestFunction ω ℝ ⊤) :
    conservationResidual ω fₗ fᵣ u φ =
      -(∫ p : ℝ × ℝ,
          ((TestFunction.lineDerivCLM ℝ ((0 : ℝ), (1 : ℝ)) φ : TestFunction ω ℝ ⊤) p) * u p) -
        ∫ p : ℝ × ℝ,
          ((TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ : TestFunction ω ℝ ⊤) p) *
            twoFlux fₗ fᵣ p.1 (u p) := by
  simp only [conservationResidual_def, add_apply, Distribution.lineDerivCLM_apply,
    Distribution.ofFun_apply hu, Distribution.ofFun_apply hfu, smul_eq_mul, sub_eq_add_neg]

/-- Distributional net solution predicate $\partial_t u_\varepsilon + \partial_x f(x, u_\varepsilon)
\approx 0$ on $\omega$. -/
@[expose] def IsDistributionalNetSolution (ω : Opens (ℝ × ℝ)) (fₗ fᵣ : ℝ → ℝ)
    (u : ℝ → ℝ × ℝ → ℝ) : Prop :=
  TendstoDist (fun ε ↦ conservationResidual ω fₗ fᵣ (u ε)) 0
/-- Unfolding identity for `IsDistributionalNetSolution`. -/
theorem isDistributionalNetSolution_def (ω : Opens (ℝ × ℝ)) (fₗ fᵣ : ℝ → ℝ)
    (u : ℝ → ℝ × ℝ → ℝ) :
    IsDistributionalNetSolution ω fₗ fᵣ u =
      TendstoDist (fun ε ↦ conservationResidual ω fₗ fᵣ (u ε)) 0 := by rfl
/-- Equivalence characterization of `IsDistributionalNetSolution`. -/
@[simp, grind =]
theorem isDistributionalNetSolution_iff {ω : Opens (ℝ × ℝ)} {fₗ fᵣ : ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ} :
    IsDistributionalNetSolution ω fₗ fᵣ u ↔
      ∀ φ : TestFunction ω ℝ ⊤,
        Tendsto (fun ε : ℝ ↦ conservationResidual ω fₗ fᵣ (u ε) φ) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-! ### 6. Shadow Waves, Delta Shock Waves, and Singular Shock Waves -/

/-- Four-state piecewise-constant shadow wave profile on $\mathbb{R}^2$. -/
@[expose] def shadowProfile (c ε u₀ u₁ a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 < (c - ε) * p.2 then u₀
  else if p.1 < c * p.2 then a
  else if p.1 < (c + ε) * p.2 then b
  else u₁
/-- Unfolding identity for `shadowProfile`. -/
theorem shadowProfile_def (c ε u₀ u₁ a b : ℝ) (p : ℝ × ℝ) :
    shadowProfile c ε u₀ u₁ a b p =
      if p.1 < (c - ε) * p.2 then u₀ else if p.1 < c * p.2 then a
      else if p.1 < (c + ε) * p.2 then b else u₁ := by rfl
/-- Evaluation of `shadowProfile` in $x < (c - \varepsilon) t$. -/
@[simp, grind =]
theorem shadowProfile_of_lt_left {c ε u₀ u₁ a b : ℝ} {p : ℝ × ℝ} (h : p.1 < (c - ε) * p.2) :
    shadowProfile c ε u₀ u₁ a b p = u₀ := ite_eq_left h
/-- Evaluation of `shadowProfile` in $(c - \varepsilon) t \le x < c t$. -/
@[simp, grind =]
theorem shadowProfile_of_mem_midLeft {c ε u₀ u₁ a b : ℝ} {p : ℝ × ℝ}
    (h₁ : (c - ε) * p.2 ≤ p.1) (h₂ : p.1 < c * p.2) :
    shadowProfile c ε u₀ u₁ a b p = a := by
  rw [shadowProfile_def, ite_eq_right (not_lt.mpr h₁), ite_eq_left h₂]
/-- Evaluation of `shadowProfile` in $c t \le x < (c + \varepsilon) t$. -/
@[simp, grind =]
theorem shadowProfile_of_mem_midRight {c ε u₀ u₁ a b : ℝ} {p : ℝ × ℝ}
    (h₁ : c * p.2 ≤ p.1) (h₂ : p.1 < (c + ε) * p.2) :
    shadowProfile c ε u₀ u₁ a b p = b := by
  have h₀ : (c - ε) * p.2 ≤ p.1 := by linarith
  rw [shadowProfile_def, ite_eq_right (not_lt.mpr h₀), ite_eq_right (not_lt.mpr h₁), ite_eq_left h₂]
/-- Evaluation of `shadowProfile` in $(c + \varepsilon) t \le x$ when $\varepsilon, t \ge 0$. -/
@[simp, grind =]
theorem shadowProfile_of_ge_right {c ε u₀ u₁ a b : ℝ} {p : ℝ × ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ p.2) (h : (c + ε) * p.2 ≤ p.1) :
    shadowProfile c ε u₀ u₁ a b p = u₁ := by
  have hmul : 0 ≤ ε * p.2 := mul_nonneg hε ht
  rw [shadowProfile_def, ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr h)]
/-- Positive-time self-similar invariance $u_\varepsilon(x, t) = u_\varepsilon(x / t, 1)$. -/
theorem shadowProfile_scale {c ε u₀ u₁ a b x t : ℝ} (ht : 0 < t) :
    shadowProfile c ε u₀ u₁ a b (x, t) = shadowProfile c ε u₀ u₁ a b (x / t, 1) := by
  have h1 : x < (c - ε) * t ↔ x / t < (c - ε) * 1 := by rw [mul_one, div_lt_iff₀ ht]
  have h2 : x < c * t ↔ x / t < c * 1 := by rw [mul_one, div_lt_iff₀ ht]
  have h3 : x < (c + ε) * t ↔ x / t < (c + ε) * 1 := by rw [mul_one, div_lt_iff₀ ht]
  simp only [shadowProfile_def, h1, h2, h3]

/-- Borel measurability of `shadowProfile` on $\mathbb{R}^2$. -/
theorem measurable_shadowProfile (c ε u₀ u₁ a b : ℝ) :
    Measurable (shadowProfile c ε u₀ u₁ a b) := by
  change Measurable (fun p : ℝ × ℝ ↦
    if p.1 < (c - ε) * p.2 then u₀ else if p.1 < c * p.2 then a
    else if p.1 < (c + ε) * p.2 then b else u₁)
  have hm : ∀ s : ℝ, MeasurableSet {p : ℝ × ℝ | p.1 < s * p.2} := fun s ↦
    (isOpen_lt continuous_fst (continuous_const.mul continuous_snd)).measurableSet
  exact measurable_const.ite (hm (c - ε))
    (measurable_const.ite (hm c) (measurable_const.ite (hm (c + ε)) measurable_const))
/-- Uniform pointwise bound on `|shadowProfile c ε u₀ u₁ a b p|`. -/
theorem abs_shadowProfile_le (c ε u₀ u₁ a b : ℝ) (p : ℝ × ℝ) :
    |shadowProfile c ε u₀ u₁ a b p| ≤ max (max |u₀| |a|) (max |b| |u₁|) := by
  rw [shadowProfile_def]
  split_ifs
  · exact (le_max_left |u₀| |a|).trans (le_max_left _ _)
  · exact (le_max_right |u₀| |a|).trans (le_max_left _ _)
  · exact (le_max_left |b| |u₁|).trans (le_max_right _ _)
  · exact (le_max_right |b| |u₁|).trans (le_max_right _ _)
/-- Local integrability of `shadowProfile` on every open set $\omega \subseteq \mathbb{R}^2$. -/
theorem locallyIntegrableOn_shadowProfile (ω : Opens (ℝ × ℝ)) (c ε u₀ u₁ a b : ℝ) :
    LocallyIntegrableOn (shadowProfile c ε u₀ u₁ a b) ω volume :=
  locallyIntegrableOn_of_measurable_bdd (measurable_shadowProfile c ε u₀ u₁ a b)
    (abs_shadowProfile_le c ε u₀ u₁ a b)

/-- Local integrability of the composite two-flux of a `shadowProfile` on any open set $\omega$. -/
theorem locallyIntegrableOn_twoFlux_shadowProfile (ω : Opens (ℝ × ℝ)) (fₗ fᵣ : ℝ → ℝ)
    (c ε u₀ u₁ a b : ℝ) :
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ twoFlux fₗ fᵣ p.1 (shadowProfile c ε u₀ u₁ a b p))
      ω volume := by
  have heq : (fun p : ℝ × ℝ ↦ twoFlux fₗ fᵣ p.1 (shadowProfile c ε u₀ u₁ a b p)) =
      fun p : ℝ × ℝ ↦
        if p.1 < 0 then shadowProfile c ε (fₗ u₀) (fₗ u₁) (fₗ a) (fₗ b) p
        else shadowProfile c ε (fᵣ u₀) (fᵣ u₁) (fᵣ a) (fᵣ b) p := by
    ext p; rw [twoFlux_eq_ite, shadowProfile_def, shadowProfile_def, shadowProfile_def]
    split_ifs <;> rfl
  rw [heq]
  have hm0 : MeasurableSet {p : ℝ × ℝ | p.1 < 0} :=
    (isOpen_lt continuous_fst continuous_const).measurableSet
  refine locallyIntegrableOn_of_measurable_bdd
    (C := max (max (max |fₗ u₀| |fₗ a|) (max |fₗ b| |fₗ u₁|))
      (max (max |fᵣ u₀| |fᵣ a|) (max |fᵣ b| |fᵣ u₁|)))
    (Measurable.ite hm0 (measurable_shadowProfile c ε (fₗ u₀) (fₗ u₁) (fₗ a) (fₗ b))
      (measurable_shadowProfile c ε (fᵣ u₀) (fᵣ u₁) (fᵣ a) (fᵣ b)))
    (fun p ↦ ?_)
  split_ifs
  · exact (abs_shadowProfile_le c ε (fₗ u₀) (fₗ u₁) (fₗ a) (fₗ b) p).trans (le_max_left _ _)
  · exact (abs_shadowProfile_le c ε (fᵣ u₀) (fᵣ u₁) (fᵣ a) (fᵣ b) p).trans (le_max_right _ _)

/-- Shadow-wave mass strength $k_\varepsilon(t) = \varepsilon u_{0,\varepsilon} t +
\varepsilon u_{1,\varepsilon} t$. -/
def shadowStrength (u₀ε u₁ε : ℝ → ℝ) (ε t : ℝ) : ℝ := ε * u₀ε ε * t + ε * u₁ε ε * t
/-- Unfolding identity for `shadowStrength`. -/
theorem shadowStrength_def (u₀ε u₁ε : ℝ → ℝ) (ε t : ℝ) :
    shadowStrength u₀ε u₁ε ε t = ε * u₀ε ε * t + ε * u₁ε ε * t := by rfl

/-- Bundled shadow wave net $(u_\varepsilon)_{\varepsilon > 0}$ with speed $c$, outer states
$(u_0, u_1)$, intermediate state nets $(u_{0,\varepsilon}, u_{1,\varepsilon})$, and nonnegative
exponents $(\alpha, \beta)$ satisfying $u_{0,\varepsilon} \sim \varepsilon^{-\alpha}$ and
$u_{1,\varepsilon} \sim \varepsilon^{-\beta}$. -/
@[ext]
structure ShadowWaveNet where
  /-- Propagation speed $c$, outer states $(u_0, u_1)$, intermediate nets, and exponents. -/
  c : ℝ
  /-- Far-left constant state $u_0$. -/
  u₀ : ℝ
  /-- Far-right constant state $u_1$. -/
  u₁ : ℝ
  /-- Left intermediate state net $\varepsilon \mapsto u_{0,\varepsilon}$. -/
  u₀ε : ℝ → ℝ
  /-- Right intermediate state net $\varepsilon \mapsto u_{1,\varepsilon}$. -/
  u₁ε : ℝ → ℝ
  /-- Left scaling exponent $\alpha \ge 0$. -/
  α : ℝ
  /-- Right scaling exponent $\beta \ge 0$. -/
  β : ℝ
  /-- Nonnegativity $\alpha \ge 0$. -/
  α_nonneg : 0 ≤ α
  /-- Nonnegativity $\beta \ge 0$. -/
  β_nonneg : 0 ≤ β
  /-- Power-scale asymptotic $u_{0,\varepsilon} \sim \varepsilon^{-\alpha}$. -/
  scale_left : HasFilterPowerScale u₀ε α
  /-- Power-scale asymptotic $u_{1,\varepsilon} \sim \varepsilon^{-\beta}$. -/
  scale_right : HasFilterPowerScale u₁ε β

/-- Spacetime evaluation $u_\varepsilon(x, t)$ of a `ShadowWaveNet`. -/
@[expose] def ShadowWaveNet.eval (W : ShadowWaveNet) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  shadowProfile W.c ε W.u₀ W.u₁ (W.u₀ε ε) (W.u₁ε ε) p
/-- Unfolding identity for `ShadowWaveNet.eval`. -/
theorem ShadowWaveNet.eval_def (W : ShadowWaveNet) (ε : ℝ) (p : ℝ × ℝ) :
    W.eval ε p = shadowProfile W.c ε W.u₀ W.u₁ (W.u₀ε ε) (W.u₁ε ε) p := by rfl
/-- Local integrability of `W.eval ε` on every open set $\omega \subseteq \mathbb{R}^2$. -/
theorem ShadowWaveNet.locallyIntegrableOn_eval (W : ShadowWaveNet) (ω : Opens (ℝ × ℝ)) (ε : ℝ) :
    LocallyIntegrableOn (W.eval ε) ω volume :=
  locallyIntegrableOn_shadowProfile ω W.c ε W.u₀ W.u₁ (W.u₀ε ε) (W.u₁ε ε)
/-- Local integrability of `twoFlux fₗ fᵣ p.1 (W.eval ε p)` on every open set $\omega$. -/
theorem ShadowWaveNet.locallyIntegrableOn_twoFlux_eval (W : ShadowWaveNet) (ω : Opens (ℝ × ℝ))
    (fₗ fᵣ : ℝ → ℝ) (ε : ℝ) :
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ twoFlux fₗ fᵣ p.1 (W.eval ε p)) ω volume :=
  locallyIntegrableOn_twoFlux_shadowProfile ω fₗ fᵣ W.c ε W.u₀ W.u₁ (W.u₀ε ε) (W.u₁ε ε)
/-- Stationarity predicate $c = 0$ for a `ShadowWaveNet`. -/
@[expose] def ShadowWaveNet.IsStationary (W : ShadowWaveNet) : Prop := W.c = 0
/-- Unfolding identity for `ShadowWaveNet.IsStationary`. -/
theorem ShadowWaveNet.isStationary_def (W : ShadowWaveNet) : W.IsStationary = (W.c = 0) := by rfl
/-- Equivalence characterization of `ShadowWaveNet.IsStationary`. -/
@[simp, grind =]
theorem ShadowWaveNet.isStationary_iff {W : ShadowWaveNet} : W.IsStationary ↔ W.c = 0 := Iff.rfl
/-- Strength function $k_\varepsilon(t)$ of a `ShadowWaveNet`. -/
def ShadowWaveNet.strength (W : ShadowWaveNet) (ε t : ℝ) : ℝ := shadowStrength W.u₀ε W.u₁ε ε t
/-- Unfolding identity for `ShadowWaveNet.strength`. -/
theorem ShadowWaveNet.strength_def (W : ShadowWaveNet) (ε t : ℝ) :
    W.strength ε t = shadowStrength W.u₀ε W.u₁ε ε t := by rfl

/-- Major scaling exponent predicate $\gamma = 1$. -/
def IsMajorExponent (γ : ℝ) : Prop := γ = 1
/-- Unfolding identity for `IsMajorExponent`. -/
theorem isMajorExponent_def (γ : ℝ) : IsMajorExponent γ = (γ = 1) := by rfl
/-- Equivalence characterization of `IsMajorExponent`. -/
@[simp, grind =]
theorem isMajorExponent_iff {γ : ℝ} : IsMajorExponent γ ↔ γ = 1 := Iff.rfl
/-- Minor scaling exponent predicate $0 < \gamma < 1$. -/
def IsMinorExponent (γ : ℝ) : Prop := 0 < γ ∧ γ < 1
/-- Unfolding identity for `IsMinorExponent`. -/
theorem isMinorExponent_def (γ : ℝ) : IsMinorExponent γ = (0 < γ ∧ γ < 1) := by rfl
/-- Equivalence characterization of `IsMinorExponent`. -/
@[simp, grind =]
theorem isMinorExponent_iff {γ : ℝ} : IsMinorExponent γ ↔ 0 < γ ∧ γ < 1 := Iff.rfl

/-- Distributional convergence of `W` on `upperHalfPlane` to the Riemann profile plus
$k(t) \delta(x - c t)$. -/
def ShadowWaveNet.HasDeltaLimit (W : ShadowWaveNet) (k : ℝ → ℝ) : Prop :=
  TendstoDist (fun ε ↦ Distribution.ofFun upperHalfPlane (W.eval ε) volume ⊤)
    (Distribution.ofFun upperHalfPlane
        (fun p ↦ riemannInitial W.u₀ W.u₁ (p.1 - W.c * p.2)) volume ⊤ +
      rayDirac upperHalfPlane W.c k)
/-- Unfolding identity for `ShadowWaveNet.HasDeltaLimit`. -/
theorem ShadowWaveNet.hasDeltaLimit_def (W : ShadowWaveNet) (k : ℝ → ℝ) :
    W.HasDeltaLimit k =
      TendstoDist (fun ε ↦ Distribution.ofFun upperHalfPlane (W.eval ε) volume ⊤)
        (Distribution.ofFun upperHalfPlane
            (fun p ↦ riemannInitial W.u₀ W.u₁ (p.1 - W.c * p.2)) volume ⊤ +
          rayDirac upperHalfPlane W.c k) := by rfl

/-- Delta shock wave predicate: delta-limit convergence with all minor components having finite
limits as $\varepsilon \to 0^+$. -/
@[expose] def ShadowWaveNet.IsDeltaShockWave (W : ShadowWaveNet) (k : ℝ → ℝ) : Prop :=
  W.HasDeltaLimit k ∧
    (IsMinorExponent W.α → ∃ L₀ : ℝ, Tendsto W.u₀ε (𝓝[>] 0) (𝓝 L₀)) ∧
    (IsMinorExponent W.β → ∃ L₁ : ℝ, Tendsto W.u₁ε (𝓝[>] 0) (𝓝 L₁))
/-- Unfolding identity for `ShadowWaveNet.IsDeltaShockWave`. -/
theorem ShadowWaveNet.isDeltaShockWave_def (W : ShadowWaveNet) (k : ℝ → ℝ) :
    W.IsDeltaShockWave k =
      (W.HasDeltaLimit k ∧
        (IsMinorExponent W.α → ∃ L₀ : ℝ, Tendsto W.u₀ε (𝓝[>] 0) (𝓝 L₀)) ∧
        (IsMinorExponent W.β → ∃ L₁ : ℝ, Tendsto W.u₁ε (𝓝[>] 0) (𝓝 L₁))) := by rfl

/-- Singular shock wave predicate: at least one intermediate component diverges in modulus while
its $\varepsilon$-weighted modulus tends to $0$ as $\varepsilon \to 0^+$. -/
def ShadowWaveNet.IsSingularShockWave (W : ShadowWaveNet) : Prop :=
  (Tendsto (fun ε ↦ |W.u₀ε ε|) (𝓝[>] 0) atTop ∧
      Tendsto (fun ε ↦ ε * |W.u₀ε ε|) (𝓝[>] 0) (𝓝 0)) ∨
    (Tendsto (fun ε ↦ |W.u₁ε ε|) (𝓝[>] 0) atTop ∧
      Tendsto (fun ε ↦ ε * |W.u₁ε ε|) (𝓝[>] 0) (𝓝 0))
/-- Unfolding identity for `ShadowWaveNet.IsSingularShockWave`. -/
theorem ShadowWaveNet.isSingularShockWave_def (W : ShadowWaveNet) :
    W.IsSingularShockWave =
      ((Tendsto (fun ε ↦ |W.u₀ε ε|) (𝓝[>] 0) atTop ∧
          Tendsto (fun ε ↦ ε * |W.u₀ε ε|) (𝓝[>] 0) (𝓝 0)) ∨
        (Tendsto (fun ε ↦ |W.u₁ε ε|) (𝓝[>] 0) atTop ∧
          Tendsto (fun ε ↦ ε * |W.u₁ε ε|) (𝓝[>] 0) (𝓝 0))) := by rfl

private lemma not_tendsto_atTop_and_nhds {f : ℝ → ℝ} {L : ℝ}
    (htop : Tendsto f (𝓝[>] 0) atTop) (hnhds : Tendsto f (𝓝[>] 0) (𝓝 L)) : False := by
  obtain ⟨_, h1, h2⟩ := ((htop.eventually_ge_atTop (L + 1)).and
    (hnhds.eventually (Iio_mem_nhds (lt_add_one L)))).exists
  exact not_lt_of_ge h1 h2

/-- `W.IsDeltaShockWave k` holds iff `W.HasDeltaLimit k` holds and neither $\alpha$ nor $\beta$ is
a minor exponent. -/
theorem ShadowWaveNet.isDeltaShockWave_iff_not_minor {W : ShadowWaveNet} {k : ℝ → ℝ} :
    W.IsDeltaShockWave k ↔ W.HasDeltaLimit k ∧ ¬ IsMinorExponent W.α ∧ ¬ IsMinorExponent W.β := by
  rw [ShadowWaveNet.isDeltaShockWave_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hα, hβ⟩ ↦ ⟨fun hmα ↦ ?_, fun hmβ ↦ ?_⟩,
    fun ⟨hα, hβ⟩ ↦ ⟨fun hmα ↦ absurd hmα hα, fun hmβ ↦ absurd hmβ hβ⟩⟩
  · obtain ⟨L₀, hL₀⟩ := hα hmα
    exact not_tendsto_atTop_and_nhds (W.scale_left.tendsto_atTop_of_pos hmα.1) hL₀
  · obtain ⟨L₁, hL₁⟩ := hβ hmβ
    exact not_tendsto_atTop_and_nhds (W.scale_right.tendsto_atTop_of_pos hmβ.1) hL₁

/-- Any `ShadowWaveNet` with a minor exponent ($0 < \alpha < 1$ or $0 < \beta < 1$) is a singular
shock wave. -/
theorem ShadowWaveNet.isSingularShockWave_of_minor {W : ShadowWaveNet}
    (h : IsMinorExponent W.α ∨ IsMinorExponent W.β) : W.IsSingularShockWave := by
  rcases h with hα | hβ
  · exact Or.inl ⟨W.scale_left.tendsto_abs_atTop_of_pos hα.1,
      W.scale_left.tendsto_mul_abs_zero_of_lt_one hα.2⟩
  · exact Or.inr ⟨W.scale_right.tendsto_abs_atTop_of_pos hβ.1,
      W.scale_right.tendsto_mul_abs_zero_of_lt_one hβ.2⟩

private lemma isMinorExponent_of_scale_and_singular {w : ℝ → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hw : HasFilterPowerScale w γ) (htop : Tendsto (fun ε ↦ |w ε|) (𝓝[>] 0) atTop)
    (hmul : Tendsto (fun ε ↦ ε * |w ε|) (𝓝[>] 0) (𝓝 0)) : IsMinorExponent γ := by
  refine ⟨lt_of_le_of_ne hγ₀ fun h0 ↦ ?_, ?_⟩
  · obtain ⟨_, _, hc⟩ := hw.exists_tendsto_nhds_of_eq_zero h0.symm
    exact not_tendsto_atTop_and_nhds htop hc.abs
  · by_contra hnot
    have hmul_w : Tendsto (fun ε : ℝ ↦ ε * w ε) (𝓝[>] 0) (𝓝 0) :=
      hmul.congr' (hw.eventually_abs_eq.mono fun _ hε ↦ congrArg _ hε)
    rcases eq_or_lt_of_le (not_lt.mp hnot) with h1 | hgt1
    · obtain ⟨c, hc_pos, hc_lim⟩ := hw.exists_tendsto_mul_nhds_of_eq_one h1.symm
      exact hc_pos.ne' (tendsto_nhds_unique hc_lim hmul_w)
    · exact not_tendsto_atTop_and_nhds (hw.tendsto_mul_atTop_of_one_lt hgt1) hmul_w

/-- Exact characterization of singular shock waves: `W.IsSingularShockWave` iff $\alpha$ or $\beta$
is a minor exponent. -/
theorem ShadowWaveNet.isSingularShockWave_iff {W : ShadowWaveNet} :
    W.IsSingularShockWave ↔ IsMinorExponent W.α ∨ IsMinorExponent W.β := by
  refine ⟨fun h ↦ ?_, W.isSingularShockWave_of_minor⟩
  rcases h with ⟨htop, hmul⟩ | ⟨htop, hmul⟩
  · exact Or.inl (isMinorExponent_of_scale_and_singular W.α_nonneg W.scale_left htop hmul)
  · exact Or.inr (isMinorExponent_of_scale_and_singular W.β_nonneg W.scale_right htop hmul)

/-- Characterization of singular shock waves under $\alpha \le 1$ and $\beta \le 1$. -/
theorem ShadowWaveNet.isSingularShockWave_iff_minor {W : ShadowWaveNet}
    (hα : W.α ≤ 1) (hβ : W.β ≤ 1) :
    W.IsSingularShockWave ↔ IsMinorExponent W.α ∨ IsMinorExponent W.β := by
  refine ⟨fun h ↦ ?_, W.isSingularShockWave_of_minor⟩
  rcases h with ⟨htop, hmul⟩ | ⟨htop, hmul⟩
  · refine Or.inl ⟨lt_of_le_of_ne W.α_nonneg fun h0 ↦ ?_, lt_of_le_of_ne hα fun h1 ↦ ?_⟩
    · obtain ⟨_, _, hc⟩ := W.scale_left.exists_tendsto_nhds_of_eq_zero h0.symm
      exact not_tendsto_atTop_and_nhds htop hc.abs
    · obtain ⟨c, hc_pos, hc_lim⟩ := W.scale_left.exists_tendsto_mul_nhds_of_eq_one h1
      have hmul_w := hmul.congr' (W.scale_left.eventually_abs_eq.mono fun _ hε ↦ congrArg _ hε)
      exact hc_pos.ne' (tendsto_nhds_unique hc_lim hmul_w)
  · refine Or.inr ⟨lt_of_le_of_ne W.β_nonneg fun h0 ↦ ?_, lt_of_le_of_ne hβ fun h1 ↦ ?_⟩
    · obtain ⟨_, _, hc⟩ := W.scale_right.exists_tendsto_nhds_of_eq_zero h0.symm
      exact not_tendsto_atTop_and_nhds htop hc.abs
    · obtain ⟨c, hc_pos, hc_lim⟩ := W.scale_right.exists_tendsto_mul_nhds_of_eq_one h1
      have hmul_w := hmul.congr' (W.scale_right.eventually_abs_eq.mono fun _ hε ↦ congrArg _ hε)
      exact hc_pos.ne' (tendsto_nhds_unique hc_lim hmul_w)

/-- Mutual exclusivity of delta shock waves and singular shock waves under $\alpha, \beta \le 1$. -/
theorem ShadowWaveNet.not_isSingularShockWave_of_isDeltaShockWave {W : ShadowWaveNet} {k : ℝ → ℝ}
    (hα : W.α ≤ 1) (hβ : W.β ≤ 1) (hd : W.IsDeltaShockWave k) :
    ¬ W.IsSingularShockWave := by
  rw [W.isSingularShockWave_iff_minor hα hβ]
  obtain ⟨_, hnα, hnβ⟩ := W.isDeltaShockWave_iff_not_minor.mp hd
  rintro (hmα | hmβ) <;> [exact hnα hmα; exact hnβ hmβ]

/-- Iterated positive-time integral representation of `Distribution.ofFun` on `upperHalfPlane`. -/
theorem ofFun_upperHalfPlane_apply_iterated {g : ℝ × ℝ → ℝ}
    (hg : LocallyIntegrableOn g upperHalfPlane volume) (φ : TestFunction upperHalfPlane ℝ ⊤) :
    Distribution.ofFun upperHalfPlane g volume ⊤ φ =
      ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, g (x, t) * φ (x, t) := by
  rw [Distribution.ofFun_apply hg]
  have hint : Integrable (fun p : ℝ × ℝ ↦ φ p • g p) volume := φ.integrable_smul hg
  have heq : (∫ p : ℝ × ℝ, φ p • g p) = ∫ t : ℝ, ∫ x : ℝ, g (x, t) * φ (x, t) := by
    rw [Measure.volume_eq_prod] at hint ⊢; rw [integral_prod_symm _ hint]
    exact integral_congr_ae (ae_of_all _ fun _ ↦
      integral_congr_ae (ae_of_all _ fun _ ↦ by simp [smul_eq_mul, mul_comm]))
  rw [heq]; symm
  refine setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun t ht ↦ ?_)
  have hzero : ∀ x : ℝ, g (x, t) * φ (x, t) = 0 := fun x ↦ by
    have hnot : (x, t) ∉ (upperHalfPlane : Set (ℝ × ℝ)) := by simpa [mem_upperHalfPlane] using ht
    have hz : φ (x, t) = 0 := φ.zero_on_compl hnot; simp [hz]
  simp [hzero]

private lemma setIntegral_Ioc_shadow_unit {c u₀ u₁ a b ε : ℝ} (hε : 0 < ε) :
    ∫ ζ in Ioc (c - ε) (c + ε), shadowProfile c ε u₀ u₁ a b (ζ, 1) = ε * a + ε * b := by
  have hmeas : Measurable (fun ζ : ℝ ↦ shadowProfile c ε u₀ u₁ a b (ζ, 1)) :=
    (measurable_shadowProfile c ε u₀ u₁ a b).comp (measurable_id.prodMk measurable_const)
  have hint : ∀ s t : ℝ, IntegrableOn (fun ζ : ℝ ↦ shadowProfile c ε u₀ u₁ a b (ζ, 1)) (Ioc s t) :=
    fun s t ↦ (integrableOn_const (C := max (max |u₀| |a|) (max |b| |u₁|))
      (by simp [Real.volume_Ioc])).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ζ ↦ by
        rw [Real.norm_eq_abs]; exact abs_shadowProfile_le c ε u₀ u₁ a b (ζ, 1))
  rw [(Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith) :
      Ioc (c - ε) c ∪ Ioc c (c + ε) = Ioc (c - ε) (c + ε)).symm,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint _ _) (hint _ _),
    (setIntegral_congr_set Ioo_ae_eq_Ioc).symm,
    (setIntegral_congr_set (s := Ioo c (c + ε)) Ioo_ae_eq_Ioc).symm]
  have hc1 : ∫ ζ in Ioo (c - ε) c, shadowProfile c ε u₀ u₁ a b (ζ, 1) = ∫ _ in Ioo (c - ε) c, a :=
    setIntegral_congr_fun measurableSet_Ioo fun _ hζ ↦
      shadowProfile_of_mem_midLeft (by linarith [hζ.1]) (by linarith [hζ.2])
  have hc2 : ∫ ζ in Ioo c (c + ε), shadowProfile c ε u₀ u₁ a b (ζ, 1) = ∫ _ in Ioo c (c + ε), b :=
    setIntegral_congr_fun measurableSet_Ioo fun _ hζ ↦
      shadowProfile_of_mem_midRight (by linarith [hζ.1]) (by linarith [hζ.2])
  rw [hc1, hc2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def,
    Measure.real_def, Real.volume_Ioo, Real.volume_Ioo, sub_sub_cancel, add_sub_cancel_left,
    ENNReal.toReal_ofReal hε.le]

/-- Any `ShadowWaveNet` (for arbitrary wave speed $c \in \mathbb{R}$) whose intermediate mass
$\varepsilon u_{0,\varepsilon} + \varepsilon u_{1,\varepsilon}$ converges to $\kappa$ as
$\varepsilon \to 0^+$ satisfies `W.HasDeltaLimit (fun t ↦ κ * t)`. -/
theorem ShadowWaveNet.hasDeltaLimit_of_tendsto_mass {W : ShadowWaveNet} {κ : ℝ}
    (hmass : Tendsto (fun ε : ℝ ↦ ε * W.u₀ε ε + ε * W.u₁ε ε) (𝓝[>] 0) (𝓝 κ)) :
    W.HasDeltaLimit (fun t : ℝ ↦ κ * t) := by
  intro φ
  set w : ℝ → ℝ → ℝ := fun ε ζ ↦ shadowProfile W.c ε W.u₀ W.u₁ (W.u₀ε ε) (W.u₁ε ε) (ζ, 1)
  have hw_meas : ∀ ε : ℝ, Measurable (w ε) := fun ε ↦
    (measurable_shadowProfile W.c ε W.u₀ W.u₁ (W.u₀ε ε) (W.u₁ε ε)).comp
      (measurable_id.prodMk measurable_const)
  have hw_int : ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn (w ε) (Ioc (W.c - ε) (W.c + ε)) :=
    Filter.Eventually.of_forall fun ε ↦
      (integrableOn_const (C := max (max |W.u₀| |W.u₀ε ε|) (max |W.u₁ε ε| |W.u₁|))
        (by simp [Real.volume_Ioc])).mono' (hw_meas ε).aestronglyMeasurable (ae_of_all _ fun ζ ↦ by
          rw [Real.norm_eq_abs]; exact abs_shadowProfile_le W.c ε W.u₀ W.u₁ (W.u₀ε ε) (W.u₁ε ε) _)
  have hw_int_eq : (fun ε : ℝ ↦ ∫ ζ in Ioc (W.c - ε) (W.c + ε), w ε ζ) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ε * W.u₀ε ε + ε * W.u₁ε ε :=
    Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ setIntegral_Ioc_shadow_unit hε
  have hw_l1_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ ζ in Ioc (W.c - ε) (W.c + ε), |w ε ζ|) = ε * W.u₀ε ε + ε * W.u₁ε ε := by
    filter_upwards [self_mem_nhdsWithin, W.scale_left.eventually_pos,
      W.scale_right.eventually_pos] with ε (hε : 0 < ε) h0pos h1pos
    have habs : ∀ ζ ∈ Ioc (W.c - ε) (W.c + ε),
        |w ε ζ| = shadowProfile W.c ε |W.u₀| |W.u₁| (W.u₀ε ε) (W.u₁ε ε) (ζ, 1) := fun ζ _ ↦ by
      simp only [w, shadowProfile_def]
      split_ifs <;> [rfl; exact abs_of_pos h0pos; exact abs_of_pos h1pos; rfl]
    rw [setIntegral_congr_fun measurableSet_Ioc habs, setIntegral_Ioc_shadow_unit hε]
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmain := ConservationLaw.tendsto_spacetime_selfSimilar_delta_testFunction
    (l := 𝓝[>] (0 : ℝ)) (w := w) (α := fun ε ↦ W.c - ε) (β := fun ε ↦ W.c + ε)
    (aₗ := W.u₀) (aᵣ := W.u₁) (σ := W.c) (W := κ)
    (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by linarith)
    (by simpa using tendsto_const_nhds.sub hid) (by simpa using tendsto_const_nhds.add hid)
    (Eventually.mono self_mem_nhdsWithin fun ε _ ζ hζ ↦ shadowProfile_of_lt_left (by linarith))
    (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ζ hζ ↦
      shadowProfile_of_ge_right hε.le zero_le_one (by linarith)) hw_int
    ⟨|κ| + 1, by
      filter_upwards [hw_l1_eq, hmass.eventually (Iio_mem_nhds
        (lt_of_le_of_lt (le_abs_self κ) (lt_add_one |κ|)))] with ε heq hlt; linarith⟩
    (hmass.congr' hw_int_eq.symm) φ
  have hk_cont : Continuous (fun t : ℝ ↦ κ * t) := continuous_const.mul continuous_id'
  have hrhs : (Distribution.ofFun upperHalfPlane
        (fun p ↦ riemannInitial W.u₀ W.u₁ (p.1 - W.c * p.2)) volume ⊤ +
      rayDirac upperHalfPlane W.c (fun t ↦ κ * t)) φ =
      (∫ t in Ioi (0 : ℝ),
          ∫ x : ℝ, ConservationLaw.heavisideStep W.u₀ W.u₁ (x - W.c * t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), κ * t * φ (W.c * t, t) := by
    rw [add_apply, ofFun_upperHalfPlane_apply_iterated
      (locallyIntegrableOn_riemannInitial_sub upperHalfPlane W.u₀ W.u₁ W.c) φ,
      rayDirac_upperHalfPlane_apply hk_cont φ]
    simp [riemannInitial_def]
  rw [hrhs]; refine hmain.congr' ?_
  filter_upwards with ε
  rw [ofFun_upperHalfPlane_apply_iterated (W.locallyIntegrableOn_eval upperHalfPlane ε) φ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
    integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [w]; rw [ShadowWaveNet.eval_def, shadowProfile_scale ht]

/-- Any stationary `ShadowWaveNet` whose intermediate mass
$\varepsilon u_{0,\varepsilon} + \varepsilon u_{1,\varepsilon}$ converges to $\kappa$ as
$\varepsilon \to 0^+$ satisfies `W.HasDeltaLimit (fun t ↦ κ * t)`. -/
theorem ShadowWaveNet.hasDeltaLimit_of_stationary {W : ShadowWaveNet} {κ : ℝ}
    (_hc : W.IsStationary)
    (hmass : Tendsto (fun ε : ℝ ↦ ε * W.u₀ε ε + ε * W.u₁ε ε) (𝓝[>] 0) (𝓝 κ)) :
    W.HasDeltaLimit (fun t : ℝ ↦ κ * t) := W.hasDeltaLimit_of_tendsto_mass hmass

/-- Concrete stationary delta-shock ($\alpha = \beta = 1$) and singular-shock
($\alpha = 1, \beta = 1 / 2$) `ShadowWaveNet` witnesses on `upperHalfPlane`. -/
theorem exists_stationary_delta_and_singular_shadowWaveNet :
    (∃ W : ShadowWaveNet, W.IsStationary ∧ W.IsDeltaShockWave (fun t ↦ 2 * t)) ∧
      ∃ W : ShadowWaveNet, W.IsStationary ∧ W.IsSingularShockWave ∧
        W.HasDeltaLimit (fun t ↦ 1 * t) := by
  have hs1 : HasFilterPowerScale (fun ε : ℝ ↦ Real.rpow ε (-1)) 1 :=
    by simpa using hasFilterPowerScale_const_mul_rpow (ξ := 1) (α := 1) zero_lt_one
  have hs2 : HasFilterPowerScale (fun ε : ℝ ↦ Real.rpow ε (-(1 / 2 : ℝ))) (1 / 2) :=
    by simpa using hasFilterPowerScale_const_mul_rpow (ξ := 1) (α := 1 / 2) zero_lt_one
  refine ⟨⟨⟨0, -1, 2, fun ε ↦ Real.rpow ε (-1), fun ε ↦ Real.rpow ε (-1), 1, 1,
    zero_le_one, zero_le_one, hs1, hs1⟩, rfl, ?_⟩,
    ⟨⟨0, -1, 2, fun ε ↦ Real.rpow ε (-1), fun ε ↦ Real.rpow ε (-(1 / 2 : ℝ)), 1, 1 / 2,
      zero_le_one, by norm_num, hs1, hs2⟩, rfl,
      ShadowWaveNet.isSingularShockWave_of_minor (Or.inr (by norm_num [IsMinorExponent])), ?_⟩⟩
  · rw [ShadowWaveNet.isDeltaShockWave_iff_not_minor]
    refine ⟨ShadowWaveNet.hasDeltaLimit_of_stationary rfl ?_,
      by simp [IsMinorExponent], by simp [IsMinorExponent]⟩
    refine (tendsto_const_nhds (x := (2 : ℝ))).congr' (Eventually.mono self_mem_nhdsWithin fun ε
      (hε : 0 < ε) ↦ by
        simp only [Real.rpow_eq_pow, Real.rpow_neg_one, mul_inv_cancel₀ hε.ne']; norm_num)
  · refine ShadowWaveNet.hasDeltaLimit_of_stationary rfl ?_
    have hright := hs2.tendsto_mul_zero_of_lt_one (by norm_num)
    have hleft : Tendsto (fun ε : ℝ ↦ ε * Real.rpow ε (-1)) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_const_nhds (x := (1 : ℝ))).congr' (Eventually.mono self_mem_nhdsWithin fun ε
        (hε : 0 < ε) ↦ by simp only [Real.rpow_eq_pow, Real.rpow_neg_one, mul_inv_cancel₀ hε.ne'])
    simpa using hleft.add hright

end Papers.arxiv_2105_14297
end
