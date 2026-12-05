module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Relativistic Cold Collisional Plasma Kinematics and Calculus Helpers

This module provides space-time partial derivative operators, mixed-partial symmetry lemmas on
$C^1$ and $C^2$ domains, and the dimensionless relativistic kinematic primitives ($\gamma(P)$,
$V(P)$, $K(P)$, characteristic energy $\mathcal{E}(P, E)$, and lower curvature bound $K_-(P, E)$)
for Olga S. Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the relativistic model
of cold collisional plasma* (`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.partialRho`, `Papers.arxiv_2103_11685.partialTheta`: spatial and
  temporal partial derivatives on $\mathbb{R} \times \mathbb{R}$, with Fréchet-derivative, curve
  chain-rule, and mixed-partial commutation lemmas.
* `Papers.arxiv_2103_11685.lorentzGamma`, `Papers.arxiv_2103_11685.relVelocity`,
  `Papers.arxiv_2103_11685.relCurvature`: Lorentz factor $\gamma(P) = \sqrt{1 + P^2}$,
  relativistic velocity $V(P) = P / \sqrt{1 + P^2}$, and curvature $K(P) = (1 + P^2)^{-3/2}$,
  together with derivatives, smoothness, and $1$-Lipschitz bounds.
* `Papers.arxiv_2103_11685.charEnergy`, `Papers.arxiv_2103_11685.curvatureLower`:
  characteristic energy $\mathcal{E}(P, E) = 2\sqrt{1 + P^2} + E^2$ and lower curvature bound
  $K_-(P, E) = 8 / \mathcal{E}(P, E)^3$.

## Source correspondence

* Section 2:
  - `\eqref{3gl3}`, `\eqref{u1}` -> `Papers.arxiv_2103_11685.lorentzGamma`,
    `Papers.arxiv_2103_11685.relVelocity`
  - `\eqref{first_int}` -> `Papers.arxiv_2103_11685.charEnergy`
  - `\eqref{char1d}` -> `Papers.arxiv_2103_11685.relCurvature`
  - `\eqref{estK}` -> `Papers.arxiv_2103_11685.curvatureLower`,
    `Papers.arxiv_2103_11685.curvatureLower_le_relCurvature_of_charEnergy_le`

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2103_11685

/-! ### Space-time partial derivatives and smoothness helpers -/

/-- Spatial partial derivative $\partial_\rho F(\rho, \theta)$ of a function on
$\mathbb{R} \times \mathbb{R}$. -/
def partialRho (F : ℝ × ℝ → ℝ) (ρ θ : ℝ) : ℝ :=
  deriv (fun r ↦ F (r, θ)) ρ

theorem partialRho_def (F : ℝ × ℝ → ℝ) :
    partialRho F = fun ρ θ ↦ deriv (fun r ↦ F (r, θ)) ρ := by rfl

@[simp, grind =]
theorem partialRho_apply (F : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    partialRho F ρ θ = deriv (fun r ↦ F (r, θ)) ρ := by rfl

/-- Temporal partial derivative $\partial_\theta F(\rho, \theta)$ of a function on
$\mathbb{R} \times \mathbb{R}$. -/
def partialTheta (F : ℝ × ℝ → ℝ) (ρ θ : ℝ) : ℝ :=
  deriv (fun t ↦ F (ρ, t)) θ

theorem partialTheta_def (F : ℝ × ℝ → ℝ) :
    partialTheta F = fun ρ θ ↦ deriv (fun t ↦ F (ρ, t)) θ := by rfl

@[simp, grind =]
theorem partialTheta_apply (F : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    partialTheta F ρ θ = deriv (fun t ↦ F (ρ, t)) θ := by rfl

/-- On $\mathbb{R} \times S$, a $C^n$ function ($1 \le n$) has spatial derivative `partialRho F ρ θ`
at every point with $\theta \in S$. -/
theorem hasDerivAt_partialRho_of_contDiffOn {n : WithTop ℕ∞} {F : ℝ × ℝ → ℝ} {S : Set ℝ}
    (hF : ContDiffOn ℝ n F (univ ×ˢ S)) (hn : 1 ≤ n) (ρ : ℝ) {θ : ℝ} (hθ : θ ∈ S) :
    HasDerivAt (fun r ↦ F (r, θ)) (partialRho F ρ θ) ρ := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have hpt : (ρ, θ) ∈ univ ×ˢ S := ⟨trivial, hθ⟩
  have hdf := (hF.differentiableOn hn0 (ρ, θ) hpt).hasFDerivWithinAt
  have hslice : HasDerivWithinAt (fun r : ℝ ↦ (r, θ)) (1, 0) univ ρ :=
    HasDerivAt.hasDerivWithinAt ((hasDerivAt_id ρ).prodMk (hasDerivAt_const ρ θ))
  have hmaps : MapsTo (fun r : ℝ ↦ (r, θ)) univ (univ ×ˢ S) := fun _ _ ↦ ⟨trivial, hθ⟩
  have hcomp : HasDerivWithinAt (fun r ↦ F (r, θ))
      (fderivWithin ℝ F (univ ×ˢ S) (ρ, θ) (1, 0)) univ ρ :=
    hdf.comp_hasDerivWithinAt ρ hslice hmaps
  have hda : HasDerivAt (fun r ↦ F (r, θ))
      (fderivWithin ℝ F (univ ×ˢ S) (ρ, θ) (1, 0)) ρ := hasDerivWithinAt_univ.mp hcomp
  rw [partialRho_apply, hda.deriv]
  exact hda

/-- For a function differentiable at $(\rho, \theta)$, the spatial slice has derivative
`partialRho F ρ θ`, equal to `fderiv ℝ F (ρ, θ) (1, 0)`. -/
theorem hasDerivAt_partialRho_of_differentiableAt {F : ℝ × ℝ → ℝ} {ρ θ : ℝ}
    (hF : DifferentiableAt ℝ F (ρ, θ)) :
    HasDerivAt (fun r ↦ F (r, θ)) (partialRho F ρ θ) ρ ∧
      fderiv ℝ F (ρ, θ) (1, 0) = partialRho F ρ θ := by
  have hslice : HasDerivAt (fun r : ℝ ↦ (r, θ)) (1, 0) ρ :=
    HasDerivAt.prodMk (hasDerivAt_id ρ) (hasDerivAt_const ρ θ)
  have hda : HasDerivAt (fun r ↦ F (r, θ)) (fderiv ℝ F (ρ, θ) (1, 0)) ρ :=
    hF.hasFDerivAt.comp_hasDerivAt ρ hslice
  exact ⟨by rwa [partialRho_apply, hda.deriv], by rw [partialRho_apply, hda.deriv]⟩

/-- For a function differentiable at $(\rho, \theta)$, the temporal slice has derivative
`partialTheta F ρ θ`, equal to `fderiv ℝ F (ρ, θ) (0, 1)`. -/
theorem hasDerivAt_partialTheta_of_differentiableAt {F : ℝ × ℝ → ℝ} {ρ θ : ℝ}
    (hF : DifferentiableAt ℝ F (ρ, θ)) :
    HasDerivAt (fun t ↦ F (ρ, t)) (partialTheta F ρ θ) θ ∧
      fderiv ℝ F (ρ, θ) (0, 1) = partialTheta F ρ θ := by
  have hslice : HasDerivAt (fun t : ℝ ↦ (ρ, t)) (0, 1) θ :=
    HasDerivAt.prodMk (hasDerivAt_const θ ρ) (hasDerivAt_id θ)
  have hda : HasDerivAt (fun t ↦ F (ρ, t)) (fderiv ℝ F (ρ, θ) (0, 1)) θ :=
    hF.hasFDerivAt.comp_hasDerivAt θ hslice
  exact ⟨by rwa [partialTheta_apply, hda.deriv], by rw [partialTheta_apply, hda.deriv]⟩

/-- Chain rule along a curve $(\gamma(\tau), \tau)$ inside $\mathbb{R} \times S$ for a $C^1$
function $F$. -/
theorem hasDerivWithinAt_comp_curve_of_contDiffOn {F : ℝ × ℝ → ℝ} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hF : ContDiffOn ℝ 1 F (univ ×ˢ S))
    {r : ℝ → ℝ} {r' g τ : ℝ} (hτ : τ ∈ S) (hr : HasDerivWithinAt r r' S τ)
    (ht : HasDerivWithinAt (fun t ↦ F (r τ, t)) g S τ) :
    HasDerivWithinAt (fun t ↦ F (r t, t)) (r' * partialRho F (r τ) τ + g) S τ := by
  let L := fderivWithin ℝ F (univ ×ˢ S) (r τ, τ)
  have hpt : (r τ, τ) ∈ univ ×ˢ S := ⟨trivial, hτ⟩
  have hdf : HasFDerivWithinAt F L (univ ×ˢ S) (r τ, τ) :=
    (hF.differentiableOn one_ne_zero (r τ, τ) hpt).hasFDerivWithinAt
  have hL10 : L (1, 0) = partialRho F (r τ) τ := by
    have hslice : HasDerivWithinAt (fun x : ℝ ↦ (x, τ)) (1, 0) univ (r τ) :=
      HasDerivAt.hasDerivWithinAt ((hasDerivAt_id (r τ)).prodMk (hasDerivAt_const (r τ) τ))
    have hmaps : MapsTo (fun x : ℝ ↦ (x, τ)) univ (univ ×ˢ S) := fun _ _ ↦ ⟨trivial, hτ⟩
    have hda : HasDerivAt (fun x ↦ F (x, τ)) (L (1, 0)) (r τ) :=
      hasDerivWithinAt_univ.mp (hdf.comp_hasDerivWithinAt (r τ) hslice hmaps)
    rw [partialRho_apply, hda.deriv]
  have hL01 : L (0, 1) = g := by
    have hslice : HasDerivWithinAt (fun t : ℝ ↦ (r τ, t)) (0, 1) S τ :=
      HasDerivWithinAt.prodMk (hasDerivWithinAt_const τ S (r τ)) (hasDerivWithinAt_id τ S)
    have hmaps : MapsTo (fun t : ℝ ↦ (r τ, t)) S (univ ×ˢ S) := fun _ ht' ↦ ⟨trivial, ht'⟩
    have hdt : HasDerivWithinAt (fun t ↦ F (r τ, t)) (L (0, 1)) S τ :=
      hdf.comp_hasDerivWithinAt τ hslice hmaps
    have hclm := (hS τ hτ).eq hdt ht
    simpa using congrArg (fun φ : ℝ →L[ℝ] ℝ ↦ φ (1 : ℝ)) hclm
  have hcurve : HasDerivWithinAt (fun t ↦ (r t, t)) (r', 1) S τ :=
    HasDerivWithinAt.prodMk hr (hasDerivWithinAt_id τ S)
  have hmaps_c : MapsTo (fun t ↦ (r t, t)) S (univ ×ˢ S) := fun _ ht' ↦ ⟨trivial, ht'⟩
  have hcomp : HasDerivWithinAt (fun t ↦ F (r t, t)) (L (r', 1)) S τ :=
    hdf.comp_hasDerivWithinAt_of_eq τ hcurve hmaps_c rfl
  have hvec : (r', (1 : ℝ)) = r' • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hval : L (r', 1) = r' * partialRho F (r τ) τ + g := by
    rw [hvec, map_add, map_smul, hL10, hL01, smul_eq_mul]
  rwa [hval] at hcomp

/-- On an open set $\Omega \subseteq \mathbb{R} \times \mathbb{R}$, if $F$ is $C^{m+1}$, then
`q ↦ partialRho F q.1 q.2` is $C^m$ on $\Omega$. -/
theorem contDiffOn_partialRho_of_isOpen {m : WithTop ℕ∞} {F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ (m + 1) F Ω) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ ↦ partialRho F q.1 q.2) Ω := by
  have hfd : ContDiffOn ℝ m (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ le_rfl
  have hev : ContDiffOn ℝ m (fun q ↦ fderiv ℝ F q (1, 0)) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hfd
  refine hev.congr fun q hq ↦ ?_
  have hd : DifferentiableAt ℝ F q :=
    (hF.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
  exact (hasDerivAt_partialRho_of_differentiableAt hd).2.symm

/-- On an open set $\Omega \subseteq \mathbb{R} \times \mathbb{R}$, if $F$ is $C^{m+1}$, then
`q ↦ partialTheta F q.1 q.2` is $C^m$ on $\Omega$. -/
theorem contDiffOn_partialTheta_of_isOpen {m : WithTop ℕ∞} {F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ (m + 1) F Ω) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ ↦ partialTheta F q.1 q.2) Ω := by
  have hfd : ContDiffOn ℝ m (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ le_rfl
  have hev : ContDiffOn ℝ m (fun q ↦ fderiv ℝ F q (0, 1)) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hfd
  refine hev.congr fun q hq ↦ ?_
  have hd : DifferentiableAt ℝ F q :=
    (hF.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
  exact (hasDerivAt_partialTheta_of_differentiableAt hd).2.symm

/-- If $F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is $C^2$ at $(\rho, \theta)$, then the
mixed partial derivatives exist and satisfy Schwarz's symmetry relation
$\partial_\theta (\partial_\rho F)(\rho, \theta) = \partial_\rho (\partial_\theta F)(\rho, \theta)$.
-/
theorem hasDerivAt_partialRho_theta_of_contDiffAt {F : ℝ × ℝ → ℝ} {ρ θ : ℝ}
    (hF : ContDiffAt ℝ 2 F (ρ, θ)) :
    HasDerivAt (fun t ↦ partialRho F ρ t)
        (partialRho (fun q ↦ partialTheta F q.1 q.2) ρ θ) θ ∧
      partialTheta (fun q ↦ partialRho F q.1 q.2) ρ θ =
        partialRho (fun q ↦ partialTheta F q.1 q.2) ρ θ := by
  have hsymm : IsSymmSndFDerivAt ℝ F (ρ, θ) := hF.isSymmSndFDerivAt (by simp)
  have hev : ∀ᶠ q in 𝓝 (ρ, θ), DifferentiableAt ℝ F q :=
    (hF.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt two_ne_zero
  have hfd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (ρ, θ)) (ρ, θ) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have ht_ev : (fun t ↦ fderiv ℝ F (ρ, t) (1, 0)) =ᶠ[𝓝 θ] (fun t ↦ partialRho F ρ t) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (ρ, t)) θ :=
      continuousAt_const.prodMk continuousAt_id
    exact (hcont.eventually hev).mono fun t ht ↦ (hasDerivAt_partialRho_of_differentiableAt ht).2
  have hr_ev : (fun r ↦ fderiv ℝ F (r, θ) (0, 1)) =ᶠ[𝓝 ρ] (fun r ↦ partialTheta F r θ) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (r, θ)) ρ :=
      continuousAt_id.prodMk continuousAt_const
    exact (hcont.eventually hev).mono fun r hr ↦ (hasDerivAt_partialTheta_of_differentiableAt hr).2
  have ht_slice : HasDerivAt (fun t : ℝ ↦ (ρ, t)) (0, 1) θ :=
    HasDerivAt.prodMk (hasDerivAt_const θ ρ) (hasDerivAt_id θ)
  have hr_slice : HasDerivAt (fun r : ℝ ↦ (r, θ)) (1, 0) ρ :=
    HasDerivAt.prodMk (hasDerivAt_id ρ) (hasDerivAt_const ρ θ)
  have ht_raw : HasDerivAt (fun t ↦ fderiv ℝ F (ρ, t) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (ρ, θ) (0, 1) (1, 0)) θ := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (ρ, θ) hfd
    exact h1.comp_hasDerivAt θ ht_slice
  have hr_raw : HasDerivAt (fun r ↦ fderiv ℝ F (r, θ) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (ρ, θ) (1, 0) (0, 1)) ρ := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (ρ, θ) hfd
    exact h1.comp_hasDerivAt ρ hr_slice
  have ht_fin : HasDerivAt (fun t ↦ partialRho F ρ t)
      (fderiv ℝ (fderiv ℝ F) (ρ, θ) (0, 1) (1, 0)) θ := ht_raw.congr_of_eventuallyEq ht_ev.symm
  have hr_fin : HasDerivAt (fun r ↦ partialTheta F r θ)
      (fderiv ℝ (fderiv ℝ F) (ρ, θ) (1, 0) (0, 1)) ρ := hr_raw.congr_of_eventuallyEq hr_ev.symm
  have hcomm : fderiv ℝ (fderiv ℝ F) (ρ, θ) (0, 1) (1, 0) =
      partialRho (fun q ↦ partialTheta F q.1 q.2) ρ θ := by
    rw [hsymm (0, 1) (1, 0), partialRho_apply, hr_fin.deriv]
  rw [hcomm] at ht_fin
  exact ⟨ht_fin, by rw [partialTheta_apply, ht_fin.deriv]⟩

/-- Symmetry of mixed partial derivatives on an open set $\Omega$ for $C^2$ functions. -/
theorem partialTheta_partialRho_of_contDiffOn {F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 2 F Ω) {ρ θ : ℝ} (hq : (ρ, θ) ∈ Ω) :
    partialTheta (fun q ↦ partialRho F q.1 q.2) ρ θ =
      partialRho (fun q ↦ partialTheta F q.1 q.2) ρ θ :=
  (hasDerivAt_partialRho_theta_of_contDiffAt (hF.contDiffAt (hΩ.mem_nhds hq))).2

/-! ### Relativistic kinematic primitives and bounds -/

/-- Dimensionless relativistic Lorentz factor $\gamma(P) = \sqrt{1 + P^2}$. -/
def lorentzGamma (P : ℝ) : ℝ :=
  √(1 + P ^ 2)

theorem lorentzGamma_def : lorentzGamma = fun P ↦ √(1 + P ^ 2) := by rfl

@[grind =]
theorem lorentzGamma_apply (P : ℝ) : lorentzGamma P = √(1 + P ^ 2) := by rfl

@[simp, grind =]
theorem lorentzGamma_zero : lorentzGamma 0 = 1 := by
  simp [lorentzGamma_apply]

@[simp, grind =]
theorem lorentzGamma_neg (P : ℝ) : lorentzGamma (-P) = lorentzGamma P := by
  simp [lorentzGamma_apply]

/-- The Lorentz factor $\gamma(P) = \sqrt{1 + P^2}$ is at least $1$. -/
theorem one_le_lorentzGamma (P : ℝ) : 1 ≤ lorentzGamma P := by
  rw [lorentzGamma_apply]
  exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg P])

/-- The Lorentz factor $\gamma(P)$ is strictly positive for all $P \in \mathbb{R}$. -/
theorem lorentzGamma_pos (P : ℝ) : 0 < lorentzGamma P :=
  lt_of_lt_of_le zero_lt_one (one_le_lorentzGamma P)

theorem lorentzGamma_sq (P : ℝ) : lorentzGamma P ^ 2 = 1 + P ^ 2 := by
  rw [lorentzGamma_apply, Real.sq_sqrt (by positivity)]

/-- The Lorentz factor $\gamma(P) = \sqrt{1 + P^2}$ is smooth on $\mathbb{R}$. -/
theorem contDiff_lorentzGamma : ContDiff ℝ ∞ lorentzGamma := by
  rw [lorentzGamma_def]
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun P ↦ by positivity

/-- Dimensionless relativistic electron velocity $V(P) = P / \sqrt{1 + P^2}$. -/
def relVelocity (P : ℝ) : ℝ :=
  P / √(1 + P ^ 2)

theorem relVelocity_def : relVelocity = fun P ↦ P / √(1 + P ^ 2) := by rfl

@[grind =]
theorem relVelocity_apply (P : ℝ) : relVelocity P = P / √(1 + P ^ 2) := by rfl

theorem relVelocity_eq_div_lorentzGamma (P : ℝ) : relVelocity P = P / lorentzGamma P := by
  rw [relVelocity_apply, lorentzGamma_apply]

@[simp, grind =]
theorem relVelocity_zero : relVelocity 0 = 0 := by
  simp [relVelocity_apply]

@[simp, grind =]
theorem relVelocity_neg (P : ℝ) : relVelocity (-P) = -relVelocity P := by
  rw [relVelocity_apply, relVelocity_apply, neg_sq, neg_div]

@[simp, grind =]
theorem relVelocity_eq_zero_iff (P : ℝ) : relVelocity P = 0 ↔ P = 0 := by
  rw [relVelocity_eq_div_lorentzGamma, div_eq_zero_iff]
  exact or_iff_left (lorentzGamma_pos P).ne'

/-- The dimensionless relativistic speed satisfies $|V(P)| < 1$ for every momentum $P$. -/
theorem abs_relVelocity_lt_one (P : ℝ) : |relVelocity P| < 1 := by
  rw [relVelocity_apply, abs_div, abs_of_pos (by positivity : 0 < √(1 + P ^ 2)),
    div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt (by linarith [sq_abs P])

/-- Derivative of the Lorentz factor $\gamma'(P) = V(P)$. -/
theorem hasDerivAt_lorentzGamma (P : ℝ) : HasDerivAt lorentzGamma (relVelocity P) P := by
  rw [lorentzGamma_def, relVelocity_apply]
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * P) P := by
    simpa using (hasDerivAt_pow 2 P).const_add 1
  convert hpoly.sqrt (by positivity) using 1
  field_simp

/-- The relativistic velocity $V(P) = P / \sqrt{1 + P^2}$ is smooth on $\mathbb{R}$. -/
theorem contDiff_relVelocity : ContDiff ℝ ∞ relVelocity := by
  rw [relVelocity_def]
  exact contDiff_id.div (by simpa [lorentzGamma_def] using contDiff_lorentzGamma)
    fun P ↦ (lorentzGamma_pos P).ne'

/-- Relativistic momentum-velocity curvature $K(P) = (1 + P^2)^{-3/2} = V'(P)$. -/
def relCurvature (P : ℝ) : ℝ :=
  (1 + P ^ 2) ^ (-3 / 2 : ℝ)

theorem relCurvature_def : relCurvature = fun P ↦ (1 + P ^ 2) ^ (-3 / 2 : ℝ) := by rfl

@[grind =]
theorem relCurvature_apply (P : ℝ) : relCurvature P = (1 + P ^ 2) ^ (-3 / 2 : ℝ) := by rfl

theorem relCurvature_eq_one_div_sqrt_pow (P : ℝ) :
    relCurvature P = 1 / √(1 + P ^ 2) ^ 3 := by
  rw [relCurvature_apply, Real.rpow_div_two_eq_sqrt _ (by positivity)]
  have hs : 0 < √(1 + P ^ 2) := by positivity
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast,
    one_div]

theorem relCurvature_eq_inv_lorentzGamma_pow (P : ℝ) :
    relCurvature P = (lorentzGamma P)⁻¹ ^ 3 := by
  rw [relCurvature_eq_one_div_sqrt_pow, lorentzGamma_apply, one_div, inv_pow]

@[simp, grind =]
theorem relCurvature_zero : relCurvature 0 = 1 := by
  simp [relCurvature_apply]

@[simp, grind =]
theorem relCurvature_neg (P : ℝ) : relCurvature (-P) = relCurvature P := by
  simp [relCurvature_apply]

/-- Strict positivity $0 < K(P)$ for all $P \in \mathbb{R}$. -/
theorem relCurvature_pos (P : ℝ) : 0 < relCurvature P := by
  rw [relCurvature_apply]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Upper bound $K(P) \le 1$ for all $P \in \mathbb{R}$. -/
theorem relCurvature_le_one (P : ℝ) : relCurvature P ≤ 1 := by
  rw [relCurvature_eq_one_div_sqrt_pow, div_le_one (pow_pos (by positivity) 3)]
  have h1 : 1 ≤ √(1 + P ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg P])
  exact one_le_pow₀ h1

theorem sub_relCurvature_nonneg (P : ℝ) : 0 ≤ 1 - relCurvature P :=
  sub_nonneg.2 (relCurvature_le_one P)

/-- Quadratic deviation bound $1 - K(P) \le \frac{3}{2} P^2$. -/
theorem one_sub_relCurvature_le (P : ℝ) : 1 - relCurvature P ≤ (3 / 2 : ℝ) * P ^ 2 := by
  rw [relCurvature_eq_inv_lorentzGamma_pow]
  have hg1 : 1 ≤ lorentzGamma P := one_le_lorentzGamma P
  have hgpos : 0 < lorentzGamma P := lorentzGamma_pos P
  have hsq : lorentzGamma P ^ 2 = 1 + P ^ 2 := lorentzGamma_sq P
  have hinv_le : (lorentzGamma P)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
  have hinv_pos : 0 < (lorentzGamma P)⁻¹ := inv_pos.2 hgpos
  have h1 : 1 - (lorentzGamma P)⁻¹ ^ 3 =
      (1 - (lorentzGamma P)⁻¹) * (1 + (lorentzGamma P)⁻¹ + (lorentzGamma P)⁻¹ ^ 2) := by ring
  have hsum : 1 + (lorentzGamma P)⁻¹ + (lorentzGamma P)⁻¹ ^ 2 ≤ 3 := by nlinarith
  have hsub : 1 - (lorentzGamma P)⁻¹ ≤ (1 / 2 : ℝ) * P ^ 2 := by
    have hmul : 1 - (lorentzGamma P)⁻¹ = P ^ 2 / (lorentzGamma P * (lorentzGamma P + 1)) := by
      field_simp [hgpos.ne']
      nlinarith [hsq]
    rw [hmul, div_le_iff₀ (by positivity)]
    nlinarith [hg1]
  nlinarith [sub_nonneg.2 hinv_le]

/-- Derivative of the relativistic velocity $V'(P) = K(P) = (1 + P^2)^{-3/2}$. -/
theorem hasDerivAt_relVelocity (P : ℝ) : HasDerivAt relVelocity (relCurvature P) P := by
  have hfun : relVelocity = fun x ↦ x / lorentzGamma x :=
    funext relVelocity_eq_div_lorentzGamma
  rw [hfun]
  have hpos : 0 < lorentzGamma P := lorentzGamma_pos P
  have hdiv : HasDerivAt (fun x ↦ x / lorentzGamma x)
      ((1 * lorentzGamma P - id P * relVelocity P) / lorentzGamma P ^ 2) P :=
    (hasDerivAt_id P).div (hasDerivAt_lorentzGamma P) hpos.ne'
  convert hdiv using 1
  rw [relCurvature_eq_inv_lorentzGamma_pow, relVelocity_eq_div_lorentzGamma]
  have hsq := lorentzGamma_sq P
  field_simp [hpos.ne']
  dsimp [id]
  linarith

/-- The relativistic velocity $V(P)$ is globally $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_relVelocity : LipschitzWith 1 relVelocity := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun P ↦ (hasDerivAt_relVelocity P).differentiableAt)
    fun P ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hasDerivAt_relVelocity P).deriv,
    abs_of_pos (relCurvature_pos P), NNReal.coe_one]
  exact relCurvature_le_one P

/-- The relativistic curvature $K(P) = (1 + P^2)^{-3/2}$ is smooth on $\mathbb{R}$. -/
theorem contDiff_relCurvature : ContDiff ℝ ∞ relCurvature := by
  have hfun : relCurvature = fun P ↦ (lorentzGamma P)⁻¹ ^ 3 :=
    funext relCurvature_eq_inv_lorentzGamma_pow
  rw [hfun]
  exact (contDiff_lorentzGamma.inv fun P ↦ (lorentzGamma_pos P).ne').pow 3

/-- Characteristic mechanical-electrostatic energy $\mathcal{E}(P, E) = 2\sqrt{1 + P^2} + E^2$. -/
def charEnergy (P E : ℝ) : ℝ :=
  2 * √(1 + P ^ 2) + E ^ 2

theorem charEnergy_def : charEnergy = fun P E ↦ 2 * √(1 + P ^ 2) + E ^ 2 := by rfl

@[grind =]
theorem charEnergy_apply (P E : ℝ) : charEnergy P E = 2 * √(1 + P ^ 2) + E ^ 2 := by rfl

@[simp, grind =]
theorem charEnergy_zero : charEnergy 0 0 = 2 := by
  simp [charEnergy_apply]

/-- The characteristic energy satisfies $\mathcal{E}(P, E) \ge 2$, with minimum $2$ at the
equilibrium $(0, 0)$. -/
theorem two_le_charEnergy (P E : ℝ) : 2 ≤ charEnergy P E := by
  rw [charEnergy_apply, ← lorentzGamma_apply]
  nlinarith [one_le_lorentzGamma P, sq_nonneg E]

theorem charEnergy_pos (P E : ℝ) : 0 < charEnergy P E := by
  linarith [two_le_charEnergy P E]

/-- Equilibrium characterization $\mathcal{E}(P, E) = 2 \iff P = 0 \wedge E = 0$. -/
theorem charEnergy_eq_two_iff (P E : ℝ) : charEnergy P E = 2 ↔ P = 0 ∧ E = 0 := by
  constructor
  · intro h
    rw [charEnergy_apply, ← lorentzGamma_apply] at h
    have hg : lorentzGamma P = 1 := by nlinarith [one_le_lorentzGamma P, sq_nonneg E]
    have hE2 : E ^ 2 = 0 := by nlinarith
    have hP2 : P ^ 2 = 0 := by
      have hsq := lorentzGamma_sq P
      rw [hg] at hsq
      linarith
    exact ⟨sq_eq_zero_iff.mp hP2, sq_eq_zero_iff.mp hE2⟩
  · rintro ⟨rfl, rfl⟩
    exact charEnergy_zero

/-- Bound $\sqrt{1 + P^2} \le \mathcal{E}(P, E) / 2$ from nonnegativity of $E^2$. -/
theorem sqrt_one_add_sq_le_charEnergy_div_two (P E : ℝ) :
    √(1 + P ^ 2) ≤ charEnergy P E / 2 := by
  rw [charEnergy_apply]
  linarith [sq_nonneg E]

/-- Bound $E^2 \le \mathcal{E}(P, E) - 2$ from $\sqrt{1 + P^2} \ge 1$. -/
theorem sq_le_charEnergy_sub_two (P E : ℝ) : E ^ 2 ≤ charEnergy P E - 2 := by
  rw [charEnergy_apply, ← lorentzGamma_apply]
  linarith [one_le_lorentzGamma P]

/-- Strictly positive lower bound $K_-(P, E) = 8 / \mathcal{E}(P, E)^3$ on relativistic curvature
along characteristics. -/
def curvatureLower (P E : ℝ) : ℝ :=
  8 / charEnergy P E ^ 3

theorem curvatureLower_def : curvatureLower = fun P E ↦ 8 / charEnergy P E ^ 3 := by rfl

@[grind =]
theorem curvatureLower_apply (P E : ℝ) : curvatureLower P E = 8 / charEnergy P E ^ 3 := by rfl

@[simp, grind =]
theorem curvatureLower_zero : curvatureLower 0 0 = 1 := by
  norm_num [curvatureLower_apply]

/-- Strict positivity $0 < K_-(P, E)$. -/
theorem curvatureLower_pos (P E : ℝ) : 0 < curvatureLower P E := by
  rw [curvatureLower_apply]
  exact div_pos (by norm_num) (pow_pos (charEnergy_pos P E) 3)

/-- Upper bound $K_-(P, E) \le 1$. -/
theorem curvatureLower_le_one (P E : ℝ) : curvatureLower P E ≤ 1 := by
  rw [curvatureLower_apply, div_le_one (pow_pos (charEnergy_pos P E) 3)]
  have h2 : (2 : ℝ) ^ 3 ≤ charEnergy P E ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (two_le_charEnergy P E) 3
  linarith

/-- Any state $(P_1, E_1)$ with characteristic energy at most $\mathcal{E}(P_0, E_0)$ satisfies
$K_-(P_0, E_0) \le K(P_1)$. -/
theorem curvatureLower_le_relCurvature_of_charEnergy_le {P₁ E₁ P₀ E₀ : ℝ}
    (h : charEnergy P₁ E₁ ≤ charEnergy P₀ E₀) :
    curvatureLower P₀ E₀ ≤ relCurvature P₁ := by
  rw [curvatureLower_apply, relCurvature_eq_one_div_sqrt_pow]
  have hs : 0 < √(1 + P₁ ^ 2) := by positivity
  have hE0 : 0 < charEnergy P₀ E₀ := charEnergy_pos P₀ E₀
  have hle : √(1 + P₁ ^ 2) ≤ charEnergy P₀ E₀ / 2 :=
    (sqrt_one_add_sq_le_charEnergy_div_two P₁ E₁).trans (by linarith)
  have hpow : √(1 + P₁ ^ 2) ^ 3 ≤ (charEnergy P₀ E₀ / 2) ^ 3 :=
    pow_le_pow_left₀ hs.le hle 3
  rw [div_le_div_iff₀ (pow_pos hE0 3) (pow_pos hs 3)]
  linarith [show (charEnergy P₀ E₀ / 2) ^ 3 = charEnergy P₀ E₀ ^ 3 / 8 by ring]

end Papers.arxiv_2103_11685

end

end
