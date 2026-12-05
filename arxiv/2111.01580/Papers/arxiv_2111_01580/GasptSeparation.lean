module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Bryukhov, "Potential Vector Fields in R^4 and New Generalizations of the Cauchy-Riemann
System", arXiv:2111.01580 (v2), https://arxiv.org/abs/2111.01580. Original paper copyright (c)
2021 Dmitry Bryukhov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2111_01580.Foundations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Generalized Axially Symmetric Potential Theory and Separation of Variables

Meridian-plane partial derivatives and $C^2$ calculus on $\mathbb{R} \times \mathbb{R}$,
meridional scalar potentials for the $\alpha$-axial and $\alpha$-hyperbolic Weinstein equations,
the generalized axially symmetric potential equation (GASPE), the generalized Stokes–Beltrami
system and conjugate GASPE, separation of variables, and exact hyperbolic/Bessel solutions for
`arXiv:2111.01580v2`.

## Main declarations

* Meridian partial derivatives and $C^2$ calculus on $\mathbb{R} \times \mathbb{R}$:
  `partialX0`, `partialRho`, `partialX0_def`, `partialRho_def`, `partialX0_eq_fderiv`,
  `partialRho_eq_fderiv`, `partialX0_of_hasDerivAt`, `partialRho_of_hasDerivAt`,
  `contDiffAt_partialX0`, `contDiffAt_partialRho`, `partialX0_partialRho_comm`,
  `hasFDerivAt_meridionalMap`.
* GASPE, generalized Stokes–Beltrami system, and meridional potential equivalences:
  `IsGASPEAt`, `isGASPEAt_def`, `IsConjugateGASPEAt`, `isConjugateGASPEAt_def`,
  `IsGenStokesBeltramiAt`, `isGenStokesBeltramiAt_def`, `gradient_meridionalPotential`,
  `isAxialWeinstein_meridionalPotential_iff_isGASPEAt`,
  `isWeinstein_meridionalPotential_iff_isGASPEAt`, `isGASPEAt_of_isGenStokesBeltrami`.
* Separation of variables and exact hyperbolic / Bessel solutions:
  `isGASPEAt_mul_iff_sep_ratio`, `isGASPEAt_sep_iff_ode`, `isGASPEAt_mul_of_sep_ode`,
  `sep_ode_cosh_sinh`, `sep_ode_besselJ_besselY`, `contDiffAt_separated_bessel`,
  `isGASPEAt_separated_bessel`.

## Source correspondence

Formalizes the second half of Section 2 (`\label{Euler-Poisson-Darboux equation-alpha}`,
`\label{generalized Stokes-Beltrami}`, `\label{eq-sep-x_2-x_0-hyper-cyl}`) of Dmitry Bryukhov,
*Potential Vector Fields in $\mathbb{R}^4$ and New Generalizations of the Cauchy-Riemann System*,
`arXiv:2111.01580v2`.
-/

@[expose] public section

namespace Papers.arxiv_2111_01580

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Meridian partial derivatives and $C^2$ calculus on `ℝ × ℝ` -/

/-- Meridian partial derivative $\partial g / \partial x_0$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def partialX0 (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ g (t, p.2)) p.1

/-- Meridian partial derivative $\partial g / \partial \rho$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def partialRho (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun r ↦ g (p.1, r)) p.2

/-- Definitional unfolding of `partialX0`. -/
theorem partialX0_def (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX0 g p = deriv (fun t ↦ g (t, p.2)) p.1 := rfl

/-- Definitional unfolding of `partialRho`. -/
theorem partialRho_def (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho g p = deriv (fun r ↦ g (p.1, r)) p.2 := rfl

/-- Evaluation of `partialX0 g p` as `fderiv ℝ g p (1, 0)` when `g` is differentiable at `p`. -/
theorem partialX0_eq_fderiv {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    partialX0 g p = fderiv ℝ g p (1, 0) := by
  have hd : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  rw [partialX0_def]
  exact (hg.hasFDerivAt.comp_hasDerivAt p.1 hd).deriv

/-- Evaluation of `partialRho g p` as `fderiv ℝ g p (0, 1)` when `g` is differentiable at `p`. -/
theorem partialRho_eq_fderiv {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    partialRho g p = fderiv ℝ g p (0, 1) := by
  have hd : HasDerivAt (fun r : ℝ ↦ (p.1, r)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  rw [partialRho_def]
  exact (hg.hasFDerivAt.comp_hasDerivAt p.2 hd).deriv

/-- Evaluation of `partialX0 g p` from a 1D derivative witness along the first coordinate. -/
theorem partialX0_of_hasDerivAt {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {d : ℝ}
    (hg : HasDerivAt (fun t ↦ g (t, p.2)) d p.1) :
    partialX0 g p = d := by
  rw [partialX0_def, hg.deriv]

/-- Evaluation of `partialRho g p` from a 1D derivative witness along the second coordinate. -/
theorem partialRho_of_hasDerivAt {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {d : ℝ}
    (hg : HasDerivAt (fun r ↦ g (p.1, r)) d p.2) :
    partialRho g p = d := by
  rw [partialRho_def, hg.deriv]

private lemma clm_apply_prod (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

/-- If `g` is $C^2$ at `p`, then `partialX0 g` is $C^1$ at `p`. -/
theorem contDiffAt_partialX0 {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    ContDiffAt ℝ 1 (partialX0 g) p := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hev : partialX0 g =ᶠ[𝓝 p] ev ∘ fderiv ℝ g := by
    obtain ⟨U, hU, hCU⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hpV⟩
    filter_upwards [hVo.mem_nhds hpV] with q hq
    exact partialX0_eq_fderiv (((hCU.mono hVU).contDiffAt (hVo.mem_nhds hq)).differentiableAt
      two_ne_zero)
  exact (ev.contDiff.contDiffAt.comp p (hg.fderiv_right h12)).congr_of_eventuallyEq hev

/-- If `g` is $C^2$ at `p`, then `partialRho g` is $C^1$ at `p`. -/
theorem contDiffAt_partialRho {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    ContDiffAt ℝ 1 (partialRho g) p := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  have hev : partialRho g =ᶠ[𝓝 p] ev ∘ fderiv ℝ g := by
    obtain ⟨U, hU, hCU⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hpV⟩
    filter_upwards [hVo.mem_nhds hpV] with q hq
    exact partialRho_eq_fderiv (((hCU.mono hVU).contDiffAt (hVo.mem_nhds hq)).differentiableAt
      two_ne_zero)
  exact (ev.contDiff.contDiffAt.comp p (hg.fderiv_right h12)).congr_of_eventuallyEq hev

/-- Symmetry of mixed second partial derivatives on $\mathbb{R} \times \mathbb{R}$ for $C^2$
functions. -/
theorem partialX0_partialRho_comm {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    partialX0 (partialRho g) p = partialRho (partialX0 g) p := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right h12).differentiableAt one_ne_zero
  obtain ⟨U, hU, hCU⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hpV⟩
  let ev10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  let ev01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  have hev10 : partialX0 g =ᶠ[𝓝 p] ev10 ∘ fderiv ℝ g := by
    filter_upwards [hVo.mem_nhds hpV] with q hq
    exact partialX0_eq_fderiv (((hCU.mono hVU).contDiffAt (hVo.mem_nhds hq)).differentiableAt
      two_ne_zero)
  have hev01 : partialRho g =ᶠ[𝓝 p] ev01 ∘ fderiv ℝ g := by
    filter_upwards [hVo.mem_nhds hpV] with q hq
    exact partialRho_eq_fderiv (((hCU.mono hVU).contDiffAt (hVo.mem_nhds hq)).differentiableAt
      two_ne_zero)
  have hA : HasFDerivAt (partialRho g) (ev01.comp (fderiv ℝ (fderiv ℝ g) p)) p :=
    (ev01.hasFDerivAt.comp p hdf.hasFDerivAt).congr_of_eventuallyEq hev01
  have hB : HasFDerivAt (partialX0 g) (ev10.comp (fderiv ℝ (fderiv ℝ g) p)) p :=
    (ev10.hasFDerivAt.comp p hdf.hasFDerivAt).congr_of_eventuallyEq hev10
  rw [partialX0_eq_fderiv hA.differentiableAt, hA.fderiv,
    partialRho_eq_fderiv hB.differentiableAt, hB.fderiv]
  exact hg.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- Fréchet derivative of the meridional projection `y ↦ (y 0, cylRho y)` at any point with
`0 < cylRho x`. -/
theorem hasFDerivAt_meridionalMap {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0, cylRho y))
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).prod
        ((x 1 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
          (x 2 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
          (x 3 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 3)) x :=
  (hasFDerivAt_coord 0 x).prodMk (hasFDerivAt_cylRho hx)

/-! ### GASPE, conjugate GASPE, generalized Stokes–Beltrami system, and meridional potentials -/

/-- Generalized axially symmetric potential equation (GASPE / elliptic Euler–Poisson–Darboux
equation) $\rho (\partial_{x_0}^2 g + \partial_\rho^2 g) - (\alpha - 2) \partial_\rho g = 0$
at $p = (x_0, \rho)$. -/
def IsGASPEAt (α : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 * (partialX0 (partialX0 g) p + partialRho (partialRho g) p) -
    (α - 2) * partialRho g p = 0

/-- Equivalence unfolding `IsGASPEAt`. -/
theorem isGASPEAt_def (α : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsGASPEAt α g p ↔
      p.2 * (partialX0 (partialX0 g) p + partialRho (partialRho g) p) -
        (α - 2) * partialRho g p = 0 :=
  Iff.rfl

/-- Conjugate generalized axially symmetric potential equation satisfied by Stokes' stream
function $\hat{g}$:
$\rho (\partial_{x_0}^2 \hat{g} + \partial_\rho^2 \hat{g}) + (\alpha - 2) \partial_\rho \hat{g}
= 0$. -/
def IsConjugateGASPEAt (α : ℝ) (gHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 * (partialX0 (partialX0 gHat) p + partialRho (partialRho gHat) p) +
    (α - 2) * partialRho gHat p = 0

/-- Equivalence unfolding `IsConjugateGASPEAt`. -/
theorem isConjugateGASPEAt_def (α : ℝ) (gHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsConjugateGASPEAt α gHat p ↔
      p.2 * (partialX0 (partialX0 gHat) p + partialRho (partialRho gHat) p) +
        (α - 2) * partialRho gHat p = 0 :=
  Iff.rfl

/-- Generalized Stokes–Beltrami system in the meridian half-plane:
$\rho^{2 - \alpha} \partial_{x_0} g = \partial_\rho \hat{g}$ and
$\rho^{2 - \alpha} \partial_\rho g = -\partial_{x_0} \hat{g}$. -/
def IsGenStokesBeltramiAt (α : ℝ) (g gHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 ^ (2 - α) * partialX0 g p = partialRho gHat p ∧
    p.2 ^ (2 - α) * partialRho g p = -partialX0 gHat p

/-- Equivalence unfolding `IsGenStokesBeltramiAt`. -/
theorem isGenStokesBeltramiAt_def (α : ℝ) (g gHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsGenStokesBeltramiAt α g gHat p ↔
      p.2 ^ (2 - α) * partialX0 g p = partialRho gHat p ∧
        p.2 ^ (2 - α) * partialRho g p = -partialX0 gHat p :=
  Iff.rfl

/-- Gradient components and axial symmetry of a meridional scalar potential
$h(y) = g(y_0, \rho(y))$ outside the $x_0$-axis (`0 < cylRho x`):
$V_0 = \partial_{x_0} g$, $V_m = (\partial_\rho g)(x_m / \rho)$ for $m \in \{1, 2, 3\}$, and
`IsAxialSymmAt (gradient h) x`. -/
theorem gradient_meridionalPotential {g : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) (hg : DifferentiableAt ℝ g (x 0, cylRho x)) :
    let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ g (y 0, cylRho y)
    gradient h x 0 = partialX0 g (x 0, cylRho x) ∧
      (∀ m : Fin 4, m ≠ 0 →
        gradient h x m = partialRho g (x 0, cylRho x) * (x m / cylRho x)) ∧
      IsAxialSymmAt (gradient h) x := by
  dsimp only
  let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ g (y 0, cylRho y)
  have hf : HasFDerivAt h
      ((fderiv ℝ g (x 0, cylRho x)).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).prod
          ((x 1 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
            (x 2 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
            (x 3 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 3))) x :=
    hg.hasFDerivAt.comp x (hasFDerivAt_meridionalMap hx)
  have h0 : gradient h x 0 = partialX0 g (x 0, cylRho x) := by
    rw [← partialDeriv_eq_gradient h x 0, partialDeriv_of_hasFDerivAt hf 0]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
    rw [clm_apply_prod, ← partialX0_eq_fderiv hg, ← partialRho_eq_fderiv hg]
    simp
  have hm : ∀ m : Fin 4, m ≠ 0 →
      gradient h x m = partialRho g (x 0, cylRho x) * (x m / cylRho x) := by
    intro m hm0
    rw [← partialDeriv_eq_gradient h x m, partialDeriv_of_hasFDerivAt hf m]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
    rw [clm_apply_prod, ← partialX0_eq_fderiv hg, ← partialRho_eq_fderiv hg]
    fin_cases m
    · exact absurd rfl hm0
    · simp; ring
    · simp; ring
    · simp; ring
  have hax : IsAxialSymmAt (gradient h) x := by
    change gradient h x 1 * x 2 = gradient h x 2 * x 1 ∧
      gradient h x 1 * x 3 = gradient h x 3 * x 1 ∧
      gradient h x 2 * x 3 = gradient h x 3 * x 2
    rw [hm 1 (by decide), hm 2 (by decide), hm 3 (by decide)]
    exact ⟨by ring, by ring, by ring⟩
  exact ⟨h0, hm, hax⟩

/-- A meridional scalar potential $h(y) = g(y_0, \rho(y))$ with $g$ of class $C^2$ at
$(x_0, \rho(x))$ (`0 < cylRho x`) satisfies the $\alpha$-axial Weinstein equation at `x` if and
only if $g$ satisfies GASPE at $(x_0, \rho(x))$. -/
theorem isAxialWeinstein_meridionalPotential_iff_isGASPEAt (α : ℝ)
    {g : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) (hg : ContDiffAt ℝ 2 g (x 0, cylRho x)) :
    IsAxialWeinsteinHarmonicAt α (fun y ↦ g (y 0, cylRho y)) x ↔
      IsGASPEAt α g (x 0, cylRho x) := by
  let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ g (y 0, cylRho y)
  have hmap_c : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0, cylRho y)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.contDiffAt.prodMk
      ((contDiffAt_cylRho hx).of_le le_top)
  have hc2 : ContDiffAt ℝ 2 h x := hg.comp x hmap_c
  obtain ⟨U, hU, hCU⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hpV⟩
  have hcont_map : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0, cylRho y)) x :=
    (hasFDerivAt_meridionalMap hx).continuousAt
  have hopen_rho : IsOpen {y : EuclideanSpace ℝ (Fin 4) | 0 < cylRho y} :=
    isOpen_lt continuous_const (Real.continuous_sqrt.comp (by fun_prop))
  have hnhds : ∀ᶠ y in 𝓝 x, 0 < cylRho y ∧ DifferentiableAt ℝ g (y 0, cylRho y) := by
    filter_upwards [hopen_rho.mem_nhds hx, hcont_map.preimage_mem_nhds (hVo.mem_nhds hpV)]
      with y hyρ hyV
    exact ⟨hyρ, ((hCU.mono hVU).contDiffAt (hVo.mem_nhds hyV)).differentiableAt two_ne_zero⟩
  have hdg0 : DifferentiableAt ℝ g (x 0, cylRho x) := hg.differentiableAt two_ne_zero
  have hpm_eq : ∀ m : Fin 4, m ≠ 0 →
      partialDeriv h m x = partialRho g (x 0, cylRho x) * (x m / cylRho x) := fun m hm ↦ by
    rw [partialDeriv_eq_gradient h x m, (gradient_meridionalPotential hx hdg0).2.1 m hm]
  have hd_gx0 : DifferentiableAt ℝ (partialX0 g) (x 0, cylRho x) :=
    (contDiffAt_partialX0 hg).differentiableAt one_ne_zero
  have hd_grho : DifferentiableAt ℝ (partialRho g) (x 0, cylRho x) :=
    (contDiffAt_partialRho hg).differentiableAt one_ne_zero
  have hd00 : partialDeriv2 h 0 0 x = partialX0 (partialX0 g) (x 0, cylRho x) := by
    have hev : partialDeriv h 0 =ᶠ[𝓝 x] fun y ↦ partialX0 g (y 0, cylRho y) := by
      filter_upwards [hnhds] with y ⟨hyρ, hyg⟩
      rw [partialDeriv_eq_gradient h y 0, (gradient_meridionalPotential hyρ hyg).1]
    rw [partialDeriv2_def, partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def,
      partialDeriv_eq_gradient _ x 0, (gradient_meridionalPotential hx hd_gx0).1]
  have hdmm : ∀ m : Fin 4, m ≠ 0 →
      partialDeriv2 h m m x =
        partialRho (partialRho g) (x 0, cylRho x) * (x m / cylRho x) ^ 2 +
          partialRho g (x 0, cylRho x) * ((cylRho x ^ 2 - x m ^ 2) / cylRho x ^ 3) := by
    intro m hm
    have hev : partialDeriv h m =ᶠ[𝓝 x]
        fun y ↦ partialRho g (y 0, cylRho y) * (y m / cylRho y) := by
      filter_upwards [hnhds] with y ⟨hyρ, hyg⟩
      rw [partialDeriv_eq_gradient h y m, (gradient_meridionalPotential hyρ hyg).2.1 m hm]
    have hcomp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
        partialRho g (y 0, cylRho y)) x := by
      change DifferentiableAt ℝ
        (partialRho g ∘ fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0, cylRho y)) x
      exact hd_grho.comp x (hasFDerivAt_meridionalMap hx).differentiableAt
    have hd_m : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y m) x :=
      (hasFDerivAt_coord m x).differentiableAt
    have hd_rho : DifferentiableAt ℝ cylRho x :=
      (contDiffAt_cylRho hx).differentiableAt (by simp)
    have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (cylRho y)⁻¹)
        (-(cylRho x ^ 2)⁻¹ • fderiv ℝ cylRho x) x :=
      (hasDerivAt_inv hx.ne').comp_hasFDerivAt x hd_rho.hasFDerivAt
    have hderiv_psi : partialDeriv (fun y ↦ y m / cylRho y) m x =
        (cylRho x ^ 2 - x m ^ 2) / cylRho x ^ 3 := by
      simp_rw [div_eq_mul_inv]
      rw [partialDeriv_mul hd_m hinv.differentiableAt m,
        partialDeriv_of_hasFDerivAt (hasFDerivAt_coord m x) m,
        partialDeriv_of_hasFDerivAt hinv m]
      simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, PiLp.single_eq_same]
      rw [← partialDeriv_def, partialDeriv_cylRho_pos hx hm]
      field_simp [hx.ne']
      ring
    have hdiv_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y m / cylRho y) x := by
      simp_rw [div_eq_mul_inv]
      exact hd_m.mul hinv.differentiableAt
    have hderiv_phi : partialDeriv (fun y ↦ partialRho g (y 0, cylRho y)) m x =
        partialRho (partialRho g) (x 0, cylRho x) * (x m / cylRho x) := by
      rw [partialDeriv_eq_gradient _ x m, (gradient_meridionalPotential hx hd_grho).2.1 m hm]
    rw [partialDeriv2_def, partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def,
      partialDeriv_mul hcomp hdiv_diff m, hderiv_phi, hderiv_psi]
    ring
  have hlap : Laplacian.laplacian h x =
      partialX0 (partialX0 g) (x 0, cylRho x) + partialRho (partialRho g) (x 0, cylRho x) +
        (2 / cylRho x) * partialRho g (x 0, cylRho x) := by
    rw [laplacian_eq_sum_partialDeriv2 hc2, Fin.sum_univ_four, hd00,
      hdmm 1 (by decide), hdmm 2 (by decide), hdmm 3 (by decide)]
    have hsq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = cylRho x ^ 2 := (cylRho_sq x).symm
    field_simp [hx.ne']
    linear_combination
      (partialRho (partialRho g) (x 0, cylRho x) * cylRho x -
        partialRho g (x 0, cylRho x)) * hsq
  have hax_iff : IsAxialWeinsteinHarmonicAt α h x ↔
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Laplacian.laplacian h x -
        α * (x 1 * partialDeriv h 1 x + x 2 * partialDeriv h 2 x +
          x 3 * partialDeriv h 3 x) = 0 :=
    Iff.rfl
  rw [hax_iff, isGASPEAt_def, hlap,
    hpm_eq 1 (by decide), hpm_eq 2 (by decide), hpm_eq 3 (by decide)]
  have hsq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = cylRho x ^ 2 := (cylRho_sq x).symm
  have hfact :
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) *
          (partialX0 (partialX0 g) (x 0, cylRho x) + partialRho (partialRho g) (x 0, cylRho x) +
            2 / cylRho x * partialRho g (x 0, cylRho x)) -
        α * (x 1 * (partialRho g (x 0, cylRho x) * (x 1 / cylRho x)) +
          x 2 * (partialRho g (x 0, cylRho x) * (x 2 / cylRho x)) +
          x 3 * (partialRho g (x 0, cylRho x) * (x 3 / cylRho x))) =
      cylRho x * (cylRho x *
          (partialX0 (partialX0 g) (x 0, cylRho x) + partialRho (partialRho g) (x 0, cylRho x)) -
        (α - 2) * partialRho g (x 0, cylRho x)) := by
    field_simp [hx.ne']
    linear_combination
      (partialX0 (partialX0 g) (x 0, cylRho x) * cylRho x +
        partialRho (partialRho g) (x 0, cylRho x) * cylRho x +
        2 * partialRho g (x 0, cylRho x) - α * partialRho g (x 0, cylRho x)) * hsq
  rw [hfact, mul_eq_zero, or_iff_right hx.ne']

/-- On `0 < x 3`, a meridional scalar potential $h(y) = g(y_0, \rho(y))$ with $g$ of class $C^2$
satisfies the $\alpha$-Weinstein equation at `x` if and only if $g$ satisfies GASPE at
$(x_0, \rho(x))$. -/
theorem isWeinstein_meridionalPotential_iff_isGASPEAt (α : ℝ)
    {g : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx3 : 0 < x 3) (hg : ContDiffAt ℝ 2 g (x 0, cylRho x)) :
    IsWeinsteinHarmonicAt α (fun y ↦ g (y 0, cylRho y)) x ↔
      IsGASPEAt α g (x 0, cylRho x) := by
  have hxρ : 0 < cylRho x := cylRho_pos_of_three_pos hx3
  rw [← isAxialWeinstein_meridionalPotential_iff_isGASPEAt α hxρ hg]
  let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ g (y 0, cylRho y)
  have hdg0 : DifferentiableAt ℝ g (x 0, cylRho x) := hg.differentiableAt two_ne_zero
  have hpm : ∀ m : Fin 4, m ≠ 0 →
      partialDeriv h m x = partialRho g (x 0, cylRho x) * (x m / cylRho x) := fun m hm ↦ by
    rw [partialDeriv_eq_gradient h x m, (gradient_meridionalPotential hxρ hdg0).2.1 m hm]
  have h13 : x 3 * partialDeriv h 1 x = x 1 * partialDeriv h 3 x := by
    rw [hpm 1 (by decide), hpm 3 (by decide)]; ring
  have h23 : x 3 * partialDeriv h 2 x = x 2 * partialDeriv h 3 x := by
    rw [hpm 2 (by decide), hpm 3 (by decide)]; ring
  have hid :
      x 3 * ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Laplacian.laplacian h x -
        α * (x 1 * partialDeriv h 1 x + x 2 * partialDeriv h 2 x +
          x 3 * partialDeriv h 3 x)) =
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (x 3 * Laplacian.laplacian h x - α * partialDeriv h 3 x) := by
    linear_combination -α * x 1 * h13 - α * x 2 * h23
  have hsq_pos : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by
    rw [← cylRho_sq]; positivity
  have hw_iff : IsWeinsteinHarmonicAt α h x ↔
      x 3 * Laplacian.laplacian h x - α * partialDeriv h 3 x = 0 := Iff.rfl
  have ha_iff : IsAxialWeinsteinHarmonicAt α h x ↔
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Laplacian.laplacian h x -
        α * (x 1 * partialDeriv h 1 x + x 2 * partialDeriv h 2 x +
          x 3 * partialDeriv h 3 x) = 0 := Iff.rfl
  rw [hw_iff, ha_iff]
  constructor
  · intro hw
    rw [hw, mul_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left hx3.ne'
  · intro ha
    rw [ha, mul_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left hsq_pos

private lemma hasDerivAt_const_mul_sliceX0 {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ ↦ c * f (t, p.2)) (c * partialX0 f p) p.1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hdc := (hf.hasFDerivAt.comp_hasDerivAt p.1 hd).const_mul c
  rwa [← partialX0_eq_fderiv hf] at hdc

private lemma hasDerivAt_rpow_mul_sliceRho {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (c : ℝ)
    (hp : 0 < p.2) (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun r : ℝ ↦ r ^ c * f (p.1, r))
      (c * p.2 ^ (c - 1) * f p + p.2 ^ c * partialRho f p) p.2 := by
  have hd : HasDerivAt (fun r : ℝ ↦ (p.1, r)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hdr := hf.hasFDerivAt.comp_hasDerivAt p.2 hd
  rw [← partialRho_eq_fderiv hf] at hdr
  have hpr : HasDerivAt (fun r : ℝ ↦ r ^ c) (c * p.2 ^ (c - 1)) p.2 := by
    simpa using Real.hasDerivAt_rpow_const (x := p.2) (p := c) (Or.inl hp.ne')
  exact hpr.mul hdr

/-- If $g$ and $\hat{g}$ are $C^2$ at $p = (x_0, \rho)$ with $0 < \rho$ and satisfy the
generalized Stokes–Beltrami system on a neighborhood of $p$, then $g$ satisfies GASPE at $p$ and
$\hat{g}$ satisfies the conjugate GASPE at $p$. -/
theorem isGASPEAt_of_isGenStokesBeltrami {α : ℝ} {g gHat : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : 0 < p.2) (hg : ContDiffAt ℝ 2 g p) (hgHat : ContDiffAt ℝ 2 gHat p)
    (hsb : ∀ᶠ q in 𝓝 p, IsGenStokesBeltramiAt α g gHat q) :
    IsGASPEAt α g p ∧ IsConjugateGASPEAt α gHat p := by
  have hev1 : partialRho gHat =ᶠ[𝓝 p] fun q ↦ q.2 ^ (2 - α) * partialX0 g q :=
    hsb.mono fun q hq ↦ ((isGenStokesBeltramiAt_def α g gHat q).mp hq).1.symm
  have hev2 : partialX0 gHat =ᶠ[𝓝 p] fun q ↦ -(q.2 ^ (2 - α) * partialRho g q) :=
    hsb.mono fun q hq ↦ by linarith [((isGenStokesBeltramiAt_def α g gHat q).mp hq).2]
  have hd_gx0 : DifferentiableAt ℝ (partialX0 g) p :=
    (contDiffAt_partialX0 hg).differentiableAt one_ne_zero
  have hd_grho : DifferentiableAt ℝ (partialRho g) p :=
    (contDiffAt_partialRho hg).differentiableAt one_ne_zero
  have h_x0_rho_hat : partialX0 (partialRho gHat) p =
      p.2 ^ (2 - α) * partialX0 (partialX0 g) p := by
    have hev_line : (fun t ↦ partialRho gHat (t, p.2)) =ᶠ[𝓝 p.1]
        fun t ↦ p.2 ^ (2 - α) * partialX0 g (t, p.2) :=
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (t, p.2)) p.1).eventually hev1
    rw [partialX0_def, hev_line.deriv_eq, (hasDerivAt_const_mul_sliceX0 _ hd_gx0).deriv]
  have h_rho_x0_hat : partialRho (partialX0 gHat) p =
      -((2 - α) * p.2 ^ (2 - α - 1) * partialRho g p +
        p.2 ^ (2 - α) * partialRho (partialRho g) p) := by
    have hev_line : (fun r ↦ partialX0 gHat (p.1, r)) =ᶠ[𝓝 p.2]
        fun r ↦ -(r ^ (2 - α) * partialRho g (p.1, r)) :=
      (by fun_prop : ContinuousAt (fun r : ℝ ↦ (p.1, r)) p.2).eventually hev2
    rw [partialRho_def, hev_line.deriv_eq]
    exact (hasDerivAt_rpow_mul_sliceRho (2 - α) hp hd_grho).neg.deriv
  have hcomm_hat := partialX0_partialRho_comm hgHat
  have hrel1 : p.2 ^ (2 - α - 1) *
      (p.2 * (partialX0 (partialX0 g) p + partialRho (partialRho g) p) -
        (α - 2) * partialRho g p) = 0 := by
    have hp_split : p.2 ^ (2 - α) = p.2 ^ (2 - α - 1) * p.2 := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    have hsum : partialX0 (partialRho gHat) p - partialRho (partialX0 gHat) p = 0 := by
      rw [hcomm_hat, sub_self]
    rw [h_x0_rho_hat, h_rho_x0_hat, hp_split] at hsum
    linarith
  have hgaspe : IsGASPEAt α g p := by
    rw [isGASPEAt_def]
    exact (mul_eq_zero.mp hrel1).resolve_left (Real.rpow_pos_of_pos hp _).ne'
  have hsb_inv : ∀ᶠ q in 𝓝 p,
      q.2 ^ (α - 2) * partialX0 gHat q = -partialRho g q ∧
        q.2 ^ (α - 2) * partialRho gHat q = partialX0 g q := by
    filter_upwards [hsb, (continuous_snd.tendsto p).eventually (eventually_gt_nhds hp)]
      with q hq hqpos
    obtain ⟨hq1, hq2⟩ := (isGenStokesBeltramiAt_def α g gHat q).mp hq
    have hmul : q.2 ^ (α - 2) * q.2 ^ (2 - α) = 1 := by
      rw [← Real.rpow_add hqpos]
      ring_nf
      exact Real.rpow_zero q.2
    refine ⟨?_, ?_⟩
    · calc q.2 ^ (α - 2) * partialX0 gHat q
          = q.2 ^ (α - 2) * -(q.2 ^ (2 - α) * partialRho g q) := by
              congr 1; linarith
        _ = -(q.2 ^ (α - 2) * q.2 ^ (2 - α)) * partialRho g q := by ring
        _ = -partialRho g q := by rw [hmul]; ring
    · calc q.2 ^ (α - 2) * partialRho gHat q
          = q.2 ^ (α - 2) * (q.2 ^ (2 - α) * partialX0 g q) := by rw [← hq1]
        _ = (q.2 ^ (α - 2) * q.2 ^ (2 - α)) * partialX0 g q := by ring
        _ = partialX0 g q := by rw [hmul, one_mul]
  have hd_hx0 : DifferentiableAt ℝ (partialX0 gHat) p :=
    (contDiffAt_partialX0 hgHat).differentiableAt one_ne_zero
  have hd_hrho : DifferentiableAt ℝ (partialRho gHat) p :=
    (contDiffAt_partialRho hgHat).differentiableAt one_ne_zero
  have h_g_xr : partialRho (partialX0 g) p =
      (α - 2) * p.2 ^ (α - 2 - 1) * partialRho gHat p +
        p.2 ^ (α - 2) * partialRho (partialRho gHat) p := by
    have hev_line : (fun r ↦ partialX0 g (p.1, r)) =ᶠ[𝓝 p.2]
        fun r ↦ r ^ (α - 2) * partialRho gHat (p.1, r) :=
      ((by fun_prop : ContinuousAt (fun r : ℝ ↦ (p.1, r)) p.2).eventually hsb_inv).mono
        fun r hr ↦ hr.2.symm
    rw [partialRho_def, hev_line.deriv_eq, (hasDerivAt_rpow_mul_sliceRho (α - 2) hp hd_hrho).deriv]
  have h_g_rx2 : partialX0 (partialRho g) p =
      -(p.2 ^ (α - 2) * partialX0 (partialX0 gHat) p) := by
    have hev_line : (fun t ↦ partialRho g (t, p.2)) =ᶠ[𝓝 p.1]
        fun t ↦ -(p.2 ^ (α - 2) * partialX0 gHat (t, p.2)) :=
      ((by fun_prop : ContinuousAt (fun t : ℝ ↦ (t, p.2)) p.1).eventually hsb_inv).mono
        fun t ht ↦ by linarith [ht.1]
    rw [partialX0_def, hev_line.deriv_eq]
    exact (hasDerivAt_const_mul_sliceX0 (p.2 ^ (α - 2)) hd_hx0).neg.deriv
  have hcomm_g := partialX0_partialRho_comm hg
  have hrel2 : p.2 ^ (α - 2 - 1) *
      (p.2 * (partialX0 (partialX0 gHat) p + partialRho (partialRho gHat) p) +
        (α - 2) * partialRho gHat p) = 0 := by
    have hp_split : p.2 ^ (α - 2) = p.2 ^ (α - 2 - 1) * p.2 := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    have hsum : partialRho (partialX0 g) p - partialX0 (partialRho g) p = 0 := by
      rw [hcomm_g, sub_self]
    rw [h_g_xr, h_g_rx2, hp_split] at hsum
    linarith
  have hconj : IsConjugateGASPEAt α gHat p := by
    rw [isConjugateGASPEAt_def]
    exact (mul_eq_zero.mp hrel2).resolve_left (Real.rpow_pos_of_pos hp _).ne'
  exact ⟨hgaspe, hconj⟩

/-! ### Separation of variables and exact hyperbolic / Bessel ODE solutions -/

private lemma product_partials_at {Ξ Υ : ℝ → ℝ} {p : ℝ × ℝ}
    (hΞ : ContDiffAt ℝ 2 Ξ p.1) (hΥ : ContDiffAt ℝ 2 Υ p.2) :
    let g : ℝ × ℝ → ℝ := fun q ↦ Ξ q.1 * Υ q.2
    partialRho g p = Ξ p.1 * deriv Υ p.2 ∧
      partialX0 (partialX0 g) p = deriv (deriv Ξ) p.1 * Υ p.2 ∧
      partialRho (partialRho g) p = Ξ p.1 * deriv (deriv Υ) p.2 := by
  let g : ℝ × ℝ → ℝ := fun q ↦ Ξ q.1 * Υ q.2
  obtain ⟨U1, hU1, hCU1⟩ := hΞ.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU1 with ⟨V1, hV1U, hV1o, hp1V⟩
  obtain ⟨U2, hU2, hCU2⟩ := hΥ.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU2 with ⟨V2, hV2U, hV2o, hp2V⟩
  have hpx0 : ∀ t ∈ V1, partialX0 g (t, p.2) = deriv Ξ t * Υ p.2 := fun t ht ↦ by
    have hd : DifferentiableAt ℝ Ξ t :=
      ((hCU1.mono hV1U).contDiffAt (hV1o.mem_nhds ht)).differentiableAt two_ne_zero
    exact partialX0_of_hasDerivAt (hd.hasDerivAt.mul_const (Υ p.2))
  have hprho : ∀ r ∈ V2, partialRho g (p.1, r) = Ξ p.1 * deriv Υ r := fun r hr ↦ by
    have hd : DifferentiableAt ℝ Υ r :=
      ((hCU2.mono hV2U).contDiffAt (hV2o.mem_nhds hr)).differentiableAt two_ne_zero
    exact partialRho_of_hasDerivAt (hd.hasDerivAt.const_mul (Ξ p.1))
  have hd2_Ξ : DifferentiableAt ℝ (deriv Ξ) p.1 :=
    (hΞ.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hd2_Υ : DifferentiableAt ℝ (deriv Υ) p.2 :=
    (hΥ.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hpx02 : partialX0 (partialX0 g) p = deriv (deriv Ξ) p.1 * Υ p.2 := by
    have hev : (fun t ↦ partialX0 g (t, p.2)) =ᶠ[𝓝 p.1] fun t ↦ deriv Ξ t * Υ p.2 := by
      filter_upwards [hV1o.mem_nhds hp1V] with t ht using hpx0 t ht
    rw [partialX0_def, hev.deriv_eq, (hd2_Ξ.hasDerivAt.mul_const (Υ p.2)).deriv]
  have hprho2 : partialRho (partialRho g) p = Ξ p.1 * deriv (deriv Υ) p.2 := by
    have hev : (fun r ↦ partialRho g (p.1, r)) =ᶠ[𝓝 p.2] fun r ↦ Ξ p.1 * deriv Υ r := by
      filter_upwards [hV2o.mem_nhds hp2V] with r hr using hprho r hr
    rw [partialRho_def, hev.deriv_eq, (hd2_Υ.hasDerivAt.const_mul (Ξ p.1)).deriv]
  exact ⟨hprho p.2 hp2V, hpx02, hprho2⟩

/-- Separated-variables GASPE quotient relation: where `Ξ x₀ ≠ 0`, `Υ ρ ≠ 0`, and `ρ ≠ 0`,
a $C^2$ product potential $g(x_0, \rho) = \Xi(x_0)\Upsilon(\rho)$ satisfies GASPE at `(x₀, ρ)`
if and only if $\Xi'' / \Xi + \Upsilon'' / \Upsilon - (\alpha - 2) / (\Upsilon \rho) \Upsilon' = 0$.
-/
theorem isGASPEAt_mul_iff_sep_ratio {α x₀ ρ : ℝ} {Ξ Υ : ℝ → ℝ}
    (hΞ0 : Ξ x₀ ≠ 0) (hΥ0 : Υ ρ ≠ 0) (hρ : ρ ≠ 0)
    (hΞ : ContDiffAt ℝ 2 Ξ x₀) (hΥ : ContDiffAt ℝ 2 Υ ρ) :
    IsGASPEAt α (fun q ↦ Ξ q.1 * Υ q.2) (x₀, ρ) ↔
      deriv (deriv Ξ) x₀ / Ξ x₀ + deriv (deriv Υ) ρ / Υ ρ -
        (α - 2) / (Υ ρ * ρ) * deriv Υ ρ = 0 := by
  obtain ⟨hprho, hpx02, hprho2⟩ := product_partials_at (p := (x₀, ρ)) hΞ hΥ
  rw [isGASPEAt_def, hprho, hpx02, hprho2]
  dsimp only
  have hdiv :
      ρ * (deriv (deriv Ξ) x₀ * Υ ρ + Ξ x₀ * deriv (deriv Υ) ρ) -
        (α - 2) * (Ξ x₀ * deriv Υ ρ) =
      (Ξ x₀ * Υ ρ * ρ) *
        (deriv (deriv Ξ) x₀ / Ξ x₀ + deriv (deriv Υ) ρ / Υ ρ -
          (α - 2) / (Υ ρ * ρ) * deriv Υ ρ) := by
    field_simp [hΞ0, hΥ0, hρ]
  have hnz : Ξ x₀ * Υ ρ * ρ ≠ 0 := mul_ne_zero (mul_ne_zero hΞ0 hΥ0) hρ
  rw [hdiv, mul_eq_zero, or_iff_right hnz]

/-- Equivalence between the separated ratio equations
$-\Xi'' / \Xi = \Upsilon'' / \Upsilon - (\alpha - 2) / (\Upsilon \rho) \Upsilon' = -\beta^2$
(for `Ξ x₀ ≠ 0`, `Υ ρ ≠ 0`, `ρ ≠ 0`) and the separated ODE system
$\Xi'' - \beta^2 \Xi = 0$ and $\rho^2 \Upsilon'' - (\alpha - 2) \rho \Upsilon' + \beta^2 \rho^2
\Upsilon = 0$. -/
theorem isGASPEAt_sep_iff_ode {α β x₀ ρ : ℝ} {Ξ Υ : ℝ → ℝ}
    (hΞ : Ξ x₀ ≠ 0) (hΥ : Υ ρ ≠ 0) (hρ : ρ ≠ 0) :
    (-deriv (deriv Ξ) x₀ / Ξ x₀ =
        deriv (deriv Υ) ρ / Υ ρ - (α - 2) / (Υ ρ * ρ) * deriv Υ ρ ∧
      deriv (deriv Υ) ρ / Υ ρ - (α - 2) / (Υ ρ * ρ) * deriv Υ ρ = -β ^ 2) ↔
      (deriv (deriv Ξ) x₀ - β ^ 2 * Ξ x₀ = 0 ∧
        ρ ^ 2 * deriv (deriv Υ) ρ - (α - 2) * ρ * deriv Υ ρ + β ^ 2 * ρ ^ 2 * Υ ρ = 0) := by
  have h1 : -deriv (deriv Ξ) x₀ / Ξ x₀ = -β ^ 2 ↔
      deriv (deriv Ξ) x₀ - β ^ 2 * Ξ x₀ = 0 := by
    constructor
    · intro h
      have hm := congrArg (· * Ξ x₀) h
      have hlhs : (-deriv (deriv Ξ) x₀ / Ξ x₀) * Ξ x₀ = -deriv (deriv Ξ) x₀ := by
        field_simp [hΞ]
      rw [hlhs] at hm
      linarith
    · intro h
      field_simp [hΞ]
      linarith
  have h2 : deriv (deriv Υ) ρ / Υ ρ - (α - 2) / (Υ ρ * ρ) * deriv Υ ρ = -β ^ 2 ↔
      ρ ^ 2 * deriv (deriv Υ) ρ - (α - 2) * ρ * deriv Υ ρ + β ^ 2 * ρ ^ 2 * Υ ρ = 0 := by
    have hnz : Υ ρ * ρ ^ 2 ≠ 0 := mul_ne_zero hΥ (pow_ne_zero 2 hρ)
    constructor
    · intro h
      have hm := congrArg (· * (Υ ρ * ρ ^ 2)) h
      have hlhs : (deriv (deriv Υ) ρ / Υ ρ - (α - 2) / (Υ ρ * ρ) * deriv Υ ρ) *
            (Υ ρ * ρ ^ 2) =
          ρ ^ 2 * deriv (deriv Υ) ρ - (α - 2) * ρ * deriv Υ ρ := by
        field_simp [hΥ, hρ]
      rw [hlhs] at hm
      linarith
    · intro h
      have hid : deriv (deriv Υ) ρ / Υ ρ - (α - 2) / (Υ ρ * ρ) * deriv Υ ρ + β ^ 2 =
          (ρ ^ 2 * deriv (deriv Υ) ρ - (α - 2) * ρ * deriv Υ ρ + β ^ 2 * ρ ^ 2 * Υ ρ) /
            (Υ ρ * ρ ^ 2) := by
        field_simp [hΥ, hρ]
      rw [h, zero_div] at hid
      linarith
  constructor
  · rintro ⟨hAB, hBC⟩
    exact ⟨h1.mp (hAB.trans hBC), h2.mp hBC⟩
  · rintro ⟨hode1, hode2⟩
    have ha := h1.mpr hode1
    have hb := h2.mpr hode2
    exact ⟨ha.trans hb.symm, hb⟩

/-- Product solution $g(x_0, \rho) = \Xi(x_0) \Upsilon(\rho)$ satisfies GASPE at $p = (x_0, \rho)$
(`p.2 ≠ 0`) whenever $\Xi''(x_0) - \beta^2 \Xi(x_0) = 0$ and
$\rho^2 \Upsilon''(\rho) - (\alpha - 2) \rho \Upsilon'(\rho) + \beta^2 \rho^2 \Upsilon(\rho) = 0$.
-/
theorem isGASPEAt_mul_of_sep_ode {α β : ℝ} {Ξ Υ : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p.2 ≠ 0) (hΞ : ContDiffAt ℝ 2 Ξ p.1) (hΥ : ContDiffAt ℝ 2 Υ p.2)
    (hode1 : deriv (deriv Ξ) p.1 - β ^ 2 * Ξ p.1 = 0)
    (hode2 : p.2 ^ 2 * deriv (deriv Υ) p.2 - (α - 2) * p.2 * deriv Υ p.2 +
      β ^ 2 * p.2 ^ 2 * Υ p.2 = 0) :
    IsGASPEAt α (fun q ↦ Ξ q.1 * Υ q.2) p := by
  obtain ⟨hprho, hpx02, hprho2⟩ := product_partials_at hΞ hΥ
  rw [isGASPEAt_def, hpx02, hprho2, hprho]
  have hmul : p.2 * (p.2 * (deriv (deriv Ξ) p.1 * Υ p.2 + Ξ p.1 * deriv (deriv Υ) p.2) -
      (α - 2) * (Ξ p.1 * deriv Υ p.2)) = 0 := by
    linear_combination p.2 ^ 2 * Υ p.2 * hode1 + Ξ p.1 * hode2
  exact (mul_eq_zero.mp hmul).resolve_left hp

/-- Hyperbolic function family $\Xi(t) = b_1 \cosh(\beta t) + b_2 \sinh(\beta t)$ is $C^\infty$
and solves the separated longitudinal ODE $\Xi''(t) - \beta^2 \Xi(t) = 0$, with $b_1 = b_2 = 1$
reducing to $e^{\beta t}$. -/
theorem sep_ode_cosh_sinh (β b₁ b₂ t : ℝ) :
    let Ξ : ℝ → ℝ := fun s ↦ b₁ * Real.cosh (β * s) + b₂ * Real.sinh (β * s)
    ContDiff ℝ ⊤ Ξ ∧
      deriv (deriv Ξ) t - β ^ 2 * Ξ t = 0 ∧
      (1 * Real.cosh (β * t) + 1 * Real.sinh (β * t) = Real.exp (β * t)) := by
  let Ξ : ℝ → ℝ := fun s ↦ b₁ * Real.cosh (β * s) + b₂ * Real.sinh (β * s)
  change ContDiff ℝ ⊤ Ξ ∧ deriv (deriv Ξ) t - β ^ 2 * Ξ t = 0 ∧
    (1 * Real.cosh (β * t) + 1 * Real.sinh (β * t) = Real.exp (β * t))
  have hsmooth : ContDiff ℝ ⊤ Ξ :=
    (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))
  have hd1 : ∀ s : ℝ, HasDerivAt Ξ
      (b₁ * β * Real.sinh (β * s) + b₂ * β * Real.cosh (β * s)) s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ β * u) β s := by
      simpa [one_mul] using (hasDerivAt_id s).const_mul β
    have hc : HasDerivAt (fun u ↦ b₁ * Real.cosh (β * u))
        (b₁ * (Real.sinh (β * s) * β)) s :=
      ((Real.hasDerivAt_cosh (β * s)).comp s hlin).const_mul b₁
    have hs : HasDerivAt (fun u ↦ b₂ * Real.sinh (β * u))
        (b₂ * (Real.cosh (β * s) * β)) s :=
      ((Real.hasDerivAt_sinh (β * s)).comp s hlin).const_mul b₂
    exact (hc.add hs).congr_deriv (by ring)
  have hd1_eq : deriv Ξ = fun s ↦ b₁ * β * Real.sinh (β * s) + b₂ * β * Real.cosh (β * s) :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (deriv Ξ)
      (b₁ * β ^ 2 * Real.cosh (β * t) + b₂ * β ^ 2 * Real.sinh (β * t)) t := by
    rw [hd1_eq]
    have hlin : HasDerivAt (fun u : ℝ ↦ β * u) β t := by
      simpa [one_mul] using (hasDerivAt_id t).const_mul β
    have hs : HasDerivAt (fun u ↦ b₁ * β * Real.sinh (β * u))
        (b₁ * β * (Real.cosh (β * t) * β)) t :=
      ((Real.hasDerivAt_sinh (β * t)).comp t hlin).const_mul (b₁ * β)
    have hc : HasDerivAt (fun u ↦ b₂ * β * Real.cosh (β * u))
        (b₂ * β * (Real.sinh (β * t) * β)) t :=
      ((Real.hasDerivAt_cosh (β * t)).comp t hlin).const_mul (b₂ * β)
    exact (hs.add hc).congr_deriv (by ring)
  refine ⟨hsmooth, ?_, ?_⟩
  · rw [hd2.deriv]
    dsimp only [Ξ]
    ring
  · rw [one_mul, one_mul, Real.cosh_add_sinh]

private lemma bessel_scaled_power_ode {α β ρ : ℝ} {B : ℝ → ℝ}
    (hρ : 0 < ρ)
    (hB_diff : ∀ᶠ r in 𝓝 ρ, DifferentiableAt ℝ B (β * r))
    (hB_d2 : DifferentiableAt ℝ (deriv B) (β * ρ))
    (hB_ode : (β * ρ) ^ 2 * deriv (deriv B) (β * ρ) +
      (β * ρ) * deriv B (β * ρ) +
      ((β * ρ) ^ 2 - ((α - 1) / 2) ^ 2) * B (β * ρ) = 0) :
    let Υ : ℝ → ℝ := fun r ↦ r ^ ((α - 1) / 2) * B (β * r)
    ρ ^ 2 * deriv (deriv Υ) ρ - (α - 2) * ρ * deriv Υ ρ + β ^ 2 * ρ ^ 2 * Υ ρ = 0 := by
  dsimp only
  set ν := (α - 1) / 2
  let Υ : ℝ → ℝ := fun r ↦ r ^ ν * B (β * r)
  have hev_pos : ∀ᶠ r in 𝓝 ρ, 0 < r ∧ DifferentiableAt ℝ B (β * r) :=
    (eventually_gt_nhds hρ).and hB_diff
  have hd1_at : ∀ r, 0 < r → DifferentiableAt ℝ B (β * r) →
      HasDerivAt Υ (ν * r ^ (ν - 1) * B (β * r) + r ^ ν * (deriv B (β * r) * β)) r := by
    intro r hr hBr
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ ν) (ν * r ^ (ν - 1)) r := by
      simpa using Real.hasDerivAt_rpow_const (x := r) (p := ν) (Or.inl hr.ne')
    have hlin : HasDerivAt (fun s : ℝ ↦ β * s) β r := by
      simpa [one_mul] using (hasDerivAt_id r).const_mul β
    exact hp.mul (hBr.hasDerivAt.comp r hlin)
  have hBr0 : DifferentiableAt ℝ B (β * ρ) := hB_diff.self_of_nhds
  have hd1_ρ : deriv Υ ρ = ν * ρ ^ (ν - 1) * B (β * ρ) + ρ ^ ν * (deriv B (β * ρ) * β) :=
    (hd1_at ρ hρ hBr0).deriv
  have hev1 : deriv Υ =ᶠ[𝓝 ρ]
      fun r ↦ ν * r ^ (ν - 1) * B (β * r) + r ^ ν * (deriv B (β * r) * β) :=
    hev_pos.mono fun r ⟨hr, hBr⟩ ↦ (hd1_at r hr hBr).deriv
  have hlin0 : HasDerivAt (fun s : ℝ ↦ β * s) β ρ := by
    simpa [one_mul] using (hasDerivAt_id ρ).const_mul β
  have hp1 : HasDerivAt (fun r : ℝ ↦ ν * r ^ (ν - 1)) (ν * ((ν - 1) * ρ ^ (ν - 1 - 1))) ρ := by
    have h := Real.hasDerivAt_rpow_const (x := ρ) (p := ν - 1) (Or.inl hρ.ne')
    simpa using h.const_mul ν
  have hp0 : HasDerivAt (fun r : ℝ ↦ r ^ ν) (ν * ρ ^ (ν - 1)) ρ := by
    simpa using Real.hasDerivAt_rpow_const (x := ρ) (p := ν) (Or.inl hρ.ne')
  have hdB0 : HasDerivAt (fun r ↦ B (β * r)) (deriv B (β * ρ) * β) ρ :=
    hBr0.hasDerivAt.comp ρ hlin0
  have hddB0 : HasDerivAt (fun r ↦ deriv B (β * r) * β) ((deriv (deriv B) (β * ρ) * β) * β) ρ :=
    (hB_d2.hasDerivAt.comp ρ hlin0).mul_const β
  have hd2_ρ : deriv (deriv Υ) ρ =
      ν * ((ν - 1) * ρ ^ (ν - 1 - 1)) * B (β * ρ) +
        ν * ρ ^ (ν - 1) * (deriv B (β * ρ) * β) +
        (ν * ρ ^ (ν - 1) * (deriv B (β * ρ) * β) +
          ρ ^ ν * ((deriv (deriv B) (β * ρ) * β) * β)) := by
    rw [hev1.deriv_eq]
    exact ((hp1.mul hdB0).add (hp0.mul hddB0)).deriv
  have hr1 : ρ ^ 2 * ρ ^ (ν - 1 - 1) = ρ ^ ν := by
    rw [← Real.rpow_two, ← Real.rpow_add hρ]; congr 1; ring
  have hr2 : ρ * ρ ^ (ν - 1) = ρ ^ ν := by
    nth_rw 1 [← Real.rpow_one ρ]
    rw [← Real.rpow_add hρ]
    congr 1; ring
  rw [hd2_ρ, hd1_ρ]
  have hcomb :
      ρ ^ 2 *
          (ν * ((ν - 1) * ρ ^ (ν - 1 - 1)) * B (β * ρ) +
            ν * ρ ^ (ν - 1) * (deriv B (β * ρ) * β) +
            (ν * ρ ^ (ν - 1) * (deriv B (β * ρ) * β) +
              ρ ^ ν * ((deriv (deriv B) (β * ρ) * β) * β))) -
        (α - 2) * ρ * (ν * ρ ^ (ν - 1) * B (β * ρ) + ρ ^ ν * (deriv B (β * ρ) * β)) +
        β ^ 2 * ρ ^ 2 * (ρ ^ ν * B (β * ρ)) =
      ρ ^ ν * ((β * ρ) ^ 2 * deriv (deriv B) (β * ρ) +
        (β * ρ) * deriv B (β * ρ) +
        ((β * ρ) ^ 2 - ν ^ 2) * B (β * ρ)) := by
    have hα : α - 2 = 2 * ν - 1 := by dsimp [ν]; ring
    rw [hα]
    linear_combination
      ν * (ν - 1) * B (β * ρ) * hr1 +
        (2 * ν * ρ * (deriv B (β * ρ) * β) - (2 * ν - 1) * ν * B (β * ρ)) * hr2
  rw [hcomb, hB_ode, mul_zero]

private lemma real_besselY_ode (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    let Y : ℝ → ℝ := fun t ↦ (Complex.besselY (ν : ℂ) (t : ℂ)).re
    (∀ᶠ t in 𝓝 x, DifferentiableAt ℝ Y t) ∧
      DifferentiableAt ℝ (deriv Y) x ∧
      x ^ 2 * deriv (deriv Y) x + x * deriv Y x + (x ^ 2 - ν ^ 2) * Y x = 0 := by
  dsimp only
  let Y : ℝ → ℝ := fun t ↦ (Complex.besselY (ν : ℂ) (t : ℂ)).re
  have hd_at : ∀ {t : ℝ}, 0 < t →
      HasDerivAt Y ((deriv (Complex.besselY (ν : ℂ)) (t : ℂ)).re) t := by
    intro t ht
    have hsp : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht
    have hc := (Complex.hasDerivAt_besselY_div (ν : ℂ) hsp).comp_ofReal
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
    refine hre.congr_deriv ?_
    rw [Complex.deriv_besselY_eq_sub_div (ν : ℂ) hsp]
    rfl
  have hev_d1 : deriv Y =ᶠ[𝓝 x] fun t ↦ (deriv (Complex.besselY (ν : ℂ)) (t : ℂ)).re := by
    filter_upwards [eventually_gt_nhds hx] with t ht using (hd_at ht).deriv
  have hsp_x : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have hd2_c : HasDerivAt (deriv (Complex.besselY (ν : ℂ)))
      (deriv (deriv (Complex.besselY (ν : ℂ))) (x : ℂ)) (x : ℂ) :=
    ((Complex.analyticOnNhd_besselY (ν : ℂ) (x : ℂ) hsp_x).deriv).differentiableAt.hasDerivAt
  have hd2_re : HasDerivAt (deriv Y)
      ((deriv (deriv (Complex.besselY (ν : ℂ))) (x : ℂ)).re) x := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd2_c.comp_ofReal
    exact hre.congr_of_eventuallyEq hev_d1
  have hode_c := congrArg Complex.re (Complex.sq_mul_deriv_deriv_besselY_add (ν : ℂ) hsp_x)
  have hcast_x2 : ((x : ℂ) ^ 2) = ((x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hcast_diff : ((x : ℂ) ^ 2 - (ν : ℂ) ^ 2) = ((x ^ 2 - ν ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [Complex.zero_re, hcast_diff, hcast_x2, Complex.add_re, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hode_c
  rw [← (hd_at hx).deriv, ← hd2_re.deriv] at hode_c
  exact ⟨(eventually_gt_nhds hx).mono fun t ht ↦ (hd_at ht).differentiableAt,
    hd2_re.differentiableAt, hode_c⟩

/-- Exact Bessel solution of the separated radial ODE: for `0 < ρ` and `0 < β`, the linear
combination
$\Upsilon(r) = r^{(\alpha - 1)/2} [a_1 J_{(\alpha - 1)/2}(\beta r) +
a_2 Y_{(\alpha - 1)/2}(\beta r)]$ is $C^2$ at $\rho$ and satisfies
$\rho^2 \Upsilon''(\rho) - (\alpha - 2) \rho \Upsilon'(\rho) + \beta^2 \rho^2 \Upsilon(\rho) = 0$.
-/
theorem sep_ode_besselJ_besselY {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (α a₁ a₂ : ℝ) :
    let ν := (α - 1) / 2
    let Υ : ℝ → ℝ := fun r ↦
      r ^ ν * (a₁ * Real.besselJ ν (β * r) +
        a₂ * (Complex.besselY (ν : ℂ) ((β * r : ℝ) : ℂ)).re)
    ContDiffAt ℝ 2 Υ ρ ∧
      ρ ^ 2 * deriv (deriv Υ) ρ - (α - 2) * ρ * deriv Υ ρ + β ^ 2 * ρ ^ 2 * Υ ρ = 0 := by
  dsimp only
  set ν := (α - 1) / 2
  have hx : 0 < β * ρ := mul_pos hβ hρ
  have hsp : ((β * ρ : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have hlin_c : ContDiffAt ℝ 2 (fun r : ℝ ↦ ((β * r : ℝ) : ℂ)) ρ :=
    Complex.ofRealCLM.contDiff.contDiffAt.fun_comp ρ (contDiffAt_const.mul contDiffAt_id)
  have hJ_c : ContDiffAt ℝ 2 (fun r ↦ Real.besselJ ν (β * r)) ρ := by
    have heq : (fun r ↦ Real.besselJ ν (β * r)) =
        fun r ↦ Complex.reCLM (Complex.besselJ (ν : ℂ) ((β * r : ℝ) : ℂ)) :=
      funext fun r ↦ Real.besselJ_eq_re ν (β * r)
    rw [heq]
    have hJc : ContDiffAt ℝ 2 (Complex.besselJ (ν : ℂ)) ((β * ρ : ℝ) : ℂ) :=
      ((Complex.analyticOnNhd_besselJ (ν : ℂ) _ hsp).contDiffAt).restrict_scalars ℝ
    exact Complex.reCLM.contDiff.contDiffAt.fun_comp ρ (hJc.fun_comp ρ hlin_c)
  have hY_c : ContDiffAt ℝ 2 (fun r ↦ (Complex.besselY (ν : ℂ) ((β * r : ℝ) : ℂ)).re) ρ := by
    have hYc : ContDiffAt ℝ 2 (Complex.besselY (ν : ℂ)) ((β * ρ : ℝ) : ℂ) :=
      ((Complex.analyticOnNhd_besselY (ν : ℂ) _ hsp).contDiffAt).restrict_scalars ℝ
    exact Complex.reCLM.contDiff.contDiffAt.fun_comp ρ (hYc.fun_comp ρ hlin_c)
  have hΥ_c : ContDiffAt ℝ 2 (fun r ↦
      r ^ ν * (a₁ * Real.besselJ ν (β * r) +
        a₂ * (Complex.besselY (ν : ℂ) ((β * r : ℝ) : ℂ)).re)) ρ :=
    (Real.contDiffAt_rpow_const_of_ne hρ.ne').mul
      ((contDiffAt_const.mul hJ_c).add (contDiffAt_const.mul hY_c))
  let J : ℝ → ℝ := Real.besselJ ν
  let Y : ℝ → ℝ := fun t ↦ (Complex.besselY (ν : ℂ) (t : ℂ)).re
  let B : ℝ → ℝ := fun t ↦ a₁ * J t + a₂ * Y t
  have hJ_diff : ∀ {t : ℝ}, 0 < t → DifferentiableAt ℝ J t :=
    fun ht ↦ (Real.hasDerivAt_besselJ_div ν ht).differentiableAt
  have hJ_d2 : DifferentiableAt ℝ (deriv J) (β * ρ) := by
    have hev : deriv J =ᶠ[𝓝 (β * ρ)]
        fun t ↦ (Real.besselJ (ν - 1) t - Real.besselJ (ν + 1) t) / 2 := by
      filter_upwards [eventually_gt_nhds hx] with t ht using Real.deriv_besselJ_eq_sub_div ν ht
    exact ((((Real.hasDerivAt_besselJ_div (ν - 1) hx).sub
      (Real.hasDerivAt_besselJ_div (ν + 1) hx)).div_const 2).congr_of_eventuallyEq
      hev).differentiableAt
  have hJ_ode := Real.sq_mul_deriv_deriv_besselJ_add ν hx
  obtain ⟨hY_ev, hY_d2, hY_ode⟩ := real_besselY_ode ν hx
  have hlin_cont : ContinuousAt (fun r : ℝ ↦ β * r) ρ := by fun_prop
  have hB_diff : ∀ᶠ r in 𝓝 ρ, DifferentiableAt ℝ B (β * r) := by
    filter_upwards [eventually_gt_nhds hρ, hlin_cont.eventually hY_ev] with r hr hYr
    exact ((hJ_diff (mul_pos hβ hr)).const_mul a₁).add (hYr.const_mul a₂)
  have hev_dB : deriv B =ᶠ[𝓝 (β * ρ)] fun t ↦ a₁ * deriv J t + a₂ * deriv Y t := by
    filter_upwards [eventually_gt_nhds hx, hY_ev] with t ht hYt
    exact (((hJ_diff ht).hasDerivAt.const_mul a₁).add (hYt.hasDerivAt.const_mul a₂)).deriv
  have hdB_x : deriv B (β * ρ) = a₁ * deriv J (β * ρ) + a₂ * deriv Y (β * ρ) :=
    hev_dB.self_of_nhds
  have hd2B_has : HasDerivAt (deriv B)
      (a₁ * deriv (deriv J) (β * ρ) + a₂ * deriv (deriv Y) (β * ρ)) (β * ρ) :=
    ((hJ_d2.hasDerivAt.const_mul a₁).add (hY_d2.hasDerivAt.const_mul a₂)).congr_of_eventuallyEq
      hev_dB
  have hB_ode : (β * ρ) ^ 2 * deriv (deriv B) (β * ρ) + (β * ρ) * deriv B (β * ρ) +
      ((β * ρ) ^ 2 - ν ^ 2) * B (β * ρ) = 0 := by
    rw [hd2B_has.deriv, hdB_x]
    dsimp only [B, J, Y]
    linear_combination a₁ * hJ_ode + a₂ * hY_ode
  exact ⟨hΥ_c, bessel_scaled_power_ode hρ hB_diff hd2B_has.differentiableAt hB_ode⟩

/-- The separated hyperbolic-Bessel product potential is $C^2$ at `(x₀, ρ)` for `0 < ρ` and
`0 < β`. -/
theorem contDiffAt_separated_bessel {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (α a₁ a₂ b₁ b₂ x₀ : ℝ) :
    let ν := (α - 1) / 2
    let Ξ : ℝ → ℝ := fun s ↦ b₁ * Real.cosh (β * s) + b₂ * Real.sinh (β * s)
    let Υ : ℝ → ℝ := fun r ↦
      r ^ ν * (a₁ * Real.besselJ ν (β * r) +
        a₂ * (Complex.besselY (ν : ℂ) ((β * r : ℝ) : ℂ)).re)
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Ξ q.1 * Υ q.2) (x₀, ρ) := by
  dsimp only
  have hΞ : ContDiffAt ℝ 2 (fun s ↦ b₁ * Real.cosh (β * s) + b₂ * Real.sinh (β * s)) x₀ :=
    ((sep_ode_cosh_sinh β b₁ b₂ x₀).1.of_le le_top).contDiffAt
  have hΥ := (sep_ode_besselJ_besselY hρ hβ α a₁ a₂).1
  exact (hΞ.comp (x₀, ρ) contDiffAt_fst).mul (hΥ.comp (x₀, ρ) contDiffAt_snd)

/-- Separated hyperbolic-Bessel product solution
$g(x_0, \rho) = (b_1 \cosh(\beta x_0) + b_2 \sinh(\beta x_0)) \, \rho^{(\alpha - 1)/2}
[a_1 J_{(\alpha - 1)/2}(\beta \rho) + a_2 Y_{(\alpha - 1)/2}(\beta \rho)]$ satisfies GASPE
at every `(x₀, ρ)` with `0 < ρ` and `0 < β`. -/
theorem isGASPEAt_separated_bessel {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (α a₁ a₂ b₁ b₂ x₀ : ℝ) :
    let ν := (α - 1) / 2
    let Ξ : ℝ → ℝ := fun s ↦ b₁ * Real.cosh (β * s) + b₂ * Real.sinh (β * s)
    let Υ : ℝ → ℝ := fun r ↦
      r ^ ν * (a₁ * Real.besselJ ν (β * r) +
        a₂ * (Complex.besselY (ν : ℂ) ((β * r : ℝ) : ℂ)).re)
    IsGASPEAt α (fun q ↦ Ξ q.1 * Υ q.2) (x₀, ρ) := by
  dsimp only
  obtain ⟨hΞs, hode1, -⟩ := sep_ode_cosh_sinh β b₁ b₂ x₀
  obtain ⟨hΥs, hode2⟩ := sep_ode_besselJ_besselY hρ hβ α a₁ a₂
  have hΞ : ContDiffAt ℝ 2 (fun s ↦ b₁ * Real.cosh (β * s) + b₂ * Real.sinh (β * s)) x₀ :=
    (hΞs.of_le le_top).contDiffAt
  exact isGASPEAt_mul_of_sep_ode (p := (x₀, ρ)) hρ.ne' hΞ hΥs hode1 hode2

end Papers.arxiv_2111_01580
