module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric W. Hester, Geoffrey M. Vasil, Martin
   Wechselberger, "On the stability of isothermal shocks in black hole accretion disks",
   arXiv:2112.01665 (v1), https://arxiv.org/abs/2112.01665, DOI:
   https://doi.org/10.1093/mnras/stac731. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Governing Equations, Asymptotic Matching, and Steady Conservation Laws (`arXiv:2112.01665v1`)

This module formalizes Sections 2 and 3.1.1 of Hester, Vasil, and Wechselberger
(`arXiv:2112.01665v1`):

1. **Nondimensionalization and viscous thin-disk PDEs** (`black-hole-paper.tex` Section 2.1,
   Eqs. (197)–(225)): axisymmetric isothermal viscous accretion equations in logarithmic density
   $\delta(t, r) = \log \rho(t, r)$, radial velocity $u(t, r)$, and specific angular momentum
   $\ell(t, r) = r u_\theta(t, r)$, together with the dimensional-to-nondimensional scaling rules.
2. **Steady/unsteady perturbation decomposition** (Section 3.2.1, Eqs. (489)–(520)): exact
   decomposition into steady background, linear perturbation operator, and nonlinear quadratic
   residual (preserving the corrected $2\varepsilon\,\partial_r\tilde u\,\partial_r\tilde\delta$
   viscous term in the radial momentum equation).
3. **Multiple-scales inner rescaling and order-0/order-1 matching** (Section 2.2,
   Eqs. (240)–(269)).
4. **Steady mass conservation, specific energy, and critical point conditions** (Section 3.1.1,
   Eqs. (287)–(326)): $\delta(r) = -\log(-r u)$, $e = \frac{1}{2}(u^2 + \ell^2/r^2) -
   \frac{2}{r - r_h} - \log(r|u|)$, and derivation of the critical-point quartic equation.

## Main declarations

* `Papers.arxiv_2112_01665.DiskParams`, `Papers.arxiv_2112_01665.DimDiskParams`: dimensionless
  and dimensional parameter configurations with `DimDiskParams.toDiskParams`.
* `Papers.arxiv_2112_01665.IsThinDiskSolution`: predicate expressing the nondimensionalized
  continuity, radial momentum, and angular momentum PDEs (Eqs. (205)–(213)).
* `Papers.arxiv_2112_01665.perturbation_decomposition_equiv`: exact equivalence between the
  full PDEs at $(f + \tilde f)$ and the steady+linear+nonlinear perturbation system
  (Eqs. (493)–(520)).
* `Papers.arxiv_2112_01665.logDensitySteady`, `Papers.arxiv_2112_01665.specificEnergy`,
  `Papers.arxiv_2112_01665.inviscid_conservation_of_steady`: steady conservation laws
  $\partial_r e = 0$ and $\partial_r \ell_0 = 0$.
* `Papers.arxiv_2112_01665.criticalPoint_iff`: characterization of critical points of
  `specificEnergy` by $u = -1$ (for $u < 0$) and the degree-4 polynomial equation (325).

## Source correspondence

- Compiled source: `black-hole-paper.tex` (v1),
  `\label{sec:equations}` (L175–L225), `\label{sec:asymptotics}` (L227–L270),
  `\label{sec:steady-shocks}` (L282–L326), `\label{sec:stability}` (L484–L523).

## Formalization Notes

- In L190, the gravitational potential is written $\phi = GM/(r - r_{\mathrm{Sc}})$, omitting the
  minus sign of the Paczyński–Wiita potential $\phi = -GM/(r - r_{\mathrm{Sc}})$ needed for the
  attractive $+2/(r - r_h)^2$ term in L208 and $-2/(r - r_h)$ term in L299.
- In L509, the viscous nonlinear term on the right-hand side of the perturbation momentum equation
  is written $+\varepsilon\,\partial_r\tilde u\,\partial_r\tilde\delta$ instead of
  $+2\varepsilon\,\partial_r\tilde u\,\partial_r\tilde\delta$ (as required by the $2\varepsilon$
  prefactor in L209). Counterexamples for both are formalized in `ShockStability.lean`.
-/

public section

namespace Papers.arxiv_2112_01665

open Real

/-! ### Dimensionless and Dimensional Parameters -/

/-- Nondimensional parameters of the viscous isothermal thin-disk accretion flow:
specific angular momentum parameter `ell` (for steady leading flow), dimensionless Schwarzschild
horizon radius `rH > 0`, and inverse viscous Reynolds number `eps ≥ 0`. -/
@[ext]
structure DiskParams where
  /-- Dimensionless horizon radius `r_h = 4 K / c^2`. -/
  rH : ℝ
  /-- Inverse Reynolds number `ε = 2 ν₂ √K / (G M)`. -/
  eps : ℝ
  /-- Strict positivity of `r_h`. -/
  rH_pos : 0 < rH
  /-- Nonnegativity of viscosity `ε`. -/
  eps_nonneg : 0 ≤ eps

/-- Dimensional physical parameters of the axisymmetric thin black hole accretion disk:
gravitational parameter `GM`, speed of light `c`, isothermal constant `K` ($p = K \rho$),
and kinematic shear viscosity `nu2`. -/
@[ext]
structure DimDiskParams where
  /-- Gravitational mass product `G M > 0`. -/
  GM : ℝ
  /-- Speed of light `c > 0`. -/
  c : ℝ
  /-- Isothermal sound-speed squared `K = c_s^2 > 0`. -/
  K : ℝ
  /-- Kinematic shear diffusivity `ν₂ ≥ 0`. -/
  nu2 : ℝ
  GM_pos : 0 < GM
  c_pos : 0 < c
  K_pos : 0 < K
  nu2_nonneg : 0 ≤ nu2

/-- Velocity scale `U_r = √K` in Section 2.1.1 (Eq. (199)). -/
noncomputable def DimDiskParams.velScale (p : DimDiskParams) : ℝ :=
  Real.sqrt p.K

/-- Length scale `R = G M / (2 K)` in Section 2.1.1 (Eq. (200)). -/
noncomputable def DimDiskParams.lengthScale (p : DimDiskParams) : ℝ :=
  p.GM / (2 * p.K)

/-- Time scale `T = R / U_r` in Section 2.1.1 (Eq. (201)). -/
noncomputable def DimDiskParams.timeScale (p : DimDiskParams) : ℝ :=
  p.lengthScale / p.velScale

/-- Dimensionless horizon radius `r_h = 4 K / c^2` (Eq. (217)). -/
noncomputable def DimDiskParams.rH (p : DimDiskParams) : ℝ :=
  4 * p.K / p.c ^ 2

/-- Dimensionless inverse Reynolds number `ε = 2 ν₂ √K / (G M)` (Eq. (219)). -/
noncomputable def DimDiskParams.eps (p : DimDiskParams) : ℝ :=
  2 * p.nu2 * Real.sqrt p.K / p.GM

/-- Schwarzschild radius `r_Sc = 2 G M / c^2` (Section 2.1). -/
noncomputable def DimDiskParams.rSc (p : DimDiskParams) : ℝ :=
  2 * p.GM / p.c ^ 2

theorem DimDiskParams.velScale_def (p : DimDiskParams) :
    p.velScale = Real.sqrt p.K := by rfl

theorem DimDiskParams.lengthScale_def (p : DimDiskParams) :
    p.lengthScale = p.GM / (2 * p.K) := by rfl

theorem DimDiskParams.timeScale_def (p : DimDiskParams) :
    p.timeScale = p.lengthScale / p.velScale := by rfl

theorem DimDiskParams.rH_def (p : DimDiskParams) :
    p.rH = 4 * p.K / p.c ^ 2 := by rfl

theorem DimDiskParams.eps_def (p : DimDiskParams) :
    p.eps = 2 * p.nu2 * Real.sqrt p.K / p.GM := by rfl

theorem DimDiskParams.rSc_def (p : DimDiskParams) :
    p.rSc = 2 * p.GM / p.c ^ 2 := by rfl

theorem DimDiskParams.rH_pos (p : DimDiskParams) : 0 < p.rH := by
  rw [DimDiskParams.rH_def]
  exact div_pos (mul_pos (by norm_num) p.K_pos) (sq_pos_of_pos p.c_pos)

theorem DimDiskParams.eps_nonneg (p : DimDiskParams) : 0 ≤ p.eps := by
  rw [DimDiskParams.eps_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.nu2_nonneg) (Real.sqrt_nonneg _))
    p.GM_pos.le

/-- Dimensionless `r_h` equals the ratio `r_Sc / R` of the Schwarzschild radius to the
characteristic length scale `R = G M / (2 K)`. -/
theorem DimDiskParams.rSc_div_lengthScale (p : DimDiskParams) :
    p.rSc / p.lengthScale = p.rH := by
  rw [DimDiskParams.rSc_def, DimDiskParams.lengthScale_def, DimDiskParams.rH_def]
  have hK : p.K ≠ 0 := p.K_pos.ne'
  have hGM : p.GM ≠ 0 := p.GM_pos.ne'
  have hc : p.c ≠ 0 := p.c_pos.ne'
  field_simp
  ring

/-- Dimensionless inverse Reynolds number `ε` equals `ν₂ / (U_r R)`. -/
theorem DimDiskParams.nu2_div_velScale_mul_lengthScale (p : DimDiskParams) :
    p.nu2 / (p.velScale * p.lengthScale) = p.eps := by
  rw [DimDiskParams.velScale_def, DimDiskParams.lengthScale_def, DimDiskParams.eps_def]
  have hK : p.K ≠ 0 := p.K_pos.ne'
  have hGM : p.GM ≠ 0 := p.GM_pos.ne'
  have hsq : Real.sqrt p.K ≠ 0 := (Real.sqrt_pos.mpr p.K_pos).ne'
  field_simp
  rw [Real.sq_sqrt p.K_pos.le]

/-- Conversion of dimensional thin-disk parameters to dimensionless `DiskParams`. -/
noncomputable def DimDiskParams.toDiskParams (p : DimDiskParams) : DiskParams :=
  ⟨p.rH, p.eps, p.rH_pos, p.eps_nonneg⟩

/-! ### Nondimensionalized Governing Equations (Eqs. (205)–(213)) -/

/-- Exact pointwise mass conservation residual (Eq. (205)):
`∂_t δ + u ∂_r δ + ∂_r u + u / r`. -/
noncomputable def massResidual (_δ u δ_t δ_r u_r r : ℝ) : ℝ :=
  δ_t + u * δ_r + u_r + u / r

theorem massResidual_def (δ u δ_t δ_r u_r r : ℝ) :
    massResidual δ u δ_t δ_r u_r r = δ_t + u * δ_r + u_r + u / r := by rfl

/-- Exact pointwise radial momentum residual (Eqs. (208)–(209)):
`∂_t u + u ∂_r u + ∂_r δ + (2 / (r - r_h)^2 - ℓ^2 / r^3) -
 2 ε (∂_r^2 u + ∂_r u / r - u / r^2 + ∂_r δ ∂_r u)`. -/
noncomputable def radialMomResidual (rH eps u ℓ u_t u_r u_rr δ_r r : ℝ) : ℝ :=
  u_t + u * u_r + δ_r + (2 / (r - rH) ^ 2 - ℓ ^ 2 / r ^ 3) -
    2 * eps * (u_rr + u_r / r - u / r ^ 2 + δ_r * u_r)

theorem radialMomResidual_def (rH eps u ℓ u_t u_r u_rr δ_r r : ℝ) :
    radialMomResidual rH eps u ℓ u_t u_r u_rr δ_r r =
      u_t + u * u_r + δ_r + (2 / (r - rH) ^ 2 - ℓ ^ 2 / r ^ 3) -
        2 * eps * (u_rr + u_r / r - u / r ^ 2 + δ_r * u_r) := by rfl

/-- Exact pointwise angular momentum residual (Eqs. (212)–(213)):
`∂_t ℓ + u ∂_r ℓ - ε (∂_r^2 ℓ - ∂_r ℓ / r + (∂_r ℓ - 2 ℓ / r) ∂_r δ)`. -/
noncomputable def angMomResidual (eps ℓ ℓ_t ℓ_r ℓ_rr δ_r r : ℝ) (u : ℝ) : ℝ :=
  ℓ_t + u * ℓ_r - eps * (ℓ_rr - ℓ_r / r + (ℓ_r - 2 * ℓ / r) * δ_r)

theorem angMomResidual_def (eps ℓ ℓ_t ℓ_r ℓ_rr δ_r r u : ℝ) :
    angMomResidual eps ℓ ℓ_t ℓ_r ℓ_rr δ_r r u =
      ℓ_t + u * ℓ_r - eps * (ℓ_rr - ℓ_r / r + (ℓ_r - 2 * ℓ / r) * δ_r) := by rfl

/-- A triple of fields `(δ, u, ℓ)` depending on `(t, r)` is a classical solution to the
nondimensionalized viscous isothermal thin-disk equations (Eqs. (205)–(213)) on `I × Ω`
(with `r > r_h > 0` on `Ω`) if all partial derivatives exist and all three residuals vanish. -/
def IsThinDiskSolution (p : DiskParams) (I Ω : Set ℝ)
    (δ u ℓ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ r ∈ Ω,
    p.rH < r ∧
    HasDerivAt (fun τ ↦ δ τ r) (deriv (fun τ ↦ δ τ r) t) t ∧
    HasDerivAt (fun s ↦ δ t s) (deriv (fun s ↦ δ t s) r) r ∧
    HasDerivAt (fun τ ↦ u τ r) (deriv (fun τ ↦ u τ r) t) t ∧
    HasDerivAt (fun s ↦ u t s) (deriv (fun s ↦ u t s) r) r ∧
    HasDerivAt (fun s ↦ deriv (fun y ↦ u t y) s)
      (deriv (fun s ↦ deriv (fun y ↦ u t y) s) r) r ∧
    HasDerivAt (fun τ ↦ ℓ τ r) (deriv (fun τ ↦ ℓ τ r) t) t ∧
    HasDerivAt (fun s ↦ ℓ t s) (deriv (fun s ↦ ℓ t s) r) r ∧
    HasDerivAt (fun s ↦ deriv (fun y ↦ ℓ t y) s)
      (deriv (fun s ↦ deriv (fun y ↦ ℓ t y) s) r) r ∧
    massResidual (δ t r) (u t r) (deriv (fun τ ↦ δ τ r) t)
      (deriv (fun s ↦ δ t s) r) (deriv (fun s ↦ u t s) r) r = 0 ∧
    radialMomResidual p.rH p.eps (u t r) (ℓ t r) (deriv (fun τ ↦ u τ r) t)
      (deriv (fun s ↦ u t s) r) (deriv (fun s ↦ deriv (fun y ↦ u t y) s) r)
      (deriv (fun s ↦ δ t s) r) r = 0 ∧
    angMomResidual p.eps (ℓ t r) (deriv (fun τ ↦ ℓ τ r) t)
      (deriv (fun s ↦ ℓ t s) r) (deriv (fun s ↦ deriv (fun y ↦ ℓ t y) s) r)
      (deriv (fun s ↦ δ t s) r) r (u t r) = 0

theorem isThinDiskSolution_def (p : DiskParams) (I Ω : Set ℝ) (δ u ℓ : ℝ → ℝ → ℝ) :
    IsThinDiskSolution p I Ω δ u ℓ =
      (∀ t ∈ I, ∀ r ∈ Ω,
        p.rH < r ∧
        HasDerivAt (fun τ ↦ δ τ r) (deriv (fun τ ↦ δ τ r) t) t ∧
        HasDerivAt (fun s ↦ δ t s) (deriv (fun s ↦ δ t s) r) r ∧
        HasDerivAt (fun τ ↦ u τ r) (deriv (fun τ ↦ u τ r) t) t ∧
        HasDerivAt (fun s ↦ u t s) (deriv (fun s ↦ u t s) r) r ∧
        HasDerivAt (fun s ↦ deriv (fun y ↦ u t y) s)
          (deriv (fun s ↦ deriv (fun y ↦ u t y) s) r) r ∧
        HasDerivAt (fun τ ↦ ℓ τ r) (deriv (fun τ ↦ ℓ τ r) t) t ∧
        HasDerivAt (fun s ↦ ℓ t s) (deriv (fun s ↦ ℓ t s) r) r ∧
        HasDerivAt (fun s ↦ deriv (fun y ↦ ℓ t y) s)
          (deriv (fun s ↦ deriv (fun y ↦ ℓ t y) s) r) r ∧
        massResidual (δ t r) (u t r) (deriv (fun τ ↦ δ τ r) t)
          (deriv (fun s ↦ δ t s) r) (deriv (fun s ↦ u t s) r) r = 0 ∧
        radialMomResidual p.rH p.eps (u t r) (ℓ t r) (deriv (fun τ ↦ u τ r) t)
          (deriv (fun s ↦ u t s) r) (deriv (fun s ↦ deriv (fun y ↦ u t y) s) r)
          (deriv (fun s ↦ δ t s) r) r = 0 ∧
        angMomResidual p.eps (ℓ t r) (deriv (fun τ ↦ ℓ τ r) t)
          (deriv (fun s ↦ ℓ t s) r) (deriv (fun s ↦ deriv (fun y ↦ ℓ t y) s) r)
          (deriv (fun s ↦ δ t s) r) r (u t r) = 0) := by rfl

/-! ### Dimensional Derivation of the Governing Equations (Eqs. (197)–(225)) -/

/-- Exact dimensional-to-nondimensional equivalence for the radial continuity equation
$\partial_t \rho + r^{-1} \partial_r (r u_r \rho) = 0$ with $\rho = \exp \delta$:
assuming $\rho(t, r) > 0$, substituting $\delta = \log \rho$ yields Eq. (205) multiplied by
$T^{-1} \rho$. -/
theorem continuity_log_density_identity {ρ ρ_t ρ_r u_r u_rr r : ℝ} (hρ : 0 < ρ) :
    let δ_t := ρ_t / ρ
    let δ_r := ρ_r / ρ
    ρ_t + u_r * ρ_r + ρ * u_rr + ρ * u_r / r =
      ρ * massResidual (Real.log ρ) u_r δ_t δ_r u_rr r := by
  intro δ_t δ_r
  rw [massResidual_def]
  have hne : ρ ≠ 0 := hρ.ne'
  dsimp only [δ_t, δ_r]
  field_simp

/-- Exact dimensional-to-nondimensional scaling of the radial momentum equation (Eqs. (197)–(209))
under `t = T t̂`, `r = R r̂`, `u_r = U_r û`, `ℓ_dim = U_r R ℓ̂`, `p = K ρ`, and the Paczyński–Wiita
potential `φ(r) = -G M / (r - r_Sc)` (so `dφ/dr = G M / (r - r_Sc)^2`). -/
theorem dimensional_radial_momentum_scaling (p : DimDiskParams)
    {u u_t u_r u_rr δ_r ℓ r : ℝ} (hr : p.rH < r) :
    let R := p.lengthScale
    let U := p.velScale
    let T := p.timeScale
    let rDim := R * r
    let rSc := p.rSc
    (U / T) * u_t + (U * U / R) * (u * u_r) + (p.K / R) * δ_r +
        (p.GM / (rDim - rSc) ^ 2 - (U * ℓ / r) ^ 2 / rDim) -
        2 * p.nu2 * (U / R ^ 2) * (u_rr + u_r / r - u / r ^ 2 + δ_r * u_r) =
      (U ^ 2 / R) * radialMomResidual p.rH p.eps u ℓ u_t u_r u_rr δ_r r := by
  intro R U T rDim rSc
  have hK : p.K ≠ 0 := p.K_pos.ne'
  have hGM : p.GM ≠ 0 := p.GM_pos.ne'
  have hc : p.c ≠ 0 := p.c_pos.ne'
  have hR_pos : 0 < R := by
    change 0 < p.lengthScale
    rw [DimDiskParams.lengthScale_def]
    exact div_pos p.GM_pos (mul_pos (by norm_num) p.K_pos)
  have hR : R ≠ 0 := hR_pos.ne'
  have hU_sq : U ^ 2 = p.K := by
    change p.velScale ^ 2 = p.K
    rw [DimDiskParams.velScale_def]
    exact Real.sq_sqrt p.K_pos.le
  have hU : U ≠ 0 := by
    change p.velScale ≠ 0
    rw [DimDiskParams.velScale_def]
    exact (Real.sqrt_pos.mpr p.K_pos).ne'
  have hr_pos : 0 < r := lt_trans p.rH_pos hr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hsub : r - p.rH ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hrSc : rSc = R * p.rH := by
    have h := p.rSc_div_lengthScale
    change rSc / R = p.rH at h
    field_simp at h
    exact h
  have hrDim_sub : rDim - rSc = R * (r - p.rH) := by
    dsimp only [rDim]
    rw [hrSc]
    ring
  have hT : U / T = U ^ 2 / R := by
    change p.velScale / p.timeScale = U ^ 2 / R
    rw [DimDiskParams.timeScale_def]
    change U / (R / U) = U ^ 2 / R
    field_simp
  have heps : p.nu2 * (U / R ^ 2) = (U ^ 2 / R) * p.eps := by
    have h := p.nu2_div_velScale_mul_lengthScale
    change p.nu2 / (U * R) = p.eps at h
    rw [← h]
    field_simp
  rw [radialMomResidual_def, hT, hrDim_sub]
  rw [show 2 * p.nu2 * (U / R ^ 2) = 2 * ((U ^ 2 / R) * p.eps) by linarith [heps]]
  have hpot : p.GM / (R * (r - p.rH)) ^ 2 = (U ^ 2 / R) * (2 / (r - p.rH) ^ 2) := by
    have hRdef : R = p.GM / (2 * p.K) := p.lengthScale_def
    rw [hRdef, hU_sq]
    field_simp
  have hKeq : p.K / R = U ^ 2 / R := by rw [hU_sq]
  have hcent : (U * ℓ / r) ^ 2 / rDim = (U ^ 2 / R) * (ℓ ^ 2 / r ^ 3) := by
    dsimp only [rDim]
    field_simp
  rw [hpot, hKeq, hcent]
  ring

/-! ### Steady–Unsteady Perturbation Decomposition (Eqs. (489)–(520)) -/

/-- Exact algebraic decomposition of the mass conservation residual under
`f + f̃` into steady residual + linear perturbation operator + quadratic residual
(Eq. (493)–(497)). -/
theorem massResidual_add_decomposition
    (δ u δ_t δ_r u_r tδ tu tδ_t tδ_r tu_r r : ℝ) :
    massResidual (δ + tδ) (u + tu) (δ_t + tδ_t) (δ_r + tδ_r) (u_r + tu_r) r =
      massResidual δ u δ_t δ_r u_r r +
      (tδ_t + tu * δ_r + u * tδ_r + tu_r + tu / r + tu * tδ_r) := by
  simp only [massResidual_def]
  ring

/-- Exact algebraic decomposition of the radial momentum residual under `f + f̃`
into steady residual + linear perturbation operator − quadratic residual
(Eqs. (498)–(509), with the corrected `2 ε ∂_r ũ ∂_r δ̃` term on the right-hand side). -/
theorem radialMomResidual_add_decomposition
    (rH eps u ℓ u_t u_r u_rr δ_r tu tℓ tu_t tu_r tu_rr tδ_r r : ℝ) :
    radialMomResidual rH eps (u + tu) (ℓ + tℓ) (u_t + tu_t) (u_r + tu_r) (u_rr + tu_rr)
        (δ_r + tδ_r) r =
      radialMomResidual rH eps u ℓ u_t u_r u_rr δ_r r +
      ((tu_t + tu * u_r + u * tu_r + tδ_r - 2 * ℓ * tℓ / r ^ 3 -
          2 * eps * (tu_rr + tu_r / r - tu / r ^ 2 + u_r * tδ_r + δ_r * tu_r)) -
        (-tu * tu_r + tℓ ^ 2 / r ^ 3 + 2 * eps * tu_r * tδ_r)) := by
  simp only [radialMomResidual_def]
  ring

/-- Exact algebraic decomposition of the angular momentum residual under `f + f̃`
into steady residual + linear perturbation operator − quadratic residual
(Eqs. (510)–(520)). -/
theorem angMomResidual_add_decomposition
    (eps ℓ ℓ_t ℓ_r ℓ_rr δ_r u tℓ tℓ_t tℓ_r tℓ_rr tδ_r tu r : ℝ) :
    angMomResidual eps (ℓ + tℓ) (ℓ_t + tℓ_t) (ℓ_r + tℓ_r) (ℓ_rr + tℓ_rr)
        (δ_r + tδ_r) r (u + tu) =
      angMomResidual eps ℓ ℓ_t ℓ_r ℓ_rr δ_r r u +
      ((tℓ_t + tu * ℓ_r + u * tℓ_r -
          eps * (tℓ_rr - tℓ_r / r + δ_r * tℓ_r + ℓ_r * tδ_r -
            2 * (tℓ * δ_r + ℓ * tδ_r) / r)) -
        (-tu * tℓ_r + eps * (tℓ_r - 2 * tℓ / r) * tδ_r)) := by
  simp only [angMomResidual_def]
  ring

/-- Equivalence of the perturbed PDE residual vanishing at `(f + f̃)` with the
unsteady perturbation PDE system (Eqs. (493)–(520)) whenever the background satisfies
the steady PDE. -/
theorem perturbation_decomposition_equiv
    {rH eps δ u ℓ δ_r u_r u_rr ℓ_r ℓ_rr tδ tu tℓ tδ_t tδ_r tu_t tu_r tu_rr tℓ_t tℓ_r tℓ_rr r : ℝ}
    (hMass : massResidual δ u 0 δ_r u_r r = 0)
    (hRad : radialMomResidual rH eps u ℓ 0 u_r u_rr δ_r r = 0)
    (hAng : angMomResidual eps ℓ 0 ℓ_r ℓ_rr δ_r r u = 0) :
    (massResidual (δ + tδ) (u + tu) tδ_t (δ_r + tδ_r) (u_r + tu_r) r = 0 ∧
     radialMomResidual rH eps (u + tu) (ℓ + tℓ) tu_t (u_r + tu_r) (u_rr + tu_rr)
       (δ_r + tδ_r) r = 0 ∧
     angMomResidual eps (ℓ + tℓ) tℓ_t (ℓ_r + tℓ_r) (ℓ_rr + tℓ_rr) (δ_r + tδ_r) r (u + tu) = 0) ↔
    (tδ_t + tu * δ_r + u * tδ_r + tu_r + tu / r = -(tu * tδ_r) ∧
     tu_t + tu * u_r + u * tu_r + tδ_r - 2 * ℓ * tℓ / r ^ 3 -
       2 * eps * (tu_rr + tu_r / r - tu / r ^ 2 + u_r * tδ_r + δ_r * tu_r) =
       -tu * tu_r + tℓ ^ 2 / r ^ 3 + 2 * eps * tu_r * tδ_r ∧
     tℓ_t + tu * ℓ_r + u * tℓ_r -
       eps * (tℓ_rr - tℓ_r / r + δ_r * tℓ_r + ℓ_r * tδ_r - 2 * (tℓ * δ_r + ℓ * tδ_r) / r) =
       -tu * tℓ_r + eps * (tℓ_r - 2 * tℓ / r) * tδ_r) := by
  have hm := massResidual_add_decomposition δ u 0 δ_r u_r tδ tu tδ_t tδ_r tu_r r
  have hr := radialMomResidual_add_decomposition rH eps u ℓ 0 u_r u_rr δ_r tu tℓ tu_t tu_r
    tu_rr tδ_r r
  have ha := angMomResidual_add_decomposition eps ℓ 0 ℓ_r ℓ_rr δ_r u tℓ tℓ_t tℓ_r tℓ_rr tδ_r tu r
  simp only [zero_add] at hm hr ha
  rw [hm, hMass, zero_add, hr, hRad, zero_add, ha, hAng, zero_add]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Asymptotic Matching Conditions (Section 2.2, Eqs. (240)–(269)) -/

/-- Exact rescaling identity for derivatives under `r = r_s + ε x` (Eq. (242)):
if `F(r)` has derivative `F'(r)` at `r_s + ε x`, then `x ↦ F(r_s + ε x)` has derivative
`ε F'(r_s + ε x)`, i.e. `∂_r F = ε⁻¹ ∂_x (F ∘ (r_s + ε ·))`. -/
theorem hasDerivAt_inner_rescaling {F : ℝ → ℝ} {F' rS eps x : ℝ}
    (hF : HasDerivAt F F' (rS + eps * x)) :
    HasDerivAt (fun ξ ↦ F (rS + eps * ξ)) (eps * F') x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ rS + eps * ξ) eps x := by
    have h0 := (hasDerivAt_const x rS).add ((hasDerivAt_id x).const_mul eps)
    exact (h0.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact (hF.comp x hlin).congr_deriv (mul_comm F' eps)

/-- Order-1 asymptotic matching in the intermediate overlap scale $x \sim \varepsilon^{-1/2}$
(Eqs. (255)–(269)): for $C^2$ outer profiles $f_0^\pm, f_1^\pm$, the matching error
$\varepsilon^{-1/2}(f_0^\pm(r_s + \varepsilon^{1/2} x) + \varepsilon f_1^\pm(r_s +
\varepsilon^{1/2} x) - f_0^\pm(r_s)) - (f_0^\pm)'(r_s) x \to 0$ as $\varepsilon \to 0^+$. -/
theorem asymptotic_matching_order_one {f₀ f₁ : ℝ → ℝ} {rS f₀' : ℝ} (x : ℝ)
    (hf₀ : HasDerivAt f₀ f₀' rS) (hf₁ : ContinuousAt f₁ rS) :
    Filter.Tendsto
      (fun s : ℝ ↦ (f₀ (rS + s * x) + s ^ 2 * f₁ (rS + s * x) - f₀ rS) / s - f₀' * x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Filter.Tendsto (fun s : ℝ ↦ (f₀ (rS + s * x) - f₀ rS) / s - f₀' * x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcomp : HasDerivAt (fun s : ℝ ↦ f₀ (rS + s * x)) (f₀' * x) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ rS + s * x) x 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) rS).add ((hasDerivAt_id (0 : ℝ)).mul_const x)
        exact (h0.congr_deriv (by ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hf₀' : HasDerivAt f₀ f₀' (rS + (0 : ℝ) * x) := by simpa using hf₀
      exact hf₀'.comp (0 : ℝ) hlin
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
      (nhdsWithin_mono 0 (fun _ hs ↦ ne_of_gt (Set.mem_Ioi.mp hs)))
    have hsub := hslope.sub_const (f₀' * x)
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [div_eq_inv_mul, mul_comm]
  have h2 : Filter.Tendsto (fun s : ℝ ↦ s * f₁ (rS + s * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Filter.Tendsto (fun s : ℝ ↦ rS + s * x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds rS) := by
      have hc : Continuous (fun s : ℝ ↦ rS + s * x) := by fun_prop
      have ht : Filter.Tendsto (fun s : ℝ ↦ rS + s * x) (nhds (0 : ℝ)) (nhds rS) := by
        simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).mul (hf₁.tendsto.comp hcont)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
  field_simp [hs0]
  ring

/-! ### Steady Outer Flow, Specific Energy, and Sonic Points (Section 3.1.1) -/

/-- Steady logarithmic density for unit mass accretion flux (Eq. (287)):
`δ(r) = -log(-r u)`. -/
noncomputable def logDensitySteady (r u : ℝ) : ℝ :=
  -Real.log (-r * u)

theorem logDensitySteady_def (r u : ℝ) :
    logDensitySteady r u = -Real.log (-r * u) := by rfl

/-- Steady density `ρ(r) = -1 / (r u)` corresponding to `δ = -log(-r u)`. -/
noncomputable def densitySteady (r u : ℝ) : ℝ :=
  -1 / (r * u)

theorem densitySteady_def (r u : ℝ) :
    densitySteady r u = -1 / (r * u) := by rfl

theorem exp_logDensitySteady {r u : ℝ} (hr : 0 < r) (hu : u < 0) :
    Real.exp (logDensitySteady r u) = densitySteady r u := by
  have hpos : 0 < -r * u := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr) hu
  rw [logDensitySteady_def, Real.exp_neg, Real.exp_log hpos, densitySteady_def]
  ring

/-- Derivative of steady logarithmic density `δ(r) = -log(-r u(r))` for `r > 0` and `u(r) < 0`
yields `δ'(r) = -1/r - u'(r)/u(r)`, solving the steady mass conservation equation (205)
identically. -/
theorem hasDerivAt_logDensitySteady {u : ℝ → ℝ} {u' r : ℝ} (hr : 0 < r) (hu : u r < 0)
    (hdu : HasDerivAt u u' r) :
    HasDerivAt (fun s ↦ logDensitySteady s (u s)) (-(1 / r) - u' / u r) r := by
  have hprod : HasDerivAt (fun s ↦ -s * u s) ((-1) * u r + (-r) * u') r :=
    (hasDerivAt_id r).neg.mul hdu
  have hpos : -r * u r ≠ 0 := (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr) hu).ne'
  have hlog := (hprod.log hpos).neg
  refine hlog.congr_deriv ?_
  have hr0 : r ≠ 0 := hr.ne'
  have hu0 : u r ≠ 0 := hu.ne
  field_simp [hr0, hu0]
  ring

/-- Every smooth accretion profile `(u, δ = -log(-r u))` with `r > 0` and `u < 0` automatically
satisfies the steady mass conservation equation (205). -/
theorem steady_mass_conservation_of_logDensitySteady {u : ℝ → ℝ} {u' r : ℝ}
    (hr : 0 < r) (hu : u r < 0) (hdu : HasDerivAt u u' r) :
    HasDerivAt (fun s ↦ logDensitySteady s (u s)) (-(1 / r) - u' / u r) r ∧
      massResidual (logDensitySteady r (u r)) (u r) 0 (-(1 / r) - u' / u r) u' r = 0 := by
  refine ⟨hasDerivAt_logDensitySteady hr hu hdu, ?_⟩
  rw [massResidual_def]
  have hr0 : r ≠ 0 := hr.ne'
  have hu0 : u r ≠ 0 := hu.ne
  field_simp [hr0, hu0]
  ring

/-- Specific energy of inviscid isothermal accretion flow (Eq. (299)):
`e(r, u, ℓ, r_h) = (u^2 + ℓ^2 / r^2) / 2 - 2 / (r - r_h) - log(r |u|)`. -/
noncomputable def specificEnergy (rH ℓ r u : ℝ) : ℝ :=
  (u ^ 2 + ℓ ^ 2 / r ^ 2) / 2 - 2 / (r - rH) - Real.log (r * |u|)

theorem specificEnergy_def (rH ℓ r u : ℝ) :
    specificEnergy rH ℓ r u =
      (u ^ 2 + ℓ ^ 2 / r ^ 2) / 2 - 2 / (r - rH) - Real.log (r * |u|) := by rfl

/-- Partial derivative of `specificEnergy` with respect to `u` (Eq. (319)):
`∂_u e = u - 1/u` for `r > 0` and `u ≠ 0`. -/
theorem hasDerivAt_specificEnergy_u {rH ℓ r u : ℝ} (hr : 0 < r) (hu : u ≠ 0) :
    HasDerivAt (fun v ↦ specificEnergy rH ℓ r v) (u - 1 / u) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ (v ^ 2 + ℓ ^ 2 / r ^ 2) / 2 - 2 / (r - rH)) u u := by
    have hp := ((hasDerivAt_pow 2 u).add_const (ℓ ^ 2 / r ^ 2)).div_const 2
    exact (hp.sub_const (2 / (r - rH))).congr_deriv (by ring)
  have hlog : HasDerivAt (fun v : ℝ ↦ Real.log (r * |v|)) (1 / u) u := by
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · have hmul : ∀ᶠ v in nhds u, Real.log (r * |v|) = Real.log r + Real.log (-v) := by
        filter_upwards [eventually_lt_nhds hneg] with v hv
        rw [abs_of_neg hv, Real.log_mul hr.ne' (neg_pos.mpr hv).ne']
      have hd : HasDerivAt (fun v : ℝ ↦ Real.log r + Real.log (-v)) (1 / u) u := by
        have hnegd : HasDerivAt (fun v : ℝ ↦ -v) (-1) u := (hasDerivAt_id u).neg
        have h1d := hnegd.log (neg_ne_zero.mpr hu)
        exact ((hasDerivAt_const u (Real.log r)).add h1d).congr_deriv (by
          field_simp [hu]
          ring)
      exact hd.congr_of_eventuallyEq hmul
    · have hmul : ∀ᶠ v in nhds u, Real.log (r * |v|) = Real.log r + Real.log v := by
        filter_upwards [eventually_gt_nhds hpos] with v hv
        rw [abs_of_pos hv, Real.log_mul hr.ne' hv.ne']
      have hd : HasDerivAt (fun v : ℝ ↦ Real.log r + Real.log v) (1 / u) u := by
        exact ((hasDerivAt_const u (Real.log r)).add (Real.hasDerivAt_log hu)).congr_deriv (by
          simp [one_div])
      exact hd.congr_of_eventuallyEq hmul
  refine (h1.sub hlog).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_)
  change specificEnergy rH ℓ r v = (v ^ 2 + ℓ ^ 2 / r ^ 2) / 2 - 2 / (r - rH) - Real.log (r * |v|)
  exact specificEnergy_def rH ℓ r v

/-- Partial derivative of `specificEnergy` with respect to `r` (negative of Eq. (320)):
`∂_r e = -(1/r - 2/(r - r_h)^2 + ℓ^2/r^3)` for `r > r_h > 0` and `u ≠ 0`. -/
theorem hasDerivAt_specificEnergy_r {rH ℓ r u : ℝ} (hrH : 0 < rH) (hr : rH < r) (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ specificEnergy rH ℓ s u)
      (-(1 / r - 2 / (r - rH) ^ 2 + ℓ ^ 2 / r ^ 3)) r := by
  have hr_pos : 0 < r := lt_trans hrH hr
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hsub : r - rH ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hpow : HasDerivAt (fun s : ℝ ↦ (u ^ 2 + ℓ ^ 2 / s ^ 2) / 2) (-(ℓ ^ 2 / r ^ 3)) r := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hdiv := (hsq.inv (pow_ne_zero 2 hr0)).const_mul (ℓ ^ 2)
    have hadd := (hdiv.const_add (u ^ 2)).div_const 2
    refine (hadd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    · field_simp [hr0]
    · simp [div_eq_mul_inv]
  have hpot : HasDerivAt (fun s : ℝ ↦ 2 / (s - rH)) (-(2 / (r - rH) ^ 2)) r := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s - rH) 1 r := (hasDerivAt_id r).sub_const rH
    have hinv := (hlin.inv hsub).const_mul (2 : ℝ)
    refine (hinv.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    · field_simp [hsub]
    · simp [div_eq_mul_inv]
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s * |u|)) (1 / r) r := by
    have hd := (Real.hasDerivAt_log hr0).add_const (Real.log |u|)
    refine (hd.congr_deriv (by simp [one_div])).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hr_pos] with s hs
    rw [Real.log_mul hs.ne' (abs_ne_zero.mpr hu)]
  refine ((hpow.sub hpot).sub hlog).congr_deriv (by ring) |>.congr_of_eventuallyEq ?_
  filter_upwards with s
  change specificEnergy rH ℓ s u = (u ^ 2 + ℓ ^ 2 / s ^ 2) / 2 - 2 / (s - rH) - Real.log (s * |u|)
  exact specificEnergy_def rH ℓ s u

/-- Inviscid conservation laws (Eq. (294)–(295)): any smooth steady inviscid solution
(`ε = 0`, `∂_t = 0`) on `(r_h, ∞)` with `u < 0` has `∂_r ℓ = 0` and `∂_r e(r, u(r), ℓ(r)) = 0`. -/
theorem inviscid_conservation_of_steady {rH : ℝ} (hrH : 0 < rH)
    {u ℓ : ℝ → ℝ} {u' ℓ' r : ℝ} (hr : rH < r) (hu : u r < 0)
    (hdu : HasDerivAt u u' r) (hdℓ : HasDerivAt ℓ ℓ' r)
    (hRad : radialMomResidual rH 0 (u r) (ℓ r) 0 u' 0 (-(1 / r) - u' / u r) r = 0)
    (hAng : angMomResidual 0 (ℓ r) 0 ℓ' 0 (-(1 / r) - u' / u r) r (u r) = 0) :
    ℓ' = 0 ∧ HasDerivAt (fun s ↦ specificEnergy rH (ℓ s) s (u s)) 0 r := by
  have hℓ' : ℓ' = 0 := by
    rw [angMomResidual_def, zero_mul, sub_zero, zero_add] at hAng
    exact (mul_eq_zero.mp hAng).resolve_left hu.ne
  refine ⟨hℓ', ?_⟩
  have hr_pos : 0 < r := lt_trans hrH hr
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hu0 : u r ≠ 0 := hu.ne
  have hsub : r - rH ≠ 0 := sub_ne_zero.mpr hr.ne'
  have h1 : HasDerivAt (fun s ↦ (u s ^ 2 + ℓ s ^ 2 / s ^ 2) / 2)
      (u r * u' + ℓ r * ℓ' / r ^ 2 - ℓ r ^ 2 / r ^ 3) r := by
    have hsq_u : HasDerivAt (fun s ↦ u s ^ 2) (2 * u r * u') r := by
      have h0 := hdu.pow 2
      exact h0.congr_deriv (by simp [pow_one])
    have hsq_l : HasDerivAt (fun s ↦ ℓ s ^ 2) (2 * ℓ r * ℓ') r := by
      have h0 := hdℓ.pow 2
      exact h0.congr_deriv (by simp [pow_one])
    have hsq_r : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hdiv := hsq_l.div hsq_r (pow_ne_zero 2 hr0)
    have hadd := (hsq_u.add hdiv).div_const 2
    refine (hadd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    field_simp [hr0]
    ring
  have h2 : HasDerivAt (fun s ↦ 2 / (s - rH)) (-(2 / (r - rH) ^ 2)) r := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s - rH) 1 r := (hasDerivAt_id r).sub_const rH
    have hinv := (hlin.inv hsub).const_mul (2 : ℝ)
    refine (hinv.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    · field_simp [hsub]
    · simp [div_eq_mul_inv]
  have h3 : HasDerivAt (fun s ↦ Real.log (s * |u s|)) (1 / r + u' / u r) r := by
    have hneg : ∀ᶠ s in nhds r, u s < 0 := hdu.continuousAt.eventually (gt_mem_nhds hu)
    have hpos_s : ∀ᶠ s in nhds r, 0 < s := eventually_gt_nhds hr_pos
    have hprod : HasDerivAt (fun s ↦ -(s * u s)) (-(u r + r * u')) r := by
      have h0 := ((hasDerivAt_id r).mul hdu).neg
      exact (h0.congr_deriv (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hpos_ru : 0 < -(r * u r) := by nlinarith
    have hlog := hprod.log hpos_ru.ne'
    refine (hlog.congr_deriv ?_).congr_of_eventuallyEq ?_
    · have hne1 : -(r * u r) ≠ 0 := hpos_ru.ne'
      field_simp [hr0, hu0, hne1]
    · filter_upwards [hneg, hpos_s] with s hs_u _
      rw [abs_of_neg hs_u]
      ring_nf
  have htot : HasDerivAt (fun s ↦ (u s ^ 2 + ℓ s ^ 2 / s ^ 2) / 2 - 2 / (s - rH) -
      Real.log (s * |u s|)) 0 r := by
    refine ((h1.sub h2).sub h3).congr_deriv ?_ |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ rfl)
    simp only [radialMomResidual_def, mul_zero, zero_mul, sub_zero, zero_add] at hRad
    rw [hℓ']
    field_simp [hr0, hu0, hsub] at hRad ⊢
    linarith
  refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  change specificEnergy rH (ℓ s) s (u s) =
    (u s ^ 2 + ℓ s ^ 2 / s ^ 2) / 2 - 2 / (s - rH) - Real.log (s * |u s|)
  exact specificEnergy_def rH (ℓ s) s (u s)

/-- Critical-point polynomial in Eq. (325):
`P(r) = r^4 - 2(1 + r_h) r^3 + (ℓ^2 + r_h^2) r^2 - 2 ℓ^2 r_h r + ℓ^2 r_h^2`. -/
def criticalQuarticVal (rH ℓ r : ℝ) : ℝ :=
  r ^ 4 - 2 * (1 + rH) * r ^ 3 + (ℓ ^ 2 + rH ^ 2) * r ^ 2 - 2 * ℓ ^ 2 * rH * r + ℓ ^ 2 * rH ^ 2

theorem criticalQuarticVal_def (rH ℓ r : ℝ) :
    criticalQuarticVal rH ℓ r =
      r ^ 4 - 2 * (1 + rH) * r ^ 3 + (ℓ ^ 2 + rH ^ 2) * r ^ 2 - 2 * ℓ ^ 2 * rH * r +
        ℓ ^ 2 * rH ^ 2 := by rfl

/-- Exact factored identity for the critical-point polynomial:
`P(r) = (r^2 + ℓ^2)(r - r_h)^2 - 2 r^3`. -/
theorem criticalQuarticVal_eq_factored (rH ℓ r : ℝ) :
    criticalQuarticVal rH ℓ r = (r ^ 2 + ℓ ^ 2) * (r - rH) ^ 2 - 2 * r ^ 3 := by
  rw [criticalQuarticVal_def]
  ring

/-- Relationship between `∂_r e(r, u)` and `criticalQuarticVal` (Eq. (320) & Eq. (325)):
`1/r - 2/(r - r_h)^2 + ℓ^2/r^3 = P(r) / (r^3 (r - r_h)^2)`. -/
theorem energyRadialDeriv_eq_div {rH ℓ r : ℝ} (hrH : 0 < rH) (hr : rH < r) :
    1 / r - 2 / (r - rH) ^ 2 + ℓ ^ 2 / r ^ 3 =
      criticalQuarticVal rH ℓ r / (r ^ 3 * (r - rH) ^ 2) := by
  have hr0 : r ≠ 0 := (lt_trans hrH hr).ne'
  have hsub : r - rH ≠ 0 := sub_ne_zero.mpr hr.ne'
  rw [criticalQuarticVal_eq_factored]
  field_simp [hr0, hsub]
  ring

/-- Characterization of critical points `(r_*, u_*)` of `specificEnergy` in the accretion domain
`r_* > r_h > 0`, `u_* < 0` (Eqs. (319)–(325)):
`∂_u e = 0 ∧ ∂_r e = 0 ↔ u_* = -1 ∧ P(r_*) = 0`. -/
theorem criticalPoint_iff {rH ℓ r u : ℝ} (hrH : 0 < rH) (hr : rH < r) (hu : u < 0) :
    (u - 1 / u = 0 ∧ -(1 / r - 2 / (r - rH) ^ 2 + ℓ ^ 2 / r ^ 3) = 0) ↔
      u = -1 ∧ criticalQuarticVal rH ℓ r = 0 := by
  have hr0 : r ≠ 0 := (lt_trans hrH hr).ne'
  have hsub : r - rH ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hden : r ^ 3 * (r - rH) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hr0) (pow_ne_zero 2 hsub)
  rw [energyRadialDeriv_eq_div hrH hr, neg_eq_zero, div_eq_zero_iff, or_iff_left hden]
  constructor
  · rintro ⟨hu_eq, hP⟩
    have hu0 : u ≠ 0 := hu.ne
    have hsq : u ^ 2 = 1 := by
      have : u = 1 / u := sub_eq_zero.mp hu_eq
      calc
        u ^ 2 = u * u := sq u
        _ = u * (1 / u) := by rw [← this]
        _ = 1 := mul_one_div_cancel hu0
    have hfac : (u + 1) * (u - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact ⟨by linarith, hP⟩
    · linarith
  · rintro ⟨rfl, hP⟩
    exact ⟨by norm_num, hP⟩

end Papers.arxiv_2112_01665
