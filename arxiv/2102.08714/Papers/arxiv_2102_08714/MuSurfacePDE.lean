module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "Some
   geometric properties of nonparametric $\mu$-surfaces in $\mathbb{R}^3$", arXiv:2102.08714,
   https://arxiv.org/abs/2102.08714. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_08714.EnergyDensity
public import «Papers».arxiv_2102_08714.EnergyExamples
public import PaperLib.Geometry.MinimalSurface.MinimalGraph

/-!
# The Nonparametric `μ`-Surface Equation and Asymptotic Normal

Formalizes the asymptotic normal $\hat{N}$ (`\eqref{main 1}`), the nonparametric $\mu$-surface
Euler-Lagrange equation $\mathrm{div}\{\Xi(|\nabla u|)\nabla u\} = 0$ (`\eqref{main 6}`,
`\eqref{eq 1}`), its explicit second-order expansion (`\eqref{eq 2}`) at both non-critical and
critical points, and Example `\ref{eq example 1}` showing equivalence with the classical minimal
surface equation `MinimalSurface.IsMinimalGraphOn` when $g = g_{\min}$.

## Main declarations

- `asympNormal`: asymptotic normal $\hat{N} = (-\Xi(|\nabla u|) u_x, -\Xi(|\nabla u|) u_y,
  \Xi(|\nabla u|) + \vartheta(|\nabla u|))$ (`\eqref{main 1}`), together with `asympNormal_gMin`
  identifying $\hat{N}$ with `TauCeti.graphUpwardNormal` for $g = g_{\min}$.
- `radialEnergy`, `muFlux`, `muSurfaceOp`, `IsMuSurfaceOn`: radial integrand $F(Z) = g(|Z|)$,
  flux $\nabla F(\nabla u) = \Xi(|\nabla u|)\nabla u$, divergence operator (`\eqref{main 6}`,
  `\eqref{eq 1}`), $C^2$ $\mu$-surface predicate on open domains $\Omega \subseteq \mathbb{R}^2$,
  and PDE invariance under `shiftNormalize` and `unitSlopeNormalize` (Remark `\ref{cor rem 1}`).
- `partialX_norm_gradient`, `partialY_norm_gradient`, `muSurfaceOp_eq_expanded_of_ne_zero`,
  `muSurfaceOp_eq_laplacian_of_grad_eq_zero`: explicit second-order expansion (`\eqref{eq 2}`)
  at non-critical points $\nabla u(x) \ne 0$ and Laplacian reduction $g''(0)\Delta u(x)$ at
  critical points $\nabla u(x) = 0$.
- `muSurfaceOp_gMin_eq_minimalGraphOp_div`, `isMuSurfaceOn_gMin_iff_isMinimalGraphOn`,
  `muSurfaceOp_gHatMu_three_eq_gMin`, `isMuSurfaceOn_gHatMu_three_iff_isMinimalGraphOn`:
  Examples `\ref{eq example 1}` and `\ref{ex example 3}` ($\mu = 3$), plus concrete graph witnesses
  `isMuSurfaceOn_affine` and `isMuSurfaceOn_gMin_scherkSurfaceFun`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2102_08714

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Asymptotic normal `N̂` (`\eqref{main 1}`) -/

/-- Asymptotic normal `N̂ = (-Ξ(|∇u|) u_x, -Ξ(|∇u|) u_y, Ξ(|∇u|) + ϑ(|∇u|))`
of a nonparametric graph `u : ℝ² → ℝ` (`\eqref{main 1}`). -/
noncomputable def asympNormal (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ³ :=
  WithLp.toLp 2
    ![-asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x,
      -asympXi g ‖∇ u x‖ * MinimalSurface.partialY u x,
      asympXi g ‖∇ u x‖ + asympVartheta g ‖∇ u x‖]

/-- First component `N̂₁ = -Ξ(|∇u|) u_x` (`\eqref{main 1}`). -/
@[simp] theorem asympNormal_zero (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    asympNormal g u x 0 = -asympXi g ‖∇ u x‖ * MinimalSurface.partialX u x := rfl

/-- Second component `N̂₂ = -Ξ(|∇u|) u_y` (`\eqref{main 1}`). -/
@[simp] theorem asympNormal_one (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    asympNormal g u x 1 = -asympXi g ‖∇ u x‖ * MinimalSurface.partialY u x := rfl

/-- Third component `N̂₃ = Ξ(|∇u|) + ϑ(|∇u|)` (`\eqref{main 1}`). -/
@[simp] theorem asympNormal_two (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    asympNormal g u x 2 = asympXi g ‖∇ u x‖ + asympVartheta g ‖∇ u x‖ := rfl

/-- Simplified third component `N̂₃ = g(|∇u|) - |∇u| g'(|∇u|)`. -/
theorem asympNormal_two_eq (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    asympNormal g u x 2 = g ‖∇ u x‖ - ‖∇ u x‖ * firstDeriv g ‖∇ u x‖ := by
  rw [asympNormal_two, asympXi_add_asympVartheta]

/-- For `g = g_{\min}`, the asymptotic normal `N̂` coincides with the classical upward unit
Gauss normal `TauCeti.graphUpwardNormal u x`. -/
theorem asympNormal_gMin (u : ℝ² → ℝ) (x : ℝ²) :
    asympNormal gMin u x = TauCeti.graphUpwardNormal u x := by
  have hW : TauCeti.graphAreaElement u x = √(1 + ‖∇ u x‖ ^ 2) := by
    rw [MinimalSurface.graphAreaElement_eq_sqrt_partials, add_assoc,
      ← MinimalSurface.graphGradSq_def, MinimalSurface.graphGradSq_eq_norm_sq_gradient]
  have hxi : asympXi gMin ‖∇ u x‖ = (TauCeti.graphAreaElement u x)⁻¹ := by
    rw [asympXi_gMin (norm_nonneg _), hW, one_div]
  have h3 : asympXi gMin ‖∇ u x‖ + asympVartheta gMin ‖∇ u x‖ =
      (TauCeti.graphAreaElement u x)⁻¹ := by
    rw [asympXi_add_asympVartheta, sub_mul_firstDeriv_gMin (norm_nonneg _), hW, one_div]
  ext i
  fin_cases i
  · change -asympXi gMin ‖∇ u x‖ * MinimalSurface.partialX u x =
      TauCeti.graphUpwardNormal u x (0 : Fin 2).castSucc
    rw [hxi, TauCeti.graphUpwardNormal_castSucc, ← MinimalSurface.partialX_eq_gradient]
  · change -asympXi gMin ‖∇ u x‖ * MinimalSurface.partialY u x =
      TauCeti.graphUpwardNormal u x (1 : Fin 2).castSucc
    rw [hxi, TauCeti.graphUpwardNormal_castSucc, ← MinimalSurface.partialY_eq_gradient]
  · change asympXi gMin ‖∇ u x‖ + asympVartheta gMin ‖∇ u x‖ =
      TauCeti.graphUpwardNormal u x (Fin.last 2)
    rw [h3, TauCeti.graphUpwardNormal_last]

/-! ### Radial integrand `F(Z) = g(|Z|)`, flux, and PDE predicate (`\eqref{eq 1}`) -/

/-- Radial variational integrand `F(Z) = g(|Z|)` on `ℝ²` (`\eqref{eq 1}`). -/
noncomputable def radialEnergy (g : ℝ → ℝ) (Z : ℝ²) : ℝ :=
  g ‖Z‖

/-- Unfolding identity for `radialEnergy`. -/
theorem radialEnergy_def (g : ℝ → ℝ) (Z : ℝ²) : radialEnergy g Z = g ‖Z‖ := rfl

/-- Local quadratic increment bound `|g(t) - g(0)| ≤ C t²` on `[0, 1]` when `g ∈ C²([0, ∞))` and
`g'(0) = 0`. -/
private theorem abs_sub_zero_le_sq_of_contDiffOn {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, |g t - g 0| ≤ C * t ^ 2 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_secondDeriv hg).mono Icc_subset_Ici_self)
  refine ⟨max M 0, le_max_right M 0, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have hg'_bound : ∀ s ∈ Ioc (0 : ℝ) t, |firstDeriv g s| ≤ max M 0 * s := by
      intro s hs
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (firstDeriv g) (secondDeriv g) hs.1
        ((contDiffOn_firstDeriv hg).continuousOn.mono fun z hz ↦ hz.1)
        (fun z hz ↦ hasDerivAt_secondDeriv_of_pos hg hz.1)
      rw [hg'0, sub_zero, sub_zero, eq_div_iff hs.1.ne'] at hmv
      rw [← hmv, abs_mul, abs_of_nonneg hs.1.le]
      exact mul_le_mul_of_nonneg_right
        ((hM c ⟨hc.1.le, hc.2.le.trans (hs.2.trans ht.2)⟩).trans (le_max_left M 0)) hs.1.le
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g (firstDeriv g) ht_pos
      (hg.continuousOn.mono fun z hz ↦ hz.1)
      (fun z hz ↦ hasDerivAt_firstDeriv_of_pos hg hz.1)
    rw [sub_zero, eq_div_iff ht_pos.ne'] at hmv
    rw [← hmv, abs_mul, abs_of_nonneg ht_pos.le]
    have hc_le : |firstDeriv g c| ≤ max M 0 * t :=
      (hg'_bound c ⟨hc.1, hc.2.le⟩).trans
        (mul_le_mul_of_nonneg_left hc.2.le (le_max_right M 0))
    calc |firstDeriv g c| * t ≤ (max M 0 * t) * t :=
          mul_le_mul_of_nonneg_right hc_le ht_pos.le
      _ = max M 0 * t ^ 2 := by ring

/-- Gradient of the radial integrand `F(Z) = g(|Z|)` at every `Z ∈ ℝ²`: `∇F(Z) = Ξ(|Z|) Z`
(holding at both `Z ≠ 0` and `Z = 0` when `g'(0) = 0`). -/
theorem hasGradientAt_radialEnergy {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) (Z : ℝ²) :
    HasGradientAt (radialEnergy g) (asympXi g ‖Z‖ • Z) Z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  by_cases hZ : Z = 0
  · subst hZ
    obtain ⟨C, _, hC⟩ := abs_sub_zero_le_sq_of_contDiffOn hg hg'0
    have hfd : HasFDerivAt (radialEnergy g) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hball : ∀ᶠ W : ℝ² in 𝓝 0, ‖W‖ ≤ min 1 (c / (C + 1)) := by
        have hpos : 0 < min 1 (c / (C + 1)) := lt_min zero_lt_one (div_pos hc (by positivity))
        exact Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ²) hpos) fun W hW ↦
          (mem_ball_zero_iff.mp hW).le
      filter_upwards [hball] with W hW
      have hW1 : ‖W‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg W, hW.trans (min_le_left _ _)⟩
      have hWc : ‖W‖ ≤ c / (C + 1) := hW.trans (min_le_right _ _)
      simp only [zero_add, radialEnergy_def, norm_zero, zero_apply, sub_zero, Real.norm_eq_abs]
      calc |g ‖W‖ - g 0| ≤ C * ‖W‖ ^ 2 := hC ‖W‖ hW1
        _ ≤ (C + 1) * ‖W‖ * ‖W‖ := by
            have h1 : C * ‖W‖ ≤ (C + 1) * ‖W‖ := by nlinarith [norm_nonneg W]
            calc C * ‖W‖ ^ 2 = (C * ‖W‖) * ‖W‖ := by ring
              _ ≤ ((C + 1) * ‖W‖) * ‖W‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg W)
              _ = (C + 1) * ‖W‖ * ‖W‖ := by ring
        _ ≤ (C + 1) * (c / (C + 1)) * ‖W‖ := by
            gcongr
        _ = c * ‖W‖ := by
            have hpos : (C + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hpos]
    simpa using hfd
  · have ht : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
    have hsq_pos : 0 < ‖Z‖ ^ 2 := sq_pos_of_pos ht
    have hnorm_sq : HasFDerivAt (fun W : ℝ² ↦ ‖W‖ ^ 2) (2 • innerSL ℝ Z) Z :=
      (hasStrictFDerivAt_norm_sq Z).hasFDerivAt
    have hnorm : HasFDerivAt (fun W : ℝ² ↦ ‖W‖) ((1 / (2 * ‖Z‖)) • (2 • innerSL ℝ Z)) Z := by
      simpa [Real.sqrt_sq ht.le] using hnorm_sq.sqrt hsq_pos.ne'
    have hg1 : HasDerivAt g (firstDeriv g ‖Z‖) ‖Z‖ := hasDerivAt_firstDeriv_of_pos hg ht
    have hcomp : HasFDerivAt (radialEnergy g)
        (firstDeriv g ‖Z‖ • ((1 / (2 * ‖Z‖)) • (2 • innerSL ℝ Z))) Z :=
      HasDerivAt.comp_hasFDerivAt Z hg1 hnorm
    refine hcomp.congr_fderiv ?_
    ext W
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
      asympXi_of_ne_zero g ht.ne']
    field_simp [ht.ne']

/-- Exact gradient formula `∇F(Z) = Ξ(|Z|) Z` for `F(Z) = g(|Z|)` (`\eqref{eq 1}`). -/
theorem gradient_radialEnergy_eq {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) (Z : ℝ²) :
    ∇ (radialEnergy g) Z = asympXi g ‖Z‖ • Z :=
  (hasGradientAt_radialEnergy hg hg'0 Z).gradient

/-- `μ`-surface flux vector field `∇F(∇u) = Ξ(|∇u|) ∇u` (`\eqref{eq 1}`). -/
noncomputable def muFlux (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ² :=
  asympXi g ‖∇ u x‖ • ∇ u x

/-- Identification `muFlux g u x = ∇ (radialEnergy g) (∇ u x)` (`\eqref{eq 1}`). -/
theorem muFlux_eq_gradient_radialEnergy {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) (u : ℝ² → ℝ) (x : ℝ²) :
    muFlux g u x = ∇ (radialEnergy g) (∇ u x) :=
  (gradient_radialEnergy_eq hg hg'0 (∇ u x)).symm

/-- At non-critical points `∇u(x) ≠ 0`, `muFlux g u x = (g'(|∇u|) / |∇u|) • ∇u`. -/
theorem muFlux_eq_div_smul (g : ℝ → ℝ) {u : ℝ² → ℝ} {x : ℝ²} (hgrad : ∇ u x ≠ 0) :
    muFlux g u x = (firstDeriv g ‖∇ u x‖ / ‖∇ u x‖) • ∇ u x := by
  rw [muFlux, asympXi_of_ne_zero g (norm_ne_zero_iff.mpr hgrad)]

/-- Nonparametric `μ`-surface divergence operator
`div { Ξ(|∇u|) ∇u } = ∂_x(Ξ(|∇u|) u_x) + ∂_y(Ξ(|∇u|) u_y)` (`\eqref{main 6}`, `\eqref{eq 1}`). -/
noncomputable def muSurfaceOp (g : ℝ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialX (fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) x +
    MinimalSurface.partialY (fun y ↦ asympXi g ‖∇ u y‖ * MinimalSurface.partialY u y) x

/-- Predicate asserting that `u : ℝ² → ℝ` is a `C²` nonparametric `μ`-surface over an open
planar domain `Ω ⊆ ℝ²` (`\eqref{main 6}`, `\eqref{eq 1}`). -/
structure IsMuSurfaceOn (g : MuEnergyDensity) (u : ℝ² → ℝ) (Ω : Set ℝ²) : Prop where
  /-- The base domain `Ω ⊆ ℝ²` is open. -/
  isOpen_domain : IsOpen Ω
  /-- The height function `u` is twice continuously differentiable on `Ω`. -/
  contDiffOn : ContDiffOn ℝ 2 u Ω
  /-- The nonparametric `μ`-surface PDE `div { Ξ(|∇u|) ∇u } = 0` holds pointwise on `Ω`. -/
  mu_pde : ∀ x ∈ Ω, muSurfaceOp g u x = 0

/-- Equivalence characterizing `IsMuSurfaceOn`. -/
@[simp] theorem isMuSurfaceOn_iff (g : MuEnergyDensity) (u : ℝ² → ℝ) (Ω : Set ℝ²) :
    IsMuSurfaceOn g u Ω ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, muSurfaceOp g u x = 0 :=
  ⟨fun h ↦ ⟨h.isOpen_domain, h.contDiffOn, h.mu_pde⟩, fun ⟨ho, hc, hp⟩ ↦ ⟨ho, hc, hp⟩⟩

/-- Restriction of a `μ`-surface to an open subdomain. -/
theorem IsMuSurfaceOn.mono {g : MuEnergyDensity} {u : ℝ² → ℝ} {Ω' Ω : Set ℝ²}
    (hu : IsMuSurfaceOn g u Ω) (hsub : Ω' ⊆ Ω) (hΩ' : IsOpen Ω') :
    IsMuSurfaceOn g u Ω' :=
  ⟨hΩ', hu.contDiffOn.mono hsub, fun x hx ↦ hu.mu_pde x (hsub hx)⟩

/-- Additive shift normalization `g ↦ g - K` leaves the nonparametric `μ`-surface operator
unchanged (Remark `\ref{cor rem 1}` (i)). -/
theorem muSurfaceOp_shiftNormalize (g : MuEnergyDensity) (u : ℝ² → ℝ) (x : ℝ²) :
    muSurfaceOp g.shiftNormalize u x = muSurfaceOp g u x := by
  simp only [muSurfaceOp, MuEnergyDensity.asympXi_shiftNormalize]

/-- Additive shift normalization `g ↦ g - K` preserves `μ`-surfaces
(Remark `\ref{cor rem 1}` (i)). -/
theorem isMuSurfaceOn_shiftNormalize_iff (g : MuEnergyDensity) (u : ℝ² → ℝ) (Ω : Set ℝ²) :
    IsMuSurfaceOn g.shiftNormalize u Ω ↔ IsMuSurfaceOn g u Ω := by
  simp only [isMuSurfaceOn_iff, muSurfaceOp_shiftNormalize]

private theorem fderiv_div_const_eq {f : ℝ² → ℝ} {c : ℝ} (hc : c ≠ 0) (x : ℝ²) :
    fderiv ℝ (fun y : ℝ² ↦ f y / c) x = c⁻¹ • fderiv ℝ f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · have hmul : (fun y : ℝ² ↦ f y / c) = fun y : ℝ² ↦ c⁻¹ * f y := by
      ext y; ring
    rw [hmul, fderiv_const_mul hf]
  · have hnf : ¬ DifferentiableAt ℝ (fun y : ℝ² ↦ f y / c) x := fun hfc ↦ by
      have h' : DifferentiableAt ℝ (fun y : ℝ² ↦ f y / c * c) x := hfc.mul_const c
      have heq : (fun y : ℝ² ↦ f y / c * c) = f := by
        ext y; exact div_mul_cancel₀ _ hc
      exact hf (heq ▸ h')
    rw [fderiv_zero_of_not_differentiableAt hnf, fderiv_zero_of_not_differentiableAt hf, smul_zero]

/-- Unit-slope rescaling `g ↦ g / g'_\infty` scales the nonparametric `μ`-surface operator by
`1 / g'_\infty` (Remark `\ref{cor rem 1}` (iv)). -/
theorem muSurfaceOp_unitSlopeNormalize (g : MuEnergyDensity) (u : ℝ² → ℝ) (x : ℝ²) :
    muSurfaceOp g.unitSlopeNormalize u x =
      muSurfaceOp g u x / Classical.choose g.exists_tendsto_firstDeriv := by
  set c := Classical.choose g.exists_tendsto_firstDeriv
  have hc : c ≠ 0 := (Classical.choose_spec g.exists_tendsto_firstDeriv).1.ne'
  have hfx : (fun y : ℝ² ↦ asympXi g.unitSlopeNormalize ‖∇ u y‖ * MinimalSurface.partialX u y) =
      fun y : ℝ² ↦ (asympXi g ‖∇ u y‖ * MinimalSurface.partialX u y) / c := by
    ext y; rw [g.asympXi_unitSlopeNormalize, div_mul_eq_mul_div]
  have hfy : (fun y : ℝ² ↦ asympXi g.unitSlopeNormalize ‖∇ u y‖ * MinimalSurface.partialY u y) =
      fun y : ℝ² ↦ (asympXi g ‖∇ u y‖ * MinimalSurface.partialY u y) / c := by
    ext y; rw [g.asympXi_unitSlopeNormalize, div_mul_eq_mul_div]
  rw [muSurfaceOp, muSurfaceOp, hfx, hfy, MinimalSurface.partialX_def, MinimalSurface.partialY_def,
    MinimalSurface.partialX_def, MinimalSurface.partialY_def,
    fderiv_div_const_eq hc x, fderiv_div_const_eq hc x]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Unit-slope rescaling `g ↦ g / g'_\infty` preserves `μ`-surfaces
(Remark `\ref{cor rem 1}` (iv)). -/
theorem isMuSurfaceOn_unitSlopeNormalize_iff (g : MuEnergyDensity) (u : ℝ² → ℝ) (Ω : Set ℝ²) :
    IsMuSurfaceOn g.unitSlopeNormalize u Ω ↔ IsMuSurfaceOn g u Ω := by
  have hc : Classical.choose g.exists_tendsto_firstDeriv ≠ 0 :=
    (Classical.choose_spec g.exists_tendsto_firstDeriv).1.ne'
  simp only [isMuSurfaceOn_iff, muSurfaceOp_unitSlopeNormalize, div_eq_zero_iff, or_iff_left hc]

/-! ### Derivatives of `|∇u|` and explicit PDE expansion (`\eqref{eq 2}`) -/

/-- Expression `‖∇u(y)‖ = √(u_x(y)² + u_y(y)²)`. -/
theorem norm_gradient_eq_sqrt_partials (u : ℝ² → ℝ) (y : ℝ²) :
    ‖∇ u y‖ = √(MinimalSurface.partialX u y ^ 2 + MinimalSurface.partialY u y ^ 2) := by
  rw [← MinimalSurface.graphGradSq_def, MinimalSurface.graphGradSq_eq_norm_sq_gradient,
    Real.sqrt_sq (norm_nonneg _)]

/-- Fréchet derivative of `y ↦ ‖∇u(y)‖` at a `C²` non-critical point `∇u(x) ≠ 0`. -/
theorem hasFDerivAt_norm_gradient {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hgrad : ∇ u x ≠ 0) :
    HasFDerivAt (fun y : ℝ² ↦ ‖∇ u y‖)
      (((MinimalSurface.partialX u x * MinimalSurface.partialXX u x +
          MinimalSurface.partialY u x * MinimalSurface.partialXY u x) / ‖∇ u x‖) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        ((MinimalSurface.partialX u x * MinimalSurface.partialXY u x +
          MinimalSurface.partialY u x * MinimalSurface.partialYY u x) / ‖∇ u x‖) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have ht : 0 < ‖∇ u x‖ := norm_pos_iff.mpr hgrad
  have hsq_pos : 0 < MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2 := by
    rw [← MinimalSurface.graphGradSq_def, MinimalSurface.graphGradSq_eq_norm_sq_gradient]
    positivity
  obtain ⟨hx_diff, hy_diff⟩ := MinimalSurface.differentiableAt_partials_of_contDiffAt hu
  have h1 : HasFDerivAt (fun y : ℝ² ↦ MinimalSurface.partialX u y ^ 2 +
      MinimalSurface.partialY u y ^ 2)
      ((2 * MinimalSurface.partialX u x) • fderiv ℝ (MinimalSurface.partialX u) x +
        (2 * MinimalSurface.partialY u x) • fderiv ℝ (MinimalSurface.partialY u) x) x := by
    convert (hx_diff.hasFDerivAt.pow 2).add (hy_diff.hasFDerivAt.pow 2) using 1
    ext v
    simp only [Nat.add_one_sub_one, pow_one, add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul]
  have hsqrt : HasFDerivAt (fun y : ℝ² ↦ √(MinimalSurface.partialX u y ^ 2 +
      MinimalSurface.partialY u y ^ 2))
      ((1 / (2 * √(MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2))) •
        ((2 * MinimalSurface.partialX u x) • fderiv ℝ (MinimalSurface.partialX u) x +
          (2 * MinimalSurface.partialY u x) • fderiv ℝ (MinimalSurface.partialY u) x)) x :=
    h1.sqrt hsq_pos.ne'
  rw [show (fun y : ℝ² ↦ ‖∇ u y‖) =
      fun y : ℝ² ↦ √(MinimalSurface.partialX u y ^ 2 + MinimalSurface.partialY u y ^ 2) from
    funext (norm_gradient_eq_sqrt_partials u)]
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
  rw [MinimalSurface.fderiv_apply_eq_partials (MinimalSurface.partialX u) x v,
    MinimalSurface.fderiv_apply_eq_partials (MinimalSurface.partialY u) x v,
    ← MinimalSurface.partialXX_def, ← MinimalSurface.partialXY_def,
    MinimalSurface.partialX_partialY_eq_partialXY hu, ← MinimalSurface.partialYY_def,
    ← norm_gradient_eq_sqrt_partials]
  field_simp [ht.ne']
  ring

/-- `∂_x(|∇u|)(x) = (u_x u_{xx} + u_y u_{xy}) / |∇u|` at a `C²` point with `∇u(x) ≠ 0`. -/
theorem partialX_norm_gradient {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hgrad : ∇ u x ≠ 0) :
    MinimalSurface.partialX (fun y : ℝ² ↦ ‖∇ u y‖) x =
      (MinimalSurface.partialX u x * MinimalSurface.partialXX u x +
        MinimalSurface.partialY u x * MinimalSurface.partialXY u x) / ‖∇ u x‖ := by
  rw [MinimalSurface.partialX_def, (hasFDerivAt_norm_gradient hu hgrad).fderiv]
  simp

/-- `∂_y(|∇u|)(x) = (u_x u_{xy} + u_y u_{yy}) / |∇u|` at a `C²` point with `∇u(x) ≠ 0`. -/
theorem partialY_norm_gradient {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hgrad : ∇ u x ≠ 0) :
    MinimalSurface.partialY (fun y : ℝ² ↦ ‖∇ u y‖) x =
      (MinimalSurface.partialX u x * MinimalSurface.partialXY u x +
        MinimalSurface.partialY u x * MinimalSurface.partialYY u x) / ‖∇ u x‖ := by
  rw [MinimalSurface.partialY_def, (hasFDerivAt_norm_gradient hu hgrad).fderiv]
  simp

/-- Explicit second-order expansion `\eqref{eq 2}` at a `C²` non-critical point `∇u(x) ≠ 0`:
`div { Ξ(|∇u|) ∇u } = u_{xx} [Ξ(t) + (Ξ'(t)/t) u_x²] + u_{yy} [Ξ(t) + (Ξ'(t)/t) u_y²]
  + 2 u_{xy} u_x u_y (Ξ'(t)/t)` with `t = |∇u(x)|`. -/
theorem muSurfaceOp_eq_expanded_of_ne_zero {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) (hgrad : ∇ u x ≠ 0) :
    muSurfaceOp g u x =
      MinimalSurface.partialXX u x *
          (asympXi g ‖∇ u x‖ +
            (deriv (asympXi g) ‖∇ u x‖ / ‖∇ u x‖) * MinimalSurface.partialX u x ^ 2) +
        MinimalSurface.partialYY u x *
          (asympXi g ‖∇ u x‖ +
            (deriv (asympXi g) ‖∇ u x‖ / ‖∇ u x‖) * MinimalSurface.partialY u x ^ 2) +
        MinimalSurface.partialXY u x * MinimalSurface.partialX u x * MinimalSurface.partialY u x *
          (2 * (deriv (asympXi g) ‖∇ u x‖ / ‖∇ u x‖)) := by
  set t := ‖∇ u x‖
  have ht : 0 < t := norm_pos_iff.mpr hgrad
  have hxi_diff : DifferentiableAt ℝ (asympXi g) t :=
    ((contDiffOn_asympXi_Ioi hg).differentiableOn one_ne_zero t ht).differentiableAt
      (Ioi_mem_nhds ht)
  have hnorm_diff : DifferentiableAt ℝ (fun y : ℝ² ↦ ‖∇ u y‖) x :=
    (hasFDerivAt_norm_gradient hu hgrad).differentiableAt
  obtain ⟨hx_diff, hy_diff⟩ := MinimalSurface.differentiableAt_partials_of_contDiffAt hu
  have hcomp_hd : HasFDerivAt (fun y : ℝ² ↦ asympXi g ‖∇ u y‖)
      (deriv (asympXi g) t • fderiv ℝ (fun y : ℝ² ↦ ‖∇ u y‖) x) x := by
    simpa only [Function.comp_def] using
      HasDerivAt.comp_hasFDerivAt x hxi_diff.hasDerivAt hnorm_diff.hasFDerivAt
  have hcomp : DifferentiableAt ℝ (fun y : ℝ² ↦ asympXi g ‖∇ u y‖) x := hcomp_hd.differentiableAt
  have hcomp_deriv : fderiv ℝ (fun y : ℝ² ↦ asympXi g ‖∇ u y‖) x =
      deriv (asympXi g) t • fderiv ℝ (fun y : ℝ² ↦ ‖∇ u y‖) x := hcomp_hd.fderiv
  have hdx : MinimalSurface.partialX (fun y : ℝ² ↦ asympXi g ‖∇ u y‖ *
      MinimalSurface.partialX u y) x =
      deriv (asympXi g) t * MinimalSurface.partialX (fun y : ℝ² ↦ ‖∇ u y‖) x *
        MinimalSurface.partialX u x +
      asympXi g t * MinimalSurface.partialXX u x := by
    rw [MinimalSurface.partialX_def, fderiv_fun_mul hcomp hx_diff]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hcomp_deriv, ← MinimalSurface.partialX_def, ← MinimalSurface.partialXX_def]
    ring
  have hdy : MinimalSurface.partialY (fun y : ℝ² ↦ asympXi g ‖∇ u y‖ *
      MinimalSurface.partialY u y) x =
      deriv (asympXi g) t * MinimalSurface.partialY (fun y : ℝ² ↦ ‖∇ u y‖) x *
        MinimalSurface.partialY u x +
      asympXi g t * MinimalSurface.partialYY u x := by
    rw [MinimalSurface.partialY_def, fderiv_fun_mul hcomp hy_diff]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hcomp_deriv, ← MinimalSurface.partialY_def, ← MinimalSurface.partialYY_def]
    ring
  rw [muSurfaceOp, hdx, hdy, partialX_norm_gradient hu hgrad, partialY_norm_gradient hu hgrad]
  field_simp [ht.ne']
  ring

/-- Product rule at a zero of the second factor: if `f` is continuous at `x`, `h` has Fréchet
derivative `h'` at `x`, and `h x = 0`, then `f * h` has Fréchet derivative `f x • h'` at `x`. -/
private theorem hasFDerivAt_mul_of_continuousAt_of_eq_zero {f h : ℝ² → ℝ}
    {h' : ℝ² →L[ℝ] ℝ} {x : ℝ²} (hf : ContinuousAt f x) (hh : HasFDerivAt h h' x)
    (hh0 : h x = 0) :
    HasFDerivAt (fun y : ℝ² ↦ f y * h y) (f x • h') x := by
  have hc_shift : ContinuousAt (fun v : ℝ² ↦ f (x + v)) 0 :=
    ContinuousAt.comp (by simpa using hf) (continuous_const.add continuous_id).continuousAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hh ⊢
  have h1 : (fun v : ℝ² ↦ f (x + v) * (h (x + v) - h x - h' v)) =o[𝓝 0] (fun v : ℝ² ↦ ‖v‖) := by
    have hbdd : (fun v : ℝ² ↦ f (x + v)) =O[𝓝 0] (fun _ : ℝ² ↦ (1 : ℝ)) := hc_shift.isBigO_one ℝ
    simpa only [one_mul] using hbdd.mul_isLittleO hh.norm_right
  have h2 : (fun v : ℝ² ↦ (f (x + v) - f x) * h' v) =o[𝓝 0] (fun v : ℝ² ↦ ‖v‖) := by
    have hsub : (fun v : ℝ² ↦ f (x + v) - f x) =o[𝓝 0] (fun _ : ℝ² ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using hc_shift.sub_const (f x)
    have hlin : (fun v : ℝ² ↦ h' v) =O[𝓝 0] (fun v : ℝ² ↦ ‖v‖) := (h'.isBigO_id (𝓝 0)).norm_right
    simpa only [one_mul] using hsub.mul_isBigO hlin
  refine (Asymptotics.isLittleO_norm_right.mp (h1.add h2)).congr' ?_ EventuallyEq.rfl
  filter_upwards with v
  simp only [hh0, sub_zero, smul_apply, smul_eq_mul]
  ring

/-- At a `C²` critical point `∇u(x) = 0`, `div { Ξ(|∇u|) ∇u }(x) = g''(0) (u_{xx}(x) + u_{yy}(x))`
since `Ξ(t) → g''(0)` as `t → 0⁺` and `u_x(x) = u_y(x) = 0`. -/
theorem muSurfaceOp_eq_laplacian_of_grad_eq_zero {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hgrad : ∇ u x = 0) :
    muSurfaceOp g u x =
      secondDeriv g 0 * (MinimalSurface.partialXX u x + MinimalSurface.partialYY u x) := by
  have hux0 : MinimalSurface.partialX u x = 0 := by
    rw [MinimalSurface.partialX_eq_gradient, hgrad]; simp
  have huy0 : MinimalSurface.partialY u x = 0 := by
    rw [MinimalSurface.partialY_eq_gradient, hgrad]; simp
  obtain ⟨hx_diff, hy_diff⟩ := MinimalSurface.differentiableAt_partials_of_contDiffAt hu
  have hcont_xi : ContinuousAt (fun y : ℝ² ↦ asympXi g ‖∇ u y‖) x := by
    have hgrad_cont : ContinuousAt (∇ u) x := by
      rw [show ∇ u = fun y ↦ WithLp.toLp 2 ![MinimalSurface.partialX u y,
        MinimalSurface.partialY u y] from funext (MinimalSurface.gradient_eq_partials u)]
      have h1 := hx_diff.continuousAt
      have h2 := hy_diff.continuousAt
      fun_prop
    have hnorm_cont : ContinuousAt (fun y : ℝ² ↦ ‖∇ u y‖) x := hgrad_cont.norm
    have hwithin : ContinuousWithinAt (asympXi g) (Ici 0) ‖∇ u x‖ :=
      continuousOn_asympXi hg hg'0 ‖∇ u x‖ (norm_nonneg _)
    exact hwithin.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnorm_cont
        (Eventually.of_forall fun _ ↦ norm_nonneg _))
  have hdx := hasFDerivAt_mul_of_continuousAt_of_eq_zero hcont_xi hx_diff.hasFDerivAt hux0
  have hdy := hasFDerivAt_mul_of_continuousAt_of_eq_zero hcont_xi hy_diff.hasFDerivAt huy0
  rw [muSurfaceOp, MinimalSurface.partialX_def, hdx.fderiv, MinimalSurface.partialY_def, hdy.fderiv]
  simp only [smul_apply, smul_eq_mul, ← MinimalSurface.partialX_def,
    ← MinimalSurface.partialXX_def, ← MinimalSurface.partialY_def, ← MinimalSurface.partialYY_def,
    hgrad, norm_zero, asympXi_zero]
  ring

/-! ### Minimal surface equivalence (`Example \ref{eq example 1}`) and graph witnesses -/

/-- For `g = g_{\min}`, `div { Ξ_{\min}(|∇u|) ∇u }(x) = ℳ(u)(x) / (1 + |∇u(x)|²)^(3/2)` at every
`C²` point `x` (Example `\ref{eq example 1}`). -/
theorem muSurfaceOp_gMin_eq_minimalGraphOp_div {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) :
    muSurfaceOp gMin u x =
      MinimalSurface.minimalGraphOp u x / (1 + MinimalSurface.graphGradSq u x) ^ ((3 : ℝ) / 2) := by
  by_cases hgrad : ∇ u x = 0
  · have hux0 : MinimalSurface.partialX u x = 0 := by
      rw [MinimalSurface.partialX_eq_gradient, hgrad]; simp
    have huy0 : MinimalSurface.partialY u x = 0 := by
      rw [MinimalSurface.partialY_eq_gradient, hgrad]; simp
    have hxi0 : secondDeriv gMin 0 = 1 := by
      simpa [asympXi_zero] using asympXi_gMin (le_rfl : (0 : ℝ) ≤ 0)
    rw [muSurfaceOp_eq_laplacian_of_grad_eq_zero gMin.contDiffOn gMin.firstDeriv_zero hu hgrad,
      hxi0, MinimalSurface.minimalGraphOp_def, MinimalSurface.graphGradSq_def, hux0, huy0]
    norm_num
  · set t := ‖∇ u x‖
    have ht : 0 < t := norm_pos_iff.mpr hgrad
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hsq : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
    have hxi_eq : asympXi gMin =ᶠ[𝓝 t] fun s : ℝ ↦ (√(1 + s ^ 2))⁻¹ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
        rw [asympXi_gMin hs.le, one_div]
    have hxi'_hd : HasDerivAt (fun s : ℝ ↦ (√(1 + s ^ 2))⁻¹)
        (-((↑(2 : ℕ) * t ^ (2 - 1)) / (2 * √(1 + t ^ 2))) / √(1 + t ^ 2) ^ 2) t :=
      (((hasDerivAt_pow 2 t).const_add 1).sqrt hpos.ne').inv hsq
    have hxi'_val : deriv (asympXi gMin) t / t = -1 / √(1 + t ^ 2) ^ 3 := by
      rw [hxi_eq.deriv_eq, hxi'_hd.deriv]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [ht.ne', hsq]
    have hgsq : MinimalSurface.graphGradSq u x = t ^ 2 :=
      MinimalSurface.graphGradSq_eq_norm_sq_gradient u x
    have hrpow : (1 + MinimalSurface.graphGradSq u x) ^ ((3 : ℝ) / 2) = √(1 + t ^ 2) ^ 3 := by
      rw [hgsq, ← Real.rpow_natCast √(1 + t ^ 2) 3, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
      norm_num
    rw [muSurfaceOp_eq_expanded_of_ne_zero gMin.contDiffOn hu hgrad, asympXi_gMin ht.le,
      hxi'_val, MinimalSurface.minimalGraphOp_def, hrpow]
    have ht2 : MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2 = t ^ 2 := by
      rw [← MinimalSurface.graphGradSq_def, hgsq]
    field_simp [hsq]
    rw [hsq2, ← ht2]
    ring

/-- Example `\ref{eq example 1}`: for `g = g_{\min}`, `u` is a `μ`-surface on `Ω` if and only
if `u` is a classical minimal graph (`MinimalSurface.IsMinimalGraphOn u Ω`). -/
theorem isMuSurfaceOn_gMin_iff_isMinimalGraphOn (u : ℝ² → ℝ) (Ω : Set ℝ²) :
    IsMuSurfaceOn gMin u Ω ↔ MinimalSurface.IsMinimalGraphOn u Ω := by
  rw [isMuSurfaceOn_iff, MinimalSurface.isMinimalGraphOn_iff]
  refine and_congr_right fun hΩ ↦ and_congr_right fun hc ↦ forall₂_congr fun x hx ↦ ?_
  have hden : (1 + MinimalSurface.graphGradSq u x) ^ ((3 : ℝ) / 2) ≠ 0 := by
    have : 0 < 1 + MinimalSurface.graphGradSq u x := by
      linarith [MinimalSurface.graphGradSq_nonneg u x]
    exact (Real.rpow_pos_of_pos this _).ne'
  rw [muSurfaceOp_gMin_eq_minimalGraphOp_div (hc.contDiffAt (hΩ.mem_nhds hx)), div_eq_zero_iff,
    or_iff_left hden]

/-- Example `\ref{ex example 3}` ($\mu = 3$): for `ĝ_3`, `div { Ξ_{ĝ_3}(|∇u|) ∇u }(x)`
coincides with `div { Ξ_{\min}(|∇u|) ∇u }(x)` at every point `x ∈ ℝ²`. -/
theorem muSurfaceOp_gHatMu_three_eq_gMin (u : ℝ² → ℝ) (x : ℝ²) :
    muSurfaceOp (gHatMu 3 (by norm_num)) u x = muSurfaceOp gMin u x := by
  have hfx : (fun y : ℝ² ↦ asympXi (gHatMu 3 (by norm_num)) ‖∇ u y‖ *
      MinimalSurface.partialX u y) =
      fun y : ℝ² ↦ asympXi gMin ‖∇ u y‖ * MinimalSurface.partialX u y := by
    ext y; rw [asympXi_gHatMu_three (norm_nonneg _)]
  have hfy : (fun y : ℝ² ↦ asympXi (gHatMu 3 (by norm_num)) ‖∇ u y‖ *
      MinimalSurface.partialY u y) =
      fun y : ℝ² ↦ asympXi gMin ‖∇ u y‖ * MinimalSurface.partialY u y := by
    ext y; rw [asympXi_gHatMu_three (norm_nonneg _)]
  rw [muSurfaceOp, hfx, hfy, ← muSurfaceOp]

/-- Example `\ref{ex example 3}` ($\mu = 3$): `u` is a `ĝ_3`-surface on `Ω` if and only if
`u` is a classical minimal graph (`MinimalSurface.IsMinimalGraphOn u Ω`). -/
theorem isMuSurfaceOn_gHatMu_three_iff_isMinimalGraphOn (u : ℝ² → ℝ) (Ω : Set ℝ²) :
    IsMuSurfaceOn (gHatMu 3 (by norm_num)) u Ω ↔ MinimalSurface.IsMinimalGraphOn u Ω := by
  rw [← isMuSurfaceOn_gMin_iff_isMinimalGraphOn, isMuSurfaceOn_iff, isMuSurfaceOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [muSurfaceOp_gHatMu_three_eq_gMin]

/-- Every affine function `x ↦ a x₀ + b x₁ + c` is a `μ`-surface for every `g : MuEnergyDensity`
on every open set `Ω ⊆ ℝ²`. -/
theorem isMuSurfaceOn_affine (g : MuEnergyDensity) (a b c : ℝ) (Ω : Set ℝ²) (hΩ : IsOpen Ω) :
    IsMuSurfaceOn g (fun x : ℝ² ↦ a * x 0 + b * x 1 + c) Ω where
  isOpen_domain := hΩ
  contDiffOn :=
    (((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).add
      contDiff_const).contDiffOn
  mu_pde x _ := by
    have hgrad_const : ∀ y : ℝ², ∇ (fun z : ℝ² ↦ a * z 0 + b * z 1 + c) y =
        WithLp.toLp 2 ![a, b] := fun y ↦ by
      rw [MinimalSurface.gradient_eq_partials, MinimalSurface.partialX_affine,
        MinimalSurface.partialY_affine]
    have hfx : (fun y : ℝ² ↦ asympXi g ‖∇ (fun z : ℝ² ↦ a * z 0 + b * z 1 + c) y‖ *
        MinimalSurface.partialX (fun z : ℝ² ↦ a * z 0 + b * z 1 + c) y) =
        fun _ : ℝ² ↦ asympXi g ‖WithLp.toLp (p := 2) ![a, b]‖ * a := by
      ext y; rw [hgrad_const, MinimalSurface.partialX_affine]
    have hfy : (fun y : ℝ² ↦ asympXi g ‖∇ (fun z : ℝ² ↦ a * z 0 + b * z 1 + c) y‖ *
        MinimalSurface.partialY (fun z : ℝ² ↦ a * z 0 + b * z 1 + c) y) =
        fun _ : ℝ² ↦ asympXi g ‖WithLp.toLp (p := 2) ![a, b]‖ * b := by
      ext y; rw [hgrad_const, MinimalSurface.partialY_affine]
    rw [muSurfaceOp, hfx, hfy, MinimalSurface.partialX_const, MinimalSurface.partialY_const,
      add_zero]

/-- Scherk's minimal surface `TauCeti.scherkSurfaceFun` is a `g_{\min}`-surface on
`TauCeti.scherkSquare`. -/
theorem isMuSurfaceOn_gMin_scherkSurfaceFun :
    IsMuSurfaceOn gMin TauCeti.scherkSurfaceFun TauCeti.scherkSquare :=
  (isMuSurfaceOn_gMin_iff_isMinimalGraphOn _ _).mpr MinimalSurface.isMinimalGraphOn_scherkSurfaceFun

end Papers.arxiv_2102_08714
