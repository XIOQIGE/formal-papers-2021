module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Matt Hohertz, "An extension of the Geometric Modulus Principle to holomorphic and harmonic
functions", arXiv:2102.07842 (GeoMod-2021Mar.tex), https://arxiv.org/abs/2102.07842.
Original paper copyright (c) 2021 Matt Hohertz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2102_07842.Exponential
public import Papers.arxiv_2102_07842.Holomorphic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Geometric Modulus Principle for Harmonic Functions

Formalization of the Geometric Modulus Principle for harmonic functions (`arXiv:2102.07842`,
`GeoMod-2021Mar.tex`, Section 2), together with its intrinsic formulation for
`InnerProductSpace.HarmonicOnNhd` and a boundary-ray level-line witness.

If `u : ℂ → ℝ` agrees locally near `z₀` with `z ↦ (f z).re` for a non-locally-constant holomorphic
function `f : ℂ → ℂ`, let `g := fun z ↦ Complex.exp (f z)`. Then `g z₀ ≠ 0`, `g` shares the order
`k = firstNonzeroDerivOrder f z₀ ≥ 1` of first nonvanishing positive-order derivative at `z₀`, and
`\overline{g(z₀)} g^{(k)}(z₀) = ‖g z₀‖² · f^{(k)}(z₀)`. Dropping the positive real factor
`‖g z₀‖²` preserves the polar angle `β` of `f^{(k)}(z₀)`, so the open ascent sectors of `u` at
`z₀` are determined by `cos(β + k θ) > 0` and the open descent sectors by `cos(β + k θ) < 0`,
while both cones `realAscentCone u z₀` and `realDescentCone u z₀` are nonempty and every ray
satisfies an ascent/descent/local-constancy trichotomy. Combining this with the identity principle
and Mathlib's local holomorphic conjugate lift (`HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`,
`HarmonicAt.analyticAt`) extends the nonemptiness of both cones to every nonconstant function
satisfying `InnerProductSpace.HarmonicOnNhd u Ω` on a connected open set `Ω ⊆ ℂ`.

## Main declarations

- **Local germ Geometric Modulus Principle for `u =ᶠ[nhds z₀] Re ∘ f`**:
  - `Papers.arxiv_2102_07842.isRealAscentArg_of_inAscentSector_of_eventuallyEq`,
  - `Papers.arxiv_2102_07842.isRealDescentArg_of_inDescentSector_of_eventuallyEq`,
  - `Papers.arxiv_2102_07842.nonempty_realAscentCone_of_eventuallyEq`,
  - `Papers.arxiv_2102_07842.nonempty_realDescentCone_of_eventuallyEq`, and
`Papers.arxiv_2102_07842.isRealAscentArg_or_isRealDescentArg_or_eventually_eq_of_eventuallyEq`.
- **Holomorphic identity-principle bridge and open domain theorems**:
  - `Papers.arxiv_2102_07842.not_eventuallyConst_of_differentiableOn`,
  - `Papers.arxiv_2102_07842.one_le_firstNonzeroDerivOrder_of_differentiableOn`,
  - `Papers.arxiv_2102_07842.isRealAscentArg_of_inAscentSector`,
  - `Papers.arxiv_2102_07842.isRealDescentArg_of_inDescentSector`,
  - `Papers.arxiv_2102_07842.harmonic_geometric_modulus_principle`, and
`Papers.arxiv_2102_07842.harmonic_geometric_modulus_principle_of_exists_iteratedDeriv_ne_zero`.
- **Intrinsic `InnerProductSpace.HarmonicOnNhd` local holomorphic lift and nonemptiness**:
  - `Papers.arxiv_2102_07842.not_eventuallyConst_of_harmonicOnNhd`,
  - `Papers.arxiv_2102_07842.exists_holomorphic_ball_re_eq_of_harmonicOnNhd`,
  - `Papers.arxiv_2102_07842.nonempty_realAscentCone_of_harmonicOnNhd`,
  - `Papers.arxiv_2102_07842.nonempty_realDescentCone_of_harmonicOnNhd`.
- **Boundary-ray level-line witness (`f(z) = I * z`, `u(z) = -z.im` at `z₀ = 0`)**:
  - `Papers.arxiv_2102_07842.realAscentCone_neg_im_zero`,
  - `Papers.arxiv_2102_07842.realDescentCone_neg_im_zero`,
  - `Papers.arxiv_2102_07842.not_isRealAscentArg_or_descentArg_neg_im_zero`.

## Source correspondence

- `GeoMod-2021Mar.tex` (`arXiv:2102.07842`, Section 2):
  - `` and `` (lines 174–188):
    - `Papers.arxiv_2102_07842.isRealAscentArg_of_inAscentSector`,
    - `Papers.arxiv_2102_07842.isRealDescentArg_of_inDescentSector`,
    - `Papers.arxiv_2102_07842.harmonic_geometric_modulus_principle`,
`Papers.arxiv_2102_07842.harmonic_geometric_modulus_principle_of_exists_iteratedDeriv_ne_zero`,
    - `Papers.arxiv_2102_07842.nonempty_realAscentCone_of_harmonicOnNhd`,
    - `Papers.arxiv_2102_07842.nonempty_realDescentCone_of_harmonicOnNhd`,
    - `Papers.arxiv_2102_07842.not_isRealAscentArg_or_descentArg_neg_im_zero`.

## Formalization Notes

In `GeoMod-2021Mar.tex` (`arXiv:2102.07842`), ``
(lines 174–179) states that `C_a(u, z_0)` and `C_d(u, z_0)` partition the unit circle into `2k`
alternating sectors of angle `π / k`, while describing the open interiors of those sectors as
arguments of ascent and descent. If "partition" is read as covering all of `[0, 2π)` including the
`2k` boundary rays between adjacent open sectors, that full coverage does not hold in general: for
the nonconstant harmonic function `u(z) = -z.im = (I * z).re` on `Ω = Set.univ` at `z₀ = 0`
(`k = 1`, `f'(0) = I = 1 · e^{i π / 2}`), the open cones are `realAscentCone u 0 = (π, 2π)` and
`realDescentCone u 0 = (0, π)` (`Papers.arxiv_2102_07842.realAscentCone_neg_im_zero`,
`Papers.arxiv_2102_07842.realDescentCone_neg_im_zero`), whereas the boundary angle `θ = 0` lies on
the level line `{z | u z = u 0}` (`u (0 + t e^{i · 0}) = u 0` for all `t ∈ ℝ`) and belongs to
neither cone (`Papers.arxiv_2102_07842.not_isRealAscentArg_or_descentArg_neg_im_zero`). The
open-sector inclusions, disjointness, and nonemptiness of both cones hold unconditionally, and
every ray satisfies the sharp trichotomy (ascent, descent, or local radial constancy) packaged in
`Papers.arxiv_2102_07842.harmonic_geometric_modulus_principle`.
-/

@[expose] public section

namespace Papers.arxiv_2102_07842

open Complex

/-! ### Private exponential-composition helpers -/

private lemma exp_comp_eventually_differentiableAt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z) :
    ∀ᶠ z in nhds z₀, DifferentiableAt ℂ (fun w ↦ Complex.exp (f w)) z :=
  hf_holo.mono fun z hz ↦ (Complex.differentiableAt_exp.comp z hz)

private lemma exp_comp_not_eventuallyConst {f : ℂ → ℂ} {z₀ : ℂ}
    (hf_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z)
    (hf_nc : ¬ (f =ᶠ[nhds z₀] fun _ ↦ f z₀)) :
    ¬ ((fun z ↦ Complex.exp (f z)) =ᶠ[nhds z₀] fun _ ↦ Complex.exp (f z₀)) := by
  have hf_ex := (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hf_holo).mpr hf_nc
  have hg_ex := (exists_iteratedDeriv_exp_comp_ne_zero_iff hf_holo).mpr hf_ex
  exact (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst
    (exp_comp_eventually_differentiableAt hf_holo)).mp hg_ex

private lemma polar_exp_comp_firstNonzeroDerivOrder {f : ℂ → ℂ} {z₀ : ℂ} {s β : ℝ}
    (hf_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z)
    (hf_nc : ¬ (f =ᶠ[nhds z₀] fun _ ↦ f z₀))
    (hpolar : (s : ℂ) * Complex.exp ((β : ℂ) * Complex.I) =
      iteratedDeriv (firstNonzeroDerivOrder f z₀) f z₀) :
    (↑(‖Complex.exp (f z₀)‖ ^ 2 * s) : ℂ) * Complex.exp ((β : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.exp (f z₀)) *
        iteratedDeriv (firstNonzeroDerivOrder (fun z ↦ Complex.exp (f z)) z₀)
          (fun z ↦ Complex.exp (f z)) z₀ := by
  have hf_ex := (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hf_holo).mpr hf_nc
  rw [firstNonzeroDerivOrder_exp_comp hf_holo hf_ex,
    iteratedDeriv_firstNonzeroDerivOrder_exp_comp hf_holo hf_ex, ← mul_assoc,
    Complex.conj_mul', ← hpolar]
  push_cast
  ring

private lemma eventually_differentiableAt_of_isOpen {Ω : Set ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hz₀ : z₀ ∈ Ω) (hf : DifferentiableOn ℂ f Ω) :
    ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z :=
  (hΩ_open.eventually_mem hz₀).mono fun _ hz ↦ hf.differentiableAt (hΩ_open.mem_nhds hz)

/-! ### 1. Local germ Geometric Modulus Principle for `u =ᶠ[nhds z₀] Re ∘ f` -/

/-- Local germ ascent-sector theorem: if `u` agrees near `z₀` with `z ↦ (f z).re`, where `f` is
holomorphic near `z₀` and not locally constant at `z₀`, and `s e^{i β} = f^{(k)}(z₀)` with
`0 ≤ s` and `k = firstNonzeroDerivOrder f z₀`, then every angle `θ` in an open ascent sector
`InAscentSector β k θ` is an argument of real ascent of `u` at `z₀`. -/
theorem isRealAscentArg_of_inAscentSector_of_eventuallyEq
    {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {θ s β : ℝ}
    (hf_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z)
    (hf_nc : ¬ (f =ᶠ[nhds z₀] fun _ ↦ f z₀))
    (huf : u =ᶠ[nhds z₀] fun z ↦ (f z).re)
    (hs : 0 ≤ s)
    (hpolar : (s : ℂ) * Complex.exp ((β : ℂ) * Complex.I) =
      iteratedDeriv (firstNonzeroDerivOrder f z₀) f z₀)
    (hsec : InAscentSector β (firstNonzeroDerivOrder f z₀) θ) :
    IsRealAscentArg u z₀ θ := by
  have hf_ex := (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hf_holo).mpr hf_nc
  have hk_eq := firstNonzeroDerivOrder_exp_comp hf_holo hf_ex
  rw [isRealAscentArg_iff_isModulusAscentArg_exp_of_eventuallyEq huf]
  exact isModulusAscentArg_of_inAscentSector
    (exp_comp_eventually_differentiableAt hf_holo)
    (exp_comp_not_eventuallyConst hf_holo hf_nc)
    (Complex.exp_ne_zero (f z₀))
    (mul_nonneg (sq_nonneg _) hs)
    (polar_exp_comp_firstNonzeroDerivOrder hf_holo hf_nc hpolar)
    (hk_eq ▸ hsec)

/-- Local germ descent-sector theorem: if `u` agrees near `z₀` with `z ↦ (f z).re`, where `f` is
holomorphic near `z₀` and not locally constant at `z₀`, and `s e^{i β} = f^{(k)}(z₀)` with
`0 ≤ s` and `k = firstNonzeroDerivOrder f z₀`, then every angle `θ` in an open descent sector
`InDescentSector β k θ` is an argument of real descent of `u` at `z₀`. -/
theorem isRealDescentArg_of_inDescentSector_of_eventuallyEq
    {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {θ s β : ℝ}
    (hf_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z)
    (hf_nc : ¬ (f =ᶠ[nhds z₀] fun _ ↦ f z₀))
    (huf : u =ᶠ[nhds z₀] fun z ↦ (f z).re)
    (hs : 0 ≤ s)
    (hpolar : (s : ℂ) * Complex.exp ((β : ℂ) * Complex.I) =
      iteratedDeriv (firstNonzeroDerivOrder f z₀) f z₀)
    (hsec : InDescentSector β (firstNonzeroDerivOrder f z₀) θ) :
    IsRealDescentArg u z₀ θ := by
  have hf_ex := (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hf_holo).mpr hf_nc
  have hk_eq := firstNonzeroDerivOrder_exp_comp hf_holo hf_ex
  rw [isRealDescentArg_iff_isModulusDescentArg_exp_of_eventuallyEq huf]
  exact isModulusDescentArg_of_inDescentSector
    (exp_comp_eventually_differentiableAt hf_holo)
    (exp_comp_not_eventuallyConst hf_holo hf_nc)
    (Complex.exp_ne_zero (f z₀))
    (mul_nonneg (sq_nonneg _) hs)
    (polar_exp_comp_firstNonzeroDerivOrder hf_holo hf_nc hpolar)
    (hk_eq ▸ hsec)

/-- Sharp local germ radial trichotomy: if `u` agrees near `z₀` with `z ↦ (f z).re` for a function
`f` holomorphic near `z₀`, then along every ray `θ`, either `θ` is an argument of real ascent of
`u` at `z₀`, `θ` is an argument of real descent of `u` at `z₀`, or
`u (z₀ + t e^{i θ}) = u z₀` for all sufficiently small `t > 0`. -/
theorem isRealAscentArg_or_isRealDescentArg_or_eventually_eq_of_eventuallyEq
    {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (hf_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z)
    (huf : u =ᶠ[nhds z₀] fun z ↦ (f z).re) :
    IsRealAscentArg u z₀ θ ∨ IsRealDescentArg u z₀ θ ∨
      ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        u (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) = u z₀ := by
  rcases isModulusAscentArg_or_isModulusDescentArg_or_eventually_norm_eq
      (exp_comp_eventually_differentiableAt hf_holo) with ha | hd | heq
  · exact Or.inl ((isRealAscentArg_iff_isModulusAscentArg_exp_of_eventuallyEq huf).mpr ha)
  · exact Or.inr (Or.inl
      ((isRealDescentArg_iff_isModulusDescentArg_exp_of_eventuallyEq huf).mpr hd))
  · exact Or.inr (Or.inr ((exists_ray_eq_iff_norm_exp_eq_of_eventuallyEq huf).mpr heq))

/-- If `u` agrees near `z₀` with `z ↦ (f z).re`, where `f` is holomorphic near `z₀` and not
locally constant at `z₀`, then `realAscentCone u z₀` is nonempty. -/
theorem nonempty_realAscentCone_of_eventuallyEq
    {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hf_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z)
    (hf_nc : ¬ (f =ᶠ[nhds z₀] fun _ ↦ f z₀))
    (huf : u =ᶠ[nhds z₀] fun z ↦ (f z).re) :
    (realAscentCone u z₀).Nonempty := by
  rw [realAscentCone_eq_modulusAscentCone_exp_of_eventuallyEq huf]
  exact nonempty_modulusAscentCone_of_not_eventuallyConst
    (exp_comp_eventually_differentiableAt hf_holo)
    (exp_comp_not_eventuallyConst hf_holo hf_nc)

/-- If `u` agrees near `z₀` with `z ↦ (f z).re`, where `f` is holomorphic near `z₀` and not
locally constant at `z₀`, then `realDescentCone u z₀` is nonempty. -/
theorem nonempty_realDescentCone_of_eventuallyEq
    {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hf_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z)
    (hf_nc : ¬ (f =ᶠ[nhds z₀] fun _ ↦ f z₀))
    (huf : u =ᶠ[nhds z₀] fun z ↦ (f z).re) :
    (realDescentCone u z₀).Nonempty := by
  rw [realDescentCone_eq_modulusDescentCone_exp_of_eventuallyEq huf]
  exact nonempty_modulusDescentCone_of_ne_zero
    (exp_comp_eventually_differentiableAt hf_holo)
    (exp_comp_not_eventuallyConst hf_holo hf_nc)
    (Complex.exp_ne_zero (f z₀))

/-! ### 2. Identity-principle bridge and Geometric Modulus Principle on open connected domains -/

/-- By the complex identity principle, a holomorphic function `f` on an open connected set
`Ω ⊆ ℂ` that takes a value distinct from `f z₀` somewhere on `Ω` is not locally constant at
`z₀ ∈ Ω`. -/
theorem not_eventuallyConst_of_differentiableOn
    {Ω : Set ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hz₀ : z₀ ∈ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hf_nc : ∃ z ∈ Ω, f z ≠ f z₀) :
    ¬ (f =ᶠ[nhds z₀] fun _ ↦ f z₀) := by
  intro hev
  have han_f : AnalyticOnNhd ℂ f Ω := hf.analyticOnNhd hΩ_open
  have han_c : AnalyticOnNhd ℂ (fun _ : ℂ ↦ f z₀) Ω := fun _ _ ↦ analyticAt_const
  have heq : Set.EqOn f (fun _ ↦ f z₀) Ω :=
    han_f.eqOn_of_preconnected_of_eventuallyEq han_c hΩ_conn.isPreconnected hz₀ hev
  obtain ⟨z, hz, hne⟩ := hf_nc
  exact hne (heq hz)

/-- A nonconstant holomorphic function `f` on an open connected set `Ω ⊆ ℂ` has
`1 ≤ firstNonzeroDerivOrder f z₀` at every `z₀ ∈ Ω`. -/
theorem one_le_firstNonzeroDerivOrder_of_differentiableOn
    {Ω : Set ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hz₀ : z₀ ∈ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hf_nc : ∃ z ∈ Ω, f z ≠ f z₀) :
    1 ≤ firstNonzeroDerivOrder f z₀ := by
  have hf_holo := eventually_differentiableAt_of_isOpen hΩ_open hz₀ hf
  have hf_nev := not_eventuallyConst_of_differentiableOn hΩ_open hΩ_conn hz₀ hf hf_nc
  exact one_le_firstNonzeroDerivOrder
    ((exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hf_holo).mpr hf_nev)

/-- On an open connected set `Ω ⊆ ℂ`, if `u = Re f` on `Ω` for a nonconstant holomorphic function
`f`, `0 ≤ s`, and `s e^{i β} = f^{(k)}(z₀)` at `k = firstNonzeroDerivOrder f z₀`, then every angle
`θ` in an open ascent sector `InAscentSector β k θ` is an argument of real ascent of `u` at
`z₀`. -/
theorem isRealAscentArg_of_inAscentSector
    {Ω : Set ℂ} {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {θ s β : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hz₀ : z₀ ∈ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hf_nc : ∃ z ∈ Ω, f z ≠ f z₀)
    (huf : Set.EqOn u (fun z ↦ (f z).re) Ω)
    (hs : 0 ≤ s)
    (hpolar : (s : ℂ) * Complex.exp ((β : ℂ) * Complex.I) =
      iteratedDeriv (firstNonzeroDerivOrder f z₀) f z₀)
    (hsec : InAscentSector β (firstNonzeroDerivOrder f z₀) θ) :
    IsRealAscentArg u z₀ θ :=
  isRealAscentArg_of_inAscentSector_of_eventuallyEq
    (eventually_differentiableAt_of_isOpen hΩ_open hz₀ hf)
    (not_eventuallyConst_of_differentiableOn hΩ_open hΩ_conn hz₀ hf hf_nc)
    (huf.eventuallyEq_of_mem (hΩ_open.mem_nhds hz₀)) hs hpolar hsec

/-- On an open connected set `Ω ⊆ ℂ`, if `u = Re f` on `Ω` for a nonconstant holomorphic function
`f`, `0 ≤ s`, and `s e^{i β} = f^{(k)}(z₀)` at `k = firstNonzeroDerivOrder f z₀`, then every angle
`θ` in an open descent sector `InDescentSector β k θ` is an argument of real descent of `u` at
`z₀`. -/
theorem isRealDescentArg_of_inDescentSector
    {Ω : Set ℂ} {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {θ s β : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hz₀ : z₀ ∈ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hf_nc : ∃ z ∈ Ω, f z ≠ f z₀)
    (huf : Set.EqOn u (fun z ↦ (f z).re) Ω)
    (hs : 0 ≤ s)
    (hpolar : (s : ℂ) * Complex.exp ((β : ℂ) * Complex.I) =
      iteratedDeriv (firstNonzeroDerivOrder f z₀) f z₀)
    (hsec : InDescentSector β (firstNonzeroDerivOrder f z₀) θ) :
    IsRealDescentArg u z₀ θ :=
  isRealDescentArg_of_inDescentSector_of_eventuallyEq
    (eventually_differentiableAt_of_isOpen hΩ_open hz₀ hf)
    (not_eventuallyConst_of_differentiableOn hΩ_open hΩ_conn hz₀ hf hf_nc)
    (huf.eventuallyEq_of_mem (hΩ_open.mem_nhds hz₀)) hs hpolar hsec

/-- **Geometric Modulus Principle for harmonic functions** (domain formulation): if `Ω ⊆ ℂ` is open
and connected, `z₀ ∈ Ω`, `f` is holomorphic and nonconstant on `Ω`, and `u` agrees with
`z ↦ (f z).re` on `Ω`, then:
1. `1 ≤ firstNonzeroDerivOrder f z₀`;
2. for any polar representation `s e^{i β} = f^{(k)}(z₀)` (`0 ≤ s`,
   `k = firstNonzeroDerivOrder f z₀`), every angle in an open ascent sector
   `InAscentSector β k θ` is an argument of ascent of `u` at `z₀`, and every angle in an open
   descent sector `InDescentSector β k θ` is an argument of descent of `u` at `z₀`;
3. `realAscentCone u z₀` and `realDescentCone u z₀` are disjoint and both nonempty;
4. every ray angle `θ : ℝ` is an argument of ascent, an argument of descent, or satisfies
   `u (z₀ + t e^{i θ}) = u z₀` for all sufficiently small `t > 0`. -/
theorem harmonic_geometric_modulus_principle
    {Ω : Set ℂ} {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hz₀ : z₀ ∈ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hf_nc : ∃ z ∈ Ω, f z ≠ f z₀)
    (huf : Set.EqOn u (fun z ↦ (f z).re) Ω) :
    1 ≤ firstNonzeroDerivOrder f z₀ ∧
      (∀ {s β : ℝ}, 0 ≤ s →
        (s : ℂ) * Complex.exp ((β : ℂ) * Complex.I) =
          iteratedDeriv (firstNonzeroDerivOrder f z₀) f z₀ →
        (∀ θ : ℝ, InAscentSector β (firstNonzeroDerivOrder f z₀) θ → IsRealAscentArg u z₀ θ) ∧
        (∀ θ : ℝ, InDescentSector β (firstNonzeroDerivOrder f z₀) θ → IsRealDescentArg u z₀ θ)) ∧
      Disjoint (realAscentCone u z₀) (realDescentCone u z₀) ∧
      (realAscentCone u z₀).Nonempty ∧
      (realDescentCone u z₀).Nonempty ∧
      (∀ θ : ℝ, IsRealAscentArg u z₀ θ ∨ IsRealDescentArg u z₀ θ ∨
        ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
          u (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) = u z₀) := by
  have hf_holo := eventually_differentiableAt_of_isOpen hΩ_open hz₀ hf
  have hf_nev := not_eventuallyConst_of_differentiableOn hΩ_open hΩ_conn hz₀ hf hf_nc
  have huf_nhds := huf.eventuallyEq_of_mem (hΩ_open.mem_nhds hz₀)
  refine ⟨one_le_firstNonzeroDerivOrder_of_differentiableOn hΩ_open hΩ_conn hz₀ hf hf_nc, ?_,
    disjoint_realAscentCone_realDescentCone u z₀,
    nonempty_realAscentCone_of_eventuallyEq hf_holo hf_nev huf_nhds,
    nonempty_realDescentCone_of_eventuallyEq hf_holo hf_nev huf_nhds,
    fun _ ↦ isRealAscentArg_or_isRealDescentArg_or_eventually_eq_of_eventuallyEq hf_holo huf_nhds⟩
  intro s β hs hpolar
  exact ⟨fun _ ↦ isRealAscentArg_of_inAscentSector_of_eventuallyEq
      hf_holo hf_nev huf_nhds hs hpolar,
    fun _ ↦ isRealDescentArg_of_inDescentSector_of_eventuallyEq
      hf_holo hf_nev huf_nhds hs hpolar⟩

/-- **Geometric Modulus Principle for harmonic functions** (derivative-order formulation): if
`Ω ⊆ ℂ` is open, `z₀ ∈ Ω`, `f` is holomorphic on `Ω` with at least one nonvanishing derivative of
order `≥ 1` at `z₀`, and `u` agrees with `z ↦ (f z).re` on `Ω`, then:
1. `1 ≤ firstNonzeroDerivOrder f z₀`;
2. for any polar representation `s e^{i β} = f^{(k)}(z₀)` (`0 ≤ s`,
   `k = firstNonzeroDerivOrder f z₀`), every angle in an open ascent sector
   `InAscentSector β k θ` is an argument of ascent of `u` at `z₀`, and every angle in an open
   descent sector `InDescentSector β k θ` is an argument of descent of `u` at `z₀`;
3. `realAscentCone u z₀` and `realDescentCone u z₀` are disjoint and both nonempty;
4. every ray angle `θ : ℝ` is an argument of ascent, an argument of descent, or satisfies
   `u (z₀ + t e^{i θ}) = u z₀` for all sufficiently small `t > 0`. -/
theorem harmonic_geometric_modulus_principle_of_exists_iteratedDeriv_ne_zero
    {Ω : Set ℂ} {u : ℂ → ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hz₀ : z₀ ∈ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hnc : ∃ ℓ ≥ 1, iteratedDeriv ℓ f z₀ ≠ 0)
    (huf : Set.EqOn u (fun z ↦ (f z).re) Ω) :
    1 ≤ firstNonzeroDerivOrder f z₀ ∧
      (∀ {s β : ℝ}, 0 ≤ s →
        (s : ℂ) * Complex.exp ((β : ℂ) * Complex.I) =
          iteratedDeriv (firstNonzeroDerivOrder f z₀) f z₀ →
        (∀ θ : ℝ, InAscentSector β (firstNonzeroDerivOrder f z₀) θ → IsRealAscentArg u z₀ θ) ∧
        (∀ θ : ℝ, InDescentSector β (firstNonzeroDerivOrder f z₀) θ → IsRealDescentArg u z₀ θ)) ∧
      Disjoint (realAscentCone u z₀) (realDescentCone u z₀) ∧
      (realAscentCone u z₀).Nonempty ∧
      (realDescentCone u z₀).Nonempty ∧
      (∀ θ : ℝ, IsRealAscentArg u z₀ θ ∨ IsRealDescentArg u z₀ θ ∨
        ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
          u (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) = u z₀) := by
  have hf_holo := eventually_differentiableAt_of_isOpen hΩ_open hz₀ hf
  have hf_nev := (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hf_holo).mp hnc
  have huf_nhds := huf.eventuallyEq_of_mem (hΩ_open.mem_nhds hz₀)
  refine ⟨one_le_firstNonzeroDerivOrder hnc, ?_,
    disjoint_realAscentCone_realDescentCone u z₀,
    nonempty_realAscentCone_of_eventuallyEq hf_holo hf_nev huf_nhds,
    nonempty_realDescentCone_of_eventuallyEq hf_holo hf_nev huf_nhds,
    fun _ ↦ isRealAscentArg_or_isRealDescentArg_or_eventually_eq_of_eventuallyEq hf_holo huf_nhds⟩
  intro s β hs hpolar
  exact ⟨fun _ ↦ isRealAscentArg_of_inAscentSector_of_eventuallyEq
      hf_holo hf_nev huf_nhds hs hpolar,
    fun _ ↦ isRealDescentArg_of_inDescentSector_of_eventuallyEq
      hf_holo hf_nev huf_nhds hs hpolar⟩

/-! ### 3. Intrinsic `InnerProductSpace.HarmonicOnNhd` local holomorphic lift and nonemptiness -/

/-- A function `u : ℂ → ℝ` satisfying `InnerProductSpace.HarmonicOnNhd u Ω` on a connected set
`Ω ⊆ ℂ` that takes a value distinct from `u z₀` somewhere on `Ω` is not locally constant at
`z₀ ∈ Ω`. -/
theorem not_eventuallyConst_of_harmonicOnNhd
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ}
    (hΩ_conn : IsConnected Ω) (hz₀ : z₀ ∈ Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hu_nc : ∃ w ∈ Ω, u w ≠ u z₀) :
    ¬ (u =ᶠ[nhds z₀] fun _ ↦ u z₀) := by
  intro hev
  have hu_an : AnalyticOnNhd ℝ u Ω := fun z hz ↦ HarmonicAt.analyticAt (hu z hz)
  have hc_an : AnalyticOnNhd ℝ (fun _ : ℂ ↦ u z₀) Ω := fun _ _ ↦ analyticAt_const
  have heq : Set.EqOn u (fun _ ↦ u z₀) Ω :=
    hu_an.eqOn_of_preconnected_of_eventuallyEq hc_an hΩ_conn.isPreconnected hz₀ hev
  obtain ⟨w, hw, hne⟩ := hu_nc
  exact hne (heq hw)

/-- Every nonconstant function `u : ℂ → ℝ` satisfying `InnerProductSpace.HarmonicOnNhd u Ω` on an
open connected set `Ω ⊆ ℂ` admits, near any `z₀ ∈ Ω`, an open ball `Metric.ball z₀ R ⊆ Ω` (`R > 0`)
and a holomorphic function `f` on `Metric.ball z₀ R` not locally constant at `z₀` whose real part
equals `u` on `Metric.ball z₀ R`. -/
theorem exists_holomorphic_ball_re_eq_of_harmonicOnNhd
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hz₀ : z₀ ∈ Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hu_nc : ∃ w ∈ Ω, u w ≠ u z₀) :
    ∃ R > (0 : ℝ), ∃ f : ℂ → ℂ,
      Metric.ball z₀ R ⊆ Ω ∧
      DifferentiableOn ℂ f (Metric.ball z₀ R) ∧
      Set.EqOn u (fun z ↦ (f z).re) (Metric.ball z₀ R) ∧
      ¬ (f =ᶠ[nhds z₀] fun _ ↦ f z₀) := by
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀
  obtain ⟨f, hf_an, hf_re⟩ := (hu.mono hR_sub).exists_analyticOnNhd_ball_re_eq
  refine ⟨R, hR_pos, f, hR_sub, hf_an.differentiableOn, hf_re.symm, fun hf_ev ↦ ?_⟩
  have hu_const : u =ᶠ[nhds z₀] fun _ ↦ u z₀ := by
    have hz₀_ball : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR_pos
    have hball_nhds : Metric.ball z₀ R ∈ nhds z₀ := Metric.ball_mem_nhds z₀ hR_pos
    filter_upwards [hf_ev, hball_nhds] with z hfz hz
    have h1 : u z = (f z).re := (hf_re hz).symm
    have h2 : (f z₀).re = u z₀ := hf_re hz₀_ball
    exact h1.trans ((congrArg Complex.re hfz).trans h2)
  exact not_eventuallyConst_of_harmonicOnNhd hΩ_conn hz₀ hu hu_nc hu_const

/-- Every nonconstant function `u : ℂ → ℝ` satisfying `InnerProductSpace.HarmonicOnNhd u Ω` on an
open connected set `Ω ⊆ ℂ` has a nonempty ascent cone at every `z₀ ∈ Ω`. -/
theorem nonempty_realAscentCone_of_harmonicOnNhd
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hz₀ : z₀ ∈ Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hu_nc : ∃ w ∈ Ω, u w ≠ u z₀) :
    (realAscentCone u z₀).Nonempty := by
  obtain ⟨R, hR_pos, f, _, hf_diff, huf_ball, hf_nc⟩ :=
    exists_holomorphic_ball_re_eq_of_harmonicOnNhd hΩ_open hΩ_conn hz₀ hu hu_nc
  exact nonempty_realAscentCone_of_eventuallyEq
    (eventually_differentiableAt_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hR_pos) hf_diff)
    hf_nc (huf_ball.eventuallyEq_of_mem (Metric.ball_mem_nhds z₀ hR_pos))

/-- Every nonconstant function `u : ℂ → ℝ` satisfying `InnerProductSpace.HarmonicOnNhd u Ω` on an
open connected set `Ω ⊆ ℂ` has a nonempty descent cone at every `z₀ ∈ Ω`. -/
theorem nonempty_realDescentCone_of_harmonicOnNhd
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hz₀ : z₀ ∈ Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hu_nc : ∃ w ∈ Ω, u w ≠ u z₀) :
    (realDescentCone u z₀).Nonempty := by
  obtain ⟨R, hR_pos, f, _, hf_diff, huf_ball, hf_nc⟩ :=
    exists_holomorphic_ball_re_eq_of_harmonicOnNhd hΩ_open hΩ_conn hz₀ hu hu_nc
  exact nonempty_realDescentCone_of_eventuallyEq
    (eventually_differentiableAt_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hR_pos) hf_diff)
    hf_nc (huf_ball.eventuallyEq_of_mem (Metric.ball_mem_nhds z₀ hR_pos))

/-! ### 4. Boundary-ray level-line witness: `f(z) = I * z`, `u(z) = -z.im` at `z₀ = 0` -/

private lemma neg_im_ray_apply (θ t : ℝ) :
    -(0 + ↑t * Complex.exp (↑θ * Complex.I)).im = -(t * Real.sin θ) := by
  rw [zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

private lemma isRealAscentArg_neg_im_zero_iff {θ : ℝ} :
    IsRealAscentArg (fun z : ℂ ↦ -z.im) 0 θ ↔ Real.sin θ < 0 := by
  rw [isRealAscentArg_iff]
  simp only [Complex.zero_im, neg_zero, neg_im_ray_apply]
  constructor
  · rintro ⟨tStar, htStar, h⟩
    have hlt := h (tStar / 2) ⟨half_pos htStar, half_lt_self htStar⟩
    by_contra hge
    push Not at hge
    exact absurd (mul_nonneg (half_pos htStar).le hge) (by linarith)
  · intro hsin
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hmul : t * Real.sin θ < 0 := mul_neg_of_pos_of_neg ht.1 hsin
    linarith

private lemma isRealDescentArg_neg_im_zero_iff {θ : ℝ} :
    IsRealDescentArg (fun z : ℂ ↦ -z.im) 0 θ ↔ 0 < Real.sin θ := by
  rw [isRealDescentArg_iff]
  simp only [Complex.zero_im, neg_zero, neg_im_ray_apply]
  constructor
  · rintro ⟨tStar, htStar, h⟩
    have hlt := h (tStar / 2) ⟨half_pos htStar, half_lt_self htStar⟩
    have hmul : 0 < tStar / 2 * Real.sin θ := by linarith
    exact (mul_pos_iff_of_pos_left (half_pos htStar)).mp hmul
  · intro hsin
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hmul : 0 < t * Real.sin θ := mul_pos ht.1 hsin
    linarith

/-- Exact cone of ascent for `u(z) = -z.im` at `z₀ = 0`: `(π, 2π)`. -/
theorem realAscentCone_neg_im_zero :
    realAscentCone (fun z : ℂ ↦ -z.im) 0 = Set.Ioo Real.pi (2 * Real.pi) := by
  ext θ
  rw [mem_realAscentCone_iff, isRealAscentArg_neg_im_zero_iff, Set.mem_Ico, Set.mem_Ioo]
  constructor
  · rintro ⟨hsin, h0, h2pi⟩
    refine ⟨?_, h2pi⟩
    by_contra hle
    push Not at hle
    exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi h0 hle) (not_le_of_gt hsin)
  · rintro ⟨hpi, h2pi⟩
    refine ⟨?_, by linarith [Real.pi_pos], h2pi⟩
    have hpos : 0 < Real.sin (θ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsin : Real.sin θ = -Real.sin (θ - Real.pi) := by
      have h := Real.sin_add_pi (θ - Real.pi)
      rw [sub_add_cancel] at h
      linarith
    linarith

/-- Exact cone of descent for `u(z) = -z.im` at `z₀ = 0`: `(0, π)`. -/
theorem realDescentCone_neg_im_zero :
    realDescentCone (fun z : ℂ ↦ -z.im) 0 = Set.Ioo 0 Real.pi := by
  ext θ
  rw [mem_realDescentCone_iff, isRealDescentArg_neg_im_zero_iff, Set.mem_Ico, Set.mem_Ioo]
  constructor
  · rintro ⟨hsin, h0, h2pi⟩
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_ne h0 fun h0eq ↦ ?_
      rw [← h0eq, Real.sin_zero] at hsin
      exact lt_irrefl 0 hsin
    · by_contra hle
      push Not at hle
      have hnonneg : 0 ≤ Real.sin (θ - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hsin_le : Real.sin θ ≤ 0 := by
        have h := Real.sin_add_pi (θ - Real.pi)
        rw [sub_add_cancel] at h
        linarith
      exact absurd hsin (not_lt_of_ge hsin_le)
  · rintro ⟨h0, hpi⟩
    exact ⟨Real.sin_pos_of_pos_of_lt_pi h0 hpi, h0.le, by linarith [Real.pi_pos]⟩

/-- Boundary-ray level-line witness: for `Ω = Set.univ`, `f(z) = I * z`, `u(z) = -z.im`, and
`z₀ = 0`, all domain hypotheses of the Geometric Modulus Principle for harmonic functions (as well
as `InnerProductSpace.HarmonicOnNhd u Ω`) hold with `firstNonzeroDerivOrder f 0 = 1` and polar
relation `1 · e^{i (π / 2)} = f'(0)`, yet the sector boundary angle `θ = 0`
(`IsSectorBoundary (π / 2) 1 0`) lies identically on the level line `{z | u z = u 0}`, so `0` is
neither an argument of ascent nor an argument of descent and
`realAscentCone u 0 ∪ realDescentCone u 0 ≠ [0, 2π)`. -/
theorem not_isRealAscentArg_or_descentArg_neg_im_zero :
    let Ω : Set ℂ := Set.univ
    let f : ℂ → ℂ := fun z ↦ Complex.I * z
    let u : ℂ → ℝ := fun z ↦ -z.im
    IsOpen Ω ∧
      IsConnected Ω ∧
      (0 : ℂ) ∈ Ω ∧
      DifferentiableOn ℂ f Ω ∧
      (∃ z ∈ Ω, f z ≠ f 0) ∧
      Set.EqOn u (fun z ↦ (f z).re) Ω ∧
      InnerProductSpace.HarmonicOnNhd u Ω ∧
      firstNonzeroDerivOrder f 0 = 1 ∧
      (1 : ℂ) * Complex.exp (↑(Real.pi / 2) * Complex.I) = iteratedDeriv 1 f 0 ∧
      IsSectorBoundary (Real.pi / 2) 1 0 ∧
      (∀ t : ℝ, u (0 + ↑t * Complex.exp (↑(0 : ℝ) * Complex.I)) = u 0) ∧
      (¬ IsRealAscentArg u 0 0 ∧ ¬ IsRealDescentArg u 0 0) ∧
      (0 : ℝ) ∉ realAscentCone u 0 ∪ realDescentCone u 0 ∧
      realAscentCone u 0 ∪ realDescentCone u 0 ≠ Set.Ico 0 (2 * Real.pi) := by
  intro Ω f u
  have hf_diff : DifferentiableOn ℂ f Ω :=
    (differentiable_const Complex.I |>.mul differentiable_id).differentiableOn
  have hf_nc : ∃ z ∈ Ω, f z ≠ f 0 :=
    ⟨1, Set.mem_univ 1, by simp [f]⟩
  have huf : Set.EqOn u (fun z ↦ (f z).re) Ω := by
    intro z _
    simp [u, f]
  have hu_harm : InnerProductSpace.HarmonicOnNhd u Ω := by
    intro z _
    have hfun : u = fun w : ℂ ↦ (f w).re := funext fun w ↦ by simp [u, f]
    rw [hfun]
    exact (analyticAt_const.mul analyticAt_id).harmonicAt_re
  have hf_deriv1 : iteratedDeriv 1 f 0 = Complex.I := by
    rw [iteratedDeriv_one]
    have hd : HasDerivAt f Complex.I 0 := by
      simpa [f] using HasDerivAt.const_mul Complex.I (hasDerivAt_id (0 : ℂ))
    exact hd.deriv
  have hk : firstNonzeroDerivOrder f 0 = 1 := by
    rw [firstNonzeroDerivOrder_eq_iff le_rfl]
    exact ⟨by rw [hf_deriv1]; exact Complex.I_ne_zero, fun ℓ h1 hlt ↦ by omega⟩
  have hpolar : (1 : ℂ) * Complex.exp (↑(Real.pi / 2) * Complex.I) = iteratedDeriv 1 f 0 := by
    rw [one_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, hf_deriv1]
  have hbdy : IsSectorBoundary (Real.pi / 2) 1 0 := by
    rw [isSectorBoundary_iff_cos_eq_zero le_rfl]
    simp [Real.cos_pi_div_two]
  have hlevel : ∀ t : ℝ, u (0 + ↑t * Complex.exp (↑(0 : ℝ) * Complex.I)) = u 0 := by
    intro t
    simp [u]
  have hnot_asc : ¬ IsRealAscentArg u 0 0 := by
    rw [show u = fun z : ℂ ↦ -z.im from rfl, isRealAscentArg_neg_im_zero_iff, Real.sin_zero]
    exact lt_irrefl 0
  have hnot_desc : ¬ IsRealDescentArg u 0 0 := by
    rw [show u = fun z : ℂ ↦ -z.im from rfl, isRealDescentArg_neg_im_zero_iff, Real.sin_zero]
    exact lt_irrefl 0
  have hnot_mem : (0 : ℝ) ∉ realAscentCone u 0 ∪ realDescentCone u 0 := by
    simp only [Set.mem_union, mem_realAscentCone_iff, mem_realDescentCone_iff]
    rintro (⟨ha, _⟩ | ⟨hd, _⟩)
    · exact hnot_asc ha
    · exact hnot_desc hd
  have hne_union : realAscentCone u 0 ∪ realDescentCone u 0 ≠ Set.Ico 0 (2 * Real.pi) := by
    intro heq
    have hmem : (0 : ℝ) ∈ realAscentCone u 0 ∪ realDescentCone u 0 := by
      rw [heq]
      exact ⟨le_rfl, Real.two_pi_pos⟩
    exact hnot_mem hmem
  exact ⟨isOpen_univ, isConnected_univ, Set.mem_univ 0, hf_diff, hf_nc, huf, hu_harm, hk, hpolar,
    hbdy, hlevel, ⟨hnot_asc, hnot_desc⟩, hnot_mem, hne_union⟩

end Papers.arxiv_2102_07842
