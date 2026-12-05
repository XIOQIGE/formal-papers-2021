

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bobo Hua, Wendi Xu, "Existence of ground
   state solutions to some Nonlinear Schr\"{o}dinger equations on lattice graphs",
   arXiv:2108.00711, https://arxiv.org/abs/2108.00711. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nehari Nonlinearities and the $C^1$ Nemytskii Functional on $\ell^2(V)$

This module develops the scalar nonlinearity calculus and the $C^1$ Nemytskii superposition
functional on `lp (fun _ : V ↦ ℝ) 2` for an arbitrary vertex type `V : Type*`, establishing the
analytic foundations for discrete nonlinear Schrödinger equations on locally finite graphs via the
Nehari manifold method.

## Main declarations

- `GraphSchrodinger.primitiveF`, `GraphSchrodinger.nehariDensity`: pointwise primitive
  `F(x, u) = ∫ s in 0..u, f x s` and Nehari density `(1 / 2) * f x u * u - primitiveF f x u`.
- `GraphSchrodinger.IsNehariNonlinearity`, `GraphSchrodinger.IsAutonomousNehariNonlinearity`,
  `GraphSchrodinger.isNehariNonlinearity_const_iff`: non-autonomous and autonomous superquadratic
  Nehari nonlinearity typeclasses and their equivalence on nonempty vertex types.
- `GraphSchrodinger.hasDerivAt_primitiveF`, `GraphSchrodinger.contDiff_primitiveF`,
  `GraphSchrodinger.f_pos_of_pos`, `GraphSchrodinger.f_neg_of_neg`,
  `GraphSchrodinger.primitiveF_pos_of_ne_zero`, `GraphSchrodinger.nehariDensity_pos_of_ne_zero`,
  `GraphSchrodinger.exists_eps_growth_bound`, `GraphSchrodinger.abs_primitiveF_add_sub_sub_le`:
  pointwise regularity, sign structure, strict ray monotonicity, strict positivity, $\varepsilon$
  growth bounds, and integral mean-value remainder estimates.
- `GraphSchrodinger.l2Nemytskii`, `GraphSchrodinger.l2NemytskiiDeriv`,
  `GraphSchrodinger.hasFDerivAt_l2Nemytskii`, `GraphSchrodinger.contDiff_l2Nemytskii`: Nemytskii
  potential `u ↦ ∑' x, primitiveF f x (u x)` on `lp (fun _ : V ↦ ℝ) 2`, its continuous linear
  Fréchet derivative `v ↦ ∑' x, f x (u x) * v x`, and $C^1$ regularity.
- `GraphSchrodinger.l2NemytskiiDeriv_isLittleO`, `GraphSchrodinger.strictMonoOn_l2Nemytskii_ray`,
  `GraphSchrodinger.tendsto_l2Nemytskii_ray_div_sq`, `GraphSchrodinger.exists_l2Nemytskii_lq_bound`,
  `GraphSchrodinger.tsum_nehariDensity_le_of_tendsto`,
  `GraphSchrodinger.tsum_subtype_nehariDensity_le_of_tendsto`,
  `GraphSchrodinger.tsum_nehariDensity_comp_equiv`: small-norm $o(\|u\|)$ derivative bound, strict
  ray monotonicity, superquadratic ray growth, $\ell^q$ scaling bound, discrete Fatou lower bounds,
  and bijection equivariance for `nehariDensity`.
- `GraphSchrodinger.powerNonlinearity`,
  `GraphSchrodinger.isAutonomousNehariNonlinearity_powerNonlinearity`,
  `GraphSchrodinger.isAutonomousNehariNonlinearity_cube`,
  `GraphSchrodinger.not_isAutonomousNehariNonlinearity_id`: model power laws `|u| ^ (q - 2) * u`
  ($q > 2$) and sharpness at the linear threshold $q = 2$.

## Source correspondence

Corresponds to `NLS.tex`:
- `\label{thm1}`, `\label{g.c.}`: `GraphSchrodinger.primitiveF`, `GraphSchrodinger.nehariDensity`,
  `GraphSchrodinger.IsNehariNonlinearity`, `GraphSchrodinger.exists_eps_growth_bound`,
  `GraphSchrodinger.exists_l2Nemytskii_lq_bound`,
  `GraphSchrodinger.tsum_nehariDensity_le_of_tendsto`,
  `GraphSchrodinger.tsum_subtype_nehariDensity_le_of_tendsto`.
- `\label{thm2}`: `GraphSchrodinger.IsAutonomousNehariNonlinearity`,
  `GraphSchrodinger.isNehariNonlinearity_const_iff`,
  `GraphSchrodinger.tsum_nehariDensity_comp_equiv`.
- `\label{lem1}`: `GraphSchrodinger.l2Nemytskii`, `GraphSchrodinger.l2NemytskiiDeriv`,
  `GraphSchrodinger.hasFDerivAt_l2Nemytskii`, `GraphSchrodinger.fderiv_l2Nemytskii`,
  `GraphSchrodinger.contDiff_l2Nemytskii`.
- `\label{prop1}`: `GraphSchrodinger.l2NemytskiiDeriv_isLittleO`,
  `GraphSchrodinger.strictMonoOn_l2Nemytskii_ray`,
  `GraphSchrodinger.tendsto_l2Nemytskii_ray_div_sq`.

## Formalization notes

None.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2108_00711

/-! ### Pointwise primitive, Nehari density, and nonlinearity classes -/

section Definitions
variable {V W : Type*}

/-- Pointwise primitive `F(x, u) = ∫ s in 0..u, f x s` of `f : V → ℝ → ℝ`. -/
noncomputable def primitiveF (f : V → ℝ → ℝ) (x : V) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, f x s
theorem primitiveF_def (f : V → ℝ → ℝ) (x : V) (u : ℝ) :
    primitiveF f x u = ∫ s in (0 : ℝ)..u, f x s := rfl
@[simp, grind =] theorem primitiveF_zero (f : V → ℝ → ℝ) (x : V) : primitiveF f x 0 = 0 :=
  intervalIntegral.integral_same
@[simp, grind =] theorem primitiveF_zero_left (x : V) (u : ℝ) : primitiveF 0 x u = 0 := by
  simp [primitiveF_def]
/-- Pointwise primitive of an autonomous (vertex-independent) nonlinearity `fun _ ↦ g`. -/
theorem primitiveF_const (g : ℝ → ℝ) (x : V) (u : ℝ) :
    primitiveF (fun _ : V ↦ g) x u = ∫ s in (0 : ℝ)..u, g s := rfl

/-- Pointwise Nehari energy density `(1 / 2) * f x u * u - primitiveF f x u`. -/
noncomputable def nehariDensity (f : V → ℝ → ℝ) (x : V) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * f x u * u - primitiveF f x u
theorem nehariDensity_def (f : V → ℝ → ℝ) (x : V) (u : ℝ) :
    nehariDensity f x u = (1 / 2 : ℝ) * f x u * u - primitiveF f x u := rfl
@[simp, grind =] theorem nehariDensity_zero (f : V → ℝ → ℝ) (x : V) : nehariDensity f x 0 = 0 := by
  simp [nehariDensity_def]
@[simp, grind =] theorem nehariDensity_zero_left (x : V) (u : ℝ) : nehariDensity 0 x u = 0 := by
  simp [nehariDensity_def]
/-- Pointwise Nehari energy density of an autonomous (vertex-independent) nonlinearity
`fun _ ↦ g`. -/
theorem nehariDensity_const (g : ℝ → ℝ) (x : V) (u : ℝ) :
    nehariDensity (fun _ : V ↦ g) x u = (1 / 2 : ℝ) * g u * u - ∫ s in (0 : ℝ)..u, g s := rfl

/-- Non-autonomous superquadratic Nehari nonlinearity hypotheses on `f : V → ℝ → ℝ` with growth,
small-$u$, and large-$|u|$ estimates uniform over `x : V`. -/
class IsNehariNonlinearity {V : Type*} (f : V → ℝ → ℝ) : Prop where
  /-- Continuity of `u ↦ f x u` at each vertex `x : V`. -/
  continuous_snd : ∀ x : V, Continuous (f x)
  /-- Uniform power growth `|f x u| ≤ a * (|u| + |u| ^ (q - 1))` with `a > 0` and `q > 2`. -/
  exists_growth :
    ∃ a > (0 : ℝ), ∃ q > (2 : ℝ), ∀ (x : V) (u : ℝ), |f x u| ≤ a * (|u| + |u| ^ (q - 1))
  /-- Uniform `o(|u|)` decay of `f x u` as `u → 0`. -/
  littleO_zero : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x : V) (u : ℝ), |u| ≤ δ → |f x u| ≤ ε * |u|
  /-- Strict monotonicity of `u ↦ f x u / |u|` on `(-∞, 0)` for each `x : V`. -/
  strictMonoOn_neg : ∀ x : V, StrictMonoOn (fun u : ℝ ↦ f x u / |u|) (Iio 0)
  /-- Strict monotonicity of `u ↦ f x u / |u|` on `(0, ∞)` for each `x : V`. -/
  strictMonoOn_pos : ∀ x : V, StrictMonoOn (fun u : ℝ ↦ f x u / |u|) (Ioi 0)
  /-- Uniform superquadratic growth `primitiveF f x u / u ^ 2 → ∞` as `|u| → ∞`. -/
  superquadratic :
    ∀ M : ℝ, ∃ R > (0 : ℝ), ∀ (x : V) (u : ℝ), R ≤ |u| → M ≤ primitiveF f x u / u ^ 2

/-- Characterization of `IsNehariNonlinearity f` by its six defining conditions. -/
theorem isNehariNonlinearity_iff {f : V → ℝ → ℝ} :
    IsNehariNonlinearity f ↔
      (∀ x : V, Continuous (f x)) ∧
      (∃ a > (0 : ℝ), ∃ q > (2 : ℝ), ∀ (x : V) (u : ℝ), |f x u| ≤ a * (|u| + |u| ^ (q - 1))) ∧
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x : V) (u : ℝ), |u| ≤ δ → |f x u| ≤ ε * |u|) ∧
      (∀ x : V, StrictMonoOn (fun u : ℝ ↦ f x u / |u|) (Iio 0)) ∧
      (∀ x : V, StrictMonoOn (fun u : ℝ ↦ f x u / |u|) (Ioi 0)) ∧
      (∀ M : ℝ, ∃ R > (0 : ℝ), ∀ (x : V) (u : ℝ), R ≤ |u| → M ≤ primitiveF f x u / u ^ 2) :=
  ⟨fun h ↦ ⟨h.continuous_snd, h.exists_growth, h.littleO_zero, h.strictMonoOn_neg,
    h.strictMonoOn_pos, h.superquadratic⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Equivalence between explicit `δ`-form and `𝓝 0` filter form of uniform `o(|u|)` decay. -/
theorem littleO_zero_iff_eventually {f : V → ℝ → ℝ} :
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x : V) (u : ℝ), |u| ≤ δ → |f x u| ≤ ε * |u|) ↔
      (∀ ε > (0 : ℝ), ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x : V, |f x u| ≤ ε * |u|) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hbound⟩ := h ε hε
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with u hu x
    exact hbound x u (by simpa [Real.dist_eq] using hu)
  · obtain ⟨r, hr, hbound⟩ := Metric.eventually_nhds_iff.mp (h ε hε)
    refine ⟨r / 2, half_pos hr, fun x u hu ↦ hbound (y := u) ?_ x⟩
    simpa [Real.dist_eq] using hu.trans_lt (half_lt_self hr)

/-- Equivalence between explicit `R`-form and `comap abs atTop` form of superquadratic growth. -/
theorem superquadratic_iff_eventually {f : V → ℝ → ℝ} :
    (∀ M : ℝ, ∃ R > (0 : ℝ), ∀ (x : V) (u : ℝ), R ≤ |u| → M ≤ primitiveF f x u / u ^ 2) ↔
      (∀ M : ℝ, ∀ᶠ u in comap abs atTop, ∀ x : V, M ≤ primitiveF f x u / u ^ 2) := by
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨R, _, hR⟩ := h M
    exact eventually_comap.mpr (eventually_atTop.mpr ⟨R, fun a ha u hu x ↦ hR x u (hu.symm ▸ ha)⟩)
  · obtain ⟨S, hS, hsub⟩ := (h M).exists_mem
    obtain ⟨T, hT, hTS⟩ := mem_comap.mp hS
    obtain ⟨R₀, hR₀⟩ := mem_atTop_sets.mp hT
    refine ⟨max 1 R₀, by positivity, fun x u hu ↦ ?_⟩
    exact hsub u (hTS (hR₀ |u| ((le_max_right 1 R₀).trans hu))) x

/-- Filter-based characterization of `IsNehariNonlinearity f` via `𝓝 0` and `comap abs atTop`. -/
theorem isNehariNonlinearity_iff_eventually {f : V → ℝ → ℝ} :
    IsNehariNonlinearity f ↔
      (∀ x : V, Continuous (f x)) ∧
      (∃ a > (0 : ℝ), ∃ q > (2 : ℝ), ∀ (x : V) (u : ℝ), |f x u| ≤ a * (|u| + |u| ^ (q - 1))) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x : V, |f x u| ≤ ε * |u|) ∧
      (∀ x : V, StrictMonoOn (fun u : ℝ ↦ f x u / |u|) (Iio 0)) ∧
      (∀ x : V, StrictMonoOn (fun u : ℝ ↦ f x u / |u|) (Ioi 0)) ∧
      (∀ M : ℝ, ∀ᶠ u in comap abs atTop, ∀ x : V, M ≤ primitiveF f x u / u ^ 2) := by
  rw [isNehariNonlinearity_iff, littleO_zero_iff_eventually, superquadratic_iff_eventually]

/-- Pullback of `IsNehariNonlinearity` along an arbitrary map `σ : W → V` on vertices. -/
theorem IsNehariNonlinearity.comp_left {f : V → ℝ → ℝ} [IsNehariNonlinearity f] (σ : W → V) :
    IsNehariNonlinearity (fun w : W ↦ f (σ w)) where
  continuous_snd w := IsNehariNonlinearity.continuous_snd (σ w)
  exists_growth := let ⟨a, ha, q, hq, hb⟩ := IsNehariNonlinearity.exists_growth (f := f)
    ⟨a, ha, q, hq, fun w u ↦ hb (σ w) u⟩
  littleO_zero ε hε := let ⟨δ, hδ, hb⟩ := IsNehariNonlinearity.littleO_zero (f := f) ε hε
    ⟨δ, hδ, fun w u hu ↦ hb (σ w) u hu⟩
  strictMonoOn_neg w := IsNehariNonlinearity.strictMonoOn_neg (σ w)
  strictMonoOn_pos w := IsNehariNonlinearity.strictMonoOn_pos (σ w)
  superquadratic M := let ⟨R, hR, hb⟩ := IsNehariNonlinearity.superquadratic (f := f) M
    ⟨R, hR, fun w u hu ↦ hb (σ w) u hu⟩

/-- Autonomous superquadratic Nehari nonlinearity hypotheses on a scalar function `g : ℝ → ℝ`. -/
class IsAutonomousNehariNonlinearity (g : ℝ → ℝ) : Prop where
  /-- Continuity of `g : ℝ → ℝ`. -/
  continuous : Continuous g
  /-- Power-type growth bound `|g u| ≤ a * (|u| + |u| ^ (q - 1))` with `a > 0` and `q > 2`. -/
  exists_growth : ∃ a > (0 : ℝ), ∃ q > (2 : ℝ), ∀ u : ℝ, |g u| ≤ a * (|u| + |u| ^ (q - 1))
  /-- Sublinear behavior `g(u) = o(u)` as `u → 0`. -/
  littleO_zero : g =o[𝓝 0] id
  /-- Strict monotonicity of `u ↦ g u / |u|` on `(-∞, 0)`. -/
  strictMonoOn_neg : StrictMonoOn (fun u : ℝ ↦ g u / |u|) (Iio 0)
  /-- Strict monotonicity of `u ↦ g u / |u|` on `(0, ∞)`. -/
  strictMonoOn_pos : StrictMonoOn (fun u : ℝ ↦ g u / |u|) (Ioi 0)
  /-- Superquadratic primitive growth `(∫ s in 0..u, g s) / u ^ 2 → ∞` as `|u| → ∞`. -/
  superquadratic :
    Tendsto (fun u : ℝ ↦ (∫ s in (0 : ℝ)..u, g s) / u ^ 2) (comap abs atTop) atTop

/-- Characterization of `IsAutonomousNehariNonlinearity g` by its six defining conditions. -/
theorem isAutonomousNehariNonlinearity_iff {g : ℝ → ℝ} :
    IsAutonomousNehariNonlinearity g ↔
      Continuous g ∧
      (∃ a > (0 : ℝ), ∃ q > (2 : ℝ), ∀ u : ℝ, |g u| ≤ a * (|u| + |u| ^ (q - 1))) ∧
      (g =o[𝓝 0] id) ∧ StrictMonoOn (fun u : ℝ ↦ g u / |u|) (Iio 0) ∧
      StrictMonoOn (fun u : ℝ ↦ g u / |u|) (Ioi 0) ∧
      Tendsto (fun u : ℝ ↦ (∫ s in (0 : ℝ)..u, g s) / u ^ 2) (comap abs atTop) atTop :=
  ⟨fun h ↦ ⟨h.continuous, h.exists_growth, h.littleO_zero, h.strictMonoOn_neg,
    h.strictMonoOn_pos, h.superquadratic⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Every autonomous Nehari nonlinearity induces a vertex-independent `IsNehariNonlinearity`. -/
instance instIsNehariNonlinearityConst {V : Type*} {g : ℝ → ℝ}
    [IsAutonomousNehariNonlinearity g] : IsNehariNonlinearity (fun _ : V ↦ g) := by
  rw [isNehariNonlinearity_iff_eventually]
  refine ⟨fun _ ↦ IsAutonomousNehariNonlinearity.continuous, ?_, ?_,
    fun _ ↦ IsAutonomousNehariNonlinearity.strictMonoOn_neg,
    fun _ ↦ IsAutonomousNehariNonlinearity.strictMonoOn_pos, ?_⟩
  · obtain ⟨a, ha, q, hq, hb⟩ := IsAutonomousNehariNonlinearity.exists_growth (g := g)
    exact ⟨a, ha, q, hq, fun _ u ↦ hb u⟩
  · intro ε hε
    filter_upwards [(IsAutonomousNehariNonlinearity.littleO_zero (g := g)).bound hε] with u hu _
    simpa only [Real.norm_eq_abs, id_eq] using hu
  · intro M
    filter_upwards [tendsto_atTop.mp
      (IsAutonomousNehariNonlinearity.superquadratic (g := g)) M] with u hu _
    exact hu

/-- On a nonempty vertex type `V`, `fun _ : V ↦ g` satisfies `IsNehariNonlinearity` iff `g`
satisfies `IsAutonomousNehariNonlinearity`. -/
@[simp] theorem isNehariNonlinearity_const_iff [Nonempty V] {g : ℝ → ℝ} :
    IsNehariNonlinearity (fun _ : V ↦ g) ↔ IsAutonomousNehariNonlinearity g := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨x₀⟩ := ‹Nonempty V›
  rcases isNehariNonlinearity_iff_eventually.mp h with
    ⟨hcont, ⟨a, ha, q, hq, hgrowth⟩, ho, hneg, hpos, hsup⟩
  refine ⟨hcont x₀, ⟨a, ha, q, hq, hgrowth x₀⟩, isLittleO_iff.mpr fun ε hε ↦ ?_,
    hneg x₀, hpos x₀, tendsto_atTop.mpr fun M ↦ ?_⟩
  · filter_upwards [ho ε hε] with u hu; simpa only [Real.norm_eq_abs, id_eq] using hu x₀
  · filter_upwards [hsup M] with u hu; exact hu x₀

end Definitions

/-! ### Pointwise analytic properties -/

section Pointwise
variable {V : Type*} (f : V → ℝ → ℝ) [IsNehariNonlinearity f]

/-- Every Nehari nonlinearity vanishes at `u = 0`. -/
theorem nehari_apply_zero (x : V) : f x 0 = 0 := by
  obtain ⟨δ, hδ, hbound⟩ := IsNehariNonlinearity.littleO_zero (f := f) 1 zero_lt_one
  exact abs_nonpos_iff.mp (by simpa using hbound x 0 (by simpa using hδ.le))

/-- Fundamental theorem of calculus for `primitiveF f x`. -/
theorem hasDerivAt_primitiveF (x : V) (u : ℝ) : HasDerivAt (primitiveF f x) (f x u) u := by
  have hcont := IsNehariNonlinearity.continuous_snd (f := f) x
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt

@[simp, grind =] theorem deriv_primitiveF (x : V) (u : ℝ) : deriv (primitiveF f x) u = f x u :=
  (hasDerivAt_primitiveF f x u).deriv

/-- Each pointwise primitive `u ↦ primitiveF f x u` is $C^1$ on `ℝ`. -/
theorem contDiff_primitiveF (x : V) : ContDiff ℝ 1 (primitiveF f x) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_primitiveF f x u).differentiableAt, ?_⟩
  rw [funext (deriv_primitiveF f x)]; exact IsNehariNonlinearity.continuous_snd (f := f) x

/-- Continuity of `u ↦ primitiveF f x u`. -/
theorem continuous_primitiveF (x : V) : Continuous (primitiveF f x) :=
  (contDiff_primitiveF f x).continuous

/-- Continuity of `u ↦ nehariDensity f x u`. -/
theorem continuous_nehariDensity (x : V) : Continuous (nehariDensity f x) :=
  ((continuous_const.mul (IsNehariNonlinearity.continuous_snd x)).mul continuous_id).sub
    (continuous_primitiveF f x)

/-- Strict positivity `0 < f x u` for `0 < u`. -/
theorem f_pos_of_pos (x : V) {u : ℝ} (hu : 0 < u) : 0 < f x u := by
  by_contra hle; push Not at hle
  have ht₁_pos : 0 < u / 2 := half_pos hu
  have hlt₁ := IsNehariNonlinearity.strictMonoOn_pos (f := f) x ht₁_pos hu (half_lt_self hu)
  have hqt₁_neg : f x (u / 2) / |u / 2| < 0 :=
    hlt₁.trans_le (div_nonpos_of_nonpos_of_nonneg hle (abs_nonneg u))
  set ε : ℝ := -(f x (u / 2) / |u / 2|) / 2 with hε_def
  obtain ⟨δ, hδ, hbound⟩ := IsNehariNonlinearity.littleO_zero (f := f) ε
    (half_pos (neg_pos.mpr hqt₁_neg))
  set t₂ : ℝ := min (u / 4) δ
  have ht₂_pos : 0 < t₂ := lt_min (by linarith) hδ
  have hlt₂ := IsNehariNonlinearity.strictMonoOn_pos (f := f) x ht₂_pos ht₁_pos
    ((min_le_left _ _).trans_lt (by linarith))
  have hlow : -ε ≤ f x t₂ / |t₂| := by
    rw [le_div_iff₀ (abs_pos.mpr ht₂_pos.ne'), neg_mul]
    exact neg_le_of_abs_le (hbound x t₂ (by rw [abs_of_pos ht₂_pos]; exact min_le_right _ _))
  linarith

/-- Strict negativity `f x u < 0` for `u < 0`. -/
theorem f_neg_of_neg (x : V) {u : ℝ} (hu : u < 0) : f x u < 0 := by
  by_contra hge; push Not at hge
  have ht₁_neg : u / 2 < 0 := by linarith
  have hlt₁ := IsNehariNonlinearity.strictMonoOn_neg (f := f) x hu ht₁_neg (by linarith)
  have hqt₁_pos : 0 < f x (u / 2) / |u / 2| := (div_nonneg hge (abs_nonneg u)).trans_lt hlt₁
  set ε : ℝ := (f x (u / 2) / |u / 2|) / 2 with hε_def
  obtain ⟨δ, hδ, hbound⟩ := IsNehariNonlinearity.littleO_zero (f := f) ε (half_pos hqt₁_pos)
  set t₂ : ℝ := max (u / 4) (-δ)
  have ht₂_neg : t₂ < 0 := max_lt (by linarith) (neg_lt_zero.mpr hδ)
  have hlt₂ := IsNehariNonlinearity.strictMonoOn_neg (f := f) x ht₁_neg ht₂_neg
    ((by linarith : u / 2 < u / 4).trans_le (le_max_left _ _))
  have hupp : f x t₂ / |t₂| ≤ ε := by
    rw [div_le_iff₀ (abs_pos.mpr ht₂_neg.ne)]
    exact (le_abs_self _).trans
      (hbound x t₂ (by rw [abs_of_neg ht₂_neg]; exact neg_le.mp (le_max_right _ _)))
  linarith

/-- Strict positivity `0 < f x u * u` for `u ≠ 0`. -/
theorem f_mul_pos_of_ne_zero (x : V) {u : ℝ} (hu : u ≠ 0) : 0 < f x u * u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · exact mul_pos_of_neg_of_neg (f_neg_of_neg f x hlt) hlt
  · exact absurd rfl hu
  · exact mul_pos (f_pos_of_pos f x hgt) hgt

/-- Nonnegativity `0 ≤ f x u * u` for all `u : ℝ`. -/
theorem f_mul_nonneg (x : V) (u : ℝ) : 0 ≤ f x u * u := by
  by_cases hu : u = 0; · simp [hu]
  exact (f_mul_pos_of_ne_zero f x hu).le

/-- On `(-∞, 0)`, the signed secant `u ↦ f x u / u` is strictly decreasing. -/
theorem strictAntiOn_div_neg (x : V) : StrictAntiOn (fun u : ℝ ↦ f x u / u) (Iio 0) := by
  intro a ha b hb hab; dsimp only
  have hlt := IsNehariNonlinearity.strictMonoOn_neg (f := f) x ha hb hab
  dsimp only at hlt; rw [abs_of_neg ha, abs_of_neg hb, div_neg, div_neg] at hlt; linarith

/-- On `(0, ∞)`, the signed secant `u ↦ f x u / u` is strictly increasing. -/
theorem strictMonoOn_div_pos (x : V) : StrictMonoOn (fun u : ℝ ↦ f x u / u) (Ioi 0) := by
  intro a ha b hb hab; dsimp only
  have hlt := IsNehariNonlinearity.strictMonoOn_pos (f := f) x ha hb hab
  dsimp only at hlt; rwa [abs_of_pos ha, abs_of_pos hb] at hlt

/-- Along any nonzero ray `u ≠ 0`, `s ↦ f x (s * u) * u / s` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_ray_quotient (x : V) {u : ℝ} (hu : u ≠ 0) :
    StrictMonoOn (fun s : ℝ ↦ f x (s * u) * u / s) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hs; dsimp only
  have hs₁' : (s₁ : ℝ) ≠ 0 := (mem_Ioi.mp hs₁).ne'
  have hs₂' : (s₂ : ℝ) ≠ 0 := (mem_Ioi.mp hs₂).ne'
  rw [show f x (s₁ * u) * u / s₁ = (f x (s₁ * u) / (s₁ * u)) * u ^ 2 by field_simp,
      show f x (s₂ * u) * u / s₂ = (f x (s₂ * u) / (s₂ * u)) * u ^ 2 by field_simp]
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · exact mul_lt_mul_of_pos_right (strictAntiOn_div_neg f x (mul_neg_of_pos_of_neg hs₂ hneg)
      (mul_neg_of_pos_of_neg hs₁ hneg) (mul_lt_mul_of_neg_right hs hneg)) (sq_pos_of_ne_zero hu)
  · exact mul_lt_mul_of_pos_right (strictMonoOn_div_pos f x (mul_pos hs₁ hpos) (mul_pos hs₂ hpos)
      (mul_lt_mul_of_pos_right hs hpos)) (sq_pos_of_ne_zero hu)

/-- Strict positivity of the ray quotient `f x (s * u) * u / s` for `u ≠ 0` and `0 < s`. -/
theorem ray_quotient_pos (x : V) {u s : ℝ} (hu : u ≠ 0) (hs : 0 < s) :
    0 < f x (s * u) * u / s := by
  have hprod : 0 < f x (s * u) * (s * u) := f_mul_pos_of_ne_zero f x (mul_ne_zero hs.ne' hu)
  exact div_pos (by nlinarith) hs

/-- Strict positivity `0 < primitiveF f x u` for `u ≠ 0`. -/
theorem primitiveF_pos_of_ne_zero (x : V) {u : ℝ} (hu : u ≠ 0) : 0 < primitiveF f x u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hanti : StrictAntiOn (primitiveF f x) (Icc u 0) :=
      strictAntiOn_of_deriv_neg (convex_Icc u 0) (continuous_primitiveF f x).continuousOn fun t ht ↦
        by rw [interior_Icc] at ht; rw [deriv_primitiveF]; exact f_neg_of_neg f x ht.2
    simpa [primitiveF_zero] using hanti (left_mem_Icc.mpr hneg.le) (right_mem_Icc.mpr hneg.le) hneg
  · have hmono : StrictMonoOn (primitiveF f x) (Icc 0 u) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 u) (continuous_primitiveF f x).continuousOn fun t ht ↦
        by rw [interior_Icc] at ht; rw [deriv_primitiveF]; exact f_pos_of_pos f x ht.1
    simpa [primitiveF_zero] using hmono (left_mem_Icc.mpr hpos.le) (right_mem_Icc.mpr hpos.le) hpos

/-- Nonnegativity `0 ≤ primitiveF f x u` for all `u : ℝ`. -/
theorem primitiveF_nonneg (x : V) (u : ℝ) : 0 ≤ primitiveF f x u := by
  by_cases hu : u = 0; · simp [hu]
  exact (primitiveF_pos_of_ne_zero f x hu).le

/-- Strict positivity `0 < nehariDensity f x u` for `u ≠ 0`. -/
theorem nehariDensity_pos_of_ne_zero (x : V) {u : ℝ} (hu : u ≠ 0) : 0 < nehariDensity f x u := by
  let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (f x u / u) * (t * t) - primitiveF f x t
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_id.mul continuous_id)).sub (continuous_primitiveF f x)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((f x u / u) * t - f x t) t := fun t ↦ by
    have h1 := (((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).const_mul
      ((1 / 2 : ℝ) * (f x u / u)))
    have heq : (1 / 2 : ℝ) * (f x u / u) * (1 * t + t * 1) = (f x u / u) * t := by ring
    exact (heq ▸ h1).sub (hasDerivAt_primitiveF f x t)
  have hgu : g u = nehariDensity f x u := by
    dsimp [g]; rw [nehariDensity_def]
    rw [show (1 / 2 : ℝ) * (f x u / u) * (u * u) = (1 / 2 : ℝ) * f x u * u by field_simp]
  rw [← hgu, ← (by simp [g] : g 0 = 0)]
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · refine strictAntiOn_of_deriv_neg (convex_Icc u 0) hg_cont.continuousOn (fun t ht ↦ ?_)
      (left_mem_Icc.mpr hneg.le) (right_mem_Icc.mpr hneg.le) hneg
    rw [interior_Icc] at ht; rw [(hg_deriv t).deriv]
    have hmul := mul_lt_mul_of_neg_right (strictAntiOn_div_neg f x hneg ht.2 ht.1) ht.2
    rw [div_mul_cancel₀ _ ht.2.ne] at hmul; linarith
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) hg_cont.continuousOn (fun t ht ↦ ?_)
      (left_mem_Icc.mpr hpos.le) (right_mem_Icc.mpr hpos.le) hpos
    rw [interior_Icc] at ht; rw [(hg_deriv t).deriv]
    have hmul := mul_lt_mul_of_pos_right (strictMonoOn_div_pos f x ht.1 hpos ht.2) ht.1
    rw [div_mul_cancel₀ _ ht.1.ne'] at hmul; linarith

/-- Nonnegativity `0 ≤ nehariDensity f x u` for all `u : ℝ`. -/
theorem nehariDensity_nonneg (x : V) (u : ℝ) : 0 ≤ nehariDensity f x u := by
  by_cases hu : u = 0; · simp [hu]
  exact (nehariDensity_pos_of_ne_zero f x hu).le

private lemma rpow_sub_two_mul_self {t q : ℝ} (ht : 0 < t) : t ^ (q - 2) * t = t ^ (q - 1) := by
  rw [← Real.rpow_add_one ht.ne', show q - 2 + 1 = q - 1 by ring]
private lemma rpow_sub_two_mul_self_nonneg {t q : ℝ} (ht : 0 ≤ t) (hq : 2 < q) :
    t ^ (q - 2) * t = t ^ (q - 1) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [mul_zero, Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  · exact rpow_sub_two_mul_self hpos
private lemma rpow_sub_one_mul_self {t q : ℝ} (ht : 0 ≤ t) (hq : 1 < q) :
    t ^ (q - 1) * t = t ^ q := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [mul_zero, Real.zero_rpow (by linarith : q ≠ 0)]
  · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]

/-- Uniform $\varepsilon$-$C_\varepsilon$ bounds for `f` and `primitiveF`. -/
theorem exists_eps_growth_bound :
    ∃ q > (2 : ℝ), ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (x : V) (u : ℝ),
      |f x u| ≤ ε * |u| + C * |u| ^ (q - 1) ∧
        |primitiveF f x u| ≤ ε * u ^ 2 + C * |u| ^ q := by
  obtain ⟨a, ha, q, hq, hgrowth⟩ := IsNehariNonlinearity.exists_growth (f := f)
  refine ⟨q, hq, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, ho⟩ := IsNehariNonlinearity.littleO_zero (f := f) ε hε
  have hδpow : 0 < δ ^ (q - 2) := Real.rpow_pos_of_pos hδ (q - 2)
  set C : ℝ := a * (1 / δ ^ (q - 2) + 1)
  have hC : 0 < C := mul_pos ha (by positivity)
  have hf_bound : ∀ (x : V) (u : ℝ), |f x u| ≤ ε * |u| + C * |u| ^ (q - 1) := fun x u ↦ by
    by_cases hu : |u| ≤ δ
    · linarith [ho x u hu, show 0 ≤ C * |u| ^ (q - 1) by positivity]
    · push Not at hu
      have hu_pos : 0 < |u| := hδ.trans hu
      have hmul_le : δ ^ (q - 2) * |u| ≤ |u| ^ (q - 1) :=
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ.le hu.le (by linarith : 0 ≤ q - 2))
          hu_pos.le).trans_eq (rpow_sub_two_mul_self hu_pos)
      have hu_le : |u| ≤ (1 / δ ^ (q - 2)) * |u| ^ (q - 1) := by
        rwa [one_div_mul_eq_div, le_div_iff₀' hδpow]
      calc
        |f x u| ≤ a * (|u| + |u| ^ (q - 1)) := hgrowth x u
        _ ≤ a * ((1 / δ ^ (q - 2)) * |u| ^ (q - 1) + |u| ^ (q - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hu_le le_rfl) ha.le
        _ = C * |u| ^ (q - 1) := by dsimp [C]; ring
        _ ≤ ε * |u| + C * |u| ^ (q - 1) := le_add_of_nonneg_left (by positivity)
  refine ⟨C, hC, fun x u ↦ ⟨hf_bound x u, ?_⟩⟩
  rw [primitiveF_def, ← Real.norm_eq_abs]
  have hInt : ‖∫ s in (0 : ℝ)..u, f x s‖ ≤ (ε * |u| + C * |u| ^ (q - 1)) * |u - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_abs : |s| ≤ |u| := by
      rcases le_total 0 u with hu0 | hu0
      · rw [Set.uIoc_of_le hu0] at hs; rw [abs_of_pos hs.1, abs_of_nonneg hu0]; exact hs.2
      · rw [Set.uIoc_of_ge hu0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos hu0]; linarith [hs.1]
    rw [Real.norm_eq_abs]
    exact (hf_bound x s).trans (add_le_add (mul_le_mul_of_nonneg_left hs_abs hε.le)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg s) hs_abs (by linarith : 0 ≤ q - 1)) hC.le))
  calc
    ‖∫ s in (0 : ℝ)..u, f x s‖ ≤ (ε * |u| + C * |u| ^ (q - 1)) * |u - 0| := hInt
    _ = ε * |u| ^ 2 + C * (|u| ^ (q - 1) * |u|) := by rw [sub_zero]; ring
    _ = ε * u ^ 2 + C * |u| ^ q := by
      rw [sq_abs, rpow_sub_one_mul_self (abs_nonneg u) (by linarith : 1 < q)]

end Pointwise

section MeanValue
variable {V : Type*}

/-- Integral remainder formula `primitiveF f x (u + h) - primitiveF f x u - f x u * h =
∫ t in 0..1, (f x (u + t * h) - f x u) * h` for continuous `f x`. -/
theorem primitiveF_add_sub_sub_eq_integral {f : V → ℝ → ℝ} {x : V} (hf : Continuous (f x))
    (u h : ℝ) :
    primitiveF f x (u + h) - primitiveF f x u - f x u * h =
      ∫ t in (0 : ℝ)..1, (f x (u + t * h) - f x u) * h := by
  have hadj : primitiveF f x (u + h) - primitiveF f x u = ∫ s in u..(u + h), f x s := by
    rw [primitiveF_def, primitiveF_def, sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 u) (hf.intervalIntegrable u (u + h))).symm
  have hcomp : ∫ t in (0 : ℝ)..1, f x (u + t * h) * h = ∫ s in u..(u + h), f x s := by
    have hfun : (fun t : ℝ ↦ f x (u + t * h) * h) = fun t : ℝ ↦ h • f x (u + h * t) := by
      ext t; simp only [smul_eq_mul, mul_comm t h, mul_comm (f x _) h]
    rw [hfun, intervalIntegral.integral_smul,
      intervalIntegral.smul_integral_comp_add_mul (f x) h u, mul_zero, add_zero, mul_one]
  have hconst : ∫ t in (0 : ℝ)..1, (f x u * h) = f x u * h := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have hint₁ : IntervalIntegrable (fun t : ℝ ↦ f x (u + t * h) * h) volume 0 1 :=
    ((hf.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
      continuous_const).intervalIntegrable 0 1
  rw [hadj, ← hcomp, ← hconst,
    ← intervalIntegral.integral_sub hint₁ (continuous_const.intervalIntegrable 0 1)]
  congr 1; ext t; ring

/-- Absolute-value integral remainder identity and power-growth bound for `primitiveF`. -/
theorem abs_primitiveF_add_sub_sub_le {f : V → ℝ → ℝ} (hf_cont : ∀ x : V, Continuous (f x))
    {a q : ℝ} (ha : 0 < a) (hq : 2 < q)
    (hf : ∀ (x : V) (u : ℝ), |f x u| ≤ a * (|u| + |u| ^ (q - 1))) (x : V) (u h : ℝ) :
    |primitiveF f x (u + h) - primitiveF f x u - f x u * h| =
        |∫ t in (0 : ℝ)..1, (f x (u + t * h) - f x u) * h| ∧
      |primitiveF f x (u + h) - primitiveF f x u - f x u * h| ≤
        2 * a * ((|u| + |h|) + (|u| + |h|) ^ (q - 1)) * |h| := by
  have heq := congrArg abs (primitiveF_add_sub_sub_eq_integral (hf_cont x) u h)
  refine ⟨heq, ?_⟩
  rw [heq, ← Real.norm_eq_abs]
  set B : ℝ := 2 * a * ((|u| + |h|) + (|u| + |h|) ^ (q - 1)) * |h|
  have hInt : ‖∫ t in (0 : ℝ)..1, (f x (u + t * h) - f x u) * h‖ ≤ B * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_abs : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
    have hut : |u + t * h| ≤ |u| + |h| := (abs_add_le u (t * h)).trans
      (by rw [abs_mul]; linarith [mul_le_of_le_one_left (abs_nonneg h) ht_abs])
    have hu_le : |u| ≤ |u| + |h| := le_add_of_nonneg_right (abs_nonneg h)
    have hf₁ := (hf x (u + t * h)).trans (mul_le_mul_of_nonneg_left
      (add_le_add hut (Real.rpow_le_rpow (abs_nonneg _) hut (by linarith : 0 ≤ q - 1))) ha.le)
    have hf₂ := (hf x u).trans (mul_le_mul_of_nonneg_left
      (add_le_add hu_le (Real.rpow_le_rpow (abs_nonneg _) hu_le (by linarith : 0 ≤ q - 1))) ha.le)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hf₁ hf₂))
      (abs_nonneg h)).trans_eq (by dsimp [B]; ring)
  simpa using hInt

end MeanValue

/-! ### $C^1$ Nemytskii functional on $\ell^2(V)$ -/

section Nemytskii
variable {V : Type*}

private lemma exists_apply_ne_zero {u : lp (fun _ : V ↦ ℝ) 2} (hu : u ≠ 0) :
    ∃ x : V, u x ≠ 0 := by
  by_contra hall; push Not at hall; exact hu (lp.ext (funext hall))
private lemma abs_apply_le_norm (u : lp (fun _ : V ↦ ℝ) 2) (x : V) : |u x| ≤ ‖u‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) u x
private lemma hasSum_sq (u : lp (fun _ : V ↦ ℝ) 2) :
    HasSum (fun x : V ↦ (u x) ^ 2) (‖u‖ ^ 2) := by
  simpa [Real.norm_eq_abs, sq_abs] using lp.hasSum_norm (p := 2) (by norm_num) u
private lemma summable_sq (u : lp (fun _ : V ↦ ℝ) 2) : Summable (fun x : V ↦ (u x) ^ 2) :=
  (hasSum_sq u).summable
private lemma tsum_sq (u : lp (fun _ : V ↦ ℝ) 2) : ∑' x : V, (u x) ^ 2 = ‖u‖ ^ 2 :=
  (hasSum_sq u).tsum_eq
private lemma holderConjugate_two_two :
    Real.HolderConjugate (2 : ℝ≥0∞).toReal (2 : ℝ≥0∞).toReal := by
  rw [Real.holderConjugate_iff]; norm_num
private lemma summable_abs_mul (u v : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun x : V ↦ |u x| * |v x|) := by
  simpa only [Real.norm_eq_abs] using lp.summable_mul holderConjugate_two_two u v
private lemma tsum_abs_mul_le (u v : lp (fun _ : V ↦ ℝ) 2) :
    ∑' x : V, |u x| * |v x| ≤ ‖u‖ * ‖v‖ := by
  simpa only [Real.norm_eq_abs] using lp.tsum_mul_le_mul_norm' holderConjugate_two_two u v
private lemma abs_tsum_le_tsum_abs {ι : Type*} {g : ι → ℝ} (hg : Summable (fun i ↦ |g i|)) :
    |∑' i : ι, g i| ≤ ∑' i : ι, |g i| := by
  have hnorm : Summable (fun i : ι ↦ ‖g i‖) := by simpa only [Real.norm_eq_abs] using hg
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := g) hnorm
private lemma tsum_subtype_le_tsum {g : V → ℝ} (hg : Summable g) (hnonneg : ∀ x : V, 0 ≤ g x)
    (S : Set V) : (∑' x : S, g x) ≤ ∑' x : V, g x := by
  rw [_root_.tsum_subtype S g]
  exact (hg.indicator S).tsum_le_tsum (fun x ↦ Set.indicator_le_self' (fun y _ ↦ hnonneg y) x) hg
private lemma tsum_compl_finset_le_tsum {g : V → ℝ} (hg : Summable g)
    (hnonneg : ∀ x : V, 0 ≤ g x) (S : Finset V) :
    (∑' x : {x : V // x ∉ S}, g x.1) ≤ ∑' x : V, g x := by
  have h0 : 0 ≤ ∑ x ∈ S, g x := Finset.sum_nonneg fun x _ ↦ hnonneg x
  linarith [hg.sum_add_tsum_subtype_compl S]
private lemma abs_rpow_le_norm_rpow_mul_abs {q : ℝ} (hq : 2 < q) (u : lp (fun _ : V ↦ ℝ) 2)
    (x : V) : |u x| ^ (q - 1) ≤ ‖u‖ ^ (q - 2) * |u x| :=
  (rpow_sub_two_mul_self_nonneg (abs_nonneg _) hq).symm.trans_le (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (abs_apply_le_norm u x) (by linarith : 0 ≤ q - 2))
    (abs_nonneg _))
private lemma abs_rpow_le_norm_rpow_mul_sq {q : ℝ} (hq : 2 < q) (u : lp (fun _ : V ↦ ℝ) 2)
    (x : V) : |u x| ^ q ≤ ‖u‖ ^ (q - 2) * (u x) ^ 2 := by
  calc
    |u x| ^ q = |u x| ^ (q - 1) * |u x| :=
      (rpow_sub_one_mul_self (abs_nonneg (u x)) (by linarith : 1 < q)).symm
    _ ≤ (‖u‖ ^ (q - 2) * |u x|) * |u x| :=
      mul_le_mul_of_nonneg_right (abs_rpow_le_norm_rpow_mul_abs hq u x) (abs_nonneg (u x))
    _ = ‖u‖ ^ (q - 2) * (u x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- The Nemytskii potential `I(u) = ∑' x, primitiveF f x (u x)` on `lp (fun _ : V ↦ ℝ) 2`. -/
noncomputable def l2Nemytskii (f : V → ℝ → ℝ) (u : lp (fun _ : V ↦ ℝ) 2) : ℝ :=
  ∑' x : V, primitiveF f x (u x)
theorem l2Nemytskii_def (f : V → ℝ → ℝ) (u : lp (fun _ : V ↦ ℝ) 2) :
    l2Nemytskii f u = ∑' x : V, primitiveF f x (u x) := rfl
@[simp, grind =] theorem l2Nemytskii_zero (f : V → ℝ → ℝ) : l2Nemytskii f 0 = 0 := by
  simp [l2Nemytskii_def]

variable (f : V → ℝ → ℝ) [IsNehariNonlinearity f]

/-- Absolute summability of `x ↦ primitiveF f x (u x)` for `u ∈ ℓ²(V)`. -/
theorem summable_abs_primitiveF (u : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun x : V ↦ |primitiveF f x (u x)|) := by
  obtain ⟨q, hq, hbound⟩ := exists_eps_growth_bound f
  obtain ⟨C, hC, hCbound⟩ := hbound 1 zero_lt_one
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
    ((summable_sq u).mul_left (1 + C * ‖u‖ ^ (q - 2)))
  exact ((hCbound x (u x)).2).trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (abs_rpow_le_norm_rpow_mul_sq hq u x) hC.le)).trans_eq (by ring))

/-- Summability of `x ↦ primitiveF f x (u x)` for `u ∈ ℓ²(V)`. -/
theorem summable_primitiveF (u : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun x : V ↦ primitiveF f x (u x)) := (summable_abs_primitiveF f u).of_abs

/-- Nemytskii superposition `x ↦ f x (u x)` maps `ℓ²(V)` into `ℓ²(V)`. -/
theorem memℓp_comp (u : lp (fun _ : V ↦ ℝ) 2) : Memℓp (fun x : V ↦ f x (u x)) 2 := by
  obtain ⟨a, ha, q, hq, hgrowth⟩ := IsNehariNonlinearity.exists_growth (f := f)
  refine Memℓp.mono (u.2.norm.const_mul (a * (1 + ‖u‖ ^ (q - 2)))) fun x ↦ ?_
  simp only [Real.norm_eq_abs]
  exact (hgrowth x (u x)).trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (abs_rpow_le_norm_rpow_mul_abs hq u x)) ha.le).trans_eq (by ring))

/-- Absolute summability of `x ↦ f x (u x) * v x` for `u, v ∈ ℓ²(V)`. -/
theorem summable_abs_f_mul (u v : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun x : V ↦ |f x (u x) * v x|) := by
  let fu : lp (fun _ : V ↦ ℝ) 2 := ⟨fun x ↦ f x (u x), memℓp_comp f u⟩
  simpa only [abs_mul] using summable_abs_mul fu v

/-- Summability of `x ↦ f x (u x) * v x` for `u, v ∈ ℓ²(V)`. -/
theorem summable_f_mul (u v : lp (fun _ : V ↦ ℝ) 2) : Summable (fun x : V ↦ f x (u x) * v x) :=
  (summable_abs_f_mul f u v).of_abs

/-- Summability of `x ↦ nehariDensity f x (u x)` for `u ∈ ℓ²(V)`. -/
theorem summable_nehariDensity (u : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun x : V ↦ nehariDensity f x (u x)) := by
  simpa only [nehariDensity_def, mul_assoc] using
    ((summable_f_mul f u u).mul_left (1 / 2 : ℝ)).sub (summable_primitiveF f u)

/-- Nonnegativity of the Nemytskii potential `0 ≤ l2Nemytskii f u`. -/
theorem l2Nemytskii_nonneg (u : lp (fun _ : V ↦ ℝ) 2) : 0 ≤ l2Nemytskii f u :=
  tsum_nonneg fun x ↦ primitiveF_nonneg f x (u x)

/-- Pointwise lower bound `primitiveF f x (u x) ≤ l2Nemytskii f u` at each vertex `x : V`. -/
theorem primitiveF_le_l2Nemytskii (u : lp (fun _ : V ↦ ℝ) 2) (x : V) :
    primitiveF f x (u x) ≤ l2Nemytskii f u :=
  (summable_primitiveF f u).le_tsum x fun y _ ↦ primitiveF_nonneg f y (u y)

/-- Strict positivity `0 < l2Nemytskii f u` for every nonzero `u ∈ ℓ²(V)`. -/
theorem l2Nemytskii_pos_of_ne_zero {u : lp (fun _ : V ↦ ℝ) 2} (hu : u ≠ 0) :
    0 < l2Nemytskii f u := by
  obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hu
  exact (primitiveF_pos_of_ne_zero f x₀ hx₀).trans_le (primitiveF_le_l2Nemytskii f u x₀)

/-- Operator-norm bound for the Nemytskii directional functional `v ↦ ∑' x, f x (u x) * v x`. -/
theorem exists_bound_f_mul (u : lp (fun _ : V ↦ ℝ) 2) :
    ∃ C : ℝ, ∀ v : lp (fun _ : V ↦ ℝ) 2, ‖∑' x : V, f x (u x) * v x‖ ≤ C * ‖v‖ := by
  let fu : lp (fun _ : V ↦ ℝ) 2 := ⟨fun x ↦ f x (u x), memℓp_comp f u⟩
  refine ⟨‖fu‖, fun v ↦ ?_⟩; rw [Real.norm_eq_abs]
  have heq : (∑' x : V, |f x (u x) * v x|) = ∑' x : V, |fu x| * |v x| := by
    congr 1; ext x; exact abs_mul (f x (u x)) (v x)
  exact (abs_tsum_le_tsum_abs (summable_abs_f_mul f u v)).trans
    (heq.trans_le (tsum_abs_mul_le fu v))

/-- Continuous linear functional `v ↦ ∑' x, f x (u x) * v x` representing the Fréchet derivative of
`l2Nemytskii f` at `u : lp (fun _ : V ↦ ℝ) 2`. -/
noncomputable def l2NemytskiiDeriv (u : lp (fun _ : V ↦ ℝ) 2) : lp (fun _ : V ↦ ℝ) 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun v ↦ ∑' x : V, f x (u x) * v x
      map_add' := fun v₁ v₂ ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_f_mul f u v₁).tsum_add (summable_f_mul f u v₂)
      map_smul' := fun c v ↦ by
        have h : ∀ x : V, f x (u x) * ((c • v) x) = c * (f x (u x) * v x) := fun x ↦ by
          change f x (u x) * (c * v x) = c * (f x (u x) * v x); ring
        simp only [RingHom.id_apply, smul_eq_mul]; simp_rw [h, tsum_mul_left] }
    (exists_bound_f_mul f u)
@[simp, grind =] theorem l2NemytskiiDeriv_apply (u v : lp (fun _ : V ↦ ℝ) 2) :
    l2NemytskiiDeriv f u v = ∑' x : V, f x (u x) * v x := rfl
theorem l2NemytskiiDeriv_def (u v : lp (fun _ : V ↦ ℝ) 2) :
    l2NemytskiiDeriv f u v = ∑' x : V, f x (u x) * v x := rfl
@[simp, grind =] theorem l2NemytskiiDeriv_zero : l2NemytskiiDeriv f 0 = 0 := by
  ext v; simp [nehari_apply_zero]

/-- Identity `(1 / 2) * l2NemytskiiDeriv f u u - l2Nemytskii f u =
∑' x, nehariDensity f x (u x)`. -/
theorem tsum_nehariDensity_eq (u : lp (fun _ : V ↦ ℝ) 2) :
    ∑' x : V, nehariDensity f x (u x) =
      (1 / 2 : ℝ) * l2NemytskiiDeriv f u u - l2Nemytskii f u := by
  have h1 := (summable_f_mul f u u).mul_left (1 / 2 : ℝ)
  have heq : (fun x : V ↦ nehariDensity f x (u x)) =
      fun x ↦ (1 / 2 : ℝ) * (f x (u x) * u x) - primitiveF f x (u x) := by
    ext x; rw [nehariDensity_def, mul_assoc]
  rw [heq, h1.tsum_sub (summable_primitiveF f u), tsum_mul_left, l2NemytskiiDeriv_apply,
    l2Nemytskii_def]

/-- Fréchet differentiability of `l2Nemytskii f` on `lp (fun _ : V ↦ ℝ) 2` with derivative
`l2NemytskiiDeriv f u`. -/
theorem hasFDerivAt_l2Nemytskii (u : lp (fun _ : V ↦ ℝ) 2) :
    HasFDerivAt (l2Nemytskii f) (l2NemytskiiDeriv f u) u := by
  classical
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]; intro ε hε
  obtain ⟨a, ha, q, hq, hgrowth⟩ := IsNehariNonlinearity.exists_growth (f := f)
  set K : ℝ := 2 * a * (1 + (‖u‖ + 1) ^ (q - 2))
  have hK : 0 < K := mul_pos (by linarith) (by positivity)
  obtain ⟨S, hS⟩ := (Metric.tendsto_nhds.mp (lp.hasSum_single (by norm_num) u)
    (ε / (3 * K)) (div_pos hε (by positivity))).exists
  set uTail : lp (fun _ : V ↦ ℝ) 2 := u - ∑ x ∈ S, lp.single 2 x (u x)
  have huTail_norm : ‖uTail‖ < ε / (3 * K) := by rw [dist_eq_norm] at hS; rwa [← norm_neg, neg_sub]
  have hfin_fderiv : HasFDerivAt (fun w : lp (fun _ : V ↦ ℝ) 2 ↦ ∑ x ∈ S, primitiveF f x (w x))
      (∑ x ∈ S, f x (u x) • lp.evalCLM ℝ (fun _ : V ↦ ℝ) 2 x) u :=
    HasFDerivAt.fun_sum fun x _ ↦ ((hasDerivAt_primitiveF f x (u x)).comp_hasFDerivAt u
      (lp.evalCLM ℝ (fun _ : V ↦ ℝ) 2 x).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hfin_o : ∀ᶠ h : lp (fun _ : V ↦ ℝ) 2 in 𝓝 0,
      |∑ x ∈ S, (primitiveF f x (u x + h x) - primitiveF f x (u x) - f x (u x) * h x)| ≤
        (ε / 3) * ‖h‖ := by
    filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.mp hfin_fderiv).bound
      (by positivity : 0 < ε / 3)] with h hh
    have happly : (∑ x ∈ S, f x (u x) • lp.evalCLM ℝ (fun _ : V ↦ ℝ) 2 x) h =
        ∑ x ∈ S, f x (u x) * h x := by rw [FunLike.coe_sum, Finset.sum_apply]; rfl
    have hadd : ∀ x : V, (u + h) x = u x + h x := fun _ ↦ rfl
    have hrew : (∑ x ∈ S, primitiveF f x ((u + h) x)) - (∑ x ∈ S, primitiveF f x (u x)) -
        (∑ x ∈ S, f x (u x) • lp.evalCLM ℝ (fun _ : V ↦ ℝ) 2 x) h =
        ∑ x ∈ S, (primitiveF f x (u x + h x) - primitiveF f x (u x) - f x (u x) * h x) := by
      simp only [happly, hadd, Finset.sum_sub_distrib]
    rwa [Real.norm_eq_abs, hrew] at hh
  set δ₁ : ℝ := min 1 (ε / (3 * K))
  filter_upwards [hfin_o, Metric.closedBall_mem_nhds (0 : lp (fun _ : V ↦ ℝ) 2)
    (lt_min zero_lt_one (div_pos hε (by positivity)) : 0 < δ₁)] with h hh₁ hh₂
  have hh_norm : ‖h‖ ≤ δ₁ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hh₂
  have hh_le_one : ‖h‖ ≤ 1 := hh_norm.trans (min_le_left _ _)
  have hh_le_eps : ‖h‖ ≤ ε / (3 * K) := hh_norm.trans (min_le_right _ _)
  let r : V → ℝ := fun x ↦ primitiveF f x (u x + h x) - primitiveF f x (u x) - f x (u x) * h x
  have hr_sum : Summable (fun x : V ↦ |r x|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun x ↦ (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl))
      (((summable_abs_primitiveF f (u + h)).add (summable_abs_primitiveF f u)).add
        (summable_abs_f_mul f u h))
  have hr_tsum :
      l2Nemytskii f (u + h) - l2Nemytskii f u - l2NemytskiiDeriv f u h = ∑' x : V, r x := by
    rw [l2Nemytskii_def, l2Nemytskii_def, l2NemytskiiDeriv_apply,
      ← (summable_primitiveF f (u + h)).tsum_sub (summable_primitiveF f u),
      ← ((summable_primitiveF f (u + h)).sub (summable_primitiveF f u)).tsum_sub
        (summable_f_mul f u h)]
    rfl
  have hr_pw : ∀ x : V, |r x| ≤ K * (|u x| * |h x| + (h x) ^ 2) := fun x ↦ by
    have hmvt := (abs_primitiveF_add_sub_sub_le IsNehariNonlinearity.continuous_snd ha hq hgrowth
      x (u x) (h x)).2
    have hsum_le := add_le_add (abs_apply_le_norm u x) ((abs_apply_le_norm h x).trans hh_le_one)
    have hpow : (|u x| + |h x|) ^ (q - 1) ≤ (‖u‖ + 1) ^ (q - 2) * (|u x| + |h x|) :=
      (rpow_sub_two_mul_self_nonneg (by positivity) hq).symm.trans_le (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hsum_le (by linarith : 0 ≤ q - 2)) (by positivity))
    calc
      |r x| ≤ 2 * a * ((|u x| + |h x|) + (|u x| + |h x|) ^ (q - 1)) * |h x| := hmvt
      _ ≤ 2 * a * ((|u x| + |h x|) + (‖u‖ + 1) ^ (q - 2) * (|u x| + |h x|)) * |h x| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) (by positivity)) (abs_nonneg _)
      _ = K * (|u x| * |h x| + (h x) ^ 2) := by rw [← sq_abs]; dsimp [K]; ring
  have htail : ∑' x : {x : V // x ∉ S}, |r x| ≤ K * ‖uTail‖ * ‖h‖ + K * ‖h‖ ^ 2 := by
    have huTail_eq : ∀ x : {x : V // x ∉ S}, |u x.1| = |uTail x.1| := by
      rintro ⟨x, hx⟩
      have hsum_zero : (∑ i ∈ S, lp.single 2 i (u i)) x = 0 := by
        rw [lp.coeFn_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i hi ↦
          lp.single_apply_ne (E := fun _ : V ↦ ℝ) 2 i (u i) (ne_of_mem_of_not_mem hi hx).symm
      have hval : uTail x = u x - (∑ i ∈ S, lp.single 2 i (u i)) x := rfl
      rw [hval, hsum_zero, sub_zero]
    have hsub1 : Summable (fun x : {x : V // x ∉ S} ↦ |uTail x.1| * |h x.1|) :=
      (summable_abs_mul uTail h).subtype (fun x ↦ x ∉ S)
    have hsub2 : Summable (fun x : {x : V // x ∉ S} ↦ (h x.1) ^ 2) :=
      (summable_sq h).subtype (fun x ↦ x ∉ S)
    have hlin : (∑' x : {x : V // x ∉ S}, K * (|uTail x.1| * |h x.1| + (h x.1) ^ 2)) =
        K * ((∑' x : {x : V // x ∉ S}, |uTail x.1| * |h x.1|) +
          ∑' x : {x : V // x ∉ S}, (h x.1) ^ 2) :=
      tsum_mul_left.trans (congrArg (K * ·) (hsub1.tsum_add hsub2))
    calc
      ∑' x : {x : V // x ∉ S}, |r x.1|
        ≤ ∑' x : {x : V // x ∉ S}, K * (|uTail x.1| * |h x.1| + (h x.1) ^ 2) :=
          (hr_sum.subtype _).tsum_le_tsum (fun x ↦ huTail_eq x ▸ hr_pw x.1)
            ((hsub1.add hsub2).mul_left K)
      _ = K * ((∑' x : {x : V // x ∉ S}, |uTail x.1| * |h x.1|) +
            ∑' x : {x : V // x ∉ S}, (h x.1) ^ 2) := hlin
      _ ≤ K * (‖uTail‖ * ‖h‖ + ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add
            ((tsum_compl_finset_le_tsum (summable_abs_mul uTail h) (fun _ ↦ by positivity) S).trans
              (tsum_abs_mul_le uTail h))
            ((tsum_compl_finset_le_tsum (summable_sq h) (fun _ ↦ sq_nonneg _) S).trans
              (tsum_sq h).le)) hK.le
      _ = K * ‖uTail‖ * ‖h‖ + K * ‖h‖ ^ 2 := by ring
  rw [Real.norm_eq_abs, hr_tsum, ← hr_sum.of_abs.sum_add_tsum_subtype_compl S]
  have habs_tail := abs_tsum_le_tsum_abs (hr_sum.subtype (fun x ↦ x ∉ S))
  have hK1 : K * ‖uTail‖ ≤ ε / 3 := by
    linarith [mul_le_mul_of_nonneg_left huTail_norm.le hK.le,
      show K * (ε / (3 * K)) = ε / 3 by field_simp]
  have hK2 : K * ‖h‖ ≤ ε / 3 := by
    linarith [mul_le_mul_of_nonneg_left hh_le_eps hK.le,
      show K * (ε / (3 * K)) = ε / 3 by field_simp]
  calc
    |(∑ x ∈ S, r x) + ∑' x : {x : V // x ∉ S}, r x.1|
      ≤ |∑ x ∈ S, r x| + |∑' x : {x : V // x ∉ S}, r x.1| := abs_add_le _ _
    _ ≤ (ε / 3) * ‖h‖ + (K * ‖uTail‖ * ‖h‖ + K * ‖h‖ ^ 2) :=
        add_le_add hh₁ (habs_tail.trans htail)
    _ = (ε / 3 + K * ‖uTail‖ + K * ‖h‖) * ‖h‖ := by ring
    _ ≤ (ε / 3 + ε / 3 + ε / 3) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl hK1) hK2) (norm_nonneg h)
    _ = ε * ‖h‖ := by ring

@[simp, grind =] theorem fderiv_l2Nemytskii (u : lp (fun _ : V ↦ ℝ) 2) :
    fderiv ℝ (l2Nemytskii f) u = l2NemytskiiDeriv f u :=
  (hasFDerivAt_l2Nemytskii f u).fderiv

/-- Continuity of the derivative map `u ↦ l2NemytskiiDeriv f u` in operator norm on `ℓ²(V)`. -/
theorem continuous_l2NemytskiiDeriv : Continuous (l2NemytskiiDeriv f) := by
  rw [continuous_iff_continuousAt]; intro u₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨a, ha, q, hq, hgrowth⟩ := IsNehariNonlinearity.exists_growth (f := f)
  set M : ℝ := a * (1 + (‖u₀‖ + 1) ^ (q - 2))
  have hM : 0 < M := mul_pos ha (by positivity)
  obtain ⟨S, hS⟩ :=
    (Metric.tendsto_nhds.mp (hasSum_sq u₀) (ε ^ 2 / (24 * M ^ 2)) (by positivity)).exists
  rw [Real.dist_eq] at hS
  have htail_u₀ : ‖u₀‖ ^ 2 - ∑ x ∈ S, (u₀ x) ^ 2 ≤ ε ^ 2 / (24 * M ^ 2) := by
    linarith [neg_abs_le ((∑ x ∈ S, (u₀ x) ^ 2) - ‖u₀‖ ^ 2), hS]
  have hfin_cont : Continuous (fun u : lp (fun _ : V ↦ ℝ) 2 ↦
      ∑ x ∈ S, (f x (u x) - f x (u₀ x)) ^ 2) :=
    continuous_finsetSum S fun x _ ↦ (((IsNehariNonlinearity.continuous_snd x).comp
      (lp.lipschitzWith_one_eval (E := fun _ : V ↦ ℝ) 2 x).continuous).sub continuous_const).pow 2
  have hfin_nhds : ∀ᶠ u : lp (fun _ : V ↦ ℝ) 2 in 𝓝 u₀,
      ∑ x ∈ S, (f x (u x) - f x (u₀ x)) ^ 2 < ε ^ 2 / 4 :=
    hfin_cont.continuousAt.eventually ((by simp : (∑ x ∈ S, (f x (u₀ x) - f x (u₀ x)) ^ 2) = 0) ▸
      Iio_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 4))
  obtain ⟨δ₀, hδ₀, hfin_ball⟩ := Metric.eventually_nhds_iff.mp hfin_nhds
  set δ : ℝ := min (min 1 δ₀) (ε / (4 * M))
  refine ⟨δ, lt_min (lt_min zero_lt_one hδ₀) (by positivity), fun {u} hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hu_one : ‖u - u₀‖ < 1 := hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu_δ₀ : dist u u₀ < δ₀ := by
    rw [dist_eq_norm]; exact hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hu_eps : ‖u - u₀‖ < ε / (4 * M) := hdist.trans_le (min_le_right _ _)
  have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 :=
    (by abel_nf : ‖u‖ = ‖u₀ + (u - u₀)‖).trans_le ((norm_add_le _ _).trans (by linarith))
  obtain ⟨d, hd_apply⟩ : ∃ d : lp (fun _ : V ↦ ℝ) 2, ∀ x : V, d x = f x (u x) - f x (u₀ x) :=
    ⟨⟨fun x ↦ f x (u x) - f x (u₀ x), (memℓp_comp f u).sub (memℓp_comp f u₀)⟩, fun _ ↦ rfl⟩
  have hop : ‖l2NemytskiiDeriv f u - l2NemytskiiDeriv f u₀‖ ≤ ‖d‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg d) fun v ↦ ?_
    rw [sub_apply, Real.norm_eq_abs, l2NemytskiiDeriv_apply, l2NemytskiiDeriv_apply,
      ← (summable_f_mul f u v).tsum_sub (summable_f_mul f u₀ v)]
    have hrew : (fun x : V ↦ f x (u x) * v x - f x (u₀ x) * v x) = fun x : V ↦ d x * v x := by
      ext x; rw [hd_apply x, sub_mul]
    rw [hrew]
    have hd_mul : Summable (fun x : V ↦ |d x * v x|) := by
      simpa only [abs_mul] using summable_abs_mul d v
    have heq : (∑' x : V, |d x * v x|) = ∑' x : V, |d x| * |v x| := by
      congr 1; ext x; exact abs_mul (d x) (v x)
    exact (abs_tsum_le_tsum_abs hd_mul).trans (heq.trans_le (tsum_abs_mul_le d v))
  have hf_le : ∀ w : lp (fun _ : V ↦ ℝ) 2, ‖w‖ ≤ ‖u₀‖ + 1 → ∀ x : V, |f x (w x)| ≤ M * |w x| :=
    fun w hw x ↦ (hgrowth x (w x)).trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((abs_rpow_le_norm_rpow_mul_abs hq w x).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg w) hw (by linarith : 0 ≤ q - 2)) (abs_nonneg _))))
          ha.le).trans_eq (by dsimp [M]; ring))
  have hd_pw : ∀ x : V, (d x) ^ 2 ≤ 6 * M ^ 2 * (u₀ x) ^ 2 + 4 * M ^ 2 * ((u - u₀) x) ^ 2 := by
    intro x
    have h1 : (f x (u x)) ^ 2 ≤ M ^ 2 * (u x) ^ 2 := by
      simpa [mul_pow, sq_abs, ← sq] using mul_self_le_mul_self (abs_nonneg _) (hf_le u hu_norm x)
    have h2 : (f x (u₀ x)) ^ 2 ≤ M ^ 2 * (u₀ x) ^ 2 := by
      simpa [mul_pow, sq_abs, ← sq] using
        mul_self_le_mul_self (abs_nonneg _) (hf_le u₀ (by linarith) x)
    have h3 : (d x) ^ 2 ≤ 2 * (f x (u x)) ^ 2 + 2 * (f x (u₀ x)) ^ 2 := by
      rw [hd_apply x]; linarith [sq_nonneg (f x (u x) + f x (u₀ x))]
    have h4 : (u x) ^ 2 ≤ 2 * (u₀ x) ^ 2 + 2 * ((u - u₀) x) ^ 2 := by
      have hsub : (u - u₀) x = u x - u₀ x := rfl
      rw [hsub]; linarith [sq_nonneg (u₀ x - (u x - u₀ x))]
    linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg M)]
  have hsplit : ‖d‖ ^ 2 = (∑ x ∈ S, (d x) ^ 2) + ∑' x : {x : V // x ∉ S}, (d x.1) ^ 2 := by
    rw [← tsum_sq d, ← (summable_sq d).sum_add_tsum_subtype_compl S]
  have htail_u₀_eq : ∑' x : {x : V // x ∉ S}, (u₀ x.1) ^ 2 = ‖u₀‖ ^ 2 - ∑ x ∈ S, (u₀ x) ^ 2 := by
    linarith [(summable_sq u₀).sum_add_tsum_subtype_compl S, tsum_sq u₀]
  have hs0 : Summable (fun x : {x : V // x ∉ S} ↦ (d x.1) ^ 2) :=
    (summable_sq d).subtype (fun x ↦ x ∉ S)
  have hs1 : Summable (fun x : {x : V // x ∉ S} ↦ (u₀ x.1) ^ 2) :=
    (summable_sq u₀).subtype (fun x ↦ x ∉ S)
  have hs2 : Summable (fun x : {x : V // x ∉ S} ↦ ((u - u₀) x.1) ^ 2) :=
    (summable_sq (u - u₀)).subtype (fun x ↦ x ∉ S)
  have htail_lin :
      (∑' x : {x : V // x ∉ S}, (6 * M ^ 2 * (u₀ x.1) ^ 2 + 4 * M ^ 2 * ((u - u₀) x.1) ^ 2)) =
        6 * M ^ 2 * (∑' x : {x : V // x ∉ S}, (u₀ x.1) ^ 2) +
          4 * M ^ 2 * ∑' x : {x : V // x ∉ S}, ((u - u₀) x.1) ^ 2 :=
    ((hs1.mul_left (6 * M ^ 2)).tsum_add (hs2.mul_left (4 * M ^ 2))).trans
      (congrArg₂ (· + ·) tsum_mul_left tsum_mul_left)
  have htail_bound : ∑' x : {x : V // x ∉ S}, (d x.1) ^ 2 ≤
      6 * M ^ 2 * (‖u₀‖ ^ 2 - ∑ x ∈ S, (u₀ x) ^ 2) + 4 * M ^ 2 * ‖u - u₀‖ ^ 2 := by
    refine (Summable.tsum_le_tsum (fun x : {x : V // x ∉ S} ↦ hd_pw x.1) hs0
      ((hs1.mul_left (6 * M ^ 2)).add (hs2.mul_left (4 * M ^ 2)))).trans (htail_lin.trans_le ?_)
    rw [htail_u₀_eq, ← tsum_sq (u - u₀)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (tsum_compl_finset_le_tsum (summable_sq (u - u₀)) (fun _ ↦ sq_nonneg _) S) (by positivity))
  have h1 : ∑ x ∈ S, (d x) ^ 2 < ε ^ 2 / 4 := by simpa only [hd_apply] using hfin_ball hu_δ₀
  have h2 : 6 * M ^ 2 * (‖u₀‖ ^ 2 - ∑ x ∈ S, (u₀ x) ^ 2) ≤ ε ^ 2 / 4 := by
    linarith [mul_le_mul_of_nonneg_left htail_u₀ (by positivity : 0 ≤ 6 * M ^ 2),
      show 6 * M ^ 2 * (ε ^ 2 / (24 * M ^ 2)) = ε ^ 2 / 4 by field_simp; ring]
  have h3 : 4 * M ^ 2 * ‖u - u₀‖ ^ 2 < ε ^ 2 / 4 := by
    linarith [mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith [norm_nonneg (u - u₀)]) hu_eps)
      (by positivity : 0 < 4 * M ^ 2), show 4 * M ^ 2 * (ε / (4 * M)) ^ 2 = ε ^ 2 / 4 by field_simp]
  have hd_le := hsplit.trans_le (add_le_add le_rfl htail_bound)
  have hd_sq : ‖d‖ ^ 2 < ε ^ 2 := by linarith [sq_pos_of_pos hε]
  have hd_lt : ‖d‖ < ε := by
    simpa only [abs_of_nonneg (norm_nonneg d), abs_of_pos hε] using sq_lt_sq.mp hd_sq
  exact hop.trans_lt hd_lt

/-- The Nemytskii functional `l2Nemytskii f` is $C^1$ on `lp (fun _ : V ↦ ℝ) 2`. -/
theorem contDiff_l2Nemytskii : ContDiff ℝ 1 (l2Nemytskii f) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun u ↦ (hasFDerivAt_l2Nemytskii f u).differentiableAt, ?_⟩
  rw [funext (fderiv_l2Nemytskii f)]; exact continuous_l2NemytskiiDeriv f

/-! ### Nehari manifold variational properties on $\ell^2(V)$ -/

/-- Explicit small-norm operator bound `‖l2NemytskiiDeriv f u‖ ≤ ε * ‖u‖` for `‖u‖ ≤ δ`. -/
theorem exists_norm_l2NemytskiiDeriv_le :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u : lp (fun _ : V ↦ ℝ) 2,
      ‖u‖ ≤ δ → ‖l2NemytskiiDeriv f u‖ ≤ ε * ‖u‖ := by
  intro ε hε
  obtain ⟨q, hq, hbound⟩ := exists_eps_growth_bound f
  obtain ⟨C, hC, hCbound⟩ := hbound (ε / 2) (half_pos hε)
  set δ : ℝ := (ε / (2 * C)) ^ (1 / (q - 2))
  refine ⟨δ, Real.rpow_pos_of_pos (by positivity) _, fun u hu ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [Real.norm_eq_abs, l2NemytskiiDeriv_apply]
  have hpow : C * ‖u‖ ^ (q - 2) ≤ ε / 2 := by
    have h1 := Real.rpow_le_rpow (norm_nonneg u) hu (by linarith : 0 ≤ q - 2)
    have h2 : δ ^ (q - 2) = ε / (2 * C) := by
      dsimp [δ]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : q - 2 ≠ 0),
        Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (h1.trans_eq h2) hC.le).trans_eq (by field_simp)
  have hpw : ∀ x : V, |f x (u x) * v x| ≤ (ε / 2 + C * ‖u‖ ^ (q - 2)) * (|u x| * |v x|) := by
    intro x; rw [abs_mul]
    have hf_le : |f x (u x)| ≤ (ε / 2 + C * ‖u‖ ^ (q - 2)) * |u x| :=
      ((hCbound x (u x)).1).trans ((add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (abs_rpow_le_norm_rpow_mul_abs hq u x) hC.le)).trans_eq
          (by ring))
    exact (mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)).trans_eq (by ring)
  calc
    |∑' x : V, f x (u x) * v x| ≤ ∑' x : V, |f x (u x) * v x| :=
      abs_tsum_le_tsum_abs (summable_abs_f_mul f u v)
    _ ≤ ∑' x : V, (ε / 2 + C * ‖u‖ ^ (q - 2)) * (|u x| * |v x|) :=
      (summable_abs_f_mul f u v).tsum_le_tsum hpw ((summable_abs_mul u v).mul_left _)
    _ = (ε / 2 + C * ‖u‖ ^ (q - 2)) * ∑' x : V, |u x| * |v x| := tsum_mul_left
    _ ≤ (ε / 2 + ε / 2) * (‖u‖ * ‖v‖) :=
      mul_le_mul (add_le_add le_rfl hpow) (tsum_abs_mul_le u v)
        (tsum_nonneg fun _ ↦ by positivity) (by positivity)
    _ = ε * ‖u‖ * ‖v‖ := by ring

/-- Small-norm asymptotic `l2NemytskiiDeriv f =o[𝓝 0] id` on `lp (fun _ : V ↦ ℝ) 2`. -/
theorem l2NemytskiiDeriv_isLittleO : l2NemytskiiDeriv f =o[𝓝 0] id := by
  rw [isLittleO_iff]; intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exists_norm_l2NemytskiiDeriv_le f ε hε
  filter_upwards [Metric.closedBall_mem_nhds (0 : lp (fun _ : V ↦ ℝ) 2) hδ] with u hu
  exact hbound u (by simpa only [Metric.mem_closedBall, dist_zero_right] using hu)

/-- Strict monotonicity of `s ↦ l2NemytskiiDeriv f (s • u) u / s` on `(0, ∞)` for `u ≠ 0`. -/
theorem strictMonoOn_l2Nemytskii_ray {u : lp (fun _ : V ↦ ℝ) 2} (hu : u ≠ 0) :
    StrictMonoOn (fun s : ℝ ↦ l2NemytskiiDeriv f (s • u) u / s) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hs; dsimp only
  obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hu
  let g₁ : V → ℝ := fun x ↦ f x (s₁ * u x) * u x / s₁
  let g₂ : V → ℝ := fun x ↦ f x (s₂ * u x) * u x / s₂
  have hg₁ : Summable g₁ := (summable_f_mul f (s₁ • u) u).div_const s₁
  have hg₂ : Summable g₂ := (summable_f_mul f (s₂ • u) u).div_const s₂
  have hle : ∀ x : V, 0 ≤ g₂ x - g₁ x := fun x ↦ by
    by_cases hux : u x = 0; · simp [g₁, g₂, hux]
    exact sub_nonneg.mpr (strictMonoOn_ray_quotient f x hux hs₁ hs₂ hs).le
  have hlt₀ : 0 < g₂ x₀ - g₁ x₀ := sub_pos.mpr (strictMonoOn_ray_quotient f x₀ hx₀ hs₁ hs₂ hs)
  have hdiff_pos : 0 < ∑' x : V, g₂ x - ∑' x : V, g₁ x := by
    rw [← hg₂.tsum_sub hg₁]; exact hlt₀.trans_le ((hg₂.sub hg₁).le_tsum x₀ fun x _ ↦ hle x)
  have heq₁ : l2NemytskiiDeriv f (s₁ • u) u / s₁ = ∑' x : V, g₁ x := by
    rw [l2NemytskiiDeriv_apply, ← tsum_div_const]; rfl
  have heq₂ : l2NemytskiiDeriv f (s₂ • u) u / s₂ = ∑' x : V, g₂ x := by
    rw [l2NemytskiiDeriv_apply, ← tsum_div_const]; rfl
  linarith

/-- Superquadratic ray growth `l2Nemytskii f (s • u) / s ^ 2 → ∞` as `s → ∞` for `u ≠ 0`. -/
theorem tendsto_l2Nemytskii_ray_div_sq {u : lp (fun _ : V ↦ ℝ) 2} (hu : u ≠ 0) :
    Tendsto (fun s : ℝ ↦ l2Nemytskii f (s • u) / s ^ 2) atTop atTop := by
  obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hu
  rw [tendsto_atTop]; intro M
  have hsq_pos : 0 < (u x₀) ^ 2 := sq_pos_of_ne_zero hx₀
  obtain ⟨R, _, hsup⟩ := IsNehariNonlinearity.superquadratic (f := f) (M / (u x₀) ^ 2)
  refine eventually_atTop.mpr ⟨max 1 (R / |u x₀|), fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := zero_lt_one.trans_le ((le_max_left _ _).trans hs)
  have hR_le : R ≤ |s * u x₀| := by
    rw [abs_mul, abs_of_pos hs_pos]
    exact (div_le_iff₀ (abs_pos.mpr hx₀)).mp ((le_max_right _ _).trans hs)
  have h2 : M ≤ primitiveF f x₀ (s * u x₀) / s ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hsup x₀ (s * u x₀) hR_le) hsq_pos.le
    rwa [div_mul_cancel₀ M hsq_pos.ne', show (primitiveF f x₀ (s * u x₀) / (s * u x₀) ^ 2) *
      (u x₀) ^ 2 = primitiveF f x₀ (s * u x₀) / s ^ 2 by field_simp] at this
  have hsmul : (s • u) x₀ = s * u x₀ := rfl
  exact h2.trans
    (div_le_div_of_nonneg_right (hsmul ▸ primitiveF_le_l2Nemytskii f (s • u) x₀) (sq_nonneg s))

/-- Scaling $\ell^q$ upper bound for `l2Nemytskii f (s • v)` along nonnegative rays `0 ≤ s`. -/
theorem exists_l2Nemytskii_lq_bound :
    ∃ q > (2 : ℝ), ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (v : lp (fun _ : V ↦ ℝ) 2) (s : ℝ),
      0 ≤ s → Summable (fun x : V ↦ |v x| ^ q) →
        l2Nemytskii f (s • v) ≤ ε * s ^ 2 * ‖v‖ ^ 2 + C * s ^ q * ∑' x : V, |v x| ^ q := by
  obtain ⟨q, hq, hbound⟩ := exists_eps_growth_bound f
  refine ⟨q, hq, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hCbound⟩ := hbound ε hε
  refine ⟨C, hC, fun v s hs hvq ↦ ?_⟩
  have hrhs_sum := ((summable_sq v).mul_left (ε * s ^ 2)).add (hvq.mul_left (C * s ^ q))
  calc
    l2Nemytskii f (s • v)
      ≤ ∑' x : V, (ε * s ^ 2 * (v x) ^ 2 + C * s ^ q * |v x| ^ q) := by
        refine (summable_primitiveF f (s • v)).tsum_le_tsum (fun x ↦ ?_) hrhs_sum
        have hsv : (s • v) x = s * v x := rfl
        have hpow : |s * v x| ^ q = s ^ q * |v x| ^ q := by
          rw [abs_mul, abs_of_nonneg hs, Real.mul_rpow hs (abs_nonneg _)]
        rw [hsv]
        exact (le_abs_self _).trans (((hCbound x (s * v x)).2).trans_eq (by rw [hpow]; ring))
    _ = ε * s ^ 2 * ‖v‖ ^ 2 + C * s ^ q * ∑' x : V, |v x| ^ q := by
        rw [((summable_sq v).mul_left (ε * s ^ 2)).tsum_add (hvq.mul_left (C * s ^ q)),
          tsum_mul_left, tsum_mul_left, tsum_sq]

end Nemytskii

section FatouAndEquivariance
variable {V : Type*}

/-- Discrete Fatou lower bound for `nehariDensity` under pointwise convergence on `V`. -/
theorem tsum_nehariDensity_le_of_tendsto {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    {u : ℕ → lp (fun _ : V ↦ ℝ) 2} {u₀ : lp (fun _ : V ↦ ℝ) 2} {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ ∑' x : V, nehariDensity f x (u n x)) atTop (𝓝 c))
    (hpt : ∀ x : V, Tendsto (fun n : ℕ ↦ u n x) atTop (𝓝 (u₀ x))) :
    (∑' x : V, nehariDensity f x (u₀ x)) ≤ c := by
  refine (summable_nehariDensity f u₀).tsum_le_of_sum_le fun F ↦ le_of_tendsto_of_tendsto
    (tendsto_finsetSum F fun x _ ↦ (continuous_nehariDensity f x).continuousAt.tendsto.comp (hpt x))
    hc (Eventually.of_forall fun n ↦
      (summable_nehariDensity f (u n)).sum_le_tsum F fun x _ ↦ nehariDensity_nonneg f x (u n x))

/-- Discrete Fatou lower bound for `nehariDensity` restricted to any subset `S : Set V`. -/
theorem tsum_subtype_nehariDensity_le_of_tendsto {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    {u : ℕ → lp (fun _ : V ↦ ℝ) 2} {u₀ : lp (fun _ : V ↦ ℝ) 2} {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ ∑' x : V, nehariDensity f x (u n x)) atTop (𝓝 c))
    (hpt : ∀ x : V, Tendsto (fun n : ℕ ↦ u n x) atTop (𝓝 (u₀ x))) (S : Set V) :
    (∑' x : S, nehariDensity f x (u₀ x)) ≤ c :=
  (tsum_subtype_le_tsum (summable_nehariDensity f u₀)
    (fun x ↦ nehariDensity_nonneg f x (u₀ x)) S).trans (tsum_nehariDensity_le_of_tendsto hc hpt)

/-- Invariance of `primitiveF` along a vertex map fixing `f`. -/
theorem primitiveF_apply_equiv {f : V → ℝ → ℝ} {σ : V ≃ V}
    (hσ : ∀ (x : V) (t : ℝ), f (σ x) t = f x t) (x : V) (t : ℝ) :
    primitiveF f (σ x) t = primitiveF f x t := by simp_rw [primitiveF_def, hσ x]

/-- Invariance of `nehariDensity` along a vertex bijection fixing `f`. -/
theorem nehariDensity_apply_equiv {f : V → ℝ → ℝ} {σ : V ≃ V}
    (hσ : ∀ (x : V) (t : ℝ), f (σ x) t = f x t) (x : V) (t : ℝ) :
    nehariDensity f (σ x) t = nehariDensity f x t := by
  rw [nehariDensity_def, nehariDensity_def, hσ x t, primitiveF_apply_equiv hσ x t]

/-- Equivariance of `∑' x : V, nehariDensity f x (u (σ x))` under `σ : V ≃ V` fixing `f`. -/
theorem tsum_nehariDensity_comp_equiv {f : V → ℝ → ℝ} {σ : V ≃ V}
    (hσ : ∀ (x : V) (t : ℝ), f (σ x) t = f x t) (u : V → ℝ) :
    (∑' x : V, nehariDensity f x (u (σ x))) = ∑' x : V, nehariDensity f x (u x) := by
  have heq : (fun x : V ↦ nehariDensity f x (u (σ x))) = fun x ↦ nehariDensity f (σ x) (u (σ x)) :=
    funext fun x ↦ (nehariDensity_apply_equiv hσ x (u (σ x))).symm
  rw [heq]; exact σ.tsum_eq fun x ↦ nehariDensity f x (u x)

end FatouAndEquivariance

/-! ### Domain-authentic power-law witnesses -/

section PowerNonlinearity

/-- Canonical signed power-law nonlinearity `u ↦ |u| ^ (q - 2) * u` on `ℝ`. -/
noncomputable def powerNonlinearity (q : ℝ) (u : ℝ) : ℝ := |u| ^ (q - 2) * u
theorem powerNonlinearity_def (q : ℝ) (u : ℝ) : powerNonlinearity q u = |u| ^ (q - 2) * u := rfl
@[simp, grind =] theorem powerNonlinearity_apply (q : ℝ) (u : ℝ) :
    powerNonlinearity q u = |u| ^ (q - 2) * u := rfl

/-- At `q = 4`, `powerNonlinearity 4 u` is the focusing cubic nonlinearity `u ^ 3`. -/
theorem powerNonlinearity_four (u : ℝ) : powerNonlinearity 4 u = u ^ 3 := by
  rw [powerNonlinearity_apply, show (4 : ℝ) - 2 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
  ring

/-- At the linear threshold `q = 2`, `powerNonlinearity 2 u = u`. -/
theorem powerNonlinearity_two (u : ℝ) : powerNonlinearity 2 u = u := by
  simp [powerNonlinearity_apply]

private lemma hasDerivAt_abs_rpow_div {q : ℝ} (hq : 2 < q) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q / q) (powerNonlinearity q u) u := by
  have hq_pos : 0 < q := by linarith
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hu' : 0 < -u := neg_pos.mpr hneg
    have h1 := (((hasDerivAt_neg u).rpow_const (p := q) (Or.inl hu'.ne')).div_const q)
    have heq : -1 * q * (-u) ^ (q - 1) / q = powerNonlinearity q u := by
      rw [powerNonlinearity_apply, abs_of_neg hneg, ← rpow_sub_two_mul_self hu']
      field_simp [hq_pos.ne']
    exact (heq ▸ h1).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hneg] with s hs; rw [abs_of_neg hs])
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]; intro ε hε
    have hcont : Continuous (fun h : ℝ ↦ |h| ^ (q - 1) / q) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ q - 1)).div_const q
    have h0 : (|(0 : ℝ)| ^ (q - 1)) / q = 0 := by simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)]
    filter_upwards [hcont.continuousAt.eventually (h0 ▸ Iio_mem_nhds hε)] with h hh
    simp only [zero_add, abs_zero, Real.zero_rpow hq_pos.ne', zero_div, sub_zero,
      powerNonlinearity_apply, mul_zero, smul_zero, Real.norm_eq_abs]
    rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) q), abs_of_pos hq_pos,
      ← rpow_sub_one_mul_self (abs_nonneg h) (by linarith : 1 < q), mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have h1 := (Real.hasDerivAt_rpow_const (x := u) (p := q) (Or.inl hpos.ne')).div_const q
    have heq : q * u ^ (q - 1) / q = powerNonlinearity q u := by
      rw [powerNonlinearity_apply, abs_of_pos hpos, ← rpow_sub_two_mul_self hpos]
      field_simp [hq_pos.ne']
    exact (heq ▸ h1).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hpos] with s hs; rw [abs_of_pos hs])

/-- Exact primitive `∫ s in 0..u, powerNonlinearity q s = |u| ^ q / q` for `2 < q`. -/
theorem integral_powerNonlinearity {q : ℝ} (hq : 2 < q) (u : ℝ) :
    ∫ s in (0 : ℝ)..u, powerNonlinearity q s = |u| ^ q / q := by
  have hcont : Continuous (powerNonlinearity q) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ q - 2)).mul continuous_id
  simpa [Real.zero_rpow (by linarith : q ≠ 0)] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ |s| ^ q / q)
      (f' := powerNonlinearity q) (fun s _ ↦ hasDerivAt_abs_rpow_div hq s)
      (hcont.intervalIntegrable 0 u)

/-- Every superlinear signed power law `|u| ^ (q - 2) * u` with `2 < q` satisfies
`IsAutonomousNehariNonlinearity`. -/
theorem isAutonomousNehariNonlinearity_powerNonlinearity {q : ℝ} (hq : 2 < q) :
    IsAutonomousNehariNonlinearity (powerNonlinearity q) where
  continuous :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ q - 2)).mul continuous_id
  exists_growth := ⟨1, zero_lt_one, q, hq, fun u ↦ by
    rw [powerNonlinearity_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),
      rpow_sub_two_mul_self_nonneg (abs_nonneg u) hq, one_mul]
    exact le_add_of_nonneg_left (abs_nonneg u)⟩
  littleO_zero := isLittleO_iff.mpr fun ε hε ↦ by
    have hcont : Continuous (fun u : ℝ ↦ |u| ^ (q - 2)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ q - 2)
    have h0 : |(0 : ℝ)| ^ (q - 2) = 0 := by rw [abs_zero, Real.zero_rpow (by linarith : q - 2 ≠ 0)]
    filter_upwards [hcont.continuousAt.eventually (h0 ▸ Iio_mem_nhds hε)] with u hu
    rw [powerNonlinearity_apply, id_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
    exact mul_le_mul_of_nonneg_right hu.le (abs_nonneg u)
  strictMonoOn_neg a ha b hb hab := by
    dsimp only
    have ha_neg : a < 0 := mem_Iio.mp ha
    have hb_neg : b < 0 := mem_Iio.mp hb
    have hrew : ∀ t : ℝ, t < 0 → powerNonlinearity q t / |t| = -(|t| ^ (q - 2)) := fun t ht ↦ by
      conv_lhs => rw [powerNonlinearity_apply]; rhs; rw [abs_of_neg ht]
      rw [div_neg, mul_div_cancel_right₀ _ ht.ne]
    rw [hrew a ha_neg, hrew b hb_neg, neg_lt_neg_iff]
    exact Real.rpow_lt_rpow (abs_nonneg b)
      (by rw [abs_of_neg ha_neg, abs_of_neg hb_neg]; linarith) (by linarith : 0 < q - 2)
  strictMonoOn_pos a ha b hb hab := by
    dsimp only
    have ha_pos : 0 < a := mem_Ioi.mp ha
    have hb_pos : 0 < b := mem_Ioi.mp hb
    rw [powerNonlinearity_apply, abs_of_pos ha_pos, mul_div_cancel_right₀ _ ha_pos.ne',
      powerNonlinearity_apply, abs_of_pos hb_pos, mul_div_cancel_right₀ _ hb_pos.ne']
    exact Real.rpow_lt_rpow ha_pos.le hab (by linarith : 0 < q - 2)
  superquadratic := by
    have htend := (tendsto_rpow_atTop (by linarith : 0 < q - 2)).atTop_div_const
      (by linarith : 0 < q)
    refine (htend.comp tendsto_comap).congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ))] with u hu
    have hu_pos : 0 < |u| := zero_lt_one.trans_le hu
    rw [Function.comp_apply, integral_powerNonlinearity hq u, ← sq_abs,
      show |u| ^ (2 : ℕ) = |u| ^ (2 : ℝ) by norm_cast, div_div, mul_comm q, ← div_div,
      ← Real.rpow_sub hu_pos]

/-- The cubic nonlinearity `u ↦ u ^ 3` satisfies `IsAutonomousNehariNonlinearity`. -/
theorem isAutonomousNehariNonlinearity_cube :
    IsAutonomousNehariNonlinearity (fun u : ℝ ↦ u ^ 3) := by
  rw [show (fun u : ℝ ↦ u ^ 3) = powerNonlinearity 4 from
    funext fun u ↦ (powerNonlinearity_four u).symm]
  exact isAutonomousNehariNonlinearity_powerNonlinearity (by norm_num)

/-- Typeclass instance witnessing `IsAutonomousNehariNonlinearity` for `u ↦ u ^ 3`. -/
instance instIsAutonomousNehariNonlinearityCube :
    IsAutonomousNehariNonlinearity (fun u : ℝ ↦ u ^ 3) := isAutonomousNehariNonlinearity_cube

/-- Negative sharpness witness: the linear map `id` (`q = 2`) does not satisfy
`IsAutonomousNehariNonlinearity`. -/
theorem not_isAutonomousNehariNonlinearity_id : ¬ IsAutonomousNehariNonlinearity id := fun h ↦ by
  have hlt := h.strictMonoOn_pos (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (2 : ℝ) ∈ Ioi 0)
    (by norm_num : (1 : ℝ) < 2)
  norm_num at hlt

/-- Negative sharpness witness at the critical exponent `q = 2` of `powerNonlinearity`. -/
theorem not_isAutonomousNehariNonlinearity_powerNonlinearity_two :
    ¬ IsAutonomousNehariNonlinearity (powerNonlinearity 2) := by
  rw [funext powerNonlinearity_two]; exact not_isAutonomousNehariNonlinearity_id

/-- Non-vacuity and non-tautology witness pair for `IsAutonomousNehariNonlinearity`. -/
theorem exists_isAutonomousNehariNonlinearity_and_not :
    (∃ g : ℝ → ℝ, IsAutonomousNehariNonlinearity g) ∧
      (∃ g : ℝ → ℝ, ¬ IsAutonomousNehariNonlinearity g) :=
  ⟨⟨fun u ↦ u ^ 3, isAutonomousNehariNonlinearity_cube⟩,
   ⟨id, not_isAutonomousNehariNonlinearity_id⟩⟩

/-- Non-vacuity and non-tautology witness pair for `IsNehariNonlinearity` on any nonempty `V`. -/
theorem exists_isNehariNonlinearity_and_not {V : Type*} [Nonempty V] :
    (∃ f : V → ℝ → ℝ, IsNehariNonlinearity f) ∧
      (∃ f : V → ℝ → ℝ, ¬ IsNehariNonlinearity f) :=
  ⟨⟨fun _ ↦ fun u ↦ u ^ 3, instIsNehariNonlinearityConst (g := fun u ↦ u ^ 3)⟩,
   ⟨fun _ ↦ id, by simpa using not_isAutonomousNehariNonlinearity_id⟩⟩

end PowerNonlinearity

end Papers.arxiv_2108_00711
