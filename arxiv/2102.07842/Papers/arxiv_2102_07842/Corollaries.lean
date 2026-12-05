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

public import Papers.arxiv_2102_07842.Harmonic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Classical Corollaries of the Extended Geometric Modulus Principle

Formalization of Section 3 of Matt Hohertz's paper (`arXiv:2102.07842`, `GeoMod-2021Mar.tex`),
deducing three classical theorems of complex and harmonic analysis directly from the nonemptiness
of ascent and descent cones established in the Extended Geometric Modulus Principle for holomorphic
and harmonic functions:

1. **Maximum Modulus Principle for holomorphic functions**: If `f : ℂ → ℂ` is holomorphic on an
   open connected set `Ω ⊆ ℂ` and `‖f z‖ ≤ ‖f z₀‖` on a neighborhood of some `z₀ ∈ Ω`, then `f` is
   constant on `Ω`. Indeed, if `f` were nonconstant on `Ω`, it would not be locally constant at
   `z₀` and hence would have a nonempty modulus ascent cone at `z₀`, contradicting the local
   maximum of `z ↦ ‖f z‖` at `z₀`.
2. **Maximum and Minimum Principle for real-valued harmonic functions**: If `u : ℂ → ℝ` is harmonic
   on an open connected set `Ω ⊆ ℂ` and attains a local extremum at `z₀ ∈ Ω`, then `u` is constant
   on `Ω`. A nonconstant harmonic function has both a nonempty ascent cone and a nonempty descent
   cone at `z₀`, precluding both local maxima and local minima.
3. **Non-isolation of zeros of nonconstant real-valued harmonic functions**: If a nonconstant
   harmonic function `u : ℂ → ℝ` on an open connected set `Ω ⊆ ℂ` satisfies `u z₀ = 0` at
   `z₀ ∈ Ω`, then every punctured open disc `{z : ℂ | 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < t}` (`t > 0`)
   contains a zero `z ∈ Ω` of `u`. Along a circle of sufficiently small radius `r > 0` around
   `z₀`, `u` is strictly positive on an ascent ray and strictly negative on a descent ray, so by
   continuity and the Intermediate Value Theorem `u` vanishes somewhere on that circle.

We also formalize a complex-codomain counterexample (`u = id` on `Ω = Set.univ`) showing why real
values are essential in the non-isolated zeros corollary, together with a concrete intended-domain
inhabitation witness (`u(z) = (z ^ 2).re` on the open unit disc `Metric.ball 0 1` at `z₀ = 0`).

## Main declarations

- **Maximum Modulus Principle for holomorphic functions**:
  - `Papers.arxiv_2102_07842.eq_const_of_differentiableOn_of_eventually_norm_le`,
    `Papers.arxiv_2102_07842.eq_const_of_differentiableOn_of_isLocalMax_norm`,
    `Papers.arxiv_2102_07842.eq_const_of_differentiableOn_of_isLocalMaxOn_norm`.
- **Maximum and Minimum Principle for harmonic functions**:
  - `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalMax`,
    `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalMin`,
    `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalExtr`,
    `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalMaxOn`,
    `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalMinOn`,
    `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalExtrOn`.
- **Non-isolated zeros of nonconstant real-valued harmonic functions**:
  - `Papers.arxiv_2102_07842.exists_mem_puncturedBall_eq_zero_of_harmonicOnNhd`,
    `Papers.arxiv_2102_07842.exists_punctured_disc_zero_of_harmonicOnNhd`.
- **Complex-codomain counterexample and bounded-domain saddle witness**:
  - `Papers.arxiv_2102_07842.isolated_zero_complex_harmonicOnNhd_id`,
    `Papers.arxiv_2102_07842.saddle_harmonic_puncturedBall_zero_witness`.

## Source correspondence

- `GeoMod-2021Mar.tex` (`arXiv:2102.07842`, Section 3,
  ``, lines 191–218):
  - Maximum Modulus Principle (lines 194–201):
    `Papers.arxiv_2102_07842.eq_const_of_differentiableOn_of_eventually_norm_le`,
    `Papers.arxiv_2102_07842.eq_const_of_differentiableOn_of_isLocalMax_norm`,
    `Papers.arxiv_2102_07842.eq_const_of_differentiableOn_of_isLocalMaxOn_norm`.
  - Harmonic Maximum Principle (lines 204–209):
    `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalMax`,
    `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalMin`,
    `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalExtr`,
    `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalMaxOn`,
    `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalMinOn`,
    `Papers.arxiv_2102_07842.eq_const_of_harmonicOnNhd_of_isLocalExtrOn`.
  - Non-isolated zeros of harmonic functions (lines 212–217):
    `Papers.arxiv_2102_07842.exists_mem_puncturedBall_eq_zero_of_harmonicOnNhd`,
    `Papers.arxiv_2102_07842.exists_punctured_disc_zero_of_harmonicOnNhd`,
    `Papers.arxiv_2102_07842.isolated_zero_complex_harmonicOnNhd_id`,
    `Papers.arxiv_2102_07842.saddle_harmonic_puncturedBall_zero_witness`.

## Formalization Notes

In `GeoMod-2021Mar.tex` (`arXiv:2102.07842`), the final theorem of
Section 3 (line 213) writes `u : \Omega \rightarrow \mathbb{C}` instead of
`u : \Omega \rightarrow \mathbb{R}` when stating that if a nonconstant harmonic function `u` has a
zero at `z = z_0`, then it also has a zero in every punctured disc `{z : 0 < |z - z_0| < t}`. Both
the preceding sentence contrasting harmonic functions with holomorphic functions (line 211) and the
proof via the cones of ascent and descent from `` and the real level curve
`{z ∈ Ω : u(z) = 0}` (lines 214–216) address real-valued harmonic functions
`u : \Omega \rightarrow \mathbb{R}` (for which Section 2 defines `C_a(u, z_0)` and `C_d(u, z_0)`).
For complex-valued harmonic functions `u : \Omega \rightarrow \mathbb{C}`, isolated zeros can occur:
every holomorphic map is harmonic, and in particular `u = id` on `Ω = Set.univ` satisfies
`InnerProductSpace.HarmonicOnNhd u Ω`, is nonconstant, and vanishes at `0`, yet has no zero in the
punctured unit disc `{z : 0 < ‖z - 0‖ < 1}`
(`Papers.arxiv_2102_07842.isolated_zero_complex_harmonicOnNhd_id`). For real-valued harmonic
functions `u : ℂ → ℝ`, the non-isolation of zeros holds unconditionally
(`Papers.arxiv_2102_07842.exists_mem_puncturedBall_eq_zero_of_harmonicOnNhd`,
`Papers.arxiv_2102_07842.exists_punctured_disc_zero_of_harmonicOnNhd`).
-/

@[expose] public section

namespace Papers.arxiv_2102_07842

open Complex

/-! ### Private ray-geometry and local-extremum contradiction helpers -/

private lemma norm_ray_sub_self {z₀ : ℂ} {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖(z₀ + ↑t * Complex.exp (↑θ * Complex.I)) - z₀‖ = t := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma dist_ray_self {z₀ : ℂ} {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    dist (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) z₀ = t := by
  rw [dist_eq_norm, norm_ray_sub_self ht θ]

private lemma not_eventually_le_of_isRealAscentArg {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ}
    (hasc : IsRealAscentArg u z₀ θ) (hmax : ∀ᶠ z in nhds z₀, u z ≤ u z₀) : False := by
  obtain ⟨tStar, htStar, hlt⟩ := isRealAscentArg_iff.mp hasc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hmax
  let t : ℝ := min tStar r / 2
  have ht_pos : 0 < t := half_pos (lt_min htStar hr)
  have ht_lt_tStar : t < tStar := by
    dsimp only [t]
    linarith [min_le_left tStar r]
  have ht_lt_r : dist (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) z₀ < r := by
    rw [dist_ray_self ht_pos.le θ]
    dsimp only [t]
    linarith [min_le_right tStar r]
  exact not_lt_of_ge (hball ht_lt_r) (hlt t ⟨ht_pos, ht_lt_tStar⟩)

private lemma not_eventually_ge_of_isRealDescentArg {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ}
    (hdesc : IsRealDescentArg u z₀ θ) (hmin : ∀ᶠ z in nhds z₀, u z₀ ≤ u z) : False := by
  obtain ⟨tStar, htStar, hlt⟩ := isRealDescentArg_iff.mp hdesc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hmin
  let t : ℝ := min tStar r / 2
  have ht_pos : 0 < t := half_pos (lt_min htStar hr)
  have ht_lt_tStar : t < tStar := by
    dsimp only [t]
    linarith [min_le_left tStar r]
  have ht_lt_r : dist (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) z₀ < r := by
    rw [dist_ray_self ht_pos.le θ]
    dsimp only [t]
    linarith [min_le_right tStar r]
  exact not_lt_of_ge (hball ht_lt_r) (hlt t ⟨ht_pos, ht_lt_tStar⟩)

/-! ### 1. Maximum Modulus Principle for holomorphic functions -/

/-- **Maximum Modulus Principle** (neighborhood inequality form, proved via the Extended Geometric
Modulus Principle): if `Ω ⊆ ℂ` is open and connected, `f : ℂ → ℂ` is holomorphic on `Ω`, `z₀ ∈ Ω`,
and `‖f z‖ ≤ ‖f z₀‖` for all `z` in a neighborhood of `z₀`, then `f z = f z₀` for every `z ∈ Ω`. -/
theorem eq_const_of_differentiableOn_of_eventually_norm_le
    {Ω : Set ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hf : DifferentiableOn ℂ f Ω) (hz₀ : z₀ ∈ Ω)
    (hmax : ∀ᶠ z in nhds z₀, ‖f z‖ ≤ ‖f z₀‖) :
    ∀ z ∈ Ω, f z = f z₀ := by
  by_contra hnot
  push Not at hnot
  have hf_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ f z :=
    (hΩ_open.eventually_mem hz₀).mono fun z hz ↦ hf.differentiableAt (hΩ_open.mem_nhds hz)
  have hf_nc : ¬ (f =ᶠ[nhds z₀] fun _ ↦ f z₀) :=
    not_eventuallyConst_of_differentiableOn hΩ_open hΩ_conn hz₀ hf hnot
  obtain ⟨θ, hθ⟩ := nonempty_modulusAscentCone_of_not_eventuallyConst hf_holo hf_nc
  have hasc : IsRealAscentArg (fun z ↦ ‖f z‖) z₀ θ :=
    isModulusAscentArg_iff_isRealAscentArg_norm.mp (mem_modulusAscentCone_iff.mp hθ).1
  exact not_eventually_le_of_isRealAscentArg hasc hmax

/-- **Maximum Modulus Principle** (`IsLocalMax` form): if `Ω ⊆ ℂ` is open and connected, `f : ℂ → ℂ`
is holomorphic on `Ω`, and `z ↦ ‖f z‖` attains a local maximum at `z₀ ∈ Ω`, then `f z = f z₀` for
every `z ∈ Ω`. -/
theorem eq_const_of_differentiableOn_of_isLocalMax_norm
    {Ω : Set ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hf : DifferentiableOn ℂ f Ω) (hz₀ : z₀ ∈ Ω)
    (hmax : IsLocalMax (fun z ↦ ‖f z‖) z₀) :
    ∀ z ∈ Ω, f z = f z₀ :=
  eq_const_of_differentiableOn_of_eventually_norm_le hΩ_open hΩ_conn hf hz₀ hmax

/-- **Maximum Modulus Principle** (`IsLocalMaxOn` form): if `Ω ⊆ ℂ` is open and connected,
`f : ℂ → ℂ` is holomorphic on `Ω`, and `z ↦ ‖f z‖` attains a local maximum on `Ω` at `z₀ ∈ Ω`,
then `f z = f z₀` for every `z ∈ Ω`. -/
theorem eq_const_of_differentiableOn_of_isLocalMaxOn_norm
    {Ω : Set ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hf : DifferentiableOn ℂ f Ω) (hz₀ : z₀ ∈ Ω)
    (hmax : IsLocalMaxOn (fun z ↦ ‖f z‖) Ω z₀) :
    ∀ z ∈ Ω, f z = f z₀ :=
  eq_const_of_differentiableOn_of_isLocalMax_norm hΩ_open hΩ_conn hf hz₀
    (hmax.isLocalMax (hΩ_open.mem_nhds hz₀))

/-! ### 2. Maximum and Minimum Principle for harmonic functions -/

/-- **Harmonic Maximum Principle** (`IsLocalMax` form, proved via the Geometric Modulus Principle
for harmonic functions): if `Ω ⊆ ℂ` is open and connected, `u : ℂ → ℝ` satisfies
`InnerProductSpace.HarmonicOnNhd u Ω`, and `u` attains a local maximum at `z₀ ∈ Ω`, then
`u z = u z₀` for every `z ∈ Ω`. -/
theorem eq_const_of_harmonicOnNhd_of_isLocalMax
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hz₀ : z₀ ∈ Ω)
    (hmax : IsLocalMax u z₀) :
    ∀ z ∈ Ω, u z = u z₀ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨θ, hθ⟩ := nonempty_realAscentCone_of_harmonicOnNhd hΩ_open hΩ_conn hz₀ hu hnot
  exact not_eventually_le_of_isRealAscentArg (mem_realAscentCone_iff.mp hθ).1 hmax

/-- **Harmonic Minimum Principle** (`IsLocalMin` form, proved via the Geometric Modulus Principle
for harmonic functions): if `Ω ⊆ ℂ` is open and connected, `u : ℂ → ℝ` satisfies
`InnerProductSpace.HarmonicOnNhd u Ω`, and `u` attains a local minimum at `z₀ ∈ Ω`, then
`u z = u z₀` for every `z ∈ Ω`. -/
theorem eq_const_of_harmonicOnNhd_of_isLocalMin
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hz₀ : z₀ ∈ Ω)
    (hmin : IsLocalMin u z₀) :
    ∀ z ∈ Ω, u z = u z₀ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨θ, hθ⟩ := nonempty_realDescentCone_of_harmonicOnNhd hΩ_open hΩ_conn hz₀ hu hnot
  exact not_eventually_ge_of_isRealDescentArg (mem_realDescentCone_iff.mp hθ).1 hmin

/-- **Harmonic Extremum Principle** (`IsLocalExtr` form): if `Ω ⊆ ℂ` is open and connected,
`u : ℂ → ℝ` satisfies `InnerProductSpace.HarmonicOnNhd u Ω`, and `u` attains a local extremum at
`z₀ ∈ Ω`, then `u z = u z₀` for every `z ∈ Ω`. -/
theorem eq_const_of_harmonicOnNhd_of_isLocalExtr
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hz₀ : z₀ ∈ Ω)
    (hextr : IsLocalExtr u z₀) :
    ∀ z ∈ Ω, u z = u z₀ :=
  hextr.elim
    (eq_const_of_harmonicOnNhd_of_isLocalMin hΩ_open hΩ_conn hu hz₀)
    (eq_const_of_harmonicOnNhd_of_isLocalMax hΩ_open hΩ_conn hu hz₀)

/-- **Harmonic Maximum Principle** (`IsLocalMaxOn` form): if `Ω ⊆ ℂ` is open and connected,
`u : ℂ → ℝ` satisfies `InnerProductSpace.HarmonicOnNhd u Ω`, and `u` attains a local maximum on `Ω`
at `z₀ ∈ Ω`, then `u z = u z₀` for every `z ∈ Ω`. -/
theorem eq_const_of_harmonicOnNhd_of_isLocalMaxOn
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hz₀ : z₀ ∈ Ω)
    (hmax : IsLocalMaxOn u Ω z₀) :
    ∀ z ∈ Ω, u z = u z₀ :=
  eq_const_of_harmonicOnNhd_of_isLocalMax hΩ_open hΩ_conn hu hz₀
    (hmax.isLocalMax (hΩ_open.mem_nhds hz₀))

/-- **Harmonic Minimum Principle** (`IsLocalMinOn` form): if `Ω ⊆ ℂ` is open and connected,
`u : ℂ → ℝ` satisfies `InnerProductSpace.HarmonicOnNhd u Ω`, and `u` attains a local minimum on `Ω`
at `z₀ ∈ Ω`, then `u z = u z₀` for every `z ∈ Ω`. -/
theorem eq_const_of_harmonicOnNhd_of_isLocalMinOn
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hz₀ : z₀ ∈ Ω)
    (hmin : IsLocalMinOn u Ω z₀) :
    ∀ z ∈ Ω, u z = u z₀ :=
  eq_const_of_harmonicOnNhd_of_isLocalMin hΩ_open hΩ_conn hu hz₀
    (hmin.isLocalMin (hΩ_open.mem_nhds hz₀))

/-- **Harmonic Extremum Principle** (`IsLocalExtrOn` form): if `Ω ⊆ ℂ` is open and connected,
`u : ℂ → ℝ` satisfies `InnerProductSpace.HarmonicOnNhd u Ω`, and `u` attains a local extremum on
`Ω` at `z₀ ∈ Ω`, then `u z = u z₀` for every `z ∈ Ω`. -/
theorem eq_const_of_harmonicOnNhd_of_isLocalExtrOn
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hz₀ : z₀ ∈ Ω)
    (hextr : IsLocalExtrOn u Ω z₀) :
    ∀ z ∈ Ω, u z = u z₀ :=
  eq_const_of_harmonicOnNhd_of_isLocalExtr hΩ_open hΩ_conn hu hz₀
    (hextr.isLocalExtr (hΩ_open.mem_nhds hz₀))

/-! ### 3. Non-isolated zeros of nonconstant real-valued harmonic functions -/

/-- Zeros of a nonconstant real-valued harmonic function on an open connected domain are never
isolated: if `Ω ⊆ ℂ` is open and connected, `u : ℂ → ℝ` satisfies
`InnerProductSpace.HarmonicOnNhd u Ω` and takes a value distinct from `u z₀` somewhere on `Ω`,
`z₀ ∈ Ω`, `u z₀ = 0`, and `0 < t`, then there exists `z ∈ Ω` in the punctured disc
`0 < ‖z - z₀‖ < t` such that `u z = 0`. -/
theorem exists_mem_puncturedBall_eq_zero_of_harmonicOnNhd
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ} {t : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω)
    (hu_nc : ∃ w ∈ Ω, u w ≠ u z₀)
    (hz₀ : z₀ ∈ Ω) (hu₀ : u z₀ = 0) (ht : 0 < t) :
    ∃ z ∈ Ω, 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < t ∧ u z = 0 := by
  obtain ⟨θ₁, hθ₁⟩ := nonempty_realAscentCone_of_harmonicOnNhd hΩ_open hΩ_conn hz₀ hu hu_nc
  obtain ⟨t₁, ht₁, hasc⟩ := isRealAscentArg_iff.mp (mem_realAscentCone_iff.mp hθ₁).1
  obtain ⟨θ₂, hθ₂⟩ := nonempty_realDescentCone_of_harmonicOnNhd hΩ_open hΩ_conn hz₀ hu hu_nc
  obtain ⟨t₂, ht₂, hdesc⟩ := isRealDescentArg_iff.mp (mem_realDescentCone_iff.mp hθ₂).1
  obtain ⟨R, hR, hball_sub⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀
  let r : ℝ := min (min t R) (min t₁ t₂) / 2
  have hr_pos : 0 < r := half_pos (lt_min (lt_min ht hR) (lt_min ht₁ ht₂))
  have hr_lt_t : r < t := by
    dsimp only [r]
    linarith [min_le_left (min t R) (min t₁ t₂), min_le_left t R]
  have hr_lt_R : r < R := by
    dsimp only [r]
    linarith [min_le_left (min t R) (min t₁ t₂), min_le_right t R]
  have hr_lt_t₁ : r < t₁ := by
    dsimp only [r]
    linarith [min_le_right (min t R) (min t₁ t₂), min_le_left t₁ t₂]
  have hr_lt_t₂ : r < t₂ := by
    dsimp only [r]
    linarith [min_le_right (min t R) (min t₁ t₂), min_le_right t₁ t₂]
  let γ : ℝ → ℂ := fun θ ↦ z₀ + ↑r * Complex.exp (↑θ * Complex.I)
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ Ω := fun θ ↦ by
    apply hball_sub
    rw [Metric.mem_ball]
    simpa only [γ, dist_ray_self hr_pos.le θ] using hr_lt_R
  have hγ_cont : Continuous γ := by fun_prop
  have huγ_cont : ContinuousOn (u ∘ γ) (Set.uIcc θ₁ θ₂) :=
    hu.continuousOn.comp hγ_cont.continuousOn fun θ _ ↦ hγ_mem θ
  have hpos₁ : 0 < (u ∘ γ) θ₁ := by
    simpa only [Function.comp_apply, γ, hu₀] using hasc r ⟨hr_pos, hr_lt_t₁⟩
  have hneg₂ : (u ∘ γ) θ₂ < 0 := by
    simpa only [Function.comp_apply, γ, hu₀] using hdesc r ⟨hr_pos, hr_lt_t₂⟩
  have hzero_mem : (0 : ℝ) ∈ Set.uIcc ((u ∘ γ) θ₁) ((u ∘ γ) θ₂) :=
    Set.mem_uIcc.mpr (Or.inr ⟨hneg₂.le, hpos₁.le⟩)
  obtain ⟨θ₀, _, hθ₀_zero⟩ := intermediate_value_uIcc huγ_cont hzero_mem
  refine ⟨γ θ₀, hγ_mem θ₀, ?_, ?_, hθ₀_zero⟩
  · simpa only [γ, norm_ray_sub_self hr_pos.le θ₀] using hr_pos
  · simpa only [γ, norm_ray_sub_self hr_pos.le θ₀] using hr_lt_t

/-- Punctured-disc formulation of the non-isolation of zeros of a nonconstant real-valued harmonic
function: if `Ω ⊆ ℂ` is open and connected, `u : ℂ → ℝ` satisfies
`InnerProductSpace.HarmonicOnNhd u Ω` and is nonconstant on `Ω`, `z₀ ∈ Ω`, `u z₀ = 0`, and
`0 < t`, then `u` has a zero in `{z : ℂ | 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < t}`. -/
theorem exists_punctured_disc_zero_of_harmonicOnNhd
    {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ} {t : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω)
    (hu_nc : ∃ w ∈ Ω, u w ≠ u z₀)
    (hz₀ : z₀ ∈ Ω) (hu₀ : u z₀ = 0) (ht : 0 < t) :
    ∃ z : ℂ, 0 < ‖z - z₀‖ ∧ ‖z - z₀‖ < t ∧ u z = 0 :=
  let ⟨z, hz⟩ :=
    exists_mem_puncturedBall_eq_zero_of_harmonicOnNhd hΩ_open hΩ_conn hu hu_nc hz₀ hu₀ ht
  ⟨z, hz.2⟩

/-! ### 4. Complex-codomain counterexample and bounded-domain harmonic saddle witness -/

/-- Counterexample for complex-valued harmonic functions: `u = id : ℂ → ℂ` on the open connected
domain `Ω = Set.univ` satisfies `InnerProductSpace.HarmonicOnNhd u Ω`, is nonconstant on `Ω`, and
vanishes at `0 ∈ Ω`, yet has no zero in the punctured open unit disc
`{z : ℂ | 0 < ‖z - 0‖ ∧ ‖z - 0‖ < 1}`. -/
theorem isolated_zero_complex_harmonicOnNhd_id :
    let Ω : Set ℂ := Set.univ
    let u : ℂ → ℂ := id
    IsOpen Ω ∧
      IsConnected Ω ∧
      (0 : ℂ) ∈ Ω ∧
      InnerProductSpace.HarmonicOnNhd u Ω ∧
      (∃ w ∈ Ω, u w ≠ u 0) ∧
      u 0 = 0 ∧
      (0 : ℝ) < 1 ∧
      ¬ ∃ z : ℂ, 0 < ‖z - 0‖ ∧ ‖z - 0‖ < 1 ∧ u z = 0 := by
  intro Ω u
  refine ⟨isOpen_univ, isConnected_univ, Set.mem_univ 0, ?_, ⟨1, Set.mem_univ 1, one_ne_zero⟩,
    rfl, zero_lt_one, ?_⟩
  · intro z _
    exact analyticAt_id.harmonicAt
  · rintro ⟨z, hz_pos, _, hz_zero⟩
    have hz0 : z = 0 := hz_zero
    rw [hz0, sub_self, norm_zero] at hz_pos
    exact lt_irrefl 0 hz_pos

/-- Concrete non-degenerate witness on a bounded domain: for the open unit disc
`Ω = Metric.ball 0 1` and the degree-2 harmonic saddle `u(z) = (z ^ 2).re` at `z₀ = 0`, all
hypotheses of `exists_mem_puncturedBall_eq_zero_of_harmonicOnNhd` hold simultaneously with
`firstNonzeroDerivOrder (fun z : ℂ ↦ z ^ 2) 0 = 2`, and every punctured radius `t > 0` admits a
zero `z ∈ Ω` of `u` satisfying `0 < ‖z - 0‖ < t`. -/
theorem saddle_harmonic_puncturedBall_zero_witness :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
    let u : ℂ → ℝ := fun z ↦ (z ^ 2).re
    IsOpen Ω ∧
      IsConnected Ω ∧
      (0 : ℂ) ∈ Ω ∧
      InnerProductSpace.HarmonicOnNhd u Ω ∧
      (∃ w ∈ Ω, u w ≠ u 0) ∧
      u 0 = 0 ∧
      firstNonzeroDerivOrder (fun z : ℂ ↦ z ^ 2) 0 = 2 ∧
      (∀ t > 0, ∃ z ∈ Ω, 0 < ‖z - 0‖ ∧ ‖z - 0‖ < t ∧ u z = 0) := by
  intro Ω u
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_conn : IsConnected Ω := Metric.isConnected_ball zero_lt_one
  have hz₀ : (0 : ℂ) ∈ Ω := Metric.mem_ball_self zero_lt_one
  have hu_harm : InnerProductSpace.HarmonicOnNhd u Ω := fun z _ ↦
    (analyticAt_id.pow 2).harmonicAt_re
  have hu_nc : ∃ w ∈ Ω, u w ≠ u 0 := by
    refine ⟨(1 / 2 : ℂ), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      norm_num
    · simp only [u]
      norm_num
  have hu₀ : u 0 = 0 := by simp [u]
  have hk : firstNonzeroDerivOrder (fun z : ℂ ↦ z ^ 2) 0 = 2 := by
    rw [firstNonzeroDerivOrder_eq_iff (by decide : 1 ≤ 2)]
    refine ⟨?_, fun ℓ _ hlt ↦ ?_⟩
    · rw [iteratedDeriv_fun_pow_zero]
      norm_num
    · rw [iteratedDeriv_fun_pow_zero]
      simp [hlt.ne]
  exact ⟨hΩ_open, hΩ_conn, hz₀, hu_harm, hu_nc, hu₀, hk, fun t ht ↦
    exists_mem_puncturedBall_eq_zero_of_harmonicOnNhd hΩ_open hΩ_conn hu_harm hu_nc hz₀ hu₀ ht⟩

end Papers.arxiv_2102_07842
