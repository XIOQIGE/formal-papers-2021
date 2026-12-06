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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $\mu$-Surface Energy Densities and Asymptotic Auxiliary Functions

Formalizes the admissible class of convex linear-growth energy densities
$g : [0, \infty) \to \mathbb{R}$ from Bildhauer and Fuchs (`arXiv:2102.08714`, Section 1),
together with the auxiliary radial functions $\Xi(t)$ and $\vartheta(t)$ and the normalization
and asymptotic slope results from Remark `\ref{cor rem 1}` (the model families
$g_{\min}$, $g_\mu$, and $\hat{g}_\mu$ are formalized in `EnergyExamples`).

## Main declarations

- `MuEnergyDensity`: energy densities $g \in C^2([0, \infty))$ satisfying $g'(0) = 0$,
  $g''(t) > 0$ for $t > 0$, linear growth $a t - b \le g(t) \le A t + B$, and
  $\int_0^\infty s g''(s)\,ds < \infty$ (Assumption `\ref{main ass 1}`).
- `asympXi`, `asympVartheta`: radial functions $\Xi(t) = g'(t)/t$ (extended at $t = 0$ by
  $g''(0)$) and $\vartheta(t) = g(t) - t g'(t) - \Xi(t)$ (`\eqref{main 2}`–`\eqref{main 3}`).
- `MuEnergyDensity.IsNormalized`, `MuEnergyDensity.IsUnitAsympSlope`, `MuEnergyDensity.HasMuDecay`:
  normalized condition $\lim_{t \to \infty} (g(t) - t g'(t)) = 0$ (`\eqref{main 5}`), unit
  asymptotic slope $g'_\infty = 1$ (`\eqref{cor 5}`), and $\mu$-decay bounds (`\eqref{cor 9}`),
  together with `MuEnergyDensity.isNormalized_of_hasMuDecay`,
  `MuEnergyDensity.isUnitAsympSlope_of_hasMuDecay`, and `MuEnergyDensity.hasMuDecay_of_ge_one`.
- Remark `\ref{cor rem 1}`: integration by parts, additive normalization shift `shiftNormalize`
  (with invariance of `firstDeriv`, `secondDeriv`, `asympXi`, `IsUnitAsympSlope`, and
  idempotence under `IsNormalized`), monotonicity of $g(t) - t g'(t)$, existence of
  $g'_\infty \in (0, A]$, remainder bound $R(t) = o(t^{-1})$, and unit-slope rescaling
  `unitSlopeNormalize` (with scaling formulas for `firstDeriv`, `secondDeriv`, `asympXi` and
  preservation of `IsNormalized`).

## Source correspondence

Corresponds to Section 1 (``, lines 256–452) of
`Mu_Surface.tex`:
- ``, ``: `asympXi`, `asympVartheta`, `asympXi_add_asympVartheta`,
  `hasDerivAt_asympVartheta_of_pos`.
- ``: `MuEnergyDensity`.
- `` (``, ``–``):
  `integral_mul_secondDeriv_eq`, `tendsto_sub_mul_firstDeriv`, `shiftNormalize`,
  `firstDeriv_shiftNormalize`, `secondDeriv_shiftNormalize`, `isNormalized_shiftNormalize`,
  `shiftNormalize_eq_of_isNormalized`, `asympXi_shiftNormalize`,
  `isUnitAsympSlope_shiftNormalize`, `sub_mul_firstDeriv_strictAntiOn`,
  `sub_mul_firstDeriv_pos`, `exists_tendsto_firstDeriv`,
  `tendsto_div_self_of_tendsto_firstDeriv`, `asympRemainder_isLittleO`, `unitSlopeNormalize`,
  `firstDeriv_unitSlopeNormalize`, `secondDeriv_unitSlopeNormalize`, `asympXi_unitSlopeNormalize`,
  `isUnitAsympSlope_unitSlopeNormalize`, `isNormalized_unitSlopeNormalize`,
  `asympDefectH_bounds`, `tendsto_asympDefectH`.
- ``: `MuEnergyDensity.HasMuDecay`, `MuEnergyDensity.isNormalized_of_hasMuDecay`,
  `MuEnergyDensity.isUnitAsympSlope_of_hasMuDecay`, `MuEnergyDensity.hasMuDecay_of_ge_one`.

## Formalization notes

In Remark `\ref{cor rem 1}` (iv) (`Mu_Surface.tex`, line 403), the inequality on
$h(t) = 1 - g'(t)$ is written $0 \le h(t) < 1$ for $t \in \mathbb{R}$; since $g'(0) = 0$ and
$0 \le g'(t) < 1$ on $[0, \infty)$, the sharp bound for $t \ge 0$ is $0 < h(t) \le 1$
(`asympDefectH_bounds`).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2102_08714

/-! ### Derivatives on `[0, ∞)` and auxiliary functions `Ξ` and `ϑ` -/

/-- First derivative `g'(t)` of `g : ℝ → ℝ` taken within `[0, ∞)`. -/
noncomputable def firstDeriv (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin g (Ici 0) t

/-- Second derivative `g''(t)` of `g : ℝ → ℝ` taken within `[0, ∞)`. -/
noncomputable def secondDeriv (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin (firstDeriv g) (Ici 0) t

/-- Unfolding identity for `firstDeriv`. -/
theorem firstDeriv_def (g : ℝ → ℝ) (t : ℝ) :
    firstDeriv g t = derivWithin g (Ici 0) t := rfl

/-- Unfolding identity for `secondDeriv`. -/
theorem secondDeriv_def (g : ℝ → ℝ) (t : ℝ) :
    secondDeriv g t = derivWithin (firstDeriv g) (Ici 0) t := rfl

/-- For `t > 0`, `firstDeriv g t` agrees with the ordinary derivative `deriv g t`. -/
theorem firstDeriv_eq_deriv {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    firstDeriv g t = deriv g t :=
  derivWithin_of_mem_nhds (Ici_mem_nhds ht)

/-- For `t > 0`, `secondDeriv g t` agrees with `deriv (deriv g) t`. -/
theorem secondDeriv_eq_deriv_deriv {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    secondDeriv g t = deriv (deriv g) t := by
  rw [secondDeriv_def, derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact Filter.EventuallyEq.deriv_eq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ firstDeriv_eq_deriv hs)

/-- Radial auxiliary function `Ξ(t) = g'(t) / t` for `t > 0`, extended at `t = 0` by `g''(0)`
(`\eqref{main 2}`). -/
noncomputable def asympXi (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then secondDeriv g 0 else firstDeriv g t / t

/-- Auxiliary function `ϑ(t) = g(t) - t g'(t) - Ξ(t)` (`\eqref{main 3}`). -/
noncomputable def asympVartheta (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g t - t * firstDeriv g t - asympXi g t

/-- Value of `asympXi g` at `0`. -/
@[simp] theorem asympXi_zero (g : ℝ → ℝ) : asympXi g 0 = secondDeriv g 0 :=
  ite_eq_left rfl

/-- Value of `asympXi g` for `t ≠ 0`. -/
theorem asympXi_of_ne_zero (g : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) :
    asympXi g t = firstDeriv g t / t :=
  ite_eq_right ht

/-- Value of `asympXi g` for `t > 0`. -/
theorem asympXi_of_pos (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    asympXi g t = deriv g t / t := by
  rw [asympXi_of_ne_zero g ht.ne', firstDeriv_eq_deriv ht]

/-- Unfolding identity for `asympVartheta`. -/
theorem asympVartheta_def (g : ℝ → ℝ) (t : ℝ) :
    asympVartheta g t = g t - t * firstDeriv g t - asympXi g t := rfl

/-- Fundamental identity `Ξ(t) + ϑ(t) = g(t) - t g'(t)` eliminating `Ξ(t)` from `N̂₃`. -/
@[simp] theorem asympXi_add_asympVartheta (g : ℝ → ℝ) (t : ℝ) :
    asympXi g t + asympVartheta g t = g t - t * firstDeriv g t := by
  rw [asympVartheta_def]; ring

/-- Product identity `Ξ(t) * t = g'(t)` valid for all `t ≥ 0` whenever `g'(0) = 0`. -/
theorem asympXi_mul_self {g : ℝ → ℝ} (hg'0 : firstDeriv g 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    asympXi g t * t = firstDeriv g t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [hg'0]
  · rw [asympXi_of_ne_zero g hpos.ne', div_mul_cancel₀ _ hpos.ne']

/-- Symmetric product identity `t * Ξ(t) = g'(t)` valid for all `t ≥ 0` when `g'(0) = 0`. -/
theorem self_mul_asympXi {g : ℝ → ℝ} (hg'0 : firstDeriv g 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    t * asympXi g t = firstDeriv g t := by
  rw [mul_comm, asympXi_mul_self hg'0 ht]

/-- If `g ∈ C²([0, ∞))`, then `firstDeriv g` is `C¹` on `[0, ∞)`. -/
theorem contDiffOn_firstDeriv {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0)) :
    ContDiffOn ℝ 1 (firstDeriv g) (Ici 0) :=
  hg.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)

/-- If `g ∈ C²([0, ∞))`, then `secondDeriv g` is continuous on `[0, ∞)`. -/
theorem continuousOn_secondDeriv {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0)) :
    ContinuousOn (secondDeriv g) (Ici 0) :=
  (contDiffOn_firstDeriv hg).continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl

/-- At every `t ≥ 0`, `g` has derivative `firstDeriv g t` within `[0, ∞)`. -/
theorem hasDerivWithinAt_firstDeriv {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt g (firstDeriv g t) (Ici 0) t :=
  ((hg.differentiableOn (by norm_num)) t ht).hasDerivWithinAt

/-- At every `t ≥ 0`, `firstDeriv g` has derivative `secondDeriv g t` within `[0, ∞)`. -/
theorem hasDerivWithinAt_secondDeriv {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (firstDeriv g) (secondDeriv g t) (Ici 0) t :=
  (((contDiffOn_firstDeriv hg).differentiableOn one_ne_zero) t ht).hasDerivWithinAt

/-- For `t > 0`, `g` is differentiable at `t` with derivative `firstDeriv g t`. -/
theorem hasDerivAt_firstDeriv_of_pos {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt g (firstDeriv g t) t :=
  (hasDerivWithinAt_firstDeriv hg ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- For `t > 0`, `firstDeriv g` is differentiable at `t` with derivative `secondDeriv g t`. -/
theorem hasDerivAt_secondDeriv_of_pos {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (firstDeriv g) (secondDeriv g t) t :=
  (hasDerivWithinAt_secondDeriv hg ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Continuity of `asympXi g` on `[0, ∞)` when `g ∈ C²([0, ∞))` and `g'(0) = 0`. -/
theorem continuousOn_asympXi {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) :
    ContinuousOn (asympXi g) (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [ContinuousWithinAt, asympXi_zero, Metric.tendsto_nhdsWithin_nhds]
    have hslope := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_secondDeriv hg le_rfl))
    intro ε hε
    obtain ⟨δ, hδ, hdist⟩ := hslope ε hε
    refine ⟨δ, hδ, fun s hs hsd ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hspos
    · simpa [asympXi_zero] using hε
    · have hmem : s ∈ Ici (0 : ℝ) \ {0} := ⟨hspos.le, hspos.ne'⟩
      have heq : slope (firstDeriv g) 0 s = asympXi g s := by
        simp [slope_def_field, hg'0, asympXi_of_ne_zero g hspos.ne']
      rw [← heq]
      exact hdist hmem hsd
  · have hcont : ContinuousAt (fun s ↦ firstDeriv g s / s) t :=
      (((contDiffOn_firstDeriv hg).continuousOn.continuousAt (Ici_mem_nhds hpos)).div
        continuousAt_id hpos.ne')
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (asympXi_of_ne_zero g hpos.ne')
    exact Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hpos))
      fun s (hs : 0 < s) ↦ asympXi_of_ne_zero g hs.ne'

/-- `asympXi g` is `C¹` on `(0, ∞)` whenever `g ∈ C²([0, ∞))`. -/
theorem contDiffOn_asympXi_Ioi {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0)) :
    ContDiffOn ℝ 1 (asympXi g) (Ioi 0) := by
  refine (((contDiffOn_firstDeriv hg).mono Ioi_subset_Ici_self).div
    contDiffOn_id fun t ht ↦ ne_of_gt ht).congr fun t (ht : 0 < t) ↦ ?_
  exact asympXi_of_ne_zero g ht.ne'

/-- Derivative identity `\eqref{pm 13}`: for `t > 0`,
`ϑ'(t) = - (t Ξ(t) + Ξ'(t) (1 + t²))`. -/
theorem hasDerivAt_asympVartheta_of_pos {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (asympVartheta g)
      (-(t * asympXi g t + deriv (asympXi g) t * (1 + t ^ 2))) t := by
  have hg1 := hasDerivAt_firstDeriv_of_pos hg ht
  have hg2 := hasDerivAt_secondDeriv_of_pos hg ht
  have hxi_diff : DifferentiableAt ℝ (asympXi g) t :=
    ((contDiffOn_asympXi_Ioi hg).differentiableOn one_ne_zero t ht).differentiableAt
      (Ioi_mem_nhds ht)
  have hxi1 := hxi_diff.hasDerivAt
  have hxi_eq : asympXi g t = firstDeriv g t / t := asympXi_of_ne_zero g ht.ne'
  have hxi'_eq : deriv (asympXi g) t = (secondDeriv g t * t - firstDeriv g t) / t ^ 2 := by
    have heq : asympXi g =ᶠ[𝓝 t] fun s ↦ firstDeriv g s / s :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
        asympXi_of_ne_zero g hs.ne'
    rw [heq.deriv_eq, (hg2.fun_div (hasDerivAt_id' t) ht.ne').deriv]
    ring
  have hsub : HasDerivAt (fun s ↦ g s - s * firstDeriv g s - asympXi g s)
      (firstDeriv g t - (1 * firstDeriv g t + t * secondDeriv g t) - deriv (asympXi g) t) t :=
    (hg1.sub ((hasDerivAt_id' t).mul hg2)).sub hxi1
  refine hsub.congr_deriv ?_
  rw [hxi_eq, hxi'_eq]
  field_simp [ht.ne']
  ring

/-! ### Admissible `μ`-surface energy densities (Assumption `\ref{main ass 1}`) -/

/-- An admissible energy density `g : [0, ∞) → ℝ` satisfying Assumption `\ref{main ass 1}`:
`g ∈ C²([0, ∞))`, `g'(0) = 0`, `g''(t) > 0` for all `t > 0`, linear growth
`a t - b ≤ g(t) ≤ A t + B` for all `t ≥ 0` (`a, A > 0`, `b, B ≥ 0`), and
`∫₀^∞ s g''(s) ds < ∞`. -/
structure MuEnergyDensity where
  /-- Underlying radial energy density `g : ℝ → ℝ` considered on `[0, ∞)`. -/
  toFun : ℝ → ℝ
  /-- Regularity `g ∈ C²([0, ∞))`. -/
  contDiffOn : ContDiffOn ℝ 2 toFun (Ici 0)
  /-- Vanishing slope at the origin `g'(0) = 0`. -/
  firstDeriv_zero : firstDeriv toFun 0 = 0
  /-- Strict convexity `g''(t) > 0` for all `t > 0`. -/
  secondDeriv_pos : ∀ {t : ℝ}, 0 < t → 0 < secondDeriv toFun t
  /-- Two-sided linear growth `a t - b ≤ g(t) ≤ A t + B` on `[0, ∞)`. -/
  linearGrowth : ∃ a A b B : ℝ, 0 < a ∧ 0 < A ∧ 0 ≤ b ∧ 0 ≤ B ∧
    ∀ {t : ℝ}, 0 ≤ t → a * t - b ≤ toFun t ∧ toFun t ≤ A * t + B
  /-- Finiteness of the moment integral `∫₀^∞ s g''(s) ds < ∞`. -/
  integrable_mul_secondDeriv : IntegrableOn (fun s : ℝ ↦ s * secondDeriv toFun s) (Ioi 0)

instance : CoeFun MuEnergyDensity (fun _ ↦ ℝ → ℝ) where
  coe g := g.toFun

namespace MuEnergyDensity

variable (g : MuEnergyDensity)

/-- Normalized condition `\eqref{main 5}`: `lim_{t → ∞} (g(t) - t g'(t)) = 0`. -/
def IsNormalized : Prop :=
  Tendsto (fun t : ℝ ↦ g t - t * firstDeriv g t) atTop (𝓝 0)

/-- Unfolding identity for `MuEnergyDensity.IsNormalized`. -/
theorem isNormalized_def :
    g.IsNormalized ↔ Tendsto (fun t : ℝ ↦ g t - t * firstDeriv g t) atTop (𝓝 0) := Iff.rfl

/-- Unit asymptotic slope condition (Remark `\ref{cor rem 1}` (iv)): `lim_{t → ∞} g'(t) = 1`. -/
def IsUnitAsympSlope : Prop :=
  Tendsto (firstDeriv g) atTop (𝓝 1)

/-- Unfolding identity for `MuEnergyDensity.IsUnitAsympSlope`. -/
theorem isUnitAsympSlope_def :
    g.IsUnitAsympSlope ↔ Tendsto (firstDeriv g) atTop (𝓝 1) := Iff.rfl

/-- Asymptotic `μ`-decay hypothesis `\eqref{cor 9}` (`μ > 2`):
`|g(t) - t g'(t)| ≤ c₁ t^(2 - μ)` and `0 ≤ 1 - g'(t) ≤ c₂ t^(1 - μ)` for all `t > 0`.
TeX line 439 writes `$t \ge 0$`, where $t^{2-\mu}$ and $t^{1-\mu}$ blow up to $+\infty$
as $t \to 0^+$ for $\mu > 2$; since Lean totalizes `(0 : ℝ) ^ (2 - μ) = 0`, `0 < t` is the
mathematically faithful domain. -/
def HasMuDecay (μ : ℝ) : Prop :=
  2 < μ ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {t : ℝ}, 0 < t →
    |g t - t * firstDeriv g t| ≤ c₁ * t ^ (2 - μ) ∧
      0 ≤ 1 - firstDeriv g t ∧ 1 - firstDeriv g t ≤ c₂ * t ^ (1 - μ)

/-- `firstDeriv g` is strictly increasing on `[0, ∞)`. -/
theorem firstDeriv_strictMonoOn : StrictMonoOn (firstDeriv g) (Ici 0) := by
  intro x hx y hy hxy
  have hcont : ContinuousOn (firstDeriv g) (Icc x y) :=
    (contDiffOn_firstDeriv g.contDiffOn).continuousOn.mono fun z hz ↦ le_trans hx hz.1
  have hdiff : DifferentiableOn ℝ (firstDeriv g) (Ioo x y) := fun s hs ↦
    (hasDerivAt_secondDeriv_of_pos g.contDiffOn (lt_of_le_of_lt hx hs.1)).differentiableAt
      |>.differentiableWithinAt
  obtain ⟨c, ⟨hxc, _⟩, hc⟩ := exists_deriv_eq_slope (firstDeriv g) hxy hcont hdiff
  have hc_pos : 0 < deriv (firstDeriv g) c := by
    have hcs : 0 < c := lt_of_le_of_lt hx hxc
    rw [← firstDeriv_eq_deriv hcs]
    exact g.secondDeriv_pos hcs
  rw [hc, div_pos_iff_of_pos_right (sub_pos.mpr hxy), sub_pos] at hc_pos
  exact hc_pos

/-- For `t > 0`, the first derivative `g'(t)` is strictly positive. -/
theorem firstDeriv_pos {t : ℝ} (ht : 0 < t) : 0 < firstDeriv g t := by
  simpa [g.firstDeriv_zero] using g.firstDeriv_strictMonoOn (le_rfl : (0 : ℝ) ≤ 0) ht.le ht

/-- For `t ≥ 0`, `firstDeriv g t` is nonnegative. -/
theorem firstDeriv_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ firstDeriv g t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [g.firstDeriv_zero]
  · exact (g.firstDeriv_pos hpos).le

/-- For `t > 0`, `asympXi g t > 0`. -/
theorem asympXi_pos {t : ℝ} (ht : 0 < t) : 0 < asympXi g t := by
  rw [asympXi_of_ne_zero g ht.ne']
  exact div_pos (g.firstDeriv_pos ht) ht

/-- For all `t ≥ 0`, `asympXi g t ≥ 0`. -/
theorem asympXi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ asympXi g t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [asympXi_zero]
    have hcont : ContinuousWithinAt (secondDeriv g) (Ioi 0) 0 :=
      ((continuousOn_secondDeriv g.contDiffOn) 0 (le_rfl : (0 : ℝ) ≤ 0)).mono Ioi_subset_Ici_self
    exact ge_of_tendsto hcont <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ (g.secondDeriv_pos hs).le
  · exact (g.asympXi_pos hpos).le

/-! ### Remark `\ref{cor rem 1}`: integration by parts, normalization & asymptotic slope -/

/-- Derivative of `t ↦ g(t) - t g'(t)` at `t > 0` equals `-t g''(t)` (`\eqref{cor 2}`). -/
theorem hasDerivAt_sub_mul_firstDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ g s - s * firstDeriv g s) (-t * secondDeriv g t) t := by
  have hg1 := hasDerivAt_firstDeriv_of_pos g.contDiffOn ht
  have hg2 := hasDerivAt_secondDeriv_of_pos g.contDiffOn ht
  refine (hg1.sub ((hasDerivAt_id' t).mul hg2)).congr_deriv ?_
  ring

/-- Within-`[0, ∞)` derivative of `t ↦ g(t) - t g'(t)` equals `-t g''(t)` for all `t ≥ 0`
(`\eqref{cor 2}`). -/
theorem hasDerivWithinAt_sub_mul_firstDeriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ g s - s * firstDeriv g s)
      (-t * secondDeriv g t) (Ici 0) t := by
  have hg1 := hasDerivWithinAt_firstDeriv g.contDiffOn ht
  have hg2 := hasDerivWithinAt_secondDeriv g.contDiffOn ht
  have h := hg1.sub ((hasDerivWithinAt_id t (Ici 0)).mul hg2)
  have hderiv : firstDeriv g t - (1 * firstDeriv g t + id t * secondDeriv g t) =
      -t * secondDeriv g t := by simp only [id_eq]; ring
  rw [hderiv] at h
  exact h

/-- Integration by parts (Remark `\ref{cor rem 1}` (i)):
`∫ s in 0..t, s * g''(s) = t * g'(t) - g(t) + g(0)` for all `t ≥ 0`. -/
theorem integral_mul_secondDeriv_eq {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, s * secondDeriv g s = t * firstDeriv g t - g t + g 0 := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r * firstDeriv g r - g r) (Icc 0 t) :=
    (continuousOn_id.mul ((contDiffOn_firstDeriv g.contDiffOn).continuousOn.mono
      Icc_subset_Ici_self)).sub (g.contDiffOn.continuousOn.mono Icc_subset_Ici_self)
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ r * firstDeriv g r - g r) (s * secondDeriv g s) s := by
    intro s hs
    have h1 := (hasDerivAt_id' s).mul (hasDerivAt_secondDeriv_of_pos g.contDiffOn hs.1)
    have h2 := hasDerivAt_firstDeriv_of_pos g.contDiffOn hs.1
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ s * secondDeriv g s) volume 0 t :=
    (continuousOn_id.mul ((continuousOn_secondDeriv g.contDiffOn).mono
      Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint]
  simp [g.firstDeriv_zero]

/-- Asymptotic limit (Remark `\ref{cor rem 1}` (i)):
`lim_{t → ∞} (g(t) - t g'(t)) = g(0) - ∫₀^∞ s g''(s) ds`. -/
theorem tendsto_sub_mul_firstDeriv :
    Tendsto (fun t : ℝ ↦ g t - t * firstDeriv g t) atTop
      (𝓝 (g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s)) := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 g.integrable_mul_secondDeriv tendsto_id
  have hsub : Tendsto (fun t : ℝ ↦ g 0 - ∫ s in (0 : ℝ)..t, s * secondDeriv g s) atTop
      (𝓝 (g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s)) :=
    tendsto_const_nhds.sub hlim
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [g.integral_mul_secondDeriv_eq ht]
  ring

/-- Additive shift `g ↦ g - K` with `K = g(0) - ∫₀^∞ s g''(s) ds` achieving `\eqref{main 5}`
without changing `g'`, `g''`, or `Ξ` (Remark `\ref{cor rem 1}` (i)). -/
noncomputable def shiftNormalize : MuEnergyDensity where
  toFun t := g t - (g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s)
  contDiffOn := g.contDiffOn.sub contDiffOn_const
  firstDeriv_zero := by
    rw [firstDeriv_def, derivWithin_sub_const, ← firstDeriv_def, g.firstDeriv_zero]
  secondDeriv_pos {t} ht := by
    have heq : firstDeriv (fun r ↦ g r - (g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s)) =
        firstDeriv g := by
      ext r; rw [firstDeriv_def, derivWithin_sub_const, ← firstDeriv_def]
    rw [secondDeriv_def, heq, ← secondDeriv_def]
    exact g.secondDeriv_pos ht
  linearGrowth := by
    obtain ⟨a, A, b, B, ha, hA, hb, hB, hbound⟩ := g.linearGrowth
    set K := g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s
    refine ⟨a, A, b + |K|, B + |K|, ha, hA, by positivity, by positivity, fun {t} ht ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hbound ht
    have hK1 : -|K| ≤ -K := neg_le_neg (le_abs_self K)
    have hK2 : -K ≤ |K| := neg_le_abs K
    exact ⟨by linarith, by linarith⟩
  integrable_mul_secondDeriv := by
    have heq : secondDeriv (fun r ↦ g r - (g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s)) =
        secondDeriv g := by
      ext r
      have heq1 : firstDeriv (fun y ↦ g y - (g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s)) =
          firstDeriv g := by
        ext y; rw [firstDeriv_def, derivWithin_sub_const, ← firstDeriv_def]
      rw [secondDeriv_def, heq1, ← secondDeriv_def]
    simpa only [heq] using g.integrable_mul_secondDeriv

/-- Shifting by a constant preserves `firstDeriv`: `(g.shiftNormalize)'(t) = g'(t)`. -/
@[simp] theorem firstDeriv_shiftNormalize (t : ℝ) :
    firstDeriv g.shiftNormalize t = firstDeriv g t := by
  rw [firstDeriv_def, show g.shiftNormalize.toFun =
    fun y ↦ g y - (g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s) from rfl,
    derivWithin_sub_const, ← firstDeriv_def]

/-- Shifting by a constant preserves `secondDeriv`: `(g.shiftNormalize)''(t) = g''(t)`. -/
@[simp] theorem secondDeriv_shiftNormalize (t : ℝ) :
    secondDeriv g.shiftNormalize t = secondDeriv g t := by
  have heq : firstDeriv g.shiftNormalize = firstDeriv g := funext g.firstDeriv_shiftNormalize
  rw [secondDeriv_def, heq, ← secondDeriv_def]

/-- `g.shiftNormalize` satisfies `\eqref{main 5}` (`IsNormalized`). -/
theorem isNormalized_shiftNormalize : g.shiftNormalize.IsNormalized := by
  rw [isNormalized_def]
  have h := g.tendsto_sub_mul_firstDeriv.sub_const
    (g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s)
  rw [sub_self] at h
  refine h.congr fun t ↦ ?_
  rw [g.firstDeriv_shiftNormalize]
  simp only [shiftNormalize]
  ring

/-- If `g` already satisfies `\eqref{main 5}` (`IsNormalized`), then `g.shiftNormalize` equals
`g` pointwise (`K = 0` in Remark `\ref{cor rem 1}` (i)). -/
theorem shiftNormalize_eq_of_isNormalized (hnorm : g.IsNormalized) (t : ℝ) :
    g.shiftNormalize t = g t := by
  have hK : g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s = 0 :=
    tendsto_nhds_unique g.tendsto_sub_mul_firstDeriv hnorm
  change g t - (g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s) = g t
  rw [hK, sub_zero]

/-- `g.shiftNormalize` has the same `asympXi` as `g`. -/
@[simp] theorem asympXi_shiftNormalize : asympXi g.shiftNormalize = asympXi g := by
  have heq1 : firstDeriv g.shiftNormalize = firstDeriv g := funext g.firstDeriv_shiftNormalize
  have heq2 : secondDeriv g.shiftNormalize = secondDeriv g := funext g.secondDeriv_shiftNormalize
  ext t; simp only [asympXi, heq1, heq2]

/-- `shiftNormalize` preserves the unit asymptotic slope condition `IsUnitAsympSlope`. -/
theorem isUnitAsympSlope_shiftNormalize (hunit : g.IsUnitAsympSlope) :
    g.shiftNormalize.IsUnitAsympSlope := by
  rw [isUnitAsympSlope_def, funext g.firstDeriv_shiftNormalize]
  exact hunit

/-- `t ↦ g(t) - t g'(t)` is strictly decreasing on `[0, ∞)` (Remark `\ref{cor rem 1}` (ii)). -/
theorem sub_mul_firstDeriv_strictAntiOn :
    StrictAntiOn (fun t : ℝ ↦ g t - t * firstDeriv g t) (Ici 0) := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ Ici (0 : ℝ) := fun z hz ↦ le_trans (mem_Ici.mp hx) hz.1
  have hcont : ContinuousOn (fun s : ℝ ↦ g s - s * firstDeriv g s) (Icc x y) :=
    (g.contDiffOn.continuousOn.mono hsub).sub
      (continuousOn_id.mul ((contDiffOn_firstDeriv g.contDiffOn).continuousOn.mono hsub))
  have hdiff : DifferentiableOn ℝ (fun s : ℝ ↦ g s - s * firstDeriv g s) (Ioo x y) :=
    fun s hs ↦
      (g.hasDerivAt_sub_mul_firstDeriv (lt_of_le_of_lt (mem_Ici.mp hx) hs.1)).differentiableAt
        |>.differentiableWithinAt
  obtain ⟨c, ⟨hxc, _⟩, hc⟩ :=
    exists_deriv_eq_slope (fun s : ℝ ↦ g s - s * firstDeriv g s) hxy hcont hdiff
  have hcs : 0 < c := lt_of_le_of_lt (mem_Ici.mp hx) hxc
  have hc_neg : deriv (fun s : ℝ ↦ g s - s * firstDeriv g s) c < 0 := by
    rw [(g.hasDerivAt_sub_mul_firstDeriv hcs).deriv]
    nlinarith [g.secondDeriv_pos hcs]
  rw [hc, div_lt_iff₀ (sub_pos.mpr hxy), zero_mul, sub_lt_zero] at hc_neg
  exact hc_neg

/-- Bound `\eqref{cor 1}`: `g(t) - t g'(t) ≤ g(0)` for all `t ≥ 0` (strict for `t > 0`). -/
theorem sub_mul_firstDeriv_le_zero {t : ℝ} (ht : 0 ≤ t) :
    g t - t * firstDeriv g t ≤ g 0 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have h := g.sub_mul_firstDeriv_strictAntiOn (le_rfl : (0 : ℝ) ≤ 0) ht hpos
    simp only [zero_mul, sub_zero] at h
    exact h.le

/-- Bound `\eqref{cor 3}`: under `\eqref{main 5}` (`g.IsNormalized`),
`0 < g(t) - t g'(t) ≤ g(0)` for all `t ≥ 0`. -/
theorem sub_mul_firstDeriv_pos (hnorm : g.IsNormalized) {t : ℝ} (ht : 0 ≤ t) :
    0 < g t - t * firstDeriv g t := by
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith
  have h1 : g (t + 1) - (t + 1) * firstDeriv g (t + 1) ≥ 0 := by
    refine le_of_tendsto hnorm ?_
    filter_upwards [eventually_ge_atTop (t + 1)] with s hs
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hlt
    · exact le_rfl
    · exact (g.sub_mul_firstDeriv_strictAntiOn ht1 (le_trans ht1 hlt.le) hlt).le
  have hlt1 : g (t + 1) - (t + 1) * firstDeriv g (t + 1) < g t - t * firstDeriv g t :=
    g.sub_mul_firstDeriv_strictAntiOn ht ht1 (by linarith)
  linarith

/-- Existence of the asymptotic slope `g'_\infty = lim_{t → ∞} g'(t)` with `g'_\infty > 0`
(Remark `\ref{cor rem 1}` (iii)). -/
theorem exists_tendsto_firstDeriv :
    ∃ gInf : ℝ, 0 < gInf ∧ Tendsto (firstDeriv g) atTop (𝓝 gInf) := by
  obtain ⟨_, A, _, B, _, hA, _, _, hbound⟩ := g.linearGrowth
  have hupper : ∀ {t : ℝ}, 0 ≤ t → firstDeriv g t ≤ A := by
    intro t ht
    by_contra! hgt
    have hpos_diff : 0 < firstDeriv g t - A := sub_pos.mpr hgt
    have hAt : 0 ≤ A * t := mul_nonneg hA.le ht
    set s := t + (|g t| + A * t + B + 1) / (firstDeriv g t - A) with hs_def
    have hts : t < s := by
      have : 0 < (|g t| + A * t + B + 1) / (firstDeriv g t - A) := by positivity
      linarith
    obtain ⟨_, h2⟩ := hbound (le_trans ht hts.le)
    have hcont : ContinuousOn g (Icc t s) :=
      g.contDiffOn.continuousOn.mono fun z hz ↦ le_trans ht hz.1
    have hdiff : DifferentiableOn ℝ g (Ioo t s) := fun z hz ↦
      (hasDerivAt_firstDeriv_of_pos g.contDiffOn (lt_of_le_of_lt ht hz.1)).differentiableAt
        |>.differentiableWithinAt
    obtain ⟨c, ⟨htc, _⟩, hc⟩ := exists_deriv_eq_slope g hts hcont hdiff
    have hmono : firstDeriv g t ≤ firstDeriv g c :=
      (g.firstDeriv_strictMonoOn ht (le_trans ht htc.le) htc).le
    rw [← firstDeriv_eq_deriv (lt_of_le_of_lt ht htc)] at hc
    rw [hc] at hmono
    have hgs : firstDeriv g t * (s - t) ≤ g s - g t := by
      rwa [le_div_iff₀ (sub_pos.mpr hts)] at hmono
    have hst : s - t = (|g t| + A * t + B + 1) / (firstDeriv g t - A) := by rw [hs_def]; ring
    have hs_eq : firstDeriv g t * (s - t) = A * (s - t) + (|g t| + A * t + B + 1) := by
      have hne : firstDeriv g t - A ≠ 0 := hpos_diff.ne'
      rw [hst]
      calc firstDeriv g t * ((|g t| + A * t + B + 1) / (firstDeriv g t - A))
          = ((firstDeriv g t - A) + A) * ((|g t| + A * t + B + 1) / (firstDeriv g t - A)) := by
              ring
        _ = A * ((|g t| + A * t + B + 1) / (firstDeriv g t - A)) +
              (|g t| + A * t + B + 1) := by
            field_simp [hne]; ring
    have hAst : A * s = A * t + A * (s - t) := by ring
    have hgt_abs : -|g t| ≤ g t := neg_abs_le (g t)
    linarith
  let f : ℝ → ℝ := fun t ↦ firstDeriv g (max 0 t)
  have hf_mono : Monotone f := fun x y hxy ↦ by
    rcases eq_or_lt_of_le (max_le_max (le_rfl : (0 : ℝ) ≤ 0) hxy) with heq | hlt
    · simp [f, heq]
    · exact (g.firstDeriv_strictMonoOn (le_max_left 0 x) (le_max_left 0 y) hlt).le
  have hf_bdd : BddAbove (range f) :=
    ⟨A, by rintro _ ⟨t, rfl⟩; exact hupper (le_max_left 0 t)⟩
  have hlim_f : Tendsto f atTop (𝓝 (⨆ t, f t)) := tendsto_atTop_ciSup hf_mono hf_bdd
  have hlim : Tendsto (firstDeriv g) atTop (𝓝 (⨆ t, f t)) := by
    refine hlim_f.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [f, max_eq_right ht]
  have hpos_sup : 0 < ⨆ t, f t := by
    have h1 : f 1 ≤ ⨆ t, f t := le_ciSup hf_bdd 1
    have hf1 : f 1 = firstDeriv g 1 := by simp [f]
    linarith [g.firstDeriv_pos zero_lt_one]
  exact ⟨⨆ t, f t, hpos_sup, hlim⟩

/-- Under `lim_{t → ∞} g'(t) = g'_\infty`, we also have `lim_{t → ∞} g(t) / t = g'_\infty`
(Remark `\ref{cor rem 1}` (iii)). -/
theorem tendsto_div_self_of_tendsto_firstDeriv {gInf : ℝ}
    (hlim : Tendsto (firstDeriv g) atTop (𝓝 gInf)) :
    Tendsto (fun t : ℝ ↦ g t / t) atTop (𝓝 gInf) := by
  have hanti : AntitoneOn (fun s : ℝ ↦ g s - s * firstDeriv g s) (Ici 0) :=
    g.sub_mul_firstDeriv_strictAntiOn.antitoneOn
  set M := |g 0| + ∫ s in Ioi (0 : ℝ), s * secondDeriv g s
  have hsub0 : Tendsto (fun t : ℝ ↦ (g t - t * firstDeriv g t) / t) atTop (𝓝 0) := by
    have hb : ∀ᶠ t in atTop, ‖(g t - t * firstDeriv g t) / t‖ ≤ M * t⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_eq_mul_inv]
      gcongr
      have hle := g.sub_mul_firstDeriv_le_zero ht.le
      have hge : g 0 - ∫ s in Ioi (0 : ℝ), s * secondDeriv g s ≤ g t - t * firstDeriv g t :=
        le_of_tendsto g.tendsto_sub_mul_firstDeriv <|
          Filter.eventually_of_mem (eventually_ge_atTop t) fun s (hs : t ≤ s) ↦
            hanti ht.le (le_trans ht.le hs) hs
      have hint_nonneg : 0 ≤ ∫ s in Ioi (0 : ℝ), s * secondDeriv g s :=
        setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦
          mul_nonneg hs.le (g.secondDeriv_pos hs).le
      have h0_le : g 0 ≤ |g 0| := le_abs_self (g 0)
      have h0_ge : -|g 0| ≤ g 0 := neg_abs_le (g 0)
      rw [abs_le]
      exact ⟨by dsimp [M]; linarith, by dsimp [M]; linarith⟩
    refine squeeze_zero_norm' hb ?_
    simpa using (tendsto_const_nhds (x := M)).mul tendsto_inv_atTop_zero
  have hsum := hsub0.add hlim
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [ht.ne']
  ring

/-- Remainder function `R(t) = g(t) g'(t) / t - (g'(t))²` (Remark `\ref{cor rem 1}` (iii)). -/
noncomputable def asympRemainder (t : ℝ) : ℝ :=
  g t * firstDeriv g t / t - (firstDeriv g t) ^ 2

/-- Identity `g'(t) (g(t) - t g'(t)) = t R(t)` for `t ≠ 0` (`\eqref{cor 4}`). -/
theorem mul_asympRemainder_eq {t : ℝ} (ht : t ≠ 0) :
    t * g.asympRemainder t = firstDeriv g t * (g t - t * firstDeriv g t) := by
  rw [asympRemainder]
  field_simp [ht]

/-- Under `\eqref{main 5}` (`g.IsNormalized`), `R(t) = o(t⁻¹)` as `t → ∞` (`\eqref{cor 4}`). -/
theorem asympRemainder_isLittleO (hnorm : g.IsNormalized) :
    g.asympRemainder =o[atTop] fun t : ℝ ↦ t⁻¹ := by
  obtain ⟨_, _, hlim⟩ := g.exists_tendsto_firstDeriv
  have hprod : Tendsto (fun t : ℝ ↦ firstDeriv g t * (g t - t * firstDeriv g t)) atTop (𝓝 0) := by
    simpa using hlim.mul hnorm
  refine isLittleO_iff_tendsto' ?_ |>.mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h
    exact absurd (inv_eq_zero.mp h) ht.ne'
  · refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [asympRemainder]
    field_simp [ht.ne']

/-- Unit-slope rescaling `g ↦ g / g'_\infty` achieving `IsUnitAsympSlope` (`\eqref{cor 5}`)
while preserving `MuEnergyDensity` and `IsNormalized` (Remark `\ref{cor rem 1}` (iv)). -/
noncomputable def unitSlopeNormalize : MuEnergyDensity :=
  let gInf := Classical.choose g.exists_tendsto_firstDeriv
  have hgInf : 0 < gInf := (Classical.choose_spec g.exists_tendsto_firstDeriv).1
  { toFun := fun t ↦ g t / gInf
    contDiffOn := g.contDiffOn.div_const gInf
    firstDeriv_zero := by
      rw [firstDeriv_def, derivWithin_div_const, ← firstDeriv_def, g.firstDeriv_zero, zero_div]
    secondDeriv_pos := fun {t} ht ↦ by
      have heq : firstDeriv (fun r ↦ g r / gInf) = fun r ↦ firstDeriv g r / gInf := by
        ext r; rw [firstDeriv_def, derivWithin_div_const, ← firstDeriv_def]
      rw [secondDeriv_def, heq, derivWithin_div_const, ← secondDeriv_def]
      exact div_pos (g.secondDeriv_pos ht) hgInf
    linearGrowth := by
      obtain ⟨a, A, b, B, ha, hA, hb, hB, hbound⟩ := g.linearGrowth
      refine ⟨a / gInf, A / gInf, b / gInf, B / gInf, div_pos ha hgInf, div_pos hA hgInf,
        div_nonneg hb hgInf.le, div_nonneg hB hgInf.le, fun {t} ht ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hbound ht
      constructor
      · rw [div_mul_eq_mul_div, ← sub_div]
        exact div_le_div_of_nonneg_right h1 hgInf.le
      · rw [div_mul_eq_mul_div, ← add_div]
        exact div_le_div_of_nonneg_right h2 hgInf.le
    integrable_mul_secondDeriv := by
      have heq : (fun s : ℝ ↦ s * secondDeriv (fun r ↦ g r / gInf) s) =
          fun s : ℝ ↦ (s * secondDeriv g s) / gInf := by
        ext s
        have heq1 : firstDeriv (fun r ↦ g r / gInf) = fun r ↦ firstDeriv g r / gInf := by
          ext r; rw [firstDeriv_def, derivWithin_div_const, ← firstDeriv_def]
        rw [secondDeriv_def, heq1, derivWithin_div_const, ← secondDeriv_def, mul_div_assoc]
      rw [heq]
      exact g.integrable_mul_secondDeriv.div_const gInf }

/-- First derivative scaling under `unitSlopeNormalize`:
`(g.unitSlopeNormalize)'(t) = g'(t) / g'_\infty`. -/
theorem firstDeriv_unitSlopeNormalize (t : ℝ) :
    firstDeriv g.unitSlopeNormalize t =
      firstDeriv g t / Classical.choose g.exists_tendsto_firstDeriv := by
  rw [firstDeriv_def, show g.unitSlopeNormalize.toFun =
    fun y ↦ g y / Classical.choose g.exists_tendsto_firstDeriv from rfl,
    derivWithin_div_const, ← firstDeriv_def]

/-- Second derivative scaling under `unitSlopeNormalize`:
`(g.unitSlopeNormalize)''(t) = g''(t) / g'_\infty`. -/
theorem secondDeriv_unitSlopeNormalize (t : ℝ) :
    secondDeriv g.unitSlopeNormalize t =
      secondDeriv g t / Classical.choose g.exists_tendsto_firstDeriv := by
  have heq : firstDeriv g.unitSlopeNormalize =
      fun r ↦ firstDeriv g r / Classical.choose g.exists_tendsto_firstDeriv :=
    funext g.firstDeriv_unitSlopeNormalize
  rw [secondDeriv_def, heq, derivWithin_div_const, ← secondDeriv_def]

/-- `asympXi` scales under `unitSlopeNormalize`:
`Ξ_{g / g'_\infty}(t) = Ξ_g(t) / g'_\infty`. -/
theorem asympXi_unitSlopeNormalize (t : ℝ) :
    asympXi g.unitSlopeNormalize t =
      asympXi g t / Classical.choose g.exists_tendsto_firstDeriv := by
  by_cases ht : t = 0
  · subst ht
    simp only [asympXi_zero, secondDeriv_unitSlopeNormalize]
  · simp only [asympXi_of_ne_zero _ ht, firstDeriv_unitSlopeNormalize]
    ring

/-- `g.unitSlopeNormalize` has unit asymptotic slope `lim_{t → ∞} g'(t) = 1`. -/
theorem isUnitAsympSlope_unitSlopeNormalize : g.unitSlopeNormalize.IsUnitAsympSlope := by
  have hgInf : 0 < Classical.choose g.exists_tendsto_firstDeriv :=
    (Classical.choose_spec g.exists_tendsto_firstDeriv).1
  have hlim := (Classical.choose_spec g.exists_tendsto_firstDeriv).2
  rw [isUnitAsympSlope_def, show firstDeriv g.unitSlopeNormalize =
    fun r ↦ firstDeriv g r / Classical.choose g.exists_tendsto_firstDeriv from
    funext g.firstDeriv_unitSlopeNormalize]
  simpa [div_self hgInf.ne'] using hlim.div_const (Classical.choose g.exists_tendsto_firstDeriv)

/-- `unitSlopeNormalize` preserves the normalization condition `\eqref{main 5}`
(`IsNormalized`, Remark `\ref{cor rem 1}` (iv)). -/
theorem isNormalized_unitSlopeNormalize (hnorm : g.IsNormalized) :
    g.unitSlopeNormalize.IsNormalized := by
  rw [isNormalized_def] at hnorm ⊢
  have hlim : Tendsto
      (fun t : ℝ ↦ (g t - t * firstDeriv g t) / Classical.choose g.exists_tendsto_firstDeriv)
      atTop (𝓝 0) := by
    simpa using hnorm.div_const (Classical.choose g.exists_tendsto_firstDeriv)
  refine hlim.congr fun t ↦ ?_
  rw [g.firstDeriv_unitSlopeNormalize]
  change (g t - t * firstDeriv g t) / Classical.choose g.exists_tendsto_firstDeriv =
    g t / Classical.choose g.exists_tendsto_firstDeriv -
      t * (firstDeriv g t / Classical.choose g.exists_tendsto_firstDeriv)
  ring

/-- Defect function `h(t) = 1 - g'(t)` from `\eqref{cor 5}`. -/
noncomputable def asympDefectH (t : ℝ) : ℝ :=
  1 - firstDeriv g t

/-- Unfolding identity for `asympDefectH`. -/
theorem asympDefectH_def (t : ℝ) : g.asympDefectH t = 1 - firstDeriv g t := rfl

/-- Explicit relation `Ξ(t) = (1 - h(t)) / t` for `t > 0` (`\eqref{cor 5}`). -/
theorem asympXi_eq_one_sub_asympDefectH_div {t : ℝ} (ht : 0 < t) :
    asympXi g t = (1 - g.asympDefectH t) / t := by
  rw [asympXi_of_ne_zero g ht.ne', asympDefectH_def]
  ring

/-- Under unit asymptotic slope (`g.IsUnitAsympSlope`), `0 < h(t) ≤ 1` for all `t ≥ 0`
(`\eqref{cor 5}`). -/
theorem asympDefectH_bounds (hunit : g.IsUnitAsympSlope) {t : ℝ} (ht : 0 ≤ t) :
    0 < g.asympDefectH t ∧ g.asympDefectH t ≤ 1 := by
  rw [asympDefectH_def]
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith
  refine ⟨sub_pos.mpr ?_, by linarith [g.firstDeriv_nonneg ht]⟩
  have h1 : firstDeriv g (t + 1) ≤ 1 := by
    refine ge_of_tendsto hunit ?_
    filter_upwards [eventually_ge_atTop (t + 1)] with s hs
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hlt
    · exact le_rfl
    · exact (g.firstDeriv_strictMonoOn ht1 (le_trans ht1 hlt.le) hlt).le
  linarith [g.firstDeriv_strictMonoOn ht ht1 (by linarith)]

/-- Under unit asymptotic slope, `lim_{t → ∞} h(t) = 0`. -/
theorem tendsto_asympDefectH (hunit : g.IsUnitAsympSlope) :
    Tendsto g.asympDefectH atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hunit
  rw [sub_self] at h
  exact h

/-- Any `g : MuEnergyDensity` satisfying `\eqref{cor 9}` (`g.HasMuDecay μ` with `μ > 2`)
automatically satisfies the normalization condition `\eqref{main 5}` (`g.IsNormalized`). -/
theorem isNormalized_of_hasMuDecay {μ : ℝ} (hdecay : g.HasMuDecay μ) :
    g.IsNormalized := by
  rw [isNormalized_def]
  rcases hdecay with ⟨hμ, c₁, _, _, _, hbound⟩
  have hrpow : Tendsto (fun t : ℝ ↦ c₁ * t ^ (2 - μ)) atTop (𝓝 0) := by
    rw [← mul_zero c₁, ← neg_neg (2 - μ)]
    exact tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by linarith))
  refine squeeze_zero_norm' ?_ hrpow
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  exact (hbound ht).1

/-- Any `g : MuEnergyDensity` satisfying `\eqref{cor 9}` (`g.HasMuDecay μ` with `μ > 2`)
automatically has unit asymptotic slope `g.IsUnitAsympSlope` (`\eqref{cor 5}`). -/
theorem isUnitAsympSlope_of_hasMuDecay {μ : ℝ} (hdecay : g.HasMuDecay μ) :
    g.IsUnitAsympSlope := by
  rw [isUnitAsympSlope_def]
  rcases hdecay with ⟨hμ, _, c₂, _, _, hbound⟩
  have hrpow : Tendsto (fun t : ℝ ↦ c₂ * t ^ (1 - μ)) atTop (𝓝 0) := by
    rw [← mul_zero c₂, ← neg_neg (1 - μ)]
    exact tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by linarith))
  have hsub : Tendsto (fun t : ℝ ↦ 1 - firstDeriv g t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hrpow
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (hbound ht).2.1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (hbound ht).2.2
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
  rw [sub_zero] at h1
  exact h1.congr fun t ↦ sub_sub_cancel 1 (firstDeriv g t)

/-- Asymptotic equivalence of `\eqref{cor 9}`: if `μ > 2` and the decay bounds
`|g(t) - t g'(t)| ≤ c₁ t^(2 - μ)` and `0 ≤ 1 - g'(t) ≤ c₂ t^(1 - μ)` hold for all `t ≥ 1`,
then `g.HasMuDecay μ` holds for all `t > 0`. -/
theorem hasMuDecay_of_ge_one {μ : ℝ} (hμ : 2 < μ)
    (hge1 : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {t : ℝ}, 1 ≤ t →
      |g t - t * firstDeriv g t| ≤ c₁ * t ^ (2 - μ) ∧
        0 ≤ 1 - firstDeriv g t ∧ 1 - firstDeriv g t ≤ c₂ * t ^ (1 - μ)) :
    g.HasMuDecay μ := by
  rcases hge1 with ⟨c₁, c₂, hc₁, hc₂, hbound⟩
  have hnorm : g.IsNormalized := by
    rw [isNormalized_def]
    have hrpow : Tendsto (fun t : ℝ ↦ c₁ * t ^ (2 - μ)) atTop (𝓝 0) := by
      rw [← mul_zero c₁, ← neg_neg (2 - μ)]
      exact tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by linarith))
    refine squeeze_zero_norm' ?_ hrpow
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact (hbound ht).1
  have hunit : g.IsUnitAsympSlope := by
    rw [isUnitAsympSlope_def]
    have hrpow : Tendsto (fun t : ℝ ↦ c₂ * t ^ (1 - μ)) atTop (𝓝 0) := by
      rw [← mul_zero c₂, ← neg_neg (1 - μ)]
      exact tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by linarith))
    have hsub : Tendsto (fun t : ℝ ↦ 1 - firstDeriv g t) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hrpow
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        exact (hbound ht).2.1
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        exact (hbound ht).2.2
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
    rw [sub_zero] at h1
    exact h1.congr fun t ↦ sub_sub_cancel 1 (firstDeriv g t)
  have hg0_pos : 0 < g 0 := by
    simpa using g.sub_mul_firstDeriv_pos hnorm le_rfl
  have hc₁' : 0 < max c₁ (g 0) := lt_max_of_lt_left hc₁
  have hc₂' : 0 < max c₂ 1 := lt_max_of_lt_left hc₂
  refine ⟨hμ, max c₁ (g 0), max c₂ 1, hc₁', hc₂', fun {t} ht ↦ ?_⟩
  have hdef := g.asympDefectH_bounds hunit ht.le
  rw [asympDefectH_def] at hdef
  refine ⟨?_, hdef.1.le, ?_⟩
  · rcases le_or_gt 1 t with ht1 | ht1
    · exact le_trans (hbound ht1).1
        (mul_le_mul_of_nonneg_right (le_max_left c₁ (g 0)) (Real.rpow_nonneg ht.le _))
    · have hrpow2 : 1 ≤ t ^ (2 - μ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1.le (by linarith)
      have hpos_sub : 0 < g t - t * firstDeriv g t := g.sub_mul_firstDeriv_pos hnorm ht.le
      rw [abs_of_pos hpos_sub]
      exact le_trans (g.sub_mul_firstDeriv_le_zero ht.le)
        (le_trans (le_max_right c₁ (g 0)) (le_mul_of_one_le_right hc₁'.le hrpow2))
  · rcases le_or_gt 1 t with ht1 | ht1
    · exact le_trans (hbound ht1).2.2
        (mul_le_mul_of_nonneg_right (le_max_left c₂ 1) (Real.rpow_nonneg ht.le _))
    · have hrpow1 : 1 ≤ t ^ (1 - μ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1.le (by linarith)
      exact le_trans hdef.2
        (le_trans (le_max_right c₂ 1) (le_mul_of_one_le_right hc₂'.le hrpow1))

private lemma tendsto_const_mul_rpow_atTop {c r : ℝ} (hr : r < 0) :
    Tendsto (fun t : ℝ ↦ c * t ^ r) atTop (𝓝 0) := by
  rw [← mul_zero c, ← neg_neg r]
  exact tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (neg_pos.mpr hr))

/-- Asymptotic equivalence of `\eqref{cor 9}`: if `μ > 2` and the decay bounds
`|g(t) - t g'(t)| ≤ c₁ t^(2 - μ)` and `0 ≤ 1 - g'(t) ≤ c₂ t^(1 - μ)` hold eventually as
`t → ∞`, then `g.HasMuDecay μ` holds for all `t > 0`. -/
theorem hasMuDecay_of_eventually {μ : ℝ} (hμ : 2 < μ)
    (hev : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ t : ℝ in atTop,
      |g t - t * firstDeriv g t| ≤ c₁ * t ^ (2 - μ) ∧
        0 ≤ 1 - firstDeriv g t ∧ 1 - firstDeriv g t ≤ c₂ * t ^ (1 - μ)) :
    g.HasMuDecay μ := by
  rcases hev with ⟨c₁, c₂, hc₁, hc₂, hbound⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hbound
  have hnorm : g.IsNormalized := by
    refine squeeze_zero_norm' ?_ (tendsto_const_mul_rpow_atTop (c := c₁) (r := 2 - μ) (by linarith))
    filter_upwards [hbound] with t ht
    simpa [Real.norm_eq_abs] using ht.1
  have hunit : g.IsUnitAsympSlope := by
    rw [isUnitAsympSlope_def]
    have hsub : Tendsto (fun t : ℝ ↦ 1 - firstDeriv g t) atTop (𝓝 0) :=
      squeeze_zero' (hbound.mono fun _ ht ↦ ht.2.1) (hbound.mono fun _ ht ↦ ht.2.2)
        (tendsto_const_mul_rpow_atTop (c := c₂) (r := 1 - μ) (by linarith))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
  set T : ℝ := max M 1
  have hg0_pos : 0 < g 0 := by
    simpa using g.sub_mul_firstDeriv_pos hnorm le_rfl
  set c₁' : ℝ := max c₁ (g 0 * T ^ (μ - 2))
  set c₂' : ℝ := max c₂ (T ^ (μ - 1))
  have hc₁' : 0 < c₁' := lt_max_of_lt_left hc₁
  have hc₂' : 0 < c₂' := lt_max_of_lt_left hc₂
  refine g.hasMuDecay_of_ge_one hμ ⟨c₁', c₂', hc₁', hc₂', fun {t} ht1 ↦ ?_⟩
  rcases le_or_gt T t with htT | htT
  · obtain ⟨h1, h2, h3⟩ := hM t (le_trans (le_max_left M 1) htT)
    have ht_nonneg : 0 ≤ t := by linarith
    refine ⟨le_trans h1 ?_, h2, le_trans h3 ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_nonneg _)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_nonneg _)
  · have ht_nonneg : 0 ≤ t := by linarith
    have ht_pos : 0 < t := by linarith
    have hdef := g.asympDefectH_bounds hunit ht_nonneg
    rw [asympDefectH_def] at hdef
    refine ⟨?_, hdef.1.le, ?_⟩
    · have hpos_sub : 0 < g t - t * firstDeriv g t := g.sub_mul_firstDeriv_pos hnorm ht_nonneg
      rw [abs_of_pos hpos_sub]
      have hrpow2 : 1 ≤ T ^ (μ - 2) * t ^ (2 - μ) := by
        rw [show (2 - μ : ℝ) = -(μ - 2) by ring, Real.rpow_neg ht_nonneg, ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos ht_pos _)]
        exact Real.rpow_le_rpow ht_nonneg htT.le (by linarith)
      calc g t - t * firstDeriv g t
          ≤ g 0 := g.sub_mul_firstDeriv_le_zero ht_nonneg
        _ ≤ g 0 * (T ^ (μ - 2) * t ^ (2 - μ)) := le_mul_of_one_le_right hg0_pos.le hrpow2
        _ = (g 0 * T ^ (μ - 2)) * t ^ (2 - μ) := by ring
        _ ≤ c₁' * t ^ (2 - μ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_nonneg _)
    · have hrpow1 : 1 ≤ T ^ (μ - 1) * t ^ (1 - μ) := by
        rw [show (1 - μ : ℝ) = -(μ - 1) by ring, Real.rpow_neg ht_nonneg, ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos ht_pos _)]
        exact Real.rpow_le_rpow ht_nonneg htT.le (by linarith)
      calc 1 - firstDeriv g t
          ≤ 1 := hdef.2
        _ ≤ T ^ (μ - 1) * t ^ (1 - μ) := hrpow1
        _ ≤ c₂' * t ^ (1 - μ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_nonneg _)

/-- When `g` is already normalized (`IsNormalized`) and has unit asymptotic slope
(`IsUnitAsympSlope`), `g.shiftNormalize.unitSlopeNormalize` agrees pointwise with `g`. -/
theorem shiftNormalize_unitSlopeNormalize_eq_self
    (hnorm : g.IsNormalized) (hunit : g.IsUnitAsympSlope) (t : ℝ) :
    g.shiftNormalize.unitSlopeNormalize t = g t := by
  have hgInf : Classical.choose g.shiftNormalize.exists_tendsto_firstDeriv = 1 :=
    tendsto_nhds_unique (Classical.choose_spec g.shiftNormalize.exists_tendsto_firstDeriv).2
      (g.isUnitAsympSlope_shiftNormalize hunit)
  change g.shiftNormalize t / Classical.choose g.shiftNormalize.exists_tendsto_firstDeriv = g t
  rw [hgInf, div_one, g.shiftNormalize_eq_of_isNormalized hnorm t]

/-- Passing to the normalized unit-slope representative `g.shiftNormalize.unitSlopeNormalize`
preserves `HasMuDecay μ`. -/
theorem HasMuDecay.shiftNormalize_unitSlopeNormalize {μ : ℝ} (hdecay : g.HasMuDecay μ) :
    g.shiftNormalize.unitSlopeNormalize.HasMuDecay μ := by
  have hnorm : g.IsNormalized := g.isNormalized_of_hasMuDecay hdecay
  have hunit : g.IsUnitAsympSlope := g.isUnitAsympSlope_of_hasMuDecay hdecay
  have heq : (g.shiftNormalize.unitSlopeNormalize : ℝ → ℝ) = g :=
    funext (g.shiftNormalize_unitSlopeNormalize_eq_self hnorm hunit)
  rw [HasMuDecay, heq]
  exact hdecay

end MuEnergyDensity

end Papers.arxiv_2102_08714
