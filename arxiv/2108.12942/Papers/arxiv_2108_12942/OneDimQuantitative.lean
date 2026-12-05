module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wing Tat Leung, Guang Lin, Zecheng Zhang,
   "NH-PINN: Neural homogenization based physics-informed neural network for multiscale
   problems", arXiv:2108.12942, https://arxiv.org/abs/2108.12942. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wing Tat Leung, Guang Lin, and Zecheng Zhang,
"NH-PINN: Neural homogenization based physics-informed neural network for multiscale problems"
("Neural homogenization and the physics-informed neural network for the multiscale problems"),
arXiv:2108.12942 (v1), https://arxiv.org/abs/2108.12942.
Original paper copyright (c) 2021 Wing Tat Leung, Guang Lin, and Zecheng Zhang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
formulations, derivations, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.OneDimHomogenization
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# One-Dimensional Periodic Cell Correctors and Quantitative Homogenization

Formalization under standard Lean axioms of the one-dimensional homogenization theory from
`arXiv:2108.12942v1` (*NH-PINN: Neural homogenization based physics-informed neural network for
multiscale problems* by Wing Tat Leung, Guang Lin, and Zecheng Zhang):

1. Explicit `1`-periodic zero-mean cell corrector `oneDimCellCorrector` solving `-(a χ')' = a'`
   and reproducing `∫ y in 0..1, (a y + a y * deriv χ y) = a*`.
2. Explicit homogeneous-Dirichlet solution `oneDimDirichletBVP` of `-(a u')' = f` on `[xL, xR]`
   with classical uniqueness and constant-coefficient scaling.
3. Quantitative periodic oscillatory integral bound `|∫ s in xL..x, g (s / ε) * φ s| ≤ C * ε`,
   uniform `L^∞` and `L^2` convergence `u_ε → u₀`, and the first-order corrector `L^∞` and
   weighted energy remainder estimates (`|R| ≤ C * ε` and `∫ a_ε (R')^2 ≤ C * ε`).
4. Coarse-FEM periodic averaging limit and relative `L^2` error limit `1 - a* / ā` (Section 2.2).

Benchmark instantiations for Sections 2.1, 2.2, and 5.3 are provided in
`Papers/arxiv_2108_12942/OneDimBenchmarks.lean`.

## Main declarations

* `oneDimCellRaw`, `oneDimCellCorrector`,
  `periodic_oneDimCellCorrector`, `integral_oneDimCellCorrector_eq_zero`,
  `hasDerivAt_oneDimCellCorrector`, `flux_oneDimCellCorrector`,
  `cellODE_oneDimCellCorrector`, `integral_homogenized_oneDimCellCorrector`
* `oneDimForcePrim`, `oneDimDirichletFluxConst`,
  `oneDimDirichletBVP`, `oneDimDirichletBVP_left`,
  `oneDimDirichletBVP_right`, `hasDerivAt_oneDimDirichletBVP`,
  `hasDerivWithinAt_oneDimDirichletBVP`,
  `hasDerivAt_flux_oneDimDirichletBVP`, `oneDimDirichletBVP_unique`,
  `oneDimDirichletBVP_const_eq_mul`
* `exists_abs_intervalIntegral_periodic_mul_le`,
  `oneDimHomogRemainder`, `oneDim_homog_Linf_L2_convergence`,
  `oneDimHomogRemainder_estimates`
* `tendsto_intervalIntegral_periodic_rescaled_mul`,
  `tendsto_relL2_arithAvgSol_sub_multiscale`

## Source correspondence

* Section 1 (`arXiv:2108.12942v1`, lines 111–120): `u_ε → u₀` in `L^2` as `ε → 0⁺`.
* Section 2.2 (`\label{pinn_reason_sec}`, lines 212–244):
  `tendsto_intervalIntegral_periodic_rescaled_mul`, `tendsto_relL2_arithAvgSol_sub_multiscale`.
* Section 3 (`\label{homog_cell_prob}`, lines 308–358): `oneDimCellCorrector`,
  `cellODE_oneDimCellCorrector`, `integral_homogenized_oneDimCellCorrector`,
  `oneDimHomogRemainder`, `oneDimHomogRemainder_estimates`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_12942

open MeasureTheory Set Filter Topology TauCeti.PDE

/-! ### Private integration and periodic-bound helpers -/

private lemma intervalIntegrable_Icc {f : ℝ → ℝ} {xL xR a b : ℝ}
    (hf : IntervalIntegrable f volume xL xR) (ha : a ∈ Icc xL xR) (hb : b ∈ Icc xL xR) :
    IntervalIntegrable f volume a b :=
  hf.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ha) (Icc_subset_uIcc hb))

private lemma intervalIntegral_hasDerivWithinAt_right_Icc {g : ℝ → ℝ} {xL xR x : ℝ}
    (hLR : xL < xR) (hg : ContinuousOn g (Icc xL xR)) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (fun y ↦ ∫ ξ in xL..y, g ξ) (g x) (Icc xL xR) x := by
  have hint : IntervalIntegrable g volume xL x :=
    (hg.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  rcases hx.1.eq_or_lt with hxL | hLx
  · subst hxL
    have hmem : Ioo xL xR ∈ 𝓝[>] xL := inter_mem_nhdsWithin (Ioi xL) (Iio_mem_nhds hLR)
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint
      ⟨Ioo xL xR, hmem, (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      ((hg xL ⟨le_rfl, hLR.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem Ioo_subset_Icc_self))).mono Icc_subset_Ici_self
  · rcases hx.2.eq_or_lt with hxR | hxR
    · subst hxR
      have hmem : Ioc xL x ∈ 𝓝[≤] x := by
        rw [← Ioi_inter_Iic, Set.inter_comm]
        exact inter_mem_nhdsWithin (Iic x) (Ioi_mem_nhds hLx)
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint
        ⟨Ioc xL x, hmem, (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc⟩
        ((hg x ⟨hLx.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset hmem Ioc_subset_Icc_self))).mono Icc_subset_Iic_self
    · exact (intervalIntegral.integral_hasDerivAt_right hint
        ⟨Ioo xL xR, Ioo_mem_nhds hLx hxR,
          (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        (hg.continuousAt (Icc_mem_nhds hLx hxR))).hasDerivWithinAt

private lemma intervalIntegral_pos_of_continuousOn_pos {g : ℝ → ℝ} {xL xR : ℝ} (hLR : xL < xR)
    (hg : ContinuousOn g (Icc xL xR)) (hpos : ∀ ξ ∈ Icc xL xR, 0 < g ξ) :
    0 < ∫ ξ in xL..xR, g ξ := by
  obtain ⟨ξ₀, hξ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hLR.le) hg
  have hle : ∫ _ in xL..xR, g ξ₀ ≤ ∫ ξ in xL..xR, g ξ :=
    intervalIntegral.integral_mono_on hLR.le intervalIntegrable_const
      (hg.mono (uIcc_of_le hLR.le).subset).intervalIntegrable fun ξ hξ ↦ hmin hξ
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith [mul_pos (sub_pos.mpr hLR) (hpos ξ₀ hξ₀)]

private lemma periodic_continuous_bounds {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : Continuous f)
    (hper : Function.Periodic f T) :
    ∃ m M : ℝ, (∀ y, m ≤ f y ∧ f y ≤ M) ∧ ∃ y_m y_M, f y_m = m ∧ f y_M = M := by
  obtain ⟨y_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hf.continuousOn
  obtain ⟨y_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hf.continuousOn
  refine ⟨f y_min, f y_max, fun y ↦ ?_, y_min, y_max, rfl, rfl⟩
  obtain ⟨z, hz, hyz⟩ := hper.exists_mem_Ico₀ hT y
  rw [hyz]; exact ⟨hmin (Ico_subset_Icc_self hz), hmax (Ico_subset_Icc_self hz)⟩

private lemma exists_bound_intervalIntegral_periodic_of_zero_mean {g : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hg_zero : ∫ y in (0 : ℝ)..T, g y = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |∫ τ in (0 : ℝ)..y, g τ| ≤ M := by
  let G : ℝ → ℝ := fun y ↦ ∫ τ in (0 : ℝ)..y, g τ
  have hG_per : Function.Periodic G T := fun y ↦ by
    have hint : ∀ u v, IntervalIntegrable g volume u v := fun u v ↦ hg_cont.intervalIntegrable u v
    have hshift : ∫ τ in y..y + T, g τ = ∫ τ in (0 : ℝ)..T, g τ := by
      simpa only [zero_add] using hg_per.intervalIntegral_add_eq y 0
    dsimp only [G]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 y) (hint y (y + T)),
      hshift, hg_zero, add_zero]
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun u v ↦ hg_cont.intervalIntegrable u v) 0
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    hG_cont.abs.continuousOn
  refine ⟨|G y₀|, abs_nonneg _, fun y ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := hG_per.exists_mem_Ico₀ hT y
  change |G y| ≤ |G y₀|; rw [hyz]; exact hy₀ (Ico_subset_Icc_self hz)

/-! ### Part 1: Explicit 1D Periodic Cell Corrector -/

/-- Unshifted 1D cell corrector primitive `∫ s in 0..y, (a* / a s - 1)`. -/
def oneDimCellRaw (a : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, (harmonicAverageInterval a 0 1 / a s - 1)

theorem oneDimCellRaw_def (a : ℝ → ℝ) (y : ℝ) :
    oneDimCellRaw a y = ∫ s in (0 : ℝ)..y, (harmonicAverageInterval a 0 1 / a s - 1) := by rfl

/-- Zero-mean 1D periodic cell corrector
`χ(y) = oneDimCellRaw a y - ∫ t in 0..1, oneDimCellRaw a t`. -/
def oneDimCellCorrector (a : ℝ → ℝ) (y : ℝ) : ℝ :=
  oneDimCellRaw a y - ∫ t in (0 : ℝ)..1, oneDimCellRaw a t

theorem oneDimCellCorrector_def (a : ℝ → ℝ) (y : ℝ) :
    oneDimCellCorrector a y = oneDimCellRaw a y - ∫ t in (0 : ℝ)..1, oneDimCellRaw a t := by rfl

private lemma continuous_oneDimCellIntegrand {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ y, 0 < a y) : Continuous (fun s ↦ harmonicAverageInterval a 0 1 / a s - 1) :=
  (continuous_const.div ha fun s ↦ (hpos s).ne').sub continuous_const

private lemma integral_oneDimCellIntegrand_unit {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ y, 0 < a y) :
    ∫ s in (0 : ℝ)..1, (harmonicAverageInterval a 0 1 / a s - 1) = 0 := by
  have hint_inv : IntervalIntegrable (fun s ↦ (a s)⁻¹) volume 0 1 :=
    (ha.inv₀ fun s ↦ (hpos s).ne').continuousOn.intervalIntegrable
  have hint_div : IntervalIntegrable (fun s ↦ harmonicAverageInterval a 0 1 / a s) volume 0 1 := by
    simpa only [div_eq_mul_inv] using hint_inv.const_mul (harmonicAverageInterval a 0 1)
  rw [intervalIntegral.integral_sub hint_div intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  have h1 : ∫ s in (0 : ℝ)..1, harmonicAverageInterval a 0 1 / a s =
      harmonicAverageInterval a 0 1 * ∫ s in (0 : ℝ)..1, (a s)⁻¹ := by
    simpa only [div_eq_mul_inv] using
      intervalIntegral.integral_const_mul (harmonicAverageInterval a 0 1) (fun s ↦ (a s)⁻¹)
  have hpos_int : 0 < ∫ s in (0 : ℝ)..1, (a s)⁻¹ :=
    intervalIntegral_pos_of_continuousOn_pos (by norm_num)
      (ha.inv₀ fun s ↦ (hpos s).ne').continuousOn fun s _ ↦ inv_pos.mpr (hpos s)
  rw [h1, harmonicAverageInterval_eq_div, sub_zero]
  field_simp [hpos_int.ne']; ring

/-- The explicit 1D cell corrector `oneDimCellCorrector a` is `1`-periodic when `a` is continuous,
`1`-periodic, and strictly positive everywhere. -/
theorem periodic_oneDimCellCorrector {a : ℝ → ℝ} (ha : Continuous a) (hper : Function.Periodic a 1)
    (hpos : ∀ y, 0 < a y) : Function.Periodic (oneDimCellCorrector a) 1 := by
  intro y
  have hcont := continuous_oneDimCellIntegrand ha hpos
  have hper_g : Function.Periodic (fun s ↦ harmonicAverageInterval a 0 1 / a s - 1) 1 := fun s ↦ by
    simp only [hper s]
  have hint_all : ∀ u v, IntervalIntegrable
      (fun s ↦ harmonicAverageInterval a 0 1 / a s - 1) volume u v :=
    fun u v ↦ hcont.intervalIntegrable u v
  have hadd : oneDimCellRaw a (y + 1) =
      oneDimCellRaw a y + ∫ s in y..y + 1, (harmonicAverageInterval a 0 1 / a s - 1) := by
    rw [oneDimCellRaw_def, oneDimCellRaw_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 y) (hint_all y (y + 1))]
  have hshift : ∫ s in y..y + 1, (harmonicAverageInterval a 0 1 / a s - 1) =
      ∫ s in (0 : ℝ)..1, (harmonicAverageInterval a 0 1 / a s - 1) := by
    simpa only [zero_add] using hper_g.intervalIntegral_add_eq y 0
  rw [oneDimCellCorrector_def, oneDimCellCorrector_def, hadd, hshift,
    integral_oneDimCellIntegrand_unit ha hpos, add_zero]

/-- The explicit 1D cell corrector has zero mean over `[0, 1]`. -/
theorem integral_oneDimCellCorrector_eq_zero {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ y, 0 < a y) : ∫ y in (0 : ℝ)..1, oneDimCellCorrector a y = 0 := by
  have hraw : Continuous (oneDimCellRaw a) := by
    rw [show oneDimCellRaw a = fun y ↦ ∫ s in (0 : ℝ)..y,
        (harmonicAverageInterval a 0 1 / a s - 1) from funext fun y ↦ oneDimCellRaw_def a y]
    exact intervalIntegral.continuous_primitive
      (fun u v ↦ (continuous_oneDimCellIntegrand ha hpos).intervalIntegrable u v) 0
  have hint_raw : IntervalIntegrable (oneDimCellRaw a) volume 0 1 := hraw.intervalIntegrable 0 1
  rw [show oneDimCellCorrector a = fun y ↦
      oneDimCellRaw a y - ∫ t in (0 : ℝ)..1, oneDimCellRaw a t from
      funext fun y ↦ oneDimCellCorrector_def a y,
    intervalIntegral.integral_sub hint_raw intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, sub_self]

/-- Derivative of `oneDimCellCorrector a` at every `y : ℝ`:
`(oneDimCellCorrector a)'(y) = a* / a(y) - 1`. -/
theorem hasDerivAt_oneDimCellCorrector {a : ℝ → ℝ} (ha : Continuous a) (hpos : ∀ y, 0 < a y)
    (y : ℝ) :
    HasDerivAt (oneDimCellCorrector a) (harmonicAverageInterval a 0 1 / a y - 1) y := by
  have hcont := continuous_oneDimCellIntegrand ha hpos
  rw [show oneDimCellCorrector a = fun z ↦
      (∫ s in (0 : ℝ)..z, (harmonicAverageInterval a 0 1 / a s - 1)) -
        ∫ t in (0 : ℝ)..1, oneDimCellRaw a t from
      funext fun z ↦ by rw [oneDimCellCorrector_def, oneDimCellRaw_def]]
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 y)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 y)) hcont.continuousAt).sub_const _

/-- Constant flux identity for the 1D cell corrector: `a(y) * (1 + χ'(y)) = a*`. -/
theorem flux_oneDimCellCorrector {a : ℝ → ℝ} (ha : Continuous a) (hpos : ∀ y, 0 < a y) (y : ℝ) :
    a y * (1 + deriv (oneDimCellCorrector a) y) = harmonicAverageInterval a 0 1 := by
  rw [(hasDerivAt_oneDimCellCorrector ha hpos y).deriv]
  have hy : a y ≠ 0 := (hpos y).ne'
  field_simp [hy]; ring

/-- Classical cell-problem ODE `-(a χ')' = a'` at points where `a` is differentiable. -/
theorem cellODE_oneDimCellCorrector {a : ℝ → ℝ} (ha : Continuous a) (hpos : ∀ y, 0 < a y)
    {y : ℝ} {a' : ℝ → ℝ} (ha' : HasDerivAt a (a' y) y) :
    HasDerivAt (fun z ↦ -(a z * deriv (oneDimCellCorrector a) z)) (a' y) y := by
  rw [show (fun z ↦ -(a z * deriv (oneDimCellCorrector a) z)) =
      fun z ↦ a z - harmonicAverageInterval a 0 1 from
      funext fun z ↦ by linarith [flux_oneDimCellCorrector ha hpos z]]
  exact ha'.sub_const _

/-- Homogenized conductivity integral representation `∫ y in 0..1, (a y + a y * χ'(y)) = a*`. -/
theorem integral_homogenized_oneDimCellCorrector {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ y, 0 < a y) :
    ∫ y in (0 : ℝ)..1, (a y + a y * deriv (oneDimCellCorrector a) y) =
      harmonicAverageInterval a 0 1 := by
  have hcongr : EqOn (fun y ↦ a y + a y * deriv (oneDimCellCorrector a) y)
      (fun _ ↦ harmonicAverageInterval a 0 1) (uIcc 0 1) := fun y _ ↦ by
    linarith [flux_oneDimCellCorrector ha hpos y]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, one_mul]

/-! ### Part 2: Exact 1D Homogeneous-Dirichlet BVP and Uniqueness -/

/-- Left-integrated forcing `F₀(x) = -∫ s in xL..x, f s`. -/
def oneDimForcePrim (f : ℝ → ℝ) (xL x : ℝ) : ℝ := -∫ s in xL..x, f s

theorem oneDimForcePrim_def (f : ℝ → ℝ) (xL x : ℝ) :
    oneDimForcePrim f xL x = -∫ s in xL..x, f s := by rfl

@[simp, grind =] theorem oneDimForcePrim_left (f : ℝ → ℝ) (xL : ℝ) :
    oneDimForcePrim f xL xL = 0 := by simp [oneDimForcePrim_def]

/-- Boundary flux constant ensuring `u(xR) = 0` for the homogeneous-Dirichlet solution of
`-(a u')' = f` on `[xL, xR]`. -/
def oneDimDirichletFluxConst (a f : ℝ → ℝ) (xL xR : ℝ) : ℝ :=
  -(∫ s in xL..xR, (a s)⁻¹ * oneDimForcePrim f xL s) / ∫ s in xL..xR, (a s)⁻¹

theorem oneDimDirichletFluxConst_def (a f : ℝ → ℝ) (xL xR : ℝ) :
    oneDimDirichletFluxConst a f xL xR =
      -(∫ s in xL..xR, (a s)⁻¹ * oneDimForcePrim f xL s) / ∫ s in xL..xR, (a s)⁻¹ := by rfl

/-- Exact solution of `-(a u')' = f` on `[xL, xR]` with `u(xL) = u(xR) = 0`. -/
def oneDimDirichletBVP (a f : ℝ → ℝ) (xL xR x : ℝ) : ℝ :=
  ∫ s in xL..x, (a s)⁻¹ * (oneDimForcePrim f xL s + oneDimDirichletFluxConst a f xL xR)

theorem oneDimDirichletBVP_def (a f : ℝ → ℝ) (xL xR x : ℝ) :
    oneDimDirichletBVP a f xL xR x =
      ∫ s in xL..x, (a s)⁻¹ * (oneDimForcePrim f xL s + oneDimDirichletFluxConst a f xL xR) := by
  rfl

@[simp, grind =] theorem oneDimDirichletBVP_left (a f : ℝ → ℝ) (xL xR : ℝ) :
    oneDimDirichletBVP a f xL xR xL = 0 := by simp [oneDimDirichletBVP_def]

private lemma continuousOn_oneDimForcePrim {f : ℝ → ℝ} {xL xR : ℝ} (hLR : xL ≤ xR)
    (hf : ContinuousOn f (Icc xL xR)) : ContinuousOn (oneDimForcePrim f xL) (Icc xL xR) := by
  have hint : IntervalIntegrable f volume xL xR :=
    (hf.mono (uIcc_of_le hLR).subset).intervalIntegrable
  have hprim : ContinuousOn (fun x ↦ ∫ s in xL..x, f s) (Icc xL xR) := by
    rw [← uIcc_of_le hLR]
    exact intervalIntegral.continuousOn_primitive_interval <| by
      rw [uIcc_of_le hLR, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hLR).mp hint
  rw [show oneDimForcePrim f xL = fun x ↦ -(∫ s in xL..x, f s) from
    funext fun x ↦ oneDimForcePrim_def f xL x]
  exact hprim.neg

/-- Right Dirichlet boundary value `oneDimDirichletBVP a f xL xR xR = 0`. -/
theorem oneDimDirichletBVP_right {a f : ℝ → ℝ} {xL xR : ℝ} (hLR : xL < xR)
    (ha : ContinuousOn a (Icc xL xR)) (hpos : ∀ x ∈ Icc xL xR, 0 < a x)
    (hf : ContinuousOn f (Icc xL xR)) : oneDimDirichletBVP a f xL xR xR = 0 := by
  have hainv : ContinuousOn (fun s ↦ (a s)⁻¹) (Icc xL xR) := ha.inv₀ fun s hs ↦ (hpos s hs).ne'
  have h1 : IntervalIntegrable (fun s ↦ (a s)⁻¹ * oneDimForcePrim f xL s) volume xL xR :=
    ((hainv.mul (continuousOn_oneDimForcePrim hLR.le hf)).mono
      (uIcc_of_le hLR.le).subset).intervalIntegrable
  have h2 : IntervalIntegrable (fun s ↦ (a s)⁻¹ * oneDimDirichletFluxConst a f xL xR)
      volume xL xR :=
    ((hainv.mul continuousOn_const).mono (uIcc_of_le hLR.le).subset).intervalIntegrable
  have hpos_int : 0 < ∫ s in xL..xR, (a s)⁻¹ :=
    intervalIntegral_pos_of_continuousOn_pos hLR hainv fun s hs ↦ inv_pos.mpr (hpos s hs)
  rw [oneDimDirichletBVP_def,
    show (fun s ↦ (a s)⁻¹ * (oneDimForcePrim f xL s + oneDimDirichletFluxConst a f xL xR)) =
      fun s ↦ (a s)⁻¹ * oneDimForcePrim f xL s +
        (a s)⁻¹ * oneDimDirichletFluxConst a f xL xR from funext fun s ↦ by ring,
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
    oneDimDirichletFluxConst_def]
  field_simp [hpos_int.ne']; ring

private lemma continuousOn_bvp_integrand {a f : ℝ → ℝ} {xL xR c : ℝ} (hLR : xL ≤ xR)
    (ha : ContinuousOn a (Icc xL xR)) (hpos : ∀ s ∈ Icc xL xR, 0 < a s)
    (hf : ContinuousOn f (Icc xL xR)) :
    ContinuousOn (fun s ↦ (a s)⁻¹ * (oneDimForcePrim f xL s + c)) (Icc xL xR) :=
  (ha.inv₀ fun s hs ↦ (hpos s hs).ne').mul
    ((continuousOn_oneDimForcePrim hLR hf).add continuousOn_const)

/-- Interior derivative of `oneDimDirichletBVP` on `(xL, xR)`. -/
theorem hasDerivAt_oneDimDirichletBVP {a f : ℝ → ℝ} {xL xR x : ℝ} (hLR : xL < xR)
    (ha : ContinuousOn a (Icc xL xR)) (hpos : ∀ s ∈ Icc xL xR, 0 < a s)
    (hf : ContinuousOn f (Icc xL xR)) (hx : x ∈ Ioo xL xR) :
    HasDerivAt (oneDimDirichletBVP a f xL xR)
      ((a x)⁻¹ * (oneDimForcePrim f xL x + oneDimDirichletFluxConst a f xL xR)) x := by
  have hcont := continuousOn_bvp_integrand (c := oneDimDirichletFluxConst a f xL xR) hLR.le ha
    hpos hf
  have hint : IntervalIntegrable
      (fun s ↦ (a s)⁻¹ * (oneDimForcePrim f xL s + oneDimDirichletFluxConst a f xL xR))
      volume xL x :=
    (hcont.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
  rw [show oneDimDirichletBVP a f xL xR = fun y ↦
      ∫ s in xL..y, (a s)⁻¹ * (oneDimForcePrim f xL s + oneDimDirichletFluxConst a f xL xR) from
    funext fun y ↦ oneDimDirichletBVP_def a f xL xR y]
  exact intervalIntegral.integral_hasDerivAt_right hint
    ⟨Ioo xL xR, Ioo_mem_nhds hx.1 hx.2,
      (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    (hcont.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- Closed-interval one-sided and interior derivative of `oneDimDirichletBVP` on `[xL, xR]`. -/
theorem hasDerivWithinAt_oneDimDirichletBVP {a f : ℝ → ℝ} {xL xR x : ℝ} (hLR : xL < xR)
    (ha : ContinuousOn a (Icc xL xR)) (hpos : ∀ s ∈ Icc xL xR, 0 < a s)
    (hf : ContinuousOn f (Icc xL xR)) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (oneDimDirichletBVP a f xL xR)
      ((a x)⁻¹ * (oneDimForcePrim f xL x + oneDimDirichletFluxConst a f xL xR)) (Icc xL xR) x := by
  have hcont := continuousOn_bvp_integrand (c := oneDimDirichletFluxConst a f xL xR) hLR.le ha
    hpos hf
  rw [show oneDimDirichletBVP a f xL xR = fun y ↦
      ∫ s in xL..y, (a s)⁻¹ * (oneDimForcePrim f xL s + oneDimDirichletFluxConst a f xL xR) from
    funext fun y ↦ oneDimDirichletBVP_def a f xL xR y]
  exact intervalIntegral_hasDerivWithinAt_right_Icc hLR hcont hx

/-- Classical interior PDE `-(a u')'(x) = f(x)` for `oneDimDirichletBVP` on `(xL, xR)`. -/
theorem hasDerivAt_flux_oneDimDirichletBVP {a f : ℝ → ℝ} {xL xR x : ℝ} (hLR : xL < xR)
    (ha : ContinuousOn a (Icc xL xR)) (hpos : ∀ s ∈ Icc xL xR, 0 < a s)
    (hf : ContinuousOn f (Icc xL xR)) (hx : x ∈ Ioo xL xR) :
    HasDerivAt (fun y ↦ -(a y * deriv (oneDimDirichletBVP a f xL xR) y)) (f x) x := by
  have hmem : Ioo xL xR ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hev : ∀ᶠ y in 𝓝 x, -(a y * deriv (oneDimDirichletBVP a f xL xR) y) =
      (∫ s in xL..y, f s) - oneDimDirichletFluxConst a f xL xR := by
    filter_upwards [hmem] with y hy
    have hd := (hasDerivAt_oneDimDirichletBVP hLR ha hpos hf hy).deriv
    have hay : a y ≠ 0 := (hpos y (Ioo_subset_Icc_self hy)).ne'
    rw [hd, oneDimForcePrim_def]; field_simp [hay]; ring
  have hint : IntervalIntegrable f volume xL x :=
    (hf.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
  have hprim : HasDerivAt (fun y ↦ (∫ s in xL..y, f s) - oneDimDirichletFluxConst a f xL xR)
      (f x) x :=
    (intervalIntegral.integral_hasDerivAt_right hint
      ⟨Ioo xL xR, hmem, (hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))).sub_const _
  exact hprim.congr_of_eventuallyEq hev

/-- Classical uniqueness on `[xL, xR]` for the 1D homogeneous-Dirichlet elliptic BVP
`-(a u')' = f`. -/
theorem oneDimDirichletBVP_unique {a f u u' : ℝ → ℝ} {xL xR : ℝ} (hLR : xL < xR)
    (ha : ContinuousOn a (Icc xL xR)) (hpos : ∀ x ∈ Icc xL xR, 0 < a x)
    (hf : ContinuousOn f (Icc xL xR)) (huL : u xL = 0) (huR : u xR = 0)
    (hu' : ∀ x ∈ Icc xL xR, HasDerivWithinAt u (u' x) (Icc xL xR) x)
    (hfl_cont : ContinuousOn (fun x ↦ -(a x * u' x)) (Icc xL xR))
    (hpde : ∀ x ∈ Ioo xL xR, HasDerivAt (fun y ↦ -(a y * u' y)) (f x) x) :
    EqOn u (oneDimDirichletBVP a f xL xR) (Icc xL xR) := by
  have hint_f : IntervalIntegrable f volume xL xR :=
    (hf.mono (uIcc_of_le hLR.le).subset).intervalIntegrable
  let c0 : ℝ := -(a xL * u' xL)
  have hflux : ∀ x ∈ Icc xL xR, a x * u' x = oneDimForcePrim f xL x - c0 := fun x hx ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hfl_cont.mono (Icc_subset_Icc_right hx.2))
      (fun s hs ↦ hpde s ⟨hs.1, lt_of_lt_of_le hs.2 hx.2⟩)
      (intervalIntegrable_Icc hint_f ⟨le_rfl, hLR.le⟩ hx)
    rw [oneDimForcePrim_def]; dsimp only [c0]; linarith
  have hu'_eq : ∀ x ∈ Icc xL xR, u' x = (a x)⁻¹ * (oneDimForcePrim f xL x - c0) := fun x hx ↦ by
    have hax : a x ≠ 0 := (hpos x hx).ne'
    have hfx := hflux x hx; field_simp [hax]; linarith
  have hu_cont : ContinuousOn u (Icc xL xR) := fun x hx ↦ (hu' x hx).continuousWithinAt
  have hu_repr : ∀ x ∈ Icc xL xR,
      u x = ∫ s in xL..x, (a s)⁻¹ * (oneDimForcePrim f xL s - c0) := fun x hx ↦ by
    have hcont_s : ContinuousOn (fun s ↦ (a s)⁻¹ * (oneDimForcePrim f xL s - c0)) (Icc xL xR) :=
      (ha.inv₀ fun s hs ↦ (hpos s hs).ne').mul
        ((continuousOn_oneDimForcePrim hLR.le hf).sub continuousOn_const)
    have hint_u' : IntervalIntegrable u' volume xL x := by
      have hint_rhs : IntervalIntegrable
          (fun s ↦ (a s)⁻¹ * (oneDimForcePrim f xL s - c0)) volume xL x :=
        (hcont_s.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
      refine hint_rhs.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc
        fun s hs ↦ ?_)
      rw [uIoc_of_le hx.1] at hs; exact (hu'_eq s ⟨hs.1.le, hs.2.trans hx.2⟩).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hu_cont.mono (Icc_subset_Icc_right hx.2))
      (fun s hs ↦ (hu' s ⟨hs.1.le, hs.2.le.trans hx.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hx.2)))
      hint_u'
    have hcongr : ∫ s in xL..x, u' s =
        ∫ s in xL..x, (a s)⁻¹ * (oneDimForcePrim f xL s - c0) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hx.1] at hs; exact hu'_eq s ⟨hs.1, hs.2.trans hx.2⟩
    rw [← hcongr, hftc, huL, sub_zero]
  have hc0_eq : -c0 = oneDimDirichletFluxConst a f xL xR := by
    have huR' := hu_repr xR ⟨hLR.le, le_rfl⟩
    rw [huR] at huR'
    have hainv : ContinuousOn (fun s ↦ (a s)⁻¹) (Icc xL xR) := ha.inv₀ fun s hs ↦ (hpos s hs).ne'
    have h1 : IntervalIntegrable (fun s ↦ (a s)⁻¹ * oneDimForcePrim f xL s) volume xL xR :=
      ((hainv.mul (continuousOn_oneDimForcePrim hLR.le hf)).mono
        (uIcc_of_le hLR.le).subset).intervalIntegrable
    have h2 : IntervalIntegrable (fun s ↦ (a s)⁻¹ * c0) volume xL xR :=
      ((hainv.mul continuousOn_const).mono (uIcc_of_le hLR.le).subset).intervalIntegrable
    rw [show (fun s ↦ (a s)⁻¹ * (oneDimForcePrim f xL s - c0)) =
        fun s ↦ (a s)⁻¹ * oneDimForcePrim f xL s - (a s)⁻¹ * c0 from funext fun s ↦ by ring,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const] at huR'
    have hpos_int : 0 < ∫ s in xL..xR, (a s)⁻¹ :=
      intervalIntegral_pos_of_continuousOn_pos hLR hainv fun s hs ↦ inv_pos.mpr (hpos s hs)
    have heq_int : ∫ s in xL..xR, (a s)⁻¹ * oneDimForcePrim f xL s =
        c0 * ∫ s in xL..xR, (a s)⁻¹ := by linarith
    rw [oneDimDirichletFluxConst_def, heq_int]; field_simp [hpos_int.ne']
  intro x hx
  rw [hu_repr x hx, oneDimDirichletBVP_def]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [← hc0_eq, sub_eq_add_neg]

/-- Constant-coefficient scaling for `oneDimDirichletBVP`:
`oneDimDirichletBVP (fun _ ↦ c₁) f xL xR x = (c₂ / c₁) * oneDimDirichletBVP (fun _ ↦ c₂) f xL xR x`.
-/
theorem oneDimDirichletBVP_const_eq_mul {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (f : ℝ → ℝ) {xL xR : ℝ} (hLR : xL < xR) (x : ℝ) :
    oneDimDirichletBVP (fun _ ↦ c₁) f xL xR x =
      (c₂ / c₁) * oneDimDirichletBVP (fun _ ↦ c₂) f xL xR x := by
  have hsub : xR - xL ≠ 0 := sub_ne_zero.mpr hLR.ne'
  have hfc_eq : ∀ c : ℝ, c ≠ 0 → oneDimDirichletFluxConst (fun _ ↦ c) f xL xR =
      -(∫ s in xL..xR, oneDimForcePrim f xL s) / (xR - xL) := fun c hc ↦ by
    rw [oneDimDirichletFluxConst_def, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hc, hsub]
  rw [oneDimDirichletBVP_def, oneDimDirichletBVP_def, hfc_eq c₁ hc₁, hfc_eq c₂ hc₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  field_simp [hc₁, hc₂]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-! ### Part 3: Quantitative Periodic Oscillatory Integral and 1D Homogenization -/

/-- Quantitative periodic oscillatory integral bound: if `g` is continuous, `T`-periodic (`0 < T`),
and has zero mean over `[0, T]`, and `φ` is `C^1` on `[xL, xR]`, then there exists `C ≥ 0`
independent of `ε > 0` such that `|∫ s in xL..x, g (s / ε) * φ s| ≤ C * ε` for all
`x ∈ [xL, xR]`. -/
theorem exists_abs_intervalIntegral_periodic_mul_le {g φ : ℝ → ℝ} {T xL xR : ℝ}
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hg_zero : ∫ y in (0 : ℝ)..T, g y = 0) (hxLR : xL ≤ xR)
    (hφ : ContDiffOn ℝ 1 φ (Icc xL xR)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ x ∈ Icc xL xR, |∫ s in xL..x, g (s / ε) * φ s| ≤ C * ε := by
  rcases hxLR.eq_or_lt with rfl | hLR
  · refine ⟨0, le_rfl, fun ε _ x hx ↦ ?_⟩
    have hx_eq : x = xL := le_antisymm hx.2 hx.1; subst hx_eq; simp
  obtain ⟨M, _, hM⟩ := exists_bound_intervalIntegral_periodic_of_zero_mean hT hg_cont hg_per hg_zero
  have hφ_cont : ContinuousOn φ (Icc xL xR) := hφ.continuousOn
  have hφ'_cont : ContinuousOn (derivWithin φ (Icc xL xR)) (Icc xL xR) :=
    hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hLR) le_rfl
  obtain ⟨xφ, _, hmax_φ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hLR.le) hφ_cont.abs
  obtain ⟨xφ', _, hmax_φ'⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hLR.le) hφ'_cont.abs
  let Mφ := |φ xφ|
  let Mφ' := |derivWithin φ (Icc xL xR) xφ'|
  refine ⟨M * (2 * Mφ + (xR - xL) * Mφ'), by positivity, fun ε hε x hx ↦ ?_⟩
  let G : ℝ → ℝ := fun y ↦ ∫ τ in (0 : ℝ)..y, g τ
  let u : ℝ → ℝ := fun s ↦ ε * G (s / ε)
  have hu_deriv : ∀ s, HasDerivAt u (g (s / ε)) s := fun s ↦ by
    have hG : HasDerivAt G (g (s / ε)) (s / ε) :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (s / ε))
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (s / ε))) hg_cont.continuousAt
    have hdiv : HasDerivAt (fun r : ℝ ↦ r / ε) ε⁻¹ s := by
      simpa only [div_eq_mul_inv, one_mul, id_eq] using (hasDerivAt_id s).mul_const ε⁻¹
    have hcomp := (hG.comp s hdiv).const_mul ε
    change HasDerivAt u (ε * (g (s / ε) * ε⁻¹)) s at hcomp
    simpa only [mul_comm ε, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one] using hcomp
  have hu_cont : Continuous u :=
    continuous_const.mul ((intervalIntegral.continuous_primitive
      (fun a b ↦ hg_cont.intervalIntegrable a b) 0).comp (continuous_id.div_const ε))
  have hφ_derivWithin : ∀ s ∈ uIcc xL x,
      HasDerivWithinAt φ (derivWithin φ (Icc xL xR) s) (uIcc xL x) s := fun s hs ↦ by
    rw [uIcc_of_le hx.1] at hs ⊢
    exact ((hφ.differentiableOn one_ne_zero s ⟨hs.1, hs.2.trans hx.2⟩).hasDerivWithinAt).mono
      (Icc_subset_Icc_right hx.2)
  have hint_g : IntervalIntegrable (fun s ↦ g (s / ε)) volume xL x :=
    (hg_cont.comp (continuous_id.div_const ε)).intervalIntegrable xL x
  have hint_φ' : IntervalIntegrable (derivWithin φ (Icc xL xR)) volume xL x :=
    (hφ'_cont.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hφ_derivWithin (fun s _ ↦ (hu_deriv s).hasDerivWithinAt) hint_φ' hint_g
  rw [intervalIntegral.integral_congr (fun s _ ↦ mul_comm _ _ :
      EqOn (fun s ↦ g (s / ε) * φ s) (fun s ↦ φ s * g (s / ε)) (uIcc xL x)), hibp]
  have hbd_int : |∫ s in xL..x, derivWithin φ (Icc xL xR) s * u s| ≤
      M * ε * Mφ' * (xR - xL) := by
    have hint_prod : IntervalIntegrable (fun s ↦ derivWithin φ (Icc xL xR) s * u s) volume xL x :=
      hint_φ'.mul_continuousOn hu_cont.continuousOn
    have hle_abs : |∫ s in xL..x, derivWithin φ (Icc xL xR) s * u s| ≤
        ∫ s in xL..x, |derivWithin φ (Icc xL xR) s * u s| :=
      intervalIntegral.abs_integral_le_integral_abs hx.1
    have hint_le := intervalIntegral.integral_mono_on hx.1 hint_prod.abs intervalIntegrable_const
      fun s hs ↦ by
        rw [abs_mul]
        have h1 : |derivWithin φ (Icc xL xR) s| ≤ Mφ' := hmax_φ' ⟨hs.1, hs.2.trans hx.2⟩
        have h2 : |u s| ≤ M * ε := by
          dsimp only [u, G]; rw [abs_mul, abs_of_pos hε]
          calc ε * |∫ τ in (0 : ℝ)..s / ε, g τ| ≤ ε * M := by gcongr; exact hM (s / ε)
            _ = M * ε := mul_comm _ _
        calc |derivWithin φ (Icc xL xR) s| * |u s| ≤ Mφ' * (M * ε) :=
              mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
          _ = M * ε * Mφ' := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    calc |∫ s in xL..x, derivWithin φ (Icc xL xR) s * u s|
        ≤ (x - xL) * (M * ε * Mφ') := hle_abs.trans hint_le
      _ ≤ (xR - xL) * (M * ε * Mφ') := by gcongr; exact hx.2
      _ = M * ε * Mφ' * (xR - xL) := by ring
  have hbd_end : ∀ z ∈ Icc xL xR, |φ z * u z| ≤ Mφ * (M * ε) := fun z hz ↦ by
    rw [abs_mul]
    exact mul_le_mul (hmax_φ hz) (by
      dsimp only [u, G]; rw [abs_mul, abs_of_pos hε, mul_comm ε]; gcongr; exact hM (z / ε))
      (abs_nonneg _) (abs_nonneg _)
  have h1 := abs_sub (φ x * u x - φ xL * u xL) (∫ s in xL..x, derivWithin φ (Icc xL xR) s * u s)
  have h2 := abs_sub (φ x * u x) (φ xL * u xL)
  linarith [hbd_end x hx, hbd_end xL ⟨le_rfl, hLR.le⟩]

private lemma oneDimDirichlet_fluxConst_and_sol_diff_bound {a f : ℝ → ℝ} {xL xR : ℝ}
    (hLR : xL < xR) (ha : Continuous a) (hper : Function.Periodic a 1) (hpos : ∀ y, 0 < a y)
    (hf : ContinuousOn f (Icc xL xR)) :
    ∃ C_c C_u : ℝ, 0 ≤ C_c ∧ 0 ≤ C_u ∧ ∀ ε > 0,
      |oneDimDirichletFluxConst (fun x ↦ a (x / ε)) f xL xR -
        oneDimDirichletFluxConst (fun _ ↦ harmonicAverageInterval a 0 1) f xL xR| ≤ C_c * ε ∧
      ∀ x ∈ Icc xL xR,
        |oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR x -
          oneDimDirichletBVP (fun _ ↦ harmonicAverageInterval a 0 1) f xL xR x| ≤ C_u * ε := by
  let aStar := harmonicAverageInterval a 0 1
  have haStar_pos : 0 < aStar :=
    harmonicAverageInterval_pos_of_continuousOn zero_lt_one ha.continuousOn fun y _ ↦ hpos y
  let g : ℝ → ℝ := fun y ↦ (a y)⁻¹ - aStar⁻¹
  have hg_cont : Continuous g := (ha.inv₀ fun y ↦ (hpos y).ne').sub continuous_const
  have hg_per : Function.Periodic g 1 := fun y ↦ by simp only [g, hper y]
  have hg_zero : ∫ y in (0 : ℝ)..1, g y = 0 := by
    have hint_inv : IntervalIntegrable (fun y ↦ (a y)⁻¹) volume 0 1 :=
      (ha.inv₀ fun y ↦ (hpos y).ne').continuousOn.intervalIntegrable
    rw [show g = fun y ↦ (a y)⁻¹ - aStar⁻¹ from rfl,
      intervalIntegral.integral_sub hint_inv intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      inv_harmonicAverageInterval, complianceAverageInterval_def, sub_zero, inv_one, one_mul,
      sub_self]
  have hF_cdo : ContDiffOn ℝ 1 (oneDimForcePrim f xL) (Icc xL xR) := by
    have hderiv_F : ∀ x ∈ Icc xL xR, HasDerivWithinAt (oneDimForcePrim f xL) (-f x) (Icc xL xR) x :=
      fun x hx ↦ by
        rw [show oneDimForcePrim f xL = fun y ↦ -∫ s in xL..y, f s from
          funext fun y ↦ oneDimForcePrim_def f xL y]
        exact (intervalIntegral_hasDerivWithinAt_right_Icc hLR hf hx).neg
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hLR)).mpr
      ⟨fun x hx ↦ (hderiv_F x hx).differentiableWithinAt, fun x hx ↦ ?_⟩
    have h_eq : derivWithin (oneDimForcePrim f xL) (Icc xL xR) x = -f x :=
      (hderiv_F x hx).derivWithin (uniqueDiffOn_Icc hLR x hx)
    have h_neg := hf.neg x hx
    change ContinuousWithinAt (fun y ↦ -f y) (Icc xL xR) x at h_neg
    refine h_neg.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ ?_) h_eq
    exact (hderiv_F y hy).derivWithin (uniqueDiffOn_Icc hLR y hy)
  obtain ⟨K1, _, hK1⟩ := exists_abs_intervalIntegral_periodic_mul_le zero_lt_one
    hg_cont hg_per hg_zero hLR.le (contDiffOn_const (c := (1 : ℝ)))
  obtain ⟨KF, _, hKF⟩ := exists_abs_intervalIntegral_periodic_mul_le zero_lt_one
    hg_cont hg_per hg_zero hLR.le hF_cdo
  have hF_cont := continuousOn_oneDimForcePrim hLR.le hf
  obtain ⟨_, _, ha_bds, y_min, y_max, rfl, rfl⟩ := periodic_continuous_bounds zero_lt_one ha hper
  have hm_pos : 0 < a y_min := hpos y_min
  let B_lb : ℝ := (xR - xL) * (a y_max)⁻¹
  have hB_lb_pos : 0 < B_lb := mul_pos (sub_pos.mpr hLR) (inv_pos.mpr (hpos y_max))
  let C_c : ℝ := (KF + |oneDimDirichletFluxConst (fun _ ↦ aStar) f xL xR| * K1) / B_lb
  let C_u : ℝ := KF + |oneDimDirichletFluxConst (fun _ ↦ aStar) f xL xR| * K1 +
    (xR - xL) * (a y_min)⁻¹ * C_c
  refine ⟨C_c, C_u, by positivity, by positivity, fun ε hε ↦ ?_⟩
  let aε : ℝ → ℝ := fun x ↦ a (x / ε)
  have haε_cont : Continuous aε := ha.comp (continuous_id.div_const ε)
  have haε_pos : ∀ x, 0 < aε x := fun x ↦ hpos (x / ε)
  let Bε := ∫ s in xL..xR, (aε s)⁻¹
  let B0 := ∫ _ in xL..xR, aStar⁻¹
  let Nε := ∫ s in xL..xR, (aε s)⁻¹ * oneDimForcePrim f xL s
  let N0 := ∫ s in xL..xR, aStar⁻¹ * oneDimForcePrim f xL s
  have hB0_pos : 0 < B0 := by
    rw [show B0 = (xR - xL) * aStar⁻¹ by
      dsimp only [B0]; rw [intervalIntegral.integral_const, smul_eq_mul]]
    exact mul_pos (sub_pos.mpr hLR) (inv_pos.mpr haStar_pos)
  have hB_ge : B_lb ≤ Bε := by
    have hint_inv : IntervalIntegrable (fun s ↦ (aε s)⁻¹) volume xL xR :=
      (haε_cont.inv₀ fun s ↦ (haε_pos s).ne').intervalIntegrable xL xR
    have hle_int := intervalIntegral.integral_mono_on hLR.le intervalIntegrable_const hint_inv
      fun s _ ↦ inv_anti₀ (haε_pos s) (ha_bds (s / ε)).2
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hle_int
  have hBε_pos : 0 < Bε := lt_of_lt_of_le hB_lb_pos hB_ge
  have h_B_diff : |Bε - B0| ≤ K1 * ε := by
    have hint_inv : IntervalIntegrable (fun s ↦ (aε s)⁻¹) volume xL xR :=
      (haε_cont.inv₀ fun s ↦ (haε_pos s).ne').intervalIntegrable xL xR
    rw [show Bε - B0 = ∫ s in xL..xR, g (s / ε) * 1 by
      dsimp only [Bε, B0, g, aε]
      rw [← intervalIntegral.integral_sub hint_inv intervalIntegrable_const]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring]
    exact hK1 ε hε xR ⟨hLR.le, le_rfl⟩
  have h_N_diff : ∀ x ∈ Icc xL xR,
      |(∫ s in xL..x, (aε s)⁻¹ * oneDimForcePrim f xL s) -
        ∫ s in xL..x, aStar⁻¹ * oneDimForcePrim f xL s| ≤ KF * ε := fun x hx ↦ by
    have hint1 : IntervalIntegrable (fun s ↦ (aε s)⁻¹ * oneDimForcePrim f xL s) volume xL x :=
      (((haε_cont.inv₀ fun s ↦ (haε_pos s).ne').continuousOn.mul hF_cont).mono
        (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ aStar⁻¹ * oneDimForcePrim f xL s) volume xL x :=
      ((continuousOn_const.mul hF_cont).mono
        (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
    rw [show (∫ s in xL..x, (aε s)⁻¹ * oneDimForcePrim f xL s) -
        ∫ s in xL..x, aStar⁻¹ * oneDimForcePrim f xL s =
        ∫ s in xL..x, g (s / ε) * oneDimForcePrim f xL s by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [g, aε]; ring]
    exact hKF ε hε x hx
  have h_c_diff : |oneDimDirichletFluxConst aε f xL xR -
      oneDimDirichletFluxConst (fun _ ↦ aStar) f xL xR| ≤ C_c * ε := by
    let c0 := oneDimDirichletFluxConst (fun _ ↦ aStar) f xL xR
    have hc0_eq : c0 = -N0 / B0 := oneDimDirichletFluxConst_def (fun _ ↦ aStar) f xL xR
    have hcε_eq : oneDimDirichletFluxConst aε f xL xR = -Nε / Bε :=
      oneDimDirichletFluxConst_def aε f xL xR
    have h_id : oneDimDirichletFluxConst aε f xL xR - c0 =
        (-(Nε - N0) - c0 * (Bε - B0)) / Bε := by
      rw [hcε_eq]
      have h_mul : c0 * B0 = -N0 := by
        rw [hc0_eq]; field_simp [hB0_pos.ne']
      field_simp [hBε_pos.ne']; linarith
    have h_num : |-(Nε - N0) - c0 * (Bε - B0)| ≤ (KF + |c0| * K1) * ε := by
      have htri := abs_sub (-(Nε - N0)) (c0 * (Bε - B0))
      rw [abs_neg, abs_mul] at htri
      have hN : |Nε - N0| ≤ KF * ε := h_N_diff xR ⟨hLR.le, le_rfl⟩
      linarith [mul_le_mul_of_nonneg_left h_B_diff (abs_nonneg c0)]
    rw [h_id, abs_div, abs_of_pos hBε_pos]
    calc |-(Nε - N0) - c0 * (Bε - B0)| / Bε
        ≤ ((KF + |c0| * K1) * ε) / B_lb := div_le_div₀ (by positivity) h_num hB_lb_pos hB_ge
      _ = C_c * ε := by dsimp only [C_c]; ring
  refine ⟨h_c_diff, fun x hx ↦ ?_⟩
  let cε := oneDimDirichletFluxConst aε f xL xR
  let c0 := oneDimDirichletFluxConst (fun _ ↦ aStar) f xL xR
  have hint_aε : IntervalIntegrable (fun s ↦ (aε s)⁻¹) volume xL x :=
    (haε_cont.inv₀ fun s ↦ (haε_pos s).ne').intervalIntegrable xL x
  have hB_x_id : (∫ s in xL..x, (aε s)⁻¹) - ∫ _ in xL..x, aStar⁻¹ =
      ∫ s in xL..x, g (s / ε) * 1 := by
    rw [← intervalIntegral.integral_sub hint_aε intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [g, aε]; ring
  have h_int_aε_le : ∫ s in xL..x, (aε s)⁻¹ ≤ (xR - xL) * (a y_min)⁻¹ := by
    have hle := intervalIntegral.integral_mono_on hx.1 hint_aε intervalIntegrable_const
      fun s _ ↦ inv_anti₀ hm_pos (ha_bds (s / ε)).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith [hx.2]) (inv_pos.mpr hm_pos).le)
  have h_int_aε_nn : 0 ≤ ∫ s in xL..x, (aε s)⁻¹ :=
    intervalIntegral.integral_nonneg hx.1 fun s _ ↦ (inv_pos.mpr (haε_pos s)).le
  have h_uε : oneDimDirichletBVP aε f xL xR x =
      (∫ s in xL..x, (aε s)⁻¹ * oneDimForcePrim f xL s) + cε * ∫ s in xL..x, (aε s)⁻¹ := by
    have h1 : IntervalIntegrable (fun s ↦ (aε s)⁻¹ * oneDimForcePrim f xL s) volume xL x :=
      (((haε_cont.inv₀ fun s ↦ (haε_pos s).ne').continuousOn.mul hF_cont).mono
        (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
    have h2 : IntervalIntegrable (fun s ↦ (aε s)⁻¹ * cε) volume xL x :=
      ((haε_cont.inv₀ fun s ↦ (haε_pos s).ne').mul continuous_const).intervalIntegrable xL x
    rw [oneDimDirichletBVP_def, show (fun s ↦ (aε s)⁻¹ * (oneDimForcePrim f xL s + cε)) =
        fun s ↦ (aε s)⁻¹ * oneDimForcePrim f xL s + (aε s)⁻¹ * cε from funext fun s ↦ by ring,
      intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const, mul_comm _ cε]
  have h_u0 : oneDimDirichletBVP (fun _ ↦ aStar) f xL xR x =
      (∫ s in xL..x, aStar⁻¹ * oneDimForcePrim f xL s) + c0 * ∫ _ in xL..x, aStar⁻¹ := by
    have h1 : IntervalIntegrable (fun s ↦ aStar⁻¹ * oneDimForcePrim f xL s) volume xL x :=
      ((continuousOn_const.mul hF_cont).mono
        (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
    rw [oneDimDirichletBVP_def, show (fun s ↦ aStar⁻¹ * (oneDimForcePrim f xL s + c0)) =
        fun s ↦ aStar⁻¹ * oneDimForcePrim f xL s + aStar⁻¹ * c0 from funext fun s ↦ by ring,
      intervalIntegral.integral_add h1 intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      show (x - xL) * (aStar⁻¹ * c0) = c0 * ((x - xL) * aStar⁻¹) by ring]
  rw [show oneDimDirichletBVP aε f xL xR x - oneDimDirichletBVP (fun _ ↦ aStar) f xL xR x =
      ((∫ s in xL..x, (aε s)⁻¹ * oneDimForcePrim f xL s) -
        ∫ s in xL..x, aStar⁻¹ * oneDimForcePrim f xL s) +
      c0 * ((∫ s in xL..x, (aε s)⁻¹) - ∫ _ in xL..x, aStar⁻¹) +
      (cε - c0) * ∫ s in xL..x, (aε s)⁻¹ by rw [h_uε, h_u0]; ring]
  have h1 := h_N_diff x hx
  have h2 : |c0 * ((∫ s in xL..x, (aε s)⁻¹) - ∫ _ in xL..x, aStar⁻¹)| ≤ |c0| * K1 * ε := by
    rw [abs_mul, hB_x_id]
    calc |c0| * |∫ s in xL..x, g (s / ε) * 1| ≤ |c0| * (K1 * ε) :=
          mul_le_mul_of_nonneg_left (hK1 ε hε x hx) (abs_nonneg _)
      _ = |c0| * K1 * ε := by ring
  have h3 : |(cε - c0) * ∫ s in xL..x, (aε s)⁻¹| ≤ (xR - xL) * (a y_min)⁻¹ * C_c * ε := by
    rw [abs_mul, abs_of_nonneg h_int_aε_nn]
    calc |cε - c0| * ∫ s in xL..x, (aε s)⁻¹
        ≤ (C_c * ε) * ((xR - xL) * (a y_min)⁻¹) :=
          mul_le_mul h_c_diff h_int_aε_le h_int_aε_nn (by positivity)
      _ = (xR - xL) * (a y_min)⁻¹ * C_c * ε := by ring
  have htri1 := abs_add_le
    (((∫ s in xL..x, (aε s)⁻¹ * oneDimForcePrim f xL s) -
      ∫ s in xL..x, aStar⁻¹ * oneDimForcePrim f xL s) +
      c0 * ((∫ s in xL..x, (aε s)⁻¹) - ∫ _ in xL..x, aStar⁻¹))
    ((cε - c0) * ∫ s in xL..x, (aε s)⁻¹)
  have htri2 := abs_add_le
    ((∫ s in xL..x, (aε s)⁻¹ * oneDimForcePrim f xL s) -
      ∫ s in xL..x, aStar⁻¹ * oneDimForcePrim f xL s)
    (c0 * ((∫ s in xL..x, (aε s)⁻¹) - ∫ _ in xL..x, aStar⁻¹))
  dsimp only [C_u]; linarith

private lemma l2_diff_le_linf_mul_sqrt {a f : ℝ → ℝ} {xL xR C ε : ℝ} (hLR : xL < xR)
    (ha : Continuous a) (hpos : ∀ y, 0 < a y) (hf : ContinuousOn f (Icc xL xR))
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hbd : ∀ x ∈ Icc xL xR, |oneDimDirichletBVP (fun y ↦ a (y / ε)) f xL xR x -
      oneDimDirichletBVP (fun _ ↦ harmonicAverageInterval a 0 1) f xL xR x| ≤ C * ε) :
    Real.sqrt (∫ x in xL..xR, (oneDimDirichletBVP (fun y ↦ a (y / ε)) f xL xR x -
      oneDimDirichletBVP (fun _ ↦ harmonicAverageInterval a 0 1) f xL xR x) ^ 2) ≤
        C * Real.sqrt (xR - xL) * ε := by
  let aε : ℝ → ℝ := fun x ↦ a (x / ε)
  let aStar := harmonicAverageInterval a 0 1
  let u₀ := oneDimDirichletBVP (fun _ ↦ aStar) f xL xR
  have huε_cont : ContinuousOn (oneDimDirichletBVP aε f xL xR) (Icc xL xR) := fun x hx ↦
    (hasDerivWithinAt_oneDimDirichletBVP hLR (ha.comp (continuous_id.div_const ε)).continuousOn
      (fun s _ ↦ hpos (s / ε)) hf hx).continuousWithinAt
  have haStar_pos : 0 < aStar :=
    harmonicAverageInterval_pos_of_continuousOn zero_lt_one ha.continuousOn fun y _ ↦ hpos y
  have hu0_cont : ContinuousOn u₀ (Icc xL xR) := fun x hx ↦
    (hasDerivWithinAt_oneDimDirichletBVP hLR continuousOn_const (fun _ _ ↦ haStar_pos)
      hf hx).continuousWithinAt
  have hint_sq : IntervalIntegrable (fun x ↦ (oneDimDirichletBVP aε f xL xR x - u₀ x) ^ 2)
      volume xL xR :=
    (((huε_cont.sub hu0_cont).pow 2).mono (uIcc_of_le hLR.le).subset).intervalIntegrable
  have hint_le := intervalIntegral.integral_mono_on hLR.le hint_sq intervalIntegrable_const
    fun x hx ↦ by
      rw [← sq_abs (oneDimDirichletBVP aε f xL xR x - u₀ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  calc Real.sqrt (∫ x in xL..xR, (oneDimDirichletBVP aε f xL xR x - u₀ x) ^ 2)
      ≤ Real.sqrt ((xR - xL) * (C * ε) ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = Real.sqrt (xR - xL) * Real.sqrt ((C * ε) ^ 2) := Real.sqrt_mul (sub_pos.mpr hLR).le _
    _ = Real.sqrt (xR - xL) * (C * ε) := by rw [Real.sqrt_sq (by positivity)]
    _ = C * Real.sqrt (xR - xL) * ε := by ring

/-- Quantitative `L^∞` and `L^2` homogenization convergence on `[xL, xR]` (`xL < xR`) for the
`1`-periodic multiscale Dirichlet BVP:
`|u_ε(x) - u₀(x)| ≤ C * ε` uniformly on `[xL, xR]`, `‖u_ε - u₀‖_{L^2} ≤ C * √(xR - xL) * ε`,
and `‖u_ε - u₀‖_{L^2} → 0` as `ε → 0⁺`. -/
theorem oneDim_homog_Linf_L2_convergence {a f : ℝ → ℝ} {xL xR : ℝ} (hLR : xL < xR)
    (ha : Continuous a) (hper : Function.Periodic a 1) (hpos : ∀ y, 0 < a y)
    (hf : ContinuousOn f (Icc xL xR)) :
    let u₀ := oneDimDirichletBVP (fun _ ↦ harmonicAverageInterval a 0 1) f xL xR
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ε > 0, ∀ x ∈ Icc xL xR,
        |oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR x - u₀ x| ≤ C * ε) ∧
      (∀ ε > 0, Real.sqrt (∫ x in xL..xR,
        (oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR x - u₀ x) ^ 2) ≤
          C * Real.sqrt (xR - xL) * ε) ∧
      Tendsto (fun ε ↦ Real.sqrt (∫ x in xL..xR,
        (oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR x - u₀ x) ^ 2))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  intro u₀
  obtain ⟨_, C_u, _, hCu_nn, hbd⟩ :=
    oneDimDirichlet_fluxConst_and_sol_diff_bound hLR ha hper hpos hf
  refine ⟨C_u, hCu_nn, fun ε hε x hx ↦ (hbd ε hε).2 x hx,
    fun ε hε ↦ l2_diff_le_linf_mul_sqrt hLR ha hpos hf hCu_nn hε (hbd ε hε).2, ?_⟩
  have h_tend_mul : Tendsto (fun ε ↦ C_u * Real.sqrt (xR - xL) * ε)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul continuousWithinAt_id :
        Tendsto (fun ε : ℝ ↦ C_u * Real.sqrt (xR - xL) * ε)
          (nhdsWithin 0 (Ioi 0)) (nhds (C_u * Real.sqrt (xR - xL) * 0)))
  have h_ev_le : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      Real.sqrt (∫ x in xL..xR,
        (oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR x - u₀ x) ^ 2) ≤
        C_u * Real.sqrt (xR - xL) * ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact l2_diff_le_linf_mul_sqrt hLR ha hpos hf hCu_nn hε (hbd ε hε).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend_mul
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) h_ev_le

/-- First-order homogenization remainder
`R_ε(x) = u_ε(x) - (u₀(x) + ε * χ(x / ε) * u₀'(x))`. -/
def oneDimHomogRemainder (a f : ℝ → ℝ) (xL xR ε x : ℝ) : ℝ :=
  oneDimDirichletBVP (fun y ↦ a (y / ε)) f xL xR x -
    (oneDimDirichletBVP (fun _ ↦ harmonicAverageInterval a 0 1) f xL xR x +
      ε * oneDimCellCorrector a (x / ε) *
        deriv (oneDimDirichletBVP (fun _ ↦ harmonicAverageInterval a 0 1) f xL xR) x)

theorem oneDimHomogRemainder_def (a f : ℝ → ℝ) (xL xR ε x : ℝ) :
    oneDimHomogRemainder a f xL xR ε x =
      oneDimDirichletBVP (fun y ↦ a (y / ε)) f xL xR x -
        (oneDimDirichletBVP (fun _ ↦ harmonicAverageInterval a 0 1) f xL xR x +
          ε * oneDimCellCorrector a (x / ε) *
            deriv (oneDimDirichletBVP (fun _ ↦ harmonicAverageInterval a 0 1) f xL xR) x) := by
  rfl

/-- Quantitative `L^∞` and weighted energy remainder estimates for the first-order homogenization
expansion `u_ε = u₀ + ε u₁ + R`: there exist constants `C_R, C_E ≥ 0` independent of `ε > 0`
such that `|R_ε(x)| ≤ C_R * ε` on `[xL, xR]` and
`∫ x in xL..xR, a(x / ε) * (R_ε'(x))^2 ≤ C_E * ε^2` (hence `≤ C_E * ε` for `ε ∈ (0, 1]`). -/
theorem oneDimHomogRemainder_estimates {a f : ℝ → ℝ} {xL xR : ℝ} (hLR : xL < xR)
    (ha : Continuous a) (hper : Function.Periodic a 1) (hpos : ∀ y, 0 < a y)
    (hf : ContinuousOn f (Icc xL xR)) :
    ∃ C_R C_E : ℝ, 0 ≤ C_R ∧ 0 ≤ C_E ∧
      (∀ ε > 0, ∀ x ∈ Icc xL xR, |oneDimHomogRemainder a f xL xR ε x| ≤ C_R * ε) ∧
      (∀ ε > 0, ∫ x in xL..xR, a (x / ε) *
        (deriv (oneDimHomogRemainder a f xL xR ε) x) ^ 2 ≤ C_E * ε ^ 2) ∧
      (∀ ε ∈ Ioc 0 1, ∫ x in xL..xR, a (x / ε) *
        (deriv (oneDimHomogRemainder a f xL xR ε) x) ^ 2 ≤ C_E * ε) := by
  obtain ⟨C_c, C_u, _, _, hbd⟩ :=
    oneDimDirichlet_fluxConst_and_sol_diff_bound hLR ha hper hpos hf
  let aStar := harmonicAverageInterval a 0 1
  have haStar_pos : 0 < aStar :=
    harmonicAverageInterval_pos_of_continuousOn zero_lt_one ha.continuousOn fun y _ ↦ hpos y
  let u₀ := oneDimDirichletBVP (fun _ ↦ aStar) f xL xR
  let c₀ := oneDimDirichletFluxConst (fun _ ↦ aStar) f xL xR
  have hχ_cont : Continuous (oneDimCellCorrector a) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_oneDimCellCorrector ha hpos y).continuousAt
  obtain ⟨yχ, _, hmax_χ⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hχ_cont.abs.continuousOn
  have hχ_per := periodic_oneDimCellCorrector ha hper hpos
  let Mχ := |oneDimCellCorrector a yχ|
  have hχ_bd : ∀ y : ℝ, |oneDimCellCorrector a y| ≤ Mχ := fun y ↦ by
    obtain ⟨z, hz, hyz⟩ := hχ_per.exists_mem_Ico₀ zero_lt_one y
    rw [hyz]; exact hmax_χ (Ico_subset_Icc_self hz)
  obtain ⟨_, _, ha_bds, y_min, y_max, rfl, rfl⟩ := periodic_continuous_bounds zero_lt_one ha hper
  have hm_pos : 0 < a y_min := hpos y_min
  let g₀ : ℝ → ℝ := fun x ↦ aStar⁻¹ * (oneDimForcePrim f xL x + c₀)
  obtain ⟨xg₀, _, hmax_g₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hLR.le)
    (continuousOn_const.mul ((continuousOn_oneDimForcePrim hLR.le hf).add continuousOn_const)).abs
  obtain ⟨xf, _, hmax_f⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hLR.le) hf.abs
  let Mf := |f xf|
  let M_deriv_u₀ : ℝ := max |g₀ xg₀| (|deriv u₀ xL| + |deriv u₀ xR|)
  have h_deriv_u₀_bd : ∀ x ∈ Icc xL xR, |deriv u₀ x| ≤ M_deriv_u₀ := fun x hx ↦ by
    rcases hx.1.eq_or_lt with rfl | hLx
    · exact le_trans (by linarith [abs_nonneg (deriv u₀ xR)]) (le_max_right _ _)
    · rcases hx.2.eq_or_lt with rfl | hxR
      · exact le_trans (by linarith [abs_nonneg (deriv u₀ xL)]) (le_max_right _ _)
      · have hdu := (hasDerivAt_oneDimDirichletBVP hLR continuousOn_const
            (fun _ _ ↦ haStar_pos) hf ⟨hLx, hxR⟩).deriv
        change deriv u₀ x = g₀ x at hdu; rw [hdu]
        exact (hmax_g₀ hx).trans (le_max_left _ _)
  let C_R : ℝ := C_u + Mχ * M_deriv_u₀
  let C_E : ℝ := (xR - xL) * (2 * (C_c ^ 2 / a y_min + a y_max * (Mχ * Mf / aStar) ^ 2))
  have hCE_nn : 0 ≤ C_E := mul_nonneg (sub_pos.mpr hLR).le
    (mul_nonneg (by norm_num) (add_nonneg (div_nonneg (sq_nonneg _) hm_pos.le)
      (mul_nonneg (hpos y_max).le (sq_nonneg _))))
  have h_energy_sq : ∀ ε > 0, ∫ x in xL..xR, a (x / ε) *
      (deriv (oneDimHomogRemainder a f xL xR ε) x) ^ 2 ≤ C_E * ε ^ 2 := by
    intro ε hε
    let aε : ℝ → ℝ := fun x ↦ a (x / ε)
    have haε_cont : Continuous aε := ha.comp (continuous_id.div_const ε)
    have haε_pos : ∀ x, 0 < aε x := fun x ↦ hpos (x / ε)
    let cε := oneDimDirichletFluxConst aε f xL xR
    have hc_diff : |cε - c₀| ≤ C_c * ε := (hbd ε hε).1
    have h_R_deriv : ∀ x ∈ Ioo xL xR,
        deriv (oneDimHomogRemainder a f xL xR ε) x =
          (cε - c₀) / aε x + ε * oneDimCellCorrector a (x / ε) * (f x / aStar) := fun x hx ↦ by
      have hmem : Ioo xL xR ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
      have h_uε := hasDerivAt_oneDimDirichletBVP hLR haε_cont.continuousOn
        (fun s _ ↦ haε_pos s) hf hx
      have h_u₀ := hasDerivAt_oneDimDirichletBVP hLR continuousOn_const (fun _ _ ↦ haStar_pos) hf hx
      have h_du₀ : HasDerivAt (deriv u₀) (-f x / aStar) x := by
        have hev : ∀ᶠ y in 𝓝 x, deriv u₀ y = aStar⁻¹ * (-(∫ s in xL..y, f s) + c₀) := by
          filter_upwards [hmem] with y hy
          have hdy := (hasDerivAt_oneDimDirichletBVP hLR continuousOn_const
            (fun _ _ ↦ haStar_pos) hf hy).deriv
          rwa [oneDimForcePrim_def] at hdy
        have hint_f : IntervalIntegrable f volume xL x :=
          (hf.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le))
            |>.intervalIntegrable
        have hI : HasDerivAt (fun y ↦ ∫ s in xL..y, f s) (f x) x :=
          intervalIntegral.integral_hasDerivAt_right hint_f
            ⟨Ioo xL xR, hmem, (hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
            (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))
        refine (by convert ((hI.neg.add_const c₀).const_mul aStar⁻¹) using 1; ring :
          HasDerivAt (fun y ↦ aStar⁻¹ * (-(∫ s in xL..y, f s) + c₀)) (-f x / aStar) x)
          |>.congr_of_eventuallyEq hev
      have h_χ_comp : HasDerivAt (fun y ↦ oneDimCellCorrector a (y / ε))
          ((aStar / aε x - 1) * ε⁻¹) x := by
        have hdiv : HasDerivAt (fun y : ℝ ↦ y / ε) ε⁻¹ x := by
          simpa only [div_eq_mul_inv, one_mul, id_eq] using (hasDerivAt_id x).mul_const ε⁻¹
        exact (hasDerivAt_oneDimCellCorrector ha hpos (x / ε)).comp x hdiv
      have h_scaled : HasDerivAt (fun y ↦ ε * oneDimCellCorrector a (y / ε))
          (aStar / aε x - 1) x := by
        convert (h_χ_comp.const_mul ε) using 1; field_simp [hε.ne']
      have h_rem : HasDerivAt (oneDimHomogRemainder a f xL xR ε)
          ((aε x)⁻¹ * (oneDimForcePrim f xL x + cε) -
            (aStar⁻¹ * (oneDimForcePrim f xL x + c₀) +
              ((aStar / aε x - 1) * deriv u₀ x +
                ε * oneDimCellCorrector a (x / ε) * (-f x / aStar)))) x := by
        rw [show oneDimHomogRemainder a f xL xR ε = fun y ↦
            oneDimDirichletBVP aε f xL xR y -
              (u₀ y + ε * oneDimCellCorrector a (y / ε) * deriv u₀ y) from
          funext fun y ↦ oneDimHomogRemainder_def a f xL xR ε y]
        exact h_uε.sub (h_u₀.add (h_scaled.mul h_du₀))
      rw [h_rem.deriv, h_u₀.deriv]; field_simp [(haε_pos x).ne', haStar_pos.ne']; ring
    have hint_rem_sq : IntervalIntegrable
        (fun x ↦ aε x * (deriv (oneDimHomogRemainder a f xL xR ε) x) ^ 2) volume xL xR := by
      let rhs : ℝ → ℝ := fun x ↦
        aε x * ((cε - c₀) / aε x + ε * oneDimCellCorrector a (x / ε) * (f x / aStar)) ^ 2
      have hrhs_cont : ContinuousOn rhs (Icc xL xR) :=
        haε_cont.continuousOn.mul (((continuousOn_const.div haε_cont.continuousOn
          fun s _ ↦ (haε_pos s).ne').add ((continuousOn_const.mul (hχ_cont.comp
          (continuous_id.div_const ε)).continuousOn).mul (hf.div_const aStar))).pow 2)
      refine ((hrhs_cont.mono (uIcc_of_le hLR.le).subset).intervalIntegrable).congr_ae ?_
      have hsing : ∀ᵐ x ∂volume, x ≠ xR := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_iff' measurableSet_uIoc |>.mpr
        (hsing.mono fun x hne hx_ioc ↦ by
          rw [uIoc_of_le hLR.le] at hx_ioc
          exact (h_R_deriv x ⟨hx_ioc.1, lt_of_le_of_ne hx_ioc.2 hne⟩).symm)] with x hx
      dsimp only [rhs]; rw [hx]
    have hpt_bd : ∀ᵐ x ∂volume.restrict (Icc xL xR),
        aε x * (deriv (oneDimHomogRemainder a f xL xR ε) x) ^ 2 ≤
          2 * (C_c ^ 2 / a y_min + a y_max * (Mχ * Mf / aStar) ^ 2) * ε ^ 2 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hsing : ∀ᵐ x ∂volume, x ≠ xL ∧ x ≠ xR :=
        (by rw [ae_iff]; simp : ∀ᵐ x ∂volume, x ≠ xL).and (by rw [ae_iff]; simp)
      filter_upwards [hsing] with x hne hx_cc
      rw [h_R_deriv x ⟨lt_of_le_of_ne hx_cc.1 hne.1.symm, lt_of_le_of_ne hx_cc.2 hne.2⟩]
      let T1 := (cε - c₀) / aε x
      let T2 := ε * oneDimCellCorrector a (x / ε) * (f x / aStar)
      have hsq : (T1 + T2) ^ 2 ≤ 2 * T1 ^ 2 + 2 * T2 ^ 2 := by nlinarith [sq_nonneg (T1 - T2)]
      have h_mul_le := mul_le_mul_of_nonneg_left hsq (haε_pos x).le
      have hT1_bd : aε x * T1 ^ 2 ≤ (C_c ^ 2 / a y_min) * ε ^ 2 := by
        dsimp only [T1]
        rw [div_pow, show aε x * ((cε - c₀) ^ 2 / aε x ^ 2) = (cε - c₀) ^ 2 / aε x by
          field_simp [(haε_pos x).ne']]
        have hnum : (cε - c₀) ^ 2 ≤ (C_c * ε) ^ 2 := by
          rw [← sq_abs (cε - c₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hc_diff 2
        calc (cε - c₀) ^ 2 / aε x
            ≤ (C_c * ε) ^ 2 / a y_min := div_le_div₀ (by positivity) hnum hm_pos (ha_bds (x / ε)).1
          _ = (C_c ^ 2 / a y_min) * ε ^ 2 := by ring
      have hT2_bd : aε x * T2 ^ 2 ≤ a y_max * (Mχ * Mf / aStar) ^ 2 * ε ^ 2 := by
        dsimp only [T2]
        have hχ_sq : (oneDimCellCorrector a (x / ε)) ^ 2 ≤ Mχ ^ 2 := by
          rw [← sq_abs (oneDimCellCorrector a (x / ε))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hχ_bd (x / ε)) 2
        have hf_sq : (f x) ^ 2 ≤ Mf ^ 2 := by
          rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hmax_f hx_cc) 2
        have h_t2_le : T2 ^ 2 ≤ (Mχ * Mf / aStar) ^ 2 * ε ^ 2 := by
          rw [show (ε * oneDimCellCorrector a (x / ε) * (f x / aStar)) ^ 2 =
              ε ^ 2 * ((oneDimCellCorrector a (x / ε)) ^ 2 * (f x) ^ 2 / aStar ^ 2) by ring]
          have h2 : (oneDimCellCorrector a (x / ε)) ^ 2 * (f x) ^ 2 / aStar ^ 2 ≤
              Mχ ^ 2 * Mf ^ 2 / aStar ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul hχ_sq hf_sq (sq_nonneg _) (sq_nonneg _))
              (sq_nonneg _)
          calc ε ^ 2 * ((oneDimCellCorrector a (x / ε)) ^ 2 * (f x) ^ 2 / aStar ^ 2)
              ≤ ε ^ 2 * (Mχ ^ 2 * Mf ^ 2 / aStar ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
            _ = (Mχ * Mf / aStar) ^ 2 * ε ^ 2 := by ring
        calc aε x * T2 ^ 2
            ≤ a y_max * ((Mχ * Mf / aStar) ^ 2 * ε ^ 2) :=
              mul_le_mul (ha_bds (x / ε)).2 h_t2_le (sq_nonneg _) (hpos y_max).le
          _ = a y_max * (Mχ * Mf / aStar) ^ 2 * ε ^ 2 := by ring
      linarith
    have hint_le := intervalIntegral.integral_mono_ae_restrict hLR.le hint_rem_sq
      intervalIntegrable_const hpt_bd
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le; dsimp only [C_E]; linarith
  refine ⟨C_R, C_E, by positivity, hCE_nn, ?_, h_energy_sq, fun ε hε ↦ ?_⟩
  · intro ε hε x hx
    rw [oneDimHomogRemainder_def]
    have htri := abs_sub (oneDimDirichletBVP (fun y ↦ a (y / ε)) f xL xR x - u₀ x)
      (ε * oneDimCellCorrector a (x / ε) * deriv u₀ x)
    rw [show oneDimDirichletBVP (fun y ↦ a (y / ε)) f xL xR x -
        (u₀ x + ε * oneDimCellCorrector a (x / ε) * deriv u₀ x) =
        (oneDimDirichletBVP (fun y ↦ a (y / ε)) f xL xR x - u₀ x) -
          ε * oneDimCellCorrector a (x / ε) * deriv u₀ x by ring]
    have h_corr : |ε * oneDimCellCorrector a (x / ε) * deriv u₀ x| ≤ Mχ * M_deriv_u₀ * ε := by
      rw [abs_mul, abs_mul, abs_of_pos hε]
      calc ε * |oneDimCellCorrector a (x / ε)| * |deriv u₀ x|
          ≤ ε * Mχ * M_deriv_u₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hχ_bd (x / ε)) hε.le)
              (h_deriv_u₀_bd x hx) (abs_nonneg _) (by positivity)
        _ = Mχ * M_deriv_u₀ * ε := by ring
    have h_sol := (hbd ε hε).2 x hx
    dsimp only [C_R]; linarith
  · have hε2 : ε ^ 2 ≤ ε := by nlinarith [hε.1, hε.2]
    exact (h_energy_sq ε hε.1).trans (mul_le_mul_of_nonneg_left hε2 hCE_nn)

/-! ### Part 4: Coarse-FEM Averaging Limit & Relative `L^2` Error Limit -/

/-- Periodic averaging limit as `ε → 0⁺`: for continuous `T`-periodic `a` (`0 < T`) and
continuous `φ` on `[xL, xR]` (`xL ≤ xR`),
`∫ x in xL..xR, a (x / ε) * φ x → (complianceAverageInterval a 0 T) * ∫ x in xL..xR, φ x`. -/
theorem tendsto_intervalIntegral_periodic_rescaled_mul {a φ : ℝ → ℝ} {T xL xR : ℝ}
    (hT : 0 < T) (ha : Continuous a) (hper : Function.Periodic a T) (hxLR : xL ≤ xR)
    (hφ : ContinuousOn φ (Icc xL xR)) :
    Tendsto (fun ε ↦ ∫ x in xL..xR, a (x / ε) * φ x)
      (nhdsWithin 0 (Ioi 0))
      (nhds (complianceAverageInterval a 0 T * ∫ x in xL..xR, φ x)) := by
  let aBar := complianceAverageInterval a 0 T
  rw [show aBar * ∫ x in xL..xR, φ x = ∫ x in xL..xR, aBar * φ x from
    (intervalIntegral.integral_const_mul aBar φ).symm]
  rcases hxLR.eq_or_lt with rfl | hLR
  · simp
  obtain ⟨_, _, ha_bds, y_min, y_max, rfl, rfl⟩ := periodic_continuous_bounds hT ha hper
  let Ma := max |a y_min| |a y_max|
  have ha_bd : ∀ y : ℝ, |a y| ≤ Ma := fun y ↦ abs_le.mpr
    ⟨by linarith [neg_abs_le (a y_min), le_max_left |a y_min| |a y_max|, (ha_bds y).1],
     (ha_bds y).2.trans (le_trans (le_abs_self _) (le_max_right _ _))⟩
  let G : ℝ → ℝ := fun y ↦ ∫ τ in (0 : ℝ)..y, (a τ - aBar)
  have hg_cont : Continuous (fun y ↦ a y - aBar) := ha.sub continuous_const
  have hg_zero : ∫ y in (0 : ℝ)..T, (a y - aBar) = 0 := by
    rw [intervalIntegral.integral_sub ha.continuousOn.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    dsimp only [aBar]; rw [complianceAverageInterval_def, sub_zero, mul_inv_cancel_left₀ hT.ne',
      sub_self]
  obtain ⟨MG, hMG_nn, hMG⟩ := exists_bound_intervalIntegral_periodic_of_zero_mean hT hg_cont
    (fun y ↦ by simp only [hper y]) hg_zero
  let A_diff : ℝ → ℝ := fun ε ↦ (∫ x in xL..xR, a (x / ε) * φ x) - ∫ x in xL..xR, aBar * φ x
  suffices hzero : Tendsto A_diff (nhdsWithin 0 (Ioi 0)) (nhds 0) by
    simpa only [A_diff, sub_add_cancel, zero_add] using hzero.add_const (∫ x in xL..xR, aBar * φ x)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hL : 0 < xR - xL := sub_pos.mpr hLR
  let η₁ : ℝ := η / (2 * (Ma + |aBar| + 1) * (xR - xL))
  obtain ⟨δ_unif, hδ_unif_pos, h_unif⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hφ) η₁
      (by positivity)
  obtain ⟨N, hN_pos, hN_lt⟩ : ∃ N : ℕ, 0 < N ∧ (xR - xL) / N < δ_unif := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((xR - xL) / δ_unif)
    refine ⟨N + 1, Nat.succ_pos N, ?_⟩
    have hN1 : (xR - xL) / δ_unif < (N : ℝ) + 1 :=
      lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
    rw [Nat.cast_add, Nat.cast_one, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    rw [div_lt_iff₀ hδ_unif_pos] at hN1; linarith
  let h_step : ℝ := (xR - xL) / N
  have hh_pos : 0 < h_step := div_pos hL (Nat.cast_pos.mpr hN_pos)
  obtain ⟨xφ, _, hmax_φ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hLR.le) hφ.abs
  let Mφ := |φ xφ|
  let δ' : ℝ := η / (4 * (N : ℝ) * (MG + 1) * (Mφ + 1) + 1)
  refine ⟨δ', by positivity, fun ε hε hε_dist ↦ ?_⟩
  have hε_lt : ε < δ' := by rwa [Real.dist_eq, sub_zero, abs_of_pos hε] at hε_dist
  let pts : ℕ → ℝ := fun k ↦ xL + (k : ℝ) * h_step
  have hpts_mem : ∀ k ≤ N, pts k ∈ Icc xL xR := fun k hk ↦ ⟨by
      dsimp only [pts]; linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le], by
      dsimp only [pts, h_step]
      have hk_le : (k : ℝ) ≤ N := by exact_mod_cast hk
      calc xL + (k : ℝ) * ((xR - xL) / N) ≤ xL + (N : ℝ) * ((xR - xL) / N) := by gcongr
        _ = xR := by field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring⟩
  have haε_cont : Continuous (fun x ↦ a (x / ε)) := ha.comp (continuous_id.div_const ε)
  have hint_lhs : IntervalIntegrable (fun x ↦ a (x / ε) * φ x) volume xL xR :=
    ((haε_cont.continuousOn.mul hφ).mono (uIcc_of_le hLR.le).subset).intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun x ↦ aBar * φ x) volume xL xR :=
    ((continuousOn_const.mul hφ).mono (uIcc_of_le hLR.le).subset).intervalIntegrable
  have hint_diff : IntervalIntegrable (fun x ↦ (a (x / ε) - aBar) * φ x) volume xL xR :=
    (((haε_cont.sub continuous_const).continuousOn.mul hφ).mono
      (uIcc_of_le hLR.le).subset).intervalIntegrable
  have hsum_split : ∫ x in xL..xR, (a (x / ε) - aBar) * φ x =
      ∑ k ∈ Finset.range N, ∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) * φ x := by
    rw [← show pts 0 = xL by simp [pts], ← show pts N = xR by
      dsimp only [pts, h_step]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
      intervalIntegrable_Icc hint_diff (hpts_mem k hk.le) (hpts_mem (k + 1) hk)).symm
  rw [show A_diff ε = ∫ x in xL..xR, (a (x / ε) - aBar) * φ x by
    dsimp only [A_diff]; rw [← intervalIntegral.integral_sub hint_lhs hint_rhs]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring,
    hsum_split, dist_zero_right, Real.norm_eq_abs]
  have hterm_bd : ∀ k < N,
      |∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) * φ x| ≤
        (Ma + |aBar|) * η₁ * h_step + 2 * Mφ * MG * ε := fun k hk ↦ by
    have hk_le : pts k ≤ pts (k + 1) := by dsimp only [pts]; push_cast; linarith
    have h_step_eq : pts (k + 1) - pts k = h_step := by dsimp only [pts]; push_cast; ring
    have hint_k1 : IntervalIntegrable (fun x ↦ (a (x / ε) - aBar) * (φ x - φ (pts k)))
        volume (pts k) (pts (k + 1)) :=
      (((haε_cont.sub continuous_const).continuousOn.mul
        ((hφ.mono (Icc_subset_Icc (hpts_mem k hk.le).1 (hpts_mem (k + 1) hk).2)).sub
          continuousOn_const)).mono (uIcc_of_le hk_le).subset).intervalIntegrable
    have hint_k2 : IntervalIntegrable (fun x ↦ (a (x / ε) - aBar) * φ (pts k))
        volume (pts k) (pts (k + 1)) :=
      ((haε_cont.sub continuous_const).continuousOn.mul continuousOn_const).intervalIntegrable
    have hsplit_k : ∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) * φ x =
        (∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) * (φ x - φ (pts k))) +
          φ (pts k) * ∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) := by
      have hcongr : ∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) * φ x =
          ∫ x in pts k..pts (k + 1),
            ((a (x / ε) - aBar) * (φ x - φ (pts k)) + (a (x / ε) - aBar) * φ (pts k)) :=
        intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_add hint_k1 hint_k2,
        intervalIntegral.integral_mul_const, mul_comm _ (φ (pts k))]
    rw [hsplit_k]
    have hbd1 : |∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) * (φ x - φ (pts k))| ≤
        (Ma + |aBar|) * η₁ * h_step := by
      have hle : |∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) * (φ x - φ (pts k))| ≤
          ∫ x in pts k..pts (k + 1), |(a (x / ε) - aBar) * (φ x - φ (pts k))| :=
        intervalIntegral.abs_integral_le_integral_abs hk_le
      have hm := intervalIntegral.integral_mono_on hk_le hint_k1.abs intervalIntegrable_const
        fun x hx ↦ by
          have hx_mem : x ∈ Icc xL xR :=
            ⟨(hpts_mem k hk.le).1.trans hx.1, hx.2.trans (hpts_mem (k + 1) hk).2⟩
          have h_dist_x : dist x (pts k) < δ_unif := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
            exact (show x - pts k ≤ h_step by linarith [hx.2, h_step_eq]).trans_lt hN_lt
          have hφ_diff : |φ x - φ (pts k)| ≤ η₁ := by
            have := h_unif x hx_mem (pts k) (hpts_mem k hk.le) h_dist_x
            rw [Real.dist_eq] at this; exact this.le
          have ha_diff : |a (x / ε) - aBar| ≤ Ma + |aBar| := by
            have htri := abs_sub (a (x / ε)) aBar; linarith [ha_bd (x / ε)]
          rw [abs_mul]; exact mul_le_mul ha_diff hφ_diff (abs_nonneg _) (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul, h_step_eq] at hm; linarith
    have hbd2 : |φ (pts k) * ∫ x in pts k..pts (k + 1), (a (x / ε) - aBar)| ≤
        2 * Mφ * MG * ε := by
      have hint_sub : ∀ u v, IntervalIntegrable (fun y ↦ a y - aBar) volume u v :=
        fun u v ↦ hg_cont.intervalIntegrable u v
      have hcomp : ∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) =
          ε * (G (pts (k + 1) / ε) - G (pts k / ε)) := by
        have hdiv_eq : ∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) =
            ε * ∫ y in (pts k / ε)..(pts (k + 1) / ε), (a y - aBar) := by
          simpa only [smul_eq_mul] using intervalIntegral.integral_comp_div
            (a := pts k) (b := pts (k + 1)) (fun y ↦ a y - aBar) hε.ne'
        rw [hdiv_eq]; dsimp only [G]
        rw [intervalIntegral.integral_interval_sub_left (hint_sub 0 (pts (k + 1) / ε))
          (hint_sub 0 (pts k / ε))]
      rw [hcomp, abs_mul, abs_mul, abs_of_pos hε]
      have hG_diff : |G (pts (k + 1) / ε) - G (pts k / ε)| ≤ 2 * MG := by
        have htri := abs_sub (G (pts (k + 1) / ε)) (G (pts k / ε))
        linarith [hMG (pts (k + 1) / ε), hMG (pts k / ε)]
      have hMφ_nn : 0 ≤ Mφ := abs_nonneg _
      have h_eps_nn : 0 ≤ ε * |G (pts (k + 1) / ε) - G (pts k / ε)| :=
        mul_nonneg hε.le (abs_nonneg _)
      calc |φ (pts k)| * (ε * |G (pts (k + 1) / ε) - G (pts k / ε)|)
          ≤ Mφ * (ε * (2 * MG)) :=
            mul_le_mul (hmax_φ (hpts_mem k hk.le))
              (mul_le_mul_of_nonneg_left hG_diff hε.le) h_eps_nn hMφ_nn
        _ = 2 * Mφ * MG * ε := by ring
    have htri := abs_add_le
      (∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) * (φ x - φ (pts k)))
      (φ (pts k) * ∫ x in pts k..pts (k + 1), (a (x / ε) - aBar))
    linarith
  have hsum_bd : |∑ k ∈ Finset.range N,
      ∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) * φ x| ≤
      (N : ℝ) * ((Ma + |aBar|) * η₁ * h_step + 2 * Mφ * MG * ε) := by
    calc |∑ k ∈ Finset.range N, ∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) * φ x|
        ≤ ∑ k ∈ Finset.range N, |∫ x in pts k..pts (k + 1), (a (x / ε) - aBar) * φ x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range N, ((Ma + |aBar|) * η₁ * h_step + 2 * Mφ * MG * ε) :=
          Finset.sum_le_sum fun k hk ↦ hterm_bd k (Finset.mem_range.mp hk)
      _ = (N : ℝ) * ((Ma + |aBar|) * η₁ * h_step + 2 * Mφ * MG * ε) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h_part1 : (N : ℝ) * ((Ma + |aBar|) * η₁ * h_step) < η / 2 := by
    have heq : (N : ℝ) * ((Ma + |aBar|) * η₁ * h_step) = (Ma + |aBar|) * (xR - xL) * η₁ := by
      dsimp only [h_step]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']
    have hMa_nn : 0 ≤ Ma := le_trans (abs_nonneg _) (le_max_left _ _)
    have hdenom : 0 < Ma + |aBar| + 1 := by positivity
    rw [heq]; dsimp only [η₁]
    rw [show (Ma + |aBar|) * (xR - xL) * (η / (2 * (Ma + |aBar| + 1) * (xR - xL))) =
        ((Ma + |aBar|) / (Ma + |aBar| + 1)) * (η / 2) by field_simp [hL.ne', hdenom.ne']]
    have hfrac : (Ma + |aBar|) / (Ma + |aBar| + 1) < 1 := by rw [div_lt_one hdenom]; linarith
    have hhalf_pos : 0 < η / 2 := by positivity
    calc ((Ma + |aBar|) / (Ma + |aBar| + 1)) * (η / 2) < 1 * (η / 2) :=
          mul_lt_mul_of_pos_right hfrac hhalf_pos
      _ = η / 2 := one_mul _
  have h_part2 : (N : ℝ) * (2 * Mφ * MG * ε) < η / 2 := by
    have hden_pos : 0 < 4 * (N : ℝ) * (MG + 1) * (Mφ + 1) + 1 := by positivity
    have h1 : (N : ℝ) * (2 * Mφ * MG) < (4 * (N : ℝ) * (MG + 1) * (Mφ + 1) + 1) / 2 := by
      have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hMφ_nn : 0 ≤ Mφ := abs_nonneg _
      nlinarith
    have hδ'_pos : 0 < δ' := by positivity
    calc (N : ℝ) * (2 * Mφ * MG * ε) = ((N : ℝ) * (2 * Mφ * MG)) * ε := by ring
      _ < ((4 * (N : ℝ) * (MG + 1) * (Mφ + 1) + 1) / 2) * δ' :=
          mul_lt_mul' h1.le hε_lt hε.le (by positivity)
      _ = η / 2 := by dsimp only [δ']; field_simp [hden_pos.ne']
  linarith

private lemma l2_norm_triangle_sub {g h : ℝ → ℝ} {xL xR : ℝ} (hLR : xL ≤ xR)
    (hg : IntervalIntegrable (fun x ↦ g x ^ 2) volume xL xR)
    (hh : IntervalIntegrable (fun x ↦ h x ^ 2) volume xL xR)
    (hgh : IntervalIntegrable (fun x ↦ g x * h x) volume xL xR) :
    |Real.sqrt (∫ x in xL..xR, g x ^ 2) - Real.sqrt (∫ x in xL..xR, h x ^ 2)| ≤
      Real.sqrt (∫ x in xL..xR, (g x - h x) ^ 2) := by
  have hcs : |∫ x in xL..xR, g x * h x| ≤
      Real.sqrt (∫ x in xL..xR, g x ^ 2) * Real.sqrt (∫ x in xL..xR, h x ^ 2) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x in xL..xR, h x ^ 2) +
        2 * t * (∫ x in xL..xR, g x * h x) + ∫ x in xL..xR, g x ^ 2 := fun t ↦ by
      have hnn : 0 ≤ ∫ x in xL..xR, (g x + t * h x) ^ 2 :=
        intervalIntegral.integral_nonneg hLR fun x _ ↦ sq_nonneg (g x + t * h x)
      rw [show (fun x ↦ (g x + t * h x) ^ 2) =
          fun x ↦ t ^ 2 * h x ^ 2 + 2 * t * (g x * h x) + g x ^ 2 from funext fun x ↦ by ring,
        intervalIntegral.integral_add ((hh.const_mul (t ^ 2)).add (hgh.const_mul (2 * t))) hg,
        intervalIntegral.integral_add (hh.const_mul (t ^ 2)) (hgh.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
      linarith
    have hdisc : discrim (∫ x in xL..xR, h x ^ 2) (2 * ∫ x in xL..xR, g x * h x)
        (∫ x in xL..xR, g x ^ 2) ≤ 0 :=
      discrim_le_zero fun t ↦ by have hq := hquad t; linarith
    rw [discrim] at hdisc
    have hsq : (∫ x in xL..xR, g x * h x) ^ 2 ≤
        (∫ x in xL..xR, g x ^ 2) * (∫ x in xL..xR, h x ^ 2) := by linarith
    calc |∫ x in xL..xR, g x * h x| = Real.sqrt ((∫ x in xL..xR, g x * h x) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∫ x in xL..xR, g x ^ 2) * (∫ x in xL..xR, h x ^ 2)) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∫ x in xL..xR, g x ^ 2) * Real.sqrt (∫ x in xL..xR, h x ^ 2) :=
          Real.sqrt_mul (intervalIntegral.integral_nonneg hLR fun _ _ ↦ sq_nonneg _) _
  have hexp : ∫ x in xL..xR, (g x - h x) ^ 2 =
      (∫ x in xL..xR, g x ^ 2) - 2 * (∫ x in xL..xR, g x * h x) + ∫ x in xL..xR, h x ^ 2 := by
    rw [show (fun x ↦ (g x - h x) ^ 2) = fun x ↦ g x ^ 2 - 2 * (g x * h x) + h x ^ 2 from
        funext fun x ↦ by ring,
      intervalIntegral.integral_add (hg.sub (hgh.const_mul 2)) hh,
      intervalIntegral.integral_sub hg (hgh.const_mul 2), intervalIntegral.integral_const_mul]
  have h_le_diff : (Real.sqrt (∫ x in xL..xR, g x ^ 2) - Real.sqrt (∫ x in xL..xR, h x ^ 2)) ^ 2 ≤
      ∫ x in xL..xR, (g x - h x) ^ 2 := by
    have hcs' := (le_abs_self _).trans hcs
    rw [hexp, sub_sq, Real.sq_sqrt (intervalIntegral.integral_nonneg hLR fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (intervalIntegral.integral_nonneg hLR fun _ _ ↦ sq_nonneg _)]
    linarith
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h_le_diff

/-- Section 2.2 coarse-FEM vs. homogenized relative `L^2` error limit (for `1`-periodic positive
continuous `a` and continuous nonzero homogenized solution `u_hom`):
as `ε → 0⁺`, `‖u_bar - u_ε‖_{L^2} / ‖u_ε‖_{L^2} → 1 - a* / ā`. -/
theorem tendsto_relL2_arithAvgSol_sub_multiscale {a f : ℝ → ℝ} {xL xR : ℝ} (hLR : xL < xR)
    (ha : Continuous a) (hper : Function.Periodic a 1) (hpos : ∀ y, 0 < a y)
    (hf : ContinuousOn f (Icc xL xR))
    (hu0_nz : 0 < ∫ x in xL..xR,
      (oneDimDirichletBVP (fun _ ↦ harmonicAverageInterval a 0 1) f xL xR x) ^ 2) :
    let aStar := harmonicAverageInterval a 0 1
    let aBar := complianceAverageInterval a 0 1
    let u_bar := oneDimDirichletBVP (fun _ ↦ aBar) f xL xR
    Tendsto (fun ε ↦
      Real.sqrt (∫ x in xL..xR, (u_bar x - oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR x) ^ 2) /
      Real.sqrt (∫ x in xL..xR, (oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR x) ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 - aStar / aBar)) := by
  intro aStar aBar u_bar
  let u₀ := oneDimDirichletBVP (fun _ ↦ aStar) f xL xR
  have haStar_pos : 0 < aStar :=
    harmonicAverageInterval_pos_of_continuousOn zero_lt_one ha.continuousOn fun y _ ↦ hpos y
  have haBar_pos : 0 < aBar :=
    complianceAverageInterval_pos_of_continuousOn zero_lt_one ha.continuousOn fun y _ ↦ hpos y
  have h_le : aStar ≤ aBar :=
    harmonicAverageInterval_le_complianceAverageInterval_of_continuousOn zero_lt_one
      ha.continuousOn fun y _ ↦ hpos y
  have h_one_sub_nn : 0 ≤ 1 - aStar / aBar := sub_nonneg.mpr ((div_le_one haBar_pos).mpr h_le)
  have h_u_bar_eq : ∀ x, u_bar x = (aStar / aBar) * u₀ x := fun x ↦
    oneDimDirichletBVP_const_eq_mul haBar_pos.ne' haStar_pos.ne' f hLR x
  have hu0_cont : ContinuousOn u₀ (Icc xL xR) := fun x hx ↦
    (hasDerivWithinAt_oneDimDirichletBVP hLR continuousOn_const (fun _ _ ↦ haStar_pos)
      hf hx).continuousWithinAt
  have hu_bar_cont : ContinuousOn u_bar (Icc xL xR) :=
    (continuousOn_const.mul hu0_cont).congr fun x _ ↦ h_u_bar_eq x
  have hN0_pos : 0 < Real.sqrt (∫ x in xL..xR, u₀ x ^ 2) := Real.sqrt_pos.mpr hu0_nz
  have h_num0 : Real.sqrt (∫ x in xL..xR, (u_bar x - u₀ x) ^ 2) =
      (1 - aStar / aBar) * Real.sqrt (∫ x in xL..xR, u₀ x ^ 2) := by
    rw [show (fun x ↦ (u_bar x - u₀ x) ^ 2) = fun x ↦ (1 - aStar / aBar) ^ 2 * u₀ x ^ 2 from
        funext fun x ↦ by rw [h_u_bar_eq x]; ring,
      intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_one_sub_nn]
  obtain ⟨_, _, _, _, hL2_conv⟩ := oneDim_homog_Linf_L2_convergence hLR ha hper hpos hf
  have h_den_conv : Tendsto (fun ε ↦
      Real.sqrt (∫ x in xL..xR, (oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR x) ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt (∫ x in xL..xR, u₀ x ^ 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2_conv
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    have huε_cont : ContinuousOn (oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR) (Icc xL xR) :=
      fun x hx ↦ (hasDerivWithinAt_oneDimDirichletBVP hLR
        (ha.comp (continuous_id.div_const ε)).continuousOn (fun s _ ↦ hpos (s / ε))
        hf hx).continuousWithinAt
    rw [Real.norm_eq_abs]
    exact l2_norm_triangle_sub hLR.le
      (((huε_cont.pow 2).mono (uIcc_of_le hLR.le).subset).intervalIntegrable)
      (((hu0_cont.pow 2).mono (uIcc_of_le hLR.le).subset).intervalIntegrable)
      (((huε_cont.mul hu0_cont).mono (uIcc_of_le hLR.le).subset).intervalIntegrable)
  have h_num_conv : Tendsto (fun ε ↦
      Real.sqrt (∫ x in xL..xR, (u_bar x - oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR x) ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt (∫ x in xL..xR, (u_bar x - u₀ x) ^ 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2_conv
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    have huε_cont : ContinuousOn (oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR) (Icc xL xR) :=
      fun x hx ↦ (hasDerivWithinAt_oneDimDirichletBVP hLR
        (ha.comp (continuous_id.div_const ε)).continuousOn (fun s _ ↦ hpos (s / ε))
        hf hx).continuousWithinAt
    rw [Real.norm_eq_abs, ← show (fun x ↦ ((u_bar x - oneDimDirichletBVP (fun x ↦ a (x / ε))
        f xL xR x) - (u_bar x - u₀ x)) ^ 2) =
      fun x ↦ (oneDimDirichletBVP (fun x ↦ a (x / ε)) f xL xR x - u₀ x) ^ 2 from
      funext fun x ↦ by ring]
    exact l2_norm_triangle_sub hLR.le
      ((((hu_bar_cont.sub huε_cont).pow 2).mono (uIcc_of_le hLR.le).subset).intervalIntegrable)
      ((((hu_bar_cont.sub hu0_cont).pow 2).mono (uIcc_of_le hLR.le).subset).intervalIntegrable)
      ((((hu_bar_cont.sub huε_cont).mul (hu_bar_cont.sub hu0_cont)).mono
        (uIcc_of_le hLR.le).subset).intervalIntegrable)
  have hdiv := h_num_conv.div h_den_conv hN0_pos.ne'
  rwa [h_num0, mul_div_cancel_right₀ _ hN0_pos.ne'] at hdiv

end Papers.arxiv_2108_12942
