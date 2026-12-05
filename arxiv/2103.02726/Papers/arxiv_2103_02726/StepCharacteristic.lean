module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Y. Anistratov, Joseph M. Coale,
   "Implicit Methods with Reduced Memory for Thermal Radiative Transfer", arXiv:2103.02726 (v1),
   https://arxiv.org/abs/2103.02726. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.Calculus.LHopital

/-!
# Modified Backward Euler Step Characteristic (MBE-SC) Scheme for Radiative Transfer

This module formalizes Section 2.2 of Anistratov and Coale (`arXiv:2103.02726v1`), covering the
Modified Backward Euler (MBE) semi-discrete radiative transfer equation (RTE) and its Step
Characteristic (MBE-SC) spatial discretization on 1D slab meshes.

## Main declarations

* `Papers.«arxiv-2103.02726».SatisfiesMBESemiDiscreteRTEAt`: pointwise MBE semi-discrete multigroup
  RTE
  in 1D slab geometry.
* `Papers.«arxiv-2103.02726».scOpticalDepth`, `Papers.«arxiv-2103.02726».scWeight`: cell optical
  depth and
  step-characteristic spatial weight $\gamma(\tau) = \frac{1}{\tau} - \frac{1}{e^\tau - 1}$,
  with symmetry, strict range bounds, and asymptotic limits at $+\infty$, $-\infty$, and $0$.
* `Papers.«arxiv-2103.02726».SatisfiesSCBalance`, `Papers.«arxiv-2103.02726».SatisfiesSCAux`,
  `Papers.«arxiv-2103.02726».SatisfiesMBESCCell`: cell-level balance and weighted auxiliary
  equations.
* `Papers.«arxiv-2103.02726».scExactIntensity`,
  `Papers.«arxiv-2103.02726».satisfiesMBESCCell_cellAverage_scExactIntensity`: exact analytic
  derivation
  of the MBE-SC cell equations from the cell-constant transport ODE on $[x_L, x_R]$.
* `Papers.«arxiv-2103.02726».scSweepRightOutflow`, `Papers.«arxiv-2103.02726».scSweepRightAvg`,
  `Papers.«arxiv-2103.02726».scSweepLeftOutflow`, `Papers.«arxiv-2103.02726».scSweepLeftAvg`,
  `Papers.«arxiv-2103.02726».existsUnique_satisfiesMBESCCell_of_pos`,
  `Papers.«arxiv-2103.02726».existsUnique_satisfiesMBESCCell_of_neg`: closed-form cell sweep
  operators,
  existence/uniqueness, and nonnegativity preservation for $\mu > 0$ and $\mu < 0$.
* `Papers.«arxiv-2103.02726».abs_right_sub_le_of_satisfiesMBESCCell`,
  `Papers.«arxiv-2103.02726».abs_avg_sub_le_of_satisfiesMBESCCell`,
  `Papers.«arxiv-2103.02726».scSlabSweepRight`, `Papers.«arxiv-2103.02726».scSlabSweepLeft`,
  `Papers.«arxiv-2103.02726».scSlabSweepRight_contraction`,
  `Papers.«arxiv-2103.02726».scSlabSweepLeft_contraction`: single-cell and full-slab $\ell^\infty$
  perturbation contraction bounds with respect to $\hat{I}^{n-1}$.
* `Papers.«arxiv-2103.02726».global_slab_balance_of_satisfiesSCBalance`,
  `Papers.«arxiv-2103.02726».global_slab_balance_scSlabSweepRight`,
  `Papers.«arxiv-2103.02726».global_slab_balance_scSlabSweepLeft`: telescoping global slab particle
  balance with exact boundary leakage.
* `Papers.«arxiv-2103.02726».scCell_nonVacuity_witness`,
  `Papers.«arxiv-2103.02726».scSlab_nonVacuity_witness`:
  concrete strictly positive single-cell and multi-cell non-vacuity witnesses.

## Source correspondence

* `IMRM-for-TRT-preprint-arXiv.tex`, Section 2.2
  (`arXiv:2103.02726v1`):
  - `\label{rte-mbe}` (Eq. (14)): `Papers.«arxiv-2103.02726».SatisfiesMBESemiDiscreteRTEAt`.
  - Eq. (15c): `Papers.«arxiv-2103.02726».scOpticalDepth`, `Papers.«arxiv-2103.02726».scWeight`.
  - `\label{sc-bal}` (Eq. (15a)): `Papers.«arxiv-2103.02726».SatisfiesSCBalance`.
  - `\label{sc-aux}` (Eq. (15b)): `Papers.«arxiv-2103.02726».SatisfiesSCAux`.
  - `\label{mbe-sc}` (Eqs. (15a)–(15c)): `Papers.«arxiv-2103.02726».SatisfiesMBESCCell`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2103_02726

/-! ### MBE Semi-Discrete Radiative Transfer Equation -/

/-- Pointwise Modified Backward Euler (MBE) semi-discrete multigroup radiative transfer equation
for group `g`, spatial position `x`, and direction cosine `μ`. -/
def SatisfiesMBESemiDiscreteRTEAt {G : ℕ} (c Δt : ℝ) (I_curr I_prev_hat : Fin G → ℝ → ℝ → ℝ)
    (κ Q : Fin G → ℝ → ℝ) (g : Fin G) (x μ : ℝ) : Prop :=
  (1 / (c * Δt)) * (I_curr g x μ - I_prev_hat g x μ) +
      μ * deriv (fun y ↦ I_curr g y μ) x + κ g x * I_curr g x μ = Q g x

/-- Unfolding identity for `Papers.«arxiv-2103.02726».SatisfiesMBESemiDiscreteRTEAt`. -/
theorem satisfiesMBESemiDiscreteRTEAt_def {G : ℕ} (c Δt : ℝ)
    (I_curr I_prev_hat : Fin G → ℝ → ℝ → ℝ) (κ Q : Fin G → ℝ → ℝ) (g : Fin G) (x μ : ℝ) :
    SatisfiesMBESemiDiscreteRTEAt c Δt I_curr I_prev_hat κ Q g x μ =
      ((1 / (c * Δt)) * (I_curr g x μ - I_prev_hat g x μ) +
        μ * deriv (fun y ↦ I_curr g y μ) x + κ g x * I_curr g x μ = Q g x) := rfl

/-- Characterization of `Papers.«arxiv-2103.02726».SatisfiesMBESemiDiscreteRTEAt`. -/
@[simp, grind =]
theorem satisfiesMBESemiDiscreteRTEAt_iff {G : ℕ} (c Δt : ℝ)
    (I_curr I_prev_hat : Fin G → ℝ → ℝ → ℝ) (κ Q : Fin G → ℝ → ℝ) (g : Fin G) (x μ : ℝ) :
    SatisfiesMBESemiDiscreteRTEAt c Δt I_curr I_prev_hat κ Q g x μ ↔
      (1 / (c * Δt)) * (I_curr g x μ - I_prev_hat g x μ) +
        μ * deriv (fun y ↦ I_curr g y μ) x + κ g x * I_curr g x μ = Q g x := Iff.rfl

/-! ### Step Characteristic Optical Depth and Weight -/

/-- Effective cell optical depth `(1 / μ) * (κ + (c * Δt)⁻¹) * Δx` for the MBE-SC scheme. -/
noncomputable def scOpticalDepth (c Δt μ κ Δx : ℝ) : ℝ :=
  (1 / μ) * (κ + (c * Δt)⁻¹) * Δx

/-- Unfolding identity for `Papers.«arxiv-2103.02726».scOpticalDepth`. -/
theorem scOpticalDepth_def (c Δt μ κ Δx : ℝ) :
    scOpticalDepth c Δt μ κ Δx = (1 / μ) * (κ + (c * Δt)⁻¹) * Δx := rfl

/-- Negating the direction cosine `μ` negates `scOpticalDepth`. -/
@[simp, grind =]
theorem scOpticalDepth_neg_dir (c Δt μ κ Δx : ℝ) :
    scOpticalDepth c Δt (-μ) κ Δx = -scOpticalDepth c Δt μ κ Δx := by
  rw [scOpticalDepth_def, scOpticalDepth_def]; ring

/-- Positivity of `scOpticalDepth` for positive `c`, `Δt`, `μ`, `Δx`, and nonnegative `κ`. -/
theorem scOpticalDepth_pos {c Δt μ κ Δx : ℝ} (hc : 0 < c) (hΔt : 0 < Δt)
    (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) : 0 < scOpticalDepth c Δt μ κ Δx := by
  rw [scOpticalDepth_def]; positivity

/-- Negativity of `scOpticalDepth` for negative `μ` and positive `c`, `Δt`, `Δx`,
with nonnegative `κ`. -/
theorem scOpticalDepth_neg {c Δt μ κ Δx : ℝ} (hc : 0 < c) (hΔt : 0 < Δt)
    (hμ : μ < 0) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) : scOpticalDepth c Δt μ κ Δx < 0 := by
  have hpos := scOpticalDepth_pos hc hΔt (neg_pos.mpr hμ) hκ hΔx
  rw [scOpticalDepth_neg_dir] at hpos; linarith

/-- Nonvanishing of `scOpticalDepth` when `μ ≠ 0`, `κ + (c * Δt)⁻¹ ≠ 0`, and `Δx ≠ 0`. -/
theorem scOpticalDepth_ne_zero {c Δt μ κ Δx : ℝ} (hμ : μ ≠ 0)
    (hσ : κ + (c * Δt)⁻¹ ≠ 0) (hΔx : Δx ≠ 0) : scOpticalDepth c Δt μ κ Δx ≠ 0 := by
  rw [scOpticalDepth_def]; exact mul_ne_zero (mul_ne_zero (one_div_ne_zero hμ) hσ) hΔx

/-- Step characteristic spatial weight `1 / τ - 1 / (Real.exp τ - 1)`. -/
noncomputable def scWeight (τ : ℝ) : ℝ := 1 / τ - 1 / (Real.exp τ - 1)

/-- Unfolding identity for `Papers.«arxiv-2103.02726».scWeight`. -/
theorem scWeight_def (τ : ℝ) : scWeight τ = 1 / τ - 1 / (Real.exp τ - 1) := rfl

/-- Totalized value of `scWeight` at `0`. -/
@[simp, grind =]
theorem scWeight_zero : scWeight 0 = 0 := by simp [scWeight_def]

private lemma exp_sub_one_ne_zero {τ : ℝ} (hτ : τ ≠ 0) : Real.exp τ - 1 ≠ 0 :=
  sub_ne_zero.mpr (by simpa using hτ)

/-- Symmetry identity `scWeight (-τ) = 1 - scWeight τ` for all `τ ≠ 0`. -/
theorem scWeight_neg {τ : ℝ} (hτ : τ ≠ 0) : scWeight (-τ) = 1 - scWeight τ := by
  have hexp_ne := exp_sub_one_ne_zero hτ
  have h1_exp : 1 - Real.exp τ ≠ 0 := fun h ↦ hexp_ne (by linarith)
  have hexp_pos := Real.exp_ne_zero τ
  rw [scWeight_def, scWeight_def, Real.exp_neg]; field_simp [hτ, hexp_ne, h1_exp, hexp_pos]; ring

/-- For `τ > 0`, the step characteristic weight satisfies `0 < scWeight τ`. -/
theorem scWeight_pos {τ : ℝ} (hτ : 0 < τ) : 0 < scWeight τ := by
  have hexp_gt : 1 < Real.exp τ := Real.one_lt_exp_iff.mpr hτ
  rw [scWeight_def, one_div, one_div, inv_sub_inv hτ.ne' (sub_ne_zero.mpr hexp_gt.ne')]
  exact div_pos (by linarith [Real.add_one_lt_exp hτ.ne']) (mul_pos hτ (sub_pos.mpr hexp_gt))

private lemma aux_weight_poly_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < (τ - 2) * Real.exp τ + τ + 2 := by
  let h : ℝ → ℝ := fun t ↦ (t - 2) * Real.exp t + t + 2
  let h' : ℝ → ℝ := fun t ↦ (t - 1) * Real.exp t + 1
  have hd_h' : ∀ t : ℝ, HasDerivAt h' (t * Real.exp t) t := fun t ↦ by
    convert (((hasDerivAt_id' t).sub_const 1).fun_mul (Real.hasDerivAt_exp t)).fun_add
      (hasDerivAt_const t 1) using 1; ring
  have h'_mono : StrictMonoOn h' (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hd_h' t).deriv]; exact mul_pos ht (Real.exp_pos t)
  have hd_h : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    convert ((((hasDerivAt_id' t).sub_const 2).fun_mul (Real.hasDerivAt_exp t)).fun_add
      (hasDerivAt_id' t)).fun_add (hasDerivAt_const t 2) using 1; ring
  have h_mono : StrictMonoOn h (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hd_h t).deriv, show (0 : ℝ) = h' 0 from by simp [h']]
      exact h'_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt ht) ht
  simpa [h, show h 0 = 0 from by simp [h]] using
    h_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt hτ) hτ

/-- For `τ > 0`, the step characteristic weight satisfies `scWeight τ < 1 / 2`. -/
theorem scWeight_lt_half {τ : ℝ} (hτ : 0 < τ) : scWeight τ < 1 / 2 := by
  have hexp_ne := exp_sub_one_ne_zero hτ.ne'
  have hden : 0 < 2 * τ * (Real.exp τ - 1) :=
    mul_pos (mul_pos two_pos hτ) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ))
  have hdiff :
      1 / 2 - scWeight τ = ((τ - 2) * Real.exp τ + τ + 2) / (2 * τ * (Real.exp τ - 1)) := by
    rw [scWeight_def]; field_simp [hτ.ne', hexp_ne]; ring
  linarith [div_pos (aux_weight_poly_pos hτ) hden]

/-- For `τ < 0`, the step characteristic weight satisfies `1 / 2 < scWeight τ`. -/
theorem half_lt_scWeight_of_neg {τ : ℝ} (hτ : τ < 0) : 1 / 2 < scWeight τ := by
  have hsym := scWeight_neg (neg_ne_zero.mpr hτ.ne); rw [neg_neg] at hsym
  linarith [scWeight_lt_half (neg_pos.mpr hτ)]

/-- For `τ < 0`, the step characteristic weight satisfies `scWeight τ < 1`. -/
theorem scWeight_lt_one_of_neg {τ : ℝ} (hτ : τ < 0) : scWeight τ < 1 := by
  have hsym := scWeight_neg (neg_ne_zero.mpr hτ.ne); rw [neg_neg] at hsym
  linarith [scWeight_pos (neg_pos.mpr hτ)]

/-- For every `τ ≠ 0`, `scWeight τ` lies strictly in `(0, 1)`. -/
theorem scWeight_mem_Ioo {τ : ℝ} (hτ : τ ≠ 0) : scWeight τ ∈ Set.Ioo 0 1 := by
  rcases lt_or_gt_of_ne hτ with hneg | hpos
  · exact ⟨by linarith [half_lt_scWeight_of_neg hneg], scWeight_lt_one_of_neg hneg⟩
  · exact ⟨scWeight_pos hpos, by linarith [scWeight_lt_half hpos]⟩

/-- Asymptotic limit `Tendsto scWeight atTop (𝓝 0)`. -/
theorem tendsto_scWeight_atTop : Tendsto scWeight atTop (𝓝 0) := by
  have h1 : Tendsto (fun τ : ℝ ↦ 1 / τ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun τ : ℝ ↦ 1 / (Real.exp τ - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds)
  change Tendsto (fun τ ↦ 1 / τ - 1 / (Real.exp τ - 1)) atTop (𝓝 0)
  simpa only [sub_zero] using h1.sub h2

/-- Asymptotic limit `Tendsto scWeight atBot (𝓝 1)`. -/
theorem tendsto_scWeight_atBot : Tendsto scWeight atBot (𝓝 1) := by
  have h1 : Tendsto (fun τ : ℝ ↦ 1 / τ) atBot (𝓝 0) := tendsto_const_nhds.div_atBot tendsto_id
  have h2 : Tendsto (fun τ : ℝ ↦ 1 / (Real.exp τ - 1)) atBot (𝓝 (-1)) := by
    convert tendsto_const_nhds.div (Real.tendsto_exp_atBot.sub tendsto_const_nhds)
      (by norm_num : (0 : ℝ) - 1 ≠ 0) using 2; norm_num
  change Tendsto (fun τ ↦ 1 / τ - 1 / (Real.exp τ - 1)) atBot (𝓝 1)
  simpa using h1.sub h2

/-- Removable-singularity limit `Tendsto scWeight (nhdsWithin 0 {0}ᶜ) (𝓝 (1 / 2))`. -/
theorem tendsto_scWeight_nhdsWithin_zero :
    Tendsto scWeight (nhdsWithin 0 {0}ᶜ) (𝓝 (1 / 2)) := by
  let f : ℝ → ℝ := fun τ ↦ Real.exp τ - 1 - τ
  let f' : ℝ → ℝ := fun τ ↦ Real.exp τ - 1
  let f'' : ℝ → ℝ := fun τ ↦ Real.exp τ
  let g : ℝ → ℝ := fun τ ↦ τ * (Real.exp τ - 1)
  let g' : ℝ → ℝ := fun τ ↦ (τ + 1) * Real.exp τ - 1
  let g'' : ℝ → ℝ := fun τ ↦ (τ + 2) * Real.exp τ
  have hdf' : ∀ τ : ℝ, HasDerivAt f' (f'' τ) τ := fun τ ↦ (Real.hasDerivAt_exp τ).sub_const 1
  have hdg' : ∀ τ : ℝ, HasDerivAt g' (g'' τ) τ := fun τ ↦ by
    convert (((hasDerivAt_id' τ).add_const 1).fun_mul (Real.hasDerivAt_exp τ)).sub_const 1 using 1
    ring
  have hg''_ne : ∀ᶠ τ in 𝓝 (0 : ℝ), g'' τ ≠ 0 :=
    (by fun_prop : Continuous g'').continuousAt.eventually_ne (by simp [g''])
  have hdiv2 : Tendsto (fun τ ↦ f'' τ / g'' τ) (𝓝 0) (𝓝 (1 / 2)) := by
    have hcont : ContinuousAt (fun τ ↦ f'' τ / g'' τ) 0 := by fun_prop (disch := simp [g''])
    simpa [f'', g''] using hcont.tendsto
  have hlhop1 : Tendsto (fun τ ↦ f' τ / g' τ) (𝓝[≠] 0) (𝓝 (1 / 2)) :=
    HasDerivAt.lhopital_zero_nhds (Eventually.of_forall hdf') (Eventually.of_forall hdg') hg''_ne
      (by simpa [f'] using (by fun_prop : ContinuousAt f' 0).tendsto)
      (by simpa [g'] using (by fun_prop : ContinuousAt g' 0).tendsto) hdiv2
  have hdf : ∀ τ : ℝ, HasDerivAt f (f' τ) τ := fun τ ↦
    ((Real.hasDerivAt_exp τ).sub_const 1).fun_sub (hasDerivAt_id' τ)
  have hdg : ∀ τ : ℝ, HasDerivAt g (g' τ) τ := fun τ ↦ by
    convert (hasDerivAt_id' τ).fun_mul ((Real.hasDerivAt_exp τ).sub_const 1) using 1; ring
  have hg'_ne : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), g' τ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    simp only [g']
    rcases lt_or_gt_of_ne hτ with hneg | hpos
    · have hexp_pos := Real.exp_pos τ; have hexp_lt := Real.exp_lt_one_iff.mpr hneg
      rcases le_or_gt (τ + 1) 0 with hle | hgt
      · linarith [mul_nonpos_of_nonpos_of_nonneg hle hexp_pos.le]
      · linarith [mul_lt_mul_of_pos_right (by linarith : τ + 1 < 1) hexp_pos]
    · have hexp_gt := Real.one_lt_exp_iff.mpr hpos
      linarith [mul_lt_mul_of_pos_right (by linarith : 1 < τ + 1) (Real.exp_pos τ)]
  refine (HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hdf) (Eventually.of_forall hdg)
    hg'_ne
    (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa [f] using (by fun_prop : ContinuousAt f 0).tendsto))
    (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa [g] using (by fun_prop : ContinuousAt g 0).tendsto))
    hlhop1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
  simp only [f, g, scWeight]; field_simp [hτ, exp_sub_one_ne_zero hτ]

/-- Algebraic identity connecting `scWeight` to `(1 - exp (-τ)) / τ`. -/
theorem scWeight_add_one_sub_mul_exp_neg {τ : ℝ} (hτ : τ ≠ 0) :
    scWeight τ + (1 - scWeight τ) * Real.exp (-τ) = (1 - Real.exp (-τ)) / τ := by
  have hexp_ne := exp_sub_one_ne_zero hτ; have hexp_pos := Real.exp_ne_zero τ
  rw [scWeight_def, Real.exp_neg]; field_simp [hτ, hexp_ne, hexp_pos]; ring

/-- Algebraic identity `(1 - scWeight τ) * (1 - exp (-τ)) = 1 - (1 - exp (-τ)) / τ`. -/
theorem one_sub_scWeight_mul_one_sub_exp_neg {τ : ℝ} (hτ : τ ≠ 0) :
    (1 - scWeight τ) * (1 - Real.exp (-τ)) = 1 - (1 - Real.exp (-τ)) / τ := by
  linarith [scWeight_add_one_sub_mul_exp_neg hτ]

/-- For `τ > 0`, `(1 - Real.exp (-τ)) / τ ∈ Set.Ioo 0 1`. -/
theorem one_sub_exp_neg_div_mem_Ioo {τ : ℝ} (hτ : 0 < τ) :
    (1 - Real.exp (-τ)) / τ ∈ Set.Ioo 0 1 :=
  ⟨div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ))) hτ,
    (div_lt_one hτ).mpr (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hτ.ne')])⟩

/-! ### MBE-SC Cell Balance, Auxiliary Equation, and Analytic Transport ODE Derivation -/

/-- Step-characteristic cell particle balance equation. -/
def SatisfiesSCBalance (c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right : ℝ) : Prop :=
  (Δx / (c * Δt)) * (I_avg - I_hat_prev) + μ * (I_right - I_left) + κ * I_avg * Δx = Q * Δx

/-- Unfolding identity for `Papers.«arxiv-2103.02726».SatisfiesSCBalance`. -/
theorem satisfiesSCBalance_def (c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right : ℝ) :
    SatisfiesSCBalance c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right =
      ((Δx / (c * Δt)) * (I_avg - I_hat_prev) + μ * (I_right - I_left) + κ * I_avg * Δx =
        Q * Δx) := rfl

/-- Characterization of `Papers.«arxiv-2103.02726».SatisfiesSCBalance`. -/
@[simp, grind =]
theorem satisfiesSCBalance_iff (c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right : ℝ) :
    SatisfiesSCBalance c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right ↔
      (Δx / (c * Δt)) * (I_avg - I_hat_prev) + μ * (I_right - I_left) + κ * I_avg * Δx =
        Q * Δx := Iff.rfl

/-- Step-characteristic weighted auxiliary relation `I_avg = γ * I_left + (1 - γ) * I_right`. -/
def SatisfiesSCAux (γ I_avg I_left I_right : ℝ) : Prop :=
  I_avg = γ * I_left + (1 - γ) * I_right

/-- Unfolding identity for `Papers.«arxiv-2103.02726».SatisfiesSCAux`. -/
theorem satisfiesSCAux_def (γ I_avg I_left I_right : ℝ) :
    SatisfiesSCAux γ I_avg I_left I_right = (I_avg = γ * I_left + (1 - γ) * I_right) := rfl

/-- Characterization of `Papers.«arxiv-2103.02726».SatisfiesSCAux`. -/
@[simp, grind =]
theorem satisfiesSCAux_iff (γ I_avg I_left I_right : ℝ) :
    SatisfiesSCAux γ I_avg I_left I_right ↔ I_avg = γ * I_left + (1 - γ) * I_right := Iff.rfl

/-- Combined single-cell MBE-SC equations (`SatisfiesSCBalance` and `SatisfiesSCAux`). -/
def SatisfiesMBESCCell (c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right : ℝ) : Prop :=
  SatisfiesSCBalance c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right ∧
    SatisfiesSCAux (scWeight (scOpticalDepth c Δt μ κ Δx)) I_avg I_left I_right

/-- Unfolding identity for `Papers.«arxiv-2103.02726».SatisfiesMBESCCell`. -/
theorem satisfiesMBESCCell_def (c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right : ℝ) :
    SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right =
      (SatisfiesSCBalance c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right ∧
        SatisfiesSCAux (scWeight (scOpticalDepth c Δt μ κ Δx)) I_avg I_left I_right) := rfl

/-- Equivalence characterization for `Papers.«arxiv-2103.02726».SatisfiesMBESCCell`. -/
theorem satisfiesMBESCCell_iff (c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right : ℝ) :
    SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right ↔
      SatisfiesSCBalance c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right ∧
        SatisfiesSCAux (scWeight (scOpticalDepth c Δt μ κ Δx)) I_avg I_left I_right := Iff.rfl

/-- Reversing `μ ↦ -μ` swaps `I_left` and `I_right` in `SatisfiesMBESCCell` when optical depth
is nonzero. -/
theorem satisfiesMBESCCell_swap_dir {c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right : ℝ}
    (hτ : scOpticalDepth c Δt μ κ Δx ≠ 0) :
    SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right ↔
      SatisfiesMBESCCell c Δt (-μ) κ Δx Q I_hat_prev I_avg I_right I_left := by
  simp only [satisfiesMBESCCell_iff, satisfiesSCBalance_iff, satisfiesSCAux_iff,
    scOpticalDepth_neg_dir, scWeight_neg hτ]
  constructor <;> rintro ⟨hbal, haux⟩ <;> refine ⟨?_, ?_⟩ <;> linarith

/-- Exact cell-constant ODE solution of the MBE semi-discrete transport equation anchored at
`I(xL) = I_left`. -/
noncomputable def scExactIntensity (c Δt μ κ Q I_hat_prev I_left xL x : ℝ) : ℝ :=
  let σ_eff := κ + (c * Δt)⁻¹
  let q_eff := Q + (c * Δt)⁻¹ * I_hat_prev
  I_left * Real.exp (-(σ_eff / μ) * (x - xL)) +
    (q_eff / σ_eff) * (1 - Real.exp (-(σ_eff / μ) * (x - xL)))

/-- Unfolding identity for `Papers.«arxiv-2103.02726».scExactIntensity`. -/
theorem scExactIntensity_def (c Δt μ κ Q I_hat_prev I_left xL x : ℝ) :
    scExactIntensity c Δt μ κ Q I_hat_prev I_left xL x =
      I_left * Real.exp (-((κ + (c * Δt)⁻¹) / μ) * (x - xL)) +
        ((Q + (c * Δt)⁻¹ * I_hat_prev) / (κ + (c * Δt)⁻¹)) *
          (1 - Real.exp (-((κ + (c * Δt)⁻¹) / μ) * (x - xL))) := rfl

/-- Left-endpoint value `scExactIntensity ... xL xL = I_left`. -/
@[simp, grind =]
theorem scExactIntensity_left (c Δt μ κ Q I_hat_prev I_left xL : ℝ) :
    scExactIntensity c Δt μ κ Q I_hat_prev I_left xL xL = I_left := by
  simp [scExactIntensity_def]

/-- Right-endpoint evaluation of `scExactIntensity` in terms of `scOpticalDepth`. -/
theorem scExactIntensity_right (c Δt μ κ Q I_hat_prev I_left xL xR : ℝ) :
    scExactIntensity c Δt μ κ Q I_hat_prev I_left xL xR =
      I_left * Real.exp (-scOpticalDepth c Δt μ κ (xR - xL)) +
        ((Q + (c * Δt)⁻¹ * I_hat_prev) / (κ + (c * Δt)⁻¹)) *
          (1 - Real.exp (-scOpticalDepth c Δt μ κ (xR - xL))) := by
  rw [scExactIntensity_def, scOpticalDepth_def]
  rw [show -((κ + (c * Δt)⁻¹) / μ) * (xR - xL) =
    -((1 / μ) * (κ + (c * Δt)⁻¹) * (xR - xL)) by ring]

private lemma deriv_exact_alg {I_left q σ μ e : ℝ} (hμ : μ ≠ 0) (hσ : σ ≠ 0) :
    I_left * (e * (-(σ / μ))) + (q / σ) * (0 - e * (-(σ / μ))) =
      (q - σ * (I_left * e + (q / σ) * (1 - e))) / μ := by
  field_simp [hμ, hσ]; ring

/-- Spatial derivative of `scExactIntensity` at any point `x : ℝ`. -/
theorem hasDerivAt_scExactIntensity {c Δt μ κ Q I_hat_prev I_left xL x : ℝ}
    (hμ : μ ≠ 0) (hσ : κ + (c * Δt)⁻¹ ≠ 0) :
    HasDerivAt (fun y ↦ scExactIntensity c Δt μ κ Q I_hat_prev I_left xL y)
      (((Q + (c * Δt)⁻¹ * I_hat_prev) -
        (κ + (c * Δt)⁻¹) * scExactIntensity c Δt μ κ Q I_hat_prev I_left xL x) / μ) x := by
  let α : ℝ := -((κ + (c * Δt)⁻¹) / μ)
  have hexp : HasDerivAt (fun y ↦ Real.exp (α * (y - xL))) (Real.exp (α * (x - xL)) * α) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const xL).const_mul α).exp
  have hd : HasDerivAt (fun y ↦ scExactIntensity c Δt μ κ Q I_hat_prev I_left xL y)
      (I_left * (Real.exp (α * (x - xL)) * α) +
        ((Q + (c * Δt)⁻¹ * I_hat_prev) / (κ + (c * Δt)⁻¹)) *
          (0 - Real.exp (α * (x - xL)) * α)) x := by
    simpa only [scExactIntensity_def] using
      (hexp.const_mul I_left).fun_add (((hasDerivAt_const x 1).fun_sub hexp).const_mul
        ((Q + (c * Δt)⁻¹ * I_hat_prev) / (κ + (c * Δt)⁻¹)))
  convert hd using 1
  rw [scExactIntensity_def]
  exact (deriv_exact_alg (I_left := I_left) (q := Q + (c * Δt)⁻¹ * I_hat_prev)
    (σ := κ + (c * Δt)⁻¹) (μ := μ) (e := Real.exp (α * (x - xL))) hμ hσ).symm

/-- The exact cell-constant solution `scExactIntensity` satisfies `SatisfiesMBESemiDiscreteRTEAt`
when opacity, source, and previous-step intensity are constant on the cell. -/
theorem satisfiesMBESemiDiscreteRTEAt_scExactIntensity {G : ℕ} {c Δt μ κ Q I_hat_prev : ℝ}
    (hcΔt : c * Δt ≠ 0) (hμ : μ ≠ 0) (hσ : κ + (c * Δt)⁻¹ ≠ 0)
    (I_left xL : ℝ) (g : Fin G) (x : ℝ) :
    SatisfiesMBESemiDiscreteRTEAt c Δt
      (fun _ y _ ↦ scExactIntensity c Δt μ κ Q I_hat_prev I_left xL y)
      (fun _ _ _ ↦ I_hat_prev) (fun _ _ ↦ κ) (fun _ _ ↦ Q) g x μ := by
  have hc := left_ne_zero_of_mul hcΔt; have hΔt := right_ne_zero_of_mul hcΔt
  rw [satisfiesMBESemiDiscreteRTEAt_iff, (hasDerivAt_scExactIntensity hμ hσ).deriv]
  field_simp [hc, hΔt, hμ]; ring

/-- Exact interval integral of `scExactIntensity` over `[xL, xR]`. -/
theorem intervalIntegral_scExactIntensity {c Δt μ κ Q I_hat_prev I_left xL xR : ℝ}
    (hμ : μ ≠ 0) (hσ : κ + (c * Δt)⁻¹ ≠ 0) (hΔx : xR - xL ≠ 0) :
    ∫ x in xL..xR, scExactIntensity c Δt μ κ Q I_hat_prev I_left xL x =
      (xR - xL) *
        ((1 - Real.exp (-scOpticalDepth c Δt μ κ (xR - xL))) /
          scOpticalDepth c Δt μ κ (xR - xL) * I_left +
          (1 - (1 - Real.exp (-scOpticalDepth c Δt μ κ (xR - xL))) /
            scOpticalDepth c Δt μ κ (xR - xL)) *
            ((Q + (c * Δt)⁻¹ * I_hat_prev) / (κ + (c * Δt)⁻¹))) := by
  let α : ℝ := -((κ + (c * Δt)⁻¹) / μ)
  let σ_eff : ℝ := κ + (c * Δt)⁻¹; let q_eff : ℝ := Q + (c * Δt)⁻¹ * I_hat_prev
  have hα : α ≠ 0 := neg_ne_zero.mpr (div_ne_zero hσ hμ)
  let F : ℝ → ℝ := fun x ↦
    (q_eff / σ_eff) * x + (I_left - q_eff / σ_eff) * (Real.exp (α * (x - xL)) / α)
  have hF : ∀ x ∈ Set.uIcc xL xR,
      HasDerivAt F (scExactIntensity c Δt μ κ Q I_hat_prev I_left xL x) x := fun x _ ↦ by
    have hexp : HasDerivAt (fun y ↦ Real.exp (α * (y - xL)) / α) (Real.exp (α * (x - xL))) x := by
      convert ((((hasDerivAt_id' x).sub_const xL).const_mul α).exp).div_const α using 1
      field_simp [hα]
    convert ((hasDerivAt_id' x).const_mul (q_eff / σ_eff)).fun_add
      (hexp.const_mul (I_left - q_eff / σ_eff)) using 1
    simp only [scExactIntensity_def, α, σ_eff, q_eff]; ring
  have hint : IntervalIntegrable
      (fun x ↦ scExactIntensity c Δt μ κ Q I_hat_prev I_left xL x) MeasureTheory.volume xL xR :=
    (by unfold scExactIntensity; fun_prop :
      Continuous (scExactIntensity c Δt μ κ Q I_hat_prev I_left xL)).intervalIntegrable xL xR
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  set τ := scOpticalDepth c Δt μ κ (xR - xL)
  have hτ : τ ≠ 0 := scOpticalDepth_ne_zero hμ hσ hΔx
  have hα_mul : α * (xR - xL) = -τ := by simp only [α, τ, scOpticalDepth_def]; ring
  simp only [F, sub_self, mul_zero, Real.exp_zero, hα_mul]
  rw [show α = -τ / (xR - xL) by rw [← hα_mul]; field_simp [hΔx]]
  field_simp [hτ, hΔx, hσ]; ring

private lemma balance_eq_sigma_eff (c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right : ℝ) :
    ((Δx / (c * Δt)) * (I_avg - I_hat_prev) + μ * (I_right - I_left) + κ * I_avg * Δx =
        Q * Δx) ↔
      (κ + (c * Δt)⁻¹) * Δx * I_avg + μ * (I_right - I_left) =
        (Q + (c * Δt)⁻¹ * I_hat_prev) * Δx := by
  rw [div_eq_mul_inv]; constructor <;> intro h <;> linarith

private lemma exact_cell_balance_alg {I_left σ q μ Δx τ e : ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hτ_mul : τ * μ = σ * Δx) :
    σ * Δx * (((1 - e) / τ) * I_left + (1 - (1 - e) / τ) * (q / σ)) +
        μ * ((I_left * e + (q / σ) * (1 - e)) - I_left) = q * Δx := by
  rw [show σ * Δx = τ * μ from hτ_mul.symm]
  have hΔx_eq : q * Δx = (q / σ) * (τ * μ) := by rw [hτ_mul]; field_simp [hσ]
  rw [hΔx_eq]; field_simp [hσ, hτ]; ring

/-- Cell average of `scExactIntensity` on `[xL, xR]` satisfies `SatisfiesSCBalance`. -/
theorem satisfiesSCBalance_cellAverage_scExactIntensity
    {c Δt μ κ Q I_hat_prev I_left xL xR : ℝ}
    (hμ : μ ≠ 0) (hσ : κ + (c * Δt)⁻¹ ≠ 0) (hΔx : xR - xL ≠ 0) :
    SatisfiesSCBalance c Δt μ κ (xR - xL) Q I_hat_prev
      ((1 / (xR - xL)) * ∫ x in xL..xR, scExactIntensity c Δt μ κ Q I_hat_prev I_left xL x)
      I_left (scExactIntensity c Δt μ κ Q I_hat_prev I_left xL xR) := by
  rw [satisfiesSCBalance_iff, balance_eq_sigma_eff, intervalIntegral_scExactIntensity hμ hσ hΔx,
    scExactIntensity_right, one_div, mul_assoc, ← mul_assoc (xR - xL)⁻¹ (xR - xL),
    inv_mul_cancel₀ hΔx, one_mul, ← mul_assoc (κ + (c * Δt)⁻¹) (xR - xL)]
  have hτ := scOpticalDepth_ne_zero hμ hσ hΔx
  have hτ_mul : scOpticalDepth c Δt μ κ (xR - xL) * μ = (κ + (c * Δt)⁻¹) * (xR - xL) := by
    rw [scOpticalDepth_def]; field_simp [hμ]
  exact exact_cell_balance_alg hσ hτ hτ_mul

/-- Cell average of `scExactIntensity` on `[xL, xR]` satisfies `SatisfiesSCAux` with weight
`scWeight (scOpticalDepth c Δt μ κ (xR - xL))`. -/
theorem satisfiesSCAux_cellAverage_scExactIntensity
    {c Δt μ κ Q I_hat_prev I_left xL xR : ℝ}
    (hμ : μ ≠ 0) (hσ : κ + (c * Δt)⁻¹ ≠ 0) (hΔx : xR - xL ≠ 0) :
    SatisfiesSCAux (scWeight (scOpticalDepth c Δt μ κ (xR - xL)))
      ((1 / (xR - xL)) * ∫ x in xL..xR, scExactIntensity c Δt μ κ Q I_hat_prev I_left xL x)
      I_left (scExactIntensity c Δt μ κ Q I_hat_prev I_left xL xR) := by
  rw [satisfiesSCAux_iff, intervalIntegral_scExactIntensity hμ hσ hΔx, scExactIntensity_right]
  have hτ := scOpticalDepth_ne_zero hμ hσ hΔx
  have h1 := scWeight_add_one_sub_mul_exp_neg hτ
  have h2 := one_sub_scWeight_mul_one_sub_exp_neg hτ
  rw [one_div, inv_mul_cancel_left₀ hΔx]
  linear_combination -I_left * h1 - ((Q + (c * Δt)⁻¹ * I_hat_prev) / (κ + (c * Δt)⁻¹)) * h2

/-- Exact cell-constant transport ODE derivation of `SatisfiesMBESCCell` on `[xL, xR]` for
`xL < xR`, `μ > 0`, and `κ + (c * Δt)⁻¹ > 0`. -/
theorem satisfiesMBESCCell_cellAverage_scExactIntensity
    {c Δt μ κ Q I_hat_prev I_left xL xR : ℝ}
    (hμ : 0 < μ) (hσ : 0 < κ + (c * Δt)⁻¹) (hx : xL < xR) :
    SatisfiesMBESCCell c Δt μ κ (xR - xL) Q I_hat_prev
      ((1 / (xR - xL)) * ∫ x in xL..xR, scExactIntensity c Δt μ κ Q I_hat_prev I_left xL x)
      I_left (scExactIntensity c Δt μ κ Q I_hat_prev I_left xL xR) :=
  ⟨satisfiesSCBalance_cellAverage_scExactIntensity hμ.ne' hσ.ne' (sub_pos.mpr hx).ne',
    satisfiesSCAux_cellAverage_scExactIntensity hμ.ne' hσ.ne' (sub_pos.mpr hx).ne'⟩

/-! ### Closed-Form Cell Sweep Operators, Uniqueness, and Positivity Preservation -/

/-- Closed-form right-edge outflow intensity for a left-to-right cell sweep (`μ > 0`). -/
noncomputable def scSweepRightOutflow (c Δt μ κ Δx Q I_hat_prev I_left : ℝ) : ℝ :=
  let τ := scOpticalDepth c Δt μ κ Δx
  I_left * Real.exp (-τ) + (1 - Real.exp (-τ)) * ((Q + (c * Δt)⁻¹ * I_hat_prev) / (κ + (c * Δt)⁻¹))

/-- Unfolding identity for `Papers.«arxiv-2103.02726».scSweepRightOutflow`. -/
theorem scSweepRightOutflow_def (c Δt μ κ Δx Q I_hat_prev I_left : ℝ) :
    scSweepRightOutflow c Δt μ κ Δx Q I_hat_prev I_left =
      I_left * Real.exp (-scOpticalDepth c Δt μ κ Δx) +
        (1 - Real.exp (-scOpticalDepth c Δt μ κ Δx)) *
          ((Q + (c * Δt)⁻¹ * I_hat_prev) / (κ + (c * Δt)⁻¹)) := rfl

/-- Closed-form cell-average intensity for a left-to-right cell sweep (`μ > 0`). -/
noncomputable def scSweepRightAvg (c Δt μ κ Δx Q I_hat_prev I_left : ℝ) : ℝ :=
  scWeight (scOpticalDepth c Δt μ κ Δx) * I_left +
    (1 - scWeight (scOpticalDepth c Δt μ κ Δx)) *
      scSweepRightOutflow c Δt μ κ Δx Q I_hat_prev I_left

/-- Unfolding identity for `Papers.«arxiv-2103.02726».scSweepRightAvg`. -/
theorem scSweepRightAvg_def (c Δt μ κ Δx Q I_hat_prev I_left : ℝ) :
    scSweepRightAvg c Δt μ κ Δx Q I_hat_prev I_left =
      scWeight (scOpticalDepth c Δt μ κ Δx) * I_left +
        (1 - scWeight (scOpticalDepth c Δt μ κ Δx)) *
          scSweepRightOutflow c Δt μ κ Δx Q I_hat_prev I_left := rfl

/-- Equivalent closed form of `scSweepRightAvg` in terms of `(1 - exp (-τ)) / τ`. -/
theorem scSweepRightAvg_eq {c Δt μ κ Δx Q I_hat_prev I_left : ℝ}
    (hτ : scOpticalDepth c Δt μ κ Δx ≠ 0) :
    scSweepRightAvg c Δt μ κ Δx Q I_hat_prev I_left =
      ((1 - Real.exp (-scOpticalDepth c Δt μ κ Δx)) / scOpticalDepth c Δt μ κ Δx) * I_left +
        (1 - (1 - Real.exp (-scOpticalDepth c Δt μ κ Δx)) / scOpticalDepth c Δt μ κ Δx) *
          ((Q + (c * Δt)⁻¹ * I_hat_prev) / (κ + (c * Δt)⁻¹)) := by
  rw [scSweepRightAvg_def, scSweepRightOutflow_def]
  have h1 := scWeight_add_one_sub_mul_exp_neg hτ
  have h2 := one_sub_scWeight_mul_one_sub_exp_neg hτ
  linear_combination I_left * h1 + ((Q + (c * Δt)⁻¹ * I_hat_prev) / (κ + (c * Δt)⁻¹)) * h2

/-- Closed-form left-edge outflow intensity for a right-to-left cell sweep (`μ < 0`). -/
noncomputable def scSweepLeftOutflow (c Δt μ κ Δx Q I_hat_prev I_right : ℝ) : ℝ :=
  scSweepRightOutflow c Δt (-μ) κ Δx Q I_hat_prev I_right

/-- Unfolding identity for `Papers.«arxiv-2103.02726».scSweepLeftOutflow`. -/
theorem scSweepLeftOutflow_def (c Δt μ κ Δx Q I_hat_prev I_right : ℝ) :
    scSweepLeftOutflow c Δt μ κ Δx Q I_hat_prev I_right =
      scSweepRightOutflow c Δt (-μ) κ Δx Q I_hat_prev I_right := rfl

/-- Explicit exponential formula for `scSweepLeftOutflow` in terms of `τ < 0`. -/
theorem scSweepLeftOutflow_eq (c Δt μ κ Δx Q I_hat_prev I_right : ℝ) :
    scSweepLeftOutflow c Δt μ κ Δx Q I_hat_prev I_right =
      I_right * Real.exp (scOpticalDepth c Δt μ κ Δx) +
        (1 - Real.exp (scOpticalDepth c Δt μ κ Δx)) *
          ((Q + (c * Δt)⁻¹ * I_hat_prev) / (κ + (c * Δt)⁻¹)) := by
  rw [scSweepLeftOutflow_def, scSweepRightOutflow_def, scOpticalDepth_neg_dir, neg_neg]

/-- Closed-form cell-average intensity for a right-to-left cell sweep (`μ < 0`). -/
noncomputable def scSweepLeftAvg (c Δt μ κ Δx Q I_hat_prev I_right : ℝ) : ℝ :=
  scSweepRightAvg c Δt (-μ) κ Δx Q I_hat_prev I_right

/-- Unfolding identity for `Papers.«arxiv-2103.02726».scSweepLeftAvg`. -/
theorem scSweepLeftAvg_def (c Δt μ κ Δx Q I_hat_prev I_right : ℝ) :
    scSweepLeftAvg c Δt μ κ Δx Q I_hat_prev I_right =
      scSweepRightAvg c Δt (-μ) κ Δx Q I_hat_prev I_right := rfl

/-- Auxiliary relation expression for `scSweepLeftAvg` at
`scWeight (scOpticalDepth c Δt μ κ Δx)`. -/
theorem scSweepLeftAvg_eq_aux {c Δt μ κ Δx Q I_hat_prev I_right : ℝ}
    (hτ : scOpticalDepth c Δt μ κ Δx ≠ 0) :
    scSweepLeftAvg c Δt μ κ Δx Q I_hat_prev I_right =
      scWeight (scOpticalDepth c Δt μ κ Δx) *
        scSweepLeftOutflow c Δt μ κ Δx Q I_hat_prev I_right +
        (1 - scWeight (scOpticalDepth c Δt μ κ Δx)) * I_right := by
  rw [scSweepLeftAvg_def, scSweepRightAvg_def, scSweepLeftOutflow_def, scOpticalDepth_neg_dir,
    scWeight_neg hτ]; ring

private lemma sweep_right_solve_alg {I_avg I_left I_right σ q μ Δx τ e : ℝ}
    (hμ : μ ≠ 0) (hσ : σ ≠ 0) (hτ : τ ≠ 0) (he1 : e - 1 ≠ 0) (he0 : e ≠ 0)
    (hτ_mul : τ * μ = σ * Δx) (hbal : σ * Δx * I_avg + μ * (I_right - I_left) = q * Δx)
    (haux : I_avg = (1 / τ - 1 / (e - 1)) * I_left + (1 - (1 / τ - 1 / (e - 1))) * I_right) :
    (1 + τ * (1 - (1 / τ - 1 / (e - 1)))) * I_right =
      (1 + τ * (1 - (1 / τ - 1 / (e - 1)))) * (I_left * e⁻¹ + (1 - e⁻¹) * (q / σ)) := by
  have hΔx_eq : Δx = τ * μ / σ := by field_simp [hσ]; rw [hτ_mul]; ring
  rw [haux] at hbal; rw [show σ * Δx = τ * μ from hτ_mul.symm, hΔx_eq] at hbal
  field_simp [hμ, hσ, hτ, he1, he0] at hbal ⊢; linear_combination e * hbal

private theorem satisfiesMBESCCell_iff_eq_scSweepRight_of_ne
    {c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right : ℝ}
    (hμ : μ ≠ 0) (hσ : κ + (c * Δt)⁻¹ ≠ 0) (hΔx : Δx ≠ 0) :
    SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right ↔
      I_avg = scSweepRightAvg c Δt μ κ Δx Q I_hat_prev I_left ∧
        I_right = scSweepRightOutflow c Δt μ κ Δx Q I_hat_prev I_left := by
  have hτ := scOpticalDepth_ne_zero hμ hσ hΔx
  have hexp_ne := exp_sub_one_ne_zero hτ
  have hexp_pos := Real.exp_ne_zero (scOpticalDepth c Δt μ κ Δx)
  have hτ_mul : scOpticalDepth c Δt μ κ Δx * μ = (κ + (c * Δt)⁻¹) * Δx := by
    rw [scOpticalDepth_def]; field_simp [hμ]
  constructor
  · rintro ⟨hbal, haux⟩
    rw [satisfiesSCBalance_iff, balance_eq_sigma_eff] at hbal
    rw [satisfiesSCAux_iff, scWeight_def] at haux
    have hcoeff :
        1 + scOpticalDepth c Δt μ κ Δx *
          (1 - (1 / scOpticalDepth c Δt μ κ Δx -
            1 / (Real.exp (scOpticalDepth c Δt μ κ Δx) - 1))) ≠ 0 := by
      rw [show 1 + scOpticalDepth c Δt μ κ Δx * (1 - (1 / scOpticalDepth c Δt μ κ Δx -
          1 / (Real.exp (scOpticalDepth c Δt μ κ Δx) - 1))) =
          scOpticalDepth c Δt μ κ Δx * Real.exp (scOpticalDepth c Δt μ κ Δx) /
            (Real.exp (scOpticalDepth c Δt μ κ Δx) - 1) by field_simp [hτ, hexp_ne]; ring]
      exact div_ne_zero (mul_ne_zero hτ hexp_pos) hexp_ne
    have hlin := sweep_right_solve_alg hμ hσ hτ hexp_ne hexp_pos hτ_mul hbal haux
    rw [← Real.exp_neg, ← scSweepRightOutflow_def] at hlin
    have hright := mul_left_cancel₀ hcoeff hlin
    rw [← scWeight_def] at haux
    exact ⟨by rw [haux, hright, scSweepRightAvg_def], hright⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, rfl⟩
    rw [satisfiesSCBalance_iff, balance_eq_sigma_eff, scSweepRightAvg_eq hτ,
      scSweepRightOutflow_def]
    simpa only [mul_comm (1 - Real.exp _) _] using
      exact_cell_balance_alg (I_left := I_left) hσ hτ hτ_mul

/-- Equivalence between `SatisfiesMBESCCell` and the closed-form right-sweep operators when
`c, Δt, μ, Δx > 0` and `κ ≥ 0`. -/
theorem satisfiesMBESCCell_iff_eq_scSweepRight_of_pos
    {c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right ↔
      I_avg = scSweepRightAvg c Δt μ κ Δx Q I_hat_prev I_left ∧
        I_right = scSweepRightOutflow c Δt μ κ Δx Q I_hat_prev I_left :=
  satisfiesMBESCCell_iff_eq_scSweepRight_of_ne hμ.ne' (by positivity) hΔx.ne'

/-- Existence and uniqueness of `(I_avg, I_right)` solving `SatisfiesMBESCCell` for given
`I_left` when `c, Δt, μ, Δx > 0` and `κ ≥ 0`. -/
theorem existsUnique_satisfiesMBESCCell_of_pos {c Δt μ κ Δx Q I_hat_prev I_left : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    ∃! p : ℝ × ℝ, SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev p.1 I_left p.2 :=
  ⟨⟨scSweepRightAvg c Δt μ κ Δx Q I_hat_prev I_left,
      scSweepRightOutflow c Δt μ κ Δx Q I_hat_prev I_left⟩,
    (satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt hμ hκ hΔx).mpr ⟨rfl, rfl⟩, fun _ hp ↦ by
      rcases (satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt hμ hκ hΔx).mp hp with ⟨h1, h2⟩
      exact Prod.ext h1 h2⟩

/-- The right-sweep operators satisfy `SatisfiesMBESCCell` for positive `c, Δt, μ, Δx` and
nonnegative `κ`. -/
theorem satisfiesMBESCCell_scSweepRight_of_pos {c Δt μ κ Δx Q I_hat_prev I_left : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev
      (scSweepRightAvg c Δt μ κ Δx Q I_hat_prev I_left) I_left
      (scSweepRightOutflow c Δt μ κ Δx Q I_hat_prev I_left) :=
  (satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt hμ hκ hΔx).mpr ⟨rfl, rfl⟩

/-- Nonnegativity preservation for `scSweepRightOutflow`. -/
theorem scSweepRightOutflow_nonneg {c Δt μ κ Δx Q I_hat_prev I_left : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx)
    (hQ : 0 ≤ Q) (hhat : 0 ≤ I_hat_prev) (hleft : 0 ≤ I_left) :
    0 ≤ scSweepRightOutflow c Δt μ κ Δx Q I_hat_prev I_left := by
  have h1 : 0 ≤ 1 - Real.exp (-scOpticalDepth c Δt μ κ Δx) :=
    sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (scOpticalDepth_pos hc hΔt hμ hκ hΔx).le))
  rw [scSweepRightOutflow_def]; positivity

/-- Nonnegativity preservation for `scSweepRightAvg`. -/
theorem scSweepRightAvg_nonneg {c Δt μ κ Δx Q I_hat_prev I_left : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx)
    (hQ : 0 ≤ Q) (hhat : 0 ≤ I_hat_prev) (hleft : 0 ≤ I_left) :
    0 ≤ scSweepRightAvg c Δt μ κ Δx Q I_hat_prev I_left := by
  have hw := scWeight_mem_Ioo (scOpticalDepth_pos hc hΔt hμ hκ hΔx).ne'
  have hout := scSweepRightOutflow_nonneg hc hΔt hμ hκ hΔx hQ hhat hleft
  rw [scSweepRightAvg_def]
  exact add_nonneg (mul_nonneg hw.1.le hleft) (mul_nonneg (sub_nonneg.mpr hw.2.le) hout)

/-- Equivalence between `SatisfiesMBESCCell` and the closed-form left-sweep operators when
`c, Δt, Δx > 0`, `κ ≥ 0`, and `μ < 0`. -/
theorem satisfiesMBESCCell_iff_eq_scSweepLeft_of_neg
    {c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right ↔
      I_avg = scSweepLeftAvg c Δt μ κ Δx Q I_hat_prev I_right ∧
        I_left = scSweepLeftOutflow c Δt μ κ Δx Q I_hat_prev I_right := by
  rw [satisfiesMBESCCell_swap_dir (scOpticalDepth_neg hc hΔt hμ hκ hΔx).ne,
    satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt (neg_pos.mpr hμ) hκ hΔx,
    scSweepLeftAvg_def, scSweepLeftOutflow_def]

/-- Existence and uniqueness of `(I_avg, I_left)` solving `SatisfiesMBESCCell` for given
`I_right` when `c, Δt, Δx > 0`, `κ ≥ 0`, and `μ < 0`. -/
theorem existsUnique_satisfiesMBESCCell_of_neg {c Δt μ κ Δx Q I_hat_prev I_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    ∃! p : ℝ × ℝ, SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev p.1 p.2 I_right :=
  ⟨⟨scSweepLeftAvg c Δt μ κ Δx Q I_hat_prev I_right,
      scSweepLeftOutflow c Δt μ κ Δx Q I_hat_prev I_right⟩,
    (satisfiesMBESCCell_iff_eq_scSweepLeft_of_neg hc hΔt hμ hκ hΔx).mpr ⟨rfl, rfl⟩, fun _ hp ↦ by
      rcases (satisfiesMBESCCell_iff_eq_scSweepLeft_of_neg hc hΔt hμ hκ hΔx).mp hp with ⟨h1, h2⟩
      exact Prod.ext h1 h2⟩

/-- The left-sweep operators satisfy `SatisfiesMBESCCell` for `c, Δt, Δx > 0`, `κ ≥ 0`, and
`μ < 0`. -/
theorem satisfiesMBESCCell_scSweepLeft_of_neg {c Δt μ κ Δx Q I_hat_prev I_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev
      (scSweepLeftAvg c Δt μ κ Δx Q I_hat_prev I_right)
      (scSweepLeftOutflow c Δt μ κ Δx Q I_hat_prev I_right) I_right :=
  (satisfiesMBESCCell_iff_eq_scSweepLeft_of_neg hc hΔt hμ hκ hΔx).mpr ⟨rfl, rfl⟩

/-- Nonnegativity preservation for `scSweepLeftOutflow`. -/
theorem scSweepLeftOutflow_nonneg {c Δt μ κ Δx Q I_hat_prev I_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : 0 ≤ κ) (hΔx : 0 < Δx)
    (hQ : 0 ≤ Q) (hhat : 0 ≤ I_hat_prev) (hright : 0 ≤ I_right) :
    0 ≤ scSweepLeftOutflow c Δt μ κ Δx Q I_hat_prev I_right :=
  scSweepRightOutflow_nonneg hc hΔt (neg_pos.mpr hμ) hκ hΔx hQ hhat hright

/-- Nonnegativity preservation for `scSweepLeftAvg`. -/
theorem scSweepLeftAvg_nonneg {c Δt μ κ Δx Q I_hat_prev I_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : 0 ≤ κ) (hΔx : 0 < Δx)
    (hQ : 0 ≤ Q) (hhat : 0 ≤ I_hat_prev) (hright : 0 ≤ I_right) :
    0 ≤ scSweepLeftAvg c Δt μ κ Δx Q I_hat_prev I_right :=
  scSweepRightAvg_nonneg hc hΔt (neg_pos.mpr hμ) hκ hΔx hQ hhat hright

/-! ### Single-Cell Perturbation Stability Bounds -/

private lemma inv_mul_div_sigma_eff {c Δt κ : ℝ} (hcΔt : c * Δt ≠ 0) (hσ : κ + (c * Δt)⁻¹ ≠ 0) :
    (c * Δt)⁻¹ / (κ + (c * Δt)⁻¹) = 1 / (1 + c * Δt * κ) := by
  have hc := left_ne_zero_of_mul hcΔt; have hΔt := right_ne_zero_of_mul hcΔt
  have h1 : 1 + c * Δt * κ ≠ 0 := by
    intro hzero; apply hσ
    calc κ + (c * Δt)⁻¹ = (1 + c * Δt * κ) / (c * Δt) := by field_simp [hc, hΔt]; ring
      _ = 0 := by rw [hzero, zero_div]
  rw [show κ + (c * Δt)⁻¹ = (1 + c * Δt * κ) / (c * Δt) by field_simp [hc, hΔt]; ring]
  field_simp [hc, hΔt, h1]

private lemma abs_lin_comb_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * x + b * y| ≤ a * |x| + b * |y| := by
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma convex_comb_le_max {w a b : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    (1 - w) * a + w * b ≤ max a b := by
  linarith [mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr hw₁),
    mul_le_mul_of_nonneg_left (le_max_right a b) hw₀]

private lemma one_sub_exp_neg_bounds {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ 1 - Real.exp (-τ) ∧ 1 - Real.exp (-τ) ≤ 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ.le)),
    sub_le_self 1 (Real.exp_pos (-τ)).le⟩

private lemma avg_coeff_bounds {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ (1 - scWeight τ) * (1 - Real.exp (-τ)) ∧
      (1 - scWeight τ) * (1 - Real.exp (-τ)) ≤ 1 := by
  have hw := scWeight_mem_Ioo hτ.ne'; have he := one_sub_exp_neg_bounds hτ
  exact ⟨mul_nonneg (sub_nonneg.mpr hw.2.le) he.1,
    (mul_le_mul (sub_le_self 1 hw.1.le) he.2 he.1 zero_le_one).trans_eq (one_mul 1)⟩

/-- Single-cell outflow perturbation bound for `scSweepRightOutflow` (`μ > 0`). -/
theorem abs_scSweepRightOutflow_sub_le
    {c Δt μ κ Δx Q I_hat_prev I'_hat_prev I_left I'_left : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    |scSweepRightOutflow c Δt μ κ Δx Q I_hat_prev I_left -
        scSweepRightOutflow c Δt μ κ Δx Q I'_hat_prev I'_left| ≤
      |I_left - I'_left| * Real.exp (-scOpticalDepth c Δt μ κ Δx) +
        (1 - Real.exp (-scOpticalDepth c Δt μ κ Δx)) * (1 / (1 + c * Δt * κ)) *
          |I_hat_prev - I'_hat_prev| := by
  set τ := scOpticalDepth c Δt μ κ Δx
  have h1e := (one_sub_exp_neg_bounds (scOpticalDepth_pos hc hΔt hμ hκ hΔx)).1
  have hθ : 0 ≤ 1 / (1 + c * Δt * κ) := by positivity
  have hdiv := inv_mul_div_sigma_eff (mul_pos hc hΔt).ne' (by positivity : κ + (c * Δt)⁻¹ ≠ 0)
  have hdiff :
      scSweepRightOutflow c Δt μ κ Δx Q I_hat_prev I_left -
          scSweepRightOutflow c Δt μ κ Δx Q I'_hat_prev I'_left =
        Real.exp (-τ) * (I_left - I'_left) +
          ((1 - Real.exp (-τ)) * ((c * Δt)⁻¹ / (κ + (c * Δt)⁻¹))) * (I_hat_prev - I'_hat_prev) := by
    rw [scSweepRightOutflow_def, scSweepRightOutflow_def]; ring
  rw [hdiff, hdiv]
  simpa only [mul_comm (Real.exp (-τ)) _, mul_assoc] using
    abs_lin_comb_le (Real.exp_pos (-τ)).le (mul_nonneg h1e hθ)

/-- Max-form single-cell outflow perturbation bound for `scSweepRightOutflow` (`μ > 0`). -/
theorem abs_scSweepRightOutflow_sub_le_max
    {c Δt μ κ Δx Q I_hat_prev I'_hat_prev I_left I'_left : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    |scSweepRightOutflow c Δt μ κ Δx Q I_hat_prev I_left -
        scSweepRightOutflow c Δt μ κ Δx Q I'_hat_prev I'_left| ≤
      max |I_left - I'_left| ((1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev|) := by
  set τ := scOpticalDepth c Δt μ κ Δx
  have he := one_sub_exp_neg_bounds (scOpticalDepth_pos hc hΔt hμ hκ hΔx)
  have h1 := abs_scSweepRightOutflow_sub_le (Q := Q) (I_hat_prev := I_hat_prev)
    (I'_hat_prev := I'_hat_prev) (I_left := I_left) (I'_left := I'_left) hc hΔt hμ hκ hΔx
  have h2 := convex_comb_le_max (a := |I_left - I'_left|)
    (b := (1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev|) he.1 he.2
  linarith [show (1 - (1 - Real.exp (-τ))) * |I_left - I'_left| =
    |I_left - I'_left| * Real.exp (-τ) by ring,
    show (1 - Real.exp (-τ)) * ((1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev|) =
    (1 - Real.exp (-τ)) * (1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev| by ring]

/-- Single-cell cell-average perturbation bound for `scSweepRightAvg` (`μ > 0`). -/
theorem abs_scSweepRightAvg_sub_le
    {c Δt μ κ Δx Q I_hat_prev I'_hat_prev I_left I'_left : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    |scSweepRightAvg c Δt μ κ Δx Q I_hat_prev I_left -
        scSweepRightAvg c Δt μ κ Δx Q I'_hat_prev I'_left| ≤
      (1 - (1 - scWeight (scOpticalDepth c Δt μ κ Δx)) *
          (1 - Real.exp (-scOpticalDepth c Δt μ κ Δx))) * |I_left - I'_left| +
        (1 - scWeight (scOpticalDepth c Δt μ κ Δx)) *
          (1 - Real.exp (-scOpticalDepth c Δt μ κ Δx)) *
          (1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev| := by
  set τ := scOpticalDepth c Δt μ κ Δx
  have hp := avg_coeff_bounds (scOpticalDepth_pos hc hΔt hμ hκ hΔx)
  have hθ : 0 ≤ 1 / (1 + c * Δt * κ) := by positivity
  have hdiv := inv_mul_div_sigma_eff (mul_pos hc hΔt).ne' (by positivity : κ + (c * Δt)⁻¹ ≠ 0)
  have hdiff :
      scSweepRightAvg c Δt μ κ Δx Q I_hat_prev I_left -
          scSweepRightAvg c Δt μ κ Δx Q I'_hat_prev I'_left =
        (1 - (1 - scWeight τ) * (1 - Real.exp (-τ))) * (I_left - I'_left) +
          ((1 - scWeight τ) * (1 - Real.exp (-τ)) * ((c * Δt)⁻¹ / (κ + (c * Δt)⁻¹))) *
            (I_hat_prev - I'_hat_prev) := by
    rw [scSweepRightAvg_def, scSweepRightAvg_def, scSweepRightOutflow_def, scSweepRightOutflow_def]
    ring
  rw [hdiff, hdiv]
  simpa only [mul_assoc] using abs_lin_comb_le (sub_nonneg.mpr hp.2) (mul_nonneg hp.1 hθ)

/-- Max-form single-cell cell-average perturbation bound for `scSweepRightAvg` (`μ > 0`). -/
theorem abs_scSweepRightAvg_sub_le_max
    {c Δt μ κ Δx Q I_hat_prev I'_hat_prev I_left I'_left : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    |scSweepRightAvg c Δt μ κ Δx Q I_hat_prev I_left -
        scSweepRightAvg c Δt μ κ Δx Q I'_hat_prev I'_left| ≤
      max |I_left - I'_left| ((1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev|) := by
  set τ := scOpticalDepth c Δt μ κ Δx
  have hp := avg_coeff_bounds (scOpticalDepth_pos hc hΔt hμ hκ hΔx)
  have h1 := abs_scSweepRightAvg_sub_le (Q := Q) (I_hat_prev := I_hat_prev)
    (I'_hat_prev := I'_hat_prev) (I_left := I_left) (I'_left := I'_left) hc hΔt hμ hκ hΔx
  have h2 := convex_comb_le_max (a := |I_left - I'_left|)
    (b := (1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev|) hp.1 hp.2
  linarith [show (1 - scWeight τ) * (1 - Real.exp (-τ)) *
    ((1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev|) =
    (1 - scWeight τ) * (1 - Real.exp (-τ)) * (1 / (1 + c * Δt * κ)) *
      |I_hat_prev - I'_hat_prev| by ring]

/-- Single-cell outflow perturbation bound for arbitrary solutions of
`SatisfiesMBESCCell` (`μ > 0`). -/
theorem abs_right_sub_le_of_satisfiesMBESCCell
    {c Δt μ κ Δx Q I_hat_prev I'_hat_prev I_avg I'_avg I_left I'_left I_right I'_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx)
    (h1 : SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right)
    (h2 : SatisfiesMBESCCell c Δt μ κ Δx Q I'_hat_prev I'_avg I'_left I'_right) :
    |I_right - I'_right| ≤
      |I_left - I'_left| * Real.exp (-scOpticalDepth c Δt μ κ Δx) +
        (1 - Real.exp (-scOpticalDepth c Δt μ κ Δx)) * (1 / (1 + c * Δt * κ)) *
          |I_hat_prev - I'_hat_prev| := by
  rw [((satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt hμ hκ hΔx).mp h1).2,
    ((satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt hμ hκ hΔx).mp h2).2]
  exact abs_scSweepRightOutflow_sub_le hc hΔt hμ hκ hΔx

/-- Single-cell cell-average perturbation bound for arbitrary solutions of `SatisfiesMBESCCell`
(`μ > 0`). -/
theorem abs_avg_sub_le_of_satisfiesMBESCCell
    {c Δt μ κ Δx Q I_hat_prev I'_hat_prev I_avg I'_avg I_left I'_left I_right I'_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx)
    (h1 : SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right)
    (h2 : SatisfiesMBESCCell c Δt μ κ Δx Q I'_hat_prev I'_avg I'_left I'_right) :
    |I_avg - I'_avg| ≤
      (1 - (1 - scWeight (scOpticalDepth c Δt μ κ Δx)) *
          (1 - Real.exp (-scOpticalDepth c Δt μ κ Δx))) * |I_left - I'_left| +
        (1 - scWeight (scOpticalDepth c Δt μ κ Δx)) *
          (1 - Real.exp (-scOpticalDepth c Δt μ κ Δx)) *
          (1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev| := by
  rw [((satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt hμ hκ hΔx).mp h1).1,
    ((satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt hμ hκ hΔx).mp h2).1]
  exact abs_scSweepRightAvg_sub_le hc hΔt hμ hκ hΔx

/-- Max-form cell-average perturbation bound for arbitrary solutions of `SatisfiesMBESCCell`
(`μ > 0`). -/
theorem abs_avg_sub_le_max_of_satisfiesMBESCCell
    {c Δt μ κ Δx Q I_hat_prev I'_hat_prev I_avg I'_avg I_left I'_left I_right I'_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hΔx : 0 < Δx)
    (h1 : SatisfiesMBESCCell c Δt μ κ Δx Q I_hat_prev I_avg I_left I_right)
    (h2 : SatisfiesMBESCCell c Δt μ κ Δx Q I'_hat_prev I'_avg I'_left I'_right) :
    |I_avg - I'_avg| ≤
      max |I_left - I'_left| ((1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev|) := by
  rw [((satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt hμ hκ hΔx).mp h1).1,
    ((satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt hμ hκ hΔx).mp h2).1]
  exact abs_scSweepRightAvg_sub_le_max hc hΔt hμ hκ hΔx

/-- Single-cell outflow perturbation bound for `scSweepLeftOutflow` (`μ < 0`). -/
theorem abs_scSweepLeftOutflow_sub_le
    {c Δt μ κ Δx Q I_hat_prev I'_hat_prev I_right I'_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    |scSweepLeftOutflow c Δt μ κ Δx Q I_hat_prev I_right -
        scSweepLeftOutflow c Δt μ κ Δx Q I'_hat_prev I'_right| ≤
      |I_right - I'_right| * Real.exp (scOpticalDepth c Δt μ κ Δx) +
        (1 - Real.exp (scOpticalDepth c Δt μ κ Δx)) * (1 / (1 + c * Δt * κ)) *
          |I_hat_prev - I'_hat_prev| := by
  simpa only [scSweepLeftOutflow_def, scOpticalDepth_neg_dir, neg_neg] using
    abs_scSweepRightOutflow_sub_le (Q := Q) (I_hat_prev := I_hat_prev)
      (I'_hat_prev := I'_hat_prev) (I_left := I_right) (I'_left := I'_right)
      hc hΔt (neg_pos.mpr hμ) hκ hΔx

/-- Max-form single-cell perturbation bound for `scSweepLeftOutflow` (`μ < 0`). -/
theorem abs_scSweepLeftOutflow_sub_le_max
    {c Δt μ κ Δx Q I_hat_prev I'_hat_prev I_right I'_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    |scSweepLeftOutflow c Δt μ κ Δx Q I_hat_prev I_right -
        scSweepLeftOutflow c Δt μ κ Δx Q I'_hat_prev I'_right| ≤
      max |I_right - I'_right| ((1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev|) :=
  abs_scSweepRightOutflow_sub_le_max hc hΔt (neg_pos.mpr hμ) hκ hΔx

/-- Max-form single-cell perturbation bound for `scSweepLeftAvg` (`μ < 0`). -/
theorem abs_scSweepLeftAvg_sub_le_max
    {c Δt μ κ Δx Q I_hat_prev I'_hat_prev I_right I'_right : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : 0 ≤ κ) (hΔx : 0 < Δx) :
    |scSweepLeftAvg c Δt μ κ Δx Q I_hat_prev I_right -
        scSweepLeftAvg c Δt μ κ Δx Q I'_hat_prev I'_right| ≤
      max |I_right - I'_right| ((1 / (1 + c * Δt * κ)) * |I_hat_prev - I'_hat_prev|) :=
  abs_scSweepRightAvg_sub_le_max hc hΔt (neg_pos.mpr hμ) hκ hΔx

/-! ### Recursive Slab Sweeps, Full-Slab `ℓ∞` Contraction, and Global Particle Balance -/

/-- Recursive edge-flux sweep across a `J`-cell slab in the forward (`μ > 0`) direction,
starting from left boundary inflow `I_in` at step `0`. -/
noncomputable def scSlabSweepRightEdge {J : ℕ} (c Δt μ : ℝ)
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ) : ℕ → ℝ
  | 0 => I_in
  | k + 1 =>
      if hk : k < J then
        scSweepRightOutflow c Δt μ (κ ⟨k, hk⟩) (Δx ⟨k, hk⟩) (Q ⟨k, hk⟩) (I_hat_prev ⟨k, hk⟩)
          (scSlabSweepRightEdge c Δt μ κ Δx Q I_hat_prev I_in k)
      else 0

/-- Forward (`μ > 0`) recursive `J`-cell MBE-SC slab sweep returning `(I_avg, I_edge)` indexed by
`Fin J` and `Fin (J + 1)` with left boundary inflow `I_edge 0 = I_in`. -/
noncomputable def scSlabSweepRight {J : ℕ} (c Δt μ : ℝ)
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ) : (Fin J → ℝ) × (Fin (J + 1) → ℝ) :=
  let I_edge : Fin (J + 1) → ℝ := fun k ↦
    scSlabSweepRightEdge c Δt μ κ Δx Q I_hat_prev I_in k.1
  (fun j ↦ scSweepRightAvg c Δt μ (κ j) (Δx j) (Q j) (I_hat_prev j) (I_edge j.castSucc), I_edge)

/-- Unfolding identity for `Papers.«arxiv-2103.02726».scSlabSweepRight`. -/
theorem scSlabSweepRight_def {J : ℕ} (c Δt μ : ℝ)
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ) :
    scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in =
      (fun j ↦ scSweepRightAvg c Δt μ (κ j) (Δx j) (Q j) (I_hat_prev j)
        (scSlabSweepRightEdge c Δt μ κ Δx Q I_hat_prev I_in j.castSucc.1),
      fun k ↦ scSlabSweepRightEdge c Δt μ κ Δx Q I_hat_prev I_in k.1) := rfl

/-- Left boundary value of `scSlabSweepRight` at edge `0`. -/
@[simp, grind =]
theorem scSlabSweepRight_edge_zero {J : ℕ} (c Δt μ : ℝ)
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ) :
    (scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).2 0 = I_in := rfl

/-- Cell-by-cell recurrence for the right-edge flux of `scSlabSweepRight`. -/
theorem scSlabSweepRight_edge_succ {J : ℕ} (c Δt μ : ℝ)
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ) (j : Fin J) :
    (scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).2 j.succ =
      scSweepRightOutflow c Δt μ (κ j) (Δx j) (Q j) (I_hat_prev j)
        ((scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).2 j.castSucc) := by
  simp only [scSlabSweepRight_def, Fin.val_succ, Fin.val_castSucc]
  rw [scSlabSweepRightEdge, dite_eq_left_of_eq_true (eq_true j.isLt)]

/-- Cell-average evaluation for `scSlabSweepRight`. -/
theorem scSlabSweepRight_avg {J : ℕ} (c Δt μ : ℝ)
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ) (j : Fin J) :
    (scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).1 j =
      scSweepRightAvg c Δt μ (κ j) (Δx j) (Q j) (I_hat_prev j)
        ((scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).2 j.castSucc) := rfl

/-- Every cell of `scSlabSweepRight` satisfies `SatisfiesMBESCCell` when `c, Δt, μ > 0`,
`κ ≥ 0`, and `Δx > 0`. -/
theorem satisfiesMBESCCell_scSlabSweepRight {J : ℕ} {c Δt μ : ℝ}
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ)
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : ∀ j, 0 ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    (j : Fin J) :
    SatisfiesMBESCCell c Δt μ (κ j) (Δx j) (Q j) (I_hat_prev j)
      ((scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).1 j)
      ((scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).2 j.castSucc)
      ((scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).2 j.succ) := by
  rw [scSlabSweepRight_avg, scSlabSweepRight_edge_succ]
  exact satisfiesMBESCCell_scSweepRight_of_pos hc hΔt hμ (hκ j) (hΔx j)

/-- Uniqueness of the full-slab forward solution. -/
theorem eq_scSlabSweepRight_of_satisfiesMBESCCell {J : ℕ} {c Δt μ : ℝ}
    {κ Δx Q I_hat_prev : Fin J → ℝ} {I_in : ℝ} {I_avg : Fin J → ℝ} {I_edge : Fin (J + 1) → ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : ∀ j, 0 ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    (hin : I_edge 0 = I_in)
    (hcell : ∀ j : Fin J, SatisfiesMBESCCell c Δt μ (κ j) (Δx j) (Q j) (I_hat_prev j)
      (I_avg j) (I_edge j.castSucc) (I_edge j.succ)) :
    (I_avg, I_edge) = scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in := by
  have hedge : ∀ k : Fin (J + 1),
      I_edge k = (scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).2 k := by
    intro k
    induction k using Fin.induction with
    | zero => rw [hin, scSlabSweepRight_edge_zero]
    | succ j ih =>
      rw [((satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt hμ (hκ j) (hΔx j)).mp
        (hcell j)).2, ih, scSlabSweepRight_edge_succ]
  refine Prod.ext (funext fun j ↦ ?_) (funext hedge)
  dsimp only
  rw [((satisfiesMBESCCell_iff_eq_scSweepRight_of_pos hc hΔt hμ (hκ j) (hΔx j)).mp
    (hcell j)).1, hedge j.castSucc, scSlabSweepRight_avg]

/-- Nonnegativity preservation across the entire slab for `scSlabSweepRight` (`μ > 0`). -/
theorem scSlabSweepRight_nonneg {J : ℕ} {c Δt μ : ℝ}
    {κ Δx Q I_hat_prev : Fin J → ℝ} {I_in : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : ∀ j, 0 ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    (hQ : ∀ j, 0 ≤ Q j) (hhat : ∀ j, 0 ≤ I_hat_prev j) (hin : 0 ≤ I_in) :
    (∀ j : Fin J, 0 ≤ (scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).1 j) ∧
      (∀ k : Fin (J + 1), 0 ≤ (scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).2 k) := by
  have hedge : ∀ k : Fin (J + 1),
      0 ≤ (scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).2 k := by
    intro k
    induction k using Fin.induction with
    | zero => rwa [scSlabSweepRight_edge_zero]
    | succ j ih =>
      rw [scSlabSweepRight_edge_succ]
      exact scSweepRightOutflow_nonneg hc hΔt hμ (hκ j) (hΔx j) (hQ j) (hhat j) ih
  refine ⟨fun j ↦ ?_, hedge⟩
  rw [scSlabSweepRight_avg]
  exact scSweepRightAvg_nonneg hc hΔt hμ (hκ j) (hΔx j) (hQ j) (hhat j) (hedge j.castSucc)

/-- Backward (`μ < 0`) recursive `J`-cell MBE-SC slab sweep returning `(I_avg, I_edge)` indexed by
`Fin J` and `Fin (J + 1)` with right boundary inflow `I_edge (Fin.last J) = I_in`. -/
noncomputable def scSlabSweepLeft {J : ℕ} (c Δt μ : ℝ)
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ) : (Fin J → ℝ) × (Fin (J + 1) → ℝ) :=
  let fwd := scSlabSweepRight c Δt (-μ) (κ ∘ Fin.rev) (Δx ∘ Fin.rev) (Q ∘ Fin.rev)
    (I_hat_prev ∘ Fin.rev) I_in
  (fun j ↦ fwd.1 (Fin.rev j), fun k ↦ fwd.2 (Fin.rev k))

/-- Unfolding identity for `Papers.«arxiv-2103.02726».scSlabSweepLeft`. -/
theorem scSlabSweepLeft_def {J : ℕ} (c Δt μ : ℝ)
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ) :
    scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in =
      (fun j ↦ (scSlabSweepRight c Δt (-μ) (κ ∘ Fin.rev) (Δx ∘ Fin.rev) (Q ∘ Fin.rev)
        (I_hat_prev ∘ Fin.rev) I_in).1 (Fin.rev j),
      fun k ↦ (scSlabSweepRight c Δt (-μ) (κ ∘ Fin.rev) (Δx ∘ Fin.rev) (Q ∘ Fin.rev)
        (I_hat_prev ∘ Fin.rev) I_in).2 (Fin.rev k)) := rfl

/-- Right boundary value of `scSlabSweepLeft` at edge `Fin.last J`. -/
@[simp, grind =]
theorem scSlabSweepLeft_edge_last {J : ℕ} (c Δt μ : ℝ)
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ) :
    (scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).2 (Fin.last J) = I_in := by
  rw [scSlabSweepLeft_def]; simp

/-- Cell-by-cell backward recurrence for the left-edge flux of `scSlabSweepLeft`. -/
theorem scSlabSweepLeft_edge_castSucc {J : ℕ} (c Δt μ : ℝ)
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ) (j : Fin J) :
    (scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).2 j.castSucc =
      scSweepLeftOutflow c Δt μ (κ j) (Δx j) (Q j) (I_hat_prev j)
        ((scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).2 j.succ) := by
  rw [scSlabSweepLeft_def]; dsimp only
  rw [Fin.rev_castSucc, scSlabSweepRight_edge_succ, scSweepLeftOutflow_def]
  simp [Fin.rev_succ]

/-- Cell-average evaluation for `scSlabSweepLeft`. -/
theorem scSlabSweepLeft_avg {J : ℕ} (c Δt μ : ℝ)
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ) (j : Fin J) :
    (scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).1 j =
      scSweepLeftAvg c Δt μ (κ j) (Δx j) (Q j) (I_hat_prev j)
        ((scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).2 j.succ) := by
  rw [scSlabSweepLeft_def]; dsimp only
  rw [scSweepLeftAvg_def, scSlabSweepRight_avg]; simp [Fin.rev_succ]

/-- Every cell of `scSlabSweepLeft` satisfies `SatisfiesMBESCCell` when `c, Δt > 0`, `μ < 0`,
`κ ≥ 0`, and `Δx > 0`. -/
theorem satisfiesMBESCCell_scSlabSweepLeft {J : ℕ} {c Δt μ : ℝ}
    (κ Δx Q I_hat_prev : Fin J → ℝ) (I_in : ℝ)
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : ∀ j, 0 ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    (j : Fin J) :
    SatisfiesMBESCCell c Δt μ (κ j) (Δx j) (Q j) (I_hat_prev j)
      ((scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).1 j)
      ((scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).2 j.castSucc)
      ((scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).2 j.succ) := by
  rw [scSlabSweepLeft_avg, scSlabSweepLeft_edge_castSucc]
  exact satisfiesMBESCCell_scSweepLeft_of_neg hc hΔt hμ (hκ j) (hΔx j)

/-- Uniqueness of the full-slab backward solution. -/
theorem eq_scSlabSweepLeft_of_satisfiesMBESCCell {J : ℕ} {c Δt μ : ℝ}
    {κ Δx Q I_hat_prev : Fin J → ℝ} {I_in : ℝ} {I_avg : Fin J → ℝ} {I_edge : Fin (J + 1) → ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : ∀ j, 0 ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    (hin : I_edge (Fin.last J) = I_in)
    (hcell : ∀ j : Fin J, SatisfiesMBESCCell c Δt μ (κ j) (Δx j) (Q j) (I_hat_prev j)
      (I_avg j) (I_edge j.castSucc) (I_edge j.succ)) :
    (I_avg, I_edge) = scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in := by
  have hrev :
      (I_avg ∘ Fin.rev, I_edge ∘ Fin.rev) =
        scSlabSweepRight c Δt (-μ) (κ ∘ Fin.rev) (Δx ∘ Fin.rev) (Q ∘ Fin.rev)
          (I_hat_prev ∘ Fin.rev) I_in := by
    refine eq_scSlabSweepRight_of_satisfiesMBESCCell hc hΔt (neg_pos.mpr hμ)
      (fun j ↦ hκ (Fin.rev j)) (fun j ↦ hΔx (Fin.rev j)) (by simpa using hin) fun j ↦ ?_
    have hrev_cell := hcell (Fin.rev j)
    rw [satisfiesMBESCCell_swap_dir (scOpticalDepth_neg hc hΔt hμ (hκ _) (hΔx _)).ne] at hrev_cell
    simpa [Fin.rev_castSucc, Fin.rev_succ] using hrev_cell
  refine Prod.ext ?_ ?_
  · ext j; simpa [scSlabSweepLeft_def] using congrFun (congrArg Prod.fst hrev) (Fin.rev j)
  · ext k; simpa [scSlabSweepLeft_def] using congrFun (congrArg Prod.snd hrev) (Fin.rev k)

/-- Nonnegativity preservation across the entire slab for `scSlabSweepLeft` (`μ < 0`). -/
theorem scSlabSweepLeft_nonneg {J : ℕ} {c Δt μ : ℝ}
    {κ Δx Q I_hat_prev : Fin J → ℝ} {I_in : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : ∀ j, 0 ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    (hQ : ∀ j, 0 ≤ Q j) (hhat : ∀ j, 0 ≤ I_hat_prev j) (hin : 0 ≤ I_in) :
    (∀ j : Fin J, 0 ≤ (scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).1 j) ∧
      (∀ k : Fin (J + 1), 0 ≤ (scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).2 k) := by
  have h := scSlabSweepRight_nonneg hc hΔt (neg_pos.mpr hμ)
    (fun j ↦ hκ (Fin.rev j)) (fun j ↦ hΔx (Fin.rev j)) (fun j ↦ hQ (Fin.rev j))
    (fun j ↦ hhat (Fin.rev j)) hin
  exact ⟨fun j ↦ h.1 (Fin.rev j), fun k ↦ h.2 (Fin.rev k)⟩

private lemma theta_mul_abs_le {c Δt κ_min κ_j a b : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ_min : 0 ≤ κ_min) (hκ_le : κ_min ≤ κ_j) (ha : |a| ≤ b) :
    (1 / (1 + c * Δt * κ_j)) * |a| ≤ (1 / (1 + c * Δt * κ_min)) * b := by
  have hden_pos : 0 < 1 + c * Δt * κ_min := by positivity
  have hden_le : 1 + c * Δt * κ_min ≤ 1 + c * Δt * κ_j := by
    linarith [mul_le_mul_of_nonneg_left hκ_le (mul_pos hc hΔt).le]
  exact mul_le_mul (one_div_le_one_div_of_le hden_pos hden_le) ha
    (abs_nonneg a) (div_nonneg zero_le_one hden_pos.le)

/-- General full-slab `ℓ∞` perturbation bound for `scSlabSweepRight` (`μ > 0`). -/
theorem scSlabSweepRight_perturbation_bound {J : ℕ} {c Δt μ κ_min : ℝ}
    {κ Δx Q I_hat I'_hat : Fin J → ℝ} {I_in I'_in ε_in ε_prev : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ_min : 0 ≤ κ_min)
    (hκ : ∀ j, κ_min ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    (hε_in : |I_in - I'_in| ≤ ε_in) (hε_prev : ∀ j, |I_hat j - I'_hat j| ≤ ε_prev) :
    (∀ k : Fin (J + 1),
      |(scSlabSweepRight c Δt μ κ Δx Q I_hat I_in).2 k -
          (scSlabSweepRight c Δt μ κ Δx Q I'_hat I'_in).2 k| ≤
        max ε_in ((1 / (1 + c * Δt * κ_min)) * ε_prev)) ∧
    (∀ j : Fin J,
      |(scSlabSweepRight c Δt μ κ Δx Q I_hat I_in).1 j -
          (scSlabSweepRight c Δt μ κ Δx Q I'_hat I'_in).1 j| ≤
        max ε_in ((1 / (1 + c * Δt * κ_min)) * ε_prev)) := by
  have hedge : ∀ k : Fin (J + 1),
      |(scSlabSweepRight c Δt μ κ Δx Q I_hat I_in).2 k -
          (scSlabSweepRight c Δt μ κ Δx Q I'_hat I'_in).2 k| ≤
        max ε_in ((1 / (1 + c * Δt * κ_min)) * ε_prev) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      rw [scSlabSweepRight_edge_zero, scSlabSweepRight_edge_zero]
      exact hε_in.trans (le_max_left _ _)
    | succ j ih =>
      rw [scSlabSweepRight_edge_succ, scSlabSweepRight_edge_succ]
      have hcell := abs_scSweepRightOutflow_sub_le_max (Q := Q j)
        (I_hat_prev := I_hat j) (I'_hat_prev := I'_hat j)
        (I_left := (scSlabSweepRight c Δt μ κ Δx Q I_hat I_in).2 j.castSucc)
        (I'_left := (scSlabSweepRight c Δt μ κ Δx Q I'_hat I'_in).2 j.castSucc)
        hc hΔt hμ (hκ_min.trans (hκ j)) (hΔx j)
      exact hcell.trans (max_le ih ((theta_mul_abs_le hc hΔt hκ_min (hκ j) (hε_prev j)).trans
        (le_max_right _ _)))
  refine ⟨hedge, fun j ↦ ?_⟩
  rw [scSlabSweepRight_avg, scSlabSweepRight_avg]
  have hcell := abs_scSweepRightAvg_sub_le_max (Q := Q j)
    (I_hat_prev := I_hat j) (I'_hat_prev := I'_hat j)
    (I_left := (scSlabSweepRight c Δt μ κ Δx Q I_hat I_in).2 j.castSucc)
    (I'_left := (scSlabSweepRight c Δt μ κ Δx Q I'_hat I'_in).2 j.castSucc)
    hc hΔt hμ (hκ_min.trans (hκ j)) (hΔx j)
  exact hcell.trans (max_le (hedge j.castSucc)
    ((theta_mul_abs_le hc hΔt hκ_min (hκ j) (hε_prev j)).trans (le_max_right _ _)))

/-- Full-slab `ℓ∞` contraction bound for `scSlabSweepRight` (`μ > 0`) under identical boundary
inflow `I_in` and source `Q`. -/
theorem scSlabSweepRight_contraction {J : ℕ} {c Δt μ κ_min : ℝ}
    {κ Δx Q I_hat I'_hat : Fin J → ℝ} {I_in ε_prev : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ_min : 0 ≤ κ_min)
    (hκ : ∀ j, κ_min ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    (hε0 : 0 ≤ ε_prev) (hε_prev : ∀ j, |I_hat j - I'_hat j| ≤ ε_prev) :
    (∀ j : Fin J,
      |(scSlabSweepRight c Δt μ κ Δx Q I_hat I_in).1 j -
          (scSlabSweepRight c Δt μ κ Δx Q I'_hat I_in).1 j| ≤
        (1 / (1 + c * Δt * κ_min)) * ε_prev) ∧
    (∀ k : Fin (J + 1),
      |(scSlabSweepRight c Δt μ κ Δx Q I_hat I_in).2 k -
          (scSlabSweepRight c Δt μ κ Δx Q I'_hat I_in).2 k| ≤
        (1 / (1 + c * Δt * κ_min)) * ε_prev) := by
  have h := scSlabSweepRight_perturbation_bound (Q := Q) (I_in := I_in) (I'_in := I_in)
    (ε_in := 0) hc hΔt hμ hκ_min hκ hΔx (by simp) hε_prev
  rw [max_eq_right (mul_nonneg (by positivity) hε0)] at h; exact ⟨h.2, h.1⟩

/-- General full-slab `ℓ∞` perturbation bound for `scSlabSweepLeft` (`μ < 0`). -/
theorem scSlabSweepLeft_perturbation_bound {J : ℕ} {c Δt μ κ_min : ℝ}
    {κ Δx Q I_hat I'_hat : Fin J → ℝ} {I_in I'_in ε_in ε_prev : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ_min : 0 ≤ κ_min)
    (hκ : ∀ j, κ_min ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    (hε_in : |I_in - I'_in| ≤ ε_in) (hε_prev : ∀ j, |I_hat j - I'_hat j| ≤ ε_prev) :
    (∀ k : Fin (J + 1),
      |(scSlabSweepLeft c Δt μ κ Δx Q I_hat I_in).2 k -
          (scSlabSweepLeft c Δt μ κ Δx Q I'_hat I'_in).2 k| ≤
        max ε_in ((1 / (1 + c * Δt * κ_min)) * ε_prev)) ∧
    (∀ j : Fin J,
      |(scSlabSweepLeft c Δt μ κ Δx Q I_hat I_in).1 j -
          (scSlabSweepLeft c Δt μ κ Δx Q I'_hat I'_in).1 j| ≤
        max ε_in ((1 / (1 + c * Δt * κ_min)) * ε_prev)) := by
  have h := scSlabSweepRight_perturbation_bound (Q := Q ∘ Fin.rev) (I_hat := I_hat ∘ Fin.rev)
    (I'_hat := I'_hat ∘ Fin.rev) (I_in := I_in) (I'_in := I'_in) (ε_in := ε_in)
    hc hΔt (neg_pos.mpr hμ) hκ_min (fun j ↦ hκ (Fin.rev j)) (fun j ↦ hΔx (Fin.rev j))
    hε_in (fun j ↦ hε_prev (Fin.rev j))
  exact ⟨fun k ↦ h.1 (Fin.rev k), fun j ↦ h.2 (Fin.rev j)⟩

/-- Full-slab `ℓ∞` contraction bound for `scSlabSweepLeft` (`μ < 0`) under identical boundary
inflow `I_in` and source `Q`. -/
theorem scSlabSweepLeft_contraction {J : ℕ} {c Δt μ κ_min : ℝ}
    {κ Δx Q I_hat I'_hat : Fin J → ℝ} {I_in ε_prev : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ_min : 0 ≤ κ_min)
    (hκ : ∀ j, κ_min ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    (hε0 : 0 ≤ ε_prev) (hε_prev : ∀ j, |I_hat j - I'_hat j| ≤ ε_prev) :
    (∀ j : Fin J,
      |(scSlabSweepLeft c Δt μ κ Δx Q I_hat I_in).1 j -
          (scSlabSweepLeft c Δt μ κ Δx Q I'_hat I_in).1 j| ≤
        (1 / (1 + c * Δt * κ_min)) * ε_prev) ∧
    (∀ k : Fin (J + 1),
      |(scSlabSweepLeft c Δt μ κ Δx Q I_hat I_in).2 k -
          (scSlabSweepLeft c Δt μ κ Δx Q I'_hat I_in).2 k| ≤
        (1 / (1 + c * Δt * κ_min)) * ε_prev) := by
  have h := scSlabSweepLeft_perturbation_bound (Q := Q) (I_in := I_in) (I'_in := I_in)
    (ε_in := 0) hc hΔt hμ hκ_min hκ hΔx (by simp) hε_prev
  rw [max_eq_right (mul_nonneg (by positivity) hε0)] at h; exact ⟨h.2, h.1⟩

/-- Strict contraction factor `1 / (1 + c * Δt * κ_min) < 1` when `c, Δt, κ_min > 0`. -/
theorem scContractionFactor_lt_one {c Δt κ_min : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ_min : 0 < κ_min) :
    1 / (1 + c * Δt * κ_min) < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith [mul_pos (mul_pos hc hΔt) hκ_min])

private lemma sum_fin_succ_sub_castSucc :
    ∀ {J : ℕ} (f : Fin (J + 1) → ℝ),
      ∑ j : Fin J, (f j.succ - f j.castSucc) = f (Fin.last J) - f 0
  | 0, _ => by simp
  | J + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have hsub := sum_fin_succ_sub_castSucc (fun k : Fin (J + 1) ↦ f k.castSucc)
      simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hsub
      have hlast : (Fin.last J).succ = Fin.last (J + 1) := rfl
      rw [hlast]; linarith

/-- Global slab particle balance obtained by summing `SatisfiesSCBalance` across `j : Fin J`,
with exact boundary leakage `μ * (I_edge (Fin.last J) - I_edge 0)`. -/
theorem global_slab_balance_of_satisfiesSCBalance {J : ℕ} {c Δt μ : ℝ}
    {κ Δx Q I_hat_prev I_avg : Fin J → ℝ} {I_edge : Fin (J + 1) → ℝ}
    (hbal : ∀ j : Fin J, SatisfiesSCBalance c Δt μ (κ j) (Δx j) (Q j) (I_hat_prev j)
      (I_avg j) (I_edge j.castSucc) (I_edge j.succ)) :
    (∑ j : Fin J, (Δx j / (c * Δt)) * (I_avg j - I_hat_prev j)) +
        μ * (I_edge (Fin.last J) - I_edge 0) +
        (∑ j : Fin J, κ j * I_avg j * Δx j) =
      ∑ j : Fin J, Q j * Δx j := by
  have hsum :
      ∑ j : Fin J, ((Δx j / (c * Δt)) * (I_avg j - I_hat_prev j) +
        μ * (I_edge j.succ - I_edge j.castSucc) + κ j * I_avg j * Δx j) =
      ∑ j : Fin J, Q j * Δx j :=
    Finset.sum_congr rfl fun j _ ↦ (satisfiesSCBalance_iff ..).mp (hbal j)
  rwa [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_fin_succ_sub_castSucc] at hsum

/-- Global slab particle balance for `scSlabSweepRight` (`μ > 0`). -/
theorem global_slab_balance_scSlabSweepRight {J : ℕ} {c Δt μ : ℝ}
    {κ Δx Q I_hat_prev : Fin J → ℝ} (I_in : ℝ)
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : 0 < μ) (hκ : ∀ j, 0 ≤ κ j) (hΔx : ∀ j, 0 < Δx j) :
    (∑ j : Fin J,
      (Δx j / (c * Δt)) *
        ((scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).1 j - I_hat_prev j)) +
        μ * ((scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).2 (Fin.last J) - I_in) +
        (∑ j : Fin J, κ j * (scSlabSweepRight c Δt μ κ Δx Q I_hat_prev I_in).1 j * Δx j) =
      ∑ j : Fin J, Q j * Δx j := by
  have h := global_slab_balance_of_satisfiesSCBalance fun j ↦
    (satisfiesMBESCCell_scSlabSweepRight κ Δx Q I_hat_prev I_in hc hΔt hμ hκ hΔx j).1
  rwa [scSlabSweepRight_edge_zero] at h

/-- Global slab particle balance for `scSlabSweepLeft` (`μ < 0`). -/
theorem global_slab_balance_scSlabSweepLeft {J : ℕ} {c Δt μ : ℝ}
    {κ Δx Q I_hat_prev : Fin J → ℝ} (I_in : ℝ)
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : μ < 0) (hκ : ∀ j, 0 ≤ κ j) (hΔx : ∀ j, 0 < Δx j) :
    (∑ j : Fin J,
      (Δx j / (c * Δt)) *
        ((scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).1 j - I_hat_prev j)) +
        μ * (I_in - (scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).2 0) +
        (∑ j : Fin J, κ j * (scSlabSweepLeft c Δt μ κ Δx Q I_hat_prev I_in).1 j * Δx j) =
      ∑ j : Fin J, Q j * Δx j := by
  have h := global_slab_balance_of_satisfiesSCBalance fun j ↦
    (satisfiesMBESCCell_scSlabSweepLeft κ Δx Q I_hat_prev I_in hc hΔt hμ hκ hΔx j).1
  rwa [scSlabSweepLeft_edge_last] at h

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Exact optical depth evaluation on `c = 30`, `Δt = 1/50`, `μ = 1/2`, `κ = 1`, `Δx = 3/50`. -/
theorem scOpticalDepth_witness :
    scOpticalDepth 30 (1 / 50) (1 / 2) 1 (3 / 50) = 8 / 25 := by
  rw [scOpticalDepth_def]; norm_num

/-- Non-vacuity witness for single-cell MBE-SC solvability and strict positivity at
`c = 30`, `Δt = 1/50`, `μ = 1/2`, `κ = 1`, `Δx = 3/50`, `Q = 2`, `I_hat = 1`, `I_left = 1`. -/
theorem scCell_nonVacuity_witness :
    ∃ I_avg I_right : ℝ, 0 < I_avg ∧ 0 < I_right ∧
      SatisfiesMBESCCell 30 (1 / 50) (1 / 2) 1 (3 / 50) 2 1 I_avg 1 I_right := by
  have hτ : 0 < scOpticalDepth 30 (1 / 50) (1 / 2) 1 (3 / 50) := by
    rw [scOpticalDepth_witness]; norm_num
  have hright : 0 < scSweepRightOutflow 30 (1 / 50) (1 / 2) 1 (3 / 50) 2 1 1 := by
    rw [scSweepRightOutflow_def]
    exact add_pos_of_pos_of_nonneg (mul_pos one_pos (Real.exp_pos _))
      (mul_nonneg (one_sub_exp_neg_bounds hτ).1 (by norm_num))
  refine ⟨scSweepRightAvg 30 (1 / 50) (1 / 2) 1 (3 / 50) 2 1 1,
    scSweepRightOutflow 30 (1 / 50) (1 / 2) 1 (3 / 50) 2 1 1, ?_, hright, ?_⟩
  · have hw := scWeight_mem_Ioo hτ.ne'
    rw [scSweepRightAvg_def]
    exact add_pos (mul_pos hw.1 zero_lt_one) (mul_pos (sub_pos.mpr hw.2) hright)
  · exact satisfiesMBESCCell_scSweepRight_of_pos (c := 30) (Δt := 1 / 50) (μ := 1 / 2)
      (κ := 1) (Δx := 3 / 50) (Q := 2) (I_hat_prev := 1) (I_left := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity witness for a 2-cell MBE-SC forward slab sweep verifying cell-by-cell solvability,
nonnegativity, and strict contraction factor `< 1`. -/
theorem scSlab_nonVacuity_witness :
    let sw := scSlabSweepRight (J := 2) 30 (1 / 50) (1 / 2)
      (fun _ ↦ 1) (fun _ ↦ 3 / 50) (fun _ ↦ 2) (fun _ ↦ 1) 1
    (∀ j : Fin 2, 0 ≤ sw.1 j) ∧
      (∀ k : Fin 3, 0 ≤ sw.2 k) ∧
      (∀ j : Fin 2, SatisfiesMBESCCell 30 (1 / 50) (1 / 2) 1 (3 / 50) 2 1
        (sw.1 j) (sw.2 j.castSucc) (sw.2 j.succ)) ∧
      1 / (1 + (30 : ℝ) * (1 / 50) * 1) < 1 := by
  dsimp only
  have hnn := scSlabSweepRight_nonneg (J := 2) (c := 30) (Δt := 1 / 50) (μ := 1 / 2)
    (κ := fun _ ↦ 1) (Δx := fun _ ↦ 3 / 50) (Q := fun _ ↦ 2) (I_hat_prev := fun _ ↦ 1)
    (I_in := 1) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num)
  refine ⟨hnn.1, hnn.2, fun j ↦ ?_,
    scContractionFactor_lt_one (by norm_num) (by norm_num) (by norm_num)⟩
  exact satisfiesMBESCCell_scSlabSweepRight (J := 2) (c := 30) (Δt := 1 / 50) (μ := 1 / 2)
    (fun _ ↦ 1) (fun _ ↦ 3 / 50) (fun _ ↦ 2) (fun _ ↦ 1) 1
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) j

end Papers.arxiv_2103_02726
