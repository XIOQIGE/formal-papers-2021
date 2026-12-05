module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06065.PeriodicEigenvalue
public import Papers.arxiv_2102_06065.SlabPoincare
public import Papers.arxiv_2102_06065.WaveExistence

import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2102_06065.LinearODE

/-!
# Slow Minimal-Speed Traveling Waves (`l:eigenvalue`, `p:slow`, `thm:slow`)

This module proves Lemma `l:eigenvalue`, Proposition `p:slow`, and Theorem `thm:slow` of
`arXiv:2102.06065`, establishing that in the small-chemotaxis regime
`|χ| (σ⁻¹ + σ²) < ε₀`, the chemotaxis-FKPP equation admits a minimal-speed traveling wave of exact
Fisher--KPP speed `c = 2`.

## Main declarations

- `slabPotential`, `slabPotential_def`, `slabPotential_eq_tw5`: periodic Sturm--Liouville potential
  `V = 1 - (u + (c - ṽ)² / 4 - ṽ_x / 2)` from `\eqref{e:tw5}`.
- `slabTransformedPotential`, `slabTransformedPotential_def`: exact Liouville integrating-factor
  potential `1 - u - (c - ṽ)² / 4 - ṽ_x / 2` from `\eqref{e:tw4}`.
- `slab_eigenvalue_bounds`, `slab_transformedEigenvalue_bounds`: nonnegativity `0 ≤ lam` and
  origin growth bound `φ 0 ≤ exp (a / 2)` for periodic positive eigenpairs (`l:eigenvalue`).
- `slab_slow_speed_upper`: finite-slab speed upper bound `c ≤ 2` (`p:slow`).
- `exists_slow_travelingWave`, `exists_slow_minimalSpeedTravelingWave`: existence of a speed-`2`
  traveling wave and minimal-speed traveling wave for small `|χ| (σ⁻¹ + σ²)` (`thm:slow`).
- `kellerSegel_slow_minimalSpeedTravelingWave`: concrete instantiation for the Keller--Segel
  exponential kernel.

## Source correspondence

- `negative_chemo.tex`:
  - `\eqref{e:tw4}`, `\eqref{e:tw5}`: `slabPotential`, `slabTransformedPotential`,
    `slabPotential_eq_tw5`.
  - `\label{l:eigenvalue}`: `slab_eigenvalue_bounds`, `slab_transformedEigenvalue_bounds`.
  - `\label{p:slow}`: `slab_slow_speed_upper`.
  - `\label{thm:slow}`: `exists_slow_travelingWave`, `exists_slow_minimalSpeedTravelingWave`,
    `kellerSegel_slow_minimalSpeedTravelingWave`.

## Formalization notes

None (line 1440 of `negative_chemo.tex` writes `+ ṽ_x / 2` in `V`, whereas the integrating-factor
substitution `u(x) = exp(-c x / 2 + (1 / 2) ∫_0^x ṽ(y) dy) w(x)` yields `- ṽ_x / 2` in
`slabTransformedPotential`; `l:eigenvalue` is proved here for both signs, so `p:slow` and
`thm:slow` hold verbatim).
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter intervalIntegral MeasureTheory Metric Real Set Topology

/-! ### 1. Potentials and Integrating-Factor Transform (`\eqref{e:tw4}`, `\eqref{e:tw5}`) -/

/-- Periodic Sturm--Liouville potential `1 - (u + (c - ṽ)² / 4 - ṽ_x / 2)` as written on line 1440
(`\eqref{e:tw5}`) of `arXiv:2102.06065`. -/
noncomputable def slabPotential (K : ℝ → ℝ) (χ σ a c : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - (u x + (c - slabAdvection K χ σ a u x) ^ 2 / 4 - slabAdvectionDeriv K χ σ a u x / 2)

/-- Definitional unfolding of `slabPotential`. -/
theorem slabPotential_def (K : ℝ → ℝ) (χ σ a c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    slabPotential K χ σ a c u x =
      1 - (u x + (c - slabAdvection K χ σ a u x) ^ 2 / 4 -
        slabAdvectionDeriv K χ σ a u x / 2) := rfl

/-- Expansion `\eqref{e:tw5}` of `slabPotential` in terms of `c - 2`:
`V = -u - (c - 2) (1 + (c - 2) / 4) + ṽ (c / 2 - ṽ / 4) + ṽ_x / 2`. -/
theorem slabPotential_eq_tw5 (K : ℝ → ℝ) (χ σ a c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    slabPotential K χ σ a c u x =
      -u x - (c - 2) * (1 + (c - 2) / 4) +
        slabAdvection K χ σ a u x * (c / 2 - slabAdvection K χ σ a u x / 4) +
        slabAdvectionDeriv K χ σ a u x / 2 := by
  rw [slabPotential_def]; ring

/-- Exact potential `1 - u - (c - ṽ)² / 4 - ṽ_x / 2` from the Liouville integrating-factor
transform `w(x) = exp ((c / 2) x - (1 / 2) ∫_0^x ṽ(y) dy) u(x)` of `\eqref{e:tw4}`. -/
noncomputable def slabTransformedPotential (K : ℝ → ℝ) (χ σ a c : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - u x - (c - slabAdvection K χ σ a u x) ^ 2 / 4 - slabAdvectionDeriv K χ σ a u x / 2

/-- Definitional unfolding of `slabTransformedPotential`. -/
theorem slabTransformedPotential_def (K : ℝ → ℝ) (χ σ a c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    slabTransformedPotential K χ σ a c u x =
      1 - u x - (c - slabAdvection K χ σ a u x) ^ 2 / 4 -
        slabAdvectionDeriv K χ σ a u x / 2 := rfl

private noncomputable def slabSignedPotential (s : ℝ) (K : ℝ → ℝ) (χ σ a c : ℝ) (u : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  1 - u x - (c - slabAdvection K χ σ a u x) ^ 2 / 4 + s * (slabAdvectionDeriv K χ σ a u x / 2)

private lemma slabSignedPotential_one (K : ℝ → ℝ) (χ σ a c : ℝ) (u : ℝ → ℝ) :
    slabSignedPotential 1 K χ σ a c u = slabPotential K χ σ a c u := by
  ext x; simp only [slabSignedPotential, slabPotential_def]; ring

private lemma slabSignedPotential_neg_one (K : ℝ → ℝ) (χ σ a c : ℝ) (u : ℝ → ℝ) :
    slabSignedPotential (-1) K χ σ a c u = slabTransformedPotential K χ σ a c u := by
  ext x; simp only [slabSignedPotential, slabTransformedPotential_def]; ring

private lemma slabAdvection_reg {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ a τ θ c : ℝ}
    (hσ : 0 < σ) {u : ℝ → ℝ} (hsol : IsSlabSolution K χ σ a τ θ c u) :
    Continuous (slabAdvection K χ σ a u) ∧ Continuous (slabAdvectionDeriv K χ σ a u) ∧
      ∀ x, HasDerivAt (slabAdvection K χ σ a u) (slabAdvectionDeriv K χ σ a u x) x := by
  obtain ⟨M, _, hM⟩ := hsol.bounded_slabExt
  have hbdd : ∃ M, ∀ y, |slabExt a u y| ≤ M :=
    ⟨M, fun y ↦ by rw [abs_of_nonneg (hM y).1]; exact (hM y).2⟩
  rw [slabAdvection_def, slabAdvectionDeriv_def]
  exact ⟨(contDiff_one_advection hK hσ hsol.continuous_slabExt hbdd).continuous,
    continuous_advectionDeriv hK hσ hsol.continuous_slabExt hbdd,
    hasDerivAt_advection hK hσ hsol.continuous_slabExt hbdd⟩

private lemma continuousOn_slabSignedPotential {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {s χ σ a τ θ c : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} (hsol : IsSlabSolution K χ σ a τ θ c u) :
    ContinuousOn (slabSignedPotential s K χ σ a c u) (Icc (-a) a) := by
  obtain ⟨hv, hvx, _⟩ := slabAdvection_reg hK hσ hsol
  exact ((continuousOn_const.sub hsol.continuousOn).sub
    (((continuous_const.sub hv).pow 2).div_const 4).continuousOn).add
    (continuous_const.mul (hvx.div_const 2)).continuousOn

private noncomputable def slabPhase (K : ℝ → ℝ) (χ σ a c : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (c / 2) * x - (1 / 2) * ∫ y in (0 : ℝ)..x, slabAdvection K χ σ a u y

private noncomputable def slabTransformedProfile (K : ℝ → ℝ) (χ σ a c : ℝ) (u : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  Real.exp (slabPhase K χ σ a c u x) * u x

private lemma slabTransformedProfile_props {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ c : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} (hsol : IsSlabSolution K χ σ a 1 θ c u) :
    let w := slabTransformedProfile K χ σ a c u
    ContinuousOn w (Icc (-a) a) ∧ w 0 = u 0 ∧ w a = 0 ∧
      w (-a) = Real.exp (-(c / 2) * a + (1 / 2) * ∫ y in (-a)..0, slabAdvection K χ σ a u y) ∧
      (∀ x ∈ Ioo (-a) a,
        HasDerivAt w (deriv w x) x ∧ HasDerivAt (deriv w) (deriv (deriv w) x) x) ∧
      (∀ y₁ y₂, -a < y₁ → y₂ < a → ContinuousOn (deriv w) (Icc y₁ y₂)) ∧
      ∀ x ∈ Ioo (-a) a,
        -(deriv (deriv w) x) - slabTransformedPotential K χ σ a c u x * w x = 0 := by
  intro w
  obtain ⟨hv_cont, hvx_cont, hv_d⟩ := slabAdvection_reg hK hσ hsol
  set v := slabAdvection K χ σ a u
  set vx := slabAdvectionDeriv K χ σ a u
  set Φ := slabPhase K χ σ a c u
  let Φ' : ℝ → ℝ := fun x ↦ (c - v x) / 2
  have hΦ_d : ∀ x, HasDerivAt Φ (Φ' x) x := fun x ↦ by
    have hint : HasDerivAt (fun z ↦ ∫ y in (0 : ℝ)..z, v y) (v x) x :=
      intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable _ _)
        (hv_cont.stronglyMeasurableAtFilter _ _) hv_cont.continuousAt
    have h1 : HasDerivAt (fun z : ℝ ↦ (c / 2) * z) (c / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (c / 2)
    exact (h1.fun_sub (hint.const_mul (1 / 2))).congr_deriv (by dsimp only [Φ']; ring)
  have hΦ'_d : ∀ x, HasDerivAt Φ' (-vx x / 2) x := fun x ↦ by
    convert ((hasDerivAt_const x c).sub (hv_d x)).div_const 2 using 1; ring
  let E : ℝ → ℝ := fun x ↦ Real.exp (Φ x)
  have hE_d : ∀ x, HasDerivAt E (E x * Φ' x) x := fun x ↦ (hΦ_d x).exp
  have hE_cont : Continuous E :=
    Real.continuous_exp.comp (Differentiable.continuous fun x ↦ (hΦ_d x).differentiableAt)
  let w₁ : ℝ → ℝ := fun x ↦ E x * (Φ' x * u x + deriv u x)
  let w₂ : ℝ → ℝ := fun x ↦
    E x * ((Φ' x ^ 2 - vx x / 2) * u x + 2 * Φ' x * deriv u x + deriv (deriv u) x)
  have hw_d1 : ∀ x ∈ Ioo (-a) a, HasDerivAt w (w₁ x) x := fun x hx ↦
    ((hE_d x).fun_mul (hsol.hasDerivAt_pair hx).1).congr_deriv (by dsimp only [w₁]; ring)
  have hdw_eq : ∀ x ∈ Ioo (-a) a, deriv w x = w₁ x := fun x hx ↦ (hw_d1 x hx).deriv
  have hw₁_d : ∀ x ∈ Ioo (-a) a, HasDerivAt w₁ (w₂ x) x := fun x hx ↦ by
    have hinner : HasDerivAt (fun z ↦ Φ' z * u z + deriv u z)
        ((-vx x / 2) * u x + Φ' x * deriv u x + deriv (deriv u) x) x :=
      (((hΦ'_d x).fun_mul (hsol.hasDerivAt_pair hx).1).fun_add (hsol.hasDerivAt_pair hx).2)
    exact ((hE_d x).fun_mul hinner).congr_deriv (by dsimp only [w₂]; ring)
  have hw_d2 : ∀ x ∈ Ioo (-a) a, HasDerivAt (deriv w) (w₂ x) x := fun x hx ↦
    (hw₁_d x hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hdw_eq y hy)
  have hw₁_cont : ContinuousOn w₁ (Icc (-a) a) :=
    hE_cont.continuousOn.mul
      ((((continuous_const.sub hv_cont).div_const 2).continuousOn.mul hsol.continuousOn).add
        hsol.continuousOn_deriv)
  refine ⟨hE_cont.continuousOn.mul hsol.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [w, slabTransformedProfile, slabPhase]
  · simp [w, slabTransformedProfile, hsol.right_eq]
  · simp only [w, slabTransformedProfile, hsol.left_eq, mul_one, slabPhase]
    congr 1; rw [intervalIntegral.integral_symm]; ring
  · exact fun x hx ↦ ⟨by rw [hdw_eq x hx]; exact hw_d1 x hx,
      by rw [(hw_d2 x hx).deriv]; exact hw_d2 x hx⟩
  · intro y₁ y₂ hy₁ hy₂
    have hsub_oo : Icc y₁ y₂ ⊆ Ioo (-a) a := fun z hz ↦ ⟨hy₁.trans_le hz.1, hz.2.trans_lt hy₂⟩
    exact (hw₁_cont.mono fun z hz ↦ Ioo_subset_Icc_self (hsub_oo hz)).congr
      fun z hz ↦ hdw_eq z (hsub_oo hz)
  · intro x hx
    rw [(hw_d2 x hx).deriv]
    have hode := hsol.ode hx; simp only [one_mul] at hode
    have hdd : deriv (deriv u) x = -(c - v x) * deriv u x - (1 - u x - vx x) * u x := by
      dsimp [v, vx]; linarith
    dsimp only [w₂, w, slabTransformedProfile, Φ', E, Φ]
    rw [slabTransformedPotential_def, hdd]; dsimp [v, vx]; ring

/-! ### 2. Lemma `l:eigenvalue`: Nonnegativity and Growth Bound of Periodic Eigenpairs -/

private lemma sigma_sum_bounds {σ : ℝ} (hσ : 0 < σ) :
    1 + σ⁻¹ ≤ 2 * (σ ^ 2 + σ⁻¹) ∧ 1 + σ ^ 2 ≤ 2 * (σ ^ 2 + σ⁻¹) := by
  have h1 : 1 ≤ σ ^ 2 + σ⁻¹ := by
    rcases le_or_gt σ 1 with h | h
    · linarith [(one_le_inv₀ hσ).mpr h, sq_nonneg σ]
    · nlinarith [inv_pos.mpr hσ]
  exact ⟨by linarith [sq_nonneg σ], by linarith [inv_pos.mpr hσ]⟩

private lemma small_advection_slab_est {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ c η : ℝ} {u : ℝ → ℝ} (hσ : 0 < σ) (hη16 : η ≤ 1 / 16)
    (hθ : θ ∈ Ioo (0 : ℝ) (1 / 100)) (hsm : |χ| * (1 + σ⁻¹) ≤ η) (ha : Real.log (1 / θ) < a)
    (hsol : IsSlabSolution K χ σ a 1 θ c u) :
    χ < 1 / 2 ∧ χ / σ < 1 / 2 ∧ θ < slabMonThreshold χ σ ∧ u 0 = θ ∧
      (∀ x ∈ Icc (-a) a, u x ≤ 2) ∧ (∀ x, |slabAdvection K χ σ a u x| ≤ η) ∧
      (∀ x, |slabAdvectionDeriv K χ σ a u x| ≤ 2 * η) ∧ c ≤ 2 + 2 * η := by
  have hχ_bd : |χ| ≤ η :=
    (le_mul_of_one_le_right (abs_nonneg _) (by linarith [inv_pos.mpr hσ])).trans hsm
  have hχσ_bd : |χ| / σ ≤ η := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hsm
  have hχ_lt : χ < 1 / 2 := (le_abs_self χ).trans_lt (by linarith)
  have hχσ_lt : χ / σ < 1 / 2 :=
    (div_le_div_of_nonneg_right (le_abs_self χ) hσ.le).trans_lt (by linarith)
  have hmon : (1 / 4 : ℝ) < monThreshold χ σ := by
    rw [monThreshold_def]; split_ifs with hχ
    · have hpos : 0 < 1 - χ / (2 * σ) :=
        by linarith [div_nonpos_of_nonpos_of_nonneg hχ (by positivity : (0 : ℝ) ≤ 2 * σ)]
      have h1 : -(χ / (2 * σ)) ≤ 1 / 32 := by
        rw [← neg_div, ← abs_of_nonpos hχ]; linarith [show |χ| / (2 * σ) = (|χ| / σ) / 2 by ring]
      exact lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 2⁻¹)
        ((inv_le_inv₀ two_pos hpos).mpr (by linarith))
    · push Not at hχ
      have hχσ' : χ / σ ≤ 1 / 16 := (by rwa [abs_of_pos hχ] at hχσ_bd : χ / σ ≤ η).trans hη16
      have hden : (1 - χ / σ) ^ 2 ≤ 1 := by have := div_pos hχ hσ; nlinarith
      rw [lt_div_iff₀ (sq_pos_of_pos (by linarith))]
      linarith [show 2 * χ / σ = 2 * (χ / σ) by ring]
  have hθ_mon : θ < monThreshold χ σ :=
    (hθ.2.trans (by norm_num : (1 / 100 : ℝ) < 1 / 4)).trans hmon
  have hθ_slab : θ < slabMonThreshold χ σ := by
    rw [slabMonThreshold_def]; exact lt_min hθ.2 hθ_mon
  have hMu : max 1 (1 - χ / σ)⁻¹ ≤ 2 :=
    max_le (by norm_num) ((inv_le_comm₀ (by linarith) two_pos).mpr (by linarith))
  have hv := slab_advection_bounds hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol
  have hspd := slab_speed_upper_bound hK hσ hχ_lt hχσ_lt ⟨zero_le_one, le_rfl⟩ hθ.1 hθ_mon ha hsol
  refine ⟨hχ_lt, hχσ_lt, hθ_slab,
    slab_at_zero_eq_theta hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hθ_mon hsol,
    fun x hx ↦ (slab_upper_bound hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol x hx).trans hMu,
    fun x ↦ by
      have := hv.1 x; have := mul_le_mul_of_nonneg_left hMu (by positivity : 0 ≤ |χ| / 2); linarith,
    fun x ↦ by
      have := hv.2 x
      have := mul_le_mul_of_nonneg_left hMu (div_nonneg (abs_nonneg χ) hσ.le); linarith,
    by have h1 := hspd.1.trans hspd.2; simp only [one_mul] at h1; linarith [abs_nonneg χ]⟩

private lemma neg_slabSignedPotential_bounds {K : ℝ → ℝ} {s χ σ a c η : ℝ} {u : ℝ → ℝ}
    (hs : |s| ≤ 1) (hη_nn : 0 ≤ η) (hη16 : η ≤ 1 / 16) (hc_lo : 2 ≤ c) (hc_hi : c ≤ 2 + 2 * η)
    (hv_bd : ∀ x, |slabAdvection K χ σ a u x| ≤ η)
    (hvx_bd : ∀ x, |slabAdvectionDeriv K χ σ a u x| ≤ 2 * η) (x : ℝ) :
    (u x - 2 * |slabAdvection K χ σ a u x| - (s / 2) * slabAdvectionDeriv K χ σ a u x ≤
        -slabSignedPotential s K χ σ a c u x) ∧
      u x - 3 * η ≤ -slabSignedPotential s K χ σ a c u x ∧
      -slabSignedPotential s K χ σ a c u x ≤ u x + 6 * η := by
  set v := slabAdvection K χ σ a u x
  set vx := slabAdvectionDeriv K χ σ a u x
  have hid : -slabSignedPotential s K χ σ a c u x =
      u x + (c - 2) * (1 + (c - 2) / 4) - v * (c / 2 - v / 4) - (s / 2) * vx := by
    simp only [slabSignedPotential]; ring
  have hc2_nn : 0 ≤ (c - 2) * (1 + (c - 2) / 4) := by nlinarith
  have hc2_hi : (c - 2) * (1 + (c - 2) / 4) ≤ 3 * η := by nlinarith
  have hv_abs : |v| ≤ η := hv_bd x
  have hv1 := abs_le.mp hv_abs
  have hcv_bd : |c / 2 - v / 4| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod_v : |v * (c / 2 - v / 4)| ≤ 2 * |v| := by
    rw [abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left hcv_bd (abs_nonneg v)
  have hprod_v_le := abs_le.mp hprod_v
  have hsvx : |(s / 2) * vx| ≤ η := by
    have h2abs : |(2 : ℝ)| = 2 := by norm_num
    rw [abs_mul, abs_div, h2abs]
    have h1 := mul_le_mul hs (hvx_bd x) (abs_nonneg vx) zero_le_one
    linarith [show |s| / 2 * |vx| = |s| * |vx| / 2 by ring]
  have hsvx_le := abs_le.mp hsvx
  rw [hid]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma signedEigenvalue_nonneg {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {s χ σ a θ c η C_K lam : ℝ} {u φ : ℝ → ℝ}
    (hs : |s| ≤ 1) (hσ : 0 < σ) (hη_nn : 0 ≤ η) (hη16 : η ≤ 1 / 16)
    (hc_lo : 2 ≤ c) (hc_hi : c ≤ 2 + 2 * η) (hsol : IsSlabSolution K χ σ a 1 θ c u)
    (hv_bd : ∀ x, |slabAdvection K χ σ a u x| ≤ η)
    (hvx_bd : ∀ x, |slabAdvectionDeriv K χ σ a u x| ≤ 2 * η)
    (hpoinc :
      |∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * φ x ^ 2| ≤
          C_K * |χ| * (1 + σ ^ 2) / θ *
            ((∫ x in (-a)..a, u x * φ x ^ 2) + ∫ x in (-a)..a, deriv φ x ^ 2) ∧
        ∫ x in (-a)..a, |slabAdvection K χ σ a u x| * φ x ^ 2 ≤
          C_K * |χ| * (1 + σ ^ 2) / θ *
            ((∫ x in (-a)..a, u x * φ x ^ 2) + ∫ x in (-a)..a, deriv φ x ^ 2))
    (hP_small : C_K * |χ| * (1 + σ ^ 2) / θ ≤ 2 / 5)
    (hφ : ContDiff ℝ 2 φ) (hφ_pos : ∀ x ∈ Icc (-a) a, 0 < φ x)
    (hφ_na : φ (-a) = 1) (hφ_a : φ a = 1) (hφ'_per : deriv φ (-a) = deriv φ a)
    (heig : ∀ x ∈ Icc (-a) a,
      -(deriv (deriv φ) x) - slabSignedPotential s K χ σ a c u x * φ x = lam * φ x) :
    0 ≤ lam := by
  have ha := hsol.a_pos; have hab : -a ≤ a := by linarith
  set V := slabSignedPotential s K χ σ a c u
  have hV_cont : ContinuousOn V (Icc (-a) a) := continuousOn_slabSignedPotential hK hσ hsol
  have hray := picone_rayleigh_eq_self ha hφ hφ_pos (hφ_na.trans hφ_a.symm) hφ'_per hV_cont heig
  obtain ⟨hv_c, hvx_c, _⟩ := slabAdvection_reg hK hσ hsol
  have hφ_c : ContinuousOn φ (Icc (-a) a) := hφ.continuous.continuousOn
  have hφ'_c : ContinuousOn (deriv φ) (Icc (-a) a) :=
    (hφ.continuous_deriv (by norm_num)).continuousOn
  have hI_dφ : IntervalIntegrable (fun x ↦ deriv φ x ^ 2) volume (-a) a :=
    (hφ'_c.pow 2).intervalIntegrable_of_Icc hab
  have hI_u : IntervalIntegrable (fun x ↦ u x * φ x ^ 2) volume (-a) a :=
    (hsol.continuousOn.mul (hφ_c.pow 2)).intervalIntegrable_of_Icc hab
  have hI_v : IntervalIntegrable (fun x ↦ |slabAdvection K χ σ a u x| * φ x ^ 2) volume (-a) a :=
    (hv_c.abs.continuousOn.mul (hφ_c.pow 2)).intervalIntegrable_of_Icc hab
  have hI_vx : IntervalIntegrable
      (fun x ↦ slabAdvectionDeriv K χ σ a u x * φ x ^ 2) volume (-a) a :=
    (hvx_c.continuousOn.mul (hφ_c.pow 2)).intervalIntegrable_of_Icc hab
  have hI_rhs : IntervalIntegrable (fun x ↦ deriv φ x ^ 2 - V x * φ x ^ 2) volume (-a) a :=
    ((hφ'_c.pow 2).sub (hV_cont.mul (hφ_c.pow 2))).intervalIntegrable_of_Icc hab
  let g_lo : ℝ → ℝ := fun x ↦ deriv φ x ^ 2 + u x * φ x ^ 2 -
    2 * (|slabAdvection K χ σ a u x| * φ x ^ 2) -
    (s / 2) * (slabAdvectionDeriv K χ σ a u x * φ x ^ 2)
  have hI_glo : IntervalIntegrable g_lo volume (-a) a :=
    (((hI_dφ.add hI_u).sub (hI_v.const_mul 2)).sub (hI_vx.const_mul (s / 2)))
  have hmono : ∫ x in (-a)..a, g_lo x ≤ ∫ x in (-a)..a, (deriv φ x ^ 2 - V x * φ x ^ 2) :=
    integral_mono_on hab hI_glo hI_rhs fun x _ ↦ by
      have hb := (neg_slabSignedPotential_bounds hs hη_nn hη16 hc_lo hc_hi hv_bd hvx_bd x).1
      have hmul := mul_le_mul_of_nonneg_right hb (sq_nonneg (φ x))
      dsimp only [g_lo, V]; linarith
  have hsplit : ∫ x in (-a)..a, g_lo x =
      (∫ x in (-a)..a, deriv φ x ^ 2) + (∫ x in (-a)..a, u x * φ x ^ 2) -
        2 * (∫ x in (-a)..a, |slabAdvection K χ σ a u x| * φ x ^ 2) -
        (s / 2) * (∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * φ x ^ 2) := by
    dsimp only [g_lo]
    rw [integral_sub ((hI_dφ.add hI_u).sub (hI_v.const_mul 2)) (hI_vx.const_mul (s / 2)),
      integral_sub (hI_dφ.add hI_u) (hI_v.const_mul 2), integral_add hI_dφ hI_u,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  set E := (∫ x in (-a)..a, u x * φ x ^ 2) + ∫ x in (-a)..a, deriv φ x ^ 2
  have hE_nn : 0 ≤ E := add_nonneg
    (integral_nonneg hab fun x hx ↦ mul_nonneg (hsol.nonneg hx) (sq_nonneg _))
    (integral_nonneg hab fun _ _ ↦ sq_nonneg _)
  set P := C_K * |χ| * (1 + σ ^ 2) / θ
  have hsvx_int : -(1 / 2) * |∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * φ x ^ 2| ≤
      -((s / 2) * ∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * φ x ^ 2) := by
    have h1 : |(s / 2) * ∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * φ x ^ 2| ≤
        (1 / 2) * |∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * φ x ^ 2| := by
      have h2abs : |(2 : ℝ)| = 2 := by norm_num
      rw [abs_mul, abs_div, h2abs]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith [(abs_le.mp h1).2]
  have hPE : P * E ≤ (2 / 5) * E := mul_le_mul_of_nonneg_right hP_small hE_nn
  have hlam_int_nn : 0 ≤ lam * ∫ x in (-a)..a, φ x ^ 2 := by
    linarith [hray, hmono, hsplit, hpoinc.1, hpoinc.2, hsvx_int, hPE, hE_nn]
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by linarith, by linarith⟩ hφ_c
  have hm_pos : 0 < φ xm := hφ_pos xm hxm
  have hφ2_pos : 0 < ∫ x in (-a)..a, φ x ^ 2 := by
    have hlo : ∫ _ in (-a)..a, φ xm ^ 2 ≤ ∫ x in (-a)..a, φ x ^ 2 :=
      integral_mono_on hab intervalIntegrable_const ((hφ_c.pow 2).intervalIntegrable_of_Icc hab)
        fun x hx ↦ pow_le_pow_left₀ hm_pos.le (hmin hx) 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
    have : 0 < (a - -a) * φ xm ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hm_pos)
    linarith
  exact nonneg_of_mul_nonneg_left hlam_int_nn hφ2_pos

private lemma periodic_deriv_right_not_very_neg {a lam : ℝ} (ha : 0 < a) {V φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_pos : ∀ x ∈ Icc (-a) a, 0 < φ x)
    (hφ_na : φ (-a) = 1) (hφ_a : φ a = 1) (hφ'_per : deriv φ (-a) = deriv φ a)
    (heig : ∀ x ∈ Icc (-a) a, -(deriv (deriv φ) x) - V x * φ x = lam * φ x)
    (hVlam_bd : ∀ x ∈ Icc (-a) a, |V x + lam| ≤ 3) :
    ¬ deriv φ a < -9 := by
  intro hd_lt
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  obtain ⟨z, hz, hdz0⟩ := exists_deriv_eq_zero (by linarith : -a < a) hφ.continuous.continuousOn
    (hφ_na.trans hφ_a.symm)
  let S : Set ℝ := {x ∈ Icc (-a) a | deriv φ x = deriv φ a / 2}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_eq hφ'_cont continuous_const)
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy, hdy⟩ := intermediate_value_Icc hz.1.le hφ'_cont.continuousOn
      (show deriv φ a / 2 ∈ Icc (deriv φ (-a)) (deriv φ z) from
        ⟨by rw [hφ'_per]; linarith, by rw [hdz0]; linarith⟩)
    exact ⟨y, ⟨hy.1, hy.2.trans hz.2.le⟩, hdy⟩
  have hS_bdd : BddBelow S := ⟨-a, fun _ hx ↦ hx.1.1⟩
  set xBar := sInf S
  have hxBar : xBar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hxBar_gt : -a < xBar := lt_of_le_of_ne hxBar.1.1 fun h ↦ by
    have := hxBar.2; rw [← h, hφ'_per] at this; linarith
  have hd_le_on : ∀ x ∈ Icc (-a) xBar, deriv φ x ≤ deriv φ a / 2 := fun x hx ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨y, hy, hdy⟩ := intermediate_value_Icc hx.1 hφ'_cont.continuousOn
      (show deriv φ a / 2 ∈ Icc (deriv φ (-a)) (deriv φ x) from
        ⟨by rw [hφ'_per]; linarith, hgt.le⟩)
    have hy_lt : y < x := lt_of_le_of_ne hy.2 fun h ↦ by subst h; linarith
    have hy_le : xBar ≤ y := csInf_le hS_bdd ⟨⟨hy.1, (hy.2.trans hx.2).trans hxBar.1.2⟩, hdy⟩
    linarith [hx.2]
  have hφ_anti : AntitoneOn φ (Icc (-a) xBar) := antitoneOn_of_deriv_nonpos (convex_Icc (-a) xBar)
    hφ.continuous.continuousOn (fun t _ ↦ (hφ_diff t).differentiableWithinAt)
    fun t ht ↦ (hd_le_on t (interior_subset ht)).trans (by linarith)
  have hφ_le1 : ∀ x ∈ Icc (-a) xBar, φ x ≤ 1 := fun x hx ↦
    (hφ_anti ⟨le_rfl, hxBar.1.1⟩ hx hx.1).trans_eq hφ_na
  let F : ℝ → ℝ := fun t ↦ φ t - (deriv φ a / 2) * (t + a)
  have hF_d : ∀ t, HasDerivAt F (deriv φ t - deriv φ a / 2) t := fun t ↦
    ((hφ_diff t).hasDerivAt.fun_sub
      (((hasDerivAt_id t).add_const a).const_mul (deriv φ a / 2))).congr_deriv (by ring)
  have hF_anti : AntitoneOn F (Icc (-a) xBar) := antitoneOn_of_deriv_nonpos (convex_Icc (-a) xBar)
    (hφ.continuous.sub (continuous_const.mul (continuous_id.add continuous_const))).continuousOn
    (fun t _ ↦ (hF_d t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [(hF_d t).deriv]; linarith [hd_le_on t (interior_subset ht)]
  have hF_le : F xBar ≤ F (-a) := hF_anti ⟨le_rfl, hxBar.1.1⟩ ⟨hxBar.1.1, le_rfl⟩ hxBar.1.1
  dsimp only [F] at hF_le
  rw [neg_add_cancel, mul_zero, sub_zero, hφ_na] at hF_le
  have hφ_xBar_pos : 0 < φ xBar := hφ_pos xBar hxBar.1
  set D := -deriv φ a
  have hD_gt9 : 9 < D := by dsimp [D]; linarith
  have hlen_pos : 0 < xBar + a := by linarith
  have hlen_lt : (D / 2) * (xBar + a) < 1 := by dsimp [D]; linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv φ) (deriv (deriv φ)) hxBar_gt
    hφ'_cont.continuousOn (fun t _ ↦ (hφ'_diff t).hasDerivAt)
  have hdd_eq : deriv (deriv φ) ξ * (xBar + a) = D / 2 := by
    rw [hslope, hxBar.2, hφ'_per, sub_neg_eq_add, div_mul_cancel₀ _ hlen_pos.ne']
    dsimp [D]; ring
  have hdd_gt : (D / 2) ^ 2 < deriv (deriv φ) ξ := by
    have hdd_pos : 0 < deriv (deriv φ) ξ :=
      pos_of_mul_pos_left (by rw [hdd_eq]; positivity) hlen_pos.le
    have hmul := mul_lt_mul_of_pos_left hlen_lt hdd_pos
    nlinarith
  have hξ_Icc : ξ ∈ Icc (-a) a := ⟨hξ.1.le, hξ.2.le.trans hxBar.1.2⟩
  have hdd_ode : deriv (deriv φ) ξ = -(V ξ + lam) * φ ξ := by linarith [heig ξ hξ_Icc]
  have hdd_le3 : |deriv (deriv φ) ξ| ≤ 3 := by
    rw [hdd_ode, abs_mul, abs_neg, abs_of_pos (hφ_pos ξ hξ_Icc)]
    calc |V ξ + lam| * φ ξ ≤ 3 * 1 :=
          mul_le_mul (hVlam_bd ξ hξ_Icc) (hφ_le1 ξ ⟨hξ.1.le, hξ.2.le⟩)
            (hφ_pos ξ hξ_Icc).le (by norm_num)
      _ = 3 := mul_one 3
  have : (81 / 4 : ℝ) < (D / 2) ^ 2 := by nlinarith
  linarith [(abs_le.mp hdd_le3).2]

private lemma barrier_at_zero_le_exp {a θ δ lam : ℝ} {V φ : ℝ → ℝ}
    (ha : 0 < a) (hθ_pos : 0 < θ) (ha_10θ : 10 / θ < a)
    (hδ_lo : θ / 2 < δ) (hδ_16 : δ < 1 / 16)
    (hV_strict : ∀ x ∈ Icc 0 a, -δ < lam + V x)
    (hφ : ContDiff ℝ 2 φ) (hφ_pos : ∀ x ∈ Icc (-a) a, 0 < φ x)
    (hφ_na : φ (-a) = 1) (hφ_a : φ a = 1) (hφ'_per : deriv φ (-a) = deriv φ a)
    (heig : ∀ x ∈ Icc (-a) a, -(deriv (deriv φ) x) - V x * φ x = lam * φ x)
    (hVlam_bd : ∀ x ∈ Icc (-a) a, |V x + lam| ≤ 3) :
    φ 0 ≤ Real.exp (2 * Real.sqrt δ * a) := by
  have hδ_pos : 0 < δ := by linarith
  set γ := Real.sqrt δ
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hδ_pos
  have hγ_lt : γ < 1 / 4 := by
    have h16 : (1 / 16 : ℝ) = (1 / 4) ^ 2 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4), ← h16]
    exact Real.sqrt_lt_sqrt hδ_pos.le hδ_16
  have hγ2 : γ ^ 2 = δ := Real.sq_sqrt hδ_pos.le
  set Ea := Real.exp (γ * a)
  set Ena := Real.exp (-(γ * a))
  have hEa_gt1 : 1 < Ea := Real.one_lt_exp_iff.mpr (mul_pos hγ_pos ha)
  have hEna_lt1 : Ena < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos hγ_pos ha])
  have hEa_mul_Ena : Ea * Ena = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  set D := Ea - Ena
  have hD_pos : 0 < D := by dsimp [D]; linarith
  set c_p := (1 - Ea) / D
  set c_m := (Real.exp (3 * γ * a) - 1) / D
  let ψ : ℝ → ℝ := fun x ↦ c_p * Real.exp (γ * x) + c_m * Real.exp (-(γ * x))
  let ψ' : ℝ → ℝ := fun x ↦ γ * (c_p * Real.exp (γ * x) - c_m * Real.exp (-(γ * x)))
  have hψ_d1 : ∀ x, HasDerivAt ψ (ψ' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (γ * t)) (Real.exp (γ * x) * γ) x := by
      simpa using ((hasDerivAt_id x).const_mul γ).exp
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(γ * t))) (Real.exp (-(γ * x)) * (-γ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-γ)).exp
    convert (h1.const_mul c_p).add (h2.const_mul c_m) using 1; dsimp [ψ']; ring
  have hψ_d2 : ∀ x, HasDerivAt ψ' (δ * ψ x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (γ * t)) (Real.exp (γ * x) * γ) x := by
      simpa using ((hasDerivAt_id x).const_mul γ).exp
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(γ * t))) (Real.exp (-(γ * x)) * (-γ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-γ)).exp
    convert ((h1.const_mul c_p).sub (h2.const_mul c_m)).const_mul γ using 1
    dsimp [ψ]; rw [← hγ2]; ring
  have hE3 : Real.exp (3 * γ * a) = Ea ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE2 : Real.exp (2 * γ * a) = Ea ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hψ0 : ψ 0 = Real.exp (2 * γ * a) := by
    dsimp only [ψ, c_p, c_m]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, hE3, hE2]
    rw [← add_div, div_eq_iff hD_pos.ne']; dsimp only [D]; nlinarith [hEa_mul_Ena]
  have hψa : ψ a = 1 := by
    dsimp only [ψ, c_p, c_m]
    rw [show Real.exp (γ * a) = Ea from rfl, show Real.exp (-(γ * a)) = Ena from rfl, hE3]
    field_simp [hD_pos.ne']; dsimp only [D]; nlinarith [hEa_mul_Ena]
  have hψ_pos : ∀ x ∈ Icc 0 a, 0 < ψ x := fun x hx ↦ by
    have hex_le : Real.exp (γ * x) ≤ Ea := Real.exp_le_exp.mpr (by nlinarith [hx.2])
    have henx_ge : Ena ≤ Real.exp (-(γ * x)) := Real.exp_le_exp.mpr (by nlinarith [hx.2])
    have hnum_ge : D ≤ (1 - Ea) * Real.exp (γ * x) + (Real.exp (3 * γ * a) - 1) *
        Real.exp (-(γ * x)) := by
      have h1 : (1 - Ea) * Ea ≤ (1 - Ea) * Real.exp (γ * x) :=
        mul_le_mul_of_nonpos_left hex_le (by linarith)
      have h2 : (Ea ^ 3 - 1) * Ena ≤ (Ea ^ 3 - 1) * Real.exp (-(γ * x)) :=
        mul_le_mul_of_nonneg_left henx_ge (by nlinarith)
      rw [hE3]; dsimp only [D]; nlinarith [hEa_mul_Ena]
    have : (1 : ℝ) ≤ ψ x := by
      dsimp only [ψ, c_p, c_m]
      rw [show (1 - Ea) / D * Real.exp (γ * x) + (Real.exp (3 * γ * a) - 1) / D *
          Real.exp (-(γ * x)) =
          ((1 - Ea) * Real.exp (γ * x) + (Real.exp (3 * γ * a) - 1) * Real.exp (-(γ * x))) / D
          by ring]
      exact (one_le_div hD_pos).mpr hnum_ge
    linarith
  have hψ'a_le : ψ' a ≤ -2 * γ * Ea + 1 := by
    dsimp only [ψ', c_p, c_m]
    rw [show Real.exp (γ * a) = Ea from rfl, show Real.exp (-(γ * a)) = Ena from rfl, hE3,
      show γ * ((1 - Ea) / D * Ea - (Ea ^ 3 - 1) / D * Ena) =
        γ * ((1 - Ea) * Ea - (Ea ^ 3 - 1) * Ena) / D by ring,
      div_le_iff₀ hD_pos]
    have hident : (-2 * γ * Ea + 1) * D - γ * ((1 - Ea) * Ea - (Ea ^ 3 - 1) * Ena) =
        (1 - γ) * (Ea - 1) + (1 + γ) * (1 - Ena) +
          (2 * γ + γ * Ea ^ 2) * (Ea * Ena - 1) := by
      dsimp only [D]; ring
    have hpos1 : 0 ≤ (1 - γ) * (Ea - 1) := mul_nonneg (by linarith) (by linarith)
    have hpos2 : 0 ≤ (1 + γ) * (1 - Ena) := mul_nonneg (by linarith) (by linarith)
    rw [hEa_mul_Ena, sub_self, mul_zero, add_zero] at hident
    linarith
  by_contra hgt; push Not at hgt
  have hsub0a : Icc 0 a ⊆ Icc (-a) a := fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hψ_cont : Continuous ψ := Differentiable.continuous fun x ↦ (hψ_d1 x).differentiableAt
  let r : ℝ → ℝ := fun x ↦ ψ x / φ x
  have hr_cont : ContinuousOn r (Icc 0 a) :=
    hψ_cont.continuousOn.div (hφ.continuous.continuousOn.mono hsub0a)
      fun x hx ↦ (hφ_pos x (hsub0a hx)).ne'
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ha.le⟩ hr_cont
  have hrx₀_pos : 0 < r x₀ := div_pos (hψ_pos x₀ hx₀) (hφ_pos x₀ (hsub0a hx₀))
  set A₀ := (r x₀)⁻¹
  have hA₀_pos : 0 < A₀ := inv_pos.mpr hrx₀_pos
  have hle_φ : ∀ x ∈ Icc 0 a, A₀ * ψ x ≤ φ x := fun x hx ↦ by
    have hrx : ψ x / φ x ≤ r x₀ := hmax hx
    have h1 := (div_le_iff₀ (hφ_pos x (hsub0a hx))).mp hrx
    have h2 := mul_le_mul_of_nonneg_left h1 hA₀_pos.le
    rwa [← mul_assoc, inv_mul_cancel₀ hrx₀_pos.ne', one_mul] at h2
  have htouch : A₀ * ψ x₀ = φ x₀ := by
    dsimp [A₀, r]; rw [inv_div, div_mul_cancel₀ _ (hψ_pos x₀ hx₀).ne']
  rcases eq_or_lt_of_le hx₀.1 with hx₀_eq0 | hx₀_gt0
  · rw [← hx₀_eq0, hψ0] at htouch
    have hA₀_gt1 : 1 < A₀ := by
      nlinarith [Real.exp_pos (2 * γ * a)]
    have h_at_a := hle_φ a ⟨ha.le, le_rfl⟩
    rw [hψa, mul_one, hφ_a] at h_at_a
    linarith
  · rcases eq_or_lt_of_le hx₀.2 with hx₀_eqa | hx₀_lta
    · rw [hx₀_eqa, hψa, mul_one, hφ_a] at htouch
      have hψ_le_φ : ∀ x ∈ Icc 0 a, ψ x ≤ φ x := fun x hx ↦ by
        simpa [htouch] using hle_φ x hx
      have hφ_da : HasDerivAt φ (deriv φ a) a := (hφ.differentiable (by norm_num) a).hasDerivAt
      have hsl_φ : Tendsto (slope φ a) (𝓝[<] a) (𝓝 (deriv φ a)) :=
        (hasDerivAt_iff_tendsto_slope.mp hφ_da).mono_left
          (nhdsWithin_mono a fun _ (ht : _ < a) ↦ ht.ne)
      have hsl_ψ : Tendsto (slope ψ a) (𝓝[<] a) (𝓝 (ψ' a)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hψ_d1 a)).mono_left
          (nhdsWithin_mono a fun _ (ht : _ < a) ↦ ht.ne)
      have hdφa_le : deriv φ a ≤ ψ' a := le_of_tendsto_of_tendsto hsl_φ hsl_ψ <| by
        filter_upwards [Ico_mem_nhdsLT ha] with t ht
        rw [slope_def_field, slope_def_field, hφ_a, hψa]
        exact div_le_div_of_nonpos_of_le (by linarith [ht.2])
          (by linarith [hψ_le_φ t ⟨ht.1, ht.2.le⟩])
      have hEa_ge : γ * a + 1 ≤ Ea := Real.add_one_le_exp (γ * a)
      have h2γEa : 10 < 2 * γ * Ea := by
        have hθa : 10 < a * θ := (div_lt_iff₀ hθ_pos).mp ha_10θ
        have h1 : (θ / 2) * a < δ * a := mul_lt_mul_of_pos_right hδ_lo ha
        have h2 : δ * a ≤ γ * Ea := by
          calc δ * a = γ * (γ * a) := by rw [← hγ2]; ring
            _ ≤ γ * Ea := mul_le_mul_of_nonneg_left (by linarith only [hEa_ge]) hγ_pos.le
        linarith only [hθa, h1, h2]
      exact periodic_deriv_right_not_very_neg ha hφ hφ_pos hφ_na hφ_a hφ'_per heig hVlam_bd
        (by linarith only [hdφa_le, hψ'a_le, h2γEa])
    · have hx₀_oo : x₀ ∈ Ioo 0 a := ⟨hx₀_gt0, hx₀_lta⟩
      let d : ℝ → ℝ := fun x ↦ φ x - A₀ * ψ x
      have hd_min : IsLocalMin d x₀ :=
        Filter.eventually_of_mem (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2) fun t ht ↦ by
          dsimp [d]; linarith [hle_φ t ht, htouch]
      have hd_d1 : ∀ t, HasDerivAt d (deriv φ t - A₀ * ψ' t) t := fun t ↦
        (hφ.differentiable (by norm_num) t).hasDerivAt.sub ((hψ_d1 t).const_mul A₀)
      have hd_d2 : HasDerivAt (fun t ↦ deriv φ t - A₀ * ψ' t)
          (deriv (deriv φ) x₀ - A₀ * (δ * ψ x₀)) x₀ :=
        (hφ.differentiable_deriv_two x₀).hasDerivAt.sub ((hψ_d2 x₀).const_mul A₀)
      have hloc := ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin hd_min
        (Eventually.of_forall hd_d1) hd_d2
      have heig0 := heig x₀ (hsub0a hx₀)
      have hstrict0 := mul_lt_mul_of_pos_right (hV_strict x₀ hx₀) (hφ_pos x₀ (hsub0a hx₀))
      rw [← htouch] at heig0 hstrict0
      linarith [hloc.2, heig0, hstrict0, show A₀ * (δ * ψ x₀) = δ * (A₀ * ψ x₀) by ring]

private lemma slab_signedEigenvalue_bounds {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {s θ : ℝ} (hs : |s| ≤ 1) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 100)) :
    ∃ δ_θ > 0, ∀ {χ σ a c : ℝ} {u : ℝ → ℝ},
      0 < σ → |χ| * (σ ^ 2 + σ⁻¹) < δ_θ → 1 / δ_θ < a →
      IsSlabSolution K χ σ a 1 θ c u → 2 ≤ c →
      (∃ (lam : ℝ) (φ : ℝ → ℝ),
        ContDiff ℝ 2 φ ∧ (∀ x ∈ Icc (-a) a, 0 < φ x) ∧ φ (-a) = 1 ∧ φ a = 1 ∧
        deriv φ (-a) = deriv φ a ∧
        ∀ x ∈ Icc (-a) a,
          -(deriv (deriv φ) x) - slabSignedPotential s K χ σ a c u x * φ x = lam * φ x) ∧
      ∀ {lam : ℝ} {φ : ℝ → ℝ},
        ContDiff ℝ 2 φ → (∀ x ∈ Icc (-a) a, 0 < φ x) → φ (-a) = 1 → φ a = 1 →
        deriv φ (-a) = deriv φ a →
        (∀ x ∈ Icc (-a) a,
          -(deriv (deriv φ) x) - slabSignedPotential s K χ σ a c u x * φ x = lam * φ x) →
        0 ≤ lam ∧ φ 0 ≤ Real.exp (a / 2) := by
  have hθ_pos : 0 < θ := hθ.1
  have hθ4 : θ ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hθ.1, hθ.2.trans (by norm_num)⟩
  obtain ⟨C_K, hCK_pos, hpoinc_all⟩ := slab_poincare_c1_abs hK
  obtain ⟨δ_P, hδP_pos, hpoinc⟩ := hpoinc_all θ hθ4
  obtain ⟨δ_D, hδD_pos, _, hdecay⟩ := slab_exponential_decay_at hK hθ4
  have hlog_pos : 0 < Real.log (1 / θ) + 1 := by
    have := Real.log_pos ((one_lt_div hθ.1).mpr (show θ < 1 by linarith [hθ.2])); linarith
  let δ_θ : ℝ := min
    (min (θ / 144) (θ / (5 * C_K)))
    (min (min (δ_P / 2) (δ_D / 2))
         (min (fkppDecayRate / 24) (1 / (Real.log (1 / θ) + 1))))
  have hδ_pos : 0 < δ_θ := lt_min
    (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (div_pos fkppDecayRate_pos (by norm_num)) (by positivity)))
  refine ⟨δ_θ, hδ_pos, fun {χ σ a c u} hσ hsm ha hsol hc2 ↦ ?_⟩
  have hV_cont : ContinuousOn (slabSignedPotential s K χ σ a c u) (Icc (-a) a) :=
    continuousOn_slabSignedPotential hK hσ hsol
  refine ⟨exists_periodicPrincipalEigenpair hsol.a_pos hV_cont,
    fun {lam φ} hφ hφ_pos hφ_na hφ_a hφ'_per heig ↦ ?_⟩
  have hδ_le_144 : δ_θ ≤ θ / 144 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_CK : δ_θ ≤ θ / (5 * C_K) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_P : δ_θ ≤ δ_P / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le_D : δ_θ ≤ δ_D / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_le_fkpp : δ_θ ≤ fkppDecayRate / 24 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_log : δ_θ ≤ 1 / (Real.log (1 / θ) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσ_bds := sigma_sum_bounds hσ
  set η := |χ| * (1 + σ⁻¹)
  have hη_nn : 0 ≤ η := by positivity
  have hη_le : η ≤ 2 * δ_θ :=
    (mul_le_mul_of_nonneg_left hσ_bds.1 (abs_nonneg χ)).trans (by linarith)
  have hη2_le : |χ| * (1 + σ ^ 2) ≤ 2 * δ_θ :=
    (mul_le_mul_of_nonneg_left hσ_bds.2 (abs_nonneg χ)).trans (by linarith)
  have hη16 : η ≤ 1 / 16 := by linarith [hθ.2]
  have ha_inv_ge : ∀ {B : ℝ}, 0 < B → δ_θ ≤ 1 / B → B < a := fun {B} hB hle ↦
    ((le_div_iff₀ hδ_pos).mpr
      ((mul_le_mul_of_nonneg_left hle hB.le).trans_eq (mul_one_div_cancel hB.ne'))).trans_lt ha
  have ha_log1 : Real.log (1 / θ) + 1 < a := ha_inv_ge hlog_pos hδ_le_log
  obtain ⟨_, _, _, hu0, hu2, hv_bd, hvx_bd, hc_hi⟩ :=
    small_advection_slab_est hK hσ hη16 hθ le_rfl (by linarith) hsol
  have hP_small : C_K * |χ| * (1 + σ ^ 2) / θ ≤ 2 / 5 := by
    rw [div_le_iff₀ hθ.1]
    have h1 : C_K * (|χ| * (1 + σ ^ 2)) ≤ C_K * (2 * (θ / (5 * C_K))) :=
      mul_le_mul_of_nonneg_left (hη2_le.trans (by linarith)) hCK_pos.le
    have h2 : C_K * (2 * (θ / (5 * C_K))) = 2 / 5 * θ := by field_simp [hCK_pos.ne']
    linarith [show C_K * |χ| * (1 + σ ^ 2) = C_K * (|χ| * (1 + σ ^ 2)) by ring]
  have ha_P : 1 / δ_P < a :=
    (one_div_le_one_div_of_le hδ_pos (by linarith : δ_θ ≤ δ_P)).trans_lt ha
  have hpoinc_φ := hpoinc χ σ a c u hσ (by linarith) ha_P hsol φ
    hφ.continuous.continuousOn (hφ.continuous_deriv (by norm_num)).continuousOn
    (fun x _ ↦ (hφ.differentiable (by norm_num) x).hasDerivAt) (hφ_na.trans hφ_a.symm)
  have hlam_nn : 0 ≤ lam := signedEigenvalue_nonneg hK hs hσ hη_nn hη16 hc2 hc_hi hsol
    hv_bd hvx_bd hpoinc_φ hP_small hφ hφ_pos hφ_na hφ_a hφ'_per heig
  have ha_D : 1 / δ_D < a :=
    (one_div_le_one_div_of_le hδ_pos (by linarith : δ_θ ≤ δ_D)).trans_lt ha
  have hdec := hdecay χ σ a c u hσ (by linarith) ha_D hsol
  have hlam_lt : lam < θ / 4 := by
    have htent := picone_rayleigh_le_of_tent_bound hsol.a_pos hφ hφ_pos hV_cont heig
      (M := θ * Real.exp (-fkppDecayRate * (a / 2)) + 6 * η) fun x hx ↦ by
        have hV_hi := (neg_slabSignedPotential_bounds hs hη_nn hη16 hc2 hc_hi hv_bd hvx_bd x).2.2
        have hux := hdec x ⟨by linarith [hsol.a_pos, hx.1], hx.2⟩
        have hexp_le : Real.exp (-fkppDecayRate * x) ≤ Real.exp (-fkppDecayRate * (a / 2)) :=
          Real.exp_le_exp.mpr
            (by have := mul_le_mul_of_nonneg_left hx.1 fkppDecayRate_pos.le; linarith)
        linarith [mul_le_mul_of_nonneg_left hexp_le hθ.1.le]
    have ha_144θ : 144 / θ < a := ha_inv_ge (by positivity)
      (by simpa [one_div_div] using hδ_le_144)
    have hp1 : 48 / a ^ 2 < θ / 12 := by
      have ha_gt24 : 24 < a := by
        have : (14400 : ℝ) < 144 / θ := (lt_div_iff₀ hθ.1).mpr (by linarith [hθ.2])
        linarith
      have hθa : 24 < a * θ := (div_lt_iff₀ hθ.1).mp
        ((div_lt_div_of_pos_right (by norm_num : (24 : ℝ) < 144) hθ_pos).trans ha_144θ)
      have hmul : 24 * 24 < a * (a * θ) :=
        mul_lt_mul'' ha_gt24 hθa (by norm_num) (by norm_num)
      rw [div_lt_div_iff₀ (sq_pos_of_pos hsol.a_pos) (by norm_num)]
      linarith [show a * (a * θ) = θ * a ^ 2 by ring]
    have hp2 : θ * Real.exp (-fkppDecayRate * (a / 2)) < θ / 12 := by
      have ha_fkpp : 24 / fkppDecayRate < a := ha_inv_ge (div_pos (by norm_num) fkppDecayRate_pos)
        (by simpa [one_div_div] using hδ_le_fkpp)
      have h12 : 12 < fkppDecayRate * (a / 2) := by
        have := (div_lt_iff₀ fkppDecayRate_pos).mp ha_fkpp; linarith
      have hexp12 : 12 < Real.exp (fkppDecayRate * (a / 2)) := by
        linarith [Real.add_one_le_exp (fkppDecayRate * (a / 2))]
      have hexp_inv : Real.exp (-fkppDecayRate * (a / 2)) < 1 / 12 := by
        rw [neg_mul, Real.exp_neg]
        simpa [one_div] using inv_strictAnti₀ (by norm_num) hexp12
      have := mul_lt_mul_of_pos_left hexp_inv hθ.1; linarith
    have hp3 : 6 * η ≤ θ / 12 := by linarith
    linarith
  set V := slabSignedPotential s K χ σ a c u
  let g : ℝ → ℝ := fun x ↦ -lam - V x
  have hg_cont : ContinuousOn g (Icc 0 a) :=
    continuousOn_const.sub (hV_cont.mono (Icc_subset_Icc_left (by linarith [hsol.a_pos])))
  have hg_bdd : BddAbove (g '' Icc 0 a) := (isCompact_Icc.image_of_continuousOn hg_cont).bddAbove
  set M_g := sSup (g '' Icc 0 a)
  set δ := 2 * M_g
  have hδ_lo : θ / 2 < δ := by
    have hg0_le : g 0 ≤ M_g := le_csSup hg_bdd ⟨0, ⟨le_rfl, hsol.a_pos.le⟩, rfl⟩
    have hV0_lo := (neg_slabSignedPotential_bounds hs hη_nn hη16 hc2 hc_hi hv_bd hvx_bd 0).2.1
    dsimp only [g, V] at hg0_le; rw [hu0] at hV0_lo
    dsimp only [δ]; linarith
  have hδ_hi : δ < 3 * θ := by
    have hMg_le : M_g ≤ (13 / 12) * θ := csSup_le ⟨g 0, 0, ⟨le_rfl, hsol.a_pos.le⟩, rfl⟩ <| by
      rintro _ ⟨x, hx, rfl⟩
      have hVx_hi := (neg_slabSignedPotential_bounds hs hη_nn hη16 hc2 hc_hi hv_bd hvx_bd x).2.2
      have hux_θ := hsol.le_theta_of_mem_Icc_zero hx
      dsimp only [g, V]; linarith
    dsimp only [δ]; linarith [hθ.1]
  have hδ_16 : δ < 1 / 16 := by linarith [hθ.2]
  have hV_strict : ∀ x ∈ Icc 0 a, -δ < lam + V x := fun x hx ↦ by
    have hgx_le : g x ≤ M_g := le_csSup hg_bdd ⟨x, hx, rfl⟩
    dsimp only [g, δ] at hgx_le ⊢; linarith [hθ.1]
  have hVlam_bd : ∀ x ∈ Icc (-a) a, |V x + lam| ≤ 3 := fun x hx ↦ by
    have hb := (neg_slabSignedPotential_bounds hs hη_nn hη16 hc2 hc_hi hv_bd hvx_bd x).2
    have hux_nn := hsol.nonneg hx; have hux_2 := hu2 x hx
    exact abs_le.mpr ⟨by dsimp [V]; linarith [hθ.2], by dsimp [V]; linarith [hθ.2]⟩
  have ha_144θ : 144 / θ < a := ha_inv_ge (by positivity)
    (by simpa [one_div_div] using hδ_le_144)
  have ha_10θ : 10 / θ < a :=
    (div_lt_div_of_pos_right (by norm_num : (10 : ℝ) < 144) hθ_pos).trans ha_144θ
  have hφ0_le := barrier_at_zero_le_exp hsol.a_pos hθ.1 ha_10θ hδ_lo hδ_16 hV_strict
    hφ hφ_pos hφ_na hφ_a hφ'_per heig hVlam_bd
  have h2sqrt : 2 * Real.sqrt δ < 1 / 2 := by
    have h1 : Real.sqrt δ < 1 / 4 := by
      have h16 : (1 / 16 : ℝ) = (1 / 4) ^ 2 := by norm_num
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4), ← h16]
      exact Real.sqrt_lt_sqrt (by linarith) hδ_16
    linarith
  exact ⟨hlam_nn, hφ0_le.trans (Real.exp_le_exp.mpr
    (by have := mul_le_mul_of_nonneg_right h2sqrt.le hsol.a_pos.le; linarith only [this]))⟩

/-- **Nonnegativity and growth bound for the periodic eigenvalue problem (`l:eigenvalue`)**:
for any `θ ∈ (0, 1 / 100)`, there exists `δ_θ > 0` depending only on `K` and `θ` such that
whenever `0 < σ`, `|χ| (σ² + σ⁻¹) < δ_θ`, `1 / δ_θ < a`, `(c, u)` is a `τ = 1` finite-slab
solution, and `2 ≤ c`, a positive periodic `C²` eigenpair `(lam, φ)` for `slabPotential` exists on
`[-a, a]` and every such eigenpair satisfies `0 ≤ lam` and `φ 0 ≤ exp (a / 2)`. -/
theorem slab_eigenvalue_bounds {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 100)) :
    ∃ δ_θ > 0, ∀ {χ σ a c : ℝ} {u : ℝ → ℝ},
      0 < σ → |χ| * (σ ^ 2 + σ⁻¹) < δ_θ → 1 / δ_θ < a →
      IsSlabSolution K χ σ a 1 θ c u → 2 ≤ c →
      (∃ (lam : ℝ) (φ : ℝ → ℝ),
        ContDiff ℝ 2 φ ∧ (∀ x ∈ Icc (-a) a, 0 < φ x) ∧ φ (-a) = 1 ∧ φ a = 1 ∧
        deriv φ (-a) = deriv φ a ∧
        ∀ x ∈ Icc (-a) a,
          -(deriv (deriv φ) x) - slabPotential K χ σ a c u x * φ x = lam * φ x) ∧
      ∀ {lam : ℝ} {φ : ℝ → ℝ},
        ContDiff ℝ 2 φ → (∀ x ∈ Icc (-a) a, 0 < φ x) → φ (-a) = 1 → φ a = 1 →
        deriv φ (-a) = deriv φ a →
        (∀ x ∈ Icc (-a) a,
          -(deriv (deriv φ) x) - slabPotential K χ σ a c u x * φ x = lam * φ x) →
        0 ≤ lam ∧ φ 0 ≤ Real.exp (a / 2) := by
  simpa only [slabSignedPotential_one] using
    slab_signedEigenvalue_bounds (s := 1) hK (by norm_num) hθ

/-- **Nonnegativity and growth bound for the transformed periodic eigenvalue problem
(`l:eigenvalue`)**: identical statement to `slab_eigenvalue_bounds` for the exact Liouville
integrating-factor potential `slabTransformedPotential`. -/
theorem slab_transformedEigenvalue_bounds {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 100)) :
    ∃ δ_θ > 0, ∀ {χ σ a c : ℝ} {u : ℝ → ℝ},
      0 < σ → |χ| * (σ ^ 2 + σ⁻¹) < δ_θ → 1 / δ_θ < a →
      IsSlabSolution K χ σ a 1 θ c u → 2 ≤ c →
      (∃ (lam : ℝ) (φ : ℝ → ℝ),
        ContDiff ℝ 2 φ ∧ (∀ x ∈ Icc (-a) a, 0 < φ x) ∧ φ (-a) = 1 ∧ φ a = 1 ∧
        deriv φ (-a) = deriv φ a ∧
        ∀ x ∈ Icc (-a) a,
          -(deriv (deriv φ) x) - slabTransformedPotential K χ σ a c u x * φ x = lam * φ x) ∧
      ∀ {lam : ℝ} {φ : ℝ → ℝ},
        ContDiff ℝ 2 φ → (∀ x ∈ Icc (-a) a, 0 < φ x) → φ (-a) = 1 → φ a = 1 →
        deriv φ (-a) = deriv φ a →
        (∀ x ∈ Icc (-a) a,
          -(deriv (deriv φ) x) - slabTransformedPotential K χ σ a c u x * φ x = lam * φ x) →
        0 ≤ lam ∧ φ 0 ≤ Real.exp (a / 2) := by
  simpa only [slabSignedPotential_neg_one] using
    slab_signedEigenvalue_bounds (s := -1) hK (by norm_num) hθ

/-! ### 3. Proposition `p:slow`: Finite-Slab Speed Upper Bound `c ≤ 2` -/

/-- **Finite-slab slow speed upper bound (`p:slow`)**: for any `θ ∈ (0, 1 / 100)`, there exists
`δ_θ > 0` depending only on `K` and `θ` such that whenever `0 < σ`, `|χ| (σ² + σ⁻¹) < δ_θ`,
`1 / δ_θ < a`, and `(c, u)` is a `τ = 1` finite-slab solution, `c ≤ 2`. -/
theorem slab_slow_speed_upper {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 100)) :
    ∃ δ_θ > 0, ∀ {χ σ a c : ℝ} {u : ℝ → ℝ},
      0 < σ → |χ| * (σ ^ 2 + σ⁻¹) < δ_θ → 1 / δ_θ < a →
      IsSlabSolution K χ σ a 1 θ c u → c ≤ 2 := by
  have hθ_pos : 0 < θ := hθ.1
  obtain ⟨δ_eig, hδ_eig_pos, heig_all⟩ := slab_transformedEigenvalue_bounds hK hθ
  have hlog_pos : 0 < Real.log (1 / θ) + 1 := by
    have := Real.log_pos ((one_lt_div hθ.1).mpr (show θ < 1 by linarith [hθ.2])); linarith
  let δ_θ : ℝ := min (min δ_eig (1 / 32)) (min (θ / 4) (1 / (Real.log (1 / θ) + 1)))
  have hδ_pos : 0 < δ_θ := lt_min (lt_min hδ_eig_pos (by norm_num))
    (lt_min (by positivity) (by positivity))
  refine ⟨δ_θ, hδ_pos, fun {χ σ a c u} hσ hsm ha hsol ↦ ?_⟩
  by_contra hc_gt; push Not at hc_gt
  have hδ_eig : δ_θ ≤ δ_eig := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_32 : δ_θ ≤ 1 / 32 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_θ4 : δ_θ ≤ θ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_log : δ_θ ≤ 1 / (Real.log (1 / θ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have ha_eig : 1 / δ_eig < a := (one_div_le_one_div_of_le hδ_pos hδ_eig).trans_lt ha
  have h_eig := heig_all hσ (hsm.trans_le hδ_eig) ha_eig hsol hc_gt.le
  obtain ⟨lam, φ, hφ, hφ_pos, hφ_na, hφ_a, hφ'_per, heig⟩ := h_eig.1
  obtain ⟨hlam_nn, hφ0_le⟩ := h_eig.2 hφ hφ_pos hφ_na hφ_a hφ'_per heig
  have ha_log : Real.log (1 / θ) < a := by
    have : Real.log (1 / θ) + 1 ≤ 1 / δ_θ := (le_div_iff₀ hδ_pos).mpr <|
      (mul_le_mul_of_nonneg_left hδ_log hlog_pos.le).trans_eq (mul_one_div_cancel hlog_pos.ne')
    linarith
  have hη16 : |χ| * (1 + σ⁻¹) ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left (sigma_sum_bounds hσ).1 (abs_nonneg χ)).trans (by linarith)
  obtain ⟨_, _, _, hu0, _, hv_bd, _, _⟩ :=
    small_advection_slab_est hK hσ le_rfl hθ hη16 ha_log hsol
  obtain ⟨hw_cont, hw0, hwa, hwna, hw_diff, hdw_cont, hw_ode⟩ :=
    slabTransformedProfile_props hK hσ hsol
  set w := slabTransformedProfile K χ σ a c u
  rw [hu0] at hw0
  have ha_pos := hsol.a_pos
  let q : ℝ → ℝ := fun x ↦ w x / φ x
  have hq_cont : ContinuousOn q (Icc (-a) a) :=
    hw_cont.div hφ.continuous.continuousOn fun x hx ↦ (hφ_pos x hx).ne'
  obtain ⟨x₀, hx₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, by linarith, ha_pos.le⟩ hq_cont
  set A₀ := q x₀
  have hA₀_pos : 0 < A₀ :=
    lt_of_lt_of_le (by dsimp [q]; rw [hw0]; exact div_pos hθ.1 (hφ_pos 0 ⟨by linarith, ha_pos.le⟩))
      (hmax ⟨by linarith, ha_pos.le⟩)
  let h : ℝ → ℝ := fun x ↦ A₀ * φ x - w x
  have hh_cont : ContinuousOn h (Icc (-a) a) :=
    (continuousOn_const.mul hφ.continuous.continuousOn).sub hw_cont
  have hh_nn : ∀ x ∈ Icc (-a) a, 0 ≤ h x := fun x hx ↦ by
    have := (div_le_iff₀ (hφ_pos x hx)).mp (hmax hx)
    dsimp [h]; linarith
  have hh_x₀ : h x₀ = 0 := by
    dsimp [h, A₀, q]; rw [div_mul_cancel₀ _ (hφ_pos x₀ hx₀).ne', sub_self]
  rcases eq_or_lt_of_le hx₀.2 with rfl | hx₀_lt_a
  · dsimp [A₀, q] at hA₀_pos; rw [hwa, zero_div] at hA₀_pos; exact lt_irrefl 0 hA₀_pos
  · rcases eq_or_lt_of_le hx₀.1 with rfl | hx₀_gt_na
    · have hA₀_eq : A₀ = w (-a) := by dsimp [A₀, q]; rw [hφ_na, div_one]
      obtain ⟨hv_c, _, _⟩ := slabAdvection_reg hK hσ hsol
      have hint_le : ∫ y in (-a)..0, slabAdvection K χ σ a u y ≤ a / 2 := by
        calc ∫ y in (-a)..0, slabAdvection K χ σ a u y
            ≤ ∫ _ in (-a)..0, (1 / 2 : ℝ) :=
              integral_mono_on (by linarith) (hv_c.intervalIntegrable _ _) intervalIntegrable_const
                fun y _ ↦ (le_abs_self _).trans ((hv_bd y).trans (by norm_num))
          _ = a / 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hw_na_le : w (-a) ≤ Real.exp (-3 * a / 4) := by
        rw [hwna]
        exact Real.exp_le_exp.mpr
          (by have := mul_lt_mul_of_pos_right hc_gt ha_pos; linarith only [this, hint_le])
      have hθ_le : θ ≤ Real.exp (-a / 4) := by
        have h0_nn := hh_nn 0 ⟨by linarith, ha_pos.le⟩
        dsimp [h] at h0_nn; rw [hw0, hA₀_eq] at h0_nn
        calc θ ≤ w (-a) * φ 0 := by linarith
          _ ≤ Real.exp (-3 * a / 4) * Real.exp (a / 2) :=
              mul_le_mul hw_na_le hφ0_le (hφ_pos 0 ⟨by linarith, ha_pos.le⟩).le (Real.exp_pos _).le
          _ = Real.exp (-a / 4) := by rw [← Real.exp_add]; congr 1; ring
      have ha_4θ : 4 / θ < a := by
        have : 4 / θ ≤ 1 / δ_θ := (div_le_div_iff₀ hθ.1 hδ_pos).mpr
          (by linarith [mul_le_mul_of_nonneg_left hδ_θ4 (by norm_num : (0 : ℝ) ≤ 4)])
        linarith
      have h1θ_lt : 1 / θ < Real.exp (a / 4) := by
        have h1θ_a4 : 1 / θ < a / 4 := by
          rw [div_lt_div_iff₀ hθ.1 (by norm_num)]
          linarith [(div_lt_iff₀ hθ.1).mp ha_4θ]
        linarith [Real.add_one_le_exp (a / 4)]
      have hmul1 : 1 < θ * Real.exp (a / 4) := by
        have := mul_lt_mul_of_pos_left h1θ_lt hθ.1
        rwa [mul_one_div_cancel hθ.1.ne'] at this
      have hmul2 : θ * Real.exp (a / 4) ≤ 1 := by
        calc θ * Real.exp (a / 4) ≤ Real.exp (-a / 4) * Real.exp (a / 4) :=
              mul_le_mul_of_nonneg_right hθ_le (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, show -a / 4 + a / 4 = 0 by ring, Real.exp_zero]
      linarith
    · have hx₀_oo : x₀ ∈ Ioo (-a) a := ⟨hx₀_gt_na, hx₀_lt_a⟩
      set V := slabTransformedPotential K χ σ a c u
      have hV_cont : ContinuousOn V (Icc (-a) a) := by
        dsimp only [V]; rw [← slabSignedPotential_neg_one]
        exact continuousOn_slabSignedPotential hK hσ hsol
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont.neg
      set M := max M₀ 0 + 1
      have hM_pos : 0 < M := by linarith [le_max_right M₀ 0]
      have hh_diff : ∀ x ∈ Ioo (-a) a,
          HasDerivAt h (deriv h x) x ∧ HasDerivAt (deriv h) (deriv (deriv h) x) x := fun x hx ↦ by
        have hd1 : HasDerivAt h (A₀ * deriv φ x - deriv w x) x :=
          ((hφ.differentiable (by norm_num) x).hasDerivAt.const_mul A₀).sub (hw_diff x hx).1
        have hd1_eq : ∀ᶠ y in 𝓝 x, deriv h y = A₀ * deriv φ y - deriv w y :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
            (((hφ.differentiable (by norm_num) y).hasDerivAt.const_mul A₀).sub
              (hw_diff y hy).1).deriv
        have hd2 : HasDerivAt (deriv h) (A₀ * deriv (deriv φ) x - deriv (deriv w) x) x :=
          (((hφ.differentiable_deriv_two x).hasDerivAt.const_mul A₀).sub
            (hw_diff x hx).2).congr_of_eventuallyEq hd1_eq
        exact ⟨by rw [hd1.deriv]; exact hd1, by rw [hd2.deriv]; exact hd2⟩
      have hdh_x₀ : deriv h x₀ = 0 := IsLocalMin.hasDerivAt_eq_zero
        (Filter.eventually_of_mem (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2) fun t ht ↦ by
          rw [hh_x₀]; exact hh_nn t ht)
        (hh_diff x₀ hx₀_oo).1
      have hh_oo_zero : ∀ y ∈ Ioo x₀ a, h y = 0 := fun y hy ↦ by
        have hsub : Icc x₀ y ⊆ Icc (-a) a := fun z hz ↦ ⟨hx₀_oo.1.le.trans hz.1, hz.2.trans hy.2.le⟩
        have hdh_c : ContinuousOn (deriv h) (Icc x₀ y) :=
          ((continuousOn_const.mul ((hφ.continuous_deriv (by norm_num)).continuousOn.mono hsub)).sub
            (hdw_cont x₀ y hx₀_oo.1 hy.2)).congr fun z hz ↦ by
              have hz_oo : z ∈ Ioo (-a) a := ⟨hx₀_oo.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
              exact (((hφ.differentiable (by norm_num) z).hasDerivAt.const_mul A₀).sub
                (hw_diff z hz_oo).1).deriv
        refine eq_zero_of_nonneg_of_deriv2_le hy.1 (hh_cont.mono hsub) hdh_c
          (fun z hz ↦ hh_diff z ⟨hx₀_oo.1.trans hz.1, hz.2.trans hy.2⟩)
          (fun z hz ↦ hh_nn z (hsub hz)) hh_x₀ hdh_x₀ ⟨M, hM_pos, fun z hz ↦ ?_⟩ y
          ⟨hy.1.le, le_rfl⟩
        have hz_oo : z ∈ Ioo (-a) a := ⟨hx₀_oo.1.trans hz.1, hz.2.trans hy.2⟩
        have hz_cc : z ∈ Icc (-a) a := Ioo_subset_Icc_self hz_oo
        have hdd_eq : deriv (deriv h) z = A₀ * deriv (deriv φ) z - deriv (deriv w) z := by
          have hd1_eq : ∀ᶠ t in 𝓝 z, deriv h t = A₀ * deriv φ t - deriv w t :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz_oo) fun t ht ↦
              (((hφ.differentiable (by norm_num) t).hasDerivAt.const_mul A₀).sub
                (hw_diff t ht).1).deriv
          exact ((((hφ.differentiable_deriv_two z).hasDerivAt.const_mul A₀).sub
            (hw_diff z hz_oo).2).congr_of_eventuallyEq hd1_eq).deriv
        have hddφ := heig z hz_cc; have hddw := hw_ode z hz_oo
        have hdd_le : deriv (deriv h) z ≤ (-V z) * h z := by
          have hlam_pos : 0 ≤ A₀ * lam * φ z :=
            mul_nonneg (mul_nonneg hA₀_pos.le hlam_nn) (hφ_pos z hz_cc).le
          rw [hdd_eq]; dsimp only [h, V] at hddφ hddw ⊢
          have hmulφ := congrArg (fun t ↦ A₀ * t) hddφ
          linarith only [hmulφ, hddw, hlam_pos]
        have hVz_le : -V z ≤ M := by
          have h1 := hM₀ z hz_cc; rw [Real.norm_eq_abs] at h1
          exact (le_abs_self _).trans (h1.trans ((le_max_left M₀ 0).trans (by dsimp [M]; linarith)))
        exact hdd_le.trans (mul_le_mul_of_nonneg_right hVz_le (hh_nn z hz_cc))
      have hclosed : IsClosed (Icc (-a) a ∩ h ⁻¹' {0}) :=
        hh_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hsub_zero : Icc x₀ a ⊆ Icc (-a) a ∩ h ⁻¹' {0} := by
        rw [← closure_Ioo hx₀_oo.2.ne]
        exact closure_minimal
          (fun y hy ↦ ⟨⟨hx₀_oo.1.le.trans hy.1.le, hy.2.le⟩, hh_oo_zero y hy⟩) hclosed
      have hha0 : h a = 0 := (hsub_zero ⟨hx₀_oo.2.le, le_rfl⟩).2
      dsimp [h] at hha0; rw [hφ_a, hwa, mul_one, sub_zero] at hha0; linarith

/-! ### 4. Theorem `thm:slow`: Minimal-Speed Slow Traveling Waves of Speed `c = 2` -/

/-- **Slow minimal-speed traveling wave (`thm:slow`)**: for any admissible chemotaxis kernel `K`,
there exists `ε₀ > 0` such that whenever `0 < σ` and `|χ| (σ⁻¹ + σ²) < ε₀`, there exists a
minimal-speed traveling wave `(2, u)` of exact speed `c = 2`. -/
theorem exists_slow_minimalSpeedTravelingWave {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) :
    ∃ ε₀ > 0, ∀ {χ σ : ℝ},
      0 < σ → |χ| * (σ⁻¹ + σ ^ 2) < ε₀ →
      ∃ u : ℝ → ℝ, IsMinimalSpeedTravelingWave K χ σ 2 u := by
  let θ : ℝ := 1 / 200
  have hθ : θ ∈ Ioo (0 : ℝ) (1 / 100) := ⟨by norm_num, by norm_num⟩
  obtain ⟨δ_slow, hδ_slow_pos, hslow⟩ := slab_slow_speed_upper hK hθ
  let ε₀ : ℝ := min δ_slow (1 / 128)
  have hε₀_pos : 0 < ε₀ := lt_min hδ_slow_pos (by norm_num)
  refine ⟨ε₀, hε₀_pos, fun {χ σ} hσ hsm ↦ ?_⟩
  have hsm_comm : |χ| * (σ ^ 2 + σ⁻¹) < ε₀ := by rwa [add_comm]
  have hsm64 : |χ| * (1 + σ⁻¹) ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_left (sigma_sum_bounds hσ).1 (abs_nonneg χ)).trans
      (by linarith [min_le_right δ_slow (1 / 128)])
  have hsm16 : |χ| * (1 + σ⁻¹) ≤ 1 / 16 := hsm64.trans (by norm_num)
  let A₀ : ℝ := max (1 / δ_slow) (max (2 * Real.pi + 1) (Real.log (1 / θ))) + 1
  let aSeq : ℕ → ℝ := fun n ↦ A₀ + n
  have ha_tend : Tendsto aSeq atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have hseq_ex : ∀ n : ℕ, ∃ c : ℝ, ∃ u : ℝ → ℝ,
      IsSlabSolution K χ σ (aSeq n) 1 θ c u ∧ 1 ≤ c ∧ c ≤ 2 := fun n ↦ by
    have ha_max : max (2 * Real.pi + 1) (Real.log (1 / θ)) < aSeq n := by
      dsimp [aSeq, A₀]
      linarith [le_max_right (1 / δ_slow) (max (2 * Real.pi + 1) (Real.log (1 / θ))),
        Nat.cast_nonneg (α := ℝ) n]
    have ha_slow : 1 / δ_slow < aSeq n := by
      dsimp [aSeq, A₀]
      linarith [le_max_left (1 / δ_slow) (max (2 * Real.pi + 1) (Real.log (1 / θ))),
        Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨c, u, hsol, hc1, _, _⟩ := exists_slabSolution_uniform_small hK hσ hsm64 hθ ha_max
    exact ⟨c, u, hsol, hc1, hslow hσ (hsm_comm.trans_le (min_le_left _ _)) ha_slow hsol⟩
  choose cSeq uSeq hsolSeq hc1Seq hc2Seq using hseq_ex
  have ha0_log : Real.log (1 / θ) < aSeq 0 := by
    dsimp [aSeq, A₀]
    linarith [le_max_right (1 / δ_slow) (max (2 * Real.pi + 1) (Real.log (1 / θ))),
      le_max_right (2 * Real.pi + 1) (Real.log (1 / θ))]
  obtain ⟨_, hχσ_lt, hθ_slab, _, _, _, _, _⟩ :=
    small_advection_slab_est hK hσ le_rfl hθ hsm16 ha0_log (hsolSeq 0)
  obtain ⟨c, u, htw, _, hc_le2⟩ := exists_travelingWave_of_slab_seq hK hσ hχσ_lt hθ.1 hθ_slab
    ha_tend hsolSeq (fun n ↦ ⟨hc1Seq n, hc2Seq n⟩)
  have hc_eq : c = 2 := le_antisymm hc_le2 (travelingWave_speed_ge_two hK hσ hχσ_lt htw)
  subst hc_eq
  exact ⟨u, (isMinimalSpeedTravelingWave_iff K χ σ 2 u).mpr
    ⟨htw, fun _ _ htw' ↦ travelingWave_speed_ge_two hK hσ hχσ_lt htw'⟩⟩

/-- **Existence of a slow speed-`2` traveling wave (`thm:slow`)**: for any admissible chemotaxis
kernel `K`, there exists `ε₀ > 0` such that whenever `0 < σ` and `|χ| (σ⁻¹ + σ²) < ε₀`, there
exists a traveling wave solution `(2, u)` of speed `c = 2`. -/
theorem exists_slow_travelingWave {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) :
    ∃ ε₀ > 0, ∀ {χ σ : ℝ},
      0 < σ → |χ| * (σ⁻¹ + σ ^ 2) < ε₀ →
      ∃ u : ℝ → ℝ, IsTravelingWave K χ σ 2 u := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_slow_minimalSpeedTravelingWave hK
  refine ⟨ε₀, hε₀, fun hσ hsm ↦ ?_⟩
  obtain ⟨u, hu⟩ := h hσ hsm
  exact ⟨u, ((isMinimalSpeedTravelingWave_iff _ _ _ _ _).mp hu).1⟩

/-- Concrete intended-domain instantiation of `thm:slow` (`exists_slow_minimalSpeedTravelingWave`)
for the Keller--Segel exponential chemotaxis kernel `kellerSegelKernel`. -/
theorem kellerSegel_slow_minimalSpeedTravelingWave :
    ∃ ε₀ > 0, ∀ {χ σ : ℝ},
      0 < σ → |χ| * (σ⁻¹ + σ ^ 2) < ε₀ →
      ∃ u : ℝ → ℝ, IsMinimalSpeedTravelingWave kellerSegelKernel χ σ 2 u :=
  exists_slow_minimalSpeedTravelingWave isAdmissibleKernel_kellerSegelKernel

end Papers.arxiv_2102_06065
