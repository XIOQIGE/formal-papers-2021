module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Sickotra, "Solitons: Kinks,
   Collisions and Breathers", arXiv:2103.12916 (v1), https://arxiv.org/abs/2103.12916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2103_12916.Defs
public import Papers.arxiv_2103_12916.SingleKinks

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2103_12916.Basic
import Papers.arxiv_2103_12916.Breathers
import Papers.arxiv_2103_12916.ConservationAndLorentz
import Papers.arxiv_2103_12916.MovingBreathersBounds
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Moving Sine–Gordon Breathers, Relativistic Energy–Momentum, and Binding Energy

This module formalizes Section 5.2.2 of *Solitons: Kinks, Collisions and Breathers*
(`arXiv:2103.12916v1`), covering:

* The Lorentz-boosted moving Sine–Gordon breather `movingSGBreather ω v` (eq. \eqref{boostedb})
  and its global classical PDE verification `IsSineGordonSol (movingSGBreather ω v)`.
* Tilted space-time slice conservation of the Sine–Gordon stress-energy components
  `(ℰ - α 𝒫)` and `(𝒫 - α 𝒮)`, yielding exact field-theoretic evaluations of the total energy
  `totalEnergy sgPotential (movingSGBreather ω v) t = 16 γ √(1 - ω²)` (eq. \eqref{breathereng})
  and total momentum `totalMomentum (movingSGBreather ω v) t = 16 γ v √(1 - ω²)`
  (eq. \eqref{breathermom}) for every `ω ∈ (-1, 1) \ {0}`, `v ∈ (-1, 1)`, and `t ∈ ℝ`.
* Positivity of moving breather energy `E_B > 0`, the relativistic mass-shell invariant
  `E_B² - P_B² = (16 √(1 - ω²))²`, and the positive binding energy relative to a separated
  moving kink–antikink pair `2 E_sgKink - E_B = 16 γ (1 - √(1 - ω²)) > 0`.
* Refutation of the three typographical formulas in Section 5.2.2 (`E_B = 2 M γ`,
  `E_bind = 2 M - E_B` with unboosted `2 M = 16`, and `P_B = 2 M γ v`).

## Main declarations

* `Papers.arxiv_2103_12916.movingSGBreather`: Lorentz-boosted moving breather field.
* `Papers.arxiv_2103_12916.isSineGordonSol_movingSGBreather`: global Sine–Gordon PDE theorem.
* `Papers.arxiv_2103_12916.totalEnergy_movingSGBreather`,
  `Papers.arxiv_2103_12916.totalMomentum_movingSGBreather`: genuine field-theoretic energy and
  momentum integrals.
* `Papers.arxiv_2103_12916.totalEnergy_movingSGBreather_pos`,
  `Papers.arxiv_2103_12916.energy_sq_sub_momentum_sq_movingSGBreather`,
  `Papers.arxiv_2103_12916.movingSGBreather_binding_energy_eq`,
  `Papers.arxiv_2103_12916.movingSGBreather_binding_energy_pos`: dispersion and binding energy.
* `Papers.arxiv_2103_12916.erratum_breather_energy_two_M_gamma`,
  `Papers.arxiv_2103_12916.erratum_breather_binding_unboosted`,
  `Papers.arxiv_2103_12916.erratum_breather_momentum_two_M_gamma_v`: Section 5.2.2
  formalization-notes refutations.

## Source correspondence

* `solitons_project_sickotra_arXiv.tex`, Section 5.2.2 (`\subsubsection{Moving Breathers \&
  Breather Energy}`, lines 1058–1083, eqs. \eqref{boostedb}–\eqref{breathermom}).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_12916

open Filter MeasureTheory Set
open scoped Topology

private theorem one_sub_sq_pos {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) : 0 < 1 - ω ^ 2 := by
  nlinarith [hω.1, hω.2]

/-! ### Moving Sine–Gordon Breather Definition and Global PDE Theorem -/

section MovingBreatherPDE

/-- The Lorentz-boosted moving Sine–Gordon breather (eq. \eqref{boostedb}):
`ū(x, t) = u_breather(γ (x - v t), γ (t - v x))`. -/
def movingSGBreather (ω v : ℝ) : ℝ → ℝ → ℝ :=
  lorentzBoostField v (sgBreather ω)

/-- Explicit closed-form evaluation of `movingSGBreather` (eq. \eqref{boostedb}). -/
theorem movingSGBreather_apply (ω v x t : ℝ) :
    movingSGBreather ω v x t =
      4 * Real.arctan
        ((Real.sqrt (1 - ω ^ 2) / ω) *
          (Real.sin (ω * lorentzGamma v * (t - v * x)) /
            Real.cosh (Real.sqrt (1 - ω ^ 2) * lorentzGamma v * (x - v * t)))) := by
  simp only [movingSGBreather, lorentzBoostField_apply, sgBreather_apply, mul_assoc]

/-- **Moving Sine–Gordon breather PDE theorem**: for `ω ∈ (-1, 1) \ {0}` and `v ∈ (-1, 1)`,
`movingSGBreather ω v` solves the Sine–Gordon equation globally on `ℝ × ℝ`. -/
theorem isSineGordonSol_movingSGBreather {ω v : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) :
    IsSineGordonSol (movingSGBreather ω v) := by
  rw [isSineGordonSol_def, movingSGBreather,
    isKleinGordonSol_lorentzBoost_iff (contDiff_sgBreather ω) hv, ← isSineGordonSol_def]
  exact isSineGordonSol_sgBreather hω hω0

end MovingBreatherPDE

/-! ### Uniform Spatial Decay and Stress-Energy Slice Conservation -/

section StressEnergyTiltedSlices

private theorem hasDerivAt_tilted_slice_alpha {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (t₀ y α : ℝ) :
    HasDerivAt (fun a ↦ G (y, t₀ + a * y))
      (y * deriv (fun r ↦ G (y, r)) (t₀ + α * y)) α := by
  have hc : HasDerivAt (fun a : ℝ ↦ (y, t₀ + a * y)) (0, y) α := by
    have h2 : HasDerivAt (fun a : ℝ ↦ t₀ + a * y) y α := by
      simpa using ((hasDerivAt_id' α).mul_const y).const_add t₀
    exact (hasDerivAt_const α y).prodMk h2
  have hG' : DifferentiableAt ℝ (Function.uncurry fun z r ↦ G (z, r)) (y, t₀ + α * y) :=
    hG.differentiable one_ne_zero _
  have hsplit : ((0, y) : ℝ × ℝ) = (0 : ℝ) • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine ((hG.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt α hc).congr_deriv ?_
  change fderiv ℝ (Function.uncurry fun z r ↦ G (z, r)) (y, t₀ + α * y) (0, y) = _
  rw [hsplit, map_add, map_smul, map_smul,
    ← (TauCeti.hasDerivAt_timeSlice_uncurry hG').deriv]
  simp [smul_eq_mul]

private theorem hasDerivAt_tilted_slice_y {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (t₀ α y : ℝ) :
    HasDerivAt (fun z ↦ G (z, t₀ + α * z))
      (deriv (fun z ↦ G (z, t₀ + α * y)) y + α * deriv (fun r ↦ G (y, r)) (t₀ + α * y)) y := by
  have hc : HasDerivAt (fun z : ℝ ↦ (z, t₀ + α * z)) (1, α) y := by
    have h2 : HasDerivAt (fun z : ℝ ↦ t₀ + α * z) α y := by
      simpa using ((hasDerivAt_id' y).const_mul α).const_add t₀
    exact (hasDerivAt_id' y).prodMk h2
  have hG' : DifferentiableAt ℝ (Function.uncurry fun z r ↦ G (z, r)) (y, t₀ + α * y) :=
    hG.differentiable one_ne_zero _
  have hsplit : ((1, α) : ℝ × ℝ) = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + α • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine ((hG.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y hc).congr_deriv ?_
  change fderiv ℝ (Function.uncurry fun z r ↦ G (z, r)) (y, t₀ + α * y) (1, α) = _
  rw [hsplit, map_add, map_smul, map_smul,
    ← (TauCeti.hasDerivAt_parameterCurve_uncurry hG').deriv,
    ← (TauCeti.hasDerivAt_timeSlice_uncurry hG').deriv]
  simp [smul_eq_mul]

private theorem breather_stress_div_y {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (y s : ℝ) :
    deriv (fun z ↦ breatherP ω z s) y = -deriv (fun r ↦ breatherE ω y r) s ∧
    deriv (fun z ↦ breatherS ω z s) y = -deriv (fun r ↦ breatherP ω y r) s := by
  have hu := contDiff_sgBreather ω
  have hsol := (isSineGordonSol_def _).mp (isSineGordonSol_sgBreather hω hω0)
  have hE := (hasDerivAt_energyDensity_t_eq_deriv_flux_x hu contDiff_sgPotential hsol y s).deriv
  have hP := (hasDerivAt_momentumDensity_t_eq_deriv_flux_x hu contDiff_sgPotential hsol y s).deriv
  have hP_fn : (fun z ↦ breatherP ω z s) =
      fun z ↦ -(deriv (fun r ↦ sgBreather ω z r) s * deriv (fun w ↦ sgBreather ω w s) z) := by
    ext z
    rw [breatherP_eq_momentumDensity, momentumDensity_def]
  have hS_fn : (fun z ↦ breatherS ω z s) =
      fun z ↦ (1 / 2 : ℝ) * deriv (fun w ↦ sgBreather ω w s) z ^ 2 +
        (1 / 2 : ℝ) * deriv (fun r ↦ sgBreather ω z r) s ^ 2 -
        sgPotential (sgBreather ω z s) := by
    ext z; simp_rw [breatherS_eq]; ring
  have hderiv_neg : ∀ (f : ℝ → ℝ) (z : ℝ), deriv (fun w ↦ -f w) z = -deriv f z := fun f z ↦ by
    by_cases hf : DifferentiableAt ℝ f z
    · exact hf.hasDerivAt.neg.deriv
    · have hnf : ¬ DifferentiableAt ℝ (fun w ↦ -f w) z := fun h ↦ hf (by simpa using h.neg)
      rw [deriv_zero_of_not_differentiableAt hnf, deriv_zero_of_not_differentiableAt hf, neg_zero]
  constructor
  · rw [hP_fn, hderiv_neg]
    simp_rw [breatherE_eq_energyDensity]
    linarith
  · rw [hS_fn]
    simp_rw [breatherP_eq_momentumDensity]
    linarith

private theorem integrable_tilted_slice_components {ω : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (t₀ a : ℝ) :
    Integrable (fun y : ℝ ↦ breatherE ω y (t₀ + a * y) - a * breatherP ω y (t₀ + a * y)) ∧
    Integrable (fun y : ℝ ↦ breatherP ω y (t₀ + a * y) - a * breatherS ω y (t₀ + a * y)) := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp : 0 < p := Real.sqrt_pos.mpr (one_sub_sq_pos hω)
  obtain ⟨hEc, hPc, hSc⟩ := contDiff_breatherStress ω
  obtain ⟨M, _, hM⟩ := breather_uniform_sech_bounds hω hω0
  have hint_sech := integrable_inv_cosh_sq_mul hp.ne'
  have hc1 : Continuous (fun y : ℝ ↦ (y, t₀ + a * y)) := by fun_prop
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun y : ℝ ↦
        breatherE ω y (t₀ + a * y) - a * breatherP ω y (t₀ + a * y)) :=
      (hEc.continuous.comp hc1).sub (continuous_const.mul (hPc.continuous.comp hc1))
    refine (hint_sech.const_mul (M * (1 + |a|))).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    obtain ⟨hEb, hPb, _⟩ := hM y (t₀ + a * y)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc |breatherE ω y (t₀ + a * y)| + |a| * |breatherP ω y (t₀ + a * y)|
        ≤ M * (Real.cosh (p * y))⁻¹ ^ 2 + |a| * (M * (Real.cosh (p * y))⁻¹ ^ 2) := by gcongr
      _ = M * (1 + |a|) * (Real.cosh (p * y))⁻¹ ^ 2 := by ring
  · have hcont : Continuous (fun y : ℝ ↦
        breatherP ω y (t₀ + a * y) - a * breatherS ω y (t₀ + a * y)) :=
      (hPc.continuous.comp hc1).sub (continuous_const.mul (hSc.continuous.comp hc1))
    refine (hint_sech.const_mul (M * (1 + |a|))).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    obtain ⟨_, hPb, hSb, _⟩ := hM y (t₀ + a * y)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc |breatherP ω y (t₀ + a * y)| + |a| * |breatherS ω y (t₀ + a * y)|
        ≤ M * (Real.cosh (p * y))⁻¹ ^ 2 + |a| * (M * (Real.cosh (p * y))⁻¹ ^ 2) := by gcongr
      _ = M * (1 + |a|) * (Real.cosh (p * y))⁻¹ ^ 2 := by ring

private theorem tilted_slice_integrals_eq_zero_slice {ω : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (t₀ α : ℝ) :
    (∫ y : ℝ, (breatherE ω y (t₀ + α * y) - α * breatherP ω y (t₀ + α * y))) =
      (∫ y : ℝ, breatherE ω y t₀) ∧
    (∫ y : ℝ, (breatherP ω y (t₀ + α * y) - α * breatherS ω y (t₀ + α * y))) =
      (∫ y : ℝ, breatherP ω y t₀) := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp : 0 < p := Real.sqrt_pos.mpr (one_sub_sq_pos hω)
  obtain ⟨hEc, hPc, hSc⟩ := contDiff_breatherStress ω
  obtain ⟨M, hM0, hM⟩ := breather_uniform_sech_bounds hω hω0
  have hint_ysech := integrable_one_add_abs_mul_inv_cosh_sq hp
  let FE : ℝ → ℝ → ℝ := fun a y ↦ breatherE ω y (t₀ + a * y) - a * breatherP ω y (t₀ + a * y)
  let FP : ℝ → ℝ → ℝ := fun a y ↦ breatherP ω y (t₀ + a * y) - a * breatherS ω y (t₀ + a * y)
  let FE' : ℝ → ℝ → ℝ := fun a y ↦
    y * deriv (fun r ↦ breatherE ω y r) (t₀ + a * y) -
      breatherP ω y (t₀ + a * y) - a * y * deriv (fun r ↦ breatherP ω y r) (t₀ + a * y)
  let FP' : ℝ → ℝ → ℝ := fun a y ↦
    y * deriv (fun r ↦ breatherP ω y r) (t₀ + a * y) -
      breatherS ω y (t₀ + a * y) - a * y * deriv (fun r ↦ breatherS ω y r) (t₀ + a * y)
  have hFE_int : ∀ a : ℝ, Integrable (FE a) := fun a ↦
    (integrable_tilted_slice_components hω hω0 t₀ a).1
  have hFP_int : ∀ a : ℝ, Integrable (FP a) := fun a ↦
    (integrable_tilted_slice_components hω hω0 t₀ a).2
  have hFE_deriv : ∀ a y : ℝ, HasDerivAt (fun b ↦ FE b y) (FE' a y) a := fun a y ↦ by
    have h1 := hasDerivAt_tilted_slice_alpha hEc t₀ y a
    have h2 : HasDerivAt (fun b ↦ b * breatherP ω y (t₀ + b * y))
        (1 * breatherP ω y (t₀ + a * y) +
          a * (y * deriv (fun r ↦ breatherP ω y r) (t₀ + a * y))) a :=
      (hasDerivAt_id' a).mul (hasDerivAt_tilted_slice_alpha hPc t₀ y a)
    dsimp [FE, FE']
    exact (h1.sub h2).congr_deriv (by ring)
  have hFP_deriv : ∀ a y : ℝ, HasDerivAt (fun b ↦ FP b y) (FP' a y) a := fun a y ↦ by
    have h1 := hasDerivAt_tilted_slice_alpha hPc t₀ y a
    have h2 : HasDerivAt (fun b ↦ b * breatherS ω y (t₀ + b * y))
        (1 * breatherS ω y (t₀ + a * y) +
          a * (y * deriv (fun r ↦ breatherS ω y r) (t₀ + a * y))) a :=
      (hasDerivAt_id' a).mul (hasDerivAt_tilted_slice_alpha hSc t₀ y a)
    dsimp [FP, FP']
    exact (h1.sub h2).congr_deriv (by ring)
  have hdE : ∀ a₀ : ℝ, HasDerivAt (fun a ↦ ∫ y, FE a y) 0 a₀ := fun a₀ ↦ by
    let B : ℝ → ℝ := fun y ↦ M * (2 + |a₀| + 1) * (1 + |y|) * (Real.cosh (p * y))⁻¹ ^ 2
    have hB_int : Integrable B := by
      have : B = fun y ↦ (M * (2 + |a₀| + 1)) * ((1 + |y|) * (Real.cosh (p * y))⁻¹ ^ 2) := by
        ext y; dsimp [B]; ring
      rw [this]
      exact hint_ysech.const_mul _
    have hF'_meas : AEStronglyMeasurable (FE' a₀) volume := by
      have hc1 : Continuous (fun y : ℝ ↦ (y, t₀ + a₀ * y)) := by fun_prop
      have hEt_c : Continuous (fun y : ℝ ↦ deriv (fun r ↦ breatherE ω y r) (t₀ + a₀ * y)) := by
        have h_eq : (fun y : ℝ ↦ deriv (fun r ↦ breatherE ω y r) (t₀ + a₀ * y)) =
            fun y : ℝ ↦ -deriv (fun z ↦ breatherP ω z (t₀ + a₀ * y)) y := by
          ext y; rw [(breather_stress_div_y hω hω0 y (t₀ + a₀ * y)).1]; ring
        have hP_x : Continuous (fun q : ℝ × ℝ ↦ deriv (fun z ↦ breatherP ω z q.2) q.1) := by
          have heq : (fun q : ℝ × ℝ ↦ deriv (fun z ↦ breatherP ω z q.2) q.1) =
              fun q : ℝ × ℝ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ breatherP ω p.1 p.2) q (1, 0) := by
            ext ⟨y, s⟩
            exact (TauCeti.hasDerivAt_parameterCurve_uncurry
              (hPc.differentiable one_ne_zero (y, s))).deriv
          rw [heq]
          exact ((hPc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        rw [h_eq]
        exact (hP_x.comp hc1).neg
      have hPt_c : Continuous (fun y : ℝ ↦ deriv (fun r ↦ breatherP ω y r) (t₀ + a₀ * y)) := by
        have h_eq : (fun y : ℝ ↦ deriv (fun r ↦ breatherP ω y r) (t₀ + a₀ * y)) =
            fun y : ℝ ↦ -deriv (fun z ↦ breatherS ω z (t₀ + a₀ * y)) y := by
          ext y; rw [(breather_stress_div_y hω hω0 y (t₀ + a₀ * y)).2]; ring
        have hS_x : Continuous (fun q : ℝ × ℝ ↦ deriv (fun z ↦ breatherS ω z q.2) q.1) := by
          have heq : (fun q : ℝ × ℝ ↦ deriv (fun z ↦ breatherS ω z q.2) q.1) =
              fun q : ℝ × ℝ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ breatherS ω p.1 p.2) q (1, 0) := by
            ext ⟨y, s⟩
            exact (TauCeti.hasDerivAt_parameterCurve_uncurry
              (hSc.differentiable one_ne_zero (y, s))).deriv
          rw [heq]
          exact ((hSc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        rw [h_eq]
        exact (hS_x.comp hc1).neg
      have hFE'_cont : Continuous (FE' a₀) :=
        ((continuous_id.mul hEt_c).sub (hPc.continuous.comp hc1)).sub
          ((continuous_const.mul continuous_id).mul hPt_c)
      exact hFE'_cont.aestronglyMeasurable
    obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := FE) (F' := FE') (bound := B)
      (Metric.ball_mem_nhds a₀ zero_lt_one)
      (Filter.Eventually.of_forall fun a ↦ (hFE_int a).aestronglyMeasurable)
      (hFE_int a₀) hF'_meas
      (Filter.Eventually.of_forall fun y a ha ↦ by
        rw [Real.norm_eq_abs]
        have ha_le : |a| ≤ |a₀| + 1 := by
          have hd : |a - a₀| < 1 := by simpa [Real.dist_eq] using ha
          linarith [abs_sub_abs_le_abs_sub a a₀]
        obtain ⟨_, hPb, _, hEtb, hPtb, _⟩ := hM y (t₀ + a * y)
        dsimp [FE', B]
        refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        have hy_le : |y| ≤ 1 + |y| := by linarith
        have h1_le : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
        calc |y| * |deriv (fun r ↦ breatherE ω y r) (t₀ + a * y)| +
              |breatherP ω y (t₀ + a * y)| +
              |a| * |y| * |deriv (fun r ↦ breatherP ω y r) (t₀ + a * y)|
            ≤ (1 + |y|) * (M * (Real.cosh (p * y))⁻¹ ^ 2) +
              (M * (Real.cosh (p * y))⁻¹ ^ 2) +
              (|a₀| + 1) * (1 + |y|) * (M * (Real.cosh (p * y))⁻¹ ^ 2) := by gcongr
          _ ≤ (1 + |y|) * (M * (Real.cosh (p * y))⁻¹ ^ 2) +
              (1 + |y|) * (M * (Real.cosh (p * y))⁻¹ ^ 2) +
              (|a₀| + 1) * (1 + |y|) * (M * (Real.cosh (p * y))⁻¹ ^ 2) := by
              have hnn : 0 ≤ M * (Real.cosh (p * y))⁻¹ ^ 2 := by positivity
              nlinarith
          _ = M * (2 + |a₀| + 1) * (1 + |y|) * (Real.cosh (p * y))⁻¹ ^ 2 := by ring)
      hB_int
      (Filter.Eventually.of_forall fun y a _ ↦ hFE_deriv a y)
    have hdiff_y : ∀ y : ℝ, HasDerivAt (fun z ↦ -z * breatherP ω z (t₀ + a₀ * z)) (FE' a₀ y) y :=
      fun y ↦ (((hasDerivAt_id' y).neg).mul (hasDerivAt_tilted_slice_y hPc t₀ a₀ y)).congr_deriv
        (by dsimp [FE']; rw [(breather_stress_div_y hω hω0 y (t₀ + a₀ * y)).1]; ring)
    have hbot : Tendsto (fun y : ℝ ↦ -y * breatherP ω y (t₀ + a₀ * y)) atBot (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
          (by simpa using (tendsto_mul_inv_cosh_sq_atBot hp).norm.const_mul M))
      rw [Real.norm_eq_abs, abs_mul, abs_neg, ← inv_pow]
      obtain ⟨_, hPb, _⟩ := hM y (t₀ + a₀ * y)
      calc |y| * |breatherP ω y (t₀ + a₀ * y)|
          ≤ |y| * (M * (Real.cosh (p * y))⁻¹ ^ 2) := by gcongr
        _ = M * (|y| * (Real.cosh (p * y))⁻¹ ^ 2) := by ring
    have htop : Tendsto (fun y : ℝ ↦ -y * breatherP ω y (t₀ + a₀ * y)) atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
          (by simpa using (tendsto_mul_inv_cosh_sq_atTop hp).norm.const_mul M))
      rw [Real.norm_eq_abs, abs_mul, abs_neg, ← inv_pow]
      obtain ⟨_, hPb, _⟩ := hM y (t₀ + a₀ * y)
      calc |y| * |breatherP ω y (t₀ + a₀ * y)|
          ≤ |y| * (M * (Real.cosh (p * y))⁻¹ ^ 2) := by gcongr
        _ = M * (|y| * (Real.cosh (p * y))⁻¹ ^ 2) := by ring
    have hint_zero : ∫ y, FE' a₀ y = 0 := by
      have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hdiff_y hF'_int hbot htop
      linarith
    rwa [hint_zero] at hderiv
  have hdP : ∀ a₀ : ℝ, HasDerivAt (fun a ↦ ∫ y, FP a y) 0 a₀ := fun a₀ ↦ by
    let B : ℝ → ℝ := fun y ↦ M * (2 + |a₀| + 1) * (1 + |y|) * (Real.cosh (p * y))⁻¹ ^ 2
    have hB_int : Integrable B := by
      have : B = fun y ↦ (M * (2 + |a₀| + 1)) * ((1 + |y|) * (Real.cosh (p * y))⁻¹ ^ 2) := by
        ext y; dsimp [B]; ring
      rw [this]
      exact hint_ysech.const_mul _
    have hF'_meas : AEStronglyMeasurable (FP' a₀) volume := by
      have hc1 : Continuous (fun y : ℝ ↦ (y, t₀ + a₀ * y)) := by fun_prop
      have hSc' : ContDiff ℝ 1 (Function.uncurry (breatherS ω)) := hSc
      have hPt_c : Continuous (fun y : ℝ ↦ deriv (fun r ↦ breatherP ω y r) (t₀ + a₀ * y)) := by
        have h_eq : (fun y : ℝ ↦ deriv (fun r ↦ breatherP ω y r) (t₀ + a₀ * y)) =
            fun y : ℝ ↦ -deriv (fun z ↦ breatherS ω z (t₀ + a₀ * y)) y := by
          ext y; rw [(breather_stress_div_y hω hω0 y (t₀ + a₀ * y)).2]; ring
        have hS_x : Continuous (fun q : ℝ × ℝ ↦ deriv (fun z ↦ breatherS ω z q.2) q.1) := by
          have heq : (fun q : ℝ × ℝ ↦ deriv (fun z ↦ breatherS ω z q.2) q.1) =
              fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (breatherS ω)) q (1, 0) := by
            ext ⟨y, s⟩
            exact (TauCeti.hasDerivAt_parameterCurve_uncurry
              (hSc'.differentiable one_ne_zero (y, s))).deriv
          rw [heq]
          exact ((hSc'.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        rw [h_eq]
        exact (hS_x.comp hc1).neg
      have hSt_c : Continuous (fun y : ℝ ↦ deriv (fun r ↦ breatherS ω y r) (t₀ + a₀ * y)) := by
        have hS_t : Continuous (fun q : ℝ × ℝ ↦ deriv (fun r ↦ breatherS ω q.1 r) q.2) := by
          have heq : (fun q : ℝ × ℝ ↦ deriv (fun r ↦ breatherS ω q.1 r) q.2) =
              fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (breatherS ω)) q (0, 1) := by
            ext ⟨y, s⟩
            exact (TauCeti.hasDerivAt_timeSlice_uncurry
              (hSc'.differentiable one_ne_zero (y, s))).deriv
          rw [heq]
          exact ((hSc'.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        exact hS_t.comp hc1
      have hFP'_cont : Continuous (FP' a₀) :=
        ((continuous_id.mul hPt_c).sub (hSc.continuous.comp hc1)).sub
          ((continuous_const.mul continuous_id).mul hSt_c)
      exact hFP'_cont.aestronglyMeasurable
    obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := FP) (F' := FP') (bound := B)
      (Metric.ball_mem_nhds a₀ zero_lt_one)
      (Filter.Eventually.of_forall fun a ↦ (hFP_int a).aestronglyMeasurable)
      (hFP_int a₀) hF'_meas
      (Filter.Eventually.of_forall fun y a ha ↦ by
        rw [Real.norm_eq_abs]
        have ha_le : |a| ≤ |a₀| + 1 := by
          have hd : |a - a₀| < 1 := by simpa [Real.dist_eq] using ha
          linarith [abs_sub_abs_le_abs_sub a a₀]
        obtain ⟨_, _, hSb, _, hPtb, hStb⟩ := hM y (t₀ + a * y)
        dsimp [FP', B]
        refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        have hy_le : |y| ≤ 1 + |y| := by linarith
        have h1_le : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
        calc |y| * |deriv (fun r ↦ breatherP ω y r) (t₀ + a * y)| +
              |breatherS ω y (t₀ + a * y)| +
              |a| * |y| * |deriv (fun r ↦ breatherS ω y r) (t₀ + a * y)|
            ≤ (1 + |y|) * (M * (Real.cosh (p * y))⁻¹ ^ 2) +
              (M * (Real.cosh (p * y))⁻¹ ^ 2) +
              (|a₀| + 1) * (1 + |y|) * (M * (Real.cosh (p * y))⁻¹ ^ 2) := by gcongr
          _ ≤ (1 + |y|) * (M * (Real.cosh (p * y))⁻¹ ^ 2) +
              (1 + |y|) * (M * (Real.cosh (p * y))⁻¹ ^ 2) +
              (|a₀| + 1) * (1 + |y|) * (M * (Real.cosh (p * y))⁻¹ ^ 2) := by
              have hnn : 0 ≤ M * (Real.cosh (p * y))⁻¹ ^ 2 := by positivity
              nlinarith
          _ = M * (2 + |a₀| + 1) * (1 + |y|) * (Real.cosh (p * y))⁻¹ ^ 2 := by ring)
      hB_int
      (Filter.Eventually.of_forall fun y a _ ↦ hFP_deriv a y)
    have hdiff_y : ∀ y : ℝ, HasDerivAt (fun z ↦ -z * breatherS ω z (t₀ + a₀ * z)) (FP' a₀ y) y :=
      fun y ↦ (((hasDerivAt_id' y).neg).mul (hasDerivAt_tilted_slice_y hSc t₀ a₀ y)).congr_deriv
        (by dsimp [FP']; rw [(breather_stress_div_y hω hω0 y (t₀ + a₀ * y)).2]; ring)
    have hbot : Tendsto (fun y : ℝ ↦ -y * breatherS ω y (t₀ + a₀ * y)) atBot (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
          (by simpa using (tendsto_mul_inv_cosh_sq_atBot hp).norm.const_mul M))
      rw [Real.norm_eq_abs, abs_mul, abs_neg, ← inv_pow]
      obtain ⟨_, _, hSb, _⟩ := hM y (t₀ + a₀ * y)
      calc |y| * |breatherS ω y (t₀ + a₀ * y)|
          ≤ |y| * (M * (Real.cosh (p * y))⁻¹ ^ 2) := by gcongr
        _ = M * (|y| * (Real.cosh (p * y))⁻¹ ^ 2) := by ring
    have htop : Tendsto (fun y : ℝ ↦ -y * breatherS ω y (t₀ + a₀ * y)) atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
          (by simpa using (tendsto_mul_inv_cosh_sq_atTop hp).norm.const_mul M))
      rw [Real.norm_eq_abs, abs_mul, abs_neg, ← inv_pow]
      obtain ⟨_, _, hSb, _⟩ := hM y (t₀ + a₀ * y)
      calc |y| * |breatherS ω y (t₀ + a₀ * y)|
          ≤ |y| * (M * (Real.cosh (p * y))⁻¹ ^ 2) := by gcongr
        _ = M * (|y| * (Real.cosh (p * y))⁻¹ ^ 2) := by ring
    have hint_zero : ∫ y, FP' a₀ y = 0 := by
      have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hdiff_y hF'_int hbot htop
      linarith
    rwa [hint_zero] at hderiv
  have hconstE := is_const_of_deriv_eq_zero
    (fun a ↦ (hdE a).differentiableAt) (fun a ↦ (hdE a).deriv) α 0
  have hconstP := is_const_of_deriv_eq_zero
    (fun a ↦ (hdP a).differentiableAt) (fun a ↦ (hdP a).deriv) α 0
  refine ⟨?_, ?_⟩
  · simpa [FE] using hconstE
  · simpa [FP] using hconstP

end StressEnergyTiltedSlices

/-! ### Moving Breather Energy, Momentum, Dispersion, Binding Energy, and Errata -/

section MovingBreatherObservables

private theorem hasDerivAt_movingSGBreather_x (ω v x t : ℝ) :
    HasDerivAt (fun y ↦ movingSGBreather ω v y t)
      (lorentzGamma v *
          deriv (fun z ↦ sgBreather ω z (lorentzGamma v * (t - v * x)))
            (lorentzGamma v * (x - v * t)) -
        lorentzGamma v * v *
          deriv (fun r ↦ sgBreather ω (lorentzGamma v * (x - v * t)) r)
            (lorentzGamma v * (t - v * x))) x := by
  have hu := contDiff_sgBreather ω
  have hc : HasDerivAt
      (fun y : ℝ ↦ (lorentzGamma v * (y - v * t), lorentzGamma v * (t - v * y)))
      (lorentzGamma v, -(lorentzGamma v * v)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ lorentzGamma v * (y - v * t)) (lorentzGamma v) x := by
      simpa [mul_one] using ((hasDerivAt_id' x).sub_const (v * t)).const_mul (lorentzGamma v)
    have h2 : HasDerivAt (fun y : ℝ ↦ lorentzGamma v * (t - v * y)) (-(lorentzGamma v * v)) x :=
      (((hasDerivAt_const x t).sub ((hasDerivAt_id' x).const_mul v)).const_mul
        (lorentzGamma v)).congr_deriv (by ring)
    exact h1.prodMk h2
  have hF : DifferentiableAt ℝ (Function.uncurry (sgBreather ω))
      (lorentzGamma v * (x - v * t), lorentzGamma v * (t - v * x)) :=
    hu.differentiable (by norm_num) _
  have hsplit : ((lorentzGamma v, -(lorentzGamma v * v)) : ℝ × ℝ) =
      (lorentzGamma v) • ((1 : ℝ), (0 : ℝ)) + (-(lorentzGamma v * v)) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hfn : (fun y ↦ movingSGBreather ω v y t) =
      fun y ↦ sgBreather ω (lorentzGamma v * (y - v * t)) (lorentzGamma v * (t - v * y)) := by
    ext y; simp only [movingSGBreather, lorentzBoostField_def]
  rw [hfn]
  refine (hF.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
  change fderiv ℝ (Function.uncurry (sgBreather ω))
      (lorentzGamma v * (x - v * t), lorentzGamma v * (t - v * x))
      (lorentzGamma v, -(lorentzGamma v * v)) = _
  rw [hsplit, map_add, map_smul, map_smul,
    ← (TauCeti.hasDerivAt_parameterCurve_uncurry hF).deriv,
    ← (TauCeti.hasDerivAt_timeSlice_uncurry hF).deriv, smul_eq_mul, smul_eq_mul]
  ring

private theorem hasDerivAt_movingSGBreather_t (ω v x t : ℝ) :
    HasDerivAt (fun s ↦ movingSGBreather ω v x s)
      (-(lorentzGamma v * v) *
          deriv (fun z ↦ sgBreather ω z (lorentzGamma v * (t - v * x)))
            (lorentzGamma v * (x - v * t)) +
        lorentzGamma v *
          deriv (fun r ↦ sgBreather ω (lorentzGamma v * (x - v * t)) r)
            (lorentzGamma v * (t - v * x))) t := by
  have hu := contDiff_sgBreather ω
  have hc : HasDerivAt
      (fun s : ℝ ↦ (lorentzGamma v * (x - v * s), lorentzGamma v * (s - v * x)))
      (-(lorentzGamma v * v), lorentzGamma v) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ lorentzGamma v * (x - v * s)) (-(lorentzGamma v * v)) t :=
      (((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul v)).const_mul
        (lorentzGamma v)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ lorentzGamma v * (s - v * x)) (lorentzGamma v) t := by
      simpa [mul_one] using ((hasDerivAt_id' t).sub_const (v * x)).const_mul (lorentzGamma v)
    exact h1.prodMk h2
  have hF : DifferentiableAt ℝ (Function.uncurry (sgBreather ω))
      (lorentzGamma v * (x - v * t), lorentzGamma v * (t - v * x)) :=
    hu.differentiable (by norm_num) _
  have hsplit : ((-(lorentzGamma v * v), lorentzGamma v) : ℝ × ℝ) =
      (-(lorentzGamma v * v)) • ((1 : ℝ), (0 : ℝ)) + (lorentzGamma v) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hfn : (fun s ↦ movingSGBreather ω v x s) =
      fun s ↦ sgBreather ω (lorentzGamma v * (x - v * s)) (lorentzGamma v * (s - v * x)) := by
    ext s; simp only [movingSGBreather, lorentzBoostField_def]
  rw [hfn]
  refine (hF.hasFDerivAt.comp_hasDerivAt t hc).congr_deriv ?_
  change fderiv ℝ (Function.uncurry (sgBreather ω))
      (lorentzGamma v * (x - v * t), lorentzGamma v * (t - v * x))
      (-(lorentzGamma v * v), lorentzGamma v) = _
  rw [hsplit, map_add, map_smul, map_smul,
    ← (TauCeti.hasDerivAt_parameterCurve_uncurry hF).deriv,
    ← (TauCeti.hasDerivAt_timeSlice_uncurry hF).deriv, smul_eq_mul, smul_eq_mul]

private theorem movingSGBreather_densities_pointwise {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1)
    (ω x t : ℝ) :
    let γ := lorentzGamma v
    let t₀ := t / γ
    let y := γ * x + (-γ * v * t)
    energyDensity sgPotential (movingSGBreather ω v) x t =
      γ ^ 2 * ((breatherE ω y (t₀ + (-v) * y) - (-v) * breatherP ω y (t₀ + (-v) * y)) +
        v * (breatherP ω y (t₀ + (-v) * y) - (-v) * breatherS ω y (t₀ + (-v) * y))) ∧
    momentumDensity (movingSGBreather ω v) x t =
      γ ^ 2 * (v * (breatherE ω y (t₀ + (-v) * y) - (-v) * breatherP ω y (t₀ + (-v) * y)) +
        (breatherP ω y (t₀ + (-v) * y) - (-v) * breatherS ω y (t₀ + (-v) * y))) := by
  intro γ t₀ y
  have hγ_ne : γ ≠ 0 := lorentzGamma_ne_zero hv
  have hγ_sq : γ ^ 2 * (1 - v ^ 2) = 1 := lorentzGamma_sq_mul hv
  have hy_eq : γ * (x - v * t) = y := by dsimp [y]; ring
  have hs_eq : γ * (t - v * x) = t₀ + (-v) * y := by
    dsimp [t₀, y]
    field_simp
    linear_combination t * hγ_sq
  rw [energyDensity_apply, momentumDensity_apply,
    (hasDerivAt_movingSGBreather_x ω v x t).deriv,
    (hasDerivAt_movingSGBreather_t ω v x t).deriv,
    movingSGBreather, lorentzBoostField_apply]
  change (1 / 2 : ℝ) * (-(γ * v) * deriv (fun z ↦ sgBreather ω z (γ * (t - v * x))) (γ * (x -
    v * t)) +
      γ * deriv (fun r ↦ sgBreather ω (γ * (x - v * t)) r) (γ * (t - v * x))) ^ 2 +
    (1 / 2 : ℝ) * (γ * deriv (fun z ↦ sgBreather ω z (γ * (t - v * x))) (γ * (x - v * t)) -
      γ * v * deriv (fun r ↦ sgBreather ω (γ * (x - v * t)) r) (γ * (t - v * x))) ^ 2 +
    sgPotential (sgBreather ω (γ * (x - v * t)) (γ * (t - v * x))) = _ ∧ _
  rw [hy_eq, hs_eq]
  simp_rw [breatherE_eq_energyDensity, breatherP_eq_momentumDensity, breatherS_eq]
  rw [energyDensity_apply, momentumDensity_apply]
  refine ⟨?_, ?_⟩
  · linear_combination -sgPotential (sgBreather ω y (t₀ + (-v) * y)) * hγ_sq
  · ring

/-- **Total energy of the moving Sine–Gordon breather** (eq. \eqref{breathereng}):
`E_B = 16 γ √(1 - ω²)` for all `ω ∈ (-1, 1) \ {0}`, `v ∈ (-1, 1)`, and `t ∈ ℝ`. -/
theorem totalEnergy_movingSGBreather {ω v : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalEnergy sgPotential (movingSGBreather ω v) t =
      16 * lorentzGamma v * Real.sqrt (1 - ω ^ 2) := by
  set γ := lorentzGamma v
  set t₀ := t / γ
  have hγ_pos : 0 < γ := lorentzGamma_pos hv
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  rw [totalEnergy_def]
  have hpt : (fun x ↦ energyDensity sgPotential (movingSGBreather ω v) x t) =
      fun x ↦ γ ^ 2 *
        ((breatherE ω (γ * x + (-γ * v * t)) (t₀ + (-v) * (γ * x + (-γ * v * t))) -
            (-v) * breatherP ω (γ * x + (-γ * v * t)) (t₀ + (-v) * (γ * x + (-γ * v * t)))) +
          v * (breatherP ω (γ * x + (-γ * v * t)) (t₀ + (-v) * (γ * x + (-γ * v * t))) -
            (-v) * breatherS ω (γ * x + (-γ * v * t)) (t₀ + (-v) * (γ * x + (-γ * v * t))))) :=
    funext fun x ↦ (movingSGBreather_densities_pointwise hv ω x t).1
  rw [hpt, MeasureTheory.integral_const_mul,
    integral_comp_affine
      (fun y ↦ (breatherE ω y (t₀ + (-v) * y) - (-v) * breatherP ω y (t₀ + (-v) * y)) +
        v * (breatherP ω y (t₀ + (-v) * y) - (-v) * breatherS ω y (t₀ + (-v) * y)))
      γ (-γ * v * t),
    abs_of_pos hγ_pos]
  obtain ⟨hint1, hint2_base⟩ := integrable_tilted_slice_components hω hω0 t₀ (-v)
  have hint2 := hint2_base.const_mul v
  rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul]
  obtain ⟨hsliceE, hsliceP⟩ := tilted_slice_integrals_eq_zero_slice hω hω0 t₀ (-v)
  rw [hsliceE, hsliceP]
  have hE0 : (∫ y : ℝ, breatherE ω y t₀) = 16 * Real.sqrt (1 - ω ^ 2) := by
    simp_rw [breatherE_eq_energyDensity]
    exact (totalEnergy_def sgPotential (sgBreather ω) t₀).symm.trans
      (totalEnergy_sgBreather hω hω0 t₀)
  have hP0 : (∫ y : ℝ, breatherP ω y t₀) = 0 := by
    simp_rw [breatherP_eq_momentumDensity]
    exact (totalMomentum_def (sgBreather ω) t₀).symm.trans (totalMomentum_sgBreather ω t₀)
  rw [hE0, hP0]
  field_simp
  ring

/-- **Total momentum of the moving Sine–Gordon breather** (eq. \eqref{breathermom}):
`P_B = 16 γ v √(1 - ω²)` for all `ω ∈ (-1, 1) \ {0}`, `v ∈ (-1, 1)`, and `t ∈ ℝ`. -/
theorem totalMomentum_movingSGBreather {ω v : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalMomentum (movingSGBreather ω v) t =
      16 * lorentzGamma v * v * Real.sqrt (1 - ω ^ 2) := by
  set γ := lorentzGamma v
  set t₀ := t / γ
  have hγ_pos : 0 < γ := lorentzGamma_pos hv
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  rw [totalMomentum_def]
  have hpt : (fun x ↦ momentumDensity (movingSGBreather ω v) x t) =
      fun x ↦ γ ^ 2 *
        (v * (breatherE ω (γ * x + (-γ * v * t)) (t₀ + (-v) * (γ * x + (-γ * v * t))) -
            (-v) * breatherP ω (γ * x + (-γ * v * t)) (t₀ + (-v) * (γ * x + (-γ * v * t)))) +
          (breatherP ω (γ * x + (-γ * v * t)) (t₀ + (-v) * (γ * x + (-γ * v * t))) -
            (-v) * breatherS ω (γ * x + (-γ * v * t)) (t₀ + (-v) * (γ * x + (-γ * v * t))))) :=
    funext fun x ↦ (movingSGBreather_densities_pointwise hv ω x t).2
  rw [hpt, MeasureTheory.integral_const_mul,
    integral_comp_affine
      (fun y ↦ v * (breatherE ω y (t₀ + (-v) * y) - (-v) * breatherP ω y (t₀ + (-v) * y)) +
        (breatherP ω y (t₀ + (-v) * y) - (-v) * breatherS ω y (t₀ + (-v) * y)))
      γ (-γ * v * t),
    abs_of_pos hγ_pos]
  obtain ⟨hint1_base, hint2⟩ := integrable_tilted_slice_components hω hω0 t₀ (-v)
  have hint1 := hint1_base.const_mul v
  rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul]
  obtain ⟨hsliceE, hsliceP⟩ := tilted_slice_integrals_eq_zero_slice hω hω0 t₀ (-v)
  rw [hsliceE, hsliceP]
  have hE0 : (∫ y : ℝ, breatherE ω y t₀) = 16 * Real.sqrt (1 - ω ^ 2) := by
    simp_rw [breatherE_eq_energyDensity]
    exact (totalEnergy_def sgPotential (sgBreather ω) t₀).symm.trans
      (totalEnergy_sgBreather hω hω0 t₀)
  have hP0 : (∫ y : ℝ, breatherP ω y t₀) = 0 := by
    simp_rw [breatherP_eq_momentumDensity]
    exact (totalMomentum_def (sgBreather ω) t₀).symm.trans (totalMomentum_sgBreather ω t₀)
  rw [hE0, hP0]
  field_simp
  ring

/-- **Positivity of moving breather energy**: `E_B > 0` for all `ω ∈ (-1, 1) \ {0}`,
`v ∈ (-1, 1)`, and `t ∈ ℝ` (Section 5.2.2, line 1067). -/
theorem totalEnergy_movingSGBreather_pos {ω v : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    0 < totalEnergy sgPotential (movingSGBreather ω v) t := by
  rw [totalEnergy_movingSGBreather hω hω0 hv t]
  have hγ : 0 < lorentzGamma v := lorentzGamma_pos hv
  have hp : 0 < Real.sqrt (1 - ω ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hω)
  positivity

/-- **Relativistic energy–momentum invariant relation for the moving breather**:
`E_B² - P_B² = (16 √(1 - ω²))²` for all `ω ∈ (-1, 1) \ {0}`, `v ∈ (-1, 1)`, and `t ∈ ℝ`. -/
theorem energy_sq_sub_momentum_sq_movingSGBreather {ω v : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalEnergy sgPotential (movingSGBreather ω v) t ^ 2 -
        totalMomentum (movingSGBreather ω v) t ^ 2 =
      (16 * Real.sqrt (1 - ω ^ 2)) ^ 2 := by
  rw [totalEnergy_movingSGBreather hω hω0 hv t, totalMomentum_movingSGBreather hω hω0 hv t]
  linear_combination (16 * Real.sqrt (1 - ω ^ 2)) ^ 2 * lorentzGamma_sq_sub_mul_sq hv

/-- **Breather binding energy identity** (Section 5.2.2, line 1075): the difference between the
energy of two separated moving Sine–Gordon kinks (`2 E_sgKink = 16 γ`) and the moving breather
energy `E_B` equals `E_bind = 16 γ (1 - √(1 - ω²))`. -/
theorem movingSGBreather_binding_energy_eq {ω v : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    2 * totalEnergy sgPotential (sgKink v) t -
        totalEnergy sgPotential (movingSGBreather ω v) t =
      16 * lorentzGamma v * (1 - Real.sqrt (1 - ω ^ 2)) := by
  rw [totalEnergy_sgKink hv t, totalEnergy_movingSGBreather hω hω0 hv t]
  ring

/-- **Positivity of breather binding energy**: `E_bind > 0` for all `ω ∈ (-1, 1) \ {0}`,
`v ∈ (-1, 1)`, and `t ∈ ℝ`. -/
theorem movingSGBreather_binding_energy_pos {ω v : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    0 < 2 * totalEnergy sgPotential (sgKink v) t -
      totalEnergy sgPotential (movingSGBreather ω v) t := by
  rw [movingSGBreather_binding_energy_eq hω hω0 hv t]
  have hγ : 0 < lorentzGamma v := lorentzGamma_pos hv
  have h1ω : 0 < 1 - ω ^ 2 := one_sub_sq_pos hω
  have hlt : Real.sqrt (1 - ω ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith [sq_pos_of_ne_zero hω0]
  have hdiff : 0 < 1 - Real.sqrt (1 - ω ^ 2) := by linarith
  positivity

/-! ### Formalization-Note Refutations for Section 5.2.2 -/

/-- **Formalization note refutation (Section 5.2.2, eq. \eqref{breathereng}, line 1069)**: for
`ω ∈ (-1, 1) \ {0}` and `v ∈ (-1, 1)`, the moving breather energy `E_B = 16 γ √(1 - ω²)` is
strictly less than `2 M γ = 16 γ` (`M = 8`) and never equals `2 * 8 * lorentzGamma v`. -/
theorem erratum_breather_energy_two_M_gamma {ω v : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalEnergy sgPotential (movingSGBreather ω v) t ≠ 2 * 8 * lorentzGamma v := by
  rw [totalEnergy_movingSGBreather hω hω0 hv t]
  intro h
  have hγ : 0 < lorentzGamma v := lorentzGamma_pos hv
  have h1ω : 0 < 1 - ω ^ 2 := one_sub_sq_pos hω
  have hlt : Real.sqrt (1 - ω ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith [sq_pos_of_ne_zero hω0]
  have hle : 16 * lorentzGamma v * Real.sqrt (1 - ω ^ 2) < 16 * lorentzGamma v * 1 := by gcongr
  linarith

/-- **Formalization note refutation (Section 5.2.2, line 1075)**: for `ω ∈ (-1, 1) \ {0}` and
`v ∈ (-1, 1) \ {0}`, subtracting `E_B` from the unboosted rest mass `2 M = 16` fails to equal
`16 γ (1 - √(1 - ω²))` (the true difference before `E_B` is `2 M γ = 16 γ`). -/
theorem erratum_breather_binding_unboosted {ω v : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) (hv0 : v ≠ 0) (t : ℝ) :
    2 * 8 - totalEnergy sgPotential (movingSGBreather ω v) t ≠
      16 * lorentzGamma v * (1 - Real.sqrt (1 - ω ^ 2)) := by
  rw [totalEnergy_movingSGBreather hω hω0 hv t]
  intro h
  have hγ : 1 < lorentzGamma v := one_lt_lorentzGamma hv hv0
  linarith

/-- **Formalization note refutation (Section 5.2.2, eq. \eqref{breathermom}, line 1080)**: for
`ω ∈ (-1, 1) \ {0}` and `v ∈ (-1, 1) \ {0}`, the moving breather momentum
`P_B = 16 γ v √(1 - ω²)` never equals `2 M γ v = 16 γ v` (`M = 8`). -/
theorem erratum_breather_momentum_two_M_gamma_v {ω v : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) (hv0 : v ≠ 0) (t : ℝ) :
    totalMomentum (movingSGBreather ω v) t ≠ 2 * 8 * lorentzGamma v * v := by
  rw [totalMomentum_movingSGBreather hω hω0 hv t]
  intro h
  have hγ : lorentzGamma v ≠ 0 := lorentzGamma_ne_zero hv
  have h1ω : 0 < 1 - ω ^ 2 := one_sub_sq_pos hω
  have hlt : Real.sqrt (1 - ω ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith [sq_pos_of_ne_zero hω0]
  have hfac : 16 * lorentzGamma v * v * (Real.sqrt (1 - ω ^ 2) - 1) = 0 := by linarith
  have hprod : 16 * lorentzGamma v * v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hγ) hv0
  have hdiff : Real.sqrt (1 - ω ^ 2) - 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hprod
  linarith

end MovingBreatherObservables

end Papers.arxiv_2103_12916
