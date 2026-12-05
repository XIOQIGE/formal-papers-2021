module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_00073.CylinderWinding
public import Papers.arxiv_2112_00073.DiracBoundStates
public import Papers.arxiv_2112_00073.DiracEquations
public import Papers.arxiv_2112_00073.OmegaNullclines
public import Papers.arxiv_2112_00073.ThetaNullclines

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2112_00073.CylinderFlows
import Papers.arxiv_2112_00073.ThetaConnectorsNeg
import Papers.arxiv_2112_00073.ThetaHeteroclinic

/-!
# Equivalence Between Separated `L²` Bound States and Simultaneous Saddles Connectors

This module proves the exact equivalence between separated `L²` Dirac bound states
(`IsSeparatedBoundState`) on the zero-gravity Kerr–Newman spacetime and pairs of saddles connectors
for the `Θ`- and `Ω`-cylinder dynamical systems from Kiessling, Ling, and Tahvildar-Zadeh (2022),
`arXiv:2112.00073`:

1. **Node-orbit exclusion (`L²` blow-up)**:
   * `ang_S_not_memLp_of_tendsto_nMinus` and `ang_S_not_memLp_of_tendsto_nPlus`: any angular
     solution `(S, Θ)` whose angle converges to the source node `N^-` as `τ → -∞` or the sink
     node `N^+` as `τ → +∞` satisfies `S(θ) ≳ θ^{-|κ|}` (resp. `(π - θ)^{-|κ|}`) for all
     half-integers `|κ| ≥ 1/2`, violating `S ∈ L²((0, π), dθ)`.
   * `rad_R_not_memLp_of_tendsto_nMinusOm` and `rad_R_not_memLp_of_tendsto_nPlusOm`: any radial
     solution `(R, Ω)` whose angle converges to `N^-_E` as `r → -∞` or `N^+_E` as `r → +∞`
     (`E ∈ (0, 1)`) stays bounded away from zero on a half-line, violating `R ∈ L²(ℝ, dr)`.
2. **Equivalence theorem**:
   * `isSeparatedBoundState_saddlesConnectors_with_winding` extracts integer winding numbers
     `(N_Θ, N_Ω)` from any `IsSeparatedBoundState`, using the `Θ`-spectral bounds to show
     `λ ≠ 0` so `omegaFlow_isHeteroclinic` applies.
   * `exists_separatedBoundState_of_saddlesConnectors` reconstructs `(R, Ω, S, Θ)` satisfying
     `IsSeparatedBoundState` from any pair of `Θ`- and `Ω`-saddles connectors.
   * `isSeparatedBoundState_iff_saddlesConnectors` combines both directions into an exact iff.

## Main declarations

* `ang_S_not_memLp_of_tendsto_nMinus`, `ang_S_not_memLp_of_tendsto_nPlus`.
* `rad_R_not_memLp_of_tendsto_nMinusOm`, `rad_R_not_memLp_of_tendsto_nPlusOm`.
* `isSeparatedBoundState_saddlesConnectors_with_winding`,
  `exists_separatedBoundState_of_saddlesConnectors`,
  `isSeparatedBoundState_iff_saddlesConnectors`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Sections 2.5 and 3.4–3.6:
  equivalence between separated bound states of form `(2.22)` (`\label{ontology}`) solving
  `(2.23)`–`(2.26)` and simultaneous saddles connectors for `\label{dynsysTh}` and
  `\label{dynsysOm}`.
-/

public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Angular `L²` Exclusion of Source and Sink Node Orbits -/

private lemma mem_thetaFlow_I (a E κ μ : ℝ) : μ ∈ (thetaFlow a E κ).I := by
  simp

private lemma kappa_mul_cos_thetaNMinus_shift {κ : ℝ} (hκ : κ ≠ 0) (lam : ℝ) (k : ℤ) :
    let c := thetaNMinus κ (-lam) + 2 * Real.pi * k
    Real.sin c = 0 ∧ κ * Real.cos c = -|κ| := by
  intro c
  rcases hκ.lt_or_gt with hneg | hpos
  · dsimp only [c]
    rw [thetaNMinus_neg hneg, show (0 : ℝ) + 2 * Real.pi * k = 0 + k * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.sin_zero, Real.cos_zero,
      abs_of_neg hneg]
    exact ⟨rfl, by ring⟩
  · dsimp only [c]
    rw [thetaNMinus_pos hpos, show (-Real.pi) + 2 * Real.pi * k = -Real.pi + k * (2 * Real.pi) by
        ring,
      Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi,
      Real.cos_neg, Real.cos_pi, abs_of_pos hpos]
    exact ⟨by ring, by ring⟩

private lemma sin_thetaOfTau_le_two_exp (τ : ℝ) :
    Real.sin (thetaOfTau τ) ≤ 2 * Real.exp τ := by
  rw [sin_thetaOfTau]
  exact div_le_self (by positivity) (by linarith [sq_nonneg (Real.exp τ)])

private lemma exp_le_sin_thetaOfTau_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) :
    Real.exp τ ≤ Real.sin (thetaOfTau τ) := by
  rw [sin_thetaOfTau, le_div_iff₀ (by positivity)]
  have hexp : Real.exp τ ≤ 1 := Real.exp_le_one_iff.mpr hτ
  nlinarith [Real.exp_pos τ]

private lemma thetaOfTau_neg_eq (τ : ℝ) : thetaOfTau (-τ) = Real.pi - thetaOfTau τ := by
  rw [thetaOfTau_def, thetaOfTau_def, Real.exp_neg, Real.arctan_inv_of_pos (Real.exp_pos τ)]
  ring

private lemma continuousOn_of_log_hasDerivAt {S S' : ℝ → ℝ}
    (hS_pos : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 < S θ)
    (hS_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi, HasDerivAt (fun x ↦ Real.log (S x)) (S' θ) θ) :
    ContinuousOn S (Set.Ioo 0 Real.pi) := by
  have hlog : ContinuousOn (fun θ ↦ Real.log (S θ)) (Set.Ioo 0 Real.pi) :=
    fun θ hθ ↦ (hS_deriv θ hθ).continuousAt.continuousWithinAt
  exact (Real.continuous_exp.continuousOn.comp hlog (fun _ _ ↦ mem_univ _)).congr
    fun θ hθ ↦ (Real.exp_log (hS_pos θ hθ)).symm

private lemma osc_ang_bound {a E θ y : ℝ} (ha : 0 < a) (hsin : 0 < Real.sin θ) :
    |-a * Real.sin θ * Real.cos θ * Real.sin y - a * E * Real.sin θ ^ 2 * Real.cos y| ≤
      (a + a * |E|) * Real.sin θ := by
  have h1 : |-a * Real.sin θ * Real.cos θ * Real.sin y| ≤ a * Real.sin θ := by
    rw [show -a * Real.sin θ * Real.cos θ * Real.sin y =
        -(a * Real.sin θ * Real.cos θ * Real.sin y) by ring,
      abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hsin]
    have h1a : a * Real.sin θ * |Real.cos θ| ≤ a * Real.sin θ :=
      mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have h1b : a * Real.sin θ * |Real.cos θ| * |Real.sin y| ≤ a * Real.sin θ * |Real.cos θ| :=
      mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    linarith
  have h2 : |a * E * Real.sin θ ^ 2 * Real.cos y| ≤ a * |E| * Real.sin θ := by
    rw [sq, ← mul_assoc, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hsin]
    have h2a : a * |E| * Real.sin θ * Real.sin θ ≤ a * |E| * Real.sin θ :=
      mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)
    have h2b : a * |E| * Real.sin θ * Real.sin θ * |Real.cos y| ≤
        a * |E| * Real.sin θ * Real.sin θ :=
      mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    linarith
  exact (abs_sub _ _).trans (by linarith)

private lemma eventually_three_fourths_sq_le_sin_mul :
    ∃ r > 0, ∀ x : ℝ, |x| < r → (3 / 4 : ℝ) * x ^ 2 ≤ Real.sin x * x := by
  have h0 : HasDerivAt Real.sin 1 0 := by simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
  have hlim := hasDerivAt_iff_tendsto_slope.mp h0
  obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (1 / 4) (by norm_num)
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hdist : dist x 0 < r := by simpa [Real.dist_eq] using hx
    have hsm := hball hx0 hdist
    rw [slope_def_field, Real.sin_zero, sub_zero, sub_zero, Real.dist_eq, abs_lt] at hsm
    have hle : (3 / 4 : ℝ) ≤ Real.sin x / x := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg x)
    have hid : Real.sin x / x * x ^ 2 = Real.sin x * x := by field_simp [hx0]
    rwa [hid] at hmul

private lemma theta_delta_sq_decay {a E κ lam c : ℝ} (ha : 0 < a) (hκ : IsHalfInt κ)
    (hsin_c : Real.sin c = 0) (hcos_c : κ * Real.cos c = -|κ|) {Θ : ℝ → ℝ}
    (hΘ : ∀ τ : ℝ, HasDerivAt (fun t ↦ Θ (thetaOfTau t))
      (thetaFieldRHS a E κ lam (thetaOfTau τ) (Θ (thetaOfTau τ))) τ)
    (htend : Tendsto (fun τ ↦ Θ (thetaOfTau τ)) atBot (𝓝 c)) :
    ∃ T ≤ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∀ τ ≤ T, (Θ (thetaOfTau τ) - c) ^ 2 ≤ C₂ * Real.exp τ := by
  let Θc : ℝ → ℝ := fun τ ↦ Θ (thetaOfTau τ)
  let δ : ℝ → ℝ := fun τ ↦ Θc τ - c
  let C_R : ℝ := 2 * (2 * a + 2 * a * |E| + 2 * |lam|)
  let R : ℝ → ℝ := fun τ ↦
    -2 * a * Real.sin (thetaOfTau τ) * Real.cos (thetaOfTau τ) * Real.cos (Θc τ) +
      2 * a * E * Real.sin (thetaOfTau τ) ^ 2 * Real.sin (Θc τ) +
      2 * lam * Real.sin (thetaOfTau τ)
  have hC_R_nn : 0 ≤ C_R := by dsimp [C_R]; positivity
  have hR_bd : ∀ τ : ℝ, |R τ| ≤ C_R * Real.exp τ := by
    intro τ
    have hmem := thetaOfTau_mem_Ioo τ
    have hsin_pos : 0 < Real.sin (thetaOfTau τ) := Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
    have h12 : |-2 * a * Real.sin (thetaOfTau τ) * Real.cos (thetaOfTau τ) * Real.cos (Θc τ) +
        2 * a * E * Real.sin (thetaOfTau τ) ^ 2 * Real.sin (Θc τ)| ≤
        (2 * a + 2 * a * |E|) * Real.sin (thetaOfTau τ) := by
      have hosc := osc_ang_bound (E := E) (y := Θc τ + Real.pi / 2) ha hsin_pos
      have heq1 : -2 * a * Real.sin (thetaOfTau τ) * Real.cos (thetaOfTau τ) * Real.cos (Θc τ) +
          2 * a * E * Real.sin (thetaOfTau τ) ^ 2 * Real.sin (Θc τ) =
          2 * (-a * Real.sin (thetaOfTau τ) * Real.cos (thetaOfTau τ) *
            Real.sin (Θc τ + Real.pi / 2) -
            a * E * Real.sin (thetaOfTau τ) ^ 2 * Real.cos (Θc τ + Real.pi / 2)) := by
        rw [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]; ring
      rw [heq1, abs_mul, abs_of_pos two_pos]
      linarith
    have h3 : |2 * lam * Real.sin (thetaOfTau τ)| ≤ 2 * |lam| * Real.sin (thetaOfTau τ) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hsin_pos]
    have hsum : |R τ| ≤ (2 * a + 2 * a * |E| + 2 * |lam|) * Real.sin (thetaOfTau τ) := by
      dsimp only [R]
      calc
        |-2 * a * Real.sin (thetaOfTau τ) * Real.cos (thetaOfTau τ) * Real.cos (Θc τ) +
            2 * a * E * Real.sin (thetaOfTau τ) ^ 2 * Real.sin (Θc τ) +
            2 * lam * Real.sin (thetaOfTau τ)|
            ≤ |-2 * a * Real.sin (thetaOfTau τ) * Real.cos (thetaOfTau τ) * Real.cos (Θc τ) +
                2 * a * E * Real.sin (thetaOfTau τ) ^ 2 * Real.sin (Θc τ)| +
              |2 * lam * Real.sin (thetaOfTau τ)| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hexp_bd : (2 * a + 2 * a * |E| + 2 * |lam|) * Real.sin (thetaOfTau τ) ≤
        C_R * Real.exp τ := by
      dsimp only [C_R]
      have hnn : 0 ≤ 2 * a + 2 * a * |E| + 2 * |lam| := by positivity
      nlinarith [sin_thetaOfTau_le_two_exp τ]
    exact hsum.trans hexp_bd
  have hδ_deriv : ∀ τ : ℝ, HasDerivAt δ (2 * |κ| * Real.sin (δ τ) + R τ) τ := by
    intro τ
    refine ((hΘ τ).sub_const c).congr_deriv ?_
    have hsin_eq : Real.sin (Θc τ) = Real.cos c * Real.sin (δ τ) := by
      rw [show Θc τ = c + δ τ by dsimp [δ]; ring, Real.sin_add, hsin_c]
      ring
    rw [thetaFieldRHS_def]
    dsimp only [Θc, R]
    rw [hsin_eq]
    linear_combination -2 * Real.sin (δ τ) * hcos_c
  obtain ⟨r, hr, hsin_mul⟩ := eventually_three_fourths_sq_le_sin_mul
  have hδ_bot : Tendsto δ atBot (𝓝 0) := by
    simpa [δ] using htend.sub_const c
  obtain ⟨T_raw, hT_raw⟩ := eventually_atBot.mp
    (hδ_bot.eventually (Metric.ball_mem_nhds 0 hr))
  set T : ℝ := min T_raw 0
  have hT_nonpos : T ≤ 0 := min_le_right _ _
  let w : ℝ → ℝ := fun τ ↦ δ τ ^ 2 + 2 * C_R ^ 2 * Real.exp (2 * τ)
  have hw_deriv : ∀ τ : ℝ, HasDerivAt w
      (2 * δ τ * (2 * |κ| * Real.sin (δ τ) + R τ) + 4 * C_R ^ 2 * Real.exp (2 * τ)) τ := by
    intro τ
    have hd1 : HasDerivAt (fun t ↦ δ t ^ 2) (2 * δ τ * (2 * |κ| * Real.sin (δ τ) + R τ)) τ :=
      (((hδ_deriv τ).mul (hδ_deriv τ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ pow_two (δ t))).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t ↦ 2 * C_R ^ 2 * Real.exp (2 * t))
        (4 * C_R ^ 2 * Real.exp (2 * τ)) τ := by
      have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 τ := by
        simpa using (hasDerivAt_id τ).const_mul 2
      refine (((Real.hasDerivAt_exp (2 * τ)).comp τ h2t).const_mul (2 * C_R ^ 2)).congr_deriv ?_
      ring
    exact hd1.add hd2
  have hexp_w_deriv : ∀ τ : ℝ,
      HasDerivAt (fun t ↦ Real.exp (-t) * w t)
        (Real.exp (-τ) * (2 * δ τ * (2 * |κ| * Real.sin (δ τ) + R τ) +
          4 * C_R ^ 2 * Real.exp (2 * τ) - w τ)) τ := by
    intro τ
    have hd_neg : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-τ)) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)
    refine (hd_neg.mul (hw_deriv τ)).congr_deriv ?_
    ring
  have hexp_w_mono : MonotoneOn (fun t ↦ Real.exp (-t) * w t) (Set.Iic T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic T)
      (continuous_iff_continuousAt.mpr fun t ↦ (hexp_w_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hexp_w_deriv t).hasDerivWithinAt) (fun t ht ↦ ?_)
    have htT : t ≤ T := interior_subset ht
    have hδ_lt : |δ t| < r := by
      simpa [Real.dist_eq, sub_zero] using hT_raw t (htT.trans (min_le_left _ _))
    have hsin_t : (3 / 4 : ℝ) * δ t ^ 2 ≤ Real.sin (δ t) * δ t := hsin_mul (δ t) hδ_lt
    have hκ_ge : 1 ≤ 2 * |κ| := hκ.two_mul_abs_ge_one
    have hκ_term : (3 / 2 : ℝ) * δ t ^ 2 ≤ 4 * |κ| * (Real.sin (δ t) * δ t) := by
      nlinarith [sq_nonneg (δ t)]
    have hR_term : -(2 * |δ t| * (C_R * Real.exp t)) ≤ 2 * δ t * R t := by
      have h1 : |2 * δ t * R t| ≤ 2 * |δ t| * (C_R * Real.exp t) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (hR_bd t) (by positivity)
      linarith [neg_abs_le (2 * δ t * R t)]
    have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    have hsq_nonneg : 0 ≤ (|δ t| - 2 * C_R * Real.exp t) ^ 2 := sq_nonneg _
    have hdiff_nn : 0 ≤ 2 * δ t * (2 * |κ| * Real.sin (δ t) + R t) +
        4 * C_R ^ 2 * Real.exp (2 * t) - w t := by
      dsimp only [w]
      rw [hexp2]
      nlinarith [sq_abs (δ t)]
    exact mul_nonneg (Real.exp_pos _).le hdiff_nn
  refine ⟨T, hT_nonpos, Real.exp (-T) * w T,
    mul_nonneg (Real.exp_pos _).le (by dsimp [w]; positivity), fun τ hτ ↦ ?_⟩
  have hmono_τ := hexp_w_mono hτ (mem_Iic.mpr le_rfl) hτ
  have hw_le : w τ ≤ Real.exp (-T) * w T * Real.exp τ := by
    have hmul := mul_le_mul_of_nonneg_right hmono_τ (Real.exp_pos τ).le
    have hcancel : Real.exp (-τ) * w τ * Real.exp τ = w τ := by
      rw [mul_right_comm, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos τ).ne', one_mul]
    rwa [hcancel] at hmul
  have htail : 0 ≤ 2 * C_R ^ 2 * Real.exp (2 * τ) := by positivity
  dsimp only [w] at hw_le
  dsimp only [δ, Θc] at hw_le
  linarith

/-- If an angular Prüfer solution `(S, Θ)` has angle `Θ(θ(τ))` approaching the source node
`N^-` (modulo `2π`) as `τ → -∞`, then `S ∉ L²((0, π), dθ)`. -/
theorem ang_S_not_memLp_of_tendsto_nMinus {a E κ lam : ℝ} (ha : 0 < a) (hκ : IsHalfInt κ)
    {S Θ : ℝ → ℝ}
    (hS_pos : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 < S θ)
    (hS_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivAt (fun x ↦ Real.log (S x)) (pruferSRHS E κ a 1 θ (Θ θ)) θ)
    (hΘ_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivAt Θ (pruferThetaRHS E κ a 1 lam θ (Θ θ)) θ)
    {k : ℤ}
    (htend : Tendsto (fun τ ↦ Θ (thetaOfTau τ)) atBot
      (𝓝 (thetaNMinus κ (-lam) + 2 * Real.pi * k))) :
    ¬ MemLp S 2 (volume.restrict (Set.Ioo 0 Real.pi)) := by
  set c : ℝ := thetaNMinus κ (-lam) + 2 * Real.pi * k
  obtain ⟨hsin_c, hcos_c⟩ := kappa_mul_cos_thetaNMinus_shift hκ.ne_zero lam k
  have hΘc : ∀ τ : ℝ, HasDerivAt (fun t ↦ Θ (thetaOfTau t))
      (thetaFieldRHS a E κ lam (thetaOfTau τ) (Θ (thetaOfTau τ))) τ :=
    pruferTheta_iff_dynsysTh.mp hΘ_deriv
  obtain ⟨T, hT_nonpos, C₂, hC₂_nn, hδ_sq⟩ :=
    theta_delta_sq_decay ha hκ hsin_c hcos_c hΘc htend
  let Sc : ℝ → ℝ := fun τ ↦ S (thetaOfTau τ)
  let Θc : ℝ → ℝ := fun τ ↦ Θ (thetaOfTau τ)
  let f : ℝ → ℝ := fun τ ↦
    pruferSRHS E κ a 1 (thetaOfTau τ) (Θc τ) * Real.sin (thetaOfTau τ)
  have hf_eq : ∀ τ : ℝ, f τ =
      -a * Real.sin (thetaOfTau τ) * Real.cos (thetaOfTau τ) * Real.sin (Θc τ) -
        a * E * Real.sin (thetaOfTau τ) ^ 2 * Real.cos (Θc τ) + κ * Real.cos (Θc τ) := by
    intro τ
    have hmem := thetaOfTau_mem_Ioo τ
    have hsin_ne : Real.sin (thetaOfTau τ) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2).ne'
    dsimp only [f]
    rw [pruferSRHS_def]
    field_simp [hsin_ne]
    ring
  have hlog_deriv : ∀ τ : ℝ, HasDerivAt (fun t ↦ Real.log (Sc t)) (f τ) τ := fun τ ↦
    (hS_deriv (thetaOfTau τ) (thetaOfTau_mem_Ioo τ)).comp τ (hasDerivAt_thetaOfTau τ)
  let C₁ : ℝ := (|κ| / 2) * C₂ + 2 * (a + a * |E|)
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hf_bd : ∀ τ ≤ T, f τ ≤ -|κ| + C₁ * Real.exp τ := by
    intro τ hτ
    have hmem := thetaOfTau_mem_Ioo τ
    have hsin_pos : 0 < Real.sin (thetaOfTau τ) := Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
    have hosc :
        |-a * Real.sin (thetaOfTau τ) * Real.cos (thetaOfTau τ) * Real.sin (Θc τ) -
          a * E * Real.sin (thetaOfTau τ) ^ 2 * Real.cos (Θc τ)| ≤
          2 * (a + a * |E|) * Real.exp τ := by
      have hsub := osc_ang_bound (E := E) (y := Θc τ) ha hsin_pos
      have hexp := mul_le_mul_of_nonneg_left (sin_thetaOfTau_le_two_exp τ)
        (by positivity : 0 ≤ a + a * |E|)
      linarith
    have hcos_eq : κ * Real.cos (Θc τ) = -|κ| + |κ| * (1 - Real.cos (Θc τ - c)) := by
      have hadd : Real.cos (Θc τ) = Real.cos c * Real.cos (Θc τ - c) := by
        rw [show Θc τ = c + (Θc τ - c) by ring, Real.cos_add, hsin_c]
        ring
      calc
        κ * Real.cos (Θc τ) = (κ * Real.cos c) * Real.cos (Θc τ - c) := by rw [hadd]; ring
        _ = -|κ| * Real.cos (Θc τ - c) := by rw [hcos_c]
        _ = -|κ| + |κ| * (1 - Real.cos (Θc τ - c)) := by ring
    have h1mc : 1 - Real.cos (Θc τ - c) ≤ (Θc τ - c) ^ 2 / 2 := by
      have h2m : 1 - Real.cos (Θc τ - c) = 2 * Real.sin ((Θc τ - c) / 2) ^ 2 := by
        have h := Real.cos_two_mul ((Θc τ - c) / 2)
        rw [show 2 * ((Θc τ - c) / 2) = Θc τ - c by ring] at h
        linarith [Real.sin_sq_add_cos_sq ((Θc τ - c) / 2)]
      have hsin_bd : Real.sin ((Θc τ - c) / 2) ^ 2 ≤ ((Θc τ - c) / 2) ^ 2 := by
        have h := Real.abs_sin_le_abs (x := (Θc τ - c) / 2)
        nlinarith [sq_abs (Real.sin ((Θc τ - c) / 2)), sq_abs ((Θc τ - c) / 2),
          abs_nonneg (Real.sin ((Θc τ - c) / 2)), abs_nonneg ((Θc τ - c) / 2)]
      linarith
    have hκ_bd : κ * Real.cos (Θc τ) ≤ -|κ| + (|κ| / 2) * C₂ * Real.exp τ := by
      rw [hcos_eq]
      have h1 : |κ| * (1 - Real.cos (Θc τ - c)) ≤ |κ| * ((Θc τ - c) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left h1mc (abs_nonneg κ)
      have h2 : |κ| * ((Θc τ - c) ^ 2 / 2) ≤ (|κ| / 2) * (C₂ * Real.exp τ) := by
        have hm := mul_le_mul_of_nonneg_left (hδ_sq τ hτ) (by positivity : 0 ≤ |κ| / 2)
        linarith
      linarith
    rw [hf_eq τ]
    dsimp only [C₁]
    linarith [(abs_le.mp hosc).2]
  let g : ℝ → ℝ := fun τ ↦ Real.log (Sc τ) + |κ| * τ - C₁ * Real.exp τ
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g (f τ + |κ| - C₁ * Real.exp τ) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun t ↦ |κ| * t) |κ| τ := by
      simpa using (hasDerivAt_id τ).const_mul |κ|
    have h2 : HasDerivAt (fun t ↦ C₁ * Real.exp t) (C₁ * Real.exp τ) τ :=
      (Real.hasDerivAt_exp τ).const_mul C₁
    exact ((hlog_deriv τ).add h1).sub h2
  have hg_anti : AntitoneOn g (Set.Iic T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic T)
      (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) (fun t ht ↦ ?_)
    linarith [hf_bd t (interior_subset ht)]
  let c₀ : ℝ := Real.exp (Real.log (Sc T) + |κ| * T - C₁ * Real.exp T)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hSc_lb : ∀ τ ≤ T, c₀ * Real.exp (-|κ| * τ) ≤ Sc τ := by
    intro τ hτ
    have hle := hg_anti hτ (mem_Iic.mpr le_rfl) hτ
    dsimp only [g] at hle
    have hexp_pos : 0 ≤ C₁ * Real.exp τ := mul_nonneg hC₁_nn (Real.exp_pos _).le
    have hlog_le : Real.log (Sc T) + |κ| * T - C₁ * Real.exp T + (-|κ| * τ) ≤ Real.log (Sc τ) := by
      linarith
    have hSc_pos : 0 < Sc τ := hS_pos (thetaOfTau τ) (thetaOfTau_mem_Ioo τ)
    calc
      c₀ * Real.exp (-|κ| * τ) =
          Real.exp ((Real.log (Sc T) + |κ| * T - C₁ * Real.exp T) + (-|κ| * τ)) :=
        (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log (Sc τ)) := Real.exp_le_exp.mpr hlog_le
      _ = Sc τ := Real.exp_log hSc_pos
  have hprod_lb : ∀ τ ≤ T, c₀ ^ 2 ≤ Sc τ ^ 2 * Real.sin (thetaOfTau τ) := by
    intro τ hτ
    have hτ_np : τ ≤ 0 := hτ.trans hT_nonpos
    have hsin_lb := exp_le_sin_thetaOfTau_of_nonpos hτ_np
    have hSc_pos_τ := hSc_lb τ hτ
    have hsq : (c₀ * Real.exp (-|κ| * τ)) ^ 2 ≤ Sc τ ^ 2 := by
      nlinarith [mul_nonneg hc₀_pos.le (Real.exp_pos (-|κ| * τ)).le]
    have hexp_ge1 : 1 ≤ Real.exp ((1 - 2 * |κ|) * τ) := by
      rw [Real.one_le_exp_iff]
      have hκ_ge := hκ.two_mul_abs_ge_one
      nlinarith
    have hmul : (c₀ * Real.exp (-|κ| * τ)) ^ 2 * Real.exp τ ≤
        Sc τ ^ 2 * Real.sin (thetaOfTau τ) :=
      mul_le_mul hsq hsin_lb (Real.exp_pos _).le (sq_nonneg _)
    have heq_pow : (c₀ * Real.exp (-|κ| * τ)) ^ 2 * Real.exp τ =
        c₀ ^ 2 * Real.exp ((1 - 2 * |κ|) * τ) := by
      rw [mul_pow, pow_two (Real.exp (-|κ| * τ)), ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [heq_pow] at hmul
    nlinarith
  intro hmem
  have hS_cont : ContinuousOn S (Set.Ioo 0 Real.pi) :=
    continuousOn_of_log_hasDerivAt hS_pos hS_deriv
  have hS_int : IntegrableOn (fun θ ↦ S θ ^ 2) (Set.Ioo 0 Real.pi) volume :=
    (memLp_two_iff_integrable_sq (hS_cont.aestronglyMeasurable measurableSet_Ioo)).mp hmem
  set M : ℝ := ∫ θ in Set.Ioo 0 Real.pi, S θ ^ 2
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioo fun θ _ ↦ sq_nonneg (S θ)
  set A : ℝ := T - (M + 1) / c₀ ^ 2
  have hAB : A < T := by
    dsimp only [A]
    linarith [div_pos (by linarith : 0 < M + 1) (sq_pos_of_pos hc₀_pos)]
  have hcont_Sc : Continuous Sc :=
    (Real.continuous_exp.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hlog_deriv t).continuousAt)).congr
      fun t ↦ Real.exp_log (hS_pos (thetaOfTau t) (thetaOfTau_mem_Ioo t))
  have hcont_θ : Continuous thetaOfTau :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_thetaOfTau t).continuousAt
  have hcont_sinθ : Continuous (fun t ↦ Real.sin (thetaOfTau t)) := Real.continuous_sin.comp hcont_θ
  have hLHS : M + 1 ≤ ∫ τ in A..T, Sc τ ^ 2 * Real.sin (thetaOfTau τ) := by
    have hmono := intervalIntegral.integral_mono_on
      (f := fun _ : ℝ ↦ c₀ ^ 2) (g := fun τ ↦ Sc τ ^ 2 * Real.sin (thetaOfTau τ)) hAB.le
      (continuous_const.intervalIntegrable (μ := volume) A T)
      (((hcont_Sc.pow 2).mul hcont_sinθ).intervalIntegrable A T)
      fun τ hτ ↦ hprod_lb τ hτ.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hval : (T - A) * c₀ ^ 2 = M + 1 := by
      dsimp only [A]
      field_simp [(sq_pos_of_pos hc₀_pos).ne']
      ring
    linarith
  have hchg : ∫ τ in A..T, Sc τ ^ 2 * Real.sin (thetaOfTau τ) =
      ∫ θ in thetaOfTau A..thetaOfTau T, S θ ^ 2 := by
    refine intervalIntegral.integral_comp_mul_deriv' (f := thetaOfTau)
      (f' := fun t ↦ Real.sin (thetaOfTau t)) (g := fun θ ↦ S θ ^ 2)
      (fun t _ ↦ hasDerivAt_thetaOfTau t) hcont_sinθ.continuousOn ?_
    refine (hS_cont.pow 2).mono ?_
    rintro _ ⟨t, _, rfl⟩
    exact thetaOfTau_mem_Ioo t
  have hθ_lt : thetaOfTau A < thetaOfTau T := strictMono_thetaOfTau hAB
  have hRHS : ∫ θ in thetaOfTau A..thetaOfTau T, S θ ^ 2 ≤ M := by
    rw [intervalIntegral.integral_of_le hθ_lt.le]
    refine setIntegral_mono_set hS_int (Eventually.of_forall fun θ ↦ sq_nonneg (S θ)) ?_
    exact ae_of_all _ fun θ hθ ↦ ⟨(thetaOfTau_pos A).trans hθ.1, hθ.2.trans_lt (thetaOfTau_lt_pi T)⟩
  linarith

/-- If an angular Prüfer solution `(S, Θ)` has angle `Θ(θ(τ))` approaching the sink node `N^+`
(modulo `2π`) as `τ → +∞`, then `S ∉ L²((0, π), dθ)`. -/
theorem ang_S_not_memLp_of_tendsto_nPlus {a E κ lam : ℝ} (ha : 0 < a) (hκ : IsHalfInt κ)
    {S Θ : ℝ → ℝ}
    (hS_pos : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 < S θ)
    (hS_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivAt (fun x ↦ Real.log (S x)) (pruferSRHS E κ a 1 θ (Θ θ)) θ)
    (hΘ_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivAt Θ (pruferThetaRHS E κ a 1 lam θ (Θ θ)) θ)
    {k : ℤ}
    (htend : Tendsto (fun τ ↦ Θ (thetaOfTau τ)) atTop
      (𝓝 (thetaNPlus κ (-lam) + 2 * Real.pi * k))) :
    ¬ MemLp S 2 (volume.restrict (Set.Ioo 0 Real.pi)) := by
  let S' : ℝ → ℝ := fun θ ↦ S (Real.pi - θ)
  let Θ' : ℝ → ℝ := fun θ ↦ Θ (Real.pi - θ)
  have hS'_pos : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 < S' θ := fun θ hθ ↦
    hS_pos (Real.pi - θ) ⟨sub_pos.mpr hθ.2, by linarith [hθ.1]⟩
  have hS'_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivAt (fun x ↦ Real.log (S' x)) (pruferSRHS (-E) (-κ) a 1 θ (Θ' θ)) θ := by
    intro θ hθ
    have hmem : Real.pi - θ ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hθ.2, by linarith [hθ.1]⟩
    have hcomp := (hS_deriv (Real.pi - θ) hmem).comp θ ((hasDerivAt_id θ).const_sub Real.pi)
    refine hcomp.congr_deriv ?_
    rw [pruferSRHS_def, pruferSRHS_def, Real.sin_pi_sub, Real.cos_pi_sub]
    dsimp only [Θ']
    ring
  have hΘ'_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivAt Θ' (pruferThetaRHS (-E) (-κ) a 1 (-lam) θ (Θ' θ)) θ := by
    intro θ hθ
    have hmem : Real.pi - θ ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hθ.2, by linarith [hθ.1]⟩
    have hcomp := (hΘ_deriv (Real.pi - θ) hmem).comp θ ((hasDerivAt_id θ).const_sub Real.pi)
    refine hcomp.congr_deriv ?_
    rw [pruferThetaRHS_def, pruferThetaRHS_def, Real.sin_pi_sub, Real.cos_pi_sub]
    dsimp only [Θ']
    ring
  let k' : ℤ := if 0 < κ then k else k + 1
  have hlim_eq : thetaNPlus κ (-lam) + 2 * Real.pi * k =
      thetaNMinus (-κ) (-(-lam)) + 2 * Real.pi * k' := by
    rcases hκ.ne_zero.lt_or_gt with hneg | hpos
    · have hk' : k' = k + 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)
      rw [thetaNPlus_neg hneg, thetaNMinus_pos (neg_pos.mpr hneg), hk']
      push_cast; ring
    · have hk' : k' = k := ite_eq_left_iff.mpr fun h ↦ absurd hpos h
      rw [thetaNPlus_pos hpos, thetaNMinus_neg (neg_neg_of_pos hpos), hk']
  have htend' : Tendsto (fun τ ↦ Θ' (thetaOfTau τ)) atBot
      (𝓝 (thetaNMinus (-κ) (-(-lam)) + 2 * Real.pi * k')) := by
    have heq : (fun τ ↦ Θ' (thetaOfTau τ)) = fun τ ↦ Θ (thetaOfTau (-τ)) := by
      ext τ; dsimp only [Θ']; rw [thetaOfTau_neg_eq]
    rw [heq, ← hlim_eq]
    exact htend.comp tendsto_neg_atBot_atTop
  have hnot := ang_S_not_memLp_of_tendsto_nMinus ha hκ.neg hS'_pos hS'_deriv hΘ'_deriv htend'
  intro hmem
  apply hnot
  have hS_cont : ContinuousOn S (Set.Ioo 0 Real.pi) :=
    continuousOn_of_log_hasDerivAt hS_pos hS_deriv
  have hS'_cont : ContinuousOn S' (Set.Ioo 0 Real.pi) :=
    continuousOn_of_log_hasDerivAt hS'_pos hS'_deriv
  have hS_int : IntegrableOn (fun θ ↦ S θ ^ 2) (Set.Ioo 0 Real.pi) volume :=
    (memLp_two_iff_integrable_sq (hS_cont.aestronglyMeasurable measurableSet_Ioo)).mp hmem
  have hS_iiv : IntervalIntegrable (fun θ ↦ S θ ^ 2) volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr hS_int
  have hS'_iiv : IntervalIntegrable (fun θ ↦ S' θ ^ 2) volume 0 Real.pi := by
    simpa [S', sub_self, sub_zero] using (hS_iiv.comp_sub_left Real.pi).symm
  have hS'_int : IntegrableOn (fun θ ↦ S' θ ^ 2) (Set.Ioo 0 Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp hS'_iiv
  exact (memLp_two_iff_integrable_sq (hS'_cont.aestronglyMeasurable measurableSet_Ioo)).mpr
    hS'_int

/-! ### 2. Radial `L²` Exclusion of Node Equilibria (`N^-_E` and `N^+_E`) -/

private lemma tendsto_r_div_varpi_atTop' {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r ↦ r / varpi a r) atTop (𝓝 1) := by
  have h1 : (fun r : ℝ ↦ (1 + (a / r) ^ 2)⁻¹) =ᶠ[atTop] (fun r ↦ (r / varpi a r) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hw : varpi a r ≠ 0 := varpi_ne_zero ha.ne' r
    rw [div_pow, div_pow, sq_varpi]
    field_simp [hr.ne', hw]
  have hsq : Tendsto (fun r : ℝ ↦ (r / varpi a r) ^ 2) atTop (𝓝 1) := by
    refine Tendsto.congr' h1 ?_
    have hinv : Tendsto (fun r : ℝ ↦ 1 + (a / r) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop tendsto_id).pow 2)
    simpa using hinv.inv₀ (by norm_num)
  have hpos : ∀ᶠ r in atTop, 0 ≤ r / varpi a r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonneg hr.le (varpi_pos ha.ne' r).le
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  simp only [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hpos] with r hr
  exact Real.sqrt_sq hr

private lemma tendsto_r_div_varpi_atBot' {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r ↦ r / varpi a r) atBot (𝓝 (-1)) := by
  have hodd : (fun r ↦ r / varpi a r) = fun r ↦ -((-r) / varpi a (-r)) := by
    ext r
    simp only [varpi_def, neg_sq]
    ring
  rw [hodd]
  exact ((tendsto_r_div_varpi_atTop' ha).comp tendsto_neg_atBot_atTop).neg

private lemma tendsto_const_div_varpi_atTop' {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun r ↦ c / varpi a r) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max b 0, fun r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := (le_max_right b 0).trans hr
  calc
    b ≤ r := (le_max_left b 0).trans hr
    _ = |r| := (abs_of_nonneg hr0).symm
    _ ≤ varpi a r := (abs_r_lt_varpi ha.ne' r).le

private lemma tendsto_const_div_varpi_atBot' {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun r ↦ c / varpi a r) atBot (𝓝 0) := by
  have heq : (fun r ↦ c / varpi a r) = fun r ↦ c / varpi a (-r) := by
    ext r; simp [varpi_def]
  rw [heq]
  exact (tendsto_const_div_varpi_atTop' ha c).comp tendsto_neg_atBot_atTop

private lemma not_memLp_of_const_le_on_ray {R : ℝ → ℝ} (hR_cont : Continuous R) {c : ℝ}
    (hc : 0 < c)
    (hray : ∀ M ≥ (0 : ℝ), ∃ A B : ℝ, A < B ∧ B - A = (M + 1) / c ^ 2 ∧
      ∀ r ∈ Set.Icc A B, c ≤ R r) :
    ¬ MemLp R 2 volume := by
  intro hmem
  have hsq : Integrable (fun r ↦ R r ^ 2) volume :=
    (memLp_two_iff_integrable_sq hR_cont.aestronglyMeasurable).mp hmem
  set M : ℝ := ∫ r : ℝ, R r ^ 2
  have hM_nn : 0 ≤ M := integral_nonneg fun r ↦ sq_nonneg (R r)
  obtain ⟨A, B, hAB, hlen, hbd⟩ := hray M hM_nn
  have hLHS : M + 1 ≤ ∫ r in A..B, R r ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on
      (f := fun _ : ℝ ↦ c ^ 2) (g := fun r ↦ R r ^ 2) hAB.le
      (continuous_const.intervalIntegrable (μ := volume) A B)
      ((hR_cont.pow 2).intervalIntegrable A B)
      fun r hr ↦ by
        nlinarith [hbd r hr, hc]
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hmono
    have hmul : (M + 1) / c ^ 2 * c ^ 2 = M + 1 := by
      field_simp [(sq_pos_of_pos hc).ne']
    linarith
  have hRHS : ∫ r in A..B, R r ^ 2 ≤ M := by
    rw [intervalIntegral.integral_of_le hAB.le]
    exact setIntegral_le_integral hsq (Eventually.of_forall fun r ↦ sq_nonneg (R r))
  linarith

/-- If a positive radial Prüfer solution `(R, Ω)` has angle `Ω(r)` approaching the source node
`N^-_E` (modulo `2π`) as `r → -∞` for `E ∈ (0, 1)`, then `R ∉ L²(ℝ, dr)`. -/
theorem rad_R_not_memLp_of_tendsto_nMinusOm {E a lam : ℝ} (ha : 0 < a) (hE0 : 0 < E) (hE1 : E < 1)
    {R Ω : ℝ → ℝ} (hRpos : ∀ r, 0 < R r)
    (hR : ∀ r, HasDerivAt (fun x ↦ Real.log (R x)) (pruferRRHS a 1 lam r (Ω r)) r)
    {k : ℤ} (hBot : Tendsto Ω atBot (𝓝 (nMinusOm E + 2 * Real.pi * k))) :
    ¬ MemLp R 2 volume := by
  have hR_cont : Continuous R :=
    (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun r ↦
      (hR r).continuousAt)).congr fun r ↦ Real.exp_log (hRpos r)
  have hsq_pos : 0 < Real.sqrt (1 - E ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsin_eq : Real.sin (nMinusOm E + 2 * Real.pi * k) = Real.sqrt (1 - E ^ 2) := by
    rw [show nMinusOm E + 2 * Real.pi * k = (-Real.pi - Real.arccos E) + k * (2 * Real.pi) by
        rw [nMinusOm_def]; ring,
      Real.sin_add_int_mul_two_pi, show -Real.pi - Real.arccos E = -(Real.arccos E + Real.pi) by
        ring,
      Real.sin_neg, Real.sin_add_pi, neg_neg, Real.sin_arccos]
  have htend_rhs :
      Tendsto (fun r ↦ pruferRRHS a 1 lam r (Ω r)) atBot (𝓝 (-Real.sqrt (1 - E ^ 2))) := by
    have hsin_lim : Tendsto (fun r ↦ Real.sin (Ω r)) atBot (𝓝 (Real.sqrt (1 - E ^ 2))) := by
      rw [← hsin_eq]
      exact Real.continuous_sin.continuousAt.tendsto.comp hBot
    have hcos_lim : Tendsto (fun r ↦ Real.cos (Ω r)) atBot
        (𝓝 (Real.cos (nMinusOm E + 2 * Real.pi * k))) :=
      Real.continuous_cos.continuousAt.tendsto.comp hBot
    have h1 := ((tendsto_r_div_varpi_atBot' ha).mul hsin_lim).sub
      ((tendsto_const_div_varpi_atBot' ha lam).mul hcos_lim)
    simp only [pruferRRHS_def, one_mul]
    simpa using h1
  obtain ⟨r₀, hr₀⟩ := eventually_atBot.mp
    (htend_rhs.eventually (Iic_mem_nhds (by linarith : -Real.sqrt (1 - E ^ 2) < (0 : ℝ))))
  have hlog_anti : AntitoneOn (fun r ↦ Real.log (R r)) (Set.Iic r₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic r₀)
      (fun r _ ↦ (hR r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hR r).hasDerivWithinAt)
      (fun r hr ↦ hr₀ r (interior_subset hr))
  refine not_memLp_of_const_le_on_ray hR_cont (hRpos r₀) fun M hM ↦ ?_
  refine ⟨r₀ - (M + 1) / R r₀ ^ 2, r₀,
    by linarith [div_pos (by linarith : 0 < M + 1) (sq_pos_of_pos (hRpos r₀))], by ring,
    fun r hr ↦ ?_⟩
  have hle := hlog_anti hr.2 (mem_Iic.mpr le_rfl) hr.2
  rw [← Real.exp_log (hRpos r₀), ← Real.exp_log (hRpos r)]
  exact Real.exp_le_exp.mpr hle

/-- If a positive radial Prüfer solution `(R, Ω)` has angle `Ω(r)` approaching the sink node
`N^+_E` (modulo `2π`) as `r → +∞` for `E ∈ (0, 1)`, then `R ∉ L²(ℝ, dr)`. -/
theorem rad_R_not_memLp_of_tendsto_nPlusOm {E a lam : ℝ} (ha : 0 < a) (hE0 : 0 < E) (hE1 : E < 1)
    {R Ω : ℝ → ℝ} (hRpos : ∀ r, 0 < R r)
    (hR : ∀ r, HasDerivAt (fun x ↦ Real.log (R x)) (pruferRRHS a 1 lam r (Ω r)) r)
    {k : ℤ} (hTop : Tendsto Ω atTop (𝓝 (nPlusOm E + 2 * Real.pi * k))) :
    ¬ MemLp R 2 volume := by
  have hR_cont : Continuous R :=
    (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun r ↦
      (hR r).continuousAt)).congr fun r ↦ Real.exp_log (hRpos r)
  have hsq_pos : 0 < Real.sqrt (1 - E ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsin_eq : Real.sin (nPlusOm E + 2 * Real.pi * k) = Real.sqrt (1 - E ^ 2) := by
    rw [show nPlusOm E + 2 * Real.pi * k = Real.arccos E + k * (2 * Real.pi) by
        rw [nPlusOm_def]; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_arccos]
  have htend_rhs :
      Tendsto (fun r ↦ pruferRRHS a 1 lam r (Ω r)) atTop (𝓝 (Real.sqrt (1 - E ^ 2))) := by
    have hsin_lim : Tendsto (fun r ↦ Real.sin (Ω r)) atTop (𝓝 (Real.sqrt (1 - E ^ 2))) := by
      rw [← hsin_eq]
      exact Real.continuous_sin.continuousAt.tendsto.comp hTop
    have hcos_lim : Tendsto (fun r ↦ Real.cos (Ω r)) atTop
        (𝓝 (Real.cos (nPlusOm E + 2 * Real.pi * k))) :=
      Real.continuous_cos.continuousAt.tendsto.comp hTop
    have h1 := ((tendsto_r_div_varpi_atTop' ha).mul hsin_lim).sub
      ((tendsto_const_div_varpi_atTop' ha lam).mul hcos_lim)
    simp only [pruferRRHS_def, one_mul]
    simpa using h1
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp
    (htend_rhs.eventually (Ici_mem_nhds (by linarith : (0 : ℝ) < Real.sqrt (1 - E ^ 2))))
  have hlog_mono : MonotoneOn (fun r ↦ Real.log (R r)) (Set.Ici r₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici r₀)
      (fun r _ ↦ (hR r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hR r).hasDerivWithinAt)
      (fun r hr ↦ hr₀ r (interior_subset hr))
  refine not_memLp_of_const_le_on_ray hR_cont (hRpos r₀) fun M hM ↦ ?_
  refine ⟨r₀, r₀ + (M + 1) / R r₀ ^ 2,
    by linarith [div_pos (by linarith : 0 < M + 1) (sq_pos_of_pos (hRpos r₀))], by ring,
    fun r hr ↦ ?_⟩
  have hle := hlog_mono (mem_Ici.mpr le_rfl) hr.1 hr.1
  rw [← Real.exp_log (hRpos r₀), ← Real.exp_log (hRpos r)]
  exact Real.exp_le_exp.mpr hle

/-! ### 3. Bound-State / Saddles-Connector Equivalence -/

private lemma lam_ne_zero_of_thetaConnector {a E κ lam : ℝ} (ha : 0 < a) (ha_lt : a < 1 / 2)
    (hκ : IsHalfInt κ) (hE : E ∈ Set.Ioo (0 : ℝ) 1) {N_Θ : ℤ}
    (hconn : IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
      (-lam) N_Θ) :
    lam ≠ 0 := by
  have hlam_eq := thetaConnectorLam_unique hκ.ne_zero hconn
  have hE_icc : E ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hE
  have hκ_abs := hκ.abs_ge_half
  rw [hlam_eq]
  by_cases hN : 0 ≤ N_Θ
  · have hb := thetaConnectorLam_bounds_nonneg ha hE_icc hκ.ne_zero hN
    rcases hκ.ne_zero.lt_or_gt with hneg | hpos
    · rw [abs_of_neg hneg] at hκ_abs
      have := (hb.2 hneg).1
      linarith
    · rw [abs_of_pos hpos] at hκ_abs
      have := (hb.1 hpos).1
      linarith
  · have hN' : N_Θ ≤ -1 := by omega
    have hb := thetaConnectorLam_bounds_neg ha hE_icc hκ.ne_zero hN'
    rcases hκ.ne_zero.lt_or_gt with hneg | hpos
    · rw [abs_of_neg hneg] at hκ_abs
      have := (hb.2 hneg).2
      linarith
    · rw [abs_of_pos hpos] at hκ_abs
      have := (hb.1 hpos).2
      linarith

/-- Any separated `L²` bound state `(R, Ω, S, Θ)` determines integer winding numbers
`(N_Θ, N_Ω)` for which `thetaFlow` and `omegaFlow` simultaneously possess saddles connectors. -/
theorem isSeparatedBoundState_saddlesConnectors_with_winding {a γ κ E lam : ℝ}
    (ha : 0 < a) (ha_lt : a < 1 / 2) (hγ : γ < 0) (hκ : IsHalfInt κ)
    (hE : E ∈ Set.Ioo (0 : ℝ) 1) {R Ω S Θ : ℝ → ℝ}
    (h : IsSeparatedBoundState E κ γ a lam R Ω S Θ) :
    ∃ N_Θ N_Ω : ℤ,
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-lam) N_Θ ∧
      IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N_Ω := by
  let Θc : ℝ → ℝ := fun τ ↦ Θ (thetaOfTau τ)
  have hΘc : ∀ τ : ℝ, HasDerivAt Θc ((thetaFlow a E κ).g (-lam) (thetaOfTau τ) (Θc τ)) τ := by
    intro τ
    simpa [Θc, thetaFlow_g] using pruferTheta_iff_dynsysTh.mp h.th_deriv τ
  have hreg_th := thetaFlow_isCylinderReg a E κ
  have hx_th := thetaOfTau_isBaseFlow a E κ
  have heq_th := thetaFlow_hasCylinderEquilibria a E hκ.ne_zero
  have hmem_th := mem_thetaFlow_I a E κ (-lam)
  obtain ⟨⟨Lm, hLm0, hLm_tend⟩, ⟨Lp, hLp0, hLp_tend⟩⟩ :=
    thetaFlow_isHeteroclinic ha hκ.ne_zero (-lam) hmem_th Θc hΘc
  have hLm_sad : (Lm : Real.Angle) = (thetaSMinus κ (-lam) : Real.Angle) := by
    rcases (heq_th.eq_left_iff (-lam) hmem_th Lm).mp hLm0 with hN | hS
    · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hN
      have hLm_eq : Lm = thetaNMinus κ (-lam) + 2 * Real.pi * k := by linarith
      rw [hLm_eq] at hLm_tend
      exact absurd h.S_memLp
        (ang_S_not_memLp_of_tendsto_nMinus ha hκ h.S_pos h.S_deriv h.th_deriv hLm_tend)
    · exact hS
  have hLp_sad : (Lp : Real.Angle) = (thetaSPlus κ (-lam) : Real.Angle) := by
    rcases (heq_th.eq_right_iff (-lam) hmem_th Lp).mp hLp0 with hS | hN
    · exact hS
    · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hN
      have hLp_eq : Lp = thetaNPlus κ (-lam) + 2 * Real.pi * k := by linarith
      rw [hLp_eq] at hLp_tend
      exact absurd h.S_memLp
        (ang_S_not_memLp_of_tendsto_nPlus ha hκ h.S_pos h.S_deriv h.th_deriv hLp_tend)
  obtain ⟨kM, hkM⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hLm_sad
  obtain ⟨kP, hkP⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hLp_sad
  have hLm_eq : Lm = thetaSMinus κ (-lam) + 2 * Real.pi * kM := by linarith
  have hLp_eq : Lp = thetaSPlus κ (-lam) + 2 * Real.pi * kP := by linarith
  have hΘc_eq : ∀ τ : ℝ, Θc τ =
      unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam) τ +
        2 * Real.pi * kM :=
    isUniqueUnstableSaddle_of_hasCylinderEquilibria hreg_th hx_th heq_th hmem_th kM Θc hΘc
      (hLm_eq ▸ hLm_tend)
  have hΘ_top : Tendsto
      (unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam)) atTop
      (𝓝 (thetaSPlus κ (-lam) - 2 * Real.pi * ((kM - kP : ℤ) : ℝ))) := by
    have hfun : unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam) =
        fun τ ↦ Θc τ - 2 * Real.pi * kM := by
      ext τ; linarith [hΘc_eq τ]
    rw [hfun]
    have hsub := hLp_tend.sub_const (2 * Real.pi * kM)
    have hlim_eq : Lp - 2 * Real.pi * kM =
        thetaSPlus κ (-lam) - 2 * Real.pi * ((kM - kP : ℤ) : ℝ) := by
      rw [hLp_eq]; push_cast; ring
    rwa [← hlim_eq]
  have hΘ_conn : IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
      (-lam) (kM - kP) :=
    (isSaddlesConnector_iff_tendsto_top hreg_th hx_th heq_th hmem_th (kM - kP)).mpr hΘ_top
  have hlam_ne : lam ≠ 0 := lam_ne_zero_of_thetaConnector ha ha_lt hκ hE hΘ_conn
  let Ωc : ℝ → ℝ := fun τ ↦ Ω (a * τ)
  have hΩc : ∀ τ : ℝ, HasDerivAt Ωc ((omegaFlow a γ κ lam).g E (xiOfTau τ) (Ωc τ)) τ := by
    intro τ
    simpa [Ωc, omegaFlow_def] using (pruferOm_iff_dynsysOm ha).mp h.om_deriv τ
  have hreg_om := omegaFlow_isCylinderReg a γ κ lam
  have hx_om := xiOfTau_isBaseFlow a γ κ lam
  have heq_om := omegaFlow_hasCylinderEquilibria ha γ κ lam
  obtain ⟨⟨LmOm, hLmOm0, hLmOm_tend⟩, ⟨LpOm, hLpOm0, hLpOm_tend⟩⟩ :=
    omegaFlow_isHeteroclinic ha ha_lt hγ hκ hlam_ne E hE Ωc hΩc
  have hdiv_bot : Tendsto (fun r : ℝ ↦ r / a) atBot atBot := by
    rw [tendsto_atBot_atBot]
    intro b
    exact ⟨b * a, fun r hr ↦ (div_le_iff₀ ha).mpr hr⟩
  have hdiv_top : Tendsto (fun r : ℝ ↦ r / a) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b * a, fun r hr ↦ (le_div_iff₀ ha).mpr hr⟩
  have hΩ_bot : Tendsto Ω atBot (𝓝 LmOm) := by
    have heq : Ω = fun r ↦ Ωc (r / a) := funext fun r ↦ by dsimp [Ωc]; rw [mul_div_cancel₀ _ ha.ne']
    rw [heq]
    exact hLmOm_tend.comp hdiv_bot
  have hΩ_top : Tendsto Ω atTop (𝓝 LpOm) := by
    have heq : Ω = fun r ↦ Ωc (r / a) := funext fun r ↦ by dsimp [Ωc]; rw [mul_div_cancel₀ _ ha.ne']
    rw [heq]
    exact hLpOm_tend.comp hdiv_top
  have hLmOm_sad : (LmOm : Real.Angle) = (sMinusOm E : Real.Angle) := by
    rcases (heq_om.eq_left_iff E hE LmOm).mp hLmOm0 with hN | hS
    · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hN
      have hEq : LmOm = nMinusOm E + 2 * Real.pi * k := by linarith
      rw [hEq] at hΩ_bot
      exact absurd h.R_memLp
        (rad_R_not_memLp_of_tendsto_nMinusOm ha hE.1 hE.2 h.R_pos h.R_deriv hΩ_bot)
    · exact hS
  have hLpOm_sad : (LpOm : Real.Angle) = (sPlusOm E : Real.Angle) := by
    rcases (heq_om.eq_right_iff E hE LpOm).mp hLpOm0 with hS | hN
    · exact hS
    · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hN
      have hEq : LpOm = nPlusOm E + 2 * Real.pi * k := by linarith
      rw [hEq] at hΩ_top
      exact absurd h.R_memLp
        (rad_R_not_memLp_of_tendsto_nPlusOm ha hE.1 hE.2 h.R_pos h.R_deriv hΩ_top)
  obtain ⟨mM, hmM⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hLmOm_sad
  obtain ⟨mP, hmP⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hLpOm_sad
  have hLmOm_eq : LmOm = sMinusOm E + 2 * Real.pi * mM := by linarith
  have hLpOm_eq : LpOm = sPlusOm E + 2 * Real.pi * mP := by linarith
  have hΩc_eq : ∀ τ : ℝ, Ωc τ =
      unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ + 2 * Real.pi * mM :=
    isUniqueUnstableSaddle_of_hasCylinderEquilibria hreg_om hx_om heq_om hE mM Ωc hΩc
      (hLmOm_eq ▸ hLmOm_tend)
  have hΩ_top_sad : Tendsto (unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E) atTop
      (𝓝 (sPlusOm E - 2 * Real.pi * ((mM - mP : ℤ) : ℝ))) := by
    have hfun : unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E =
        fun τ ↦ Ωc τ - 2 * Real.pi * mM := by
      ext τ; linarith [hΩc_eq τ]
    rw [hfun]
    have hsub := hLpOm_tend.sub_const (2 * Real.pi * mM)
    have hlim_eq : LpOm - 2 * Real.pi * mM =
        sPlusOm E - 2 * Real.pi * ((mM - mP : ℤ) : ℝ) := by
      rw [hLpOm_eq]; push_cast; ring
    rwa [← hlim_eq]
  have hΩ_conn : IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E (mM - mP) :=
    (isSaddlesConnector_iff_tendsto_top hreg_om hx_om heq_om hE (mM - mP)).mpr hΩ_top_sad
  exact ⟨kM - kP, mM - mP, hΘ_conn, hΩ_conn⟩

private lemma kappa_mul_cos_thetaSMinus {κ : ℝ} (hκ : κ ≠ 0) (lam : ℝ) :
    κ * Real.cos (thetaSMinus κ (-lam)) = |κ| := by
  rcases hκ.lt_or_gt with hneg | hpos
  · rw [thetaSMinus_neg hneg, Real.cos_pi, abs_of_neg hneg]
    ring
  · rw [thetaSMinus_pos hpos, Real.cos_zero, abs_of_pos hpos]
    ring

private lemma kappa_mul_cos_thetaSPlus_sub {κ : ℝ} (hκ : κ ≠ 0) (lam : ℝ) (N : ℤ) :
    κ * Real.cos (thetaSPlus κ (-lam) - 2 * Real.pi * N) = -|κ| := by
  have hk : thetaSPlus κ (-lam) - 2 * Real.pi * N =
      thetaSPlus κ (-lam) + ((-N : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hk, Real.cos_add_int_mul_two_pi]
  rcases hκ.lt_or_gt with hneg | hpos
  · rw [thetaSPlus_neg hneg, Real.cos_zero, abs_of_neg hneg]
    ring
  · rw [thetaSPlus_pos hpos, Real.cos_neg, Real.cos_pi, abs_of_pos hpos]
    ring

/-- Any pair of `Θ`- and `Ω`-saddles connectors yields a separated `L²` bound state
`(R, Ω, S, Θ)` whose angle functions coincide with the canonical unstable saddle orbits. -/
theorem exists_separatedBoundState_of_saddlesConnectors {a γ κ E lam : ℝ}
    (ha : 0 < a) (hκ : κ ≠ 0) (hE : E ∈ Set.Ioo (0 : ℝ) 1) {N_Θ N_Ω : ℤ}
    (hΘ_conn : IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
      (-lam) N_Θ)
    (hΩ_conn : IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N_Ω) :
    ∃ R Ω S Θ : ℝ → ℝ,
      IsSeparatedBoundState E κ γ a lam R Ω S Θ ∧
      (∀ τ, Θ (thetaOfTau τ) =
        unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam) τ) ∧
      (∀ τ, Ω (a * τ) = unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ) := by
  let Θc := unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam)
  let Ωc := unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E
  let Θ : ℝ → ℝ := fun θ ↦ Θc (tauOfTheta θ)
  let Ω : ℝ → ℝ := fun r ↦ Ωc (r / a)
  have hreg_th := thetaFlow_isCylinderReg a E κ
  have hx_th := thetaOfTau_isBaseFlow a E κ
  have heq_th := thetaFlow_hasCylinderEquilibria a E hκ
  have hmem_th := mem_thetaFlow_I a E κ (-lam)
  have hreg_om := omegaFlow_isCylinderReg a γ κ lam
  have hx_om := xiOfTau_isBaseFlow a γ κ lam
  have heq_om := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have hΘc_d := unstableSaddleOrbit_hasDerivAt hreg_th hx_th heq_th hmem_th
  have hΘc_bot := unstableSaddleOrbit_tendsto hreg_th hx_th heq_th hmem_th
  have hΘc_top := (isSaddlesConnector_iff_tendsto_top hreg_th hx_th heq_th hmem_th N_Θ).mp hΘ_conn
  have hΩc_d := unstableSaddleOrbit_hasDerivAt hreg_om hx_om heq_om hE
  have hΩc_bot := unstableSaddleOrbit_tendsto hreg_om hx_om heq_om hE
  have hΩc_top := (isSaddlesConnector_iff_tendsto_top hreg_om hx_om heq_om hE N_Ω).mp hΩ_conn
  have hΘ_eq : ∀ τ, Θ (thetaOfTau τ) = Θc τ := fun τ ↦ by
    dsimp only [Θ]
    rw [tauOfTheta_thetaOfTau]
  have hΩ_eq : ∀ τ, Ω (a * τ) = Ωc τ := fun τ ↦ by
    dsimp only [Ω]
    rw [mul_div_cancel_left₀ _ ha.ne']
  have hΘ_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi, HasDerivAt Θ (pruferThetaRHS E κ a 1 lam θ (Θ θ)) θ :=
    pruferTheta_iff_dynsysTh.mpr fun τ ↦ by
      have hd := hΘc_d τ
      rw [thetaFlow_g, neg_neg] at hd
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hΘ_eq t)).congr_deriv ?_
      rw [hΘ_eq τ]
  have hΩ_deriv : ∀ r : ℝ, HasDerivAt Ω (pruferOmRHS E κ γ a 1 lam r (Ω r)) r :=
    (pruferOm_iff_dynsysOm ha).mpr fun τ ↦ by
      have hd := hΩc_d τ
      change HasDerivAt Ωc (omegaFieldRHS a γ κ lam E (xiOfTau τ) (Ωc τ)) τ at hd
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hΩ_eq t)).congr_deriv ?_
      rw [hΩ_eq τ]
  let f_R : ℝ → ℝ := fun r ↦ pruferRRHS a 1 lam r (Ω r)
  let R : ℝ → ℝ := fun r ↦ Real.exp (∫ x in (0 : ℝ)..r, f_R x)
  have hR_pos : ∀ r : ℝ, 0 < R r := fun r ↦ Real.exp_pos _
  have hΩ_cont : Continuous Ω :=
    continuous_iff_continuousAt.mpr fun r ↦ (hΩ_deriv r).continuousAt
  have hw_cont : Continuous (varpi a) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_varpi ha.ne' r).continuousAt
  have hf_R_cont : Continuous f_R := by
    have heq : f_R = fun r ↦ 1 * r / varpi a r * Real.sin (Ω r) -
        lam / varpi a r * Real.cos (Ω r) :=
      funext fun r ↦ pruferRRHS_def a 1 lam r (Ω r)
    rw [heq]
    have h1 : Continuous (fun r : ℝ ↦ 1 * r / varpi a r) :=
      (continuous_const.mul continuous_id).div hw_cont (varpi_ne_zero ha.ne')
    have h2 : Continuous (fun r : ℝ ↦ lam / varpi a r) :=
      continuous_const.div hw_cont (varpi_ne_zero ha.ne')
    exact (h1.mul (Real.continuous_sin.comp hΩ_cont)).sub
      (h2.mul (Real.continuous_cos.comp hΩ_cont))
  have hR_deriv : ∀ r : ℝ, HasDerivAt (fun x ↦ Real.log (R x)) (pruferRRHS a 1 lam r (Ω r)) r := by
    intro r
    have hlog : (fun x ↦ Real.log (R x)) = fun x ↦ ∫ s in (0 : ℝ)..x, f_R s := by
      ext x; exact Real.log_exp _
    rw [hlog]
    exact (hf_R_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hdiv_bot : Tendsto (fun r : ℝ ↦ r / a) atBot atBot := by
    rw [tendsto_atBot_atBot]
    intro b
    exact ⟨b * a, fun r hr ↦ (div_le_iff₀ ha).mpr hr⟩
  have hdiv_top : Tendsto (fun r : ℝ ↦ r / a) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b * a, fun r hr ↦ (le_div_iff₀ ha).mpr hr⟩
  have hΩ_bot : Tendsto Ω atBot (𝓝 (-Real.pi + Real.arccos E + 2 * Real.pi * (0 : ℤ))) := by
    have h1 := hΩc_bot.comp hdiv_bot
    simpa [sMinusOm_def, Function.comp_def] using h1
  have hΩ_top : Tendsto Ω atTop (𝓝 (-Real.arccos E + 2 * Real.pi * ((-N_Ω : ℤ) : ℝ))) := by
    have h1 := hΩc_top.comp hdiv_top
    have heq : sPlusOm E - 2 * Real.pi * N_Ω = -Real.arccos E + 2 * Real.pi * ((-N_Ω : ℤ) : ℝ) :=
      by rw [sPlusOm_def]; push_cast; ring
    rwa [heq] at h1
  have hR_memLp : MemLp R 2 volume :=
    memLp_of_tendsto_rad_saddles ha hE.1 hE.2 hR_pos hR_deriv hΩ_bot hΩ_top
  let f_S : ℝ → ℝ := fun t ↦
    -a * Real.sin (thetaOfTau t) * Real.cos (thetaOfTau t) * Real.sin (Θc t) -
      a * E * Real.sin (thetaOfTau t) ^ 2 * Real.cos (Θc t) + κ * Real.cos (Θc t)
  have hf_S_eq : ∀ t : ℝ, f_S t =
      pruferSRHS E κ a 1 (thetaOfTau t) (Θc t) * Real.sin (thetaOfTau t) := by
    intro t
    have hmem := thetaOfTau_mem_Ioo t
    have hsin_ne : Real.sin (thetaOfTau t) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2).ne'
    dsimp only [f_S]
    rw [pruferSRHS_def]
    field_simp [hsin_ne]
    ring
  have hθ_cont : Continuous thetaOfTau :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_thetaOfTau t).continuousAt
  have hΘc_cont : Continuous Θc :=
    continuous_iff_continuousAt.mpr fun t ↦ (hΘc_d t).continuousAt
  have hf_S_cont : Continuous f_S := by
    dsimp only [f_S]
    fun_prop
  let L_S : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f_S s
  let Sc : ℝ → ℝ := fun t ↦ Real.exp (L_S t)
  let S : ℝ → ℝ := fun θ ↦ Sc (tauOfTheta θ)
  have hL_S_deriv : ∀ t : ℝ, HasDerivAt L_S (f_S t) t := fun t ↦
    (hf_S_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hS_pos : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 < S θ := fun _ _ ↦ Real.exp_pos _
  have hS_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivAt (fun x ↦ Real.log (S x)) (pruferSRHS E κ a 1 θ (Θ θ)) θ := by
    intro θ hθ
    have hlog : (fun x ↦ Real.log (S x)) = fun x ↦ L_S (tauOfTheta x) := by
      ext x; exact Real.log_exp _
    rw [hlog]
    have hcomp := (hL_S_deriv (tauOfTheta θ)).comp θ (hasDerivAt_tauOfTheta hθ)
    refine hcomp.congr_deriv ?_
    have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    rw [hf_S_eq, thetaOfTau_tauOfTheta hθ]
    change pruferSRHS E κ a 1 θ (Θ θ) * Real.sin θ * (1 / Real.sin θ) =
      pruferSRHS E κ a 1 θ (Θ θ)
    field_simp [hsin_ne]
  have hf_S_bot : Tendsto f_S atBot (𝓝 |κ|) := by
    have hs : Tendsto (fun t ↦ Real.sin (thetaOfTau t)) atBot (𝓝 0) := by
      simpa [Function.comp_def] using
        Real.continuous_sin.continuousAt.tendsto.comp tendsto_thetaOfTau_atBot
    have hc : Tendsto (fun t ↦ Real.cos (thetaOfTau t)) atBot (𝓝 1) := by
      simpa [Function.comp_def] using
        Real.continuous_cos.continuousAt.tendsto.comp tendsto_thetaOfTau_atBot
    have hsΘ : Tendsto (fun t ↦ Real.sin (Θc t)) atBot (𝓝 (Real.sin (thetaSMinus κ (-lam)))) :=
      Real.continuous_sin.continuousAt.tendsto.comp hΘc_bot
    have hcΘ : Tendsto (fun t ↦ Real.cos (Θc t)) atBot (𝓝 (Real.cos (thetaSMinus κ (-lam)))) :=
      Real.continuous_cos.continuousAt.tendsto.comp hΘc_bot
    have hlim : Tendsto
        (fun t ↦ -a * Real.sin (thetaOfTau t) * Real.cos (thetaOfTau t) * Real.sin (Θc t) -
          a * E * Real.sin (thetaOfTau t) ^ 2 * Real.cos (Θc t) + κ * Real.cos (Θc t))
        atBot (𝓝 (-a * 0 * 1 * Real.sin (thetaSMinus κ (-lam)) -
          a * E * 0 ^ 2 * Real.cos (thetaSMinus κ (-lam)) +
          κ * Real.cos (thetaSMinus κ (-lam)))) :=
      ((((tendsto_const_nhds.mul hs).mul hc).mul hsΘ).sub
        ((tendsto_const_nhds.mul (hs.pow 2)).mul hcΘ)).add (tendsto_const_nhds.mul hcΘ)
    simpa [f_S, kappa_mul_cos_thetaSMinus hκ lam] using hlim
  have hf_S_top : Tendsto f_S atTop (𝓝 (-|κ|)) := by
    have hs : Tendsto (fun t ↦ Real.sin (thetaOfTau t)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        Real.continuous_sin.continuousAt.tendsto.comp tendsto_thetaOfTau_atTop
    have hc : Tendsto (fun t ↦ Real.cos (thetaOfTau t)) atTop (𝓝 (-1)) := by
      simpa [Function.comp_def] using
        Real.continuous_cos.continuousAt.tendsto.comp tendsto_thetaOfTau_atTop
    have hsΘ : Tendsto (fun t ↦ Real.sin (Θc t)) atTop
        (𝓝 (Real.sin (thetaSPlus κ (-lam) - 2 * Real.pi * N_Θ))) :=
      Real.continuous_sin.continuousAt.tendsto.comp hΘc_top
    have hcΘ : Tendsto (fun t ↦ Real.cos (Θc t)) atTop
        (𝓝 (Real.cos (thetaSPlus κ (-lam) - 2 * Real.pi * N_Θ))) :=
      Real.continuous_cos.continuousAt.tendsto.comp hΘc_top
    have hlim : Tendsto
        (fun t ↦ -a * Real.sin (thetaOfTau t) * Real.cos (thetaOfTau t) * Real.sin (Θc t) -
          a * E * Real.sin (thetaOfTau t) ^ 2 * Real.cos (Θc t) + κ * Real.cos (Θc t))
        atTop (𝓝 (-a * 0 * (-1) * Real.sin (thetaSPlus κ (-lam) - 2 * Real.pi * N_Θ) -
          a * E * 0 ^ 2 * Real.cos (thetaSPlus κ (-lam) - 2 * Real.pi * N_Θ) +
          κ * Real.cos (thetaSPlus κ (-lam) - 2 * Real.pi * N_Θ))) :=
      ((((tendsto_const_nhds.mul hs).mul hc).mul hsΘ).sub
        ((tendsto_const_nhds.mul (hs.pow 2)).mul hcΘ)).add (tendsto_const_nhds.mul hcΘ)
    simpa [f_S, kappa_mul_cos_thetaSPlus_sub hκ lam N_Θ] using hlim
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp
    (hf_S_bot.eventually (Ici_mem_nhds (abs_pos.mpr hκ)))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    (hf_S_top.eventually (Iic_mem_nhds (neg_lt_zero.mpr (abs_pos.mpr hκ))))
  have hL_mono : MonotoneOn L_S (Set.Iic T₁) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic T₁)
      (fun t _ ↦ (hL_S_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hL_S_deriv t).hasDerivWithinAt)
      (fun t ht ↦ hT₁ t (interior_subset ht))
  have hL_anti : AntitoneOn L_S (Set.Ici T₂) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T₂)
      (fun t _ ↦ (hL_S_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hL_S_deriv t).hasDerivWithinAt)
      (fun t ht ↦ hT₂ t (interior_subset ht))
  have hSc_cont : Continuous Sc :=
    Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun t ↦ (hL_S_deriv t).continuousAt)
  let A : ℝ := min T₁ T₂
  let B : ℝ := max T₁ T₂
  have hAB : A ≤ B := min_le_max
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hAB) hSc_cont.continuousOn
  set C : ℝ := max (Sc T₁) (max (Sc T₂) (Sc t₀))
  have hSc_bd : ∀ t : ℝ, Sc t ≤ C := by
    intro t
    by_cases ht1 : t ≤ T₁
    · exact (Real.exp_le_exp.mpr (hL_mono ht1 (mem_Iic.mpr le_rfl) ht1)).trans (le_max_left _ _)
    · by_cases ht2 : T₂ ≤ t
      · exact (Real.exp_le_exp.mpr (hL_anti (mem_Ici.mpr le_rfl) ht2 ht2)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · have hmem : t ∈ Set.Icc A B :=
          ⟨(min_le_left _ _).trans (not_le.mp ht1).le,
            (not_le.mp ht2).le.trans (le_max_right _ _)⟩
        exact (ht₀ hmem).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS_cont : ContinuousOn S (Set.Ioo 0 Real.pi) :=
    hSc_cont.continuousOn.comp
      (fun θ hθ ↦ (hasDerivAt_tauOfTheta hθ).continuousAt.continuousWithinAt)
      (fun _ _ ↦ mem_univ _)
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hS_memLp : MemLp S 2 (volume.restrict (Set.Ioo 0 Real.pi)) := by
    refine MemLp.of_bound (hS_cont.aestronglyMeasurable measurableSet_Ioo) C ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (hS_pos θ hθ)]
    exact hSc_bd (tauOfTheta θ)
  exact ⟨R, Ω, S, Θ,
    ⟨hR_pos, hS_pos, hΩ_deriv, hR_deriv, hΘ_deriv, hS_deriv, hR_memLp, hS_memLp⟩,
    hΘ_eq, hΩ_eq⟩

/-- Exact equivalence between separated `L²` bound states and simultaneous existence of `Θ`-
and `Ω`-saddles connectors. -/
theorem isSeparatedBoundState_iff_saddlesConnectors {a γ κ E lam : ℝ}
    (ha : 0 < a) (ha_lt : a < 1 / 2) (hγ : γ < 0) (hκ : IsHalfInt κ)
    (hE : E ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ R Ω S Θ : ℝ → ℝ, IsSeparatedBoundState E κ γ a lam R Ω S Θ) ↔
      (∃ N_Θ : ℤ, IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
        (-lam) N_Θ) ∧
      (∃ N_Ω : ℤ, IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N_Ω) := by
  constructor
  · rintro ⟨R, Ω, S, Θ, h⟩
    obtain ⟨N_Θ, N_Ω, hΘ, hΩ⟩ :=
      isSeparatedBoundState_saddlesConnectors_with_winding ha ha_lt hγ hκ hE h
    exact ⟨⟨N_Θ, hΘ⟩, ⟨N_Ω, hΩ⟩⟩
  · rintro ⟨⟨N_Θ, hΘ⟩, ⟨N_Ω, hΩ⟩⟩
    obtain ⟨R, Ω, S, Θ, h, _, _⟩ :=
      exists_separatedBoundState_of_saddlesConnectors ha hκ.ne_zero hE hΘ hΩ
    exact ⟨R, Ω, S, Θ, h⟩

end

end Papers.arxiv_2112_00073
