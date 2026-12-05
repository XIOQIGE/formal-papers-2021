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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2103_12916.Breathers
public import Papers.arxiv_2103_12916.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2103_12916.Basic
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Uniform Hyperbolic Decay Bounds and Stress-Energy Regularity for Breathers

This module establishes weighted hyperbolic integrability and boundary asymptotics, defines the
static Sine–Gordon breather stress-energy components `breatherE`, `breatherP`, and `breatherS`,
and proves uniform `sech²` decay bounds (for the stress-energy components and their first time
derivatives) together with joint `C¹` space-time regularity for *Solitons: Kinks, Collisions and
Breathers* (`arXiv:2103.12916v1`), supporting the tilted-slice conservation argument in
`Papers.arxiv_2103_12916.MovingBreathers`.

## Main declarations

* `Papers.arxiv_2103_12916.integrable_one_add_abs_mul_inv_cosh_sq`: global integrability of
  `(1 + |y|) sech²(p y)` for `p > 0`.
* `Papers.arxiv_2103_12916.tendsto_mul_inv_cosh_sq_atBot`,
  `Papers.arxiv_2103_12916.tendsto_mul_inv_cosh_sq_atTop`: decay of `y sech²(p y)` as
  `y → ±∞`.
* `Papers.arxiv_2103_12916.breatherE`,
  `Papers.arxiv_2103_12916.breatherE_eq_energyDensity`: static breather energy density.
* `Papers.arxiv_2103_12916.breatherP`,
  `Papers.arxiv_2103_12916.breatherP_eq_momentumDensity`: static breather momentum density.
* `Papers.arxiv_2103_12916.breatherS`,
  `Papers.arxiv_2103_12916.breatherS_eq`: static breather momentum-flux density.
* `Papers.arxiv_2103_12916.breather_uniform_sech_bounds`: uniform `sech²(√(1 - ω²) y)` bounds
  on `breatherE`, `breatherP`, `breatherS` and their time derivatives.
* `Papers.arxiv_2103_12916.contDiff_breatherStress`: joint `C¹` regularity of the breather
  stress-energy tensor components on `ℝ × ℝ`.

## Source correspondence

* `solitons_project_sickotra_arXiv.tex`, Section 5.2.2 (`\subsubsection{Moving Breathers \&
  Breather Energy}`, lines 1058–1083, supporting eqs. \eqref{boostedb}–\eqref{breathermom}).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_12916

open Filter MeasureTheory Set
open scoped Topology

private theorem one_sub_sq_pos {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) : 0 < 1 - ω ^ 2 := by
  nlinarith [hω.1, hω.2]

private theorem abs_arctan_le_abs (z : ℝ) : |Real.arctan z| ≤ |z| := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hz), abs_of_nonneg hz]
    exact Real.arctan_le_self hz
  · have hle : Real.arctan z ≤ 0 := by
      linarith [Real.arctan_nonneg.mpr (neg_nonneg.mpr hz), Real.arctan_neg z]
    rw [abs_of_nonpos hle, abs_of_nonpos hz, ← Real.arctan_neg]
    exact Real.arctan_le_self (neg_nonneg.mpr hz)

private theorem abs_mul_inv_cosh_sq_le {p : ℝ} (hp : 0 < p) (y : ℝ) :
    |y| * (Real.cosh (p * y))⁻¹ ^ 2 ≤ (4 * p⁻¹) * Real.exp (-p * |y|) := by
  have hcosh_le := inv_cosh_le_two_mul_exp_neg_abs (p * y)
  have habs_py : |p * y| = p * |y| := by rw [abs_mul, abs_of_pos hp]
  have hsq : (Real.cosh (p * y))⁻¹ ^ 2 ≤ 4 * Real.exp (-2 * p * |y|) := by
    calc (Real.cosh (p * y))⁻¹ ^ 2
        ≤ (2 * Real.exp (-|p * y|)) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos _).le) hcosh_le 2
      _ = 4 * (Real.exp (-|p * y|) * Real.exp (-|p * y|)) := by ring
      _ = 4 * Real.exp (-2 * p * |y|) := by
          rw [← Real.exp_add, habs_py]
          ring_nf
  have hlin_exp : p * |y| ≤ Real.exp (p * |y|) := by
    linarith [Real.add_one_le_exp (p * |y|)]
  calc |y| * (Real.cosh (p * y))⁻¹ ^ 2
      ≤ |y| * (4 * Real.exp (-2 * p * |y|)) := by gcongr
    _ = (4 * p⁻¹) * ((p * |y|) * Real.exp (-2 * p * |y|)) := by
        have hp_ne : p ≠ 0 := hp.ne'
        field_simp
    _ ≤ (4 * p⁻¹) * (Real.exp (p * |y|) * Real.exp (-2 * p * |y|)) := by gcongr
    _ = (4 * p⁻¹) * Real.exp (-p * |y|) := by
        rw [← Real.exp_add]
        ring_nf

/-- Global integrability of `(1 + |y|) * sech²(p * y)` on `ℝ` for `p > 0`. -/
theorem integrable_one_add_abs_mul_inv_cosh_sq {p : ℝ} (hp : 0 < p) :
    Integrable (fun y : ℝ ↦ (1 + |y|) * (Real.cosh (p * y))⁻¹ ^ 2) := by
  have hdom : Integrable (fun y : ℝ ↦
      (Real.cosh (p * y))⁻¹ ^ 2 + (4 * p⁻¹) * Real.exp (-p * |y|)) :=
    (integrable_inv_cosh_sq_mul hp.ne').add
      ((integrable_exp_neg_mul_abs hp).const_mul (4 * p⁻¹))
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  have hpos : 0 ≤ (1 + |y|) * (Real.cosh (p * y))⁻¹ ^ 2 := by positivity
  rw [Real.norm_of_nonneg hpos, add_mul, one_mul]
  linarith [abs_mul_inv_cosh_sq_le hp y]

/-- Asymptotic decay `y * sech²(p * y) → 0` as `y → -∞` for `p > 0`. -/
theorem tendsto_mul_inv_cosh_sq_atBot {p : ℝ} (hp : 0 < p) :
    Tendsto (fun y : ℝ ↦ y * (Real.cosh (p * y))⁻¹ ^ 2) atBot (nhds 0) := by
  have hlim : Tendsto (fun y : ℝ ↦ (4 * p⁻¹) * Real.exp (-p * |y|)) atBot (nhds 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ -p * |y|) atBot atBot :=
      (tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 * p⁻¹)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hlim)
  intro y
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]
  exact abs_mul_inv_cosh_sq_le hp y

/-- Asymptotic decay `y * sech²(p * y) → 0` as `y → +∞` for `p > 0`. -/
theorem tendsto_mul_inv_cosh_sq_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun y : ℝ ↦ y * (Real.cosh (p * y))⁻¹ ^ 2) atTop (nhds 0) := by
  have hlim : Tendsto (fun y : ℝ ↦ (4 * p⁻¹) * Real.exp (-p * |y|)) atTop (nhds 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ -p * |y|) atTop atBot :=
      (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 * p⁻¹)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hlim)
  intro y
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]
  exact abs_mul_inv_cosh_sq_le hp y

private theorem hasDerivAt_sgBreather_xt {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0)
    (y s : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y)
      ((-4 * ω ^ 2 * (1 - ω ^ 2) * Real.cos (ω * s) * Real.sinh (Real.sqrt (1 - ω ^ 2) * y) *
          (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * y) ^ 2 -
            (1 - ω ^ 2) * Real.sin (ω * s) ^ 2)) /
        (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * y) ^ 2 +
          (1 - ω ^ 2) * Real.sin (ω * s) ^ 2) ^ 2) s := by
  set p := Real.sqrt (1 - ω ^ 2)
  set D : ℝ → ℝ := fun r ↦
    ω ^ 2 * Real.cosh (p * y) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * r) ^ 2
  have hD_ne : D s ≠ 0 := (breatherDenom_pos hω hω0 y s).ne'
  have hderiv_eq : (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y) =
      fun r ↦ (-4 * ω * (1 - ω ^ 2) * Real.sinh (p * y)) * (Real.sin (ω * r) / D r) := by
    ext r
    rw [(hasDerivAt_sgBreather_x hω hω0 y r).deriv]
    ring
  rw [hderiv_eq]
  have hlin : HasDerivAt (fun r : ℝ ↦ ω * r) ω s := by
    simpa using (hasDerivAt_id' s).const_mul ω
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (ω * r)) (Real.cos (ω * s) * ω) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * s)).comp s hlin
  have hD : HasDerivAt D (2 * ω * (1 - ω ^ 2) * Real.sin (ω * s) * Real.cos (ω * s)) s := by
    have hsq : HasDerivAt (fun r : ℝ ↦ Real.sin (ω * r) ^ 2)
        (2 * Real.sin (ω * s) * (Real.cos (ω * s) * ω)) s := by
      convert hsin.pow 2 using 1; ring
    convert (hasDerivAt_const s (ω ^ 2 * Real.cosh (p * y) ^ 2)).add
      (hsq.const_mul (1 - ω ^ 2)) using 1
    ring
  have hquot := (hsin.div hD hD_ne).const_mul (-4 * ω * (1 - ω ^ 2) * Real.sinh (p * y))
  convert hquot using 1
  dsimp only [D] at *
  field_simp
  ring

/-- Energy density `ℰ(y, s)` of the static Sine–Gordon breather `sgBreather ω`. -/
def breatherE (ω y s : ℝ) : ℝ :=
  energyDensity sgPotential (sgBreather ω) y s

/-- Identification of `breatherE` with `energyDensity sgPotential (sgBreather ω)`. -/
theorem breatherE_eq_energyDensity (ω y s : ℝ) :
    breatherE ω y s = energyDensity sgPotential (sgBreather ω) y s := by
  rfl

/-- Momentum density `𝒫(y, s) = -u_t u_x` of the static Sine–Gordon breather `sgBreather ω`. -/
def breatherP (ω y s : ℝ) : ℝ :=
  momentumDensity (sgBreather ω) y s

/-- Identification of `breatherP` with `momentumDensity (sgBreather ω)`. -/
theorem breatherP_eq_momentumDensity (ω y s : ℝ) :
    breatherP ω y s = momentumDensity (sgBreather ω) y s := by
  rfl

/-- Momentum-flux density `𝒮(y, s) = (u_t² + u_x²) / 2 - V(u)` of the static Sine–Gordon
breather `sgBreather ω`. -/
def breatherS (ω y s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv (fun r ↦ sgBreather ω y r) s) ^ 2 +
    (1 / 2 : ℝ) * (deriv (fun z ↦ sgBreather ω z s) y) ^ 2 - sgPotential (sgBreather ω y s)

/-- Explicit formula for the static breather momentum-flux density `breatherS`. -/
theorem breatherS_eq (ω y s : ℝ) :
    breatherS ω y s =
      (1 / 2 : ℝ) * (deriv (fun r ↦ sgBreather ω y r) s) ^ 2 +
        (1 / 2 : ℝ) * (deriv (fun z ↦ sgBreather ω z s) y) ^ 2 -
        sgPotential (sgBreather ω y s) := by
  rfl

private theorem breather_first_order_sech_bounds {ω : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y s : ℝ,
      |sgBreather ω y s| ≤ K * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ ∧
      |deriv (fun z ↦ sgBreather ω z s) y| ≤ K * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ ∧
      |deriv (fun r ↦ sgBreather ω y r) s| ≤ K * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ := by
  set p := Real.sqrt (1 - ω ^ 2)
  have h1ω : 0 < 1 - ω ^ 2 := one_sub_sq_pos hω
  have hp : 0 < p := Real.sqrt_pos.mpr h1ω
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω0
  have habs_ω : 0 < |ω| := abs_pos.mpr hω0
  set Cu : ℝ := 4 * p / |ω|
  set Cx : ℝ := 4 * |ω| * (1 - ω ^ 2) / ω ^ 2
  set Ct : ℝ := 4 * p
  refine ⟨max Cu (max Cx Ct), le_max_of_le_left (by positivity), fun y s ↦ ?_⟩
  have hcosh_pos : 0 < Real.cosh (p * y) := Real.cosh_pos (p * y)
  have hc_ne : Real.cosh (p * y) ≠ 0 := hcosh_pos.ne'
  have hden_pos := breatherDenom_pos hω hω0 y s
  have hden_lo : ω ^ 2 * Real.cosh (p * y) ^ 2 ≤
      ω ^ 2 * Real.cosh (p * y) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2 := by
    have : 0 ≤ (1 - ω ^ 2) * Real.sin (ω * s) ^ 2 := mul_nonneg h1ω.le (sq_nonneg _)
    linarith
  have hlo_pos : 0 < ω ^ 2 * Real.cosh (p * y) ^ 2 := by positivity
  have hsin1 : |Real.sin (ω * s)| ≤ 1 := Real.abs_sin_le_one _
  have hcos1 : |Real.cos (ω * s)| ≤ 1 := Real.abs_cos_le_one _
  have hsinh1 : |Real.sinh (p * y)| ≤ Real.cosh (p * y) := abs_sinh_le_cosh _
  have hu_le : |sgBreather ω y s| ≤ Cu * (Real.cosh (p * y))⁻¹ := by
    rw [sgBreather_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    refine (mul_le_mul_of_nonneg_left (abs_arctan_le_abs _) (by norm_num)).trans ?_
    rw [abs_mul, abs_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hcosh_pos]
    calc 4 * ((p / |ω|) * (|Real.sin (ω * s)| / Real.cosh (p * y)))
        ≤ 4 * ((p / |ω|) * (1 / Real.cosh (p * y))) := by gcongr
      _ = Cu * (Real.cosh (p * y))⁻¹ := by dsimp [Cu]; ring
  have hux_le : |deriv (fun z ↦ sgBreather ω z s) y| ≤ Cx * (Real.cosh (p * y))⁻¹ := by
    rw [(hasDerivAt_sgBreather_x hω hω0 y s).deriv, abs_div, abs_of_pos hden_pos]
    have hnum : |-4 * ω * (1 - ω ^ 2) * Real.sin (ω * s) * Real.sinh (p * y)| ≤
        4 * |ω| * (1 - ω ^ 2) * Real.cosh (p * y) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, show |-4| = (4 : ℝ) by norm_num, abs_of_pos h1ω]
      calc 4 * |ω| * (1 - ω ^ 2) * |Real.sin (ω * s)| * |Real.sinh (p * y)|
          ≤ 4 * |ω| * (1 - ω ^ 2) * 1 * Real.cosh (p * y) := by gcongr
        _ = 4 * |ω| * (1 - ω ^ 2) * Real.cosh (p * y) := by ring
    calc _ ≤ (4 * |ω| * (1 - ω ^ 2) * Real.cosh (p * y)) / (ω ^ 2 * Real.cosh (p * y) ^ 2) :=
          div_le_div₀ (by positivity) hnum hlo_pos hden_lo
      _ = Cx * (Real.cosh (p * y))⁻¹ := by dsimp [Cx]; field_simp
  have hut_le : |deriv (fun r ↦ sgBreather ω y r) s| ≤ Ct * (Real.cosh (p * y))⁻¹ := by
    rw [(hasDerivAt_sgBreather_t hω hω0 y s).deriv, abs_div, abs_of_pos hden_pos]
    have hnum : |4 * ω ^ 2 * p * Real.cos (ω * s) * Real.cosh (p * y)| ≤
        4 * ω ^ 2 * p * Real.cosh (p * y) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num, abs_sq,
        abs_of_pos hp, abs_of_pos hcosh_pos]
      calc 4 * ω ^ 2 * p * |Real.cos (ω * s)| * Real.cosh (p * y)
          ≤ 4 * ω ^ 2 * p * 1 * Real.cosh (p * y) := by gcongr
        _ = 4 * ω ^ 2 * p * Real.cosh (p * y) := by ring
    calc _ ≤ (4 * ω ^ 2 * p * Real.cosh (p * y)) / (ω ^ 2 * Real.cosh (p * y) ^ 2) :=
          div_le_div₀ (by positivity) hnum hlo_pos hden_lo
      _ = Ct * (Real.cosh (p * y))⁻¹ := by dsimp [Ct]; field_simp
  have hMu : Cu ≤ max Cu (max Cx Ct) := le_max_left _ _
  have hMx : Cx ≤ max Cu (max Cx Ct) := le_max_of_le_right (le_max_left _ _)
  have hMt : Ct ≤ max Cu (max Cx Ct) := le_max_of_le_right (le_max_right _ _)
  exact ⟨hu_le.trans (by gcongr), hux_le.trans (by gcongr), hut_le.trans (by gcongr)⟩

private theorem breather_second_order_sech_bounds {ω : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y s : ℝ,
      |deriv (fun z ↦ deriv (fun w ↦ sgBreather ω w s) z) y| ≤
        L * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ ∧
      |deriv (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y) s| ≤
        L * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ ∧
      |deriv (fun r ↦ deriv (fun q ↦ sgBreather ω y q) r) s| ≤
        L * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ := by
  set p := Real.sqrt (1 - ω ^ 2)
  have h1ω : 0 < 1 - ω ^ 2 := one_sub_sq_pos hω
  have hp : 0 < p := Real.sqrt_pos.mpr h1ω
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω0
  have habs_ω : 0 < |ω| := abs_pos.mpr hω0
  set Cxx : ℝ := 4 * |ω| * (1 - ω ^ 2) * p * (1 + 2 * ω ^ 2) / ω ^ 4
  set Cxt : ℝ := 4 * ω ^ 2 * (1 - ω ^ 2) / ω ^ 4
  set Ctt : ℝ := 4 * |ω| ^ 3 * p * (1 + 2 * (1 - ω ^ 2)) / ω ^ 4
  refine ⟨max Cxx (max Cxt Ctt), le_max_of_le_left (by positivity), fun y s ↦ ?_⟩
  have hcosh_pos : 0 < Real.cosh (p * y) := Real.cosh_pos (p * y)
  have hc_ne : Real.cosh (p * y) ≠ 0 := hcosh_pos.ne'
  have hden_pos := breatherDenom_pos hω hω0 y s
  have hden_lo : ω ^ 2 * Real.cosh (p * y) ^ 2 ≤
      ω ^ 2 * Real.cosh (p * y) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2 := by
    have : 0 ≤ (1 - ω ^ 2) * Real.sin (ω * s) ^ 2 := mul_nonneg h1ω.le (sq_nonneg _)
    linarith
  have hlo_pos : 0 < ω ^ 2 * Real.cosh (p * y) ^ 2 := by positivity
  have hsin1 : |Real.sin (ω * s)| ≤ 1 := Real.abs_sin_le_one _
  have hcos1 : |Real.cos (ω * s)| ≤ 1 := Real.abs_cos_le_one _
  have hsinh1 : |Real.sinh (p * y)| ≤ Real.cosh (p * y) := abs_sinh_le_cosh _
  have hsinh_sq : Real.sinh (p * y) ^ 2 ≤ Real.cosh (p * y) ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (p * y)]
  have hsin_sq : Real.sin (ω * s) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hcos_sq : Real.cos (ω * s) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have huxx_le : |deriv (fun z ↦ deriv (fun w ↦ sgBreather ω w s) z) y| ≤
      Cxx * (Real.cosh (p * y))⁻¹ := by
    rw [(hasDerivAt_sgBreather_xx hω hω0 y s).deriv, abs_div, abs_of_pos (sq_pos_of_pos hden_pos)]
    have hfac : |(ω ^ 2 * Real.cosh (p * y) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2) -
        2 * ω ^ 2 * Real.sinh (p * y) ^ 2| ≤ (1 + 2 * ω ^ 2) * Real.cosh (p * y) ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos hden_pos, abs_of_nonneg (by positivity)]
      have h1 : 1 ≤ Real.cosh (p * y) ^ 2 := by nlinarith [Real.one_le_cosh (p * y)]
      nlinarith
    have hnum : |-4 * ω * (1 - ω ^ 2) * p * Real.sin (ω * s) * Real.cosh (p * y) *
        ((ω ^ 2 * Real.cosh (p * y) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2) -
          2 * ω ^ 2 * Real.sinh (p * y) ^ 2)| ≤
        4 * |ω| * (1 - ω ^ 2) * p * (1 + 2 * ω ^ 2) * Real.cosh (p * y) ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, show |-4| = (4 : ℝ) by norm_num,
        abs_of_pos h1ω, abs_of_pos hp, abs_of_pos hcosh_pos]
      calc 4 * |ω| * (1 - ω ^ 2) * p * |Real.sin (ω * s)| * Real.cosh (p * y) *
            |(ω ^ 2 * Real.cosh (p * y) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2) -
              2 * ω ^ 2 * Real.sinh (p * y) ^ 2|
          ≤ 4 * |ω| * (1 - ω ^ 2) * p * 1 * Real.cosh (p * y) *
              ((1 + 2 * ω ^ 2) * Real.cosh (p * y) ^ 2) := by gcongr
        _ = 4 * |ω| * (1 - ω ^ 2) * p * (1 + 2 * ω ^ 2) * Real.cosh (p * y) ^ 3 := by ring
    calc _ ≤ (4 * |ω| * (1 - ω ^ 2) * p * (1 + 2 * ω ^ 2) * Real.cosh (p * y) ^ 3) /
            (ω ^ 2 * Real.cosh (p * y) ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hlo_pos)
            (pow_le_pow_left₀ hlo_pos.le hden_lo 2)
      _ = Cxx * (Real.cosh (p * y))⁻¹ := by dsimp [Cxx]; field_simp
  have huxt_le : |deriv (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y) s| ≤
      Cxt * (Real.cosh (p * y))⁻¹ := by
    rw [(hasDerivAt_sgBreather_xt hω hω0 y s).deriv, abs_div, abs_of_pos (sq_pos_of_pos hden_pos)]
    have hfac : |ω ^ 2 * Real.cosh (p * y) ^ 2 - (1 - ω ^ 2) * Real.sin (ω * s) ^ 2| ≤
        Real.cosh (p * y) ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have h1 : 1 ≤ Real.cosh (p * y) ^ 2 := by nlinarith [Real.one_le_cosh (p * y)]
      nlinarith
    have hnum : |-4 * ω ^ 2 * (1 - ω ^ 2) * Real.cos (ω * s) * Real.sinh (p * y) *
        (ω ^ 2 * Real.cosh (p * y) ^ 2 - (1 - ω ^ 2) * Real.sin (ω * s) ^ 2)| ≤
        4 * ω ^ 2 * (1 - ω ^ 2) * Real.cosh (p * y) ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, show |-4| = (4 : ℝ) by norm_num,
        abs_sq, abs_of_pos h1ω]
      calc 4 * ω ^ 2 * (1 - ω ^ 2) * |Real.cos (ω * s)| * |Real.sinh (p * y)| *
            |ω ^ 2 * Real.cosh (p * y) ^ 2 - (1 - ω ^ 2) * Real.sin (ω * s) ^ 2|
          ≤ 4 * ω ^ 2 * (1 - ω ^ 2) * 1 * Real.cosh (p * y) * Real.cosh (p * y) ^ 2 := by gcongr
        _ = 4 * ω ^ 2 * (1 - ω ^ 2) * Real.cosh (p * y) ^ 3 := by ring
    calc _ ≤ (4 * ω ^ 2 * (1 - ω ^ 2) * Real.cosh (p * y) ^ 3) /
            (ω ^ 2 * Real.cosh (p * y) ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hlo_pos)
            (pow_le_pow_left₀ hlo_pos.le hden_lo 2)
      _ = Cxt * (Real.cosh (p * y))⁻¹ := by dsimp [Cxt]; field_simp
  have hutt_le : |deriv (fun r ↦ deriv (fun q ↦ sgBreather ω y q) r) s| ≤
      Ctt * (Real.cosh (p * y))⁻¹ := by
    rw [(hasDerivAt_sgBreather_tt hω hω0 y s).deriv, abs_div, abs_of_pos (sq_pos_of_pos hden_pos)]
    have hfac : |(ω ^ 2 * Real.cosh (p * y) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2) +
        2 * (1 - ω ^ 2) * Real.cos (ω * s) ^ 2| ≤
        (1 + 2 * (1 - ω ^ 2)) * Real.cosh (p * y) ^ 2 := by
      rw [abs_of_pos (by positivity)]
      have h1 : 1 ≤ Real.cosh (p * y) ^ 2 := by nlinarith [Real.one_le_cosh (p * y)]
      nlinarith
    have hnum : |-4 * ω ^ 3 * p * Real.sin (ω * s) * Real.cosh (p * y) *
        ((ω ^ 2 * Real.cosh (p * y) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2) +
          2 * (1 - ω ^ 2) * Real.cos (ω * s) ^ 2)| ≤
        4 * |ω| ^ 3 * p * (1 + 2 * (1 - ω ^ 2)) * Real.cosh (p * y) ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, show |-4| = (4 : ℝ) by norm_num,
        abs_pow, abs_of_pos hp, abs_of_pos hcosh_pos]
      calc 4 * |ω| ^ 3 * p * |Real.sin (ω * s)| * Real.cosh (p * y) *
            |(ω ^ 2 * Real.cosh (p * y) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2) +
              2 * (1 - ω ^ 2) * Real.cos (ω * s) ^ 2|
          ≤ 4 * |ω| ^ 3 * p * 1 * Real.cosh (p * y) *
              ((1 + 2 * (1 - ω ^ 2)) * Real.cosh (p * y) ^ 2) := by gcongr
        _ = 4 * |ω| ^ 3 * p * (1 + 2 * (1 - ω ^ 2)) * Real.cosh (p * y) ^ 3 := by ring
    calc _ ≤ (4 * |ω| ^ 3 * p * (1 + 2 * (1 - ω ^ 2)) * Real.cosh (p * y) ^ 3) /
            (ω ^ 2 * Real.cosh (p * y) ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hlo_pos)
            (pow_le_pow_left₀ hlo_pos.le hden_lo 2)
      _ = Ctt * (Real.cosh (p * y))⁻¹ := by dsimp [Ctt]; field_simp
  have hMxx : Cxx ≤ max Cxx (max Cxt Ctt) := le_max_left _ _
  have hMxt : Cxt ≤ max Cxx (max Cxt Ctt) := le_max_of_le_right (le_max_left _ _)
  have hMtt : Ctt ≤ max Cxx (max Cxt Ctt) := le_max_of_le_right (le_max_right _ _)
  exact ⟨huxx_le.trans (by gcongr), huxt_le.trans (by gcongr), hutt_le.trans (by gcongr)⟩

/-- Uniform `sech²(√(1 - ω²) * y)` decay bounds on `breatherE`, `breatherP`, `breatherS` and
their time derivatives for `ω ∈ (-1, 1) \ {0}`. -/
theorem breather_uniform_sech_bounds {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y s : ℝ,
      |breatherE ω y s| ≤ M * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ ^ 2 ∧
      |breatherP ω y s| ≤ M * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ ^ 2 ∧
      |breatherS ω y s| ≤ M * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ ^ 2 ∧
      |deriv (fun r ↦ breatherE ω y r) s| ≤
        M * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ ^ 2 ∧
      |deriv (fun r ↦ breatherP ω y r) s| ≤
        M * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ ^ 2 ∧
      |deriv (fun r ↦ breatherS ω y r) s| ≤
        M * (Real.cosh (Real.sqrt (1 - ω ^ 2) * y))⁻¹ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := breather_first_order_sech_bounds hω hω0
  obtain ⟨L, hL0, hL⟩ := breather_second_order_sech_bounds hω hω0
  set p := Real.sqrt (1 - ω ^ 2)
  refine ⟨2 * K ^ 2 + 2 * K * L, by positivity, fun y s ↦ ?_⟩
  obtain ⟨hu_le, hux_le, hut_le⟩ := hK y s
  obtain ⟨huxx_le, huxt_le, hutt_le⟩ := hL y s
  have hsinu_le : |Real.sin (sgBreather ω y s)| ≤ K * (Real.cosh (p * y))⁻¹ :=
    Real.abs_sin_le_abs.trans hu_le
  have hVu_le : sgPotential (sgBreather ω y s) ≤
      (1 / 2 : ℝ) * K ^ 2 * (Real.cosh (p * y))⁻¹ ^ 2 := by
    rw [sgPotential_apply]
    have h1cos : 1 - Real.cos (sgBreather ω y s) ≤ (1 / 2 : ℝ) * sgBreather ω y s ^ 2 := by
      have h2 := Real.cos_two_mul' (sgBreather ω y s / 2)
      have hsc := Real.sin_sq_add_cos_sq (sgBreather ω y s / 2)
      have hsin_half : |Real.sin (sgBreather ω y s / 2)| ≤ |sgBreather ω y s / 2| :=
        Real.abs_sin_le_abs
      have hsq : Real.sin (sgBreather ω y s / 2) ^ 2 ≤ (sgBreather ω y s / 2) ^ 2 := by
        nlinarith [abs_nonneg (Real.sin (sgBreather ω y s / 2)),
          sq_abs (Real.sin (sgBreather ω y s / 2)),
          sq_abs (sgBreather ω y s / 2)]
      rw [show sgBreather ω y s = 2 * (sgBreather ω y s / 2) by ring, h2]
      linarith
    calc 1 - Real.cos (sgBreather ω y s)
        ≤ (1 / 2 : ℝ) * sgBreather ω y s ^ 2 := h1cos
      _ = (1 / 2 : ℝ) * |sgBreather ω y s| ^ 2 := by rw [sq_abs]
      _ ≤ (1 / 2 : ℝ) * (K * (Real.cosh (p * y))⁻¹) ^ 2 := by gcongr
      _ = (1 / 2 : ℝ) * K ^ 2 * (Real.cosh (p * y))⁻¹ ^ 2 := by ring
  have hE_le : |breatherE ω y s| ≤ (2 * K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by
    have hnonneg : 0 ≤ breatherE ω y s := by
      dsimp [breatherE]; rw [energyDensity_apply]
      have := sgPotential_nonneg (sgBreather ω y s); positivity
    rw [abs_of_nonneg hnonneg]; dsimp [breatherE]; rw [energyDensity_apply]
    have hut2 : deriv (fun r ↦ sgBreather ω y r) s ^ 2 ≤ K ^ 2 * (Real.cosh (p * y))⁻¹ ^ 2 := by
      rw [← sq_abs]
      calc |deriv (fun r ↦ sgBreather ω y r) s| ^ 2
          ≤ (K * (Real.cosh (p * y))⁻¹) ^ 2 := by gcongr
        _ = K ^ 2 * (Real.cosh (p * y))⁻¹ ^ 2 := by ring
    have hux2 : deriv (fun z ↦ sgBreather ω z s) y ^ 2 ≤ K ^ 2 * (Real.cosh (p * y))⁻¹ ^ 2 := by
      rw [← sq_abs]
      calc |deriv (fun z ↦ sgBreather ω z s) y| ^ 2
          ≤ (K * (Real.cosh (p * y))⁻¹) ^ 2 := by gcongr
        _ = K ^ 2 * (Real.cosh (p * y))⁻¹ ^ 2 := by ring
    have hKL : 0 ≤ K * L := mul_nonneg hK0 hL0
    have hK2 : 0 ≤ K ^ 2 * (Real.cosh (p * y))⁻¹ ^ 2 := by positivity
    nlinarith [sq_nonneg (Real.cosh (p * y))⁻¹]
  have hP_le : |breatherP ω y s| ≤ (2 * K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by
    dsimp [breatherP]; rw [momentumDensity_apply, abs_neg, abs_mul]
    calc |deriv (fun r ↦ sgBreather ω y r) s| * |deriv (fun z ↦ sgBreather ω z s) y|
        ≤ (K * (Real.cosh (p * y))⁻¹) * (K * (Real.cosh (p * y))⁻¹) := by gcongr
      _ = K ^ 2 * (Real.cosh (p * y))⁻¹ ^ 2 := by ring
      _ ≤ (2 * K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by
          have : 0 ≤ K ^ 2 + 2 * K * L := by positivity
          nlinarith [sq_nonneg (Real.cosh (p * y))⁻¹]
  have hS_le : |breatherS ω y s| ≤ (2 * K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by
    dsimp [breatherS, breatherE] at hE_le ⊢
    rw [energyDensity_apply,
      abs_of_nonneg (by have := sgPotential_nonneg (sgBreather ω y s); positivity)] at hE_le
    refine ((abs_sub _ _).trans ?_).trans hE_le
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (sgPotential_nonneg _)]
  have hEt_le : |deriv (fun r ↦ breatherE ω y r) s| ≤
      (2 * K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by
    have hd : HasDerivAt (fun r ↦ breatherE ω y r)
        (deriv (fun r ↦ sgBreather ω y r) s *
            deriv (fun r ↦ deriv (fun q ↦ sgBreather ω y q) r) s +
          deriv (fun z ↦ sgBreather ω z s) y *
            deriv (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y) s +
          Real.sin (sgBreather ω y s) * deriv (fun r ↦ sgBreather ω y r) s) s := by
      have h1 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * deriv (fun q ↦ sgBreather ω y q) r ^ 2)
          (deriv (fun r ↦ sgBreather ω y r) s *
            deriv (fun r ↦ deriv (fun q ↦ sgBreather ω y q) r) s) s := by
        convert (((hasDerivAt_sgBreather_tt hω hω0 y s).pow 2).const_mul (1 / 2 : ℝ)) using 1
        rw [(hasDerivAt_sgBreather_tt hω hω0 y s).deriv]
        ring
      have h2 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * deriv (fun z ↦ sgBreather ω z r) y ^ 2)
          (deriv (fun z ↦ sgBreather ω z s) y *
            deriv (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y) s) s := by
        convert (((hasDerivAt_sgBreather_xt hω hω0 y s).pow 2).const_mul (1 / 2 : ℝ)) using 1
        rw [(hasDerivAt_sgBreather_xt hω hω0 y s).deriv]
        ring
      have h3 : HasDerivAt (fun r ↦ sgPotential (sgBreather ω y r))
          (Real.sin (sgBreather ω y s) * deriv (fun r ↦ sgBreather ω y r) s) s := by
        rw [(hasDerivAt_sgBreather_t hω hω0 y s).deriv]
        exact (hasDerivAt_sgPotential (sgBreather ω y s)).comp s
          (hasDerivAt_sgBreather_t hω hω0 y s)
      dsimp [breatherE]
      rw [funext fun r ↦ energyDensity_def sgPotential (sgBreather ω) y r]
      exact (h1.add h2).add h3
    rw [hd.deriv]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    calc |deriv (fun r ↦ sgBreather ω y r) s| *
            |deriv (fun r ↦ deriv (fun q ↦ sgBreather ω y q) r) s| +
          |deriv (fun z ↦ sgBreather ω z s) y| *
            |deriv (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y) s| +
          |Real.sin (sgBreather ω y s)| * |deriv (fun r ↦ sgBreather ω y r) s|
        ≤ (K * (Real.cosh (p * y))⁻¹) * (L * (Real.cosh (p * y))⁻¹) +
          (K * (Real.cosh (p * y))⁻¹) * (L * (Real.cosh (p * y))⁻¹) +
          (K * (Real.cosh (p * y))⁻¹) * (K * (Real.cosh (p * y))⁻¹) := by gcongr
      _ = (K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by ring
      _ ≤ (2 * K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by
          have : 0 ≤ K ^ 2 := sq_nonneg K
          nlinarith [sq_nonneg (Real.cosh (p * y))⁻¹]
  have hPt_le : |deriv (fun r ↦ breatherP ω y r) s| ≤
      (2 * K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by
    have hd : HasDerivAt (fun r ↦ breatherP ω y r)
        (-(deriv (fun r ↦ deriv (fun q ↦ sgBreather ω y q) r) s *
            deriv (fun z ↦ sgBreather ω z s) y +
          deriv (fun r ↦ sgBreather ω y r) s *
            deriv (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y) s)) s := by
      dsimp [breatherP]
      rw [funext fun r ↦ momentumDensity_def (sgBreather ω) y r]
      convert ((hasDerivAt_sgBreather_tt hω hω0 y s).mul
        (hasDerivAt_sgBreather_xt hω hω0 y s)).neg using 1
      rw [(hasDerivAt_sgBreather_tt hω hω0 y s).deriv, (hasDerivAt_sgBreather_xt hω hω0 y s).deriv]
    rw [hd.deriv, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |deriv (fun r ↦ deriv (fun q ↦ sgBreather ω y q) r) s| *
            |deriv (fun z ↦ sgBreather ω z s) y| +
          |deriv (fun r ↦ sgBreather ω y r) s| *
            |deriv (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y) s|
        ≤ (L * (Real.cosh (p * y))⁻¹) * (K * (Real.cosh (p * y))⁻¹) +
          (K * (Real.cosh (p * y))⁻¹) * (L * (Real.cosh (p * y))⁻¹) := by gcongr
      _ = (2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by ring
      _ ≤ (2 * K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by
          have : 0 ≤ 2 * K ^ 2 := by positivity
          nlinarith [sq_nonneg (Real.cosh (p * y))⁻¹]
  have hSt_le : |deriv (fun r ↦ breatherS ω y r) s| ≤
      (2 * K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by
    have hd : HasDerivAt (fun r ↦ breatherS ω y r)
        (deriv (fun r ↦ sgBreather ω y r) s *
            deriv (fun r ↦ deriv (fun q ↦ sgBreather ω y q) r) s +
          deriv (fun z ↦ sgBreather ω z s) y *
            deriv (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y) s -
          Real.sin (sgBreather ω y s) * deriv (fun r ↦ sgBreather ω y r) s) s := by
      have h1 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * deriv (fun q ↦ sgBreather ω y q) r ^ 2)
          (deriv (fun r ↦ sgBreather ω y r) s *
            deriv (fun r ↦ deriv (fun q ↦ sgBreather ω y q) r) s) s := by
        convert (((hasDerivAt_sgBreather_tt hω hω0 y s).pow 2).const_mul (1 / 2 : ℝ)) using 1
        rw [(hasDerivAt_sgBreather_tt hω hω0 y s).deriv]
        ring
      have h2 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * deriv (fun z ↦ sgBreather ω z r) y ^ 2)
          (deriv (fun z ↦ sgBreather ω z s) y *
            deriv (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y) s) s := by
        convert (((hasDerivAt_sgBreather_xt hω hω0 y s).pow 2).const_mul (1 / 2 : ℝ)) using 1
        rw [(hasDerivAt_sgBreather_xt hω hω0 y s).deriv]
        ring
      have h3 : HasDerivAt (fun r ↦ sgPotential (sgBreather ω y r))
          (Real.sin (sgBreather ω y s) * deriv (fun r ↦ sgBreather ω y r) s) s := by
        rw [(hasDerivAt_sgBreather_t hω hω0 y s).deriv]
        exact (hasDerivAt_sgPotential (sgBreather ω y s)).comp s
          (hasDerivAt_sgBreather_t hω hω0 y s)
      exact (h1.add h2).sub h3
    rw [hd.deriv]
    refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    calc |deriv (fun r ↦ sgBreather ω y r) s| *
            |deriv (fun r ↦ deriv (fun q ↦ sgBreather ω y q) r) s| +
          |deriv (fun z ↦ sgBreather ω z s) y| *
            |deriv (fun r ↦ deriv (fun z ↦ sgBreather ω z r) y) s| +
          |Real.sin (sgBreather ω y s)| * |deriv (fun r ↦ sgBreather ω y r) s|
        ≤ (K * (Real.cosh (p * y))⁻¹) * (L * (Real.cosh (p * y))⁻¹) +
          (K * (Real.cosh (p * y))⁻¹) * (L * (Real.cosh (p * y))⁻¹) +
          (K * (Real.cosh (p * y))⁻¹) * (K * (Real.cosh (p * y))⁻¹) := by gcongr
      _ = (K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by ring
      _ ≤ (2 * K ^ 2 + 2 * K * L) * (Real.cosh (p * y))⁻¹ ^ 2 := by
          have : 0 ≤ K ^ 2 := sq_nonneg K
          nlinarith [sq_nonneg (Real.cosh (p * y))⁻¹]
  exact ⟨hE_le, hP_le, hS_le, hEt_le, hPt_le, hSt_le⟩

/-- Joint `C¹` space-time regularity of the static Sine–Gordon breather stress-energy components
`breatherE ω`, `breatherP ω`, and `breatherS ω` on `ℝ × ℝ`. -/
theorem contDiff_breatherStress (ω : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ breatherE ω q.1 q.2) ∧
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ breatherP ω q.1 q.2) ∧
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ breatherS ω q.1 q.2) := by
  have hu := contDiff_sgBreather ω
  have hux : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ deriv (fun z ↦ sgBreather ω z q.2) q.1) := by
    have heq : (fun q : ℝ × ℝ ↦ deriv (fun z ↦ sgBreather ω z q.2) q.1) =
        fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (sgBreather ω)) q (1, 0) := by
      ext ⟨y, s⟩
      exact (TauCeti.hasDerivAt_parameterCurve_uncurry
        (hu.differentiable (by norm_num) (y, s))).deriv
    rw [heq, contDiff_iff_contDiffAt]
    exact fun _ ↦ (hu.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hut : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ deriv (fun r ↦ sgBreather ω q.1 r) q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ deriv (fun r ↦ sgBreather ω q.1 r) q.2) =
        fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (sgBreather ω)) q (0, 1) := by
      ext ⟨y, s⟩
      exact (TauCeti.hasDerivAt_timeSlice_uncurry
        (hu.differentiable (by norm_num) (y, s))).deriv
    rw [heq, contDiff_iff_contDiffAt]
    exact fun _ ↦ (hu.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hV : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ sgPotential (sgBreather ω q.1 q.2)) :=
    (contDiff_sgPotential (n := 1)).comp (hu.of_le (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun q : ℝ × ℝ ↦ breatherE ω q.1 q.2) =
        fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * deriv (fun r ↦ sgBreather ω q.1 r) q.2 ^ 2 +
          (1 / 2 : ℝ) * deriv (fun z ↦ sgBreather ω z q.2) q.1 ^ 2 +
          sgPotential (sgBreather ω q.1 q.2) from
        funext fun q ↦ energyDensity_def sgPotential (sgBreather ω) q.1 q.2]
    exact ((contDiff_const.mul (hut.pow 2)).add (contDiff_const.mul (hux.pow 2))).add hV
  · rw [show (fun q : ℝ × ℝ ↦ breatherP ω q.1 q.2) =
        fun q : ℝ × ℝ ↦ -(deriv (fun r ↦ sgBreather ω q.1 r) q.2 *
          deriv (fun z ↦ sgBreather ω z q.2) q.1) from
        funext fun q ↦ momentumDensity_def (sgBreather ω) q.1 q.2]
    exact (hut.mul hux).neg
  · exact ((contDiff_const.mul (hut.pow 2)).add (contDiff_const.mul (hux.pow 2))).sub hV

end Papers.arxiv_2103_12916
