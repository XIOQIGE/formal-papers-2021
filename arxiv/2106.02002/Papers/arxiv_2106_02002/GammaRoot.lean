module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result", arXiv:2106.02002, https://arxiv.org/abs/2106.02002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Gamma Roots, Concavity, and Scaled Factorial-Root Differences

This module formalizes Euler-Gamma root functions and the discrete sequence of scaled
factorial-root first differences under standard Lean axioms, establishing strict concavity of
`x ↦ Γ(x + 1)^{1/x}` on `[1, ∞)`, continuous asymptotics of `e G'(x)` and `(e G'(x) - 1) x`, and
the complete monotonicity and asymptotic bounds for `S_n = e ((n + 1)!)^{1/(n + 1)} - e (n!)^{1/n}`.

## Main declarations

* `Papers.arxiv_2106_02002.gammaRoot`: the continuous Gamma-root function
  `G(x) = Γ(x + 1)^{1/x}`, with `gammaRoot_def` and `gammaRoot_natCast`.
* `Papers.arxiv_2106_02002.scaledGammaRootDeriv`: the scaled derivative `A(x) = e G'(x)`, with
  `scaledGammaRootDeriv_def` and `scaledGammaRootDeriv_eq_one_add_div`.
* `Papers.arxiv_2106_02002.factorialRootDiffCoeff`: the asymptotic coefficient
  `a_S(x) = (A(x) - 1) x`, with `factorialRootDiffCoeff_def`.
* `Papers.arxiv_2106_02002.factorialRoot`, `Papers.arxiv_2106_02002.scaledFactorialRoot`,
  `Papers.arxiv_2106_02002.factorialRootDiff`: the discrete sequences `(n!)^{1/n}`,
  `e (n!)^{1/n}`, and `S_n = e ((n + 1)!)^{1/(n + 1)} - e (n!)^{1/n}`, with `*_def` and `@[simp]`
  base evaluations at `n = 1`.
* `Papers.arxiv_2106_02002.deriv_gammaRoot`, `Papers.arxiv_2106_02002.deriv_deriv_gammaRoot`,
  `Papers.arxiv_2106_02002.deriv_deriv_gammaRoot_neg`: exact first and second derivatives of
  `gammaRoot` on `(0, ∞)` and strict negativity of `G''(x)` for all `x ≥ 1`.
* `Papers.arxiv_2106_02002.strictAntiOn_scaledGammaRootDeriv_Ici_one`,
  `Papers.arxiv_2106_02002.strictAntiOn_scaledGammaRootDeriv_Ici_eighteen`,
  `Papers.arxiv_2106_02002.one_lt_scaledGammaRootDeriv`: strict decrease and lower bound
  `1 < A(x)` on `[1, ∞)` (and `[18, ∞)`).
* `Papers.arxiv_2106_02002.tendsto_scaledGammaRootDeriv_atTop`,
  `Papers.arxiv_2106_02002.tendsto_factorialRootDiffCoeff_Ioi_atTop`,
  `Papers.arxiv_2106_02002.tendsto_deriv_factorialRootDiffCoeff_atTop`: continuous limits
  `A(x) → 1`, `a_S(x) → 1/2`, and `a_S'(x) → 0` as `x → ∞`.
* `Papers.arxiv_2106_02002.tendsto_factorialRootDiff_atTop`,
  `Papers.arxiv_2106_02002.factorialRootDiff_one_lt`,
  `Papers.arxiv_2106_02002.strictAntiOn_factorialRootDiff`,
  `Papers.arxiv_2106_02002.one_lt_factorialRootDiff`,
  `Papers.arxiv_2106_02002.factorialRootDiff_bounds_of_one_le`,
  `Papers.arxiv_2106_02002.factorialRootDiff_bounds_of_eighteen_le`,
  `Papers.arxiv_2106_02002.tendsto_factorialRootDiffCoeff_natCast_atTop`,
  `Papers.arxiv_2106_02002.factorialRootDiff_main_properties`: discrete asymptotics, strict
  monotonicity, two-sided `a_S` bounds, and bundled main properties of `S_n`.

## Source correspondence

* `main.tex`, Section 4 (``, lines 357–373):
  - Definitions of `G(x)`, `A(x)`, `a_S(x)`, and `S_n` (line 361): `gammaRoot`,
    `scaledGammaRootDeriv`, `factorialRootDiffCoeff`, `factorialRoot`, `scaledFactorialRoot`,
    `factorialRootDiff`, `gammaRoot_natCast`, `exp_mul_gammaRoot_natCast`,
    `scaledGammaRootDeriv_eq_one_add_div`.
  - Strict decrease of `A(x)` on `[18, ∞)` (and strengthened to `[1, ∞)`, line 361):
    `deriv_deriv_gammaRoot_neg`, `strictAntiOn_scaledGammaRootDeriv_Ici_one`,
    `strictAntiOn_scaledGammaRootDeriv_Ici_eighteen`.
  - `` (lines 362–370):
    (a) `tendsto_factorialRootDiff_atTop`;
    (b) `factorialRootDiff_one_lt`, `strictAntiOn_factorialRootDiff`, `one_lt_factorialRootDiff`;
    (c) `factorialRootDiff_bounds_of_eighteen_le` (and `factorialRootDiff_bounds_of_one_le`);
    (d) `tendsto_factorialRootDiffCoeff_natCast_atTop`;
    bundled in `factorialRootDiff_main_properties`.
  - Asymptotic derivative remark `\lim_{x \to \infty} a_S'(x) = 0` (line 373):
    `tendsto_deriv_factorialRootDiffCoeff_atTop`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Nat

namespace Papers.arxiv_2106_02002

/-! ### Core definitions and basic algebraic identities -/

/-- The continuous Gamma-root function `G(x) = Γ(x + 1)^{1 / x}`. -/
noncomputable def gammaRoot (x : ℝ) : ℝ :=
  Real.Gamma (x + 1) ^ (1 / x)

/-- Definitional unfolding of `gammaRoot`. -/
theorem gammaRoot_def (x : ℝ) :
    gammaRoot x = Real.Gamma (x + 1) ^ (1 / x) := by
  rfl

/-- The scaled derivative `A(x) = e G'(x)` of `gammaRoot`. -/
noncomputable def scaledGammaRootDeriv (x : ℝ) : ℝ :=
  Real.exp 1 * deriv gammaRoot x

/-- Definitional unfolding of `scaledGammaRootDeriv`. -/
theorem scaledGammaRootDeriv_def (x : ℝ) :
    scaledGammaRootDeriv x = Real.exp 1 * deriv gammaRoot x := by
  rfl

/-- The asymptotic coefficient `a_S(x) = (A(x) - 1) x` associated with `scaledGammaRootDeriv`. -/
noncomputable def factorialRootDiffCoeff (x : ℝ) : ℝ :=
  (scaledGammaRootDeriv x - 1) * x

/-- Definitional unfolding of `factorialRootDiffCoeff`. -/
theorem factorialRootDiffCoeff_def (x : ℝ) :
    factorialRootDiffCoeff x = (scaledGammaRootDeriv x - 1) * x := by
  rfl

/-- The `n`-th root of `n!`, `(n!)^{1 / n}`. -/
noncomputable def factorialRoot (n : ℕ) : ℝ :=
  (n.factorial : ℝ) ^ (1 / (n : ℝ))

/-- Definitional unfolding of `factorialRoot`. -/
theorem factorialRoot_def (n : ℕ) :
    factorialRoot n = (n.factorial : ℝ) ^ (1 / (n : ℝ)) := by
  rfl

/-- The `e`-scaled `n`-th root of `n!`, `e (n!)^{1 / n}`. -/
noncomputable def scaledFactorialRoot (n : ℕ) : ℝ :=
  Real.exp 1 * factorialRoot n

/-- Definitional unfolding of `scaledFactorialRoot`. -/
theorem scaledFactorialRoot_def (n : ℕ) :
    scaledFactorialRoot n = Real.exp 1 * factorialRoot n := by
  rfl

/-- The forward difference `S_n = e ((n + 1)!)^{1 / (n + 1)} - e (n!)^{1 / n}`. -/
noncomputable def factorialRootDiff (n : ℕ) : ℝ :=
  scaledFactorialRoot (n + 1) - scaledFactorialRoot n

/-- Definitional unfolding of `factorialRootDiff`. -/
theorem factorialRootDiff_def (n : ℕ) :
    factorialRootDiff n = scaledFactorialRoot (n + 1) - scaledFactorialRoot n := by
  rfl

/-- At `n = 1`, `(1!)^{1 / 1} = 1`. -/
@[simp, grind =]
theorem factorialRoot_one : factorialRoot 1 = 1 := by
  simp [factorialRoot_def]

/-- At `n = 1`, `e (1!)^{1 / 1} = e`. -/
@[simp, grind =]
theorem scaledFactorialRoot_one : scaledFactorialRoot 1 = Real.exp 1 := by
  simp [scaledFactorialRoot_def]

/-- For every integer `n ≥ 1`, `gammaRoot n = factorialRoot n`. -/
theorem gammaRoot_natCast {n : ℕ} (hn : 1 ≤ n) :
    gammaRoot (n : ℝ) = factorialRoot n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgam : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have hnn1 : 0 ≤ gammaRoot (n : ℝ) := by
    rw [gammaRoot_def, hgam]
    positivity
  have hnn2 : 0 ≤ factorialRoot n := by
    rw [factorialRoot_def]
    positivity
  refine Real.rpow_left_injOn hn_ne hnn1 hnn2 ?_
  dsimp only
  rw [gammaRoot_def, factorialRoot_def, ← Real.rpow_mul (hgam ▸ by positivity),
    ← Real.rpow_mul (by positivity), one_div_mul_cancel hn_ne, Real.rpow_one, Real.rpow_one, hgam]

/-- For every integer `n ≥ 1`, `e G(n) = e (n!)^{1 / n}`. -/
theorem exp_mul_gammaRoot_natCast {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 * gammaRoot (n : ℝ) = scaledFactorialRoot n := by
  rw [gammaRoot_natCast hn, scaledFactorialRoot_def]

/-- For every `x ≠ 0`, `A(x) = 1 + a_S(x) / x`. -/
theorem scaledGammaRootDeriv_eq_one_add_div {x : ℝ} (hx : x ≠ 0) :
    scaledGammaRootDeriv x = 1 + factorialRootDiffCoeff x / x := by
  rw [factorialRootDiffCoeff_def, mul_div_cancel_right₀ _ hx]
  ring

/-! ### First and second derivatives of `gammaRoot` on `(0, ∞)` -/

private noncomputable def logGammaRoot (x : ℝ) : ℝ :=
  Real.log (Real.Gamma (x + 1)) / x

private theorem gammaRoot_eq_exp_logGammaRoot {x : ℝ} (hx : 0 < x) :
    gammaRoot x = Real.exp (logGammaRoot x) := by
  have hx1 : 0 < x + 1 := by linarith
  rw [gammaRoot_def, Real.rpow_def_of_pos (Real.Gamma_pos_of_pos hx1), logGammaRoot]
  congr 1
  ring

private theorem add_one_ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) :
    x + 1 ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem add_one_add_nat_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x + 1 + (k : ℝ) ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem hasDerivAt_log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ Real.log (Real.Gamma (y + 1))) (Real.digamma (x + 1)) x := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_log_Gamma (add_one_ne_neg_nat_of_pos hx)).comp x
      ((hasDerivAt_id x).add_const 1)

private theorem hasDerivAt_digamma_add_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ Real.digamma (y + 1)) (Real.polygamma 1 (x + 1)) x := by
  have hd : DifferentiableAt ℝ Real.digamma (x + 1) := by
    simpa [funext Real.polygamma_zero] using
      Real.differentiableAt_polygamma 0 (add_one_add_nat_ne_zero_of_pos hx)
  have h1 : HasDerivAt Real.digamma (Real.polygamma 1 (x + 1)) (x + 1) := by
    rw [Real.polygamma_one]
    exact hd.hasDerivAt
  simpa [Function.comp_def] using h1.comp x ((hasDerivAt_id x).add_const 1)

private theorem hasDerivAt_logGammaRoot {x : ℝ} (hx : 0 < x) :
    HasDerivAt logGammaRoot
      ((x * Real.digamma (x + 1) - Real.log (Real.Gamma (x + 1))) / x ^ 2) x := by
  refine ((hasDerivAt_log_Gamma_add_one hx).div (hasDerivAt_id x) hx.ne').congr_deriv ?_
  simp only [id]
  ring

/-- On `(0, ∞)`, `gammaRoot` has derivative
`G(x) * ((x * ψ(x + 1) - log Γ(x + 1)) / x ^ 2)`. -/
theorem hasDerivAt_gammaRoot {x : ℝ} (hx : 0 < x) :
    HasDerivAt gammaRoot
      (gammaRoot x * ((x * Real.digamma (x + 1) - Real.log (Real.Gamma (x + 1))) / x ^ 2)) x := by
  have hev : (fun y : ℝ ↦ Real.exp (logGammaRoot y)) =ᶠ[𝓝 x] gammaRoot := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (gammaRoot_eq_exp_logGammaRoot hy).symm
  have hexp := (hasDerivAt_logGammaRoot hx).exp
  rw [← gammaRoot_eq_exp_logGammaRoot hx] at hexp
  exact hexp.congr_of_eventuallyEq hev.symm

/-- First derivative formula for `gammaRoot` on `(0, ∞)`. -/
theorem deriv_gammaRoot {x : ℝ} (hx : 0 < x) :
    deriv gammaRoot x =
      gammaRoot x * ((x * Real.digamma (x + 1) - Real.log (Real.Gamma (x + 1))) / x ^ 2) :=
  (hasDerivAt_gammaRoot hx).deriv

/-- `gammaRoot` is differentiable at every `x > 0`. -/
theorem differentiableAt_gammaRoot {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ gammaRoot x :=
  (hasDerivAt_gammaRoot hx).differentiableAt

/-- `gammaRoot` is continuous on `(0, ∞)`. -/
theorem continuousOn_gammaRoot_Ioi :
    ContinuousOn gammaRoot (Set.Ioi 0) :=
  fun _ hx ↦ (differentiableAt_gammaRoot hx).continuousAt.continuousWithinAt

private theorem hasDerivAt_deriv_gammaRoot {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv gammaRoot)
      (gammaRoot x / x ^ 4 *
        (x ^ 3 * Real.polygamma 1 (x + 1) - x ^ 2 +
          (x * Real.digamma (x + 1) - Real.log (Real.Gamma (x + 1)) - x) ^ 2)) x := by
  let N : ℝ → ℝ := fun y ↦ y * Real.digamma (y + 1) - Real.log (Real.Gamma (y + 1))
  have hN : HasDerivAt N (x * Real.polygamma 1 (x + 1)) x := by
    have hmul := (hasDerivAt_id x).mul (hasDerivAt_digamma_add_one hx)
    have hsub := hmul.sub (hasDerivAt_log_Gamma_add_one hx)
    exact hsub.congr_deriv (by simp only [id]; ring)
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
  have hquot : HasDerivAt (fun y : ℝ ↦ N y / y ^ 2)
      ((x * Real.polygamma 1 (x + 1) * x ^ 2 - N x * (2 * x)) / (x ^ 2) ^ 2) x :=
    hN.div hpow (pow_ne_zero 2 hx.ne')
  have hprod := (hasDerivAt_gammaRoot hx).mul hquot
  have hev : (fun y : ℝ ↦ gammaRoot y * (N y / y ^ 2)) =ᶠ[𝓝 x] deriv gammaRoot := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (deriv_gammaRoot hy).symm
  refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  dsimp only [N]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx.ne'
  field_simp [hx.ne', hx2, hx4]
  ring

/-- Second derivative formula for `gammaRoot` on `(0, ∞)`. -/
theorem deriv_deriv_gammaRoot {x : ℝ} (hx : 0 < x) :
    deriv (deriv gammaRoot) x =
      gammaRoot x / x ^ 4 *
        (x ^ 3 * Real.polygamma 1 (x + 1) - x ^ 2 +
          (x * Real.digamma (x + 1) - Real.log (Real.Gamma (x + 1)) - x) ^ 2) :=
  (hasDerivAt_deriv_gammaRoot hx).deriv

/-! ### Telescoping bounds for `digamma` and `polygamma 1` on `(0, ∞)` -/

private theorem polygamma_one_add_one_le_inv {u : ℝ} (hu : 0 < u) :
    Real.polygamma 1 (u + 1) ≤ 1 / u := by
  have hu1 : 0 < u + 1 := by linarith
  have hs : HasSum (fun k : ℕ ↦ 1 / (u + 1 + (k : ℝ)) ^ 2) (Real.polygamma 1 (u + 1)) := by
    refine (Real.hasSum_polygamma_of_pos (le_refl 1) hu1).congr_fun fun k ↦ ?_
    simp
  have ht : HasSum (fun k : ℕ ↦ 1 / (u + (k : ℝ)) - 1 / (u + ((k + 1 : ℕ) : ℝ))) (1 / u) := by
    have hfin (N : ℕ) :
        ∑ k ∈ Finset.range N, (1 / (u + (k : ℝ)) - 1 / (u + ((k + 1 : ℕ) : ℝ))) =
          1 / u - 1 / (u + (N : ℝ)) := by
      simpa using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (u + (k : ℝ))) N
    have hlim : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 / (u + (k : ℝ)) - 1 / (u + ((k + 1 : ℕ) : ℝ))))
        atTop (𝓝 (1 / u)) := by
      simp_rw [hfin]
      have hz : Tendsto (fun N : ℕ ↦ 1 / (u + (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left atTop u tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub hz
    exact hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
      have hk0 : 0 < u + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk1 : u + (k : ℝ) ≤ u + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hk0 hk1)) _ |>.mpr hlim
  refine hasSum_le (fun k ↦ ?_) hs ht
  have hk0 : 0 < u + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk1 : 0 < u + 1 + (k : ℝ) := by linarith
  have hcast : u + ((k + 1 : ℕ) : ℝ) = u + 1 + (k : ℝ) := by push_cast; ring
  rw [hcast, div_sub_div _ _ hk0.ne' hk1.ne']
  have hnum : (1 : ℝ) * (u + 1 + (k : ℝ)) - (u + (k : ℝ)) * 1 = 1 := by ring
  rw [hnum]
  refine one_div_le_one_div_of_le (mul_pos hk0 hk1) ?_
  nlinarith

private theorem polygamma_one_add_one_lt {u : ℝ} (hu : 0 < u) :
    Real.polygamma 1 (u + 1) < 1 / u - 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3) := by
  let h : ℝ → ℝ := fun v ↦
    Real.polygamma 1 (v + 1) - (1 / v - 1 / (2 * v ^ 2) + 1 / (6 * v ^ 3))
  have hstep {v : ℝ} (hv : 0 < v) : h v < h (v + 1) := by
    have hv1 : 0 < v + 1 := by linarith
    have hrec : Real.polygamma 1 (v + 1 + 1) = Real.polygamma 1 (v + 1) - 1 / (v + 1) ^ 2 := by
      have hp := Real.polygamma_add_one_of_pos (le_refl 1) hv1
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, Nat.reduceAdd] at hp
      linarith [show (-1 : ℝ) / (v + 1) ^ 2 = -(1 / (v + 1) ^ 2) by ring]
    have hdiff : h (v + 1) - h v = 1 / (6 * v ^ 3 * (v + 1) ^ 3) := by
      dsimp only [h]
      rw [hrec]
      field_simp [hv.ne', hv1.ne']
      ring
    have hpos : 0 < 1 / (6 * v ^ 3 * (v + 1) ^ 3) := by positivity
    linarith
  have hmono_nat : ∀ n : ℕ, h (u + 1) ≤ h (u + 1 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (hstep (by positivity)).le
  have hlim : Tendsto (fun n : ℕ ↦ h (u + 1 + n)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ u + 1 + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop (u + 1) tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ ↦ (u + 1 + (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htop
    have hbd : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (u + 1 + (n : ℝ))⁻¹ +
        ((u + 1 + (n : ℝ))⁻¹) ^ 2 + ((u + 1 + (n : ℝ))⁻¹) ^ 3) atTop (𝓝 0) := by
      simpa using ((hinv.const_mul 2).add (hinv.pow 2)).add (hinv.pow 3)
    refine squeeze_zero_norm (fun n ↦ ?_) hbd
    set v := u + 1 + (n : ℝ)
    have hv : 0 < v := by positivity
    have hp_pos : 0 < Real.polygamma 1 (v + 1) := by
      have hp := Real.neg_one_pow_mul_polygamma_pos (le_refl 1) (by linarith : 0 < v + 1)
      simpa using hp
    have hp_ub := polygamma_one_add_one_le_inv hv
    rw [Real.norm_eq_abs]
    dsimp only [h]
    rw [abs_le]
    have h1 : 1 / v = v⁻¹ := one_div v
    have h2' : 1 / (2 * v ^ 2) = (1 / 2) * (v⁻¹) ^ 2 := by field_simp [hv.ne']
    have h3' : 1 / (6 * v ^ 3) = (1 / 6) * (v⁻¹) ^ 3 := by field_simp [hv.ne']
    have hv1 : 0 ≤ v⁻¹ := inv_nonneg.mpr hv.le
    have hv2 : 0 ≤ (v⁻¹) ^ 2 := sq_nonneg _
    have hv3 : 0 ≤ (v⁻¹) ^ 3 := by positivity
    constructor <;> linarith
  have hle0 : h (u + 1) ≤ 0 := ge_of_tendsto' hlim hmono_nat
  have hlt0 : h u < 0 := (hstep hu).trans_le hle0
  dsimp only [h] at hlt0
  linarith

private theorem abs_digamma_add_one_sub_log_sub_half_inv_le {u : ℝ} (hu : 0 < u) :
    |Real.digamma (u + 1) - Real.log u - 1 / (2 * u)| ≤ 2 / u ^ 2 := by
  have harg : |((u : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hu.le, abs_zero]
    linarith [Real.pi_pos]
  have hc := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    Real.pi_div_two_pos (by linarith [Real.pi_pos]) harg
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.digamma_ofReal,
    ← Complex.ofReal_log hu.le, Complex.norm_real, Real.norm_of_nonneg hu.le] at hc
  have hcast : ((Real.digamma u : ℂ) - (Real.log u : ℂ) + (2 * (u : ℂ))⁻¹) =
      ((Real.digamma u - Real.log u + 1 / (2 * u) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hc
  have hrec : Real.digamma (u + 1) = Real.digamma u + 1 / u :=
    Real.digamma_apply_add_one fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have heq : Real.digamma (u + 1) - Real.log u - 1 / (2 * u) =
      Real.digamma u - Real.log u + 1 / (2 * u) := by
    rw [hrec]; ring
  rwa [heq]

private theorem log_add_one_div_bounds {u : ℝ} (hu : 0 < u) :
    Real.log (1 + 1 / u) < (2 * u + 1) / (2 * u * (u + 1)) ∧
      (2 * u + 1) / (2 * u * (u + 1)) + 1 / (12 * (u + 1) ^ 2) - 1 / (12 * u ^ 2) <
        Real.log (1 + 1 / u) := by
  let f1 : ℝ → ℝ := fun v ↦ Real.log (1 + 1 / v) - (2 * v + 1) / (2 * v * (v + 1))
  let f2 : ℝ → ℝ := fun v ↦
    Real.log (1 + 1 / v) -
      ((2 * v + 1) / (2 * v * (v + 1)) + 1 / (12 * (v + 1) ^ 2) - 1 / (12 * v ^ 2))
  have hlog_eq {v : ℝ} (hv : 0 < v) : Real.log (1 + 1 / v) = Real.log (v + 1) - Real.log v := by
    have hv1 : 0 < v + 1 := by linarith
    rw [show 1 + 1 / v = (v + 1) / v by field_simp [hv.ne'], Real.log_div hv1.ne' hv.ne']
  have hd_log {v : ℝ} (hv : 0 < v) :
      HasDerivAt (fun w : ℝ ↦ Real.log (1 + 1 / w)) (1 / (v + 1) - 1 / v) v := by
    have hv1 : 0 < v + 1 := by linarith
    have hev : (fun w : ℝ ↦ Real.log (w + 1) - Real.log w) =ᶠ[𝓝 v]
        fun w : ℝ ↦ Real.log (1 + 1 / w) := by
      filter_upwards [lt_mem_nhds hv] with w hw
      exact (hlog_eq hw).symm
    have hd1 : HasDerivAt (fun w : ℝ ↦ Real.log (w + 1)) ((v + 1)⁻¹) v := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log hv1.ne').comp v ((hasDerivAt_id v).add_const 1)
    have hd2 : HasDerivAt Real.log (v⁻¹) v := Real.hasDerivAt_log hv.ne'
    exact ((hd1.sub hd2).congr_of_eventuallyEq hev.symm).congr_deriv (by ring)
  have hd_rat {v : ℝ} (hv : 0 < v) :
      HasDerivAt (fun w : ℝ ↦ (2 * w + 1) / (2 * w * (w + 1)))
        (-1 / (2 * v ^ 2) - 1 / (2 * (v + 1) ^ 2)) v := by
    have hv1 : 0 < v + 1 := by linarith
    have hsplit : ∀ w : ℝ, 0 < w →
        (2 * w + 1) / (2 * w * (w + 1)) = (1 / 2) * w⁻¹ + (1 / 2) * (w + 1)⁻¹ := fun w hw ↦ by
      have hw1 : w + 1 ≠ 0 := by linarith
      field_simp [hw.ne', hw1]
      ring
    have hev : (fun w : ℝ ↦ (1 / 2) * w⁻¹ + (1 / 2) * (w + 1)⁻¹) =ᶠ[𝓝 v]
        fun w : ℝ ↦ (2 * w + 1) / (2 * w * (w + 1)) := by
      filter_upwards [lt_mem_nhds hv] with w hw
      exact (hsplit w hw).symm
    have hi1 := (hasDerivAt_inv hv.ne').const_mul (1 / 2 : ℝ)
    have hi2 := (((hasDerivAt_id' v).add_const 1).inv hv1.ne').const_mul (1 / 2 : ℝ)
    refine ((hi1.add hi2).congr_of_eventuallyEq (hev.symm.trans ?_)).congr_deriv ?_
    · exact Eventually.of_forall fun _ ↦ rfl
    · field_simp [hv.ne', hv1.ne']
      ring
  have hf1_deriv {v : ℝ} (hv : 0 < v) :
      HasDerivAt f1 (1 / (2 * v ^ 2 * (v + 1) ^ 2)) v := by
    have hv1 : 0 < v + 1 := by linarith
    refine ((hd_log hv).sub (hd_rat hv)).congr_deriv ?_
    field_simp [hv.ne', hv1.ne']
    ring
  have hf2_deriv {v : ℝ} (hv : 0 < v) :
      HasDerivAt f2 (-1 / (6 * v ^ 3 * (v + 1) ^ 3)) v := by
    have hv1 : 0 < v + 1 := by linarith
    have hi1 : HasDerivAt (fun w : ℝ ↦ 1 / (12 * w ^ 2)) (-1 / (6 * v ^ 3)) v := by
      have hp : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * v) v := by
        simpa [Pi.pow_def] using (hasDerivAt_id' v).pow 2
      refine ((hp.inv (pow_ne_zero 2 hv.ne')).const_mul (1 / 12 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ ?_) |>.congr_deriv ?_
      · dsimp only [Pi.inv_apply]; ring
      · field_simp [hv.ne']; ring
    have hi2 : HasDerivAt (fun w : ℝ ↦ 1 / (12 * (w + 1) ^ 2)) (-1 / (6 * (v + 1) ^ 3)) v := by
      have hp : HasDerivAt (fun w : ℝ ↦ (w + 1) ^ 2) (2 * (v + 1)) v := by
        simpa [Pi.pow_def] using (((hasDerivAt_id' v).add_const 1).pow 2)
      refine ((hp.inv (pow_ne_zero 2 hv1.ne')).const_mul (1 / 12 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ ?_) |>.congr_deriv ?_
      · dsimp only [Pi.inv_apply]; rw [one_div, mul_inv_rev]; ring
      · field_simp [hv1.ne']; ring
    refine ((hd_log hv).sub (((hd_rat hv).add hi2).sub hi1)).congr_deriv ?_
    field_simp [hv.ne', hv1.ne']
    ring
  have hf1_mono : StrictMonoOn f1 (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun v hv ↦ (hf1_deriv hv).continuousAt.continuousWithinAt) fun v hv ↦ ?_
    rw [interior_Ioi, mem_Ioi] at hv
    rw [(hf1_deriv hv).deriv]
    positivity
  have hf2_anti : StrictAntiOn f2 (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun v hv ↦ (hf2_deriv hv).continuousAt.continuousWithinAt) fun v hv ↦ ?_
    rw [interior_Ioi, mem_Ioi] at hv
    rw [(hf2_deriv hv).deriv]
    have hpos : 0 < 1 / (6 * v ^ 3 * (v + 1) ^ 3) := by positivity
    linarith [show -1 / (6 * v ^ 3 * (v + 1) ^ 3) = -(1 / (6 * v ^ 3 * (v + 1) ^ 3)) by ring]
  have hlog_lim : Tendsto (fun v : ℝ ↦ Real.log (1 + 1 / v)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ ↦ 1 + 1 / v) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hrat_lim : Tendsto (fun v : ℝ ↦ (2 * v + 1) / (2 * v * (v + 1))) atTop (𝓝 0) := by
    have hev : (fun v : ℝ ↦ (1 / 2 : ℝ) * v⁻¹ + (1 / 2 : ℝ) * (v + 1)⁻¹) =ᶠ[atTop]
        fun v : ℝ ↦ (2 * v + 1) / (2 * v * (v + 1)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
      have hv1 : v + 1 ≠ 0 := by linarith
      field_simp [hv.ne', hv1]; ring
    have hl : Tendsto (fun v : ℝ ↦ (1 / 2 : ℝ) * v⁻¹ + (1 / 2 : ℝ) * (v + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)).add
        ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).const_mul
          (1 / 2 : ℝ))
    exact hl.congr' hev
  have hf1_lim : Tendsto f1 atTop (𝓝 0) := by
    simpa [f1] using hlog_lim.sub hrat_lim
  have hsq1_lim : Tendsto (fun v : ℝ ↦ 1 / (12 * (v + 1) ^ 2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun v : ℝ ↦ (1 / 12 : ℝ) * ((v + 1)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_id)).pow 2).const_mul (1 / 12 : ℝ)
    exact ht.congr fun v ↦ by rw [inv_pow, one_div (12 * _), mul_inv_rev]; ring
  have hsq2_lim : Tendsto (fun v : ℝ ↦ 1 / (12 * v ^ 2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun v : ℝ ↦ (1 / 12 : ℝ) * (v⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.pow 2).const_mul (1 / 12 : ℝ)
    exact ht.congr fun v ↦ by ring
  have hf2_lim : Tendsto f2 atTop (𝓝 0) := by
    simpa [f2] using hlog_lim.sub ((hrat_lim.add hsq1_lim).sub hsq2_lim)
  have hf1_neg : f1 u < 0 := by
    have hlt : f1 u < f1 (u + 1) := hf1_mono hu (by linarith : 0 < u + 1) (by linarith)
    have hle : f1 (u + 1) ≤ 0 := by
      refine ge_of_tendsto hf1_lim ?_
      filter_upwards [eventually_ge_atTop (u + 1)] with v hv
      exact hf1_mono.monotoneOn (by linarith : 0 < u + 1) (by linarith : 0 < v) hv
    exact hlt.trans_le hle
  have hf2_pos : 0 < f2 u := by
    have hgt : f2 (u + 1) < f2 u := hf2_anti hu (by linarith : 0 < u + 1) (by linarith)
    have hge : 0 ≤ f2 (u + 1) := by
      refine le_of_tendsto hf2_lim ?_
      filter_upwards [eventually_ge_atTop (u + 1)] with v hv
      exact hf2_anti.antitoneOn (by linarith : 0 < u + 1) (by linarith : 0 < v) hv
    exact hge.trans_lt hgt
  dsimp only [f1, f2] at hf1_neg hf2_pos
  exact ⟨by linarith, by linarith⟩

private theorem digamma_add_one_bounds {u : ℝ} (hu : 0 < u) :
    Real.log u + 1 / (2 * u) - 1 / (12 * u ^ 2) < Real.digamma (u + 1) ∧
      Real.digamma (u + 1) < Real.log u + 1 / (2 * u) := by
  let g1 : ℝ → ℝ := fun v ↦ Real.digamma (v + 1) - Real.log v - 1 / (2 * v)
  let g2 : ℝ → ℝ := fun v ↦ Real.digamma (v + 1) - Real.log v - 1 / (2 * v) + 1 / (12 * v ^ 2)
  have hstep {v : ℝ} (hv : 0 < v) : g1 v < g1 (v + 1) ∧ g2 (v + 1) < g2 v := by
    have hv1 : 0 < v + 1 := by linarith
    have hrec : Real.digamma (v + 1 + 1) = Real.digamma (v + 1) + 1 / (v + 1) :=
      Real.digamma_apply_add_one fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlog : Real.log (v + 1) - Real.log v = Real.log (1 + 1 / v) := by
      rw [show 1 + 1 / v = (v + 1) / v by field_simp [hv.ne'], Real.log_div hv1.ne' hv.ne']
    obtain ⟨hl1, hl2⟩ := log_add_one_div_bounds hv
    have hd1 : g1 (v + 1) - g1 v = (2 * v + 1) / (2 * v * (v + 1)) - Real.log (1 + 1 / v) := by
      dsimp only [g1]
      rw [hrec, ← hlog]
      field_simp [hv.ne', hv1.ne']
      ring
    have hd2 : g2 (v + 1) - g2 v =
        ((2 * v + 1) / (2 * v * (v + 1)) + 1 / (12 * (v + 1) ^ 2) - 1 / (12 * v ^ 2)) -
          Real.log (1 + 1 / v) := by
      dsimp only [g2]
      rw [hrec, ← hlog]
      field_simp [hv.ne', hv1.ne']
      ring
    exact ⟨by linarith, by linarith⟩
  have hg1_lim : Tendsto (fun n : ℕ ↦ g1 (u + 1 + n)) atTop (𝓝 0) := by
    have hbd : Tendsto (fun n : ℕ ↦ 2 / (u + 1 + (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) * ((u + 1 + (n : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa using ((tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop (u + 1) tendsto_natCast_atTop_atTop)).pow 2).const_mul
          2
      exact ht.congr fun n ↦ by rw [inv_pow]; ring
    refine squeeze_zero_norm (fun n ↦ ?_) hbd
    rw [Real.norm_eq_abs]
    exact abs_digamma_add_one_sub_log_sub_half_inv_le (by positivity)
  have hg2_lim : Tendsto (fun n : ℕ ↦ g2 (u + 1 + n)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ 1 / (12 * (u + 1 + (n : ℝ)) ^ 2)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 / 12 : ℝ) * ((u + 1 + (n : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa using ((tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop (u + 1) tendsto_natCast_atTop_atTop)).pow 2).const_mul
          (1 / 12 : ℝ)
      exact ht.congr fun n ↦ by rw [inv_pow, one_div (12 * _), mul_inv_rev]; ring
    simpa [g2, g1] using hg1_lim.add hsq
  have hg1_mono : ∀ n : ℕ, g1 (u + 1) ≤ g1 (u + 1 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (hstep (by positivity)).1.le
  have hg2_anti : ∀ n : ℕ, g2 (u + 1 + n) ≤ g2 (u + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (hstep (by positivity)).2.le.trans ih
  have hg1_neg : g1 u < 0 := (hstep hu).1.trans_le (ge_of_tendsto' hg1_lim hg1_mono)
  have hg2_pos : 0 < g2 u := (le_of_tendsto' hg2_lim hg2_anti).trans_lt (hstep hu).2
  dsimp only [g1, g2] at hg1_neg hg2_pos
  exact ⟨by linarith, by linarith⟩

/-! ### Strict concavity of `gammaRoot` and strict decrease of `scaledGammaRootDeriv` -/

private theorem log_four_pi_sub_one_div_two_lt :
    Real.log (4 * Real.pi) / 2 - 1 / 2 < 77 / 100 := by
  have hpi : Real.pi < 63 / 20 := by linarith [Real.pi_lt_d2]
  have hexp : Real.exp (254 / 100) > 63 / 5 := by
    have hq := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 127 / 100) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hq
    have hsq : Real.exp (254 / 100) = (Real.exp (127 / 100)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlow : (3551 / 1000 : ℝ) < Real.exp (127 / 100) := by
      norm_num at hq; linarith
    have hsq_low : (3551 / 1000 : ℝ) ^ 2 < (Real.exp (127 / 100)) ^ 2 := by nlinarith
    rw [hsq]
    norm_num at hsq_low
    linarith
  have h4pi : 4 * Real.pi < Real.exp (254 / 100) := by linarith
  have hlog := Real.log_lt_log (by positivity) h4pi
  rw [Real.log_exp] at hlog
  linarith

/-- Strict concavity derivative bound: for every `x ≥ 1`, `deriv (deriv gammaRoot) x < 0`. -/
theorem deriv_deriv_gammaRoot_neg {x : ℝ} (hx : 1 ≤ x) :
    deriv (deriv gammaRoot) x < 0 := by
  have hx_pos : 0 < x := by linarith
  rw [deriv_deriv_gammaRoot hx_pos]
  set u := x + 1
  have hu2 : 2 ≤ u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hrec_p1 : Real.polygamma 1 u = 1 / u ^ 2 + Real.polygamma 1 (u + 1) := by
    have hp := Real.polygamma_add_one_of_pos (le_refl 1) hu_pos
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, Nat.reduceAdd] at hp
    linarith [show (-1 : ℝ) / u ^ 2 = -(1 / u ^ 2) by ring]
  have hp1_lt : Real.polygamma 1 u < 1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3) := by
    have hlt := polygamma_one_add_one_lt hu_pos
    have hsum : 1 / u ^ 2 + (1 / u - 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3)) =
        1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3) := by
      field_simp [hu_pos.ne']; ring
    linarith
  have hrec_psi : Real.digamma u = Real.digamma (u + 1) - 1 / u := by
    have hd := Real.digamma_apply_add_one (x := u) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  obtain ⟨hpsi_lb, hpsi_ub⟩ := digamma_add_one_bounds hu_pos
  have hpsi_half : 1 / (2 * u) - 1 / u = -(1 / (2 * u)) := by
    field_simp [hu_pos.ne']; ring
  have hlogG := Real.log_Gamma_eq_binetMu hu_pos
  have hmu_pos := Real.binetMu_pos hu_pos
  have hmu_ub := Real.binetMu_lt_inv_twelve_mul hu_pos
  set W := x * Real.digamma u - Real.log (Real.Gamma u) - x
  have hW_neg : W < 0 := by
    have hpsi_u : Real.digamma u < Real.log u - 1 / (2 * u) := by linarith
    have hx_psi : x * Real.digamma u < x * (Real.log u - 1 / (2 * u)) :=
      mul_lt_mul_of_pos_left hpsi_u hx_pos
    have hx_eq : x = u - 1 := by dsimp [u]; ring
    have hident : (u - 1) * (Real.log u - 1 / (2 * u)) -
        ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2) - (u - 1) =
        -(1 / 2) * Real.log u - (Real.log (2 * Real.pi) - 1) / 2 + 1 / (2 * u) := by
      field_simp [hu_pos.ne']; ring
    have hlog2 : (1 / 2 : ℝ) < Real.log u := by
      have hl2 : Real.log 2 ≤ Real.log u := Real.log_le_log zero_lt_two hu2
      linarith [Real.log_two_gt_d9]
    have h2pi : 1 < Real.log (2 * Real.pi) := by
      have hgt : Real.exp 1 < 2 * Real.pi := by linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
      have hl := Real.log_lt_log (Real.exp_pos 1) hgt
      rwa [Real.log_exp] at hl
    have hu_inv : 1 / (2 * u) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    dsimp only [W]
    rw [hlogG]
    have hx_psi' : (u - 1) * Real.digamma u < (u - 1) * (Real.log u - 1 / (2 * u)) :=
      hx_eq ▸ hx_psi
    have hGoal : x * Real.digamma u -
        ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2 + Real.binetMu u) - x =
        (u - 1) * Real.digamma u -
          ((u - 1 / 2) * Real.log u - u +
            Real.log (2 * Real.pi) / 2 + Real.binetMu u) - (u - 1) := by
      rw [hx_eq]
    rw [hGoal]
    linarith
  set t := Real.sqrt (u / 2) - 1
  have ht_nn : 0 ≤ t := by
    dsimp only [t]
    have h1 : (1 : ℝ) ≤ u / 2 := by linarith
    linarith [Real.one_le_sqrt.mpr h1]
  have hu_eq : u = 2 * (1 + t) ^ 2 := by
    have h1t : 1 + t = Real.sqrt (u / 2) := by dsimp [t]; ring
    rw [h1t, Real.sq_sqrt (by positivity)]; ring
  have hW_lb : -(77 / 100 + t - (4 * u + 1) / (12 * u ^ 2)) < W := by
    have hpsi_u : Real.log u - 1 / (2 * u) - 1 / (12 * u ^ 2) < Real.digamma u := by linarith
    have hx_psi : x * (Real.log u - 1 / (2 * u) - 1 / (12 * u ^ 2)) < x * Real.digamma u :=
      mul_lt_mul_of_pos_left hpsi_u hx_pos
    have hx_eq : x = u - 1 := by dsimp [u]; ring
    have hlog_u : Real.log u = Real.log 2 + 2 * Real.log (1 + t) := by
      rw [hu_eq, Real.log_mul two_ne_zero (pow_ne_zero 2 (by linarith)), Real.log_pow]
      ring
    have hlog_1t : Real.log (1 + t) ≤ t := by
      have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
      linarith
    have hc_lt := log_four_pi_sub_one_div_two_lt
    have h4pi_eq : Real.log (4 * Real.pi) = Real.log 2 + Real.log (2 * Real.pi) := by
      rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring,
        Real.log_mul two_ne_zero (by positivity)]
    have hident : (u - 1) * (Real.log u - 1 / (2 * u) - 1 / (12 * u ^ 2)) -
        ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2 + 1 / (12 * u)) - (u - 1) =
        -((1 / 2) * (Real.log u - Real.log 2) +
          (Real.log (4 * Real.pi) / 2 - 1 / 2) - (4 * u + 1) / (12 * u ^ 2)) := by
      rw [h4pi_eq]
      field_simp [hu_pos.ne']
      ring
    have hstep1 : (u - 1) * (Real.log u - 1 / (2 * u) - 1 / (12 * u ^ 2)) -
        ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2 + 1 / (12 * u)) - (u - 1) <
        W := by
      dsimp only [W]
      rw [hlogG]
      have hx_psi' : (u - 1) * (Real.log u - 1 / (2 * u) - 1 / (12 * u ^ 2)) <
          (u - 1) * Real.digamma u := hx_eq ▸ hx_psi
      have hGoal : (u - 1) * Real.digamma u -
          ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2 + Real.binetMu u) - (u - 1) =
          x * Real.digamma u -
            ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2 + Real.binetMu u) - x := by
        rw [hx_eq]
      linarith
    rw [hident, hlog_u] at hstep1
    linarith
  have hB_pos : 0 < 77 / 100 + t - (4 * u + 1) / (12 * u ^ 2) := by linarith
  have hW_sq : W ^ 2 < (77 / 100 + t - (4 * u + 1) / (12 * u ^ 2)) ^ 2 := by
    have habs : |W| < |77 / 100 + t - (4 * u + 1) / (12 * u ^ 2)| := by
      rw [abs_of_neg hW_neg, abs_of_pos hB_pos]
      linarith
    exact sq_lt_sq.mpr habs
  have hx3_lt : x ^ 3 * Real.polygamma 1 u - x ^ 2 <
      -((u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) / (6 * u ^ 3)) := by
    have hx3_pos : 0 < x ^ 3 := by positivity
    have hm := mul_lt_mul_of_pos_left hp1_lt hx3_pos
    have hx_eq : x = u - 1 := by dsimp [u]; ring
    have halg : (u - 1) ^ 3 * (1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3)) - (u - 1) ^ 2 =
        -((u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) / (6 * u ^ 3)) := by
      field_simp [hu_pos.ne']
      ring
    rw [hx_eq] at hm ⊢
    linarith
  have hpoly_lt : (77 / 100 + t - (4 * u + 1) / (12 * u ^ 2)) ^ 2 <
      (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) / (6 * u ^ 3) := by
    have hden_pos : 0 < 144 * u ^ 4 := by positivity
    have hdiff : (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) / (6 * u ^ 3) -
        (77 / 100 + t - (4 * u + 1) / (12 * u ^ 2)) ^ 2 =
        (24 * u * (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) -
          (462 / 50 * u ^ 2 + 12 * t * u ^ 2 - (4 * u + 1)) ^ 2) / (144 * u ^ 4) := by
      field_simp [hu_pos.ne']
      ring
    have hnum_eq : 24 * u * (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) -
        (462 / 50 * u ^ 2 + 12 * t * u ^ 2 - (4 * u + 1)) ^ 2 =
        21399 / 625 + 494592 / 625 * t + 3554672 / 625 * t ^ 2 +
          12592544 / 625 * t ^ 3 + 5264056 / 125 * t ^ 4 + 34914144 / 625 * t ^ 5 +
          29878272 / 625 * t ^ 6 + 16036992 / 625 * t ^ 7 + 4925424 / 625 * t ^ 8 +
          26496 / 25 * t ^ 9 := by
      rw [hu_eq]
      ring
    have hnum_pos : 0 < 24 * u * (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) -
        (462 / 50 * u ^ 2 + 12 * t * u ^ 2 - (4 * u + 1)) ^ 2 := by
      rw [hnum_eq]
      positivity
    linarith [div_pos hnum_pos hden_pos]
  have hbracket_neg :
      x ^ 3 * Real.polygamma 1 (x + 1) - x ^ 2 +
        (x * Real.digamma (x + 1) - Real.log (Real.Gamma (x + 1)) - x) ^ 2 < 0 := by
    change x ^ 3 * Real.polygamma 1 u - x ^ 2 + W ^ 2 < 0
    linarith
  have hfac_pos : 0 < gammaRoot x / x ^ 4 := by
    rw [gammaRoot_def]
    have hgpos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos hu_pos
    positivity
  exact mul_neg_of_pos_of_neg hfac_pos hbracket_neg

private theorem hasDerivAt_scaledGammaRootDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt scaledGammaRootDeriv (Real.exp 1 * deriv (deriv gammaRoot) x) x := by
  have hd := (hasDerivAt_deriv_gammaRoot hx).const_mul (Real.exp 1)
  rw [← deriv_deriv_gammaRoot hx] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ (scaledGammaRootDeriv_def _).symm)

/-- `scaledGammaRootDeriv` (`A(x) = e G'(x)`) is strictly decreasing on `[1, ∞)`. -/
theorem strictAntiOn_scaledGammaRootDeriv_Ici_one :
    StrictAntiOn scaledGammaRootDeriv (Set.Ici 1) := by
  have hcont : ContinuousOn scaledGammaRootDeriv (Set.Ici 1) := fun x (hx : 1 ≤ x) ↦
    (hasDerivAt_scaledGammaRootDeriv (by linarith)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) hcont fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(hasDerivAt_scaledGammaRootDeriv (by linarith)).deriv]
  exact mul_neg_of_pos_of_neg (Real.exp_pos 1) (deriv_deriv_gammaRoot_neg hx.le)

/-- `scaledGammaRootDeriv` (`A(x) = e G'(x)`) is strictly decreasing on `[18, ∞)`. -/
theorem strictAntiOn_scaledGammaRootDeriv_Ici_eighteen :
    StrictAntiOn scaledGammaRootDeriv (Set.Ici 18) :=
  strictAntiOn_scaledGammaRootDeriv_Ici_one.mono fun x (hx : (18 : ℝ) ≤ x) ↦
    mem_Ici.mpr (by linarith)

/-! ### Continuous asymptotics at infinity -/

private theorem tendsto_sqrt_atTop :
    Tendsto Real.sqrt atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (max b 0 ^ 2)] with x hx
  calc
    b ≤ max b 0 := le_max_left b 0
    _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

private theorem tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have hl := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  exact hl.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    simp)

private noncomputable def gammaRootAsympExp (x : ℝ) : ℝ :=
  (Real.log x + Real.log (2 * Real.pi)) / (2 * x) + Real.binetMu x / x

private theorem exp_mul_gammaRoot_eq {x : ℝ} (hx : 0 < x) :
    Real.exp 1 * gammaRoot x = x * Real.exp (gammaRootAsympExp x) := by
  have hgam : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  have hlog : Real.log (Real.Gamma (x + 1)) =
      x * Real.log x - x + (Real.log x + Real.log (2 * Real.pi)) / 2 + Real.binetMu x := by
    rw [hgam, Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', Real.log_Gamma_eq_binetMu hx]
    ring
  rw [gammaRoot_eq_exp_logGammaRoot hx, ← Real.exp_add, logGammaRoot, hlog]
  have hsplit : 1 + (x * Real.log x - x + (Real.log x + Real.log (2 * Real.pi)) / 2 +
      Real.binetMu x) / x = Real.log x + gammaRootAsympExp x := by
    dsimp only [gammaRootAsympExp]
    field_simp [hx.ne']
    ring
  rw [hsplit, Real.exp_add, Real.exp_log hx]

private theorem tendsto_gammaRootAsympExp_atTop :
    Tendsto gammaRootAsympExp atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log x / x)) atTop (𝓝 0) := by
    simpa using tendsto_log_div_self_atTop.const_mul (1 / 2 : ℝ)
  have h2 : Tendsto (fun x : ℝ ↦ (Real.log (2 * Real.pi) / 2) * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (Real.log (2 * Real.pi) / 2)
  have hmu : Tendsto (fun x : ℝ ↦ Real.binetMu x / x) atTop (𝓝 0) := by
    have hbd : Tendsto (fun x : ℝ ↦ (1 / 12 : ℝ) * (x⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.pow 2).const_mul (1 / 12 : ℝ)
    refine squeeze_zero' ?_ ?_ hbd
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Real.binetMu_pos hx).le hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hub := Real.binetMu_lt_inv_twelve_mul hx
      calc
        Real.binetMu x / x ≤ (1 / (12 * x)) / x := div_le_div_of_nonneg_right hub.le hx.le
        _ = (1 / 12 : ℝ) * (x⁻¹) ^ 2 := by field_simp [hx.ne']
  have hsum : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log x / x) +
      (Real.log (2 * Real.pi) / 2) * x⁻¹ + Real.binetMu x / x) atTop (𝓝 0) := by
    simpa using (h1.add h2).add hmu
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [gammaRootAsympExp]
  field_simp [hx.ne']

private theorem tendsto_sqrt_mul_gammaRootAsympExp_atTop :
    Tendsto (fun x : ℝ ↦ Real.sqrt x * gammaRootAsympExp x) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ ↦ Real.log x / (2 * Real.sqrt x)) atTop (𝓝 0) := by
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hhalf : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log x / x ^ (1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa using ho.const_mul (1 / 2 : ℝ)
    refine hhalf.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hx).ne']
  have hc : Tendsto (fun x : ℝ ↦ (Real.log (2 * Real.pi) / 2) * (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul
      (Real.log (2 * Real.pi) / 2)
  have hm : Tendsto (fun x : ℝ ↦ Real.sqrt x * (Real.binetMu x / x)) atTop (𝓝 0) := by
    have hbd : Tendsto (fun x : ℝ ↦ (1 / 12 : ℝ) * x⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (1 / 12 : ℝ)
    refine squeeze_zero' ?_ ?_ hbd
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (Real.sqrt_nonneg x) (div_nonneg (Real.binetMu_pos hx).le hx.le)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      have hx : 0 < x := by linarith
      have hub := Real.binetMu_lt_inv_twelve_mul hx
      have hsx : Real.sqrt x ≤ x := by
        have h1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
        have h2 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1.le
        nlinarith
      calc
        Real.sqrt x * (Real.binetMu x / x)
          ≤ x * ((1 / (12 * x)) / x) :=
            mul_le_mul hsx (div_le_div_of_nonneg_right hub.le hx.le)
              (div_nonneg (Real.binetMu_pos hx).le hx.le) hx.le
        _ = (1 / 12 : ℝ) * x⁻¹ := by field_simp [hx.ne']
  have hsum : Tendsto (fun x : ℝ ↦ Real.log x / (2 * Real.sqrt x) +
      (Real.log (2 * Real.pi) / 2) * (Real.sqrt x)⁻¹ + Real.sqrt x * (Real.binetMu x / x))
      atTop (𝓝 0) := by
    simpa using (hl.add hc).add hm
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [gammaRootAsympExp]
  have hs_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  calc
    Real.log x / (2 * Real.sqrt x) + Real.log (2 * Real.pi) / 2 * (Real.sqrt x)⁻¹ +
        Real.sqrt x * (Real.binetMu x / x)
      = (Real.log x + Real.log (2 * Real.pi)) / (2 * (Real.sqrt x * Real.sqrt x)) *
          Real.sqrt x + Real.sqrt x * (Real.binetMu x / x) := by
          field_simp [hs_ne]
    _ = Real.sqrt x * ((Real.log x + Real.log (2 * Real.pi)) / (2 * x) + Real.binetMu x / x) := by
          rw [Real.mul_self_sqrt hx.le]; ring

private theorem tendsto_mul_gammaRootAsympExp_sq_atTop :
    Tendsto (fun x : ℝ ↦ x * (gammaRootAsympExp x) ^ 2) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ (Real.sqrt x * gammaRootAsympExp x) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_sqrt_mul_gammaRootAsympExp_atTop.pow 2
  refine hsq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [mul_pow, Real.sq_sqrt hx.le]

private theorem tendsto_exp_sub_one_sub_div_sq_nhds_zero :
    Tendsto (fun v : ℝ ↦ if v = 0 then (1 / 2 : ℝ) else (Real.exp v - 1 - v) / v ^ 2)
      (𝓝 0) (𝓝 (1 / 2)) := by
  refine Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ?_
  let δ := min 1 (9 * ε / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ, fun v hv ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hv
  rw [Real.dist_eq]
  split_ifs with hv0
  · simp [hε]
  · have hv1 : |v| ≤ 1 := hv.le.trans (min_le_left _ _)
    have hve : |v| < 9 * ε / 2 := hv.trans_le (min_le_right _ _)
    have hbd := Real.exp_bound hv1 (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hbd
    have hnum : |Real.exp v - 1 - v - v ^ 2 / 2| ≤ |v| ^ 3 * (2 / 9) := by
      have heq : Real.exp v - (0 + v ^ 0 / (Nat.factorial 0 : ℝ) +
          v ^ 1 / (Nat.factorial 1 : ℝ) + v ^ 2 / (Nat.factorial 2 : ℝ)) =
          Real.exp v - 1 - v - v ^ 2 / 2 := by
        norm_num; ring
      rw [heq, Nat.succ_eq_add_one] at hbd
      norm_num at hbd
      exact hbd
    have hquot : |(Real.exp v - 1 - v) / v ^ 2 - 1 / 2| =
        |Real.exp v - 1 - v - v ^ 2 / 2| / |v| ^ 2 := by
      have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv0
      have habs2 : |v ^ 2| = |v| ^ 2 := abs_pow v 2
      rw [show (Real.exp v - 1 - v) / v ^ 2 - 1 / 2 =
          (Real.exp v - 1 - v - v ^ 2 / 2) / v ^ 2 by field_simp [hv2],
        abs_div, habs2]
    have hv_pos : 0 < |v| := abs_pos.mpr hv0
    rw [hquot]
    calc
      |Real.exp v - 1 - v - v ^ 2 / 2| / |v| ^ 2
        ≤ (|v| ^ 3 * (2 / 9)) / |v| ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = |v| * (2 / 9) := by field_simp [hv_pos.ne']
      _ < (9 * ε / 2) * (2 / 9) := mul_lt_mul_of_pos_right hve (by norm_num)
      _ = ε := by ring

/-- As `x → ∞`, `factorialRootDiffCoeff x = (e G'(x) - 1) x` converges to `1 / 2`. -/
theorem tendsto_factorialRootDiffCoeff_Ioi_atTop :
    Tendsto factorialRootDiffCoeff atTop (𝓝 (1 / 2)) := by
  let q : ℝ → ℝ := fun v ↦ if v = 0 then (1 / 2 : ℝ) else (Real.exp v - 1 - v) / v ^ 2
  let r : ℝ → ℝ := fun x ↦ Real.digamma (x + 1) - Real.log x - 1 / (2 * x)
  have hr_lim : Tendsto (fun x : ℝ ↦ x * r x) atTop (𝓝 0) := by
    have hbd1 : Tendsto (fun x : ℝ ↦ (2 : ℝ) * x⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    refine squeeze_zero_norm' ?_ hbd1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx]
    calc
      x * |r x|
        ≤ x * (2 / x ^ 2) := mul_le_mul_of_nonneg_left
          (abs_digamma_add_one_sub_log_sub_half_inv_le hx) hx.le
      _ = (2 : ℝ) * x⁻¹ := by field_simp [hx.ne']
  have hq_lim : Tendsto (fun x : ℝ ↦ q (gammaRootAsympExp x)) atTop (𝓝 (1 / 2)) :=
    tendsto_exp_sub_one_sub_div_sq_nhds_zero.comp tendsto_gammaRootAsympExp_atTop
  have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (gammaRootAsympExp x)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp tendsto_gammaRootAsympExp_atTop
  have hcomb : Tendsto (fun x : ℝ ↦
      (q (gammaRootAsympExp x) - 1) * (x * (gammaRootAsympExp x) ^ 2) -
        (Real.exp (gammaRootAsympExp x) - 1 - gammaRootAsympExp x) *
          (x * gammaRootAsympExp x) +
      Real.exp (gammaRootAsympExp x) * (1 / 2 + x * r x)) atTop (𝓝 (1 / 2)) := by
    have hp1 : Tendsto (fun x : ℝ ↦
        (q (gammaRootAsympExp x) - 1) * (x * (gammaRootAsympExp x) ^ 2))
        atTop (𝓝 ((1 / 2 - 1) * 0)) :=
      (hq_lim.sub tendsto_const_nhds).mul tendsto_mul_gammaRootAsympExp_sq_atTop
    have hp_mid : Tendsto (fun x : ℝ ↦
        q (gammaRootAsympExp x) * gammaRootAsympExp x * (x * (gammaRootAsympExp x) ^ 2))
        atTop (𝓝 (1 / 2 * 0 * 0)) :=
      (hq_lim.mul tendsto_gammaRootAsympExp_atTop).mul tendsto_mul_gammaRootAsympExp_sq_atTop
    have hp_mid' : Tendsto (fun x : ℝ ↦
        (Real.exp (gammaRootAsympExp x) - 1 - gammaRootAsympExp x) * (x * gammaRootAsympExp x))
        atTop (𝓝 0) := by
      simp only [mul_zero] at hp_mid
      refine hp_mid.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have hqv : Real.exp (gammaRootAsympExp x) - 1 - gammaRootAsympExp x =
          q (gammaRootAsympExp x) * (gammaRootAsympExp x) ^ 2 := by
        dsimp only [q]
        split_ifs with hv
        · simp [hv]
        · rw [div_mul_cancel₀ _ (pow_ne_zero 2 hv)]
      rw [hqv]; ring
    have hp2 : Tendsto (fun x : ℝ ↦ Real.exp (gammaRootAsympExp x) * (1 / 2 + x * r x))
        atTop (𝓝 (1 * (1 / 2 + 0))) :=
      hexp_lim.mul (tendsto_const_nhds.add hr_lim)
    simpa using (hp1.sub hp_mid').add hp2
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [factorialRootDiffCoeff_def, scaledGammaRootDeriv_def, deriv_gammaRoot hx,
    ← mul_assoc (Real.exp 1) (gammaRoot x), exp_mul_gammaRoot_eq hx]
  have hgam : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  have hlog : Real.log (Real.Gamma (x + 1)) =
      x * Real.log x - x + x * gammaRootAsympExp x := by
    rw [hgam, Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', Real.log_Gamma_eq_binetMu hx]
    dsimp only [gammaRootAsympExp]
    field_simp [hx.ne']
    ring
  have hnum : (x * Real.digamma (x + 1) - Real.log (Real.Gamma (x + 1))) / x ^ 2 =
      (1 - gammaRootAsympExp x + 1 / (2 * x) + r x) / x := by
    rw [hlog]
    dsimp only [r]
    field_simp [hx.ne']
    ring
  rw [hnum]
  have hqv : Real.exp (gammaRootAsympExp x) - 1 - gammaRootAsympExp x =
      q (gammaRootAsympExp x) * (gammaRootAsympExp x) ^ 2 := by
    dsimp only [q]
    split_ifs with hv
    · simp [hv]
    · rw [div_mul_cancel₀ _ (pow_ne_zero 2 hv)]
  have hgoal_rhs : (x * Real.exp (gammaRootAsympExp x) *
      ((1 - gammaRootAsympExp x + 1 / (2 * x) + r x) / x) - 1) * x =
      x * (Real.exp (gammaRootAsympExp x) * (1 - gammaRootAsympExp x) - 1) +
        Real.exp (gammaRootAsympExp x) * (1 / 2 + x * r x) := by
    field_simp [hx.ne']
    ring
  rw [hgoal_rhs]
  linear_combination -x * hqv

/-- As `x → ∞`, `scaledGammaRootDeriv x = e G'(x)` converges to `1`. -/
theorem tendsto_scaledGammaRootDeriv_atTop :
    Tendsto scaledGammaRootDeriv atTop (𝓝 1) := by
  have hdiv : Tendsto (fun x : ℝ ↦ 1 + factorialRootDiffCoeff x / x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_factorialRootDiffCoeff_Ioi_atTop.div_atTop tendsto_id)
  rw [add_zero] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (scaledGammaRootDeriv_eq_one_add_div hx.ne').symm

/-- As `x → ∞`, `deriv factorialRootDiffCoeff x = a_S'(x)` converges to `0`. -/
theorem tendsto_deriv_factorialRootDiffCoeff_atTop :
    Tendsto (deriv factorialRootDiffCoeff) atTop (𝓝 0) := by
  have hG_lim : Tendsto (fun x : ℝ ↦ Real.exp 1 * gammaRoot x / x) atTop (𝓝 1) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (gammaRootAsympExp x)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        Real.continuous_exp.continuousAt.tendsto.comp tendsto_gammaRootAsympExp_atTop
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [exp_mul_gammaRoot_eq hx, mul_div_cancel_left₀ _ hx.ne']
  have hp1_lim : Tendsto (fun x : ℝ ↦ x ^ 2 * (Real.polygamma 1 (x + 1) - 1 / x))
      atTop (𝓝 (-1 / 2)) := by
    let p_hi : ℝ → ℝ := fun x ↦ -1 / 2 + (1 / 6 : ℝ) * x⁻¹
    have hhi_lim : Tendsto p_hi atTop (𝓝 (-1 / 2)) := by
      simpa [p_hi] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (1 / 6 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      let hlow_fn : ℝ → ℝ := fun v ↦ Real.polygamma 1 (v + 1) - (1 / v - 1 / (2 * v ^ 2))
      have hstep {v : ℝ} (hv : 0 < v) : hlow_fn (v + 1) < hlow_fn v := by
        have hv1 : 0 < v + 1 := by linarith
        have hr : Real.polygamma 1 (v + 1 + 1) = Real.polygamma 1 (v + 1) - 1 / (v + 1) ^ 2 := by
          have hp := Real.polygamma_add_one_of_pos (le_refl 1) hv1
          simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, Nat.reduceAdd] at hp
          linarith [show (-1 : ℝ) / (v + 1) ^ 2 = -(1 / (v + 1) ^ 2) by ring]
        have hd : hlow_fn v - hlow_fn (v + 1) = 1 / (2 * v ^ 2 * (v + 1) ^ 2) := by
          dsimp only [hlow_fn]; rw [hr]; field_simp [hv.ne', hv1.ne']; ring
        linarith [show 0 < 1 / (2 * v ^ 2 * (v + 1) ^ 2) by positivity]
      have hanti : ∀ n : ℕ, hlow_fn (x + 1 + n) ≤ hlow_fn (x + 1) := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact (hstep (by positivity)).le.trans ih
      have hlim0 : Tendsto (fun n : ℕ ↦ hlow_fn (x + 1 + n)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ (x + 1 + (n : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_left atTop (x + 1) tendsto_natCast_atTop_atTop)
        have hbd : Tendsto
            (fun n : ℕ ↦ (2 : ℝ) * (x + 1 + (n : ℝ))⁻¹ + ((x + 1 + (n : ℝ))⁻¹) ^ 2)
            atTop (𝓝 0) := by
          simpa using (hinv.const_mul (2 : ℝ)).add (hinv.pow 2)
        refine squeeze_zero_norm (fun n ↦ ?_) hbd
        set v := x + 1 + (n : ℝ)
        have hv : 0 < v := by positivity
        have hp_pos : 0 < Real.polygamma 1 (v + 1) := by
          simpa using Real.neg_one_pow_mul_polygamma_pos (le_refl 1) (by linarith : 0 < v + 1)
        have hp_ub := polygamma_one_add_one_le_inv hv
        rw [Real.norm_eq_abs]; dsimp only [hlow_fn]; rw [abs_le]
        have h1 : 1 / v = v⁻¹ := one_div v
        have h2' : 1 / (2 * v ^ 2) = (1 / 2) * (v⁻¹) ^ 2 := by field_simp [hv.ne']
        have hv1 : 0 ≤ v⁻¹ := inv_nonneg.mpr hv.le
        have hv2 : 0 ≤ (v⁻¹) ^ 2 := sq_nonneg _
        constructor <;> linarith
      have hpos_x : 0 < hlow_fn x := (le_of_tendsto' hlim0 hanti).trans_lt (hstep hx)
      dsimp only [hlow_fn] at hpos_x
      have hm := mul_lt_mul_of_pos_left (show 1 / x - 1 / (2 * x ^ 2) < Real.polygamma 1 (x + 1)
        by linarith) (show 0 < x ^ 2 by positivity)
      have halg : x ^ 2 * (1 / x - 1 / (2 * x ^ 2)) = x - 1 / 2 := by
        field_simp [hx.ne']
      have halg2 : x ^ 2 * (Real.polygamma 1 (x + 1) - 1 / x) =
          x ^ 2 * Real.polygamma 1 (x + 1) - x := by
        field_simp [hx.ne']
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hub := polygamma_one_add_one_lt hx
      have halg : x ^ 2 * (1 / x - 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) - 1 / x) = p_hi x := by
        dsimp only [p_hi]
        field_simp [hx.ne']; ring
      have hsub : Real.polygamma 1 (x + 1) - 1 / x <
          1 / x - 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) - 1 / x := by linarith
      exact (mul_lt_mul_of_pos_left hsub (by positivity)).le.trans_eq halg
  have hW_sq_div : Tendsto
      (fun x : ℝ ↦ (x * Real.digamma (x + 1) - Real.log (Real.Gamma (x + 1)) - x) ^ 2 / x)
      atTop (𝓝 0) := by
    have hroot : Tendsto
        (fun x : ℝ ↦ (x * Real.digamma (x + 1) - Real.log (Real.Gamma (x + 1)) - x) / Real.sqrt x)
        atTop (𝓝 0) := by
      have hbd_psi : Tendsto (fun x : ℝ ↦ (2 : ℝ) * x⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
      have hpsi_s : Tendsto
          (fun x : ℝ ↦ Real.sqrt x * (Real.digamma (x + 1) - Real.log x - 1 / (2 * x)))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hbd_psi
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
        have hx : 0 < x := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x)]
        have hsx : Real.sqrt x ≤ x := by
          have h1 := Real.mul_self_sqrt hx.le
          have h2 := Real.one_le_sqrt.mpr hx1.le
          nlinarith
        calc
          Real.sqrt x * |Real.digamma (x + 1) - Real.log x - 1 / (2 * x)|
            ≤ x * (2 / x ^ 2) := mul_le_mul hsx
              (abs_digamma_add_one_sub_log_sub_half_inv_le hx) (abs_nonneg _) hx.le
          _ = (2 : ℝ) * x⁻¹ := by field_simp [hx.ne']
      have hhalf_s : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul (1 / 2 : ℝ)
      have hcomb_s : Tendsto
          (fun x : ℝ ↦ Real.sqrt x * (Real.digamma (x + 1) - Real.log x - 1 / (2 * x)) +
            (1 / 2 : ℝ) * (Real.sqrt x)⁻¹ - Real.sqrt x * gammaRootAsympExp x)
          atTop (𝓝 0) := by
        simpa using (hpsi_s.add hhalf_s).sub tendsto_sqrt_mul_gammaRootAsympExp_atTop
      refine hcomb_s.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hgam : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
      have hlog : Real.log (Real.Gamma (x + 1)) =
          x * Real.log x - x + x * gammaRootAsympExp x := by
        rw [hgam, Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', Real.log_Gamma_eq_binetMu hx]
        dsimp only [gammaRootAsympExp]
        field_simp [hx.ne']; ring
      rw [hlog]
      have hs_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      have hs_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc
        Real.sqrt x * (Real.digamma (x + 1) - Real.log x - 1 / (2 * x)) +
            1 / 2 * (Real.sqrt x)⁻¹ - Real.sqrt x * gammaRootAsympExp x
          = ((Real.sqrt x * Real.sqrt x) * (Real.digamma (x + 1) - Real.log x - 1 / (2 * x)) +
              1 / 2 - (Real.sqrt x * Real.sqrt x) * gammaRootAsympExp x) / Real.sqrt x := by
              field_simp [hs_ne]
        _ = (x * Real.digamma (x + 1) - (x * Real.log x - x + x * gammaRootAsympExp x) - x) /
              Real.sqrt x := by
              rw [hs_sq]; field_simp [hx.ne', hs_ne]; ring
    have hsq : Tendsto
        (fun x : ℝ ↦
          ((x * Real.digamma (x + 1) - Real.log (Real.Gamma (x + 1)) - x) / Real.sqrt x) ^ 2)
        atTop (𝓝 0) := by
      simpa using hroot.pow 2
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, Real.sq_sqrt hx.le]
  have hterm2 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp 1 * deriv (deriv gammaRoot) x)
      atTop (𝓝 (-1 / 2)) := by
    have hp := hG_lim.mul (hp1_lim.add hW_sq_div)
    rw [add_zero, one_mul] at hp
    refine hp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [deriv_deriv_gammaRoot hx]
    field_simp [hx.ne']
  have hsum' : Tendsto
      (fun x : ℝ ↦ (scaledGammaRootDeriv x - 1) +
        (x ^ 2 * Real.exp 1 * deriv (deriv gammaRoot) x) / x)
      atTop (𝓝 ((1 - 1) + 0)) :=
    (tendsto_scaledGammaRootDeriv_atTop.sub tendsto_const_nhds).add
      (hterm2.div_atTop tendsto_id)
  simp only [sub_self, add_zero] at hsum'
  refine hsum'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hd : HasDerivAt factorialRootDiffCoeff
      ((scaledGammaRootDeriv x - 1) + x * (Real.exp 1 * deriv (deriv gammaRoot) x)) x := by
    have h1 := ((hasDerivAt_scaledGammaRootDeriv hx).sub_const 1).mul (hasDerivAt_id x)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
      (factorialRootDiffCoeff_def _).symm)).congr_deriv ?_
    simp only [id]; ring
  rw [hd.deriv]
  field_simp [hx.ne']

/-! ### Discrete properties and asymptotics of `factorialRootDiff` -/

/-- For every `x ≥ 1`, `1 < scaledGammaRootDeriv x`. -/
theorem one_lt_scaledGammaRootDeriv {x : ℝ} (hx : 1 ≤ x) :
    1 < scaledGammaRootDeriv x := by
  have hlt : scaledGammaRootDeriv (x + 1) < scaledGammaRootDeriv x :=
    strictAntiOn_scaledGammaRootDeriv_Ici_one hx (by linarith : (1 : ℝ) ≤ x + 1) (by linarith)
  have hle : 1 ≤ scaledGammaRootDeriv (x + 1) := by
    refine le_of_tendsto tendsto_scaledGammaRootDeriv_atTop ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact strictAntiOn_scaledGammaRootDeriv_Ici_one.antitoneOn
      (by linarith : (1 : ℝ) ≤ x + 1) (by linarith : (1 : ℝ) ≤ y) hy
  exact hle.trans_lt hlt

private theorem scaledGammaRootDeriv_bounds_factorialRootDiff {n : ℕ} (hn : 1 ≤ n) :
    scaledGammaRootDeriv ((n : ℝ) + 1) < factorialRootDiff n ∧
      factorialRootDiff n < scaledGammaRootDeriv (n : ℝ) := by
  let F : ℝ → ℝ := fun x ↦ Real.exp 1 * gammaRoot x
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hab : (n : ℝ) < (n : ℝ) + 1 := by linarith
  have hcont : ContinuousOn F (Icc (n : ℝ) ((n : ℝ) + 1)) :=
    continuousOn_const.mul (continuousOn_gammaRoot_Ioi.mono fun x hx ↦
      mem_Ioi.mpr (lt_of_lt_of_le hn_pos hx.1))
  have hderiv : ∀ x ∈ Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt F (scaledGammaRootDeriv x) x :=
    fun x hx ↦ by
      rw [scaledGammaRootDeriv_def]
      simpa [F, deriv_gammaRoot (hn_pos.trans hx.1)] using
        (hasDerivAt_gammaRoot (hn_pos.trans hx.1)).const_mul (Real.exp 1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F scaledGammaRootDeriv hab hcont hderiv
  have hdiff_eq : (F ((n : ℝ) + 1) - F (n : ℝ)) / (((n : ℝ) + 1) - (n : ℝ)) =
      factorialRootDiff n := by
    have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring, div_one]
    dsimp only [F]
    rw [hcast, exp_mul_gammaRoot_natCast (by omega : 1 ≤ n + 1),
      exp_mul_gammaRoot_natCast hn, ← factorialRootDiff_def]
  rw [hdiff_eq] at hslope
  have hlo : scaledGammaRootDeriv ((n : ℝ) + 1) < scaledGammaRootDeriv c :=
    strictAntiOn_scaledGammaRootDeriv_Ici_one (by linarith [hc.1] : (1 : ℝ) ≤ c)
      (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) hc.2
  have hhi : scaledGammaRootDeriv c < scaledGammaRootDeriv (n : ℝ) :=
    strictAntiOn_scaledGammaRootDeriv_Ici_one hn1_le (by linarith [hc.1] : (1 : ℝ) ≤ c) hc.1
  rw [hslope] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- As `n → ∞`, `factorialRootDiff n = e ((n + 1)!)^{1/(n + 1)} - e (n!)^{1/n}` converges to `1`. -/
theorem tendsto_factorialRootDiff_atTop :
    Tendsto factorialRootDiff atTop (𝓝 1) := by
  have hhi : Tendsto (fun n : ℕ ↦ scaledGammaRootDeriv (n : ℝ)) atTop (𝓝 1) :=
    tendsto_scaledGammaRootDeriv_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ ↦ scaledGammaRootDeriv ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_scaledGammaRootDeriv_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (scaledGammaRootDeriv_bounds_factorialRootDiff hn).1.le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (scaledGammaRootDeriv_bounds_factorialRootDiff hn).2.le

/-- Numerical upper bound on the initial difference: `factorialRootDiff 1 < 1.15`. -/
theorem factorialRootDiff_one_lt :
    factorialRootDiff 1 < 1.15 := by
  have hf2 : factorialRoot 2 = Real.sqrt 2 := by
    rw [factorialRoot_def]
    norm_num [← Real.sqrt_eq_rpow]
  have hs1 : factorialRootDiff 1 = Real.exp 1 * (Real.sqrt 2 - 1) := by
    rw [factorialRootDiff_def, show 1 + 1 = 2 by rfl, scaledFactorialRoot_def,
      scaledFactorialRoot_one, hf2]
    ring
  have hsqrt2 : Real.sqrt 2 < 14143 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hexp : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  rw [hs1]
  have hpos1 : 0 < Real.sqrt 2 - 1 := by linarith
  have hprod : Real.exp 1 * (Real.sqrt 2 - 1) < (27183 / 10000) * (14143 / 10000 - 1) :=
    mul_lt_mul'' hexp (by linarith) (Real.exp_pos 1).le hpos1.le
  norm_num at hprod
  linarith

/-- The sequence `factorialRootDiff` is strictly decreasing on `{n : ℕ | 1 ≤ n}`. -/
theorem strictAntiOn_factorialRootDiff :
    StrictAntiOn factorialRootDiff (Set.Ici 1) := by
  have hstep {k : ℕ} (hk : 1 ≤ k) : factorialRootDiff (k + 1) < factorialRootDiff k := by
    have h1 := (scaledGammaRootDeriv_bounds_factorialRootDiff (by omega : 1 ≤ k + 1)).2
    have h2 := (scaledGammaRootDeriv_bounds_factorialRootDiff hk).1
    rw [Nat.cast_add, Nat.cast_one] at h1
    exact h1.trans h2
  intro m hm n hn hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hmn hn
  induction d with
  | zero =>
    simpa using hstep hm
  | succ d ih =>
    have hnext : factorialRootDiff (m + (d + 1) + 1) < factorialRootDiff (m + d + 1) := by
      simpa [add_assoc] using hstep (by omega : 1 ≤ m + d + 1)
    exact hnext.trans ih

/-- Every term `factorialRootDiff n` (`n ≥ 1`) strictly exceeds `1`. -/
theorem one_lt_factorialRootDiff {n : ℕ} (hn : 1 ≤ n) :
    1 < factorialRootDiff n :=
  (one_lt_scaledGammaRootDeriv (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1))
    |>.trans (scaledGammaRootDeriv_bounds_factorialRootDiff hn).1

/-- Two-sided asymptotic-coefficient bounds on `factorialRootDiff n` for all `n ≥ 1`. -/
theorem factorialRootDiff_bounds_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    1 + factorialRootDiffCoeff ((n : ℝ) + 1) / ((n : ℝ) + 1) < factorialRootDiff n ∧
      factorialRootDiff n < 1 + factorialRootDiffCoeff (n : ℝ) / (n : ℝ) := by
  obtain ⟨hlo, hhi⟩ := scaledGammaRootDeriv_bounds_factorialRootDiff hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [scaledGammaRootDeriv_eq_one_add_div hn1_ne] at hlo
  rw [scaledGammaRootDeriv_eq_one_add_div hn_ne] at hhi
  exact ⟨hlo, hhi⟩

/-- Two-sided asymptotic-coefficient bounds on `factorialRootDiff n` for `n ≥ 18`. -/
theorem factorialRootDiff_bounds_of_eighteen_le {n : ℕ} (hn : 18 ≤ n) :
    1 + factorialRootDiffCoeff ((n : ℝ) + 1) / ((n : ℝ) + 1) < factorialRootDiff n ∧
      factorialRootDiff n < 1 + factorialRootDiffCoeff (n : ℝ) / (n : ℝ) :=
  factorialRootDiff_bounds_of_one_le (by omega)

/-- Along the natural numbers, `a_S(n)` converges to `1 / 2` as `n → ∞`. -/
theorem tendsto_factorialRootDiffCoeff_natCast_atTop :
    Tendsto (fun n : ℕ ↦ factorialRootDiffCoeff (n : ℝ)) atTop (𝓝 (1 / 2)) :=
  tendsto_factorialRootDiffCoeff_Ioi_atTop.comp tendsto_natCast_atTop_atTop

/-- Bundled statement of the four main properties of the scaled factorial-root differences
`S_n = factorialRootDiff n`:
(a) `lim_{n → ∞} S_n = 1`;
(b) `1.15 > S_1 > S_2 > ⋯ > 1`;
(c) `1 + a_S(n + 1) / (n + 1) < S_n < 1 + a_S(n) / n` for all `n ≥ 18`;
(d) `lim_{n → ∞} a_S(n) = 1 / 2`. -/
theorem factorialRootDiff_main_properties :
    Tendsto factorialRootDiff atTop (𝓝 1) ∧
      (factorialRootDiff 1 < 1.15 ∧
        StrictAntiOn factorialRootDiff (Set.Ici 1) ∧
        ∀ n : ℕ, 1 ≤ n → 1 < factorialRootDiff n) ∧
      (∀ n : ℕ, 18 ≤ n →
        1 + factorialRootDiffCoeff ((n : ℝ) + 1) / ((n : ℝ) + 1) < factorialRootDiff n ∧
          factorialRootDiff n < 1 + factorialRootDiffCoeff (n : ℝ) / (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ factorialRootDiffCoeff (n : ℝ)) atTop (𝓝 (1 / 2)) :=
  ⟨tendsto_factorialRootDiff_atTop,
    ⟨factorialRootDiff_one_lt, strictAntiOn_factorialRootDiff, fun _ hn ↦
      one_lt_factorialRootDiff hn⟩,
    fun _ hn ↦ factorialRootDiff_bounds_of_eighteen_le hn,
    tendsto_factorialRootDiffCoeff_natCast_atTop⟩

end Papers.arxiv_2106_02002
