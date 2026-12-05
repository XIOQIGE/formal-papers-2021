module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, Elizabeth Crosson, "Spectral
   Analysis of Product Formulas for Quantum Simulation", arXiv:2102.12655,
   https://arxiv.org/abs/2102.12655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12655.Adiabatic
public import Papers.arxiv_2102_12655.MatrixLog
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Digital Adiabatic Simulation (Proposition 1, Appendix F, and Corollary 3)

This module proves the Appendix F special-function bounds, smoothness and derivative estimates for
the Digital Adiabatic Simulation (DAS) effective Hamiltonian `dasEffectiveHamiltonian`, Proposition
1 (Trotter error bounds in DAS via the adiabatic theorem on `H(s)` and `H̃(s)`), and the analysis
of Corollary 3 (including the formal proof that the hypothesis `(8 C₀ + 12 D) D ≤ 3 C₁` forces
`H_i = H_f` and that `T_c = 2 M D / (3 C₁)` exceeds the step-size bound `M / 4`, together with the
exact AM-GM minimization of the surrogate objective and a repaired valid-regime optimization) from
Changhao Yi and Elizabeth Crosson, *Spectral Analysis of Product Formulas for Quantum Simulation*
(`arXiv:2102.12655`), unconditionally under standard Lean axioms.

## Main results

* `dasF0`, `dasF1`, `dasF2`, `dasF2Integral`, `dasF0_le`, `dasF1_le`, `dasF2_le`,
  `dasF2Integral_le`, `dasF2_lt_dasF2Integral`: Appendix F special functions (`main.tex:663-670`),
  their bounds on `[0, 1/2]`, and the strict separation `dasF2 x < dasF2Integral x` on `(0, 1/2]`.
* `dasEffectiveHamiltonian_props_and_derivs`: endpoints, Hermiticity, `C²`-smoothness, and
  explicit bounds `‖H̃'(s)‖ ≤ (7/4) D` and `‖H̃''(s)‖ ≤ (7/4) t C₁ + 17 t D²` under
  `(C₀ + 3D/2) t < 1/4`.
* `das_trotter_error_adiabatic_bound`, `das_trotter_error_explicit`: Proposition 1
  (`main.tex:334-354`, Appendix F `main.tex:651-718`), proving
  `ε_tro ≤ (1 + c₁) 𝒢(T, H) + (1 + c₂) 𝒢(T, H̃)` and
  `ε_tro = O(D² / (T λ³)) + O(C₁² T / (M² λ³))`.
* `coro_aqc_hyp_implies_eq`, `coro_aqc_optimalTime_violates_step_bound`,
  `coro_aqc_surrogate_minimization`, `coro_aqc_valid_regime_optimal`: Corollary 3 analysis,
  disproof of the vacuous regime hypothesis (`main.tex:402, 723`), exact AM-GM surrogate minimum
  (`main.tex:404, 408`), and repaired valid-regime scaling.
-/

public section

namespace Papers.arxiv_2102_12655

open scoped Matrix Matrix.Norms.L2Operator ContDiff

section AppendixFSpecialFunctions

/-- Special function `ℱ₀(x) = 1 / (1 - x) = ∑_{j=0}^∞ x^j` from Appendix F (`main.tex:663`). -/
noncomputable def dasF0 (x : ℝ) : ℝ := (1 - x)⁻¹

/-- Special function `ℱ₁(x) = -ln(1 - x) / x` (with `ℱ₁(0) = 1`) from Appendix F
(`main.tex:664`). -/
noncomputable def dasF1 (x : ℝ) : ℝ := if x = 0 then 1 else -Real.log (1 - x) / x

/-- Power-series form `ℱ₂(x) = ∑_{j=2}^∞ x^j / j²` from Appendix F (`main.tex:665`). -/
noncomputable def dasF2 (x : ℝ) : ℝ := ∑' j : ℕ, if j < 2 then 0 else x ^ j / (j : ℝ) ^ 2

/-- Integral form `∫_0^x (-ln(1 - u)) du` from Appendix F (`main.tex:665`). -/
noncomputable def dasF2Integral (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, -Real.log (1 - u)

/-- Geometric series identity `∑_{j=0}^∞ x^j = ℱ₀(x)` on `[0, 1)`. -/
theorem dasF0_hasSum {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun j : ℕ => x ^ j) (dasF0 x) :=
  hasSum_geometric_of_lt_one hx0 hx1

/-- Appendix F bound `ℱ₀(x) ≤ 1 + 2 x` for `0 ≤ x ≤ 1 / 2` (`main.tex:669`). -/
theorem dasF0_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : dasF0 x ≤ 1 + 2 * x := by
  unfold dasF0
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- Appendix F bound `ℱ₁(x) ≤ 1 + x` for `0 ≤ x ≤ 1 / 2` (`main.tex:669`). -/
theorem dasF1_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : dasF1 x ≤ 1 + x := by
  by_cases h0 : x = 0
  · subst h0; simp [dasF1]
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    unfold dasF1
    simp only [h0, ↓reduceIte]
    rw [div_le_iff₀ hxpos]
    set g : ℝ → ℝ := fun u => (1 - u) * Real.exp (u + u ^ 2)
    have hg_deriv : ∀ u : ℝ,
        HasDerivAt g (u * (1 - 2 * u) * Real.exp (u + u ^ 2)) u := by
      intro u
      have h1 := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv
        (show (0 : ℝ) - 1 = -1 by ring)
      have h2 := ((hasDerivAt_id u).add (hasDerivAt_pow 2 u)).congr_deriv
        (show (1 : ℝ) + ((2 : ℕ) : ℝ) * u ^ (2 - 1) = 1 + 2 * u by norm_num)
      have h3 := h1.mul h2.exp
      exact (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        dsimp only [g, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, id_eq])).congr_deriv (by
        dsimp only [Pi.sub_apply, Pi.add_apply, id_eq]
        ring)
    have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
        (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      rw [interior_Icc] at hu
      rw [(hg_deriv u).deriv]
      have h1 : 0 ≤ u * (1 - 2 * u) := mul_nonneg hu.1.le (by linarith [hu.2])
      exact mul_nonneg h1 (Real.exp_pos _).le
    have hgx : 1 ≤ g x := by
      have h0_eq : g 0 = 1 := by simp [g]
      rw [← h0_eq]
      exact hg_mono ⟨le_refl 0, by norm_num⟩ ⟨hx0, hx⟩ hx0
    have hlog_ge : 0 ≤ Real.log (g x) := Real.log_nonneg hgx
    have hlog_eq : Real.log (g x) = Real.log (1 - x) + (x + x ^ 2) := by
      dsimp only [g]
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    linarith

private lemma dasF2_le_sharp {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    dasF2 x ≤ x ^ 2 / 4 + (2 / 9 : ℝ) * x ^ 3 := by
  unfold dasF2
  have hx1 : x < 1 := by linarith
  have hgeom_sum : HasSum (fun n : ℕ => x ^ (n + 3) / 9) (x ^ 3 / 9 / (1 - x)) := by
    have h1 := ((hasSum_geometric_of_lt_one hx0 hx1).mul_left (x ^ 3 / 9))
    convert h1 using 1
    · ext n; rw [pow_add]; ring
    · rw [div_eq_mul_inv]
  have hdom : HasSum (fun j : ℕ => if j < 2 then (0 : ℝ) else
      if j = 2 then x ^ 2 / 4 else x ^ j / 9) (x ^ 2 / 4 + x ^ 3 / 9 / (1 - x)) := by
    have hshift : HasSum (fun j : ℕ => if j < 3 then (0 : ℝ) else x ^ j / 9)
        (x ^ 3 / 9 / (1 - x)) := by
      rw [← hasSum_nat_add_iff' 3]
      have h0 : ∑ i ∈ Finset.range 3, (if i < 3 then (0 : ℝ) else x ^ i / 9) = 0 := by
        simp [Finset.sum_range_succ]
      rw [h0, sub_zero]
      convert hgeom_sum using 1
      ext n
      have hnot : ¬(n + 3 < 3) := by omega
      simp [hnot]
    have hpt2 : HasSum (fun j : ℕ => if j = 2 then x ^ 2 / 4 else (0 : ℝ)) (x ^ 2 / 4) :=
      hasSum_ite_eq 2 (x ^ 2 / 4)
    have hadd := hpt2.add hshift
    convert hadd using 1
    ext j
    by_cases hlt2 : j < 2
    · have hne2 : j ≠ 2 := by omega
      have hlt3 : j < 3 := by omega
      simp [hlt2, hne2, hlt3]
    · by_cases heq2 : j = 2
      · subst heq2; simp
      · have hnot3 : ¬(j < 3) := by omega
        simp [hlt2, heq2, hnot3]
  have hterm : ∀ j : ℕ, (if j < 2 then (0 : ℝ) else x ^ j / (j : ℝ) ^ 2) ≤
      (if j < 2 then (0 : ℝ) else if j = 2 then x ^ 2 / 4 else x ^ j / 9) := by
    intro j
    by_cases hlt2 : j < 2
    · simp [hlt2]
    · by_cases heq2 : j = 2
      · subst heq2; norm_num
      · have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 3 ≤ j by omega)
        simp only [hlt2, heq2, ↓reduceIte]
        exact div_le_div_of_nonneg_left (pow_nonneg hx0 j) (by norm_num) (by nlinarith)
  have hnonneg : ∀ j : ℕ, 0 ≤ if j < 2 then (0 : ℝ) else x ^ j / (j : ℝ) ^ 2 := by
    intro j; split_ifs <;> positivity
  have hs_f2 : Summable (fun j : ℕ => if j < 2 then (0 : ℝ) else x ^ j / (j : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le hnonneg hterm hdom.summable
  have htsum := (Summable.tsum_le_tsum hterm hs_f2 hdom.summable).trans_eq hdom.tsum_eq
  have h1x : 1 / 2 ≤ 1 - x := by linarith
  have htail : x ^ 3 / 9 / (1 - x) ≤ (2 / 9 : ℝ) * x ^ 3 := by
    calc
      x ^ 3 / 9 / (1 - x) ≤ x ^ 3 / 9 / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h1x
      _ = (2 / 9 : ℝ) * x ^ 3 := by ring
  linarith

/-- Appendix F bound `ℱ₂(x) ≤ (x² / 2) * (1 + x)` for `0 ≤ x ≤ 1 / 2` (`main.tex:669`). -/
theorem dasF2_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    dasF2 x ≤ x ^ 2 / 2 * (1 + x) := by
  have hsharp := dasF2_le_sharp hx0 hx
  have hpow3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have hpow2 : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

/-- Witness for Formalization Note 3 (`main.tex:665`): on `(0, 1 / 2]`, the power series
`dasF2 x = ∑_{j=2}^∞ x^j / j²` is strictly smaller than `dasF2Integral x = ∫_0^x (-ln(1 - u)) du`,
so the equality written on `main.tex:665` does not hold, while both satisfy `≤ (x² / 2)(1 + x)`. -/
theorem dasF2_lt_dasF2Integral {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    dasF2 x < dasF2Integral x := by
  have hupper := dasF2_le_sharp hx0.le hx
  have hlower : x ^ 2 / 2 ≤ dasF2Integral x := by
    unfold dasF2Integral
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) x, u ≤ -Real.log (1 - u) := by
      intro u hu
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 - u by linarith [hu.2])
      linarith
    have hcont_r : ContinuousOn (fun u : ℝ => -Real.log (1 - u)) (Set.Icc 0 x) := by
      intro u hu
      have hne : 1 - u ≠ 0 := by linarith [hu.2]
      exact ((Real.continuousAt_log hne).comp
        ((continuous_const.sub continuous_id).continuousAt)).neg.continuousWithinAt
    have hint_l : IntervalIntegrable (fun u : ℝ => u) MeasureTheory.volume 0 x :=
      continuous_id.intervalIntegrable 0 x
    have hint_r : IntervalIntegrable (fun u : ℝ => -Real.log (1 - u)) MeasureTheory.volume 0 x :=
      hcont_r.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hx0.le
    have hmono := intervalIntegral.integral_mono_on hx0.le hint_l hint_r hpt
    have heval : ∫ u in (0 : ℝ)..x, u = x ^ 2 / 2 := by
      rw [integral_id]; ring
    linarith
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx3_le : x ^ 3 ≤ x ^ 2 / 2 := by nlinarith
  linarith

/-- Appendix F integral-form bound `∫_0^x (-ln(1 - u)) du ≤ (x² / 2) * (1 + x)` for
`0 ≤ x ≤ 1 / 2` (`main.tex:669`). -/
theorem dasF2Integral_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    dasF2Integral x ≤ x ^ 2 / 2 * (1 + x) := by
  unfold dasF2Integral
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) x, -Real.log (1 - u) ≤ u + u ^ 2 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have h1 := dasF1_le hu.1 (hu.2.trans hx)
      unfold dasF1 at h1
      simp only [hu0, ↓reduceIte] at h1
      rw [div_le_iff₀ hupos] at h1
      linarith
  have hcont_l : ContinuousOn (fun u : ℝ => -Real.log (1 - u)) (Set.Icc 0 x) := by
    intro u hu
    have hne : 1 - u ≠ 0 := by linarith [hu.2]
    exact ((Real.continuousAt_log hne).comp
      ((continuous_const.sub continuous_id).continuousAt)).neg.continuousWithinAt
  have hint_l : IntervalIntegrable (fun u : ℝ => -Real.log (1 - u)) MeasureTheory.volume 0 x :=
    hcont_l.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hx0
  have hint_r : IntervalIntegrable (fun u : ℝ => u + u ^ 2) MeasureTheory.volume 0 x :=
    (continuous_id.add (continuous_pow 2)).intervalIntegrable 0 x
  have hle := intervalIntegral.integral_mono_on hx0 hint_l hint_r hpt
  have heval : ∫ u in (0 : ℝ)..x, (u + u ^ 2) = x ^ 2 / 2 + x ^ 3 / 3 := by
    rw [intervalIntegral.integral_add (continuous_id'.intervalIntegrable 0 x)
      ((continuous_pow 2).intervalIntegrable 0 x), integral_id, integral_pow]
    norm_num
  have hpow3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  linarith

end AppendixFSpecialFunctions

section DASEffectiveHamiltonian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable local instance instL2OpNormedAlgebraRealDAS :
    NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

private noncomputable local instance instL2OpNormedAlgebraRatDAS :
    NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  TauCeti.normedAlgebraRatOfReal

private noncomputable local instance instL2OpEndNormedAlgebraRatDAS :
    NormedAlgebra ℚ (Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) :=
  TauCeti.normedAlgebraRatOfReal

/-- Sharper lower bound for `oneSubExpNegDivSelf ℝ A`: when `‖A‖ ≤ 2 / 3`,
`‖oneSubExpNegDivSelf ℝ A Y - Y‖ ≤ (3 / 7) * ‖Y‖` and
`(4 / 7) * ‖Y‖ ≤ ‖oneSubExpNegDivSelf ℝ A Y‖`. -/
theorem norm_oneSubExpNegDivSelf_lower_bound {A : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ}
    (hA : ‖A‖ ≤ 2 / 3) (Y : Matrix ι ι ℂ) :
    (4 / 7 : ℝ) * ‖Y‖ ≤ ‖oneSubExpNegDivSelf ℝ A Y‖ := by
  have hsum := (summable_oneSubExpNegDivSelf (𝕂 := ℝ) A).hasSum
  rw [← oneSubExpNegDivSelf_eq_tsum] at hsum
  let evY : (Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) →L[ℝ] Matrix ι ι ℂ :=
    ContinuousLinearMap.apply ℝ (Matrix ι ι ℂ) Y
  have hsumY := hsum.map evY evY.continuous
  have hshift := (hasSum_nat_add_iff' 1).mpr hsumY
  have h0 : (evY ∘ fun n : ℕ => (((n + 1).factorial : ℝ)⁻¹) • (-A) ^ n) 0 = Y := by
    simp [evY]
  simp only [Finset.sum_range_one, h0] at hshift
  have hfac_ge : ∀ k : ℕ, 2 * 3 ^ k ≤ (k + 2).factorial := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.factorial_succ, pow_succ]
      have h3 : 3 ≤ m + 3 := by omega
      nlinarith
  have hpow_bound : ∀ (k : ℕ) (Z : Matrix ι ι ℂ), ‖((-A) ^ k) Z‖ ≤ (2 / 3 : ℝ) ^ k * ‖Z‖ := by
    intro k
    induction k with
    | zero => intro Z; simp
    | succ m ih =>
      intro Z
      have hstep : ((-A) ^ (m + 1)) Z = (-A) (((-A) ^ m) Z) := by rw [pow_succ']; rfl
      rw [hstep, pow_succ']
      calc
        ‖(-A) (((-A) ^ m) Z)‖ ≤ ‖-A‖ * ‖((-A) ^ m) Z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ m * ‖Z‖) := by
            rw [norm_neg]
            exact mul_le_mul hA (ih Z) (norm_nonneg _) (by norm_num)
        _ = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ m * ‖Z‖ := by ring
  have hgeom : HasSum (fun k : ℕ => (1 / 3 : ℝ) * (2 / 9 : ℝ) ^ k * ‖Y‖) ((3 / 7 : ℝ) * ‖Y‖) := by
    have h1 := ((hasSum_geometric_of_lt_one (r := (2 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 3 : ℝ)).mul_right ‖Y‖
    convert h1 using 1
    norm_num
  have hterm : ∀ k : ℕ,
      ‖(evY ∘ fun n : ℕ => (((n + 1).factorial : ℝ)⁻¹) • (-A) ^ n) (k + 1)‖ ≤
        (1 / 3 : ℝ) * (2 / 9 : ℝ) ^ k * ‖Y‖ := by
    intro k
    change ‖(((k + 2).factorial : ℝ)⁻¹) • (((-A) ^ (k + 1)) Y)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hfac : ((k + 2).factorial : ℝ)⁻¹ ≤ (2 * 3 ^ k : ℝ)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast hfac_ge k
    have hnorm : ‖((-A) ^ (k + 1)) Y‖ ≤ (2 / 3 : ℝ) ^ (k + 1) * ‖Y‖ := hpow_bound (k + 1) Y
    calc
      ((k + 2).factorial : ℝ)⁻¹ * ‖((-A) ^ (k + 1)) Y‖
          ≤ (2 * 3 ^ k : ℝ)⁻¹ * ((2 / 3 : ℝ) ^ (k + 1) * ‖Y‖) :=
            mul_le_mul hfac hnorm (norm_nonneg _) (by positivity)
      _ = (1 / 3 : ℝ) * (2 / 9 : ℝ) ^ k * ‖Y‖ := by
            rw [pow_succ', div_pow, div_pow, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
            field_simp
            rw [mul_comm 2 k, pow_mul]
            ring
  have hdiff_le : ‖oneSubExpNegDivSelf ℝ A Y - Y‖ ≤ (3 / 7 : ℝ) * ‖Y‖ := by
    have hnorm_le := norm_tsum_le_tsum_norm hshift.summable.norm
    rw [hshift.tsum_eq] at hnorm_le
    exact hnorm_le.trans
      ((Summable.tsum_le_tsum hterm hshift.summable.norm hgeom.summable).trans_eq hgeom.tsum_eq)
  have htri : ‖Y‖ ≤ ‖oneSubExpNegDivSelf ℝ A Y‖ + ‖oneSubExpNegDivSelf ℝ A Y - Y‖ := by
    have h1 : Y = oneSubExpNegDivSelf ℝ A Y - (oneSubExpNegDivSelf ℝ A Y - Y) := by abel
    conv_lhs => rw [h1]
    exact norm_sub_le _ _
  linarith

/-- Lipschitz bound on `oneSubExpNegDivSelf ℝ` over the closed ball `‖A‖, ‖B‖ ≤ 2 / 3`:
`‖oneSubExpNegDivSelf ℝ A - oneSubExpNegDivSelf ℝ B‖ ≤ (3 / 2) * ‖A - B‖`. -/
theorem norm_oneSubExpNegDivSelf_sub_le {A B : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ}
    (hA : ‖A‖ ≤ 2 / 3) (hB : ‖B‖ ≤ 2 / 3) :
    ‖oneSubExpNegDivSelf ℝ A - oneSubExpNegDivSelf ℝ B‖ ≤ (3 / 2 : ℝ) * ‖A - B‖ := by
  have hsumA := (summable_oneSubExpNegDivSelf (𝕂 := ℝ) A).hasSum
  have hsumB := (summable_oneSubExpNegDivSelf (𝕂 := ℝ) B).hasSum
  rw [← oneSubExpNegDivSelf_eq_tsum] at hsumA hsumB
  have hsub := hsumA.sub hsumB
  have hpow_diff : ∀ n : ℕ, ‖(-A) ^ n - (-B) ^ n‖ ≤
      (n : ℝ) * (2 / 3 : ℝ) ^ (n - 1) * ‖A - B‖ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hid : (-A) ^ (k + 1) - (-B) ^ (k + 1) =
          (-A - -B) * (-A) ^ k + (-B) * ((-A) ^ k - (-B) ^ k) := by
        rw [pow_succ', pow_succ']
        noncomm_ring
      rw [hid]
      have hAk : ‖(-A) ^ k‖ ≤ (2 / 3 : ℝ) ^ k := by
        cases k with
        | zero =>
          exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Matrix ι ι ℂ)
        | succ m =>
          have h1 := norm_pow_le' (-A) (Nat.succ_pos m)
          rw [norm_neg] at h1
          exact h1.trans (pow_le_pow_left₀ (norm_nonneg A) hA _)
      have hsub_neg : ‖-A - -B‖ = ‖A - B‖ := by
        rw [show -A - -B = -(A - B) by abel, norm_neg]
      have hpart1 : ‖(-A - -B) * (-A) ^ k‖ ≤ (2 / 3 : ℝ) ^ k * ‖A - B‖ := by
        calc
          ‖(-A - -B) * (-A) ^ k‖ ≤ ‖-A - -B‖ * ‖(-A) ^ k‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖A - B‖ * (2 / 3 : ℝ) ^ k := by
              rw [hsub_neg]
              exact mul_le_mul_of_nonneg_left hAk (norm_nonneg _)
          _ = (2 / 3 : ℝ) ^ k * ‖A - B‖ := mul_comm _ _
      have hpart2 : ‖(-B) * ((-A) ^ k - (-B) ^ k)‖ ≤ (k : ℝ) * (2 / 3 : ℝ) ^ k * ‖A - B‖ := by
        cases k with
        | zero => simp
        | succ m =>
          have hm : m + 1 - 1 = m := rfl
          rw [hm] at ih
          calc
            ‖(-B) * ((-A) ^ (m + 1) - (-B) ^ (m + 1))‖
                ≤ ‖-B‖ * ‖(-A) ^ (m + 1) - (-B) ^ (m + 1)‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (2 / 3 : ℝ) * (((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ m * ‖A - B‖) := by
                rw [norm_neg]
                exact mul_le_mul hB ih (norm_nonneg _) (by norm_num)
            _ = ((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (m + 1) * ‖A - B‖ := by
                rw [pow_succ']; ring
      have hsimp : (k + 1 - 1 : ℕ) = k := Nat.add_sub_cancel k 1
      rw [hsimp]
      calc
        ‖(-A - -B) * (-A) ^ k + (-B) * ((-A) ^ k - (-B) ^ k)‖
            ≤ ‖(-A - -B) * (-A) ^ k‖ + ‖(-B) * ((-A) ^ k - (-B) ^ k)‖ := norm_add_le _ _
        _ ≤ (2 / 3 : ℝ) ^ k * ‖A - B‖ + (k : ℝ) * (2 / 3 : ℝ) ^ k * ‖A - B‖ :=
            add_le_add hpart1 hpart2
        _ = ((k + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ k * ‖A - B‖ := by push_cast; ring
  have hfac_pow : ∀ k : ℕ, 2 ^ k ≤ (k + 1).factorial := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.factorial_succ, pow_succ]
      have h2 : 2 ≤ m + 2 := by omega
      nlinarith
  have hgeom : HasSum (fun n : ℕ => if n = 0 then (0 : ℝ) else (1 / 3 : ℝ) ^ (n - 1) * ‖A - B‖)
      ((3 / 2 : ℝ) * ‖A - B‖) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel]
    have h1 := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_right
      ‖A - B‖
    convert h1 using 1
    norm_num
  have hterm : ∀ n : ℕ,
      ‖(((n + 1).factorial : ℝ)⁻¹) • (-A) ^ n - (((n + 1).factorial : ℝ)⁻¹) • (-B) ^ n‖ ≤
        if n = 0 then 0 else (1 / 3 : ℝ) ^ (n - 1) * ‖A - B‖ := by
    intro n
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hratio : ((k + 1 : ℕ) : ℝ) / ((k + 2).factorial : ℝ) ≤ (2 ^ k : ℝ)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : ((k + 1 : ℕ) : ℝ) * (k + 1).factorial ≤ (k + 2).factorial := by
          have : (k + 1) * (k + 1).factorial ≤ (k + 2) * (k + 1).factorial :=
            Nat.mul_le_mul_right _ (by omega)
          rw [← Nat.factorial_succ] at this
          exact_mod_cast this
        have h2 : (2 ^ k : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast hfac_pow k
        calc
          ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) * (2 ^ k : ℝ)⁻¹ := by
            rw [mul_assoc, le_mul_iff_one_le_right (by positivity), ← div_eq_mul_inv,
              one_le_div (by positivity)]
            exact h2
          _ ≤ (2 ^ k : ℝ)⁻¹ * ((k + 2).factorial : ℝ) := by
            rw [mul_comm (2 ^ k : ℝ)⁻¹]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
      calc
        ((k + 2).factorial : ℝ)⁻¹ * ‖(-A) ^ (k + 1) - (-B) ^ (k + 1)‖
            ≤ ((k + 2).factorial : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ k * ‖A - B‖) :=
              mul_le_mul_of_nonneg_left (hpow_diff (k + 1)) (by positivity)
        _ = (((k + 1 : ℕ) : ℝ) / ((k + 2).factorial : ℝ)) * (2 / 3 : ℝ) ^ k * ‖A - B‖ := by ring
        _ ≤ (2 ^ k : ℝ)⁻¹ * (2 / 3 : ℝ) ^ k * ‖A - B‖ := by gcongr
        _ = (1 / 3 : ℝ) ^ k * ‖A - B‖ := by
              rw [div_pow, div_pow, one_pow]
              field_simp
  have hnorm_le := norm_tsum_le_tsum_norm hsub.summable.norm
  rw [hsub.tsum_eq] at hnorm_le
  exact hnorm_le.trans
    ((Summable.tsum_le_tsum hterm hsub.summable.norm hgeom.summable).trans_eq hgeom.tsum_eq)

/-- Unitary evolution deviation bound: for Hermitian `A` and any `τ : ℝ`,
`‖exactEvolution A τ - 1‖ ≤ |τ| * ‖A‖`. -/
theorem norm_exactEvolution_sub_one_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (τ : ℝ) :
    ‖exactEvolution A τ - 1‖ ≤ |τ| * ‖A‖ := by
  have hint : IntervalIntegrable (fun u : ℝ => (-Complex.I • A) * exactEvolution A u)
      MeasureTheory.volume 0 τ :=
    (continuous_const.mul (continuous_exactEvolution A)).intervalIntegrable 0 τ
  have hftc : ∫ u in (0 : ℝ)..τ, (-Complex.I • A) * exactEvolution A u =
      exactEvolution A τ - 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_exactEvolution A u) hint
    simpa [exactEvolution_zero] using h
  rw [← hftc]
  have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) τ, ‖(-Complex.I • A) * exactEvolution A u‖ ≤ ‖A‖ := by
    intro u _
    rw [norm_mul_unitary (exactEvolution_mem_unitaryGroup hA u) _, norm_smul, norm_neg,
      Complex.norm_I, one_mul]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [mul_comm]
  simpa [Real.norm_eq_abs] using hle

/-- Step-norm bound for `trotterAdiabaticStep`: under `0 < t`, `s ∈ [0, 1]`, and
`(‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * t < 1 / 4`, we have `‖U^t(s) - 1‖ < 1 / 4`. -/
theorem norm_trotterAdiabaticStep_sub_one_lt {H_i H_f : Matrix ι ι ℂ}
    (hHi : H_i.IsHermitian) (hHf : H_f.IsHermitian) {t s : ℝ}
    (ht : 0 < t) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hsmall : (‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * t < 1 / 4) :
    ‖trotterAdiabaticStep H_i H_f t s - 1‖ < 1 / 4 := by
  rw [trotterAdiabaticStep_eq]
  have hsplit : exactEvolution H_i ((1 - s) * t) * exactEvolution H_f (s * t) - 1 =
      (exactEvolution H_i ((1 - s) * t) - 1) * exactEvolution H_f (s * t) +
      (exactEvolution H_f (s * t) - 1) := by
    simp only [sub_mul, Matrix.one_mul]; abel
  have hHf_le : ‖H_f‖ ≤ ‖H_i‖ + ‖H_i - H_f‖ := by
    have h1 : H_f = H_i - (H_i - H_f) := by abel
    conv_lhs => rw [h1]
    exact norm_sub_le _ _
  have h1 : ‖(exactEvolution H_i ((1 - s) * t) - 1) * exactEvolution H_f (s * t)‖ ≤
      (1 - s) * t * ‖H_i‖ := by
    rw [norm_mul_unitary (exactEvolution_mem_unitaryGroup hHf (s * t)) _]
    have h := norm_exactEvolution_sub_one_le hHi ((1 - s) * t)
    rwa [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ht.le)] at h
  have h2 : ‖exactEvolution H_f (s * t) - 1‖ ≤ s * t * (‖H_i‖ + ‖H_i - H_f‖) := by
    have h := norm_exactEvolution_sub_one_le hHf (s * t)
    rw [abs_of_nonneg (mul_nonneg hs.1 ht.le)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hHf_le (mul_nonneg hs.1 ht.le))
  rw [hsplit]
  have hbound : ‖(exactEvolution H_i ((1 - s) * t) - 1) * exactEvolution H_f (s * t) +
      (exactEvolution H_f (s * t) - 1)‖ ≤ (‖H_i‖ + ‖H_i - H_f‖) * t := by
    calc
      _ ≤ (1 - s) * t * ‖H_i‖ + s * t * (‖H_i‖ + ‖H_i - H_f‖) :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = ‖H_i‖ * t + s * (‖H_i - H_f‖ * t) := by ring
      _ ≤ ‖H_i‖ * t + 1 * (‖H_i - H_f‖ * t) := by
          gcongr
          exact hs.2
      _ = (‖H_i‖ + ‖H_i - H_f‖) * t := by ring
  have hD : 0 ≤ ‖H_i - H_f‖ := norm_nonneg _
  linarith [mul_nonneg hD ht.le]

private theorem das_log_deriv_bounds {H_i H_f : Matrix ι ι ℂ}
    (hHi : H_i.IsHermitian) (hHf : H_f.IsHermitian) {t : ℝ} (ht : 0 < t)
    (hsmall : (‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * t < 1 / 4) :
    ContDiff ℝ ⊤ (trotterAdiabaticStep H_i H_f t) ∧
    (∀ s : ℝ, ‖trotterAdiabaticStep H_i H_f t s - 1‖ < 1 →
      ContDiffAt ℝ 2 (fun u => NormedSpace.log (trotterAdiabaticStep H_i H_f t u)) s) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv (fun u => NormedSpace.log (trotterAdiabaticStep H_i H_f t u)) s‖ ≤
        (7 / 4 : ℝ) * t * ‖H_i - H_f‖) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv (deriv (fun u => NormedSpace.log (trotterAdiabaticStep H_i H_f t u))) s‖ ≤
        (7 / 4 : ℝ) * t ^ 2 * ‖comm H_i H_f‖ + 17 * t ^ 2 * ‖H_i - H_f‖ ^ 2) := by
  set U : ℝ → Matrix ι ι ℂ := trotterAdiabaticStep H_i H_f t
  set Φ : ℝ → Matrix ι ι ℂ := fun s => NormedSpace.log (U s)
  have hU_lt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖U s - 1‖ < 1 / 4 := fun s hs =>
    norm_trotterAdiabaticStep_sub_one_lt hHi hHf ht hs hsmall
  have hU_unit : ∀ s : ℝ, U s ∈ Matrix.unitaryGroup ι ℂ := fun s =>
    trotterAdiabaticStep_mem_unitaryGroup hHi hHf t s
  have hU_cd : ContDiff ℝ ⊤ U := by
    have hcd_exp : ContDiff ℝ ⊤ (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
      NormedSpace.contDiff_exp ℝ
    have h1 : ContDiff ℝ ⊤ (fun s : ℝ => exactEvolution H_i ((1 - s) * t)) := by
      have hfn : (fun s : ℝ => exactEvolution H_i ((1 - s) * t)) =
          fun s => NormedSpace.exp (((1 - s) * t) • (-Complex.I • H_i)) := by
        ext s i j
        simp [exactEvolution_eq, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
        ring_nf
      rw [hfn]
      exact hcd_exp.comp
        (((contDiff_const.sub contDiff_id).mul contDiff_const).smul contDiff_const)
    have h2 : ContDiff ℝ ⊤ (fun s : ℝ => exactEvolution H_f (s * t)) := by
      have hfn : (fun s : ℝ => exactEvolution H_f (s * t)) =
          fun s => NormedSpace.exp ((s * t) • (-Complex.I • H_f)) := by
        ext s i j
        simp [exactEvolution_eq, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
        ring_nf
      rw [hfn]
      exact hcd_exp.comp ((contDiff_id.mul contDiff_const).smul contDiff_const)
    have hU_fn : U = fun s => exactEvolution H_i ((1 - s) * t) * exactEvolution H_f (s * t) :=
      funext fun s => trotterAdiabaticStep_eq H_i H_f t s
    rw [hU_fn]
    exact h1.mul h2
  have hΦ_cd : ∀ s : ℝ, ‖U s - 1‖ < 1 → ContDiffAt ℝ 2 Φ s := fun s hlt =>
    (contDiffAt_log_of_norm_sub_one_lt_one hlt (k := 2)).comp s
      (hU_cd.contDiffAt.of_le (by norm_num))
  set V₀ : ℝ → Matrix ι ι ℂ := fun s =>
    exactEvolution H_i ((1 - s) * t) * ((Complex.I * (t : ℂ)) • (H_i - H_f)) *
      exactEvolution H_i (-((1 - s) * t))
  have hU_deriv := fun s : ℝ => by
    have hlin1 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const t
    have hlin1' := hlin1.congr_deriv (show (0 - 1) * t = -t by ring)
    have hlin2 := (hasDerivAt_id s).mul_const t
    have hlin2' := hlin2.congr_deriv (one_mul t)
    have hd1 := (hasDerivAt_exactEvolution_right H_i ((1 - s) * t)).scomp s hlin1'
    have hd2 := (hasDerivAt_exactEvolution H_f (s * t)).scomp s hlin2'
    have hmul := hd1.mul hd2
    have hmul1 := hmul.congr_of_eventuallyEq (f₁ := U)
      (Filter.Eventually.of_forall fun u => by
        dsimp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq, U]
        exact trotterAdiabaticStep_eq H_i H_f t u)
    exact hmul1.congr_deriv (show _ = V₀ s * U s by
      set E₁ := exactEvolution H_i ((1 - s) * t)
      set E₁n := exactEvolution H_i (-((1 - s) * t))
      set E₂ := exactEvolution H_f (s * t)
      have hcancel : E₁n * E₁ = 1 := by
        dsimp only [E₁n, E₁]; rw [← exactEvolution_add, neg_add_cancel, exactEvolution_zero]
      dsimp only [Function.comp_apply, Pi.sub_apply, id_eq, V₀, U]
      rw [trotterAdiabaticStep_eq]
      change (-t) • (E₁ * (-Complex.I • H_i)) * E₂ + E₁ * (t • (-Complex.I • H_f * E₂)) =
        E₁ * ((Complex.I * (t : ℂ)) • (H_i - H_f)) * E₁n * (E₁ * E₂)
      have hrhs : E₁ * ((Complex.I * (t : ℂ)) • (H_i - H_f)) * E₁n * (E₁ * E₂) =
          (Complex.I * (t : ℂ)) • (E₁ * (H_i * E₂) - E₁ * (H_f * E₂)) := by
        calc
          E₁ * ((Complex.I * (t : ℂ)) • (H_i - H_f)) * E₁n * (E₁ * E₂)
              = (Complex.I * (t : ℂ)) • (E₁ * (H_i - H_f) * ((E₁n * E₁) * E₂)) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = (Complex.I * (t : ℂ)) • (E₁ * (H_i - H_f) * E₂) := by rw [hcancel, Matrix.one_mul]
          _ = (Complex.I * (t : ℂ)) • (E₁ * (H_i * E₂) - E₁ * (H_f * E₂)) := by
                simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      rw [hrhs]
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_neg, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, smul_sub, Matrix.mul_assoc]
      have hc1 : -(algebraMap ℝ ℂ t) * (-Complex.I) = Complex.I * (t : ℂ) := by
        simp only [Complex.coe_algebraMap]; ring
      have hc2 : (algebraMap ℝ ℂ t) * (-Complex.I) = -(Complex.I * (t : ℂ)) := by
        simp only [Complex.coe_algebraMap]; ring
      rw [hc1, hc2, neg_smul]
      abel)
  have hV₀_norm : ∀ s : ℝ, ‖V₀ s‖ = t * ‖H_i - H_f‖ := by
    intro s
    simp only [V₀]
    rw [norm_mul_unitary (exactEvolution_mem_unitaryGroup hHi _) _,
      norm_unitary_mul (exactEvolution_mem_unitaryGroup hHi _) _,
      norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
  have hV₀_deriv := fun s : ℝ => by
    have hlin1 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const t
    have hlin1' := hlin1.congr_deriv (show (0 - 1) * t = -t by ring)
    have hlin1n := hlin1'.neg.congr_deriv (neg_neg t)
    have hd1 := (hasDerivAt_exactEvolution_right H_i ((1 - s) * t)).scomp s hlin1'
    have hd2 := (hasDerivAt_exactEvolution H_i (-((1 - s) * t))).scomp s hlin1n
    have hmul := (hd1.mul_const ((Complex.I * (t : ℂ)) • (H_i - H_f))).mul hd2
    have hmul1 := hmul.congr_of_eventuallyEq (f₁ := V₀)
      (Filter.Eventually.of_forall fun u => rfl)
    exact hmul1.congr_deriv (show _ =
        exactEvolution H_i ((1 - s) * t) * (((t ^ 2 : ℝ) : ℂ) • comm H_i H_f) *
          exactEvolution H_i (-((1 - s) * t)) by
      set E₁ := exactEvolution H_i ((1 - s) * t)
      set E₁n := exactEvolution H_i (-((1 - s) * t))
      dsimp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply, id_eq]
      change (-t) • (E₁ * (-Complex.I • H_i)) * ((Complex.I * (t : ℂ)) • (H_i - H_f)) * E₁n +
          E₁ * ((Complex.I * (t : ℂ)) • (H_i - H_f)) * (t • (-Complex.I • H_i * E₁n)) =
        E₁ * (((t ^ 2 : ℝ) : ℂ) • comm H_i H_f) * E₁n
      have hI2 : Complex.I * Complex.I = -1 := by simp
      have hc1 : (Complex.I * (t : ℂ)) * (-(algebraMap ℝ ℂ t) * (-Complex.I)) = -(t : ℂ) ^ 2 := by
        simp only [Complex.coe_algebraMap]
        calc
          _ = (t : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
          _ = -(t : ℂ) ^ 2 := by rw [hI2]; ring
      have hc2 : (algebraMap ℝ ℂ t) * (-Complex.I) * (Complex.I * (t : ℂ)) = (t : ℂ) ^ 2 := by
        simp only [Complex.coe_algebraMap]
        calc
          _ = -((t : ℂ) ^ 2 * (Complex.I * Complex.I)) := by ring
          _ = (t : ℂ) ^ 2 := by rw [hI2]; ring
      simp only [comm_eq, RCLike.real_smul_eq_coe_smul (K := ℂ), map_neg,
        Complex.ofReal_pow, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      rw [hc1, hc2]
      simp only [mul_sub, sub_mul, neg_smul, smul_sub, Matrix.mul_assoc]
      abel)
  have hΨ_eq : ∀ s : ℝ, ‖U s - 1‖ < 1 →
      oneSubExpNegDivSelf ℝ (-adCLM (Φ s)) (deriv Φ s) = V₀ s := by
    intro s hlt
    have hΦ_d := ((hΦ_cd s hlt).differentiableAt (by norm_num)).hasDerivAt
    have h1 := oneSubExpNegDivSelf_neg_ad_deriv_log (hU_unit s) hlt (hU_deriv s) hΦ_d
    have hUr : U s * (U s)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU_unit s)
    rw [h1, Matrix.mul_assoc, hUr, Matrix.mul_one]
  have hΦ_norm : ∀ s : ℝ, ‖U s - 1‖ < 1 / 4 → ‖-adCLM (Φ s)‖ ≤ 2 / 3 := by
    intro s hlt
    have hlog : ‖Φ s‖ ≤ 1 / 3 := by
      have h1 := norm_log_le_of_norm_sub_one_lt_one (by linarith : ‖U s - 1‖ < 1)
      have h2 : ‖U s - 1‖ / (1 - ‖U s - 1‖) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      exact h1.trans h2
    rw [norm_neg]
    exact (norm_adCLM_le (Φ s)).trans (by linarith)
  have hΦ'_bound : ∀ s : ℝ, ‖U s - 1‖ < 1 / 4 → ‖deriv Φ s‖ ≤ (7 / 4 : ℝ) * t * ‖H_i - H_f‖ := by
    intro s hlt
    have hlow := norm_oneSubExpNegDivSelf_lower_bound (hΦ_norm s hlt) (deriv Φ s)
    rw [hΨ_eq s (by linarith), hV₀_norm s] at hlow
    linarith
  have hΦ''_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv (deriv Φ) s‖ ≤ (7 / 4 : ℝ) * t ^ 2 * ‖comm H_i H_f‖ +
        17 * t ^ 2 * ‖H_i - H_f‖ ^ 2 := by
    intro s hs
    have hlt_s : ‖U s - 1‖ < 1 / 4 := hU_lt s hs
    have hΦ_cd2 : ContDiffAt ℝ 2 Φ s := hΦ_cd s (by linarith)
    have hΦ_d := (hΦ_cd2.differentiableAt (by norm_num)).hasDerivAt
    have hΦ'_cd : ContDiffAt ℝ 1 (deriv Φ) s := hΦ_cd2.derivWithin (m := 1) (by norm_num)
    have hΦ'_d := (hΦ'_cd.differentiableAt (by norm_num)).hasDerivAt
    have hopen : IsOpen {u : ℝ | ‖U u - 1‖ < 1 / 4} :=
      isOpen_lt (continuous_norm.comp (hU_cd.continuous.sub continuous_const)) continuous_const
    have hnhds : {u : ℝ | ‖U u - 1‖ < 1 / 4} ∈ nhds s := hopen.mem_nhds hlt_s
    have hmem_add : ∀ᶠ h : ℝ in nhdsWithin 0 ({0}ᶜ), ‖U (s + h) - 1‖ < 1 / 4 := by
      have hcont : ContinuousAt (fun h : ℝ => s + h) 0 := continuousAt_const.add continuousAt_id
      have h0 : s + (0 : ℝ) = s := add_zero s
      have hpre := hcont.preimage_mem_nhds (by rwa [h0])
      exact nhdsWithin_le_nhds hpre
    have hne0 : ∀ᶠ h : ℝ in nhdsWithin 0 ({0}ᶜ), h ≠ 0 := self_mem_nhdsWithin
    have hineq : ∀ᶠ h : ℝ in nhdsWithin 0 ({0}ᶜ),
        (4 / 7 : ℝ) * ‖h⁻¹ • (deriv Φ (s + h) - deriv Φ s)‖ ≤
          ‖h⁻¹ • (V₀ (s + h) - V₀ s)‖ +
          3 * ‖h⁻¹ • (Φ (s + h) - Φ s)‖ * ‖deriv Φ (s + h)‖ := by
      filter_upwards [hmem_add, hne0] with h hh_lt hh_ne
      set Ψs := oneSubExpNegDivSelf ℝ (-adCLM (Φ s))
      set Ψsh := oneSubExpNegDivSelf ℝ (-adCLM (Φ (s + h)))
      have hid : Ψs (deriv Φ (s + h) - deriv Φ s) =
          (V₀ (s + h) - V₀ s) - (Ψsh - Ψs) (deriv Φ (s + h)) := by
        rw [map_sub, sub_apply, hΨ_eq s (by linarith), hΨ_eq (s + h) (by linarith)]
        abel
      have hlow := norm_oneSubExpNegDivSelf_lower_bound (hΦ_norm s hlt_s)
        (h⁻¹ • (deriv Φ (s + h) - deriv Φ s))
      have hrhs_eq : Ψs (h⁻¹ • (deriv Φ (s + h) - deriv Φ s)) =
          h⁻¹ • (V₀ (s + h) - V₀ s) - h⁻¹ • ((Ψsh - Ψs) (deriv Φ (s + h))) := by
        rw [map_smul, hid, smul_sub]
      rw [hrhs_eq] at hlow
      have hlip : ‖Ψsh - Ψs‖ ≤ 3 * ‖Φ (s + h) - Φ s‖ := by
        have h1 := norm_oneSubExpNegDivSelf_sub_le (hΦ_norm (s + h) hh_lt) (hΦ_norm s hlt_s)
        have h2 : ‖-adCLM (Φ (s + h)) - -adCLM (Φ s)‖ ≤ 2 * ‖Φ (s + h) - Φ s‖ := by
          have hsub_ad : -adCLM (Φ (s + h)) - -adCLM (Φ s) = -adCLM (Φ (s + h) - Φ s) := by
            apply ContinuousLinearMap.ext
            intro M
            simp only [sub_apply, neg_apply, adCLM_apply, comm_sub_left]
            abel
          rw [hsub_ad, norm_neg]
          exact norm_adCLM_le _
        linarith
      have hterm2 : ‖h⁻¹ • ((Ψsh - Ψs) (deriv Φ (s + h)))‖ ≤
          3 * ‖h⁻¹ • (Φ (s + h) - Φ s)‖ * ‖deriv Φ (s + h)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_inv]
        calc
          |h|⁻¹ * ‖(Ψsh - Ψs) (deriv Φ (s + h))‖
              ≤ |h|⁻¹ * (‖Ψsh - Ψs‖ * ‖deriv Φ (s + h)‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
          _ ≤ |h|⁻¹ * ((3 * ‖Φ (s + h) - Φ s‖) * ‖deriv Φ (s + h)‖) := by
                gcongr
          _ = 3 * (|h|⁻¹ * ‖Φ (s + h) - Φ s‖) * ‖deriv Φ (s + h)‖ := by ring
      have htri := norm_sub_le (h⁻¹ • (V₀ (s + h) - V₀ s))
        (h⁻¹ • ((Ψsh - Ψs) (deriv Φ (s + h))))
      linarith
    have htend_lhs : Filter.Tendsto
        (fun h : ℝ => (4 / 7 : ℝ) * ‖h⁻¹ • (deriv Φ (s + h) - deriv Φ s)‖)
        (nhdsWithin 0 ({0}ᶜ)) (nhds ((4 / 7 : ℝ) * ‖deriv (deriv Φ) s‖)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hΦ'_d).norm
      exact tendsto_const_nhds.mul h1
    have hV₀'_norm : ‖exactEvolution H_i ((1 - s) * t) * (((t ^ 2 : ℝ) : ℂ) • comm H_i H_f) *
        exactEvolution H_i (-((1 - s) * t))‖ = t ^ 2 * ‖comm H_i H_f‖ := by
      rw [norm_mul_unitary (exactEvolution_mem_unitaryGroup hHi _) _,
        norm_unitary_mul (exactEvolution_mem_unitaryGroup hHi _) _,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    have htend_rhs : Filter.Tendsto
        (fun h : ℝ => ‖h⁻¹ • (V₀ (s + h) - V₀ s)‖ +
          3 * ‖h⁻¹ • (Φ (s + h) - Φ s)‖ * ‖deriv Φ (s + h)‖)
        (nhdsWithin 0 ({0}ᶜ))
        (nhds (t ^ 2 * ‖comm H_i H_f‖ + 3 * ‖deriv Φ s‖ * ‖deriv Φ s‖)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hV₀_deriv s)).norm
      rw [hV₀'_norm] at h1
      have h2 := (hasDerivAt_iff_tendsto_slope_zero.mp hΦ_d).norm
      have h3 : Filter.Tendsto (fun h : ℝ => ‖deriv Φ (s + h)‖) (nhdsWithin 0 ({0}ᶜ))
          (nhds ‖deriv Φ s‖) := by
        have h1 : ContinuousAt (fun x : ℝ => ‖deriv Φ x‖) (s + 0) := by
          simpa only [add_zero] using hΦ'_d.continuousAt.norm
        have hcont : ContinuousAt (fun h : ℝ => ‖deriv Φ (s + h)‖) 0 :=
          h1.comp (continuousAt_const.add continuousAt_id)
        simpa only [add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      exact h1.add ((tendsto_const_nhds.mul h2).mul h3)
    have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs hineq
    have hΦ's := hΦ'_bound s hlt_s
    have hsq : ‖deriv Φ s‖ * ‖deriv Φ s‖ ≤ ((7 / 4 : ℝ) * t * ‖H_i - H_f‖) ^ 2 := by
      rw [← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hΦ's 2
    nlinarith [sq_nonneg t, sq_nonneg ‖H_i - H_f‖]
  exact ⟨hU_cd, hΦ_cd, fun s hs => hΦ'_bound s (hU_lt s hs), hΦ''_bound⟩

/-- Properties of the DAS effective Hamiltonian `H̃(s) = dasEffectiveHamiltonian H_i H_f t s`
under `(‖H_i‖ + 3 ‖H_i - H_f‖ / 2) * t < 1 / 4` (`0 < t`):
1. Endpoints: `H̃(0) = H_i` and `H̃(1) = H_f`.
2. Hermiticity: `(H̃ s).IsHermitian` for all `s ∈ [0, 1]`.
3. Smoothness: `ContDiffAt ℝ 2 (dasEffectiveHamiltonian H_i H_f t) s` for all `s ∈ [0, 1]`.
4. Derivative bounds: `‖H̃'(s)‖ ≤ (7 / 4) * D` and `‖H̃''(s)‖ ≤ (7 / 4) * t * C₁ + 17 * t * D²`
   for all `s ∈ [0, 1]`, where `D = ‖H_i - H_f‖` and `C₁ = ‖[H_i, H_f]‖`. -/
theorem dasEffectiveHamiltonian_props_and_derivs {H_i H_f : Matrix ι ι ℂ}
    (hHi : H_i.IsHermitian) (hHf : H_f.IsHermitian) {t : ℝ} (ht : 0 < t)
    (hsmall : (‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * t < 1 / 4) :
    let Htilde : ℝ → Matrix ι ι ℂ := dasEffectiveHamiltonian H_i H_f t
    Htilde 0 = H_i ∧
    Htilde 1 = H_f ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (Htilde s).IsHermitian) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Htilde s) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv Htilde s‖ ≤ (7 / 4 : ℝ) * ‖H_i - H_f‖) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv (deriv Htilde) s‖ ≤
        (7 / 4 : ℝ) * t * ‖comm H_i H_f‖ + 17 * t * ‖H_i - H_f‖ ^ 2) := by
  intro Htilde
  set U : ℝ → Matrix ι ι ℂ := trotterAdiabaticStep H_i H_f t
  set Φ : ℝ → Matrix ι ι ℂ := fun s => NormedSpace.log (U s)
  set c_scale : ℂ := Complex.I / (t : ℂ)
  have hHtilde_eq : Htilde = fun s => c_scale • Φ s := by
    ext s i j
    simp [Htilde, Φ, U, c_scale, dasEffectiveHamiltonian_of_ne_zero H_i H_f ht.ne']
  have hU_lt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖U s - 1‖ < 1 / 4 := fun s hs =>
    norm_trotterAdiabaticStep_sub_one_lt hHi hHf ht hs hsmall
  have hU_unit : ∀ s : ℝ, U s ∈ Matrix.unitaryGroup ι ℂ := fun s =>
    trotterAdiabaticStep_mem_unitaryGroup hHi hHf t s
  have hHf_le : ‖H_f‖ ≤ ‖H_i‖ + ‖H_i - H_f‖ := by
    have h1 : H_f = H_i - (H_i - H_f) := by abel
    conv_lhs => rw [h1]
    exact norm_sub_le H_i (H_i - H_f)
  have hlog2 : (1 / 4 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hEnd0 : Htilde 0 = H_i := by
    dsimp only [Htilde]
    rw [dasEffectiveHamiltonian_of_ne_zero H_i H_f ht.ne', trotterAdiabaticStep_eq]
    simp only [sub_zero, one_mul, zero_mul, exactEvolution_zero, Matrix.mul_one]
    rw [exactEvolution_eq]
    have hnorm : ‖(-Complex.I * (t : ℂ)) • H_i‖ < Real.log 2 := by
      rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht]
      have hD : 0 ≤ ‖H_i - H_f‖ := norm_nonneg (H_i - H_f)
      linarith [mul_nonneg hD ht.le]
    rw [log_exp_of_norm_lt_log_two hnorm, smul_smul]
    have hc : (Complex.I / (t : ℂ)) * (-Complex.I * (t : ℂ)) = 1 := by
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      field_simp [htc]; simp [Complex.I_sq]
    rw [hc, one_smul]
  have hEnd1 : Htilde 1 = H_f := by
    dsimp only [Htilde]
    rw [dasEffectiveHamiltonian_of_ne_zero H_i H_f ht.ne', trotterAdiabaticStep_eq]
    simp only [sub_self, zero_mul, one_mul, exactEvolution_zero]
    rw [exactEvolution_eq]
    have hnorm : ‖(-Complex.I * (t : ℂ)) • H_f‖ < Real.log 2 := by
      rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht]
      have hD : 0 ≤ ‖H_i - H_f‖ := norm_nonneg (H_i - H_f)
      have : t * ‖H_f‖ ≤ (‖H_i‖ + ‖H_i - H_f‖) * t := by nlinarith
      linarith [mul_nonneg hD ht.le]
    rw [log_exp_of_norm_lt_log_two hnorm, smul_smul]
    have hc : (Complex.I / (t : ℂ)) * (-Complex.I * (t : ℂ)) = 1 := by
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      field_simp [htc]; simp [Complex.I_sq]
    rw [hc, one_smul]
  have hHerm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Htilde s).IsHermitian := by
    intro s hs
    have hlt25 : ‖U s - 1‖ < 2 / 5 := by linarith [hU_lt s hs]
    have hskew := skewHermitian_log_of_unitary (hU_unit s) hlt25
    dsimp only [Htilde]
    rw [dasEffectiveHamiltonian_of_ne_zero H_i H_f ht.ne', Matrix.IsHermitian,
      Matrix.conjTranspose_smul, hskew, smul_neg, ← neg_smul]
    congr 1
    simp [div_eq_mul_inv]
  obtain ⟨hU_cd, hΦ_cd, hΦ'_bound, hΦ''_bound⟩ := das_log_deriv_bounds hHi hHf ht hsmall
  let smCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ({ toFun := fun M => c_scale • M
       map_add' := fun A B => smul_add c_scale A B
       map_smul' := fun r A => by
         change c_scale • (r • A) = r • (c_scale • A)
         rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
           smul_smul, smul_smul, mul_comm] } :
      Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
  have hH_cd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Htilde s := fun s hs => by
    rw [hHtilde_eq]
    exact (smCLM.contDiff (n := 2)).contDiffAt.comp s (hΦ_cd s (by linarith [hU_lt s hs]))
  have hc_norm : ‖c_scale‖ = 1 / t := by
    simp only [c_scale, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
  have hderiv1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv Htilde s‖ ≤ (7 / 4 : ℝ) * ‖H_i - H_f‖ := by
    intro s hs
    have hΦ_d := ((hΦ_cd s (by linarith [hU_lt s hs])).differentiableAt (by norm_num)).hasDerivAt
    have hd := smCLM.hasFDerivAt.comp_hasDerivAt s hΦ_d
    have hd' := hd.congr_of_eventuallyEq (f₁ := Htilde)
      (Filter.Eventually.of_forall fun u => by rw [hHtilde_eq]; rfl)
    rw [hd'.deriv]
    change ‖c_scale • deriv Φ s‖ ≤ _
    rw [norm_smul, hc_norm]
    have h1 := hΦ'_bound s hs
    calc
      (1 / t) * ‖deriv Φ s‖ ≤ (1 / t) * ((7 / 4 : ℝ) * t * ‖H_i - H_f‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (7 / 4 : ℝ) * ‖H_i - H_f‖ := by field_simp [ht.ne']
  have hderiv2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv (deriv Htilde) s‖ ≤
        (7 / 4 : ℝ) * t * ‖comm H_i H_f‖ + 17 * t * ‖H_i - H_f‖ ^ 2 := by
    intro s hs
    have hopen : IsOpen {u : ℝ | ‖U u - 1‖ < 1 / 4} :=
      isOpen_lt (continuous_norm.comp (hU_cd.continuous.sub continuous_const)) continuous_const
    have hev_deriv : deriv Htilde =ᶠ[nhds s] fun u => c_scale • deriv Φ u := by
      filter_upwards [hopen.mem_nhds (hU_lt s hs)] with u hu
      have hΦ_du := ((hΦ_cd u (by linarith)).differentiableAt (by norm_num)).hasDerivAt
      have hd := (smCLM.hasFDerivAt.comp_hasDerivAt u hΦ_du).congr_of_eventuallyEq (f₁ := Htilde)
        (Filter.Eventually.of_forall fun w => by rw [hHtilde_eq]; rfl)
      exact hd.deriv
    have hΦ'_cd : ContDiffAt ℝ 1 (deriv Φ) s :=
      (hΦ_cd s (by linarith [hU_lt s hs])).derivWithin (m := 1) (by norm_num)
    have hΦ'_d := (hΦ'_cd.differentiableAt (by norm_num)).hasDerivAt
    have hd2 := (smCLM.hasFDerivAt.comp_hasDerivAt s hΦ'_d).congr_of_eventuallyEq hev_deriv
    rw [hd2.deriv]
    change ‖c_scale • deriv (deriv Φ) s‖ ≤ _
    rw [norm_smul, hc_norm]
    have h2 := hΦ''_bound s hs
    calc
      (1 / t) * ‖deriv (deriv Φ) s‖
          ≤ (1 / t) * ((7 / 4 : ℝ) * t ^ 2 * ‖comm H_i H_f‖ + 17 * t ^ 2 * ‖H_i - H_f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (7 / 4 : ℝ) * t * ‖comm H_i H_f‖ + 17 * t * ‖H_i - H_f‖ ^ 2 := by
            field_simp [ht.ne']
  exact ⟨hEnd0, hEnd1, hHerm, hH_cd, hderiv1, hderiv2⟩

end DASEffectiveHamiltonian

section Proposition1AndCorollary3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable local instance instL2OpNormedAlgebraRealProp1 :
    NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- **Proposition 1, Part 1 (`main.tex:334-343`)**:
Under the adiabatic-theorem hypotheses on both the linear path `H(s) = (1 - s) H_i + s H_f` and
the DAS effective path `H̃(s) = dasEffectiveHamiltonian H_i H_f (T / M) s`, if discretization
errors are controlled by `ε_dis ≤ c₁ * ε_adb` and `ε̃_dis ≤ c₂ * ε_tot` (`main.tex:337`), then
the DAS Trotter error `ε_tro = ‖A_d P_i A_dᴴ - A_t P_i A_tᴴ‖` satisfies
`ε_tro ≤ (1 + c₁) * 𝒢(T, H) + (1 + c₂) * 𝒢(T, H̃)`. -/
theorem das_trotter_error_adiabatic_bound {H_i H_f : Matrix ι ι ℂ} {T : ℝ} {M : ℕ}
    {P Ptilde : ℝ → Matrix ι ι ℂ} {E Etilde gap gapTilde : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hHi : H_i.IsHermitian) (hHf : H_f.IsHermitian)
    (hT : 0 < T) (hM : 0 < M)
    (hsmall : (‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * T < (M : ℝ) / 4)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hP0_eq : Ptilde 0 = P 0) (hP1_eq : Ptilde 1 = P 1)
    (hP_spec : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralProj (linearAdiabaticPath H_i H_f s) (P s))
    (hE : ∀ s ∈ Set.Icc (0 : ℝ) 1, linearAdiabaticPath H_i H_f s * P s = (E s : ℂ) • P s)
    (hP_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s ≠ 0)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasSpectralGap (linearAdiabaticPath H_i H_f s) (P s) (gap s))
    (hgap_cont : ContinuousOn gap (Set.Icc (0 : ℝ) 1))
    (hP_cont : ContinuousOn P (Set.Icc (0 : ℝ) 1))
    (hPt_spec : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsSpectralProj (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ)) s) (Ptilde s))
    (hEt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      dasEffectiveHamiltonian H_i H_f (T / (M : ℝ)) s * Ptilde s = (Etilde s : ℂ) • Ptilde s)
    (hPt_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, Ptilde s ≠ 0)
    (hgapT : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasSpectralGap (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ)) s) (Ptilde s) (gapTilde s))
    (hgapT_cont : ContinuousOn gapTilde (Set.Icc (0 : ℝ) 1))
    (hPt_cont : ContinuousOn Ptilde (Set.Icc (0 : ℝ) 1))
    (hdis₁ : |‖P 1 - discreteAdiabaticEvolution H_i H_f T M * P 0 *
        (discreteAdiabaticEvolution H_i H_f T M)ᴴ‖ -
        ‖P 1 - adiabaticEvolution (linearAdiabaticPath H_i H_f) T 1 * P 0 *
        (adiabaticEvolution (linearAdiabaticPath H_i H_f) T 1)ᴴ‖| ≤
      c₁ * ‖P 1 - adiabaticEvolution (linearAdiabaticPath H_i H_f) T 1 * P 0 *
        (adiabaticEvolution (linearAdiabaticPath H_i H_f) T 1)ᴴ‖)
    (hdis₂ : |‖P 1 - trotterAdiabaticEvolution H_i H_f T M * P 0 *
        (trotterAdiabaticEvolution H_i H_f T M)ᴴ‖ -
        ‖P 1 - adiabaticEvolution (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) T 1 * P 0 *
        (adiabaticEvolution (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) T 1)ᴴ‖| ≤
      c₂ * ‖P 1 - adiabaticEvolution (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) T 1 * P 0 *
        (adiabaticEvolution (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) T 1)ᴴ‖) :
    ‖discreteAdiabaticEvolution H_i H_f T M * P 0 * (discreteAdiabaticEvolution H_i H_f T M)ᴴ -
      trotterAdiabaticEvolution H_i H_f T M * P 0 * (trotterAdiabaticEvolution H_i H_f T M)ᴴ‖ ≤
      (1 + c₁) * adiabaticBound T (linearAdiabaticPath H_i H_f) gap +
      (1 + c₂) * adiabaticBound T (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) gapTilde := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ht_pos : 0 < T / (M : ℝ) := div_pos hT hMpos
  have hsmall_t : (‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * (T / (M : ℝ)) < 1 / 4 := by
    rw [← mul_div_assoc, div_lt_iff₀ hMpos]
    linarith
  have hH_cd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (linearAdiabaticPath H_i H_f) s := by
    intro s _
    have hfn : linearAdiabaticPath H_i H_f = fun u : ℝ => H_i + u • (H_f - H_i) := by
      ext u i j
      rw [linearAdiabaticPath_eq]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hfn]
    exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hadb₁ := adiabatic_theorem hT hH_cd
    (fun s _ => isHermitian_linearAdiabaticPath hHi hHf s)
    hP_cont hP_spec hE hP_ne hgap hgap_cont
  have ⟨_, _, hHt_herm, hHt_cd, _, _⟩ :=
    dasEffectiveHamiltonian_props_and_derivs hHi hHf ht_pos hsmall_t
  have hadb₂ := adiabatic_theorem hT hHt_cd hHt_herm hPt_cont hPt_spec hEt hPt_ne hgapT hgapT_cont
  rw [hP0_eq, hP1_eq] at hadb₂
  set A_d := discreteAdiabaticEvolution H_i H_f T M
  set A_t := trotterAdiabaticEvolution H_i H_f T M
  set A := adiabaticEvolution (linearAdiabaticPath H_i H_f) T 1
  set At := adiabaticEvolution (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) T 1
  have htri : ‖A_d * P 0 * A_dᴴ - A_t * P 0 * A_tᴴ‖ ≤
      ‖P 1 - A_d * P 0 * A_dᴴ‖ + ‖P 1 - A_t * P 0 * A_tᴴ‖ := by
    have hid : A_d * P 0 * A_dᴴ - A_t * P 0 * A_tᴴ =
        (P 1 - A_t * P 0 * A_tᴴ) - (P 1 - A_d * P 0 * A_dᴴ) := by abel
    rw [hid]
    have h := norm_sub_le (P 1 - A_t * P 0 * A_tᴴ) (P 1 - A_d * P 0 * A_dᴴ)
    linarith
  have h1 : ‖P 1 - A_d * P 0 * A_dᴴ‖ ≤ (1 + c₁) * ‖P 1 - A * P 0 * Aᴴ‖ := by
    linarith [(abs_le.mp hdis₁).2]
  have h2 : ‖P 1 - A_t * P 0 * A_tᴴ‖ ≤ (1 + c₂) * ‖P 1 - At * P 0 * Atᴴ‖ := by
    linarith [(abs_le.mp hdis₂).2]
  have h1' : (1 + c₁) * ‖P 1 - A * P 0 * Aᴴ‖ ≤
      (1 + c₁) * adiabaticBound T (linearAdiabaticPath H_i H_f) gap :=
    mul_le_mul_of_nonneg_left hadb₁ (by linarith)
  have h2' : (1 + c₂) * ‖P 1 - At * P 0 * Atᴴ‖ ≤
      (1 + c₂) * adiabaticBound T (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) gapTilde :=
    mul_le_mul_of_nonneg_left hadb₂ (by linarith)
  linarith

/-- Explicit upper bound on `𝒢(T, H̃)` for the DAS effective Hamiltonian under
`(‖H_i‖ + 3 ‖H_i - H_f‖ / 2) * T < M / 4` and uniform gap `0 < lam ≤ D = ‖H_i - H_f‖`:
`𝒢(T, H̃) ≤ 32 * D² / (T * lam³) + C₁² * T / (M² * lam³)` (and also the linear-path bound
`𝒢(T, H) ≤ 9 * D² / (T * lam³)`). -/
theorem das_adiabaticBound_explicit {H_i H_f : Matrix ι ι ℂ} {T lam : ℝ} {M : ℕ}
    (hHi : H_i.IsHermitian) (hHf : H_f.IsHermitian)
    (hT : 0 < T) (hM : 0 < M)
    (hlam : 0 < lam) (hlam_le : lam ≤ ‖H_i - H_f‖)
    (hsmall : (‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * T < (M : ℝ) / 4) :
    adiabaticBound T (linearAdiabaticPath H_i H_f) (fun _ => lam) ≤
      9 * ‖H_i - H_f‖ ^ 2 / (T * lam ^ 3) ∧
    adiabaticBound T (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) (fun _ => lam) ≤
      32 * ‖H_i - H_f‖ ^ 2 / (T * lam ^ 3) +
        ‖comm H_i H_f‖ ^ 2 * T / ((M : ℝ) ^ 2 * lam ^ 3) := by
  set D := ‖H_i - H_f‖
  set C₁ := ‖comm H_i H_f‖
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ht_pos : 0 < T / (M : ℝ) := div_pos hT hMpos
  have hsmall_t : (‖H_i‖ + 3 * D / 2) * (T / (M : ℝ)) < 1 / 4 := by
    rw [← mul_div_assoc, div_lt_iff₀ hMpos]; linarith
  have hDt : D * (T / (M : ℝ)) < 1 / 6 := by
    have hC0 : 0 ≤ ‖H_i‖ := norm_nonneg _
    nlinarith
  have hD_pos : 0 < D := lt_of_lt_of_le hlam hlam_le
  have hD_over_lam : D / lam ^ 2 ≤ D ^ 2 / lam ^ 3 := by
    have h1 : D / lam ^ 2 = (D * lam) / lam ^ 3 := by field_simp [hlam.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_le hD_pos.le |>.trans_eq
      (sq D).symm) (pow_pos hlam 3).le
  constructor
  · have hlin_d1 : ∀ s : ℝ, deriv (linearAdiabaticPath H_i H_f) s = H_f - H_i := by
      intro s
      have hfn : linearAdiabaticPath H_i H_f = fun u : ℝ => H_i + u • (H_f - H_i) := by
        ext u i j
        rw [linearAdiabaticPath_eq]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hfn]
      have hd := (hasDerivAt_const s H_i).add ((hasDerivAt_id s).smul_const (H_f - H_i))
      have hd' := hd.congr_deriv (show (0 : Matrix ι ι ℂ) + (1 : ℝ) • (H_f - H_i) = H_f - H_i by
        simp)
      exact hd'.deriv
    have hlin_d2 : ∀ s : ℝ, deriv (deriv (linearAdiabaticPath H_i H_f)) s = 0 := by
      intro s
      have hfn : deriv (linearAdiabaticPath H_i H_f) = fun _ => H_f - H_i := funext hlin_d1
      rw [hfn, deriv_const]
    have hnorm_sub : ‖H_f - H_i‖ = D := norm_sub_rev H_f H_i
    rw [adiabaticBound_eq]
    simp only [hlin_d1, hlin_d2, norm_zero, zero_div, zero_add, hnorm_sub,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have h1 : (D / lam ^ 2 + D / lam ^ 2) / T + (7 * D ^ 2 / lam ^ 3) / T =
        2 * (D / lam ^ 2) / T + 7 * D ^ 2 / (T * lam ^ 3) := by ring
    rw [h1]
    have h2 : 2 * (D / lam ^ 2) / T ≤ 2 * (D ^ 2 / lam ^ 3) / T := by
      gcongr
    linarith [show 2 * (D ^ 2 / lam ^ 3) / T + 7 * D ^ 2 / (T * lam ^ 3) =
      9 * D ^ 2 / (T * lam ^ 3) by ring]
  · set Htilde := dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))
    have ⟨_, _, _, hHt_cd, hHt_d1, hHt_d2⟩ :=
      dasEffectiveHamiltonian_props_and_derivs hHi hHf ht_pos hsmall_t
    have hH'_cont : ContinuousOn (deriv Htilde) (Set.Icc (0 : ℝ) 1) := fun s hs =>
      ((hHt_cd s hs).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
    have hH''_cont : ContinuousOn (deriv (deriv Htilde)) (Set.Icc (0 : ℝ) 1) := fun s hs =>
      (((hHt_cd s hs).derivWithin (m := 1) (by norm_num)).derivWithin (m := 0)
        (by norm_num)).continuousAt.continuousWithinAt
    have hint_f : IntervalIntegrable
        (fun s => ‖deriv (deriv Htilde) s‖ / lam ^ 2 + 7 * ‖deriv Htilde s‖ ^ 2 / lam ^ 3)
        MeasureTheory.volume 0 1 := by
      have hcont : ContinuousOn
          (fun s => ‖deriv (deriv Htilde) s‖ / lam ^ 2 + 7 * ‖deriv Htilde s‖ ^ 2 / lam ^ 3)
          (Set.Icc (0 : ℝ) 1) :=
        (hH''_cont.norm.div_const _).add
          ((continuousOn_const.mul (hH'_cont.norm.pow 2)).div_const _)
      exact hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
    set K_int : ℝ :=
      ((7 / 4 : ℝ) * (T / (M : ℝ)) * C₁ + 3 * D) / lam ^ 2 +
        7 * ((7 / 4 : ℝ) * D) ^ 2 / lam ^ 3
    have hint_le : ∫ s in (0 : ℝ)..1,
        (‖deriv (deriv Htilde) s‖ / lam ^ 2 + 7 * ‖deriv Htilde s‖ ^ 2 / lam ^ 3) ≤ K_int := by
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖deriv (deriv Htilde) s‖ / lam ^ 2 + 7 * ‖deriv Htilde s‖ ^ 2 / lam ^ 3 ≤ K_int := by
        intro s hs
        have h1 := hHt_d1 s hs
        have h2 := hHt_d2 s hs
        have h17 : 17 * (T / (M : ℝ)) * D ^ 2 ≤ 3 * D := by
          have : 17 * (T / (M : ℝ)) * D ^ 2 = 17 * (D * (T / (M : ℝ))) * D := by ring
          rw [this]
          nlinarith [hD_pos]
        have h2' : ‖deriv (deriv Htilde) s‖ ≤ (7 / 4 : ℝ) * (T / (M : ℝ)) * C₁ + 3 * D := by
          linarith
        have h1sq : ‖deriv Htilde s‖ ^ 2 ≤ ((7 / 4 : ℝ) * D) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        dsimp only [K_int]
        gcongr
      have hmono := intervalIntegral.integral_mono_on zero_le_one hint_f
        (continuous_const.intervalIntegrable 0 1) hpt
      simpa using hmono
    have hbdy : ‖deriv Htilde 0‖ / lam ^ 2 + ‖deriv Htilde 1‖ / lam ^ 2 ≤
        (7 / 2 : ℝ) * D / lam ^ 2 := by
      have h0 := hHt_d1 0 ⟨le_refl 0, zero_le_one⟩
      have h1 := hHt_d1 1 ⟨zero_le_one, le_refl 1⟩
      have hsum : ‖deriv Htilde 0‖ / lam ^ 2 + ‖deriv Htilde 1‖ / lam ^ 2 ≤
          ((7 / 4 : ℝ) * D) / lam ^ 2 + ((7 / 4 : ℝ) * D) / lam ^ 2 := by gcongr
      linarith [show ((7 / 4 : ℝ) * D) / lam ^ 2 + ((7 / 4 : ℝ) * D) / lam ^ 2 =
        (7 / 2 : ℝ) * D / lam ^ 2 by ring]
    rw [adiabaticBound_eq]
    have hstep : (‖deriv Htilde 0‖ / lam ^ 2 + ‖deriv Htilde 1‖ / lam ^ 2) / T +
        (∫ s in (0 : ℝ)..1,
          (‖deriv (deriv Htilde) s‖ / lam ^ 2 + 7 * ‖deriv Htilde s‖ ^ 2 / lam ^ 3)) / T ≤
        ((7 / 2 : ℝ) * D / lam ^ 2) / T + K_int / T := by gcongr
    have hamgm : (7 / 4 : ℝ) * C₁ / ((M : ℝ) * lam ^ 2) ≤
        D ^ 2 / (T * lam ^ 3) + C₁ ^ 2 * T / ((M : ℝ) ^ 2 * lam ^ 3) := by
      have hC1 : 0 ≤ C₁ := norm_nonneg _
      have hlam3_pos : 0 < lam ^ 3 := pow_pos hlam 3
      have hquad : 0 ≤ (D * (M : ℝ) - C₁ * T) ^ 2 := sq_nonneg _
      have hcross : 2 * (D * (M : ℝ)) * (C₁ * T) ≤ (D * (M : ℝ)) ^ 2 + (C₁ * T) ^ 2 := by
        nlinarith
      have hbase : 2 * C₁ * D / (M : ℝ) ≤ D ^ 2 / T + C₁ ^ 2 * T / (M : ℝ) ^ 2 := by
        rw [div_add_div _ _ hT.ne' (pow_ne_zero 2 hMpos.ne'),
          div_le_div_iff₀ hMpos (by positivity)]
        have hmul : 2 * C₁ * D * (T * (M : ℝ) ^ 2) = (2 * (D * (M : ℝ)) * (C₁ * T)) * (M : ℝ) := by
          ring
        have hrhs : (D ^ 2 * (M : ℝ) ^ 2 + T * (C₁ ^ 2 * T)) * (M : ℝ) =
            ((D * (M : ℝ)) ^ 2 + (C₁ * T) ^ 2) * (M : ℝ) := by ring
        rw [hmul, hrhs]
        exact mul_le_mul_of_nonneg_right hcross hMpos.le
      have hdiv : 2 * C₁ * D / ((M : ℝ) * lam ^ 3) ≤
          D ^ 2 / (T * lam ^ 3) + C₁ ^ 2 * T / ((M : ℝ) ^ 2 * lam ^ 3) := by
        have h1 := div_le_div_of_nonneg_right hbase hlam3_pos.le
        simpa [add_div, div_div] using h1
      have hlam_D : (7 / 4 : ℝ) * C₁ / ((M : ℝ) * lam ^ 2) ≤ 2 * C₁ * D / ((M : ℝ) * lam ^ 3) := by
        have h1 : (7 / 4 : ℝ) * C₁ / ((M : ℝ) * lam ^ 2) =
            ((7 / 4 : ℝ) * C₁ * lam) / ((M : ℝ) * lam ^ 3) := by field_simp [hMpos.ne', hlam.ne']
        rw [h1]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      exact hlam_D.trans hdiv
    have hK_expand : ((7 / 2 : ℝ) * D / lam ^ 2) / T + K_int / T =
        (13 / 2 : ℝ) * (D / lam ^ 2) / T + (343 / 16 : ℝ) * D ^ 2 / (T * lam ^ 3) +
          (7 / 4 : ℝ) * C₁ / ((M : ℝ) * lam ^ 2) := by
      dsimp only [K_int]
      field_simp [hT.ne', hMpos.ne', hlam.ne']
      ring
    have h13 : (13 / 2 : ℝ) * (D / lam ^ 2) / T ≤ (13 / 2 : ℝ) * D ^ 2 / (T * lam ^ 3) := by
      have h := mul_le_mul_of_nonneg_left hD_over_lam (by norm_num : (0 : ℝ) ≤ 13 / 2)
      have h' := div_le_div_of_nonneg_right h hT.le
      linarith [show (13 / 2 : ℝ) * (D ^ 2 / lam ^ 3) / T =
        (13 / 2 : ℝ) * D ^ 2 / (T * lam ^ 3) by ring]
    have hD_term : 0 ≤ D ^ 2 / (T * lam ^ 3) := by positivity
    have harith : (13 / 2 : ℝ) * D ^ 2 / (T * lam ^ 3) +
        (343 / 16 : ℝ) * D ^ 2 / (T * lam ^ 3) + D ^ 2 / (T * lam ^ 3) ≤
        32 * D ^ 2 / (T * lam ^ 3) := by
      rw [show (13 / 2 : ℝ) * D ^ 2 / (T * lam ^ 3) + (343 / 16 : ℝ) * D ^ 2 / (T * lam ^ 3) +
          D ^ 2 / (T * lam ^ 3) = (463 / 16 : ℝ) * (D ^ 2 / (T * lam ^ 3)) by ring,
        show (32 : ℝ) * D ^ 2 / (T * lam ^ 3) = 32 * (D ^ 2 / (T * lam ^ 3)) by ring]
      linarith
    linarith

/-- **Proposition 1, Part 2 (`main.tex:345-353`)**:
Under the hypotheses of Proposition 1 with uniform spectral gap lower bound `0 < lam ≤ D`,
discretization tolerances `c₁, c₂ ≥ 0`, and `(C₀ + 3 D / 2) T < M / 4`, the DAS Trotter error
satisfies the explicit bound
`ε_tro ≤ (9 (1 + c₁) + 32 (1 + c₂)) * D² / (T * lam³) + (1 + c₂) * C₁² * T / (M² * lam³)`. -/
theorem das_trotter_error_explicit {H_i H_f : Matrix ι ι ℂ} {T lam : ℝ} {M : ℕ}
    {P Ptilde : ℝ → Matrix ι ι ℂ} {E Etilde : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hHi : H_i.IsHermitian) (hHf : H_f.IsHermitian)
    (hT : 0 < T) (hM : 0 < M)
    (hlam : 0 < lam) (hlam_le : lam ≤ ‖H_i - H_f‖)
    (hsmall : (‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * T < (M : ℝ) / 4)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hP0_eq : Ptilde 0 = P 0) (hP1_eq : Ptilde 1 = P 1)
    (hP_spec : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralProj (linearAdiabaticPath H_i H_f s) (P s))
    (hE : ∀ s ∈ Set.Icc (0 : ℝ) 1, linearAdiabaticPath H_i H_f s * P s = (E s : ℂ) • P s)
    (hP_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s ≠ 0)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasSpectralGap (linearAdiabaticPath H_i H_f s) (P s) lam)
    (hP_cont : ContinuousOn P (Set.Icc (0 : ℝ) 1))
    (hPt_spec : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsSpectralProj (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ)) s) (Ptilde s))
    (hEt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      dasEffectiveHamiltonian H_i H_f (T / (M : ℝ)) s * Ptilde s = (Etilde s : ℂ) • Ptilde s)
    (hPt_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, Ptilde s ≠ 0)
    (hgapT : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasSpectralGap (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ)) s) (Ptilde s) lam)
    (hPt_cont : ContinuousOn Ptilde (Set.Icc (0 : ℝ) 1))
    (hdis₁ : |‖P 1 - discreteAdiabaticEvolution H_i H_f T M * P 0 *
        (discreteAdiabaticEvolution H_i H_f T M)ᴴ‖ -
        ‖P 1 - adiabaticEvolution (linearAdiabaticPath H_i H_f) T 1 * P 0 *
        (adiabaticEvolution (linearAdiabaticPath H_i H_f) T 1)ᴴ‖| ≤
      c₁ * ‖P 1 - adiabaticEvolution (linearAdiabaticPath H_i H_f) T 1 * P 0 *
        (adiabaticEvolution (linearAdiabaticPath H_i H_f) T 1)ᴴ‖)
    (hdis₂ : |‖P 1 - trotterAdiabaticEvolution H_i H_f T M * P 0 *
        (trotterAdiabaticEvolution H_i H_f T M)ᴴ‖ -
        ‖P 1 - adiabaticEvolution (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) T 1 * P 0 *
        (adiabaticEvolution (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) T 1)ᴴ‖| ≤
      c₂ * ‖P 1 - adiabaticEvolution (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) T 1 * P 0 *
        (adiabaticEvolution (dasEffectiveHamiltonian H_i H_f (T / (M : ℝ))) T 1)ᴴ‖) :
    ‖discreteAdiabaticEvolution H_i H_f T M * P 0 * (discreteAdiabaticEvolution H_i H_f T M)ᴴ -
      trotterAdiabaticEvolution H_i H_f T M * P 0 * (trotterAdiabaticEvolution H_i H_f T M)ᴴ‖ ≤
      (9 * (1 + c₁) + 32 * (1 + c₂)) * ‖H_i - H_f‖ ^ 2 / (T * lam ^ 3) +
      (1 + c₂) * ‖comm H_i H_f‖ ^ 2 * T / ((M : ℝ) ^ 2 * lam ^ 3) := by
  have h1 := das_trotter_error_adiabatic_bound hHi hHf hT hM hsmall hc₁ hc₂ hP0_eq hP1_eq
    hP_spec hE hP_ne hgap continuousOn_const hP_cont hPt_spec hEt hPt_ne hgapT continuousOn_const
    hPt_cont hdis₁ hdis₂
  have ⟨hb1, hb2⟩ := das_adiabaticBound_explicit hHi hHf hT hM hlam hlam_le hsmall
  have h1' := mul_le_mul_of_nonneg_left hb1 (by linarith : 0 ≤ 1 + c₁)
  have h2' := mul_le_mul_of_nonneg_left hb2 (by linarith : 0 ≤ 1 + c₂)
  linarith [show (1 + c₁) * (9 * ‖H_i - H_f‖ ^ 2 / (T * lam ^ 3)) +
      (1 + c₂) * (32 * ‖H_i - H_f‖ ^ 2 / (T * lam ^ 3) +
        ‖comm H_i H_f‖ ^ 2 * T / ((M : ℝ) ^ 2 * lam ^ 3)) =
      (9 * (1 + c₁) + 32 * (1 + c₂)) * ‖H_i - H_f‖ ^ 2 / (T * lam ^ 3) +
      (1 + c₂) * ‖comm H_i H_f‖ ^ 2 * T / ((M : ℝ) ^ 2 * lam ^ 3) by ring]

/-- **Corollary 3 regime-hypothesis disproof (`main.tex:402, 723`)**:
For any matrices `H_i, H_f`, with `C₀ = ‖H_i‖`, `C₁ = ‖[H_i, H_f]‖`, `D = ‖H_i - H_f‖`, the
submultiplicative commutator bound `C₁ ≤ 2 C₀ D` implies that the hypothesis
`(8 C₀ + 12 D) D ≤ 3 C₁` of Corollary 3 holds if and only if `H_i = H_f` (so `D = C₁ = 0`). -/
theorem coro_aqc_hyp_implies_eq (H_i H_f : Matrix ι ι ℂ)
    (hhyp : (8 * ‖H_i‖ + 12 * ‖H_i - H_f‖) * ‖H_i - H_f‖ ≤ 3 * ‖comm H_i H_f‖) :
    H_i = H_f := by
  have hcomm : ‖comm H_i H_f‖ ≤ 2 * ‖H_i‖ * ‖H_i - H_f‖ :=
    norm_comm_le_two_mul_norm_mul_sub H_i H_f
  have hD : 0 ≤ ‖H_i - H_f‖ := norm_nonneg _
  have hC0 : 0 ≤ ‖H_i‖ := norm_nonneg _
  have hD0 : ‖H_i - H_f‖ = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hD0)

/-- **Corollary 3 optimal-time admissibility disproof (`main.tex:404, 721-723`)**:
Whenever `[H_i, H_f] ≠ 0` and `M > 0`, the proposed optimal evolution time
`T_c = 2 M D / (3 C₁)` always violates Proposition 1's small-step requirement
`(C₀ + 3 D / 2) T < M / 4` (in fact `(C₀ + 3 D / 2) T_c ≥ M / 3 > M / 4`). -/
theorem coro_aqc_optimalTime_violates_step_bound (H_i H_f : Matrix ι ι ℂ) {M : ℕ}
    (hM : 0 < M) (hC1 : comm H_i H_f ≠ 0) :
    let T_c : ℝ := 2 * (M : ℝ) * ‖H_i - H_f‖ / (3 * ‖comm H_i H_f‖)
    (M : ℝ) / 3 ≤ (‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * T_c ∧
    ¬((‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * T_c < (M : ℝ) / 4) := by
  intro T_c
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hC1_pos : 0 < ‖comm H_i H_f‖ := norm_pos_iff.mpr hC1
  have hcomm : ‖comm H_i H_f‖ ≤ 2 * ‖H_i‖ * ‖H_i - H_f‖ :=
    norm_comm_le_two_mul_norm_mul_sub H_i H_f
  have hD : 0 ≤ ‖H_i - H_f‖ := norm_nonneg _
  have hlb : (M : ℝ) / 3 ≤ (‖H_i‖ + 3 * ‖H_i - H_f‖ / 2) * T_c := by
    dsimp only [T_c]
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖H_i - H_f‖]
  exact ⟨hlb, by linarith⟩

/-- **Corollary 3 algebraic surrogate minimization (`main.tex:404-409, 716-722`)**:
For any `D > 0`, `C₁ > 0`, `M > 0`, `lam > 0`, the Appendix F surrogate objective
`T ↦ (D + 3 C₁ T / (2 M))² / (T lam³)` attains its global minimum `6 D C₁ / (M lam³)` over
`T > 0` at `T_c = 2 M D / (3 C₁)`. -/
theorem coro_aqc_surrogate_minimization {D C₁ M lam : ℝ}
    (hD : 0 < D) (hC1 : 0 < C₁) (hM : 0 < M) (hlam : 0 < lam) :
    let obj : ℝ → ℝ := fun T => (D + 3 * C₁ * T / (2 * M)) ^ 2 / (T * lam ^ 3)
    let T_c : ℝ := 2 * M * D / (3 * C₁)
    0 < T_c ∧
    obj T_c = 6 * D * C₁ / (M * lam ^ 3) ∧
    ∀ T : ℝ, 0 < T → obj T_c ≤ obj T := by
  intro obj T_c
  have hTc_pos : 0 < T_c := by dsimp only [T_c]; positivity
  have hval : obj T_c = 6 * D * C₁ / (M * lam ^ 3) := by
    dsimp only [obj, T_c]
    field_simp [hD.ne', hC1.ne', hM.ne', hlam.ne']
    ring
  refine ⟨hTc_pos, hval, fun T hT => ?_⟩
  rw [hval]
  dsimp only [obj]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : 0 ≤ (2 * M * D - 3 * C₁ * T) ^ 2 := sq_nonneg _
  have hnum : 24 * M * D * C₁ * T ≤ (2 * M * D + 3 * C₁ * T) ^ 2 := by nlinarith
  have hexp : (D + 3 * C₁ * T / (2 * M)) ^ 2 = (2 * M * D + 3 * C₁ * T) ^ 2 / (4 * M ^ 2) := by
    field_simp [hM.ne']; ring
  rw [hexp]
  have hlam3 : 0 < lam ^ 3 := pow_pos hlam 3
  field_simp [hM.ne']
  nlinarith

/-- **Repaired Corollary 3 (valid-regime optimal `T` and depth `M`)**:
Choosing `T = M / (8 (C₀ + 3 D / 2))` strictly inside the Proposition 1 validity window
`(C₀ + 3 D / 2) T < M / 4` (for any `H_i ≠ H_f`, `M > 0`, `0 < lam ≤ D`) gives the rigorous
unconditional continuous-limit bound
`𝒢(T, H̃) ≤ 257 * D² * (C₀ + 3 D / 2) / (M * lam³)`,
and taking `M ≥ ⌈257 * D² * (C₀ + 3 D / 2) / (lam³ * ε)⌉₊` guarantees `𝒢(T, H̃) ≤ ε`. -/
theorem coro_aqc_valid_regime_optimal {H_i H_f : Matrix ι ι ℂ} {lam ε : ℝ} {M : ℕ}
    (hHi : H_i.IsHermitian) (hHf : H_f.IsHermitian)
    (hM : 0 < M) (hlam : 0 < lam) (hlam_le : lam ≤ ‖H_i - H_f‖) (hε : 0 < ε) :
    let B : ℝ := ‖H_i‖ + 3 * ‖H_i - H_f‖ / 2
    let T_opt : ℝ := (M : ℝ) / (8 * B)
    0 < T_opt ∧
    B * T_opt < (M : ℝ) / 4 ∧
    adiabaticBound T_opt (dasEffectiveHamiltonian H_i H_f (T_opt / (M : ℝ))) (fun _ => lam) ≤
      257 * ‖H_i - H_f‖ ^ 2 * B / ((M : ℝ) * lam ^ 3) ∧
    ((257 * ‖H_i - H_f‖ ^ 2 * B / (lam ^ 3 * ε) ≤ (M : ℝ)) →
      adiabaticBound T_opt (dasEffectiveHamiltonian H_i H_f (T_opt / (M : ℝ))) (fun _ => lam) ≤
        ε) := by
  intro B T_opt
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hD_pos : 0 < ‖H_i - H_f‖ := lt_of_lt_of_le hlam hlam_le
  have hC0 : 0 ≤ ‖H_i‖ := norm_nonneg _
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hT_pos : 0 < T_opt := by dsimp only [T_opt]; positivity
  have hsmall : B * T_opt < (M : ℝ) / 4 := by
    have heq : B * T_opt = (M : ℝ) / 8 := by dsimp only [T_opt]; field_simp [hB_pos.ne']
    rw [heq]; linarith
  have ⟨_, hG⟩ := das_adiabaticBound_explicit hHi hHf hT_pos hM hlam hlam_le hsmall
  have hC1_le : ‖comm H_i H_f‖ ≤ 2 * B * ‖H_i - H_f‖ := by
    have h1 := norm_comm_le_two_mul_norm_mul_sub H_i H_f
    have h2 : ‖H_i‖ ≤ B := by dsimp only [B]; linarith
    calc
      ‖comm H_i H_f‖ ≤ 2 * ‖H_i‖ * ‖H_i - H_f‖ := h1
      _ ≤ 2 * B * ‖H_i - H_f‖ := by gcongr
  have hterm1 : 32 * ‖H_i - H_f‖ ^ 2 / (T_opt * lam ^ 3) =
      256 * ‖H_i - H_f‖ ^ 2 * B / ((M : ℝ) * lam ^ 3) := by
    dsimp only [T_opt]; field_simp [hB_pos.ne', hMpos.ne', hlam.ne']; ring
  have hterm2 : ‖comm H_i H_f‖ ^ 2 * T_opt / ((M : ℝ) ^ 2 * lam ^ 3) ≤
      ‖H_i - H_f‖ ^ 2 * B / ((M : ℝ) * lam ^ 3) := by
    have hsq : ‖comm H_i H_f‖ ^ 2 ≤ (2 * B * ‖H_i - H_f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hC1_le 2
    calc
      ‖comm H_i H_f‖ ^ 2 * T_opt / ((M : ℝ) ^ 2 * lam ^ 3)
          ≤ (2 * B * ‖H_i - H_f‖) ^ 2 * T_opt / ((M : ℝ) ^ 2 * lam ^ 3) := by gcongr
      _ = (1 / 2 : ℝ) * (‖H_i - H_f‖ ^ 2 * B / ((M : ℝ) * lam ^ 3)) := by
            dsimp only [T_opt]; field_simp [hB_pos.ne', hMpos.ne', hlam.ne']; ring
      _ ≤ ‖H_i - H_f‖ ^ 2 * B / ((M : ℝ) * lam ^ 3) := by
            have : 0 ≤ ‖H_i - H_f‖ ^ 2 * B / ((M : ℝ) * lam ^ 3) := by positivity
            linarith
  have hbound : adiabaticBound T_opt (dasEffectiveHamiltonian H_i H_f (T_opt / (M : ℝ)))
      (fun _ => lam) ≤ 257 * ‖H_i - H_f‖ ^ 2 * B / ((M : ℝ) * lam ^ 3) := by
    linarith [show 256 * ‖H_i - H_f‖ ^ 2 * B / ((M : ℝ) * lam ^ 3) +
      ‖H_i - H_f‖ ^ 2 * B / ((M : ℝ) * lam ^ 3) =
      257 * ‖H_i - H_f‖ ^ 2 * B / ((M : ℝ) * lam ^ 3) by ring]
  refine ⟨hT_pos, hsmall, hbound, fun hM_ge => ?_⟩
  have hε_le : 257 * ‖H_i - H_f‖ ^ 2 * B / ((M : ℝ) * lam ^ 3) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity)).mp hM_ge
    linarith [show (M : ℝ) * (lam ^ 3 * ε) = ε * ((M : ℝ) * lam ^ 3) by ring]
  exact hbound.trans hε_le

end Proposition1AndCorollary3

end Papers.arxiv_2102_12655

end
