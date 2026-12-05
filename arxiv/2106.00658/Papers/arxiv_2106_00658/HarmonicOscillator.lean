module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schönlein, "Feedback equivalence
   and uniform ensemble reachability", arXiv:2106.00658, https://arxiv.org/abs/2106.00658, DOI:
   https://doi.org/10.1016/j.laa.2022.03.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.IntervalLipschitz
public import PaperLib.Optimization.Control.EnsembleReachability.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Optimization.Control.Controllability.Ackermann
import PaperLib.Optimization.Control.EnsembleReachability.UniformEquivalence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

/-!
# Open-Loop and Feedback Controlled Harmonic Oscillators

Formalization of Section 5 (``, lines 1360–1520 of
`main.tex`, `arXiv:2106.00658`) under standard Lean axioms:

1. **Controlled harmonic oscillator system**: first-order state-space realization
   `(harmonicOscillatorA g k θ, harmonicOscillatorB g θ)`, ODE equivalence
   `harmonicOscillator_firstOrder_iff`, pointwise controllability characterization
   `harmonicOscillator_isControllable_iff`, characteristic polynomial
   `harmonicOscillator_charpoly`, and exact forced polynomial response formula
   `harmonicOscillator_polyForcedResponse`.
2. **Feedback gain criteria for uniform ensemble reachability**: repaired Proposition 1
   (`harmonicOscillator_uer_of_gt`) and remark (`harmonicOscillator_uer_of_lt`) establishing all
   four uniform ensemble reachability properties on `Set.Icc (-θstar) θstar` (`0 < θstar`) under
   non-vanishing `g` and `g'`, together with the `C^∞` strictly monotone counterexample
   `prop1_strictMono_deriv_zero_counterexample` showing `g' ≠ 0` cannot be omitted.
3. **Interval Lipschitz calculus and sharpness witnesses**: compact-interval specializations of
   composition, product, reciprocal, and inverse Lipschitz estimates (`lipschitz_comp_Icc`,
   `lipschitz_mul_Icc`, `lipschitz_inv_Icc`, `lipschitz_invFunOn_Icc`) with the zero-function
   and cubic-inverse sharpness counterexamples (`lemma2_ii_zero_counterexample`,
   `lemma2_iv_cubic_counterexample`).
4. **Quantitative Bernstein error estimates and literal-formula counterexamples**: repaired
   Proposition 2 (`harmonicOscillator_bernstein_error_estimate`, both the sharp Lipschitz rate and
   the repaired paper RHS with factor `M_g`) and both literal-formula counterexamples
   (`prop2_neg_g_counterexample` for `g < 0` and `prop2_large_pos_g_counterexample` via
   degree-`8` Chebyshev oscillation for `g(θ) = 10000 + θ`).
5. **Zero-gain open-loop obstruction**: `harmonicOscillator_not_uer_zero_gain` proving that
   pure open-loop control `k = 0` is never uniformly ensemble reachable on `[-θstar, θstar]`.

## Main declarations

* `harmonicOscillatorA`, `harmonicOscillatorB`, `harmonicOscillator_firstOrder_iff`,
  `harmonicOscillator_isControllable_iff`, `harmonicOscillator_charpoly`,
  `harmonicOscillator_poly_natDegree_le`, `harmonicOscillator_polyForcedResponse`.
* `harmonicOscillator_uer_of_gt`, `harmonicOscillator_uer_of_lt`,
  `prop1_strictMono_deriv_zero_counterexample`.
* `lipschitz_comp_Icc`, `lipschitz_mul_Icc`, `lipschitz_mul_Icc_pos`,
  `lemma2_ii_zero_counterexample`, `lipschitz_inv_Icc`, `lipschitz_invFunOn_Icc`,
  `lemma2_iv_cubic_counterexample`.
* `harmonicOscillator_bernstein_error_estimate`,
  `harmonicOscillator_bernstein_error_estimate_of_gt_max`, `prop2_neg_g_counterexample`,
  `prop2_large_pos_g_counterexample`.
* `harmonicOscillator_not_uer_zero_gain`.

## Formalization Notes

* In `prop:ex-k` (line 1384) and `lem:Lipschitz` (iv) (line 1417), `g ∈ C^1` strictly monotone
  does not imply `g' ≠ 0` everywhere (`prop1_strictMono_deriv_zero_counterexample`,
  `lemma2_iv_cubic_counterexample`); we add the explicit hypothesis `∀ θ ∈ P, g' θ ≠ 0`.
* In `lem:Lipschitz` (ii) (line 1415), `L_f > 0` and `L_g > 0` do not imply
  `L_f M_g + L_g M_f > 0` when `f = g = 0` (`lemma2_ii_zero_counterexample`).
* In `prop:osci-feedback-k-estimate` (lines 1450, 1455, 1463, 1507–1512), `θ* / min |g|` does
  not guarantee `k g(θ) - θ^2 > 0` when `θ* > 1` or `g < 0`, and the leading factor `1 / g(-θ*)`
  should be `M_g = max_{θ ∈ P} |g(θ)|` (`prop2_neg_g_counterexample`,
  `prop2_large_pos_g_counterexample`). The repaired Bernstein proof works directly for all
  `k > max (2θ / g'(θ))` (and hence for `k > max {θ* / m_g, max 2θ / g'(θ)}`) with factor `M_g`.
-/

public section

namespace Papers.arxiv_2106_00658

open Matrix
open scoped NNReal

/-! ### 1. Controlled Harmonic Oscillator System and Polynomial Response -/

section HarmonicSystem

/-- First-order closed-loop state matrix `A_k(θ)` for the feedback-controlled harmonic oscillator
with gain `k` and input coefficient function `g`. -/
@[expose] def harmonicOscillatorA (g : ℝ → ℝ) (k θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then k * g θ - θ ^ 2 else 0

/-- Definitional unfolding of `harmonicOscillatorA`. -/
theorem harmonicOscillatorA_def (g : ℝ → ℝ) (k θ : ℝ) :
    harmonicOscillatorA g k θ =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then k * g θ - θ ^ 2 else 0 := rfl

/-- Coordinate evaluation of `harmonicOscillatorA`. -/
@[simp, grind =]
theorem harmonicOscillatorA_apply (g : ℝ → ℝ) (k θ : ℝ) (i j : Fin 2) :
    harmonicOscillatorA g k θ i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then k * g θ - θ ^ 2 else 0 := rfl

/-- Input vector `b_g(θ) = (0, g(θ))^T` for the controlled harmonic oscillator. -/
@[expose] def harmonicOscillatorB (g : ℝ → ℝ) (θ : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then g θ else 0

/-- Definitional unfolding of `harmonicOscillatorB`. -/
theorem harmonicOscillatorB_def (g : ℝ → ℝ) (θ : ℝ) :
    harmonicOscillatorB g θ = Matrix.of fun i _ ↦ if i = 1 then g θ else 0 := rfl

/-- Coordinate evaluation of `harmonicOscillatorB`. -/
@[simp, grind =]
theorem harmonicOscillatorB_apply (g : ℝ → ℝ) (θ : ℝ) (i : Fin 2) (j : Fin 1) :
    harmonicOscillatorB g θ i j = if i = 1 then g θ else 0 := rfl

private lemma continuous_harmonicOscillatorA {P : Type*} [TopologicalSpace P]
    {g : ℝ → ℝ} {val : P → ℝ} (hval : Continuous val) (hg : Continuous (fun θ ↦ g (val θ)))
    (k : ℝ) : Continuous fun θ : P ↦ harmonicOscillatorA g k (val θ) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [harmonicOscillatorA_apply]
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_const.mul hg).sub (hval.pow 2)
  · exact continuous_const

private lemma continuous_harmonicOscillatorB {P : Type*} [TopologicalSpace P]
    {g : ℝ → ℝ} {val : P → ℝ} (hg : Continuous (fun θ ↦ g (val θ))) :
    Continuous fun θ : P ↦ harmonicOscillatorB g (val θ) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [harmonicOscillatorB_apply]
  · exact continuous_const
  · exact hg

/-- Equivalence between the second-order scalar harmonic oscillator ODE
`y'' + θ^2 y = g(θ)(k y + u)` and its two-dimensional first-order linear system realization
`(harmonicOscillatorA g k θ, harmonicOscillatorB g θ)`. -/
theorem harmonicOscillator_firstOrder_iff (g : ℝ → ℝ) (k θ : ℝ) (y v u : ℝ → ℝ) (t : ℝ) :
    (HasDerivAt y (v t) t ∧ HasDerivAt v (g θ * (k * y t + u t) - θ ^ 2 * y t) t) ↔
      HasDerivAt (fun s ↦ ![y s, v s])
        (harmonicOscillatorA g k θ *ᵥ ![y t, v t] +
          harmonicOscillatorB g θ *ᵥ ![u t]) t := by
  have hrhs0 :
      (harmonicOscillatorA g k θ *ᵥ ![y t, v t] + harmonicOscillatorB g θ *ᵥ ![u t]) 0 =
        v t := by simp [Matrix.mulVec, dotProduct]
  have hrhs1 :
      (harmonicOscillatorA g k θ *ᵥ ![y t, v t] + harmonicOscillatorB g θ *ᵥ ![u t]) 1 =
        g θ * (k * y t + u t) - θ ^ 2 * y t := by
    simp [Matrix.mulVec, dotProduct]
    ring
  rw [hasDerivAt_pi]
  constructor
  · rintro ⟨hy, hv⟩ i
    fin_cases i
    · simpa [hrhs0] using hy
    · simpa [hrhs1] using hv
  · intro h
    exact ⟨by simpa [hrhs0] using h 0, by simpa [hrhs1] using h 1⟩

/-- Pointwise controllability characterization for `(harmonicOscillatorA g k θ,
harmonicOscillatorB g θ)`: the pair is controllable if and only if `g θ ≠ 0`. -/
theorem harmonicOscillator_isControllable_iff (g : ℝ → ℝ) (k θ : ℝ) :
    IsControllable (harmonicOscillatorA g k θ) (harmonicOscillatorB g θ) ↔ g θ ≠ 0 := by
  have hB : harmonicOscillatorB g θ = Matrix.replicateCol (Fin 1) ![0, g θ] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hB, ← det_singleInputReachabilityMatrix_ne_zero_iff_isControllable, Matrix.det_fin_two]
  have hdet :
      singleInputReachabilityMatrix (harmonicOscillatorA g k θ) ![0, g θ] 0 0 *
          singleInputReachabilityMatrix (harmonicOscillatorA g k θ) ![0, g θ] 1 1 -
        singleInputReachabilityMatrix (harmonicOscillatorA g k θ) ![0, g θ] 0 1 *
          singleInputReachabilityMatrix (harmonicOscillatorA g k θ) ![0, g θ] 1 0 =
      -(g θ ^ 2) := by
    simp [singleInputReachabilityMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hdet, neg_ne_zero, sq_eq_zero_iff.ne]

/-- Exact characteristic polynomial of `harmonicOscillatorA g k θ`:
`z^2 - (k g(θ) - θ^2)`. -/
theorem harmonicOscillator_charpoly (g : ℝ → ℝ) (k θ : ℝ) :
    (harmonicOscillatorA g k θ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (k * g θ - θ ^ 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp
  ring

/-- Degree bound for even-odd polynomial combinations `q(X^2) + r(X^2) * X`. -/
theorem harmonicOscillator_poly_natDegree_le (q r : Polynomial ℝ) :
    (q.comp (Polynomial.X ^ 2) + r.comp (Polynomial.X ^ 2) * Polynomial.X).natDegree ≤
      2 * max q.natDegree r.natDegree + 1 := by
  have h1 : (q.comp (Polynomial.X ^ 2)).natDegree ≤ 2 * max q.natDegree r.natDegree + 1 := by
    have hcomp := Polynomial.natDegree_comp_le (p := q) (q := Polynomial.X ^ 2)
    rw [Polynomial.natDegree_X_pow] at hcomp
    have := le_max_left q.natDegree r.natDegree
    omega
  have h2 : (r.comp (Polynomial.X ^ 2) * Polynomial.X).natDegree ≤
      2 * max q.natDegree r.natDegree + 1 := by
    have hmul := Polynomial.natDegree_mul_le (p := r.comp (Polynomial.X ^ 2)) (q := Polynomial.X)
    have hcomp := Polynomial.natDegree_comp_le (p := r) (q := Polynomial.X ^ 2)
    rw [Polynomial.natDegree_X_pow] at hcomp
    rw [Polynomial.natDegree_X] at hmul
    have := le_max_right q.natDegree r.natDegree
    omega
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)

/-- Exact polynomial forced response of `(harmonicOscillatorA g k θ, harmonicOscillatorB g θ)`
on `p = q(X^2) + r(X^2) * X`: `p(A_k(θ)) b_g(θ) = (g(θ) r(h_k(θ)), g(θ) q(h_k(θ)))^T`. -/
theorem harmonicOscillator_polyForcedResponse (g : ℝ → ℝ) (k θ : ℝ) (q r : Polynomial ℝ) :
    let p := q.comp (Polynomial.X ^ 2) + r.comp (Polynomial.X ^ 2) * Polynomial.X
    polyForcedResponse (harmonicOscillatorA g k θ) (harmonicOscillatorB g θ) (fun _ ↦ p) =
      ![g θ * r.eval (k * g θ - θ ^ 2), g θ * q.eval (k * g θ - θ ^ 2)] := by
  intro p
  let A := harmonicOscillatorA g k θ
  let B := harmonicOscillatorB g θ
  let h : ℝ := k * g θ - θ ^ 2
  have hAsq : A ^ 2 = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) h := by
    rw [sq, Algebra.algebraMap_eq_smul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, h, Matrix.mul_apply]
  have haeval_sq : ∀ s : Polynomial ℝ,
      Polynomial.aeval A (s.comp (Polynomial.X ^ 2)) =
        (s.eval h) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun s ↦ by
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hAsq,
      Polynomial.aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      Polynomial.coe_aeval_eq_eval]
  have hBcol : B.col 0 = ![0, g θ] := by ext i; fin_cases i <;> simp [B]
  have hABcol : A *ᵥ B.col 0 = ![g θ, 0] := by
    rw [hBcol]; ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
  rw [polyForcedResponse_fin_one]
  dsimp [p]
  rw [map_add, map_mul, Polynomial.aeval_X, add_mulVec, haeval_sq q, haeval_sq r,
    ← Matrix.mulVec_mulVec, hABcol, hBcol, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec]
  ext i
  fin_cases i <;> simp [h, smul_eq_mul, mul_comm]

private lemma poly_eq_comp_sq_add_mul_X {n : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * n + 1) :
    ∃ q r : Polynomial ℝ, q.natDegree ≤ n ∧ r.natDegree ≤ n ∧
      p = q.comp (Polynomial.X ^ 2) + r.comp (Polynomial.X ^ 2) * Polynomial.X := by
  let q : Polynomial ℝ :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.C (p.coeff (2 * i)) * Polynomial.X ^ i
  let r : Polynomial ℝ :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.C (p.coeff (2 * i + 1)) * Polynomial.X ^ i
  have hdeg : ∀ c : ℕ → ℝ,
      (∑ i ∈ Finset.range (n + 1), Polynomial.C (c i) * Polynomial.X ^ i).natDegree ≤ n :=
    fun c ↦ Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans <|
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ⟨q, r, hdeg _, hdeg _, ?_⟩
  have hq_comp : q.comp (Polynomial.X ^ 2) =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (p.coeff (2 * i)) * Polynomial.X ^ (2 * i) := by
    simp only [q, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
  have hr_comp : r.comp (Polynomial.X ^ 2) * Polynomial.X =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (p.coeff (2 * i + 1)) * Polynomial.X ^ (2 * i + 1) := by
    simp only [r, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Finset.sum_mul, mul_assoc, ← pow_succ]
  ext m
  rw [Polynomial.coeff_add, hq_comp, hr_comp, ← Polynomial.lcoeff_apply (R := ℝ),
    ← Polynomial.lcoeff_apply (R := ℝ), ← Polynomial.lcoeff_apply (R := ℝ), map_sum, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hodd0 : (∑ i ∈ Finset.range (n + 1),
        if j + j = 2 * i + 1 then p.coeff (2 * i + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hodd0, add_zero]
    by_cases hj : j < n + 1
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
        (fun h ↦ (h (Finset.mem_range.mpr hj)).elim)]
      simp [two_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := Finset.mem_range.mp hi; omega]
  · have heven0 : (∑ i ∈ Finset.range (n + 1),
        if 2 * j + 1 = 2 * i then p.coeff (2 * i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [heven0, zero_add]
    by_cases hj : j < n + 1
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
        (fun h ↦ (h (Finset.mem_range.mpr hj)).elim)]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := Finset.mem_range.mp hi; omega]

end HarmonicSystem

/-! ### 2. Feedback Gain Reachability Criteria and Monotonicity Counterexample -/

section PropositionOne

private lemma harmonicOscillatorH_props {θstar k : ℝ} (hθ : 0 < θstar) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-θstar) θstar))
    (hg' : ContinuousOn g' (Set.Icc (-θstar) θstar))
    (hderiv : ∀ θ ∈ Set.Ioo (-θstar) θstar, HasDerivAt g (g' θ) θ)
    (hh'0 : ∀ θ ∈ Set.Icc (-θstar) θstar, k * g' θ - 2 * θ ≠ 0) :
    let P := Set.Icc (-θstar) θstar
    let h : ℝ → ℝ := fun θ ↦ k * g θ - θ ^ 2
    let a_k : ℝ := min (h (-θstar)) (h θstar)
    let b_k : ℝ := max (h (-θstar)) (h θstar)
    ContinuousOn h P ∧ ContinuousOn (fun θ ↦ k * g' θ - 2 * θ) P ∧
      (∀ θ ∈ Set.Ioo (-θstar) θstar, HasDerivAt h (k * g' θ - 2 * θ) θ) ∧
      a_k < b_k ∧ h '' P = Set.Icc a_k b_k ∧ Set.InjOn h P ∧
      (∀ z ∈ Set.Icc a_k b_k, Function.invFunOn h P z ∈ P) ∧
      ContinuousOn (Function.invFunOn h P) (Set.Icc a_k b_k) := by
  intro P h a_k b_k
  have hab : -θstar < θstar := by linarith
  have hh_cont : ContinuousOn h P :=
    (continuousOn_const.mul hg).sub (continuous_id.pow 2).continuousOn
  have hh'_cont : ContinuousOn (fun θ ↦ k * g' θ - 2 * θ) P :=
    (continuousOn_const.mul hg').sub (continuous_const.mul continuous_id).continuousOn
  have hh_deriv : ∀ θ ∈ Set.Ioo (-θstar) θstar, HasDerivAt h (k * g' θ - 2 * θ) θ :=
    fun θ hmem ↦ ((hderiv θ hmem).const_mul k).sub (by simpa using hasDerivAt_pow 2 θ)
  have hma := Real.strictMonoOn_or_strictAntiOn_of_continuousOn_deriv_ne_zero hab hh_cont hh'_cont
    hh_deriv hh'0
  have ha_lt_b : a_k < b_k := by
    rcases hma with ⟨_, hmono, _⟩ | ⟨_, hanti, _⟩
    · have hlt := hmono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
      simpa [a_k, b_k, min_eq_left hlt.le, max_eq_right hlt.le] using hlt
    · have hlt := hanti (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
      simpa [a_k, b_k, min_eq_right hlt.le, max_eq_left hlt.le] using hlt
  have himg : h '' P = Set.Icc a_k b_k := by
    rcases hma with ⟨_, hmono, heq⟩ | ⟨_, hanti, heq⟩
    · have hle := (hmono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab).le
      simpa [a_k, b_k, min_eq_left hle, max_eq_right hle] using heq
    · have hle := (hanti (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab).le
      simpa [a_k, b_k, min_eq_right hle, max_eq_left hle] using heq
  have hinj : Set.InjOn h P := by
    rcases hma with ⟨_, hmono, _⟩ | ⟨_, hanti, _⟩
    · exact hmono.injOn
    · exact hanti.injOn
  have hinv_lip :=
    Real.lipschitzOnWith_invFunOn_of_deriv_ne_zero hab hh_cont hh'_cont hh_deriv hh'0
  rw [himg] at hinv_lip
  have hinv_mem : ∀ z ∈ Set.Icc a_k b_k, Function.invFunOn h P z ∈ P := fun z hz ↦ by
    rw [← himg] at hz
    rcases hz with ⟨x, hx, rfl⟩
    exact Function.invFunOn_apply_mem hx
  exact ⟨hh_cont, hh'_cont, hh_deriv, ha_lt_b, himg, hinj, hinv_mem, hinv_lip.continuousOn⟩

private lemma h_deriv_ne_zero_of_sSup_lt {θstar k : ℝ} (hθ : 0 < θstar) {g' : ℝ → ℝ}
    (hg' : ContinuousOn g' (Set.Icc (-θstar) θstar))
    (hg'0 : ∀ θ ∈ Set.Icc (-θstar) θstar, g' θ ≠ 0)
    (hk : sSup ((fun θ ↦ 2 * θ / g' θ) '' Set.Icc (-θstar) θstar) < k) :
    0 < k ∧ ∀ θ ∈ Set.Icc (-θstar) θstar, k * g' θ - 2 * θ ≠ 0 := by
  have hbdd : BddAbove ((fun θ ↦ 2 * θ / g' θ) '' Set.Icc (-θstar) θstar) :=
    isCompact_Icc.bddAbove_image ((continuous_const.mul continuous_id).continuousOn.div hg' hg'0)
  have hk0 : 0 < k := by
    have h0_le : 2 * (0 : ℝ) / g' 0 ≤ sSup ((fun θ ↦ 2 * θ / g' θ) '' Set.Icc (-θstar) θstar) :=
      le_csSup hbdd ⟨0, ⟨by linarith, hθ.le⟩, rfl⟩
    rw [mul_zero, zero_div] at h0_le
    exact h0_le.trans_lt hk
  refine ⟨hk0, fun θ hmem heq ↦ ?_⟩
  have hlt : 2 * θ / g' θ < k := (le_csSup hbdd ⟨θ, hmem, rfl⟩).trans_lt hk
  have hdiv : 2 * θ / g' θ = k := (div_eq_iff (hg'0 θ hmem)).mpr (by linarith)
  linarith

private lemma uer_of_deriv_ne_zero {θstar k : ℝ} (hθ : 0 < θstar) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-θstar) θstar))
    (hg' : ContinuousOn g' (Set.Icc (-θstar) θstar))
    (hderiv : ∀ θ ∈ Set.Ioo (-θstar) θstar, HasDerivAt g (g' θ) θ)
    (hg0 : ∀ θ ∈ Set.Icc (-θstar) θstar, g θ ≠ 0)
    (hh'0 : ∀ θ ∈ Set.Icc (-θstar) θstar, k * g' θ - 2 * θ ≠ 0) :
    IsPolynomialEnsembleReachable (fun θ : Set.Icc (-θstar) θstar ↦ harmonicOscillatorA g k θ)
        (fun θ : Set.Icc (-θstar) θstar ↦ harmonicOscillatorB g θ) ∧
      IsDiscreteUniformEnsembleReachable
        (fun θ : Set.Icc (-θstar) θstar ↦ harmonicOscillatorA g k θ)
        (fun θ : Set.Icc (-θstar) θstar ↦ harmonicOscillatorB g θ) ∧
      IsContinuousUniformEnsembleReachable
        (fun θ : Set.Icc (-θstar) θstar ↦ harmonicOscillatorA g k θ)
        (fun θ : Set.Icc (-θstar) θstar ↦ harmonicOscillatorB g θ) ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T
        (fun θ : Set.Icc (-θstar) θstar ↦ harmonicOscillatorA g k θ)
        (fun θ : Set.Icc (-θstar) θstar ↦ harmonicOscillatorB g θ) := by
  let P := Set.Icc (-θstar) θstar
  let A : P → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦ harmonicOscillatorA g k θ
  let B : P → Matrix (Fin 2) (Fin 1) ℝ := fun θ ↦ harmonicOscillatorB g θ
  have h0_mem : (0 : ℝ) ∈ P := ⟨by linarith, hθ.le⟩
  have : CompactSpace P := isCompact_iff_compactSpace.mp isCompact_Icc
  let h : ℝ → ℝ := fun θ ↦ k * g θ - θ ^ 2
  let a_k : ℝ := min (h (-θstar)) (h θstar)
  let b_k : ℝ := max (h (-θstar)) (h θstar)
  obtain ⟨_, _, _, ha_lt_b, himg, hinj, hinv_mem, hinv_cont⟩ :=
    harmonicOscillatorH_props hθ hg hg' hderiv hh'0
  let M_g : ℝ := sSup ((fun θ ↦ |g θ|) '' P)
  have hMg_pos : 0 < M_g :=
    (abs_pos.mpr (hg0 0 h0_mem)).trans_le (Real.abs_le_sSup_abs_image isCompact_Icc hg h0_mem)
  let ι : ℝ → P := fun z ↦
    if hz : Function.invFunOn h P z ∈ P then ⟨Function.invFunOn h P z, hz⟩ else ⟨0, h0_mem⟩
  have hι_eq : ∀ z ∈ Set.Icc a_k b_k, (ι z : ℝ) = Function.invFunOn h P z := fun z hz ↦ by
    dsimp only [ι]
    split_ifs with hmem
    · rfl
    · exact (hmem (hinv_mem z hz)).elim
  have hι_cont : ContinuousOn ι (Set.Icc a_k b_k) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : (Set.Icc a_k b_k).domRestrict ι =
        fun z : Set.Icc a_k b_k ↦ ⟨Function.invFunOn h P z.1, hinv_mem z.1 z.2⟩ := by
      ext z; exact hι_eq z.1 z.2
    rw [hsub]
    exact (continuousOn_iff_continuous_domRestrict.mp hinv_cont).subtype_mk _
  have hι_h : ∀ θ : P, ι (h θ.1) = θ := fun θ ↦ Subtype.ext <| by
    rw [hι_eq _ (himg ▸ Set.mem_image_of_mem h θ.2), hinj.leftInvOn_invFunOn θ.2]
  have hpoly : IsPolynomialEnsembleReachable A B := by
    intro f ε hε
    let φ : Fin 2 → ℝ → ℝ := fun i z ↦ f (ι z) i / g (ι z).1
    have hφ_cont : ∀ i : Fin 2, ContinuousOn (φ i) (Set.Icc a_k b_k) := fun i ↦
      ((continuous_apply i).comp_continuousOn (f.continuous.comp_continuousOn hι_cont)).div
        (hg.comp (continuous_subtype_val.comp_continuousOn hι_cont) fun z _ ↦ (ι z).2)
        fun z _ ↦ hg0 _ (ι z).2
    let δ : ℝ := ε / (2 * M_g)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp <| Metric.tendstoUniformlyOn_iff.mp
      (Polynomial.tendstoUniformlyOn_intervalBernsteinApprox (a := a_k) (b := b_k) ha_lt_b
        (hφ_cont 0)) δ hδ
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp <| Metric.tendstoUniformlyOn_iff.mp
      (Polynomial.tendstoUniformlyOn_intervalBernsteinApprox (a := a_k) (b := b_k) ha_lt_b
        (hφ_cont 1)) δ hδ
    let N : ℕ := max N₀ N₁
    let r : Polynomial ℝ := Polynomial.intervalBernsteinPoly a_k b_k N (φ 0)
    let q : Polynomial ℝ := Polynomial.intervalBernsteinPoly a_k b_k N (φ 1)
    let p : Polynomial ℝ := q.comp (Polynomial.X ^ 2) + r.comp (Polynomial.X ^ 2) * Polynomial.X
    refine ⟨fun _ ↦ p, ε / 2, half_lt_self hε, fun θ ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (half_pos hε).le]
    have hmem : h θ.1 ∈ Set.Icc a_k b_k := himg ▸ Set.mem_image_of_mem h θ.2
    have hresp := harmonicOscillator_polyForcedResponse g k θ.1 q r
    have hcoord : ∀ (i : Fin 2) (s : Polynomial ℝ),
        |s.eval (h θ.1) - φ i (h θ.1)| < δ → |g θ.1 * s.eval (h θ.1) - f θ i| ≤ ε / 2 :=
      fun i s hs ↦ by
        have hgne : g θ.1 ≠ 0 := hg0 θ.1 θ.2
        have hdiff : g θ.1 * s.eval (h θ.1) - f θ i = g θ.1 * (s.eval (h θ.1) - φ i (h θ.1)) := by
          dsimp [φ]; rw [hι_h θ]; field_simp
        rw [hdiff, abs_mul]
        calc
          |g θ.1| * |s.eval (h θ.1) - φ i (h θ.1)|
              ≤ M_g * δ := mul_le_mul (Real.abs_le_sSup_abs_image isCompact_Icc hg θ.2) hs.le
                (abs_nonneg _) hMg_pos.le
          _ = (M_g / M_g) * (ε / 2) := by dsimp [δ]; ring
          _ = ε / 2 := by rw [div_self hMg_pos.ne', one_mul]
    intro i
    fin_cases i
    · change |(polyForcedResponse (A θ) (B θ) (fun _ ↦ p) - f θ) 0| ≤ ε / 2
      rw [Pi.sub_apply, hresp, Matrix.cons_val_zero]
      have h0 := hN₀ N (le_max_left N₀ N₁) (h θ.1) hmem
      rw [Real.dist_eq, abs_sub_comm, ← Polynomial.eval_intervalBernsteinPoly] at h0
      exact hcoord 0 r h0
    · change |(polyForcedResponse (A θ) (B θ) (fun _ ↦ p) - f θ) 1| ≤ ε / 2
      rw [Pi.sub_apply, hresp, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h1 := hN₁ N (le_max_right N₀ N₁) (h θ.1) hmem
      rw [Real.dist_eq, abs_sub_comm, ← Polynomial.eval_intervalBernsteinPoly] at h1
      exact hcoord 1 q h1
  have hA_cont : Continuous A :=
    continuous_harmonicOscillatorA continuous_subtype_val
      (hg.comp_continuous continuous_subtype_val Subtype.prop) k
  have hB_cont : Continuous B :=
    continuous_harmonicOscillatorB (hg.comp_continuous continuous_subtype_val Subtype.prop)
  exact ⟨hpoly, Matrix.isDiscreteUniformEnsembleReachable_of_poly hpoly,
    ((Matrix.uniformEnsembleReachability_tfae hA_cont hB_cont zero_lt_one).out 4 2).mp hpoly,
    fun T hT ↦ ((Matrix.uniformEnsembleReachability_tfae hA_cont hB_cont hT).out 4 1).mp hpoly⟩

/-- Repaired sufficiency criterion for uniform ensemble reachability of feedback-controlled
harmonic oscillators on `[-θstar, θstar]`: if `g ∈ C^1` is zero-free and has non-vanishing
derivative `g' ≠ 0` on `[-θstar, θstar]`, then for all `k > max_{θ ∈ P} (2θ / g'(θ))` the
closed-loop ensemble satisfies polynomial, discrete, continuous, and fixed-horizon uniform
ensemble reachability. -/
theorem harmonicOscillator_uer_of_gt {θstar : ℝ} (hθ : 0 < θstar) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-θstar) θstar))
    (hg' : ContinuousOn g' (Set.Icc (-θstar) θstar))
    (hderiv : ∀ θ ∈ Set.Ioo (-θstar) θstar, HasDerivAt g (g' θ) θ)
    (hg0 : ∀ θ ∈ Set.Icc (-θstar) θstar, g θ ≠ 0)
    (hg'0 : ∀ θ ∈ Set.Icc (-θstar) θstar, g' θ ≠ 0)
    {k : ℝ} (hk : sSup ((fun θ ↦ 2 * θ / g' θ) '' Set.Icc (-θstar) θstar) < k) :
    let P := Set.Icc (-θstar) θstar
    let A : P → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦ harmonicOscillatorA g k θ
    let B : P → Matrix (Fin 2) (Fin 1) ℝ := fun θ ↦ harmonicOscillatorB g θ
    IsPolynomialEnsembleReachable A B ∧ IsDiscreteUniformEnsembleReachable A B ∧
      IsContinuousUniformEnsembleReachable A B ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T A B :=
  uer_of_deriv_ne_zero hθ hg hg' hderiv hg0 (h_deriv_ne_zero_of_sSup_lt hθ hg' hg'0 hk).2

/-- Dual sufficiency criterion for negative gains: under the same hypotheses, for all
`k < min_{θ ∈ P} (2θ / g'(θ))` the closed-loop harmonic oscillator ensemble satisfies all four
uniform ensemble reachability properties. -/
theorem harmonicOscillator_uer_of_lt {θstar : ℝ} (hθ : 0 < θstar) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-θstar) θstar))
    (hg' : ContinuousOn g' (Set.Icc (-θstar) θstar))
    (hderiv : ∀ θ ∈ Set.Ioo (-θstar) θstar, HasDerivAt g (g' θ) θ)
    (hg0 : ∀ θ ∈ Set.Icc (-θstar) θstar, g θ ≠ 0)
    (hg'0 : ∀ θ ∈ Set.Icc (-θstar) θstar, g' θ ≠ 0)
    {k : ℝ} (hk : k < sInf ((fun θ ↦ 2 * θ / g' θ) '' Set.Icc (-θstar) θstar)) :
    let P := Set.Icc (-θstar) θstar
    let A : P → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦ harmonicOscillatorA g k θ
    let B : P → Matrix (Fin 2) (Fin 1) ℝ := fun θ ↦ harmonicOscillatorB g θ
    IsPolynomialEnsembleReachable A B ∧ IsDiscreteUniformEnsembleReachable A B ∧
      IsContinuousUniformEnsembleReachable A B ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T A B := by
  have hbdd : BddBelow ((fun θ ↦ 2 * θ / g' θ) '' Set.Icc (-θstar) θstar) :=
    isCompact_Icc.bddBelow_image ((continuous_const.mul continuous_id).continuousOn.div hg' hg'0)
  have hh'0 : ∀ θ ∈ Set.Icc (-θstar) θstar, k * g' θ - 2 * θ ≠ 0 := fun θ hmem heq ↦ by
    have hlt : k < 2 * θ / g' θ := hk.trans_le (csInf_le hbdd ⟨θ, hmem, rfl⟩)
    have hdiv : 2 * θ / g' θ = k := (div_eq_iff (hg'0 θ hmem)).mpr (by linarith)
    linarith
  exact uer_of_deriv_ne_zero hθ hg hg' hderiv hg0 hh'0

private lemma harmonicOscillatorA_complex_spectrum_of_sq {g : ℝ → ℝ} {k θ : ℝ} {z : ℂ}
    (hz : z ^ 2 = ((k * g θ - θ ^ 2 : ℝ) : ℂ)) :
    z ∈ spectrum ℂ ((harmonicOscillatorA g k θ).map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.map_apply,
    harmonicOscillatorA_apply, Complex.coe_algebraMap]
  norm_num
  push_cast at hz
  linear_combination hz

private lemma not_uer_of_same_h {θstar k : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-θstar) θstar))
    {θ₁ θ₂ : Set.Icc (-θstar) θstar} (hne : θ₁ ≠ θ₂)
    (heq : k * g θ₁.1 - θ₁.1 ^ 2 = k * g θ₂.1 - θ₂.1 ^ 2) :
    let P := Set.Icc (-θstar) θstar
    let A : P → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦ harmonicOscillatorA g k θ.1
    let B : P → Matrix (Fin 2) (Fin 1) ℝ := fun θ ↦ harmonicOscillatorB g θ.1
    ¬ IsPolynomialEnsembleReachable A B ∧ ¬ IsDiscreteUniformEnsembleReachable A B ∧
      ¬ IsContinuousUniformEnsembleReachable A B ∧
      ¬ ∃ T : ℝ, IsContinuousUniformEnsembleReachableAt T A B := by
  intro P A B
  obtain ⟨z, hz₂⟩ : ∃ z : ℂ, z ^ 2 = ((k * g θ₂.1 - θ₂.1 ^ 2 : ℝ) : ℂ) := by
    by_cases h0 : 0 ≤ k * g θ₂.1 - θ₂.1 ^ 2
    · exact ⟨Real.sqrt (k * g θ₂.1 - θ₂.1 ^ 2), by exact_mod_cast Real.sq_sqrt h0⟩
    · refine ⟨Complex.I * Real.sqrt (-(k * g θ₂.1 - θ₂.1 ^ 2)), ?_⟩
      rw [mul_pow, Complex.I_sq, neg_one_mul]
      have hsq : (Real.sqrt (-(k * g θ₂.1 - θ₂.1 ^ 2)) : ℂ) ^ 2 =
          ((-(k * g θ₂.1 - θ₂.1 ^ 2) : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt (by linarith)
      rw [hsq]; push_cast; ring
  have hnot_disj : ¬ Disjoint (spectrum ℂ ((A θ₁).map (algebraMap ℝ ℂ)))
      (spectrum ℂ ((A θ₂).map (algebraMap ℝ ℂ))) :=
    Set.not_disjoint_iff.mpr ⟨z,
      harmonicOscillatorA_complex_spectrum_of_sq (hz₂.trans (congrArg Complex.ofReal heq.symm)),
      harmonicOscillatorA_complex_spectrum_of_sq hz₂⟩
  have : CompactSpace P := isCompact_iff_compactSpace.mp isCompact_Icc
  have hA_cont : Continuous A :=
    continuous_harmonicOscillatorA continuous_subtype_val
      (hg.comp_continuous continuous_subtype_val Subtype.prop) k
  have hB_cont : Continuous B :=
    continuous_harmonicOscillatorB (hg.comp_continuous continuous_subtype_val Subtype.prop)
  exact ⟨fun hr ↦ hnot_disj (hr.disjoint_spectrum_complex_of_fin_one hne),
    fun hr ↦ hnot_disj (hr.disjoint_spectrum_complex_of_fin_one hne),
    fun hr ↦ hnot_disj (hr.disjoint_spectrum_complex_of_fin_one hA_cont hB_cont hne),
    fun ⟨_, hr⟩ ↦ hnot_disj (hr.disjoint_spectrum_complex_of_fin_one hA_cont hB_cont hne)⟩

/-- Smooth (`ContDiff ℝ ⊤`), strictly increasing, positive counterexample
`g(θ) = (θ - 1/2)^3 + 10` on `[-1, 1]` satisfying `g'(1/2) = 0` whose closed-loop harmonic
oscillator ensemble fails uniform ensemble reachability for arbitrarily large gains `k`. -/
theorem prop1_strictMono_deriv_zero_counterexample :
    let P := Set.Icc (-1 : ℝ) 1
    let g : ℝ → ℝ := fun θ ↦ (θ - 1 / 2) ^ 3 + 10
    ContDiff ℝ ⊤ g ∧ StrictMono g ∧ (∀ θ ∈ P, 0 < g θ) ∧ deriv g (1 / 2) = 0 ∧
      ∀ K : ℝ, ∃ k > K,
        ¬ IsPolynomialEnsembleReachable (fun θ : P ↦ harmonicOscillatorA g k θ)
            (fun θ : P ↦ harmonicOscillatorB g θ) ∧
        ¬ IsDiscreteUniformEnsembleReachable (fun θ : P ↦ harmonicOscillatorA g k θ)
            (fun θ : P ↦ harmonicOscillatorB g θ) ∧
        ¬ IsContinuousUniformEnsembleReachable (fun θ : P ↦ harmonicOscillatorA g k θ)
            (fun θ : P ↦ harmonicOscillatorB g θ) ∧
        ¬ ∃ T : ℝ, IsContinuousUniformEnsembleReachableAt T
            (fun θ : P ↦ harmonicOscillatorA g k θ) (fun θ : P ↦ harmonicOscillatorB g θ) := by
  intro P g
  have hsmooth : ContDiff ℝ ⊤ g :=
    ((contDiff_id.sub contDiff_const).pow 3).add contDiff_const
  have hstrict : StrictMono g := fun x y hxy ↦ by
    have hdiff : (y - 1 / 2) ^ 3 - (x - 1 / 2) ^ 3 =
        (y - x) * (((x - 1 / 2) + (y - 1 / 2) / 2) ^ 2 + 3 / 4 * (y - 1 / 2) ^ 2) := by ring
    have hsq_pos : 0 < ((x - 1 / 2) + (y - 1 / 2) / 2) ^ 2 + 3 / 4 * (y - 1 / 2) ^ 2 := by
      by_contra hnot
      have := not_lt.mp hnot
      have hy0 : y - 1 / 2 = 0 := by nlinarith [sq_nonneg ((x - 1 / 2) + (y - 1 / 2) / 2)]
      have hx0 : x - 1 / 2 = 0 := by nlinarith [sq_nonneg ((x - 1 / 2) + (y - 1 / 2) / 2), hy0]
      linarith
    dsimp [g]; linarith [mul_pos (sub_pos.mpr hxy) hsq_pos]
  have hgpos : ∀ θ ∈ P, 0 < g θ := fun θ hmem ↦ by
    dsimp [g]
    rcases le_total (θ - 1 / 2) 0 with hneg | hpos
    · have hpow : (1 / 2 - θ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by linarith [hmem.1]) 3
      linarith [show (1 / 2 - θ) ^ 3 = -((θ - 1 / 2) ^ 3) by ring,
        show (3 / 2 : ℝ) ^ 3 = 27 / 8 by norm_num]
    · nlinarith [pow_nonneg hpos 3]
  have hderiv_g : ∀ θ : ℝ, HasDerivAt g (3 * (θ - 1 / 2) ^ 2) θ := fun θ ↦ by
    simpa [g] using (((hasDerivAt_id θ).sub_const _).pow 3).add_const 10
  have hderiv_half : deriv g (1 / 2) = 0 := by rw [(hderiv_g (1 / 2)).deriv]; norm_num
  refine ⟨hsmooth, hstrict, hgpos, hderiv_half, fun K ↦ ?_⟩
  let k : ℝ := max K 3 + 1
  have hk3 : 3 < k := by dsimp [k]; linarith [le_max_right K 3]
  let h : ℝ → ℝ := fun θ ↦ k * g θ - θ ^ 2
  have hh_deriv : HasDerivAt h (-1) (1 / 2) := by
    convert ((hderiv_g (1 / 2)).const_mul k).sub (by simpa using hasDerivAt_pow 2 (1 / 2 : ℝ))
      using 1
    norm_num
  obtain ⟨δ, hδ_pos, hδ_lt⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hh_deriv.tendsto_slope_zero (1 / 2) (by norm_num)
  let η : ℝ := min (δ / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by norm_num)
  have hslope_lt : |(-η)⁻¹ * (h (1 / 2 + -η) - h (1 / 2)) - (-1)| < 1 / 2 := by
    have hdist : dist (-η) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have h1 := hδ_lt (neg_ne_zero.mpr hη_pos.ne') hdist
    rwa [Real.dist_eq, smul_eq_mul] at h1
  have hgt_half : h (1 / 2) < h (1 / 2 - η) := by
    have hquot : (-η)⁻¹ * (h (1 / 2 + -η) - h (1 / 2)) < 0 := by
      linarith [(abs_lt.mp hslope_lt).2]
    have hsub : 0 < h (1 / 2 + -η) - h (1 / 2) := by
      by_contra hle
      linarith [mul_nonneg_of_nonpos_of_nonpos (inv_lt_zero.mpr (neg_lt_zero.mpr hη_pos)).le
        (not_lt.mp hle)]
    rw [← sub_eq_add_neg] at hsub
    linarith
  have h0_lt_half : h 0 < h (1 / 2) := by
    have h0 : h 0 = 10 * k - k / 8 := by dsimp [h, g]; ring
    have h12 : h (1 / 2) = 10 * k - 1 / 4 := by dsimp [h, g]; ring
    linarith
  have hh_cont : Continuous h :=
    (continuous_const.mul hsmooth.continuous).sub (continuous_id.pow 2)
  obtain ⟨θ₁_val, hθ₁_mem, hθ₁_eq⟩ := intermediate_value_Icc
    (by linarith [min_le_right (δ / 2) (1 / 4)] : (0 : ℝ) ≤ 1 / 2 - η)
    hh_cont.continuousOn ⟨h0_lt_half.le, hgt_half.le⟩
  have hθ₁_lt : θ₁_val < 1 / 2 := lt_of_le_of_lt hθ₁_mem.2 (by linarith)
  let θ₁ : P := ⟨θ₁_val, ⟨by linarith [hθ₁_mem.1], by linarith [hθ₁_lt]⟩⟩
  let θ₂ : P := ⟨1 / 2, by norm_num [P]⟩
  have hne : θ₁ ≠ θ₂ := fun heq ↦ by
    have := congrArg Subtype.val heq; dsimp [θ₁, θ₂] at this; linarith
  exact ⟨k, by dsimp [k]; linarith [le_max_left K 3],
    not_uer_of_same_h hsmooth.continuous.continuousOn hne hθ₁_eq⟩

end PropositionOne

/-! ### 3. Compact-Interval Lipschitz Calculus and Sharpness Witnesses -/

section LemmaTwo

/-- Composition of Lipschitz functions on compact intervals: if `g` maps `[c, d]` into `[a, b]`,
then `f ∘ g` is `(Lf * Lg)`-Lipschitz on `[c, d]`. -/
theorem lipschitz_comp_Icc {a b c d : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ≥0}
    (hf : LipschitzOnWith Lf f (Set.Icc a b)) (hg : LipschitzOnWith Lg g (Set.Icc c d))
    (hmaps : g '' Set.Icc c d ⊆ Set.Icc a b) :
    LipschitzOnWith (Lf * Lg) (f ∘ g) (Set.Icc c d) :=
  hf.comp hg (Set.mapsTo_iff_image_subset.mpr hmaps)

/-- Product of Lipschitz functions on `[a, b]`: `f * g` is Lipschitz on `[a, b]` with constant
`Lf * M_g + Lg * M_f`, where `M_f = sSup (|f| '' [a, b])` and `M_g = sSup (|g| '' [a, b])`. -/
theorem lipschitz_mul_Icc {a b : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ≥0}
    (hf : LipschitzOnWith Lf f (Set.Icc a b)) (hg : LipschitzOnWith Lg g (Set.Icc a b)) :
    LipschitzOnWith
      (Real.toNNReal ((Lf : ℝ) * sSup ((fun x ↦ |g x|) '' Set.Icc a b) +
        (Lg : ℝ) * sSup ((fun x ↦ |f x|) '' Set.Icc a b)))
      (fun x ↦ f x * g x) (Set.Icc a b) :=
  Real.lipschitzOnWith_mul_sSup isCompact_Icc hf hg

/-- Repaired strict positivity of the product Lipschitz constant on `[a, b]`: holds when either
factor has strictly positive Lipschitz constant and the other factor is not identically zero. -/
theorem lipschitz_mul_Icc_pos {a b : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ≥0}
    (hf : LipschitzOnWith Lf f (Set.Icc a b)) (hg : LipschitzOnWith Lg g (Set.Icc a b))
    (hpos : (0 < Lf ∧ ∃ x ∈ Set.Icc a b, g x ≠ 0) ∨ (0 < Lg ∧ ∃ x ∈ Set.Icc a b, f x ≠ 0)) :
    0 < (Lf : ℝ) * sSup ((fun x ↦ |g x|) '' Set.Icc a b) +
      (Lg : ℝ) * sSup ((fun x ↦ |f x|) '' Set.Icc a b) :=
  Real.lipschitzOnWith_mul_sSup_pos isCompact_Icc hf hg hpos

/-- Zero-function counterexample: `f = g = 0` on `[0, 1]` both satisfy a Lipschitz condition
with positive constant `1`, yet `Lf * Mg + Lg * Mf = 0`. -/
theorem lemma2_ii_zero_counterexample :
    LipschitzOnWith (1 : ℝ≥0) (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (0 : ℝ) 1) ∧
      ((1 : ℝ) * sSup ((fun _ : ℝ ↦ |(0 : ℝ)|) '' Set.Icc (0 : ℝ) 1) +
        (1 : ℝ) * sSup ((fun _ : ℝ ↦ |(0 : ℝ)|) '' Set.Icc (0 : ℝ) 1)) = 0 :=
  Real.zero_mul_sSup_lipschitz_const_eq_zero

/-- Reciprocal of a zero-free Lipschitz function on a compact interval `[a, b]` (`a ≤ b`):
`fun x ↦ (f x)⁻¹` is Lipschitz on `[a, b]` with constant `Lf / m_f^2`. -/
theorem lipschitz_inv_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {Lf : ℝ≥0}
    (hf : LipschitzOnWith Lf f (Set.Icc a b)) (h0 : ∀ x ∈ Set.Icc a b, f x ≠ 0) :
    0 < sInf ((fun x ↦ |f x|) '' Set.Icc a b) ∧
      LipschitzOnWith
        (Real.toNNReal ((Lf : ℝ) / (sInf ((fun x ↦ |f x|) '' Set.Icc a b)) ^ 2))
        (fun x ↦ (f x)⁻¹) (Set.Icc a b) :=
  ⟨Real.sInf_abs_image_pos_of_ne_zero isCompact_Icc (Set.nonempty_Icc.mpr hab) hf.continuousOn h0,
    Real.lipschitzOnWith_inv_sInf isCompact_Icc (Set.nonempty_Icc.mpr hab) hf h0⟩

/-- Repaired derivative-based inverse Lipschitz estimate on a compact interval `[a, b]` (`a < b`):
under `ContinuousOn f`, `ContinuousOn f'`, interior `HasDerivAt`, and `f' x ≠ 0` on `[a, b]`,
`Function.invFunOn f (Set.Icc a b)` is Lipschitz on `f '' Set.Icc a b` with constant
`(sInf (|f'| '' [a, b]))⁻¹`. -/
theorem lipschitz_invFunOn_Icc {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hne : ∀ x ∈ Set.Icc a b, f' x ≠ 0) :
    0 < sInf ((fun x ↦ |f' x|) '' Set.Icc a b) ∧
      LipschitzOnWith (Real.toNNReal (sInf ((fun x ↦ |f' x|) '' Set.Icc a b))⁻¹)
        (Function.invFunOn f (Set.Icc a b)) (f '' Set.Icc a b) :=
  ⟨Real.sInf_abs_deriv_pos_of_ne_zero hab hf' hne,
    Real.lipschitzOnWith_invFunOn_of_deriv_ne_zero hab hf hf' hderiv hne⟩

/-- Cubic inverse counterexample: `x ↦ x^3` is smooth (`ContDiff ℝ ⊤`), strictly increasing,
and maps `[-1, 1]` onto `[-1, 1]`, yet its inverse is not `K`-Lipschitz on `[-1, 1]` for any
`K : ℝ≥0`. -/
theorem lemma2_iv_cubic_counterexample :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 3) ∧ StrictMono (fun x : ℝ ↦ x ^ 3) ∧
      (fun x : ℝ ↦ x ^ 3) '' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 ∧
      ∀ K : ℝ≥0, ¬ LipschitzOnWith K
        (Function.invFunOn (fun x : ℝ ↦ x ^ 3) (Set.Icc (-1 : ℝ) 1)) (Set.Icc (-1 : ℝ) 1) :=
  Real.cube_contDiff_strictMono_and_not_lipschitzOnWith_invFunOn

end LemmaTwo

/-! ### 4. Quantitative Bernstein Error Bounds and Counterexamples -/

section PropositionTwo

/-- Repaired quantitative Bernstein approximation bound for feedback-controlled harmonic
oscillators over `P = [-θstar, θstar]` (`0 < θstar`): for every `k > max_{θ ∈ P} (2θ / g'(θ))`
and every `n ≥ 3`, there is a polynomial `p` of degree at most `2n + 1` satisfying both the sharp
`O(\sqrt{(\log n)/n})` Bernstein-Lipschitz bound and the repaired paper RHS with leading factor
`M_g = max_{θ ∈ P} |g(θ)|`. -/
theorem harmonicOscillator_bernstein_error_estimate {θstar : ℝ} (hθ : 0 < θstar)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-θstar) θstar))
    (hg' : ContinuousOn g' (Set.Icc (-θstar) θstar))
    (hderiv : ∀ θ ∈ Set.Ioo (-θstar) θstar, HasDerivAt g (g' θ) θ)
    (hg0 : ∀ θ ∈ Set.Icc (-θstar) θstar, g θ ≠ 0)
    (hg'0 : ∀ θ ∈ Set.Icc (-θstar) θstar, g' θ ≠ 0)
    (f : C(Set.Icc (-θstar) θstar, Fin 2 → ℝ)) {L_g L_f : ℝ}
    (hg_lip : ∀ θ₁ ∈ Set.Icc (-θstar) θstar, ∀ θ₂ ∈ Set.Icc (-θstar) θstar,
      |g θ₁ - g θ₂| ≤ L_g * |θ₁ - θ₂|)
    (hf_lip : ∀ (i : Fin 2) (θ₁ θ₂ : Set.Icc (-θstar) θstar),
      |f θ₁ i - f θ₂ i| ≤ L_f * |θ₁.1 - θ₂.1|)
    {k : ℝ} (hk : sSup ((fun θ ↦ 2 * θ / g' θ) '' Set.Icc (-θstar) θstar) < k)
    {n : ℕ} (hn : 3 ≤ n) :
    let P := Set.Icc (-θstar) θstar
    let m_g := sInf ((fun θ ↦ |g θ|) '' P)
    let M_g := sSup ((fun θ ↦ |g θ|) '' P)
    let M_f := max (sSup (Set.range fun θ : P ↦ |f θ 0|)) (sSup (Set.range fun θ : P ↦ |f θ 1|))
    let c_g := |g θstar - g (-θstar)|
    let m_h' := sInf ((fun θ ↦ |k * g' θ - 2 * θ|) '' P)
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * n + 1 ∧
      (∀ θ : P, ‖polyForcedResponse (harmonicOscillatorA g k θ.1) (harmonicOscillatorB g θ.1)
          (fun _ ↦ p) - f θ‖ ≤
        M_g * (k * c_g / (2 * m_h') * (M_f * L_g / m_g ^ 2 + L_f / m_g)) *
          Real.sqrt (Real.log n / n)) ∧
      (∀ θ : P, ‖polyForcedResponse (harmonicOscillatorA g k θ.1) (harmonicOscillatorB g θ.1)
          (fun _ ↦ p) - f θ‖ ≤
        M_g * (4 * M_f / m_g + k * c_g / (2 * m_h') * (M_f * L_g / m_g ^ 2 + L_f / m_g)) *
          Real.sqrt (Real.log n / n)) := by
  intro P m_g M_g M_f c_g m_h'
  have hab : -θstar < θstar := by linarith
  have : CompactSpace P := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨hk0, hh'0⟩ := h_deriv_ne_zero_of_sSup_lt hθ hg' hg'0 hk
  let h : ℝ → ℝ := fun θ ↦ k * g θ - θ ^ 2
  let a_k : ℝ := min (h (-θstar)) (h θstar)
  let b_k : ℝ := max (h (-θstar)) (h θstar)
  obtain ⟨hh_cont, hh'_cont, hh_deriv, ha_lt_b, himg, hinj, hinv_mem, _⟩ :=
    harmonicOscillatorH_props hθ hg hg' hderiv hh'0
  have hba_eq : b_k - a_k = k * c_g := by
    have hdiff_h : h θstar - h (-θstar) = k * (g θstar - g (-θstar)) := by dsimp [h]; ring
    have hba_abs : b_k - a_k = |h θstar - h (-θstar)| := by
      dsimp [a_k, b_k]
      rcases le_total (h (-θstar)) (h θstar) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [max_eq_left hle, min_eq_right hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hba_abs, hdiff_h, abs_mul, abs_of_pos hk0]
  have hm_g_pos : 0 < m_g :=
    Real.sInf_abs_image_pos_of_ne_zero isCompact_Icc (Set.nonempty_Icc.mpr hab.le) hg hg0
  have hM_g_nonneg : 0 ≤ M_g := Real.sSup_abs_image_nonneg P g
  have hm_h'_pos : 0 < m_h' := Real.sInf_abs_deriv_pos_of_ne_zero hab hh'_cont hh'0
  have hM_f_bound : ∀ (i : Fin 2) (θ : P), |f θ i| ≤ M_f := fun i θ ↦ by
    have hbi := Real.abs_le_sSup_abs_image isCompact_univ
      ((continuous_apply i).comp f.continuous).continuousOn (Set.mem_univ θ)
    rw [Set.image_univ] at hbi
    fin_cases i
    · exact hbi.trans (le_max_left _ _)
    · exact hbi.trans (le_max_right _ _)
  have hM_f_nonneg : 0 ≤ M_f := (abs_nonneg _).trans (hM_f_bound 0 ⟨0, ⟨by linarith, hθ.le⟩⟩)
  have hLg0 : 0 ≤ L_g := by
    have hbd := hg_lip θstar (Set.right_mem_Icc.mpr hab.le) (-θstar) (Set.left_mem_Icc.mpr hab.le)
    nlinarith [abs_nonneg (g θstar - g (-θstar)),
      abs_pos.mpr (show θstar - -θstar ≠ 0 by linarith)]
  have hLf0 : 0 ≤ L_f := by
    let p₁ : P := ⟨θstar, Set.right_mem_Icc.mpr hab.le⟩
    let p₂ : P := ⟨-θstar, Set.left_mem_Icc.mpr hab.le⟩
    nlinarith [hf_lip 0 p₁ p₂, abs_nonneg (f p₁ 0 - f p₂ 0),
      abs_pos.mpr (show p₁.1 - p₂.1 ≠ 0 by dsimp [p₁, p₂]; linarith)]
  let fExt : Fin 2 → ℝ → ℝ := fun i θ ↦ if hmem : θ ∈ P then f ⟨θ, hmem⟩ i else 0
  have hfExt_eq : ∀ i (θ : P), fExt i θ.1 = f θ i := fun i θ ↦ by simp [fExt, θ.2]
  let φ : Fin 2 → ℝ → ℝ := fun i z ↦
    fExt i (Function.invFunOn h P z) / g (Function.invFunOn h P z)
  let L_div : ℝ := M_f * L_g / m_g ^ 2 + L_f / m_g
  let L_φ : ℝ := L_div / m_h'
  have hL_div_nonneg : 0 ≤ L_div := by positivity
  have hφ_lip : ∀ (i : Fin 2), ∀ u ∈ Set.Icc a_k b_k, ∀ v ∈ Set.Icc a_k b_k,
      |φ i u - φ i v| ≤ L_φ * |u - v| := fun i u hu v hv ↦ by
    have hfExt_lip : ∀ x ∈ P, ∀ y ∈ P, |fExt i x - fExt i y| ≤ L_f * |x - y| := fun x hx y hy ↦ by
      rw [hfExt_eq i ⟨x, hx⟩, hfExt_eq i ⟨y, hy⟩]; exact hf_lip i ⟨x, hx⟩ ⟨y, hy⟩
    have hfExt_bd : ∀ x ∈ P, |fExt i x| ≤ M_f := fun x hx ↦ by
      rw [hfExt_eq i ⟨x, hx⟩]; exact hM_f_bound i ⟨x, hx⟩
    have hdiv := Real.abs_div_sub_div_le_of_lipschitz hfExt_lip hg_lip hfExt_bd hm_g_pos
      (fun x hx ↦ Real.sInf_abs_image_le_abs hx) (hinv_mem u hu) (hinv_mem v hv)
    have hinv := Real.abs_sub_le_inv_sInf_abs_deriv_mul hab hh_cont hh'_cont hh_deriv hh'0
      (fun z hz ↦ hinv_mem z (himg ▸ hz))
      (fun z hz ↦ by rcases hz with ⟨x, hx, rfl⟩; exact Function.invFunOn_apply_eq (f := h) hx)
      (himg ▸ hu) (himg ▸ hv)
    calc
      |φ i u - φ i v|
          ≤ L_div * |Function.invFunOn h P u - Function.invFunOn h P v| := hdiv
      _ ≤ L_div * (m_h'⁻¹ * |u - v|) := mul_le_mul_of_nonneg_left hinv hL_div_nonneg
      _ = L_φ * |u - v| := by dsimp [L_φ]; ring
  let r : Polynomial ℝ := Polynomial.intervalBernsteinPoly a_k b_k n (φ 0)
  let q : Polynomial ℝ := Polynomial.intervalBernsteinPoly a_k b_k n (φ 1)
  let p : Polynomial ℝ := q.comp (Polynomial.X ^ 2) + r.comp (Polynomial.X ^ 2) * Polynomial.X
  have hdeg_p : p.natDegree ≤ 2 * n + 1 :=
    (harmonicOscillator_poly_natDegree_le q r).trans (by
      have hq : q.natDegree ≤ n := Polynomial.natDegree_le_of_degree_le
        (Polynomial.degree_intervalBernsteinPoly_le a_k b_k n (φ 1))
      have hr : r.natDegree ≤ n := Polynomial.natDegree_le_of_degree_le
        (Polynomial.degree_intervalBernsteinPoly_le a_k b_k n (φ 0))
      omega)
  have htight : ∀ θ : P,
      ‖polyForcedResponse (harmonicOscillatorA g k θ.1) (harmonicOscillatorB g θ.1)
          (fun _ ↦ p) - f θ‖ ≤
        M_g * (k * c_g / (2 * m_h') * (M_f * L_g / m_g ^ 2 + L_f / m_g)) *
          Real.sqrt (Real.log n / n) := fun θ ↦ by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.log n / n) := Real.sqrt_nonneg _
    have hc_g_nonneg : 0 ≤ c_g := abs_nonneg _
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    have hmem : h θ.1 ∈ Set.Icc a_k b_k := himg ▸ Set.mem_image_of_mem h θ.2
    have hresp := harmonicOscillator_polyForcedResponse g k θ.1 q r
    have hbd_eq : M_g * ((L_φ * (b_k - a_k) / 2) * Real.sqrt (Real.log n / n)) =
        M_g * (k * c_g / (2 * m_h') * (M_f * L_g / m_g ^ 2 + L_f / m_g)) *
          Real.sqrt (Real.log n / n) := by rw [hba_eq]; dsimp [L_φ, L_div]; ring
    have hcoord : ∀ i : Fin 2,
        |g θ.1 * (Polynomial.intervalBernsteinPoly a_k b_k n (φ i)).eval (h θ.1) - f θ i| ≤
          M_g * (k * c_g / (2 * m_h') * (M_f * L_g / m_g ^ 2 + L_f / m_g)) *
            Real.sqrt (Real.log n / n) := fun i ↦ by
      have hφ_eq : φ i (h θ.1) = f θ i / g θ.1 := by
        dsimp [φ]; rw [hinj.leftInvOn_invFunOn θ.2, hfExt_eq]
      have hdiff : g θ.1 * (Polynomial.intervalBernsteinPoly a_k b_k n (φ i)).eval (h θ.1) -
          f θ i = g θ.1 *
            ((Polynomial.intervalBernsteinPoly a_k b_k n (φ i)).eval (h θ.1) - φ i (h θ.1)) := by
        rw [hφ_eq]; field_simp [hg0 θ.1 θ.2]
      rw [hdiff, abs_mul]
      exact (mul_le_mul (Real.abs_le_sSup_abs_image isCompact_Icc hg θ.2)
        (Polynomial.abs_eval_intervalBernsteinPoly_sub_le_log_of_lipschitz ha_lt_b hn
          (hφ_lip i) hmem) (abs_nonneg _) hM_g_nonneg).trans_eq hbd_eq
    intro i
    fin_cases i
    · change |(polyForcedResponse (harmonicOscillatorA g k θ.1) (harmonicOscillatorB g θ.1)
          (fun _ ↦ p) - f θ) 0| ≤ _
      rw [Pi.sub_apply, hresp, Matrix.cons_val_zero]
      exact hcoord 0
    · change |(polyForcedResponse (harmonicOscillatorA g k θ.1) (harmonicOscillatorB g θ.1)
          (fun _ ↦ p) - f θ) 1| ≤ _
      rw [Pi.sub_apply, hresp, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact hcoord 1
  refine ⟨p, hdeg_p, htight, fun θ ↦ (htight θ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hM_g_nonneg)
    (Real.sqrt_nonneg _)

/-- Paper-threshold corollary of `harmonicOscillator_bernstein_error_estimate` for
`k > max (θstar / m_g) (sSup ((fun θ ↦ 2 * θ / g' θ) '' P))`. -/
theorem harmonicOscillator_bernstein_error_estimate_of_gt_max {θstar : ℝ} (hθ : 0 < θstar)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-θstar) θstar))
    (hg' : ContinuousOn g' (Set.Icc (-θstar) θstar))
    (hderiv : ∀ θ ∈ Set.Ioo (-θstar) θstar, HasDerivAt g (g' θ) θ)
    (hg0 : ∀ θ ∈ Set.Icc (-θstar) θstar, g θ ≠ 0)
    (hg'0 : ∀ θ ∈ Set.Icc (-θstar) θstar, g' θ ≠ 0)
    (f : C(Set.Icc (-θstar) θstar, Fin 2 → ℝ)) {L_g L_f : ℝ}
    (hg_lip : ∀ θ₁ ∈ Set.Icc (-θstar) θstar, ∀ θ₂ ∈ Set.Icc (-θstar) θstar,
      |g θ₁ - g θ₂| ≤ L_g * |θ₁ - θ₂|)
    (hf_lip : ∀ (i : Fin 2) (θ₁ θ₂ : Set.Icc (-θstar) θstar),
      |f θ₁ i - f θ₂ i| ≤ L_f * |θ₁.1 - θ₂.1|)
    {k : ℝ}
    (hk : max (θstar / sInf ((fun θ ↦ |g θ|) '' Set.Icc (-θstar) θstar))
        (sSup ((fun θ ↦ 2 * θ / g' θ) '' Set.Icc (-θstar) θstar)) < k)
    {n : ℕ} (hn : 3 ≤ n) :
    let P := Set.Icc (-θstar) θstar
    let m_g := sInf ((fun θ ↦ |g θ|) '' P)
    let M_g := sSup ((fun θ ↦ |g θ|) '' P)
    let M_f := max (sSup (Set.range fun θ : P ↦ |f θ 0|)) (sSup (Set.range fun θ : P ↦ |f θ 1|))
    let c_g := |g θstar - g (-θstar)|
    let m_h' := sInf ((fun θ ↦ |k * g' θ - 2 * θ|) '' P)
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * n + 1 ∧
      (∀ θ : P, ‖polyForcedResponse (harmonicOscillatorA g k θ.1) (harmonicOscillatorB g θ.1)
          (fun _ ↦ p) - f θ‖ ≤
        M_g * (k * c_g / (2 * m_h') * (M_f * L_g / m_g ^ 2 + L_f / m_g)) *
          Real.sqrt (Real.log n / n)) ∧
      (∀ θ : P, ‖polyForcedResponse (harmonicOscillatorA g k θ.1) (harmonicOscillatorB g θ.1)
          (fun _ ↦ p) - f θ‖ ≤
        M_g * (4 * M_f / m_g + k * c_g / (2 * m_h') * (M_f * L_g / m_g ^ 2 + L_f / m_g)) *
          Real.sqrt (Real.log n / n)) :=
  harmonicOscillator_bernstein_error_estimate hθ hg hg' hderiv hg0 hg'0 f hg_lip hf_lip
    ((le_max_right _ _).trans_lt hk) hn

/-- Counterexample refuting the literal factor `1 / g(-θ*)` when `g < 0`: for `θ* = 1`,
`g(θ) = θ - 10`, `k = 3`, `n = 3`, and `f(θ) = (1, 0)^T`, all hypotheses hold yet `1 / g(-1) < 0`
makes the literal bound strictly negative while the approximation error is nonnegative. -/
theorem prop2_neg_g_counterexample :
    let θstar : ℝ := 1
    let P := Set.Icc (-θstar) θstar
    let g : ℝ → ℝ := fun θ ↦ θ - 10
    let g' : ℝ → ℝ := fun _ ↦ 1
    let f : C(P, Fin 2 → ℝ) := ContinuousMap.const P ![1, 0]
    let k : ℝ := 3
    let n : ℕ := 3
    let L_g : ℝ := 1
    let L_f : ℝ := 1
    let m_g := sInf ((fun θ ↦ |g θ|) '' P)
    let M_f := max (sSup (Set.range fun θ : P ↦ |f θ 0|)) (sSup (Set.range fun θ : P ↦ |f θ 1|))
    let c_g := |g θstar - g (-θstar)|
    let m_h' := sInf ((fun θ ↦ |k * g' θ - 2 * θ|) '' P)
    ContinuousOn g P ∧ ContinuousOn g' P ∧
      (∀ θ ∈ Set.Ioo (-θstar) θstar, HasDerivAt g (g' θ) θ) ∧
      (∀ θ ∈ P, g θ ≠ 0) ∧ (∀ θ ∈ P, g' θ ≠ 0) ∧
      (∀ θ₁ ∈ P, ∀ θ₂ ∈ P, |g θ₁ - g θ₂| ≤ L_g * |θ₁ - θ₂|) ∧
      (∀ (i : Fin 2) (θ₁ θ₂ : P), |f θ₁ i - f θ₂ i| ≤ L_f * |θ₁.1 - θ₂.1|) ∧
      max (θstar / m_g) (sSup ((fun θ ↦ 2 * θ / g' θ) '' P)) < k ∧
      (1 / g (-θstar)) * (4 * M_f / m_g + k * c_g / (2 * m_h') *
          (M_f * L_g / m_g ^ 2 + L_f / m_g)) * Real.sqrt (Real.log n / n) < 0 ∧
      ∀ (p : Polynomial ℝ) (θ : P),
        (1 / g (-θstar)) * (4 * M_f / m_g + k * c_g / (2 * m_h') *
            (M_f * L_g / m_g ^ 2 + L_f / m_g)) * Real.sqrt (Real.log n / n) <
          ‖polyForcedResponse (harmonicOscillatorA g k θ.1) (harmonicOscillatorB g θ.1)
              (fun _ ↦ p) - f θ‖ := by
  intro θstar P g g' f k n L_g L_f m_g M_f c_g m_h'
  have h0P : (0 : ℝ) ∈ P := ⟨by norm_num [P, θstar], by norm_num [P, θstar]⟩
  have hm_g_ge : 9 ≤ m_g :=
    le_csInf ⟨|g 0|, 0, h0P, rfl⟩ fun _ ⟨θ, hmem, h⟩ ↦
      h ▸ le_trans (by dsimp [g]; linarith [hmem.2]) (neg_le_abs _)
  have hsup_ratio : sSup ((fun θ ↦ 2 * θ / g' θ) '' P) ≤ 2 :=
    csSup_le ⟨0, 0, h0P, by simp⟩ fun _ ⟨θ, hmem, h⟩ ↦ by
      rw [← h]; dsimp [g']; rw [div_one]; linarith [hmem.2]
  have hmax_lt : max (θstar / m_g) (sSup ((fun θ ↦ 2 * θ / g' θ) '' P)) < k :=
    max_lt (lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_one (by norm_num) hm_g_ge)
      (by norm_num [k])) (by linarith)
  have hM_f_ge : 1 ≤ M_f := by
    have hb : BddAbove (Set.range fun θ : P ↦ |f θ 0|) := ⟨1, by rintro _ ⟨θ, rfl⟩; simp [f]⟩
    have hle : |f ⟨0, h0P⟩ 0| ≤ sSup (Set.range fun θ : P ↦ |f θ 0|) :=
      le_csSup hb ⟨⟨0, h0P⟩, rfl⟩
    have h0 : |f ⟨0, h0P⟩ 0| = 1 := by simp [f]
    rw [h0] at hle
    exact hle.trans (le_max_left _ _)
  have hm_h'_pos : 0 < m_h' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) <|
    le_csInf ⟨|k * g' 0 - 2 * 0|, 0, h0P, rfl⟩ fun _ ⟨θ, hmem, h⟩ ↦
      h ▸ (show 1 ≤ k * g' θ - 2 * θ by dsimp [k, g']; linarith [hmem.2]).trans (le_abs_self _)
  have hsqrt_pos : 0 < Real.sqrt (Real.log n / n) :=
    Real.sqrt_pos.mpr (div_pos (Real.log_pos (by norm_num [n])) (by norm_num [n]))
  have hpos_inner :
      0 < 4 * M_f / m_g + k * c_g / (2 * m_h') * (M_f * L_g / m_g ^ 2 + L_f / m_g) := by
    have hc : 0 ≤ c_g := abs_nonneg _
    have h1 : 0 < 4 * M_f / m_g := div_pos (by linarith) (by linarith)
    have h2 : 0 ≤ k * c_g / (2 * m_h') * (M_f * L_g / m_g ^ 2 + L_f / m_g) := by positivity
    linarith
  have hrhs_neg : (1 / g (-θstar)) * (4 * M_f / m_g + k * c_g / (2 * m_h') *
      (M_f * L_g / m_g ^ 2 + L_f / m_g)) * Real.sqrt (Real.log n / n) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num [g, θstar]) hpos_inner) hsqrt_pos
  refine ⟨(continuous_id.sub continuous_const).continuousOn, continuousOn_const,
    fun θ _ ↦ (hasDerivAt_id θ).sub_const 10,
    fun θ hmem ↦ by dsimp [g]; linarith [hmem.2], fun _ _ ↦ one_ne_zero,
    fun θ₁ _ θ₂ _ ↦ by dsimp [g, L_g]; rw [one_mul, show θ₁ - 10 - (θ₂ - 10) = θ₁ - θ₂ by ring],
    fun _ _ _ ↦ by dsimp [f, L_f]; simp only [sub_self, abs_zero, one_mul]; exact abs_nonneg _,
    hmax_lt, hrhs_neg, fun _ _ ↦ hrhs_neg.trans_le (norm_nonneg _)⟩

private lemma chebyshev_eight_explicit :
    Polynomial.Chebyshev.T ℝ 8 =
      128 * Polynomial.X ^ 8 - 256 * Polynomial.X ^ 6 + 160 * Polynomial.X ^ 4 -
        32 * Polynomial.X ^ 2 + 1 := by
  have hT2 := Polynomial.Chebyshev.T_two ℝ
  have hT3 : Polynomial.Chebyshev.T ℝ 3 = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have h := Polynomial.Chebyshev.T_add_two ℝ 1; norm_num at h; rw [h, hT2]; ring
  have hT4 : Polynomial.Chebyshev.T ℝ 4 = 8 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 1 := by
    have h := Polynomial.Chebyshev.T_add_two ℝ 2; norm_num at h; rw [h, hT3, hT2]; ring
  have hT5 : Polynomial.Chebyshev.T ℝ 5 =
      16 * Polynomial.X ^ 5 - 20 * Polynomial.X ^ 3 + 5 * Polynomial.X := by
    have h := Polynomial.Chebyshev.T_add_two ℝ 3; norm_num at h; rw [h, hT4, hT3]; ring
  have hT6 : Polynomial.Chebyshev.T ℝ 6 =
      32 * Polynomial.X ^ 6 - 48 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 2 - 1 := by
    have h := Polynomial.Chebyshev.T_add_two ℝ 4; norm_num at h; rw [h, hT5, hT4]; ring
  have hT7 : Polynomial.Chebyshev.T ℝ 7 =
      64 * Polynomial.X ^ 7 - 112 * Polynomial.X ^ 5 + 56 * Polynomial.X ^ 3 -
        7 * Polynomial.X := by
    have h := Polynomial.Chebyshev.T_add_two ℝ 5; norm_num at h; rw [h, hT6, hT5]; ring
  have h := Polynomial.Chebyshev.T_add_two ℝ 6; norm_num at h; rw [h, hT7, hT6]; ring

private lemma abs_chebyshev_T_eval_le_one (m : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ m).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx.1 hx.2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Counterexample refuting the literal factor `1 / g(-θ*)` even when `g > 0`: for `θ* = 1`,
`g(θ) = 10000 + θ > 0`, `k = 3`, `n = 3`, and `f(θ) = (T_8(θ), 0)^T`, all hypotheses hold and
the literal bound is strictly less than `1`, yet no polynomial of degree at most `2n + 1 = 7`
approximates `f` within `1` on `[-1, 1]` because `g(θ) r(h_3(θ))` has degree at most `7` and
cannot match the `9` alternating Chebyshev extrema of `T_8`. -/
theorem prop2_large_pos_g_counterexample :
    let θstar : ℝ := 1
    let P := Set.Icc (-θstar) θstar
    let g : ℝ → ℝ := fun θ ↦ 10000 + θ
    let g' : ℝ → ℝ := fun _ ↦ 1
    let f : C(P, Fin 2 → ℝ) :=
      ⟨fun θ ↦ ![(Polynomial.Chebyshev.T ℝ 8).eval θ.1, 0],
        continuous_pi fun i ↦ by
          fin_cases i
          · exact ((Polynomial.Chebyshev.T ℝ 8).continuous.comp continuous_subtype_val).congr
              fun _ ↦ by simp
          · exact (continuous_const (y := (0 : ℝ))).congr fun _ ↦ by simp⟩
    let k : ℝ := 3
    let n : ℕ := 3
    let L_g : ℝ := 1
    let L_f : ℝ := 3264
    let m_g := sInf ((fun θ ↦ |g θ|) '' P)
    let M_f := max (sSup (Set.range fun θ : P ↦ |f θ 0|)) (sSup (Set.range fun θ : P ↦ |f θ 1|))
    let c_g := |g θstar - g (-θstar)|
    let m_h' := sInf ((fun θ ↦ |k * g' θ - 2 * θ|) '' P)
    ContinuousOn g P ∧ ContinuousOn g' P ∧
      (∀ θ ∈ Set.Ioo (-θstar) θstar, HasDerivAt g (g' θ) θ) ∧
      (∀ θ ∈ P, 0 < g θ) ∧ (∀ θ ∈ P, g' θ ≠ 0) ∧
      (∀ θ₁ ∈ P, ∀ θ₂ ∈ P, |g θ₁ - g θ₂| ≤ L_g * |θ₁ - θ₂|) ∧
      (∀ (i : Fin 2) (θ₁ θ₂ : P), |f θ₁ i - f θ₂ i| ≤ L_f * |θ₁.1 - θ₂.1|) ∧
      max (θstar / m_g) (sSup ((fun θ ↦ 2 * θ / g' θ) '' P)) < k ∧
      (1 / g (-θstar)) * (4 * M_f / m_g + k * c_g / (2 * m_h') *
          (M_f * L_g / m_g ^ 2 + L_f / m_g)) * Real.sqrt (Real.log n / n) < 1 ∧
      ∀ p : Polynomial ℝ, p.natDegree ≤ 7 →
        ∃ θ : P, 1 ≤ ‖polyForcedResponse (harmonicOscillatorA g k θ.1)
          (harmonicOscillatorB g θ.1) (fun _ ↦ p) - f θ‖ := by
  intro θstar P g g' f k n L_g L_f m_g M_f c_g m_h'
  have h0P : (0 : ℝ) ∈ P := ⟨by norm_num [P, θstar], by norm_num [P, θstar]⟩
  have : Nonempty P := ⟨⟨0, h0P⟩⟩
  have hf_lip : ∀ (i : Fin 2) (θ₁ θ₂ : P), |f θ₁ i - f θ₂ i| ≤ L_f * |θ₁.1 - θ₂.1| := by
    intro i θ₁ θ₂
    fin_cases i
    · change |(Polynomial.Chebyshev.T ℝ 8).eval θ₁.1 -
          (Polynomial.Chebyshev.T ℝ 8).eval θ₂.1| ≤ L_f * |θ₁.1 - θ₂.1|
      let T8 : Polynomial ℝ := Polynomial.Chebyshev.T ℝ 8
      have hder_eval : ∀ x : ℝ, T8.derivative.eval x =
          1024 * x ^ 7 - 1536 * x ^ 5 + 640 * x ^ 3 - 64 * x := fun x ↦ by
        simp only [T8, chebyshev_eight_explicit, Polynomial.derivative_add,
          Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
          Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
          Polynomial.eval_one]
        ring
      have hbd : ∀ x ∈ P, ‖T8.derivative.eval x‖ ≤ L_f := fun x hx ↦ by
        rw [Real.norm_eq_abs, hder_eval x]
        have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
        have hxp : ∀ m : ℕ, |x ^ m| ≤ 1 := fun m ↦ by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx1
        have ht1 : |1024 * x ^ 7 - 1536 * x ^ 5 + 640 * x ^ 3 - 64 * x| ≤
            |1024 * x ^ 7 - 1536 * x ^ 5 + 640 * x ^ 3| + |64 * x| := abs_sub _ _
        have ht2 : |1024 * x ^ 7 - 1536 * x ^ 5 + 640 * x ^ 3| ≤
            |1024 * x ^ 7 - 1536 * x ^ 5| + |640 * x ^ 3| := abs_add_le _ _
        have ht3 : |1024 * x ^ 7 - 1536 * x ^ 5| ≤ |1024 * x ^ 7| + |1536 * x ^ 5| := abs_sub _ _
        simp only [abs_mul, show |(1024 : ℝ)| = 1024 by norm_num,
          show |(1536 : ℝ)| = 1536 by norm_num, show |(640 : ℝ)| = 640 by norm_num,
          show |(64 : ℝ)| = 64 by norm_num] at ht1 ht2 ht3
        dsimp [L_f]
        linarith [hxp 7, hxp 5, hxp 3]
      have hmv := (convex_Icc (-θstar) θstar).norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ (T8.hasDerivAt x).differentiableAt)
        (fun x hx ↦ by rw [(T8.hasDerivAt x).deriv]; exact hbd x hx) θ₂.2 θ₁.2
      simpa [Real.norm_eq_abs, dist_eq_norm, T8] using hmv
    · change |(0 : ℝ) - 0| ≤ L_f * |θ₁.1 - θ₂.1|
      simp only [sub_self, abs_zero]; positivity
  have hm_g_ge : 9999 ≤ m_g :=
    le_csInf ⟨|g 0|, 0, h0P, rfl⟩ fun _ ⟨θ, hmem, h⟩ ↦
      h ▸ (show 9999 ≤ g θ by dsimp [g]; linarith [hmem.1]).trans (le_abs_self _)
  have hsup_ratio : sSup ((fun θ ↦ 2 * θ / g' θ) '' P) ≤ 2 :=
    csSup_le ⟨0, 0, h0P, by simp⟩ fun _ ⟨θ, hmem, h⟩ ↦ by
      rw [← h]; dsimp [g']; rw [div_one]; linarith [hmem.2]
  have hmax_lt : max (θstar / m_g) (sSup ((fun θ ↦ 2 * θ / g' θ) '' P)) < k :=
    max_lt (lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_one (by norm_num) hm_g_ge)
      (by norm_num [k])) (by linarith)
  have hM_f_le : M_f ≤ 1 := max_le
    (csSup_le (Set.range_nonempty _) fun _ ⟨θ, h⟩ ↦ h ▸ abs_chebyshev_T_eval_le_one 8 θ.2)
    (csSup_le (Set.range_nonempty _) fun _ ⟨θ, h⟩ ↦ by rw [← h]; simp [f])
  have hM_f_nonneg : 0 ≤ M_f := le_max_of_le_right <| by
    have h0 : |f ⟨0, h0P⟩ 1| = 0 := by simp [f]
    exact h0 ▸ le_csSup ⟨0, by rintro _ ⟨θ, rfl⟩; simp [f]⟩ ⟨⟨0, h0P⟩, rfl⟩
  have hm_h'_ge : 1 ≤ m_h' :=
    le_csInf ⟨|k * g' 0 - 2 * 0|, 0, h0P, rfl⟩ fun _ ⟨θ, hmem, h⟩ ↦
      h ▸ (show 1 ≤ k * g' θ - 2 * θ by dsimp [k, g']; linarith [hmem.2]).trans (le_abs_self _)
  have hc_g_eq : c_g = 2 := by norm_num [c_g, g, θstar]
  have hsqrt_le_one : Real.sqrt (Real.log n / n) ≤ 1 := by
    have hlog := Real.log_le_sub_one_of_pos (by norm_num [n] : (0 : ℝ) < n)
    refine Real.sqrt_le_one.mpr ((div_le_one (by norm_num [n])).mpr ?_)
    linarith [show (n : ℝ) = 3 by norm_num [n]]
  have hrhs_lt_one : (1 / g (-θstar)) * (4 * M_f / m_g + k * c_g / (2 * m_h') *
      (M_f * L_g / m_g ^ 2 + L_f / m_g)) * Real.sqrt (Real.log n / n) < 1 := by
    have h1 : 4 * M_f / m_g ≤ 4 / 9999 :=
      (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_g_ge)
    have h2 : M_f * L_g / m_g ^ 2 ≤ 1 / 9999 ^ 2 :=
      (div_le_div_of_nonneg_right (by dsimp [L_g]; linarith) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith))
    have h3 : L_f / m_g ≤ 3264 / 9999 :=
      div_le_div_of_nonneg_left (by norm_num [L_f]) (by norm_num) hm_g_ge
    have h4 : k * c_g / (2 * m_h') ≤ 3 := by
      rw [hc_g_eq, show k * 2 / (2 * m_h') = 3 / m_h' by dsimp [k]; ring]
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_h'_ge).trans_eq
        (by norm_num)
    have hinner_le : 4 * M_f / m_g + k * c_g / (2 * m_h') *
        (M_f * L_g / m_g ^ 2 + L_f / m_g) ≤ 1 := by
      have hmul := mul_le_mul h4 (add_le_add h2 h3) (by positivity) (by norm_num)
      linarith
    have hlead : 1 / g (-θstar) = 1 / 9999 := by norm_num [g, θstar]
    calc
      (1 / g (-θstar)) * (4 * M_f / m_g + k * c_g / (2 * m_h') *
          (M_f * L_g / m_g ^ 2 + L_f / m_g)) * Real.sqrt (Real.log n / n)
          ≤ (1 / 9999) * 1 * 1 := by
            rw [hlead]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hinner_le (by norm_num))
              hsqrt_le_one (Real.sqrt_nonneg _) (by positivity)
      _ < 1 := by norm_num
  refine ⟨(continuous_const.add continuous_id).continuousOn, continuousOn_const,
    fun θ _ ↦ (hasDerivAt_id θ).const_add 10000, fun θ hmem ↦ by dsimp [g]; linarith [hmem.1],
    fun _ _ ↦ one_ne_zero,
    fun θ₁ _ θ₂ _ ↦ by
      dsimp [g, L_g]; rw [one_mul, show 10000 + θ₁ - (10000 + θ₂) = θ₁ - θ₂ by ring],
    hf_lip, hmax_lt, hrhs_lt_one, ?_⟩
  intro p hp_deg
  by_contra hnot
  push Not at hnot
  obtain ⟨q, r, _, hr_deg, hp_eq⟩ := poly_eq_comp_sq_add_mul_X (n := 3) hp_deg
  let Q : Polynomial ℝ :=
    (Polynomial.C 10000 + Polynomial.X) *
      r.comp (Polynomial.C 30000 + 3 * Polynomial.X - Polynomial.X ^ 2)
  have hQ_eval : ∀ x : ℝ, Q.eval x = g x * r.eval (k * g x - x ^ 2) := fun x ↦ by
    dsimp [Q, g, k]
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp]
    congr 2
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow]
    ring
  have hQ_deg : Q.natDegree ≤ 7 := by
    have h1 : (Polynomial.C (10000 : ℝ) + Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    have h2 : (Polynomial.C (30000 : ℝ) + 3 * Polynomial.X - Polynomial.X ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans <| max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          (Polynomial.natDegree_mul_le.trans (by simp)))) (by simp)
    have h3 : (r.comp (Polynomial.C (30000 : ℝ) + 3 * Polynomial.X -
        Polynomial.X ^ 2)).natDegree ≤ 6 :=
      Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left r.natDegree h2).trans (by omega))
    exact Polynomial.natDegree_mul_le.trans (by omega)
  let x : ℕ → ℝ := fun j ↦ Polynomial.Chebyshev.node 8 j
  have hQ_alt : ∀ j ≤ 8, |Q.eval (x j) - (-1 : ℝ) ^ j| < 1 := fun j hj ↦ by
    let θ : P := ⟨x j, Polynomial.Chebyshev.node_mem_Icc⟩
    have h0 := (norm_le_pi_norm _ 0).trans_lt (hnot θ)
    have hresp : polyForcedResponse (harmonicOscillatorA g k θ.1) (harmonicOscillatorB g θ.1)
        (fun _ ↦ p) = ![g θ.1 * r.eval (k * g θ.1 - θ.1 ^ 2),
          g θ.1 * q.eval (k * g θ.1 - θ.1 ^ 2)] := by
      rw [hp_eq]; exact harmonicOscillator_polyForcedResponse g k θ.1 q r
    simp only [Pi.sub_apply, hresp, Real.norm_eq_abs, Matrix.cons_val_zero, f,
      ContinuousMap.coe_mk] at h0
    have hnode : (Polynomial.Chebyshev.T ℝ 8).eval (x j) = (-1 : ℝ) ^ j := by
      simpa [x] using
        Polynomial.Chebyshev.eval_T_real_node (n := 8) (i := j) (Finset.mem_Iic.mpr hj)
    change |g (x j) * r.eval (k * g (x j) - (x j) ^ 2) -
      (Polynomial.Chebyshev.T ℝ 8).eval (x j)| < 1 at h0
    rwa [hnode, ← hQ_eval (x j)] at h0
  have hQ_pos_even : ∀ j ≤ 8, Even j → 0 < Q.eval (x j) := fun j hj he ↦ by
    have h := hQ_alt j hj; rw [he.neg_one_pow] at h; linarith [(abs_lt.mp h).1]
  have hQ_neg_odd : ∀ j ≤ 8, Odd j → Q.eval (x j) < 0 := fun j hj ho ↦ by
    have h := hQ_alt j hj; rw [ho.neg_one_pow] at h; linarith [(abs_lt.mp h).2]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have := hQ_pos_even 0 (by omega) (by decide)
    rw [h0, Polynomial.eval_zero] at this
    linarith
  have hroot : ∀ j ∈ Finset.range 8, ∃ z ∈ Set.Ioo (x (j + 1)) (x j), Q.eval z = 0 :=
    fun j hj ↦ by
    have hj8 := Finset.mem_range.mp hj
    have hlt : x (j + 1) < x j := Polynomial.Chebyshev.node_lt (by omega) (Nat.lt_succ_self j)
    rcases Nat.even_or_odd j with he | ho
    · exact intermediate_value_Ioo hlt.le Q.continuous.continuousOn
        ⟨hQ_neg_odd (j + 1) (by omega) he.add_one, hQ_pos_even j (by omega) he⟩
    · exact intermediate_value_Ioo' hlt.le Q.continuous.continuousOn
        ⟨hQ_neg_odd j (by omega) ho, hQ_pos_even (j + 1) (by omega) ho.add_one⟩
  choose z hz_mem hz_root using hroot
  have hlt_z : ∀ {i j} (hi : i ∈ Finset.range 8) (hj : j ∈ Finset.range 8),
      i < j → z j hj < z i hi := fun {i j} hi hj hij ↦ by
    have hj8 := Finset.mem_range.mp hj
    have hmid : x j ≤ x (i + 1) := by
      rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | h_lt
      · exact le_rfl
      · exact (Polynomial.Chebyshev.node_lt (by omega) h_lt).le
    exact ((hz_mem j hj).2.trans_le hmid).trans (hz_mem i hi).1
  have hinj_attach : Function.Injective (fun j : {j // j ∈ Finset.range 8} ↦ z j.1 j.2) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd heq (ne_of_gt (hlt_z hi hj hij))
    · rfl
    · exact absurd heq (ne_of_lt (hlt_z hj hi hji))
  let roots_set : Finset ℝ := (Finset.range 8).attach.image fun j ↦ z j.1 j.2
  have hsub : roots_set ⊆ Q.roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨j, hj⟩, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (hz_root j hj))
  have hcard_le : 8 ≤ Q.natDegree := calc
    8 = roots_set.card := by
        rw [Finset.card_image_of_injective _ hinj_attach, Finset.card_attach, Finset.card_range]
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

end PropositionTwo

/-! ### 5. Zero-Gain Open-Loop Non-Reachability -/

section ZeroGain

/-- Pure open-loop control (`k = 0`) of the harmonic oscillator is never uniformly ensemble
reachable on `[-θstar, θstar]` (`θstar > 0`), since `A_0(-θstar) = A_0(θstar)` share eigenvalues
`± i θstar`, violating single-input `(N2)`. -/
theorem harmonicOscillator_not_uer_zero_gain {θstar : ℝ} (hθ : 0 < θstar) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-θstar) θstar)) :
    let P := Set.Icc (-θstar) θstar
    let A : P → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦ harmonicOscillatorA g 0 θ.1
    let B : P → Matrix (Fin 2) (Fin 1) ℝ := fun θ ↦ harmonicOscillatorB g θ.1
    ¬ IsPolynomialEnsembleReachable A B ∧ ¬ IsDiscreteUniformEnsembleReachable A B ∧
      ¬ IsContinuousUniformEnsembleReachable A B ∧
      ¬ ∃ T : ℝ, IsContinuousUniformEnsembleReachableAt T A B := by
  intro P
  have hab : -θstar < θstar := by linarith
  let θ₁ : P := ⟨-θstar, Set.left_mem_Icc.mpr hab.le⟩
  let θ₂ : P := ⟨θstar, Set.right_mem_Icc.mpr hab.le⟩
  have hne : θ₁ ≠ θ₂ := fun heq ↦ by
    have := congrArg Subtype.val heq; dsimp [θ₁, θ₂] at this; linarith
  exact not_uer_of_same_h hg hne (by dsimp [θ₁, θ₂]; ring)

end ZeroGain

end Papers.arxiv_2106_00658

end
