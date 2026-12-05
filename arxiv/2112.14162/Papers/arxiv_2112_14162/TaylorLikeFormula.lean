module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel Chaskalovic, Hessam Jamshidipour, "A
   New First Order Taylor-like Theorem With An Optimized Reduced Remainder", arXiv:2112.14162,
   https://arxiv.org/abs/2112.14162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.CorrectedTrapezoid

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# First-Order Taylor-Like Formula with an Optimized Reduced Remainder

Formalization of Section 2 of Chaskalovic and Jamshidipour (`arXiv:2112.14162`):

1. **Classical first-order Taylor remainder** (`classicalTaylorRemainder`,
   `\eqref{First_Order_Taylor}`–`\eqref{Epsilon_b_bounded}`): integral remainder representation
   $\epsilon_{a,1}(b) = \int_0^1 (1 - t)\phi'(t)\,dt$ (`\eqref{Epsilon1}`), two-sided
   second-derivative bounds $\frac{b - a}{2} m_2 \le \epsilon_{a,1}(b) \le \frac{b - a}{2} M_2$,
   and vanishing limit $\lim_{b \to a} \epsilon_{a,1}(b) = 0$.
2. **Inductive summation-by-parts integral identity**
   (`sum_integral_Icc_tail_eq_sum_integral_unit`, Lemma `\label{formula_1}`, `\eqref{Lemme_An_Bn}`).
3. **Weighted first-order Taylor-like formula and weight optimization** (`weightedTaylorRemainder`,
   `optimalTaylorRemainder`, Theorem `\label{theorem_1}`,
   `\eqref{Def_epsilon_n+1}`–`\eqref{majoration_epsilon_n+1}`): Peano representation (`\eqref{F1}`),
   panel quadratic bounds $P_1(\lambda), P_2(\lambda)$ (`\eqref{F6}`), unique optimality of the
   composite trapezoidal weights (`Quadrature.compositeTrapezoidalWeight`), error bound
   $\lvert\epsilon_{a,n+1}(b)\rvert \le \frac{b - a}{8 n}(M_2 - m_2)$, $2n$-fold comparison bound
   (`\eqref{majoration_epsilon_n+1_V2}`), Riemann-sum limit as $n \to \infty$, three-point $n = 2$
   case (`\eqref{Formule_3_points}`), and unnormalized-weight analysis
   (Remark `\label{Relation_Poids}`, `\eqref{F1.1}`–`\eqref{Poids_New}`).
4. **Intended-domain witness**: concrete verification on $f(x) = e^x$ over $[0, 1]$ with $n = 2$.

## Main declarations

- `Papers.arxiv_2112_14162.classicalTaylorRemainder`
- `Papers.arxiv_2112_14162.classical_taylor_remainder_eq_integral`
- `Papers.arxiv_2112_14162.classical_taylor_remainder_bounds`
- `Papers.arxiv_2112_14162.sum_integral_Icc_tail_eq_sum_integral_unit`
- `Papers.arxiv_2112_14162.weightedTaylorRemainder`
- `Papers.arxiv_2112_14162.weighted_taylor_remainder_eq_peano`
- `Papers.arxiv_2112_14162.optimal_taylor_weights_iff`
- `Papers.arxiv_2112_14162.optimalTaylorRemainder`
- `Papers.arxiv_2112_14162.new_first_order_taylor_expansion`
- `Papers.arxiv_2112_14162.abs_optimal_taylor_remainder_le`
- `Papers.arxiv_2112_14162.tendsto_optimal_taylor_remainder`
- `Papers.arxiv_2112_14162.abs_optimal_taylor_remainder_le_max_abs`
- `Papers.arxiv_2112_14162.tendsto_optimal_taylor_derivative_sum`
- `Papers.arxiv_2112_14162.three_point_taylor_expansion`
- `Papers.arxiv_2112_14162.unnormalized_taylor_remainder_bounds`

## Source correspondence

- `main.tex` (`arXiv:2112.14162`, Section 2 `\label{B}`):
  - Equations `\eqref{First_Order_Taylor}`–`\eqref{Epsilon_b_bounded}`:
    `classicalTaylorRemainder`, `classical_first_order_taylor_expansion`,
    `classical_taylor_remainder_bounds`, `tendsto_classical_taylor_remainder`.
  - Proposition (`\eqref{Epsilon1}`): `classical_taylor_remainder_eq_integral`.
  - Lemma (`\label{formula_1}`, `\eqref{Lemme_An_Bn}`):
    `sum_integral_Icc_tail_eq_sum_integral_unit`.
  - Theorem (`\label{theorem_1}`, `\eqref{Poids}`–`\eqref{majoration_epsilon_n+1}`):
    `weightedTaylorRemainder`, `weighted_taylor_remainder_eq_peano`, `panelRemainderLowerPoly`,
    `panelRemainderUpperPoly`, `optimal_taylor_weights_iff`, `optimalTaylorRemainder`,
    `new_first_order_taylor_expansion`, `abs_optimal_taylor_remainder_le`,
    `tendsto_optimal_taylor_remainder`.
  - Remarks 1–2 (`\eqref{majoration_epsilon_n+1_V2}`), Example $n = 2$
    (`\eqref{Formule_3_points}`), and Remark (`\label{Relation_Poids}`,
    `\eqref{F1.1}`–`\eqref{Poids_New}`):
    `abs_optimal_taylor_remainder_le_max_abs`, `tendsto_optimal_taylor_derivative_sum`,
    `three_point_taylor_expansion`, `abs_three_point_taylor_remainder_le`,
    `unnormalized_taylor_remainder_eq`, `unnormalized_taylor_remainder_bounds`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2112_14162

open Filter MeasureTheory Set intervalIntegral PaperLib.Quadrature
open scoped Topology Interval

/-! ### 1. Classical First-Order Taylor Remainder -/

section ClassicalTaylor

/-- The classical first-order Taylor normalized remainder
`ε_{a,1}(b) = (f b - f a) / (b - a) - f' a` for `b ≠ a`, extended by `0` at `b = a`. -/
def classicalTaylorRemainder (f f' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if b = a then 0 else (f b - f a) / (b - a) - f' a

/-- Definitional unfolding of `classicalTaylorRemainder`. -/
theorem classicalTaylorRemainder_def (f f' : ℝ → ℝ) (a b : ℝ) :
    classicalTaylorRemainder f f' a b =
      if b = a then 0 else (f b - f a) / (b - a) - f' a := rfl

@[simp, grind =]
theorem classicalTaylorRemainder_self (f f' : ℝ → ℝ) (a : ℝ) :
    classicalTaylorRemainder f f' a a = 0 := by
  simp [classicalTaylorRemainder_def]

/-- Evaluation of `classicalTaylorRemainder` at distinct points `b ≠ a`. -/
theorem classicalTaylorRemainder_of_ne (f f' : ℝ → ℝ) {a b : ℝ} (hba : b ≠ a) :
    classicalTaylorRemainder f f' a b = (f b - f a) / (b - a) - f' a := by
  simp [classicalTaylorRemainder_def, hba]

/-- **Classical first-order Taylor expansion** (`\eqref{First_Order_Taylor}`): for all `a, b : ℝ`,
`f b = f a + (b - a) * f' a + (b - a) * classicalTaylorRemainder f f' a b`. -/
theorem classical_first_order_taylor_expansion (f f' : ℝ → ℝ) (a b : ℝ) :
    f b = f a + (b - a) * f' a + (b - a) * classicalTaylorRemainder f f' a b := by
  by_cases hba : b = a
  · subst hba; simp
  · have hsub : b - a ≠ 0 := sub_ne_zero.mpr hba
    rw [classicalTaylorRemainder_of_ne f f' hba]
    field_simp
    ring

/-- **Integral representation of the classical first-order Taylor remainder** (`\eqref{Epsilon1}`):
for `a < b`, `f, f'` continuous on `[a, b]` and differentiable on `(a, b)` with `f''` bounded on
`(a, b)`,
`classicalTaylorRemainder f f' a b = ∫ t in 0..1, (1 - t) * ((b - a) * f'' (a + t * (b - a)))`. -/
theorem classical_taylor_remainder_eq_integral {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    classicalTaylorRemainder f f' a b =
      ∫ t in (0 : ℝ)..1, (1 - t) * ((b - a) * f'' (a + t * (b - a))) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun t ↦ f' (a + t * (b - a))
  let φ' : ℝ → ℝ := fun t ↦ (b - a) * f'' (a + t * (b - a))
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    hcont'.comp (by fun_prop) fun t ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
    ((hf' _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).comp t
      ((((hasDerivAt_id' t).mul_const (b - a)).const_add a).congr_deriv (by ring))).congr_deriv
      (mul_comm _ _)
  have hφ'_int : IntervalIntegrable φ' volume 0 1 :=
    intervalIntegrable_of_hasDerivAt_Ioo_bounds (m := (b - a) * m₂) (M := (b - a) * M₂)
      zero_le_one hφ_deriv
      (fun t ht ↦ mul_le_mul_of_nonneg_left
        (hbound _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).1 hba_pos.le)
      (fun t ht ↦ mul_le_mul_of_nonneg_left
        (hbound _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).2 hba_pos.le)
  have hφ_int : IntervalIntegrable φ volume 0 1 := hφ_cont.intervalIntegrable_of_Icc zero_le_one
  have hlin_cont : Continuous (fun t : ℝ ↦ 1 - t) := by fun_prop
  have hprod_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * φ' t) volume 0 1 :=
    hφ'_int.continuousOn_mul hlin_cont.continuousOn
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t : ℝ ↦ (1 - t) * φ t) zero_le_one
    (hlin_cont.continuousOn.mul hφ_cont)
    (fun t ht ↦ (((hasDerivAt_id' t).const_sub (1 : ℝ)).mul (hφ_deriv t ht)).congr_deriv (by ring))
    (hprod_int.sub hφ_int)
  rw [intervalIntegral.integral_sub hprod_int hφ_int] at hibp
  have hpull : ∫ t in (0 : ℝ)..1, φ t = (b - a)⁻¹ * ∫ x in a..b, f' x := by
    have h1 :=
      intervalIntegral.integral_comp_mul_add (f := f') (a := (0 : ℝ)) (b := 1) hba_pos.ne' a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h1
    rw [show ∫ t in (0 : ℝ)..1, f' ((b - a) * t + a) = ∫ t in (0 : ℝ)..1, φ t from
      intervalIntegral.integral_congr fun t _ ↦ by dsimp [φ]; ring_nf] at h1
    exact h1
  have hf'_int : IntervalIntegrable f' volume a b := hcont'.intervalIntegrable_of_Icc hab.le
  have hftc : ∫ x in a..b, f' x = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont hf hf'_int
  have hφ0 : φ 0 = f' a := by simp [φ]
  rw [classicalTaylorRemainder_of_ne f f' hab.ne', div_eq_inv_mul, ← hftc, ← hpull]
  linarith

/-- **Classical first-order Taylor remainder bounds** (`\eqref{Epsilon_b_bounded}`): for `a ≤ b`,
if `m₂ ≤ f'' x ≤ M₂` on `(a, b)`, then
`(b - a) / 2 * m₂ ≤ classicalTaylorRemainder f f' a b ≤ (b - a) / 2 * M₂`. -/
theorem classical_taylor_remainder_bounds {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    (b - a) / 2 * m₂ ≤ classicalTaylorRemainder f f' a b ∧
      classicalTaylorRemainder f f' a b ≤ (b - a) / 2 * M₂ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    rw [classical_taylor_remainder_eq_integral hlt hcont hcont' hf hf' hbound]
    have hφ'_int : IntervalIntegrable (fun t ↦ (b - a) * f'' (a + t * (b - a))) volume 0 1 :=
      intervalIntegrable_of_hasDerivAt_Ioo_bounds (f := fun t ↦ f' (a + t * (b - a)))
        (m := (b - a) * m₂) (M := (b - a) * M₂) zero_le_one
        (fun t ht ↦ ((hf' _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).comp t
          ((((hasDerivAt_id' t).mul_const (b - a)).const_add a).congr_deriv (by ring))).congr_deriv
          (mul_comm _ _))
        (fun t ht ↦ mul_le_mul_of_nonneg_left
          (hbound _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).1 hba_pos.le)
        (fun t ht ↦ mul_le_mul_of_nonneg_left
          (hbound _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).2 hba_pos.le)
    have hlin_cont : Continuous (fun t : ℝ ↦ 1 - t) := by fun_prop
    have hprod_int : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) * ((b - a) * f'' (a + t * (b - a)))) volume 0 1 :=
      hφ'_int.continuousOn_mul hlin_cont.continuousOn
    have hint_kern : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t - t ^ 2 / 2)
        (fun t _ ↦ by
          convert (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2) using 1; ring)
        (hlin_cont.intervalIntegrable 0 1)
      linarith
    have hlo : ∫ t in (0 : ℝ)..1, (1 - t) * ((b - a) * m₂) ≤
        ∫ t in (0 : ℝ)..1, (1 - t) * ((b - a) * f'' (a + t * (b - a))) := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one
        ((hlin_cont.mul continuous_const).intervalIntegrable 0 1) hprod_int ?_
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (hbound _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).1 hba_pos.le)
        (by linarith [ht.2])
    have hhi : ∫ t in (0 : ℝ)..1, (1 - t) * ((b - a) * f'' (a + t * (b - a))) ≤
        ∫ t in (0 : ℝ)..1, (1 - t) * ((b - a) * M₂) := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one
        hprod_int ((hlin_cont.mul continuous_const).intervalIntegrable 0 1) ?_
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (hbound _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).2 hba_pos.le)
        (by linarith [ht.2])
    rw [intervalIntegral.integral_mul_const, hint_kern] at hlo hhi
    exact ⟨by linarith, by linarith⟩

/-- **Limit of the classical first-order Taylor remainder** as `b → a`:
if `f` is differentiable at `a` with derivative `f' a`, then
`Tendsto (fun b ↦ classicalTaylorRemainder f f' a b) (𝓝 a) (𝓝 0)`. -/
theorem tendsto_classical_taylor_remainder {f f' : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f (f' a) a) :
    Tendsto (fun b ↦ classicalTaylorRemainder f f' a b) (𝓝 a) (𝓝 0) := by
  have hsl := hasDerivAt_iff_tendsto_slope.mp hf
  rw [Metric.tendsto_nhds] at hsl ⊢
  intro ε hε
  filter_upwards [eventually_nhdsWithin_iff.mp (hsl ε hε)] with b hb
  by_cases hba : b = a
  · simp [hba, hε]
  · simp only [classicalTaylorRemainder_of_ne f f' hba, Real.dist_eq, sub_zero]
    simpa only [Real.dist_eq, slope_def_field] using hb hba

end ClassicalTaylor

/-! ### 2. Inductive Summation-by-Parts Integral Identity -/

section AbelIntegral

/-- **Inductive Abel / summation-by-parts integral identity** (Lemma `\label{formula_1}`,
`\eqref{Lemme_An_Bn}`): for any continuous `u : ℝ → ℝ`, `n ≥ 1`, and sequence `a : ℕ → ℝ` with
partial sums `S k = ∑ j ∈ Finset.range (k + 1), a j`,
`∑ k ∈ Finset.range n, ∫ t in k..n, a k * u t = ∑ k ∈ Finset.range n, ∫ t in k..(k + 1), S k * u t`.
-/
theorem sum_integral_Icc_tail_eq_sum_integral_unit {u : ℝ → ℝ} (hu : Continuous u)
    (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.range n, ∫ t in (k : ℝ)..(n : ℝ), a k * u t =
      ∑ k ∈ Finset.range n, ∫ t in (k : ℝ)..((k + 1 : ℝ)),
        (∑ j ∈ Finset.range (k + 1), a j) * u t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_eq_add_one,
      Finset.sum_range_succ (fun k ↦ ∫ t in (k : ℝ)..(((m + 1 + 1 : ℕ) : ℝ)), a k * u t) (m + 1),
      Finset.sum_range_succ (fun k ↦ ∫ t in (k : ℝ)..((k + 1 : ℝ)),
        (∑ j ∈ Finset.range (k + 1), a j) * u t) (m + 1),
      Nat.cast_add, Nat.cast_one]
    have hsplit : ∀ k ∈ Finset.range (m + 1),
        ∫ t in (k : ℝ)..(((m + 1 : ℕ) : ℝ) + 1), a k * u t =
          (∫ t in (k : ℝ)..((m + 1 : ℕ) : ℝ), a k * u t) +
            ∫ t in ((m + 1 : ℕ) : ℝ)..(((m + 1 : ℕ) : ℝ) + 1), a k * u t := fun k _ ↦
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_const.mul hu).intervalIntegrable _ _)
        ((continuous_const.mul hu).intervalIntegrable _ _)).symm
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih]
    have htail :
        (∑ k ∈ Finset.range (m + 1),
            ∫ t in ((m + 1 : ℕ) : ℝ)..(((m + 1 : ℕ) : ℝ) + 1), a k * u t) +
          ∫ t in ((m + 1 : ℕ) : ℝ)..(((m + 1 : ℕ) : ℝ) + 1), a (m + 1) * u t =
        ∫ t in ((m + 1 : ℕ) : ℝ)..(((m + 1 : ℕ) : ℝ) + 1),
          (∑ j ∈ Finset.range (m + 1 + 1), a j) * u t := by
      rw [← Finset.sum_range_succ (fun k ↦
          ∫ t in ((m + 1 : ℕ) : ℝ)..(((m + 1 : ℕ) : ℝ) + 1), a k * u t) (m + 1),
        ← intervalIntegral.integral_finsetSum (f := fun k t ↦ a k * u t) fun k _ ↦
          (continuous_const.mul hu).intervalIntegrable _ _]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      exact (Finset.sum_mul (Finset.range (m + 1 + 1)) a (u t)).symm
    rw [add_assoc, htail]

end AbelIntegral

/-! ### 3. Weighted First-Order Taylor-Like Formula and Weight Optimization -/

section WeightedTaylor

/-- The weighted first-order Taylor-like normalized remainder (`\eqref{Def_epsilon_n+1}`):
`ε_{a,n+1}(b) = (f b - f a) / (b - a) - ∑ k ≤ n, ω k * f' (a + k * ((b - a) / n))` for `b ≠ a`,
extended by `0` at `b = a`. -/
def weightedTaylorRemainder (f f' : ℝ → ℝ) (ω : ℕ → ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  if b = a then 0 else
    (f b - f a) / (b - a) -
      ∑ k ∈ Finset.range (n + 1), ω k * f' (a + (k : ℝ) * ((b - a) / n))

/-- Definitional unfolding of `weightedTaylorRemainder`. -/
theorem weightedTaylorRemainder_def (f f' : ℝ → ℝ) (ω : ℕ → ℝ) (n : ℕ) (a b : ℝ) :
    weightedTaylorRemainder f f' ω n a b =
      if b = a then 0 else
        (f b - f a) / (b - a) -
          ∑ k ∈ Finset.range (n + 1), ω k * f' (a + (k : ℝ) * ((b - a) / n)) := rfl

@[simp, grind =]
theorem weightedTaylorRemainder_self (f f' : ℝ → ℝ) (ω : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    weightedTaylorRemainder f f' ω n a a = 0 := by
  simp [weightedTaylorRemainder_def]

/-- Evaluation of `weightedTaylorRemainder` at distinct points `b ≠ a`. -/
theorem weightedTaylorRemainder_of_ne (f f' : ℝ → ℝ) (ω : ℕ → ℝ) (n : ℕ) {a b : ℝ}
    (hba : b ≠ a) :
    weightedTaylorRemainder f f' ω n a b =
      (f b - f a) / (b - a) -
        ∑ k ∈ Finset.range (n + 1), ω k * f' (a + (k : ℝ) * ((b - a) / n)) := by
  simp [weightedTaylorRemainder_def, hba]

/-- **Weighted first-order Taylor-like identity** (`\eqref{Def_epsilon_n+1}`): for all `a, b : ℝ`,
`f b - f a` equals `(b - a) * ∑ k ≤ n, ω k * f' (a + k * ((b - a) / n))` plus
`(b - a) * weightedTaylorRemainder f f' ω n a b`. -/
theorem weighted_first_order_taylor_expansion (f f' : ℝ → ℝ) (ω : ℕ → ℝ) (n : ℕ)
    (a b : ℝ) :
    f b = f a + (b - a) * ∑ k ∈ Finset.range (n + 1), ω k * f' (a + (k : ℝ) * ((b - a) / n)) +
      (b - a) * weightedTaylorRemainder f f' ω n a b := by
  by_cases hba : b = a
  · subst hba; simp
  · have hsub : b - a ≠ 0 := sub_ne_zero.mpr hba
    rw [weightedTaylorRemainder_of_ne f f' ω n hba]
    field_simp
    ring

/-- **Peano kernel representation of `weightedTaylorRemainder`** (`\eqref{F1}`): for `a < b`,
`0 < n`, `∑ k ≤ n, ω k = 1`, `f, f'` continuous on `[a, b]` and differentiable on `(a, b)` with
`m₂ ≤ f'' x ≤ M₂` on `(a, b)`, `weightedTaylorRemainder f f' ω n a b` equals
`∫ t in 0..1, weightedTaylorPeanoKernel ω n t * ((b - a) * f'' (a + t * (b - a)))`. -/
theorem weighted_taylor_remainder_eq_peano {f f' f'' : ℝ → ℝ} {ω : ℕ → ℝ} {a b m₂ M₂ : ℝ}
    {n : ℕ} (hab : a < b) (hn : 0 < n) (hcont : ContinuousOn f (Icc a b))
    (hcont' : ContinuousOn f' (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂)
    (hsum : ∑ k ∈ Finset.range (n + 1), ω k = 1) :
    weightedTaylorRemainder f f' ω n a b =
      ∫ t in (0 : ℝ)..1,
        weightedTaylorPeanoKernel ω n t * ((b - a) * f'' (a + t * (b - a))) := by
  have hf'_int : IntervalIntegrable f' volume a b := hcont'.intervalIntegrable_of_Icc hab.le
  have hftc : ∫ x in a..b, f' x = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont hf hf'_int
  rw [weightedTaylorRemainder_of_ne f f' ω n hab.ne', div_eq_inv_mul, ← hftc]
  exact integral_sub_weighted_eq_peano hab hn hcont' hf' hbound hsum

/-- Lower panel remainder quadratic `P₁(λ) = m₂ * λ² - (λ - 1)² * M₂` (`\eqref{F6}`). -/
def panelRemainderLowerPoly (m₂ M₂ lam : ℝ) : ℝ :=
  m₂ * lam ^ 2 - (lam - 1) ^ 2 * M₂

/-- Upper panel remainder quadratic `P₂(λ) = M₂ * λ² - (λ - 1)² * m₂` (`\eqref{F6}`). -/
def panelRemainderUpperPoly (m₂ M₂ lam : ℝ) : ℝ :=
  M₂ * lam ^ 2 - (lam - 1) ^ 2 * m₂

/-- The panel spread `P₂(λ) - P₁(λ) = (M₂ - m₂) * (2 * λ² - 2 * λ + 1)` is uniquely minimized at
`λ = 1 / 2` whenever `m₂ < M₂`. -/
theorem panelRemainderSpread_eq_and_min (m₂ M₂ lam : ℝ) :
    panelRemainderUpperPoly m₂ M₂ lam - panelRemainderLowerPoly m₂ M₂ lam =
      (M₂ - m₂) * (2 * lam ^ 2 - 2 * lam + 1) ∧
    (m₂ < M₂ →
      (M₂ - m₂) / 2 ≤ panelRemainderUpperPoly m₂ M₂ lam - panelRemainderLowerPoly m₂ M₂ lam ∧
      (panelRemainderUpperPoly m₂ M₂ lam - panelRemainderLowerPoly m₂ M₂ lam = (M₂ - m₂) / 2 ↔
        lam = 1 / 2)) := by
  have hid : panelRemainderUpperPoly m₂ M₂ lam - panelRemainderLowerPoly m₂ M₂ lam =
      (M₂ - m₂) * (2 * lam ^ 2 - 2 * lam + 1) := by
    simp only [panelRemainderUpperPoly, panelRemainderLowerPoly]; ring
  refine ⟨hid, fun hmM ↦ ?_⟩
  have hpos : 0 < M₂ - m₂ := sub_pos.mpr hmM
  have hsq : 2 * lam ^ 2 - 2 * lam + 1 = 2 * (lam - 1 / 2) ^ 2 + 1 / 2 := by ring
  rw [hid, hsq]
  refine ⟨by nlinarith [sq_nonneg (lam - 1 / 2)], ?_⟩
  constructor
  · intro heq
    have h0 : (lam - 1 / 2) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp h0]
  · intro rfl; ring

/-- **Optimality characterization of the composite trapezoidal weights**
(Theorem `\label{theorem_1}`, `\eqref{Poids}`): among normalized weight sequences
`∑ k ≤ n, ω k = 1` (`n ≥ 1`), the worst-case Peano kernel $L^1$ norm attains its global minimum
`1 / (4 * n)` if and only if `ω k = compositeTrapezoidalWeight n k` for every `k ≤ n`
(`ω 0 = ω n = 1 / (2n)`, `ω k = 1 / n` for `0 < k < n`). -/
theorem optimal_taylor_weights_iff {ω : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hsum : ∑ k ∈ Finset.range (n + 1), ω k = 1) :
    ∫ t in (0 : ℝ)..1, |weightedTaylorPeanoKernel ω n t| = 1 / (4 * (n : ℝ)) ↔
      ∀ k ≤ n, ω k = compositeTrapezoidalWeight n k :=
  integral_abs_weightedTaylorPeanoKernel_eq_iff hn hsum

/-- The normalized remainder `ε_{a,n+1}(b)` associated with the optimal composite trapezoidal
weights `Quadrature.compositeTrapezoidalWeight n`. -/
def optimalTaylorRemainder (f f' : ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  weightedTaylorRemainder f f' (compositeTrapezoidalWeight n) n a b

/-- Definitional unfolding of `optimalTaylorRemainder`. -/
theorem optimalTaylorRemainder_def (f f' : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    optimalTaylorRemainder f f' n a b =
      weightedTaylorRemainder f f' (compositeTrapezoidalWeight n) n a b := rfl

@[simp, grind =]
theorem optimalTaylorRemainder_self (f f' : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    optimalTaylorRemainder f f' n a a = 0 := by
  simp [optimalTaylorRemainder_def]

/-- **New first-order Taylor-like expansion** (Theorem `\label{theorem_1}`,
`\eqref{Generalized_Taylor}`): for `a ≠ b` and `0 < n`, `f b - f a` equals `(b - a)` times
`(f' b + f' a) / (2 * n) + (1 / n) * ∑ k ∈ Finset.Ico 1 n, f' (a + k * ((b - a) / n))`
plus `(b - a) * optimalTaylorRemainder f f' n a b`. -/
theorem new_first_order_taylor_expansion (f f' : ℝ → ℝ) {n : ℕ} (hn : 0 < n)
    {a b : ℝ} (hab : a ≠ b) :
    f b = f a + (b - a) *
        ((f' b + f' a) / (2 * (n : ℝ)) +
          (1 / (n : ℝ)) * ∑ k ∈ Finset.Ico 1 n, f' (a + (k : ℝ) * ((b - a) / n))) +
      (b - a) * optimalTaylorRemainder f f' n a b := by
  have h1 := weighted_first_order_taylor_expansion f f' (compositeTrapezoidalWeight n) n a b
  have hsum_eq :
      ∑ k ∈ Finset.range (n + 1),
          compositeTrapezoidalWeight n k * f' (a + (k : ℝ) * ((b - a) / n)) =
        (f' b + f' a) / (2 * (n : ℝ)) +
          (1 / (n : ℝ)) * ∑ k ∈ Finset.Ico 1 n, f' (a + (k : ℝ) * ((b - a) / n)) := by
    have hmul := mul_sum_compositeTrapezoidalWeight_eq_compositeTrapezoidal f' a b hn
    rw [compositeTrapezoidal_eq_step_mul_sum_Ico f' a b hn.ne', trapezoidalStep_def] at hmul
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hdiv : ∑ k ∈ Finset.range (n + 1),
        compositeTrapezoidalWeight n k * f' (trapezoidalNode a b n k) =
        (1 / (n : ℝ)) *
          ((f' a + f' b) / 2 + ∑ k ∈ Finset.Ico 1 n, f' (trapezoidalNode a b n k)) := by
      apply mul_left_cancel₀ hba
      rw [hmul]; ring
    have hcongr : ∀ k, trapezoidalNode a b n k = a + (k : ℝ) * ((b - a) / n) := fun k ↦ by
      simp [trapezoidalNode_def, trapezoidalStep_def]
    simp_rw [hcongr] at hdiv
    rw [hdiv]; ring
  rw [h1, hsum_eq, optimalTaylorRemainder_def]

/-- **Main remainder bound of the new first-order Taylor-like theorem**
(Theorem `\label{theorem_1}`, `\eqref{majoration_epsilon_n+1}`): for `a ≤ b`, `0 < n`, `f, f'`
continuous on `[a, b]` and differentiable on `(a, b)` with `m₂ ≤ f'' x ≤ M₂` on `(a, b)`,
`|optimalTaylorRemainder f f' n a b| ≤ (b - a) / (8 * n) * (M₂ - m₂)`. -/
theorem abs_optimal_taylor_remainder_le {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : 0 < n) (hcont : ContinuousOn f (Icc a b))
    (hcont' : ContinuousOn f' (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    |optimalTaylorRemainder f f' n a b| ≤ (b - a) / (8 * (n : ℝ)) * (M₂ - m₂) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hf'_int : IntervalIntegrable f' volume a b := hcont'.intervalIntegrable_of_Icc hab
    have hftc : ∫ x in a..b, f' x = f b - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hf hf'_int
    have hosc := abs_integral_sub_compositeTrapezoidal_le_oscillation (f := f') (f' := f'')
      hab hn hcont' hf' hbound
    rw [hftc, ← mul_sum_compositeTrapezoidalWeight_eq_compositeTrapezoidal f' a b hn] at hosc
    have hcongr : ∀ k, trapezoidalNode a b n k = a + (k : ℝ) * ((b - a) / n) := fun k ↦ by
      simp [trapezoidalNode_def, trapezoidalStep_def]
    simp_rw [hcongr] at hosc
    have habs : |(f b - f a) - (b - a) * ∑ k ∈ Finset.range (n + 1),
        compositeTrapezoidalWeight n k * f' (a + (k : ℝ) * ((b - a) / n))| =
        (b - a) * |optimalTaylorRemainder f f' n a b| := by
      conv_rhs => rw [← abs_of_pos hba_pos]
      rw [← abs_mul, optimalTaylorRemainder_def, weightedTaylorRemainder_of_ne _ _ _ _ hlt.ne']
      congr 1; field_simp
    rw [habs] at hosc
    calc |optimalTaylorRemainder f f' n a b|
        ≤ ((b - a) ^ 2 / (8 * (n : ℝ)) * (M₂ - m₂)) / (b - a) :=
          (le_div_iff₀' hba_pos).mpr hosc
      _ = (b - a) / (8 * (n : ℝ)) * (M₂ - m₂) := by field_simp

/-- **Vanishing limit of `optimalTaylorRemainder`** as `b → a` (`\eqref{majoration_epsilon_n+1}`):
if `f` is `C^2` on an open neighborhood `Ioo u v` of `a` with bounded second derivative `f''` on
`Ioo u v`, then `Tendsto (fun b ↦ optimalTaylorRemainder f f' n a b) (𝓝 a) (𝓝 0)` for every `n ≥ 1`.
-/
theorem tendsto_optimal_taylor_remainder {f f' f'' : ℝ → ℝ} {a u v M : ℝ} {n : ℕ}
    (hn : 0 < n) (hau : u < a) (hav : a < v)
    (hf : ∀ x ∈ Ioo u v, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Ioo u v, |f'' x| ≤ M) :
    Tendsto (fun b ↦ optimalTaylorRemainder f f' n a b) (𝓝 a) (𝓝 0) := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨hau, hav⟩)
  have hnhds : Ioo u v ∈ 𝓝 a := Ioo_mem_nhds hau hav
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := (4 * (n : ℝ) * ε) / (M + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [hnhds, Metric.ball_mem_nhds a hδ] with b hb_uv hb_ball
  rw [Real.dist_eq, sub_zero]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hsub : Icc a b ⊆ Ioo u v :=
      fun x hx ↦ ⟨lt_of_lt_of_le hau hx.1, lt_of_le_of_lt hx.2 hb_uv.2⟩
    have hbnd := abs_optimal_taylor_remainder_le (m₂ := -M) (M₂ := M) hab.le hn
      (fun x hx ↦ (hf x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf' x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x (hsub (Ioo_subset_Icc_self hx)))
      (fun x hx ↦ hf' x (hsub (Ioo_subset_Icc_self hx)))
      (fun x hx ↦ abs_le.mp (hM x (hsub (Ioo_subset_Icc_self hx))))
    have hdist : b - a < δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hab)] at hb_ball; exact hb_ball
    have hle : (b - a) / (8 * (n : ℝ)) * (M - -M) ≤ (b - a) * (M + 1) / (4 * (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [show M - -M = 2 * M by ring]
      have h1 : (b - a) / (8 * (n : ℝ)) * (2 * M) = (b - a) * M / (4 * (n : ℝ)) := by ring
      rw [h1]; gcongr; linarith
    calc |optimalTaylorRemainder f f' n a b|
        ≤ (b - a) * (M + 1) / (4 * (n : ℝ)) := hbnd.trans hle
      _ < δ * (M + 1) / (4 * (n : ℝ)) := by gcongr
      _ = ε := by dsimp [δ]; field_simp
  · simp [hε]
  · have hsub : Icc b a ⊆ Ioo u v :=
      fun x hx ↦ ⟨lt_of_lt_of_le hb_uv.1 hx.1, lt_of_le_of_lt hx.2 hav⟩
    have hbnd := abs_optimal_taylor_remainder_le (a := b) (b := a) (m₂ := -M) (M₂ := M) hba.le hn
      (fun x hx ↦ (hf x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf' x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x (hsub (Ioo_subset_Icc_self hx)))
      (fun x hx ↦ hf' x (hsub (Ioo_subset_Icc_self hx)))
      (fun x hx ↦ abs_le.mp (hM x (hsub (Ioo_subset_Icc_self hx))))
    have hsymm : optimalTaylorRemainder f f' n a b = optimalTaylorRemainder f f' n b a := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [optimalTaylorRemainder_def, weightedTaylorRemainder_of_ne _ _ _ _ hba.ne,
        optimalTaylorRemainder_def, weightedTaylorRemainder_of_ne _ _ _ _ hba.ne']
      have h1 : (f b - f a) / (b - a) = (f a - f b) / (a - b) := by
        rw [← neg_sub (f a) (f b), ← neg_sub a b, neg_div_neg_eq]
      have h2 : ∑ k ∈ Finset.range (n + 1),
            compositeTrapezoidalWeight n k * f' (a + (k : ℝ) * ((b - a) / n)) =
          ∑ k ∈ Finset.range (n + 1),
            compositeTrapezoidalWeight n k * f' (b + (k : ℝ) * ((a - b) / n)) := by
        rw [← Finset.sum_range_reflect (fun k ↦
          compositeTrapezoidalWeight n k * f' (b + (k : ℝ) * ((a - b) / n))) (n + 1)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hw : compositeTrapezoidalWeight n (n - k) = compositeTrapezoidalWeight n k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp [compositeTrapezoidalWeight_def, hn.ne']
          · rcases hkn.eq_or_lt with rfl | hklt
            · simp [compositeTrapezoidalWeight_def, hn.ne']
            · have h2 : n - k < n := Nat.sub_lt hn hk0
              simp [compositeTrapezoidalWeight_def, hn.ne', h2, hk0.ne', hklt.ne, hklt]
        have hpt : b + ((n - k : ℕ) : ℝ) * ((a - b) / n) = a + (k : ℝ) * ((b - a) / n) := by
          rw [Nat.cast_sub hkn]; field_simp; ring
        rw [Nat.add_sub_cancel, hw, hpt]
      rw [h1, h2]
    have hdist : a - b < δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hba)] at hb_ball
      exact hb_ball
    have hle : (a - b) / (8 * (n : ℝ)) * (M - -M) ≤ (a - b) * (M + 1) / (4 * (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [show M - -M = 2 * M by ring]
      have h1 : (a - b) / (8 * (n : ℝ)) * (2 * M) = (a - b) * M / (4 * (n : ℝ)) := by ring
      rw [h1]; gcongr; linarith
    calc |optimalTaylorRemainder f f' n a b|
        = |optimalTaylorRemainder f f' n b a| := by rw [hsymm]
      _ ≤ (a - b) * (M + 1) / (4 * (n : ℝ)) := hbnd.trans hle
      _ < δ * (M + 1) / (4 * (n : ℝ)) := by gcongr
      _ = ε := by dsimp [δ]; field_simp

end WeightedTaylor

/-! ### 4. Remarks, Three-Point Case (`n = 2`), and Unnormalized Weights -/

section RemarksAndExamples

/-- **Comparison bound (`2n`-fold improvement over classical Taylor)** (Remark 1,
`\eqref{majoration_epsilon_n+1_V2}`):
`|optimalTaylorRemainder f f' n a b| ≤ (b - a) / (4 * n) * max |m₂| |M₂|`. -/
theorem abs_optimal_taylor_remainder_le_max_abs {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : 0 < n) (hcont : ContinuousOn f (Icc a b))
    (hcont' : ContinuousOn f' (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    |optimalTaylorRemainder f f' n a b| ≤ (b - a) / (4 * (n : ℝ)) * max |m₂| |M₂| := by
  have h1 := abs_optimal_taylor_remainder_le hab hn hcont hcont' hf hf' hbound
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hosc : M₂ - m₂ ≤ 2 * max |m₂| |M₂| := by
    linarith [neg_abs_le m₂, le_abs_self M₂, le_max_left |m₂| |M₂|, le_max_right |m₂| |M₂|]
  calc |optimalTaylorRemainder f f' n a b|
      ≤ (b - a) / (8 * (n : ℝ)) * (M₂ - m₂) := h1
    _ ≤ (b - a) / (8 * (n : ℝ)) * (2 * max |m₂| |M₂|) :=
        mul_le_mul_of_nonneg_left hosc (by positivity)
    _ = (b - a) / (4 * (n : ℝ)) * max |m₂| |M₂| := by ring

/-- **Riemann-sum / Fundamental Theorem of Calculus limit as `n → ∞`** (Remark 2 of Section 2):
for `a ≤ b` and `f, f'` continuous on `[a, b]` and differentiable on `(a, b)` with
`m₂ ≤ f'' x ≤ M₂` on `(a, b)`, the weighted derivative sum converges to `f b - f a` as `n → ∞`. -/
theorem tendsto_optimal_taylor_derivative_sum {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    Tendsto (fun n : ℕ ↦
        (b - a) * ∑ k ∈ Finset.range (n + 1),
          compositeTrapezoidalWeight n k * f' (a + (k : ℝ) * ((b - a) / n)))
      atTop (nhds (f b - f a)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hf'_int : IntervalIntegrable f' volume a b := hcont'.intervalIntegrable_of_Icc hab
    have hftc : ∫ x in a..b, f' x = f b - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hf hf'_int
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := (b - a) ^ 2 / 8 * max (M₂ - m₂) 0
    have hC₀ : 0 ≤ C := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hosc := abs_integral_sub_compositeTrapezoidal_le_oscillation
      (f := f') (f' := f'') hab hn_pos hcont' hf' hbound
    rw [hftc, ← mul_sum_compositeTrapezoidalWeight_eq_compositeTrapezoidal f' a b hn_pos] at hosc
    have hcongr : ∀ k, trapezoidalNode a b n k = a + (k : ℝ) * ((b - a) / n) := fun k ↦ by
      simp [trapezoidalNode_def, trapezoidalStep_def]
    simp_rw [hcongr] at hosc
    rw [Real.dist_eq, abs_sub_comm]
    have hbound_le : (b - a) ^ 2 / (8 * (n : ℝ)) * (M₂ - m₂) ≤ C / (n : ℝ) := by
      have h1 : (b - a) ^ 2 / (8 * (n : ℝ)) * (M₂ - m₂) =
          ((b - a) ^ 2 / 8 * (M₂ - m₂)) / (n : ℝ) := by ring
      have h2 : (b - a) ^ 2 / 8 * (M₂ - m₂) ≤ C := by
        dsimp [C]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      rw [h1]; gcongr
    have hn_gt : C / ε < (n : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
    have hdiv_lt : C / (n : ℝ) < ε := (div_lt_iff₀ hn_real).mpr
      ((div_lt_iff₀ hε).mp hn_gt |>.trans_eq (mul_comm _ _))
    exact (hosc.trans hbound_le).trans_lt hdiv_lt

/-- **Three-point Taylor-like expansion (`n = 2`)** (`\eqref{Formule_3_points}`): for all
`a, b : ℝ`, `f b` equals `f a + (b - a) * ((f' a + 2 * f' ((a + b) / 2) + f' b) / 4)` plus
`(b - a) * optimalTaylorRemainder f f' 2 a b`. -/
theorem three_point_taylor_expansion (f f' : ℝ → ℝ) (a b : ℝ) :
    f b = f a + (b - a) * ((f' a + 2 * f' ((a + b) / 2) + f' b) / 4) +
      (b - a) * optimalTaylorRemainder f f' 2 a b := by
  by_cases hab : a = b
  · subst hab; simp
  · have h := new_first_order_taylor_expansion f f' (by norm_num : 0 < 2) hab
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton] at h
    have hmid : a + ((1 : ℕ) : ℝ) * ((b - a) / ((2 : ℕ) : ℝ)) = (a + b) / 2 := by
      norm_num; ring
    rw [hmid] at h
    rw [h]; ring

/-- **Three-point remainder bound (`n = 2`)**: for `a ≤ b`,
`|optimalTaylorRemainder f f' 2 a b| ≤ (b - a) / 16 * (M₂ - m₂)`. -/
theorem abs_three_point_taylor_remainder_le {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    |optimalTaylorRemainder f f' 2 a b| ≤ (b - a) / 16 * (M₂ - m₂) := by
  have h := abs_optimal_taylor_remainder_le hab (by norm_num : 0 < 2) hcont hcont' hf hf' hbound
  norm_num at h ⊢
  exact h

/-- The unnormalized weight sequence (`\eqref{Poids_New}`, Remark `\label{Relation_Poids}`):
`ω₀ = 1 / (2n)` and `ω_k = 1 / n` for all `k > 0` (so `∑ k ≤ n, ω_k = 1 + 1 / (2n)`). -/
def unnormalizedHalfStepWeight (n k : ℕ) : ℝ :=
  if k = 0 then 1 / (2 * (n : ℝ)) else 1 / (n : ℝ)

/-- **Decomposition of `weightedTaylorRemainder` without weight normalization**
(Remark `\label{Relation_Poids}`, `\eqref{F1.1}`): for `a < b` and `0 < n`,
`weightedTaylorRemainder f f' ω n a b` equals
`∫ t in 0..1, weightedTaylorPeanoKernel ω n t * ((b - a) * f'' (a + t * (b - a)))` plus
`(1 - ∑ k ≤ n, ω k) * f' b`. -/
theorem unnormalized_taylor_remainder_eq {f f' f'' : ℝ → ℝ} {ω : ℕ → ℝ} {a b m₂ M₂ : ℝ}
    {n : ℕ} (hab : a < b) (hn : 0 < n) (hcont : ContinuousOn f (Icc a b))
    (hcont' : ContinuousOn f' (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    weightedTaylorRemainder f f' ω n a b =
      (∫ t in (0 : ℝ)..1,
        weightedTaylorPeanoKernel ω n t * ((b - a) * f'' (a + t * (b - a)))) +
        (1 - ∑ k ∈ Finset.range (n + 1), ω k) * f' b := by
  let δ : ℝ := 1 - ∑ k ∈ Finset.range (n + 1), ω k
  let ω' : ℕ → ℝ := fun k ↦ if k = n then ω n + δ else ω k
  have hω'_n : ω' n = ω n + δ := by simp [ω']
  have hω'_lt : ∀ k < n, ω' k = ω k := fun k hk ↦ by simp [ω', hk.ne]
  have hsum' : ∑ k ∈ Finset.range (n + 1), ω' k = 1 := by
    rw [Finset.sum_range_succ, hω'_n,
      Finset.sum_congr rfl fun k hk ↦ hω'_lt k (Finset.mem_range.mp hk)]
    dsimp [δ]; rw [Finset.sum_range_succ]; ring
  have hker : weightedTaylorPeanoKernel ω' n = weightedTaylorPeanoKernel ω n := by
    ext t
    simp only [weightedTaylorPeanoKernel_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsum_k : ∑ j ∈ Finset.range (k + 1), ω' j = ∑ j ∈ Finset.range (k + 1), ω j :=
      Finset.sum_congr rfl fun j hj ↦
        hω'_lt j (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) (Finset.mem_range.mp hk))
    rw [hsum_k]
  have hpeano' := weighted_taylor_remainder_eq_peano hab hn hcont hcont' hf hf' hbound hsum'
  rw [hker] at hpeano'
  have hrem_diff : weightedTaylorRemainder f f' ω n a b =
      weightedTaylorRemainder f f' ω' n a b + δ * f' b := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [weightedTaylorRemainder_of_ne f f' ω n hab.ne',
      weightedTaylorRemainder_of_ne f f' ω' n hab.ne',
      Finset.sum_range_succ, Finset.sum_range_succ, hω'_n,
      Finset.sum_congr rfl (fun k hk ↦ by rw [← hω'_lt k (Finset.mem_range.mp hk)])]
    have hpt : a + (n : ℝ) * ((b - a) / n) = b := by field_simp; ring
    rw [hpt]; ring
  rw [hrem_diff, hpeano']

/-- **Two-sided remainder bounds for the unnormalized half-step weights** (`\eqref{Poids_New}`,
`\eqref{epsilon1_final_V2}`, Remark `\label{Relation_Poids}`): when `m₁ ≤ f' x ≤ M₁` and
`m₂ ≤ f'' x ≤ M₂` on `(a, b)`, `weightedTaylorRemainder f f' (unnormalizedHalfStepWeight n) n a b`
lies between `(b - a) / (8 * n) * (m₂ - M₂) - M₁ / (2 * n)` and
`(b - a) / (8 * n) * (M₂ - m₂) - m₁ / (2 * n)`. -/
theorem unnormalized_taylor_remainder_bounds {f f' f'' : ℝ → ℝ} {a b m₁ M₁ m₂ M₂ : ℝ} {n : ℕ}
    (hab : a < b) (hn : 0 < n) (hcont : ContinuousOn f (Icc a b))
    (hcont' : ContinuousOn f' (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound₁ : ∀ x ∈ Ioo a b, m₁ ≤ f' x ∧ f' x ≤ M₁)
    (hbound₂ : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    (b - a) / (8 * (n : ℝ)) * (m₂ - M₂) - M₁ / (2 * (n : ℝ)) ≤
        weightedTaylorRemainder f f' (unnormalizedHalfStepWeight n) n a b ∧
      weightedTaylorRemainder f f' (unnormalizedHalfStepWeight n) n a b ≤
        (b - a) / (8 * (n : ℝ)) * (M₂ - m₂) - m₁ / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 : unnormalizedHalfStepWeight n 0 = 1 / (2 * (n : ℝ)) := by
    simp [unnormalizedHalfStepWeight]
  have hpos_w : ∀ k, 0 < k → unnormalizedHalfStepWeight n k = 1 / (n : ℝ) := fun k hk ↦ by
    simp [unnormalizedHalfStepWeight, hk.ne']
  have hsum_w : ∑ k ∈ Finset.range (n + 1), unnormalizedHalfStepWeight n k =
      1 + 1 / (2 * (n : ℝ)) := by
    rw [Finset.sum_range_succ', h0,
      Finset.sum_congr rfl fun k _ ↦ hpos_w (k + 1) (Nat.succ_pos k),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hker_eq : weightedTaylorPeanoKernel (unnormalizedHalfStepWeight n) n =
      weightedTaylorPeanoKernel (compositeTrapezoidalWeight n) n := by
    ext t
    simp only [weightedTaylorPeanoKernel_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hsum_k : ∑ j ∈ Finset.range (k + 1), unnormalizedHalfStepWeight n j =
        ∑ j ∈ Finset.range (k + 1), compositeTrapezoidalWeight n j := by
      have hw0 : compositeTrapezoidalWeight n 0 = 1 / (2 * (n : ℝ)) := by
        simp [compositeTrapezoidalWeight_def, hn.ne']
      rw [Finset.sum_range_succ', Finset.sum_range_succ', h0, hw0]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j + 1 < n :=
        Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Finset.mem_range.mp hj)) hk_lt
      rw [hpos_w (j + 1) (Nat.succ_pos j)]
      simp [hj_lt]
    rw [hsum_k]
  have hopt_peano := weighted_taylor_remainder_eq_peano hab hn hcont hcont' hf hf' hbound₂
    (sum_compositeTrapezoidalWeight hn)
  have hopt_bnd := abs_le.mp (abs_optimal_taylor_remainder_le hab.le hn hcont hcont' hf hf' hbound₂)
  rw [optimalTaylorRemainder_def, hopt_peano, ← hker_eq] at hopt_bnd
  have hfb : m₁ ≤ f' b ∧ f' b ≤ M₁ := by
    have hne : (𝓝[Ioo a b] b).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hab]; infer_instance
    have hlim_f' : Tendsto f' (𝓝[Ioo a b] b) (𝓝 (f' b)) :=
      (hcont' b (right_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_mono b Ioo_subset_Icc_self)
    exact ⟨ge_of_tendsto hlim_f' (eventually_mem_nhdsWithin.mono fun x hx ↦ (hbound₁ x hx).1),
      le_of_tendsto hlim_f' (eventually_mem_nhdsWithin.mono fun x hx ↦ (hbound₁ x hx).2)⟩
  rw [unnormalized_taylor_remainder_eq hab hn hcont hcont' hf hf' hbound₂, hsum_w]
  have hcoeff : 1 - (1 + 1 / (2 * (n : ℝ))) = -(1 / (2 * (n : ℝ))) := by ring
  rw [hcoeff]
  have hdiv1 : -(1 / (2 * (n : ℝ))) * f' b ≤ -(m₁ / (2 * (n : ℝ))) := by
    have hmul : m₁ * (1 / (2 * (n : ℝ))) ≤ f' b * (1 / (2 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hfb.1 (by positivity)
    linarith [show m₁ / (2 * (n : ℝ)) = m₁ * (1 / (2 * (n : ℝ))) by ring]
  have hdiv2 : -(M₁ / (2 * (n : ℝ))) ≤ -(1 / (2 * (n : ℝ))) * f' b := by
    have hmul : f' b * (1 / (2 * (n : ℝ))) ≤ M₁ * (1 / (2 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hfb.2 (by positivity)
    linarith [show M₁ / (2 * (n : ℝ)) = M₁ * (1 / (2 * (n : ℝ))) by ring]
  set I : ℝ := ∫ t in (0 : ℝ)..1,
    weightedTaylorPeanoKernel (unnormalizedHalfStepWeight n) n t * ((b - a) * f'' (a + t * (b - a)))
  set B : ℝ := (b - a) / (8 * (n : ℝ)) * (M₂ - m₂)
  have hneg_bnd : (b - a) / (8 * (n : ℝ)) * (m₂ - M₂) = -B := by dsimp [B]; ring
  rw [hneg_bnd]
  exact ⟨by linarith [hopt_bnd.1], by linarith [hopt_bnd.2]⟩

end RemarksAndExamples

/-! ### 5. Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete intended-domain witness for the three-point (`n = 2`) Taylor-like theorem on
`f(x) = exp x` over `[0, 1]`, where `1 ≤ f''(x) ≤ exp 1`. -/
theorem witness_exp_three_point_taylor :
    |optimalTaylorRemainder Real.exp Real.exp 2 0 1| ≤ (1 : ℝ) / 16 * (Real.exp 1 - 1) := by
  simpa using abs_three_point_taylor_remainder_le (f := Real.exp) (f' := Real.exp)
    (f'' := Real.exp) (a := 0) (b := 1) (m₂ := 1) (M₂ := Real.exp 1)
    zero_le_one Real.continuous_exp.continuousOn Real.continuous_exp.continuousOn
    (fun x _ ↦ Real.hasDerivAt_exp x) (fun x _ ↦ Real.hasDerivAt_exp x)
    (fun x hx ↦ ⟨Real.one_le_exp hx.1.le, Real.exp_le_exp.mpr hx.2.le⟩)

end Witness

end Papers.arxiv_2112_14162
