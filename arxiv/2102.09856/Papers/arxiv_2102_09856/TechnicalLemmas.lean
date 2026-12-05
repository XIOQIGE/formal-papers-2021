module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich, Martin S.
   Krejca, Louise Molitor, "The Flip Schelling Process on Random Geometric and Erd\"os-R\'enyi
   Graphs", arXiv:2102.09856, https://arxiv.org/abs/2102.09856. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Technical Lemmas for the Flip-Schelling-Process on Random Graphs

This module formalizes the probability and analytic technical lemmas of Section 2.1 of
Bläsius–Friedrich–Krejca–Molitor (arXiv:2102.09856), under standard Lean axioms, together with
explicit finite counterexamples for the two lemmas in Section 2.1 that omit independence
hypotheses in their stated form.

## Main declarations

- `binomial_ge_prob_ge_half`: for independent `X ~ Bin(n, p)` and `Y ~ Bin(n, q)` with `q ≤ p`,
  `1 / 2 ≤ P.real {ω | Y ω ≤ X ω}`.
- `dominating_binomial_counterexample`, `exists_dependent_binomial_ge_lt_half`: explicit 4-point
  dependent counterexample with `X, Y ~ Bin(2, 1/3)` and `P(Y ≤ X) = 4 / 9 < 1 / 2`.
- `binomial_real_singleton_le_mode`, `hasLaw_binomial_eq_le_mode`: the mode of `Bin(n, p)` for
  `p ∈ [0, 1)` is attained at `⌊p (n + 1)⌋`.
- `stirling_approximation`: Robbins' two-sided Stirling bounds for `n!`, `n ≥ 1`.
- `stirling_factorial_lower`, `stirling_factorial_upper`: simplified Stirling bounds
  `√(2π) n^(n + 1/2) e^(-n) < n! < e n^(n + 1/2) e^(-n)` (the upper bound for `n ≥ 2`).
- `integral_mul_ge_mul_integral_of_monotone`: Chebyshev's association inequality for monotone
  integrable functions on a linearly ordered probability space.
- `prob_gt_and_gt_ge_mul_real`, `prob_gt_and_gt_and_const_ge_mul_real`, `prob_gt_and_gt_ge_mul`,
  `prob_gt_and_gt_ge_mul_of_iIndepFun`, `prob_gt_and_gt_and_const_ge_mul`,
  `prob_gt_and_gt_and_const_ge_mul_of_iIndepFun`: positive association for `{B < A}` and
  `{C < A}` (and `{k < A}`) under mutual independence of `A, B, C`.
- `conditional_prob_counterexample`, `exists_dependent_conditional_prob_counterexample`: explicit
  4-point dependent counterexample satisfying `P(A > C ∧ B > C) > 0` and `P(A > C ∧ B ≤ C) > 0`
  while `P(A > B ∧ A > C) < P(A > B) * P(A > C)`.

## Source correspondence

- `arxiv_random_schelling.tex` (arXiv:2102.09856), Section 2.1
  (Useful Technical Lemmas).
-/

public section

namespace Papers.arxiv_2102_09856

open scoped ENNReal NNReal ProbabilityTheory unitInterval
open MeasureTheory ProbabilityTheory

/-! ### Helper for Finite Weighted Measures on `Fin 4` -/

private noncomputable def fin4WeightedMeasure (w : Fin 4 → ℝ≥0) : Measure (Fin 4) :=
  (w 0 : ℝ≥0∞) • Measure.dirac 0 + (w 1 : ℝ≥0∞) • Measure.dirac 1 +
  (w 2 : ℝ≥0∞) • Measure.dirac 2 + (w 3 : ℝ≥0∞) • Measure.dirac 3

private lemma fin4WeightedMeasure_univ (w : Fin 4 → ℝ≥0) :
    fin4WeightedMeasure w Set.univ = ((w 0 + w 1 + w 2 + w 3 : ℝ≥0) : ℝ≥0∞) := by
  simp [fin4WeightedMeasure]

private lemma fin4WeightedMeasure_real_setOf (w : Fin 4 → ℝ≥0) (p : Fin 4 → Prop)
    [DecidablePred p] :
    (fin4WeightedMeasure w).real {i | p i} =
      (if p 0 then (w 0 : ℝ) else 0) + (if p 1 then (w 1 : ℝ) else 0) +
      (if p 2 then (w 2 : ℝ) else 0) + (if p 3 then (w 3 : ℝ) else 0) := by
  rw [measureReal_def, fin4WeightedMeasure]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Set.mem_ofPred_eq,
    Pi.one_apply, mul_ite, mul_one, mul_zero]
  have hfin : ∀ (q : Prop) [Decidable q] (c : ℝ≥0), (if q then (c : ℝ≥0∞) else 0) ≠ ⊤ := by
    intro q _ c
    split_ifs <;> simp
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin _ _, hfin _ _⟩,
      hfin _ _⟩) (hfin _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin _ _, hfin _ _⟩) (hfin _ _),
    ENNReal.toReal_add (hfin _ _) (hfin _ _)]
  simp [apply_ite ENNReal.toReal]

/-! ### Dominating Binomial Distributions -/

private lemma binomial_prod_le_symm (n : ℕ) (q : unitInterval) :
    1 / 2 ≤ ((ProbabilityTheory.binomial n q).prod (ProbabilityTheory.binomial n q)).real
      {z : ℕ × ℕ | z.2 ≤ z.1} := by
  set μ := ProbabilityTheory.binomial n q
  have hswap : (μ.prod μ).real {z : ℕ × ℕ | z.1 ≤ z.2} =
      (μ.prod μ).real {z : ℕ × ℕ | z.2 ≤ z.1} := by
    have hmap : ((μ.prod μ).map Prod.swap).real {z : ℕ × ℕ | z.1 ≤ z.2} =
        (μ.prod μ).real {z : ℕ × ℕ | z.2 ≤ z.1} := by
      rw [map_measureReal_apply measurable_swap MeasurableSet.of_discrete]
      rfl
    rw [Measure.prod_swap] at hmap
    exact hmap
  have huniv : ({z : ℕ × ℕ | z.2 ≤ z.1} ∪ {z : ℕ × ℕ | z.1 ≤ z.2}) = Set.univ := by
    ext ⟨a, b⟩
    simp [le_total]
  have h1 : (1 : ℝ) ≤ (μ.prod μ).real {z : ℕ × ℕ | z.2 ≤ z.1} +
      (μ.prod μ).real {z : ℕ × ℕ | z.1 ≤ z.2} := by
    calc (1 : ℝ) = (μ.prod μ).real Set.univ := by simp
      _ = (μ.prod μ).real ({z : ℕ × ℕ | z.2 ≤ z.1} ∪ {z : ℕ × ℕ | z.1 ≤ z.2}) := by rw [huniv]
      _ ≤ (μ.prod μ).real {z : ℕ × ℕ | z.2 ≤ z.1} +
          (μ.prod μ).real {z : ℕ × ℕ | z.1 ≤ z.2} := measureReal_union_le _ _
  linarith

/-- If `X ~ Bin(n, p)` and `Y ~ Bin(n, q)` are independent with `q ≤ p`, then
`P(X ≥ Y) ≥ 1 / 2`. -/
theorem binomial_ge_prob_ge_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {p q : unitInterval} {X Y : Ω → ℕ}
    (hX : HasLaw X (ProbabilityTheory.binomial n p) P)
    (hY : HasLaw Y (ProbabilityTheory.binomial n q) P)
    (hind : IndepFun X Y P) (hqp : q ≤ p) :
    1 / 2 ≤ P.real {ω | Y ω ≤ X ω} := by
  have hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      ((ProbabilityTheory.binomial n p).prod (ProbabilityTheory.binomial n q)) P :=
    hind.hasLaw_prod hX hY
  rw [hXY.measureReal_eq (p := fun z : ℕ × ℕ ↦ z.2 ≤ z.1) MeasurableSet.of_discrete]
  have hmono_enn :
      ((ProbabilityTheory.binomial n q).prod (ProbabilityTheory.binomial n q))
        {z : ℕ × ℕ | z.2 ≤ z.1} ≤
      ((ProbabilityTheory.binomial n p).prod (ProbabilityTheory.binomial n q))
        {z : ℕ × ℕ | z.2 ≤ z.1} := by
    rw [Measure.prod_apply_symm MeasurableSet.of_discrete,
      Measure.prod_apply_symm MeasurableSet.of_discrete]
    refine lintegral_mono fun y ↦ ?_
    have hpre : (fun x : ℕ ↦ (x, y)) ⁻¹' {z : ℕ × ℕ | z.2 ≤ z.1} = Set.Ici y := rfl
    rw [hpre]
    have hreal : (ProbabilityTheory.binomial n q).real (Set.Ici y) ≤
        (ProbabilityTheory.binomial n p).real (Set.Ici y) :=
      ProbabilityTheory.binomial_real_Ici_mono_prob n hqp y
    rw [measureReal_def, measureReal_def] at hreal
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  have hmono :
      ((ProbabilityTheory.binomial n q).prod (ProbabilityTheory.binomial n q)).real
        {z : ℕ × ℕ | z.2 ≤ z.1} ≤
      ((ProbabilityTheory.binomial n p).prod (ProbabilityTheory.binomial n q)).real
        {z : ℕ × ℕ | z.2 ≤ z.1} :=
    ENNReal.toReal_mono (measure_ne_top _ _) hmono_enn
  exact le_trans (binomial_prod_le_symm n q) hmono

/-- Probability parameter `1 / 3 ∈ [0, 1]` used in the dependent binomial counterexample. -/
noncomputable def domBinomialCounterexampleProb : unitInterval :=
  ⟨1 / 3, by norm_num, by norm_num⟩

theorem domBinomialCounterexampleProb_def :
    domBinomialCounterexampleProb = ⟨1 / 3, by norm_num, by norm_num⟩ := by rfl

/-- Four-point probability measure on `Fin 4` with weights `(4/9, 1/9, 3/9, 1/9)` showing that
independence is necessary for `P(X ≥ Y) ≥ 1 / 2` when `X, Y ~ Bin(n, p)`. -/
noncomputable def domBinomialCounterexampleMeasure : Measure (Fin 4) :=
  fin4WeightedMeasure ![(4 / 9 : ℝ≥0), 1 / 9, 3 / 9, 1 / 9]

theorem domBinomialCounterexampleMeasure_def :
    domBinomialCounterexampleMeasure =
      ((4 / 9 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : Fin 4) +
      ((1 / 9 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1 : Fin 4) +
      ((3 / 9 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (2 : Fin 4) +
      ((1 / 9 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (3 : Fin 4) := by rfl

/-- `domBinomialCounterexampleMeasure` is a probability measure on `Fin 4`. -/
instance instIsProbabilityMeasureDomBinomialCounterexampleMeasure :
    IsProbabilityMeasure domBinomialCounterexampleMeasure := by
  constructor
  rw [domBinomialCounterexampleMeasure, fin4WeightedMeasure_univ]
  have h : ((4 / 9 : ℝ≥0) + 1 / 9 + 3 / 9 + 1 / 9 : ℝ≥0) = 1 := by
    ext; norm_num
  simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h

/-- First random variable `X = ![0, 1, 1, 2]` in the dependent binomial counterexample. -/
def domBinomialCounterexampleX : Fin 4 → ℕ := ![0, 1, 1, 2]

/-- Second random variable `Y = ![1, 2, 0, 0]` in the dependent binomial counterexample. -/
def domBinomialCounterexampleY : Fin 4 → ℕ := ![1, 2, 0, 0]

theorem domBinomialCounterexampleX_def : domBinomialCounterexampleX = ![0, 1, 1, 2] := by rfl

theorem domBinomialCounterexampleY_def : domBinomialCounterexampleY = ![1, 2, 0, 0] := by rfl

/-- Explicit 4-point dependent counterexample: `X ~ Bin(2, 1/3)` and `Y ~ Bin(2, 1/3)`, yet
`P(Y ≤ X) = 4 / 9 < 1 / 2`. -/
theorem dominating_binomial_counterexample :
    HasLaw domBinomialCounterexampleX
      (ProbabilityTheory.binomial 2 domBinomialCounterexampleProb)
      domBinomialCounterexampleMeasure ∧
    HasLaw domBinomialCounterexampleY
      (ProbabilityTheory.binomial 2 domBinomialCounterexampleProb)
      domBinomialCounterexampleMeasure ∧
    domBinomialCounterexampleMeasure.real
      {ω | domBinomialCounterexampleY ω ≤ domBinomialCounterexampleX ω} = 4 / 9 ∧
    domBinomialCounterexampleMeasure.real
      {ω | domBinomialCounterexampleY ω ≤ domBinomialCounterexampleX ω} < 1 / 2 := by
  have hXlaw : HasLaw domBinomialCounterexampleX
      (ProbabilityTheory.binomial 2 domBinomialCounterexampleProb)
      domBinomialCounterexampleMeasure := by
    refine ⟨(measurable_of_finite _).aemeasurable,
      Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
    rw [map_measureReal_apply (measurable_of_finite _) MeasurableSet.of_discrete,
      ProbabilityTheory.binomial_real_singleton, domBinomialCounterexampleMeasure,
      show domBinomialCounterexampleX ⁻¹' {k} = {i | domBinomialCounterexampleX i = k} from rfl,
      fin4WeightedMeasure_real_setOf, domBinomialCounterexampleX_def,
      domBinomialCounterexampleProb_def]
    rcases k with _ | _ | _ | k
    · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · have hc : Nat.choose 2 (k + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc]
  have hYlaw : HasLaw domBinomialCounterexampleY
      (ProbabilityTheory.binomial 2 domBinomialCounterexampleProb)
      domBinomialCounterexampleMeasure := by
    refine ⟨(measurable_of_finite _).aemeasurable,
      Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
    rw [map_measureReal_apply (measurable_of_finite _) MeasurableSet.of_discrete,
      ProbabilityTheory.binomial_real_singleton, domBinomialCounterexampleMeasure,
      show domBinomialCounterexampleY ⁻¹' {k} = {i | domBinomialCounterexampleY i = k} from rfl,
      fin4WeightedMeasure_real_setOf, domBinomialCounterexampleY_def,
      domBinomialCounterexampleProb_def]
    rcases k with _ | _ | _ | k
    · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · have hc : Nat.choose 2 (k + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc]
  have hprob : domBinomialCounterexampleMeasure.real
      {ω | domBinomialCounterexampleY ω ≤ domBinomialCounterexampleX ω} = 4 / 9 := by
    rw [domBinomialCounterexampleMeasure, fin4WeightedMeasure_real_setOf]
    simp only [domBinomialCounterexampleX_def, domBinomialCounterexampleY_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨hXlaw, hYlaw, hprob, by linarith⟩

/-- Without independence, there exist `X ~ Bin(n, p)` and `Y ~ Bin(n, q)` with `q ≤ p` and
`P(Y ≤ X) < 1 / 2`. -/
theorem exists_dependent_binomial_ge_lt_half :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n : ℕ) (p q : unitInterval) (X Y : Ω → ℕ),
      HasLaw X (ProbabilityTheory.binomial n p) P ∧
      HasLaw Y (ProbabilityTheory.binomial n q) P ∧
      q ≤ p ∧ P.real {ω | Y ω ≤ X ω} < 1 / 2 := by
  rcases dominating_binomial_counterexample with ⟨hX, hY, _, hlt⟩
  exact ⟨Fin 4, inferInstance, domBinomialCounterexampleMeasure, inferInstance,
    2, domBinomialCounterexampleProb, domBinomialCounterexampleProb,
    domBinomialCounterexampleX, domBinomialCounterexampleY, hX, hY, le_rfl, hlt⟩

/-! ### Mode of a Binomial Distribution -/

private lemma binomial_real_step_identity (n : ℕ) (p : unitInterval) {k : ℕ} (hk : k < n) :
    ((k : ℝ) + 1) *
      ((ProbabilityTheory.binomial n p).real {k + 1} -
       (ProbabilityTheory.binomial n p).real {k}) =
    (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k - 1) *
      ((p : ℝ) * ((n : ℝ) + 1) - ((k : ℝ) + 1)) := by
  rw [ProbabilityTheory.binomial_real_singleton, ProbabilityTheory.binomial_real_singleton]
  have hsub : n - k = (n - k - 1) + 1 := by omega
  have hsub1 : n - (k + 1) = n - k - 1 := by omega
  have hchoose : ((n.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) =
      (n.choose k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
    have hnat : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
      have := Nat.choose_succ_right_eq n k
      linarith
    have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (le_of_lt hk)] at hcast
    exact hcast
  rw [hsub1, hsub, pow_succ, pow_succ]
  calc ((k : ℝ) + 1) *
        ((n.choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - k - 1) -
         (n.choose k : ℝ) * (p : ℝ) ^ k * ((1 - (p : ℝ)) ^ (n - k - 1) * (1 - (p : ℝ))))
      = ((n.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * (p : ℝ) ^ k * (p : ℝ) *
          (1 - (p : ℝ)) ^ (n - k - 1) -
        ((k : ℝ) + 1) * (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k - 1) *
          (1 - (p : ℝ)) := by ring
    _ = (n.choose k : ℝ) * ((n : ℝ) - (k : ℝ)) * (p : ℝ) ^ k * (p : ℝ) *
          (1 - (p : ℝ)) ^ (n - k - 1) -
        ((k : ℝ) + 1) * (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k - 1) *
          (1 - (p : ℝ)) := by rw [hchoose]
    _ = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k - 1) *
          ((p : ℝ) * ((n : ℝ) + 1) - ((k : ℝ) + 1)) := by ring

private lemma binomial_real_step_le_of_le (n : ℕ) (p : unitInterval) {k : ℕ} (hk : k < n)
    (hkp : ((k : ℝ) + 1) ≤ (p : ℝ) * ((n : ℝ) + 1)) :
    (ProbabilityTheory.binomial n p).real {k} ≤
      (ProbabilityTheory.binomial n p).real {k + 1} := by
  have hid := binomial_real_step_identity n p hk
  have hpref : 0 ≤ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k - 1) := by
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _))
      (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  have hprod : 0 ≤ ((k : ℝ) + 1) *
      ((ProbabilityTheory.binomial n p).real {k + 1} -
       (ProbabilityTheory.binomial n p).real {k}) := by
    rw [hid]
    exact mul_nonneg hpref (sub_nonneg.mpr hkp)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiff : 0 ≤ (ProbabilityTheory.binomial n p).real {k + 1} -
      (ProbabilityTheory.binomial n p).real {k} :=
    nonneg_of_mul_nonneg_right hprod hkpos
  linarith

private lemma binomial_real_step_ge_of_ge (n : ℕ) (p : unitInterval) {k : ℕ} (hk : k < n)
    (hkp : (p : ℝ) * ((n : ℝ) + 1) ≤ ((k : ℝ) + 1)) :
    (ProbabilityTheory.binomial n p).real {k + 1} ≤
      (ProbabilityTheory.binomial n p).real {k} := by
  have hid := binomial_real_step_identity n p hk
  have hpref : 0 ≤ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k - 1) := by
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _))
      (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  have hprod : ((k : ℝ) + 1) *
      ((ProbabilityTheory.binomial n p).real {k + 1} -
       (ProbabilityTheory.binomial n p).real {k}) ≤ 0 := by
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos hpref (sub_nonpos.mpr hkp)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiff : (ProbabilityTheory.binomial n p).real {k + 1} -
      (ProbabilityTheory.binomial n p).real {k} ≤ 0 :=
    nonpos_of_mul_nonpos_right hprod hkpos
  linarith

/-- Every point probability of `Bin(n, p)` (`p < 1`) is bounded above by the probability at the
mode `⌊p (n + 1)⌋`. -/
theorem binomial_real_singleton_le_mode {n : ℕ} {p : unitInterval} (hp : (p : ℝ) < 1) (i : ℕ) :
    (ProbabilityTheory.binomial n p).real {i} ≤
      (ProbabilityTheory.binomial n p).real {Nat.floor ((p : ℝ) * (n + 1))} := by
  set m : ℕ := Nat.floor ((p : ℝ) * (n + 1))
  have hm_le_n : m ≤ n := by
    have hlt : (p : ℝ) * ((n : ℝ) + 1) < ((n + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hmlt : m < n + 1 := (Nat.floor_lt (mul_nonneg p.2.1 (by positivity))).mpr hlt
    omega
  have hm_le_real : (m : ℝ) ≤ (p : ℝ) * ((n : ℝ) + 1) :=
    Nat.floor_le (mul_nonneg p.2.1 (by positivity))
  have hreal_lt_m : (p : ℝ) * ((n : ℝ) + 1) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  rcases le_total i m with him | hmi
  · -- Ascending side: `i ≤ m`, induct upward from `i` to `m`
    have hup : ∀ j : ℕ, i ≤ j → j ≤ m →
        (ProbabilityTheory.binomial n p).real {i} ≤
          (ProbabilityTheory.binomial n p).real {j} := by
      intro j hij
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ k _ ih =>
        intro hk1
        have hstep := binomial_real_step_le_of_le n p (k := k) (by omega) (by
          have : ((k : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hk1
          linarith)
        exact le_trans (ih (by omega)) hstep
    exact hup m him le_rfl
  · -- Descending side: `m ≤ i`
    by_cases hin : i ≤ n
    · have hdown : ∀ j : ℕ, m ≤ j → j ≤ n →
          (ProbabilityTheory.binomial n p).real {j} ≤
            (ProbabilityTheory.binomial n p).real {m} := by
        intro j hmj
        induction j, hmj using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ k hmk ih =>
          intro hk1
          have hstep := binomial_real_step_ge_of_ge n p (k := k) (by omega) (by
            have : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by
              have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
              linarith
            linarith)
          exact le_trans hstep (ih (by omega))
      exact hdown i hmi hin
    · have hzero : (ProbabilityTheory.binomial n p).real {i} = 0 := by
        rw [ProbabilityTheory.binomial_real_singleton,
          Nat.choose_eq_zero_of_lt (by omega)]
        simp
      rw [hzero]
      exact measureReal_nonneg

/-- Law-form mode bound for a binomial random variable `X ~ Bin(n, p)` with `p < 1`. -/
theorem hasLaw_binomial_eq_le_mode {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p : unitInterval} {X : Ω → ℕ}
    (hX : HasLaw X (ProbabilityTheory.binomial n p) P) (hp : (p : ℝ) < 1) (i : ℕ) :
    P.real {ω | X ω = i} ≤ P.real {ω | X ω = Nat.floor ((p : ℝ) * (n + 1))} := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ k = i) MeasurableSet.of_discrete,
    hX.measureReal_eq (p := fun k : ℕ ↦ k = Nat.floor ((p : ℝ) * (n + 1)))
      MeasurableSet.of_discrete]
  exact binomial_real_singleton_le_mode hp i

/-! ### Stirling's Approximation and Simplified Bounds -/

private lemma stirling_base_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n =
      Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [Real.sqrt_mul hpi_nonneg, Real.sqrt_eq_rpow (n : ℝ), div_pow, ← Real.exp_nat_mul, mul_one,
    div_eq_mul_inv ((n : ℝ) ^ n), ← Real.exp_neg, ← Real.rpow_natCast (n : ℝ) n,
    Real.rpow_add hn_pos]
  ring

/-- Robbins' two-sided Stirling approximation for `n!`, valid for all `n ≥ 1`. -/
theorem stirling_approximation {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) *
        Real.exp ((12 * (n : ℝ) + 1)⁻¹) < (n.factorial : ℝ) ∧
      (n.factorial : ℝ) <
        Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) *
          Real.exp ((12 * (n : ℝ))⁻¹) := by
  have hlo := Real.stirling_robbins_lt_factorial hn
  have hhi := Real.factorial_lt_stirling_robbins hn
  rw [stirling_base_eq hn, one_div (12 * (n : ℝ) + 1)] at hlo
  rw [stirling_base_eq hn, one_div (12 * (n : ℝ))] at hhi
  exact ⟨hlo, hhi⟩

/-- Simplified Stirling lower bound: `√(2π) n^(n + 1/2) e^(-n) < n!` for all `n ≥ 1`. -/
theorem stirling_factorial_lower {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) <
      (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbase_pos :
      0 < Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) := by
    positivity
  have hexp_gt : (1 : ℝ) < Real.exp ((12 * (n : ℝ) + 1)⁻¹) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  calc Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ))
      = Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) * 1 := by
        ring
    _ < Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) *
          Real.exp ((12 * (n : ℝ) + 1)⁻¹) :=
        mul_lt_mul_of_pos_left hexp_gt hbase_pos
    _ < (n.factorial : ℝ) := (stirling_approximation hn).1

/-- Simplified Stirling upper bound: `n! < e · n^(n + 1/2) e^(-n)` for all `n ≥ 2`. -/
theorem stirling_factorial_upper {n : ℕ} (hn : 2 ≤ n) :
    (n.factorial : ℝ) <
      Real.exp 1 * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hst := (stirling_approximation hn1).2
  have hinv_le : (12 * (n : ℝ))⁻¹ ≤ (24 : ℝ)⁻¹ := by
    have h24 : (24 : ℝ) ≤ 12 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact inv_anti₀ (by norm_num) h24
  have hexp_le : Real.exp ((12 * (n : ℝ))⁻¹) ≤ Real.exp ((24 : ℝ)⁻¹) :=
    Real.exp_le_exp.mpr hinv_le
  have h23 : (2.56 : ℝ) < Real.exp (23 / 24 : ℝ) := by
    have htaylor := Real.sum_le_exp_of_nonneg (x := (23 / 24 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial] at htaylor
    norm_num at htaylor
    linarith
  have hsqrt : Real.sqrt (2 * Real.pi) < Real.exp (23 / 24 : ℝ) := by
    have hpi : 2 * Real.pi < (2.56 : ℝ) ^ 2 := by
      have := Real.pi_lt_d4
      linarith
    have hsq : Real.sqrt (2 * Real.pi) < 2.56 := by
      calc Real.sqrt (2 * Real.pi) < Real.sqrt ((2.56 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) hpi
        _ = 2.56 := Real.sqrt_sq (by norm_num)
    linarith
  have hconst : Real.sqrt (2 * Real.pi) * Real.exp ((12 * (n : ℝ))⁻¹) < Real.exp 1 := by
    calc Real.sqrt (2 * Real.pi) * Real.exp ((12 * (n : ℝ))⁻¹)
        ≤ Real.sqrt (2 * Real.pi) * Real.exp ((24 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)
      _ < Real.exp (23 / 24 : ℝ) * Real.exp ((24 : ℝ)⁻¹) :=
          mul_lt_mul_of_pos_right hsqrt (Real.exp_pos _)
      _ = Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
  have hfactor_pos : 0 < (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) := by positivity
  calc (n.factorial : ℝ)
      < Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) *
          Real.exp ((12 * (n : ℝ))⁻¹) := hst
    _ = (Real.sqrt (2 * Real.pi) * Real.exp ((12 * (n : ℝ))⁻¹)) *
          ((n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ))) := by ring
    _ < Real.exp 1 * ((n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ))) :=
        mul_lt_mul_of_pos_right hconst hfactor_pos
    _ = Real.exp 1 * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) := by ring

/-! ### Chebyshev Association Inequality and Conditional Probability Bounds -/

/-- Chebyshev's association inequality on a linearly ordered probability space: for monotone
integrable functions `f, g : α → ℝ` whose product is integrable,
`(∫ f ∂μ) * (∫ g ∂μ) ≤ ∫ (f * g) ∂μ`. -/
theorem integral_mul_ge_mul_integral_of_monotone {α : Type*} [MeasurableSpace α] [LinearOrder α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hfgi : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have h1 : Integrable (fun p : α × α ↦ f p.1 * g p.1) (μ.prod μ) :=
    hfgi.comp_fst μ
  have h2 : Integrable (fun p : α × α ↦ f p.1 * g p.2) (μ.prod μ) :=
    hfi.mul_prod hgi
  have h3 : Integrable (fun p : α × α ↦ f p.2 * g p.1) (μ.prod μ) := by
    simpa [mul_comm] using hgi.mul_prod hfi
  have h4 : Integrable (fun p : α × α ↦ f p.2 * g p.2) (μ.prod μ) :=
    hfgi.comp_snd μ
  have hnonneg : 0 ≤ ∫ p : α × α, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(μ.prod μ) := by
    refine integral_nonneg fun p ↦ ?_
    rcases le_total p.1 p.2 with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hle)) (sub_nonpos.mpr (hg hle))
    · exact mul_nonneg (sub_nonneg.mpr (hf hle)) (sub_nonneg.mpr (hg hle))
  have h12 : Integrable (fun p : α × α ↦ f p.1 * g p.1 - f p.1 * g p.2) (μ.prod μ) :=
    h1.sub h2
  have h123 :
      Integrable (fun p : α × α ↦ (f p.1 * g p.1 - f p.1 * g p.2) - f p.2 * g p.1)
        (μ.prod μ) :=
    h12.sub h3
  have hexpand :
      (fun p : α × α ↦ (f p.1 - f p.2) * (g p.1 - g p.2)) =
        fun p : α × α ↦
          ((f p.1 * g p.1 - f p.1 * g p.2) - f p.2 * g p.1) + f p.2 * g p.2 := by
    ext p
    ring
  rw [hexpand, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2] at hnonneg
  have hi1 : ∫ p : α × α, f p.1 * g p.1 ∂(μ.prod μ) = ∫ x, f x * g x ∂μ := by
    rw [integral_prod _ h1]
    simp
  have hi4 : ∫ p : α × α, f p.2 * g p.2 ∂(μ.prod μ) = ∫ x, f x * g x ∂μ := by
    rw [integral_prod _ h4]
    simp
  have hi2 : ∫ p : α × α, f p.1 * g p.2 ∂(μ.prod μ) = (∫ x, f x ∂μ) * (∫ x, g x ∂μ) :=
    integral_prod_mul f g
  have hi3 : ∫ p : α × α, f p.2 * g p.1 ∂(μ.prod μ) = (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
    have : (fun p : α × α ↦ f p.2 * g p.1) = fun p : α × α ↦ g p.1 * f p.2 := by
      ext p; ring
    rw [this, integral_prod_mul g f, mul_comm]
  rw [hi1, hi2, hi3, hi4] at hnonneg
  linarith

private lemma integrable_measureReal_Iio {α : Type*} [MeasurableSpace α] [LinearOrder α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : Measurable fun a : α ↦ ν.real (Set.Iio a)) :
    Integrable (fun a : α ↦ ν.real (Set.Iio a)) μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one)

private lemma integrable_measureReal_Iio_mul {α : Type*} [MeasurableSpace α] [LinearOrder α]
    {μA μB μC : Measure α} [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μC]
    (hf : Measurable fun a : α ↦ μB.real (Set.Iio a))
    (hg : Measurable fun a : α ↦ μC.real (Set.Iio a)) :
    Integrable (fun a : α ↦ μB.real (Set.Iio a) * μC.real (Set.Iio a)) μA :=
  Integrable.of_bound (hf.mul hg).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun a ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
    nlinarith [measureReal_nonneg (μ := μB) (s := Set.Iio a),
      measureReal_le_one (μ := μB) (s := Set.Iio a),
      measureReal_nonneg (μ := μC) (s := Set.Iio a),
      measureReal_le_one (μ := μC) (s := Set.Iio a)])

private lemma integrable_measureReal_Iio_mul_indicator {α : Type*} [MeasurableSpace α]
    [LinearOrder α] {μA μB μC : Measure α} [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μC] {k : α} (hk : MeasurableSet (Set.Ioi k))
    (hf : Measurable fun a : α ↦ μB.real (Set.Iio a))
    (hg : Measurable fun a : α ↦ μC.real (Set.Iio a)) :
    Integrable
      (fun a : α ↦ (μB.real (Set.Iio a) * μC.real (Set.Iio a)) *
        (Set.Ioi k).indicator (fun _ ↦ (1 : ℝ)) a) μA :=
  Integrable.of_bound ((hf.mul hg).mul (measurable_const.indicator hk)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a ↦ by
      by_cases ha : k < a
      · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ha), mul_one]
        rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
        nlinarith [measureReal_nonneg (μ := μB) (s := Set.Iio a),
          measureReal_le_one (μ := μB) (s := Set.Iio a),
          measureReal_nonneg (μ := μC) (s := Set.Iio a),
          measureReal_le_one (μ := μC) (s := Set.Iio a)]
      · simp [Set.indicator_of_notMem (show a ∉ Set.Ioi k from ha)])

private lemma prod_real_lt_eq_integral {α : Type*} [MeasurableSpace α] [LinearOrder α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hs : MeasurableSet {p : α × α | p.2 < p.1})
    (hf : Measurable fun a : α ↦ ν.real (Set.Iio a)) :
    (μ.prod ν).real {p : α × α | p.2 < p.1} = ∫ a, ν.real (Set.Iio a) ∂μ := by
  have hint := integrable_measureReal_Iio (μ := μ) hf
  rw [measureReal_def, Measure.prod_apply hs]
  have hcongr : ∫⁻ a, ν ((fun b ↦ (a, b)) ⁻¹' {p : α × α | p.2 < p.1}) ∂μ =
      ∫⁻ a, ENNReal.ofReal (ν.real (Set.Iio a)) ∂μ := by
    refine lintegral_congr fun a ↦ ?_
    have hpre : (fun b : α ↦ (a, b)) ⁻¹' {p : α × α | p.2 < p.1} = Set.Iio a := rfl
    rw [hpre, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma prod_real_lt_and_lt_eq_integral {α : Type*} [MeasurableSpace α] [LinearOrder α]
    {μA μB μC : Measure α} [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μC]
    (hs : MeasurableSet {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1})
    (hf : Measurable fun a : α ↦ μB.real (Set.Iio a))
    (hg : Measurable fun a : α ↦ μC.real (Set.Iio a)) :
    (μA.prod (μB.prod μC)).real {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1} =
      ∫ a, μB.real (Set.Iio a) * μC.real (Set.Iio a) ∂μA := by
  have hint := integrable_measureReal_Iio_mul (μA := μA) hf hg
  rw [measureReal_def, Measure.prod_apply hs]
  have hcongr :
      ∫⁻ a, (μB.prod μC)
        ((fun q : α × α ↦ (a, q)) ⁻¹' {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1}) ∂μA =
      ∫⁻ a, ENNReal.ofReal (μB.real (Set.Iio a) * μC.real (Set.Iio a)) ∂μA := by
    refine lintegral_congr fun a ↦ ?_
    have hpre :
        (fun q : α × α ↦ (a, q)) ⁻¹' {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1} =
          Set.Iio a ×ˢ Set.Iio a := rfl
    rw [hpre, Measure.prod_prod, measureReal_def, measureReal_def,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      mul_nonneg measureReal_nonneg measureReal_nonneg)]

private lemma prod_real_lt_and_lt_and_const_eq_integral {α : Type*} [MeasurableSpace α]
    [LinearOrder α] {μA μB μC : Measure α} [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μC] {k : α}
    (hs : MeasurableSet {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1 ∧ k < p.1})
    (hk : MeasurableSet (Set.Ioi k))
    (hf : Measurable fun a : α ↦ μB.real (Set.Iio a))
    (hg : Measurable fun a : α ↦ μC.real (Set.Iio a)) :
    (μA.prod (μB.prod μC)).real {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1 ∧ k < p.1} =
      ∫ a, (μB.real (Set.Iio a) * μC.real (Set.Iio a)) *
        (Set.Ioi k).indicator (fun _ ↦ (1 : ℝ)) a ∂μA := by
  have hint := integrable_measureReal_Iio_mul_indicator (μA := μA) hk hf hg
  rw [measureReal_def, Measure.prod_apply hs]
  have hcongr :
      ∫⁻ a, (μB.prod μC)
        ((fun q : α × α ↦ (a, q)) ⁻¹'
          {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1 ∧ k < p.1}) ∂μA =
      ∫⁻ a, ENNReal.ofReal ((μB.real (Set.Iio a) * μC.real (Set.Iio a)) *
        (Set.Ioi k).indicator (fun _ ↦ (1 : ℝ)) a) ∂μA := by
    refine lintegral_congr fun a ↦ ?_
    by_cases ha : k < a
    · have hpre :
          (fun q : α × α ↦ (a, q)) ⁻¹'
            {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1 ∧ k < p.1} =
            Set.Iio a ×ˢ Set.Iio a := by
        ext ⟨b, c⟩
        simp [ha]
      rw [hpre, Measure.prod_prod, Set.indicator_of_mem (Set.mem_Ioi.mpr ha), mul_one,
        measureReal_def, measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have hpre :
          (fun q : α × α ↦ (a, q)) ⁻¹'
            {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1 ∧ k < p.1} = ∅ := by
        ext ⟨b, c⟩
        simp [ha]
      rw [hpre, measure_empty, Set.indicator_of_notMem (show a ∉ Set.Ioi k from ha), mul_zero,
        ENNReal.ofReal_zero]
  have hnonneg : ∀ a, 0 ≤ (μB.real (Set.Iio a) * μC.real (Set.Iio a)) *
      (Set.Ioi k).indicator (fun _ ↦ (1 : ℝ)) a := fun a ↦ by
    refine mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) ?_
    by_cases ha : k < a
    · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ha)]
    · simp [Set.indicator_of_notMem (show a ∉ Set.Ioi k from ha)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

private lemma prob_gt_and_gt_ge_mul_aux {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [LinearOrder α] {P : Measure Ω} [IsProbabilityMeasure P] {A B C : Ω → α}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hA_BC : IndepFun A (fun ω ↦ (B ω, C ω)) P) (hBC : IndepFun B C P)
    (hs2 : MeasurableSet {p : α × α | p.2 < p.1})
    (hs3 : MeasurableSet {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1})
    (hf : Measurable fun a : α ↦ (P.map B).real (Set.Iio a))
    (hg : Measurable fun a : α ↦ (P.map C).real (Set.Iio a)) :
    P.real {ω | B ω < A ω} * P.real {ω | C ω < A ω} ≤
      P.real {ω | B ω < A ω ∧ C ω < A ω} := by
  set μA := P.map A
  set μB := P.map B
  set μC := P.map C
  have hLawA : HasLaw A μA P := ⟨hA.aemeasurable, rfl⟩
  have hLawB : HasLaw B μB P := ⟨hB.aemeasurable, rfl⟩
  have hLawC : HasLaw C μC P := ⟨hC.aemeasurable, rfl⟩
  have : IsProbabilityMeasure μA := hLawA.isProbabilityMeasure_iff.mp inferInstance
  have : IsProbabilityMeasure μB := hLawB.isProbabilityMeasure_iff.mp inferInstance
  have : IsProbabilityMeasure μC := hLawC.isProbabilityMeasure_iff.mp inferInstance
  have hAB : IndepFun A B P := hA_BC.comp measurable_id measurable_fst
  have hAC : IndepFun A C P := hA_BC.comp measurable_id measurable_snd
  have hLawBC : HasLaw (fun ω ↦ (B ω, C ω)) (μB.prod μC) P := hBC.hasLaw_prod hLawB hLawC
  have hLawABC : HasLaw (fun ω ↦ (A ω, (B ω, C ω))) (μA.prod (μB.prod μC)) P :=
    hA_BC.hasLaw_prod hLawA hLawBC
  rw [(hAB.hasLaw_prod hLawA hLawB).measureReal_eq (p := fun p : α × α ↦ p.2 < p.1) hs2,
    (hAC.hasLaw_prod hLawA hLawC).measureReal_eq (p := fun p : α × α ↦ p.2 < p.1) hs2,
    hLawABC.measureReal_eq (p := fun p : α × (α × α) ↦ p.2.1 < p.1 ∧ p.2.2 < p.1) hs3,
    prod_real_lt_eq_integral hs2 hf, prod_real_lt_eq_integral hs2 hg,
    prod_real_lt_and_lt_eq_integral hs3 hf hg]
  have hf_mono : Monotone fun a : α ↦ μB.real (Set.Iio a) := fun _ _ hab ↦
    measureReal_mono (Set.Iio_subset_Iio hab)
  have hg_mono : Monotone fun a : α ↦ μC.real (Set.Iio a) := fun _ _ hab ↦
    measureReal_mono (Set.Iio_subset_Iio hab)
  exact integral_mul_ge_mul_integral_of_monotone hf_mono hg_mono
    (integrable_measureReal_Iio (μ := μA) hf) (integrable_measureReal_Iio (μ := μA) hg)
    (integrable_measureReal_Iio_mul (μA := μA) hf hg)

private lemma prob_gt_and_gt_and_const_ge_mul_aux {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [LinearOrder α] {P : Measure Ω} [IsProbabilityMeasure P] {A B C : Ω → α}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hA_BC : IndepFun A (fun ω ↦ (B ω, C ω)) P) (hBC : IndepFun B C P) (k : α)
    (hs2 : MeasurableSet {p : α × α | p.2 < p.1})
    (hs3 : MeasurableSet {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1})
    (hs4 : MeasurableSet {p : α × (α × α) | p.2.1 < p.1 ∧ p.2.2 < p.1 ∧ k < p.1})
    (hk : MeasurableSet (Set.Ioi k))
    (hf : Measurable fun a : α ↦ (P.map B).real (Set.Iio a))
    (hg : Measurable fun a : α ↦ (P.map C).real (Set.Iio a)) :
    P.real {ω | B ω < A ω} * P.real {ω | C ω < A ω} * P.real {ω | k < A ω} ≤
      P.real {ω | B ω < A ω ∧ C ω < A ω ∧ k < A ω} := by
  set μA := P.map A
  set μB := P.map B
  set μC := P.map C
  have hLawA : HasLaw A μA P := ⟨hA.aemeasurable, rfl⟩
  have hLawB : HasLaw B μB P := ⟨hB.aemeasurable, rfl⟩
  have hLawC : HasLaw C μC P := ⟨hC.aemeasurable, rfl⟩
  have : IsProbabilityMeasure μA := hLawA.isProbabilityMeasure_iff.mp inferInstance
  have : IsProbabilityMeasure μB := hLawB.isProbabilityMeasure_iff.mp inferInstance
  have : IsProbabilityMeasure μC := hLawC.isProbabilityMeasure_iff.mp inferInstance
  have hLawBC : HasLaw (fun ω ↦ (B ω, C ω)) (μB.prod μC) P := hBC.hasLaw_prod hLawB hLawC
  have hLawABC : HasLaw (fun ω ↦ (A ω, (B ω, C ω))) (μA.prod (μB.prod μC)) P :=
    hA_BC.hasLaw_prod hLawA hLawBC
  have h2 := prob_gt_and_gt_ge_mul_aux hA hB hC hA_BC hBC hs2 hs3 hf hg
  have hstep1 :
      P.real {ω | B ω < A ω} * P.real {ω | C ω < A ω} * P.real {ω | k < A ω} ≤
        P.real {ω | B ω < A ω ∧ C ω < A ω} * P.real {ω | k < A ω} :=
    mul_le_mul_of_nonneg_right h2 measureReal_nonneg
  refine le_trans hstep1 ?_
  rw [hLawABC.measureReal_eq (p := fun p : α × (α × α) ↦ p.2.1 < p.1 ∧ p.2.2 < p.1) hs3,
    hLawABC.measureReal_eq (p := fun p : α × (α × α) ↦ p.2.1 < p.1 ∧ p.2.2 < p.1 ∧ k < p.1) hs4,
    hLawA.measureReal_eq (p := fun a : α ↦ k < a) hk,
    prod_real_lt_and_lt_eq_integral hs3 hf hg,
    prod_real_lt_and_lt_and_const_eq_integral hs4 hk hf hg]
  have hind_int :
      μA.real {x | k < x} = ∫ a, (Set.Ioi k).indicator (fun _ ↦ (1 : ℝ)) a ∂μA := by
    have hset : ({x | k < x} : Set α) = Set.Ioi k := rfl
    have hfun : (fun _ : α ↦ (1 : ℝ)) = (1 : α → ℝ) := rfl
    rw [hset, hfun, integral_indicator_one hk]
  rw [hind_int]
  have hfg_mono : Monotone fun a : α ↦ μB.real (Set.Iio a) * μC.real (Set.Iio a) := fun _ _ hab ↦
    mul_le_mul (measureReal_mono (Set.Iio_subset_Iio hab))
      (measureReal_mono (Set.Iio_subset_Iio hab)) measureReal_nonneg measureReal_nonneg
  have hh_mono : Monotone fun a : α ↦ (Set.Ioi k).indicator (fun _ ↦ (1 : ℝ)) a := by
    intro a b hab
    by_cases ha : k < a
    · have hb : k < b := lt_of_lt_of_le ha hab
      simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ha), Set.indicator_of_mem (Set.mem_Ioi.mpr hb)]
    · by_cases hb : k < b
      · simp [Set.indicator_of_notMem (show a ∉ Set.Ioi k from ha),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hb)]
      · simp [Set.indicator_of_notMem (show a ∉ Set.Ioi k from ha),
          Set.indicator_of_notMem (show b ∉ Set.Ioi k from hb)]
  have hhi : Integrable (fun a : α ↦ (Set.Ioi k).indicator (fun _ ↦ (1 : ℝ)) a) μA :=
    Integrable.of_bound (measurable_const.indicator hk).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a ↦ by
        by_cases ha : k < a
        · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ha)]
        · simp [Set.indicator_of_notMem (show a ∉ Set.Ioi k from ha)])
  exact integral_mul_ge_mul_integral_of_monotone hfg_mono hh_mono
    (integrable_measureReal_Iio_mul (μA := μA) hf hg) hhi
    (integrable_measureReal_Iio_mul_indicator (μA := μA) hk hf hg)

/-- Repaired positive-association bound for real-valued random variables: if `A` is independent
of `(B, C)` and `B` is independent of `C`, then `P(B < A) * P(C < A) ≤ P(B < A ∧ C < A)`. -/
theorem prob_gt_and_gt_ge_mul_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hA_BC : IndepFun A (fun ω ↦ (B ω, C ω)) P) (hBC : IndepFun B C P) :
    P.real {ω | B ω < A ω} * P.real {ω | C ω < A ω} ≤
      P.real {ω | B ω < A ω ∧ C ω < A ω} := by
  have : IsProbabilityMeasure (P.map B) :=
    (HasLaw.isProbabilityMeasure_iff ⟨hB.aemeasurable, rfl⟩).mp inferInstance
  have : IsProbabilityMeasure (P.map C) :=
    (HasLaw.isProbabilityMeasure_iff ⟨hC.aemeasurable, rfl⟩).mp inferInstance
  refine prob_gt_and_gt_ge_mul_aux hA hB hC hA_BC hBC ?_ ?_ ?_ ?_
  · exact measurableSet_lt measurable_snd measurable_fst
  · exact (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst)
  · exact Monotone.measurable (f := fun a : ℝ ↦ (P.map B).real (Set.Iio a)) fun _ _ hab ↦
      measureReal_mono (Set.Iio_subset_Iio hab)
  · exact Monotone.measurable (f := fun a : ℝ ↦ (P.map C).real (Set.Iio a)) fun _ _ hab ↦
      measureReal_mono (Set.Iio_subset_Iio hab)

/-- Three-event positive-association bound for real-valued random variables: if `A` is independent
of `(B, C)` and `B` is independent of `C`, then for any threshold `k : ℝ`,
`P(B < A) * P(C < A) * P(k < A) ≤ P(B < A ∧ C < A ∧ k < A)`. -/
theorem prob_gt_and_gt_and_const_ge_mul_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hA_BC : IndepFun A (fun ω ↦ (B ω, C ω)) P) (hBC : IndepFun B C P) (k : ℝ) :
    P.real {ω | B ω < A ω} * P.real {ω | C ω < A ω} * P.real {ω | k < A ω} ≤
      P.real {ω | B ω < A ω ∧ C ω < A ω ∧ k < A ω} := by
  have : IsProbabilityMeasure (P.map B) :=
    (HasLaw.isProbabilityMeasure_iff ⟨hB.aemeasurable, rfl⟩).mp inferInstance
  have : IsProbabilityMeasure (P.map C) :=
    (HasLaw.isProbabilityMeasure_iff ⟨hC.aemeasurable, rfl⟩).mp inferInstance
  refine prob_gt_and_gt_and_const_ge_mul_aux hA hB hC hA_BC hBC k ?_ ?_ ?_ measurableSet_Ioi ?_ ?_
  · exact measurableSet_lt measurable_snd measurable_fst
  · exact (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst)
  · exact (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
      ((measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_const measurable_fst))
  · exact Monotone.measurable (f := fun a : ℝ ↦ (P.map B).real (Set.Iio a)) fun _ _ hab ↦
      measureReal_mono (Set.Iio_subset_Iio hab)
  · exact Monotone.measurable (f := fun a : ℝ ↦ (P.map C).real (Set.Iio a)) fun _ _ hab ↦
      measureReal_mono (Set.Iio_subset_Iio hab)

/-- Repaired positive-association bound for `ℕ`-valued random variables: if `A` is independent of
`(B, C)` and `B` is independent of `C`, then `P(B < A) * P(C < A) ≤ P(B < A ∧ C < A)`. -/
theorem prob_gt_and_gt_ge_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Ω → ℕ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hA_BC : IndepFun A (fun ω ↦ (B ω, C ω)) P) (hBC : IndepFun B C P) :
    P.real {ω | B ω < A ω} * P.real {ω | C ω < A ω} ≤
      P.real {ω | B ω < A ω ∧ C ω < A ω} :=
  prob_gt_and_gt_ge_mul_aux hA hB hC hA_BC hBC MeasurableSet.of_discrete
    MeasurableSet.of_discrete (measurable_of_countable _) (measurable_of_countable _)

/-- Three-event positive-association bound for `ℕ`-valued random variables: if `A` is independent
of `(B, C)` and `B` is independent of `C`, then for any threshold `k : ℕ`,
`P(B < A) * P(C < A) * P(k < A) ≤ P(B < A ∧ C < A ∧ k < A)`. -/
theorem prob_gt_and_gt_and_const_ge_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Ω → ℕ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hA_BC : IndepFun A (fun ω ↦ (B ω, C ω)) P) (hBC : IndepFun B C P) (k : ℕ) :
    P.real {ω | B ω < A ω} * P.real {ω | C ω < A ω} * P.real {ω | k < A ω} ≤
      P.real {ω | B ω < A ω ∧ C ω < A ω ∧ k < A ω} :=
  prob_gt_and_gt_and_const_ge_mul_aux hA hB hC hA_BC hBC k MeasurableSet.of_discrete
    MeasurableSet.of_discrete MeasurableSet.of_discrete MeasurableSet.of_discrete
    (measurable_of_countable _) (measurable_of_countable _)

private lemma indep_triple_of_iIndepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {A B C : Ω → α}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hind : iIndepFun ![A, B, C] P) :
    IndepFun A (fun ω ↦ (B ω, C ω)) P ∧ IndepFun B C P := by
  have hBC : IndepFun B C P := hind.indepFun (show (1 : Fin 3) ≠ 2 by decide)
  have hS : Disjoint ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) := by decide
  have hmeas : ∀ i : Fin 3, Measurable (![A, B, C] i) := fun i ↦ by
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  have hfin := hind.indepFun_finset {0} {1, 2} hS hmeas
  have hφ : Measurable (fun f : ({0} : Finset (Fin 3)) → α ↦ f ⟨0, by simp⟩) :=
    measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset (Fin 3)))
  have hψ : Measurable (fun f : ({1, 2} : Finset (Fin 3)) → α ↦
      (f ⟨1, by simp⟩, f ⟨2, by simp⟩)) :=
    (measurable_pi_apply (⟨1, by simp⟩ : ({1, 2} : Finset (Fin 3)))).prodMk
      (measurable_pi_apply (⟨2, by simp⟩ : ({1, 2} : Finset (Fin 3))))
  exact ⟨hfin.comp hφ hψ, hBC⟩

/-- Convenience `iIndepFun` version of `prob_gt_and_gt_ge_mul` for mutually independent `ℕ`-valued
random variables `A, B, C`. -/
theorem prob_gt_and_gt_ge_mul_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Ω → ℕ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hind : iIndepFun ![A, B, C] P) :
    P.real {ω | B ω < A ω} * P.real {ω | C ω < A ω} ≤
      P.real {ω | B ω < A ω ∧ C ω < A ω} := by
  rcases indep_triple_of_iIndepFun hA hB hC hind with ⟨hA_BC, hBC⟩
  exact prob_gt_and_gt_ge_mul hA hB hC hA_BC hBC

/-- Convenience `iIndepFun` version of `prob_gt_and_gt_and_const_ge_mul` for mutually independent
`ℕ`-valued random variables `A, B, C`. -/
theorem prob_gt_and_gt_and_const_ge_mul_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B C : Ω → ℕ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hind : iIndepFun ![A, B, C] P) (k : ℕ) :
    P.real {ω | B ω < A ω} * P.real {ω | C ω < A ω} * P.real {ω | k < A ω} ≤
      P.real {ω | B ω < A ω ∧ C ω < A ω ∧ k < A ω} := by
  rcases indep_triple_of_iIndepFun hA hB hC hind with ⟨hA_BC, hBC⟩
  exact prob_gt_and_gt_and_const_ge_mul hA hB hC hA_BC hBC k

/-- Four-point probability measure on `Fin 4` with weights `(49/100, 49/100, 1/100, 1/100)`
showing that independence is necessary for `P(A > B ∧ A > C) ≥ P(A > B) * P(A > C)`. -/
noncomputable def condProbCounterexampleMeasure : Measure (Fin 4) :=
  fin4WeightedMeasure ![(49 / 100 : ℝ≥0), 49 / 100, 1 / 100, 1 / 100]

theorem condProbCounterexampleMeasure_def :
    condProbCounterexampleMeasure =
      ((49 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : Fin 4) +
      ((49 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1 : Fin 4) +
      ((1 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (2 : Fin 4) +
      ((1 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (3 : Fin 4) := by rfl

/-- `condProbCounterexampleMeasure` is a probability measure on `Fin 4`. -/
instance instIsProbabilityMeasureCondProbCounterexampleMeasure :
    IsProbabilityMeasure condProbCounterexampleMeasure := by
  constructor
  rw [condProbCounterexampleMeasure, fin4WeightedMeasure_univ]
  have h : ((49 / 100 : ℝ≥0) + 49 / 100 + 1 / 100 + 1 / 100 : ℝ≥0) = 1 := by
    ext; norm_num
  simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h

/-- Random variable `A = ![2, 2, 3, 3]` in the conditional-probability counterexample. -/
def condProbCounterexampleA : Fin 4 → ℕ := ![2, 2, 3, 3]

/-- Random variable `B = ![1, 3, 2, 1]` in the conditional-probability counterexample. -/
def condProbCounterexampleB : Fin 4 → ℕ := ![1, 3, 2, 1]

/-- Random variable `C = ![3, 1, 1, 2]` in the conditional-probability counterexample. -/
def condProbCounterexampleC : Fin 4 → ℕ := ![3, 1, 1, 2]

theorem condProbCounterexampleA_def : condProbCounterexampleA = ![2, 2, 3, 3] := by rfl

theorem condProbCounterexampleB_def : condProbCounterexampleB = ![1, 3, 2, 1] := by rfl

theorem condProbCounterexampleC_def : condProbCounterexampleC = ![3, 1, 1, 2] := by rfl

/-- Explicit 4-point dependent counterexample: `P(A > C ∧ B > C) = 1 / 2 > 0` and
`P(A > C ∧ B ≤ C) = 1 / 100 > 0`, yet
`P(A > B ∧ A > C) = 2 / 100 < 2601 / 10000 = P(A > B) * P(A > C)`. -/
theorem conditional_prob_counterexample :
    condProbCounterexampleMeasure.real
      {ω | condProbCounterexampleC ω < condProbCounterexampleA ω ∧
           condProbCounterexampleC ω < condProbCounterexampleB ω} = 1 / 2 ∧
    condProbCounterexampleMeasure.real
      {ω | condProbCounterexampleC ω < condProbCounterexampleA ω ∧
           condProbCounterexampleB ω ≤ condProbCounterexampleC ω} = 1 / 100 ∧
    0 < condProbCounterexampleMeasure.real
      {ω | condProbCounterexampleC ω < condProbCounterexampleA ω ∧
           condProbCounterexampleC ω < condProbCounterexampleB ω} ∧
    0 < condProbCounterexampleMeasure.real
      {ω | condProbCounterexampleC ω < condProbCounterexampleA ω ∧
           condProbCounterexampleB ω ≤ condProbCounterexampleC ω} ∧
    condProbCounterexampleMeasure.real
      {ω | condProbCounterexampleB ω < condProbCounterexampleA ω ∧
           condProbCounterexampleC ω < condProbCounterexampleA ω} <
      condProbCounterexampleMeasure.real
        {ω | condProbCounterexampleB ω < condProbCounterexampleA ω} *
      condProbCounterexampleMeasure.real
        {ω | condProbCounterexampleC ω < condProbCounterexampleA ω} := by
  have h1 : condProbCounterexampleMeasure.real
      {ω | condProbCounterexampleC ω < condProbCounterexampleA ω ∧
           condProbCounterexampleC ω < condProbCounterexampleB ω} = 1 / 2 := by
    rw [condProbCounterexampleMeasure, fin4WeightedMeasure_real_setOf]
    simp only [condProbCounterexampleA_def, condProbCounterexampleB_def,
      condProbCounterexampleC_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h2 : condProbCounterexampleMeasure.real
      {ω | condProbCounterexampleC ω < condProbCounterexampleA ω ∧
           condProbCounterexampleB ω ≤ condProbCounterexampleC ω} = 1 / 100 := by
    rw [condProbCounterexampleMeasure, fin4WeightedMeasure_real_setOf]
    simp only [condProbCounterexampleA_def, condProbCounterexampleB_def,
      condProbCounterexampleC_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hBA : condProbCounterexampleMeasure.real
      {ω | condProbCounterexampleB ω < condProbCounterexampleA ω} = 51 / 100 := by
    rw [condProbCounterexampleMeasure, fin4WeightedMeasure_real_setOf]
    simp only [condProbCounterexampleA_def, condProbCounterexampleB_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hCA : condProbCounterexampleMeasure.real
      {ω | condProbCounterexampleC ω < condProbCounterexampleA ω} = 51 / 100 := by
    rw [condProbCounterexampleMeasure, fin4WeightedMeasure_real_setOf]
    simp only [condProbCounterexampleA_def, condProbCounterexampleC_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hboth : condProbCounterexampleMeasure.real
      {ω | condProbCounterexampleB ω < condProbCounterexampleA ω ∧
           condProbCounterexampleC ω < condProbCounterexampleA ω} = 2 / 100 := by
    rw [condProbCounterexampleMeasure, fin4WeightedMeasure_real_setOf]
    simp only [condProbCounterexampleA_def, condProbCounterexampleB_def,
      condProbCounterexampleC_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  refine ⟨h1, h2, by linarith, by linarith, ?_⟩
  rw [hboth, hBA, hCA]
  norm_num

/-- Without independence, there exist random variables `A, B, C` with `P(A > C ∧ B > C) > 0` and
`P(A > C ∧ B ≤ C) > 0` such that `P(A > B ∧ A > C) < P(A > B) * P(A > C)`. -/
theorem exists_dependent_conditional_prob_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A B C : Ω → ℕ),
      0 < P.real {ω | C ω < A ω ∧ C ω < B ω} ∧
      0 < P.real {ω | C ω < A ω ∧ B ω ≤ C ω} ∧
      P.real {ω | B ω < A ω ∧ C ω < A ω} <
        P.real {ω | B ω < A ω} * P.real {ω | C ω < A ω} := by
  rcases conditional_prob_counterexample with ⟨_, _, hpos1, hpos2, hlt⟩
  exact ⟨Fin 4, inferInstance, condProbCounterexampleMeasure, inferInstance,
    condProbCounterexampleA, condProbCounterexampleB, condProbCounterexampleC, hpos1, hpos2, hlt⟩

end Papers.arxiv_2102_09856
