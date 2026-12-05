/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Hyunseok Lee,
   Seong Ho Park, Jongkyum Kwon, "A study on properties of degenerate and zero-truncated
   degenerate Poisson random variables", arXiv:2106.13481, https://arxiv.org/abs/2106.13481.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2106_13481.DegenerateSeriesAndBell

/-!
# Degenerate Poisson Random Variables and Their Moments (Section 2)

This module formalizes the degenerate Poisson distribution $\mathrm{Poi}_\lambda(\alpha)$
(equation `(7)`), the expectation formula `(8)`, equation `(12)`, and **Theorems 3–6**
(including equation `(26)`) from Section 2 of `arXiv:2106.13481`:

- `degeneratePoissonPMF` and `degeneratePoissonMeasure`: the probability mass function
  $p(i) = e_\lambda^{-1}(\alpha) \frac{\alpha^i}{i!} (1)_{i,\lambda}$ (`i ≥ 0`) on `ℕ`
  and its induced probability measure.
- `expectation_degDescFactorial_eq_degBellPoly` (equation `(12)`):
  $\mathbb{E}[(X)_{n,\lambda}] = \mathrm{Bel}_{n,\lambda}(\alpha)$.
- `expectation_descFactorial_eq_sum_degBellPoly` (**Theorem 3**):
  $\mathbb{E}[(X)_n] = \sum_{k=0}^n \mathrm{Bel}_{k,\lambda}(\alpha) S_{1,\lambda}(n, k)$.
- `expectation_descFactorial_eq` & `degBellPoly_stirlingFirst_sum_eq` (**Theorem 4**):
  $\mathbb{E}[(X)_n] = \alpha^n (1)_{n,\lambda} (1 + \lambda\alpha)^{-n}$ and
  $(1 + \lambda\alpha)^n \sum_{k=0}^n \mathrm{Bel}_{k,\lambda}(\alpha) S_{1,\lambda}(n, k) =
  \alpha^n (1)_{n,\lambda}$.
- `expectation_ascFactorial_eq_degLahBellPoly` &
  `expectation_choose_add_sub_one_eq_degLahBellPoly` (**Theorem 5**):
  $\mathbb{E}[\langle X \rangle_n] = B_{n,\lambda}^L(\alpha)$ and
  $\mathbb{E}\!\left[\binom{X+n-1}{n}\right] = \frac{1}{n!} B_{n,\lambda}^L(\alpha)$.
- `expectation_pow_eq_dimorphicDegBellPoly` (equation `(26)`):
  $\mathbb{E}[X^n] = B_{n,\lambda}(\alpha)$.
- `expectation_ascFactorial_eq_sum_dimorphicDegBellPoly` (**Theorem 6**):
  $\mathbb{E}[\langle X \rangle_n] = \sum_{k=0}^n B_{k,\lambda}(\alpha) |S_1(n, k)|$.
-/

public section

open MeasureTheory ProbabilityTheory ENNReal NNReal
open scoped Nat

namespace Papers.arxiv_2106_13481

/-! ### Helper lemmas for discrete expectations and binomial-rising-factorial conversion -/

/-- A real-valued function `f : ℕ → ℝ` is integrable with respect to `p.toMeasure`
whenever `∑' k, (p k).toReal * |f k|` converges. -/
theorem integrable_pmf_nat_of_summable (p : PMF ℕ) (f : ℕ → ℝ)
    (hsum : Summable (fun k : ℕ => (p k).toReal * |f k|)) :
    Integrable f p.toMeasure := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have hterm : (fun k : ℕ => ‖f k‖ₑ * p.toMeasure {k}) =
      fun k : ℕ => ENNReal.ofReal ((p k).toReal * |f k|) := by
    ext k
    rw [p.toMeasure_apply_singleton k (measurableSet_singleton k),
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal (p.apply_ne_top k),
      ENNReal.toReal_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_comm]
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
  exact ENNReal.ofReal_lt_top

/-- Binomial-to-rising-factorial identity $\binom{x + n - 1}{n} n! = \langle x \rangle_n$
for $x, n \in \mathbb{N}$. -/
theorem choose_add_mul_factorial_eq_ascFactorial (x n : ℕ) :
    (x + n - 1).choose n * n ! = x.ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases x with
    | zero =>
      simp [Nat.zero_ascFactorial]
    | succ x =>
      have hsub : x + 1 + (n + 1) - 1 = (x + n) + 1 := by omega
      rw [hsub, Nat.ascFactorial_succ, ← ih]
      have hsub' : x + 1 + n - 1 = x + n := by omega
      rw [hsub', mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.succ_descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose]
      ring

/-! ### The degenerate Poisson distribution `Poi_λ(α)` -/

/-- The probability mass function $p(i) = e_\lambda^{-1}(\alpha) \frac{\alpha^i}{i!}
(1)_{i,\lambda}$ (`i ≥ 0`) of the degenerate Poisson distribution
$\mathrm{Poi}_\lambda(\alpha)$ from equation `(7)` of `arXiv:2106.13481`. -/
noncomputable def degeneratePoissonPMF (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) : PMF ℕ := by
  refine ⟨fun k : ℕ =>
      ENNReal.ofReal ((degExpOne lam α)⁻¹ *
        (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))), ?_⟩
  have hnonneg : ∀ k : ℕ,
      0 ≤ (degExpOne lam α)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)) := fun k =>
    mul_nonneg (inv_nonneg.mpr (le_of_lt h.degExpOne_pos)) (h.term_nonneg k)
  have hhasSum_real : HasSum
      (fun k : ℕ => (degExpOne lam α)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))) 1 := by
    have h1 : (degExpOne lam α)⁻¹ * degExpOne lam α = 1 :=
      inv_mul_cancel₀ h.degExpOne_ne_zero
    have hsum := h.summable.hasSum.mul_left (degExpOne lam α)⁻¹
    rwa [h.tsum_eq, h1] at hsum
  convert (CompleteLattice.summable (f := fun k : ℕ =>
      ENNReal.ofReal ((degExpOne lam α)⁻¹ *
        (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))))).hasSum using 1
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hhasSum_real.summable,
    hhasSum_real.tsum_eq, ENNReal.ofReal_one]

@[simp]
theorem degeneratePoissonPMF_apply_toReal (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) (k : ℕ) :
    (degeneratePoissonPMF lam α h k).toReal =
      (degExpOne lam α)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)) := by
  unfold degeneratePoissonPMF
  exact ENNReal.toReal_ofReal
    (mul_nonneg (inv_nonneg.mpr (le_of_lt h.degExpOne_pos)) (h.term_nonneg k))

theorem degeneratePoissonPMF_zero_toReal (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) :
    (degeneratePoissonPMF lam α h 0).toReal = (degExpOne lam α)⁻¹ := by
  simp

/-- The degenerate Poisson probability law $\mathrm{Poi}_\lambda(\alpha)$ as a probability
measure on `ℕ`. -/
noncomputable def degeneratePoissonMeasure (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) : Measure ℕ :=
  (degeneratePoissonPMF lam α h).toMeasure

instance instIsProbabilityMeasureDegeneratePoisson (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) :
    IsProbabilityMeasure (degeneratePoissonMeasure lam α h) :=
  PMF.toMeasure.isProbabilityMeasure _

@[simp]
theorem degeneratePoissonMeasure_singleton_toReal (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) (k : ℕ) :
    ((degeneratePoissonMeasure lam α h) {k}).toReal =
      (degExpOne lam α)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)) := by
  unfold degeneratePoissonMeasure
  rw [(degeneratePoissonPMF lam α h).toMeasure_apply_singleton k (measurableSet_singleton k),
    degeneratePoissonPMF_apply_toReal]

@[simp]
theorem degeneratePoissonMeasure_real_singleton (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) (k : ℕ) :
    (degeneratePoissonMeasure lam α h).real {k} =
      (degExpOne lam α)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)) := by
  rw [measureReal_def, degeneratePoissonMeasure_singleton_toReal]

/-- Equation `(8)` of `arXiv:2106.13481` for any random variable
$X \sim \mathrm{Poi}_\lambda(\alpha)$ (`HasLaw X (degeneratePoissonMeasure lam α h) P`):
$\mathbb{E}[f(X)] = \sum_{n=0}^\infty f(n) p(n)$. -/
theorem expectation_eq_tsum_degeneratePoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (degeneratePoissonMeasure lam α h) P) (f : ℕ → ℝ)
    (hf : Integrable f (degeneratePoissonMeasure lam α h)) :
    ∫ ω, f (X ω) ∂P =
      ∑' k : ℕ, f k *
        ((degExpOne lam α)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))) := by
  change ∫ ω, (f ∘ X) ω ∂P = _
  rw [hX.integral_comp (measurable_of_countable f).aestronglyMeasurable]
  unfold degeneratePoissonMeasure
  rw [PMF.integral_eq_tsum _ _ hf]
  refine tsum_congr fun k => ?_
  rw [smul_eq_mul, degeneratePoissonPMF_apply_toReal, mul_comm]

/-! ### Helper for exchanging finite polynomial expansions with `tsum` -/

private theorem tsum_pmf_weight_mul_finset_sum {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) (n : ℕ) (c : ℕ → ℝ) (f : ℕ → ℝ)
    (heq : ∀ k : ℕ,
      degDescFactorial 1 lam k * f k * α ^ k / (k ! : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          c j * (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ))) :
    (∑' k : ℕ, f k *
        ((degExpOne lam α)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)))) =
      ∑ j ∈ Finset.range (n + 1),
        c j * degDescFactorial 1 lam j * (α / (1 + lam * α)) ^ j := by
  have heq_term : (fun k : ℕ => f k *
      ((degExpOne lam α)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)))) =
      fun k : ℕ => ∑ j ∈ Finset.range (n + 1),
        ((degExpOne lam α)⁻¹ * c j) *
          (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) := by
    ext k
    have hk : f k *
        ((degExpOne lam α)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))) =
        (degExpOne lam α)⁻¹ *
          (degDescFactorial 1 lam k * f k * α ^ k / (k ! : ℝ)) := by ring
    rw [hk, heq k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq_term, Summable.tsum_finsetSum (fun j _ =>
    (summable_degDescFactorial_mul_descFactorial h j).mul_left _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : degDescFactorial 1 lam j = 0
  · simp [(summable_degDescFactorial_mul_descFactorial h j).tsum_mul_left,
      tsum_degDescFactorial_mul_descFactorial h j, hj]
  · rw [(summable_degDescFactorial_mul_descFactorial h j).tsum_mul_left,
      tsum_degDescFactorial_mul_descFactorial h j, degExp_sub_nsmul_eq h j hj]
    have he_ne : degExpOne lam α ≠ 0 := h.degExpOne_ne_zero
    have h1a_ne : (1 + lam * α) ^ j ≠ 0 := pow_ne_zero j (ne_of_gt h.one_add_mul_pos)
    rw [div_pow]
    field_simp

/-! ### Moments of degenerate Poisson random variables (Section 2) -/

/-- Equation `(12)` of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda(\alpha)$ and $n \ge 0$,
$\mathbb{E}[(X)_{n,\lambda}] = \mathrm{Bel}_{n,\lambda}(\alpha)$. -/
theorem expectation_degDescFactorial_eq_degBellPoly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (degeneratePoissonMeasure lam α h) P) (n : ℕ) :
    ∫ ω, degDescFactorial (X ω : ℝ) lam n ∂P = degBellPoly n lam α := by
  have heq_sum : ∀ k : ℕ,
      degDescFactorial 1 lam k * degDescFactorial (k : ℝ) lam n * α ^ k / (k ! : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          degStirlingSecond lam n j *
            (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) := by
    intro k
    rw [degDescFactorial_eq_sum_degStirlingSecond (k : ℝ) lam n]
    simp_rw [degDescFactorial_one_eq_descFactorial, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : Integrable (fun k : ℕ => degDescFactorial (k : ℝ) lam n)
      (degeneratePoissonMeasure lam α h) := by
    refine integrable_pmf_nat_of_summable (degeneratePoissonPMF lam α h) _ ?_
    have heq : (fun k : ℕ =>
        (degeneratePoissonPMF lam α h k).toReal * |degDescFactorial (k : ℝ) lam n|) =
        fun k : ℕ => (degExpOne lam α)⁻¹ *
          |degDescFactorial 1 lam k * degDescFactorial (k : ℝ) lam n * α ^ k / (k ! : ℝ)| := by
      ext k
      rw [degeneratePoissonPMF_apply_toReal]
      have habs_term : |degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)| =
          degDescFactorial 1 lam k * α ^ k / (k ! : ℝ) := abs_of_nonneg (h.term_nonneg k)
      have hprod : degDescFactorial 1 lam k * degDescFactorial (k : ℝ) lam n * α ^ k / (k ! : ℝ) =
          (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)) * degDescFactorial (k : ℝ) lam n := by ring
      rw [hprod, abs_mul, habs_term, mul_assoc]
    rw [heq]
    have hsum_abs : Summable (fun k : ℕ =>
        |degDescFactorial 1 lam k * degDescFactorial (k : ℝ) lam n * α ^ k / (k ! : ℝ)|) := by
      simp_rw [heq_sum]
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
        (summable_sum (s := Finset.range (n + 1)) fun j _ =>
          ((summable_degDescFactorial_mul_descFactorial h j).mul_left
            |degStirlingSecond lam n j|))
      calc
        |∑ j ∈ Finset.range (n + 1), degStirlingSecond lam n j *
            (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ))|
          ≤ ∑ j ∈ Finset.range (n + 1), |degStirlingSecond lam n j *
              (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range (n + 1), |degStirlingSecond lam n j| *
              (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hnonneg : 0 ≤ degDescFactorial 1 lam k *
                ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ) := by
              have := h.term_nonneg k
              have hd : (0 : ℝ) ≤ ((k.descFactorial j : ℕ) : ℝ) := Nat.cast_nonneg _
              have hre : degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k /
                  (k ! : ℝ) =
                  (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)) *
                    ((k.descFactorial j : ℕ) : ℝ) := by ring
              rw [hre]
              exact mul_nonneg this hd
            rw [abs_mul, abs_of_nonneg hnonneg]
    exact hsum_abs.mul_left _
  rw [expectation_eq_tsum_degeneratePoisson hX _ hint,
    tsum_pmf_weight_mul_finset_sum h n (degStirlingSecond lam n) _ heq_sum,
    ← degBellPoly_eq_sum_degStirlingSecond h n]

/-- **Theorem 3** of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda(\alpha)$ and $n \ge 0$,
$\mathbb{E}[(X)_n] = \sum_{k=0}^n \mathbb{E}[(X)_{k,\lambda}] S_{1,\lambda}(n, k) =
\sum_{k=0}^n \mathrm{Bel}_{k,\lambda}(\alpha) S_{1,\lambda}(n, k)$. -/
theorem expectation_descFactorial_eq_sum_degBellPoly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (degeneratePoissonMeasure lam α h) P) (n : ℕ) :
    ∫ ω, ((X ω).descFactorial n : ℝ) ∂P =
      ∑ k ∈ Finset.range (n + 1), degBellPoly k lam α * degStirlingFirst lam n k := by
  have hpoint : (fun ω : Ω => ((X ω).descFactorial n : ℝ)) =
      fun ω : Ω => ∑ k ∈ Finset.range (n + 1),
        degStirlingFirst lam n k * degDescFactorial (X ω : ℝ) lam k := by
    ext ω
    rw [← degDescFactorial_one_eq_descFactorial (R := ℝ) (X ω) n,
      descFactorial_eq_sum_degStirlingFirst (X ω : ℝ) lam n]
  have hint_term : ∀ k : ℕ,
      Integrable (fun ω : Ω => degStirlingFirst lam n k * degDescFactorial (X ω : ℝ) lam k) P := by
    intro k
    have hint_base : Integrable (fun m : ℕ => degDescFactorial (m : ℝ) lam k)
        (degeneratePoissonMeasure lam α h) := by
      refine integrable_pmf_nat_of_summable (degeneratePoissonPMF lam α h) _ ?_
      have heq : (fun m : ℕ =>
          (degeneratePoissonPMF lam α h m).toReal * |degDescFactorial (m : ℝ) lam k|) =
          fun m : ℕ => (degExpOne lam α)⁻¹ *
            |degDescFactorial 1 lam m * degDescFactorial (m : ℝ) lam k * α ^ m / (m ! : ℝ)| := by
        ext m
        rw [degeneratePoissonPMF_apply_toReal]
        have habs_term : |degDescFactorial 1 lam m * α ^ m / (m ! : ℝ)| =
            degDescFactorial 1 lam m * α ^ m / (m ! : ℝ) := abs_of_nonneg (h.term_nonneg m)
        have hprod : degDescFactorial 1 lam m * degDescFactorial (m : ℝ) lam k * α ^ m / (m ! : ℝ) =
            (degDescFactorial 1 lam m * α ^ m / (m ! : ℝ)) * degDescFactorial (m : ℝ) lam k := by
          ring
        rw [hprod, abs_mul, habs_term, mul_assoc]
      rw [heq]
      have hsum_abs : Summable (fun m : ℕ =>
          |degDescFactorial 1 lam m * degDescFactorial (m : ℝ) lam k * α ^ m / (m ! : ℝ)|) := by
        have heq_sum : ∀ m : ℕ,
            degDescFactorial 1 lam m * degDescFactorial (m : ℝ) lam k * α ^ m / (m ! : ℝ) =
              ∑ j ∈ Finset.range (k + 1),
                degStirlingSecond lam k j *
                  (degDescFactorial 1 lam m * ((m.descFactorial j : ℕ) : ℝ) *
                    α ^ m / (m ! : ℝ)) := by
          intro m
          rw [degDescFactorial_eq_sum_degStirlingSecond (m : ℝ) lam k]
          simp_rw [degDescFactorial_one_eq_descFactorial, div_eq_mul_inv, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        simp_rw [heq_sum]
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
          (summable_sum (s := Finset.range (k + 1)) fun j _ =>
            ((summable_degDescFactorial_mul_descFactorial h j).mul_left
              |degStirlingSecond lam k j|))
        calc
          |∑ j ∈ Finset.range (k + 1), degStirlingSecond lam k j *
              (degDescFactorial 1 lam m * ((m.descFactorial j : ℕ) : ℝ) * α ^ m / (m ! : ℝ))|
            ≤ ∑ j ∈ Finset.range (k + 1), |degStirlingSecond lam k j *
                (degDescFactorial 1 lam m * ((m.descFactorial j : ℕ) : ℝ) * α ^ m / (m ! : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.range (k + 1), |degStirlingSecond lam k j| *
                (degDescFactorial 1 lam m * ((m.descFactorial j : ℕ) : ℝ) * α ^ m / (m ! : ℝ)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hnonneg : 0 ≤ degDescFactorial 1 lam m *
                  ((m.descFactorial j : ℕ) : ℝ) * α ^ m / (m ! : ℝ) := by
                have := h.term_nonneg m
                have hd : (0 : ℝ) ≤ ((m.descFactorial j : ℕ) : ℝ) := Nat.cast_nonneg _
                have hre : degDescFactorial 1 lam m * ((m.descFactorial j : ℕ) : ℝ) * α ^ m /
                    (m ! : ℝ) =
                    (degDescFactorial 1 lam m * α ^ m / (m ! : ℝ)) *
                      ((m.descFactorial j : ℕ) : ℝ) := by ring
                rw [hre]
                exact mul_nonneg this hd
              rw [abs_mul, abs_of_nonneg hnonneg]
      exact hsum_abs.mul_left _
    exact (hX.integrable_comp hint_base).const_mul (degStirlingFirst lam n k)
  have hint_prefix : ∀ K : ℕ, Integrable (fun ω : Ω =>
      ∑ k ∈ Finset.range K, degStirlingFirst lam n k * degDescFactorial (X ω : ℝ) lam k) P := by
    intro K
    induction K with
    | zero => simp
    | succ K ihK =>
      simp_rw [Finset.sum_range_succ]
      exact ihK.add (hint_term K)
  rw [hpoint]
  have hsum_int : ∀ M : ℕ,
      (∫ ω, ∑ k ∈ Finset.range M, degStirlingFirst lam n k * degDescFactorial (X ω : ℝ) lam k ∂P) =
        ∑ k ∈ Finset.range M, degBellPoly k lam α * degStirlingFirst lam n k := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      simp_rw [Finset.sum_range_succ]
      rw [integral_add (hint_prefix M) (hint_term M), ih, integral_const_mul,
        expectation_degDescFactorial_eq_degBellPoly hX M, mul_comm]
  exact hsum_int (n + 1)

/-- **Theorem 4** (first identity) of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda(\alpha)$ and $m \ge 0$,
$\mathbb{E}[(X)_m] = \alpha^m (1)_{m,\lambda} \frac{1}{(1 + \lambda\alpha)^m}$. -/
theorem expectation_descFactorial_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (degeneratePoissonMeasure lam α h) P) (m : ℕ) :
    ∫ ω, ((X ω).descFactorial m : ℝ) ∂P =
      α ^ m * degDescFactorial 1 lam m / (1 + lam * α) ^ m := by
  have hint : Integrable (fun k : ℕ => ((k.descFactorial m : ℕ) : ℝ))
      (degeneratePoissonMeasure lam α h) := by
    refine integrable_pmf_nat_of_summable (degeneratePoissonPMF lam α h) _ ?_
    have heq : (fun k : ℕ =>
        (degeneratePoissonPMF lam α h k).toReal * |((k.descFactorial m : ℕ) : ℝ)|) =
        fun k : ℕ => (degExpOne lam α)⁻¹ *
          (degDescFactorial 1 lam k * ((k.descFactorial m : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) := by
      ext k
      rw [degeneratePoissonPMF_apply_toReal, abs_of_nonneg (Nat.cast_nonneg _)]
      ring
    rw [heq]
    exact (summable_degDescFactorial_mul_descFactorial h m).mul_left _
  rw [expectation_eq_tsum_degeneratePoisson hX _ hint]
  have heq : (fun k : ℕ => ((k.descFactorial m : ℕ) : ℝ) *
      ((degExpOne lam α)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)))) =
      fun k : ℕ => (degExpOne lam α)⁻¹ *
        (degDescFactorial 1 lam k * ((k.descFactorial m : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) := by
    ext k
    ring
  rw [heq, (summable_degDescFactorial_mul_descFactorial h m).tsum_mul_left,
    tsum_degDescFactorial_mul_descFactorial h m]
  by_cases hm : degDescFactorial 1 lam m = 0
  · simp [hm]
  · rw [degExp_sub_nsmul_eq h m hm]
    have he_ne : degExpOne lam α ≠ 0 := h.degExpOne_ne_zero
    have h1a_ne : (1 + lam * α) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt h.one_add_mul_pos)
    field_simp

/-- **Theorem 4** (second identity, "In particular") of `arXiv:2106.13481`:
$(1 + \lambda\alpha)^m \sum_{k=0}^m \mathrm{Bel}_{k,\lambda}(\alpha) S_{1,\lambda}(m, k) =
\alpha^m (1)_{m,\lambda}$. -/
theorem degBellPoly_stirlingFirst_sum_eq {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) (m : ℕ) :
    (1 + lam * α) ^ m *
        ∑ k ∈ Finset.range (m + 1), degBellPoly k lam α * degStirlingFirst lam m k =
      α ^ m * degDescFactorial 1 lam m := by
  have hlaw : HasLaw (id : ℕ → ℕ) (degeneratePoissonMeasure lam α h)
      (degeneratePoissonMeasure lam α h) := HasLaw.id
  have h1 := expectation_descFactorial_eq_sum_degBellPoly hlaw m
  have h2 := expectation_descFactorial_eq hlaw m
  rw [h1] at h2
  have h1a_ne : (1 + lam * α) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt h.one_add_mul_pos)
  rw [eq_div_iff h1a_ne, mul_comm] at h2
  exact h2

/-- **Theorem 5** (rising factorial form) of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda(\alpha)$ and $n \ge 0$,
$\mathbb{E}[\langle X \rangle_n] = B_{n,\lambda}^L(\alpha)$. -/
theorem expectation_ascFactorial_eq_degLahBellPoly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (degeneratePoissonMeasure lam α h) P) (n : ℕ) :
    ∫ ω, ((X ω).ascFactorial n : ℝ) ∂P = degLahBellPoly n lam α := by
  have heq_sum : ∀ k : ℕ,
      degDescFactorial 1 lam k * ((k.ascFactorial n : ℕ) : ℝ) * α ^ k / (k ! : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          (lahNumber n j : ℝ) *
            (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) := by
    intro k
    rw [← degDescFactorial_neg_one_eq_ascFactorial (R := ℝ) k n,
      ascFactorial_eq_sum_lahNumber_mul_descFactorial]
    simp_rw [degDescFactorial_one_eq_descFactorial, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : Integrable (fun k : ℕ => ((k.ascFactorial n : ℕ) : ℝ))
      (degeneratePoissonMeasure lam α h) := by
    refine integrable_pmf_nat_of_summable (degeneratePoissonPMF lam α h) _ ?_
    have heq : (fun k : ℕ =>
        (degeneratePoissonPMF lam α h k).toReal * |((k.ascFactorial n : ℕ) : ℝ)|) =
        fun k : ℕ => (degExpOne lam α)⁻¹ *
          (degDescFactorial 1 lam k * (k.ascFactorial n : ℝ) * α ^ k / (k ! : ℝ)) := by
      ext k
      rw [degeneratePoissonPMF_apply_toReal, abs_of_nonneg (Nat.cast_nonneg _)]
      ring
    rw [heq]
    exact (summable_degLahBellPoly_series h n).mul_left _
  rw [expectation_eq_tsum_degeneratePoisson hX _ hint,
    tsum_pmf_weight_mul_finset_sum h n (fun j => (lahNumber n j : ℝ)) _ heq_sum,
    ← degLahBellPoly_eq_sum_lahNumber h n]

/-- **Theorem 5** (binomial coefficient form) of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda(\alpha)$ and $n \ge 0$,
$\mathbb{E}\!\left[\binom{X+n-1}{n}\right] = \frac{1}{n!} B_{n,\lambda}^L(\alpha)$. -/
theorem expectation_choose_add_sub_one_eq_degLahBellPoly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (degeneratePoissonMeasure lam α h) P) (n : ℕ) :
    ∫ ω, (((X ω + n - 1).choose n : ℕ) : ℝ) ∂P =
      ((n ! : ℝ))⁻¹ * degLahBellPoly n lam α := by
  have hpoint : (fun ω : Ω => (((X ω + n - 1).choose n : ℕ) : ℝ)) =
      fun ω : Ω => ((n ! : ℝ))⁻¹ * ((X ω).ascFactorial n : ℝ) := by
    ext ω
    have hbin_real : (((X ω + n - 1).choose n : ℕ) : ℝ) * (n ! : ℝ) =
        ((X ω).ascFactorial n : ℝ) := by
      exact_mod_cast choose_add_mul_factorial_eq_ascFactorial (X ω) n
    have hfact_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← hbin_real]
    field_simp
  rw [hpoint, integral_const_mul, expectation_ascFactorial_eq_degLahBellPoly hX n]

/-- Equation `(26)` of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda(\alpha)$ and $n \ge 0$,
$\mathbb{E}[X^n] = B_{n,\lambda}(\alpha)$. -/
theorem expectation_pow_eq_dimorphicDegBellPoly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (degeneratePoissonMeasure lam α h) P) (n : ℕ) :
    ∫ ω, ((X ω : ℝ) ^ n) ∂P = dimorphicDegBellPoly n lam α := by
  have heq_sum : ∀ k : ℕ,
      degDescFactorial 1 lam k * ((k : ℝ) ^ n) * α ^ k / (k ! : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n j : ℝ) *
            (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) := by
    intro k
    have hpow : ((k ^ n : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n j : ℝ) * ((k.descFactorial j : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n
    rw [Nat.cast_pow] at hpow
    rw [hpow]
    simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : Integrable (fun k : ℕ => (k : ℝ) ^ n)
      (degeneratePoissonMeasure lam α h) := by
    refine integrable_pmf_nat_of_summable (degeneratePoissonPMF lam α h) _ ?_
    have heq : (fun k : ℕ =>
        (degeneratePoissonPMF lam α h k).toReal * |(k : ℝ) ^ n|) =
        fun k : ℕ => (degExpOne lam α)⁻¹ *
          (degDescFactorial 1 lam k * α ^ k * (k : ℝ) ^ n / (k ! : ℝ)) := by
      ext k
      rw [degeneratePoissonPMF_apply_toReal, abs_of_nonneg (by positivity)]
      ring
    rw [heq]
    exact (summable_dimorphicDegBellPoly_series h n).mul_left _
  rw [expectation_eq_tsum_degeneratePoisson hX _ hint,
    tsum_pmf_weight_mul_finset_sum h n (fun j => (Nat.stirlingSecond n j : ℝ)) _ heq_sum,
    ← dimorphicDegBellPoly_eq_sum_stirlingSecond h n]

/-- **Theorem 6** (expectation identity) of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda(\alpha)$ and $n \ge 0$,
$\mathbb{E}[\langle X \rangle_n] = \sum_{k=0}^n B_{k,\lambda}(\alpha) |S_1(n, k)|$. -/
theorem expectation_ascFactorial_eq_sum_dimorphicDegBellPoly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (degeneratePoissonMeasure lam α h) P) (n : ℕ) :
    ∫ ω, ((X ω).ascFactorial n : ℝ) ∂P =
      ∑ k ∈ Finset.range (n + 1), dimorphicDegBellPoly k lam α * (Nat.stirlingFirst n k : ℝ) := by
  rw [expectation_ascFactorial_eq_degLahBellPoly hX n,
    degLahBellPoly_eq_sum_dimorphicDegBellPoly h n]

/-! ### Non-vacuity witness on a genuine non-degenerate degenerate Poisson law -/

/-- Admissibility of the non-degenerate parameters $\lambda = 1/2$ and $\alpha = 1$. -/
theorem nondegenerate_param_witness : IsDegeneratePoissonParam ((1 : ℝ) / 2) 1 := by
  have h := isDegeneratePoissonParam_inv_nat (m := 2) (by norm_num) (α := 1) zero_lt_one
  norm_num at h
  exact h

/-- Explicit evaluation $\mathrm{Bel}_{1,1/2}(1) = \frac{2}{3}$ and
$\mathbb{E}[(X)_1] = \frac{2}{3}$ for $X \sim \mathrm{Poi}_{1/2}(1)$, demonstrating joint
consistency of all hypotheses on a genuine non-degenerate degenerate Poisson random variable. -/
theorem nondegenerate_witness_first_moment :
    degBellPoly 1 ((1 : ℝ) / 2) 1 = 2 / 3 ∧
      ∫ k : ℕ, (k.descFactorial 1 : ℝ)
        ∂(degeneratePoissonMeasure ((1 : ℝ) / 2) 1 nondegenerate_param_witness) = 2 / 3 := by
  have h := nondegenerate_param_witness
  have hlaw : HasLaw (id : ℕ → ℕ)
      (degeneratePoissonMeasure ((1 : ℝ) / 2) 1 h)
      (degeneratePoissonMeasure ((1 : ℝ) / 2) 1 h) := HasLaw.id
  have hbell : degBellPoly 1 ((1 : ℝ) / 2) 1 = 2 / 3 := by
    rw [degBellPoly_eq_sum_degStirlingSecond h 1]
    simp [Finset.sum_range_succ, degStirlingSecond_succ_succ]
    norm_num
  refine ⟨hbell, ?_⟩
  have hm := expectation_descFactorial_eq hlaw 1
  simp only [id_eq, pow_one, degDescFactorial_one] at hm
  rw [hm]
  norm_num

end Papers.arxiv_2106_13481
