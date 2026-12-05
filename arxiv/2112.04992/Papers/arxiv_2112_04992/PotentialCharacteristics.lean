module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Papers.arxiv_2112_04992.AgeTestFunctions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Departure Rates, Single-Particle Test Potentials, and Characteristic Evolution

Formalization of the departure-rate regularity and boundedness hypotheses, the countable
star-closed family of compactly supported single-particle test potentials on
$X \times \mathbb{R}_+$, and the characteristic survival factors, evolved test potentials,
transport partial differential equation, and uniform derivative estimates underlying the
Kolmogorov equation.

## Main declarations

- **Departure rates**: `Papers.arxiv_2112_04992.IsDepartureRate`,
  `Papers.arxiv_2112_04992.departureUpperBound`,
  `Papers.arxiv_2112_04992.IsDepartureRate.uniformContinuous_age`,
  `Papers.arxiv_2112_04992.exampleDepartureRate`,
  `Papers.arxiv_2112_04992.isDepartureRate_exampleDepartureRate`.
- **Single-particle test potentials**: `Papers.arxiv_2112_04992.TestPotentialIdx`,
  `Papers.arxiv_2112_04992.TestPotentialIdx.star`,
  `Papers.arxiv_2112_04992.potentialTermCount`, `Papers.arxiv_2112_04992.testPotentialG`,
  `Papers.arxiv_2112_04992.testPotentialTheta`,
  `Papers.arxiv_2112_04992.testPotentialTheta_star`,
  `Papers.arxiv_2112_04992.abs_ageDeriv_testPotentialG_le`,
  `Papers.arxiv_2112_04992.integral_abs_testPotentialTheta_le`.
- **Characteristic evolution & estimates**: `Papers.arxiv_2112_04992.cumHazard`,
  `Papers.arxiv_2112_04992.survivalFactor`, `Papers.arxiv_2112_04992.evolvedTheta`,
  `Papers.arxiv_2112_04992.evolvedTheta_add`,
  `Papers.arxiv_2112_04992.evolvedTheta_mul_exp_neg_cumHazard`,
  `Papers.arxiv_2112_04992.derivWithin_evolvedTheta_time`,
  `Papers.arxiv_2112_04992.evolvedPotential`,
  `Papers.arxiv_2112_04992.one_sub_exp_neg_evolvedPotential`,
  `Papers.arxiv_2112_04992.survivalFactor_mul_testPotentialG_exp_le`,
  `Papers.arxiv_2112_04992.abs_ageDeriv_evolvedPotential_le`,
  `Papers.arxiv_2112_04992.evolvedPotential_ge_zero_mul`,
  `Papers.arxiv_2112_04992.exists_tendsto_zero_ageDeriv_evolvedTheta_sub_le`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 1 lines 159–173,
Section 2.3 lines 749–785 and 950–985, Section 3.1–3.2 lines 987–1143 and 1441–1538):
- `\label{Jass}`, `\label{vkpa}`: `IsDepartureRate`, `departureUpperBound`,
  `IsDepartureRate.uniformContinuous_age`, `exampleDepartureRate`.
- `\label{JJ}`,
  `\label{JJ13a}`: `TestPotentialIdx`, `potentialTermCount`, `testPotentialG`,
  `testPotentialTheta`, `testPotentialTheta_star`, `testPotentialG_le_zero`,
  `exp_mul_testPotentialG_zero_le`, `abs_ageDeriv_testPotentialG_le`,
  `abs_ageDeriv_testPotentialG_le_termCount`, `integral_abs_testPotentialTheta_le`.
- `\label{Q8}`, `\label{JJ31}`–`\label{JJ34}`: `cumHazard`,
  `survivalFactor`, `evolvedTheta`, `evolvedTheta_add`, `derivWithin_evolvedTheta_time`,
  `evolvedPotential`, `evolvedPotential_le_potentialTermCount`,
  `one_sub_exp_neg_evolvedPotential`, `survivalFactor_mul_testPotentialG_exp_le`,
  `abs_ageDeriv_evolvedPotential_le`, `evolvedPotential_ge_zero_mul`,
  `exists_tendsto_zero_ageDeriv_evolvedTheta_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal Topology

/-! ### Departure rate hypotheses and concrete witness -/

/-- Standing regularity, nonnegativity, boundedness, and uniform age-continuity condition on a
departure rate $m : X \to \mathbb{R}_+ \to \mathbb{R}$. -/
def IsDepartureRate {X : Type*} [TopologicalSpace X] (m : X → ℝ≥0 → ℝ) : Prop :=
  Continuous (Function.uncurry m) ∧
    (∀ x α, 0 ≤ m x α) ∧
    (∃ mStar > 0, ∀ x α, m x α ≤ mStar) ∧
    ∃ κ : ℝ → ℝ, (∀ ε ∈ Set.Icc (0 : ℝ) 1, 0 ≤ κ ε) ∧
      Filter.Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (x : X) (α α' : ℝ≥0), |(α : ℝ) - (α' : ℝ)| ∈ Set.Ioo (0 : ℝ) 1 →
        |m x α - m x α'| ≤ κ |(α : ℝ) - (α' : ℝ)|

/-- Definitional unfolding of `IsDepartureRate`. -/
theorem isDepartureRate_def {X : Type*} [TopologicalSpace X] (m : X → ℝ≥0 → ℝ) :
    IsDepartureRate m = (Continuous (Function.uncurry m) ∧ (∀ x α, 0 ≤ m x α) ∧
      (∃ mStar > 0, ∀ x α, m x α ≤ mStar) ∧
      ∃ κ : ℝ → ℝ, (∀ ε ∈ Set.Icc (0 : ℝ) 1, 0 ≤ κ ε) ∧ Filter.Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
        ∀ (x : X) (α α' : ℝ≥0), |(α : ℝ) - (α' : ℝ)| ∈ Set.Ioo (0 : ℝ) 1 →
          |m x α - m x α'| ≤ κ |(α : ℝ) - (α' : ℝ)|) := by rfl

/-- Characterization of `IsDepartureRate`. -/
@[simp, grind =] theorem isDepartureRate_iff {X : Type*} [TopologicalSpace X]
    (m : X → ℝ≥0 → ℝ) :
    IsDepartureRate m ↔ Continuous (Function.uncurry m) ∧ (∀ x α, 0 ≤ m x α) ∧
      (∃ mStar > 0, ∀ x α, m x α ≤ mStar) ∧
      ∃ κ : ℝ → ℝ, (∀ ε ∈ Set.Icc (0 : ℝ) 1, 0 ≤ κ ε) ∧ Filter.Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
        ∀ (x : X) (α α' : ℝ≥0), |(α : ℝ) - (α' : ℝ)| ∈ Set.Ioo (0 : ℝ) 1 →
          |m x α - m x α'| ≤ κ |(α : ℝ) - (α' : ℝ)| := by rfl

/-- Joint continuity extracted from `IsDepartureRate`. -/
theorem IsDepartureRate.continuous {X : Type*} [TopologicalSpace X] {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) : Continuous (Function.uncurry m) := hm.1

/-- Nonnegativity extracted from `IsDepartureRate`. -/
theorem IsDepartureRate.nonneg {X : Type*} [TopologicalSpace X] {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (x : X) (α : ℝ≥0) : 0 ≤ m x α := hm.2.1 x α

/-- Chosen strictly positive global upper bound $m_* > 0$ on a departure rate `m`. -/
def departureUpperBound {X : Type*} [TopologicalSpace X] {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) : ℝ := hm.2.2.1.choose

/-- Strict positivity of `departureUpperBound`. -/
theorem departureUpperBound_pos {X : Type*} [TopologicalSpace X] {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) : 0 < departureUpperBound hm := hm.2.2.1.choose_spec.1

/-- Pointwise upper bound `m x α ≤ departureUpperBound hm`. -/
theorem le_departureUpperBound {X : Type*} [TopologicalSpace X] {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (x : X) (α : ℝ≥0) : m x α ≤ departureUpperBound hm :=
  hm.2.2.1.choose_spec.2 x α

/-- Uniform equicontinuity of `m x` in the age variable across all `x : X`. -/
theorem IsDepartureRate.uniformContinuous_age {X : Type*} [TopologicalSpace X]
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x : X) (α α' : ℝ≥0), |(α : ℝ) - (α' : ℝ)| < δ → |m x α - m x α'| ≤ ε := by
  obtain ⟨κ, _, hκ_lim, hκ_bound⟩ := hm.2.2.2
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hκ_lim ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun x α α' hlt ↦ ?_⟩
  by_cases h_eq : (α : ℝ) = (α' : ℝ)
  · rw [NNReal.coe_injective h_eq, sub_self, abs_zero]; exact hε.le
  · have hpos : 0 < |(α : ℝ) - (α' : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr h_eq)
    have hlt1 : |(α : ℝ) - (α' : ℝ)| < 1 := lt_of_lt_of_le hlt (min_le_right _ _)
    have hltδ : dist |(α : ℝ) - (α' : ℝ)| 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; exact lt_of_lt_of_le hlt (min_le_left _ _)
    have hκ_lt : |κ (|(α : ℝ) - (α' : ℝ)|)| < ε := by
      simpa [Real.dist_eq] using hδ₀_spec hpos hltδ
    exact (hκ_bound x α α' ⟨hpos, hlt1⟩).trans ((le_abs_self _).trans hκ_lt.le)

/-- Concrete non-degenerate departure rate on `ℝ` bounded away from zero. -/
def exampleDepartureRate (x : ℝ) (α : ℝ≥0) : ℝ := 1 + (1 + x ^ 2 + (α : ℝ))⁻¹

/-- Definitional unfolding of `exampleDepartureRate`. -/
theorem exampleDepartureRate_def (x : ℝ) (α : ℝ≥0) :
    exampleDepartureRate x α = 1 + (1 + x ^ 2 + (α : ℝ))⁻¹ := by rfl

/-- Uniform lower bound `1 ≤ exampleDepartureRate x α`. -/
theorem one_le_exampleDepartureRate (x : ℝ) (α : ℝ≥0) : 1 ≤ exampleDepartureRate x α := by
  rw [exampleDepartureRate_def]; linarith [show (0 : ℝ) ≤ (1 + x ^ 2 + (α : ℝ))⁻¹ by positivity]

/-- `exampleDepartureRate` satisfies all conditions of `IsDepartureRate`. -/
theorem isDepartureRate_exampleDepartureRate : IsDepartureRate exampleDepartureRate := by
  refine ⟨?_, fun x α ↦ le_trans zero_le_one (one_le_exampleDepartureRate x α),
    ⟨2, zero_lt_two, fun x α ↦ ?_⟩, ⟨id, fun ε hε ↦ hε.1, tendsto_id.mono_left nhdsWithin_le_nhds,
    fun x α α' _ ↦ ?_⟩⟩
  · have hden : Continuous (fun p : ℝ × ℝ≥0 ↦ 1 + p.1 ^ 2 + (p.2 : ℝ)) :=
      (continuous_const.add (continuous_fst.pow 2)).add
        (NNReal.continuous_coe.comp continuous_snd)
    exact continuous_const.add (hden.inv₀ fun p ↦ ne_of_gt (by positivity))
  · rw [exampleDepartureRate_def]
    linarith [inv_le_one_of_one_le₀ (by linarith [sq_nonneg x, α.coe_nonneg] :
      1 ≤ 1 + x ^ 2 + (α : ℝ))]
  · rw [exampleDepartureRate_def, exampleDepartureRate_def]
    have hA : 1 ≤ 1 + x ^ 2 + (α : ℝ) := by linarith [sq_nonneg x, α.coe_nonneg]
    have hB : 1 ≤ 1 + x ^ 2 + (α' : ℝ) := by linarith [sq_nonneg x, α'.coe_nonneg]
    have hA0 : 0 < 1 + x ^ 2 + (α : ℝ) := lt_of_lt_of_le zero_lt_one hA
    have hB0 : 0 < 1 + x ^ 2 + (α' : ℝ) := lt_of_lt_of_le zero_lt_one hB
    have hsub : (1 + (1 + x ^ 2 + (α : ℝ))⁻¹) - (1 + (1 + x ^ 2 + (α' : ℝ))⁻¹) =
        ((α' : ℝ) - (α : ℝ)) / ((1 + x ^ 2 + (α : ℝ)) * (1 + x ^ 2 + (α' : ℝ))) := by
      field_simp; ring
    rw [hsub, abs_div, abs_of_pos (mul_pos hA0 hB0), abs_sub_comm]
    exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hA hB)

/-! ### Countable family of single-particle test potentials -/

/-- Index of a single-particle test potential in $\Theta$, represented as a nonempty finite
multiset of triples $(s, k, n) \in \mathbb{N}_+^3$. -/
@[ext] structure TestPotentialIdx where
  /-- Underlying nonempty multiset of elementary index triples. -/
  terms : Multiset (ℕ+ × ℕ+ × ℕ+)
  /-- Nonemptiness of the index multiset. -/
  nonempty : terms ≠ 0

instance : Countable TestPotentialIdx :=
  have hsurj : Function.Surjective
      (fun l : List (ℕ+ × ℕ+ × ℕ+) ↦ (l : Multiset (ℕ+ × ℕ+ × ℕ+))) := fun m ↦ by
    induction m using Multiset.induction_on with
    | empty => exact ⟨[], rfl⟩
    | cons a m ih => rcases ih with ⟨l, rfl⟩; exact ⟨a :: l, rfl⟩
  have h_multi : Countable (Multiset (ℕ+ × ℕ+ × ℕ+)) := hsurj.countable
  @Function.Injective.countable _ _ h_multi _ fun _ _ h ↦ TestPotentialIdx.ext h

instance : Inhabited TestPotentialIdx := ⟨⟨{(1, 1, 1)}, Multiset.singleton_ne_zero _⟩⟩

/-- Multiplicative star composition on `TestPotentialIdx` via multiset addition. -/
def TestPotentialIdx.star (θ₁ θ₂ : TestPotentialIdx) : TestPotentialIdx where
  terms := θ₁.terms + θ₂.terms
  nonempty h := by
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero θ₁.nonempty
    exact Multiset.notMem_zero p (h ▸ Multiset.mem_add.mpr (Or.inl hp))

@[simp, grind =] theorem TestPotentialIdx.star_terms (θ₁ θ₂ : TestPotentialIdx) :
    (θ₁.star θ₂).terms = θ₁.terms + θ₂.terms := by rfl

/-- Number of elementary summands $J_\theta \ge 1$ in a test potential index `θ`. -/
def potentialTermCount (θ : TestPotentialIdx) : ℕ := θ.terms.card

/-- Definitional unfolding of `potentialTermCount`. -/
theorem potentialTermCount_def (θ : TestPotentialIdx) :
    potentialTermCount θ = θ.terms.card := by rfl

/-- Strict positivity $0 < J_\theta$. -/
theorem potentialTermCount_pos (θ : TestPotentialIdx) : 0 < potentialTermCount θ :=
  Multiset.card_pos.mpr θ.nonempty

@[simp, grind =] theorem potentialTermCount_star (θ₁ θ₂ : TestPotentialIdx) :
    potentialTermCount (θ₁.star θ₂) = potentialTermCount θ₁ + potentialTermCount θ₂ := by
  simp [potentialTermCount_def]

private lemma multiset_mul_map_sum {ι : Type*} (c : ℝ) (m : Multiset ι) (f : ι → ℝ) :
    c * (m.map f).sum = (m.map fun a ↦ c * f a).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [mul_add, ih]

private lemma abs_multiset_sum_le {ι : Type*} (m : Multiset ι) (f : ι → ℝ) :
    |(m.map f).sum| ≤ (m.map fun a ↦ |f a|).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (abs_add_le _ _).trans (by linarith)

section
variable {X : Type*} [TopologicalSpace X]

/-- Nonnegative compound test sum $g(x, \alpha) = \sum_j v_{s_j}(x) w_{k_j, n_j}(\alpha)$. -/
def testPotentialG (v : SpatialTestSeq X) (σ : AgeExponentSeq) (θ : TestPotentialIdx)
    (x : X) (α : ℝ≥0) : ℝ :=
  (θ.terms.map fun p ↦ compoundTestG v σ p.1 p.2.1 p.2.2 x α).sum

/-- Definitional unfolding of `testPotentialG`. -/
theorem testPotentialG_def (v : SpatialTestSeq X) (σ : AgeExponentSeq) (θ : TestPotentialIdx)
    (x : X) (α : ℝ≥0) :
    testPotentialG v σ θ x α =
      (θ.terms.map fun p ↦ compoundTestG v σ p.1 p.2.1 p.2.2 x α).sum := by rfl

@[simp, grind =] theorem testPotentialG_star (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ₁ θ₂ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    testPotentialG v σ (θ₁.star θ₂) x α =
      testPotentialG v σ θ₁ x α + testPotentialG v σ θ₂ x α := by simp [testPotentialG_def]

/-- Single-particle test function $\theta(x, \alpha) = e^{-g(x, \alpha)} - 1 \in (-1, 0]$. -/
def testPotentialTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq) (θ : TestPotentialIdx)
    (x : X) (α : ℝ≥0) : ℝ := Real.exp (-testPotentialG v σ θ x α) - 1

/-- Definitional unfolding of `testPotentialTheta`. -/
theorem testPotentialTheta_def (v : SpatialTestSeq X) (σ : AgeExponentSeq) (θ : TestPotentialIdx)
    (x : X) (α : ℝ≥0) :
    testPotentialTheta v σ θ x α = Real.exp (-testPotentialG v σ θ x α) - 1 := by rfl

/-- Exponential identity $1 + \theta(x, \alpha) = e^{-g(x, \alpha)}$. -/
theorem one_add_testPotentialTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    1 + testPotentialTheta v σ θ x α = Real.exp (-testPotentialG v σ θ x α) := by
  rw [testPotentialTheta_def]; ring

/-- Multiplicative star identity $1 + (\theta_1 \ast \theta_2) = (1 + \theta_1)(1 + \theta_2)$. -/
theorem one_add_testPotentialTheta_star (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ₁ θ₂ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    1 + testPotentialTheta v σ (θ₁.star θ₂) x α =
      (1 + testPotentialTheta v σ θ₁ x α) * (1 + testPotentialTheta v σ θ₂ x α) := by
  rw [one_add_testPotentialTheta, one_add_testPotentialTheta, one_add_testPotentialTheta,
    testPotentialG_star, neg_add, Real.exp_add]

/-- Algebraic star identity $(\theta_1 \ast \theta_2) = \theta_1 + \theta_2 + \theta_1 \theta_2$. -/
theorem testPotentialTheta_star (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ₁ θ₂ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    testPotentialTheta v σ (θ₁.star θ₂) x α =
      testPotentialTheta v σ θ₁ x α + testPotentialTheta v σ θ₂ x α +
        testPotentialTheta v σ θ₁ x α * testPotentialTheta v σ θ₂ x α := by
  linarith [one_add_testPotentialTheta_star v σ θ₁ θ₂ x α]

/-- Nonnegativity of `testPotentialG`. -/
theorem testPotentialG_nonneg (v : SpatialTestSeq X) (σ : AgeExponentSeq) (θ : TestPotentialIdx)
    (x : X) (α : ℝ≥0) : 0 ≤ testPotentialG v σ θ x α := by
  rw [testPotentialG_def]; exact Multiset.sum_nonneg fun y hy ↦ by
    rcases Multiset.mem_map.mp hy with ⟨p, _, rfl⟩
    exact compoundTestG_nonneg v σ p.1 p.2.1 p.2.2 x α

/-- Strict upper bound `testPotentialG v σ θ x α < potentialTermCount θ`. -/
theorem testPotentialG_lt_potentialTermCount (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    testPotentialG v σ θ x α < (potentialTermCount θ : ℝ) := by
  rw [testPotentialG_def, potentialTermCount_def]
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero θ.nonempty
  obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem hp
  rw [hm']
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
  have htail : (m'.map fun q ↦ compoundTestG v σ q.1 q.2.1 q.2.2 x α).sum ≤ (m'.card : ℝ) :=
    (Multiset.sum_map_le_sum_map _ (fun _ ↦ (1 : ℝ)) fun q _ ↦
      (compoundTestG_lt_one v σ q.1 q.2.1 q.2.2 x α).le).trans_eq (by simp)
  linarith [compoundTestG_lt_one v σ p.1 p.2.1 p.2.2 x α]

/-- Upper bound `testPotentialG v σ θ x α ≤ potentialTermCount θ`. -/
theorem testPotentialG_le_potentialTermCount (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    testPotentialG v σ θ x α ≤ (potentialTermCount θ : ℝ) :=
  (testPotentialG_lt_potentialTermCount v σ θ x α).le

/-- Comparison with age zero: `testPotentialG v σ θ x α ≤ testPotentialG v σ θ x 0`. -/
theorem testPotentialG_le_zero (v : SpatialTestSeq X) (σ : AgeExponentSeq) (θ : TestPotentialIdx)
    (x : X) (α : ℝ≥0) : testPotentialG v σ θ x α ≤ testPotentialG v σ θ x 0 := by
  rw [testPotentialG_def, testPotentialG_def]
  exact Multiset.sum_map_le_sum_map _ _ fun p _ ↦ compoundTestG_le_zero v σ p.1 p.2.1 p.2.2 x α

/-- Uniform positive multiple lower bound against age zero. -/
theorem exp_mul_testPotentialG_zero_le (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    Real.exp (-σ.upper * (2 : ℝ) ^ ((2 : ℝ) / 3) / 3) * testPotentialG v σ θ x 0 ≤
      testPotentialG v σ θ x α := by
  rw [testPotentialG_def, testPotentialG_def, multiset_mul_map_sum]
  exact Multiset.sum_map_le_sum_map _ _ fun p _ ↦ by
    rw [compoundTestG_zero, compoundTestG_def, mul_comm _ (v p.1 x)]
    exact mul_le_mul_of_nonneg_left (markTestW_ge σ p.2.1 p.2.2 α) (v.seq_nonneg p.1 x)

/-- Nonpositivity of `testPotentialTheta`. -/
theorem testPotentialTheta_nonpos (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) : testPotentialTheta v σ θ x α ≤ 0 := by
  rw [testPotentialTheta_def]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (testPotentialG_nonneg v σ θ x α))]

/-- Strict lower bound `-1 < testPotentialTheta v σ θ x α`. -/
theorem neg_one_lt_testPotentialTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) : -1 < testPotentialTheta v σ θ x α := by
  rw [testPotentialTheta_def]; linarith [Real.exp_pos (-testPotentialG v σ θ x α)]

private lemma exists_isCompact_isClosed_support_G (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) :
    ∃ K : Set X, IsCompact K ∧ IsClosed K ∧ ∀ x ∉ K, ∀ α, testPotentialG v σ θ x α = 0 := by
  classical
  refine ⟨⋃ p ∈ θ.terms.toFinset, tsupport (v p.1),
    θ.terms.toFinset.isCompact_biUnion fun p _ ↦ v.hasCompactSupport_seq p.1,
    θ.terms.toFinset.finite_toSet.isClosed_biUnion fun p _ ↦ isClosed_tsupport _, fun x hx α ↦ ?_⟩
  rw [testPotentialG_def]; exact Multiset.sum_eq_zero fun y hy ↦ by
    rcases Multiset.mem_map.mp hy with ⟨p, hp, rfl⟩
    have hx_not : x ∉ tsupport (v p.1) := fun hmem ↦
      hx (Set.mem_iUnion₂.mpr ⟨p, Multiset.mem_toFinset.mpr hp, hmem⟩)
    rw [compoundTestG_def, image_eq_zero_of_notMem_tsupport hx_not, zero_mul]

/-- Compact spatial support of `testPotentialG` uniformly across all ages `α : ℝ≥0`. -/
theorem exists_isCompact_support_testPotentialG (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ∀ α, testPotentialG v σ θ x α = 0 := by
  obtain ⟨K, hK, _, hsupp⟩ := exists_isCompact_isClosed_support_G v σ θ
  exact ⟨K, hK, hsupp⟩

/-- Compact spatial support of `testPotentialTheta` uniformly across all ages `α : ℝ≥0`. -/
theorem exists_isCompact_support_testPotentialTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ∀ α, testPotentialTheta v σ θ x α = 0 := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG v σ θ
  exact ⟨K, hK, fun x hx α ↦ by
    rw [testPotentialTheta_def, hsupp x hx α, neg_zero, Real.exp_zero, sub_self]⟩

private lemma hasDerivWithinAt_multiset_testG (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (m : Multiset (ℕ+ × ℕ+ × ℕ+)) (x : X) (α : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ ↦ (m.map fun p ↦ compoundTestG v σ p.1 p.2.1 p.2.2 x (Real.toNNReal u)).sum)
      ((m.map fun p ↦ v p.1 x * ageDeriv (markTestW σ p.2.1 p.2.2) α).sum)
      (Set.Ici 0) (α : ℝ) := by
  induction m using Multiset.induction_on with
  | empty => simpa using hasDerivWithinAt_const (α : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)
  | cons p m ih =>
    have hw : HasDerivWithinAt (fun u : ℝ ↦ markTestW σ p.2.1 p.2.2 (Real.toNNReal u))
        (ageDeriv (markTestW σ p.2.1 p.2.2) α) (Set.Ici 0) (α : ℝ) := by
      rw [ageDeriv_def]
      exact ((isContAgeDiff_markTestW σ p.2.1 p.2.2).differentiableWithinAt α).hasDerivWithinAt
    convert (hw.const_mul (v p.1 x)).add ih using 1
    · ext u; simp [compoundTestG_def]
    · simp

/-- Right-differentiability of `testPotentialG v σ θ x` on `[0, ∞)`. -/
theorem hasDerivWithinAt_testPotentialG (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ testPotentialG v σ θ x (Real.toNNReal u))
      ((θ.terms.map fun p ↦ v p.1 x * ageDeriv (markTestW σ p.2.1 p.2.2) α).sum)
      (Set.Ici 0) (α : ℝ) := hasDerivWithinAt_multiset_testG v σ θ.terms x α

/-- Sum formula for `ageDeriv (testPotentialG v σ θ x)`. -/
theorem ageDeriv_testPotentialG (v : SpatialTestSeq X) (σ : AgeExponentSeq) (θ : TestPotentialIdx)
    (x : X) (α : ℝ≥0) :
    ageDeriv (testPotentialG v σ θ x) α =
      (θ.terms.map fun p ↦ v p.1 x * ageDeriv (markTestW σ p.2.1 p.2.2) α).sum := by
  rw [ageDeriv_def]
  exact (hasDerivWithinAt_testPotentialG v σ θ x α).derivWithin
    (uniqueDiffOn_Ici 0 (α : ℝ) α.coe_nonneg)

private lemma continuous_multiset_sum_on {Y : Type*} [TopologicalSpace Y]
    (m : Multiset (ℕ+ × ℕ+ × ℕ+)) (F : (ℕ+ × ℕ+ × ℕ+) → Y → ℝ) (hF : ∀ p, Continuous (F p)) :
    Continuous fun y : Y ↦ (m.map fun p ↦ F p y).sum := by
  induction m using Multiset.induction_on with
  | empty => simpa using continuous_const
  | cons p m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hF p).add ih

/-- Joint continuity of `testPotentialG` on `X × CompactAge`. -/
theorem continuous_testPotentialG_compactAge (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) :
    Continuous fun p : X × CompactAge ↦ testPotentialG v σ θ p.1 p.2.toNNReal :=
  continuous_multiset_sum_on θ.terms
    (fun q (p : X × CompactAge) ↦ compoundTestG v σ q.1 q.2.1 q.2.2 p.1 p.2.toNNReal) fun q ↦ by
      simp only [compoundTestG_def]
      exact ((v.continuous_seq q.1).comp continuous_fst).mul
        ((isContAgeDiff_markTestW σ q.2.1 q.2.2).continuous.comp continuous_snd)

/-- Joint continuity of `testPotentialTheta` on `X × CompactAge`. -/
theorem continuous_testPotentialTheta_compactAge (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) :
    Continuous fun p : X × CompactAge ↦ testPotentialTheta v σ θ p.1 p.2.toNNReal :=
  (Real.continuous_exp.comp (continuous_testPotentialG_compactAge v σ θ).neg).sub continuous_const

/-- Joint continuity of `ageDeriv (testPotentialG v σ θ ·)` on `X × CompactAge`. -/
theorem continuous_ageDeriv_testPotentialG_compactAge (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) :
    Continuous fun p : X × CompactAge ↦ ageDeriv (testPotentialG v σ θ p.1) p.2.toNNReal := by
  rw [show (fun p : X × CompactAge ↦ ageDeriv (testPotentialG v σ θ p.1) p.2.toNNReal) =
      fun p : X × CompactAge ↦
        (θ.terms.map fun q ↦ v q.1 p.1 * ageDeriv (markTestW σ q.2.1 q.2.2) p.2.toNNReal).sum from
    funext fun p ↦ ageDeriv_testPotentialG v σ θ p.1 p.2.toNNReal]
  exact continuous_multiset_sum_on θ.terms _ fun q ↦
    ((v.continuous_seq q.1).comp continuous_fst).mul
      ((isContAgeDiff_markTestW σ q.2.1 q.2.2).continuous_ageDeriv.comp continuous_snd)

/-- Continuous age differentiability of `testPotentialG v σ θ x` for each `x : X`. -/
theorem isContAgeDiff_testPotentialG (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) : IsContAgeDiff (testPotentialG v σ θ x) := by
  rw [isContAgeDiff_iff]
  exact ⟨(continuous_testPotentialG_compactAge v σ θ).comp (Continuous.prodMk_right x),
    fun α ↦ (hasDerivWithinAt_testPotentialG v σ θ x α).differentiableWithinAt,
    (continuous_ageDeriv_testPotentialG_compactAge v σ θ).comp (Continuous.prodMk_right x)⟩

/-- Right-differentiability of `testPotentialTheta v σ θ x` on `[0, ∞)`. -/
theorem hasDerivWithinAt_testPotentialTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ testPotentialTheta v σ θ x (Real.toNNReal u))
      (-ageDeriv (testPotentialG v σ θ x) α * Real.exp (-testPotentialG v σ θ x α))
      (Set.Ici 0) (α : ℝ) := by
  have hg : HasDerivWithinAt (fun u : ℝ ↦ testPotentialG v σ θ x (Real.toNNReal u))
      (ageDeriv (testPotentialG v σ θ x) α) (Set.Ici 0) (α : ℝ) := by
    rw [ageDeriv_testPotentialG]; exact hasDerivWithinAt_testPotentialG v σ θ x α
  convert hg.neg.exp.sub_const (1 : ℝ) using 1
  · ext u; simp [testPotentialTheta_def]
  · simp only [Pi.neg_apply, Real.toNNReal_coe]; ring

/-- Formula for `ageDeriv (testPotentialTheta v σ θ x)`. -/
theorem ageDeriv_testPotentialTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    ageDeriv (testPotentialTheta v σ θ x) α =
      -ageDeriv (testPotentialG v σ θ x) α * Real.exp (-testPotentialG v σ θ x α) := by
  rw [ageDeriv_def]
  exact (hasDerivWithinAt_testPotentialTheta v σ θ x α).derivWithin
    (uniqueDiffOn_Ici 0 (α : ℝ) α.coe_nonneg)

/-- Pointwise age-derivative bound on `testPotentialG`. -/
theorem abs_ageDeriv_testPotentialG_le (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    |ageDeriv (testPotentialG v σ θ x) α| ≤
      σ.upper * markTestUDerivConst * testPotentialG v σ θ x α := by
  rw [ageDeriv_testPotentialG, testPotentialG_def, multiset_mul_map_sum]
  refine (abs_multiset_sum_le θ.terms _).trans (Multiset.sum_map_le_sum_map _ _ fun p _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (v.seq_nonneg p.1 x), compoundTestG_def]
  have hn1 : 1 ≤ (p.2.2 : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_le_of_lt p.2.2.pos) (by norm_num)
  have hconst_nn : 0 ≤ σ.upper * markTestUDerivConst :=
    mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le
  have hw := (abs_ageDeriv_markTestW_le σ p.2.1 p.2.2 α).trans
    (mul_le_mul_of_nonneg_right (div_le_self hconst_nn hn1) (markTestW_pos σ p.2.1 p.2.2 α).le)
  exact (mul_le_mul_of_nonneg_left hw (v.seq_nonneg p.1 x)).trans_eq (by ring)

/-- Uniform age-derivative bound on `testPotentialG` in terms of `potentialTermCount θ`. -/
theorem abs_ageDeriv_testPotentialG_le_termCount (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    |ageDeriv (testPotentialG v σ θ x) α| ≤
      σ.upper * markTestUDerivConst * (potentialTermCount θ : ℝ) :=
  (abs_ageDeriv_testPotentialG_le v σ θ x α).trans
    (mul_le_mul_of_nonneg_left (testPotentialG_le_potentialTermCount v σ θ x α)
      (mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le))

/-- Compact spatial support of `x ↦ testPotentialG v σ θ x α` at any fixed age `α`. -/
theorem hasCompactSupport_testPotentialG (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (α : ℝ≥0) : HasCompactSupport fun x ↦ testPotentialG v σ θ x α := by
  obtain ⟨K, hK, hKc, hsupp⟩ := exists_isCompact_isClosed_support_G v σ θ
  exact hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx (hsupp x hxK α)) hKc)

/-- Compact spatial support of `x ↦ testPotentialTheta v σ θ x α` at any fixed age `α`. -/
theorem hasCompactSupport_testPotentialTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (α : ℝ≥0) :
    HasCompactSupport fun x ↦ testPotentialTheta v σ θ x α := by
  obtain ⟨K, hK, hKc, hsupp⟩ := exists_isCompact_isClosed_support_G v σ θ
  refine hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx ?_) hKc)
  dsimp only
  rw [testPotentialTheta_def, hsupp x hxK α, neg_zero, Real.exp_zero, sub_self]

/-- Integrability of `x ↦ testPotentialG v σ θ x α` under any locally finite Borel measure `χ`. -/
theorem integrable_testPotentialG [MeasurableSpace X] [OpensMeasurableSpace X] (χ : Measure X)
    [IsLocallyFiniteMeasure χ] (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (α : ℝ≥0) : Integrable (fun x ↦ testPotentialG v σ θ x α) χ :=
  ((continuous_testPotentialG_compactAge v σ θ).comp
    (Continuous.prodMk_left (CompactAge.ofNNReal α))).integrable_of_hasCompactSupport
    (hasCompactSupport_testPotentialG v σ θ α)

/-- Integrability of `x ↦ testPotentialTheta v σ θ x α` under a locally finite Borel measure. -/
theorem integrable_testPotentialTheta [MeasurableSpace X] [OpensMeasurableSpace X]
    (χ : Measure X) [IsLocallyFiniteMeasure χ] (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (α : ℝ≥0) : Integrable (fun x ↦ testPotentialTheta v σ θ x α) χ :=
  ((continuous_testPotentialTheta_compactAge v σ θ).comp
    (Continuous.prodMk_left (CompactAge.ofNNReal α))).integrable_of_hasCompactSupport
    (hasCompactSupport_testPotentialTheta v σ θ α)

/-- Integrability of `x ↦ |testPotentialTheta v σ θ x α|` under a locally finite Borel measure. -/
theorem integrable_abs_testPotentialTheta [MeasurableSpace X] [OpensMeasurableSpace X]
    (χ : Measure X) [IsLocallyFiniteMeasure χ] (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (α : ℝ≥0) : Integrable (fun x ↦ |testPotentialTheta v σ θ x α|) χ :=
  (integrable_testPotentialTheta χ v σ θ α).norm

/-- Identity $\int_X |\theta(x, \alpha)|\, \chi(dx) = \int_X (1 - e^{-g(x, \alpha)})\, \chi(dx)$.
-/
theorem integral_abs_testPotentialTheta_eq [MeasurableSpace X] (χ : Measure X)
    (v : SpatialTestSeq X) (σ : AgeExponentSeq) (θ : TestPotentialIdx) (α : ℝ≥0) :
    ∫ x, |testPotentialTheta v σ θ x α| ∂χ =
      ∫ x, (1 - Real.exp (-testPotentialG v σ θ x α)) ∂χ :=
  integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [abs_of_nonpos (testPotentialTheta_nonpos v σ θ x α), testPotentialTheta_def]
    ring)

private lemma one_sub_exp_neg_le_self {b : ℝ} : 1 - Real.exp (-b) ≤ b := by
  linarith [Real.add_one_le_exp (-b)]

/-- Arriving-measure bound $\int_X |\theta(x, \alpha)|\, \chi(dx) \le \int_X g(x, 0)\, \chi(dx)$.
-/
theorem integral_abs_testPotentialTheta_le [MeasurableSpace X] [OpensMeasurableSpace X]
    (χ : Measure X) [IsLocallyFiniteMeasure χ] (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (α : ℝ≥0) :
    ∫ x, |testPotentialTheta v σ θ x α| ∂χ ≤ ∫ x, testPotentialG v σ θ x 0 ∂χ :=
  integral_mono (integrable_abs_testPotentialTheta χ v σ θ α)
    (integrable_testPotentialG χ v σ θ 0) fun x ↦ by
      dsimp only
      rw [abs_of_nonpos (testPotentialTheta_nonpos v σ θ x α), testPotentialTheta_def, neg_sub]
      exact one_sub_exp_neg_le_self.trans (testPotentialG_le_zero v σ θ x α)

end

/-! ### Characteristics, transport PDE, and evolved potential estimates -/

/-- Cumulative departure hazard $M(x, \alpha) = \int_0^\alpha m(x, \beta)\, d\beta$. -/
def cumHazard {X : Type*} (m : X → ℝ≥0 → ℝ) (x : X) (α : ℝ≥0) : ℝ :=
  ∫ β in (0 : ℝ)..(α : ℝ), m x (Real.toNNReal β)

/-- Definitional unfolding of `cumHazard`. -/
theorem cumHazard_def {X : Type*} (m : X → ℝ≥0 → ℝ) (x : X) (α : ℝ≥0) :
    cumHazard m x α = ∫ β in (0 : ℝ)..(α : ℝ), m x (Real.toNNReal β) := by rfl

@[simp, grind =] theorem cumHazard_zero {X : Type*} (m : X → ℝ≥0 → ℝ) (x : X) :
    cumHazard m x 0 = 0 := by simp [cumHazard_def]

/-- Characteristic survival factor
$q_t(x, \alpha) = \exp(M(x, \alpha) - M(x, \alpha + t)) \in (0, 1]$. -/
def survivalFactor {X : Type*} (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (x : X) (α : ℝ≥0) : ℝ :=
  Real.exp (cumHazard m x α - cumHazard m x (α + t))

/-- Definitional unfolding of `survivalFactor`. -/
theorem survivalFactor_def {X : Type*} (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    survivalFactor m t x α = Real.exp (cumHazard m x α - cumHazard m x (α + t)) := by rfl

@[simp, grind =] theorem survivalFactor_zero {X : Type*} (m : X → ℝ≥0 → ℝ) (x : X) (α : ℝ≥0) :
    survivalFactor m 0 x α = 1 := by simp [survivalFactor_def]

@[simp, grind =] theorem survivalFactor_at_zero {X : Type*} (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (x : X) :
    survivalFactor m t x 0 = Real.exp (-cumHazard m x t) := by simp [survivalFactor_def]

/-- Strict positivity of `survivalFactor`. -/
theorem survivalFactor_pos {X : Type*} (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    0 < survivalFactor m t x α := Real.exp_pos _

/-- Cocycle multiplicativity $q_s(x, \alpha) q_t(x, \alpha + s) = q_{t+s}(x, \alpha)$. -/
theorem survivalFactor_add {X : Type*} (m : X → ℝ≥0 → ℝ) (t s : ℝ≥0) (x : X) (α : ℝ≥0) :
    survivalFactor m s x α * survivalFactor m t x (α + s) = survivalFactor m (t + s) x α := by
  rw [survivalFactor_def, survivalFactor_def, survivalFactor_def, ← Real.exp_add,
    show α + s + t = α + (t + s) by ac_rfl]
  congr 1; ring

section
variable {X : Type*} [TopologicalSpace X]

private lemma continuous_m_toNNReal {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) :
    Continuous (Function.uncurry fun (x : X) (β : ℝ) ↦ m x (Real.toNNReal β)) :=
  hm.continuous.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))

/-- Joint continuity of `cumHazard m` on `X × ℝ≥0` under `IsDepartureRate m`. -/
theorem continuous_cumHazard {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) :
    Continuous (Function.uncurry (cumHazard m)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : X × ℝ≥0 ↦ fun β : ℝ ↦ m p.1 (Real.toNNReal β))
    ((continuous_m_toNNReal hm).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    (NNReal.continuous_coe.comp continuous_snd)

private lemma cumHazard_sub_bounds {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (x : X)
    (α t : ℝ≥0) :
    0 ≤ cumHazard m x (α + t) - cumHazard m x α ∧
      cumHazard m x (α + t) - cumHazard m x α ≤ departureUpperBound hm * (t : ℝ) := by
  have hc : Continuous fun β : ℝ ↦ m x (Real.toNNReal β) :=
    (continuous_m_toNNReal hm).comp (Continuous.prodMk_right x)
  have hsub : cumHazard m x (α + t) - cumHazard m x α =
      ∫ β in (α : ℝ)..((α + t : ℝ≥0) : ℝ), m x (Real.toNNReal β) := by
    rw [cumHazard_def, cumHazard_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (α : ℝ))
        (hc.intervalIntegrable (α : ℝ) ((α + t : ℝ≥0) : ℝ))]
    ring
  rw [hsub]
  have hle : (α : ℝ) ≤ ((α + t : ℝ≥0) : ℝ) := by exact_mod_cast le_self_add
  refine ⟨intervalIntegral.integral_nonneg hle fun β _ ↦ hm.nonneg x (Real.toNNReal β), ?_⟩
  exact (intervalIntegral.integral_mono_on hle (hc.intervalIntegrable _ _)
    intervalIntegrable_const fun β _ ↦ le_departureUpperBound hm x (Real.toNNReal β)).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, NNReal.coe_add]; ring)

/-- Upper bound `survivalFactor m t x α ≤ 1` under `IsDepartureRate m`. -/
theorem survivalFactor_le_one {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) : survivalFactor m t x α ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith [(cumHazard_sub_bounds hm x α t).1])

/-- Exponential lower bound $\exp(-m_* t) \le q_t(x, \alpha)$ under `IsDepartureRate m`. -/
theorem exp_neg_mul_le_survivalFactor {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0)
    (x : X) (α : ℝ≥0) :
    Real.exp (-departureUpperBound hm * (t : ℝ)) ≤ survivalFactor m t x α :=
  Real.exp_le_exp.mpr (by linarith [(cumHazard_sub_bounds hm x α t).2])

/-- Uniform time-increment bound $|q_{t+s}(x, \alpha) - q_s(x, \alpha)| \le m_* t$. -/
theorem abs_survivalFactor_sub_le {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t s : ℝ≥0) (x : X)
    (α : ℝ≥0) :
    |survivalFactor m (t + s) x α - survivalFactor m s x α| ≤
      departureUpperBound hm * (t : ℝ) := by
  rw [← survivalFactor_add m t s x α,
    show survivalFactor m s x α * survivalFactor m t x (α + s) - survivalFactor m s x α =
      -(survivalFactor m s x α * (1 - survivalFactor m t x (α + s))) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (survivalFactor_pos m s x α).le
      (sub_nonneg.mpr (survivalFactor_le_one hm t x (α + s))))]
  have h1 : 1 - survivalFactor m t x (α + s) ≤
      cumHazard m x (α + s + t) - cumHazard m x (α + s) := by
    rw [survivalFactor_def, show cumHazard m x (α + s) - cumHazard m x (α + s + t) =
      -(cumHazard m x (α + s + t) - cumHazard m x (α + s)) by ring]
    exact one_sub_exp_neg_le_self
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (survivalFactor_le_one hm t x (α + s)))
    (survivalFactor_le_one hm s x α)).trans (h1.trans (cumHazard_sub_bounds hm x (α + s) t).2)

/-- Single-particle characteristic evolution
$\theta_t(x, \alpha) = \theta(x, \alpha + t) q_t(x, \alpha)$. -/
def evolvedTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) (α : ℝ≥0) : ℝ :=
  testPotentialTheta v σ θ x (α + t) * survivalFactor m t x α

/-- Definitional unfolding of `evolvedTheta`. -/
theorem evolvedTheta_def (v : SpatialTestSeq X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    evolvedTheta v σ m θ t x α =
      testPotentialTheta v σ θ x (α + t) * survivalFactor m t x α := by rfl

@[simp, grind =] theorem evolvedTheta_zero (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    evolvedTheta v σ m θ 0 x α = testPotentialTheta v σ θ x α := by simp [evolvedTheta_def]

/-- Characteristic semiflow identity $(\theta_t)_s = \theta_{t+s}$. -/
theorem evolvedTheta_add (v : SpatialTestSeq X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (θ : TestPotentialIdx) (t s : ℝ≥0) (x : X) (α : ℝ≥0) :
    testPotentialTheta v σ θ x (α + t + s) * survivalFactor m s x α *
      survivalFactor m t x (α + s) = evolvedTheta v σ m θ (t + s) x α := by
  rw [mul_assoc, survivalFactor_add, evolvedTheta_def, add_assoc]

/-- Semiflow composition written in terms of `evolvedTheta v σ m θ t`. -/
theorem evolvedTheta_flow (v : SpatialTestSeq X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (θ : TestPotentialIdx) (t s : ℝ≥0) (x : X) (α : ℝ≥0) :
    evolvedTheta v σ m θ t x (α + s) * survivalFactor m s x α =
      evolvedTheta v σ m θ (t + s) x α := by
  rw [evolvedTheta_def, show α + s + t = α + t + s by ac_rfl]
  linarith [evolvedTheta_add v σ m θ t s x α]

/-- Evaluation of `evolvedTheta` at age `0`. -/
theorem evolvedTheta_at_zero (v : SpatialTestSeq X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) :
    evolvedTheta v σ m θ t x 0 = testPotentialTheta v σ θ x t * Real.exp (-cumHazard m x t) := by
  simp [evolvedTheta_def]

/-- Hazard cancellation identity $\theta_s(x, \alpha) e^{-M(x, \alpha)} =
\theta_{\alpha + s}(x, 0)$ connecting arriving-particle integrals along characteristics. -/
theorem evolvedTheta_mul_exp_neg_cumHazard (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (θ : TestPotentialIdx) (s : ℝ≥0) (x : X) (α : ℝ≥0) :
    evolvedTheta v σ m θ s x α * Real.exp (-cumHazard m x α) =
      evolvedTheta v σ m θ (α + s) x 0 := by
  rw [evolvedTheta_def, survivalFactor_def, mul_assoc, ← Real.exp_add, evolvedTheta_at_zero]
  congr 2; ring

/-- Joint continuity of `(t, x, α) ↦ evolvedTheta v σ m θ t x α` on `ℝ≥0 × X × ℝ≥0`. -/
theorem continuous_evolvedTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (θ : TestPotentialIdx) :
    Continuous fun p : ℝ≥0 × X × ℝ≥0 ↦ evolvedTheta v σ m θ p.1 p.2.1 p.2.2 := by
  have hθ : Continuous fun p : ℝ≥0 × X × ℝ≥0 ↦ testPotentialTheta v σ θ p.2.1 (p.2.2 + p.1) :=
    (continuous_testPotentialTheta_compactAge v σ θ).comp
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_ofNNReal_compactAge.comp ((continuous_snd.comp continuous_snd).add
          continuous_fst)))
  have hM1 : Continuous fun p : ℝ≥0 × X × ℝ≥0 ↦ cumHazard m p.2.1 p.2.2 :=
    (continuous_cumHazard hm).comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd))
  have hM2 : Continuous fun p : ℝ≥0 × X × ℝ≥0 ↦ cumHazard m p.2.1 (p.2.2 + p.1) :=
    (continuous_cumHazard hm).comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).add continuous_fst))
  exact hθ.mul (Real.continuous_exp.comp (hM1.sub hM2))

/-- Uniform compact spatial support of `evolvedTheta` across all `t` and `α`. -/
theorem exists_isCompact_support_evolvedTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (θ : TestPotentialIdx) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ∀ t α, evolvedTheta v σ m θ t x α = 0 := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialTheta v σ θ
  exact ⟨K, hK, fun x hx t α ↦ by rw [evolvedTheta_def, hsupp x hx (α + t), zero_mul]⟩

/-- Integrability of `x ↦ evolvedTheta v σ m θ t x α` under a locally finite Borel measure. -/
theorem integrable_evolvedTheta [MeasurableSpace X] [OpensMeasurableSpace X] (χ : Measure X)
    [IsLocallyFiniteMeasure χ] (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (α : ℝ≥0) :
    Integrable (fun x ↦ evolvedTheta v σ m θ t x α) χ := by
  have hc : Continuous fun x : X ↦ evolvedTheta v σ m θ t x α :=
    (continuous_evolvedTheta v σ hm θ).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  obtain ⟨K, hK, hKc, hsupp⟩ := exists_isCompact_isClosed_support_G v σ θ
  refine hc.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx ?_) hKc))
  dsimp only
  rw [evolvedTheta_def, testPotentialTheta_def, hsupp x hxK (α + t), neg_zero, Real.exp_zero,
    sub_self, zero_mul]

private lemma hasDerivWithinAt_shifted_theta (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (a b : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ testPotentialTheta v σ θ x (a + Real.toNNReal u))
      (ageDeriv (testPotentialTheta v σ θ x) (a + b)) (Set.Ici 0) (b : ℝ) := by
  have hbase : HasDerivWithinAt (fun y : ℝ ↦ testPotentialTheta v σ θ x (Real.toNNReal y))
      (ageDeriv (testPotentialTheta v σ θ x) (a + b)) (Set.Ici 0) ((a : ℝ) + (b : ℝ)) := by
    rw [← NNReal.coe_add, ageDeriv_testPotentialTheta]
    exact hasDerivWithinAt_testPotentialTheta v σ θ x (a + b)
  have hshift : HasDerivWithinAt (fun u : ℝ ↦ (a : ℝ) + u) 1 (Set.Ici 0) (b : ℝ) := by
    convert (hasDerivWithinAt_id (b : ℝ) (Set.Ici (0 : ℝ))).const_add (a : ℝ) using 1
    ext u; simp
  have hmaps : Set.MapsTo (fun u : ℝ ↦ (a : ℝ) + u) (Set.Ici 0) (Set.Ici 0) :=
    fun u (hu : 0 ≤ u) ↦ add_nonneg a.coe_nonneg hu
  have hcomp := hbase.comp (b : ℝ) hshift hmaps
  rw [mul_one] at hcomp
  refine hcomp.congr (fun u (hu : 0 ≤ u) ↦ ?_) ?_
  · dsimp [Function.comp]; congr 1; apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal u hu,
      Real.coe_toNNReal ((a : ℝ) + u) (add_nonneg a.coe_nonneg hu)]
  · dsimp [Function.comp]; congr 1; apply NNReal.eq
    rw [NNReal.coe_add, Real.toNNReal_coe,
      Real.coe_toNNReal ((a : ℝ) + (b : ℝ)) (add_nonneg a.coe_nonneg b.coe_nonneg)]

private lemma hasDerivWithinAt_shifted_cumHazard {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (x : X) (a b : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ cumHazard m x (a + Real.toNNReal u))
      (m x (a + b)) (Set.Ici 0) (b : ℝ) := by
  have hc : Continuous fun r : ℝ ↦ m x (Real.toNNReal r) :=
    (continuous_m_toNNReal hm).comp (Continuous.prodMk_right x)
  have hftc : HasDerivAt (fun y : ℝ ↦ ∫ r in (0 : ℝ)..y, m x (Real.toNNReal r))
      (m x (Real.toNNReal ((a : ℝ) + (b : ℝ)))) ((a : ℝ) + (b : ℝ)) :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 _)
      (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt
  have hshift : HasDerivAt (fun u : ℝ ↦ (a : ℝ) + u) 1 (b : ℝ) := by
    convert (hasDerivAt_id (b : ℝ)).const_add (a : ℝ) using 1
    ext u; simp
  have hcomp := (hftc.comp (b : ℝ) hshift).hasDerivWithinAt (s := Set.Ici 0)
  have heq : Real.toNNReal ((a : ℝ) + (b : ℝ)) = a + b := by
    apply NNReal.eq; simp [NNReal.coe_add]
  rw [heq, mul_one] at hcomp
  refine hcomp.congr (fun u (hu : 0 ≤ u) ↦ ?_) ?_
  · simp [Function.comp, cumHazard_def, NNReal.coe_add, Real.coe_toNNReal u hu]
  · simp [Function.comp, cumHazard_def, NNReal.coe_add]

/-- Right-differentiability of `α' ↦ evolvedTheta v σ m θ t x α'` on `[0, ∞)`. -/
theorem hasDerivWithinAt_evolvedTheta_age (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ evolvedTheta v σ m θ t x (Real.toNNReal u))
      (ageDeriv (testPotentialTheta v σ θ x) (α + t) * survivalFactor m t x α +
        (m x α - m x (α + t)) * evolvedTheta v σ m θ t x α)
      (Set.Ici 0) (α : ℝ) := by
  have hθ : HasDerivWithinAt (fun u : ℝ ↦ testPotentialTheta v σ θ x (Real.toNNReal u + t))
      (ageDeriv (testPotentialTheta v σ θ x) (α + t)) (Set.Ici 0) (α : ℝ) := by
    simpa [add_comm] using hasDerivWithinAt_shifted_theta v σ θ x t α
  have hM0 : HasDerivWithinAt (fun u : ℝ ↦ cumHazard m x (Real.toNNReal u))
      (m x α) (Set.Ici 0) (α : ℝ) := by simpa using hasDerivWithinAt_shifted_cumHazard hm x 0 α
  have hMt : HasDerivWithinAt (fun u : ℝ ↦ cumHazard m x (Real.toNNReal u + t))
      (m x (α + t)) (Set.Ici 0) (α : ℝ) := by
    simpa [add_comm] using hasDerivWithinAt_shifted_cumHazard hm x t α
  convert hθ.mul (hM0.sub hMt).exp using 1
  · ext u; simp [evolvedTheta_def, survivalFactor_def]
  · simp only [Pi.sub_apply, Real.toNNReal_coe]
    rw [evolvedTheta_def, survivalFactor_def]; ring

/-- Closed-form age derivative of `evolvedTheta`. -/
theorem ageDeriv_evolvedTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    ageDeriv (evolvedTheta v σ m θ t x) α =
      ageDeriv (testPotentialTheta v σ θ x) (α + t) * survivalFactor m t x α +
        (m x α - m x (α + t)) * evolvedTheta v σ m θ t x α := by
  rw [ageDeriv_def]
  exact (hasDerivWithinAt_evolvedTheta_age v σ hm θ t x α).derivWithin
    (uniqueDiffOn_Ici 0 (α : ℝ) α.coe_nonneg)

/-- Right-differentiability of `t ↦ evolvedTheta v σ m θ t x α` on `[0, ∞)` with transport-PDE
derivative. -/
theorem hasDerivWithinAt_evolvedTheta_time (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ evolvedTheta v σ m θ (Real.toNNReal u) x α)
      (ageDeriv (evolvedTheta v σ m θ t x) α - m x α * evolvedTheta v σ m θ t x α)
      (Set.Ici 0) (t : ℝ) := by
  have hθ := hasDerivWithinAt_shifted_theta v σ θ x α t
  have hsub := (hasDerivWithinAt_const (t : ℝ) (Set.Ici (0 : ℝ)) (cumHazard m x α)).sub
    (hasDerivWithinAt_shifted_cumHazard hm x α t)
  convert hθ.mul hsub.exp using 1
  · ext u; simp [evolvedTheta_def, survivalFactor_def]
  · simp only [Pi.sub_apply, Real.toNNReal_coe]
    rw [ageDeriv_evolvedTheta v σ hm θ t x α, evolvedTheta_def, survivalFactor_def]; ring

/-- Characteristic transport PDE $\partial_t \theta_t(x, \alpha) =
\partial_\alpha \theta_t(x, \alpha) - m(x, \alpha) \theta_t(x, \alpha)$. -/
theorem derivWithin_evolvedTheta_time (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) :
    derivWithin (fun u : ℝ ↦ evolvedTheta v σ m θ (Real.toNNReal u) x α) (Set.Ici 0) (t : ℝ) =
      ageDeriv (evolvedTheta v σ m θ t x) α - m x α * evolvedTheta v σ m θ t x α :=
  (hasDerivWithinAt_evolvedTheta_time v σ hm θ t x α).derivWithin
    (uniqueDiffOn_Ici 0 (t : ℝ) t.coe_nonneg)

/-- Nonpositivity of `evolvedTheta`. -/
theorem evolvedTheta_nonpos (v : SpatialTestSeq X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    evolvedTheta v σ m θ t x α ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (testPotentialTheta_nonpos v σ θ x (α + t))
    (survivalFactor_pos m t x α).le

/-- Uniform positive lower bound `exp (-J_θ) ≤ 1 + evolvedTheta v σ m θ t x α`. -/
theorem exp_neg_termCount_le_one_add_evolvedTheta (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) : Real.exp (-(potentialTermCount θ : ℝ)) ≤ 1 + evolvedTheta v σ m θ t x α := by
  have hg := Real.exp_le_exp.mpr
    (neg_le_neg (testPotentialG_le_potentialTermCount v σ θ x (α + t)))
  have h1 : 1 + evolvedTheta v σ m θ t x α =
      1 - (1 - Real.exp (-testPotentialG v σ θ x (α + t))) * survivalFactor m t x α := by
    rw [evolvedTheta_def, testPotentialTheta_def]; ring
  have hnn : 0 ≤ 1 - Real.exp (-testPotentialG v σ θ x (α + t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (testPotentialG_nonneg v σ θ x (α + t))))
  linarith [mul_le_of_le_one_right hnn (survivalFactor_le_one hm t x α)]

/-- Strict positivity `0 < 1 + evolvedTheta v σ m θ t x α`. -/
theorem one_add_evolvedTheta_pos (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    0 < 1 + evolvedTheta v σ m θ t x α :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_termCount_le_one_add_evolvedTheta v σ hm θ t x α)

/-- Evolved logarithmic potential $g_t(x, \alpha) = -\log(1 + \theta_t(x, \alpha))$. -/
def evolvedPotential (v : SpatialTestSeq X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) (α : ℝ≥0) : ℝ :=
  -Real.log (1 + evolvedTheta v σ m θ t x α)

/-- Definitional unfolding of `evolvedPotential`. -/
theorem evolvedPotential_def (v : SpatialTestSeq X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    evolvedPotential v σ m θ t x α = -Real.log (1 + evolvedTheta v σ m θ t x α) := by rfl

@[simp, grind =] theorem evolvedPotential_zero (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    evolvedPotential v σ m θ 0 x α = testPotentialG v σ θ x α := by
  rw [evolvedPotential_def, evolvedTheta_zero, one_add_testPotentialTheta, Real.log_exp, neg_neg]

/-- Exponential recovery `exp (-evolvedPotential v σ m θ t x α) = 1 + evolvedTheta v σ m θ t x α`.
-/
theorem exp_neg_evolvedPotential (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    Real.exp (-evolvedPotential v σ m θ t x α) = 1 + evolvedTheta v σ m θ t x α := by
  rw [evolvedPotential_def, neg_neg, Real.exp_log (one_add_evolvedTheta_pos v σ hm θ t x α)]

/-- Nonnegativity of `evolvedPotential`. -/
theorem evolvedPotential_nonneg (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    0 ≤ evolvedPotential v σ m θ t x α :=
  neg_nonneg.mpr (Real.log_nonpos (one_add_evolvedTheta_pos v σ hm θ t x α).le
    (by linarith [evolvedTheta_nonpos v σ m θ t x α]))

/-- Uniform upper bound `evolvedPotential v σ m θ t x α ≤ potentialTermCount θ`. -/
theorem evolvedPotential_le_potentialTermCount (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) : evolvedPotential v σ m θ t x α ≤ (potentialTermCount θ : ℝ) := by
  have hlog := Real.log_le_log (Real.exp_pos _)
    (exp_neg_termCount_le_one_add_evolvedTheta v σ hm θ t x α)
  rw [Real.log_exp] at hlog; rw [evolvedPotential_def]; linarith

/-- Characteristic identity $1 - e^{-g_t(x, \alpha)} = q_t(x, \alpha)(1 - e^{-g(x, \alpha + t)})$.
-/
theorem one_sub_exp_neg_evolvedPotential (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) :
    1 - Real.exp (-evolvedPotential v σ m θ t x α) =
      survivalFactor m t x α * (1 - Real.exp (-testPotentialG v σ θ x (α + t))) := by
  rw [exp_neg_evolvedPotential v σ hm θ t x α, evolvedTheta_def, testPotentialTheta_def]; ring

/-- Pointwise dominance $g_t(x, \alpha) \le g(x, \alpha + t)$. -/
theorem evolvedPotential_le_testPotentialG (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) : evolvedPotential v σ m θ t x α ≤ testPotentialG v σ θ x (α + t) := by
  have hnn : 0 ≤ 1 - Real.exp (-testPotentialG v σ θ x (α + t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (testPotentialG_nonneg v σ θ x (α + t))))
  have hle : 1 - Real.exp (-evolvedPotential v σ m θ t x α) ≤
      1 - Real.exp (-testPotentialG v σ θ x (α + t)) := by
    rw [one_sub_exp_neg_evolvedPotential v σ hm θ t x α]
    exact mul_le_of_le_one_left hnn (survivalFactor_le_one hm t x α)
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp (by linarith))

/-- Dominance against age zero: $g_t(x, \alpha) \le g(x, 0)$. -/
theorem evolvedPotential_le_testPotentialG_zero (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) : evolvedPotential v σ m θ t x α ≤ testPotentialG v σ θ x 0 :=
  (evolvedPotential_le_testPotentialG v σ hm θ t x α).trans (testPotentialG_le_zero v σ θ x _)

private lemma exp_sub_one_mul_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (Real.exp a - 1) * b ≤ (Real.exp b - 1) * a := by
  let φ : ℝ → ℝ := fun x ↦ (Real.exp x - 1) * a - (Real.exp a - 1) * x
  have hderiv : ∀ x : ℝ, HasDerivAt φ (a * Real.exp x - (Real.exp a - 1)) x := fun x ↦ by
    convert (((Real.hasDerivAt_exp x).sub_const 1).mul_const a).sub
      ((hasDerivAt_id x).const_mul (Real.exp a - 1)) using 1
    · ext y; simp [φ]
    · ring
  have hmono : MonotoneOn φ (Set.Ici a) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
      (continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt).continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ by
        have hx' : a ≤ x := interior_subset hx
        have hea : Real.exp a - 1 ≤ a * Real.exp a := by
          have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
          rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
        linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx') ha]
  have hφ : φ a ≤ φ b := hmono (le_refl a) hab hab
  dsimp [φ] at hφ; linarith

/-- Convexity inequality $q_t(x, \alpha) g(x, \alpha + t) e^{-g(x, \alpha + t)} \le
g_t(x, \alpha) e^{-g_t(x, \alpha)}$. -/
theorem survivalFactor_mul_testPotentialG_exp_le (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) :
    survivalFactor m t x α * testPotentialG v σ θ x (α + t) *
      Real.exp (-testPotentialG v σ θ x (α + t)) ≤
        evolvedPotential v σ m θ t x α * Real.exp (-evolvedPotential v σ m θ t x α) := by
  set a := evolvedPotential v σ m θ t x α
  set b := testPotentialG v σ θ x (α + t)
  have ha : 0 ≤ a := evolvedPotential_nonneg v σ hm θ t x α
  have hab : a ≤ b := evolvedPotential_le_testPotentialG v σ hm θ t x α
  rcases eq_or_lt_of_le (ha.trans hab) with hb0 | hb_pos
  · simp [← hb0, le_antisymm (hab.trans hb0.symm.le) ha]
  · have hden_pos : 0 < 1 - Real.exp (-b) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb_pos))
    have hmul := mul_le_mul_of_nonneg_right (exp_sub_one_mul_le ha hab)
      (mul_pos (Real.exp_pos (-a)) (Real.exp_pos (-b))).le
    have hea : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have heb : Real.exp b * Real.exp (-b) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hL : ((Real.exp a - 1) * b) * (Real.exp (-a) * Real.exp (-b)) =
        (1 - Real.exp (-a)) * (b * Real.exp (-b)) := by
      linear_combination b * Real.exp (-b) * hea
    have hR : ((Real.exp b - 1) * a) * (Real.exp (-a) * Real.exp (-b)) =
        (1 - Real.exp (-b)) * (a * Real.exp (-a)) := by
      linear_combination a * Real.exp (-a) * heb
    rw [hL, hR, one_sub_exp_neg_evolvedPotential v σ hm θ t x α] at hmul
    exact le_of_mul_le_mul_left (by linarith) hden_pos

/-- Right-differentiability of `evolvedPotential v σ m θ t x` on `[0, ∞)`. -/
theorem hasDerivWithinAt_evolvedPotential_age (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ evolvedPotential v σ m θ t x (Real.toNNReal u))
      (-ageDeriv (evolvedTheta v σ m θ t x) α / (1 + evolvedTheta v σ m θ t x α))
      (Set.Ici 0) (α : ℝ) := by
  have h1 : HasDerivWithinAt (fun u : ℝ ↦ 1 + evolvedTheta v σ m θ t x (Real.toNNReal u))
      (ageDeriv (evolvedTheta v σ m θ t x) α) (Set.Ici 0) (α : ℝ) := by
    rw [ageDeriv_evolvedTheta v σ hm θ t x α]
    exact (hasDerivWithinAt_evolvedTheta_age v σ hm θ t x α).const_add 1
  have hne : 1 + evolvedTheta v σ m θ t x (Real.toNNReal (α : ℝ)) ≠ 0 := by
    simpa [Real.toNNReal_coe] using (one_add_evolvedTheta_pos v σ hm θ t x α).ne'
  convert (h1.log hne).neg using 1
  · ext u; simp [evolvedPotential_def]
  · simp [Real.toNNReal_coe, neg_div]

/-- Formula for `ageDeriv (evolvedPotential v σ m θ t x)`. -/
theorem ageDeriv_evolvedPotential (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    ageDeriv (evolvedPotential v σ m θ t x) α =
      -ageDeriv (evolvedTheta v σ m θ t x) α / (1 + evolvedTheta v σ m θ t x α) := by
  rw [ageDeriv_def]
  exact (hasDerivWithinAt_evolvedPotential_age v σ hm θ t x α).derivWithin
    (uniqueDiffOn_Ici 0 (α : ℝ) α.coe_nonneg)

/-- Uniform age-derivative estimate
$|g'_t(x, \alpha)| \le g_t(x, \alpha) e^{J_\theta} (\bar{\sigma} c + 2 m_*)$. -/
theorem abs_ageDeriv_evolvedPotential_le (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) :
    |ageDeriv (evolvedPotential v σ m θ t x) α| ≤
      evolvedPotential v σ m θ t x α * Real.exp (potentialTermCount θ) *
        (σ.upper * markTestUDerivConst + 2 * departureUpperBound hm) := by
  set gt := evolvedPotential v σ m θ t x α
  set g := testPotentialG v σ θ x (α + t)
  set q := survivalFactor m t x α
  have hgt_nn : 0 ≤ gt := evolvedPotential_nonneg v σ hm θ t x α
  have hgt_le : gt ≤ (potentialTermCount θ : ℝ) :=
    evolvedPotential_le_potentialTermCount v σ hm θ t x α
  have hexp_gt_inv : Real.exp gt * Real.exp (-gt) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hformula : ageDeriv (evolvedPotential v σ m θ t x) α =
      q * ageDeriv (testPotentialG v σ θ x) (α + t) * Real.exp (-g) * Real.exp gt +
        (m x α - m x (α + t)) * (Real.exp gt - 1) := by
    have hθ : evolvedTheta v σ m θ t x α = Real.exp (-gt) - 1 := by
      linarith [exp_neg_evolvedPotential v σ hm θ t x α]
    rw [ageDeriv_evolvedPotential v σ hm θ t x α, ageDeriv_evolvedTheta v σ hm θ t x α,
      ageDeriv_testPotentialTheta v σ θ x (α + t), ← exp_neg_evolvedPotential v σ hm θ t x α,
      hθ, Real.exp_neg gt]
    field_simp [(Real.exp_pos gt).ne']
    ring
  rw [hformula]
  have hterm1 : |q * ageDeriv (testPotentialG v σ θ x) (α + t) * Real.exp (-g) * Real.exp gt| ≤
      (σ.upper * markTestUDerivConst) * (gt * Real.exp (potentialTermCount θ)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (survivalFactor_pos m t x α),
      abs_of_pos (Real.exp_pos (-g)), abs_of_pos (Real.exp_pos gt)]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_ageDeriv_testPotentialG_le v σ θ x (α + t))
        (survivalFactor_pos m t x α).le) (mul_pos (Real.exp_pos (-g)) (Real.exp_pos gt)).le
    have h2 : (q * g * Real.exp (-g)) * Real.exp gt ≤ gt := by
      have hc := mul_le_mul_of_nonneg_right
        (survivalFactor_mul_testPotentialG_exp_le v σ hm θ t x α) (Real.exp_pos gt).le
      linear_combination hc + gt * hexp_gt_inv
    have h3 : q * |ageDeriv (testPotentialG v σ θ x) (α + t)| * Real.exp (-g) * Real.exp gt ≤
        (σ.upper * markTestUDerivConst) * gt := by
      have hsc : 0 ≤ σ.upper * markTestUDerivConst :=
        mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le
      have h2' := mul_le_mul_of_nonneg_left h2 hsc
      linarith [show q * (σ.upper * markTestUDerivConst * g) * (Real.exp (-g) * Real.exp gt) =
        (σ.upper * markTestUDerivConst) * ((q * g * Real.exp (-g)) * Real.exp gt) by ring]
    exact h3.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hgt_nn (Real.one_le_exp (Nat.cast_nonneg _)))
      (mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le))
  have hterm2 : |(m x α - m x (α + t)) * (Real.exp gt - 1)| ≤
      (2 * departureUpperBound hm) * (gt * Real.exp (potentialTermCount θ)) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hgt_nn))]
    have hm_diff : |m x α - m x (α + t)| ≤ 2 * departureUpperBound hm := by
      have hsub := abs_sub (m x α) (m x (α + t))
      rw [abs_of_nonneg (hm.nonneg x α), abs_of_nonneg (hm.nonneg x (α + t))] at hsub
      linarith [le_departureUpperBound hm x α, le_departureUpperBound hm x (α + t)]
    have hexp_sub : Real.exp gt - 1 ≤ gt * Real.exp (potentialTermCount θ) := by
      have hid : Real.exp gt - 1 = Real.exp gt * (1 - Real.exp (-gt)) := by
        linear_combination hexp_gt_inv
      rw [hid]
      exact (mul_le_mul (Real.exp_le_exp.mpr hgt_le) one_sub_exp_neg_le_self
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hgt_nn)))
        (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    exact mul_le_mul hm_diff hexp_sub (sub_nonneg.mpr (Real.one_le_exp hgt_nn))
      (mul_pos zero_lt_two (departureUpperBound_pos hm)).le
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma sub_half_sq_le_one_sub_exp_neg {b : ℝ} (hb : 0 ≤ b) :
    b - b ^ 2 / 2 ≤ 1 - Real.exp (-b) := by
  let ψ : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt ψ (-1 + x + Real.exp (-x)) x := fun x ↦ by
    have h1 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)
    have h2 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
    convert h1.sub h2 using 1
    · ext y; simp [ψ]
    · ring
  have hmono : MonotoneOn ψ (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt).continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x _ ↦ by linarith [Real.add_one_le_exp (-x)]
  have hψ : ψ 0 ≤ ψ b := hmono (le_refl 0) hb hb
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  linarith [show ψ b = 1 - b + b ^ 2 / 2 - Real.exp (-b) from rfl]

/-- Lower bound $e^{-m_* t} (\bar{c} / (2 J_\theta)) g(x, 0) \le g_t(x, \alpha)$ along
characteristics. -/
theorem evolvedPotential_ge_zero_mul (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) :
    Real.exp (-departureUpperBound hm * (t : ℝ)) *
      (Real.exp (-σ.upper * (2 : ℝ) ^ ((2 : ℝ) / 3) / 3) / (2 * (potentialTermCount θ : ℝ))) *
        testPotentialG v σ θ x 0 ≤
      evolvedPotential v σ m θ t x α := by
  let cBar : ℝ := Real.exp (-σ.upper * (2 : ℝ) ^ ((2 : ℝ) / 3) / 3)
  let J : ℝ := (potentialTermCount θ : ℝ)
  have hJ_ge1 : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr (potentialTermCount_pos θ)
  have hJ_pos : 0 < J := lt_of_lt_of_le zero_lt_one hJ_ge1
  have hcBar_pos : 0 < cBar := Real.exp_pos _
  have hcBar_le1 : cBar ≤ 1 := Real.exp_le_one_iff.mpr (by
    linarith [div_pos (mul_pos (upper_pos σ) (Real.rpow_pos_of_pos zero_lt_two
      ((2 : ℝ) / 3))) (by norm_num : (0 : ℝ) < 3)])
  set g0 := testPotentialG v σ θ x 0
  have hg0_nn : 0 ≤ g0 := testPotentialG_nonneg v σ θ x 0
  let b : ℝ := cBar * g0 / J
  have hb_nn : 0 ≤ b := div_nonneg (mul_nonneg hcBar_pos.le hg0_nn) hJ_pos.le
  have hb_le1 : b ≤ 1 := (div_le_one hJ_pos).mpr
    ((mul_le_of_le_one_left hg0_nn hcBar_le1).trans
      (testPotentialG_le_potentialTermCount v σ θ x 0))
  have hb_le_g : b ≤ testPotentialG v σ θ x (α + t) :=
    (div_le_self (mul_nonneg hcBar_pos.le hg0_nn) hJ_ge1).trans
      (exp_mul_testPotentialG_zero_le v σ θ x (α + t))
  have hquad : b / 2 ≤ 1 - Real.exp (-testPotentialG v σ θ x (α + t)) :=
    (show b / 2 ≤ b - b ^ 2 / 2 by nlinarith).trans
      ((sub_half_sq_le_one_sub_exp_neg hb_nn).trans
        (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hb_le_g)) 1))
  calc Real.exp (-departureUpperBound hm * (t : ℝ)) * (cBar / (2 * J)) * g0
      = Real.exp (-departureUpperBound hm * (t : ℝ)) * (b / 2) := by dsimp [b]; ring
    _ ≤ survivalFactor m t x α * (1 - Real.exp (-testPotentialG v σ θ x (α + t))) :=
        mul_le_mul (exp_neg_mul_le_survivalFactor hm t x α) hquad
          (div_nonneg hb_nn zero_le_two) (survivalFactor_pos m t x α).le
    _ = 1 - Real.exp (-evolvedPotential v σ m θ t x α) :=
        (one_sub_exp_neg_evolvedPotential v σ hm θ t x α).symm
    _ ≤ evolvedPotential v σ m θ t x α := one_sub_exp_neg_le_self

private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hle : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle))),
    abs_of_nonpos (sub_nonpos.mpr hle), neg_sub,
    show Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))).trans one_sub_exp_neg_le_self

private lemma abs_testPotentialG_sub_le (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α β : ℝ≥0) :
    |testPotentialG v σ θ x α - testPotentialG v σ θ x β| ≤
      σ.upper * markTestUDerivConst * |(α : ℝ) - (β : ℝ)| * testPotentialG v σ θ x 0 := by
  have hw_lip : ∀ k n : ℕ+, |markTestW σ k n α - markTestW σ k n β| ≤
      σ.upper * markTestUDerivConst * |(α : ℝ) - (β : ℝ)| := fun k n ↦ by
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun r : ℝ ↦ markTestW σ k n (Real.toNNReal r))
          (ageDeriv (markTestW σ k n) (Real.toNNReal u)) (Set.Ici 0) u := fun u (hu : 0 ≤ u) ↦ by
      have h := ((isContAgeDiff_markTestW σ k n).differentiableWithinAt
        (Real.toNNReal u)).hasDerivWithinAt
      rw [ageDeriv_def]; convert h using 1; exact (Real.coe_toNNReal u hu).symm
    have hbound : ∀ u ∈ Set.Ici (0 : ℝ),
        ‖ageDeriv (markTestW σ k n) (Real.toNNReal u)‖ ≤ σ.upper * markTestUDerivConst := by
      intro u _; rw [Real.norm_eq_abs]
      have hn1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by exact_mod_cast Nat.succ_le_of_lt n.pos) (by norm_num)
      have hsc : 0 ≤ σ.upper * markTestUDerivConst :=
        mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le
      exact (abs_ageDeriv_markTestW_le σ k n _).trans
        ((mul_le_of_le_one_right (div_nonneg hsc (by positivity))
          (markTestW_le_one σ k n _)).trans (div_le_self hsc hn1))
    simpa [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
        β.coe_nonneg α.coe_nonneg
  rw [testPotentialG_def, testPotentialG_def, ← Multiset.sum_map_sub, testPotentialG_def,
    multiset_mul_map_sum]
  refine (abs_multiset_sum_le θ.terms _).trans (Multiset.sum_map_le_sum_map _ _ fun p _ ↦ ?_)
  rw [compoundTestG_def, compoundTestG_def, compoundTestG_zero, ← mul_sub, abs_mul,
    abs_of_nonneg (v.seq_nonneg p.1 x)]
  exact (mul_le_mul_of_nonneg_left (hw_lip p.2.1 p.2.2) (v.seq_nonneg p.1 x)).trans_eq (by ring)

/-- Uniform time-increment bound on `evolvedTheta` controlled by `testPotentialG v σ θ x 0`. -/
theorem abs_evolvedTheta_sub_le (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t s : ℝ≥0) (x : X) (α : ℝ≥0) :
    |evolvedTheta v σ m θ (t + s) x α - evolvedTheta v σ m θ s x α| ≤
      (departureUpperBound hm + σ.upper * markTestUDerivConst) * (t : ℝ) *
        testPotentialG v σ θ x 0 := by
  have hsplit : evolvedTheta v σ m θ (t + s) x α - evolvedTheta v σ m θ s x α =
      testPotentialTheta v σ θ x (α + (t + s)) *
        (survivalFactor m (t + s) x α - survivalFactor m s x α) +
      (testPotentialTheta v σ θ x (α + (t + s)) - testPotentialTheta v σ θ x (α + s)) *
        survivalFactor m s x α := by rw [evolvedTheta_def, evolvedTheta_def]; ring
  rw [hsplit]
  have hθ_le : |testPotentialTheta v σ θ x (α + (t + s))| ≤ testPotentialG v σ θ x 0 := by
    rw [abs_of_nonpos (testPotentialTheta_nonpos v σ θ x _), testPotentialTheta_def, neg_sub]
    exact one_sub_exp_neg_le_self.trans (testPotentialG_le_zero v σ θ x _)
  have h1 : |testPotentialTheta v σ θ x (α + (t + s)) *
      (survivalFactor m (t + s) x α - survivalFactor m s x α)| ≤
        departureUpperBound hm * (t : ℝ) * testPotentialG v σ θ x 0 := by
    rw [abs_mul]
    exact (mul_le_mul hθ_le (abs_survivalFactor_sub_le hm t s x α) (abs_nonneg _)
      (testPotentialG_nonneg v σ θ x 0)).trans_eq (by ring)
  have hdiff_age : |((α + (t + s) : ℝ≥0) : ℝ) - ((α + s : ℝ≥0) : ℝ)| = (t : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add,
      show (α : ℝ) + ((t : ℝ) + (s : ℝ)) - ((α : ℝ) + (s : ℝ)) = (t : ℝ) by ring,
      abs_of_nonneg t.coe_nonneg]
  have h2 : |(testPotentialTheta v σ θ x (α + (t + s)) - testPotentialTheta v σ θ x (α + s)) *
      survivalFactor m s x α| ≤
        σ.upper * markTestUDerivConst * (t : ℝ) * testPotentialG v σ θ x 0 := by
    rw [abs_mul, abs_of_pos (survivalFactor_pos m s x α)]
    have hθ_diff : |testPotentialTheta v σ θ x (α + (t + s)) -
        testPotentialTheta v σ θ x (α + s)| ≤
          |testPotentialG v σ θ x (α + (t + s)) - testPotentialG v σ θ x (α + s)| := by
      rw [testPotentialTheta_def, testPotentialTheta_def, sub_sub_sub_cancel_right]
      exact abs_exp_neg_sub_le (testPotentialG_nonneg v σ θ x _) (testPotentialG_nonneg v σ θ x _)
    have hg_diff := abs_testPotentialG_sub_le v σ θ x (α + (t + s)) (α + s)
    rw [hdiff_age] at hg_diff
    exact (mul_le_of_le_one_right (abs_nonneg _) (survivalFactor_le_one hm s x α)).trans
      (hθ_diff.trans hg_diff)
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Time-increment bound on `evolvedPotential` controlled by `testPotentialG v σ θ x 0`. -/
theorem abs_evolvedPotential_sub_le (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t s : ℝ≥0) (x : X) (α : ℝ≥0) :
    |evolvedPotential v σ m θ (t + s) x α - evolvedPotential v σ m θ s x α| ≤
      Real.exp (potentialTermCount θ) *
        (departureUpperBound hm + σ.upper * markTestUDerivConst) * (t : ℝ) *
          testPotentialG v σ θ x 0 := by
  have hlog_lip : ∀ {y₁ y₂ : ℝ}, Real.exp (-(potentialTermCount θ : ℝ)) ≤ y₁ →
      Real.exp (-(potentialTermCount θ : ℝ)) ≤ y₂ →
        |(-Real.log y₁) - (-Real.log y₂)| ≤ Real.exp (potentialTermCount θ) * |y₁ - y₂| := by
    intro y₁ y₂ hy₁ hy₂
    wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
    · rw [abs_sub_comm, abs_sub_comm y₁ y₂]; exact this hy₂ hy₁ (le_of_not_ge hle)
    have hy₁_pos : 0 < y₁ := lt_of_lt_of_le (Real.exp_pos _) hy₁
    have hy₂_pos : 0 < y₂ := lt_of_lt_of_le hy₁_pos hle
    rw [show (-Real.log y₁) - (-Real.log y₂) = Real.log (y₂ / y₁) by
      rw [Real.log_div hy₂_pos.ne' hy₁_pos.ne']; ring,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hy₁_pos).mpr hle)),
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hexp := Real.add_one_le_exp ((y₂ - y₁) / y₁)
    rw [show (y₂ - y₁) / y₁ + 1 = y₂ / y₁ by field_simp [hy₁_pos.ne']; ring] at hexp
    calc Real.log (y₂ / y₁)
        ≤ (y₂ - y₁) / y₁ := (Real.log_le_log (div_pos hy₂_pos hy₁_pos) hexp).trans_eq
          (Real.log_exp _)
      _ ≤ (y₂ - y₁) / Real.exp (-(potentialTermCount θ : ℝ)) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hle) (Real.exp_pos _) hy₁
      _ = Real.exp (potentialTermCount θ) * (y₂ - y₁) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
  have h1 := hlog_lip (exp_neg_termCount_le_one_add_evolvedTheta v σ hm θ (t + s) x α)
    (exp_neg_termCount_le_one_add_evolvedTheta v σ hm θ s x α)
  simp only [← evolvedPotential_def, add_sub_add_left_eq_sub] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left (abs_evolvedTheta_sub_le v σ hm θ t s x α)
    (Real.exp_pos _).le).trans_eq (by ring))

/-- Uniform vanishing modulus for the difference of age derivatives
$|\theta'_{t+s}(x, \alpha) - \theta'_s(x, \alpha)| \le \omega(t) g(x, 0)$ as $t \to 0$. -/
theorem exists_tendsto_zero_ageDeriv_evolvedTheta_sub_le (v : SpatialTestSeq X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx)
    (s : ℝ≥0) :
    ∃ ω : ℝ≥0 → ℝ, Filter.Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ (t : ℝ≥0) (x : X) (α : ℝ≥0),
        |ageDeriv (evolvedTheta v σ m θ (t + s) x) α - ageDeriv (evolvedTheta v σ m θ s x) α| ≤
          ω t * testPotentialG v σ θ x 0 := by
  obtain ⟨κ, _, hκ_lim, hκ_bound⟩ := hm.2.2.2
  obtain ⟨CW, _, hCW_lip⟩ := exists_markTestW_ageDeriv_lipschitz σ
  let mStar := departureUpperBound hm
  let sc := σ.upper * markTestUDerivConst
  let modM : ℝ≥0 → ℝ := fun t ↦ if t = 0 then 0 else if t < 1 then κ (t : ℝ) else 2 * mStar
  have hmodM_lim : Filter.Tendsto modM (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hκ_lim ε hε
    refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun {t} ht ↦ ?_⟩
    by_cases ht0 : t = 0
    · simp [modM, ht0, hε]
    · have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      have ht_lt : (t : ℝ) < min δ₀ 1 := by simpa [NNReal.dist_eq, abs_of_pos ht_pos] using ht
      have ht1 : t < 1 := by exact_mod_cast lt_of_lt_of_le ht_lt (min_le_right _ _)
      have htδ : dist (t : ℝ) 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact lt_of_lt_of_le ht_lt (min_le_left _ _)
      simpa [modM, ht0, ht1] using hδ₀_spec ht_pos htδ
  have hmodM_bound : ∀ (t : ℝ≥0) (x : X) (β : ℝ≥0), |m x β - m x (β + t)| ≤ modM t := by
    intro t x β
    by_cases ht0 : t = 0
    · simp [modM, ht0]
    · have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      by_cases ht1 : t < 1
      · have ht1' : (t : ℝ) < 1 := by exact_mod_cast ht1
        have hdiff : |(β : ℝ) - ((β + t : ℝ≥0) : ℝ)| = (t : ℝ) := by
          rw [NNReal.coe_add, show (β : ℝ) - ((β : ℝ) + (t : ℝ)) = -(t : ℝ) by ring, abs_neg,
            abs_of_pos ht_pos]
        simpa [modM, ht0, ht1, hdiff] using
          hκ_bound x β (β + t) ⟨by rw [hdiff]; exact ht_pos, by rw [hdiff]; exact ht1'⟩
      · simp only [modM, ht0, ht1, ↓reduceIte]
        have hsub := abs_sub (m x β) (m x (β + t))
        rw [abs_of_nonneg (hm.nonneg x β), abs_of_nonneg (hm.nonneg x (β + t))] at hsub
        linarith [le_departureUpperBound hm x β, le_departureUpperBound hm x (β + t)]
  let C_lin : ℝ :=
    sc * mStar + CW + sc ^ 2 * (potentialTermCount θ : ℝ) + 2 * mStar * (mStar + sc)
  let ω : ℝ≥0 → ℝ := fun t ↦ C_lin * (t : ℝ) + modM t
  have hω_lim : Filter.Tendsto ω (𝓝 0) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ≥0 ↦ C_lin * (t : ℝ)) (𝓝 0) (𝓝 (C_lin * (0 : ℝ))) :=
      (continuous_const.mul NNReal.continuous_coe).continuousAt
    simpa [ω] using h1.add hmodM_lim
  refine ⟨ω, hω_lim, fun t x α ↦ ?_⟩
  have hid : ageDeriv (evolvedTheta v σ m θ (t + s) x) α -
      ageDeriv (evolvedTheta v σ m θ s x) α =
        ageDeriv (testPotentialTheta v σ θ x) (α + (t + s)) *
          (survivalFactor m (t + s) x α - survivalFactor m s x α) +
        (ageDeriv (testPotentialTheta v σ θ x) (α + (t + s)) -
          ageDeriv (testPotentialTheta v σ θ x) (α + s)) * survivalFactor m s x α +
        (m x (α + s) - m x (α + (t + s))) * evolvedTheta v σ m θ (t + s) x α +
        (m x α - m x (α + s)) *
          (evolvedTheta v σ m θ (t + s) x α - evolvedTheta v σ m θ s x α) := by
    rw [ageDeriv_evolvedTheta v σ hm θ (t + s) x α, ageDeriv_evolvedTheta v σ hm θ s x α]; ring
  rw [hid]
  have hdiff_age : |((α + (t + s) : ℝ≥0) : ℝ) - ((α + s : ℝ≥0) : ℝ)| = (t : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add,
      show (α : ℝ) + ((t : ℝ) + (s : ℝ)) - ((α : ℝ) + (s : ℝ)) = (t : ℝ) by ring,
      abs_of_nonneg t.coe_nonneg]
  have hθ'_bound : |ageDeriv (testPotentialTheta v σ θ x) (α + (t + s))| ≤
      sc * testPotentialG v σ θ x 0 := by
    rw [ageDeriv_testPotentialTheta, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (testPotentialG_nonneg v σ θ x _)))).trans
      ((abs_ageDeriv_testPotentialG_le v σ θ x _).trans
        (mul_le_mul_of_nonneg_left (testPotentialG_le_zero v σ θ x _)
          (mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le)))
  have hδ1 : |ageDeriv (testPotentialTheta v σ θ x) (α + (t + s)) *
      (survivalFactor m (t + s) x α - survivalFactor m s x α)| ≤
        (sc * mStar * (t : ℝ)) * testPotentialG v σ θ x 0 := by
    rw [abs_mul]
    exact (mul_le_mul hθ'_bound (abs_survivalFactor_sub_le hm t s x α) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le)
        (testPotentialG_nonneg v σ θ x 0))).trans_eq (by ring)
  have hg'_diff : |ageDeriv (testPotentialG v σ θ x) (α + (t + s)) -
      ageDeriv (testPotentialG v σ θ x) (α + s)| ≤
        (CW * (t : ℝ)) * testPotentialG v σ θ x 0 := by
    rw [ageDeriv_testPotentialG, ageDeriv_testPotentialG, ← Multiset.sum_map_sub,
      testPotentialG_def, multiset_mul_map_sum]
    refine (abs_multiset_sum_le θ.terms _).trans (Multiset.sum_map_le_sum_map _ _ fun p _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (v.seq_nonneg p.1 x), compoundTestG_zero]
    have hlip := hCW_lip p.2.1 p.2.2 (α + (t + s)) (α + s)
    rw [hdiff_age] at hlip
    exact (mul_le_mul_of_nonneg_left hlip (v.seq_nonneg p.1 x)).trans_eq (by ring)
  have hδ2 : |(ageDeriv (testPotentialTheta v σ θ x) (α + (t + s)) -
      ageDeriv (testPotentialTheta v σ θ x) (α + s)) * survivalFactor m s x α| ≤
        ((CW + sc ^ 2 * (potentialTermCount θ : ℝ)) * (t : ℝ)) * testPotentialG v σ θ x 0 := by
    rw [abs_mul, abs_of_pos (survivalFactor_pos m s x α)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (survivalFactor_le_one hm s x α)).trans ?_
    set g1 := testPotentialG v σ θ x (α + (t + s))
    set g2 := testPotentialG v σ θ x (α + s)
    set g1' := ageDeriv (testPotentialG v σ θ x) (α + (t + s))
    set g2' := ageDeriv (testPotentialG v σ θ x) (α + s)
    rw [show ageDeriv (testPotentialTheta v σ θ x) (α + (t + s)) -
        ageDeriv (testPotentialTheta v σ θ x) (α + s) =
          -(g1' - g2') * Real.exp (-g1) - g2' * (Real.exp (-g1) - Real.exp (-g2)) by
      rw [ageDeriv_testPotentialTheta, ageDeriv_testPotentialTheta]; ring]
    have h21 : |-(g1' - g2') * Real.exp (-g1)| ≤ (CW * (t : ℝ)) * testPotentialG v σ θ x 0 := by
      rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-g1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (testPotentialG_nonneg v σ θ x _))
      exact (mul_le_of_le_one_right (abs_nonneg _) hexp1).trans hg'_diff
    have h22 : |g2' * (Real.exp (-g1) - Real.exp (-g2))| ≤
        (sc ^ 2 * (potentialTermCount θ : ℝ) * (t : ℝ)) * testPotentialG v σ θ x 0 := by
      rw [abs_mul]
      have hg_sub := abs_testPotentialG_sub_le v σ θ x (α + (t + s)) (α + s)
      rw [hdiff_age] at hg_sub
      exact (mul_le_mul (abs_ageDeriv_testPotentialG_le_termCount v σ θ x (α + s))
        ((abs_exp_neg_sub_le (testPotentialG_nonneg v σ θ x _)
          (testPotentialG_nonneg v σ θ x _)).trans hg_sub) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le)
          (Nat.cast_nonneg _))).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add h21 h22).trans_eq (by ring))
  have hδ3 : |(m x (α + s) - m x (α + (t + s))) * evolvedTheta v σ m θ (t + s) x α| ≤
      modM t * testPotentialG v σ θ x 0 := by
    have hac : α + (t + s) = (α + s) + t := by ac_rfl
    rw [abs_mul, hac]
    have hθ_ts : |evolvedTheta v σ m θ (t + s) x α| ≤ testPotentialG v σ θ x 0 := by
      rw [abs_of_nonpos (evolvedTheta_nonpos v σ m θ (t + s) x α),
        show -evolvedTheta v σ m θ (t + s) x α =
          1 - Real.exp (-evolvedPotential v σ m θ (t + s) x α) by
          linarith [exp_neg_evolvedPotential v σ hm θ (t + s) x α]]
      exact one_sub_exp_neg_le_self.trans (evolvedPotential_le_testPotentialG_zero v σ hm θ _ x α)
    exact mul_le_mul (hmodM_bound t x (α + s)) hθ_ts (abs_nonneg _)
      ((abs_nonneg _).trans (hmodM_bound t x (α + s)))
  have hδ4 : |(m x α - m x (α + s)) *
      (evolvedTheta v σ m θ (t + s) x α - evolvedTheta v σ m θ s x α)| ≤
        (2 * mStar * (mStar + sc) * (t : ℝ)) * testPotentialG v σ θ x 0 := by
    rw [abs_mul]
    have hm_diff : |m x α - m x (α + s)| ≤ 2 * mStar := by
      have hsub := abs_sub (m x α) (m x (α + s))
      rw [abs_of_nonneg (hm.nonneg x α), abs_of_nonneg (hm.nonneg x (α + s))] at hsub
      linarith [le_departureUpperBound hm x α, le_departureUpperBound hm x (α + s)]
    exact (mul_le_mul hm_diff (abs_evolvedTheta_sub_le v σ hm θ t s x α) (abs_nonneg _)
      (mul_pos zero_lt_two (departureUpperBound_pos hm)).le).trans_eq (by ring)
  have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  exact (htri _ _ _ _).trans ((add_le_add (add_le_add (add_le_add hδ1 hδ2) hδ3) hδ4).trans_eq
    (by dsimp [ω, C_lin, mStar, sc]; ring))

end

end

end Papers.arxiv_2112_04992
