module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Anh Nguyen, "Workload Balancing Among
   Heathcare Workers Under Uncertain Service Time Using Distributionally Robust Optimization",
   arXiv:2103.04166 (v1), https://arxiv.org/abs/2103.04166. Original paper copyright (c) 2021
   Duy Anh Nguyen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.MeanAmbiguity.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Mean-Support Ambiguity Sets and Strong Moment Duality for Piecewise-Affine Losses

This module formalizes the polyhedral mean-support ambiguity set $\mathcal{Q}$ and the strong
moment duality theorem for convex piecewise-affine loss functions used in distributionally robust
fair workload balancing:

1. **Mean-support ambiguity set and polyhedral support geometry**:
   - `meanSupportAmbiguitySet` (reusing `Optimization.meanAmbiguitySet`) for probability measures
     `Q` on `I → ℝ` supported on `Ξ` (`Q Ξᶜ = 0`), with coordinatewise integrability and mean `μ`,
     together with `mem_meanSupportAmbiguitySet_iff_eq_one` bridging to `Q Ξ = 1`,
     `Integrable id Q`, and `∫ ξ, ξ ∂Q = μ`.
   - Coordinate and linear-functional integrability and expectation formulas, automatic
     integrability of continuous functions (and `id`) on compact supports, Dirac membership,
     nonemptiness equivalence on `Matrix.matrixPolyhedron G h`, strict-inequality topological
     interiority `μ ∈ interior (Matrix.matrixPolyhedron G h)`, triviality of the recession cone
     of a nonempty compact polyhedron, and finitely supported discrete ambiguity measures
     `discreteAmbiguityMeasure`.
2. **Strong moment duality for convex piecewise-affine losses**:
   - `piecewiseAffineLoss`, `worstCaseExpectedLoss`, `IsMomentDualFeasible`, and `momentDualObj`.
   - Pointwise affine majorization, weak moment duality, dual feasibility and primal boundedness
     above over compact nonempty polyhedra, simultaneous primal `max` and dual `min` attainment
     (`exists_primal_max_and_momentDual_min`) via finite-dimensional unrestricted-variable linear
     programming duality, and optimal-value `sSup = sInf` reformulations
     (`worstCaseExpectedLoss_eq_sInf_momentDualObj`,
     `worstCaseExpectedLoss_eq_sInf_momentDualObj_of_strict`, and
     `exists_primal_max_and_momentDual_min_of_strict`).

## Main declarations

- `meanSupportAmbiguitySet`, `ae_mem_of_mem_meanSupportAmbiguitySet`,
  `mem_meanSupportAmbiguitySet_iff_eq_one`,
  `integral_dotProduct_eq_of_mem_meanSupportAmbiguitySet`,
  `integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact`,
  `mem_meanSupportAmbiguitySet_of_isCompact_iff`, `dirac_mem_meanSupportAmbiguitySet`,
  `meanSupportAmbiguitySet_matrixPolyhedron_nonempty_iff`,
  `mem_interior_matrixPolyhedron_of_lt`,
  `eq_zero_of_mulVec_nonpos_of_isCompact_matrixPolyhedron`.
- `discreteAmbiguityMeasure`, `discreteAmbiguityMeasure_mem_meanSupportAmbiguitySet`,
  `integral_discreteAmbiguityMeasure`.
- `piecewiseAffineLoss`, `worstCaseExpectedLoss`, `IsMomentDualFeasible`, `momentDualObj`.
- `expected_piecewiseAffineLoss_le_momentDualObj`,
  `expected_piecewiseAffineLoss_le_momentDualObj_of_isCompact`,
  `bddAbove_expected_piecewiseAffineLoss_image`, `exists_primal_max_and_momentDual_min`,
  `exists_primal_max_and_momentDual_min_of_strict`, `worstCaseExpectedLoss_eq_sInf_momentDualObj`,
  `worstCaseExpectedLoss_eq_sInf_momentDualObj_of_strict`.

## Source correspondence

- ``: `meanSupportAmbiguitySet`,
  `mem_meanSupportAmbiguitySet_of_isCompact_iff`, `dirac_mem_meanSupportAmbiguitySet`,
  `discreteAmbiguityMeasure`, `discreteAmbiguityMeasure_mem_meanSupportAmbiguitySet`.
- ``: `mem_matrixPolyhedron_of_mem_meanSupportAmbiguitySet`,
  `meanSupportAmbiguitySet_matrixPolyhedron_nonempty_iff`, `mem_interior_matrixPolyhedron_of_lt`,
  `eq_zero_of_mulVec_nonpos_of_isCompact_matrixPolyhedron`.
- `` (together with `` and ``):
  `piecewiseAffineLoss`, `worstCaseExpectedLoss`, `IsMomentDualFeasible`, `momentDualObj`,
  `expected_piecewiseAffineLoss_le_momentDualObj`,
  `expected_piecewiseAffineLoss_le_momentDualObj_of_isCompact`,
  `bddAbove_expected_piecewiseAffineLoss_image`, `exists_primal_max_and_momentDual_min`,
  `exists_primal_max_and_momentDual_min_of_strict`, `worstCaseExpectedLoss_eq_sInf_momentDualObj`,
  `worstCaseExpectedLoss_eq_sInf_momentDualObj_of_strict`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2103_04166/Errata.lean`: in
`Fair.tex:145` (`arXiv:2103.04166v1`), `G *ᵥ μ < h` implies `μ ∈ interior (G.matrixPolyhedron h)`
(`mem_interior_matrixPolyhedron_of_lt`), whereas the converse fails on redundant zero rows
(`counterexample_interior_matrixPolyhedron_not_strict_lt`). Strong moment duality is proved for
every `μ ∈ G.matrixPolyhedron h`, strictly generalizing both conditions.
-/

@[expose] public section

namespace Papers.arxiv_2103_04166

open MeasureTheory Set LinearProgramming
open scoped ENNReal BigOperators Matrix

/-! ### 1. Mean-Support Ambiguity Set and Polyhedral Support Geometry -/

section AmbiguitySet

/-- The mean-support ambiguity set of probability measures `Q` on `I → ℝ` supported on `Ξ`
(`Q Ξᶜ = 0`) whose coordinate projections are `Q`-integrable with expectation `μ`, reusing
`Optimization.meanAmbiguitySet`. -/
abbrev meanSupportAmbiguitySet {I : Type*} (Ξ : Set (I → ℝ)) (μ : I → ℝ) :
    Set (Measure (I → ℝ)) :=
  Optimization.meanAmbiguitySet Ξ μ

lemma meanSupportAmbiguitySet_def {I : Type*} (Ξ : Set (I → ℝ)) (μ : I → ℝ) :
    meanSupportAmbiguitySet Ξ μ =
      {Q | IsProbabilityMeasure Q ∧ Q Ξᶜ = 0 ∧ (∀ i, Integrable (fun ξ ↦ ξ i) Q) ∧
        ∀ i, ∫ ξ, ξ i ∂Q = μ i} :=
  Optimization.meanAmbiguitySet_def Ξ μ

lemma mem_meanSupportAmbiguitySet_iff {I : Type*} {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {Q : Measure (I → ℝ)} :
    Q ∈ meanSupportAmbiguitySet Ξ μ ↔
      IsProbabilityMeasure Q ∧ Q Ξᶜ = 0 ∧ (∀ i, Integrable (fun ξ ↦ ξ i) Q) ∧
        ∀ i, ∫ ξ, ξ i ∂Q = μ i :=
  Iff.rfl

/-- Every measure in `meanSupportAmbiguitySet Ξ μ` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_meanSupportAmbiguitySet {I : Type*} {Ξ : Set (I → ℝ)}
    {μ : I → ℝ} {Q : Measure (I → ℝ)} (hQ : Q ∈ meanSupportAmbiguitySet Ξ μ) :
    IsProbabilityMeasure Q :=
  hQ.1

/-- If `Q ∈ meanSupportAmbiguitySet Ξ μ`, then `Q`-almost every point belongs to `Ξ`. -/
theorem ae_mem_of_mem_meanSupportAmbiguitySet {I : Type*} {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {Q : Measure (I → ℝ)} (hQ : Q ∈ meanSupportAmbiguitySet Ξ μ) :
    ∀ᵐ ξ ∂Q, ξ ∈ Ξ :=
  ae_iff.mpr hQ.2.1

/-- Every coordinate projection `ξ ↦ ξ i` is integrable under any measure in
`meanSupportAmbiguitySet Ξ μ`. -/
theorem integrable_coord_of_mem_meanSupportAmbiguitySet {I : Type*} {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {Q : Measure (I → ℝ)} (hQ : Q ∈ meanSupportAmbiguitySet Ξ μ) (i : I) :
    Integrable (fun ξ ↦ ξ i) Q :=
  hQ.2.2.1 i

/-- For `Q ∈ meanSupportAmbiguitySet Ξ μ`, each coordinate expectation `∫ ξ, ξ i ∂Q` equals
`μ i`. -/
theorem integral_coord_eq_of_mem_meanSupportAmbiguitySet {I : Type*} {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {Q : Measure (I → ℝ)} (hQ : Q ∈ meanSupportAmbiguitySet Ξ μ) (i : I) :
    ∫ ξ, ξ i ∂Q = μ i :=
  hQ.2.2.2 i

variable {I : Type*} [Fintype I]

/-- For measurable `Ξ` and finite `I`, membership in `meanSupportAmbiguitySet Ξ μ` is equivalent
to `IsProbabilityMeasure Q ∧ Q Ξ = 1 ∧ Integrable id Q ∧ ∫ ξ, ξ ∂Q = μ`. -/
theorem mem_meanSupportAmbiguitySet_iff_eq_one {Ξ : Set (I → ℝ)} (hΞ : MeasurableSet Ξ)
    {μ : I → ℝ} {Q : Measure (I → ℝ)} :
    Q ∈ meanSupportAmbiguitySet Ξ μ ↔
      IsProbabilityMeasure Q ∧ Q Ξ = 1 ∧ Integrable id Q ∧ ∫ ξ, ξ ∂Q = μ := by
  rw [mem_meanSupportAmbiguitySet_iff]
  refine ⟨fun ⟨hprob, hcompl, hint, hmean⟩ ↦ ⟨hprob, ?_, ?_, ?_⟩,
    fun ⟨hprob, hQΞ, hid, hmean⟩ ↦ ⟨hprob, ?_, fun i ↦ hid.eval i, fun i ↦ ?_⟩⟩
  · have hadd := measure_add_measure_compl hΞ (μ := Q)
    rwa [hcompl, add_zero, measure_univ] at hadd
  · exact integrable_pi_iff.mpr hint
  · ext i
    rw [eval_integral hint i]
    exact hmean i
  · rw [measure_compl hΞ (measure_ne_top Q Ξ), measure_univ, hQΞ, tsub_self]
  · have heval := eval_integral (f := fun ξ : I → ℝ ↦ ξ) (fun j ↦ hid.eval j) i
    simpa [hmean] using heval.symm

/-- For `Q ∈ meanSupportAmbiguitySet Ξ μ` and any weight vector `w : I → ℝ`, the linear functional
`ξ ↦ w ⬝ᵥ ξ` is `Q`-integrable. -/
theorem integrable_dotProduct_of_mem_meanSupportAmbiguitySet {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {Q : Measure (I → ℝ)} (hQ : Q ∈ meanSupportAmbiguitySet Ξ μ) (w : I → ℝ) :
    Integrable (fun ξ ↦ w ⬝ᵥ ξ) Q := by
  change Integrable (fun ξ : I → ℝ ↦ ∑ i : I, w i * ξ i) Q
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_coord_of_mem_meanSupportAmbiguitySet hQ i).const_mul (w i)

/-- For `Q ∈ meanSupportAmbiguitySet Ξ μ` and any weight vector `w : I → ℝ`, the linear functional
`ξ ↦ w ⬝ᵥ ξ` is `Q`-integrable and has expectation `w ⬝ᵥ μ`. -/
theorem integral_dotProduct_eq_of_mem_meanSupportAmbiguitySet {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {Q : Measure (I → ℝ)} (hQ : Q ∈ meanSupportAmbiguitySet Ξ μ) (w : I → ℝ) :
    Integrable (fun ξ ↦ w ⬝ᵥ ξ) Q ∧ ∫ ξ, w ⬝ᵥ ξ ∂Q = w ⬝ᵥ μ := by
  refine ⟨integrable_dotProduct_of_mem_meanSupportAmbiguitySet hQ w, ?_⟩
  change ∫ ξ : I → ℝ, (∑ i : I, w i * ξ i) ∂Q = ∑ i : I, w i * μ i
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (integrable_coord_of_mem_meanSupportAmbiguitySet hQ i).const_mul (w i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_coord_eq_of_mem_meanSupportAmbiguitySet hQ i]

omit [Fintype I] in
/-- On a compact support `Ξ`, every continuous real-valued function `g : (I → ℝ) → ℝ` is
integrable with respect to any `Q ∈ meanSupportAmbiguitySet Ξ μ`. -/
theorem integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact
    [Countable I] {Ξ : Set (I → ℝ)} {μ : I → ℝ} {Q : Measure (I → ℝ)}
    (hΞ : IsCompact Ξ) (hQ : Q ∈ meanSupportAmbiguitySet Ξ μ)
    {g : (I → ℝ) → ℝ} (hg : Continuous g) :
    Integrable g Q := by
  have hprob : IsProbabilityMeasure Q := hQ.1
  obtain ⟨C, hC⟩ := hΞ.exists_bound_of_continuousOn hg.continuousOn
  have hae : ∀ᵐ ξ ∂Q, ‖g ξ‖ ≤ C :=
    (ae_mem_of_mem_meanSupportAmbiguitySet hQ).mono fun ξ hξ ↦ hC ξ hξ
  exact ⟨hg.aestronglyMeasurable, HasFiniteIntegral.of_bounded hae⟩

/-- When `Ξ` is compact, membership in `meanSupportAmbiguitySet Ξ μ` is equivalent to
`IsProbabilityMeasure Q ∧ Q Ξ = 1 ∧ ∫ ξ, ξ ∂Q = μ`, as Bochner integrability of `id` is
automatic from boundedness of `Ξ`. -/
theorem mem_meanSupportAmbiguitySet_of_isCompact_iff {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {Q : Measure (I → ℝ)} (hΞ : IsCompact Ξ) :
    Q ∈ meanSupportAmbiguitySet Ξ μ ↔
      IsProbabilityMeasure Q ∧ Q Ξ = 1 ∧ ∫ ξ, ξ ∂Q = μ := by
  rw [mem_meanSupportAmbiguitySet_iff_eq_one hΞ.isClosed.measurableSet]
  refine ⟨fun ⟨hprob, hQΞ, _, hmean⟩ ↦ ⟨hprob, hQΞ, hmean⟩,
    fun ⟨hprob, hQΞ, hmean⟩ ↦ ⟨hprob, hQΞ, ?_, hmean⟩⟩
  obtain ⟨C, hC⟩ := hΞ.exists_bound_of_continuousOn continuous_id.continuousOn
  have hae_mem : ∀ᵐ ξ ∂Q, ξ ∈ Ξ := by
    rw [ae_iff]
    change Q Ξᶜ = 0
    rw [measure_compl hΞ.isClosed.measurableSet (measure_ne_top Q Ξ), measure_univ, hQΞ,
      tsub_self]
  exact ⟨continuous_id.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (hae_mem.mono fun ξ hξ ↦ hC ξ hξ)⟩

omit [Fintype I] in
/-- If `μ ∈ Ξ`, the Dirac probability measure `Measure.dirac μ` belongs to
`meanSupportAmbiguitySet Ξ μ`. -/
theorem dirac_mem_meanSupportAmbiguitySet [Countable I] {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    (hμ : μ ∈ Ξ) :
    Measure.dirac μ ∈ meanSupportAmbiguitySet Ξ μ :=
  Optimization.dirac_self_mem_meanAmbiguitySet hμ

/-- Any measure `Q ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ` forces the mean
vector `μ` to lie in `Matrix.matrixPolyhedron G h`. -/
theorem mem_matrixPolyhedron_of_mem_meanSupportAmbiguitySet {M : Type*}
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {Q : Measure (I → ℝ)}
    (hQ : Q ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ) :
    μ ∈ Matrix.matrixPolyhedron G h := by
  have hprob : IsProbabilityMeasure Q := hQ.1
  have hae : ∀ᵐ ξ ∂Q, ξ ∈ Matrix.matrixPolyhedron G h :=
    ae_mem_of_mem_meanSupportAmbiguitySet hQ
  rw [Matrix.mem_matrixPolyhedron_iff]
  intro m
  obtain ⟨hint, heq⟩ := integral_dotProduct_eq_of_mem_meanSupportAmbiguitySet hQ (G m)
  have hle : ∫ ξ, G m ⬝ᵥ ξ ∂Q ≤ ∫ _, h m ∂Q :=
    integral_mono_ae hint (integrable_const (h m))
      (hae.mono fun ξ hξ ↦ Matrix.mem_matrixPolyhedron_iff.mp hξ m)
  change G m ⬝ᵥ μ ≤ h m
  simpa [heq] using hle

/-- The polyhedral ambiguity set `meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ` is
nonempty if and only if `μ ∈ Matrix.matrixPolyhedron G h`. -/
theorem meanSupportAmbiguitySet_matrixPolyhedron_nonempty_iff {M : Type*}
    (G : Matrix M I ℝ) (h : M → ℝ) (μ : I → ℝ) :
    (meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ).Nonempty ↔
      μ ∈ Matrix.matrixPolyhedron G h :=
  ⟨fun ⟨_, hQ⟩ ↦ mem_matrixPolyhedron_of_mem_meanSupportAmbiguitySet hQ,
    fun hμ ↦ ⟨Measure.dirac μ, dirac_mem_meanSupportAmbiguitySet hμ⟩⟩

/-- Strict componentwise inequality `∀ m, (G *ᵥ μ) m < h m` implies
`μ ∈ Matrix.matrixPolyhedron G h`. -/
theorem mem_matrixPolyhedron_of_lt {M : Type*} {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    (hlt : ∀ m : M, (G *ᵥ μ) m < h m) :
    μ ∈ Matrix.matrixPolyhedron G h :=
  Matrix.mem_matrixPolyhedron_iff.mpr fun m ↦ (hlt m).le

/-- Over a finite constraint index type `M`, strict inequality `∀ m, (G *ᵥ μ) m < h m` implies
that `μ` lies in the topological interior of `Matrix.matrixPolyhedron G h`. -/
theorem mem_interior_matrixPolyhedron_of_lt {M : Type*} [Finite M]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    (hlt : ∀ m : M, (G *ᵥ μ) m < h m) :
    μ ∈ interior (Matrix.matrixPolyhedron G h) := by
  let U : Set (I → ℝ) := ⋂ m : M, {ξ : I → ℝ | (G *ᵥ ξ) m < h m}
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun m ↦ ?_
    have hcont : Continuous (fun ξ : I → ℝ ↦ (G *ᵥ ξ) m) := by
      change Continuous fun ξ : I → ℝ ↦ ∑ i : I, G m i * ξ i
      fun_prop
    exact isOpen_lt hcont continuous_const
  have hU_sub : U ⊆ Matrix.matrixPolyhedron G h := fun ξ hξ ↦
    Matrix.mem_matrixPolyhedron_iff.mpr fun m ↦ (Set.mem_iInter.mp hξ m).le
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, Set.mem_iInter.mpr hlt⟩

/-- The recession cone of a nonempty compact polyhedron `Matrix.matrixPolyhedron G h` is trivial:
if `G *ᵥ z ≤ 0`, then `z = 0`. -/
theorem eq_zero_of_mulVec_nonpos_of_isCompact_matrixPolyhedron {M : Type*}
    {G : Matrix M I ℝ} {h : M → ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hne : (Matrix.matrixPolyhedron G h).Nonempty)
    {z : I → ℝ} (hz : G *ᵥ z ≤ 0) :
    z = 0 := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  obtain ⟨C, hC⟩ := hΞ.exists_bound_of_continuousOn continuous_id.continuousOn
  have hray : ∀ {t : ℝ}, 0 ≤ t → ξ₀ + t • z ∈ Matrix.matrixPolyhedron G h := by
    intro t ht
    rw [Matrix.mem_matrixPolyhedron_iff] at hξ₀ ⊢
    intro m
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : t * (G *ᵥ z) m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (hz m)
    linarith [hξ₀ m]
  ext i
  rw [Pi.zero_apply]
  by_contra hzi
  have hpos : 0 < |z i| := abs_pos.mpr hzi
  let t : ℝ := max 0 ((C + ‖ξ₀‖ + 1) / |z i|)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht_bound : C + ‖ξ₀‖ + 1 ≤ t * |z i| := by
    have hdiv : (C + ‖ξ₀‖ + 1) / |z i| ≤ t := le_max_right _ _
    exact (div_le_iff₀ hpos).mp hdiv
  have hnorm_mem : ‖ξ₀ + t • z‖ ≤ C := hC (ξ₀ + t • z) (hray ht0)
  have hcoord : t * |z i| ≤ C + ‖ξ₀‖ := by
    calc
      t * |z i| = |t * z i| := by rw [abs_mul, abs_of_nonneg ht0]
      _ = ‖(t • z) i‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖t • z‖ := norm_le_pi_norm (t • z) i
      _ = ‖(ξ₀ + t • z) - ξ₀‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖ξ₀ + t • z‖ + ‖ξ₀‖ := norm_sub_le _ _
      _ ≤ C + ‖ξ₀‖ := by linarith
  linarith

end AmbiguitySet

section DiscreteAmbiguityMeasure

/-- Finitely supported discrete measure `∑ k, ENNReal.ofReal (p k) • Measure.dirac (ξ_k k)`
associated with weights `p : κ → ℝ` and support points `ξ_k : κ → I → ℝ`. -/
noncomputable def discreteAmbiguityMeasure {I κ : Type*} [Fintype κ]
    (p : κ → ℝ) (ξ_k : κ → I → ℝ) : Measure (I → ℝ) :=
  ∑ k : κ, ENNReal.ofReal (p k) • Measure.dirac (ξ_k k)

lemma discreteAmbiguityMeasure_def {I κ : Type*} [Fintype κ]
    (p : κ → ℝ) (ξ_k : κ → I → ℝ) :
    discreteAmbiguityMeasure p ξ_k =
      ∑ k : κ, ENNReal.ofReal (p k) • Measure.dirac (ξ_k k) :=
  rfl

private lemma integral_discreteAmbiguityMeasure_normed {I κ E : Type*} [Countable I] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) (ξ_k : κ → I → ℝ) (g : (I → ℝ) → E) :
    ∫ ξ, g ξ ∂discreteAmbiguityMeasure p ξ_k = ∑ k : κ, p k • g (ξ_k k) := by
  rw [discreteAmbiguityMeasure_def, integral_finsetSum_measure fun k _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp k)]

/-- For nonnegative weights `p` summing to `1` and points `ξ_k k ∈ Ξ` with convex combination
`∑ k, p k • ξ_k k = μ`, the discrete measure `discreteAmbiguityMeasure p ξ_k` belongs to
`meanSupportAmbiguitySet Ξ μ`. -/
theorem discreteAmbiguityMeasure_mem_meanSupportAmbiguitySet {I κ : Type*} [Countable I] [Fintype κ]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {p : κ → ℝ} {ξ_k : κ → I → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : κ, p k = 1)
    (hξ : ∀ k, ξ_k k ∈ Ξ) (hμ : ∑ k : κ, p k • ξ_k k = μ) :
    discreteAmbiguityMeasure p ξ_k ∈ meanSupportAmbiguitySet Ξ μ := by
  have huniv : discreteAmbiguityMeasure p ξ_k Set.univ = 1 := by
    rw [discreteAmbiguityMeasure_def, sum_apply]
    have hsum : (∑ k : κ, (ENNReal.ofReal (p k) • Measure.dirac (ξ_k k)) Set.univ) =
        ∑ k : κ, ENNReal.ofReal (p k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hp0 k, hp1, ENNReal.ofReal_one]
  have hsupp : discreteAmbiguityMeasure p ξ_k Ξᶜ = 0 := by
    rw [discreteAmbiguityMeasure_def, sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Or.inr (hξ k)]
  have hint : ∀ i, Integrable (fun ξ ↦ ξ i) (discreteAmbiguityMeasure p ξ_k) := by
    intro i
    rw [discreteAmbiguityMeasure_def]
    exact integrable_finsetSum_measure.mpr fun k _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨⟨huniv⟩, hsupp, hint, fun i ↦ ?_⟩
  rw [integral_discreteAmbiguityMeasure_normed hp0 ξ_k (fun ξ ↦ ξ i)]
  simpa [smul_eq_mul, Finset.sum_apply] using congrFun hμ i

/-- Integration against `discreteAmbiguityMeasure p ξ_k` with nonnegative weights `p` evaluates to
the finite weighted sum `∑ k, p k * g (ξ_k k)`. -/
theorem integral_discreteAmbiguityMeasure {I κ : Type*} [Countable I] [Fintype κ]
    {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) (ξ_k : κ → I → ℝ) (g : (I → ℝ) → ℝ) :
    ∫ ξ, g ξ ∂discreteAmbiguityMeasure p ξ_k = ∑ k : κ, p k * g (ξ_k k) := by
  simpa [smul_eq_mul] using integral_discreteAmbiguityMeasure_normed hp ξ_k g

end DiscreteAmbiguityMeasure

/-! ### 2. Piecewise-Affine Losses and Strong Moment Duality -/

section PiecewiseAffineDefs

variable {I : Type*} [Fintype I]

/-- Convex piecewise-affine loss function `ξ ↦ max_{k ∈ Fin (K + 1)} (c k ⬝ᵥ ξ + d k)`. -/
def piecewiseAffineLoss {K : ℕ} (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ)
    (ξ : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ c k ⬝ᵥ ξ + d k

lemma piecewiseAffineLoss_def {K : ℕ} (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ)
    (ξ : I → ℝ) :
    piecewiseAffineLoss c d ξ =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ c k ⬝ᵥ ξ + d k :=
  rfl

@[simp, grind =]
lemma piecewiseAffineLoss_apply {K : ℕ} (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ)
    (ξ : I → ℝ) :
    piecewiseAffineLoss c d ξ =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ c k ⬝ᵥ ξ + d k :=
  rfl

/-- Every affine branch `c k ⬝ᵥ ξ + d k` is bounded above by `piecewiseAffineLoss c d ξ`. -/
theorem le_piecewiseAffineLoss {K : ℕ} (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ)
    (ξ : I → ℝ) (k : Fin (K + 1)) :
    c k ⬝ᵥ ξ + d k ≤ piecewiseAffineLoss c d ξ :=
  Finset.le_sup' (fun j ↦ c j ⬝ᵥ ξ + d j) (Finset.mem_univ k)

/-- `piecewiseAffineLoss c d ξ ≤ β` holds if and only if every affine branch satisfies
`c k ⬝ᵥ ξ + d k ≤ β`. -/
@[grind =]
theorem piecewiseAffineLoss_le_iff {K : ℕ} {c : Fin (K + 1) → I → ℝ} {d : Fin (K + 1) → ℝ}
    {ξ : I → ℝ} {β : ℝ} :
    piecewiseAffineLoss c d ξ ≤ β ↔ ∀ k : Fin (K + 1), c k ⬝ᵥ ξ + d k ≤ β := by
  rw [piecewiseAffineLoss_def, Finset.sup'_le_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

/-- Every piecewise-affine loss `piecewiseAffineLoss c d` is continuous on `I → ℝ`. -/
theorem continuous_piecewiseAffineLoss {K : ℕ}
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) :
    Continuous (piecewiseAffineLoss c d) := by
  have hEq : piecewiseAffineLoss c d =
      Finset.univ.sup' Finset.univ_nonempty fun k ξ ↦ c k ⬝ᵥ ξ + d k := by
    ext ξ
    simp [Finset.sup'_apply]
  rw [hEq]
  refine Continuous.finset_sup' Finset.univ_nonempty fun k _ ↦ ?_
  change Continuous fun ξ : I → ℝ ↦ (∑ i : I, c k i * ξ i) + d k
  fun_prop

/-- Every piecewise-affine loss `piecewiseAffineLoss c d` is convex on any convex set
`s : Set (I → ℝ)`. -/
theorem convexOn_piecewiseAffineLoss {K : ℕ}
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ)
    {s : Set (I → ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (piecewiseAffineLoss c d) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ piecewiseAffineLoss_le_iff.mpr fun k ↦ ?_⟩
  have hlin : c k ⬝ᵥ (a • x + b • y) + d k =
      a * (c k ⬝ᵥ x + d k) + b * (c k ⬝ᵥ y + d k) := by
    calc
      c k ⬝ᵥ (a • x + b • y) + d k
          = a * (c k ⬝ᵥ x) + b * (c k ⬝ᵥ y) + (a + b) * d k := by
            rw [hab, one_mul, dotProduct_add, dotProduct_smul, dotProduct_smul,
              smul_eq_mul, smul_eq_mul]
      _ = a * (c k ⬝ᵥ x + d k) + b * (c k ⬝ᵥ y + d k) := by ring
  rw [hlin, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_piecewiseAffineLoss c d x k) ha)
    (mul_le_mul_of_nonneg_left (le_piecewiseAffineLoss c d y k) hb)

/-- Worst-case expected piecewise-affine loss over `meanSupportAmbiguitySet Ξ μ`. -/
noncomputable def worstCaseExpectedLoss (Ξ : Set (I → ℝ)) (μ : I → ℝ) {K : ℕ}
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) : ℝ :=
  sSup ((fun Q : Measure (I → ℝ) ↦ ∫ ξ, piecewiseAffineLoss c d ξ ∂Q) ''
    meanSupportAmbiguitySet Ξ μ)

lemma worstCaseExpectedLoss_def (Ξ : Set (I → ℝ)) (μ : I → ℝ) {K : ℕ}
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) :
    worstCaseExpectedLoss Ξ μ c d =
      sSup ((fun Q : Measure (I → ℝ) ↦ ∫ ξ, piecewiseAffineLoss c d ξ ∂Q) ''
        meanSupportAmbiguitySet Ξ μ) :=
  rfl

@[simp, grind =]
lemma worstCaseExpectedLoss_apply (Ξ : Set (I → ℝ)) (μ : I → ℝ) {K : ℕ}
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) :
    worstCaseExpectedLoss Ξ μ c d =
      sSup ((fun Q : Measure (I → ℝ) ↦ ∫ ξ, piecewiseAffineLoss c d ξ ∂Q) ''
        meanSupportAmbiguitySet Ξ μ) :=
  rfl

/-- Objective function `γ + μ ⬝ᵥ lam` of the moment dual linear program. -/
def momentDualObj (μ : I → ℝ) (γ : ℝ) (lam : I → ℝ) : ℝ :=
  γ + μ ⬝ᵥ lam

lemma momentDualObj_def (μ : I → ℝ) (γ : ℝ) (lam : I → ℝ) :
    momentDualObj μ γ lam = γ + μ ⬝ᵥ lam :=
  rfl

@[simp, grind =]
lemma momentDualObj_apply (μ : I → ℝ) (γ : ℝ) (lam : I → ℝ) :
    momentDualObj μ γ lam = γ + μ ⬝ᵥ lam :=
  rfl

end PiecewiseAffineDefs

section MomentDualFeasible

/-- Dual feasibility for the finite-dimensional linear reformulation of worst-case expected
piecewise-affine loss over `Matrix.matrixPolyhedron G h`: nonnegativity `0 ≤ η k m` together with
`h ⬝ᵥ η k ≤ γ - d k` and `Gᵀ *ᵥ η k = c k - lam` for every `k : Fin (K + 1)`. -/
def IsMomentDualFeasible {I M : Type*} [Fintype M] (G : Matrix M I ℝ) (h : M → ℝ) {K : ℕ}
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ)
    (γ : ℝ) (lam : I → ℝ) (η : Fin (K + 1) → M → ℝ) : Prop :=
  (∀ k m, 0 ≤ η k m) ∧ ∀ k : Fin (K + 1), h ⬝ᵥ η k ≤ γ - d k ∧ Gᵀ *ᵥ η k = c k - lam

lemma isMomentDualFeasible_def {I M : Type*} [Fintype M] (G : Matrix M I ℝ) (h : M → ℝ) {K : ℕ}
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ)
    (γ : ℝ) (lam : I → ℝ) (η : Fin (K + 1) → M → ℝ) :
    IsMomentDualFeasible G h c d γ lam η =
      ((∀ k m, 0 ≤ η k m) ∧ ∀ k : Fin (K + 1), h ⬝ᵥ η k ≤ γ - d k ∧ Gᵀ *ᵥ η k = c k - lam) :=
  rfl

@[simp, grind =]
lemma isMomentDualFeasible_iff {I M : Type*} [Fintype M] {G : Matrix M I ℝ} {h : M → ℝ} {K : ℕ}
    {c : Fin (K + 1) → I → ℝ} {d : Fin (K + 1) → ℝ}
    {γ : ℝ} {lam : I → ℝ} {η : Fin (K + 1) → M → ℝ} :
    IsMomentDualFeasible G h c d γ lam η ↔
      (∀ k m, 0 ≤ η k m) ∧ ∀ k : Fin (K + 1), h ⬝ᵥ η k ≤ γ - d k ∧ Gᵀ *ᵥ η k = c k - lam :=
  Iff.rfl

end MomentDualFeasible

section MomentDuality

variable {I M : Type*} [Fintype I] [Fintype M]

/-- Pointwise majorization over `Matrix.matrixPolyhedron G h` from moment dual feasibility:
if `(γ, lam, η)` satisfies `IsMomentDualFeasible G h c d γ lam η`, then
`piecewiseAffineLoss c d ξ ≤ γ + lam ⬝ᵥ ξ` for every `ξ ∈ Matrix.matrixPolyhedron G h`. -/
theorem piecewiseAffineLoss_le_of_isMomentDualFeasible {G : Matrix M I ℝ} {h : M → ℝ} {K : ℕ}
    {c : Fin (K + 1) → I → ℝ} {d : Fin (K + 1) → ℝ}
    {γ : ℝ} {lam : I → ℝ} {η : Fin (K + 1) → M → ℝ}
    (hdual : IsMomentDualFeasible G h c d γ lam η)
    {ξ : I → ℝ} (hξ : ξ ∈ Matrix.matrixPolyhedron G h) :
    piecewiseAffineLoss c d ξ ≤ γ + lam ⬝ᵥ ξ := by
  rw [piecewiseAffineLoss_le_iff]
  intro k
  obtain ⟨hη0, hη⟩ := hdual
  obtain ⟨hη_le, hη_eq⟩ := hη k
  have hsub : (c k - lam) ⬝ᵥ ξ ≤ γ - d k := by
    refine Matrix.forall_mem_matrixPolyhedron_dotProduct_le_of_exists_nonneg
      ⟨η k, hη0 k, hη_eq, ?_⟩ ξ hξ
    simpa [dotProduct_comm] using hη_le
  rw [sub_dotProduct] at hsub
  linarith

/-- **Weak moment duality**: for any `Q ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ`
with `Integrable (piecewiseAffineLoss c d) Q` and any `(γ, lam, η)` satisfying
`IsMomentDualFeasible G h c d γ lam η`, the expected loss under `Q` is bounded above by
`momentDualObj μ γ lam`. -/
theorem expected_piecewiseAffineLoss_le_momentDualObj {G : Matrix M I ℝ} {h : M → ℝ}
    {μ : I → ℝ} {K : ℕ} {c : Fin (K + 1) → I → ℝ} {d : Fin (K + 1) → ℝ}
    {Q : Measure (I → ℝ)}
    (hQ : Q ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ)
    (hint : Integrable (piecewiseAffineLoss c d) Q)
    {γ : ℝ} {lam : I → ℝ} {η : Fin (K + 1) → M → ℝ}
    (hdual : IsMomentDualFeasible G h c d γ lam η) :
    ∫ ξ, piecewiseAffineLoss c d ξ ∂Q ≤ momentDualObj μ γ lam := by
  have hprob : IsProbabilityMeasure Q := hQ.1
  have hae : ∀ᵐ ξ ∂Q, ξ ∈ Matrix.matrixPolyhedron G h :=
    ae_mem_of_mem_meanSupportAmbiguitySet hQ
  obtain ⟨hlam_int, hlam_eq⟩ := integral_dotProduct_eq_of_mem_meanSupportAmbiguitySet hQ lam
  have hmaj_int : Integrable (fun ξ ↦ γ + lam ⬝ᵥ ξ) Q :=
    (integrable_const γ).add hlam_int
  have hle : ∫ ξ, piecewiseAffineLoss c d ξ ∂Q ≤ ∫ ξ, (γ + lam ⬝ᵥ ξ) ∂Q :=
    integral_mono_ae hint hmaj_int
      (hae.mono fun ξ hξ ↦ piecewiseAffineLoss_le_of_isMomentDualFeasible hdual hξ)
  have hrhs : ∫ ξ, (γ + lam ⬝ᵥ ξ) ∂Q = momentDualObj μ γ lam := by
    rw [integral_add (integrable_const γ) hlam_int, integral_const, hlam_eq,
      momentDualObj_def, dotProduct_comm]
    simp
  exact hle.trans_eq hrhs

/-- **Weak moment duality over compact polyhedra**: when `Matrix.matrixPolyhedron G h` is compact,
any `Q ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ` and any feasible `(γ, lam, η)`
satisfy `∫ ξ, piecewiseAffineLoss c d ξ ∂Q ≤ momentDualObj μ γ lam` without an explicit
integrability hypothesis. -/
theorem expected_piecewiseAffineLoss_le_momentDualObj_of_isCompact
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {K : ℕ}
    {c : Fin (K + 1) → I → ℝ} {d : Fin (K + 1) → ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    {Q : Measure (I → ℝ)}
    (hQ : Q ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ)
    {γ : ℝ} {lam : I → ℝ} {η : Fin (K + 1) → M → ℝ}
    (hdual : IsMomentDualFeasible G h c d γ lam η) :
    ∫ ξ, piecewiseAffineLoss c d ξ ∂Q ≤ momentDualObj μ γ lam :=
  expected_piecewiseAffineLoss_le_momentDualObj hQ
    (integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ
      (continuous_piecewiseAffineLoss c d)) hdual

/-- Over a nonempty compact polyhedron `Matrix.matrixPolyhedron G h`, the moment dual linear
program admits a feasible triple `(γ, 0, η)`. -/
theorem exists_isMomentDualFeasible_of_isCompact {G : Matrix M I ℝ} {h : M → ℝ} {K : ℕ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hne : (Matrix.matrixPolyhedron G h).Nonempty)
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) :
    ∃ (γ : ℝ) (lam : I → ℝ) (η : Fin (K + 1) → M → ℝ),
      IsMomentDualFeasible G h c d γ lam η := by
  have hbranch : ∀ k : Fin (K + 1),
      ∃ ηk : M → ℝ, 0 ≤ ηk ∧ Gᵀ *ᵥ ηk = c k ∧ h ⬝ᵥ ηk ≤ h ⬝ᵥ ηk := by
    intro k
    have hcont : Continuous (fun ξ : I → ℝ ↦ c k ⬝ᵥ ξ) := by
      change Continuous fun ξ : I → ℝ ↦ ∑ i : I, c k i * ξ i
      fun_prop
    obtain ⟨B, hB⟩ := hΞ.exists_bound_of_continuousOn hcont.continuousOn
    have hle : ∀ ξ ∈ Matrix.matrixPolyhedron G h, c k ⬝ᵥ ξ ≤ B := fun ξ hξ ↦
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB ξ hξ)
    obtain ⟨ηk, hη0, hηeq, _⟩ :=
      (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hne (c k) B).mp hle
    exact ⟨ηk, hη0, hηeq, le_rfl⟩
  choose η hη0 hηeq _ using hbranch
  let γ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ h ⬝ᵥ η k + d k
  refine ⟨γ, 0, η, fun k m ↦ hη0 k m, fun k ↦ ⟨?_, ?_⟩⟩
  · have hsup : h ⬝ᵥ η k + d k ≤ γ :=
      Finset.le_sup' (fun j ↦ h ⬝ᵥ η j + d j) (Finset.mem_univ k)
    linarith
  · simp [hηeq k]

private abbrev MomentDualVar (I M : Type*) (K : ℕ) : Type _ :=
  Unit ⊕ I ⊕ (Fin (K + 1) × M)

private abbrev MomentDualRow (I M : Type*) (K : ℕ) : Type _ :=
  (Fin (K + 1) × M) ⊕ Fin (K + 1) ⊕ (Fin (K + 1) × I) ⊕ (Fin (K + 1) × I)

private def packMomentDual {K : ℕ} (γ : ℝ) (lam : I → ℝ) (η : Fin (K + 1) → M → ℝ) :
    MomentDualVar I M K → ℝ
  | Sum.inl () => γ
  | Sum.inr (Sum.inl i) => lam i
  | Sum.inr (Sum.inr km) => η km.1 km.2

private def momentDualCost {K : ℕ} (μ : I → ℝ) : MomentDualVar I M K → ℝ
  | Sum.inl () => 1
  | Sum.inr (Sum.inl i) => μ i
  | Sum.inr (Sum.inr _) => 0

private def momentDualRHS {K : ℕ} (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) :
    MomentDualRow I M K → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl k) => d k
  | Sum.inr (Sum.inr (Sum.inl ki)) => c ki.1 ki.2
  | Sum.inr (Sum.inr (Sum.inr ki)) => -c ki.1 ki.2

private noncomputable def momentDualMatrix (G : Matrix M I ℝ) (h : M → ℝ) (K : ℕ) :
    Matrix (MomentDualRow I M K) (MomentDualVar I M K) ℝ :=
  Matrix.of fun r j ↦ by
    classical
    exact match r, j with
    | Sum.inl km, Sum.inr (Sum.inr km') => if km' = km then 1 else 0
    | Sum.inl _, _ => 0
    | Sum.inr (Sum.inl _), Sum.inl () => 1
    | Sum.inr (Sum.inl k), Sum.inr (Sum.inr km') => if km'.1 = k then -h km'.2 else 0
    | Sum.inr (Sum.inl _), _ => 0
    | Sum.inr (Sum.inr (Sum.inl ki)), Sum.inr (Sum.inl i') => if i' = ki.2 then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl ki)), Sum.inr (Sum.inr km') =>
        if km'.1 = ki.1 then G km'.2 ki.2 else 0
    | Sum.inr (Sum.inr (Sum.inl _)), _ => 0
    | Sum.inr (Sum.inr (Sum.inr ki)), Sum.inr (Sum.inl i') => if i' = ki.2 then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr ki)), Sum.inr (Sum.inr km') =>
        if km'.1 = ki.1 then -G km'.2 ki.2 else 0
    | Sum.inr (Sum.inr (Sum.inr _)), _ => 0

private lemma momentDualCost_dotProduct {K : ℕ} (μ : I → ℝ) (u : MomentDualVar I M K → ℝ) :
    momentDualCost μ ⬝ᵥ u =
      momentDualObj μ (u (Sum.inl ())) (fun i ↦ u (Sum.inr (Sum.inl i))) := by
  simp [dotProduct, momentDualCost, Fintype.sum_sum_type]

private lemma momentDualMatrix_mulVec_inl {K : ℕ} (G : Matrix M I ℝ) (h : M → ℝ)
    (u : MomentDualVar I M K → ℝ) (km : Fin (K + 1) × M) :
    (momentDualMatrix G h K *ᵥ u) (Sum.inl km) = u (Sum.inr (Sum.inr km)) := by
  classical
  simp [Matrix.mulVec, dotProduct, momentDualMatrix, Fintype.sum_sum_type]

private lemma momentDualMatrix_mulVec_inr_inl {K : ℕ} (G : Matrix M I ℝ) (h : M → ℝ)
    (u : MomentDualVar I M K → ℝ) (k : Fin (K + 1)) :
    (momentDualMatrix G h K *ᵥ u) (Sum.inr (Sum.inl k)) =
      u (Sum.inl ()) - h ⬝ᵥ (fun m ↦ u (Sum.inr (Sum.inr (k, m)))) := by
  classical
  simp [Matrix.mulVec, dotProduct, momentDualMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
    sub_eq_add_neg, neg_mul]

private lemma momentDualMatrix_mulVec_pos {K : ℕ} (G : Matrix M I ℝ) (h : M → ℝ)
    (u : MomentDualVar I M K → ℝ) (ki : Fin (K + 1) × I) :
    (momentDualMatrix G h K *ᵥ u) (Sum.inr (Sum.inr (Sum.inl ki))) =
      u (Sum.inr (Sum.inl ki.2)) +
        (Gᵀ *ᵥ (fun m ↦ u (Sum.inr (Sum.inr (ki.1, m))))) ki.2 := by
  classical
  simp [Matrix.mulVec, dotProduct, momentDualMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type]

private lemma momentDualMatrix_mulVec_neg {K : ℕ} (G : Matrix M I ℝ) (h : M → ℝ)
    (u : MomentDualVar I M K → ℝ) (ki : Fin (K + 1) × I) :
    (momentDualMatrix G h K *ᵥ u) (Sum.inr (Sum.inr (Sum.inr ki))) =
      -u (Sum.inr (Sum.inl ki.2)) -
        (Gᵀ *ᵥ (fun m ↦ u (Sum.inr (Sum.inr (ki.1, m))))) ki.2 := by
  classical
  simp [Matrix.mulVec, dotProduct, momentDualMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
    sub_eq_add_neg, neg_mul]

private lemma isUnrestrictedIneqPrimalFeasible_momentDualMatrix_iff
    {G : Matrix M I ℝ} {h : M → ℝ} {K : ℕ}
    {c : Fin (K + 1) → I → ℝ} {d : Fin (K + 1) → ℝ} {u : MomentDualVar I M K → ℝ} :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (momentDualMatrix G h K) (momentDualRHS c d) u ↔
      IsMomentDualFeasible G h c d
        (u (Sum.inl ()))
        (fun i ↦ u (Sum.inr (Sum.inl i)))
        (fun k m ↦ u (Sum.inr (Sum.inr (k, m)))) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isMomentDualFeasible_iff]
  refine ⟨fun hu ↦ ⟨fun k m ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩, fun ⟨hη0, hη⟩ r ↦ ?_⟩
  · have h1 := hu (Sum.inl (k, m))
    simpa [momentDualRHS, momentDualMatrix_mulVec_inl] using h1
  · have h2 := hu (Sum.inr (Sum.inl k))
    rw [momentDualRHS, momentDualMatrix_mulVec_inr_inl] at h2
    linarith
  · ext i
    have hpos := hu (Sum.inr (Sum.inr (Sum.inl (k, i))))
    have hneg := hu (Sum.inr (Sum.inr (Sum.inr (k, i))))
    rw [momentDualRHS, momentDualMatrix_mulVec_pos] at hpos
    rw [momentDualRHS, momentDualMatrix_mulVec_neg] at hneg
    rw [Pi.sub_apply]
    linarith
  · rcases r with ⟨k, m⟩ | k | ⟨k, i⟩ | ⟨k, i⟩
    · simpa [momentDualRHS, momentDualMatrix_mulVec_inl] using hη0 k m
    · rw [momentDualRHS, momentDualMatrix_mulVec_inr_inl]
      linarith [(hη k).1]
    · rw [momentDualRHS, momentDualMatrix_mulVec_pos]
      have heq := congrFun (hη k).2 i
      rw [Pi.sub_apply] at heq
      linarith
    · rw [momentDualRHS, momentDualMatrix_mulVec_neg]
      have heq := congrFun (hη k).2 i
      rw [Pi.sub_apply] at heq
      linarith

private lemma momentDualMatrix_transpose_mulVec_gamma {K : ℕ} (G : Matrix M I ℝ) (h : M → ℝ)
    (y : MomentDualRow I M K → ℝ) :
    ((momentDualMatrix G h K)ᵀ *ᵥ y) (Sum.inl ()) =
      ∑ k : Fin (K + 1), y (Sum.inr (Sum.inl k)) := by
  classical
  simp [Matrix.mulVec, dotProduct, momentDualMatrix, Fintype.sum_sum_type]

private lemma momentDualMatrix_transpose_mulVec_lam {K : ℕ} (G : Matrix M I ℝ) (h : M → ℝ)
    (y : MomentDualRow I M K → ℝ) (i : I) :
    ((momentDualMatrix G h K)ᵀ *ᵥ y) (Sum.inr (Sum.inl i)) =
      ∑ k : Fin (K + 1),
        (y (Sum.inr (Sum.inr (Sum.inl (k, i)))) -
          y (Sum.inr (Sum.inr (Sum.inr (k, i))))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, momentDualMatrix, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, Finset.sum_neg_distrib, zero_add, Finset.sum_sub_distrib]
  ring

private lemma momentDualMatrix_transpose_mulVec_eta {K : ℕ} (G : Matrix M I ℝ) (h : M → ℝ)
    (y : MomentDualRow I M K → ℝ) (k : Fin (K + 1)) (m : M) :
    ((momentDualMatrix G h K)ᵀ *ᵥ y) (Sum.inr (Sum.inr (k, m))) =
      y (Sum.inl (k, m)) - h m * y (Sum.inr (Sum.inl k)) +
        (G *ᵥ fun i ↦
          y (Sum.inr (Sum.inr (Sum.inl (k, i)))) -
            y (Sum.inr (Sum.inr (Sum.inr (k, i))))) m := by
  classical
  have hsum1 : (∑ x : Fin (K + 1), ∑ x_1 : M,
      if (k, m) = (x, x_1) then y (Sum.inl (x, x_1)) else 0) = y (Sum.inl (k, m)) := by
    rw [← Fintype.sum_prod_type', Finset.sum_ite_eq Finset.univ (k, m)]
    simp
  simp only [Matrix.mulVec, dotProduct, momentDualMatrix, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, neg_mul, hsum1, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma momentDualRHS_dotProduct {K : ℕ}
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) (y : MomentDualRow I M K → ℝ) :
    momentDualRHS c d ⬝ᵥ y =
      ∑ k : Fin (K + 1),
        (d k * y (Sum.inr (Sum.inl k)) +
          c k ⬝ᵥ fun i ↦
            y (Sum.inr (Sum.inr (Sum.inl (k, i)))) -
              y (Sum.inr (Sum.inr (Sum.inr (k, i))))) := by
  simp only [dotProduct, momentDualRHS, Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul,
    Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private lemma exists_discreteAmbiguityMeasure_of_momentDualOptimal
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {K : ℕ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ)
    {y : MomentDualRow I M K → ℝ}
    (hyFeas : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (momentDualMatrix G h K) (momentDualCost μ) y) :
    ∃ Q_star ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ,
      momentDualRHS c d ⬝ᵥ y ≤ ∫ ξ, piecewiseAffineLoss c d ξ ∂Q_star := by
  have hyEq := hyFeas.transpose_mulVec_eq
  have hyNonneg := hyFeas.nonneg
  let p : Fin (K + 1) → ℝ := fun k ↦ y (Sum.inr (Sum.inl k))
  let z : Fin (K + 1) → I → ℝ := fun k i ↦
    y (Sum.inr (Sum.inr (Sum.inl (k, i)))) - y (Sum.inr (Sum.inr (Sum.inr (k, i))))
  have hp0 : ∀ k, 0 ≤ p k := fun k ↦ hyNonneg (Sum.inr (Sum.inl k))
  have hp1 : ∑ k : Fin (K + 1), p k = 1 := by
    have hcol := congrFun hyEq (Sum.inl ())
    rw [momentDualMatrix_transpose_mulVec_gamma] at hcol
    simpa [p, momentDualCost] using hcol
  have hz_sum : ∑ k : Fin (K + 1), z k = μ := by
    ext i
    have hcol := congrFun hyEq (Sum.inr (Sum.inl i))
    rw [momentDualMatrix_transpose_mulVec_lam] at hcol
    simpa [z, momentDualCost, Finset.sum_apply] using hcol
  have hz_poly : ∀ k : Fin (K + 1), G *ᵥ z k ≤ p k • h := by
    intro k m
    have hcol := congrFun hyEq (Sum.inr (Sum.inr (k, m)))
    rw [momentDualMatrix_transpose_mulVec_eta] at hcol
    have hcost0 : (momentDualCost (M := M) (K := K) μ) (Sum.inr (Sum.inr (k, m))) = 0 := rfl
    rw [hcost0] at hcol
    have hslack0 : 0 ≤ y (Sum.inl (k, m)) := hyNonneg (Sum.inl (k, m))
    rw [Pi.smul_apply, smul_eq_mul]
    change (G *ᵥ z k) m ≤ p k * h m
    linarith
  let ξ_k : Fin (K + 1) → I → ℝ := fun k ↦ if p k = 0 then μ else (p k)⁻¹ • z k
  have hξ_mem : ∀ k, ξ_k k ∈ Matrix.matrixPolyhedron G h := by
    intro k
    dsimp only [ξ_k]
    split_ifs with hpk
    · exact hμ
    · have hp_pos : 0 < p k := lt_of_le_of_ne (hp0 k) (Ne.symm hpk)
      rw [Matrix.mem_matrixPolyhedron_iff]
      intro m
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      calc
        (p k)⁻¹ * (G *ᵥ z k) m ≤ (p k)⁻¹ * (p k * h m) :=
          mul_le_mul_of_nonneg_left (hz_poly k m) (inv_nonneg.mpr hp_pos.le)
        _ = h m := inv_mul_cancel_left₀ hpk (h m)
  have hpξ_eq : ∀ k, p k • ξ_k k = z k := by
    intro k
    dsimp only [ξ_k]
    split_ifs with hpk
    · have hz0 : G *ᵥ z k ≤ 0 := by simpa [hpk] using hz_poly k
      have hzk : z k = 0 :=
        eq_zero_of_mulVec_nonpos_of_isCompact_matrixPolyhedron hΞ ⟨μ, hμ⟩ hz0
      simp [hpk, hzk]
    · exact smul_inv_smul₀ hpk (z k)
  have hξ_mean : ∑ k : Fin (K + 1), p k • ξ_k k = μ := by
    simpa [hpξ_eq] using hz_sum
  refine ⟨discreteAmbiguityMeasure p ξ_k,
    discreteAmbiguityMeasure_mem_meanSupportAmbiguitySet hp0 hp1 hξ_mem hξ_mean, ?_⟩
  rw [momentDualRHS_dotProduct]
  change ∑ k : Fin (K + 1), (d k * p k + c k ⬝ᵥ z k) ≤
    ∫ ξ, piecewiseAffineLoss c d ξ ∂discreteAmbiguityMeasure p ξ_k
  rw [integral_discreteAmbiguityMeasure hp0 ξ_k (piecewiseAffineLoss c d)]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hbranch : p k * (c k ⬝ᵥ ξ_k k + d k) ≤ p k * piecewiseAffineLoss c d (ξ_k k) :=
    mul_le_mul_of_nonneg_left (le_piecewiseAffineLoss c d (ξ_k k) k) (hp0 k)
  have hterm : d k * p k + c k ⬝ᵥ z k = p k * (c k ⬝ᵥ ξ_k k + d k) := by
    rw [← hpξ_eq k, dotProduct_smul, smul_eq_mul]
    ring
  exact hterm.trans_le hbranch

/-- **Strong moment duality with simultaneous primal `max` and dual `min` attainment**:
over a compact polyhedron `Matrix.matrixPolyhedron G h` containing `μ`, there exist a finitely
supported worst-case probability measure
`Q_star ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ` and optimal dual variables
`(γ, lam, η)` satisfying `IsMomentDualFeasible G h c d γ lam η` that simultaneously attain the
primal maximum and dual minimum with zero duality gap. -/
theorem exists_primal_max_and_momentDual_min {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {K : ℕ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) :
    ∃ (Q_star : Measure (I → ℝ)) (γ : ℝ) (lam : I → ℝ) (η : Fin (K + 1) → M → ℝ),
      Q_star ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ ∧
      IsMomentDualFeasible G h c d γ lam η ∧
      IsGreatest
        ((fun Q : Measure (I → ℝ) ↦ ∫ ξ, piecewiseAffineLoss c d ξ ∂Q) ''
          meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ)
        (∫ ξ, piecewiseAffineLoss c d ξ ∂Q_star) ∧
      IsLeast
        {v : ℝ | ∃ (γ' : ℝ) (lam' : I → ℝ) (η' : Fin (K + 1) → M → ℝ),
          IsMomentDualFeasible G h c d γ' lam' η' ∧ v = momentDualObj μ γ' lam'}
        (momentDualObj μ γ lam) ∧
      ∫ ξ, piecewiseAffineLoss c d ξ ∂Q_star = momentDualObj μ γ lam := by
  let A := momentDualMatrix G h K
  let b : MomentDualRow I M K → ℝ := momentDualRHS c d
  let cost : MomentDualVar I M K → ℝ := momentDualCost μ
  have hP : ∃ u, LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b u := by
    obtain ⟨γ₀, lam₀, η₀, hfeas₀⟩ := exists_isMomentDualFeasible_of_isCompact hΞ ⟨μ, hμ⟩ c d
    refine ⟨packMomentDual γ₀ lam₀ η₀, ?_⟩
    rw [isUnrestrictedIneqPrimalFeasible_momentDualMatrix_iff]
    exact hfeas₀
  have hbdd : BddBelow ((cost ⬝ᵥ ·) ''
      {u | LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b u}) := by
    refine ⟨∫ ξ, piecewiseAffineLoss c d ξ ∂Measure.dirac μ, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    change ∫ ξ, piecewiseAffineLoss c d ξ ∂Measure.dirac μ ≤ momentDualCost μ ⬝ᵥ u
    rw [momentDualCost_dotProduct]
    exact expected_piecewiseAffineLoss_le_momentDualObj_of_isCompact hΞ
      (dirac_mem_meanSupportAmbiguitySet hμ)
      (isUnrestrictedIneqPrimalFeasible_momentDualMatrix_iff.mp hu)
  obtain ⟨u, y, huOpt, hyOpt, hLP_eq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow hP hbdd
  let γ : ℝ := u (Sum.inl ())
  let lam : I → ℝ := fun i ↦ u (Sum.inr (Sum.inl i))
  let η : Fin (K + 1) → M → ℝ := fun k m ↦ u (Sum.inr (Sum.inr (k, m)))
  have hdual : IsMomentDualFeasible G h c d γ lam η :=
    isUnrestrictedIneqPrimalFeasible_momentDualMatrix_iff.mp huOpt.isUnrestrictedIneqPrimalFeasible
  obtain ⟨Q_star, hQ_mem, hRHS_le⟩ :=
    exists_discreteAmbiguityMeasure_of_momentDualOptimal hΞ hμ c d
      hyOpt.isUnrestrictedIneqDualFeasible
  have hQ_ge : momentDualObj μ γ lam ≤ ∫ ξ, piecewiseAffineLoss c d ξ ∂Q_star := by
    have hcost_u : cost ⬝ᵥ u = momentDualObj μ γ lam := momentDualCost_dotProduct μ u
    linarith
  have hQ_le : ∫ ξ, piecewiseAffineLoss c d ξ ∂Q_star ≤ momentDualObj μ γ lam :=
    expected_piecewiseAffineLoss_le_momentDualObj_of_isCompact hΞ hQ_mem hdual
  have hValEq : ∫ ξ, piecewiseAffineLoss c d ξ ∂Q_star = momentDualObj μ γ lam :=
    le_antisymm hQ_le hQ_ge
  refine ⟨Q_star, γ, lam, η, hQ_mem, hdual, ?_, ?_, hValEq⟩
  · refine ⟨⟨Q_star, hQ_mem, rfl⟩, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    rw [hValEq]
    exact expected_piecewiseAffineLoss_le_momentDualObj_of_isCompact hΞ hQ hdual
  · refine ⟨⟨γ, lam, η, hdual, rfl⟩, ?_⟩
    rintro _ ⟨γ', lam', η', hdual', rfl⟩
    rw [← hValEq]
    exact expected_piecewiseAffineLoss_le_momentDualObj_of_isCompact hΞ hQ_mem hdual'

/-- **Strong moment duality optimal-value reformulation**: when `Matrix.matrixPolyhedron G h` is
compact and contains `μ`, `worstCaseExpectedLoss (Matrix.matrixPolyhedron G h) μ c d` equals the
infimum of `momentDualObj μ γ lam` over all `(γ, lam, η)` satisfying
`IsMomentDualFeasible G h c d γ lam η`. -/
theorem worstCaseExpectedLoss_eq_sInf_momentDualObj {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    {K : ℕ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) :
    worstCaseExpectedLoss (Matrix.matrixPolyhedron G h) μ c d =
      sInf {v : ℝ | ∃ (γ : ℝ) (lam : I → ℝ) (η : Fin (K + 1) → M → ℝ),
        IsMomentDualFeasible G h c d γ lam η ∧ v = momentDualObj μ γ lam} := by
  obtain ⟨Q_star, γ, lam, η, _, _, hMax, hMin, hEq⟩ :=
    exists_primal_max_and_momentDual_min hΞ hμ c d
  rw [worstCaseExpectedLoss_def, hMax.csSup_eq, hMin.csInf_eq, hEq]

/-- **Slater-condition strong moment duality corollary**: when `Matrix.matrixPolyhedron G h` is
compact and `∀ m : M, (G *ᵥ μ) m < h m`, the worst-case expected piecewise-affine loss equals the
infimal moment dual objective value. -/
theorem worstCaseExpectedLoss_eq_sInf_momentDualObj_of_strict {G : Matrix M I ℝ} {h : M → ℝ}
    {μ : I → ℝ} {K : ℕ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hlt : ∀ m : M, (G *ᵥ μ) m < h m)
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) :
    worstCaseExpectedLoss (Matrix.matrixPolyhedron G h) μ c d =
      sInf {v : ℝ | ∃ (γ : ℝ) (lam : I → ℝ) (η : Fin (K + 1) → M → ℝ),
        IsMomentDualFeasible G h c d γ lam η ∧ v = momentDualObj μ γ lam} :=
  worstCaseExpectedLoss_eq_sInf_momentDualObj hΞ (mem_matrixPolyhedron_of_lt hlt) c d

/-- **Slater-condition strong moment duality with simultaneous attainment**: when
`Matrix.matrixPolyhedron G h` is compact and `∀ m : M, (G *ᵥ μ) m < h m`, there exist a finitely
supported worst-case probability measure `Q_star` and optimal dual variables `(γ, lam, η)`
attaining the primal maximum and dual minimum with zero duality gap. -/
theorem exists_primal_max_and_momentDual_min_of_strict {G : Matrix M I ℝ} {h : M → ℝ}
    {μ : I → ℝ} {K : ℕ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hlt : ∀ m : M, (G *ᵥ μ) m < h m)
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) :
    ∃ (Q_star : Measure (I → ℝ)) (γ : ℝ) (lam : I → ℝ) (η : Fin (K + 1) → M → ℝ),
      Q_star ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ ∧
      IsMomentDualFeasible G h c d γ lam η ∧
      IsGreatest
        ((fun Q : Measure (I → ℝ) ↦ ∫ ξ, piecewiseAffineLoss c d ξ ∂Q) ''
          meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ)
        (∫ ξ, piecewiseAffineLoss c d ξ ∂Q_star) ∧
      IsLeast
        {v : ℝ | ∃ (γ' : ℝ) (lam' : I → ℝ) (η' : Fin (K + 1) → M → ℝ),
          IsMomentDualFeasible G h c d γ' lam' η' ∧ v = momentDualObj μ γ' lam'}
        (momentDualObj μ γ lam) ∧
      ∫ ξ, piecewiseAffineLoss c d ξ ∂Q_star = momentDualObj μ γ lam :=
  exists_primal_max_and_momentDual_min hΞ (mem_matrixPolyhedron_of_lt hlt) c d

end MomentDuality

section PrimalBoundedness

/-- When `Matrix.matrixPolyhedron G h` is compact and contains `μ`, the primal expected-loss image
over `meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ` is nonempty and bounded above. -/
theorem bddAbove_expected_piecewiseAffineLoss_image {I M : Type*} [Fintype I] [Finite M]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    {K : ℕ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) :
    (((fun Q : Measure (I → ℝ) ↦ ∫ ξ, piecewiseAffineLoss c d ξ ∂Q) ''
      meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ).Nonempty) ∧
      BddAbove ((fun Q : Measure (I → ℝ) ↦ ∫ ξ, piecewiseAffineLoss c d ξ ∂Q) ''
        meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ) := by
  let _ : Fintype M := Fintype.ofFinite M
  refine ⟨⟨∫ ξ, piecewiseAffineLoss c d ξ ∂Measure.dirac μ,
    Measure.dirac μ, dirac_mem_meanSupportAmbiguitySet hμ, rfl⟩, ?_⟩
  obtain ⟨γ, lam, η, hdual⟩ := exists_isMomentDualFeasible_of_isCompact hΞ ⟨μ, hμ⟩ c d
  refine ⟨momentDualObj μ γ lam, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact expected_piecewiseAffineLoss_le_momentDualObj_of_isCompact hΞ hQ hdual

end PrimalBoundedness

end Papers.arxiv_2103_04166
