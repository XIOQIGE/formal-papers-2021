module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, Nik Weaver, "Lipschitz Bernoulli
   utility functions", arXiv:2104.11205, https://arxiv.org/abs/2104.11205, DOI:
   https://doi.org/10.1287/moor.2022.1270. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Calculus.Rademacher

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Section 3.5: Portfolio Optimization, Rademacher Differentiability, and Clarke Calculus

Formalizes Section 3.5 ("Advantages of Lipschitz Bernoulli utilities", lines 675--739) of
Ok & Weaver, *Lipschitz Bernoulli utility functions* (`arXiv:2104.11205v1`):

1. Almost everywhere differentiability of Lipschitz utilities on positive-measure subsets of
   $\mathbb{R}^n$ via Rademacher's theorem.
2. Portfolio expected utility
   $F(\alpha) = \int_{\mathbb{R}^n} u(\alpha \cdot a)\,\mu(\mathrm{d}a)$
   for a bounded-support probability measure $\mu$ on $\mathbb{R}^n$, integrability, and the
   global Lipschitz bound with constant $L \int \|a\|\,\mu(\mathrm{d}a)$.
3. Interior budget optimality $0 \in \partial F(\alpha^*)$ together with a boundary maximizer
   counterexample showing why an interior condition is needed.
4. Clarke's finite-dimensional limiting-gradient formula
   $\partial F(\alpha^*) = \mathrm{co}\{\lim \nabla F(\alpha_m)\}$ and its Carathéodory
   $(n+1)$-sequence approximation of $0 \in \partial F(\alpha^*)$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2104_11205

/-! ### 1. Almost Everywhere Differentiability on Euclidean Space -/

section Rademacher

/-- By Rademacher's theorem, every globally Lipschitz function on `EuclideanSpace ℝ (Fin n)` is
Fréchet differentiable almost everywhere with respect to Lebesgue measure. -/
theorem rademacher_ae_differentiableAt {n : ℕ} {L : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzWith L u) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, DifferentiableAt ℝ u x :=
  hu.ae_differentiableAt

/-- A globally Lipschitz function on `EuclideanSpace ℝ (Fin n)` is Fréchet differentiable at
almost every point of any positive-measure subset `A`, and `volume.restrict A` is nonzero. -/
theorem rademacher_ae_differentiableAt_on {n : ℕ} {L : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzWith L u)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_pos : 0 < volume A) :
    NeZero (volume.restrict A) ∧
      ∀ᵐ x ∂(volume.restrict A), DifferentiableAt ℝ u x := by
  refine ⟨⟨fun h ↦ hA_pos.ne' ?_⟩, ?_⟩
  · simpa [Measure.restrict_apply_univ] using congrArg (fun m ↦ m Set.univ) h
  · exact ae_restrict_of_ae (rademacher_ae_differentiableAt hu)

/-- A function that is locally Lipschitz on an open subset `O` of `EuclideanSpace ℝ (Fin n)` is
Fréchet differentiable at almost every point of `O`. -/
theorem rademacher_ae_differentiableAt_of_locallyLipschitzOn {n : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyLipschitzOn O u) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ∈ O → DifferentiableAt ℝ u x :=
  hu.ae_differentiableAt_of_mem hO

/-- A function that is Lipschitz on a positive-measure measurable subset `A` of
`EuclideanSpace ℝ (Fin n)` is differentiable within `A` almost everywhere on `A`. -/
theorem rademacher_ae_differentiableWithinAt_on {n : ℕ} {L : ℝ≥0}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hA_pos : 0 < volume A)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzOnWith L u A) :
    NeZero (volume.restrict A) ∧
      ∀ᵐ x ∂(volume.restrict A), DifferentiableWithinAt ℝ u A x := by
  refine ⟨⟨fun h ↦ hA_pos.ne' ?_⟩, hu.ae_differentiableWithinAt hA⟩
  simpa [Measure.restrict_apply_univ] using congrArg (fun m ↦ m Set.univ) h

end Rademacher

/-! ### 2. Portfolio Expected Utility and Global Lipschitz Bound -/

section PortfolioUtility

/-- On `EuclideanSpace ℝ (Fin n)`, boundedness of the support of a probability measure `μ` is
equivalent to the existence of a closed ball centered at `0` whose complement has `μ`-measure
zero. -/
theorem isBounded_support_iff_exists_closedBall_compl_eq_zero {n : ℕ}
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    Bornology.IsBounded (μ : Measure (EuclideanSpace ℝ (Fin n))).support ↔
      ∃ R : ℝ, (μ : Measure (EuclideanSpace ℝ (Fin n))) (Metric.closedBall 0 R)ᶜ = 0 := by
  constructor
  · intro hbd
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    refine ⟨R, measure_mono_null (Set.compl_subset_compl.mpr hR) ?_⟩
    exact Measure.measure_compl_support
  · rintro ⟨R, hR⟩
    have hsub : (μ : Measure (EuclideanSpace ℝ (Fin n))).support ⊆ Metric.closedBall 0 R :=
      Measure.support_subset_of_isClosed Metric.isClosed_closedBall (mem_ae_iff.mpr hR)
    exact Metric.isBounded_closedBall.subset hsub

/-- A bounded-support probability measure on `EuclideanSpace ℝ (Fin n)` assigns full measure to
`Metric.closedBall 0 R` for some nonnegative radius `R ≥ 0`. -/
theorem exists_nonneg_closedBall_compl_eq_zero_of_isBounded_support {n : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hsupp : Bornology.IsBounded (μ : Measure (EuclideanSpace ℝ (Fin n))).support) :
    ∃ R : ℝ, 0 ≤ R ∧ (μ : Measure (EuclideanSpace ℝ (Fin n))) (Metric.closedBall 0 R)ᶜ = 0 := by
  obtain ⟨R, hR⟩ := (isBounded_support_iff_exists_closedBall_compl_eq_zero μ).mp hsupp
  refine ⟨max R 0, le_max_right R 0, measure_mono_null ?_ hR⟩
  exact Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (le_max_left R 0))

/-- Expected portfolio utility $F(\alpha) = \int u(\langle \alpha, a \rangle)\,\mu(\mathrm{d}a)$
for portfolio weights `α : EuclideanSpace ℝ (Fin n)`, Bernoulli utility `u : ℝ → ℝ`, and return
distribution `μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))`. -/
def portfolioUtility {n : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (u : ℝ → ℝ) (α : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ a, u (inner ℝ α a) ∂(μ : Measure (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `portfolioUtility`. -/
theorem portfolioUtility_def {n : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (u : ℝ → ℝ) :
    portfolioUtility μ u =
      fun α ↦ ∫ a, u (inner ℝ α a) ∂(μ : Measure (EuclideanSpace ℝ (Fin n))) := by
  funext α
  rw [portfolioUtility]

/-- Pointwise evaluation formula for `portfolioUtility`. -/
@[simp]
theorem portfolioUtility_apply {n : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (u : ℝ → ℝ) (α : EuclideanSpace ℝ (Fin n)) :
    portfolioUtility μ u α =
      ∫ a, u (inner ℝ α a) ∂(μ : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [portfolioUtility]

/-- If `μ` is a probability measure on `EuclideanSpace ℝ (Fin n)` with bounded support, then the
Euclidean norm `a ↦ ‖a‖` is `μ`-integrable. -/
theorem integrable_portfolio_norm {n : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hsupp : Bornology.IsBounded (μ : Measure (EuclideanSpace ℝ (Fin n))).support) :
    Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ ‖a‖)
      (μ : Measure (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨R, hR0, hR⟩ := exists_nonneg_closedBall_compl_eq_zero_of_isBounded_support hsupp
  refine Integrable.of_bound (continuous_norm.aestronglyMeasurable) R ?_
  filter_upwards [mem_ae_iff.mpr hR] with a ha
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a), Metric.mem_closedBall,
    dist_zero_right] using ha

/-- If `μ` is a probability measure on `EuclideanSpace ℝ (Fin n)` with bounded support and
`u : ℝ → ℝ` is continuous, then `a ↦ u (inner ℝ α a)` is `μ`-integrable for every portfolio
`α`. -/
theorem integrable_u_inner {n : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hsupp : Bornology.IsBounded (μ : Measure (EuclideanSpace ℝ (Fin n))).support)
    {u : ℝ → ℝ} (hu : Continuous u) (α : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ u (inner ℝ α a))
      (μ : Measure (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨R, _, hR⟩ := exists_nonneg_closedBall_compl_eq_zero_of_isBounded_support hsupp
  have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin n) ↦ u (inner ℝ α a)) :=
    hu.comp (continuous_const.inner continuous_id)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
      hcont.continuousOn
  refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.mpr hR] with a ha
  exact hC a ha

/-- Lipschitz inequality for `portfolioUtility`: for `L`-Lipschitz `u` and bounded-support `μ`,
`|portfolioUtility μ u α - portfolioUtility μ u β| ≤ (L * ∫ ‖a‖ dμ) * ‖α - β‖`. -/
theorem abs_portfolioUtility_sub_le {n : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hsupp : Bornology.IsBounded (μ : Measure (EuclideanSpace ℝ (Fin n))).support)
    {L : ℝ≥0} {u : ℝ → ℝ} (hu : LipschitzWith L u)
    (α β : EuclideanSpace ℝ (Fin n)) :
    |portfolioUtility μ u α - portfolioUtility μ u β| ≤
      ((L : ℝ) * ∫ a, ‖a‖ ∂(μ : Measure (EuclideanSpace ℝ (Fin n)))) * ‖α - β‖ := by
  let m : Measure (EuclideanSpace ℝ (Fin n)) := (μ : Measure (EuclideanSpace ℝ (Fin n)))
  have hα : Integrable (fun a ↦ u (inner ℝ α a)) m := integrable_u_inner hsupp hu.continuous α
  have hβ : Integrable (fun a ↦ u (inner ℝ β a)) m := integrable_u_inner hsupp hu.continuous β
  have hnorm : Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ ‖a‖) m :=
    integrable_portfolio_norm hsupp
  calc |portfolioUtility μ u α - portfolioUtility μ u β|
      = |∫ a, (u (inner ℝ α a) - u (inner ℝ β a)) ∂m| := by
        rw [portfolioUtility_apply, portfolioUtility_apply, ← integral_sub hα hβ]
    _ ≤ ∫ a, |u (inner ℝ α a) - u (inner ℝ β a)| ∂m := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun a ↦ u (inner ℝ α a) - u (inner ℝ β a))
    _ ≤ ∫ a, ((L : ℝ) * ‖α - β‖) * ‖a‖ ∂m := by
        refine integral_mono (hα.sub hβ).abs (hnorm.const_mul _) fun a ↦ ?_
        have h1 :
            |u (inner ℝ α a) - u (inner ℝ β a)| ≤ (L : ℝ) * |inner ℝ α a - inner ℝ β a| := by
          simpa [Real.dist_eq] using hu.dist_le_mul (inner ℝ α a) (inner ℝ β a)
        have h2 : |inner ℝ α a - inner ℝ β a| ≤ ‖α - β‖ * ‖a‖ := by
          rw [← inner_sub_left]
          exact abs_real_inner_le_norm (α - β) a
        calc |u (inner ℝ α a) - u (inner ℝ β a)|
            ≤ (L : ℝ) * |inner ℝ α a - inner ℝ β a| := h1
          _ ≤ (L : ℝ) * (‖α - β‖ * ‖a‖) := mul_le_mul_of_nonneg_left h2 L.coe_nonneg
          _ = ((L : ℝ) * ‖α - β‖) * ‖a‖ := (mul_assoc _ _ _).symm
    _ = ((L : ℝ) * ∫ a, ‖a‖ ∂m) * ‖α - β‖ := by
        rw [integral_const_mul]
        ring

/-- Global Lipschitz continuity of `portfolioUtility μ u` with Lipschitz constant
`Real.toNNReal ((L : ℝ) * ∫ a, ‖a‖ ∂(μ : Measure _))`. -/
theorem lipschitzWith_portfolioUtility {n : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hsupp : Bornology.IsBounded (μ : Measure (EuclideanSpace ℝ (Fin n))).support)
    {L : ℝ≥0} {u : ℝ → ℝ} (hu : LipschitzWith L u) :
    LipschitzWith (Real.toNNReal
      ((L : ℝ) * ∫ a, ‖a‖ ∂(μ : Measure (EuclideanSpace ℝ (Fin n)))))
      (portfolioUtility μ u) := by
  refine LipschitzWith.of_dist_le_mul fun α β ↦ ?_
  have hnonneg : 0 ≤ (L : ℝ) * ∫ a, ‖a‖ ∂(μ : Measure (EuclideanSpace ℝ (Fin n))) :=
    mul_nonneg L.coe_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [Real.coe_toNNReal _ hnonneg, Real.dist_eq, dist_eq_norm]
  exact abs_portfolioUtility_sub_le hsupp hu α β

/-- Every portfolio `α` is a point of local Lipschitz continuity for `portfolioUtility μ u` when
`μ` has bounded support and `u` is Lipschitz. -/
theorem isLocallyLipschitzAt_portfolioUtility {n : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hsupp : Bornology.IsBounded (μ : Measure (EuclideanSpace ℝ (Fin n))).support)
    {L : ℝ≥0} {u : ℝ → ℝ} (hu : LipschitzWith L u)
    (α : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsLocallyLipschitzAt (portfolioUtility μ u) α :=
  VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp
    (lipschitzWith_portfolioUtility hsupp hu).locallyLipschitz α

end PortfolioUtility

/-! ### 3. Portfolio Optimality and Boundary Counterexample -/

section Optimality

/-- The budget set `{α : EuclideanSpace ℝ (Fin n) | inner ℝ π α ≤ W}` for price vector `π` and
wealth `W`. -/
def budgetSet {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) (W : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {α | inner ℝ π α ≤ W}

/-- Definitional unfolding of `budgetSet`. -/
theorem budgetSet_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) (W : ℝ) :
    budgetSet π W = {α | inner ℝ π α ≤ W} := by
  rw [budgetSet]

/-- Membership characterization for `budgetSet`. -/
@[simp]
theorem mem_budgetSet_iff {n : ℕ} {π α : EuclideanSpace ℝ (Fin n)} {W : ℝ} :
    α ∈ budgetSet π W ↔ inner ℝ π α ≤ W := by
  rw [budgetSet_def]
  rfl

/-- Any portfolio strictly satisfying the budget inequality `inner ℝ π α < W` lies in the
interior of `budgetSet π W`. -/
theorem mem_interior_budgetSet_of_lt {n : ℕ} {π α : EuclideanSpace ℝ (Fin n)} {W : ℝ}
    (hlt : inner ℝ π α < W) : α ∈ interior (budgetSet π W) := by
  have hopen : IsOpen {β : EuclideanSpace ℝ (Fin n) | inner ℝ π β < W} :=
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hsub : {β : EuclideanSpace ℝ (Fin n) | inner ℝ π β < W} ⊆ budgetSet π W :=
    fun _ hβ ↦ mem_budgetSet_iff.mpr hβ.le
  exact interior_maximal hsub hopen hlt

/-- For nonzero price vector `π`, a portfolio lies in `interior (budgetSet π W)` if and only if
the budget inequality holds strictly. -/
theorem mem_interior_budgetSet_iff {n : ℕ} {π α : EuclideanSpace ℝ (Fin n)} {W : ℝ}
    (hπ : π ≠ 0) : α ∈ interior (budgetSet π W) ↔ inner ℝ π α < W := by
  refine ⟨fun hint ↦ ?_, mem_interior_budgetSet_of_lt⟩
  by_contra! hle
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let t : ℝ := r / (2 * ‖π‖)
  have ht_pos : 0 < t := div_pos hr (by positivity)
  have hmem : α + t • π ∈ budgetSet π W := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖π‖ = r / 2 := by
      dsimp [t]
      field_simp [norm_ne_zero_iff.mpr hπ]
    rw [hmul]
    exact half_lt_self hr
  have hcalc : inner ℝ π (α + t • π) = inner ℝ π α + t * ‖π‖ ^ 2 := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hpos : 0 < t * ‖π‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos (norm_pos_iff.mpr hπ))
  linarith [mem_budgetSet_iff.mp hmem]

/-- If `αStar` maximizes `portfolioUtility μ u` on `budgetSet π W` and lies in
`interior (budgetSet π W)`, then `0` belongs to the Clarke generalized gradient of
`portfolioUtility μ u` at `αStar`. -/
theorem zero_mem_clarkeSubdiff_portfolio_of_interior_max {n : ℕ}
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (u : ℝ → ℝ)
    (π αStar : EuclideanSpace ℝ (Fin n)) (W : ℝ)
    (hmax : IsMaxOn (portfolioUtility μ u) (budgetSet π W) αStar)
    (hint : αStar ∈ interior (budgetSet π W)) :
    (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ∈
      VariationalAnalysis.clarkeSubdiff (portfolioUtility μ u) αStar :=
  VariationalAnalysis.zero_mem_clarkeSubdiff_of_isLocalMax
    (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hint))

/-- If `αStar` maximizes `portfolioUtility μ u` on `budgetSet π W` with strict budget inequality
`inner ℝ π αStar < W`, then `0 ∈ clarkeSubdiff (portfolioUtility μ u) αStar`. -/
theorem zero_mem_clarkeSubdiff_portfolio_of_lt_budget {n : ℕ}
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (u : ℝ → ℝ)
    (π αStar : EuclideanSpace ℝ (Fin n)) (W : ℝ)
    (hmax : IsMaxOn (portfolioUtility μ u) (budgetSet π W) αStar)
    (hlt : inner ℝ π αStar < W) :
    (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ∈
      VariationalAnalysis.clarkeSubdiff (portfolioUtility μ u) αStar :=
  zero_mem_clarkeSubdiff_portfolio_of_interior_max μ u π αStar W hmax
    (mem_interior_budgetSet_of_lt hlt)

/-- Boundary maximizer counterexample: with `n = 1`, `π = 1`, `W = 1`, `μ = δ₁`, and `u = id`,
`α* = 1` maximizes `portfolioUtility μ u` on `budgetSet π W` with `inner ℝ π α* = W`, yet
`0 ∉ clarkeSubdiff (portfolioUtility μ u) α*`. -/
theorem portfolio_boundary_max_zero_notMem_clarkeSubdiff :
    ∃ (π αStar : EuclideanSpace ℝ (Fin 1)) (W : ℝ)
      (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) (u : ℝ → ℝ),
      0 < W ∧
      Bornology.IsBounded (μ : Measure (EuclideanSpace ℝ (Fin 1))).support ∧
      LipschitzWith 1 u ∧
      αStar ∈ budgetSet π W ∧
      inner ℝ π αStar = W ∧
      IsMaxOn (portfolioUtility μ u) (budgetSet π W) αStar ∧
      (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) ∉
        VariationalAnalysis.clarkeSubdiff (portfolioUtility μ u) αStar := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
    ⟨Measure.dirac e, Measure.dirac.isProbabilityMeasure⟩
  have hinner_self : inner ℝ e e = (1 : ℝ) := by
    simp [e]
  have hF : ∀ α : EuclideanSpace ℝ (Fin 1), portfolioUtility μ id α = inner ℝ α e := by
    intro α
    rw [portfolioUtility_apply]
    change ∫ a, inner ℝ α a ∂Measure.dirac e = inner ℝ α e
    exact integral_dirac (fun a ↦ inner ℝ α a) e
  have hsupp : Bornology.IsBounded (μ : Measure (EuclideanSpace ℝ (Fin 1))).support := by
    rw [isBounded_support_iff_exists_closedBall_compl_eq_zero]
    refine ⟨1, ?_⟩
    change Measure.dirac e (Metric.closedBall 0 1)ᶜ = 0
    rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]
    simp [e, Metric.mem_closedBall, dist_zero_right]
  refine ⟨e, e, 1, μ, id, zero_lt_one, hsupp, LipschitzWith.id, ?_, hinner_self, ?_, ?_⟩
  · rw [mem_budgetSet_iff, hinner_self]
  · intro α hα
    change portfolioUtility μ id α ≤ portfolioUtility μ id e
    rw [hF α, hF e, hinner_self, real_inner_comm]
    exact mem_budgetSet_iff.mp hα
  · intro h0
    have hdir := (VariationalAnalysis.mem_clarkeSubdiff_iff.mp h0) (-e)
    have hconst : (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        (((portfolioUtility μ id (p.1 + p.2 • (-e)) - portfolioUtility μ id p.1) /
          p.2 : ℝ) : EReal)) =ᶠ[𝓝 e ×ˢ 𝓝[>] (0 : ℝ)] fun _ ↦ ((-1 : ℝ) : EReal) := by
      filter_upwards [Filter.prod_mem_prod Filter.univ_mem
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))] with p hp
      have ht : p.2 ≠ 0 := ne_of_gt hp.2
      rw [hF (p.1 + p.2 • (-e)), hF p.1, inner_add_left, inner_smul_left, inner_neg_left,
        hinner_self]
      simp [ht]
    have hlim : VariationalAnalysis.clarkeDirDeriv (portfolioUtility μ id) e (-e) ≤
        ((-1 : ℝ) : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_congr hconst, Filter.limsup_const]
    have hcontra : ((0 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) := by
      simpa using hdir.trans hlim
    rw [EReal.coe_le_coe_iff] at hcontra
    linarith

/-- Explicit negation of the literal unconstrained Section 3.5 first-order claim on `Fin 1`:
without an interior-maximizer hypothesis, `αStar ∈ budgetSet π W` and `IsMaxOn` do not imply
`0 ∈ clarkeSubdiff (portfolioUtility μ u) αStar`. -/
theorem not_portfolio_literal :
    ¬ ∀ (π αStar : EuclideanSpace ℝ (Fin 1)) (W : ℝ)
      (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) (u : ℝ → ℝ),
      0 < W →
      Bornology.IsBounded (μ : Measure (EuclideanSpace ℝ (Fin 1))).support →
      (∃ L : ℝ≥0, LipschitzWith L u) →
      αStar ∈ budgetSet π W →
      IsMaxOn (portfolioUtility μ u) (budgetSet π W) αStar →
      (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) ∈
        VariationalAnalysis.clarkeSubdiff (portfolioUtility μ u) αStar := by
  intro H
  obtain ⟨π, αStar, W, μ, u, hW, hsupp, hu, hmem, -, hmax, hnot⟩ :=
    portfolio_boundary_max_zero_notMem_clarkeSubdiff
  exact hnot (H π αStar W μ u hW hsupp ⟨1, hu⟩ hmem hmax)

end Optimality

/-! ### 4. Clarke's Generalized Gradient Formula and Carathéodory Approximation -/

section ClarkeFormula

/-- The set of limiting gradients `LimGrads O F αStar` consisting of limits of `fderiv ℝ F (α m)`
along sequences `α m ∈ O` of differentiability points converging to `αStar`. -/
def limitingGrads {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (αStar : EuclideanSpace ℝ (Fin n)) :
    Set (StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :=
  {ξ | ∃ α : ℕ → EuclideanSpace ℝ (Fin n),
    (∀ m, α m ∈ O ∧ DifferentiableAt ℝ F (α m)) ∧
    Tendsto α atTop (𝓝 αStar) ∧
    Tendsto (fun m ↦ fderiv ℝ F (α m)) atTop (𝓝 ξ)}

/-- Definitional unfolding of `limitingGrads`. -/
theorem limitingGrads_def {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (αStar : EuclideanSpace ℝ (Fin n)) :
    limitingGrads O F αStar =
      {ξ | ∃ α : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ m, α m ∈ O ∧ DifferentiableAt ℝ F (α m)) ∧
        Tendsto α atTop (𝓝 αStar) ∧
        Tendsto (fun m ↦ fderiv ℝ F (α m)) atTop (𝓝 ξ)} := by
  rw [limitingGrads]

/-- Membership characterization for `limitingGrads`. -/
@[simp]
theorem mem_limitingGrads_iff {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {αStar : EuclideanSpace ℝ (Fin n)}
    {ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))} :
    ξ ∈ limitingGrads O F αStar ↔
      ∃ α : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ m, α m ∈ O ∧ DifferentiableAt ℝ F (α m)) ∧
        Tendsto α atTop (𝓝 αStar) ∧
        Tendsto (fun m ↦ fderiv ℝ F (α m)) atTop (𝓝 ξ) := by
  rw [limitingGrads_def]
  rfl

/-- Every limiting gradient in `limitingGrads O F αStar` lies in `clarkeSubdiff F αStar` when `F`
is locally Lipschitz at `αStar`. -/
theorem limitingGrads_subset_clarkeSubdiff {n : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {αStar : EuclideanSpace ℝ (Fin n)}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F αStar) :
    limitingGrads O F αStar ⊆ VariationalAnalysis.clarkeSubdiff F αStar := by
  rintro ξ hξ v
  obtain ⟨α, hαO, hα_lim, hfderiv_lim⟩ := mem_limitingGrads_iff.mp hξ
  obtain ⟨K, hK⟩ := hF
  set d : ℝ := (VariationalAnalysis.clarkeDirDeriv F αStar v).toReal
  have hd_coe : (d : EReal) = VariationalAnalysis.clarkeDirDeriv F αStar v :=
    hK.coe_toReal_clarkeDirDeriv v
  rw [← hd_coe, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : Filter.limsup
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (((F (p.1 + p.2 • v) - F p.1) / p.2 : ℝ) : EReal))
      (𝓝 αStar ×ˢ 𝓝[>] (0 : ℝ)) < ((d + ε : ℝ) : EReal) := by
    rw [← VariationalAnalysis.clarkeDirDeriv_def, ← hd_coe]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp (Filter.eventually_lt_of_limsup_lt hlt)
  have hev_m : ∀ᶠ m in atTop, fderiv ℝ F (α m) v ≤ d + ε := by
    filter_upwards [hα_lim.eventually hU] with m hmU
    have hslope : Tendsto (fun t : ℝ ↦ (F (α m + t • v) - F (α m)) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ F (α m) v)) := by
      have hline : HasDerivAt (fun t : ℝ ↦ α m + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (α m)
      have hcomp := (by simpa using (hαO m).2.hasFDerivAt :
        HasFDerivAt F (fderiv ℝ F (α m)) (α m + (0 : ℝ) • v)).comp_hasDerivAt 0 hline
      have hlim := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := ({0} : Set ℝ)ᶜ) fun _ ht ↦ ne_of_gt ht)
      exact hlim.congr fun t ↦ by simp [Function.comp_def, slope_def_field]
    refine le_of_tendsto hslope ?_
    filter_upwards [hV] with t htV
    exact EReal.coe_le_coe_iff.mp (Set.mem_ofPred.mp (hUV (Set.mk_mem_prod hmU htV))).le
  have heval : Tendsto (fun m ↦ fderiv ℝ F (α m) v) atTop (𝓝 (ξ v)) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto ξ |>.comp hfderiv_lim
  exact le_of_tendsto heval hev_m

private lemma tendsto_of_dist_inv_add_one {α : Type*} [PseudoMetricSpace α] {a b : ℕ → α}
    {c : α} (hb : Tendsto b atTop (𝓝 c))
    (hab : ∀ m, dist (a m) (b m) < ((m : ℝ) + 1)⁻¹) :
    Tendsto a atTop (𝓝 c) := by
  refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun m ↦ (dist_triangle (a m) (b m) c).trans (add_le_add (hab m).le le_rfl)) ?_
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
    (tendsto_iff_dist_tendsto_zero.mp hb)

/-- The set `limitingGrads O F αStar` is closed in the strong dual `StrongDual ℝ E`. -/
theorem isClosed_limitingGrads {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (αStar : EuclideanSpace ℝ (Fin n)) :
    IsClosed (limitingGrads O F αStar) := by
  refine isSeqClosed_iff_isClosed.mp fun ξs ξ hξs hξ_lim ↦ ?_
  choose α hαO hα_lim hf_lim using fun k ↦ mem_limitingGrads_iff.mp (hξs k)
  choose m hm_dist hm_fderiv using fun k : ℕ ↦
    show ∃ m : ℕ, dist (α k m) αStar < ((k : ℝ) + 1)⁻¹ ∧
        dist (fderiv ℝ F (α k m)) (ξs k) < ((k : ℝ) + 1)⁻¹ by
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      exact ((hα_lim k).eventually (Metric.ball_mem_nhds αStar hpos) |>.and
        ((hf_lim k).eventually (Metric.ball_mem_nhds (ξs k) hpos))).exists
  refine mem_limitingGrads_iff.mpr ⟨fun k ↦ α k (m k), fun k ↦ hαO k (m k), ?_, ?_⟩
  · exact tendsto_of_dist_inv_add_one tendsto_const_nhds hm_dist
  · exact tendsto_of_dist_inv_add_one hξ_lim hm_fderiv

/-- If `F` is locally `K`-Lipschitz at `αStar`, then every `ξ ∈ limitingGrads O F αStar` lies in
the closed ball of radius `K` centered at `0`. -/
theorem limitingGrads_subset_closedBall {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    {K : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ} {αStar : EuclideanSpace ℝ (Fin n)}
    (hF : VariationalAnalysis.IsLocallyLipschitzWithAt K F αStar) :
    limitingGrads O F αStar ⊆ Metric.closedBall 0 K := by
  intro ξ hξ
  obtain ⟨α, _, hα_lim, hf_lim⟩ := mem_limitingGrads_iff.mp hξ
  have hKnn :
      VariationalAnalysis.IsLocallyLipschitzWithAt ((Real.toNNReal K : ℝ≥0) : ℝ) F αStar := by
    rwa [Real.coe_toNNReal K hF.nonneg]
  obtain ⟨U, hU, hU_lip⟩ :=
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mp hKnn
  have hnorm_le : ‖ξ‖ ≤ K := by
    refine le_of_tendsto hf_lim.norm ?_
    filter_upwards [hα_lim.eventually (interior_mem_nhds.mpr hU)] with m hm
    have hm_nhds : U ∈ 𝓝 (α m) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hm) interior_subset
    have hbd := norm_fderiv_le_of_lipschitzOn ℝ hm_nhds hU_lip
    rwa [Real.coe_toNNReal K hF.nonneg] at hbd
  simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le

/-- If `F` is locally Lipschitz at `αStar`, then `limitingGrads O F αStar` is compact in
`StrongDual ℝ (EuclideanSpace ℝ (Fin n))`. -/
theorem isCompact_limitingGrads {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {αStar : EuclideanSpace ℝ (Fin n)}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F αStar) :
    IsCompact (limitingGrads O F αStar) := by
  obtain ⟨K, hK⟩ := hF
  exact (isCompact_closedBall (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) K).of_isClosed_subset
    (isClosed_limitingGrads O F αStar) (limitingGrads_subset_closedBall O hK)

/-- If `O` is open with `αStar ∈ O` and `F` is locally Lipschitz at `αStar`, then
`limitingGrads O F αStar` is nonempty. -/
theorem nonempty_limitingGrads {n : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {αStar : EuclideanSpace ℝ (Fin n)}
    (hα : αStar ∈ O) (hF : VariationalAnalysis.IsLocallyLipschitzAt F αStar) :
    (limitingGrads O F αStar).Nonempty := by
  obtain ⟨K, hK⟩ := hF
  have hKnn :
      VariationalAnalysis.IsLocallyLipschitzWithAt ((Real.toNNReal K : ℝ≥0) : ℝ) F αStar := by
    rwa [Real.coe_toNNReal K hK.nonneg]
  obtain ⟨U, hU, hU_lip⟩ :=
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mp hKnn
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (hO.mem_nhds hα))
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball αStar r₀
  have hB₀_lip : LipschitzOnWith (Real.toNNReal K) F B₀ :=
    hU_lip.mono (hball₀.trans Set.inter_subset_left)
  have hB₀_loc : LocallyLipschitzOn B₀ F := fun _ hz ↦
    ⟨Real.toNNReal K, B₀, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz), hB₀_lip⟩
  have hae_diff : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, z ∈ B₀ → DifferentiableAt ℝ F z :=
    hB₀_loc.ae_differentiableAt_of_mem Metric.isOpen_ball
  have hnull : volume {z : EuclideanSpace ℝ (Fin n) | ¬ (z ∈ B₀ → DifferentiableAt ℝ F z)} = 0 :=
    ae_iff.mp hae_diff
  choose z hz_ball hz_diff using fun m : ℕ ↦
    show ∃ z ∈ Metric.ball αStar (min r₀ ((m : ℝ) + 1)⁻¹), DifferentiableAt ℝ F z by
      have hm_pos : 0 < min r₀ ((m : ℝ) + 1)⁻¹ := lt_min hr₀ (by positivity)
      by_contra! hnone
      have hpos : 0 < volume (Metric.ball αStar (min r₀ ((m : ℝ) + 1)⁻¹)) :=
        Metric.isOpen_ball.measure_pos volume ⟨αStar, Metric.mem_ball_self hm_pos⟩
      refine hpos.ne' (measure_mono_null (fun w hw ↦ ?_) hnull)
      have hwB₀ : w ∈ B₀ := Metric.ball_subset_ball (min_le_left _ _) hw
      exact fun himp ↦ hnone w hw (himp hwB₀)
  have hzO : ∀ m, z m ∈ O ∧ DifferentiableAt ℝ F (z m) := fun m ↦
    ⟨(hball₀ (Metric.ball_subset_ball (min_le_left _ _) (hz_ball m))).2, hz_diff m⟩
  have hz_lim : Tendsto z atTop (𝓝 αStar) := by
    refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1 : dist (z m) αStar < ((m : ℝ) + 1)⁻¹ :=
      (Metric.mem_ball.mp (hz_ball m)).trans_le (min_le_right _ _)
    simpa [one_div] using h1.le
  have hf_mem : ∀ m, fderiv ℝ F (z m) ∈
      Metric.closedBall (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) K := fun m ↦ by
    have hzB₀ : z m ∈ B₀ := Metric.ball_subset_ball (min_le_left _ _) (hz_ball m)
    have hbd := norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hzB₀) hB₀_lip
    rw [Real.coe_toNNReal K hK.nonneg] at hbd
    simpa [Metric.mem_closedBall, dist_zero_right] using hbd
  obtain ⟨ξ, _, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) K).tendsto_subseq hf_mem
  exact ⟨ξ, mem_limitingGrads_iff.mpr ⟨z ∘ φ, fun k ↦ hzO (φ k),
    hz_lim.comp hφ.tendsto_atTop, hlim⟩⟩

private lemma exists_eval_eq_of_strongDual {n : ℕ}
    (Λ : StrongDual ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin n)))) :
    ∃ v : EuclideanSpace ℝ (Fin n), ∀ ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)), Λ ξ = ξ v := by
  let e : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.toContinuousLinearMap
  let g : Module.Dual ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) :=
    Λ.toLinearMap.comp e.toLinearMap
  refine ⟨(Module.evalEquiv ℝ (EuclideanSpace ℝ (Fin n))).symm g, fun ξ ↦ ?_⟩
  calc Λ ξ = Λ (e (e.symm ξ)) := by rw [e.apply_symm_apply]
    _ = g (e.symm ξ) := rfl
    _ = (e.symm ξ) ((Module.evalEquiv ℝ (EuclideanSpace ℝ (Fin n))).symm g) :=
        (Module.apply_evalEquiv_symm_apply ℝ (EuclideanSpace ℝ (Fin n)) (e.symm ξ) g).symm
    _ = ξ ((Module.evalEquiv ℝ (EuclideanSpace ℝ (Fin n))).symm g) := rfl

private lemma diff_quotient_le_of_fderiv_le {n : ℕ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {αStar v : EuclideanSpace ℝ (Fin n)} {r c : ℝ}
    (hr : 0 < r)
    (hB₂_lip : LipschitzOnWith K F (Metric.ball αStar (2 * r)))
    (hderiv_le : ∀ z ∈ Metric.ball αStar (2 * r), DifferentiableAt ℝ F z → fderiv ℝ F z v ≤ c)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball αStar r)
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < r / (‖v‖ + 1)) :
    (F (y + t • v) - F y) / t ≤ c := by
  let B₂ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball αStar (2 * r)
  have hB₂_loc : LocallyLipschitzOn B₂ F := fun _ hz ↦
    ⟨K, B₂, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz), hB₂_lip⟩
  have hae_diff : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, z ∈ B₂ → DifferentiableAt ℝ F z :=
    hB₂_loc.ae_differentiableAt_of_mem Metric.isOpen_ball
  let Bad : Set (EuclideanSpace ℝ (Fin n)) := {z | ¬ (z ∈ B₂ → DifferentiableAt ℝ F z)}
  obtain ⟨N, hBadN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_diff)
  have htv : t * ‖v‖ < r := by
    have h1 : t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
    have h2 : t * (‖v‖ + 1) < (r / (‖v‖ + 1)) * (‖v‖ + 1) :=
      mul_lt_mul_of_pos_right ht_lt (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    exact h1.trans_lt h2
  let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ≥0∞ :=
    fun p ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2 • v)
  have hφ_meas : Measurable φ :=
    (measurable_const.indicator hN_meas).comp
      (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have hy_rem : 0 < r - dist y αStar := sub_pos.mpr (Metric.mem_ball.mp hy)
  let δ : ℕ → ℝ := fun k ↦ min (r - dist y αStar) ((k : ℝ) + 1)⁻¹
  have hδ_pos (k : ℕ) : 0 < δ k := lt_min hy_rem (by positivity)
  have hstep : ∀ (w : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      dist w αStar < r → s ∈ Set.Icc 0 t → w + s • v ∈ B₂ := by
    intro w s hw hs
    rw [Metric.mem_ball]
    have hws : dist (w + s • v) w = s * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    have hs_norm : s * ‖v‖ ≤ t * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
    linarith [dist_triangle (w + s • v) w αStar]
  have hy'_exists (k : ℕ) : ∃ y' ∈ Metric.ball y (δ k),
      ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ioo 0 t → y' + s • v ∉ N := by
    let μ₁ : Measure (EuclideanSpace ℝ (Fin n)) :=
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.ball y (δ k))
    let μ₂ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 t)
    have hton : ∫⁻ w, (∫⁻ s, φ (w, s) ∂μ₂) ∂μ₁ = ∫⁻ s, (∫⁻ w, φ (w, s) ∂μ₁) ∂μ₂ := by
      rw [← lintegral_prod φ hφ_meas.aemeasurable, lintegral_prod_symm φ hφ_meas.aemeasurable]
    have hinner (s : ℝ) : ∫⁻ w, φ (w, s) ∂μ₁ = 0 := by
      rw [← nonpos_iff_eq_zero]
      calc ∫⁻ w, φ (w, s) ∂μ₁
          ≤ ∫⁻ w, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w + s • v) ∂volume :=
            lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ∫⁻ z, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂volume :=
            (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
              (s • v)).lintegral_comp (measurable_const.indicator hN_meas)
        _ = volume N := by rw [lintegral_indicator hN_meas, setLIntegral_one]
        _ = 0 := hN_null
    simp_rw [hinner, lintegral_zero] at hton
    have hae_w : ∀ᵐ w ∂μ₁, ∫⁻ s, φ (w, s) ∂μ₂ = 0 :=
      (lintegral_eq_zero_iff hφ_meas.lintegral_prod_right').mp hton
    have hμ₁_ne : μ₁ ≠ 0 := by
      intro h0
      have hpos : 0 < volume (Metric.ball y (δ k)) :=
        Metric.isOpen_ball.measure_pos volume ⟨y, Metric.mem_ball_self (hδ_pos k)⟩
      exact hpos.ne'
        (by simpa [μ₁, Measure.restrict_apply_univ] using congrArg (fun m ↦ m univ) h0)
    have : (ae μ₁).NeBot := ae_neBot.mpr hμ₁_ne
    obtain ⟨y', hy'_ball, hy'_int⟩ :=
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).and hae_w).exists
    have hφ_y' : Measurable (fun s : ℝ ↦ φ (y', s)) := hφ_meas.comp measurable_prodMk_left
    have hae_s : ∀ᵐ s ∂μ₂, φ (y', s) = 0 := (lintegral_eq_zero_iff hφ_y').mp hy'_int
    refine ⟨y', hy'_ball, ?_⟩
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_s] with s hs hsIoo
    have h0 := hs hsIoo
    by_contra hmem
    simp [φ, hmem] at h0
  choose y' hy'_ball hy'_good using hy'_exists
  have hy'_bound (k : ℕ) : F (y' k + t • v) - F (y' k) ≤ c * t := by
    have hy'_r : dist (y' k) αStar < r := by
      have hk1 : dist (y' k) y < r - dist y αStar :=
        (Metric.mem_ball.mp (hy'_ball k)).trans_le (min_le_left _ _)
      linarith [dist_triangle (y' k) y αStar]
    let g : ℝ → ℝ := fun s ↦ F (y' k + s • v)
    have hline_lip : LipschitzOnWith ‖v‖₊ (fun s : ℝ ↦ y' k + s • v) (Set.uIcc 0 t) := by
      refine lipschitzOnWith_iff_dist_le_mul.mpr fun s₁ _ s₂ _ ↦ ?_
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.dist_eq,
        Real.norm_eq_abs, coe_nnNorm, mul_comm]
    have hg_lip : LipschitzOnWith (K * ‖v‖₊) g (Set.uIcc 0 t) :=
      hB₂_lip.comp hline_lip fun s hs ↦
        hstep (y' k) s hy'_r (Set.uIcc_of_le ht_pos.le ▸ hs)
    have hg_ac : AbsolutelyContinuousOnInterval g 0 t := hg_lip.absolutelyContinuousOnInterval
    rw [show F (y' k + t • v) - F (y' k) = g t - g 0 by simp [g], ← hg_ac.integral_deriv_eq_sub,
      show c * t = ∫ _ in (0 : ℝ)..t, c by simp [mul_comm]]
    refine intervalIntegral.integral_mono_ae_restrict ht_pos.le hg_ac.intervalIntegrable_deriv
      intervalIntegrable_const ?_
    have hne_zero : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := ae_iff.mpr (by simp)
    have hne_t : ∀ᵐ s : ℝ ∂volume, s ≠ t := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hy'_good k),
      ae_restrict_of_ae hne_zero, ae_restrict_of_ae hne_t] with s hsIcc hs_good hs_ne0 hs_net
    have hsIoo : s ∈ Set.Ioo 0 t :=
      ⟨lt_of_le_of_ne hsIcc.1 hs_ne0.symm, lt_of_le_of_ne hsIcc.2 hs_net⟩
    have hsB₂ : y' k + s • v ∈ B₂ := hstep (y' k) s hy'_r hsIcc
    have hnotN : y' k + s • v ∉ N := hs_good hsIoo
    have hdiff : DifferentiableAt ℝ F (y' k + s • v) := by
      by_contra hnot
      exact hnotN (hBadN fun h ↦ hnot (h hsB₂))
    have hline_deriv : HasDerivAt (fun u : ℝ ↦ y' k + u • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add (y' k)
    have hg_deriv : HasDerivAt g (fderiv ℝ F (y' k + s • v) v) s :=
      hdiff.hasFDerivAt.comp_hasDerivAt s hline_deriv
    rw [hg_deriv.deriv]
    exact hderiv_le (y' k + s • v) hsB₂ hdiff
  have hy'_lim : Tendsto y' atTop (𝓝 y) := by
    refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hk : dist (y' k) y < ((k : ℝ) + 1)⁻¹ :=
      (Metric.mem_ball.mp (hy'_ball k)).trans_le (min_le_right _ _)
    simpa [one_div] using hk.le
  have hyB₂ : y ∈ B₂ := Metric.ball_subset_ball (by linarith) hy
  have hytB₂ : y + t • v ∈ B₂ := hstep y t (Metric.mem_ball.mp hy) ⟨ht_pos.le, le_rfl⟩
  have hF_diff_lim :
      Tendsto (fun k ↦ F (y' k + t • v) - F (y' k)) atTop (𝓝 (F (y + t • v) - F y)) := by
    have hcont₁ := hB₂_lip.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hytB₂)
    have hcont₂ := hB₂_lip.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hyB₂)
    exact (hcont₁.tendsto.comp (hy'_lim.add tendsto_const_nhds)).sub (hcont₂.tendsto.comp hy'_lim)
  exact (div_le_iff₀ ht_pos).mpr
    (le_of_tendsto hF_diff_lim (Filter.Eventually.of_forall hy'_bound))

/-- **Clarke's gradient formula in finite dimensions**: for an open set `O` containing `αStar`
and a function `F : EuclideanSpace ℝ (Fin n) → ℝ` locally Lipschitz at `αStar`,
`clarkeSubdiff F αStar = convexHull ℝ (limitingGrads O F αStar)`. -/
theorem clarkeSubdiff_eq_convexHull_limitingGrads {n : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {αStar : EuclideanSpace ℝ (Fin n)}
    (hα : αStar ∈ O) (hF : VariationalAnalysis.IsLocallyLipschitzAt F αStar) :
    VariationalAnalysis.clarkeSubdiff F αStar =
      convexHull ℝ (limitingGrads O F αStar) := by
  refine Subset.antisymm ?_
    (convexHull_min (limitingGrads_subset_clarkeSubdiff hF)
      (VariationalAnalysis.convex_clarkeSubdiff F αStar))
  have hHull_cpt : IsCompact (convexHull ℝ (limitingGrads O F αStar)) :=
    (isCompact_limitingGrads O hF).convexHull
  intro ξ₀ hξ₀
  by_contra hnot
  obtain ⟨Λ, c, hlt, hgt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    hHull_cpt.isClosed hnot
  obtain ⟨v, hv⟩ := exists_eval_eq_of_strongDual Λ
  obtain ⟨K, hK⟩ := hF
  have hKnn :
      VariationalAnalysis.IsLocallyLipschitzWithAt ((Real.toNNReal K : ℝ≥0) : ℝ) F αStar := by
    rwa [Real.coe_toNNReal K hK.nonneg]
  obtain ⟨U, hU, hU_lip⟩ :=
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mp hKnn
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (hO.mem_nhds hα))
  have hr_exists : ∃ r : ℝ, 0 < r ∧ Metric.ball αStar (2 * r) ⊆ Metric.ball αStar r₀ ∧
      ∀ z ∈ Metric.ball αStar (2 * r), DifferentiableAt ℝ F z → fderiv ℝ F z v ≤ c := by
    by_contra hno
    push Not at hno
    let rn : ℕ → ℝ := fun m ↦ min (r₀ / 4) (((m : ℝ) + 1)⁻¹ / 2)
    have hrn_pos (m : ℕ) : 0 < rn m := lt_min (by positivity) (by positivity)
    have hrn_sub (m : ℕ) : Metric.ball αStar (2 * rn m) ⊆ Metric.ball αStar r₀ := by
      refine Metric.ball_subset_ball ?_
      have hle : 2 * rn m ≤ r₀ / 2 := by
        linarith [min_le_left (r₀ / 4) (((m : ℝ) + 1)⁻¹ / 2)]
      linarith
    choose z hz_ball hz_diff hz_gt using fun m : ℕ ↦ hno (rn m) (hrn_pos m) (hrn_sub m)
    have hz_O : ∀ m, z m ∈ O ∧ DifferentiableAt ℝ F (z m) := fun m ↦
      ⟨(hball₀ (hrn_sub m (hz_ball m))).2, hz_diff m⟩
    have hz_lim : Tendsto z atTop (𝓝 αStar) := by
      refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h1 : dist (z m) αStar < 2 * rn m := Metric.mem_ball.mp (hz_ball m)
      have h2 : 2 * rn m ≤ ((m : ℝ) + 1)⁻¹ := by
        linarith [min_le_right (r₀ / 4) (((m : ℝ) + 1)⁻¹ / 2)]
      simpa [one_div] using (h1.trans_le h2).le
    have hf_mem : ∀ m, fderiv ℝ F (z m) ∈
        Metric.closedBall (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) K := fun m ↦ by
      have hm_nhds : U ∈ 𝓝 (z m) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hrn_sub m (hz_ball m)))
          (hball₀.trans Set.inter_subset_left)
      have hbd := norm_fderiv_le_of_lipschitzOn ℝ hm_nhds hU_lip
      rw [Real.coe_toNNReal K hK.nonneg] at hbd
      simpa [Metric.mem_closedBall, dist_zero_right] using hbd
    obtain ⟨ξ, _, φ, hφ, hlim⟩ :=
      (isCompact_closedBall (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) K).tendsto_subseq hf_mem
    have hξ_mem : ξ ∈ limitingGrads O F αStar := mem_limitingGrads_iff.mpr
      ⟨z ∘ φ, fun k ↦ hz_O (φ k), hz_lim.comp hφ.tendsto_atTop, hlim⟩
    have hξ_lt : ξ v < c := by
      simpa [hv ξ] using hlt ξ (subset_convexHull ℝ _ hξ_mem)
    have hlim_v : Tendsto (fun k ↦ fderiv ℝ F (z (φ k)) v) atTop (𝓝 (ξ v)) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto ξ).comp hlim
    have hξ_ge : c ≤ ξ v :=
      ge_of_tendsto hlim_v (Filter.Eventually.of_forall fun k ↦ (hz_gt (φ k)).le)
    exact hξ_lt.not_ge hξ_ge
  obtain ⟨r, hr_pos, hr_sub, hderiv_le⟩ := hr_exists
  have hB₂_lip : LipschitzOnWith (Real.toNNReal K) F (Metric.ball αStar (2 * r)) :=
    hU_lip.mono (hr_sub.trans (hball₀.trans Set.inter_subset_left))
  let δ : ℝ := r / (‖v‖ + 1)
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  have hev : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 αStar ×ˢ 𝓝[>] (0 : ℝ),
      (((F (p.1 + p.2 • v) - F p.1) / p.2 : ℝ) : EReal) ≤ (c : EReal) := by
    filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds αStar hr_pos)
      (Ioo_mem_nhdsGT hδ_pos)] with p ⟨hy, ht_pos, ht_lt⟩
    exact EReal.coe_le_coe_iff.mpr (diff_quotient_le_of_fderiv_le hr_pos hB₂_lip hderiv_le hy
      ht_pos ht_lt)
  have hdir_le : VariationalAnalysis.clarkeDirDeriv F αStar v ≤ (c : EReal) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev
  have hξ₀_le : ξ₀ v ≤ c :=
    EReal.coe_le_coe_iff.mp ((VariationalAnalysis.mem_clarkeSubdiff_iff.mp hξ₀ v).trans hdir_le)
  have hc_lt : c < ξ₀ v := by simpa [hv ξ₀] using hgt
  exact hc_lt.not_ge hξ₀_le

/-- Global-Lipschitz form of `clarkeSubdiff_eq_convexHull_limitingGrads`. -/
theorem clarkeSubdiff_eq_convexHull_limitingGrads_of_lipschitzWith {n : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : LipschitzWith K F)
    {αStar : EuclideanSpace ℝ (Fin n)} (hα : αStar ∈ O) :
    VariationalAnalysis.clarkeSubdiff F αStar =
      convexHull ℝ (limitingGrads O F αStar) :=
  clarkeSubdiff_eq_convexHull_limitingGrads hO hα
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hF.locallyLipschitz
      αStar)

private lemma finrank_strongDual_euclidean (n : ℕ) :
    Module.finrank ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin n))) = n := by
  let e : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.toContinuousLinearMap
  calc Module.finrank ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
      = Module.finrank ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) := e.symm.finrank_eq
    _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Subspace.dual_finrank_eq
    _ = n := finrank_euclideanSpace_fin

/-- **Carathéodory approximation of Clarke stationarity**: if `0 ∈ clarkeSubdiff F αStar`, `O` is
an open neighborhood of `αStar`, and `F : EuclideanSpace ℝ (Fin n) → ℝ` is locally Lipschitz at
`αStar`, then there exist `n + 1` sequences `α : Fin (n + 1) → ℕ → EuclideanSpace ℝ (Fin n)` in
`O` of differentiability points converging to `αStar` and simplex weights `lam : Fin (n + 1) → ℝ`
such that `∑ i, lam i • fderiv ℝ F (α i m) → 0`. -/
theorem exists_n_plus_one_sequences_tendsto_zero_of_zero_mem_clarkeSubdiff {n : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {αStar : EuclideanSpace ℝ (Fin n)}
    (hα : αStar ∈ O) (hF : VariationalAnalysis.IsLocallyLipschitzAt F αStar)
    (h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ∈
      VariationalAnalysis.clarkeSubdiff F αStar) :
    ∃ (α : Fin (n + 1) → ℕ → EuclideanSpace ℝ (Fin n)) (lam : Fin (n + 1) → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      (∀ i m, α i m ∈ O ∧ DifferentiableAt ℝ F (α i m)) ∧
      (∀ i, Tendsto (α i) atTop (𝓝 αStar)) ∧
      Tendsto (fun m ↦ ∑ i, lam i • fderiv ℝ F (α i m)) atTop (𝓝 0) := by
  classical
  rw [clarkeSubdiff_eq_convexHull_limitingGrads hO hα hF] at h0
  obtain ⟨ι, _, z, w, hz_mem, hz_indep, hw_pos, hw_sum, hw_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    simp [not_nonempty_iff.mp h] at hw_sum
  have hcard : Fintype.card ι ≤ Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    have hle :=
      hz_indep.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    rw [finrank_strongDual_euclidean n] at hle
    exact hle
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let lam : Fin (n + 1) → ℝ := Function.extend g w 0
  let ξ : Fin (n + 1) → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    Function.extend g z (fun _ ↦ z i₀)
  have hlam_nonneg : ∀ j, 0 ≤ lam j := fun j ↦ by
    dsimp [lam]
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [g.injective.extend_apply]
      exact (hw_pos i).le
    · rw [Function.extend_apply' _ _ _ hj]
      exact le_rfl
  have hlam_sum : ∑ j, lam j = 1 := by
    rw [← hw_sum]
    exact (Fintype.sum_of_injective g g.injective w lam
      (fun j hj ↦ Function.extend_apply' w (0 : Fin (n + 1) → ℝ) j hj)
      (fun i ↦ (g.injective.extend_apply w 0 i).symm)).symm
  have hξ_comb : ∑ j, lam j • ξ j = 0 := by
    rw [← hw_comb]
    exact (Fintype.sum_of_injective g g.injective (fun i ↦ w i • z i) (fun j ↦ lam j • ξ j)
      (fun j hj ↦ by simp [lam, Function.extend_apply' w (0 : Fin (n + 1) → ℝ) j hj])
      (fun i ↦ by simp [lam, ξ, g.injective.extend_apply])).symm
  have hξ_mem : ∀ j, ξ j ∈ limitingGrads O F αStar := fun j ↦ by
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [show ξ (g i) = z i by simp [ξ, g.injective.extend_apply]]
      exact hz_mem (mem_range_self i)
    · rw [show ξ j = z i₀ by simp [ξ, Function.extend_apply' z (fun _ ↦ z i₀) j hj]]
      exact hz_mem (mem_range_self i₀)
  choose α hαO hα_lim hf_lim using fun j ↦ mem_limitingGrads_iff.mp (hξ_mem j)
  refine ⟨α, lam, hlam_nonneg, hlam_sum, hαO, hα_lim, ?_⟩
  rw [← hξ_comb]
  exact tendsto_finsetSum Finset.univ fun j _ ↦ (hf_lim j).const_smul (lam j)

/-- Ball-neighborhood form of
`exists_n_plus_one_sequences_tendsto_zero_of_zero_mem_clarkeSubdiff`:
for every `ε > 0`, the `n + 1` approximating sequences may be chosen inside `Metric.ball αStar ε`.
-/
theorem exists_n_plus_one_sequences_tendsto_zero_ball_of_zero_mem_clarkeSubdiff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {αStar : EuclideanSpace ℝ (Fin n)}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F αStar)
    (h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ∈
      VariationalAnalysis.clarkeSubdiff F αStar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : Fin (n + 1) → ℕ → EuclideanSpace ℝ (Fin n)) (lam : Fin (n + 1) → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      (∀ i m, α i m ∈ Metric.ball αStar ε ∧ DifferentiableAt ℝ F (α i m)) ∧
      (∀ i, Tendsto (α i) atTop (𝓝 αStar)) ∧
      Tendsto (fun m ↦ ∑ i, lam i • fderiv ℝ F (α i m)) atTop (𝓝 0) :=
  exists_n_plus_one_sequences_tendsto_zero_of_zero_mem_clarkeSubdiff Metric.isOpen_ball
    (Metric.mem_ball_self hε) hF h0

/-- End-to-end portfolio optimality theorem: if `μ` has bounded support, `u` is Lipschitz, and
`αStar` maximizes `portfolioUtility μ u` on `budgetSet π W` in its interior, then for every
`ε > 0` there exist `n + 1` sequences in `Metric.ball αStar ε` of differentiability points
converging to `αStar` and simplex weights `lam` such that
`∑ i, lam i • fderiv ℝ (portfolioUtility μ u) (α i m) → 0`. -/
theorem portfolio_caratheodory_optimality {n : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hsupp : Bornology.IsBounded (μ : Measure (EuclideanSpace ℝ (Fin n))).support)
    {L : ℝ≥0} {u : ℝ → ℝ} (hu : LipschitzWith L u)
    {π αStar : EuclideanSpace ℝ (Fin n)} {W : ℝ}
    (hmax : IsMaxOn (portfolioUtility μ u) (budgetSet π W) αStar)
    (hint : αStar ∈ interior (budgetSet π W)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : Fin (n + 1) → ℕ → EuclideanSpace ℝ (Fin n)) (lam : Fin (n + 1) → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      (∀ i m, α i m ∈ Metric.ball αStar ε ∧
        DifferentiableAt ℝ (portfolioUtility μ u) (α i m)) ∧
      (∀ i, Tendsto (α i) atTop (𝓝 αStar)) ∧
      Tendsto (fun m ↦ ∑ i, lam i • fderiv ℝ (portfolioUtility μ u) (α i m)) atTop (𝓝 0) :=
  exists_n_plus_one_sequences_tendsto_zero_ball_of_zero_mem_clarkeSubdiff
    (isLocallyLipschitzAt_portfolioUtility hsupp hu αStar)
    (zero_mem_clarkeSubdiff_portfolio_of_interior_max μ u π αStar W hmax hint) hε

end ClarkeFormula

attribute [nolint defsWithUnderscore] budgetSet limitingGrads portfolioUtility

end Papers.arxiv_2104_11205
