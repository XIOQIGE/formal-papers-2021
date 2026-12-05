module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sana Ben Abdallah, Dhafer Saidane, Mihaly
   Petreczky, "Application of robust control for CSR formalization and stakeholders interest",
   arXiv:2109.01428 (arXiv:2109.01428v1), https://arxiv.org/abs/2109.01428. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2109_01428.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Pareto Optimality, Taxation Policy, and Nash Equilibrium for `arXiv:2109.01428`

This module formalizes Section 3.2 (`\label{relationship_class}`) of Abdallah, Saidane, and
Petreczky (`arXiv:2109.01428`, version `arXiv:2109.01428v1`), together with sharp repairs and
counterexamples for two statement discrepancies in the source preprint:

1. **Sustainable equilibria and Pareto efficiency (`\eqref{pareto:eq1}`–`\eqref{pareto:eq2}`)**:
   definition of `sustainableEquilibriumSet`, compactness under continuity on the box domain
   `boxDomain Bx ×ˢ boxDomain Bu`, existence of a maximizer of aggregate utility
   `∑ i, f i p.1 p.2` when nonempty, and Pareto efficiency of any sum maximizer via
   `Multiobjective.isEfficient_of_isMinOn_weightedObj`.
2. **Feedback implementation via linear taxation (`\eqref{pareto:eq3}`)**: repaired theorem
   `isMaxOn_taxedUtility_of_concave` establishing optimality of `satCoord Bu 0 uTarget` under
   concavity of `fN` across all three saturation regimes, paired with the counterexample
   `constant_sign_deriv_not_sufficient_taxation` showing that constant-sign derivative on `[1, 2]`
   alone fails for smooth `[0, 1]`-valued convex utilities.
3. **Gradient-ascent interpretation and Nash equilibria
   (`\eqref{interp:model}`–`\eqref{inter:model3}`)**: directional gradient ascent
   (`exists_pos_le_of_hasDerivAt`), `gradAscentStep` and `quadAgentUtility`, first and second
   coordinate derivatives (`quadAgentUtility_secondDeriv_neg_iff`), equivalence with
   `affineSatStep`, repaired strict interior zero-gradient, general negative-second-derivative
   local Nash equilibrium (`isLocalMax_and_localNash_of_interior_gradAscentStep`), unconstrained
   and box-constrained quadratic Nash equilibrium theorems, and `[0, 1]`-valued boundary
   fixed-point counterexamples with nonzero coordinate derivative.

## Main declarations

- `Papers.arxiv_2109_01428.sustainableEquilibriumSet`,
  `Papers.arxiv_2109_01428.isCompact_sustainableEquilibriumSet`,
  `Papers.arxiv_2109_01428.exists_isMaxOn_sum_sustainableEquilibriumSet`,
  `Papers.arxiv_2109_01428.isEfficient_neg_of_isMaxOn_sum`.
- `Papers.arxiv_2109_01428.isMaxOn_taxedUtility_of_concave`,
  `Papers.arxiv_2109_01428.constant_sign_deriv_not_sufficient_taxation`.
- `Papers.arxiv_2109_01428.exists_pos_le_of_hasDerivAt`,
  `Papers.arxiv_2109_01428.gradAscentStep`,
  `Papers.arxiv_2109_01428.quadAgentUtility`,
  `Papers.arxiv_2109_01428.hasDerivAt_quadAgentUtility`,
  `Papers.arxiv_2109_01428.hasDerivAt_quadAgentUtility_deriv`,
  `Papers.arxiv_2109_01428.quadAgentUtility_secondDeriv_neg_iff`,
  `Papers.arxiv_2109_01428.gradAscentStep_quadAgentUtility_eq_affineSatStep`,
  `Papers.arxiv_2109_01428.grad_eq_zero_of_gradAscentStep_eq_self_of_interior`,
  `Papers.arxiv_2109_01428.isLocalMax_and_localNash_of_interior_gradAscentStep`,
  `Papers.arxiv_2109_01428.isNashEquilibrium_quadAgentUtility_of_affine_eq`,
  `Papers.arxiv_2109_01428.isNashEquilibriumOn_quadAgentUtility_of_fixedPoint`,
  `Papers.arxiv_2109_01428.boundary_equilibrium_nonzero_deriv_counterexample`.

## Source correspondence

- `ManuscriptArxiv.tex` (`arXiv:2109.01428v1`, Section 3.2):
  - `\eqref{pareto:eq1}`–`\eqref{pareto:eq2}`: `sustainableEquilibriumSet`,
    `isCompact_sustainableEquilibriumSet`, `exists_isMaxOn_sum_sustainableEquilibriumSet`,
    `isEfficient_neg_of_isMaxOn_sum`.
  - `\eqref{pareto:eq3}`: `isMaxOn_taxedUtility_of_concave`,
    `constant_sign_deriv_not_sufficient_taxation`.
  - `\eqref{interp:model}`–`\eqref{inter:model3}`: `exists_pos_le_of_hasDerivAt`,
    `gradAscentStep`, `quadAgentUtility`,
    `hasDerivAt_quadAgentUtility`, `hasDerivAt_quadAgentUtility_deriv`,
    `quadAgentUtility_secondDeriv_neg_iff`,
    `gradAscentStep_quadAgentUtility_eq_affineSatStep`,
    `grad_eq_zero_of_gradAscentStep_eq_self_of_interior`,
    `isLocalMax_and_localNash_of_interior_gradAscentStep`,
    `isNashEquilibrium_quadAgentUtility_of_affine_eq`,
    `isNashEquilibriumOn_quadAgentUtility_of_fixedPoint`,
    `boundary_equilibrium_nonzero_deriv_counterexample`.

## Formalization notes

1. In `\eqref{pareto:eq3}`, constant sign of `df_N/du` does not guarantee that
   `u ↦ f_N(x, u) - f_N'(x, uTarget) * u` is maximized at `satCoord Bu 0 uTarget`: for
   `f₁(u) = u ^ 2 / 4` on `[1, 2]` (smooth, `[0, 1]`-valued, and strictly increasing with
   `deriv f₁ u = u / 2 > 0`), the taxed function has a strict minimum at `uTarget = 3 / 2`.
   Concavity of `f_N` in `u` repairs the theorem across all three saturation regimes. Also
   `\eqref{pareto:eq3}` prints `u_{2,min}` as the upper bound instead of `u_{1,max}`.
2. Under `\eqref{interp:model}`, a saturated fixed point `x₀ = F(x₀, u₀)` on the boundary of
   `boxDomain Bx` need not have vanishing gradient
   (`boundary_equilibrium_nonzero_deriv_counterexample`). Restricting to the strict interior
   repairs the zero-gradient, local Nash, and unconstrained Nash claims, while for
   `quadAgentUtility` with `μ > 0` and `∀ i, A i i < 1`, every box fixed point is a constrained
   Nash equilibrium on `boxDomain Bx`.
-/

@[expose] public section

namespace Papers.arxiv_2109_01428

open Set
open scoped Matrix Topology

/-! ### Sustainable equilibria and Pareto efficiency -/

section ParetoEquilibrium

/-- The set of sustainable equilibrium state-input pairs `(x, u) ∈ boxDomain Bx ×ˢ boxDomain Bu`
satisfying `affineSatStep Bx A B h x u = x` and `IsSustainable f fMin x u`. -/
def sustainableEquilibriumSet {n m N : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (fMin : Fin N → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 ∈ boxDomain Bx ∧ p.2 ∈ boxDomain Bu ∧
    affineSatStep Bx A B h p.1 p.2 = p.1 ∧ IsSustainable f fMin p.1 p.2}

/-- Definitional expansion of `sustainableEquilibriumSet`. -/
theorem sustainableEquilibriumSet_def {n m N : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (fMin : Fin N → ℝ) :
    sustainableEquilibriumSet Bx Bu A B h f fMin =
      {p | p.1 ∈ boxDomain Bx ∧ p.2 ∈ boxDomain Bu ∧
        affineSatStep Bx A B h p.1 p.2 = p.1 ∧ IsSustainable f fMin p.1 p.2} := rfl

/-- Membership characterization for `sustainableEquilibriumSet`. -/
@[simp, grind =]
theorem mem_sustainableEquilibriumSet_iff {n m N : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n)}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fMin : Fin N → ℝ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    p ∈ sustainableEquilibriumSet Bx Bu A B h f fMin ↔
      p.1 ∈ boxDomain Bx ∧ p.2 ∈ boxDomain Bu ∧
        affineSatStep Bx A B h p.1 p.2 = p.1 ∧ IsSustainable f fMin p.1 p.2 := Iff.rfl

/-- Constructor for `sustainableEquilibriumSet` deriving `p.1 ∈ boxDomain Bx` automatically from
the fixed-point equation `affineSatStep Bx A B h p.1 p.2 = p.1`. -/
theorem mem_sustainableEquilibriumSet_of_fixedPoint {n m N : ℕ} {Bx : BoxBounds n}
    {Bu : BoxBounds m} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n)}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fMin : Fin N → ℝ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hu : p.2 ∈ boxDomain Bu) (hfix : affineSatStep Bx A B h p.1 p.2 = p.1)
    (hsus : IsSustainable f fMin p.1 p.2) :
    p ∈ sustainableEquilibriumSet Bx Bu A B h f fMin :=
  ⟨hfix ▸ affineSatStep_mem_boxDomain Bx A B h p.1 p.2, hu, hfix, hsus⟩

/-- Every pair in `sustainableEquilibriumSet` belongs to `boxDomain Bx ×ˢ boxDomain Bu`. -/
theorem sustainableEquilibriumSet_subset_boxDomain {n m N : ℕ} (Bx : BoxBounds n)
    (Bu : BoxBounds m) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (fMin : Fin N → ℝ) :
    sustainableEquilibriumSet Bx Bu A B h f fMin ⊆ boxDomain Bx ×ˢ boxDomain Bu :=
  fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- The sustainable equilibrium set is compact whenever each stakeholder utility function `f i`
is continuous on `boxDomain Bx ×ˢ boxDomain Bu`. -/
theorem isCompact_sustainableEquilibriumSet {n m N : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (fMin : Fin N → ℝ)
    (hf : ∀ i, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f i p.1 p.2) (boxDomain Bx ×ˢ boxDomain Bu)) :
    IsCompact (sustainableEquilibriumSet Bx Bu A B h f fMin) := by
  let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := boxDomain Bx ×ˢ boxDomain Bu
  have hK_comp : IsCompact K := (isCompact_boxDomain Bx).prod (isCompact_boxDomain Bu)
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  let Zfp : Set ↥K := {q | affineSatStep Bx A B h q.1.1 q.1.2 = q.1.1}
  have hZfp_closed : IsClosed Zfp :=
    isClosed_eq ((continuous_affineSatStep Bx A B h).comp continuous_subtype_val)
      (continuous_fst.comp continuous_subtype_val)
  let Zsus : Set ↥K := ⋂ i : Fin N, {q : ↥K | fMin i ≤ f i q.1.1 q.1.2}
  have hZsus_closed : IsClosed Zsus := by
    refine isClosed_iInter fun i ↦ ?_
    exact isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp (hf i))
  have hZ_comp : IsCompact (Zfp ∩ Zsus) := (hZfp_closed.inter hZsus_closed).isCompact
  have heq : sustainableEquilibriumSet Bx Bu A B h f fMin = Subtype.val '' (Zfp ∩ Zsus) := by
    ext p
    constructor
    · intro hp
      refine ⟨⟨p, hp.1, hp.2.1⟩, ⟨hp.2.2.1, ?_⟩, rfl⟩
      exact mem_iInter.mpr fun i ↦ isSustainable_iff.mp hp.2.2.2 i
    · rintro ⟨⟨p, hpBx, hpBu⟩, ⟨hfp, hsus⟩, rfl⟩
      exact ⟨hpBx, hpBu, hfp, isSustainable_iff.mpr fun i ↦ mem_iInter.mp hsus i⟩
  rw [heq]
  exact hZ_comp.image continuous_subtype_val

/-- When `sustainableEquilibriumSet` is nonempty and every stakeholder utility function `f i` is
continuous on `boxDomain Bx ×ˢ boxDomain Bu`, the aggregate utility `∑ i, f i p.1 p.2` attains a
maximum on `sustainableEquilibriumSet`. -/
theorem exists_isMaxOn_sum_sustainableEquilibriumSet {n m N : ℕ} (Bx : BoxBounds n)
    (Bu : BoxBounds m) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (fMin : Fin N → ℝ)
    (hne : (sustainableEquilibriumSet Bx Bu A B h f fMin).Nonempty)
    (hf : ∀ i, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f i p.1 p.2) (boxDomain Bx ×ˢ boxDomain Bu)) :
    ∃ p ∈ sustainableEquilibriumSet Bx Bu A B h f fMin,
      IsMaxOn (fun q ↦ ∑ i, f i q.1 q.2) (sustainableEquilibriumSet Bx Bu A B h f fMin) p := by
  have hcomp := isCompact_sustainableEquilibriumSet Bx Bu A B h f fMin hf
  have hsub := sustainableEquilibriumSet_subset_boxDomain Bx Bu A B h f fMin
  have hsum_s : ∀ s : Finset (Fin N),
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ∑ i ∈ s, f i p.1 p.2) (sustainableEquilibriumSet Bx Bu A B h f fMin) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp_rw [Finset.sum_empty]
      exact continuousOn_const
    | cons i s his ih =>
      simp_rw [Finset.sum_cons]
      exact ((hf i).mono hsub).add ih
  exact hcomp.exists_isMaxOn hne (hsum_s Finset.univ)

/-- Any maximizer `p₀ ∈ S` of the aggregate stakeholder utility `∑ i, f i p.1 p.2` on `S` is
Pareto efficient for `fun p i ↦ -f i p.1 p.2`. -/
theorem isEfficient_neg_of_isMaxOn_sum {n m N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hp₀ : p₀ ∈ S) (hmax : IsMaxOn (fun p ↦ ∑ i, f i p.1 p.2) S p₀) :
    Multiobjective.IsEfficient S (fun p i ↦ -f i p.1 p.2) p₀ := by
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj (w := fun _ ↦ (1 : ℝ)) hp₀
    (fun _ ↦ one_pos) fun p hp ↦ ?_
  simp only [Multiobjective.weightedObj_apply, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
  exact hmax hp

/-- Under continuity and nonemptiness, there exists a sustainable equilibrium maximizing the total
stakeholder utility that is Pareto efficient for `fun p i ↦ -f i p.1 p.2`. -/
theorem exists_isEfficient_neg_sustainableEquilibriumSet {n m N : ℕ} (Bx : BoxBounds n)
    (Bu : BoxBounds m) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (fMin : Fin N → ℝ)
    (hne : (sustainableEquilibriumSet Bx Bu A B h f fMin).Nonempty)
    (hf : ∀ i, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f i p.1 p.2) (boxDomain Bx ×ˢ boxDomain Bu)) :
    ∃ p ∈ sustainableEquilibriumSet Bx Bu A B h f fMin,
      IsMaxOn (fun q ↦ ∑ i, f i q.1 q.2) (sustainableEquilibriumSet Bx Bu A B h f fMin) p ∧
        Multiobjective.IsEfficient (sustainableEquilibriumSet Bx Bu A B h f fMin)
          (fun q i ↦ -f i q.1 q.2) p := by
  obtain ⟨p, hp, hmax⟩ := exists_isMaxOn_sum_sustainableEquilibriumSet Bx Bu A B h f fMin hne hf
  exact ⟨p, hp, hmax, isEfficient_neg_of_isMaxOn_sum hp hmax⟩

/-- Equivalence between Pareto efficiency for `fun p i ↦ -f i p.1 p.2` and the maximization
Pareto condition that no feasible `(x, u) ∈ S` improves one stakeholder without harming another. -/
theorem isEfficient_neg_iff {n m N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    Multiobjective.IsEfficient S (fun p i ↦ -f i p.1 p.2) p₀ ↔
      p₀ ∈ S ∧ ∀ p ∈ S, (∀ i, f i p₀.1 p₀.2 ≤ f i p.1 p.2) →
        ∀ i, f i p.1 p.2 = f i p₀.1 p₀.2 := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ ?_
  simp only [neg_le_neg_iff, neg_lt_neg_iff]
  exact ⟨fun h hle i ↦ le_antisymm (not_lt.mp (h hle i)) (hle i),
    fun h hle i ↦ by rw [h hle i]; exact lt_irrefl _⟩

end ParetoEquilibrium

/-! ### Implementation of the feedback policy via taxation -/

section TaxationPolicy

/-- A concave function `g` on a set `S : Set ℝ` having derivative `0` at `u₀ ∈ S` attains its
global maximum on `S` at `u₀`. -/
private theorem isMaxOn_of_concaveOn_hasDerivAt_zero {S : Set ℝ} {g : ℝ → ℝ} {u₀ : ℝ}
    (hu₀ : u₀ ∈ S) (hg_conc : ConcaveOn ℝ S g) (hg_deriv : HasDerivAt g 0 u₀) :
    IsMaxOn g S u₀ := by
  intro y hy
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (u₀ + t * (y - u₀))) 0 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ u₀ + t * (y - u₀)) (y - u₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - u₀)).const_add u₀
    have hg0 : HasDerivAt g 0 (u₀ + 0 * (y - u₀)) := by
      rw [zero_mul, add_zero]
      exact hg_deriv
    have hgc : HasDerivAt (g ∘ fun t : ℝ ↦ u₀ + t * (y - u₀)) (0 * (y - u₀)) 0 :=
      hg0.comp 0 hlin
    rw [zero_mul] at hgc
    exact hgc
  have htend : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (g (u₀ + t * (y - u₀)) - g u₀))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [smul_eq_mul] using hcomp.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), g y - g u₀ ≤ t⁻¹ * (g (u₀ + t * (y - u₀)) - g u₀) := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    have h0 : 0 ≤ 1 - t := by linarith [ht.2]
    have h1 : 0 ≤ t := ht.1.le
    have h2 : (1 - t) + t = 1 := by ring
    have hcomb := hg_conc.2 hu₀ hy h0 h1 h2
    simp only [smul_eq_mul] at hcomb
    have hpt : (1 - t) * u₀ + t * y = u₀ + t * (y - u₀) := by ring
    rw [hpt] at hcomb
    have ht_diff : t * (g y - g u₀) ≤ g (u₀ + t * (y - u₀)) - g u₀ := by linarith
    have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht.1
    have hmul := mul_le_mul_of_nonneg_left ht_diff ht_inv.le
    have hcancel : t⁻¹ * (t * (g y - g u₀)) = g y - g u₀ := by
      rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
    rwa [hcancel] at hmul
  have hle0 : g y - g u₀ ≤ 0 := ge_of_tendsto htend hev
  exact sub_nonpos.mp hle0

/-- Repaired taxation optimality on any convex set `S : Set ℝ` containing both
`Icc (Bu.lower 0) (Bu.upper 0)` and `uTarget`: if `fN` is concave on `S` and has derivative `d`
at `uTarget`, then `satCoord Bu 0 uTarget` maximizes the taxed utility `u ↦ fN u + (-d * u)` over
`Icc (Bu.lower 0) (Bu.upper 0)`. -/
theorem isMaxOn_taxedUtility_of_concaveOn (Bu : BoxBounds 1) {S : Set ℝ} {fN : ℝ → ℝ}
    {uTarget d : ℝ} (hIcc : Icc (Bu.lower 0) (Bu.upper 0) ⊆ S) (huT : uTarget ∈ S)
    (hf_conc : ConcaveOn ℝ S fN) (hf_deriv : HasDerivAt fN d uTarget) :
    IsMaxOn (fun u ↦ fN u + (-d * u)) (Icc (Bu.lower 0) (Bu.upper 0))
      (satCoord Bu 0 uTarget) := by
  let g : ℝ → ℝ := fun u ↦ fN u + (-d * u)
  have hg_conc : ConcaveOn ℝ S g := by
    refine ⟨hf_conc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hf_ineq := hf_conc.2 hx hy ha hb hab
    simp only [g, smul_eq_mul] at hf_ineq ⊢
    linarith [show a * (-d * x) + b * (-d * y) = -d * (a * x + b * y) by ring]
  have hg_deriv : HasDerivAt g 0 uTarget := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -d * u) (-d) uTarget := by
      simpa using (hasDerivAt_id uTarget).const_mul (-d)
    have hadd := hf_deriv.fun_add hlin
    rwa [add_neg_cancel] at hadd
  have hg_max : IsMaxOn g S uTarget :=
    isMaxOn_of_concaveOn_hasDerivAt_zero huT hg_conc hg_deriv
  intro v hv
  change g v ≤ g (satCoord Bu 0 uTarget)
  rcases le_total uTarget (Bu.lower 0) with hle_low | hge_low
  · rw [satCoord_eq_lower Bu hle_low]
    rcases eq_or_lt_of_le hle_low with h_eq | hlt_low
    · rw [← h_eq]; exact hg_max (hIcc hv)
    · rcases eq_or_lt_of_le hv.1 with hveq | hlt_v
      · rw [← hveq]
      · let θ : ℝ := (Bu.lower 0 - uTarget) / (v - uTarget)
        have hden : 0 < v - uTarget := by linarith
        have hθ_nonneg : 0 ≤ θ := div_nonneg (by linarith) hden.le
        have h1θ_nonneg : 0 ≤ 1 - θ := by
          have : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
          linarith
        have hpt : (1 - θ) * uTarget + θ * v = Bu.lower 0 := by
          dsimp [θ]
          field_simp [hden.ne']
          ring
        have hcomb := hg_conc.2 huT (hIcc hv) h1θ_nonneg hθ_nonneg (by ring)
        simp only [smul_eq_mul] at hcomb
        rw [hpt] at hcomb
        have hgv_le : g v ≤ g uTarget := hg_max (hIcc hv)
        nlinarith
  · rcases le_total uTarget (Bu.upper 0) with hle_up | hge_up
    · rw [satCoord_eq_self Bu ⟨hge_low, hle_up⟩]
      exact hg_max (hIcc hv)
    · rw [satCoord_eq_upper Bu hge_up]
      rcases eq_or_lt_of_le hge_up with h_eq | hlt_up
      · rw [h_eq]; exact hg_max (hIcc hv)
      · rcases eq_or_lt_of_le hv.2 with hveq | hlt_v
        · rw [hveq]
        · let θ : ℝ := (Bu.upper 0 - v) / (uTarget - v)
          have hden : 0 < uTarget - v := by linarith
          have hθ_nonneg : 0 ≤ θ := div_nonneg (by linarith) hden.le
          have h1θ_nonneg : 0 ≤ 1 - θ := by
            have : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
            linarith
          have hpt : (1 - θ) * v + θ * uTarget = Bu.upper 0 := by
            dsimp [θ]
            field_simp [hden.ne']
            ring
          have hcomb := hg_conc.2 (hIcc hv) huT h1θ_nonneg hθ_nonneg (by ring)
          simp only [smul_eq_mul] at hcomb
          rw [hpt] at hcomb
          have hgv_le : g v ≤ g uTarget := hg_max (hIcc hv)
          nlinarith

/-- Repaired taxation optimality theorem: if `fN : ℝ → ℝ` is concave on an interval covering both
`Icc (Bu.lower 0) (Bu.upper 0)` and `uTarget`, and `HasDerivAt fN d uTarget`, then the saturated
target control `satCoord Bu 0 uTarget` maximizes the taxed utility `u ↦ fN u + (-d * u)` over
`Icc (Bu.lower 0) (Bu.upper 0)`. -/
theorem isMaxOn_taxedUtility_of_concave (Bu : BoxBounds 1) {fN : ℝ → ℝ} {uTarget d : ℝ}
    (hf_conc : ConcaveOn ℝ (Icc (min (Bu.lower 0) uTarget) (max (Bu.upper 0) uTarget)) fN)
    (hf_deriv : HasDerivAt fN d uTarget) :
    IsMaxOn (fun u ↦ fN u + (-d * u)) (Icc (Bu.lower 0) (Bu.upper 0))
      (satCoord Bu 0 uTarget) := by
  refine isMaxOn_taxedUtility_of_concaveOn Bu ?_ ?_ hf_conc hf_deriv
  · intro u hu
    exact ⟨(min_le_left _ _).trans hu.1, hu.2.trans (le_max_left _ _)⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- Global-concavity specialization of `isMaxOn_taxedUtility_of_concave`. -/
theorem isMaxOn_taxedUtility_of_concave_univ (Bu : BoxBounds 1) {fN : ℝ → ℝ} {uTarget d : ℝ}
    (hf_conc : ConcaveOn ℝ Set.univ fN) (hf_deriv : HasDerivAt fN d uTarget) :
    IsMaxOn (fun u ↦ fN u + (-d * u)) (Icc (Bu.lower 0) (Bu.upper 0))
      (satCoord Bu 0 uTarget) :=
  isMaxOn_taxedUtility_of_concaveOn Bu (subset_univ _) (mem_univ _) hf_conc hf_deriv

/-- Feedback-control specialization of `isMaxOn_taxedUtility_of_concave`: when `m = 1`, the
saturated state-feedback action `satFeedback Bu K x₀ u₀ x 0` maximizes the taxed utility of the
`N`th stakeholder over `[Bu.lower 0, Bu.upper 0]`. -/
theorem isMaxOn_taxedUtility_satFeedback {n : ℕ} (Bu : BoxBounds 1)
    (K : Matrix (Fin 1) (Fin n) ℝ) (x₀ x : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin 1)) (fN : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → ℝ)
    {d : ℝ}
    (hf_conc : ConcaveOn ℝ
      (Icc (min (Bu.lower 0) ((WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀) 0))
        (max (Bu.upper 0) ((WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀) 0)))
      (fun u ↦ fN x (WithLp.toLp 2 (fun _ ↦ u))))
    (hf_deriv : HasDerivAt (fun u ↦ fN x (WithLp.toLp 2 (fun _ ↦ u))) d
      ((WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀) 0)) :
    IsMaxOn (fun u ↦ fN x (WithLp.toLp 2 (fun _ ↦ u)) + (-d * u))
      (Icc (Bu.lower 0) (Bu.upper 0)) (satFeedback Bu K x₀ u₀ x 0) := by
  simpa only [satFeedback_apply, satVec_apply] using
    isMaxOn_taxedUtility_of_concave Bu hf_conc hf_deriv

/-- Counterexample showing that a constant-sign derivative on `[1, 2]` does not suffice for the
linear tax `-deriv f₁ uTarget * u` to induce maximization at `satCoord Bu 0 uTarget`: the smooth
`[0, 1]`-valued convex function `f₁ u = u ^ 2 / 4` has `deriv f₁ u = u / 2 > 0` on `[1, 2]`, yet
at `uTarget = 3 / 2`, `u ↦ f₁ u + (-(3 / 4) * u)` is not maximized at `3 / 2` on `[1, 2]`. -/
theorem constant_sign_deriv_not_sufficient_taxation :
    ∃ (Bu : BoxBounds 1) (f₁ : ℝ → ℝ) (uTarget d : ℝ),
      Bu.lower 0 = 1 ∧ Bu.upper 0 = 2 ∧
      ContDiff ℝ ⊤ f₁ ∧
      (∀ u ∈ Icc (Bu.lower 0) (Bu.upper 0), f₁ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Icc (Bu.lower 0) (Bu.upper 0), HasDerivAt f₁ (u / 2) u ∧ 0 < deriv f₁ u) ∧
      uTarget = 3 / 2 ∧ HasDerivAt f₁ d uTarget ∧
      ¬ IsMaxOn (fun u ↦ f₁ u + (-d * u)) (Icc (Bu.lower 0) (Bu.upper 0))
        (satCoord Bu 0 uTarget) := by
  let Bu : BoxBounds 1 := ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num⟩
  let f₁ : ℝ → ℝ := fun u ↦ u ^ 2 / 4
  refine ⟨Bu, f₁, 3 / 2, 3 / 4, rfl, rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · exact (contDiff_id.pow 2).div_const 4
  · intro u hu
    simp only [Bu] at hu
    dsimp only [f₁]
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.1, hu.2]⟩
  · intro u hu
    simp only [Bu] at hu
    have hd : HasDerivAt f₁ (u / 2) u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (((2 : ℕ) * u ^ (2 - 1)) / 4) u :=
        (hasDerivAt_pow 2 u).div_const 4
      convert hsq using 1
      ring
    refine ⟨hd, ?_⟩
    rw [hd.deriv]
    linarith [hu.1]
  · have hd : HasDerivAt f₁ ((3 / 2 : ℝ) / 2) (3 / 2) := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (((2 : ℕ) * (3 / 2 : ℝ) ^ (2 - 1)) / 4)
          (3 / 2) :=
        (hasDerivAt_pow 2 (3 / 2)).div_const 4
      convert hsq using 1
      ring
    simpa [show ((3 / 2 : ℝ) / 2) = 3 / 4 by norm_num] using hd
  · intro hmax
    have hsat : satCoord Bu 0 (3 / 2) = 3 / 2 :=
      satCoord_eq_self Bu (by simp [Bu]; norm_num)
    have h1 : f₁ 1 + (-(3 / 4) * 1) ≤ f₁ (satCoord Bu 0 (3 / 2)) +
        (-(3 / 4) * satCoord Bu 0 (3 / 2)) :=
      hmax (by simp [Bu])
    rw [hsat] at h1
    dsimp [f₁] at h1
    norm_num at h1

end TaxationPolicy

/-! ### Gradient-ascent dynamics and Nash equilibrium -/

section GradientAscentAndNash

/-- Directional gradient-ascent step property: if `g : ℝ → ℝ` has derivative `d` at `x`, then
there exists `l > 0` such that `g x ≤ g (x + l * d)` (with strict increase `g x < g (x + l * d)`
whenever `d ≠ 0`). -/
theorem exists_pos_le_of_hasDerivAt {g : ℝ → ℝ} {x d : ℝ} (hg : HasDerivAt g d x) :
    (∃ l > 0, g x ≤ g (x + l * d)) ∧ (d ≠ 0 → ∃ l > 0, g x < g (x + l * d)) := by
  have hstrict : d ≠ 0 → ∃ l > 0, g x < g (x + l * d) := by
    intro hd
    have hcomp : HasDerivAt (fun t : ℝ ↦ g (x + t * d)) (d * d) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x + t * d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x
      have hg0 : HasDerivAt g d (x + 0 * d) := by simpa using hg
      exact hg0.comp 0 hlin
    have htend : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (g (x + t * d) - g x))
        (𝓝[>] (0 : ℝ)) (𝓝 (d * d)) := by
      simpa [smul_eq_mul] using hcomp.tendsto_slope_zero_right
    have hpos : 0 < d * d := mul_self_pos.mpr hd
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (g (x + t * d) - g x) :=
      htend.eventually (Ioi_mem_nhds hpos)
    obtain ⟨l, hl_pos, hl_ineq⟩ := (hev.and self_mem_nhdsWithin).exists
    have hmul := mul_pos hl_ineq hl_pos
    have hcancel : l * (l⁻¹ * (g (x + l * d) - g x)) = g (x + l * d) - g x := by
      rw [← mul_assoc, mul_inv_cancel₀ hl_ineq.ne', one_mul]
    rw [hcancel] at hmul
    exact ⟨l, hl_ineq, sub_pos.mp hmul⟩
  refine ⟨?_, hstrict⟩
  by_cases hd : d = 0
  · refine ⟨1, one_pos, ?_⟩
    simp [hd]
  · obtain ⟨l, hl_pos, hlt⟩ := hstrict hd
    exact ⟨l, hl_pos, hlt.le⟩

/-- One-step box-saturated gradient-ascent state transition
`σ_x(x + μ · grad(x, u))`. -/
noncomputable def gradAscentStep {n m : ℕ} (Bx : BoxBounds n) (μ : ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  satVec Bx (WithLp.toLp 2 (fun i ↦ x i + μ * grad i x u))

/-- Definitional expansion of `gradAscentStep`. -/
theorem gradAscentStep_def {n m : ℕ} (Bx : BoxBounds n) (μ : ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    gradAscentStep Bx μ grad =
      fun x u ↦ satVec Bx (WithLp.toLp 2 (fun i ↦ x i + μ * grad i x u)) := rfl

/-- Pointwise evaluation of `gradAscentStep`. -/
@[simp, grind =]
theorem gradAscentStep_apply {n m : ℕ} (Bx : BoxBounds n) (μ : ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    gradAscentStep Bx μ grad x u =
      satVec Bx (WithLp.toLp 2 (fun i ↦ x i + μ * grad i x u)) := rfl

/-- Coordinatewise evaluation of `gradAscentStep`. -/
theorem gradAscentStep_coord_apply {n m : ℕ} (Bx : BoxBounds n) (μ : ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    gradAscentStep Bx μ grad x u i = satCoord Bx i (x i + μ * grad i x u) := by
  rw [gradAscentStep_apply, satVec_apply]

/-- `gradAscentStep` always lands in `boxDomain Bx`. -/
theorem gradAscentStep_mem_boxDomain {n m : ℕ} (Bx : BoxBounds n) (μ : ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    gradAscentStep Bx μ grad x u ∈ boxDomain Bx :=
  satVec_mem_boxDomain Bx _

/-- Quadratic utility function of the agent managing coordinate `i` whose coordinate gradient ascent
recovers the affine state-space update `Ax + Bu + h`. -/
noncomputable def quadAgentUtility {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  (1 / μ) * ((1 / 2) * (A i i - 1) * x i ^ 2 +
    (∑ j ∈ Finset.univ.erase i, A i j * x j) * x i +
    (∑ l, B i l * u l) * x i + h i * x i)

/-- Definitional expansion of `quadAgentUtility`. -/
theorem quadAgentUtility_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) (x : Fin n → ℝ) :
    quadAgentUtility A B h μ u i x =
      (1 / μ) * ((1 / 2) * (A i i - 1) * x i ^ 2 +
        (∑ j ∈ Finset.univ.erase i, A i j * x j) * x i +
        (∑ l, B i l * u l) * x i + h i * x i) := rfl

/-- Pointwise evaluation of `quadAgentUtility`. -/
@[simp, grind =]
theorem quadAgentUtility_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) (x : Fin n → ℝ) :
    quadAgentUtility A B h μ u i x =
      (1 / μ) * ((1 / 2) * (A i i - 1) * x i ^ 2 +
        (∑ j ∈ Finset.univ.erase i, A i j * x j) * x i +
        (∑ l, B i l * u l) * x i + h i * x i) := rfl

/-- Simplified quadratic slice formula for `quadAgentUtility` under `Function.update`. -/
private theorem quadAgentUtility_update_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) (x : Fin n → ℝ) (z : ℝ) :
    quadAgentUtility A B h μ u i (Function.update x i z) =
      (1 / μ) * ((1 / 2) * (A i i - 1) * z ^ 2 +
        (∑ j ∈ Finset.univ.erase i, A i j * x j + ∑ l, B i l * u l + h i) * z) := by
  simp only [quadAgentUtility_apply, Function.update_self]
  have hsum : ∑ j ∈ Finset.univ.erase i, A i j * Function.update x i z j =
      ∑ j ∈ Finset.univ.erase i, A i j * x j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum]
  ring

/-- Helper equating the affine sum `A i i * t + ∑ j ∈ univ.erase i, A i j * x j + ...` with the
linear dynamics row `(A *ᵥ x + B *ᵥ u.ofLp + h.ofLp) i`. -/
private theorem row_add_erase_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) (x : Fin n → ℝ) :
    A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j + ∑ l, B i l * u l + h i =
      (A *ᵥ x + B *ᵥ u.ofLp + h.ofLp) i := by
  have hrow : A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j = (A *ᵥ x) i := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j) (Finset.mem_univ i)
  have hB : ∑ l, B i l * u l = (B *ᵥ u.ofLp) i := rfl
  simp only [Pi.add_apply, hrow, hB]

/-- Derivative of `quadAgentUtility` in coordinate `i` at any scalar value `z : ℝ`. -/
private theorem hasDerivAt_quadAgentUtility_at {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) (x : Fin n → ℝ) (z : ℝ) :
    HasDerivAt (fun w ↦ quadAgentUtility A B h μ u i (Function.update x i w))
      ((1 / μ) * ((A i i - 1) * z +
        (∑ j ∈ Finset.univ.erase i, A i j * x j + ∑ l, B i l * u l + h i))) z := by
  have heq : (fun w ↦ quadAgentUtility A B h μ u i (Function.update x i w)) =
      fun w ↦ (1 / μ) * ((1 / 2) * (A i i - 1) * w ^ 2 +
        (∑ j ∈ Finset.univ.erase i, A i j * x j + ∑ l, B i l * u l + h i) * w) := by
    ext w
    exact quadAgentUtility_update_eq A B h μ u i x w
  rw [heq]
  have hsq : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * (A i i - 1) * w ^ 2)
      ((A i i - 1) * z) z := by
    have h1 := ((hasDerivAt_pow 2 z).const_mul ((1 / 2 : ℝ) * (A i i - 1)))
    convert h1 using 1
    ring
  have hlin : HasDerivAt (fun w : ℝ ↦
      (∑ j ∈ Finset.univ.erase i, A i j * x j + ∑ l, B i l * u l + h i) * w)
      (∑ j ∈ Finset.univ.erase i, A i j * x j + ∑ l, B i l * u l + h i) z := by
    simpa using (hasDerivAt_id z).const_mul
      (∑ j ∈ Finset.univ.erase i, A i j * x j + ∑ l, B i l * u l + h i)
  exact (hsq.add hlin).const_mul (1 / μ)

/-- First coordinate derivative of `quadAgentUtility` in component `i` at `x i` equals
`((A *ᵥ x + B *ᵥ u.ofLp + h.ofLp) i - x i) / μ` when `μ ≠ 0`. -/
theorem hasDerivAt_quadAgentUtility {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : μ ≠ 0)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun z ↦ quadAgentUtility A B h μ u i (Function.update x i z))
      (((A *ᵥ x + B *ᵥ u.ofLp + h.ofLp) i - x i) / μ) (x i) := by
  have hd := hasDerivAt_quadAgentUtility_at A B h μ u i x (x i)
  have hval : (1 / μ) * ((A i i - 1) * x i +
      (∑ j ∈ Finset.univ.erase i, A i j * x j + ∑ l, B i l * u l + h i)) =
      ((A *ᵥ x + B *ᵥ u.ofLp + h.ofLp) i - x i) / μ := by
    have hrow := row_add_erase_eq A B h u i x
    field_simp [hμ]
    linarith
  rwa [hval] at hd

/-- Second coordinate derivative of `quadAgentUtility` in component `i` at `x i` equals
`(A i i - 1) / μ` when `μ ≠ 0`. -/
theorem hasDerivAt_quadAgentUtility_deriv {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : μ ≠ 0)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) (x : Fin n → ℝ) :
    HasDerivAt
      (fun z ↦ deriv (fun w ↦ quadAgentUtility A B h μ u i (Function.update x i w)) z)
      ((A i i - 1) / μ) (x i) := by
  have heq : (fun z ↦ deriv (fun w ↦ quadAgentUtility A B h μ u i (Function.update x i w)) z) =
      fun z ↦ (1 / μ) * ((A i i - 1) * z +
        (∑ j ∈ Finset.univ.erase i, A i j * x j + ∑ l, B i l * u l + h i)) := by
    ext z
    exact (hasDerivAt_quadAgentUtility_at A B h μ u i x z).deriv
  rw [heq]
  let c : ℝ := ∑ j ∈ Finset.univ.erase i, A i j * x j + ∑ l, B i l * u l + h i
  have hlin : HasDerivAt (fun z : ℝ ↦ (A i i - 1) * z + c) (A i i - 1) (x i) := by
    simpa using ((hasDerivAt_id (x i)).const_mul (A i i - 1)).add_const c
  have hres := hlin.const_mul (1 / μ)
  have hval : (1 / μ) * (A i i - 1) = (A i i - 1) / μ := by field_simp [hμ]
  rwa [hval] at hres

/-- Second coordinate derivative sign equivalence for `quadAgentUtility`: when `0 < μ`,
`deriv (deriv (fun w ↦ quadAgentUtility A B h μ u i (Function.update x i w))) (x i) < 0`
holds if and only if `A i i < 1`. -/
theorem quadAgentUtility_secondDeriv_neg_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) (x : Fin n → ℝ) :
    deriv (fun z ↦ deriv (fun w ↦ quadAgentUtility A B h μ u i (Function.update x i w)) z)
        (x i) < 0 ↔ A i i < 1 := by
  rw [(hasDerivAt_quadAgentUtility_deriv A B h hμ.ne' u i x).deriv, div_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inr ⟨by linarith, hμ⟩

/-- When `μ ≠ 0`, `gradAscentStep` driven by the coordinate derivatives of `quadAgentUtility`
equals `affineSatStep Bx A B h`. -/
theorem gradAscentStep_quadAgentUtility_eq_affineSatStep {n m : ℕ} (Bx : BoxBounds n)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : μ ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    gradAscentStep Bx μ
      (fun i y v ↦ deriv (fun z ↦ quadAgentUtility A B h μ v i (Function.update y.ofLp i z))
        (y i)) x u =
      affineSatStep Bx A B h x u := by
  rw [gradAscentStep_apply, affineSatStep_apply]
  congr 1
  ext i
  change x i + μ * deriv (fun z ↦ quadAgentUtility A B h μ u i (Function.update x.ofLp i z))
      (x i) = (WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + h) i
  have hderiv : deriv (fun z ↦ quadAgentUtility A B h μ u i (Function.update x.ofLp i z))
      (x i) = ((A *ᵥ x.ofLp + B *ᵥ u.ofLp + h.ofLp) i - x i) / μ :=
    (hasDerivAt_quadAgentUtility A B h hμ u i x.ofLp).deriv
  rw [hderiv, mul_div_cancel₀ _ hμ, PiLp.add_apply]
  change x.ofLp i + ((A *ᵥ x.ofLp + B *ᵥ u.ofLp + h.ofLp) i - x.ofLp i) =
    (A *ᵥ x.ofLp + B *ᵥ u.ofLp) i + h.ofLp i
  simp only [Pi.add_apply]
  ring

/-- Interior zero-gradient theorem: if `x₀` lies in the strict interior of `boxDomain Bx`,
`μ ≠ 0`, and `x₀` is a fixed point of `gradAscentStep Bx μ grad · u₀`, then `grad i x₀ u₀ = 0`
for every coordinate `i`. -/
theorem grad_eq_zero_of_gradAscentStep_eq_self_of_interior {n m : ℕ} {Bx : BoxBounds n} {μ : ℝ}
    (hμ : μ ≠ 0) {grad : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    (hint : ∀ i, Bx.lower i < x₀ i ∧ x₀ i < Bx.upper i)
    (hfix : gradAscentStep Bx μ grad x₀ u₀ = x₀) :
    ∀ i, grad i x₀ u₀ = 0 := by
  intro i
  have hcoord : satCoord Bx i (x₀ i + μ * grad i x₀ u₀) = x₀ i := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hfix
    rwa [gradAscentStep_coord_apply] at this
  have hmem : x₀ i + μ * grad i x₀ u₀ ∈ Icc (Bx.lower i) (Bx.upper i) := by
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hlt
    · rw [satCoord_eq_lower Bx hlt.le] at hcoord
      linarith [(hint i).1]
    · rw [satCoord_eq_upper Bx hlt.le] at hcoord
      linarith [(hint i).2]
  rw [satCoord_eq_self Bx hmem] at hcoord
  have hmul : μ * grad i x₀ u₀ = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hμ

/-- General interior local-maximum and local Nash equilibrium theorem: if `x₀` lies in the strict
interior of `boxDomain Bx`, `μ ≠ 0`, `x₀` is a fixed point of `gradAscentStep` driven by the
coordinate derivatives of agent utilities `uAg : Fin n → (Fin n → ℝ) → ℝ`, each coordinate slice is
continuous at `x₀ i`, and each second coordinate derivative at `x₀ i` is strictly negative, then
every `x₀ i` is a local maximum of its coordinate slice and `x₀.ofLp` is a local pure Nash
equilibrium on `Metric.ball (x₀ i) δ` for some `δ > 0`. -/
theorem isLocalMax_and_localNash_of_interior_gradAscentStep {n m : ℕ} {Bx : BoxBounds n} {μ : ℝ}
    (hμ : μ ≠ 0) {uAg : Fin n → (Fin n → ℝ) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    (hint : ∀ i, Bx.lower i < x₀ i ∧ x₀ i < Bx.upper i)
    (hfix : gradAscentStep Bx μ
      (fun i y _ ↦ deriv (fun z ↦ uAg i (Function.update y.ofLp i z)) (y i)) x₀ u₀ = x₀)
    (hcont : ∀ i, ContinuousAt (fun z ↦ uAg i (Function.update x₀.ofLp i z)) (x₀ i))
    (hd2 : ∀ i, deriv (deriv (fun z ↦ uAg i (Function.update x₀.ofLp i z))) (x₀ i) < 0) :
    (∀ i, IsLocalMax (fun z ↦ uAg i (Function.update x₀.ofLp i z)) (x₀ i)) ∧
      ∃ δ > 0, GameTheory.IsNashEquilibriumOn (fun i ↦ Metric.ball (x₀ i) δ) uAg x₀.ofLp := by
  have hgrad0 := grad_eq_zero_of_gradAscentStep_eq_self_of_interior hμ hint hfix
  have hloc : ∀ i, IsLocalMax (fun z ↦ uAg i (Function.update x₀.ofLp i z)) (x₀ i) := fun i ↦
    isLocalMax_of_deriv_deriv_neg (hd2 i) (hgrad0 i) (hcont i)
  refine ⟨hloc, ?_⟩
  have hball : ∀ i : Fin n, ∃ r > 0, ∀ z ∈ Metric.ball (x₀ i) r,
      uAg i (Function.update x₀.ofLp i z) ≤ uAg i x₀.ofLp := by
    intro i
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp (hloc i)
    refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
    simpa only [Function.update_eq_self] using hr z hz
  choose r hr_pos hr_le using hball
  have hex_δ : ∀ s : Finset (Fin n), ∃ δ > 0, ∀ i ∈ s, δ ≤ r i := by
    intro s
    induction s using Finset.cons_induction with
    | empty => exact ⟨1, one_pos, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | cons i s _ ih =>
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := ih
      refine ⟨min (r i) δ₀, lt_min (hr_pos i) hδ₀_pos, fun j hj ↦ ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hjs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hδ₀ j hjs)
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hex_δ Finset.univ
  refine ⟨δ, hδ_pos, ?_⟩
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ Metric.mem_ball_self hδ_pos, fun i z hz ↦ ?_⟩
  exact hr_le i z (Metric.ball_subset_ball (hδ_le i (Finset.mem_univ i)) hz)

/-- If `x₀` lies in the strict interior of `boxDomain Bx` and is a fixed point of
`affineSatStep Bx A B h · u₀`, then the unsaturated affine fixed-point equation
`A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp + h.ofLp = x₀.ofLp` holds. -/
theorem affine_eq_self_of_affineSatStep_eq_self_of_interior {n m : ℕ} {Bx : BoxBounds n}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    (hint : ∀ i, Bx.lower i < x₀ i ∧ x₀ i < Bx.upper i)
    (hfix : affineSatStep Bx A B h x₀ u₀ = x₀) :
    A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp + h.ofLp = x₀.ofLp := by
  ext i
  have hcoord : satCoord Bx i ((A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp + h.ofLp) i) = x₀ i := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hfix
    simp only [affineSatStep_apply, satVec_apply, PiLp.add_apply] at this
    exact this
  have hmem : (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp + h.ofLp) i ∈ Icc (Bx.lower i) (Bx.upper i) := by
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hlt
    · rw [satCoord_eq_lower Bx hlt.le] at hcoord
      linarith [(hint i).1]
    · rw [satCoord_eq_upper Bx hlt.le] at hcoord
      linarith [(hint i).2]
  rw [satCoord_eq_self Bx hmem] at hcoord
  exact hcoord

/-- Exact quadratic payoff difference under a unilateral deviation `y` in coordinate `i` for
`quadAgentUtility`. -/
private theorem quadAgentUtility_update_sub_self {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : μ ≠ 0)
    (u₀ : EuclideanSpace ℝ (Fin m)) (i : Fin n) (x₀ : Fin n → ℝ) (y : ℝ) :
    quadAgentUtility A B h μ u₀ i (Function.update x₀ i y) -
      quadAgentUtility A B h μ u₀ i x₀ =
      ((1 / 2) * (A i i - 1) * (y - x₀ i) ^ 2 +
        ((A *ᵥ x₀ + B *ᵥ u₀.ofLp + h.ofLp) i - x₀ i) * (y - x₀ i)) / μ := by
  have hy := quadAgentUtility_update_eq A B h μ u₀ i x₀ y
  have hx := quadAgentUtility_update_eq A B h μ u₀ i x₀ (x₀ i)
  rw [Function.update_eq_self] at hx
  rw [hy, hx, ← row_add_erase_eq A B h u₀ i x₀]
  field_simp [hμ]
  ring

/-- Repaired interior Nash equilibrium theorem: for `quadAgentUtility` with `μ > 0` and
`∀ i, A i i < 1`, any fixed point `A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp + h.ofLp = x₀.ofLp` yields an
unconstrained global pure Nash equilibrium `x₀.ofLp` on `Fin n → ℝ`. -/
theorem isNashEquilibrium_quadAgentUtility_of_affine_eq {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)} {μ : ℝ}
    (hμ : 0 < μ) (hA : ∀ i, A i i < 1)
    (hfix : A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp + h.ofLp = x₀.ofLp) :
    GameTheory.IsNashEquilibrium (quadAgentUtility A B h μ u₀) x₀.ofLp := by
  rw [GameTheory.isNashEquilibrium_iff]
  intro i y
  have hdiff := quadAgentUtility_update_sub_self A B h hμ.ne' u₀ i x₀.ofLp y
  have hrow : (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp + h.ofLp) i - x₀.ofLp i = 0 := by
    rw [hfix, sub_self]
  rw [hrow, zero_mul, add_zero] at hdiff
  have hneg : (1 / 2 : ℝ) * (A i i - 1) * (y - x₀.ofLp i) ^ 2 ≤ 0 := by
    have hA' : A i i - 1 ≤ 0 := sub_nonpos.mpr (hA i).le
    nlinarith [sq_nonneg (y - x₀.ofLp i)]
  have hdiv : ((1 / 2 : ℝ) * (A i i - 1) * (y - x₀.ofLp i) ^ 2) / μ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hneg hμ.le
  linarith

/-- Strict interior fixed points of `affineSatStep Bx A B h · u₀` yield unconstrained global pure
Nash equilibria of `quadAgentUtility A B h μ u₀` whenever `μ > 0` and `∀ i, A i i < 1`. -/
theorem isNashEquilibrium_quadAgentUtility_of_interior_fixedPoint {n m : ℕ} {Bx : BoxBounds n}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)} {μ : ℝ}
    (hμ : 0 < μ) (hA : ∀ i, A i i < 1)
    (hint : ∀ i, Bx.lower i < x₀ i ∧ x₀ i < Bx.upper i)
    (hfix : affineSatStep Bx A B h x₀ u₀ = x₀) :
    GameTheory.IsNashEquilibrium (quadAgentUtility A B h μ u₀) x₀.ofLp :=
  isNashEquilibrium_quadAgentUtility_of_affine_eq hμ hA
    (affine_eq_self_of_affineSatStep_eq_self_of_interior hint hfix)

/-- Constrained Nash equilibrium at all box fixed points (including boundary points): if
`affineSatStep Bx A B h x₀ u₀ = x₀`, `μ > 0`, and `∀ i, A i i < 1`, then `x₀.ofLp` is a
constrained pure Nash equilibrium of `quadAgentUtility A B h μ u₀` on the box strategy sets
`{y | y ∈ Icc (Bx.lower i) (Bx.upper i)}`. -/
theorem isNashEquilibriumOn_quadAgentUtility_of_fixedPoint {n m : ℕ} {Bx : BoxBounds n}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)} {μ : ℝ}
    (hμ : 0 < μ) (hA : ∀ i, A i i < 1)
    (hfix : affineSatStep Bx A B h x₀ u₀ = x₀) :
    GameTheory.IsNashEquilibriumOn (fun i ↦ {y | y ∈ Icc (Bx.lower i) (Bx.upper i)})
      (quadAgentUtility A B h μ u₀) x₀.ofLp := by
  have hx₀ : x₀ ∈ boxDomain Bx := hfix ▸ affineSatStep_mem_boxDomain Bx A B h x₀ u₀
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ (mem_boxDomain_iff.mp hx₀) i, fun i y hy ↦ ?_⟩
  have hdiff := quadAgentUtility_update_sub_self A B h hμ.ne' u₀ i x₀.ofLp y
  have hcoord : satCoord Bx i ((A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp + h.ofLp) i) = x₀ i := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hfix
    simp only [affineSatStep_apply, satVec_apply, PiLp.add_apply] at this
    exact this
  have hvar : ((A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp + h.ofLp) i - x₀.ofLp i) * (y - x₀.ofLp i) ≤ 0 := by
    set z := (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp + h.ofLp) i
    rcases le_total z (Bx.lower i) with hzl | hzl
    · rw [satCoord_eq_lower Bx hzl] at hcoord
      have hx_low : x₀.ofLp i = Bx.lower i := hcoord.symm
      rw [hx_low]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hzl) (sub_nonneg.mpr hy.1)
    · rcases le_total z (Bx.upper i) with hzu | hzu
      · rw [satCoord_eq_self Bx ⟨hzl, hzu⟩] at hcoord
        have hxz : z - x₀.ofLp i = 0 := by linarith
        rw [hxz, zero_mul]
      · rw [satCoord_eq_upper Bx hzu] at hcoord
        have hx_up : x₀.ofLp i = Bx.upper i := hcoord.symm
        rw [hx_up]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hzu) (sub_nonpos.mpr hy.2)
  have hquad : (1 / 2 : ℝ) * (A i i - 1) * (y - x₀.ofLp i) ^ 2 ≤ 0 := by
    have hA' : A i i - 1 ≤ 0 := sub_nonpos.mpr (hA i).le
    nlinarith [sq_nonneg (y - x₀.ofLp i)]
  have hdiv : ((1 / 2 : ℝ) * (A i i - 1) * (y - x₀.ofLp i) ^ 2 +
      ((A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp + h.ofLp) i - x₀.ofLp i) * (y - x₀.ofLp i)) / μ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (add_nonpos hquad hvar) hμ.le
  linarith

/-- Boundary counterexample: on `[0, 1]` with `μ = 1` and `[0, 1]`-valued smooth utility
`u₁ z = 1 - z`, `x₀ = 0 ∈ [0, 1]` is a fixed point of `gradAscentStep`
(`satCoord Bx 0 (0 + 1 * (-1)) = 0`), yet `deriv u₁ 0 = -1 ≠ 0`. -/
theorem boundary_equilibrium_nonzero_deriv_counterexample :
    ∃ (Bx : BoxBounds 1) (μ : ℝ) (u₁ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
      Bx.lower 0 = 0 ∧ Bx.upper 0 = 1 ∧ μ = 1 ∧ u₁ = (fun z ↦ 1 - z) ∧
      (∀ z ∈ Icc (Bx.lower 0) (Bx.upper 0), u₁ z ∈ Icc (0 : ℝ) 1) ∧
      x₀ ∈ boxDomain Bx ∧
      gradAscentStep Bx μ (fun _ x _ ↦ deriv u₁ (x 0)) x₀ (0 : EuclideanSpace ℝ (Fin 1)) = x₀ ∧
      satCoord Bx 0 (x₀ 0 + μ * deriv u₁ (x₀ 0)) = x₀ 0 ∧
      deriv u₁ (x₀ 0) = -1 ∧ deriv u₁ (x₀ 0) ≠ 0 := by
  let Bx : BoxBounds 1 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_le_one⟩
  let u₁ : ℝ → ℝ := fun z ↦ 1 - z
  have hd : deriv u₁ 0 = -1 := ((hasDerivAt_id (0 : ℝ)).const_sub 1).deriv
  refine ⟨Bx, 1, u₁, 0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Bx, u₁, mem_Icc] at hz ⊢
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  · rw [mem_boxDomain_iff]
    intro i
    fin_cases i
    simp [Bx]
  · ext i
    fin_cases i
    rw [gradAscentStep_coord_apply]
    change satCoord Bx 0 (0 + 1 * deriv u₁ 0) = 0
    rw [hd]
    exact satCoord_eq_lower Bx (by norm_num [Bx])
  · change satCoord Bx 0 (0 + 1 * deriv u₁ 0) = 0
    rw [hd]
    exact satCoord_eq_lower Bx (by norm_num [Bx])
  · exact hd
  · change deriv u₁ 0 ≠ 0
    rw [hd]
    norm_num

/-- Quadratic boundary witness: for `n = m = 1`, `[0, 1]`, `A = 0`, `B = 0`, `h = -1`, `μ = 1`,
`x₀ = 0` is a boundary fixed point of `affineSatStep` with `A 0 0 < 1` that is a constrained
Nash equilibrium of `quadAgentUtility` on `[0, 1]` yet has nonzero derivative `-1` and is not an
unconstrained Nash equilibrium on `ℝ`. -/
theorem boundary_equilibrium_quadAgentUtility_nonzero_deriv :
    ∃ (Bx : BoxBounds 1) (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (h x₀ : EuclideanSpace ℝ (Fin 1)) (u₀ : EuclideanSpace ℝ (Fin 1)) (μ : ℝ),
      Bx.lower 0 = 0 ∧ Bx.upper 0 = 1 ∧ 0 < μ ∧ (∀ i, A i i < 1) ∧
      x₀ ∈ boxDomain Bx ∧
      affineSatStep Bx A B h x₀ u₀ = x₀ ∧
      deriv (fun z ↦ quadAgentUtility A B h μ u₀ 0 (Function.update x₀.ofLp 0 z)) (x₀ 0) ≠ 0 ∧
      GameTheory.IsNashEquilibriumOn (fun i ↦ {y | y ∈ Icc (Bx.lower i) (Bx.upper i)})
        (quadAgentUtility A B h μ u₀) x₀.ofLp ∧
      ¬ GameTheory.IsNashEquilibrium (quadAgentUtility A B h μ u₀) x₀.ofLp := by
  let Bx : BoxBounds 1 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_le_one⟩
  let A0 : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B0 : Matrix (Fin 1) (Fin 1) ℝ := 0
  let h : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let x0 : EuclideanSpace ℝ (Fin 1) := 0
  let u0 : EuclideanSpace ℝ (Fin 1) := 0
  have hfix : affineSatStep Bx A0 B0 h x0 u0 = x0 := by
    ext i
    fin_cases i
    simp only [affineSatStep_apply, satVec_apply, PiLp.add_apply]
    change satCoord Bx 0 ((A0 *ᵥ x0.ofLp + B0 *ᵥ u0.ofLp) 0 + h 0) = 0
    simp only [A0, B0, Matrix.zero_mulVec, Pi.zero_apply, zero_add]
    exact satCoord_eq_lower Bx (by norm_num [Bx, h])
  have hderiv :
      deriv (fun z ↦ quadAgentUtility A0 B0 h 1 u0 0 (Function.update x0.ofLp 0 z))
        (x0 0) = -1 := by
    have hd := (hasDerivAt_quadAgentUtility A0 B0 h one_ne_zero u0 0 x0.ofLp).deriv
    change deriv (fun z ↦ quadAgentUtility A0 B0 h 1 u0 0 (Function.update x0.ofLp 0 z))
      (x0 0) = ((A0 *ᵥ x0.ofLp + B0 *ᵥ u0.ofLp + h.ofLp) 0 - x0.ofLp 0) / 1 at hd
    rw [hd]
    simp [A0, B0, x0, h]
  refine ⟨Bx, A0, B0, h, x0, u0, 1, rfl, rfl, one_pos, fun _ ↦ by norm_num [A0],
    hfix ▸ affineSatStep_mem_boxDomain Bx A0 B0 h x0 u0, hfix, ?_,
    isNashEquilibriumOn_quadAgentUtility_of_fixedPoint one_pos (fun _ ↦ by norm_num [A0]) hfix, ?_⟩
  · rw [hderiv]
    norm_num
  · intro hne
    have hneg := hne 0 (-1)
    simp only [quadAgentUtility_apply, Function.update_self, A0, B0, x0, u0, h] at hneg
    norm_num at hneg

end GradientAscentAndNash

end Papers.arxiv_2109_01428

end
