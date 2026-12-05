module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Leonardos, Georgios Piliouras,
   Kelly Spendlove, "Exploration-Exploitation in Multi-Agent Competition: Convergence with
   Bounded Rationality", arXiv:2106.12928 (v1), https://arxiv.org/abs/2106.12928. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.GameTheory.PolymatrixGame
public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Weighted Zero-Sum Polymatrix Games, Q-Learning Dynamics, QRE, and Weighted KL Divergence

Core definitions, structural identities, and weighted constant-sum decomposition for
Stefanos Leonardos, Georgios Piliouras, and Kelly Spendlove, *Exploration-Exploitation in
Multi-Agent Competition: Convergence with Bounded Rationality* (`arXiv:2106.12928v1`), built on
canonical `GameTheory.PolymatrixGame`, `ProbabilityTheory.IsProbDist`,
`ProbabilityTheory.gibbsWeight`, `TauCeti.stdSimplexBoundary`, and `InformationTheory.discreteKLDiv`
carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_12928.IsInteriorProbDist`, `Papers.arxiv_2106_12928.simplexSet`,
  `Papers.arxiv_2106_12928.simplexInterior`,
  `Papers.arxiv_2106_12928.mem_stdSimplexBoundary_iff_isProbDist`,
  `Papers.arxiv_2106_12928.mixedProfiles`, `Papers.arxiv_2106_12928.profileInterior`:
  interior (full-support) simplex distributions, boundary characterization via
  `TauCeti.stdSimplexBoundary`, and product strategy spaces.
* `Papers.arxiv_2106_12928.IsWeightedZeroSum`, `Papers.arxiv_2106_12928.IsPayoffEquivalent`,
  `Papers.arxiv_2106_12928.rescaledPolymatrixGame`,
  `Papers.arxiv_2106_12928.exists_pairwiseConstantSum_of_isWeightedZeroSum`,
  `Papers.arxiv_2106_12928.weighted_cross_payoff_sum_eq_zero`,
  `Papers.arxiv_2106_12928.weighted_payoff_diff_sum_eq_zero`: weighted zero-sum polymatrix games,
  edge-sum characterization, $w_k$-payoff equivalence, Property 2 (`prop:transformation`), and
  Lemma 4.3 (`lem:summation`).
* `Papers.arxiv_2106_12928.isInteriorProbDist_gibbsWeight`,
  `Papers.arxiv_2106_12928.continuous_gibbsWeight`,
  `Papers.arxiv_2106_12928.qLearningField`, `Papers.arxiv_2106_12928.IsQRE`,
  `Papers.arxiv_2106_12928.IsQLearningTrajectory`: Boltzmann (`ProbabilityTheory.gibbsWeight`)
  choice distribution properties (`\eqref{eq:update_x}`), continuous-time smooth Q-learning vector
  field (`\eqref{eq:kdynamics}`), Quantal Response Equilibria (`\eqref{eq:kqre}`), and forward
  Q-learning trajectories.
* `Papers.arxiv_2106_12928.profileKLDiv`, `Papers.arxiv_2106_12928.weightedKLDiv`,
  `Papers.arxiv_2106_12928.discreteKLDiv_add_symm_eq_dotProduct`,
  `Papers.arxiv_2106_12928.half_mul_l1NormVec_sq_le_discreteKLDiv`: profile and weighted KL
  divergences (Definition 1), symmetrized KL log-difference identity (Property 1), and discrete
  Pinsker bound.

## Source correspondence

* `polymatrix.tex` (`arXiv:2106.12928v1`):
  * Section 2, equations `\eqref{eq:utility}`, `\eqref{eq:zsprop}`, `\eqref{eq:zsequivalent}`,
    `\eqref{eq:knash}`: `mixedProfiles`, `profileInterior`, `IsWeightedZeroSum`,
    `sum_weighted_mixedPayoff_eq_sum_edgeFinset`, `isWeightedZeroSum_iff_edgeFinset`.
  * Section 3, equations `\eqref{eq:update_x}`, `\eqref{eq:kdynamics}`, `\eqref{eq:kqre}`:
    `ProbabilityTheory.gibbsWeight`, `qLearningField`, `IsQRE`, `IsQLearningTrajectory`.
  * Section 4, Definition 1 (`\label{def:kldivergence}`, `\eqref{eq:defkl}`,
    `\eqref{eq:weightedkl}`) and Lemma 4.3 (`\label{lem:summation}`, `\eqref{eq:summation}`):
    `profileKLDiv`, `weightedKLDiv`, `weighted_cross_payoff_sum_eq_zero`.
* `appendix_v2.tex` (`arXiv:2106.12928v1`):
  * Appendix B, Property 1: `discreteKLDiv_add_symm_eq_dotProduct`.
  * Appendix B, Definition 2 ($w_k$-Payoff equivalence) and Property 2
    (`\label{prop:transformation}`, `\eqref{eq:appendix:trans1}`, `\eqref{eq:appendix:trans2}`,
    `\eqref{eq:appendix:trans3}`): `IsPayoffEquivalent`, `rescaledPolymatrixGame`,
    `exists_pairwiseConstantSum_of_isWeightedZeroSum`.

## Formalization Notes

None in the results of this module; see `README.md#formalization-notes` for Appendix A/C notes.
-/

public section

namespace Papers.arxiv_2106_12928

open GameTheory InformationTheory ProbabilityTheory Matrix Set
open scoped BigOperators

/-! ### 1. Simplex interior, boundary, and mixed strategy profile spaces -/

section SimplexSpaces

variable {α : Type*} [Fintype α]

/-- A real vector `x : α → ℝ` is an interior (full-support) probability distribution on `α` if
`IsProbDist x` and `0 < x i` for all `i : α`. -/
def IsInteriorProbDist (x : α → ℝ) : Prop :=
  IsProbDist x ∧ ∀ i, 0 < x i

/-- Definitional equality for `IsInteriorProbDist`. -/
theorem isInteriorProbDist_def (x : α → ℝ) :
    IsInteriorProbDist x = (IsProbDist x ∧ ∀ i, 0 < x i) := by
  rfl

@[simp, grind =]
theorem isInteriorProbDist_iff {x : α → ℝ} :
    IsInteriorProbDist x ↔ IsProbDist x ∧ ∀ i, 0 < x i :=
  Iff.rfl

/-- Every interior probability distribution satisfies `IsProbDist`. -/
theorem IsInteriorProbDist.isProbDist {x : α → ℝ} (hx : IsInteriorProbDist x) : IsProbDist x :=
  hx.1

/-- Every coordinate of an interior probability distribution is strictly positive. -/
theorem IsInteriorProbDist.pos {x : α → ℝ} (hx : IsInteriorProbDist x) (i : α) : 0 < x i :=
  hx.2 i

/-- Every coordinate of an interior probability distribution is nonzero. -/
theorem IsInteriorProbDist.ne_zero {x : α → ℝ} (hx : IsInteriorProbDist x) (i : α) : x i ≠ 0 :=
  (hx.pos i).ne'

/-- On a `[Nontrivial α]` action type ($|\alpha| \ge 2$), every coordinate of an interior
probability distribution is strictly less than $1$. -/
theorem IsInteriorProbDist.lt_one [Nontrivial α] {x : α → ℝ} (hx : IsInteriorProbDist x) (i : α) :
    x i < 1 := by
  obtain ⟨j, hij⟩ := exists_ne i
  exact Convexity.StdSimplex.apply_lt_one_of_mem_range_weights
    (isProbDist_iff_mem_stdSimplex.mp hx.isProbDist) hij (hx.pos j)

/-- On a `[Nontrivial α]` action type, `IsInteriorProbDist x` holds iff `IsProbDist x` and
`x i ∈ Ioo 0 1` for every `i : α`. -/
theorem isInteriorProbDist_iff_mem_Ioo [Nontrivial α] {x : α → ℝ} :
    IsInteriorProbDist x ↔ IsProbDist x ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1 :=
  ⟨fun hx ↦ ⟨hx.isProbDist, fun i ↦ ⟨hx.pos i, hx.lt_one i⟩⟩,
    fun ⟨hp, hIoo⟩ ↦ ⟨hp, fun i ↦ (hIoo i).1⟩⟩

/-- On a nonempty finite type `α`, the uniform distribution `(Fintype.card α : ℝ)⁻¹` lies in
`IsInteriorProbDist`. -/
theorem isInteriorProbDist_uniform [Nonempty α] :
    IsInteriorProbDist (fun _ : α ↦ (Fintype.card α : ℝ)⁻¹) :=
  ⟨isProbDist_uniform, fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)⟩

end SimplexSpaces

/-- Probability simplex $\Delta(\alpha) = \{x : \alpha \to \mathbb{R} \mid
\mathrm{IsProbDist}\; x\}$. -/
def simplexSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {x | IsProbDist x}

/-- Relative interior $\mathrm{int}(\Delta(\alpha))$ of full-support simplex distributions. -/
def simplexInterior (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {x | IsInteriorProbDist x}

section SimplexSetLemmas

variable {α : Type*} [Fintype α]

@[simp, grind =]
theorem mem_simplexSet_iff {x : α → ℝ} : x ∈ simplexSet α ↔ IsProbDist x := by
  rfl

@[simp, grind =]
theorem mem_simplexInterior_iff {x : α → ℝ} : x ∈ simplexInterior α ↔ IsInteriorProbDist x := by
  rfl

/-- Bridge from `TauCeti.stdSimplexBoundary α` to `ProbabilityTheory.IsProbDist`: a point lies on
the simplex boundary iff it is a probability distribution with at least one zero coordinate. -/
theorem mem_stdSimplexBoundary_iff_isProbDist {x : α → ℝ} :
    x ∈ TauCeti.stdSimplexBoundary α ↔ IsProbDist x ∧ ∃ i, x i = 0 := by
  rw [TauCeti.mem_stdSimplexBoundary, isProbDist_iff_mem_stdSimplex]

end SimplexSetLemmas

/-- Product mixed-strategy space $\Delta = \prod_{k \in V} \Delta(S_k)$. -/
def mixedProfiles {V : Type*} (S : V → Type*) [∀ k, Fintype (S k)] : Set (∀ k, S k → ℝ) :=
  Set.pi Set.univ fun k ↦ simplexSet (S k)

/-- Product interior mixed-strategy space
$\mathrm{int}(\Delta) = \prod_{k \in V} \mathrm{int}(\Delta(S_k))$. -/
def profileInterior {V : Type*} (S : V → Type*) [∀ k, Fintype (S k)] : Set (∀ k, S k → ℝ) :=
  Set.pi Set.univ fun k ↦ simplexInterior (S k)

section ProfileSpaces

variable {V : Type*} {S : V → Type*} [∀ k, Fintype (S k)]

@[simp, grind =]
theorem mem_mixedProfiles_iff {x : ∀ k, S k → ℝ} :
    x ∈ mixedProfiles S ↔ ∀ k, IsProbDist (x k) := by
  change (∀ k ∈ Set.univ, IsProbDist (x k)) ↔ _
  simp

/-- Compactness of $\Delta = \prod_{k \in V} \Delta(S_k)$. -/
theorem isCompact_mixedProfiles : IsCompact (mixedProfiles S) :=
  isCompact_univ_pi fun _ ↦ isCompact_isProbDist

/-- Convexity of $\Delta = \prod_{k \in V} \Delta(S_k)$. -/
theorem convex_mixedProfiles : Convex ℝ (mixedProfiles S) :=
  convex_pi fun _ _ ↦ convex_isProbDist

/-- Nonemptiness of $\Delta$ when every player has at least one pure action. -/
theorem nonempty_mixedProfiles [∀ k, Nonempty (S k)] : (mixedProfiles S).Nonempty :=
  ⟨fun _ _ ↦ (Fintype.card _ : ℝ)⁻¹, mem_mixedProfiles_iff.mpr fun _ ↦ isProbDist_uniform⟩

@[simp, grind =]
theorem mem_profileInterior_iff {x : ∀ k, S k → ℝ} :
    x ∈ profileInterior S ↔ ∀ k, IsInteriorProbDist (x k) := by
  change (∀ k ∈ Set.univ, IsInteriorProbDist (x k)) ↔ _
  simp

/-- Every interior profile belongs to `mixedProfiles S`. -/
theorem profileInterior_subset_mixedProfiles : profileInterior S ⊆ mixedProfiles S :=
  fun _ hx ↦ mem_mixedProfiles_iff.mpr fun k ↦ (mem_profileInterior_iff.mp hx k).isProbDist

/-- Nonemptiness of `profileInterior S` when every player has at least one pure action. -/
theorem nonempty_profileInterior [∀ k, Nonempty (S k)] : (profileInterior S).Nonempty :=
  ⟨fun _ _ ↦ (Fintype.card _ : ℝ)⁻¹,
    mem_profileInterior_iff.mpr fun _ ↦ isInteriorProbDist_uniform⟩

end ProfileSpaces

/-! ### 2. Weighted zero-sum polymatrix games, payoff equivalence, Property 2, and Lemma 4.3 -/

section WeightedZeroSum

variable {V : Type*} {S : V → Type*}

/-- Rescaled polymatrix game $\Gamma^{\mathbf{B}}$ with edge matrices $B_{kl} = w_k A_{kl}$. -/
def rescaledPolymatrixGame (Γ : PolymatrixGame V S) (w : V → ℝ) : PolymatrixGame V S where
  graph := Γ.graph
  payoffMatrix k l := w k • Γ.payoffMatrix k l

@[simp, grind =]
theorem rescaledPolymatrixGame_graph (Γ : PolymatrixGame V S) (w : V → ℝ) :
    (rescaledPolymatrixGame Γ w).graph = Γ.graph := by
  rfl

@[simp, grind =]
theorem rescaledPolymatrixGame_payoffMatrix (Γ : PolymatrixGame V S) (w : V → ℝ) (k l : V) :
    (rescaledPolymatrixGame Γ w).payoffMatrix k l = w k • Γ.payoffMatrix k l := by
  rfl

variable [Fintype V] [∀ k, Fintype (S k)]

/-- A polymatrix game `Γ` is a weighted (rescaled) zero-sum polymatrix game with weights `w` if
`0 < w k` for every `k : V` and $\sum_{k \in V} w_k u_k(x) = 0$ for every $x \in \Delta$. -/
def IsWeightedZeroSum (Γ : PolymatrixGame V S) (w : V → ℝ) : Prop :=
  (∀ k, 0 < w k) ∧ ∀ x ∈ mixedProfiles S, ∑ k : V, w k * Γ.mixedPayoff k x = 0

/-- Definitional equality for `IsWeightedZeroSum`. -/
theorem isWeightedZeroSum_def (Γ : PolymatrixGame V S) (w : V → ℝ) :
    IsWeightedZeroSum Γ w =
      ((∀ k, 0 < w k) ∧ ∀ x ∈ mixedProfiles S, ∑ k : V, w k * Γ.mixedPayoff k x = 0) := by
  rfl

@[simp, grind =]
theorem isWeightedZeroSum_iff {Γ : PolymatrixGame V S} {w : V → ℝ} :
    IsWeightedZeroSum Γ w ↔
      (∀ k, 0 < w k) ∧ ∀ x ∈ mixedProfiles S, ∑ k : V, w k * Γ.mixedPayoff k x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem rescaledPolymatrixGame_pureActionReward (Γ : PolymatrixGame V S) (w : V → ℝ)
    (k : V) (x : ∀ l, S l → ℝ) (i : S k) :
    (rescaledPolymatrixGame Γ w).pureActionReward k x i = w k * Γ.pureActionReward k x i := by
  classical
  simp only [PolymatrixGame.pureActionReward_def, rescaledPolymatrixGame_graph,
    rescaledPolymatrixGame_payoffMatrix, smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

@[simp, grind =]
theorem rescaledPolymatrixGame_mixedPayoff (Γ : PolymatrixGame V S) (w : V → ℝ)
    (k : V) (x : ∀ l, S l → ℝ) :
    (rescaledPolymatrixGame Γ w).mixedPayoff k x = w k * Γ.mixedPayoff k x := by
  rw [PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward,
    PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward]
  simp only [dotProduct, rescaledPolymatrixGame_pureActionReward, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Partitioning $\sum_{k \in V} w_k u_k(x)$ over unordered edges `Γ.graph.edgeFinset`. -/
theorem sum_weighted_mixedPayoff_eq_sum_edgeFinset (Γ : PolymatrixGame V S)
    [DecidableRel Γ.graph.Adj] (w : V → ℝ) (x : ∀ k, S k → ℝ) :
    (∑ k : V, w k * Γ.mixedPayoff k x) =
      ∑ e ∈ Γ.graph.edgeFinset,
        Sym2.lift (⟨fun k l ↦ w k * (x k ⬝ᵥ (Γ.payoffMatrix k l *ᵥ x l)) +
          w l * (x l ⬝ᵥ (Γ.payoffMatrix l k *ᵥ x k)), fun _ _ ↦ add_comm _ _⟩ :
          {f : V → V → ℝ // ∀ a b, f a b = f b a}) e := by
  let _ : DecidableRel (rescaledPolymatrixGame Γ w).graph.Adj :=
    ‹DecidableRel Γ.graph.Adj›
  have h := (rescaledPolymatrixGame Γ w).sum_mixedPayoff_eq_sum_edgeFinset x
  simp only [rescaledPolymatrixGame_mixedPayoff, rescaledPolymatrixGame_payoffMatrix,
    smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  exact h

/-- Unordered-edge characterization of `IsWeightedZeroSum` (`\eqref{eq:zsequivalent}`). -/
theorem isWeightedZeroSum_iff_edgeFinset (Γ : PolymatrixGame V S) [DecidableRel Γ.graph.Adj]
    {w : V → ℝ} :
    IsWeightedZeroSum Γ w ↔
      (∀ k, 0 < w k) ∧
        ∀ x ∈ mixedProfiles S,
          ∑ e ∈ Γ.graph.edgeFinset,
            Sym2.lift (⟨fun k l ↦ w k * (x k ⬝ᵥ (Γ.payoffMatrix k l *ᵥ x l)) +
              w l * (x l ⬝ᵥ (Γ.payoffMatrix l k *ᵥ x k)), fun _ _ ↦ add_comm _ _⟩ :
              {f : V → V → ℝ // ∀ a b, f a b = f b a}) e = 0 := by
  simp_rw [isWeightedZeroSum_iff, ← sum_weighted_mixedPayoff_eq_sum_edgeFinset]

/-- Rescaling a weighted zero-sum polymatrix game by `w` yields an unweighted zero-sum game. -/
theorem isZeroSum_rescaledPolymatrixGame {Γ : PolymatrixGame V S} {w : V → ℝ}
    (hw : IsWeightedZeroSum Γ w) : (rescaledPolymatrixGame Γ w).IsZeroSum := by
  rw [PolymatrixGame.isZeroSum_iff]
  intro x hx
  simp_rw [rescaledPolymatrixGame_mixedPayoff]
  exact hw.2 x (mem_mixedProfiles_iff.mpr hx)

/-- Definition 2 ($w_k$-payoff equivalence): `Γ` is `w`-payoff equivalent to `Γ'` if `0 < w k` and
$u_k(x) = w_k u'_k(x)$ for all $x \in \Delta$ and $k \in V$. -/
def IsPayoffEquivalent (w : V → ℝ) (Γ Γ' : PolymatrixGame V S) : Prop :=
  (∀ k, 0 < w k) ∧ ∀ x ∈ mixedProfiles S, ∀ k, Γ.mixedPayoff k x = w k * Γ'.mixedPayoff k x

@[simp, grind =]
theorem isPayoffEquivalent_iff {w : V → ℝ} {Γ Γ' : PolymatrixGame V S} :
    IsPayoffEquivalent w Γ Γ' ↔
      (∀ k, 0 < w k) ∧ ∀ x ∈ mixedProfiles S, ∀ k, Γ.mixedPayoff k x = w k * Γ'.mixedPayoff k x :=
  Iff.rfl

/-- **Property 2 (Payoff-equivalent constant-sum transformation)**: every weighted zero-sum
polymatrix game `Γ` with weights `w` is `(1 / w k)`-payoff equivalent to a pairwise constant-sum
unweighted polymatrix game `Γ'` on the same graph satisfying $\hat{r}_{ki}(x) = w_k r_{ki}(x)$ for
all $x \in \Delta$. -/
theorem exists_pairwiseConstantSum_of_isWeightedZeroSum [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} {w : V → ℝ} (hw : IsWeightedZeroSum Γ w) :
    ∃ (Γ' : PolymatrixGame V S) (c : V → V → ℝ),
      Γ'.graph = Γ.graph ∧
      IsPayoffEquivalent (fun k ↦ 1 / w k) Γ Γ' ∧
      Γ'.IsPairwiseConstantSumWith c ∧
      ∀ x ∈ mixedProfiles S, ∀ k i,
        Γ'.pureActionReward k x i = w k * Γ.pureActionReward k x i := by
  obtain ⟨Γ', c, hgraph, hconst, hrew, hpay⟩ :=
    PolymatrixGame.exists_pairwiseConstantSum_of_isZeroSum (isZeroSum_rescaledPolymatrixGame hw)
  refine ⟨Γ', c, hgraph, ?_, hconst, fun x hx k i ↦ ?_⟩
  · refine ⟨fun k ↦ one_div_pos.mpr (hw.1 k), fun x hx k ↦ ?_⟩
    have hp := hpay x (mem_mixedProfiles_iff.mp hx) k
    rw [rescaledPolymatrixGame_mixedPayoff] at hp
    have hwk : w k ≠ 0 := (hw.1 k).ne'
    rw [hp]; field_simp [hwk]
  · have hr := congrFun (hrew x (mem_mixedProfiles_iff.mp hx) k) i
    simpa only [rescaledPolymatrixGame_pureActionReward] using hr

/-- **Lemma 4.3**: in any weighted zero-sum polymatrix game `Γ` with
weights `w`, for any two mixed strategy profiles `p, x ∈ mixedProfiles S`,
$\sum_{k \in V} w_k (x_k^\top r_k(p) + p_k^\top r_k(x)) = 0$. -/
theorem weighted_cross_payoff_sum_eq_zero [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} {w : V → ℝ} (hw : IsWeightedZeroSum Γ w)
    {p x : ∀ k, S k → ℝ} (hp : p ∈ mixedProfiles S) (hx : x ∈ mixedProfiles S) :
    ∑ k : V, w k * (x k ⬝ᵥ Γ.pureActionReward k p + p k ⬝ᵥ Γ.pureActionReward k x) = 0 := by
  classical
  obtain ⟨Γ', c, hgraph, -, hconst, hrew⟩ := exists_pairwiseConstantSum_of_isWeightedZeroSum hw
  obtain ⟨hc_symm, hpair, hcsum⟩ := (Γ'.isPairwiseConstantSumWith_iff).mp hconst
  have hterm (k : V) :
      w k * (x k ⬝ᵥ Γ.pureActionReward k p + p k ⬝ᵥ Γ.pureActionReward k x) =
        x k ⬝ᵥ Γ'.pureActionReward k p + p k ⬝ᵥ Γ'.pureActionReward k x := by
    have hrp : Γ'.pureActionReward k p = fun i ↦ w k * Γ.pureActionReward k p i :=
      funext (hrew p hp k)
    have hrx : Γ'.pureActionReward k x = fun i ↦ w k * Γ.pureActionReward k x i :=
      funext (hrew x hx k)
    simp only [hrp, hrx, dotProduct, mul_add, Finset.mul_sum]
    congr 1 <;> (refine Finset.sum_congr rfl fun i _ ↦ by ring)
  simp_rw [hterm]
  have hexp (k : V) :
      x k ⬝ᵥ Γ'.pureActionReward k p + p k ⬝ᵥ Γ'.pureActionReward k x =
        ∑ l with Γ'.graph.Adj k l,
          (x k ⬝ᵥ (Γ'.payoffMatrix k l *ᵥ p l) + p k ⬝ᵥ (Γ'.payoffMatrix k l *ᵥ x l)) := by
    simp only [dotProduct, PolymatrixGame.pureActionReward_def, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ),
      ← Finset.sum_add_distrib]
  simp_rw [hexp]
  let g (k l : V) : ℝ :=
    x k ⬝ᵥ (Γ'.payoffMatrix k l *ᵥ p l) + p k ⬝ᵥ (Γ'.payoffMatrix k l *ᵥ x l)
  have hbilin {k l : V} (hadj : Γ'.graph.Adj k l) :
      x k ⬝ᵥ (Γ'.payoffMatrix k l *ᵥ p l) + p l ⬝ᵥ (Γ'.payoffMatrix l k *ᵥ x k) = c k l := by
    have hx_prob := mem_mixedProfiles_iff.mp hx k
    have hp_prob := mem_mixedProfiles_iff.mp hp l
    calc x k ⬝ᵥ (Γ'.payoffMatrix k l *ᵥ p l) + p l ⬝ᵥ (Γ'.payoffMatrix l k *ᵥ x k)
        = (∑ i : S k, ∑ j : S l, x k i * p l j * Γ'.payoffMatrix k l i j) +
            ∑ j : S l, ∑ i : S k, p l j * x k i * Γ'.payoffMatrix l k j i := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
          congr 1 <;> (refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = ∑ i : S k, ∑ j : S l, x k i * p l j *
            (Γ'.payoffMatrix k l i j + Γ'.payoffMatrix l k j i) := by
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun j i ↦ p l j * x k i * Γ'.payoffMatrix l k j i), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : S k, ∑ j : S l, x k i * p l j * c k l :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hpair k l hadj i j]
      _ = (∑ i : S k, x k i) * (∑ j : S l, p l j) * c k l := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = c k l := by rw [hx_prob.sum_eq_one, hp_prob.sum_eq_one, one_mul, one_mul]
  have hbilin2 {k l : V} (hadj : Γ'.graph.Adj k l) :
      p k ⬝ᵥ (Γ'.payoffMatrix k l *ᵥ x l) + x l ⬝ᵥ (Γ'.payoffMatrix l k *ᵥ p k) = c k l := by
    have hpx_prob := mem_mixedProfiles_iff.mp hp k
    have hxl_prob := mem_mixedProfiles_iff.mp hx l
    calc p k ⬝ᵥ (Γ'.payoffMatrix k l *ᵥ x l) + x l ⬝ᵥ (Γ'.payoffMatrix l k *ᵥ p k)
        = (∑ i : S k, ∑ j : S l, p k i * x l j * Γ'.payoffMatrix k l i j) +
            ∑ j : S l, ∑ i : S k, x l j * p k i * Γ'.payoffMatrix l k j i := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
          congr 1 <;> (refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = ∑ i : S k, ∑ j : S l, p k i * x l j *
            (Γ'.payoffMatrix k l i j + Γ'.payoffMatrix l k j i) := by
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun j i ↦ x l j * p k i * Γ'.payoffMatrix l k j i), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : S k, ∑ j : S l, p k i * x l j * c k l :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hpair k l hadj i j]
      _ = (∑ i : S k, p k i) * (∑ j : S l, x l j) * c k l := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = c k l := by rw [hpx_prob.sum_eq_one, hxl_prob.sum_eq_one, one_mul, one_mul]
  have hdart : (∑ k : V, ∑ l with Γ'.graph.Adj k l, (g k l + g l k)) =
      4 * ∑ e ∈ Γ'.graph.edgeFinset, Sym2.lift ⟨c, hc_symm⟩ e := by
    have hsum_edge : (∑ k : V, ∑ l with Γ'.graph.Adj k l, (g k l + g l k)) =
        ∑ d : Γ'.graph.Dart, (2 * Sym2.lift ⟨c, hc_symm⟩ d.edge) := by
      simp_rw [Finset.sum_filter]
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      refine Finset.sum_bij (fun q hq ↦ (⟨q, (Finset.mem_filter.mp hq).2⟩ : Γ'.graph.Dart))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg SimpleGraph.Dart.toProd h)
        (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
        fun q hq ↦ ?_
      have hadj : Γ'.graph.Adj q.1 q.2 := (Finset.mem_filter.mp hq).2
      have h1 := hbilin hadj
      have h2 := hbilin2 hadj
      simp only [SimpleGraph.Dart.edge, Sym2.lift_mk, g]
      linarith
    have hfiber : (∑ d : Γ'.graph.Dart, (2 * Sym2.lift ⟨c, hc_symm⟩ d.edge)) =
        4 * ∑ e ∈ Γ'.graph.edgeFinset, Sym2.lift ⟨c, hc_symm⟩ e := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge) (t := Γ'.graph.edgeFinset)
        (fun d _ ↦ Γ'.graph.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hconst_e : ∑ d ∈ Finset.univ.filter (fun d : Γ'.graph.Dart ↦ d.edge = e),
          (2 * Sym2.lift ⟨c, hc_symm⟩ d.edge) =
          ∑ _d ∈ Finset.univ.filter (fun d : Γ'.graph.Dart ↦ d.edge = e),
            (2 * Sym2.lift ⟨c, hc_symm⟩ e) :=
        Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
      rw [hconst_e, Finset.sum_const,
        Γ'.graph.dart_edge_fiber_card e (Γ'.graph.mem_edgeFinset.mp he), nsmul_eq_mul,
        Nat.cast_ofNat]
      ring
    exact hsum_edge.trans hfiber
  have hswap : (∑ k : V, ∑ l with Γ'.graph.Adj k l, g k l) =
      ∑ k : V, ∑ l with Γ'.graph.Adj k l, g l k := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      simp only [Γ'.graph.adj_comm]
  have h2 : 2 * (∑ k : V, ∑ l with Γ'.graph.Adj k l, g k l) =
      ∑ k : V, ∑ l with Γ'.graph.Adj k l, (g k l + g l k) := by
    simp_rw [Finset.sum_add_distrib]
    linarith [hswap]
  linarith [hdart, hcsum]

/-- Vanishing of the weighted payoff-difference pairing
$\sum_{k \in V} w_k (x_k - p_k)^\top (r_k(x) - r_k(p)) = 0$ in weighted zero-sum games. -/
theorem weighted_payoff_diff_sum_eq_zero [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} {w : V → ℝ} (hw : IsWeightedZeroSum Γ w)
    {p x : ∀ k, S k → ℝ} (hp : p ∈ mixedProfiles S) (hx : x ∈ mixedProfiles S) :
    ∑ k : V, w k * ((x k - p k) ⬝ᵥ (Γ.pureActionReward k x - Γ.pureActionReward k p)) = 0 := by
  have hxp := weighted_cross_payoff_sum_eq_zero hw hp hx
  have hxx := hw.2 x hx
  have hpp := hw.2 p hp
  simp_rw [PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward] at hxx hpp
  have hexp : ∀ k : V,
      w k * ((x k - p k) ⬝ᵥ (Γ.pureActionReward k x - Γ.pureActionReward k p)) =
        w k * (x k ⬝ᵥ Γ.pureActionReward k x) + w k * (p k ⬝ᵥ Γ.pureActionReward k p) -
          w k * (x k ⬝ᵥ Γ.pureActionReward k p + p k ⬝ᵥ Γ.pureActionReward k x) := fun k ↦ by
    simp only [sub_dotProduct, dotProduct_sub]
    ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end WeightedZeroSum

/-! ### 3. Smooth Q-learning dynamics, Quantal Response Equilibria, and weighted KL divergence -/

section QLearningAndKL

variable {V : Type*} [Fintype V] {S : V → Type*} [∀ k, Fintype (S k)]

/-- Smooth (Boltzmann) Q-learning vector field (`\eqref{eq:kdynamics}`):
$\dot{x}_{ki} = x_{ki} [r_{ki}(x_{-k}) - x_k^\top r_k - T_k (\ln x_{ki} - x_k^\top \ln x_k)]$. -/
noncomputable def qLearningField (Γ : PolymatrixGame V S) (T : V → ℝ)
    (x : ∀ k, S k → ℝ) (k : V) (i : S k) : ℝ :=
  x k i * (Γ.pureActionReward k x i - (x k ⬝ᵥ Γ.pureActionReward k x) -
    T k * (Real.log (x k i) - ∑ j : S k, x k j * Real.log (x k j)))

/-- Definitional equality for `qLearningField`. -/
theorem qLearningField_def (Γ : PolymatrixGame V S) (T : V → ℝ) :
    qLearningField Γ T = fun x k i ↦
      x k i * (Γ.pureActionReward k x i - (x k ⬝ᵥ Γ.pureActionReward k x) -
        T k * (Real.log (x k i) - ∑ j : S k, x k j * Real.log (x k j))) := by
  rfl

@[simp, grind =]
theorem qLearningField_apply (Γ : PolymatrixGame V S) (T : V → ℝ)
    (x : ∀ k, S k → ℝ) (k : V) (i : S k) :
    qLearningField Γ T x k i =
      x k i * (Γ.pureActionReward k x i - (x k ⬝ᵥ Γ.pureActionReward k x) -
        T k * (Real.log (x k i) - ∑ j : S k, x k j * Real.log (x k j))) := by
  rfl

/-- Coordinate boundary invariance: `x k i = 0` implies `qLearningField Γ T x k i = 0`. -/
theorem qLearningField_eq_zero_of_apply_eq_zero (Γ : PolymatrixGame V S) (T : V → ℝ)
    {x : ∀ k, S k → ℝ} {k : V} {i : S k} (hx0 : x k i = 0) :
    qLearningField Γ T x k i = 0 := by
  simp [qLearningField_apply, hx0]

/-- Coordinate boundary invariance: if `IsProbDist (x k)` and `x k i = 1`, then
`qLearningField Γ T x k i = 0`. -/
theorem qLearningField_eq_zero_of_apply_eq_one (Γ : PolymatrixGame V S) (T : V → ℝ)
    {x : ∀ k, S k → ℝ} {k : V} (hx : IsProbDist (x k)) {i : S k} (hx1 : x k i = 1) :
    qLearningField Γ T x k i = 0 := by
  classical
  have hzero : ∀ j : S k, j ≠ i → x k j = 0 := fun j hji ↦ by
    have hsum : x k i + ∑ m ∈ Finset.univ.erase i, x k m = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hx.sum_eq_one]
    have hrest : ∑ m ∈ Finset.univ.erase i, x k m = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hx.nonneg m).mp hrest j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  have hdot : x k ⬝ᵥ Γ.pureActionReward k x = Γ.pureActionReward k x i := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hx1, one_mul,
      Finset.sum_eq_zero (fun j hj ↦ by rw [hzero j (Finset.ne_of_mem_erase hj), zero_mul]),
      add_zero]
  have hlog : ∑ j : S k, x k j * Real.log (x k j) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hx1, Real.log_one, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hzero j (Finset.ne_of_mem_erase hj), zero_mul]
  simp [qLearningField_apply, hx1, hdot, hlog]

/-- Every pure strategy profile `(Pi.single (s k) 1)` is a stationary point of `qLearningField`. -/
theorem qLearningField_pi_single_eq_zero [∀ k, DecidableEq (S k)] (Γ : PolymatrixGame V S)
    (T : V → ℝ) (s : ∀ k, S k) :
    qLearningField Γ T (fun k ↦ Pi.single (s k) 1) = 0 := by
  ext k i
  let v : S k → ℝ := Pi.single (s k) 1
  have hlog0 : ∑ j : S k, v j * Real.log (v j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = s k
    · subst hj; simp [v]
    · simp [v, Pi.single_eq_of_ne hj]
  by_cases hi : i = s k
  · subst hi
    simp [qLearningField_apply, single_dotProduct, v, hlog0]
  · simp [qLearningField_apply, Pi.single_eq_of_ne hi]

/-- Simplex tangency: when `IsProbDist (x k)`, $\sum_{i \in S_k} f_{ki}(x) = 0$. -/
theorem sum_qLearningField_eq_zero (Γ : PolymatrixGame V S) (T : V → ℝ)
    {x : ∀ k, S k → ℝ} {k : V} (hx : IsProbDist (x k)) :
    ∑ i : S k, qLearningField Γ T x k i = 0 := by
  have h1 : ∑ i : S k, x k i * Γ.pureActionReward k x i = x k ⬝ᵥ Γ.pureActionReward k x := rfl
  let u := x k ⬝ᵥ Γ.pureActionReward k x
  let h := ∑ j : S k, x k j * Real.log (x k j)
  have hexp : ∀ i : S k, qLearningField Γ T x k i =
      x k i * Γ.pureActionReward k x i - x k i * u -
        T k * (x k i * Real.log (x k i)) + T k * (x k i * h) := fun i ↦ by
    simp only [qLearningField_apply, u, h]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hx.sum_eq_one, one_mul, one_mul, h1]
  change u - u - T k * h + T k * h = 0
  ring

/-- At zero exploration rates `T = 0`, `qLearningField` reduces to the replicator vector field. -/
theorem qLearningField_zero_temp (Γ : PolymatrixGame V S) (x : ∀ k, S k → ℝ) (k : V) (i : S k) :
    qLearningField Γ 0 x k i =
      x k i * (Γ.pureActionReward k x i - (x k ⬝ᵥ Γ.pureActionReward k x)) := by
  simp [qLearningField_apply]

/-- Quantal Response Equilibrium (`\eqref{eq:kqre}`): an interior mixed-strategy profile
`p ∈ profileInterior S` satisfying
$r_{ki}(p_{-k}) = p_k^\top r_k(p_{-k}) + T_k (\ln p_{ki} - p_k^\top \ln p_k)$ for all $k, i$. -/
def IsQRE (Γ : PolymatrixGame V S) (T : V → ℝ) (p : ∀ k, S k → ℝ) : Prop :=
  p ∈ profileInterior S ∧
    ∀ (k : V) (i : S k),
      Γ.pureActionReward k p i =
        (p k ⬝ᵥ Γ.pureActionReward k p) +
          T k * (Real.log (p k i) - ∑ j : S k, p k j * Real.log (p k j))

/-- Definitional equality for `IsQRE`. -/
theorem isQRE_def (Γ : PolymatrixGame V S) (T : V → ℝ) (p : ∀ k, S k → ℝ) :
    IsQRE Γ T p =
      (p ∈ profileInterior S ∧
        ∀ (k : V) (i : S k),
          Γ.pureActionReward k p i =
            (p k ⬝ᵥ Γ.pureActionReward k p) +
              T k * (Real.log (p k i) - ∑ j : S k, p k j * Real.log (p k j))) := by
  rfl

@[simp, grind =]
theorem isQRE_iff {Γ : PolymatrixGame V S} {T : V → ℝ} {p : ∀ k, S k → ℝ} :
    IsQRE Γ T p ↔
      p ∈ profileInterior S ∧
        ∀ (k : V) (i : S k),
          Γ.pureActionReward k p i =
            (p k ⬝ᵥ Γ.pureActionReward k p) +
              T k * (Real.log (p k i) - ∑ j : S k, p k j * Real.log (p k j)) :=
  Iff.rfl

/-- Forward trajectory of the smooth Q-learning dynamics starting at an interior point
`x 0 ∈ profileInterior S`. -/
def IsQLearningTrajectory (Γ : PolymatrixGame V S) (T : V → ℝ)
    (x : ℝ → ∀ k, S k → ℝ) : Prop :=
  x 0 ∈ profileInterior S ∧
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (qLearningField Γ T (x t)) (Ici 0) t

@[simp, grind =]
theorem isQLearningTrajectory_iff {Γ : PolymatrixGame V S} {T : V → ℝ}
    {x : ℝ → ∀ k, S k → ℝ} :
    IsQLearningTrajectory Γ T x ↔
      x 0 ∈ profileInterior S ∧
        ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (qLearningField Γ T (x t)) (Ici 0) t :=
  Iff.rfl

/-- Definition 1 (`\eqref{eq:defkl}`): joint KL divergence $D_{\mathrm{KL}}(p \| x) =
\sum_{k \in V} D_{\mathrm{KL}}(p_k \| x_k)$ across all players. -/
noncomputable def profileKLDiv (p x : ∀ k, S k → ℝ) : ℝ :=
  ∑ k : V, discreteKLDiv (p k) (x k)

/-- Definitional equality for `profileKLDiv`. -/
theorem profileKLDiv_def (p x : ∀ k, S k → ℝ) :
    profileKLDiv p x = ∑ k : V, discreteKLDiv (p k) (x k) := by
  rfl

/-- `profileKLDiv p p = 0`. -/
@[simp, grind =]
theorem profileKLDiv_self (p : ∀ k, S k → ℝ) : profileKLDiv p p = 0 := by
  simp [profileKLDiv_def]

/-- Definition 1 (`\eqref{eq:weightedkl}`): weighted (rescaled) KL divergence
$D_{\mathrm{KL}(w)}(p \| x) = \sum_{k \in V} w_k D_{\mathrm{KL}}(p_k \| x_k)$. -/
noncomputable def weightedKLDiv (w : V → ℝ) (p x : ∀ k, S k → ℝ) : ℝ :=
  ∑ k : V, w k * discreteKLDiv (p k) (x k)

/-- Definitional equality for `weightedKLDiv`. -/
theorem weightedKLDiv_def (w : V → ℝ) (p x : ∀ k, S k → ℝ) :
    weightedKLDiv w p x = ∑ k : V, w k * discreteKLDiv (p k) (x k) := by
  rfl

/-- `weightedKLDiv w p p = 0`. -/
@[simp, grind =]
theorem weightedKLDiv_self (w : V → ℝ) (p : ∀ k, S k → ℝ) : weightedKLDiv w p p = 0 := by
  simp [weightedKLDiv_def]

/-- **Property 1**: for interior distributions `p, x` on `α`,
$D_{\mathrm{KL}}(p \| x) + D_{\mathrm{KL}}(x \| p) = (x - p)^\top (\ln x - \ln p)$. -/
theorem discreteKLDiv_add_symm_eq_dotProduct {α : Type*} [Fintype α]
    {p x : α → ℝ} (hp : IsInteriorProbDist p) (hx : IsInteriorProbDist x) :
    discreteKLDiv p x + discreteKLDiv x p =
      (x - p) ⬝ᵥ (fun i ↦ Real.log (x i) - Real.log (p i)) := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_div (hp.ne_zero i) (hx.ne_zero i), Real.log_div (hx.ne_zero i) (hp.ne_zero i)]
  simp only [Pi.sub_apply]
  ring

/-- Discrete Pinsker inequality: for probability distributions `p, q` with `q` interior (or
`supp(p) ⊆ supp(q)`), $\frac{1}{2} \|p - q\|_1^2 \le D_{\mathrm{KL}}(p \| q)$. -/
theorem half_mul_l1NormVec_sq_le_discreteKLDiv {α : Type*} [Fintype α]
    {p q : α → ℝ} (hp : IsProbDist p) (hq : IsInteriorProbDist q) :
    (1 / 2 : ℝ) * l1NormVec (p - q) ^ 2 ≤ discreteKLDiv p q := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let μ := hp.toPMF.toMeasure
  let ν := hq.isProbDist.toPMF.toMeasure
  have hreal : ∀ (r : α → ℝ) (hr : IsProbDist r) (a : α),
      (hr.toPMF.toMeasure).real {a} = r a := fun r hr a ↦ by
    rw [MeasureTheory.Measure.real, hr.toPMF.toMeasure_apply_singleton a trivial,
      hr.toReal_toPMF_apply]
  have hν_ne : ∀ a : α, ν {a} ≠ 0 := fun a h0 ↦ (hq.ne_zero a) <| by
    rw [← hreal q hq.isProbDist a, MeasureTheory.Measure.real, h0]; simp
  have hkl : klDiv μ ν = ENNReal.ofReal (discreteKLDiv p q) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne, MeasureTheory.probReal_univ,
      MeasureTheory.probReal_univ, add_sub_cancel_right, discreteKLDiv_eq_sum]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ by
      rw [hreal p hp a, hreal q hq.isProbDist a]
  have hkl_nn : 0 ≤ discreteKLDiv p q :=
    discreteKLDiv_nonneg hp.nonneg hq.isProbDist.nonneg hp.sum_eq_one hq.isProbDist.sum_eq_one
      fun a ha ↦ (hq.ne_zero a ha).elim
  have hetv : MeasureTheory.etvDist μ ν = ENNReal.ofReal (l1NormVec (p - q)) := by
    rw [l1NormVec_eq_two_mul_tvDistVec, two_mul_tvDistVec_eq_tvDist hp hq.isProbDist,
      MeasureTheory.tvDist, ENNReal.ofReal_toReal (MeasureTheory.etvDist_ne_top μ ν)]
  have hpin := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  rw [hetv, hkl, ← ENNReal.ofReal_pow (l1NormVec_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpin
  linarith [(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hkl_nn)).mp hpin]

/-- Strict positivity of `discreteKLDiv p q` when `p ≠ q`, `IsProbDist p`, and
`IsInteriorProbDist q`. -/
theorem discreteKLDiv_pos_of_ne {α : Type*} [Fintype α]
    {p q : α → ℝ} (hp : IsProbDist p) (hq : IsInteriorProbDist q) (hne : p ≠ q) :
    0 < discreteKLDiv p q := by
  have hpin := half_mul_l1NormVec_sq_le_discreteKLDiv hp hq
  have hl1_ne : l1NormVec (p - q) ≠ 0 := by
    rw [ne_eq, l1NormVec_eq_zero_iff, sub_eq_zero]
    exact hne
  have hpos : 0 < (1 / 2 : ℝ) * l1NormVec (p - q) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero hl1_ne)
  linarith

/-- Nonnegativity of `weightedKLDiv w p x` when `w ≥ 0`, `p ∈ mixedProfiles S`, and
`x ∈ profileInterior S`. -/
theorem weightedKLDiv_nonneg {w : V → ℝ} (hw : ∀ k, 0 ≤ w k)
    {p x : ∀ k, S k → ℝ} (hp : p ∈ mixedProfiles S) (hx : x ∈ profileInterior S) :
    0 ≤ weightedKLDiv w p x := by
  rw [weightedKLDiv_def]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) ?_
  have hpk := mem_mixedProfiles_iff.mp hp k
  have hxk := mem_profileInterior_iff.mp hx k
  exact discreteKLDiv_nonneg hpk.nonneg hxk.isProbDist.nonneg hpk.sum_eq_one
    hxk.isProbDist.sum_eq_one fun i hi ↦ (hxk.ne_zero i hi).elim

/-- Strict positivity of `weightedKLDiv w p x` for positive weights when `p ≠ x`. -/
theorem weightedKLDiv_pos_of_ne {w : V → ℝ} (hw : ∀ k, 0 < w k)
    {p x : ∀ k, S k → ℝ} (hp : p ∈ mixedProfiles S) (hx : x ∈ profileInterior S) (hne : p ≠ x) :
    0 < weightedKLDiv w p x := by
  have ⟨k₀, hk₀⟩ : ∃ k, p k ≠ x k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rw [weightedKLDiv_def]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hw k).le ?_) ⟨k₀, Finset.mem_univ k₀,
    mul_pos (hw k₀) (discreteKLDiv_pos_of_ne (mem_mixedProfiles_iff.mp hp k₀)
      (mem_profileInterior_iff.mp hx k₀) hk₀)⟩
  have hpk := mem_mixedProfiles_iff.mp hp k
  have hxk := mem_profileInterior_iff.mp hx k
  exact discreteKLDiv_nonneg hpk.nonneg hxk.isProbDist.nonneg hpk.sum_eq_one
    hxk.isProbDist.sum_eq_one fun i hi ↦ (hxk.ne_zero i hi).elim

end QLearningAndKL

section GibbsWeightBridge

variable {α : Type*} [Fintype α]

/-- Every Boltzmann--Gibbs distribution `ProbabilityTheory.gibbsWeight T Q` on a nonempty finite
action set is an interior (full-support) probability distribution. -/
theorem isInteriorProbDist_gibbsWeight [Nonempty α] (T : ℝ) (Q : α → ℝ) :
    IsInteriorProbDist (gibbsWeight T Q) :=
  ⟨⟨gibbsWeight_nonneg T Q, sum_gibbsWeight T Q⟩, gibbsWeight_pos T Q⟩

/-- Continuity of `Q ↦ ProbabilityTheory.gibbsWeight T Q` on a nonempty finite action set. -/
theorem continuous_gibbsWeight [Nonempty α] (T : ℝ) :
    Continuous (fun Q : α → ℝ ↦ gibbsWeight T Q) := by
  have hexp : ∀ j : α, Continuous (fun Q : α → ℝ ↦ Real.exp (Q j / T)) := fun j ↦
    Real.continuous_exp.comp (((continuous_apply j : Continuous fun Q : α → ℝ ↦ Q j)).div_const T)
  have hsum : ∀ s : Finset α, Continuous (fun Q : α → ℝ ↦ ∑ j ∈ s, Real.exp (Q j / T)) := by
    intro s
    classical
    refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact (hexp a).add ih
  refine continuous_pi fun i ↦ ?_
  simp_rw [gibbsWeight_def]
  exact (hexp i).div (hsum Finset.univ) fun Q ↦
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

end GibbsWeightBridge

end Papers.arxiv_2106_12928

end
