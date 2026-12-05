module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Hosseini, Vijay V. Vazirani,
   "Nash-Bargaining-Based Models for Matching Markets: One-Sided and Two-Sided; Fisher and
   Arrow-Debreu", arXiv:2105.10704, https://arxiv.org/abs/2105.10704. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2105_10704.NashBargaining

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Perfect Matchings and Linear Matching Market Models

Formalization of Definition 3 (`def.pm`), Birkhoff–von Neumann expected utility preservation
(`main.tex:600, 621, 658`), the generic matching-market Nash game builder, and the linear
matching market models *1LF*, *1LAD*, and *2LF* together with their convex programs
(`eq.CP-LF`, `eq.CP-LAD`, `eq.2CP`) from Sections 3 and 4 of Hosseini and Vazirani
(`arXiv:2105.10704`, `main.tex:603-728`).

## Main definitions

* `Papers.arxiv_2105_10704.IsFractionalPerfectMatching`: Definition 3 (`def.pm`),
  fractional perfect matchings identified with Mathlib's `doublyStochastic ℝ A`.
* `Papers.arxiv_2105_10704.mkMatchingNashGame`: generic Nash bargaining game builder for
  continuous, coordinatewise concave utility maps on fractional perfect matchings.
* `Papers.arxiv_2105_10704.OneSidedLinearAD` and `OneSidedLinearAD.ofLinearFisher`: the
  *1LAD* and *1LF* one-sided matching markets (`eq.CP-LAD`, `eq.CP-LF`).
* `Papers.arxiv_2105_10704.TwoSidedLinearFisher`: the *2LF* two-sided matching market
  and convex program (`eq.2CP`).

## Main results

* `Papers.arxiv_2105_10704.birkhoff_expected_utility` and
  `Papers.arxiv_2105_10704.birkhoff_expected_utility_twoSided`: Birkhoff–von Neumann
  decomposition preserving expected linear utilities for one-sided and two-sided markets.
* `Papers.arxiv_2105_10704.OneSidedLinearAD.eq_nashSolution_iff_isMaxOn_cp`: exact
  equivalence between *1LAD*/*1LF* Nash bargaining and Programs (`eq.CP-LAD`)/(`eq.CP-LF`).
* `Papers.arxiv_2105_10704.TwoSidedLinearFisher.eq_nashSolution_iff_isMaxOn_cp`: exact
  equivalence between *2LF* Nash bargaining and Program (`eq.2CP`).
-/

public section

namespace Papers.arxiv_2105_10704

open scoped BigOperators

/-! ### Definition 3 (`def.pm`): Fractional perfect matchings & Birkhoff–von Neumann -/

/-- Matrix coordinate evaluation `(x : Matrix A A ℝ) ↦ x i j` is continuous. -/
theorem continuous_matrixEntry {A : Type*} (i j : A) :
    Continuous (fun x : Matrix A A ℝ ↦ x i j) :=
  (continuous_apply j).comp (continuous_apply (A := fun _ : A ↦ A → ℝ) i)

section FractionalPerfectMatching

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Definition 3 (`def.pm`, `main.tex:615-619`)**: a fractional perfect matching on `A` is a
doubly stochastic matrix `x ∈ doublyStochastic ℝ A`, i.e., `0 ≤ x i j` for all `i, j`,
`∑ j, x i j = 1` for all `i`, and `∑ i, x i j = 1` for all `j`. -/
abbrev IsFractionalPerfectMatching (x : Matrix A A ℝ) : Prop :=
  x ∈ doublyStochastic ℝ A

/-- Coordinatewise characterization of `IsFractionalPerfectMatching` (`def.pm`). -/
theorem isFractionalPerfectMatching_iff (x : Matrix A A ℝ) :
    IsFractionalPerfectMatching x ↔
      (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j : A, x i j = 1) ∧ (∀ j, ∑ i : A, x i j = 1) :=
  mem_doublyStochastic_iff_sum

/-- The feasible polytope $\mathcal{X}$ of fractional perfect matchings (`main.tex:673`) is
compact. -/
theorem isCompact_doublyStochastic : IsCompact (doublyStochastic ℝ A : Set (Matrix A A ℝ)) := by
  have hsub : (doublyStochastic ℝ A : Set (Matrix A A ℝ)) ⊆
      Set.pi Set.univ fun _ : A ↦ Set.pi Set.univ fun _ : A ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx i _ j _
    exact ⟨nonneg_of_mem_doublyStochastic hx, le_one_of_mem_doublyStochastic hx⟩
  have hclosed : IsClosed (doublyStochastic ℝ A : Set (Matrix A A ℝ)) := by
    have heq : (doublyStochastic ℝ A : Set (Matrix A A ℝ)) =
        (⋂ i : A, ⋂ j : A, {x : Matrix A A ℝ | 0 ≤ x i j}) ∩
        (⋂ i : A, {x : Matrix A A ℝ | ∑ j : A, x i j = 1}) ∩
        (⋂ j : A, {x : Matrix A A ℝ | ∑ i : A, x i j = 1}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe,
        mem_doublyStochastic_iff_sum, and_assoc]
    rw [heq]
    refine ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_matrixEntry i j)).inter
      (isClosed_iInter fun i ↦ isClosed_eq
        (continuous_finsetSum Finset.univ fun j _ ↦ continuous_matrixEntry i j)
        continuous_const)).inter
      (isClosed_iInter fun j ↦ isClosed_eq
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_matrixEntry i j)
        continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    hclosed hsub

/-- **Birkhoff–von Neumann expected utility preservation (one-sided, `main.tex:600, 621`)**:
every fractional perfect matching $x \in \mathcal{X}$ decomposes as a convex combination of
integral perfect matchings $\sigma \in S_A$ preserving the expected linear utility of every
agent simultaneously. -/
theorem birkhoff_expected_utility {x : Matrix A A ℝ} (hx : IsFractionalPerfectMatching x) :
    ∃ w : Equiv.Perm A → ℝ,
      (∀ σ, 0 ≤ w σ) ∧ (∑ σ : Equiv.Perm A, w σ = 1) ∧
      (∑ σ : Equiv.Perm A, w σ • σ.permMatrix ℝ = x) ∧
      ∀ (u : Matrix A A ℝ) (i : A),
        ∑ σ : Equiv.Perm A, w σ * u i (σ i) = ∑ j : A, u i j * x i j := by
  rcases exists_eq_sum_perm_of_mem_doublyStochastic hx with ⟨w, hw_nn, hw_sum, hw_eq⟩
  refine ⟨w, hw_nn, hw_sum, hw_eq, fun u i ↦ ?_⟩
  have hx_ij : ∀ j : A, x i j = ∑ σ : Equiv.Perm A, w σ * (σ.permMatrix ℝ) i j := by
    intro j
    rw [← hw_eq]
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    ∑ σ : Equiv.Perm A, w σ * u i (σ i) =
        ∑ σ : Equiv.Perm A, w σ * ∑ j : A, u i j * (σ.permMatrix ℝ) i j := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      have hmul : Matrix.mulVec (σ.permMatrix ℝ) (fun j ↦ u i j) i = u i (σ i) := by
        rw [Matrix.permMatrix_mulVec]; rfl
      rw [← hmul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = ∑ σ : Equiv.Perm A, ∑ j : A, u i j * (w σ * (σ.permMatrix ℝ) i j) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : A, ∑ σ : Equiv.Perm A, u i j * (w σ * (σ.permMatrix ℝ) i j) :=
      Finset.sum_comm
    _ = ∑ j : A, u i j * x i j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, ← hx_ij j]

/-- **Birkhoff–von Neumann expected utility preservation (two-sided, `main.tex:658`)**:
every fractional perfect matching $x \in \mathcal{X}$ decomposes as a convex combination of
integral perfect matchings preserving expected utilities for both workers and firms. -/
theorem birkhoff_expected_utility_twoSided {x : Matrix A A ℝ}
    (hx : IsFractionalPerfectMatching x) :
    ∃ p : Equiv.Perm A → ℝ,
      (∀ σ, 0 ≤ p σ) ∧ (∑ σ : Equiv.Perm A, p σ = 1) ∧
      (∀ (u : Matrix A A ℝ) (i : A),
        ∑ σ : Equiv.Perm A, p σ * u i (σ i) = ∑ j : A, u i j * x i j) ∧
      (∀ (w : Matrix A A ℝ) (j : A),
        ∑ σ : Equiv.Perm A, p σ * w (σ.symm j) j = ∑ i : A, w i j * x i j) := by
  rcases birkhoff_expected_utility hx with ⟨p, hp_nn, hp_sum, hp_eq, hu⟩
  refine ⟨p, hp_nn, hp_sum, hu, fun w j ↦ ?_⟩
  have hx_ij : ∀ i : A, x i j = ∑ σ : Equiv.Perm A, p σ * (σ.permMatrix ℝ) i j := by
    intro i
    rw [← hp_eq]
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    ∑ σ : Equiv.Perm A, p σ * w (σ.symm j) j =
        ∑ σ : Equiv.Perm A, p σ * ∑ i : A, w i j * (σ.permMatrix ℝ) i j := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      have hmul : Matrix.vecMul (fun i ↦ w i j) (σ.permMatrix ℝ) j = w (σ.symm j) j := by
        rw [Matrix.vecMul_permMatrix]; rfl
      rw [← hmul, Matrix.vecMul, dotProduct]
    _ = ∑ σ : Equiv.Perm A, ∑ i : A, w i j * (p σ * (σ.permMatrix ℝ) i j) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : A, ∑ σ : Equiv.Perm A, w i j * (p σ * (σ.permMatrix ℝ) i j) :=
      Finset.sum_comm
    _ = ∑ i : A, w i j * x i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, ← hx_ij i]

end FractionalPerfectMatching

/-! ### Generic comprehensive utility-set Nash game builder -/

section UtilityGameBuilder

variable {A ι : Type*} [Fintype A] [DecidableEq A]

/-- Compactness of the free-disposal utility set
$\{v \in \mathbb{R}_+^\iota \mid \exists x \in \mathcal{X},\, \forall i,\, v_i \le U(x)_i\}$. -/
private theorem isCompact_downwardUtilitySet [Finite ι] {U : Matrix A A ℝ → ι → ℝ}
    (hU_cont : Continuous U) :
    IsCompact {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧
      ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)), ∀ i, v i ≤ U x i} := by
  have := Fintype.ofFinite ι
  have hX : IsCompact (doublyStochastic ℝ A : Set (Matrix A A ℝ)) := isCompact_doublyStochastic
  have hU_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)),
      ∀ i, U x i ≤ M := by
    have hcont_sum : Continuous (fun x : Matrix A A ℝ ↦ ∑ i : ι, |U x i|) :=
      continuous_finsetSum Finset.univ fun i _ ↦ ((continuous_apply i).comp hU_cont).abs
    rcases hX.exists_isMaxOn ⟨1, OneMemClass.one_mem _⟩ hcont_sum.continuousOn with ⟨xM, _, hxM⟩
    refine ⟨∑ i : ι, |U xM i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x hx i ↦ ?_⟩
    have h1 : |U x i| ≤ ∑ j : ι, |U x j| :=
      Finset.single_le_sum (f := fun j : ι ↦ |U x j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact le_trans (le_abs_self _) (le_trans h1 (hxM hx))
  rcases hU_bdd with ⟨M, _, hM⟩
  let B : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) M
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let R : Set (Matrix A A ℝ × (ι → ℝ)) :=
    {p | p.1 ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) ∧
      (∀ i, 0 ≤ p.2 i) ∧ (∀ i, p.2 i ≤ U p.1 i)}
  have hR_sub : R ⊆ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) ×ˢ B := by
    rintro ⟨x, v⟩ ⟨hx, hv_nn, hv_le⟩
    exact ⟨hx, fun i _ ↦ ⟨hv_nn i, le_trans (hv_le i) (hM x hx i)⟩⟩
  have hR_closed : IsClosed R := by
    have heq : R =
        (Prod.fst ⁻¹' (doublyStochastic ℝ A : Set (Matrix A A ℝ))) ∩
        (⋂ i : ι, {p : Matrix A A ℝ × (ι → ℝ) | 0 ≤ p.2 i}) ∩
        (⋂ i : ι, {p : Matrix A A ℝ × (ι → ℝ) | p.2 i ≤ U p.1 i}) := by
      ext ⟨x, v⟩
      simp only [R, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq,
        and_assoc]
    rw [heq]
    refine ((hX.isClosed.preimage continuous_fst).inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const
        ((continuous_apply i).comp continuous_snd))).inter
      (isClosed_iInter fun i ↦ isClosed_le ((continuous_apply i).comp continuous_snd)
        ((continuous_apply i).comp (hU_cont.comp continuous_fst)))
  have hR_comp : IsCompact R := (hX.prod hB_comp).of_isClosed_subset hR_closed hR_sub
  have himg : Prod.snd '' R =
      {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧
        ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)), ∀ i, v i ≤ U x i} := by
    ext v
    constructor
    · rintro ⟨⟨x, v'⟩, ⟨hx, hv_nn, hv_le⟩, rfl⟩
      exact ⟨hv_nn, x, hx, hv_le⟩
    · rintro ⟨hv_nn, x, hx, hv_le⟩
      exact ⟨(x, v), ⟨hx, hv_nn, hv_le⟩, rfl⟩
  rw [← himg]
  exact hR_comp.image continuous_snd

/-- Convexity of the downward utility set when every coordinate of `U` is concave on
`doublyStochastic ℝ A`. -/
private theorem convex_downwardUtilitySet {U : Matrix A A ℝ → ι → ℝ}
    (hU_conc : ∀ i : ι, ConcaveOn ℝ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) (fun x ↦ U x i)) :
    Convex ℝ {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧
      ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)), ∀ i, v i ≤ U x i} := by
  rintro v₁ ⟨hv₁_nn, x₁, hx₁, hv₁_le⟩ v₂ ⟨hv₂_nn, x₂, hx₂, hv₂_le⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hv₁_nn i)) (mul_nonneg hb (hv₂_nn i)),
    a • x₁ + b • x₂, convex_doublyStochastic hx₁ hx₂ ha hb hab, fun i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    a * v₁ i + b * v₂ i ≤ a * U x₁ i + b * U x₂ i :=
      add_le_add (mul_le_mul_of_nonneg_left (hv₁_le i) ha)
        (mul_le_mul_of_nonneg_left (hv₂_le i) hb)
    _ ≤ U (a • x₁ + b • x₂) i := hU_conc i |>.2 hx₁ hx₂ ha hb hab

/-- Build a `NashBargainingGame ι` from a continuous, coordinatewise concave utility map on
fractional perfect matchings and a feasible nonnegative disagreement vector. -/
def mkMatchingNashGame [Finite ι] (U : Matrix A A ℝ → ι → ℝ) (c : ι → ℝ)
    (hU_cont : Continuous U)
    (hU_conc : ∀ i : ι, ConcaveOn ℝ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) (fun x ↦ U x i))
    (hc_nn : ∀ i, 0 ≤ c i)
    (hfeas : ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)), ∀ i, c i < U x i) :
    NashBargainingGame ι where
  feasible := {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧
    ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)), ∀ i, v i ≤ U x i}
  disagreement := c
  subset_nonneg := fun _ hv ↦ hv.1
  disagreement_mem := by
    rcases hfeas with ⟨x₀, hx₀, hlt⟩
    exact ⟨hc_nn, x₀, hx₀, fun i ↦ le_of_lt (hlt i)⟩
  convex := convex_downwardUtilitySet hU_conc
  isCompact := isCompact_downwardUtilitySet hU_cont
  exists_strictlyIR := by
    rcases hfeas with ⟨x₀, hx₀, hlt⟩
    exact ⟨U x₀, ⟨fun i ↦ le_trans (hc_nn i) (le_of_lt (hlt i)), x₀, hx₀, fun _ ↦ le_rfl⟩, hlt⟩

/-- Disagreement vector of `mkMatchingNashGame`. -/
@[simp]
theorem mkMatchingNashGame_disagreement [Finite ι] (U : Matrix A A ℝ → ι → ℝ) (c : ι → ℝ)
    (hU_cont : Continuous U)
    (hU_conc : ∀ i : ι, ConcaveOn ℝ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) (fun x ↦ U x i))
    (hc_nn : ∀ i, 0 ≤ c i)
    (hfeas : ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)), ∀ i, c i < U x i) :
    (mkMatchingNashGame U c hU_cont hU_conc hc_nn hfeas).disagreement = c := by
  rfl

/-- Membership in `(mkMatchingNashGame ...).feasible`. -/
theorem mem_mkMatchingNashGame_feasible [Finite ι] {U : Matrix A A ℝ → ι → ℝ} {c : ι → ℝ}
    {hU_cont : Continuous U}
    {hU_conc : ∀ i : ι, ConcaveOn ℝ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) (fun x ↦ U x i)}
    {hc_nn : ∀ i, 0 ≤ c i}
    {hfeas : ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)), ∀ i, c i < U x i}
    {v : ι → ℝ} :
    v ∈ (mkMatchingNashGame U c hU_cont hU_conc hc_nn hfeas).feasible ↔
      (∀ i, 0 ≤ v i) ∧ ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)), ∀ i, v i ≤ U x i := by
  rfl

/-- By Pareto optimality, the Nash solution of `mkMatchingNashGame` is attained with equality
`U x* = nashSolution` by some fractional perfect matching `x* ∈ doublyStochastic ℝ A`. -/
theorem exists_matching_eq_nashSolution [Fintype ι] {U : Matrix A A ℝ → ι → ℝ} {c : ι → ℝ}
    {hU_cont : Continuous U}
    {hU_conc : ∀ i : ι, ConcaveOn ℝ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) (fun x ↦ U x i)}
    {hc_nn : ∀ i, 0 ≤ c i}
    {hfeas : ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)), ∀ i, c i < U x i} :
    ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)),
      U x = nashSolution (mkMatchingNashGame U c hU_cont hU_conc hc_nn hfeas) := by
  set G := mkMatchingNashGame U c hU_cont hU_conc hc_nn hfeas
  rcases (mem_mkMatchingNashGame_feasible.mp (nashSolution_mem G)).2 with ⟨x, hx, hle⟩
  refine ⟨x, hx, ?_⟩
  have hUx_mem : U x ∈ G.feasible :=
    mem_mkMatchingNashGame_feasible.mpr
      ⟨fun i ↦ le_trans (G.subset_nonneg _ (nashSolution_mem G) i) (hle i), x, hx, fun _ ↦ le_rfl⟩
  exact nashSolution_eq_of_le G hUx_mem hle

end UtilityGameBuilder

/-! ### Models 1 & 2 (`1LF` and `1LAD`, `eq.CP-LF` and `eq.CP-LAD`, `main.tex:623-625, 675-689`) -/

/-- **Model 2 (`1LAD`, `main.tex:625`)**: Linear Arrow–Debreu Nash bargaining one-sided matching
market, consisting of a nonnegative utility matrix $u \in \mathbb{R}_+^{A \times A}$ and a
feasible nonnegative disagreement point $c \in \mathbb{R}_+^A$. Setting $c = 0$ recovers
**Model 1 (`1LF`, `main.tex:623`)**. -/
structure OneSidedLinearAD (A : Type*) [Fintype A] [DecidableEq A] where
  /-- Cardinal utility matrix $u_{ij} \ge 0$ of agent $i$ for good $j$. -/
  u : Matrix A A ℝ
  /-- All utilities are nonnegative. -/
  u_nonneg : ∀ i j, 0 ≤ u i j
  /-- Disagreement utility vector $c \in \mathbb{R}_+^A$. -/
  disagreement : A → ℝ
  /-- Disagreement utilities are nonnegative. -/
  disagreement_nonneg : ∀ i, 0 ≤ disagreement i
  /-- Feasibility: some fractional perfect matching strictly improves over $c$ for every agent. -/
  exists_strictlyFeasible :
    ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)),
      ∀ i, disagreement i < ∑ j : A, u i j * x i j

namespace OneSidedLinearAD

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Expected linear utility accrued by agent $i$ under fractional matching $x$:
$u_i(x) = \sum_{j \in G} u_{ij} x_{ij}$. -/
def agentUtility (M : OneSidedLinearAD A) (x : Matrix A A ℝ) (i : A) : ℝ :=
  ∑ j : A, M.u i j * x i j

/-- Formula for `agentUtility`. -/
theorem agentUtility_apply (M : OneSidedLinearAD A) (x : Matrix A A ℝ) (i : A) :
    M.agentUtility x i = ∑ j : A, M.u i j * x i j := by
  rfl

/-- `agentUtility` is continuous in $x$. -/
@[fun_prop]
theorem continuous_agentUtility (M : OneSidedLinearAD A) : Continuous M.agentUtility :=
  continuous_pi fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_matrixEntry i j)

/-- `agentUtility` is linear (hence concave) in $x$ for every agent $i$. -/
theorem concaveOn_agentUtility (M : OneSidedLinearAD A) (i : A) :
    ConcaveOn ℝ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) (fun x ↦ M.agentUtility x i) := by
  refine ⟨convex_doublyStochastic, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [agentUtility, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- The `NashBargainingGame A` associated with a *1LAD* market. -/
def toNashGame (M : OneSidedLinearAD A) : NashBargainingGame A :=
  mkMatchingNashGame M.agentUtility M.disagreement M.continuous_agentUtility
    M.concaveOn_agentUtility M.disagreement_nonneg M.exists_strictlyFeasible

/-- Disagreement vector of `M.toNashGame`. -/
@[simp]
theorem toNashGame_disagreement (M : OneSidedLinearAD A) :
    M.toNashGame.disagreement = M.disagreement := by
  rfl

/-- Every fractional perfect matching induces a feasible utility vector in `M.toNashGame`. -/
theorem agentUtility_mem_toNashGame_feasible (M : OneSidedLinearAD A) {x : Matrix A A ℝ}
    (hx : IsFractionalPerfectMatching x) : M.agentUtility x ∈ M.toNashGame.feasible :=
  mem_mkMatchingNashGame_feasible.mpr
    ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.u_nonneg i j)
      (nonneg_of_mem_doublyStochastic hx), x, hx, fun _ ↦ le_rfl⟩

/-- Strictly feasible allocations for Program (`eq.CP-LAD`, `main.tex:683-689`):
$x \in \mathcal{X}$ with $v_i(x) > c_i$ for all $i$. -/
def IsStrictlyFeasible (M : OneSidedLinearAD A) (x : Matrix A A ℝ) : Prop :=
  IsFractionalPerfectMatching x ∧ ∀ i, M.disagreement i < M.agentUtility x i

/-- Characterization of `OneSidedLinearAD.IsStrictlyFeasible`. -/
theorem isStrictlyFeasible_iff (M : OneSidedLinearAD A) (x : Matrix A A ℝ) :
    M.IsStrictlyFeasible x ↔
      IsFractionalPerfectMatching x ∧ ∀ i, M.disagreement i < M.agentUtility x i := by
  rfl

/-- The convex program objective of (`eq.CP-LAD`, `main.tex:684`):
$f(x) = \sum_{i \in A} \log(\sum_j u_{ij} x_{ij} - c_i)$. -/
noncomputable def cpObj (M : OneSidedLinearAD A) (x : Matrix A A ℝ) : ℝ :=
  ∑ i : A, Real.log (M.agentUtility x i - M.disagreement i)

/-- Formula for `cpObj`. -/
theorem cpObj_apply (M : OneSidedLinearAD A) (x : Matrix A A ℝ) :
    M.cpObj x = ∑ i : A, Real.log (M.agentUtility x i - M.disagreement i) := by
  rfl

/-- `cpObj x` equals `M.toNashGame.logNashObj (M.agentUtility x)`. -/
theorem cpObj_eq_logNashObj (M : OneSidedLinearAD A) (x : Matrix A A ℝ) :
    M.cpObj x = M.toNashGame.logNashObj (M.agentUtility x) := by
  rw [cpObj_apply, NashBargainingGame.logNashObj_apply, toNashGame_disagreement]

/-- Existence of an optimal allocation `x*` achieving `nashSolution M.toNashGame`. -/
theorem exists_optimal_allocation (M : OneSidedLinearAD A) :
    ∃ x : Matrix A A ℝ, M.IsStrictlyFeasible x ∧
      M.agentUtility x = nashSolution M.toNashGame := by
  rcases exists_matching_eq_nashSolution (U := M.agentUtility) (c := M.disagreement)
    (hU_cont := M.continuous_agentUtility) (hU_conc := M.concaveOn_agentUtility)
    (hc_nn := M.disagreement_nonneg) (hfeas := M.exists_strictlyFeasible) with ⟨x, hx, heq⟩
  change M.agentUtility x = nashSolution M.toNashGame at heq
  refine ⟨x, ⟨hx, fun i ↦ ?_⟩, heq⟩
  rw [heq]
  exact disagreement_lt_nashSolution M.toNashGame i

/-- **Convex program equivalence for *1LAD* (`eq.CP-LAD`, `main.tex:683-689`)**: a strictly
feasible allocation $x \in \mathcal{X}$ maximizes `M.cpObj` over strictly feasible allocations
if and only if its utility vector `M.agentUtility x` equals `nashSolution M.toNashGame`. -/
theorem eq_nashSolution_iff_isMaxOn_cp (M : OneSidedLinearAD A) {x : Matrix A A ℝ}
    (hx : M.IsStrictlyFeasible x) :
    M.agentUtility x = nashSolution M.toNashGame ↔
      IsMaxOn M.cpObj {y | M.IsStrictlyFeasible y} x := by
  have hx_str : M.agentUtility x ∈ M.toNashGame.strictlyIR :=
    NashBargainingGame.mem_strictlyIR.mpr
      ⟨mem_mkMatchingNashGame_feasible.mpr
        ⟨fun i ↦ le_trans (M.disagreement_nonneg i) (le_of_lt (hx.2 i)), x, hx.1, fun _ ↦ le_rfl⟩,
      hx.2⟩
  constructor
  · intro heq y hy
    have hy_str : M.agentUtility y ∈ M.toNashGame.strictlyIR :=
      NashBargainingGame.mem_strictlyIR.mpr
        ⟨mem_mkMatchingNashGame_feasible.mpr
          ⟨fun i ↦ le_trans (M.disagreement_nonneg i) (le_of_lt (hy.2 i)), y, hy.1, fun _ ↦ le_rfl⟩,
        hy.2⟩
    change M.cpObj y ≤ M.cpObj x
    rw [cpObj_eq_logNashObj, cpObj_eq_logNashObj, heq]
    exact le_logNashObj_nashSolution M.toNashGame hy_str
  · intro hmax
    rcases M.exists_optimal_allocation with ⟨xstar, hxstar_feas, hxstar_eq⟩
    have hge : M.toNashGame.logNashObj (nashSolution M.toNashGame) ≤
        M.toNashGame.logNashObj (M.agentUtility x) := by
      rw [← hxstar_eq, ← cpObj_eq_logNashObj, ← cpObj_eq_logNashObj]
      exact hmax hxstar_feas
    exact eq_nashSolution_of_le_logNashObj M.toNashGame hx_str hge

/-- When the disagreement point $c$ comes from an initial fractional perfect matching
$x_I \in \mathcal{X}$ (`main.tex:625`), the exact utility image $\{u(x) \mid x \in \mathcal{X}\}$
is itself a `NashBargainingGame A` with the same `nashSolution`. -/
def exactImageNashGame (M : OneSidedLinearAD A) (xI : Matrix A A ℝ)
    (hxI : IsFractionalPerfectMatching xI) (hc : M.disagreement = M.agentUtility xI) :
    NashBargainingGame A where
  feasible := M.agentUtility '' (doublyStochastic ℝ A : Set (Matrix A A ℝ))
  disagreement := M.disagreement
  subset_nonneg := by
    rintro _ ⟨x, hx, rfl⟩ i
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.u_nonneg i j)
      (nonneg_of_mem_doublyStochastic hx)
  disagreement_mem := ⟨xI, hxI, hc.symm⟩
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, convex_doublyStochastic hx hy ha hb hab, ?_⟩
    ext i
    simp only [agentUtility, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  isCompact := isCompact_doublyStochastic.image M.continuous_agentUtility
  exists_strictlyIR := by
    rcases M.exists_strictlyFeasible with ⟨x₀, hx₀, hlt⟩
    exact ⟨M.agentUtility x₀, ⟨x₀, hx₀, rfl⟩, hlt⟩

/-- `exactImageNashGame` and `toNashGame` share the exact same `nashSolution`. -/
theorem nashSolution_exactImage_eq (M : OneSidedLinearAD A) (xI : Matrix A A ℝ)
    (hxI : IsFractionalPerfectMatching xI) (hc : M.disagreement = M.agentUtility xI) :
    nashSolution (M.exactImageNashGame xI hxI hc) = nashSolution M.toNashGame := by
  refine nashSolution_eq_of_subset (G := M.toNashGame) (S := M.exactImageNashGame xI hxI hc)
    rfl ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_mkMatchingNashGame_feasible.mpr
      ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (M.u_nonneg i j) (nonneg_of_mem_doublyStochastic hx), x, hx, fun _ ↦ le_rfl⟩
  · rcases M.exists_optimal_allocation with ⟨xstar, hxstar, heq⟩
    exact ⟨xstar, hxstar.1, heq⟩

/-- **Model 1 (`1LF`, `main.tex:623`, `eq.CP-LF` `main.tex:675-681`)**: Linear Fisher Nash
bargaining one-sided matching market, obtained as the $c = 0$ specialization of *1LAD*. -/
def ofLinearFisher (u : Matrix A A ℝ) (hu : ∀ i j, 0 ≤ u i j)
    (hfeas : ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)),
      ∀ i, 0 < ∑ j : A, u i j * x i j) : OneSidedLinearAD A where
  u := u
  u_nonneg := hu
  disagreement := 0
  disagreement_nonneg := fun _ ↦ le_rfl
  exists_strictlyFeasible := hfeas

/-- Utility matrix of `ofLinearFisher`. -/
@[simp]
theorem ofLinearFisher_u (u : Matrix A A ℝ) (hu : ∀ i j, 0 ≤ u i j)
    (hfeas : ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)),
      ∀ i, 0 < ∑ j : A, u i j * x i j) :
    (ofLinearFisher u hu hfeas).u = u := by
  rfl

/-- Disagreement vector of `ofLinearFisher`. -/
@[simp]
theorem ofLinearFisher_disagreement (u : Matrix A A ℝ) (hu : ∀ i j, 0 ≤ u i j)
    (hfeas : ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)),
      ∀ i, 0 < ∑ j : A, u i j * x i j) :
    (ofLinearFisher u hu hfeas).disagreement = 0 := by
  rfl

/-- For *1LF* (`eq.CP-LF`), `cpObj` simplifies to $\sum_{i \in A} \log(\sum_j u_{ij} x_{ij})$. -/
theorem cpObj_ofLinearFisher (u : Matrix A A ℝ) (hu : ∀ i j, 0 ≤ u i j)
    (hfeas : ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)),
      ∀ i, 0 < ∑ j : A, u i j * x i j) (x : Matrix A A ℝ) :
    (ofLinearFisher u hu hfeas).cpObj x = ∑ i : A, Real.log (∑ j : A, u i j * x i j) := by
  simp [cpObj, ofLinearFisher, agentUtility]

end OneSidedLinearAD

/-! ### Model 5 (`2LF`, `main.tex:653-668`, Program `eq.2CP`, `main.tex:720-727`) -/

/-- **Model 5 (`2LF`, `main.tex:653-668`)**: Two-sided linear Fisher Nash bargaining matching
market with worker utilities $u_{ij} \ge 0$, firm utilities $w_{ij} \ge 0$, and disagreement
point $0 \in \mathbb{R}_+^{A \oplus A}$. -/
structure TwoSidedLinearFisher (A : Type*) [Fintype A] [DecidableEq A] where
  /-- Worker utility matrix $u_{ij} \ge 0$. -/
  u : Matrix A A ℝ
  /-- Firm utility matrix $w_{ij} \ge 0$. -/
  w : Matrix A A ℝ
  /-- Worker utilities are nonnegative. -/
  u_nonneg : ∀ i j, 0 ≤ u i j
  /-- Firm utilities are nonnegative. -/
  w_nonneg : ∀ i j, 0 ≤ w i j
  /-- Feasibility: some fractional perfect matching yields strictly positive utility to every
  worker and every firm. -/
  exists_strictlyFeasible :
    ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)),
      (∀ i, 0 < ∑ j : A, u i j * x i j) ∧ (∀ j, 0 < ∑ i : A, w i j * x i j)

namespace TwoSidedLinearFisher

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Worker utility $u_i(x) = \sum_j u_{ij} x_{ij}$ (`main.tex:661`). -/
def workerUtility (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) (i : A) : ℝ :=
  ∑ j : A, M.u i j * x i j

/-- Formula for `workerUtility`. -/
theorem workerUtility_apply (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) (i : A) :
    M.workerUtility x i = ∑ j : A, M.u i j * x i j := by
  rfl

/-- Firm utility $w_j(x) = \sum_i w_{ij} x_{ij}$ (`main.tex:664`). -/
def firmUtility (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) (j : A) : ℝ :=
  ∑ i : A, M.w i j * x i j

/-- Formula for `firmUtility`. -/
theorem firmUtility_apply (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) (j : A) :
    M.firmUtility x j = ∑ i : A, M.w i j * x i j := by
  rfl

/-- Combined $2n$-dimensional utility vector $(u(x), w(x)) \in \mathbb{R}_+^{A \oplus A}$
(`main.tex:667`). -/
def combinedUtility (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) : A ⊕ A → ℝ :=
  Sum.elim (M.workerUtility x) (M.firmUtility x)

/-- Worker component of `combinedUtility`. -/
@[simp]
theorem combinedUtility_inl (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) (i : A) :
    M.combinedUtility x (Sum.inl i) = M.workerUtility x i := by
  rfl

/-- Firm component of `combinedUtility`. -/
@[simp]
theorem combinedUtility_inr (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) (j : A) :
    M.combinedUtility x (Sum.inr j) = M.firmUtility x j := by
  rfl

/-- `combinedUtility` is continuous in $x$. -/
@[fun_prop]
theorem continuous_combinedUtility (M : TwoSidedLinearFisher A) :
    Continuous M.combinedUtility := by
  refine continuous_pi fun s ↦ ?_
  cases s with
  | inl i =>
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_matrixEntry i j)
  | inr j =>
    exact continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_matrixEntry i j)

/-- `combinedUtility` is linear (hence concave) in $x$ for every worker and firm. -/
theorem concaveOn_combinedUtility (M : TwoSidedLinearFisher A) (s : A ⊕ A) :
    ConcaveOn ℝ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) (fun x ↦ M.combinedUtility x s) := by
  refine ⟨convex_doublyStochastic, fun x _ y _ a b _ _ _ ↦ ?_⟩
  cases s with
  | inl i =>
    simp only [combinedUtility, Sum.elim_inl, workerUtility, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ by ring)
  | inr j =>
    simp only [combinedUtility, Sum.elim_inr, firmUtility, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- The $2n$-player `NashBargainingGame (A ⊕ A)` associated with *2LF* (`main.tex:667`). -/
def toNashGame (M : TwoSidedLinearFisher A) : NashBargainingGame (A ⊕ A) :=
  mkMatchingNashGame M.combinedUtility 0 M.continuous_combinedUtility
    M.concaveOn_combinedUtility (fun _ ↦ le_rfl) (by
      rcases M.exists_strictlyFeasible with ⟨x, hx, hu, hw⟩
      refine ⟨x, hx, fun s ↦ ?_⟩
      cases s with
      | inl i => exact hu i
      | inr j => exact hw j)

/-- Disagreement vector of `M.toNashGame`. -/
@[simp]
theorem toNashGame_disagreement (M : TwoSidedLinearFisher A) :
    M.toNashGame.disagreement = 0 := by
  rfl

/-- Every fractional perfect matching induces a feasible utility vector in `M.toNashGame`. -/
theorem combinedUtility_mem_toNashGame_feasible (M : TwoSidedLinearFisher A) {x : Matrix A A ℝ}
    (hx : IsFractionalPerfectMatching x) : M.combinedUtility x ∈ M.toNashGame.feasible :=
  mem_mkMatchingNashGame_feasible.mpr
    ⟨fun s ↦ by
      cases s with
      | inl i =>
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.u_nonneg i j)
          (nonneg_of_mem_doublyStochastic hx)
      | inr j =>
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (M.w_nonneg i j)
          (nonneg_of_mem_doublyStochastic hx),
      x, hx, fun _ ↦ le_rfl⟩

/-- Strictly feasible allocations for Program (`eq.2CP`, `main.tex:720-727`). -/
def IsStrictlyFeasible (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) : Prop :=
  IsFractionalPerfectMatching x ∧
    (∀ i, 0 < M.workerUtility x i) ∧ (∀ j, 0 < M.firmUtility x j)

/-- Characterization of `TwoSidedLinearFisher.IsStrictlyFeasible`. -/
theorem isStrictlyFeasible_iff (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) :
    M.IsStrictlyFeasible x ↔
      IsFractionalPerfectMatching x ∧
        (∀ i, 0 < M.workerUtility x i) ∧ (∀ j, 0 < M.firmUtility x j) := by
  rfl

/-- Objective of Program (`eq.2CP`, `main.tex:721`):
$\sum_{i \in A} \log(u_i(x)) + \sum_{j \in J} \log(w_j(x))$. -/
noncomputable def cpObj (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) : ℝ :=
  (∑ i : A, Real.log (M.workerUtility x i)) + ∑ j : A, Real.log (M.firmUtility x j)

/-- Formula for `cpObj`. -/
theorem cpObj_apply (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) :
    M.cpObj x =
      (∑ i : A, Real.log (M.workerUtility x i)) + ∑ j : A, Real.log (M.firmUtility x j) := by
  rfl

/-- `cpObj x` equals `M.toNashGame.logNashObj (M.combinedUtility x)`. -/
theorem cpObj_eq_logNashObj (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) :
    M.cpObj x = M.toNashGame.logNashObj (M.combinedUtility x) := by
  rw [cpObj_apply, NashBargainingGame.logNashObj_apply, toNashGame_disagreement,
    Fintype.sum_sum_type]
  simp [combinedUtility]

/-- Existence of an optimal allocation `x*` achieving `nashSolution M.toNashGame`. -/
theorem exists_optimal_allocation (M : TwoSidedLinearFisher A) :
    ∃ x : Matrix A A ℝ, M.IsStrictlyFeasible x ∧
      M.combinedUtility x = nashSolution M.toNashGame := by
  rcases exists_matching_eq_nashSolution (U := M.combinedUtility) (c := 0)
    (hU_cont := M.continuous_combinedUtility) (hU_conc := M.concaveOn_combinedUtility)
    (hc_nn := fun _ ↦ le_rfl) (hfeas := by
      rcases M.exists_strictlyFeasible with ⟨x, hx, hu, hw⟩
      exact ⟨x, hx, fun s ↦ by cases s with | inl i => exact hu i | inr j => exact hw j⟩) with
    ⟨x, hx, heq⟩
  change M.combinedUtility x = nashSolution M.toNashGame at heq
  refine ⟨x, ⟨hx, fun i ↦ ?_, fun j ↦ ?_⟩, heq⟩
  · have h := disagreement_lt_nashSolution M.toNashGame (Sum.inl i)
    rw [toNashGame_disagreement, ← heq] at h
    exact h
  · have h := disagreement_lt_nashSolution M.toNashGame (Sum.inr j)
    rw [toNashGame_disagreement, ← heq] at h
    exact h

/-- **Convex program equivalence for *2LF* (`eq.2CP`, `main.tex:720-727`)**: a strictly feasible
allocation $x \in \mathcal{X}$ maximizes `M.cpObj` over strictly feasible allocations if and
only if its combined utility vector `(u(x), w(x))` equals `nashSolution M.toNashGame`. -/
theorem eq_nashSolution_iff_isMaxOn_cp (M : TwoSidedLinearFisher A) {x : Matrix A A ℝ}
    (hx : M.IsStrictlyFeasible x) :
    M.combinedUtility x = nashSolution M.toNashGame ↔
      IsMaxOn M.cpObj {y | M.IsStrictlyFeasible y} x := by
  have hx_str : M.combinedUtility x ∈ M.toNashGame.strictlyIR := by
    refine NashBargainingGame.mem_strictlyIR.mpr
      ⟨mem_mkMatchingNashGame_feasible.mpr ⟨fun s ↦ ?_, x, hx.1, fun _ ↦ le_rfl⟩, fun s ↦ ?_⟩
    · cases s with | inl i => exact le_of_lt (hx.2.1 i) | inr j => exact le_of_lt (hx.2.2 j)
    · cases s with | inl i => exact hx.2.1 i | inr j => exact hx.2.2 j
  constructor
  · intro heq y hy
    have hy_str : M.combinedUtility y ∈ M.toNashGame.strictlyIR := by
      refine NashBargainingGame.mem_strictlyIR.mpr
        ⟨mem_mkMatchingNashGame_feasible.mpr ⟨fun s ↦ ?_, y, hy.1, fun _ ↦ le_rfl⟩, fun s ↦ ?_⟩
      · cases s with | inl i => exact le_of_lt (hy.2.1 i) | inr j => exact le_of_lt (hy.2.2 j)
      · cases s with | inl i => exact hy.2.1 i | inr j => exact hy.2.2 j
    change M.cpObj y ≤ M.cpObj x
    rw [cpObj_eq_logNashObj, cpObj_eq_logNashObj, heq]
    exact le_logNashObj_nashSolution M.toNashGame hy_str
  · intro hmax
    rcases M.exists_optimal_allocation with ⟨xstar, hxstar_feas, hxstar_eq⟩
    have hge : M.toNashGame.logNashObj (nashSolution M.toNashGame) ≤
        M.toNashGame.logNashObj (M.combinedUtility x) := by
      rw [← hxstar_eq, ← cpObj_eq_logNashObj, ← cpObj_eq_logNashObj]
      exact hmax hxstar_feas
    exact eq_nashSolution_of_le_logNashObj M.toNashGame hx_str hge

end TwoSidedLinearFisher

end Papers.arxiv_2105_10704
