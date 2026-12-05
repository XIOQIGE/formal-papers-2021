module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Zjawin, Elie Wolfe, Robert W.
   Spekkens, "Restricted Hidden Cardinality Constraints in Causal Models", arXiv:2109.05656,
   https://arxiv.org/abs/2109.05656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2109_05656.BinaryConstraints
public import Papers.arxiv_2109_05656.CausalSeparation
public import Papers.arxiv_2109_05656.NonnegPsdRank

import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Causal Witnessing, Communication Complexity, and Quantum PSD Rank Bounds

This module formalizes the causal-influence witnessing applications, communication complexity
characterizations, and quantum correlation PSD-rank bounds of *Restricted Hidden Cardinality
Constraints in Causal Models* (`arXiv:2109.05656`, Beata Zjawin, Elie Wolfe, Robert W. Spekkens)
under standard Lean axioms.

## Main declarations

- `ThreeLatentVar`, `threeLatentVarEquiv`, `fig2aDigraph`, `fig2bDigraph`,
  `not_exists_hasBayesianFactorization_fig2aDigraph_of_card_lt_nonnegRank`,
  `not_exists_fig2a_tableOneDist`, `exists_fig2b_tableOneDist`, `marginalProbZ`,
  `condMarginalMatrixXYGivenZ`, `forall_nonnegRank_condMarginalMatrixXYGivenZ_le_card_U`:
  witnessing direct causal influence in unobserved and partially observed common-cause models,
  plus realization of the $3 \times 3$ derangement distribution on the direct-influence DAG.
- `GeneratesViaSharedSeed`, `GeneratesViaOneWayComm`, `randomizedCorrelationComplexity`,
  `randomizedCommunicationComplexity`, `IsJointProbMatrix.generatesViaSharedSeed_iff`,
  `IsJointProbMatrix.generatesViaOneWayComm_iff`,
  `IsJointProbMatrix.randomizedCorrelationComplexity_eq_logb_nonnegRank`,
  `IsJointProbMatrix.randomizedCommunicationComplexity_eq_logb_nonnegRank`,
  `IsJointProbMatrix.nonnegRank_le_mul_card_of_fig1cDigraph`:
  causal-graphical characterizations of randomized correlation complexity and one-way communication
  complexity, together with the seed-communication trade-off bound.
- `IsPOVM`, `bornJointMatrix`, `isJointProbMatrix_bornJointMatrix`,
  `psdRank_bornJointMatrix_le_min`, `psdRank_bornJointMatrix_le`,
  `not_exists_quantum_of_dim_lt_psdRank`, `exists_qubit_bornJointMatrix_eq_tableOneDist`,
  `quantum_classical_separation_tableOneDist`:
  quantum shared-state correlation generation (using `Matrix.IsDensityMatrix`), positive
  semidefinite rank lower bound on local Hilbert space dimension, and explicit $2$-qubit
  realization of the $3 \times 3$ derangement law.

## Source correspondence

- `example_long.tex` (`arXiv:2109.05656`):
  - Section 4 (lines 213–295) and `identifyingCI_long.tex` (`\label{fig:identifying}`,
    Table `\label{tab:dist}`): `fig2aDigraph`, `fig2bDigraph`,
    `not_exists_hasBayesianFactorization_fig2aDigraph_of_card_lt_nonnegRank`,
    `not_exists_fig2a_tableOneDist`, `exists_fig2b_tableOneDist`, `condMarginalMatrixXYGivenZ`,
    `forall_nonnegRank_condMarginalMatrixXYGivenZ_le_card_U`, `GeneratesViaSharedSeed`,
    `GeneratesViaOneWayComm`, `randomizedCorrelationComplexity`,
    `randomizedCommunicationComplexity`, `IsJointProbMatrix.generatesViaSharedSeed_iff`,
    `IsJointProbMatrix.generatesViaOneWayComm_iff`,
    `IsJointProbMatrix.nonnegRank_le_mul_card_of_fig1cDigraph`.
  - Section 5 (`fig:identifying`(c)–(d), sufficiency-not-necessity nonnegative rank bridge,
    lines 296–344): `marginalProbZ_spinVal_eq_probZ`, `condMarginalMatrixXYGivenZ_spinVal_eq`,
    `nonnegRank_condMarginalMatrixXYGivenZ_spinVal_le_two`,
    `fig2dPerfectCorrWitness_satisfies_rankBound_and_not_fig2c`.
  - Section 6 (`\label{fig:Q}`, lines 345–389): `IsPOVM`,
    `bornJointMatrix`, `isJointProbMatrix_bornJointMatrix`,
    `psdRank_bornJointMatrix_le_min`, `psdRank_bornJointMatrix_le`,
    `not_exists_quantum_of_dim_lt_psdRank`, `exists_qubit_bornJointMatrix_eq_tableOneDist`,
    `quantum_classical_separation_tableOneDist` (with `Matrix.IsDensityMatrix`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2109_05656

private lemma toSimpleGraphInclusive_adj_eq {V : Type*} {D : Digraph V} {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

private lemma isAcyclic_of_rank {V : Type*} (D : Digraph V) (r : V → ℕ)
    (hr : ∀ {u v}, D.Adj u v → r u < r v) : D.IsAcyclic := by
  have htrans : ∀ {u v}, Relation.TransGen D.Adj u v → r u < r v := by
    intro u v huv
    induction huv with
    | single h => exact hr h
    | tail _ h ih => exact lt_trans ih (hr h)
  intro v hvv
  exact Nat.lt_irrefl (r v) (htrans hvv)

private lemma hasBayesianFactorization_nonempty_coord {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] {D : Digraph V} (hD : D.IsAcyclic) {p : (∀ v, α v) → ℝ}
    (hfac : ProbabilityTheory.HasBayesianFactorization D p) (v : V) : Nonempty (α v) := by
  rcases hfac with ⟨K, hK, -⟩
  obtain ⟨σ, hσ⟩ := hD.exists_isTopologicalOrdering
  have hlt_ord := (hD.isTopologicalOrdering_iff_adj_imp_lt).mp hσ
  have hind : ∀ n : ℕ, ∀ i : Fin (Fintype.card V), i.1 < n → Nonempty (α (σ i)) := by
    intro n
    induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      by_cases him : i.1 < m
      · exact ih i him
      · have hpa : ∀ w : D.inNeighborSet (σ i), Nonempty (α w.1) := fun w ↦ by
          have hwlt : σ.symm w.1 < i := by
            simpa using hlt_ord (Digraph.mem_inNeighborSet_iff.mp w.2)
          have := ih (σ.symm w.1) (by omega)
          simpa using this
        have u : ∀ w : D.inNeighborSet (σ i), α w.1 := fun w ↦ (hpa w).some
        exact (hK (σ i) u).nonempty
  simpa using hind (Fintype.card V) (σ.symm v) (σ.symm v).isLt

private lemma sum_congr_fintype {β : Type*} {i j : Fintype β} {f g : β → ℝ}
    (h : ∀ x, f x = g x) :
    @Finset.sum β ℝ _ (@Finset.univ β i) f = @Finset.sum β ℝ _ (@Finset.univ β j) g := by
  rw [Subsingleton.elim i j]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma sum_equiv_fintype {α β : Type*} {i : Fintype α} [Fintype β] (e : β ≃ α)
    (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α i) f = ∑ b : β, f (e b) := by
  let _ : Fintype α := Fintype.ofEquiv β e
  convert (e.sum_comp f).symm

private lemma sum_ite_zero_pull (P : Prop) {inst : Decidable P} {β : Type*} [Fintype β]
    (f : β → ℝ) :
    (∑ b : β, @ite ℝ P inst (f b) 0) = @ite ℝ P inst (∑ b : β, f b) 0 := by
  cases inst <;> simp

private lemma ite_and_classical (P Q : Prop) {inst : Decidable (P ∧ Q)} (a b : ℝ) :
    @ite ℝ (P ∧ Q) inst a b =
      @ite ℝ P (Classical.propDecidable P) (@ite ℝ Q (Classical.propDecidable Q) a b) b := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma sum_ite_eq_left_any {α : Type*} [Fintype α] (a : α)
    {inst : ∀ x : α, Decidable (x = a)} (f : α → ℝ) :
    (∑ x : α, @ite ℝ (x = a) (inst x) (f x) 0) = f a := by
  rw [Finset.sum_eq_single a]
  · cases inst a with | isFalse h => exact absurd rfl h | isTrue _ => rfl
  · intro x _ hne; cases inst x with | isTrue h => exact absurd h hne | isFalse _ => rfl
  · simp

private lemma sum_ite_eq_right_any {α : Type*} [Fintype α] (a : α)
    {inst : ∀ x : α, Decidable (a = x)} (f : α → ℝ) :
    (∑ x : α, @ite ℝ (a = x) (inst x) (f x) 0) = f a := by
  rw [Finset.sum_eq_single a]
  · cases inst a with | isFalse h => exact absurd rfl h | isTrue _ => rfl
  · intro x _ hne; cases inst x with | isTrue h => exact absurd h.symm hne | isFalse _ => rfl
  · simp

private lemma prod_confoundedFourVar {i : Fintype ConfoundedFourVar} (f : ConfoundedFourVar → ℝ) :
    @Finset.prod ConfoundedFourVar ℝ _ (@Finset.univ ConfoundedFourVar i) f =
      f .Z * f .U * f .X * f .Y := by
  let e : Fin 4 ≃ ConfoundedFourVar :=
    { toFun := fun | 0 => .Z | 1 => .U | 2 => .X | 3 => .Y
      invFun := fun | .Z => 0 | .U => 1 | .X => 2 | .Y => 3
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }
  let _ : Fintype ConfoundedFourVar := Fintype.ofEquiv (Fin 4) e
  have he : @Finset.prod ConfoundedFourVar ℝ _ (@Finset.univ ConfoundedFourVar i) f =
      ∏ k : Fin 4, f (e k) := by
    convert (e.prod_comp f).symm
  rw [he, Fin.prod_univ_four]
  simp only [e, Equiv.coe_fn_mk, mul_assoc]

private lemma prod_threeCausalVar {i : Fintype ThreeCausalVar} (f : ThreeCausalVar → ℝ) :
    @Finset.prod ThreeCausalVar ℝ _ (@Finset.univ ThreeCausalVar i) f = f .X * f .Y * f .Z := by
  let e : Fin 3 ≃ ThreeCausalVar :=
    { toFun := fun | 0 => .X | 1 => .Y | 2 => .Z
      invFun := fun | .X => 0 | .Y => 1 | .Z => 2
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }
  let _ : Fintype ThreeCausalVar := Fintype.ofEquiv (Fin 3) e
  have he : @Finset.prod ThreeCausalVar ℝ _ (@Finset.univ ThreeCausalVar i) f =
      ∏ k : Fin 3, f (e k) := by
    convert (e.prod_comp f).symm
  rw [he, Fin.prod_univ_three]
  simp only [e, Equiv.coe_fn_mk, mul_assoc]

/-! ### 1. Witnessing Causal Influence in Latent Common-Cause Models -/

section CausalWitnessing

/-- Vertex set `{X, Y, U}` for the latent common-cause vs direct-influence DAGs. -/
inductive ThreeLatentVar : Type
  /-- Observed variable $X$. -/
  | X
  /-- Observed variable $Y$. -/
  | Y
  /-- Latent common cause $U$. -/
  | U
  deriving DecidableEq, Inhabited, Repr

/-- Equivalence between `ThreeLatentVar` and `Fin 3`. -/
def threeLatentVarEquiv : ThreeLatentVar ≃ Fin 3 where
  toFun | .X => 0 | .Y => 1 | .U => 2
  invFun | 0 => .X | 1 => .Y | 2 => .U
  left_inv | .X => rfl | .Y => rfl | .U => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

/-- Finite type instance for `ThreeLatentVar`. -/
instance : Fintype ThreeLatentVar := Fintype.ofEquiv (Fin 3) threeLatentVarEquiv.symm

/-- Pure common-cause DAG: `U → X` and `U → Y`. -/
def fig2aDigraph : Digraph ThreeLatentVar where
  Adj u v := u = .U ∧ (v = .X ∨ v = .Y)

/-- Definitional equality unfolding `fig2aDigraph`. -/
lemma fig2aDigraph_def :
    fig2aDigraph = ⟨fun u v ↦ u = .U ∧ (v = .X ∨ v = .Y)⟩ := rfl

/-- Adjacency characterization for `fig2aDigraph`. -/
@[simp, grind =]
lemma fig2aDigraph_adj (u v : ThreeLatentVar) :
    fig2aDigraph.Adj u v ↔ u = .U ∧ (v = .X ∨ v = .Y) := Iff.rfl

/-- `fig2aDigraph` is acyclic. -/
theorem isAcyclic_fig2aDigraph : fig2aDigraph.IsAcyclic :=
  isAcyclic_of_rank fig2aDigraph (fun | .U => 0 | .X => 1 | .Y => 2) (by
    rintro u v ⟨rfl, rfl | rfl⟩ <;> decide)

/-- In `fig2aDigraph`, `{U}` $d$-separates `{X}` and `{Y}`. -/
theorem dSeparated_fig2aDigraph : fig2aDigraph.DSeparated {.X} {.Y} {.U} := by
  rintro a ha b hb p ⟨hact, -⟩
  rw [Set.mem_singleton_iff] at ha hb; subst ha hb
  match p with
  | @SimpleGraph.Walk.cons _ _ _ v _ h1 q =>
    have hv : v = .U := by
      rcases (toSimpleGraphInclusive_adj_eq.mp h1).2 with h | h <;>
        simp only [fig2aDigraph_adj] at h
      · exact absurd h.1 (by decide)
      · exact h.1
    subst hv
    match q with
    | @SimpleGraph.Walk.cons _ _ _ w _ _ _ =>
      have hk := hact.2.2 0 (by simp)
      simp only [fig2aDigraph_adj] at hk
      exact hk.2 (by simp) rfl

/-- Direct-influence DAG: `U → X`, `U → Y`, and `X → Y`. -/
def fig2bDigraph : Digraph ThreeLatentVar where
  Adj u v := (u = .U ∧ (v = .X ∨ v = .Y)) ∨ (u = .X ∧ v = .Y)

/-- Definitional equality unfolding `fig2bDigraph`. -/
lemma fig2bDigraph_def :
    fig2bDigraph = ⟨fun u v ↦ (u = .U ∧ (v = .X ∨ v = .Y)) ∨ (u = .X ∧ v = .Y)⟩ := rfl

/-- Adjacency characterization for `fig2bDigraph`. -/
@[simp, grind =]
lemma fig2bDigraph_adj (u v : ThreeLatentVar) :
    fig2bDigraph.Adj u v ↔ (u = .U ∧ (v = .X ∨ v = .Y)) ∨ (u = .X ∧ v = .Y) := Iff.rfl

/-- `fig2bDigraph` is acyclic. -/
theorem isAcyclic_fig2bDigraph : fig2bDigraph.IsAcyclic :=
  isAcyclic_of_rank fig2bDigraph (fun | .U => 0 | .X => 1 | .Y => 2) (by
    rintro u v (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- In `fig2bDigraph`, `{U}` does not $d$-separate `{X}` and `{Y}` due to the direct edge
`X → Y`. -/
theorem not_dSeparated_fig2bDigraph : ¬ fig2bDigraph.DSeparated {.X} {.Y} {.U} := by
  intro h
  have hadj : fig2bDigraph.toSimpleGraphInclusive.Adj .X .Y := by
    rw [toSimpleGraphInclusive_adj_eq]
    exact ⟨by decide, .inl (.inr ⟨rfl, rfl⟩)⟩
  exact h rfl rfl (SimpleGraph.Walk.cons hadj .nil)
    ⟨⟨by decide, by decide, fun _ hk ↦ by simp at hk⟩,
      SimpleGraph.Walk.IsPath.cons .nil (by simp)⟩

/-- Witnessing causal influence without direct $X \to Y$ edge: if `|α .U| < nonnegRank P_XY`, then
no Bayesian network over `fig2aDigraph` can produce `P_XY` as its `(X, Y)` marginal. -/
theorem not_exists_hasBayesianFactorization_fig2aDigraph_of_card_lt_nonnegRank
    {α : ThreeLatentVar → Type*} [∀ v, Fintype (α v)]
    (P_XY : Matrix (α .X) (α .Y) ℝ) (hlt : Fintype.card (α .U) < nonnegRank P_XY) :
    ¬ ∃ p : (∀ v, α v) → ℝ,
      ProbabilityTheory.HasBayesianFactorization fig2aDigraph p ∧
        marginalMatrixTwo p .X .Y = P_XY := by
  rintro ⟨p, hfac, rfl⟩
  exact (not_le_of_gt hlt)
    (nonnegRank_marginalMatrixTwo_le_card_of_dSeparated isAcyclic_fig2aDigraph hfac
      dSeparated_fig2aDigraph)

/-- Alphabet assignment for the $3 \times 3$ derangement law with binary latent `U : Fin 2`. -/
def alphaTableOne : ThreeLatentVar → Type
  | .X => Fin 3
  | .Y => Fin 3
  | .U => Fin 2

/-- Finite type instance for each coordinate of `alphaTableOne`. -/
instance : ∀ v, Fintype (alphaTableOne v)
  | .X => inferInstanceAs (Fintype (Fin 3))
  | .Y => inferInstanceAs (Fintype (Fin 3))
  | .U => inferInstanceAs (Fintype (Fin 2))

/-- Impossibility of realizing `tableOneDist` in the pure common-cause DAG `fig2aDigraph` with a
binary latent variable `U : Fin 2`. -/
theorem not_exists_fig2a_tableOneDist :
    ¬ ∃ p : (∀ v, alphaTableOne v) → ℝ,
      ProbabilityTheory.HasBayesianFactorization fig2aDigraph p ∧
        marginalMatrixTwo p .X .Y = tableOneDist :=
  not_exists_hasBayesianFactorization_fig2aDigraph_of_card_lt_nonnegRank
    (α := alphaTableOne) tableOneDist (by
    have hrk : nonnegRank (tableOneDist : Matrix (alphaTableOne .X) (alphaTableOne .Y) ℝ) = 3 := by
      convert nonnegRank_tableOneDist
    have hcard : Fintype.card (alphaTableOne .U) = 2 := by
      change Fintype.card (Fin 2) = 2; exact Fintype.card_fin 2
    exact lt_of_lt_of_eq (by rw [hcard]; decide) hrk.symm)

/-- Realizability of `tableOneDist` in the direct-influence DAG `fig2bDigraph` with a binary
latent variable `U : Fin 2` (certified via an explicit conditional probability table family). -/
theorem exists_fig2b_tableOneDist :
    ∃ p : (∀ v, alphaTableOne v) → ℝ,
      ProbabilityTheory.HasBayesianFactorization fig2bDigraph p ∧
        marginalMatrixTwo p .X .Y = tableOneDist := by
  classical
  let K : ∀ v : ThreeLatentVar,
      (∀ w : fig2bDigraph.inNeighborSet v, alphaTableOne w.1) → alphaTableOne v → ℝ :=
    fun v pa val ↦ match v with
      | .U => (1 / 2 : ℝ)
      | .X => (1 / 3 : ℝ)
      | .Y =>
        let x : Fin 3 := pa ⟨.X, by simp⟩
        let u : Fin 2 := pa ⟨.U, by simp⟩
        if u = 0 then (if val = x + 1 then 1 else 0)
        else (if val = x + 2 then 1 else 0)
  refine ⟨ProbabilityTheory.bayesianJointDist fig2bDigraph K, ⟨K, fun v pa ↦ ?_, rfl⟩, ?_⟩
  · cases v with
    | U =>
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun _ ↦ by norm_num, ?_⟩
      change ∑ u : Fin 2, (1 / 2 : ℝ) = 1
      norm_num [Fin.sum_univ_two]
    | X =>
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun _ ↦ by norm_num, ?_⟩
      change ∑ x : Fin 3, (1 / 3 : ℝ) = 1
      norm_num [Fin.sum_univ_three]
    | Y => dsimp only [K]; split_ifs <;> exact ProbabilityTheory.isProbDist_ite_eq _
  · let e : (∀ v, alphaTableOne v) ≃ Fin 3 × Fin 3 × Fin 2 :=
      { toFun := fun w ↦ (w .X, w .Y, w .U)
        invFun := fun ⟨a, b, c⟩ v ↦ match v with | .X => a | .Y => b | .U => c
        left_inv := fun w ↦ funext fun v ↦ by cases v <;> rfl
        right_inv := fun ⟨a, b, c⟩ ↦ rfl }
    ext x y
    rw [marginalMatrixTwo_apply, sum_equiv_fintype e.symm, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      Set.indicator_apply, Set.mem_ofPred_eq, e, Equiv.coe_fn_symm_mk,
      ProbabilityTheory.bayesianJointDist_apply, ← threeLatentVarEquiv.symm.prod_comp,
      Fin.prod_univ_three, threeLatentVarEquiv, K]
    fin_cases x <;> fin_cases y <;>
      simp [alphaTableOne, tableOneDist_apply, Fin.ext_iff] <;> norm_num

section PartiallyObservedCommonCause

variable {α : ConfoundedFourVar → Type*} [∀ v, Fintype (α v)]

/-- Marginal probability `P(Z = z)` in the 4-variable model (`ConfoundedFourVar`). -/
noncomputable def marginalProbZ (p : (∀ v, α v) → ℝ) (z : α .Z) : ℝ := by
  classical
  exact ∑ w : ∀ v, α v, Set.indicator {w : ∀ v, α v | w .Z = z} p w

/-- Definitional equality unfolding `marginalProbZ`. -/
lemma marginalProbZ_def (p : (∀ v, α v) → ℝ) (z : α .Z) :
    marginalProbZ p z =
      (by classical
        exact ∑ w : ∀ v, α v, Set.indicator {w : ∀ v, α v | w .Z = z} p w) := rfl

/-- Conditional bivariate matrix `P_{XY | Z = z}` for the partially observed common-cause model. -/
noncomputable def condMarginalMatrixXYGivenZ (p : (∀ v, α v) → ℝ) (z : α .Z) :
    Matrix (α .X) (α .Y) ℝ := by
  classical
  exact Matrix.of fun x y ↦
    (∑ w : ∀ v, α v, Set.indicator {w : ∀ v, α v | w .X = x ∧ w .Y = y ∧ w .Z = z} p w) /
      marginalProbZ p z

/-- Definitional equality unfolding `condMarginalMatrixXYGivenZ`. -/
lemma condMarginalMatrixXYGivenZ_def (p : (∀ v, α v) → ℝ) (z : α .Z) :
    condMarginalMatrixXYGivenZ p z =
      (by classical
        exact Matrix.of fun x y ↦
          (∑ w : ∀ v, α v,
            Set.indicator {w : ∀ v, α v | w .X = x ∧ w .Y = y ∧ w .Z = z} p w) /
            marginalProbZ p z) := rfl

/-- Entrywise evaluation of `condMarginalMatrixXYGivenZ`. -/
@[simp, grind =]
lemma condMarginalMatrixXYGivenZ_apply (p : (∀ v, α v) → ℝ) (z : α .Z)
    (x : α .X) (y : α .Y) :
    condMarginalMatrixXYGivenZ p z x y =
      (by classical
        exact ∑ w : ∀ v, α v,
          Set.indicator {w : ∀ v, α v | w .X = x ∧ w .Y = y ∧ w .Z = z} p w) /
        marginalProbZ p z := rfl

/-- Whenever `0 < marginalProbZ p z`, the conditional matrix `condMarginalMatrixXYGivenZ p z` is
a joint probability matrix. -/
theorem isJointProbMatrix_condMarginalMatrixXYGivenZ [Fintype (∀ v, α v)]
    {p : (∀ v, α v) → ℝ} (hp : ProbabilityTheory.IsProbDist p) {z : α .Z}
    (hz : 0 < marginalProbZ p z) :
    IsJointProbMatrix (condMarginalMatrixXYGivenZ p z) := by
  classical
  rw [isJointProbMatrix_iff]
  refine ⟨fun x y ↦ ?_, ?_⟩
  · rw [condMarginalMatrixXYGivenZ_apply]
    exact div_nonneg (Finset.sum_nonneg fun w _ ↦ Set.indicator_nonneg (fun _ _ ↦ hp.nonneg w) w)
      hz.le
  · simp_rw [condMarginalMatrixXYGivenZ_apply, ← Finset.sum_div]
    have hsum : (∑ x : α .X, ∑ y : α .Y, ∑ w : ∀ v, α v,
        Set.indicator {w : ∀ v, α v | w .X = x ∧ w .Y = y ∧ w .Z = z} p w) =
        marginalProbZ p z := by
      calc (∑ x : α .X, ∑ y : α .Y, ∑ w : ∀ v, α v,
            Set.indicator {w : ∀ v, α v | w .X = x ∧ w .Y = y ∧ w .Z = z} p w)
          = ∑ x : α .X, ∑ w : ∀ v, α v, ∑ y : α .Y,
              Set.indicator {w : ∀ v, α v | w .X = x ∧ w .Y = y ∧ w .Z = z} p w :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ w : ∀ v, α v, ∑ x : α .X, ∑ y : α .Y,
              Set.indicator {w : ∀ v, α v | w .X = x ∧ w .Y = y ∧ w .Z = z} p w :=
            Finset.sum_comm
        _ = marginalProbZ p z := by
            rw [marginalProbZ_def]
            refine sum_congr_fintype fun w ↦ ?_
            simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_and_classical,
              sum_ite_zero_pull, sum_ite_eq_right_any]
    trans (∑ x : α .X, ∑ y : α .Y, ∑ w : ∀ v, α v,
        Set.indicator {w : ∀ v, α v | w .X = x ∧ w .Y = y ∧ w .Z = z} p w) / marginalProbZ p z
    · congr 1
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        sum_congr_fintype fun _ ↦ rfl
    · rw [hsum, div_self hz.ne']

/-- For any Bayesian network over `fig2cDigraph` (`U → X`, `U → Y`, `Z → X`, `Z → Y`) and every
conditioning value `z` with `0 < marginalProbZ p z`, the conditional matrix `P_{XY | Z = z}` has
nonnegative rank at most `|α .U|`. -/
theorem forall_nonnegRank_condMarginalMatrixXYGivenZ_le_card_U {p : (∀ v, α v) → ℝ}
    (hfac : ProbabilityTheory.HasBayesianFactorization fig2cDigraph p) {z : α .Z}
    (hz : 0 < marginalProbZ p z) :
    nonnegRank (condMarginalMatrixXYGivenZ p z) ≤ Fintype.card (α .U) := by
  classical
  have _ : ∀ v, Nonempty (α v) :=
    hasBayesianFactorization_nonempty_coord isAcyclic_fig2cDigraph hfac
  let _ : Fintype (∀ v, α v) := inferInstance
  rcases hfac with ⟨K, hK, rfl⟩
  let α' : ThreeLatentVar → Type _ := fun | .X => α .X | .Y => α .Y | .U => α .U
  let _ : ∀ v, Fintype (α' v) := fun
    | .X => inferInstance | .Y => inferInstance | .U => inferInstance
  let mkPa : ∀ {v : ConfoundedFourVar}, (v = .X ∨ v = .Y) → α .U →
      ∀ w : fig2cDigraph.inNeighborSet v, α w.1 := fun {v} _ u w ↦
    if hU : w.1 = .U then hU ▸ u
    else if hZ : w.1 = .Z then hZ ▸ z
    else False.elim (by
      have hadj := Digraph.mem_inNeighborSet_iff.mp w.2
      simp only [fig2cDigraph_adj] at hadj
      exact hadj.1.elim hU hZ)
  let K' : ∀ v : ThreeLatentVar,
      (∀ w : fig2aDigraph.inNeighborSet v, α' w.1) → α' v → ℝ :=
    fun v pa val ↦ match v with
      | .U => K .U (fun w ↦ False.elim (by
          have hw := Digraph.mem_inNeighborSet_iff.mp w.2; simp at hw)) val
      | .X => K .X (mkPa (.inl rfl) (pa ⟨.U, by simp⟩)) val
      | .Y => K .Y (mkPa (.inr rfl) (pa ⟨.U, by simp⟩)) val
  have hK' : ProbabilityTheory.IsCondProbTableFamily fig2aDigraph K' := fun v pa ↦ by
    cases v with | U => exact hK .U _ | X => exact hK .X _ | Y => exact hK .Y _
  let w₀ : ∀ v, α v := fun
    | .X => Classical.arbitrary (α .X) | .Y => Classical.arbitrary (α .Y)
    | .Z => z | .U => Classical.arbitrary (α .U)
  have hmZ : marginalProbZ (ProbabilityTheory.bayesianJointDist fig2cDigraph K) z =
      K .Z (fun w ↦ False.elim (by
        have hw := Digraph.mem_inNeighborSet_iff.mp w.2; simp at hw)) z := by
    have hset : {w : ∀ v, α v | w .Z = z} =
        {w : ∀ v, α v | ∀ v : ({.Z} : Set ConfoundedFourVar), w v.1 = w₀ v.1} := by
      ext w; simp [w₀]
    have h1 : marginalProbZ (ProbabilityTheory.bayesianJointDist fig2cDigraph K) z =
        marginalProbSet (ProbabilityTheory.bayesianJointDist fig2cDigraph K) {.Z}
          (fun v ↦ w₀ v.1) := by
      rw [marginalProbZ_def, marginalProbSet_def]
      exact sum_congr_fintype fun w ↦ by rw [hset]
    rw [h1, marginalProbSet_eq_cylinderMarginal]
    have hanc : fig2cDigraph.IsAncestral (({.Z} : Finset ConfoundedFourVar) : Set _) := by
      intro u v hu huv
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at huv
      subst huv; simp at hu
    have hcm := ProbabilityTheory.cylinderMarginal_bayesianJointDist_finset_of_isAncestral
      (U := {.Z}) isAcyclic_fig2cDigraph hK hanc w₀
    simp only [Finset.coe_singleton, Finset.prod_singleton] at hcm
    rw [hcm]
    congr 1; funext w
    exact False.elim (by have hw := Digraph.mem_inNeighborSet_iff.mp w.2; simp at hw)
  have hmat : condMarginalMatrixXYGivenZ (ProbabilityTheory.bayesianJointDist fig2cDigraph K) z =
      marginalMatrixTwo (ProbabilityTheory.bayesianJointDist fig2aDigraph K') .X .Y := by
    let e4 : (∀ v, α v) ≃ α .X × α .Y × α .Z × α .U :=
      { toFun := fun w ↦ (w .X, w .Y, w .Z, w .U)
        invFun := fun ⟨x, y, z', u⟩ v ↦ match v with
          | .X => x | .Y => y | .Z => z' | .U => u
        left_inv := fun w ↦ funext fun v ↦ by cases v <;> rfl
        right_inv := fun ⟨x, y, z', u⟩ ↦ rfl }
    let e3 : (∀ v, α' v) ≃ α .X × α .Y × α .U :=
      { toFun := fun w ↦ (w .X, w .Y, w .U)
        invFun := fun ⟨x, y, u⟩ v ↦ match v with | .X => x | .Y => y | .U => u
        left_inv := fun w ↦ funext fun v ↦ by cases v <;> rfl
        right_inv := fun ⟨x, y, u⟩ ↦ rfl }
    ext x y
    have h4 : (∑ w : ∀ v, α v, Set.indicator {w : ∀ v, α v | w .X = x ∧ w .Y = y ∧ w .Z = z}
        (ProbabilityTheory.bayesianJointDist fig2cDigraph K) w) =
        ∑ u : α .U,
          ProbabilityTheory.bayesianJointDist fig2cDigraph K (e4.symm (x, y, z, u)) := by
      rw [← e4.symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      dsimp only [e4, Equiv.coe_fn_symm_mk]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_and_classical, sum_ite_zero_pull,
        sum_ite_eq_left_any]
    have h3 : marginalMatrixTwo (ProbabilityTheory.bayesianJointDist fig2aDigraph K') .X .Y x y =
        ∑ u : α .U,
          ProbabilityTheory.bayesianJointDist fig2aDigraph K' (e3.symm (x, y, u)) := by
      rw [marginalMatrixTwo_apply, sum_equiv_fintype e3.symm, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      dsimp only [e3, Equiv.coe_fn_symm_mk]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_and_classical, sum_ite_zero_pull,
        sum_ite_eq_left_any]
    rw [condMarginalMatrixXYGivenZ_apply, h4, h3]
    have hprod : ∀ u : α .U,
        ProbabilityTheory.bayesianJointDist fig2cDigraph K (e4.symm (x, y, z, u)) =
          marginalProbZ (ProbabilityTheory.bayesianJointDist fig2cDigraph K) z *
            ProbabilityTheory.bayesianJointDist fig2aDigraph K' (e3.symm (x, y, u)) := by
      intro u
      rw [ProbabilityTheory.bayesianJointDist_apply, ProbabilityTheory.bayesianJointDist_apply,
        prod_confoundedFourVar, ← threeLatentVarEquiv.symm.prod_comp, Fin.prod_univ_three, hmZ]
      simp only [threeLatentVarEquiv, Equiv.coe_fn_symm_mk]
      have hkU : K .U (fun w ↦ e4.symm (x, y, z, u) w.1) (e4.symm (x, y, z, u) .U) =
          K' .U (fun w ↦ e3.symm (x, y, u) w.1) (e3.symm (x, y, u) .U) := by
        dsimp only [K']; congr 1; funext w
        exact False.elim (by have hw := Digraph.mem_inNeighborSet_iff.mp w.2; simp at hw)
      have hkZ : K .Z (fun w ↦ e4.symm (x, y, z, u) w.1) (e4.symm (x, y, z, u) .Z) =
          K .Z (fun w ↦ False.elim (by
            have hw := Digraph.mem_inNeighborSet_iff.mp w.2; simp at hw)) z := by
        congr 1; funext w
        exact False.elim (by have hw := Digraph.mem_inNeighborSet_iff.mp w.2; simp at hw)
      have hkX : K .X (fun w ↦ e4.symm (x, y, z, u) w.1) (e4.symm (x, y, z, u) .X) =
          K' .X (fun w ↦ e3.symm (x, y, u) w.1) (e3.symm (x, y, u) .X) := by
        dsimp only [K']; congr 1; funext w
        rcases w with ⟨w1, hw⟩
        have hadj := Digraph.mem_inNeighborSet_iff.mp hw
        cases w1 with
        | U => simp [mkPa, e4, e3]
        | Z => simp [mkPa, e4, e3]
        | X => simp [fig2cDigraph_adj] at hadj
        | Y => simp [fig2cDigraph_adj] at hadj
      have hkY : K .Y (fun w ↦ e4.symm (x, y, z, u) w.1) (e4.symm (x, y, z, u) .Y) =
          K' .Y (fun w ↦ e3.symm (x, y, u) w.1) (e3.symm (x, y, u) .Y) := by
        dsimp only [K']; congr 1; funext w
        rcases w with ⟨w1, hw⟩
        have hadj := Digraph.mem_inNeighborSet_iff.mp hw
        cases w1 with
        | U => simp [mkPa, e4, e3]
        | Z => simp [mkPa, e4, e3]
        | X => simp [fig2cDigraph_adj] at hadj
        | Y => simp [fig2cDigraph_adj] at hadj
      rw [hkZ, hkU, hkX, hkY]
      ring
    simp_rw [hprod, ← Finset.mul_sum, mul_div_cancel_left₀ _ hz.ne']
  rw [hmat]
  exact nonnegRank_marginalMatrixTwo_le_card_of_dSeparated isAcyclic_fig2aDigraph ⟨K', hK', rfl⟩
    dSeparated_fig2aDigraph

/-- Witnessing direct influence in the partially observed common-cause model: if some conditioning
value `z` with `0 < marginalProbZ p z` satisfies `|α .U| < nonnegRank (condMarginalMatrixXYGivenZ
p z)`, then `p` cannot factorize over `fig2cDigraph`. -/
theorem not_hasBayesianFactorization_fig2cDigraph_of_cond_lt_nonnegRank {p : (∀ v, α v) → ℝ}
    (hz_ex : ∃ z : α .Z, 0 < marginalProbZ p z ∧
      Fintype.card (α .U) < nonnegRank (condMarginalMatrixXYGivenZ p z)) :
    ¬ ProbabilityTheory.HasBayesianFactorization fig2cDigraph p := by
  rintro hfac
  rcases hz_ex with ⟨z, hz, hlt⟩
  exact (not_le_of_gt hlt) (forall_nonnegRank_condMarginalMatrixXYGivenZ_le_card_U hfac hz)

end PartiallyObservedCommonCause

section BinaryRankSufficiencyNotNecessity

/-- For `SpinVal`-valued configurations on `ConfoundedFourVar`, `marginalProbZ` coincides with
`probZ`. -/
lemma marginalProbZ_spinVal_eq_probZ (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) :
    marginalProbZ (α := fun _ ↦ SpinVal) p z = probZ p z := by
  classical
  rw [marginalProbZ_def, probZ_def, sum_congr_fintype fun w ↦ rfl, sum_confoundedFourVar_config]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, mkConfig_Z, sum_spinVal]
  rcases z.cases with rfl | rfl <;> simp [posSpin_ne_negSpin, posSpin_ne_negSpin.symm]

/-- For `SpinVal`-valued configurations on `ConfoundedFourVar`, `condMarginalMatrixXYGivenZ`
agrees entrywise with `condProbXYGivenZ`. -/
lemma condMarginalMatrixXYGivenZ_spinVal_eq (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) :
    condMarginalMatrixXYGivenZ (α := fun _ ↦ SpinVal) p z =
      Matrix.of (condProbXYGivenZ p z) := by
  classical
  ext x y
  rw [condMarginalMatrixXYGivenZ_apply, Matrix.of_apply, condProbXYGivenZ_def,
    marginalProbZ_spinVal_eq_probZ]
  congr 1
  rw [probXYZ_def, sum_congr_fintype fun w ↦ rfl, sum_confoundedFourVar_config]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, mkConfig_X, mkConfig_Y, mkConfig_Z,
    sum_spinVal]
  rcases x.cases with rfl | rfl <;> rcases y.cases with rfl | rfl <;>
    rcases z.cases with rfl | rfl <;>
    simp [posSpin_ne_negSpin, posSpin_ne_negSpin.symm]

/-- Every `2 × 2` conditional distribution matrix `condMarginalMatrixXYGivenZ p z` on `SpinVal` for
a nonnegative weight function `p` and positive marginal `P(Z = z) > 0` has nonnegative rank at most
`2`. -/
theorem nonnegRank_condMarginalMatrixXYGivenZ_spinVal_le_two
    {p : (ConfoundedFourVar → SpinVal) → ℝ} (hp : ∀ ω, 0 ≤ p ω) {z : SpinVal}
    (hz : 0 < marginalProbZ (α := fun _ ↦ SpinVal) p z) :
    nonnegRank (condMarginalMatrixXYGivenZ (α := fun _ ↦ SpinVal) p z) ≤ 2 := by
  have hnn : IsNonnegMatrix (condMarginalMatrixXYGivenZ (α := fun _ ↦ SpinVal) p z) := by
    intro x y
    rw [condMarginalMatrixXYGivenZ_spinVal_eq, Matrix.of_apply, condProbXYGivenZ_def, probXYZ_def]
    exact div_nonneg (Finset.sum_nonneg fun u _ ↦ hp _)
      (marginalProbZ_spinVal_eq_probZ p z ▸ hz.le)
  exact hnn.nonnegRank_le_card_left.trans_eq card_spinVal

/-- The binary witness `fig2dPerfectCorrWitness` satisfies the $d$-separation rank bound
`nonnegRank (P_{XY | Z = z}) ≤ |U| = 2` for every $z$, admits a Bayesian factorization over
`fig2dDigraph`, yet admits no Bayesian factorization over `fig2cDigraph` (nor any `fig2cDigraph`
extension matching its observed `(X, Y, Z)`-marginal). -/
theorem fig2dPerfectCorrWitness_satisfies_rankBound_and_not_fig2c :
    (∀ z : SpinVal,
      0 < marginalProbZ (α := fun _ ↦ SpinVal) fig2dPerfectCorrWitness z ∧
        nonnegRank (condMarginalMatrixXYGivenZ (α := fun _ ↦ SpinVal) fig2dPerfectCorrWitness z) ≤
          Fintype.card SpinVal) ∧
      ProbabilityTheory.HasBayesianFactorization fig2dDigraph fig2dPerfectCorrWitness ∧
      ¬ ProbabilityTheory.HasBayesianFactorization fig2cDigraph fig2dPerfectCorrWitness ∧
      ¬ ∃ q : (ConfoundedFourVar → SpinVal) → ℝ,
        ProbabilityTheory.HasBayesianFactorization fig2cDigraph q ∧
          ∀ x y z : SpinVal, probXYZ q x y z = probXYZ fig2dPerfectCorrWitness x y z :=
  ⟨fun z ↦
      let hz : 0 < marginalProbZ (α := fun _ ↦ SpinVal) fig2dPerfectCorrWitness z := by
        rw [marginalProbZ_spinVal_eq_probZ, probZ_fig2dPerfectCorrWitness]; norm_num
      ⟨hz, (nonnegRank_condMarginalMatrixXYGivenZ_spinVal_le_two
        isProbDist_fig2dPerfectCorrWitness.nonneg hz).trans_eq card_spinVal.symm⟩,
    hasBayesianFactorization_fig2dDigraph_witness,
    not_hasBayesianFactorization_fig2cDigraph_witness,
    not_exists_fig2c_extension_fig2dPerfectCorrWitness⟩

end BinaryRankSufficiencyNotNecessity

end CausalWitnessing

/-! ### 2. Distribution Generation and Communication Complexity -/

section CommunicationComplexity

universe u₁ u₂ u₃ u₄

/-- Coordinate-type family assigning `ULift X`, `ULift Y`, `ULift Z` to `ThreeCausalVar` across
arbitrary universes. -/
def threeVarType (X : Type u₁) (Y : Type u₂) (Z : Type u₃) :
    ThreeCausalVar → Type (max u₁ u₂ u₃)
  | .X => ULift.{max u₂ u₃, u₁} X
  | .Y => ULift.{max u₁ u₃, u₂} Y
  | .Z => ULift.{max u₁ u₂, u₃} Z

/-- Finite type instance for each coordinate of `threeVarType`. -/
instance {X : Type u₁} {Y : Type u₂} {Z : Type u₃} [Fintype X] [Fintype Y] [Fintype Z] :
    ∀ k : ThreeCausalVar, Fintype (threeVarType X Y Z k)
  | .X => inferInstanceAs (Fintype (ULift.{max u₂ u₃, u₁} X))
  | .Y => inferInstanceAs (Fintype (ULift.{max u₁ u₃, u₂} Y))
  | .Z => inferInstanceAs (Fintype (ULift.{max u₁ u₂, u₃} Z))

/-- Coordinate-type family for the combined common-cause and mediary model `fig1cDigraph`. -/
def fourMediatorType (X : Type u₁) (Y : Type u₂) (Z₁ : Type u₃) (Z₂ : Type u₄) :
    FourMediatorVar → Type (max u₁ u₂ u₃ u₄)
  | .X => ULift.{max u₂ u₃ u₄, u₁} X
  | .Y => ULift.{max u₁ u₃ u₄, u₂} Y
  | .Z₁ => ULift.{max u₁ u₂ u₄, u₃} Z₁
  | .Z₂ => ULift.{max u₁ u₂ u₃, u₄} Z₂

/-- Finite type instance for each coordinate of `fourMediatorType`. -/
instance {X : Type u₁} {Y : Type u₂} {Z₁ : Type u₃} {Z₂ : Type u₄}
    [Fintype X] [Fintype Y] [Fintype Z₁] [Fintype Z₂] :
    ∀ k : FourMediatorVar, Fintype (fourMediatorType X Y Z₁ Z₂ k)
  | .X => inferInstanceAs (Fintype (ULift.{max u₂ u₃ u₄, u₁} X))
  | .Y => inferInstanceAs (Fintype (ULift.{max u₁ u₃ u₄, u₂} Y))
  | .Z₁ => inferInstanceAs (Fintype (ULift.{max u₁ u₂ u₄, u₃} Z₁))
  | .Z₂ => inferInstanceAs (Fintype (ULift.{max u₁ u₂ u₃, u₄} Z₂))

/-- Matrix `P` is generated via shared randomness of cardinality `r` if there exists a Bayesian
network over the common-cause DAG `fig1aDigraph` with latent seed `Fin r` whose `(X, Y)` marginal
equals `P`. -/
def GeneratesViaSharedSeed {X Y : Type*} [Fintype X] [Fintype Y] (P : Matrix X Y ℝ) (r : ℕ) :
    Prop :=
  ∃ p : (∀ v, threeVarType X Y (Fin r) v) → ℝ,
    ProbabilityTheory.HasBayesianFactorization fig1aDigraph p ∧
      marginalMatrixTwo p .X .Y = P.submatrix ULift.down ULift.down

/-- Definitional equality unfolding `GeneratesViaSharedSeed`. -/
lemma generatesViaSharedSeed_def {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Matrix X Y ℝ) (r : ℕ) :
    GeneratesViaSharedSeed P r =
      (∃ p : (∀ v, threeVarType X Y (Fin r) v) → ℝ,
        ProbabilityTheory.HasBayesianFactorization fig1aDigraph p ∧
          marginalMatrixTwo p .X .Y = P.submatrix ULift.down ULift.down) := rfl

/-- Matrix `P` is generated via one-way communication of alphabet size `r` if there exists a
Bayesian network over the causal-mediary DAG `fig1bDigraph` with message `Fin r` whose `(X, Y)`
marginal equals `P`. -/
def GeneratesViaOneWayComm {X Y : Type*} [Fintype X] [Fintype Y] (P : Matrix X Y ℝ) (r : ℕ) :
    Prop :=
  ∃ p : (∀ v, threeVarType X Y (Fin r) v) → ℝ,
    ProbabilityTheory.HasBayesianFactorization fig1bDigraph p ∧
      marginalMatrixTwo p .X .Y = P.submatrix ULift.down ULift.down

/-- Definitional equality unfolding `GeneratesViaOneWayComm`. -/
lemma generatesViaOneWayComm_def {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Matrix X Y ℝ) (r : ℕ) :
    GeneratesViaOneWayComm P r =
      (∃ p : (∀ v, threeVarType X Y (Fin r) v) → ℝ,
        ProbabilityTheory.HasBayesianFactorization fig1bDigraph p ∧
          marginalMatrixTwo p .X .Y = P.submatrix ULift.down ULift.down) := rfl

/-- Randomized correlation complexity `R_corr(P) = log₂ min {r | GeneratesViaSharedSeed P r}`. -/
noncomputable def randomizedCorrelationComplexity {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Matrix X Y ℝ) : ℝ :=
  Real.logb 2 ((sInf {r : ℕ | GeneratesViaSharedSeed P r} : ℕ) : ℝ)

/-- Definitional equality unfolding `randomizedCorrelationComplexity`. -/
lemma randomizedCorrelationComplexity_def {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Matrix X Y ℝ) :
    randomizedCorrelationComplexity P =
      Real.logb 2 ((sInf {r : ℕ | GeneratesViaSharedSeed P r} : ℕ) : ℝ) := rfl

/-- Randomized one-way communication complexity `R_comm(P) = log₂ min {r | GeneratesViaOneWayComm
P r}`. -/
noncomputable def randomizedCommunicationComplexity {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Matrix X Y ℝ) : ℝ :=
  Real.logb 2 ((sInf {r : ℕ | GeneratesViaOneWayComm P r} : ℕ) : ℝ)

/-- Definitional equality unfolding `randomizedCommunicationComplexity`. -/
lemma randomizedCommunicationComplexity_def {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Matrix X Y ℝ) :
    randomizedCommunicationComplexity P =
      Real.logb 2 ((sInf {r : ℕ | GeneratesViaOneWayComm P r} : ℕ) : ℝ) := rfl

private lemma marginalMatrixTwo_bayesianJointDist_threeVarType {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] {D : Digraph ThreeCausalVar}
    (K : ∀ v : ThreeCausalVar, (∀ w : D.inNeighborSet v, threeVarType X Y Z w.1) →
      threeVarType X Y Z v → ℝ)
    (P : Matrix X Y ℝ)
    (hsum : ∀ a : X, ∀ b : Y, (∑ c : Z,
      ProbabilityTheory.bayesianJointDist D K
        (fun v ↦ match v with
          | .X => ULift.up a | .Y => ULift.up b | .Z => ULift.up c)) = P a b) :
    marginalMatrixTwo (ProbabilityTheory.bayesianJointDist D K) .X .Y =
      P.submatrix ULift.down ULift.down := by
  classical
  let e : (∀ v, threeVarType X Y Z v) ≃ X × Y × Z :=
    { toFun := fun w ↦ ((w .X).down, (w .Y).down, (w .Z).down)
      invFun := fun ⟨a, b, c⟩ v ↦ match v with
        | .X => ULift.up a | .Y => ULift.up b | .Z => ULift.up c
      left_inv := fun w ↦ funext fun v ↦ by cases v <;> rfl
      right_inv := fun ⟨a, b, c⟩ ↦ rfl }
  ext x y
  change marginalMatrixTwo (ProbabilityTheory.bayesianJointDist D K) .X .Y x y = P x.down y.down
  rw [marginalMatrixTwo_apply, sum_equiv_fintype e.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x.down]
  · rw [Finset.sum_eq_single y.down]
    · have hind : ∀ c : Z, Set.indicator {w : ∀ v, threeVarType X Y Z v | w .X = x ∧ w .Y = y}
          (ProbabilityTheory.bayesianJointDist D K) (e.symm (x.down, y.down, c)) =
          ProbabilityTheory.bayesianJointDist D K
            (fun v ↦ match v with
              | .X => ULift.up x.down | .Y => ULift.up y.down | .Z => ULift.up c) :=
        fun c ↦ Set.indicator_of_mem (show e.symm (x.down, y.down, c) ∈
          {w : ∀ v, threeVarType X Y Z v | w .X = x ∧ w .Y = y} from ⟨rfl, rfl⟩) _
      simp_rw [hind]
      exact hsum x.down y.down
    · intro b _ hby
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hnm : e.symm (x.down, b, c) ∉
          {w : ∀ v, threeVarType X Y Z v | w .X = x ∧ w .Y = y} :=
        fun ⟨_, h⟩ ↦ hby (congrArg ULift.down h)
      exact Set.indicator_of_notMem hnm _
    · simp
  · intro a _ hax
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    have hnm : e.symm (a, b, c) ∉
        {w : ∀ v, threeVarType X Y Z v | w .X = x ∧ w .Y = y} :=
      fun ⟨h, _⟩ ↦ hax (congrArg ULift.down h)
    exact Set.indicator_of_notMem hnm _
  · simp

/-- For any joint probability matrix `P`, `GeneratesViaSharedSeed P r` holds if and only if
`nonnegRank P ≤ r`. -/
theorem IsJointProbMatrix.generatesViaSharedSeed_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) (r : ℕ) :
    GeneratesViaSharedSeed P r ↔ nonnegRank P ≤ r := by
  classical
  constructor
  · rintro ⟨p, hfac, hp_eq⟩
    have hle := nonnegRank_fig1aDigraph_le hfac
    have heq : nonnegRank (marginalMatrixTwo p .X .Y) = nonnegRank P := by
      rw [hp_eq]
      exact nonnegRank_submatrix_equiv P Equiv.ulift Equiv.ulift
    rw [heq] at hle
    exact hle.trans_eq
      ((Fintype.card_congr (Equiv.ulift : threeVarType X Y (Fin r) .Z ≃ Fin r)).trans
        (Fintype.card_fin r))
  · intro hr
    obtain ⟨pZ, pX, pY, hpZ, hpX, hpY, hPeq⟩ := hP.nonnegRank_le_iff_hasCondIndepDecomp.mp hr
    let K : ∀ v : ThreeCausalVar,
        (∀ w : fig1aDigraph.inNeighborSet v, threeVarType X Y (Fin r) w.1) →
          threeVarType X Y (Fin r) v → ℝ :=
      fun v pa val ↦ match v with
        | .Z => pZ val.down
        | .X => pX (pa ⟨.Z, by simp⟩).down val.down
        | .Y => pY (pa ⟨.Z, by simp⟩).down val.down
    refine ⟨ProbabilityTheory.bayesianJointDist fig1aDigraph K, ⟨K, fun v pa ↦ ?_, rfl⟩,
      marginalMatrixTwo_bayesianJointDist_threeVarType K P fun a b ↦ ?_⟩
    · cases v with
      | Z => exact hpZ.comp_equiv Equiv.ulift
      | X => exact (hpX (pa ⟨.Z, by simp⟩).down).comp_equiv Equiv.ulift
      | Y => exact (hpY (pa ⟨.Z, by simp⟩).down).comp_equiv Equiv.ulift
    · have hterm : ∀ c : Fin r,
          ProbabilityTheory.bayesianJointDist fig1aDigraph K
            (fun v ↦ match v with
              | .X => ULift.up a | .Y => ULift.up b | .Z => ULift.up c) =
            pZ c * (pX c a * pY c b) := by
        intro c
        rw [ProbabilityTheory.bayesianJointDist_apply, prod_threeCausalVar]
        simp only [K]
        ring
      simp_rw [hterm]
      simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] using
        congrArg (fun M : Matrix X Y ℝ ↦ M a b) hPeq.symm

/-- For any joint probability matrix `P`, `GeneratesViaOneWayComm P r` holds if and only if
`nonnegRank P ≤ r`. -/
theorem IsJointProbMatrix.generatesViaOneWayComm_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) (r : ℕ) :
    GeneratesViaOneWayComm P r ↔ nonnegRank P ≤ r := by
  classical
  constructor
  · rintro ⟨p, hfac, hp_eq⟩
    have hle := nonnegRank_fig1bDigraph_le hfac
    have heq : nonnegRank (marginalMatrixTwo p .X .Y) = nonnegRank P := by
      rw [hp_eq]
      exact nonnegRank_submatrix_equiv P Equiv.ulift Equiv.ulift
    rw [heq] at hle
    exact hle.trans_eq
      ((Fintype.card_congr (Equiv.ulift : threeVarType X Y (Fin r) .Z ≃ Fin r)).trans
        (Fintype.card_fin r))
  · intro hr
    obtain ⟨pZ, pX, pY, hpZ, hpX, hpY, hPeq⟩ := hP.nonnegRank_le_iff_hasCondIndepDecomp.mp hr
    obtain ⟨z₀⟩ := hpZ.nonempty
    let pXMarg : X → ℝ := fun x ↦ ∑ z : Fin r, pZ z * pX z x
    have hpXMarg_nonneg : ∀ x, 0 ≤ pXMarg x := fun x ↦
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (hpZ.nonneg z) ((hpX z).nonneg x)
    have hpXMarg : ProbabilityTheory.IsProbDist pXMarg := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨hpXMarg_nonneg, ?_⟩
      dsimp only [pXMarg]
      rw [Finset.sum_comm]
      have hsum : (∑ z : Fin r, ∑ x : X, pZ z * pX z x) = ∑ z : Fin r, pZ z :=
        Finset.sum_congr rfl fun z _ ↦ by
          rw [← Finset.mul_sum, (hpX z).sum_eq_one, mul_one]
      rw [hsum, hpZ.sum_eq_one]
    let K : ∀ v : ThreeCausalVar,
        (∀ w : fig1bDigraph.inNeighborSet v, threeVarType X Y (Fin r) w.1) →
          threeVarType X Y (Fin r) v → ℝ :=
      fun v pa val ↦ match v with
        | .X => pXMarg val.down
        | .Z =>
          let x : X := (pa ⟨.X, by simp⟩).down
          if pXMarg x = 0 then (if val.down = z₀ then 1 else 0)
          else pZ val.down * pX val.down x / pXMarg x
        | .Y => pY (pa ⟨.Z, by simp⟩).down val.down
    refine ⟨ProbabilityTheory.bayesianJointDist fig1bDigraph K, ⟨K, fun v pa ↦ ?_, rfl⟩,
      marginalMatrixTwo_bayesianJointDist_threeVarType K P fun a b ↦ ?_⟩
    · cases v with
      | X => exact hpXMarg.comp_equiv Equiv.ulift
      | Z =>
        dsimp only [K]
        by_cases hx : pXMarg (pa ⟨.X, by simp⟩).down = 0
        · simp only [hx, ↓reduceIte]
          exact (ProbabilityTheory.isProbDist_ite_eq z₀).comp_equiv Equiv.ulift
        · have hx_pos : 0 < pXMarg (pa ⟨.X, by simp⟩).down :=
            lt_of_le_of_ne (hpXMarg_nonneg _) (Ne.symm hx)
          rw [ProbabilityTheory.isProbDist_iff]
          refine ⟨fun z ↦ ?_, ?_⟩
          · simp only [hx, ↓reduceIte]
            exact div_nonneg (mul_nonneg (hpZ.nonneg _) ((hpX _).nonneg _)) hx_pos.le
          · simp only [hx, ↓reduceIte]
            have hsum1 : (∑ z : threeVarType X Y (Fin r) .Z,
                pZ z.down * pX z.down (pa ⟨.X, by simp⟩).down /
                  pXMarg (pa ⟨.X, by simp⟩).down) =
                ∑ z : Fin r, pZ z * pX z (pa ⟨.X, by simp⟩).down /
                  pXMarg (pa ⟨.X, by simp⟩).down :=
              sum_equiv_fintype (Equiv.ulift.symm : Fin r ≃ threeVarType X Y (Fin r) .Z) _
            rw [hsum1, ← Finset.sum_div]
            exact div_self hx
      | Y => exact (hpY (pa ⟨.Z, by simp⟩).down).comp_equiv Equiv.ulift
    · have hterm : ∀ c : Fin r,
          ProbabilityTheory.bayesianJointDist fig1bDigraph K
            (fun v ↦ match v with
              | .X => ULift.up a | .Y => ULift.up b | .Z => ULift.up c) =
            pZ c * (pX c a * pY c b) := by
        intro c
        rw [ProbabilityTheory.bayesianJointDist_apply, prod_threeCausalVar]
        simp only [K]
        by_cases ha : pXMarg a = 0
        · have hzero : pZ c * pX c a = 0 := by
            have hle : pZ c * pX c a ≤ pXMarg a :=
              Finset.single_le_sum (fun z _ ↦ mul_nonneg (hpZ.nonneg z) ((hpX z).nonneg a))
                (Finset.mem_univ c)
            exact le_antisymm (hle.trans_eq ha) (mul_nonneg (hpZ.nonneg c) ((hpX c).nonneg a))
          rw [ha, zero_mul, zero_mul, ← mul_assoc, hzero, zero_mul]
        · simp only [ha, ↓reduceIte]
          field_simp [ha]
      simp_rw [hterm]
      simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] using
        congrArg (fun M : Matrix X Y ℝ ↦ M a b) hPeq.symm

/-- For any joint probability matrix `P`, `randomizedCorrelationComplexity P = Real.logb 2
(nonnegRank P)`. -/
theorem IsJointProbMatrix.randomizedCorrelationComplexity_eq_logb_nonnegRank
    {X Y : Type*} [Fintype X] [Fintype Y] {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) :
    randomizedCorrelationComplexity P = Real.logb 2 (nonnegRank P) := by
  have hs : sInf {r : ℕ | GeneratesViaSharedSeed P r} = nonnegRank P := by
    apply le_antisymm
    · exact Nat.sInf_le ((hP.generatesViaSharedSeed_iff (nonnegRank P)).mpr le_rfl)
    · exact le_csInf ⟨nonnegRank P, (hP.generatesViaSharedSeed_iff (nonnegRank P)).mpr le_rfl⟩
        fun r hr ↦ (hP.generatesViaSharedSeed_iff r).mp hr
  rw [randomizedCorrelationComplexity_def, hs]

/-- For any joint probability matrix `P`, `randomizedCommunicationComplexity P = Real.logb 2
(nonnegRank P)`. -/
theorem IsJointProbMatrix.randomizedCommunicationComplexity_eq_logb_nonnegRank
    {X Y : Type*} [Fintype X] [Fintype Y] {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) :
    randomizedCommunicationComplexity P = Real.logb 2 (nonnegRank P) := by
  have hs : sInf {r : ℕ | GeneratesViaOneWayComm P r} = nonnegRank P := by
    apply le_antisymm
    · exact Nat.sInf_le ((hP.generatesViaOneWayComm_iff (nonnegRank P)).mpr le_rfl)
    · exact le_csInf ⟨nonnegRank P, (hP.generatesViaOneWayComm_iff (nonnegRank P)).mpr le_rfl⟩
        fun r hr ↦ (hP.generatesViaOneWayComm_iff r).mp hr
  rw [randomizedCommunicationComplexity_def, hs]

/-- Randomized correlation complexity equals randomized one-way communication complexity. -/
theorem IsJointProbMatrix.randomizedCorrelationComplexity_eq_randomizedCommunicationComplexity
    {X Y : Type*} [Fintype X] [Fintype Y] {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) :
    randomizedCorrelationComplexity P = randomizedCommunicationComplexity P :=
  hP.randomizedCorrelationComplexity_eq_logb_nonnegRank.trans
    hP.randomizedCommunicationComplexity_eq_logb_nonnegRank.symm

/-- Trade-off bound in the combined seed-and-communication model `fig1cDigraph`: any realization
of `P` with seed `Z₁` and message `Z₂` satisfies `nonnegRank P ≤ |Z₁| * |Z₂|` and
`Real.logb 2 (nonnegRank P) ≤ Real.logb 2 (|Z₁| * |Z₂|)`. -/
theorem IsJointProbMatrix.nonnegRank_le_mul_card_of_fig1cDigraph
    {X Y Z₁ Z₂ : Type*} [Fintype X] [Fintype Y] [Fintype Z₁] [Fintype Z₂]
    {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P)
    (hgen : ∃ p : (∀ v, fourMediatorType X Y Z₁ Z₂ v) → ℝ,
      ProbabilityTheory.HasBayesianFactorization fig1cDigraph p ∧
        marginalMatrixTwo p .X .Y = P.submatrix ULift.down ULift.down) :
    nonnegRank P ≤ Fintype.card Z₁ * Fintype.card Z₂ ∧
      Real.logb 2 (nonnegRank P) ≤ Real.logb 2 ((Fintype.card Z₁ * Fintype.card Z₂ : ℕ)) := by
  rcases hgen with ⟨p, hfac, hp_eq⟩
  have hle := nonnegRank_fig1cDigraph_le hfac
  have heq : nonnegRank (marginalMatrixTwo p .X .Y) = nonnegRank P := by
    rw [hp_eq]
    exact nonnegRank_submatrix_equiv P Equiv.ulift Equiv.ulift
  rw [heq] at hle
  have hcard : Fintype.card (fourMediatorType X Y Z₁ Z₂ .Z₁) *
      Fintype.card (fourMediatorType X Y Z₁ Z₂ .Z₂) = Fintype.card Z₁ * Fintype.card Z₂ := by
    have h1 : Fintype.card (fourMediatorType X Y Z₁ Z₂ .Z₁) = Fintype.card Z₁ := by
      dsimp only [fourMediatorType]; exact Fintype.card_congr Equiv.ulift
    have h2 : Fintype.card (fourMediatorType X Y Z₁ Z₂ .Z₂) = Fintype.card Z₂ := by
      dsimp only [fourMediatorType]; exact Fintype.card_congr Equiv.ulift
    rw [h1, h2]
  rw [hcard] at hle
  refine ⟨hle, Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hP.pos_nonnegRank)
    (Nat.cast_le.mpr hle)⟩

end CommunicationComplexity

/-! ### 3. Quantum Common Causes and Positive Semidefinite Rank Lower Bounds -/

section QuantumCausality

/-- A family of complex matrices `M : X → Matrix H H ℂ` is a positive operator-valued measure
(POVM) if every effect `M x` is positive semidefinite and `∑ x, M x = 1`. -/
def IsPOVM {H X : Type*} [DecidableEq H] [Fintype X]
    (M : X → Matrix H H ℂ) : Prop :=
  (∀ x, (M x).PosSemidef) ∧ ∑ x, M x = 1

/-- Definitional equality unfolding `IsPOVM`. -/
lemma isPOVM_def {H X : Type*} [DecidableEq H] [Fintype X]
    (M : X → Matrix H H ℂ) :
    IsPOVM M = ((∀ x, (M x).PosSemidef) ∧ ∑ x, M x = 1) := rfl

/-- Characterization of `IsPOVM`. -/
@[simp, grind =]
lemma isPOVM_iff {H X : Type*} [DecidableEq H] [Fintype X]
    {M : X → Matrix H H ℂ} :
    IsPOVM M ↔ (∀ x, (M x).PosSemidef) ∧ ∑ x, M x = 1 := Iff.rfl

/-- Born-rule joint outcome matrix `P_{a, b} = Re tr(ρ (M_A(a) ⊗ M_B(b)))` for a bipartite
quantum state `ρ` on `Fin dA × Fin dB` and local POVMs `M_A`, `M_B`. -/
noncomputable def bornJointMatrix {dA dB : ℕ} {X Y : Type*}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (M_A : X → Matrix (Fin dA) (Fin dA) ℂ) (M_B : Y → Matrix (Fin dB) (Fin dB) ℂ) :
    Matrix X Y ℝ :=
  Matrix.of fun a b ↦ Complex.re (ρ * (M_A a ⊗ₖ M_B b)).trace

/-- Definitional equality unfolding `bornJointMatrix`. -/
lemma bornJointMatrix_def {dA dB : ℕ} {X Y : Type*}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (M_A : X → Matrix (Fin dA) (Fin dA) ℂ) (M_B : Y → Matrix (Fin dB) (Fin dB) ℂ) :
    bornJointMatrix ρ M_A M_B =
      Matrix.of fun a b ↦ Complex.re (ρ * (M_A a ⊗ₖ M_B b)).trace := rfl

/-- Entrywise evaluation of `bornJointMatrix`. -/
@[simp, grind =]
lemma bornJointMatrix_apply {dA dB : ℕ} {X Y : Type*}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (M_A : X → Matrix (Fin dA) (Fin dA) ℂ) (M_B : Y → Matrix (Fin dB) (Fin dB) ℂ)
    (a : X) (b : Y) :
    bornJointMatrix ρ M_A M_B a b = Complex.re (ρ * (M_A a ⊗ₖ M_B b)).trace := rfl

private lemma trace_mul_nonneg_of_posSemidef_complex {H : Type*} [Fintype H]
    {E F : Matrix H H ℂ} (hE : E.PosSemidef) (hF : F.PosSemidef) :
    0 ≤ (E * F).trace := by
  classical
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hE
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hF
  have htr : (Aᴴ * A * (Bᴴ * B)).trace = ((A * Bᴴ)ᴴ * (A * Bᴴ)).trace := by
    calc
      (Aᴴ * A * (Bᴴ * B)).trace = ((Aᴴ * A * Bᴴ) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * (Aᴴ * A * Bᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = ((A * Bᴴ)ᴴ * (A * Bᴴ)).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [htr]
  exact (Matrix.posSemidef_conjTranspose_mul_self (A * Bᴴ)).trace_nonneg

/-- Any bipartite density matrix `ρ` measured with local POVMs `M_A`, `M_B` produces a valid
joint probability matrix `bornJointMatrix ρ M_A M_B`. -/
theorem isJointProbMatrix_bornJointMatrix {dA dB : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {M_A : X → Matrix (Fin dA) (Fin dA) ℂ} {M_B : Y → Matrix (Fin dB) (Fin dB) ℂ}
    (hρ : Matrix.IsDensityMatrix ρ) (hMA : IsPOVM M_A) (hMB : IsPOVM M_B) :
    IsJointProbMatrix (bornJointMatrix ρ M_A M_B) := by
  rw [isJointProbMatrix_iff]
  refine ⟨fun a b ↦ ?_, ?_⟩
  · rw [bornJointMatrix_apply]
    have htr :=
      trace_mul_nonneg_of_posSemidef_complex hρ.posSemidef ((hMA.1 a).kronecker (hMB.1 b))
    exact (Complex.le_def.mp htr).1
  · have hsumK : (∑ a : X, ∑ b : Y, M_A a ⊗ₖ M_B b) = 1 := by
      have hfac : (∑ a : X, ∑ b : Y, M_A a ⊗ₖ M_B b) = (∑ a : X, M_A a) ⊗ₖ (∑ b : Y, M_B b) := by
        ext ⟨i, i'⟩ ⟨j, j'⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hfac, hMA.2, hMB.2, Matrix.one_kronecker_one]
    have htr_sum : (∑ a : X, ∑ b : Y, (ρ * (M_A a ⊗ₖ M_B b)).trace) = (1 : ℂ) := by
      simp_rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsumK, Matrix.mul_one, hρ.trace]
    simpa [Complex.re_sum, bornJointMatrix_apply] using congrArg Complex.re htr_sum

private lemma psdRank_bornJointMatrix_le_right_of_posSemidef {dA dB : ℕ} {X Y : Type*}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {M_A : X → Matrix (Fin dA) (Fin dA) ℂ} {M_B : Y → Matrix (Fin dB) (Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hMA : ∀ a, (M_A a).PosSemidef) (hMB : ∀ b, (M_B b).PosSemidef) :
    psdRank (bornJointMatrix ρ M_A M_B) ≤ dB := by
  refine psdRank_le_of_hasPsdFactorization ?_
  let E : X → Matrix (Fin dB) (Fin dB) ℂ := fun a ↦
    Matrix.of fun i' j' ↦ ∑ i : Fin dA, ∑ j : Fin dA, ρ (i, i') (j, j') * M_A a j i
  refine ⟨E, M_B, fun a ↦ ?_, hMB, fun a b ↦ ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i' j'
      simp only [E, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hρH : star (ρ (j, j') (i, i')) = ρ (i, i') (j, j') := by
        simpa [Matrix.conjTranspose_apply] using congrArg (fun M ↦ M (i, i') (j, j'))
          hρ.isHermitian.eq
      have hMAH : star (M_A a i j) = M_A a j i := by
        simpa [Matrix.conjTranspose_apply] using congrArg (fun M ↦ M j i) (hMA a).isHermitian.eq
      rw [hρH, hMAH, mul_comm]
    · obtain ⟨B₀, hB₀⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (hMA a)
      let C : Matrix (Fin dA) (Fin dA) ℂ := B₀.map star
      have hM_eq : ∀ i j : Fin dA, M_A a j i = ∑ k : Fin dA, star (C k i) * C k j := by
        intro i j
        have h := congrArg (fun M ↦ M j i) hB₀
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
        rw [h]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [C, mul_comm]
      have hquad : star x ⬝ᵥ E a *ᵥ x =
          ∑ k : Fin dA, star (fun p : Fin dA × Fin dB ↦ C k p.1 * x p.2) ⬝ᵥ
            ρ *ᵥ (fun p : Fin dA × Fin dB ↦ C k p.1 * x p.2) := by
        have hL : star x ⬝ᵥ E a *ᵥ x =
            ∑ i' : Fin dB, ∑ j' : Fin dB, ∑ i : Fin dA, ∑ j : Fin dA, ∑ k : Fin dA,
              star (x i') * (ρ (i, i') (j, j') * (star (C k i) * C k j)) * x j' := by
          simp only [dotProduct, Matrix.mulVec, E, Matrix.of_apply, Pi.star_apply, hM_eq]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        have hR : (∑ k : Fin dA, star (fun p : Fin dA × Fin dB ↦ C k p.1 * x p.2) ⬝ᵥ
              ρ *ᵥ (fun p : Fin dA × Fin dB ↦ C k p.1 * x p.2)) =
            ∑ k : Fin dA, ∑ i : Fin dA, ∑ i' : Fin dB, ∑ j : Fin dA, ∑ j' : Fin dB,
              star (x i') * (ρ (i, i') (j, j') * (star (C k i) * C k j)) * x j' := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, star_mul']
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ ↦ by ring
        rw [hL, hR]
        conv_lhs =>
          arg 2; ext i'; arg 2; ext j'; arg 2; ext i
          rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext i'; arg 2; ext j'
          rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext i'
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        conv_lhs =>
          arg 2; ext i'
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
        exact Finset.sum_comm
      rw [hquad]
      exact Finset.sum_nonneg fun k _ ↦ hρ.dotProduct_mulVec_nonneg _
  · have htr_eq : (E a * M_B b).trace = (ρ * (M_A a ⊗ₖ M_B b)).trace := by
      have hL : (E a * M_B b).trace =
          ∑ i' : Fin dB, ∑ j' : Fin dB, ∑ i : Fin dA, ∑ j : Fin dA,
            ρ (i, i') (j, j') * M_A a j i * M_B b j' i' := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
      have hR : (ρ * (M_A a ⊗ₖ M_B b)).trace =
          ∑ i : Fin dA, ∑ i' : Fin dB, ∑ j : Fin dA, ∑ j' : Fin dB,
            ρ (i, i') (j, j') * M_A a j i * M_B b j' i' := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.kroneckerMap_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
      rw [hL, hR]
      conv_lhs =>
        arg 2; ext i'
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      exact Finset.sum_comm
    have htr_nonneg := trace_mul_nonneg_of_posSemidef_complex hρ ((hMA a).kronecker (hMB b))
    rw [htr_eq, bornJointMatrix_apply]
    exact Complex.ext rfl (Complex.le_def.mp htr_nonneg).2.symm

/-- Local Hilbert space dimension lower bound via positive semidefinite rank: any quantum
realization of `P = bornJointMatrix ρ M_A M_B` with local dimensions `dA, dB` satisfies
`psdRank P ≤ min dA dB`. -/
theorem psdRank_bornJointMatrix_le_min {dA dB : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {M_A : X → Matrix (Fin dA) (Fin dA) ℂ} {M_B : Y → Matrix (Fin dB) (Fin dB) ℂ}
    (hρ : Matrix.IsDensityMatrix ρ) (hMA : IsPOVM M_A) (hMB : IsPOVM M_B) :
    psdRank (bornJointMatrix ρ M_A M_B) ≤ min dA dB := by
  have hB : psdRank (bornJointMatrix ρ M_A M_B) ≤ dB :=
    psdRank_bornJointMatrix_le_right_of_posSemidef hρ.posSemidef hMA.1 hMB.1
  have hA : psdRank (bornJointMatrix ρ M_A M_B) ≤ dA := by
    let ρswap : Matrix (Fin dB × Fin dA) (Fin dB × Fin dA) ℂ := ρ.submatrix Prod.swap Prod.swap
    have hswap : (bornJointMatrix ρ M_A M_B)ᵀ = bornJointMatrix ρswap M_B M_A := by
      ext b a
      simp only [Matrix.transpose_apply, bornJointMatrix_apply, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fintype.sum_prod_type, ρswap, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Prod.swap_prod_mk]
      rw [Complex.re_sum, Complex.re_sum]
      simp_rw [Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring_nf
    rw [← psdRank_transpose, hswap]
    exact psdRank_bornJointMatrix_le_right_of_posSemidef (hρ.posSemidef.submatrix Prod.swap)
      hMB.1 hMA.1
  exact le_min hA hB

/-- Equal-dimension specialization: if `ρ` acts on `Fin d × Fin d`, then
`psdRank (bornJointMatrix ρ M_A M_B) ≤ d`. -/
theorem psdRank_bornJointMatrix_le {d : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {M_A : X → Matrix (Fin d) (Fin d) ℂ} {M_B : Y → Matrix (Fin d) (Fin d) ℂ}
    (hρ : Matrix.IsDensityMatrix ρ) (hMA : IsPOVM M_A) (hMB : IsPOVM M_B) :
    psdRank (bornJointMatrix ρ M_A M_B) ≤ d :=
  (psdRank_bornJointMatrix_le_min hρ hMA hMB).trans (min_le_left d d)

/-- Witnessing quantum impossibility below `psdRank`: if `d < psdRank P`, then no local
`d`-dimensional bipartite quantum state and local POVMs can realize `P`. -/
theorem not_exists_quantum_of_dim_lt_psdRank {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Matrix X Y ℝ) {d : ℕ} (hlt : d < psdRank P) :
    ¬ ∃ (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
        (M_A : X → Matrix (Fin d) (Fin d) ℂ) (M_B : Y → Matrix (Fin d) (Fin d) ℂ),
      Matrix.IsDensityMatrix ρ ∧ IsPOVM M_A ∧ IsPOVM M_B ∧ bornJointMatrix ρ M_A M_B = P := by
  rintro ⟨ρ, M_A, M_B, hρ, hMA, hMB, rfl⟩
  exact (not_le_of_gt hlt) (psdRank_bornJointMatrix_le hρ hMA hMB)

private noncomputable def trineVecA : Fin 3 → Fin 2 → ℂ
  | 0, 0 => 2
  | 0, 1 => 0
  | 1, 0 => -1
  | 1, 1 => Complex.ofReal (Real.sqrt 3)
  | 2, 0 => -1
  | 2, 1 => -Complex.ofReal (Real.sqrt 3)

private noncomputable def trineVecB : Fin 3 → Fin 2 → ℂ
  | 0, 0 => 0
  | 0, 1 => 2
  | 1, 0 => -Complex.ofReal (Real.sqrt 3)
  | 1, 1 => -1
  | 2, 0 => Complex.ofReal (Real.sqrt 3)
  | 2, 1 => -1

private lemma trineVecA_star (a : Fin 3) : star (trineVecA a) = trineVecA a := by
  ext i; fin_cases a <;> fin_cases i <;> simp [trineVecA]

private lemma trineVecB_star (b : Fin 3) : star (trineVecB b) = trineVecB b := by
  ext i; fin_cases b <;> fin_cases i <;> simp [trineVecB]

private def bellStateVec : Fin 2 × Fin 2 → ℂ
  | (0, 0) => 1
  | (1, 1) => 1
  | _ => 0

private lemma bellStateVec_star : star bellStateVec = bellStateVec := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [bellStateVec]

/-- Explicit $2$-qubit realization of `tableOneDist`: the maximally entangled state
`(|00⟩ + |11⟩)/√2` paired with planar trine POVMs realizes `tableOneDist` in local dimension `2`. -/
theorem exists_qubit_bornJointMatrix_eq_tableOneDist :
    ∃ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (M_A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (M_B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.IsDensityMatrix ρ ∧ IsPOVM M_A ∧ IsPOVM M_B ∧
        bornJointMatrix ρ M_A M_B = tableOneDist := by
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (1 / 2 : ℂ) • Matrix.vecMulVec bellStateVec bellStateVec
  let M_A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a ↦
    (1 / 6 : ℂ) • Matrix.vecMulVec (trineVecA a) (trineVecA a)
  let M_B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun b ↦
    (1 / 6 : ℂ) • Matrix.vecMulVec (trineVecB b) (trineVecB b)
  have hsq : (Complex.ofReal (Real.sqrt 3)) ^ 2 = (3 : ℂ) := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by rw [Complex.le_def]; constructor <;> norm_num
  have hsixth : (0 : ℂ) ≤ 1 / 6 := by rw [Complex.le_def]; constructor <;> norm_num
  refine ⟨ρ, M_A, M_B, Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩,
    ⟨fun a ↦ ?_, ?_⟩, ⟨fun b ↦ ?_, ?_⟩, ?_⟩
  · refine Matrix.PosSemidef.smul ?_ hhalf
    simpa [bellStateVec_star] using Matrix.posSemidef_vecMulVec_self_star bellStateVec
  · simp [ρ, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.vecMulVec_apply, bellStateVec]
    norm_num
  · refine Matrix.PosSemidef.smul ?_ hsixth
    simpa [trineVecA_star a] using Matrix.posSemidef_vecMulVec_self_star (trineVecA a)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M_A, Fin.sum_univ_three, trineVecA, Matrix.smul_apply, Matrix.vecMulVec_apply] <;>
      ring_nf; norm_num [hsq]
  · refine Matrix.PosSemidef.smul ?_ hsixth
    simpa [trineVecB_star b] using Matrix.posSemidef_vecMulVec_self_star (trineVecB b)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M_B, Fin.sum_univ_three, trineVecB, Matrix.smul_apply, Matrix.vecMulVec_apply] <;>
      ring_nf; norm_num [hsq]
  · ext a b
    have htr : (ρ * (M_A a ⊗ₖ M_B b)).trace =
        (1 / 72 : ℂ) * (∑ i : Fin 2, trineVecA a i * trineVecB b i) ^ 2 := by
      simp only [ρ, M_A, M_B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
        Fin.sum_univ_two, bellStateVec]
      ring
    have hdot : (1 / 72 : ℂ) * (∑ i : Fin 2, trineVecA a i * trineVecB b i) ^ 2 =
        (tableOneDist a b : ℂ) := by
      fin_cases a <;> fin_cases b <;>
        simp [trineVecA, trineVecB, tableOneDist_apply, Fin.sum_univ_two] <;>
        ring_nf <;> norm_num [hsq]
    rw [bornJointMatrix_apply, htr, hdot, Complex.ofReal_re]

/-- Quantum vs classical common-cause resource separation on `tableOneDist`: it is realizable by
a $2$-dimensional quantum common cause, yet admits no classical common-cause realization with a
$2$-valued latent variable (`psdRank = 2 < 3 = nonnegRank`). -/
theorem quantum_classical_separation_tableOneDist :
    (∃ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
        (M_A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (M_B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.IsDensityMatrix ρ ∧ IsPOVM M_A ∧ IsPOVM M_B ∧
        bornJointMatrix ρ M_A M_B = tableOneDist) ∧
      (¬ ∃ p : (∀ v, alphaTableOne v) → ℝ,
        ProbabilityTheory.HasBayesianFactorization fig2aDigraph p ∧
          marginalMatrixTwo p .X .Y = tableOneDist) ∧
      psdRank tableOneDist < nonnegRank tableOneDist :=
  ⟨exists_qubit_bornJointMatrix_eq_tableOneDist, not_exists_fig2a_tableOneDist,
    psdRank_tableOneDist_lt_nonnegRank⟩

end QuantumCausality

end Papers.arxiv_2109_05656
