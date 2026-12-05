module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov and S. S. Xudayarov,
   "Quadratic non-stochastic operators: Examples of splitted chaos", arXiv:2106.15958 (v1),
   https://arxiv.org/abs/2106.15958. Original paper copyright (c) 2021 U. A. Rozikov and
   S. S. Xudayarov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Convex.StdSimplex

/-!
# Simplex-Preserving Quadratic Non-Stochastic Operators

This module formalizes Sections 1 and 2 of U. A. Rozikov and S. S. Xudayarov,
*Quadratic non-stochastic operators: Examples of splitted chaos* (`arXiv:2106.15958v1`).

We define the canonical standard simplex subset `simplexSet m` in `Fin m → ℝ` as the
weight-vector image of `Convexity.StdSimplex ℝ (Fin m)` along with its canonical homeomorphism
`simplexSetHomeomorphStdSimplex m`. We then formalize time-evolution operators,
square-matrix Markov processes, cubic-matrix quadratic stochastic processes of type
$(\sigma \mid \mu)$, discrete-time quadratic operators `quadOp` and cubic symmetrization
`symmetrizeCubic`, the induced continuous self-map `quadStdSimplexMap` on
`Convexity.StdSimplex ℝ (Fin m)`, the sufficient and necessary coefficient conditions for
simplex preservation, the $m = 2$ characterization and $m \ge 3$ insufficiency counterexample
family `remarkOneCubic`, quadratic non-stochastic operators
(`IsQuadNonStochasticOp`), Volterra quadratic non-stochastic operators
(`IsVolterraQnSO`) and their non-existence, and concrete intended-domain witnesses for
$m = 2$ and $m = 3$.

All declarations in this module live in `namespace Papers.arxiv_2106_15958`.

## Main declarations

- **Standard simplex carrier & homeomorphism**:
  `simplexSet`, `simplexSet_def`, `mem_simplexSet_iff`,
  `nonneg_of_mem_simplexSet`, `le_one_of_mem_simplexSet`,
  `sum_eq_one_of_mem_simplexSet`, `single_mem_simplexSet`,
  `convex_simplexSet`, `isClosed_simplexSet`, `isCompact_simplexSet`,
  `nonempty_simplexSet`, `simplexSetHomeomorphStdSimplex`,
  `simplexSetHomeomorphStdSimplex_def`,
  `simplexSetHomeomorphStdSimplex_apply_weights`,
  `simplexSetHomeomorphStdSimplex_symm_apply`.
- **Section 1 — Evolution operators, Markov processes, and quadratic operators**:
  `IsTimeEvolutionOp`, `isTimeEvolutionOp_of_equiv`,
  `iterate_sub_comp_eq`, `IsRowStochasticMatrix`,
  `isRowStochasticMatrix_one`, `isRowStochasticMatrix_mul`,
  `markovStep`, `markovStep_one`,
  `mapsTo_markovStep_simplexSet`, `markovStep_mul`,
  `IsSquareMarkovProcess`,
  `IsSquareMarkovProcess.mapsTo_markovStep_simplexSet`,
  `IsSquareMarkovProcess.markovStep_eq`, `IsThreeStochastic`,
  `IsCubicMarkovProcessOfType`,
  `IsCubicMarkovProcessOfType.mapsTo_quadOp_simplexSet`,
  `quadOp`, `continuous_quadOp`, `quadOp_single`,
  `mapsTo_quadOp_simplexSet_of_isThreeStochastic`, `IsSymmetricCubic`,
  `symmetrizeCubic`, `isSymmetricCubic_symmetrizeCubic`,
  `quadOp_symmetrizeCubic`.
- **Section 2 — Simplex preservation, QnSOs, and Volterra non-existence**:
  `quadStdSimplexMap`, `continuous_quadStdSimplexMap`,
  `weights_quadStdSimplexMap`, `isTopologicalConjugacy_quadStdSimplexMap`,
  `isTopologicallyConjugate_quadStdSimplexMap`,
  `quad_nonneg_iff`, `quad_mem_Icc_zero_one_iff`,
  `mapsTo_quadOp_simplexSet_of_sufficient_ne`,
  `mapsTo_quadOp_simplexSet_of_sufficient`,
  `necessary_of_mapsTo_quadOp_simplexSet`,
  `mapsTo_quadOp_simplexSet_two_iff`,
  `remarkOneCubic`, `isSymmetricCubic_remarkOneCubic`,
  `necessary_conditions_remarkOneCubic`, `not_mapsTo_quadOp_remarkOneCubic`,
  `exists_not_mapsTo_quadOp_of_necessary`,
  `IsQuadNonStochasticOp`, `IsVolterraCubic`, `IsVolterraQnSO`,
  `IsVolterraCubic.diag_eq_one`, `IsVolterraCubic.offDiag_sum_eq_one`,
  `isThreeStochastic_of_isVolterraCubic_of_sufficient`,
  `not_isVolterraQnSO_of_sufficient`,
  `isThreeStochastic_of_isVolterraCubic_of_mapsTo`, `not_isVolterraQnSO`,
  `qnsoWitnessTwo`, `qnsoWitnessTwo_spec`,
  `qnsoWitnessThree`, `qnsoWitnessThree_spec`.

## Source correspondence

- `RX-nsQSO.tex`, Section 1:
  - Eq. `\label{F}` (lines 233–250): `IsTimeEvolutionOp`,
    `isTimeEvolutionOp_of_equiv`, `iterate_sub_comp_eq`.
  - Example 1 & Eq. `\label{KC0}` (lines 254–270): `IsRowStochasticMatrix`,
    `isRowStochasticMatrix_one`, `isRowStochasticMatrix_mul`,
    `markovStep`, `markovStep_one`, `mapsTo_markovStep_simplexSet`,
    `markovStep_mul`, `IsSquareMarkovProcess`,
    `IsSquareMarkovProcess.mapsTo_markovStep_simplexSet`,
    `IsSquareMarkovProcess.markovStep_eq`.
  - Example 2 & Eqs. `\label{KC}`, `\label{Pi}` (lines 272–298): `IsThreeStochastic`,
    `IsCubicMarkovProcessOfType`,
    `IsCubicMarkovProcessOfType.mapsTo_quadOp_simplexSet`,
    `mapsTo_quadOp_simplexSet_of_isThreeStochastic`.
  - Example 3 & Eq. `\label{kv}` (lines 302–316): `quadOp`, `continuous_quadOp`,
    `quadOp_single`, `IsSymmetricCubic`, `symmetrizeCubic`,
    `isSymmetricCubic_symmetrizeCubic`, `quadOp_symmetrizeCubic`.
- `RX-nsQSO.tex`, Section 2:
  - Theorem 1 (`\label{tq1}`, Eqs. `\label{alpha}`, lines 326–407):
    `mapsTo_quadOp_simplexSet_of_sufficient`,
    `mapsTo_quadOp_simplexSet_of_sufficient_ne`,
    `necessary_of_mapsTo_quadOp_simplexSet`,
    `quad_nonneg_iff`, `quad_mem_Icc_zero_one_iff`.
  - Remark 1 (lines 351–367): `mapsTo_quadOp_simplexSet_two_iff`,
    `remarkOneCubic`, `isSymmetricCubic_remarkOneCubic`,
    `necessary_conditions_remarkOneCubic`,
    `not_mapsTo_quadOp_remarkOneCubic`,
    `exists_not_mapsTo_quadOp_of_necessary`.
  - Definitions 1 & 2 (lines 409–415): `IsQuadNonStochasticOp`,
    `IsVolterraCubic`, `IsVolterraQnSO`.
  - Theorem 2 (lines 417–427): `IsVolterraCubic.diag_eq_one`,
    `IsVolterraCubic.offDiag_sum_eq_one`,
    `isThreeStochastic_of_isVolterraCubic_of_sufficient`,
    `not_isVolterraQnSO_of_sufficient`,
    `isThreeStochastic_of_isVolterraCubic_of_mapsTo`, `not_isVolterraQnSO`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Set

namespace Papers.arxiv_2106_15958

open Dynamics

/-! ### Standard simplex carrier and canonical homeomorphism -/

section SimplexCarrier

/-- The standard $(m - 1)$-simplex
$S^{m-1} = \{x \in \mathbb{R}^m \mid x_i \ge 0,\; \sum_i x_i = 1\}$, defined canonically as the
range of weight vectors of `Convexity.StdSimplex ℝ (Fin m)`. -/
def simplexSet (m : ℕ) : Set (Fin m → ℝ) :=
  Set.range fun s : Convexity.StdSimplex ℝ (Fin m) ↦ (s.weights : Fin m → ℝ)

/-- Definitional unfolding of `simplexSet`. -/
theorem simplexSet_def (m : ℕ) :
    simplexSet m = Set.range fun s : Convexity.StdSimplex ℝ (Fin m) ↦ (s.weights : Fin m → ℝ) :=
  rfl
/-- Coordinate characterization of membership in `simplexSet m`:
nonnegativity of all
coordinates together with unit total sum. -/
@[simp, grind =]
theorem mem_simplexSet_iff {m : ℕ} {x : Fin m → ℝ} :
    x ∈ simplexSet m ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Every coordinate of a point in `simplexSet m` is nonnegative. -/
theorem nonneg_of_mem_simplexSet {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ simplexSet m) (i : Fin m) :
    0 ≤ x i :=
  (mem_simplexSet_iff.mp hx).1 i

/-- The coordinates of any point in `simplexSet m` sum to `1`. -/
theorem sum_eq_one_of_mem_simplexSet {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ simplexSet m) :
    ∑ i, x i = 1 :=
  (mem_simplexSet_iff.mp hx).2

/-- Every coordinate of a point in `simplexSet m` is at most `1`. -/
theorem le_one_of_mem_simplexSet {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ simplexSet m) (i : Fin m) :
    x i ≤ 1 := by
  rw [← sum_eq_one_of_mem_simplexSet hx]
  exact Finset.single_le_sum (fun j _ ↦ nonneg_of_mem_simplexSet hx j) (Finset.mem_univ i)

/-- Every standard basis vertex $e_i = \mathrm{Pi.single}\; i\; 1$ belongs to `simplexSet m`. -/
theorem single_mem_simplexSet {m : ℕ} (i : Fin m) : Pi.single i (1 : ℝ) ∈ simplexSet m := by
  rw [mem_simplexSet_iff]
  refine ⟨fun j ↦ ?_, by simp⟩
  rcases eq_or_ne j i with rfl | hj <;> simp [*]

/-- The standard simplex `simplexSet m` is convex over `ℝ`. -/
theorem convex_simplexSet (m : ℕ) : Convex ℝ (simplexSet m) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin m)

/-- The standard simplex `simplexSet m` is closed in `Fin m → ℝ`. -/
theorem isClosed_simplexSet (m : ℕ) : IsClosed (simplexSet m) :=
  (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin m)).isClosed_range

/-- The standard simplex `simplexSet m` is compact in `Fin m → ℝ`. -/
theorem isCompact_simplexSet (m : ℕ) : IsCompact (simplexSet m) :=
  isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous

/-- For $m \ge 1$, the standard simplex `simplexSet m` is nonempty. -/
theorem nonempty_simplexSet {m : ℕ} (hm : 1 ≤ m) : (simplexSet m).Nonempty :=
  ⟨Pi.single ⟨0, hm⟩ 1, single_mem_simplexSet ⟨0, hm⟩⟩

/-- Canonical homeomorphism between the subspace `↥(simplexSet m)` of `Fin m → ℝ` and
`Convexity.StdSimplex ℝ (Fin m)`. -/
noncomputable def simplexSetHomeomorphStdSimplex (m : ℕ) :
    ↥(simplexSet m) ≃ₜ Convexity.StdSimplex ℝ (Fin m) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).toHomeomorph.symm

/-- Definitional unfolding of `simplexSetHomeomorphStdSimplex`. -/
theorem simplexSetHomeomorphStdSimplex_def (m : ℕ) :
    simplexSetHomeomorphStdSimplex m =
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).toHomeomorph.symm :=
  rfl
/-- Weight-vector evaluation of `simplexSetHomeomorphStdSimplex m` recovers the underlying
coordinate vector in `Fin m → ℝ`. -/
@[simp]
theorem simplexSetHomeomorphStdSimplex_apply_weights {m : ℕ} (x : ↥(simplexSet m)) :
    (⇑(simplexSetHomeomorphStdSimplex m x).weights : Fin m → ℝ) = (x : Fin m → ℝ) := by
  have h :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).toHomeomorph.apply_symm_apply x
  exact congrArg Subtype.val h

/-- Inverse evaluation of `simplexSetHomeomorphStdSimplex m` sends a `StdSimplex` point `s` to its
weight vector in `↥(simplexSet m)`. -/
@[simp]
theorem simplexSetHomeomorphStdSimplex_symm_apply {m : ℕ} (s : Convexity.StdSimplex ℝ (Fin m)) :
    (simplexSetHomeomorphStdSimplex m).symm s = ⟨⇑s.weights, ⟨s, rfl⟩⟩ :=
  rfl

end SimplexCarrier

/-! ### Section 1: Evolution operators, Markov processes, and quadratic operators -/

section SectionOne

/-- A two-parameter family $F : T \to T \to X \to X$ is a deterministic reversible time-evolution
operator if $F_{u,t}(F_{t,s}(x)) = F_{u,s}(x)$ holds for all $u, t, s \in T$ and $x \in X$. -/
def IsTimeEvolutionOp {T X : Type*} (F : T → T → X → X) : Prop :=
  ∀ u t s : T, ∀ x : X, F u t (F t s x) = F u s x

/-- Definitional unfolding of `IsTimeEvolutionOp`. -/
theorem isTimeEvolutionOp_def {T X : Type*} (F : T → T → X → X) :
    IsTimeEvolutionOp F = (∀ u t s : T, ∀ x : X, F u t (F t s x) = F u s x) :=
  rfl
/-- Logical characterization of `IsTimeEvolutionOp`. -/
@[simp, grind =]
theorem isTimeEvolutionOp_iff {T X : Type*} {F : T → T → X → X} :
    IsTimeEvolutionOp F ↔ ∀ u t s : T, ∀ x : X, F u t (F t s x) = F u s x :=
  Iff.rfl
/-- Any time-indexed family of bijections $g_t : X \simeq X$ induces a reversible time-evolution
operator via $F_{t,s}(x) = g_t(g_s^{-1}(x))$. -/
theorem isTimeEvolutionOp_of_equiv {T X : Type*} (g : T → X ≃ X) :
    IsTimeEvolutionOp (fun t s x ↦ g t ((g s).symm x)) := by
  intro u t s x
  simp

/-- Forward discrete-time iterates $F_{n,k}(x) = f^{[n - k]}(x)$ satisfy the evolution-operator
composition identity $f^{[u - t]}(f^{[t - s]}(x)) = f^{[u - s]}(x)$ whenever $s \le t \le u$. -/
theorem iterate_sub_comp_eq {X : Type*} (f : X → X) {u t s : ℕ}
    (hst : s ≤ t) (htu : t ≤ u) (x : X) :
    f^[u - t] (f^[t - s] x) = f^[u - s] x := by
  rw [← Function.iterate_add_apply, Nat.sub_add_sub_cancel htu hst]

/-- A real $m \times m$ matrix $U$ is row-stochastic if all its entries are nonnegative and each
row sums to `1`. -/
def IsRowStochasticMatrix {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i k, 0 ≤ U i k) ∧ ∀ i, ∑ k, U i k = 1

/-- Definitional unfolding of `IsRowStochasticMatrix`. -/
theorem isRowStochasticMatrix_def {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    IsRowStochasticMatrix U = ((∀ i k, 0 ≤ U i k) ∧ ∀ i, ∑ k, U i k = 1) :=
  rfl
/-- Logical characterization of `IsRowStochasticMatrix`. -/
@[simp, grind =]
theorem isRowStochasticMatrix_iff {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} :
    IsRowStochasticMatrix U ↔ (∀ i k, 0 ≤ U i k) ∧ ∀ i, ∑ k, U i k = 1 :=
  Iff.rfl
/-- The identity $m \times m$ matrix is row-stochastic. -/
theorem isRowStochasticMatrix_one (m : ℕ) :
    IsRowStochasticMatrix (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine ⟨fun i k ↦ ?_, fun i ↦ by simp [Matrix.one_apply]⟩
  rcases eq_or_ne i k with rfl | hik <;> simp [*]

/-- The product of two row-stochastic $m \times m$ matrices is row-stochastic. -/
theorem isRowStochasticMatrix_mul {m : ℕ} {U W : Matrix (Fin m) (Fin m) ℝ}
    (hU : IsRowStochasticMatrix U) (hW : IsRowStochasticMatrix W) :
    IsRowStochasticMatrix (U * W) := by
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hU.1 i j) (hW.1 j k)
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hW.2, mul_one]
    exact hU.2 i

/-- Linear Markov state-transition step $x'_k = \sum_{i=1}^m U_{ik} x_i$ associated with a
transition matrix $U$. -/
def markovStep {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ ∑ i, U i k * x i

/-- Definitional unfolding of `markovStep`. -/
theorem markovStep_def {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    markovStep U x = fun k ↦ ∑ i, U i k * x i :=
  rfl
/-- Coordinatewise evaluation of `markovStep`. -/
@[simp, grind =]
theorem markovStep_apply {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) (k : Fin m) :
    markovStep U x k = ∑ i, U i k * x i :=
  rfl
/-- `markovStep` at the identity matrix is the identity on `Fin m → ℝ`. -/
@[simp]
theorem markovStep_one {m : ℕ} (x : Fin m → ℝ) :
    markovStep (1 : Matrix (Fin m) (Fin m) ℝ) x = x := by
  ext k
  simp [Matrix.one_apply]

/-- Matrix multiplication of transition matrices corresponds to sequential application of
`markovStep`:
$\mathrm{markovStep}(U W, x) = \mathrm{markovStep}(W, \mathrm{markovStep}(U, x))$. -/
theorem markovStep_mul {m : ℕ} (U W : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    markovStep (U * W) x = markovStep W (markovStep U x) := by
  ext k
  simp only [markovStep_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A row-stochastic matrix $U$ preserves `simplexSet m` under
`markovStep`. -/
theorem mapsTo_markovStep_simplexSet {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : IsRowStochasticMatrix U) :
    Set.MapsTo (markovStep U) (simplexSet m) (simplexSet m) := by
  intro x hx
  rw [mem_simplexSet_iff] at hx ⊢
  refine ⟨fun k ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hU.1 i k) (hx.1 i), ?_⟩
  simp_rw [markovStep_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hU.2, one_mul]
  exact hx.2

/-- Kolmogorov--Chapman Markov-process predicate for a two-parameter family of $m \times m$
row-stochastic transition matrices $\mathcal{U}^{[s,t]}$ on $0 \le s < t$. -/
def IsSquareMarkovProcess {m : ℕ} (U : ℝ → ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ s t, 0 ≤ s → s < t → IsRowStochasticMatrix (U s t)) ∧
    ∀ s τ t, 0 ≤ s → s < τ → τ < t → U s t = U s τ * U τ t

/-- Definitional unfolding of `IsSquareMarkovProcess`. -/
theorem isSquareMarkovProcess_def {m : ℕ} (U : ℝ → ℝ → Matrix (Fin m) (Fin m) ℝ) :
    IsSquareMarkovProcess U =
      ((∀ s t, 0 ≤ s → s < t → IsRowStochasticMatrix (U s t)) ∧
        ∀ s τ t, 0 ≤ s → s < τ → τ < t → U s t = U s τ * U τ t) :=
  rfl
/-- Logical characterization of `IsSquareMarkovProcess`. -/
@[simp, grind =]
theorem isSquareMarkovProcess_iff {m : ℕ} {U : ℝ → ℝ → Matrix (Fin m) (Fin m) ℝ} :
    IsSquareMarkovProcess U ↔
      (∀ s t, 0 ≤ s → s < t → IsRowStochasticMatrix (U s t)) ∧
        ∀ s τ t, 0 ≤ s → s < τ → τ < t → U s t = U s τ * U τ t :=
  Iff.rfl
/-- For a square-matrix Markov process $U$, each transition step $U^{[s,t]}$ ($0 \le s < t$) maps
`simplexSet m` into itself. -/
theorem IsSquareMarkovProcess.mapsTo_markovStep_simplexSet {m : ℕ}
    {U : ℝ → ℝ → Matrix (Fin m) (Fin m) ℝ} (hU : IsSquareMarkovProcess U)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Set.MapsTo (markovStep (U s t)) (simplexSet m) (simplexSet m) :=
  Papers.arxiv_2106_15958.mapsTo_markovStep_simplexSet (hU.1 s t hs hst)

/-- State-distribution propagation along $0 \le s < \tau < t$ for a square-matrix Markov process. -/
theorem IsSquareMarkovProcess.markovStep_eq {m : ℕ}
    {U : ℝ → ℝ → Matrix (Fin m) (Fin m) ℝ} (hU : IsSquareMarkovProcess U)
    {s τ t : ℝ} (hs : 0 ≤ s) (hsτ : s < τ) (hτt : τ < t) (x : Fin m → ℝ) :
    markovStep (U s t) x = markovStep (U τ t) (markovStep (U s τ) x) := by
  rw [hU.2 s τ t hs hsτ hτt, markovStep_mul]

/-- A cubic matrix $P = (P_{ij,k})_{i,j,k=1}^m$ is $3$-stochastic if $P_{ij,k} \ge 0$ for all
$i, j, k$ and $\sum_{k=1}^m P_{ij,k} = 1$ for all $i, j$. -/
def IsThreeStochastic {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) : Prop :=
  (∀ i j k, 0 ≤ P i j k) ∧ ∀ i j, ∑ k, P i j k = 1

/-- Definitional unfolding of `IsThreeStochastic`. -/
theorem isThreeStochastic_def {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) :
    IsThreeStochastic P = ((∀ i j k, 0 ≤ P i j k) ∧ ∀ i j, ∑ k, P i j k = 1) :=
  rfl
/-- Logical characterization of `IsThreeStochastic`. -/
@[simp, grind =]
theorem isThreeStochastic_iff {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ} :
    IsThreeStochastic P ↔ (∀ i j k, 0 ≤ P i j k) ∧ ∀ i j, ∑ k, P i j k = 1 :=
  Iff.rfl
/-- General cubic-matrix Markov process (quadratic stochastic process) of type $(\sigma \mid \mu)$:
each $\mathcal{M}^{[s,t]}$ ($0 \le s < t$) satisfies stochasticity notion $\sigma$ and obeys the
cubic Kolmogorov--Chapman equation
$\mathcal{M}^{[s,t]} = \mathcal{M}^{[s,\tau]} *_\mu \mathcal{M}^{[\tau,t]}$ for all
$0 \le s < \tau < t$. -/
def IsCubicMarkovProcessOfType {m : ℕ}
    (σ : (Fin m → Fin m → Fin m → ℝ) → Prop)
    (mulRule : (Fin m → Fin m → Fin m → ℝ) → (Fin m → Fin m → Fin m → ℝ) →
      (Fin m → Fin m → Fin m → ℝ))
    (M : ℝ → ℝ → Fin m → Fin m → Fin m → ℝ) : Prop :=
  (∀ s t, 0 ≤ s → s < t → σ (M s t)) ∧
    ∀ s τ t, 0 ≤ s → s < τ → τ < t → M s t = mulRule (M s τ) (M τ t)

/-- Definitional unfolding of `IsCubicMarkovProcessOfType`. -/
theorem isCubicMarkovProcessOfType_def {m : ℕ}
    (σ : (Fin m → Fin m → Fin m → ℝ) → Prop)
    (mulRule : (Fin m → Fin m → Fin m → ℝ) → (Fin m → Fin m → Fin m → ℝ) →
      (Fin m → Fin m → Fin m → ℝ))
    (M : ℝ → ℝ → Fin m → Fin m → Fin m → ℝ) :
    IsCubicMarkovProcessOfType σ mulRule M =
      ((∀ s t, 0 ≤ s → s < t → σ (M s t)) ∧
        ∀ s τ t, 0 ≤ s → s < τ → τ < t → M s t = mulRule (M s τ) (M τ t)) :=
  rfl
/-- Logical characterization of `IsCubicMarkovProcessOfType`. -/
@[simp, grind =]
theorem isCubicMarkovProcessOfType_iff {m : ℕ}
    {σ : (Fin m → Fin m → Fin m → ℝ) → Prop}
    {mulRule : (Fin m → Fin m → Fin m → ℝ) → (Fin m → Fin m → Fin m → ℝ) →
      (Fin m → Fin m → Fin m → ℝ)}
    {M : ℝ → ℝ → Fin m → Fin m → Fin m → ℝ} :
    IsCubicMarkovProcessOfType σ mulRule M ↔
      (∀ s t, 0 ≤ s → s < t → σ (M s t)) ∧
        ∀ s τ t, 0 ≤ s → s < τ → τ < t → M s t = mulRule (M s τ) (M τ t) :=
  Iff.rfl
/-- The quadratic operator $V : \mathbb{R}^m \to \mathbb{R}^m$ associated with a cubic matrix
$P = (P_{ij,k})_{i,j,k=1}^m$, given coordinatewise by
$(V(x))_k = \sum_{i,j=1}^m P_{ij,k} x_i x_j$. -/
def quadOp {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ ∑ i, ∑ j, P i j k * x i * x j

/-- Definitional unfolding of `quadOp`. -/
theorem quadOp_def {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) (x : Fin m → ℝ) :
    quadOp P x = fun k ↦ ∑ i, ∑ j, P i j k * x i * x j :=
  rfl
/-- Coordinatewise evaluation of `quadOp`. -/
@[simp, grind =]
theorem quadOp_apply {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) (x : Fin m → ℝ) (k : Fin m) :
    quadOp P x k = ∑ i, ∑ j, P i j k * x i * x j :=
  rfl
/-- Every quadratic operator `quadOp P` is continuous on `Fin m → ℝ`. -/
theorem continuous_quadOp {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) : Continuous (quadOp P) := by
  unfold quadOp
  fun_prop

/-- Evaluating `quadOp P` at the $i$-th standard basis vertex
$\mathrm{Pi.single}\; i\; 1$
extracts the diagonal slice $k \mapsto P_{ii,k}$. -/
@[simp]
theorem quadOp_single {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) (i : Fin m) :
    quadOp P (Pi.single i 1) = fun k ↦ P i i k := by
  ext k
  simp only [quadOp_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
  · intro r _ hr
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hr]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Total-probability simplex preservation: if $P$ is $3$-stochastic, then `quadOp P` maps
`simplexSet m` into itself. -/
theorem mapsTo_quadOp_simplexSet_of_isThreeStochastic {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ}
    (hP : IsThreeStochastic P) :
    Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m) := by
  intro x hx
  rw [mem_simplexSet_iff] at hx ⊢
  refine ⟨fun k ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hP.1 i j k) (hx.1 i)) (hx.1 j), ?_⟩
  calc
    ∑ k, quadOp P x k
      = ∑ i, ∑ j, (∑ k, P i j k) * x i * x j := by
        simp only [quadOp_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, x i * x j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hP.2 i j, one_mul]
    _ = (∑ i, x i) * ∑ j, x j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 1 := by rw [hx.2, mul_one]

/-- Every transition slice $M^{[s,t]}$ ($0 \le s < t$) of a cubic Markov process of type
`(IsThreeStochastic | mulRule)` preserves `simplexSet m` under
`quadOp`. -/
theorem IsCubicMarkovProcessOfType.mapsTo_quadOp_simplexSet {m : ℕ}
    {mulRule : (Fin m → Fin m → Fin m → ℝ) → (Fin m → Fin m → Fin m → ℝ) →
      (Fin m → Fin m → Fin m → ℝ)}
    {M : ℝ → ℝ → Fin m → Fin m → Fin m → ℝ}
    (hM : IsCubicMarkovProcessOfType IsThreeStochastic mulRule M)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Set.MapsTo (quadOp (M s t)) (simplexSet m) (simplexSet m) :=
  mapsTo_quadOp_simplexSet_of_isThreeStochastic (hM.1 s t hs hst)

/-- Symmetry condition $P_{ij,k} = P_{ji,k}$ in the first two indices of a cubic matrix $P$. -/
def IsSymmetricCubic {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) : Prop :=
  ∀ i j k, P i j k = P j i k

/-- Definitional unfolding of `IsSymmetricCubic`. -/
theorem isSymmetricCubic_def {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) :
    IsSymmetricCubic P = (∀ i j k, P i j k = P j i k) :=
  rfl
/-- Logical characterization of `IsSymmetricCubic`. -/
@[simp, grind =]
theorem isSymmetricCubic_iff {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ} :
    IsSymmetricCubic P ↔ ∀ i j k, P i j k = P j i k :=
  Iff.rfl
/-- Symmetrization $\overline{P}_{ij,k} = \frac{1}{2}(P_{ij,k} + P_{ji,k})$ of a cubic matrix $P$
in its first two indices. -/
noncomputable def symmetrizeCubic {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) :
    Fin m → Fin m → Fin m → ℝ :=
  fun i j k ↦ (P i j k + P j i k) / 2

/-- Definitional unfolding of `symmetrizeCubic`. -/
theorem symmetrizeCubic_def {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) :
    symmetrizeCubic P = fun i j k ↦ (P i j k + P j i k) / 2 :=
  rfl
/-- Entrywise evaluation of `symmetrizeCubic`. -/
@[simp, grind =]
theorem symmetrizeCubic_apply {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) (i j k : Fin m) :
    symmetrizeCubic P i j k = (P i j k + P j i k) / 2 :=
  rfl
/-- The symmetrized cubic matrix `symmetrizeCubic P` is always symmetric in its first two
indices. -/
theorem isSymmetricCubic_symmetrizeCubic {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) :
    IsSymmetricCubic (symmetrizeCubic P) := by
  intro i j k
  simp only [symmetrizeCubic_apply]
  ring

/-- Symmetrizing a cubic matrix leaves its associated quadratic operator unchanged:
`quadOp (symmetrizeCubic P) = quadOp P`. -/
@[simp]
theorem quadOp_symmetrizeCubic {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) :
    quadOp (symmetrizeCubic P) = quadOp P := by
  ext x k
  simp only [quadOp_apply, symmetrizeCubic_apply]
  have hsplit :
      ∑ i, ∑ j, (P i j k + P j i k) / 2 * x i * x j =
        (1 / 2) * (∑ i, ∑ j, P i j k * x i * x j + ∑ i, ∑ j, P j i k * x i * x j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcomm : ∑ i, ∑ j, P j i k * x i * x j = ∑ i, ∑ j, P i j k * x i * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, hcomm]
  ring

end SectionOne

/-! ### Section 2: Simplex preservation, QnSOs, and Volterra non-existence -/

section InducedStdSimplexMap

/-- Continuous self-map on `Convexity.StdSimplex ℝ (Fin m)` induced via
`simplexSetHomeomorphStdSimplex m` by a simplex-preserving quadratic operator `quadOp P`. -/
noncomputable def quadStdSimplexMap {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ)
    (hP : Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m)) :
    Convexity.StdSimplex ℝ (Fin m) → Convexity.StdSimplex ℝ (Fin m) :=
  fun s ↦
    simplexSetHomeomorphStdSimplex m
      (hP.restrict (quadOp P) (simplexSet m) (simplexSet m)
        ((simplexSetHomeomorphStdSimplex m).symm s))

/-- Definitional unfolding of `quadStdSimplexMap`. -/
theorem quadStdSimplexMap_def {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ)
    (hP : Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m))
    (s : Convexity.StdSimplex ℝ (Fin m)) :
    quadStdSimplexMap P hP s =
      simplexSetHomeomorphStdSimplex m
        (hP.restrict (quadOp P) (simplexSet m) (simplexSet m)
          ((simplexSetHomeomorphStdSimplex m).symm s)) :=
  rfl
/-- The induced standard-simplex self-map `quadStdSimplexMap P hP` is continuous. -/
theorem continuous_quadStdSimplexMap {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ)
    (hP : Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m)) :
    Continuous (quadStdSimplexMap P hP) :=
  (simplexSetHomeomorphStdSimplex m).continuous.comp
    (((continuous_quadOp P).restrict hP).comp (simplexSetHomeomorphStdSimplex m).symm.continuous)

/-- Weight-vector intertwining of `quadStdSimplexMap P hP` with `quadOp P`. -/
@[simp]
theorem weights_quadStdSimplexMap {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ)
    (hP : Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m))
    (s : Convexity.StdSimplex ℝ (Fin m)) :
    (⇑(quadStdSimplexMap P hP s).weights : Fin m → ℝ) = quadOp P (⇑s.weights) := by
  simp [quadStdSimplexMap_def]

/-- `simplexSetHomeomorphStdSimplex m` is a topological conjugacy from the restricted quadratic
operator on `↥(simplexSet m)` to `quadStdSimplexMap P hP` on `Convexity.StdSimplex ℝ (Fin m)`. -/
theorem isTopologicalConjugacy_quadStdSimplexMap {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ)
    (hP : Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m)) :
    (simplexSetHomeomorphStdSimplex m).IsTopologicalConjugacy
      (hP.restrict (quadOp P) (simplexSet m) (simplexSet m)) (quadStdSimplexMap P hP) := by
  intro x
  simp [quadStdSimplexMap_def, Homeomorph.symm_apply_apply]

/-- The restricted quadratic operator on `↥(simplexSet m)` and `quadStdSimplexMap P hP` are
topologically conjugate. -/
theorem isTopologicallyConjugate_quadStdSimplexMap {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ)
    (hP : Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m)) :
    IsTopologicallyConjugate
      (hP.restrict (quadOp P) (simplexSet m) (simplexSet m)) (quadStdSimplexMap P hP) :=
  ⟨simplexSetHomeomorphStdSimplex m, isTopologicalConjugacy_quadStdSimplexMap P hP⟩

end InducedStdSimplexMap

section OneDimQuadraticBounds

/-- A homogeneous binary quadratic form $a \alpha^2 + 2 b \alpha (1 - \alpha) + c (1 - \alpha)^2$
is nonnegative for all $\alpha \in [0, 1]$ if and only if $a \ge 0$, $c \ge 0$, and
$b \ge -\sqrt{ac}$. -/
theorem quad_nonneg_iff {a b c : ℝ} :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a * α ^ 2 + 2 * b * α * (1 - α) + c * (1 - α) ^ 2) ↔
      0 ≤ a ∧ 0 ≤ c ∧ -Real.sqrt (a * c) ≤ b := by
  constructor
  · intro h
    have ha : 0 ≤ a := by
      have h1 := h 1 ⟨zero_le_one, le_rfl⟩
      linarith
    have hc : 0 ≤ c := by
      have h0 := h 0 ⟨le_rfl, zero_le_one⟩
      linarith
    refine ⟨ha, hc, ?_⟩
    by_contra hb
    push Not at hb
    have hsqrt_nn : 0 ≤ Real.sqrt (a * c) := Real.sqrt_nonneg (a * c)
    have hb_neg : b < 0 := by linarith
    have hcb_pos : 0 < c - b := by linarith
    have hab_pos : 0 < a - b := by linarith
    set D : ℝ := a - 2 * b + c
    have hD_pos : 0 < D := by
      change 0 < a - 2 * b + c
      linarith
    set α₀ : ℝ := (c - b) / D
    have hα₀_mem : α₀ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg hcb_pos.le hD_pos.le, (div_le_one hD_pos).mpr ?_⟩
      change c - b ≤ a - 2 * b + c
      linarith
    have hval_nn : 0 ≤ a * α₀ ^ 2 + 2 * b * α₀ * (1 - α₀) + c * (1 - α₀) ^ 2 := h α₀ hα₀_mem
    have hident :
        D * (a * α₀ ^ 2 + 2 * b * α₀ * (1 - α₀) + c * (1 - α₀) ^ 2) = a * c - b ^ 2 := by
      have hD_ne : D ≠ 0 := hD_pos.ne'
      simp only [α₀]
      field_simp [hD_ne]
      dsimp only [D]
      ring
    have hac_lt_sq : a * c < b ^ 2 := by
      have hnb : Real.sqrt (a * c) < -b := by linarith
      have hsq : Real.sqrt (a * c) ^ 2 < (-b) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg hsqrt_nn, abs_of_pos (by linarith)]; exact hnb)
      rw [Real.sq_sqrt (mul_nonneg ha hc)] at hsq
      linarith
    have hprod_nn : 0 ≤ a * c - b ^ 2 := by
      rw [← hident]
      exact mul_nonneg hD_pos.le hval_nn
    linarith
  · rintro ⟨ha, hc, hb⟩ α ⟨hα0, hα1⟩
    have hβ0 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
    have hmul_sqrt : Real.sqrt (a * c) = Real.sqrt a * Real.sqrt c := Real.sqrt_mul ha c
    have hdecomp :
        a * α ^ 2 + 2 * b * α * (1 - α) + c * (1 - α) ^ 2 =
          (Real.sqrt a * α - Real.sqrt c * (1 - α)) ^ 2 +
            2 * (b + Real.sqrt (a * c)) * (α * (1 - α)) := by
      rw [hmul_sqrt]
      calc
        a * α ^ 2 + 2 * b * α * (1 - α) + c * (1 - α) ^ 2
          = Real.sqrt a ^ 2 * α ^ 2 + 2 * b * α * (1 - α) + Real.sqrt c ^ 2 * (1 - α) ^ 2 := by
            rw [hsq_a, hsq_c]
        _ = (Real.sqrt a * α - Real.sqrt c * (1 - α)) ^ 2 +
              2 * (b + Real.sqrt a * Real.sqrt c) * (α * (1 - α)) := by ring
    rw [hdecomp]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (by linarith) (mul_nonneg hα0 hβ0))

/-- Exact parameter characterization for the binary quadratic polynomial
$f(\alpha) = a \alpha^2 + 2 b \alpha (1 - \alpha) + c (1 - \alpha)^2$ to map $[0, 1]$ into $[0, 1]$:
$a \in [0, 1]$, $c \in [0, 1]$, and $-\sqrt{ac} \le b \le 1 + \sqrt{(1 - a)(1 - c)}$. -/
theorem quad_mem_Icc_zero_one_iff {a b c : ℝ} :
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      a * α ^ 2 + 2 * b * α * (1 - α) + c * (1 - α) ^ 2 ∈ Set.Icc (0 : ℝ) 1) ↔
      a ∈ Set.Icc 0 1 ∧ c ∈ Set.Icc 0 1 ∧
        b ∈ Set.Icc (-Real.sqrt (a * c)) (1 + Real.sqrt ((1 - a) * (1 - c))) := by
  have hflip (α : ℝ) :
      a * α ^ 2 + 2 * b * α * (1 - α) + c * (1 - α) ^ 2 ≤ 1 ↔
        0 ≤ (1 - a) * α ^ 2 + 2 * (1 - b) * α * (1 - α) + (1 - c) * (1 - α) ^ 2 := by
    have hsum : α ^ 2 + 2 * α * (1 - α) + (1 - α) ^ 2 = 1 := by ring
    constructor <;> intro h <;> linarith
  have hsplit :
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        a * α ^ 2 + 2 * b * α * (1 - α) + c * (1 - α) ^ 2 ∈ Set.Icc (0 : ℝ) 1) ↔
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          0 ≤ a * α ^ 2 + 2 * b * α * (1 - α) + c * (1 - α) ^ 2) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          0 ≤ (1 - a) * α ^ 2 + 2 * (1 - b) * α * (1 - α) + (1 - c) * (1 - α) ^ 2) := by
    refine ⟨fun h ↦ ⟨fun α hα ↦ (h α hα).1, fun α hα ↦ (hflip α).mp (h α hα).2⟩,
      fun ⟨h1, h2⟩ α hα ↦ ⟨h1 α hα, (hflip α).mpr (h2 α hα)⟩⟩
  rw [hsplit, quad_nonneg_iff, quad_nonneg_iff]
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨⟨ha0, hc0, hb0⟩, ⟨ha1, hc1, hb1⟩⟩
    exact ⟨⟨ha0, by linarith⟩, ⟨hc0, by linarith⟩, ⟨hb0, by linarith⟩⟩
  · rintro ⟨⟨ha0, ha1⟩, ⟨hc0, hc1⟩, ⟨hb0, hb1⟩⟩
    exact ⟨⟨ha0, hc0, hb0⟩, ⟨by linarith, by linarith, by linarith⟩⟩

end OneDimQuadraticBounds

section TheoremOne

/-- Sum decomposition of `quadOp P x k` into off-diagonal quadratic pairs when $m \ge 2$. -/
private lemma two_mul_quadOp_eq_sum_erase {m : ℕ} (hm : 2 ≤ m)
    (P : Fin m → Fin m → Fin m → ℝ) (x : Fin m → ℝ) (k : Fin m) :
    2 * quadOp P x k =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        ((P i i k / ((m : ℝ) - 1)) * x i ^ 2 + 2 * P i j k * x i * x j +
          (P j j k / ((m : ℝ) - 1)) * x j ^ 2) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
  have hcard (i : Fin m) : ((Finset.univ.erase i).card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hsplit_diag :
      quadOp P x k =
        ∑ i : Fin m, P i i k * x i ^ 2 +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, P i j k * x i * x j := by
    rw [quadOp_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have hdiag_left :
      ∑ i : Fin m, P i i k * x i ^ 2 =
        ∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, (P i i k / ((m : ℝ) - 1)) * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard i]
    field_simp [hm1_ne]
  have herase_ite (a : Fin m) (g : Fin m → ℝ) :
      ∑ b ∈ Finset.univ.erase a, g b = ∑ b : Fin m, if b = a then 0 else g b := by
    rw [← Finset.add_sum_erase _ (fun b : Fin m ↦ if b = a then 0 else g b) (Finset.mem_univ a)]
    simp only [ite_true, zero_add]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.mp hb).1]
  have hdiag_right :
      ∑ i : Fin m, P i i k * x i ^ 2 =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (P j j k / ((m : ℝ) - 1)) * x j ^ 2 := by
    calc
      ∑ i : Fin m, P i i k * x i ^ 2
        = ∑ j : Fin m, ∑ _i ∈ Finset.univ.erase j, (P j j k / ((m : ℝ) - 1)) * x j ^ 2 :=
          hdiag_left
      _ = ∑ j : Fin m, ∑ i : Fin m,
            if i = j then 0 else (P j j k / ((m : ℝ) - 1)) * x j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ herase_ite j _
      _ = ∑ i : Fin m, ∑ j : Fin m,
            if j = i then 0 else (P j j k / ((m : ℝ) - 1)) * x j ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp [eq_comm]
      _ = ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (P j j k / ((m : ℝ) - 1)) * x j ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦
            (herase_ite i fun j ↦ (P j j k / ((m : ℝ) - 1)) * x j ^ 2).symm
  have hsum3 :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          ((P i i k / ((m : ℝ) - 1)) * x i ^ 2 + 2 * P i j k * x i * x j +
            (P j j k / ((m : ℝ) - 1)) * x j ^ 2) =
        ∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, (P i i k / ((m : ℝ) - 1)) * x i ^ 2 +
          2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, P i j k * x i * x j +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (P j j k / ((m : ℝ) - 1)) * x j ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum3, ← hdiag_left, ← hdiag_right, hsplit_diag]
  ring

/-- Sufficient conditions for `quadOp P` to preserve `simplexSet m` ($m \ge 2$), requiring the
off-diagonal lower bound only for distinct indices $i \ne j$. -/
theorem mapsTo_quadOp_simplexSet_of_sufficient_ne {m : ℕ} (hm : 2 ≤ m)
    {P : Fin m → Fin m → Fin m → ℝ}
    (hsum : ∀ i j : Fin m, ∑ k : Fin m, P i j k = 1)
    (hdiag : ∀ i k : Fin m, 0 ≤ P i i k ∧ P i i k ≤ 1)
    (hoff : ∀ i j k : Fin m, i ≠ j →
      -(1 / ((m : ℝ) - 1)) * Real.sqrt (P i i k * P j j k) ≤ P i j k) :
    Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  intro x hx
  rw [mem_simplexSet_iff] at hx ⊢
  refine ⟨fun k ↦ ?_, ?_⟩
  · have h2 : 0 ≤ 2 * quadOp P x k := by
      rw [two_mul_quadOp_eq_sum_erase hm P x k]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      set A : ℝ := P i i k / ((m : ℝ) - 1)
      set C : ℝ := P j j k / ((m : ℝ) - 1)
      have hA : 0 ≤ A := div_nonneg (hdiag i k).1 hm1_pos.le
      have hC : 0 ≤ C := div_nonneg (hdiag j k).1 hm1_pos.le
      have hAC_sqrt :
          Real.sqrt A * Real.sqrt C =
            (1 / ((m : ℝ) - 1)) * Real.sqrt (P i i k * P j j k) := by
        rw [← Real.sqrt_mul hA]
        have hAC_eq : A * C = (P i i k * P j j k) * (1 / ((m : ℝ) - 1)) ^ 2 := by
          dsimp only [A, C]
          ring
        rw [hAC_eq, Real.sqrt_mul (mul_nonneg (hdiag i k).1 (hdiag j k).1),
          Real.sqrt_sq (one_div_nonneg.mpr hm1_pos.le), mul_comm]
      have hsq_A : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
      have hsq_C : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
      have hbij : 0 ≤ P i j k + Real.sqrt A * Real.sqrt C := by
        have hbound := hoff i j k hij
        linarith [hAC_sqrt]
      have hterm :
          A * x i ^ 2 + 2 * P i j k * x i * x j + C * x j ^ 2 =
            (Real.sqrt A * x i - Real.sqrt C * x j) ^ 2 +
              2 * (P i j k + Real.sqrt A * Real.sqrt C) * (x i * x j) := by
        calc
          A * x i ^ 2 + 2 * P i j k * x i * x j + C * x j ^ 2
            = Real.sqrt A ^ 2 * x i ^ 2 + 2 * P i j k * x i * x j + Real.sqrt C ^ 2 * x j ^ 2 := by
              rw [hsq_A, hsq_C]
          _ = (Real.sqrt A * x i - Real.sqrt C * x j) ^ 2 +
                2 * (P i j k + Real.sqrt A * Real.sqrt C) * (x i * x j) := by ring
      rw [hterm]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (mul_nonneg (hx.1 i) (hx.1 j)))
    linarith
  · calc
      ∑ k, quadOp P x k
        = ∑ i, ∑ j, (∑ k, P i j k) * x i * x j := by
          simp only [quadOp_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, x i * x j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hsum i j, one_mul]
      _ = (∑ i, x i) * ∑ j, x j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 1 := by rw [hx.2, mul_one]

/-- Sufficient conditions for `quadOp P` to preserve `simplexSet m` ($m \ge 2$):
(i) $\sum_k P_{ij,k} = 1$, (ii) $0 \le P_{ii,k} \le 1$, and
(iii) $-\frac{1}{m - 1}\sqrt{P_{ii,k} P_{jj,k}} \le P_{ij,k}$ for all $i, j, k$. -/
theorem mapsTo_quadOp_simplexSet_of_sufficient {m : ℕ} (hm : 2 ≤ m)
    {P : Fin m → Fin m → Fin m → ℝ}
    (hsum : ∀ i j : Fin m, ∑ k : Fin m, P i j k = 1)
    (hdiag : ∀ i k : Fin m, 0 ≤ P i i k ∧ P i i k ≤ 1)
    (hoff : ∀ i j k : Fin m,
      -(1 / ((m : ℝ) - 1)) * Real.sqrt (P i i k * P j j k) ≤ P i j k) :
    Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m) :=
  mapsTo_quadOp_simplexSet_of_sufficient_ne hm hsum hdiag fun i j k _ ↦ hoff i j k

/-- Evaluation of `quadOp P` along an edge combination $\alpha e_i + \beta e_j$ for a symmetric
cubic matrix $P$. -/
private lemma quadOp_edge_apply {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ}
    (hsym : IsSymmetricCubic P) (i j k : Fin m) (α β : ℝ) :
    quadOp P (α • Pi.single i (1 : ℝ) + β • Pi.single j (1 : ℝ)) k =
      P i i k * α ^ 2 + 2 * P i j k * α * β + P j j k * β ^ 2 := by
  have hbilin (u v : Fin m) :
      ∑ r : Fin m, ∑ s : Fin m,
        P r s k * (Pi.single u 1 : Fin m → ℝ) r * (Pi.single v 1 : Fin m → ℝ) s =
        P u v k := by
    rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
    · simp
    · intro s _ hsv
      simp [Pi.single_eq_of_ne hsv]
    · intro hu
      exact absurd (Finset.mem_univ v) hu
    · intro r _ hru
      exact Finset.sum_eq_zero fun s _ ↦ by simp [Pi.single_eq_of_ne hru]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  have hexp :
      quadOp P (α • (Pi.single i 1 : Fin m → ℝ) + β • (Pi.single j 1 : Fin m → ℝ)) k =
        α ^ 2 *
          (∑ r, ∑ s, P r s k * (Pi.single i 1 : Fin m → ℝ) r * (Pi.single i 1 : Fin m → ℝ) s) +
        α * β *
          (∑ r, ∑ s, P r s k * (Pi.single i 1 : Fin m → ℝ) r * (Pi.single j 1 : Fin m → ℝ) s) +
        α * β *
          (∑ r, ∑ s, P r s k * (Pi.single j 1 : Fin m → ℝ) r * (Pi.single i 1 : Fin m → ℝ) s) +
        β ^ 2 *
          (∑ r, ∑ s, P r s k * (Pi.single j 1 : Fin m → ℝ) r * (Pi.single j 1 : Fin m → ℝ) s) := by
    simp only [quadOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hexp, hbilin i i, hbilin i j, hbilin j i, hbilin j j, ← hsym i j k]
  ring

/-- Necessary conditions for a symmetric cubic matrix $P$ to have `quadOp P` preserve
`simplexSet m`:
(i) $\sum_k P_{ij,k} = 1$, (ii) $0 \le P_{ii,k} \le 1$, and
(iii') $-\sqrt{P_{ii,k} P_{jj,k}} \le P_{ij,k} \le 1 + \sqrt{(1 - P_{ii,k})(1 - P_{jj,k})}$
for all $i, j, k$. -/
theorem necessary_of_mapsTo_quadOp_simplexSet {m : ℕ}
    {P : Fin m → Fin m → Fin m → ℝ}
    (hsym : IsSymmetricCubic P)
    (hmaps : Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m)) :
    (∀ i j : Fin m, ∑ k : Fin m, P i j k = 1) ∧
      (∀ i k : Fin m, 0 ≤ P i i k ∧ P i i k ≤ 1) ∧
      (∀ i j k : Fin m,
        -Real.sqrt (P i i k * P j j k) ≤ P i j k ∧
          P i j k ≤ 1 + Real.sqrt ((1 - P i i k) * (1 - P j j k))) := by
  have hedge_mem (i j : Fin m) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
      quadOp P (α • Pi.single i (1 : ℝ) + (1 - α) • Pi.single j (1 : ℝ)) ∈ simplexSet m :=
    hmaps ((convex_simplexSet m) (single_mem_simplexSet i) (single_mem_simplexSet j)
      hα.1 (sub_nonneg.mpr hα.2) (add_sub_cancel α 1))
  have hdiag_sum (i : Fin m) : ∑ k : Fin m, P i i k = 1 := by
    have hmem := hmaps (single_mem_simplexSet i)
    rw [quadOp_single] at hmem
    exact sum_eq_one_of_mem_simplexSet hmem
  have hsum (i j : Fin m) : ∑ k : Fin m, P i j k = 1 := by
    have hmem := hedge_mem i j (α := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h1 := sum_eq_one_of_mem_simplexSet hmem
    simp_rw [quadOp_edge_apply hsym i j _ (1 / 2) (1 - 1 / 2)] at h1
    have hlin :
        ∑ k : Fin m,
            (P i i k * (1 / 2 : ℝ) ^ 2 + 2 * P i j k * (1 / 2) * (1 - 1 / 2) +
              P j j k * (1 - 1 / 2) ^ 2) =
          (1 / 4) * ∑ k : Fin m, P i i k + (1 / 2) * ∑ k : Fin m, P i j k +
            (1 / 4) * ∑ k : Fin m, P j j k := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    rw [hlin, hdiag_sum i, hdiag_sum j] at h1
    linarith
  have hquad (i j k : Fin m) :
      P i i k ∈ Set.Icc 0 1 ∧ P j j k ∈ Set.Icc 0 1 ∧
        P i j k ∈ Set.Icc (-Real.sqrt (P i i k * P j j k))
          (1 + Real.sqrt ((1 - P i i k) * (1 - P j j k))) := by
    rw [← quad_mem_Icc_zero_one_iff]
    intro α hα
    have hmem := hedge_mem i j hα
    rw [← quadOp_edge_apply hsym i j k α (1 - α)]
    exact ⟨nonneg_of_mem_simplexSet hmem k, le_one_of_mem_simplexSet hmem k⟩
  exact ⟨hsum, fun i k ↦ (hquad i i k).1, fun i j k ↦ (hquad i j k).2.2⟩

end TheoremOne

section RemarkOne

/-- For $m = 2$, a symmetric cubic matrix $P$ has `quadOp P` preserving `simplexSet 2` if and only
if $\sum_k P_{ij,k} = 1$, $0 \le P_{ii,k} \le 1$, and
$-\sqrt{P_{ii,k} P_{jj,k}} \le P_{ij,k} \le 1 + \sqrt{(1 - P_{ii,k})(1 - P_{jj,k})}$ hold for all
$i, j, k$. -/
theorem mapsTo_quadOp_simplexSet_two_iff {P : Fin 2 → Fin 2 → Fin 2 → ℝ}
    (hsym : IsSymmetricCubic P) :
    Set.MapsTo (quadOp P) (simplexSet 2) (simplexSet 2) ↔
      (∀ i j : Fin 2, ∑ k : Fin 2, P i j k = 1) ∧
        (∀ i k : Fin 2, 0 ≤ P i i k ∧ P i i k ≤ 1) ∧
        (∀ i j k : Fin 2,
          -Real.sqrt (P i i k * P j j k) ≤ P i j k ∧
            P i j k ≤ 1 + Real.sqrt ((1 - P i i k) * (1 - P j j k))) := by
  refine ⟨necessary_of_mapsTo_quadOp_simplexSet hsym, ?_⟩
  rintro ⟨hsum, hdiag, hbound⟩
  refine mapsTo_quadOp_simplexSet_of_sufficient (by decide : 2 ≤ 2) hsum hdiag fun i j k ↦ ?_
  have h2 : -(1 / (((2 : ℕ) : ℝ) - 1)) = -1 := by norm_num
  rw [h2, neg_one_mul]
  exact (hbound i j k).1

/-- Explicit symmetric cubic matrix on `Fin m` ($m \ge 3$) showing that the necessary edge and
vertex conditions are not sufficient for simplex preservation when $m \ge 3$:
$P_{ii,0} = 1$, $P_{ii,k} = 0$ ($k \ne 0$), and for $i \ne j$, $P_{ij,0} = -1$, $P_{ij,1} = 2$,
and $P_{ij,k} = 0$ ($k \notin \{0, 1\}$). -/
def remarkOneCubic (m : ℕ) (hm : 3 ≤ m) : Fin m → Fin m → Fin m → ℝ :=
  let k₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hm⟩
  let k₁ : Fin m := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hm⟩
  fun i j k ↦
    if i = j then
      if k = k₀ then 1 else 0
    else
      if k = k₀ then -1 else if k = k₁ then 2 else 0

/-- Definitional unfolding of `remarkOneCubic`. -/
theorem remarkOneCubic_def (m : ℕ) (hm : 3 ≤ m) :
    remarkOneCubic m hm =
      fun i j k ↦
        if i = j then
          if k = ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hm⟩ then 1 else 0
        else
          if k = ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hm⟩ then -1
          else if k = ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hm⟩ then 2 else 0 :=
  rfl
/-- Entrywise evaluation of `remarkOneCubic`. -/
@[simp, grind =]
theorem remarkOneCubic_apply (m : ℕ) (hm : 3 ≤ m) (i j k : Fin m) :
    remarkOneCubic m hm i j k =
      if i = j then
        if k = ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hm⟩ then 1 else 0
      else
        if k = ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hm⟩ then -1
        else if k = ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hm⟩ then 2 else 0 :=
  rfl
/-- `remarkOneCubic m hm` is symmetric in its first two indices. -/
theorem isSymmetricCubic_remarkOneCubic (m : ℕ) (hm : 3 ≤ m) :
    IsSymmetricCubic (remarkOneCubic m hm) := by
  intro i j k
  simp only [remarkOneCubic_apply, eq_comm]

/-- `remarkOneCubic m hm` satisfies unit slice sums, $[0, 1]$ diagonal
bounds, and the
two-sided square-root off-diagonal bounds. -/
theorem necessary_conditions_remarkOneCubic (m : ℕ) (hm : 3 ≤ m) :
    (∀ i j : Fin m, ∑ k : Fin m, remarkOneCubic m hm i j k = 1) ∧
      (∀ i k : Fin m, 0 ≤ remarkOneCubic m hm i i k ∧ remarkOneCubic m hm i i k ≤ 1) ∧
      (∀ i j k : Fin m,
        -Real.sqrt (remarkOneCubic m hm i i k * remarkOneCubic m hm j j k) ≤
          remarkOneCubic m hm i j k ∧
          remarkOneCubic m hm i j k ≤
            1 + Real.sqrt
              ((1 - remarkOneCubic m hm i i k) * (1 - remarkOneCubic m hm j j k))) := by
  set k₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hm⟩
  set k₁ : Fin m := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hm⟩
  have hk01 : k₁ ≠ k₀ := by
    intro h
    simp [k₀, k₁] at h
  refine ⟨fun i j ↦ ?_, fun i k ↦ ?_, fun i j k ↦ ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · rw [Finset.sum_eq_single k₀]
      · simp [remarkOneCubic_apply, k₀]
      · intro k _ hk
        simp [remarkOneCubic_apply, k₀, hk]
      · intro h
        exact absurd (Finset.mem_univ k₀) h
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01, Finset.mem_univ k₁⟩)]
      have hrest :
          ∑ k ∈ (Finset.univ.erase k₀).erase k₁, remarkOneCubic m hm i j k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk1 : k ≠ k₁ := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [remarkOneCubic_apply, hij, k₀, k₁, hk0, hk1]
      rw [hrest]
      simp [remarkOneCubic_apply, hij, k₀, k₁, hk01]
      norm_num
  · rcases eq_or_ne k k₀ with rfl | hk <;> simp [remarkOneCubic_apply, k₀, *]
  · rcases eq_or_ne k k₀ with rfl | hk0
    · rcases eq_or_ne i j with rfl | hij <;> simp [remarkOneCubic_apply, k₀, *]
    · rcases eq_or_ne i j with rfl | hij
      · simp [remarkOneCubic_apply, k₀, hk0]
      · rcases eq_or_ne k k₁ with rfl | hk1
        · simp [remarkOneCubic_apply, k₀, k₁, hk0, hij]
          norm_num
        · simp [remarkOneCubic_apply, k₀, k₁, hk0, hk1, hij]

/-- For every $m \ge 3$, `quadOp (remarkOneCubic m hm)` fails to preserve `simplexSet m`, witnessed
at $(1/2, 1/4, 1/4, 0, \dots, 0) \in S^{m-1}$ where the $0$-th output coordinate is $-1/4 < 0$. -/
theorem not_mapsTo_quadOp_remarkOneCubic (m : ℕ) (hm : 3 ≤ m) :
    ¬ Set.MapsTo (quadOp (remarkOneCubic m hm)) (simplexSet m) (simplexSet m) := by
  intro hmaps
  set e₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hm⟩
  set e₁ : Fin m := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hm⟩
  set e₂ : Fin m := ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hm⟩
  have he01 : e₁ ≠ e₀ := by intro h; simp [e₀, e₁] at h
  have he02 : e₂ ≠ e₀ := by intro h; simp [e₀, e₂] at h
  have he12 : e₂ ≠ e₁ := by intro h; simp [e₁, e₂] at h
  set v₀ : Fin m → ℝ := Pi.single e₀ 1
  set v₁ : Fin m → ℝ := Pi.single e₁ 1
  set v₂ : Fin m → ℝ := Pi.single e₂ 1
  set x : Fin m → ℝ := (1 / 2 : ℝ) • v₀ + (1 / 4 : ℝ) • v₁ + (1 / 4 : ℝ) • v₂
  have hx_sum : ∑ i : Fin m, x i = 1 := by
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_eq_one_of_mem_simplexSet (single_mem_simplexSet e₀),
      sum_eq_one_of_mem_simplexSet (single_mem_simplexSet e₁),
      sum_eq_one_of_mem_simplexSet (single_mem_simplexSet e₂), v₀, v₁, v₂]
    norm_num
  have hx_mem : x ∈ simplexSet m := by
    rw [mem_simplexSet_iff]
    refine ⟨fun i ↦ ?_, hx_sum⟩
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : 0 ≤ v₀ i := nonneg_of_mem_simplexSet (single_mem_simplexSet e₀) i
    have h1 : 0 ≤ v₁ i := nonneg_of_mem_simplexSet (single_mem_simplexSet e₁) i
    have h2 : 0 ≤ v₂ i := nonneg_of_mem_simplexSet (single_mem_simplexSet e₂) i
    linarith
  have hx_sq : ∑ i : Fin m, x i ^ 2 = 3 / 8 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he01, Finset.mem_univ e₁⟩),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨he12, Finset.mem_erase.mpr ⟨he02, Finset.mem_univ e₂⟩⟩)]
    have hrest :
        ∑ i ∈ ((Finset.univ.erase e₀).erase e₁).erase e₂, x i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi2 : i ≠ e₂ := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hi0 : i ≠ e₀ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
      simp [x, v₀, v₁, v₂, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]
    rw [hrest]
    simp only [x, v₀, v₁, v₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne he01, Pi.single_eq_of_ne he01.symm, Pi.single_eq_of_ne he02,
      Pi.single_eq_of_ne he02.symm, Pi.single_eq_of_ne he12, Pi.single_eq_of_ne he12.symm]
    norm_num
  have hval : quadOp (remarkOneCubic m hm) x e₀ = -1 / 4 := by
    have hentry (i j : Fin m) :
        remarkOneCubic m hm i j e₀ * x i * x j =
          (if j = i then 2 * x i ^ 2 else 0) - x i * x j := by
      rcases eq_or_ne i j with rfl | hij
      · simp [remarkOneCubic_apply, e₀]
        ring
      · have hji : j ≠ i := hij.symm
        simp [remarkOneCubic_apply, e₀, hij, hji]
    calc
      quadOp (remarkOneCubic m hm) x e₀
        = ∑ i : Fin m, ∑ j : Fin m,
            ((if j = i then 2 * x i ^ 2 else 0) - x i * x j) := by
          rw [quadOp_apply]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hentry i j
      _ = ∑ i : Fin m, 2 * x i ^ 2 - (∑ i : Fin m, x i) * ∑ j : Fin m, x j := by
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          congr 1
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 2 * (∑ i : Fin m, x i ^ 2) - (∑ i : Fin m, x i) * ∑ j : Fin m, x j := by
          rw [← Finset.mul_sum]
      _ = -1 / 4 := by
          rw [hx_sq, hx_sum]
          norm_num
  have hnonneg := nonneg_of_mem_simplexSet (hmaps hx_mem) e₀
  linarith

/-- For every $m \ge 3$, there exists a symmetric cubic matrix satisfying unit slice sums,
$[0, 1]$ diagonal bounds, and the two-sided square-root off-diagonal bounds whose quadratic
operator does not preserve `simplexSet m`. -/
theorem exists_not_mapsTo_quadOp_of_necessary {m : ℕ} (hm : 3 ≤ m) :
    ∃ P : Fin m → Fin m → Fin m → ℝ,
      IsSymmetricCubic P ∧
        (∀ i j : Fin m, ∑ k : Fin m, P i j k = 1) ∧
        (∀ i k : Fin m, 0 ≤ P i i k ∧ P i i k ≤ 1) ∧
        (∀ i j k : Fin m,
          -Real.sqrt (P i i k * P j j k) ≤ P i j k ∧
            P i j k ≤ 1 + Real.sqrt ((1 - P i i k) * (1 - P j j k))) ∧
        ¬ Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m) := by
  obtain ⟨hsum, hdiag, hbound⟩ := necessary_conditions_remarkOneCubic m hm
  exact ⟨remarkOneCubic m hm, isSymmetricCubic_remarkOneCubic m hm, hsum, hdiag, hbound,
    not_mapsTo_quadOp_remarkOneCubic m hm⟩

end RemarkOne

section VolterraAndQnSO

/-- A symmetric cubic matrix $P$ defines a *quadratic non-stochastic operator* (QnSO) on
`simplexSet m` if `quadOp P` preserves `simplexSet m` and at least one off-diagonal coefficient
$P_{ij,k}$ ($i \ne j$) is strictly negative. -/
def IsQuadNonStochasticOp {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) : Prop :=
  IsSymmetricCubic P ∧ Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m) ∧
    ∃ i j k : Fin m, i ≠ j ∧ P i j k < 0

/-- Definitional unfolding of `IsQuadNonStochasticOp`. -/
theorem isQuadNonStochasticOp_def {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) :
    IsQuadNonStochasticOp P =
      (IsSymmetricCubic P ∧ Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m) ∧
        ∃ i j k : Fin m, i ≠ j ∧ P i j k < 0) :=
  rfl
/-- Logical characterization of `IsQuadNonStochasticOp`. -/
@[simp, grind =]
theorem isQuadNonStochasticOp_iff {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ} :
    IsQuadNonStochasticOp P ↔
      IsSymmetricCubic P ∧ Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m) ∧
        ∃ i j k : Fin m, i ≠ j ∧ P i j k < 0 :=
  Iff.rfl
/-- Volterra condition on a cubic matrix $P$: $P_{ij,k} = 0$ whenever $k \notin \{i, j\}$. -/
def IsVolterraCubic {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) : Prop :=
  ∀ i j k : Fin m, k ≠ i → k ≠ j → P i j k = 0

/-- Definitional unfolding of `IsVolterraCubic`. -/
theorem isVolterraCubic_def {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) :
    IsVolterraCubic P = (∀ i j k : Fin m, k ≠ i → k ≠ j → P i j k = 0) :=
  rfl
/-- Logical characterization of `IsVolterraCubic`. -/
@[simp, grind =]
theorem isVolterraCubic_iff {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ} :
    IsVolterraCubic P ↔ ∀ i j k : Fin m, k ≠ i → k ≠ j → P i j k = 0 :=
  Iff.rfl
/-- A *Volterra quadratic non-stochastic operator* (VQnSO) is a quadratic non-stochastic operator
whose cubic matrix satisfies `IsVolterraCubic`. -/
def IsVolterraQnSO {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) : Prop :=
  IsQuadNonStochasticOp P ∧ IsVolterraCubic P

/-- Definitional unfolding of `IsVolterraQnSO`. -/
theorem isVolterraQnSO_def {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) :
    IsVolterraQnSO P = (IsQuadNonStochasticOp P ∧ IsVolterraCubic P) :=
  rfl
/-- Logical characterization of `IsVolterraQnSO`. -/
@[simp, grind =]
theorem isVolterraQnSO_iff {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ} :
    IsVolterraQnSO P ↔ IsQuadNonStochasticOp P ∧ IsVolterraCubic P :=
  Iff.rfl
/-- For a Volterra cubic matrix $P$ with unit slice sums $\sum_k P_{ij,k} = 1$, every diagonal
self-interaction entry satisfies $P_{kk,k} = 1$. -/
theorem IsVolterraCubic.diag_eq_one {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ}
    (hvolt : IsVolterraCubic P) (hsum : ∀ i j : Fin m, ∑ k : Fin m, P i j k = 1) (k : Fin m) :
    P k k k = 1 := by
  rw [← hsum k k, Finset.sum_eq_single k]
  · intro r _ hrk
    exact hvolt k k r hrk hrk
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- For a Volterra cubic matrix $P$ with unit slice sums $\sum_k P_{ij,k} = 1$, every distinct pair
$i \ne j$ satisfies $P_{ij,i} + P_{ij,j} = 1$. -/
theorem IsVolterraCubic.offDiag_sum_eq_one {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ}
    (hvolt : IsVolterraCubic P) (hsum : ∀ i j : Fin m, ∑ k : Fin m, P i j k = 1)
    {i j : Fin m} (hij : i ≠ j) :
    P i j i + P i j j = 1 := by
  have h1 := hsum i j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)] at h1
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, P i j k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact hvolt i j k hki hkj
  rw [hrest, add_zero] at h1
  exact h1

/-- Every Volterra cubic matrix satisfying $\sum_k P_{ij,k} = 1$, $0 \le P_{ii,k} \le 1$, and
$-\frac{1}{m - 1}\sqrt{P_{ii,k} P_{jj,k}} \le P_{ij,k}$ ($m \ge 2$) has exclusively nonnegative
entries and is therefore $3$-stochastic. -/
theorem isThreeStochastic_of_isVolterraCubic_of_sufficient {m : ℕ} (hm : 2 ≤ m)
    {P : Fin m → Fin m → Fin m → ℝ}
    (hsum : ∀ i j : Fin m, ∑ k : Fin m, P i j k = 1)
    (hdiag : ∀ i k : Fin m, 0 ≤ P i i k ∧ P i i k ≤ 1)
    (hoff : ∀ i j k : Fin m,
      -(1 / ((m : ℝ) - 1)) * Real.sqrt (P i i k * P j j k) ≤ P i j k)
    (hvolt : IsVolterraCubic P) :
    IsThreeStochastic P := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  refine ⟨fun i j k ↦ ?_, hsum⟩
  rcases eq_or_ne i j with rfl | hij
  · exact (hdiag i k).1
  · by_cases hki : k = i
    · subst hki
      have hjj : P j j k = 0 := hvolt j j k hij hij
      have hmul_le := mul_le_mul_of_nonneg_left (hoff k j k) hm1_pos.le
      have hlhs :
          ((m : ℝ) - 1) * (-(1 / ((m : ℝ) - 1)) * Real.sqrt (P k k k * P j j k)) = 0 := by
        rw [hjj, mul_zero, Real.sqrt_zero, mul_zero, mul_zero]
      rw [hlhs] at hmul_le
      exact nonneg_of_mul_nonneg_right hmul_le hm1_pos
    · by_cases hkj : k = j
      · subst hkj
        have hii : P i i k = 0 := hvolt i i k hij.symm hij.symm
        have hmul_le := mul_le_mul_of_nonneg_left (hoff i k k) hm1_pos.le
        have hlhs :
            ((m : ℝ) - 1) * (-(1 / ((m : ℝ) - 1)) * Real.sqrt (P i i k * P k k k)) = 0 := by
          rw [hii, zero_mul, Real.sqrt_zero, mul_zero, mul_zero]
        rw [hlhs] at hmul_le
        exact nonneg_of_mul_nonneg_right hmul_le hm1_pos
      · rw [hvolt i j k hki hkj]

/-- If $m \ge 2$ and $P$ satisfies $\sum_k P_{ij,k} = 1$, $0 \le P_{ii,k} \le 1$, and
$-\frac{1}{m - 1}\sqrt{P_{ii,k} P_{jj,k}} \le P_{ij,k}$ for all $i, j, k$, then $P$ cannot be a
Volterra quadratic non-stochastic operator. -/
theorem not_isVolterraQnSO_of_sufficient {m : ℕ} (hm : 2 ≤ m)
    {P : Fin m → Fin m → Fin m → ℝ}
    (hsum : ∀ i j : Fin m, ∑ k : Fin m, P i j k = 1)
    (hdiag : ∀ i k : Fin m, 0 ≤ P i i k ∧ P i i k ≤ 1)
    (hoff : ∀ i j k : Fin m,
      -(1 / ((m : ℝ) - 1)) * Real.sqrt (P i i k * P j j k) ≤ P i j k) :
    ¬ IsVolterraQnSO P := by
  rintro ⟨⟨-, -, i, j, k, -, hneg⟩, hvolt⟩
  exact not_lt_of_ge
    ((isThreeStochastic_of_isVolterraCubic_of_sufficient hm hsum hdiag hoff hvolt).1 i j k) hneg

/-- Every symmetric Volterra cubic matrix whose quadratic operator preserves `simplexSet m` is
$3$-stochastic. -/
theorem isThreeStochastic_of_isVolterraCubic_of_mapsTo {m : ℕ}
    {P : Fin m → Fin m → Fin m → ℝ}
    (hsym : IsSymmetricCubic P)
    (hmaps : Set.MapsTo (quadOp P) (simplexSet m) (simplexSet m))
    (hvolt : IsVolterraCubic P) :
    IsThreeStochastic P := by
  obtain ⟨hsum, hdiag, hbound⟩ := necessary_of_mapsTo_quadOp_simplexSet hsym hmaps
  refine ⟨fun i j k ↦ ?_, hsum⟩
  rcases eq_or_ne i j with rfl | hij
  · exact (hdiag i k).1
  · by_cases hki : k = i
    · subst hki
      have hjj : P j j k = 0 := hvolt j j k hij hij
      have hle := (hbound k j k).1
      simpa [hjj] using hle
    · by_cases hkj : k = j
      · subst hkj
        have hii : P i i k = 0 := hvolt i i k hij.symm hij.symm
        have hle := (hbound i k k).1
        simpa [hii] using hle
      · rw [hvolt i j k hki hkj]

/-- No Volterra quadratic non-stochastic operator exists in any dimension $m \in \mathbb{N}$. -/
theorem not_isVolterraQnSO {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) : ¬ IsVolterraQnSO P := by
  rintro ⟨⟨hsym, hmaps, i, j, k, -, hneg⟩, hvolt⟩
  exact not_lt_of_ge
    ((isThreeStochastic_of_isVolterraCubic_of_mapsTo hsym hmaps hvolt).1 i j k) hneg

end VolterraAndQnSO

section IntendedDomainWitnesses

/-- Concrete $m = 2$ intended-domain witness cubic matrix:
$P_{ii,0} = 1$, $P_{ii,1} = 0$, and for $i \ne j$, $P_{ij,0} = -1/2$, $P_{ij,1} = 3/2$. -/
noncomputable def qnsoWitnessTwo : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun i j k ↦
    if i = j then
      if k = 0 then 1 else 0
    else
      if k = 0 then -1 / 2 else 3 / 2

/-- Definitional unfolding of `qnsoWitnessTwo`. -/
theorem qnsoWitnessTwo_def :
    qnsoWitnessTwo =
      fun i j k : Fin 2 ↦
        if i = j then (if k = 0 then 1 else 0) else (if k = 0 then -1 / 2 else 3 / 2) :=
  rfl
/-- Entrywise evaluation of `qnsoWitnessTwo`. -/
@[simp, grind =]
theorem qnsoWitnessTwo_apply (i j k : Fin 2) :
    qnsoWitnessTwo i j k =
      if i = j then (if k = 0 then 1 else 0) else (if k = 0 then -1 / 2 else 3 / 2) :=
  rfl
/-- Joint non-vacuity verification on $S^1$ ($m = 2$): `qnsoWitnessTwo` simultaneously satisfies
symmetry, unit slice sums, $[0, 1]$ diagonal bounds, the sufficient off-diagonal lower bound,
`IsQuadNonStochasticOp`, and `¬ IsVolterraQnSO`. -/
theorem qnsoWitnessTwo_spec :
    IsSymmetricCubic qnsoWitnessTwo ∧
      (∀ i j : Fin 2, ∑ k : Fin 2, qnsoWitnessTwo i j k = 1) ∧
      (∀ i k : Fin 2, 0 ≤ qnsoWitnessTwo i i k ∧ qnsoWitnessTwo i i k ≤ 1) ∧
      (∀ i j k : Fin 2,
        -(1 / (((2 : ℕ) : ℝ) - 1)) * Real.sqrt (qnsoWitnessTwo i i k * qnsoWitnessTwo j j k) ≤
          qnsoWitnessTwo i j k) ∧
      IsQuadNonStochasticOp qnsoWitnessTwo ∧
      ¬ IsVolterraQnSO qnsoWitnessTwo := by
  have hsym : IsSymmetricCubic qnsoWitnessTwo := fun i j k ↦ by
    simp only [qnsoWitnessTwo_apply, eq_comm]
  have hsum : ∀ i j : Fin 2, ∑ k : Fin 2, qnsoWitnessTwo i j k = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  have hdiag : ∀ i k : Fin 2, 0 ≤ qnsoWitnessTwo i i k ∧ qnsoWitnessTwo i i k ≤ 1 := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp
  have hoff :
      ∀ i j k : Fin 2,
        -(1 / (((2 : ℕ) : ℝ) - 1)) * Real.sqrt (qnsoWitnessTwo i i k * qnsoWitnessTwo j j k) ≤
          qnsoWitnessTwo i j k := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> norm_num
  refine ⟨hsym, hsum, hdiag, hoff, ⟨hsym,
    mapsTo_quadOp_simplexSet_of_sufficient (by decide : 2 ≤ 2) hsum hdiag hoff, 0, 1, 0,
    by decide, ?_⟩,
    not_isVolterraQnSO_of_sufficient (by decide : 2 ≤ 2) hsum hdiag hoff⟩
  simp
  norm_num

/-- Concrete $m = 3$ intended-domain witness cubic matrix:
$P_{ii,0} = 1$, $P_{ii,k} = 0$ ($k \ne 0$), and for $i \ne j$, $P_{ij,0} = -1/2$,
$P_{ij,1} = 3/2$, and $P_{ij,2} = 0$. -/
noncomputable def qnsoWitnessThree : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun i j k ↦
    if i = j then
      if k = 0 then 1 else 0
    else
      if k = 0 then -1 / 2 else if k = 1 then 3 / 2 else 0

/-- Definitional unfolding of `qnsoWitnessThree`. -/
theorem qnsoWitnessThree_def :
    qnsoWitnessThree =
      fun i j k : Fin 3 ↦
        if i = j then
          if k = 0 then 1 else 0
        else
          if k = 0 then -1 / 2 else if k = 1 then 3 / 2 else 0 :=
  rfl
/-- Entrywise evaluation of `qnsoWitnessThree`. -/
@[simp, grind =]
theorem qnsoWitnessThree_apply (i j k : Fin 3) :
    qnsoWitnessThree i j k =
      if i = j then
        if k = 0 then 1 else 0
      else
        if k = 0 then -1 / 2 else if k = 1 then 3 / 2 else 0 :=
  rfl
/-- Joint non-vacuity verification on $S^2$ ($m = 3$): `qnsoWitnessThree` simultaneously satisfies
symmetry, unit slice sums, $[0, 1]$ diagonal bounds, the sufficient off-diagonal lower bound,
`IsQuadNonStochasticOp`, and `¬ IsVolterraQnSO`. -/
theorem qnsoWitnessThree_spec :
    IsSymmetricCubic qnsoWitnessThree ∧
      (∀ i j : Fin 3, ∑ k : Fin 3, qnsoWitnessThree i j k = 1) ∧
      (∀ i k : Fin 3, 0 ≤ qnsoWitnessThree i i k ∧ qnsoWitnessThree i i k ≤ 1) ∧
      (∀ i j k : Fin 3,
        -(1 / (((3 : ℕ) : ℝ) - 1)) * Real.sqrt (qnsoWitnessThree i i k * qnsoWitnessThree j j k) ≤
          qnsoWitnessThree i j k) ∧
      IsQuadNonStochasticOp qnsoWitnessThree ∧
      ¬ IsVolterraQnSO qnsoWitnessThree := by
  have hsym : IsSymmetricCubic qnsoWitnessThree := fun i j k ↦ by
    simp only [qnsoWitnessThree_apply, eq_comm]
  have hsum : ∀ i j : Fin 3, ∑ k : Fin 3, qnsoWitnessThree i j k = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
  have hdiag : ∀ i k : Fin 3, 0 ≤ qnsoWitnessThree i i k ∧ qnsoWitnessThree i i k ≤ 1 := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp
  have hoff :
      ∀ i j k : Fin 3,
        -(1 / (((3 : ℕ) : ℝ) - 1)) * Real.sqrt (qnsoWitnessThree i i k * qnsoWitnessThree j j k) ≤
          qnsoWitnessThree i j k := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> norm_num
  refine ⟨hsym, hsum, hdiag, hoff, ⟨hsym,
    mapsTo_quadOp_simplexSet_of_sufficient (by decide : 2 ≤ 3) hsum hdiag hoff, 0, 1, 0,
    by decide, ?_⟩,
    not_isVolterraQnSO_of_sufficient (by decide : 2 ≤ 3) hsum hdiag hoff⟩
  simp
  norm_num

end IntendedDomainWitnesses

end Papers.arxiv_2106_15958
