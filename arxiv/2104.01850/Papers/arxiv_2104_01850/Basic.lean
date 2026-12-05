module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.PiecewiseConstant
public import PaperLib.Optimization.Control.Controllability.ReachabilityMatrix
public import PaperLib.Optimization.Control.StructuralControllability.Basic

/-!
# System Model, Structural Controllability, and Optimization Formulations

This module formalizes the system model, structural controllability definitions, optimization
problems `P1` and `P2`, and graphical accessibility and dilation-freeness predicates from
Guo, Karaca, Azhdari, Kamgarpour, and Ferrari-Trecate (`arXiv:2104.01850`, Section II):

1. **System model, structural pattern, and controllability**:
   diagonal actuator selection matrix `actuatorMatrix` ($B(S) = \mathrm{diag}(\mathbf{1}(S))$),
   zero-pattern equivalence `SameStructure` (`sameStructure_iff`, `sameStructure_iff_fromCols`),
   `IsStructurallyControllable` via `Matrix.IsControllable`, together with continuous-time
   state-steering (`isControllable_iff_continuousSteering`) and Kalman controllability matrix rank
   (`isControllable_iff_rank_controllabilityMatrix`) equivalences.
2. **Optimization problems (`P1`, `P2`)**:
   feasibility and optimality predicates `IsFeasibleP1`, `IsOptimalP1`, `IsFeasibleP2`, and
   `IsOptimalP2`.
3. **State digraph, accessibility, and dilation-freeness**:
   the transposed-adjacency state digraph `stateDigraph A` (`Matrix.influenceDigraph A`, arc
   $(u, v)$ iff $A_{vu} \neq 0$), reachability from actuators `IsAccessible`
   (`Digraph.IsInfluenceable`), the actuator-augmented digraph `augDigraph D S`
   ($G'' = (V \cup S'', E \cup E'')$), and `IsDilationFree` with its exact in-neighbor
   cardinality formula `isDilationFree_iff_card`.

## Main declarations

* `actuatorMatrix`, `SameStructure`, `sameStructure_iff`, `sameStructure_iff_fromCols`,
  `IsStructurallyControllable`, `isControllable_iff_continuousSteering`,
  `isControllable_iff_rank_controllabilityMatrix`.
* `IsFeasibleP1`, `IsOptimalP1`, `IsFeasibleP2`, `IsOptimalP2`.
* `stateDigraph`, `IsAccessible`, `augDigraph`, `augInNeighbors`, `stateInNeighbors`,
  `card_augInNeighbors`, `IsDilationFree`, `isDilationFree_iff_card`.

## Source correspondence

* `root.tex` (``):
  * ``: `actuatorMatrix`.
  * Continuous-time controllability and rank test (`root.tex` lines 148–151):
    `isControllable_iff_continuousSteering`, `isControllable_iff_rank_controllabilityMatrix`.
  * ``: `SameStructure`, `sameStructure_iff_fromCols`,
    `IsStructurallyControllable`.
  * `` (`P1`): `IsFeasibleP1`, `IsOptimalP1`.
  * `` (`P2`): `IsFeasibleP2`, `IsOptimalP2`.
  * Section II-B (``):
    `stateDigraph`, `IsAccessible`, `augDigraph`, `augInNeighbors`, `stateInNeighbors`,
    `card_augInNeighbors`, `IsDilationFree`, `isDilationFree_iff_card`.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix Relation

namespace Papers.arxiv_2104_01850

/-! ### System model, structural pattern, and problem formulations -/

section ProblemFormulation
variable {V : Type*}

/-- Diagonal input matrix $B(S) = \mathrm{diag}(\mathbf{1}(S))$ placing unit-weight actuators on
the nodes in `S`. -/
def actuatorMatrix [DecidableEq V] (S : Finset V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ if v ∈ S then 1 else 0

/-- Definitional unfolding of `actuatorMatrix`. -/
lemma actuatorMatrix_def [DecidableEq V] (S : Finset V) :
    actuatorMatrix S = Matrix.diagonal fun v ↦ if v ∈ S then 1 else 0 := by
  unfold actuatorMatrix; rfl

/-- Entry evaluation of `actuatorMatrix S`. -/
@[simp, grind =]
theorem actuatorMatrix_apply [DecidableEq V] (S : Finset V) (i j : V) :
    actuatorMatrix S i j = if i = j then (if i ∈ S then 1 else 0) else 0 := by
  simp [actuatorMatrix, Matrix.diagonal_apply]

/-- Two square matrix pairs `(A₁, B₁)` and `(A₂, B₂)` have the same zero/nonzero sparsity
structure, defined via `Matrix.samePattern`. -/
def SameStructure {m : Type*} (A₁ B₁ A₂ B₂ : Matrix m m ℝ) : Prop :=
  A₂ ∈ PaperLib.Matrix.samePattern A₁ ∧ B₂ ∈ PaperLib.Matrix.samePattern B₁

/-- Definitional unfolding of `SameStructure`. -/
lemma SameStructure_def {m : Type*} (A₁ B₁ A₂ B₂ : Matrix m m ℝ) :
    SameStructure A₁ B₁ A₂ B₂ =
      (A₂ ∈ PaperLib.Matrix.samePattern A₁ ∧ B₂ ∈ PaperLib.Matrix.samePattern B₁) := by
  unfold SameStructure; rfl

/-- Entrywise zero-pattern equivalence for `SameStructure`. -/
theorem sameStructure_iff {m : Type*} {A₁ B₁ A₂ B₂ : Matrix m m ℝ} :
    SameStructure A₁ B₁ A₂ B₂ ↔
      (∀ i j, A₁ i j = 0 ↔ A₂ i j = 0) ∧ (∀ i j, B₁ i j = 0 ↔ B₂ i j = 0) := by
  rw [SameStructure, PaperLib.Matrix.samePattern_def, PaperLib.Matrix.samePattern_def]
  simp only [Set.mem_ofPred_eq, ne_eq, not_iff_not]
  exact ⟨fun ⟨hA, hB⟩ ↦ ⟨fun i j ↦ (hA i j).symm, fun i j ↦ (hB i j).symm⟩,
    fun ⟨hA, hB⟩ ↦ ⟨fun i j ↦ (hA i j).symm, fun i j ↦ (hB i j).symm⟩⟩

/-- Block-matrix `[A B]` zero-pattern equivalence for `SameStructure` (`root.tex` line 154). -/
theorem sameStructure_iff_fromCols {m : Type*} {A₁ B₁ A₂ B₂ : Matrix m m ℝ} :
    SameStructure A₁ B₁ A₂ B₂ ↔
      ∀ (i : m) (j : m ⊕ m), Matrix.fromCols A₁ B₁ i j = 0 ↔ Matrix.fromCols A₂ B₂ i j = 0 := by
  rw [sameStructure_iff]
  constructor
  · rintro ⟨hA, hB⟩ i (j | j)
    · simpa using hA i j
    · simpa using hB i j
  · intro h
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simpa using h i (.inl j)
    · simpa using h i (.inr j)

/-- `SameStructure` is reflexive. -/
@[simp]
theorem SameStructure.refl {m : Type*} (A B : Matrix m m ℝ) : SameStructure A B A B :=
  sameStructure_iff.mpr ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-- `SameStructure` is symmetric. -/
theorem SameStructure.symm {m : Type*} {A₁ B₁ A₂ B₂ : Matrix m m ℝ}
    (h : SameStructure A₁ B₁ A₂ B₂) : SameStructure A₂ B₂ A₁ B₁ :=
  ⟨PaperLib.Matrix.samePattern_symm h.1, PaperLib.Matrix.samePattern_symm h.2⟩

/-- `SameStructure` is transitive. -/
theorem SameStructure.trans {m : Type*} {A₁ B₁ A₂ B₂ A₃ B₃ : Matrix m m ℝ}
    (h₁₂ : SameStructure A₁ B₁ A₂ B₂) (h₂₃ : SameStructure A₂ B₂ A₃ B₃) :
    SameStructure A₁ B₁ A₃ B₃ :=
  ⟨PaperLib.Matrix.samePattern_trans h₂₃.1 h₁₂.1, PaperLib.Matrix.samePattern_trans h₂₃.2 h₁₂.2⟩

/-- Continuous-time state-steering equivalence for `Matrix.IsControllable` (`root.tex` lines
148–149): `(A, B)` is controllable iff for all `x₀, x₁` and `T > 0` there exists a piecewise
constant control `u` steering $\dot{x} = Ax + Bu$ from `x₀` at `t = 0` to `x₁` at `t = T`. -/
theorem isControllable_iff_continuousSteering [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℝ) :
    Matrix.IsControllable A B ↔
      ∀ (x₀ x₁ : V → ℝ) (T : ℝ), 0 < T →
        ∃ u : ℝ → V → ℝ, Dynamics.IsPiecewiseConstantOn u 0 T ∧
          Matrix.linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 x₀ T = x₁ :=
  ⟨fun h x₀ x₁ _ hT ↦ (Matrix.isControllable_iff_piecewiseConstant_steering_of_pos hT).mp h x₀ x₁,
   fun h ↦ (Matrix.isControllable_iff_piecewiseConstant_steering_of_pos zero_lt_one).mpr
     fun x₀ x₁ ↦ h x₀ x₁ 1 zero_lt_one⟩

/-- Kalman controllability matrix rank test (`root.tex` lines 149–151): `(A, B)` is
controllable iff $\mathrm{rank}([B \ AB \ \cdots \ A^{n-1}B]) = n$. -/
theorem isControllable_iff_rank_controllabilityMatrix [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℝ) :
    Matrix.IsControllable A B ↔
      (Matrix.reachabilityMatrix A B (Fintype.card V)).rank = Fintype.card V :=
  Matrix.isControllable_iff_rank_reachabilityMatrix_card A B

/-- A matrix pair `(A, B)` is *structurally controllable* if there exists a controllable pair
`(Ahat, Bhat)` having the same zero/nonzero entry structure as `(A, B)`. -/
def IsStructurallyControllable [Fintype V] [DecidableEq V] (A B : Matrix V V ℝ) : Prop :=
  ∃ (Ahat Bhat : Matrix V V ℝ), SameStructure A B Ahat Bhat ∧ Matrix.IsControllable Ahat Bhat

/-- Definitional unfolding of `IsStructurallyControllable`. -/
lemma isStructurallyControllable_def [Fintype V] [DecidableEq V] (A B : Matrix V V ℝ) :
    IsStructurallyControllable A B =
      ∃ (Ahat Bhat : Matrix V V ℝ), SameStructure A B Ahat Bhat ∧
        Matrix.IsControllable Ahat Bhat := by
  unfold IsStructurallyControllable; rfl

/-- Every controllable pair `(A, B)` is structurally controllable. -/
theorem isStructurallyControllable_of_isControllable [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (h : Matrix.IsControllable A B) : IsStructurallyControllable A B :=
  ⟨A, B, SameStructure.refl A B, h⟩

/-- Structural controllability is invariant under `SameStructure`. -/
theorem isStructurallyControllable_congr [Fintype V] [DecidableEq V]
    {A₁ B₁ A₂ B₂ : Matrix V V ℝ} (h : SameStructure A₁ B₁ A₂ B₂) :
    IsStructurallyControllable A₁ B₁ ↔ IsStructurallyControllable A₂ B₂ :=
  ⟨fun ⟨Ahat, Bhat, hs, hc⟩ ↦ ⟨Ahat, Bhat, h.symm.trans hs, hc⟩,
   fun ⟨Ahat, Bhat, hs, hc⟩ ↦ ⟨Ahat, Bhat, h.trans hs, hc⟩⟩

/-- Feasibility predicate for Problem `P1`: `S` has cardinality `K` and `(A, B(S))` is
structurally controllable. -/
def IsFeasibleP1 [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (K : ℕ) (S : Finset V) : Prop :=
  S.card = K ∧ IsStructurallyControllable A (actuatorMatrix S)

/-- Definitional unfolding of `IsFeasibleP1`. -/
lemma isFeasibleP1_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (K : ℕ) (S : Finset V) :
    IsFeasibleP1 A K S = (S.card = K ∧ IsStructurallyControllable A (actuatorMatrix S)) := by
  unfold IsFeasibleP1; rfl

/-- Optimality predicate for Problem `P1`: `S` is feasible and minimizes `f` among all
`K`-element structurally controllable actuator sets. -/
def IsOptimalP1 [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (f : Finset V → ℝ) (K : ℕ)
    (S : Finset V) : Prop :=
  IsFeasibleP1 A K S ∧ ∀ S', IsFeasibleP1 A K S' → f S ≤ f S'

/-- Definitional unfolding of `IsOptimalP1`. -/
lemma isOptimalP1_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (f : Finset V → ℝ) (K : ℕ)
    (S : Finset V) :
    IsOptimalP1 A f K S = (IsFeasibleP1 A K S ∧ ∀ S', IsFeasibleP1 A K S' → f S ≤ f S') := by
  unfold IsOptimalP1; rfl

/-- Feasibility predicate for Problem `P2`: for every primary actuator `v ∈ S`, there exists a
backup `b ∈ ℬ` such that `(A, B((S \ {v}) ∪ {b}))` remains structurally controllable. -/
def IsFeasibleP2 [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (S ℬ : Finset V) : Prop :=
  ∀ v ∈ S, ∃ b ∈ ℬ, IsStructurallyControllable A (actuatorMatrix (insert b (S.erase v)))

/-- Definitional unfolding of `IsFeasibleP2`. -/
lemma isFeasibleP2_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (S ℬ : Finset V) :
    IsFeasibleP2 A S ℬ =
      ∀ v ∈ S, ∃ b ∈ ℬ, IsStructurallyControllable A (actuatorMatrix (insert b (S.erase v))) := by
  unfold IsFeasibleP2; rfl

/-- Optimality predicate for Problem `P2`: `ℬ` is feasible for `S` and has minimum cardinality
among all feasible backup sets. -/
def IsOptimalP2 [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (S ℬ : Finset V) : Prop :=
  IsFeasibleP2 A S ℬ ∧ ∀ ℬ', IsFeasibleP2 A S ℬ' → ℬ.card ≤ ℬ'.card

/-- Definitional unfolding of `IsOptimalP2`. -/
lemma isOptimalP2_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (S ℬ : Finset V) :
    IsOptimalP2 A S ℬ =
      (IsFeasibleP2 A S ℬ ∧ ∀ ℬ', IsFeasibleP2 A S ℬ' → ℬ.card ≤ ℬ'.card) := by
  unfold IsOptimalP2; rfl

end ProblemFormulation

/-! ### State digraph, accessibility, and dilation-freeness -/

section GraphCharacterization
variable {V : Type*}

/-- The directed state-interaction graph $G = (V, E)$ associated with
$A \in \mathbb{R}^{V \times V}$, having a directed arc $(v_j, v_i)$ whenever $A_{ij} \neq 0$,
defined via `Matrix.influenceDigraph`. -/
abbrev stateDigraph (A : Matrix V V ℝ) : Digraph V := PaperLib.Matrix.influenceDigraph A

/-- Definitional unfolding of `stateDigraph`. -/
lemma stateDigraph_def (A : Matrix V V ℝ) : stateDigraph A = ⟨fun u v ↦ A v u ≠ 0⟩ :=
  PaperLib.Matrix.influenceDigraph_def A

/-- Adjacency characterization for `stateDigraph A`. -/
@[grind =]
theorem stateDigraph_adj (A : Matrix V V ℝ) (u v : V) : (stateDigraph A).Adj u v ↔ A v u ≠ 0 := by
  rw [stateDigraph_def]

/-- `SameStructure` on `(A, B)` preserves the associated state digraph. -/
theorem stateDigraph_eq_of_sameStructure {A₁ B₁ A₂ B₂ : Matrix V V ℝ}
    (h : SameStructure A₁ B₁ A₂ B₂) : stateDigraph A₁ = stateDigraph A₂ :=
  (PaperLib.Matrix.influenceDigraph_eq_of_mem_samePattern h.1).symm

/-- A system satisfies *accessibility* from `S` in `D` if every node `v : V` is reachable by a
directed walk from some actuator node `s ∈ S`, defined via `Digraph.IsInfluenceable`. -/
abbrev IsAccessible (D : Digraph V) (S : Finset V) : Prop := PaperLib.Digraph.IsInfluenceable D S

/-- Definitional unfolding of `IsAccessible`. -/
lemma isAccessible_def (D : Digraph V) (S : Finset V) :
    IsAccessible D S = ∀ v : V, ∃ s ∈ S, ReflTransGen D.Adj s v :=
  PaperLib.Digraph.isInfluenceable_def D S

/-- Monotonicity of `IsAccessible` under enlarging the actuator set. -/
theorem IsAccessible.mono {D : Digraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂)
    (h : IsAccessible D S₁) : IsAccessible D S₂ :=
  PaperLib.Digraph.IsInfluenceable.mono hsub h

/-- Every node is accessible from `Finset.univ`. -/
theorem isAccessible_univ [Fintype V] (D : Digraph V) : IsAccessible D Finset.univ :=
  PaperLib.Digraph.isInfluenceable_univ D

/-- The actuator-augmented digraph $G'' = (V \cup S'', E \cup E'')$ on `V ⊕ V`, where `Sum.inl v`
represents $v \in V$ and `Sum.inr s` ($s \in S$) represents the actuator copy $v''_s$ with a
single directed arc `(Sum.inr s, Sum.inl s)`. -/
def augDigraph (D : Digraph V) (S : Finset V) : Digraph (V ⊕ V) where
  Adj x y := match x, y with
    | .inl u, .inl v => D.Adj u v
    | .inr s, .inl v => s ∈ S ∧ s = v
    | _, _ => False

/-- In-neighbor set $N(U)$ in $G'' = (V \cup S'', E \cup E'')$ of a subset $U \subseteq V$. -/
noncomputable def augInNeighbors [Fintype V] (D : Digraph V) (S : Finset V)
    (U : Finset V) : Finset (V ⊕ V) := by
  classical
  exact Finset.univ.filter fun x ↦ ∃ u ∈ U, (augDigraph D S).Adj x (.inl u)

/-- Membership in `augInNeighbors D S U`. -/
@[simp]
theorem mem_augInNeighbors [Fintype V] (D : Digraph V) (S U : Finset V) (x : V ⊕ V) :
    x ∈ augInNeighbors D S U ↔ ∃ u ∈ U, (augDigraph D S).Adj x (.inl u) := by
  classical
  simp [augInNeighbors]

/-- State-space in-neighbor finset $\{w \in V \mid \exists u \in U, D.\mathrm{Adj}\;w\;u\}$. -/
noncomputable def stateInNeighbors [Fintype V] (D : Digraph V) (U : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ ∃ u ∈ U, D.Adj w u

/-- Membership in `stateInNeighbors D U`. -/
@[simp]
theorem mem_stateInNeighbors [Fintype V] (D : Digraph V) (U : Finset V) (w : V) :
    w ∈ stateInNeighbors D U ↔ ∃ u ∈ U, D.Adj w u := by
  classical
  simp [stateInNeighbors]

/-- Exact cardinality decomposition of the in-neighbor set $N(U)$ in $G''$ into state
in-neighbors in `D` plus actuator copies in `S ∩ U`. -/
theorem card_augInNeighbors [Fintype V] [DecidableEq V] (D : Digraph V) (S U : Finset V) :
    (augInNeighbors D S U).card = (stateInNeighbors D U).card + (S ∩ U).card := by
  classical
  have hdisj : Disjoint ((stateInNeighbors D U).image Sum.inl) ((S ∩ U).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨w, -, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨s, -, h⟩
    cases h
  have hunion : augInNeighbors D S U =
      (stateInNeighbors D U).image Sum.inl ∪ (S ∩ U).image Sum.inr := by
    ext x
    rw [mem_augInNeighbors, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [mem_stateInNeighbors]
    cases x with
    | inl w =>
      simp [augDigraph]
    | inr s =>
      simp only [augDigraph, reduceCtorEq, and_false, exists_false, false_or,
        Sum.inr.injEq, exists_eq_right, Finset.mem_inter]
      exact ⟨fun ⟨u, hu, hs, hsu⟩ ↦ ⟨hsu ▸ hs, hsu ▸ hu⟩, fun ⟨hs, hu⟩ ↦ ⟨s, hu, hs, rfl⟩⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- A system is *dilation-free* if in $G'' = (V \cup S'', E \cup E'')$, every subset $U \subseteq V$
satisfies $|N(U)| \ge |U|$. -/
def IsDilationFree [Fintype V] (D : Digraph V) (S : Finset V) : Prop :=
  ∀ U : Finset V, U.card ≤ (augInNeighbors D S U).card

/-- Definitional unfolding of `IsDilationFree`. -/
lemma isDilationFree_def [Fintype V] (D : Digraph V) (S : Finset V) :
    IsDilationFree D S = ∀ U : Finset V, U.card ≤ (augInNeighbors D S U).card := by
  unfold IsDilationFree; rfl

/-- Characterization of `IsDilationFree` via state in-neighbors and `S ∩ U`. -/
theorem isDilationFree_iff_card [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V) :
    IsDilationFree D S ↔
      ∀ U : Finset V, U.card ≤ (stateInNeighbors D U).card + (S ∩ U).card := by
  simp only [IsDilationFree, card_augInNeighbors]

/-- Dilation-freeness is upward-closed under enlarging the actuator set `S`. -/
theorem IsDilationFree.mono [Fintype V] {D : Digraph V} {S₁ S₂ : Finset V}
    (hsub : S₁ ⊆ S₂) (h : IsDilationFree D S₁) : IsDilationFree D S₂ := by
  classical
  rw [isDilationFree_iff_card] at h ⊢
  intro U
  exact (h U).trans (Nat.add_le_add_left
    (Finset.card_le_card (Finset.inter_subset_inter_right hsub)) (stateInNeighbors D U).card)

/-- Placing actuators on all vertices `Finset.univ` is always dilation-free. -/
theorem isDilationFree_univ [Fintype V] (D : Digraph V) : IsDilationFree D Finset.univ := by
  classical
  rw [isDilationFree_iff_card]
  intro U
  simp only [Finset.univ_inter]
  exact Nat.le_add_left _ _

end GraphCharacterization

end Papers.arxiv_2104_01850
