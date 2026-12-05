module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Definitions for Principal Eigenvector Ratios

Paper-specific graph constructions (`kiteGraph`), single-edge perturbations (`addEdge`, `delEdge`),
asymptotic growth-rate predicates (`IsPolyBoundedSeq`, `IsExponentialSeq`, `IsFactorialSeq`),
pendant paths (`IsPendantPath`), and spectral-gap expanders (`IsEpsilonExpander`) for
Yueheng Zhang's "On the principal eigenvector of a graph" (`arXiv:2107.14421`).
-/

public section

namespace Papers.arxiv_2107_14421

/-! ### 1. Kite graphs -/

/-- The kite graph $P_r \cdot K_s$ attaching an $r$-vertex path (`Fin r`) at its terminal vertex
`Sum.inl ⟨r - 1, _⟩` to an $s$-clique (`Fin (s - 1)` plus the attachment vertex). -/
def kiteGraph (r s : ℕ) : SimpleGraph (Fin r ⊕ Fin (s - 1)) where
  Adj x y := match x, y with
    | .inl a, .inl b => (SimpleGraph.pathGraph r).Adj a b
    | .inr a, .inr b => a ≠ b
    | .inl a, .inr _ => a.val + 1 = r
    | .inr _, .inl b => b.val + 1 = r
  symm.symm x y := by cases x <;> cases y <;> simp [SimpleGraph.adj_comm, ne_comm]
  loopless.irrefl x := by cases x <;> simp

/-- Definitional unfolding of `kiteGraph`. -/
theorem kiteGraph_def (r s : ℕ) :
    kiteGraph r s =
      { Adj := fun x y ↦ match x, y with
          | .inl a, .inl b => (SimpleGraph.pathGraph r).Adj a b
          | .inr a, .inr b => a ≠ b
          | .inl a, .inr _ => a.val + 1 = r
          | .inr _, .inl b => b.val + 1 = r
        symm.symm := fun x y h ↦ by
          cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm, ne_comm]
        loopless.irrefl := fun x h ↦ by cases x <;> simp_all } := by rfl

/-- Adjacency between two path vertices in `kiteGraph r s`. -/
@[simp, grind =]
theorem kiteGraph_adj_inl_inl {r s : ℕ} (a b : Fin r) :
    (kiteGraph r s).Adj (Sum.inl a) (Sum.inl b) ↔ (SimpleGraph.pathGraph r).Adj a b := by rfl

/-- Adjacency between two clique vertices in `kiteGraph r s`. -/
@[simp, grind =]
theorem kiteGraph_adj_inr_inr {r s : ℕ} (a b : Fin (s - 1)) :
    (kiteGraph r s).Adj (Sum.inr a) (Sum.inr b) ↔ a ≠ b := by rfl

/-- Adjacency from a path vertex to a clique vertex in `kiteGraph r s`. -/
@[simp, grind =]
theorem kiteGraph_adj_inl_inr {r s : ℕ} (a : Fin r) (b : Fin (s - 1)) :
    (kiteGraph r s).Adj (Sum.inl a) (Sum.inr b) ↔ a.val + 1 = r := by rfl

/-- Adjacency from a clique vertex to a path vertex in `kiteGraph r s`. -/
@[simp, grind =]
theorem kiteGraph_adj_inr_inl {r s : ℕ} (a : Fin (s - 1)) (b : Fin r) :
    (kiteGraph r s).Adj (Sum.inr a) (Sum.inl b) ↔ b.val + 1 = r := by rfl

/-- Decidable adjacency relation for `kiteGraph r s`. -/
instance instDecidableRelKiteGraphAdj (r s : ℕ) : DecidableRel (kiteGraph r s).Adj :=
  fun x y ↦ match x, y with
    | .inl a, .inl b => inferInstanceAs (Decidable ((SimpleGraph.pathGraph r).Adj a b))
    | .inr a, .inr b => inferInstanceAs (Decidable (a ≠ b))
    | .inl a, .inr _ => inferInstanceAs (Decidable (a.val + 1 = r))
    | .inr _, .inl b => inferInstanceAs (Decidable (b.val + 1 = r))

/-! ### 2. Single-edge addition -/

/-- The graph obtained from `G` by adding the undirected edge `{u, v}`. -/
def addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Definitional unfolding of `addEdge`. -/
theorem addEdge_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    addEdge G u v = G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by rfl

/-- Characterization of adjacency in `addEdge G u v`. -/
@[simp, grind =]
theorem addEdge_adj {V : Type*} {G : SimpleGraph V} {u v x y : V} :
    (addEdge G u v).Adj x y ↔
      G.Adj x y ∨ (u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := by
  simp only [addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  constructor
  · rintro (h | ⟨hpair, hne⟩)
    · exact Or.inl h
    · right
      refine ⟨?_, hpair⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
  · rintro (h | ⟨hne, hpair⟩)
    · exact Or.inl h
    · right
      refine ⟨hpair, ?_⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm

/-- Decidable adjacency relation for `addEdge G u v`. -/
instance instDecidableRelAddEdgeAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (addEdge G u v).Adj :=
  fun _ _ ↦ decidable_of_iff' _ addEdge_adj

/-! ### 3. Single-edge deletion -/

/-- The graph obtained from `G` by deleting the undirected edge `{u, v}`. -/
def delEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G.deleteEdges {s(u, v)}

/-- Definitional unfolding of `delEdge`. -/
theorem delEdge_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    delEdge G u v = G.deleteEdges {s(u, v)} := by rfl

/-- Characterization of adjacency in `delEdge G u v`. -/
@[simp, grind =]
theorem delEdge_adj {V : Type*} {G : SimpleGraph V} {u v x y : V} :
    (delEdge G u v).Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) :=
  SimpleGraph.deleteEdges_adj

/-- Decidable adjacency relation for `delEdge G u v`. -/
instance instDecidableRelDelEdgeAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (delEdge G u v).Adj :=
  fun _ _ ↦ decidable_of_iff' _ delEdge_adj

/-! ### 4. Asymptotic growth-rate predicates -/

/-- `γ` is polynomially bounded in vertex counts `n` if `γ i < (n i : ℝ) ^ c` eventually. -/
def IsPolyBoundedSeq (n : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, ∃ N : ℕ, ∀ i, N ≤ i → γ i < (n i : ℝ) ^ c

/-- Definitional unfolding of `IsPolyBoundedSeq`. -/
theorem isPolyBoundedSeq_def :
    IsPolyBoundedSeq = fun (n : ℕ → ℕ) (γ : ℕ → ℝ) ↦
      ∃ c : ℝ, ∃ N : ℕ, ∀ i, N ≤ i → γ i < (n i : ℝ) ^ c := by rfl

/-- Characterization of `IsPolyBoundedSeq`. -/
@[simp, grind =]
theorem isPolyBoundedSeq_iff (n : ℕ → ℕ) (γ : ℕ → ℝ) :
    IsPolyBoundedSeq n γ ↔ ∃ c : ℝ, ∃ N : ℕ, ∀ i, N ≤ i → γ i < (n i : ℝ) ^ c := by rfl

/-- `γ` has exponential growth in vertex counts `n` if `a ^ (n i) ≤ γ i` eventually for `a > 1`. -/
def IsExponentialSeq (n : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  ∃ a : ℝ, 1 < a ∧ ∃ N : ℕ, ∀ i, N ≤ i → a ^ (n i) ≤ γ i

/-- Definitional unfolding of `IsExponentialSeq`. -/
theorem isExponentialSeq_def :
    IsExponentialSeq = fun (n : ℕ → ℕ) (γ : ℕ → ℝ) ↦
      ∃ a : ℝ, 1 < a ∧ ∃ N : ℕ, ∀ i, N ≤ i → a ^ (n i) ≤ γ i := by rfl

/-- Characterization of `IsExponentialSeq`. -/
@[simp, grind =]
theorem isExponentialSeq_iff (n : ℕ → ℕ) (γ : ℕ → ℝ) :
    IsExponentialSeq n γ ↔ ∃ a : ℝ, 1 < a ∧ ∃ N : ℕ, ∀ i, N ≤ i → a ^ (n i) ≤ γ i := by rfl

/-- `γ` has factorial growth in vertex counts `n` if `(n i) ^ (c * n i) ≤ γ i` eventually. -/
def IsFactorialSeq (n : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ i, N ≤ i → (n i : ℝ) ^ (c * (n i : ℝ)) ≤ γ i

/-- Definitional unfolding of `IsFactorialSeq`. -/
theorem isFactorialSeq_def :
    IsFactorialSeq = fun (n : ℕ → ℕ) (γ : ℕ → ℝ) ↦
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ i, N ≤ i → (n i : ℝ) ^ (c * (n i : ℝ)) ≤ γ i := by rfl

/-- Characterization of `IsFactorialSeq`. -/
@[simp, grind =]
theorem isFactorialSeq_iff (n : ℕ → ℕ) (γ : ℕ → ℝ) :
    IsFactorialSeq n γ ↔
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ i, N ≤ i → (n i : ℝ) ^ (c * (n i : ℝ)) ≤ γ i := by rfl

/-! ### 5. Pendant paths -/

/-- A pendant path `p 0, ..., p (k - 1)` of length `k ≥ 1` in a locally finite graph `G`. -/
def IsPendantPath {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (p : ℕ → V) (k : ℕ) : Prop :=
  1 ≤ k ∧ Set.InjOn p (Set.Iio k) ∧ (∀ j, j + 1 < k → G.Adj (p j) (p (j + 1))) ∧
    (2 ≤ k → G.degree (p 0) = 1) ∧ (∀ j, 0 < j → j + 1 < k → G.degree (p j) = 2)

/-- Definitional unfolding of `IsPendantPath`. -/
theorem isPendantPath_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (p : ℕ → V) (k : ℕ) :
    IsPendantPath G p k =
      (1 ≤ k ∧ Set.InjOn p (Set.Iio k) ∧ (∀ j, j + 1 < k → G.Adj (p j) (p (j + 1))) ∧
        (2 ≤ k → G.degree (p 0) = 1) ∧ (∀ j, 0 < j → j + 1 < k → G.degree (p j) = 2)) := by rfl

/-- Characterization of `IsPendantPath`. -/
@[simp, grind =]
theorem isPendantPath_iff {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (p : ℕ → V) (k : ℕ) :
    IsPendantPath G p k ↔
      1 ≤ k ∧ Set.InjOn p (Set.Iio k) ∧ (∀ j, j + 1 < k → G.Adj (p j) (p (j + 1))) ∧
        (2 ≤ k → G.degree (p 0) = 1) ∧ (∀ j, 0 < j → j + 1 < k → G.degree (p j) = 2) := by rfl

/-! ### 6. Multiplicative spectral-gap expanders -/

/-- A finite `d`-regular graph `G` is an `ε`-expander (`0 < ε < 1`) if `ε * d ≤ a(G)`. -/
def IsEpsilonExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (ε : ℝ) : Prop :=
  let _ := Classical.decRel G.Adj
  0 < ε ∧ ε < 1 ∧ G.IsRegularOfDegree d ∧ ε * (d : ℝ) ≤ G.algebraicConnectivity

/-- Definitional unfolding of `IsEpsilonExpander`. -/
theorem isEpsilonExpander_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (ε : ℝ) :
    IsEpsilonExpander G d ε =
      (let _ := Classical.decRel G.Adj
       0 < ε ∧ ε < 1 ∧ G.IsRegularOfDegree d ∧ ε * (d : ℝ) ≤ G.algebraicConnectivity) := by rfl

/-- Characterization of `IsEpsilonExpander` for any locally finite instance. -/
@[simp, grind =]
theorem isEpsilonExpander_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) (ε : ℝ) :
    IsEpsilonExpander G d ε ↔
      0 < ε ∧ ε < 1 ∧ G.IsRegularOfDegree d ∧ ε * (d : ℝ) ≤ G.algebraicConnectivity := by
  dsimp only [IsEpsilonExpander]; convert Iff.rfl

end Papers.arxiv_2107_14421
