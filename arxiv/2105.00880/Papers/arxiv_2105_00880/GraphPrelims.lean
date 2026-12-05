module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2105_00880.ZeroRangeDefs

/-!
# Circuits, Lattice Digraphs, and Reinforcement Function Classes

This module formalizes the graph-theoretic preliminaries of Section 2.2--2.4 (undirected and
directed circuits modulo rotation, circuit counts $C(D)$, and the $N$-particle lattice digraph
$D^N$) together with the reinforcement function classes $\mathcal{P}_{\le}$, $\mathcal{P}_{\ge}$,
the shift-boundedness hypothesis, $\Upsilon^\pm$, the flow-sequence space $\Phi$ (Definition 4.2),
and the summable-dominance condition from Section 4 of Dirk Erhard and Guilherme
Reis, *Stochastic processes with competing reinforcements*, `arXiv:2105.00880` (*Ann. Appl.
Probab.*, DOI `10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.UndirectedCircuit`: simple cycles of `G : SimpleGraph V` identified up
  to rotation and reversal via their edge sets, with `vertexSet` and `edgeSet`.
- `Papers.arxiv_2105_00880.DirectedCircuit`, `circuitCount`: directed simple cycles of
  `D : Digraph V` modulo cyclic rotation (`List.isRotated_setoid`), and total circuit count $C(D)$.
- `Papers.arxiv_2105_00880.latticeDigraph`: $N$-particle lattice digraph $D^N = (V^N, \vec{E}^N)$
  where exactly one coordinate steps along an arc of $D$.
- `Papers.arxiv_2105_00880.MemPLe`, `MemPGe`, `ShiftBounded`: function classes
  $\mathcal{P}_{\le}$, $\mathcal{P}_{\ge}$, and bounded-shift growth.
- `Papers.arxiv_2105_00880.upsilonPlus`, `upsilonMinus`, `IsPhiSeq`, `SatisfiesA2`: directional
  weights $\Upsilon^\pm(\phi)$, flow sequences $\Phi$, and uniform series bound.

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Sections 2.2--2.4 and Section 4.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level formalization notes.
-/

public section

namespace Papers.arxiv_2105_00880

open scoped ENNReal

/-! ### Section 2.3: Undirected Circuits of a `SimpleGraph` -/

section UndirectedCircuits

variable {V : Type*}

/-- Predicate that `E₀ ⊆ G.edgeSet` is the edge set of a simple cycle in `G`. Identifying simple
cycles by their edge set canonically quotients out choice of basepoint, cyclic rotation, and
orientation reversal. -/
def IsUndirectedCircuitEdges (G : SimpleGraph V) (E₀ : Set (Sym2 V)) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ {e : Sym2 V | e ∈ c.edges} = E₀

theorem isUndirectedCircuitEdges_def (G : SimpleGraph V) (E₀ : Set (Sym2 V)) :
    IsUndirectedCircuitEdges G E₀ ↔
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ {e : Sym2 V | e ∈ c.edges} = E₀ := by rfl

/-- An undirected circuit of `G : SimpleGraph V` (a simple cycle of length at least `3`, modulo
rotation and reversal), represented canonically by its edge set `edgeSet : Set (Sym2 V)`. -/
@[ext]
structure UndirectedCircuit (G : SimpleGraph V) : Type _ where
  /-- The underlying set of undirected edges of the circuit. -/
  edgeSet : Set (Sym2 V)
  /-- Witness that `edgeSet` arises from a simple cycle walk in `G`. -/
  isCircuitEdges : IsUndirectedCircuitEdges G edgeSet

theorem UndirectedCircuit.edgeSet_injective {G : SimpleGraph V} :
    Function.Injective (UndirectedCircuit.edgeSet (G := G)) :=
  fun _ _ h ↦ UndirectedCircuit.ext h

instance instFiniteUndirectedCircuit [Finite V] (G : SimpleGraph V) :
    Finite (UndirectedCircuit G) :=
  Finite.of_injective UndirectedCircuit.edgeSet UndirectedCircuit.edgeSet_injective

/-- Vertex set $V(C) \subseteq V$ of an undirected circuit `C`, consisting of all endpoints of
edges in `C.edgeSet`. -/
def UndirectedCircuit.vertexSet {G : SimpleGraph V} (C : UndirectedCircuit G) : Set V :=
  {v : V | ∃ e ∈ C.edgeSet, v ∈ e}

theorem UndirectedCircuit.mem_vertexSet_iff {G : SimpleGraph V} {C : UndirectedCircuit G} {v : V} :
    v ∈ C.vertexSet ↔ ∃ e ∈ C.edgeSet, v ∈ e := by rfl

/-- Construct the undirected circuit associated to a `SimpleGraph.Walk.IsCycle`. -/
def UndirectedCircuit.ofWalk {G : SimpleGraph V} {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    UndirectedCircuit G :=
  ⟨{e : Sym2 V | e ∈ c.edges}, u, c, hc, rfl⟩

@[simp]
theorem UndirectedCircuit.edgeSet_ofWalk {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) :
    (ofWalk c hc).edgeSet = {e : Sym2 V | e ∈ c.edges} := by rfl

theorem UndirectedCircuit.exists_walk {G : SimpleGraph V} (C : UndirectedCircuit G) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ {e : Sym2 V | e ∈ c.edges} = C.edgeSet :=
  C.isCircuitEdges

theorem UndirectedCircuit.edgeSet_subset {G : SimpleGraph V} (C : UndirectedCircuit G) :
    C.edgeSet ⊆ G.edgeSet := by
  rcases C.exists_walk with ⟨u, c, _, h⟩
  rw [← h]
  intro e he
  exact c.edges_subset_edgeSet he

private theorem walk_mem_support_of_mem_edges {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    {e : Sym2 V} (he : e ∈ p.edges) {v : V} (hv : v ∈ e) : v ∈ p.support := by
  induction p with
  | nil => simp at he
  | @cons x y z _ q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with rfl | he'
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (q.start_mem_support)
    · exact Or.inr (ih he')

private theorem walk_exists_mem_edges_of_mem_support {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : ¬ p.Nil) {v : V} (hv : v ∈ p.support) : ∃ e ∈ p.edges, v ∈ e := by
  induction p with
  | nil => cases hp SimpleGraph.Walk.Nil.nil
  | @cons x y z hadj q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨s(v, y), by simp, Sym2.mem_mk_left v y⟩
    · cases q with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv'
        subst hv'
        exact ⟨s(x, v), by simp, Sym2.mem_mk_right x v⟩
      | cons _ _ =>
        rcases ih (by simp) hv' with ⟨e, he, hve⟩
        exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

/-- For any cycle walk `c` representing `C`, `C.vertexSet` coincides with `{v | v ∈ c.support}`. -/
theorem UndirectedCircuit.vertexSet_ofWalk {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) :
    (ofWalk c hc).vertexSet = {v : V | v ∈ c.support} := by
  ext v
  rw [mem_vertexSet_iff, edgeSet_ofWalk]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨e, he, hve⟩ ↦ walk_mem_support_of_mem_edges c he hve,
    walk_exists_mem_edges_of_mem_support c hc.not_nil⟩

/-- `G` has at least one undirected circuit if and only if `G` is not acyclic. -/
theorem nonempty_undirectedCircuit_iff {G : SimpleGraph V} :
    Nonempty (UndirectedCircuit G) ↔ ¬ G.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  push Not
  constructor
  · rintro ⟨C⟩
    rcases C.exists_walk with ⟨u, c, hc, _⟩
    exact ⟨u, c, hc⟩
  · rintro ⟨u, c, hc⟩
    exact ⟨UndirectedCircuit.ofWalk c hc⟩

end UndirectedCircuits

/-! ### Section 2.3: Directed Circuits and Circuit Count $C(D)$ -/

section DirectedCircuits

variable {V : Type*}

/-- Setoid identifying two directed cycle lists in `D : Digraph V` when one is obtained from the
other by a cyclic rotation (`List.IsRotated`, `ER_Polynomial_Reinforcement_RW-R2.tex`, line 537). -/
def directedCycleSetoid (D : Digraph V) : Setoid {C : List V // D.IsDirectedCycle C} where
  r C₁ C₂ := C₁.1 ~r C₂.1
  iseqv :=
    { refl := fun C ↦ List.IsRotated.refl C.1
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- A directed circuit of `D : Digraph V`: an equivalence class of directed simple cycles modulo
cyclic rotation. -/
@[ext]
structure DirectedCircuit (D : Digraph V) : Type _ where
  /-- The equivalence class in `Quotient (directedCycleSetoid D)`. -/
  toQuot : Quotient (directedCycleSetoid D)

/-- Project a directed cycle list `C` with `D.IsDirectedCycle C` to its rotation class in
`DirectedCircuit D`. -/
def DirectedCircuit.ofList {D : Digraph V} (C : List V) (hC : D.IsDirectedCycle C) :
    DirectedCircuit D :=
  ⟨Quotient.mk (directedCycleSetoid D) ⟨C, hC⟩⟩

/-- Vertex set $V(C) \subseteq V$ of a directed circuit `C`. -/
def DirectedCircuit.vertexSet {D : Digraph V} (C : DirectedCircuit D) : Set V :=
  Quotient.liftOn C.toQuot (fun L ↦ {v : V | v ∈ L.1}) fun _ _ hrot ↦ by
    ext v; exact hrot.mem_iff

@[simp]
theorem DirectedCircuit.vertexSet_ofList {D : Digraph V} (L : List V) (hL : D.IsDirectedCycle L) :
    (ofList L hL).vertexSet = {v : V | v ∈ L} := by rfl

/-- Directed arc set of a list `L : List V`, consisting of consecutive pairs `(u, v)` along the
cyclic wraparound `L.zip (L.rotate 1)`. -/
def cycleListArcSet (L : List V) : Set (V × V) :=
  {p : V × V | p ∈ L.zip (L.rotate 1)}

theorem mem_cycleListArcSet_iff {L : List V} {p : V × V} :
    p ∈ cycleListArcSet L ↔ p ∈ L.zip (L.rotate 1) := by rfl

private theorem zip_rotate_one_rotate (L : List V) (k : ℕ) :
    (L.rotate k).zip ((L.rotate k).rotate 1) = (L.zip (L.rotate 1)).rotate k := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hlen : L.length ≠ 0 := by
      simp only [List.length_zip, List.length_rotate, min_self] at hi₁
      omega
    simp only [List.length_zip, List.length_rotate, min_self] at hi₁ hi₂
    simp only [List.getElem_zip, List.getElem_rotate, List.length_zip, List.length_rotate,
      min_self]
    refine Prod.ext rfl ?_
    have hidx : ((i + 1) % L.length + k) % L.length = ((i + k) % L.length + 1) % L.length := by
      have h1 : (i + 1) % L.length + k ≡ i + 1 + k [MOD L.length] :=
        (Nat.mod_modEq (i + 1) L.length).add_right k
      have h2 : i + 1 + k ≡ i + k + 1 [MOD L.length] := by rw [Nat.add_right_comm]
      have h3 : (i + k) % L.length + 1 ≡ i + k + 1 [MOD L.length] :=
        (Nat.mod_modEq (i + k) L.length).add_right 1
      exact (h1.trans h2).trans h3.symm
    simp_rw [hidx]

/-- Directed arc set $\vec{E}(C) \subseteq V \times V$ of a directed circuit `C`, well-defined
modulo cyclic rotation. -/
def DirectedCircuit.arcSet {D : Digraph V} (C : DirectedCircuit D) : Set (V × V) :=
  Quotient.liftOn C.toQuot (fun L ↦ cycleListArcSet L.1) fun L₁ L₂ hrot ↦ by
    rcases hrot with ⟨k, hk⟩
    ext p
    simp only [mem_cycleListArcSet_iff, ← hk, zip_rotate_one_rotate]
    exact List.mem_rotate.symm

@[simp]
theorem DirectedCircuit.arcSet_ofList {D : Digraph V} (L : List V) (hL : D.IsDirectedCycle L) :
    (ofList L hL).arcSet = cycleListArcSet L := by rfl

/-- Total number of directed circuits $C(D)$ in a directed graph `D`
(`ER_Polynomial_Reinforcement_RW-R2.tex`, Section 2.3, line 538). -/
noncomputable def circuitCount (D : Digraph V) : ℕ :=
  Nat.card (DirectedCircuit D)

theorem circuitCount_def (D : Digraph V) : circuitCount D = Nat.card (DirectedCircuit D) := by rfl

end DirectedCircuits

/-! ### Section 2.4: Lattice Version $D^N$ of a Directed Graph -/

section LatticeDigraph

variable {V : Type*}

/-- Lattice digraph $D^N = (V^N, \vec{E}^N)$ of dimension $N$ associated to `D : Digraph V`:
$(\vec{v}, \vec{w}) \in \vec{E}^N$ iff there exists a walker index $j \in \mathrm{Fin}\,N$ such
that $v_i = w_i$ for all $i \neq j$ and $(v_j, w_j)$ is a directed arc of `D`
(`ER_Polynomial_Reinforcement_RW-R2.tex`, Section 2.4, lines 548--558). -/
def latticeDigraph (D : Digraph V) (N : ℕ) : Digraph (Fin N → V) where
  Adj v w := ∃ j : Fin N, (∀ i : Fin N, i ≠ j → v i = w i) ∧ D.Adj (v j) (w j)

@[simp]
theorem latticeDigraph_adj {D : Digraph V} {N : ℕ} {v w : Fin N → V} :
    (latticeDigraph D N).Adj v w ↔
      ∃ j : Fin N, (∀ i : Fin N, i ≠ j → v i = w i) ∧ D.Adj (v j) (w j) := by rfl

/-- In a loopless digraph `D`, an edge $(\vec{v}, \vec{w})$ in $D^N$ uniquely determines the
jumping walker coordinate `j`. -/
theorem latticeDigraph_unique_coord {D : Digraph V} (hloop : D.IsLoopless) {N : ℕ}
    {v w : Fin N → V} {j₁ j₂ : Fin N}
    (h₁ : (∀ i, i ≠ j₁ → v i = w i) ∧ D.Adj (v j₁) (w j₁))
    (h₂ : (∀ i, i ≠ j₂ → v i = w i) ∧ D.Adj (v j₂) (w j₂)) :
    j₁ = j₂ := by
  by_contra hne
  have heq : v j₁ = w j₁ := h₂.1 j₁ hne
  exact hloop.ne_of_adj h₁.2 heq

end LatticeDigraph

/-! ### Section 4: Reinforcement Classes $\mathcal{P}_{\le}$, $\mathcal{P}_{\ge}$, Shift Bound,
$\Upsilon^\pm$, Flow Space $\Phi$, and Condition (4.5) -/

/-- Reinforcement class $\mathcal{P}_{\le}$ (`\label{eq:defF}`, line 928): strictly positive
functions $f : \mathbb{N} \to (0, \infty)$ such that for every arity $i \ge 1$ there exists a
constant $C_i > 0$ satisfying $\sum_{j=1}^i f(a_j) \le C_i f(\sum_{j=1}^i a_j)$ for all
$a \in \mathbb{N}^i$. -/
def MemPLe (f : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < f k) ∧
    ∀ i : ℕ, 1 ≤ i → ∃ C > 0, ∀ a : Fin i → ℕ, ∑ j : Fin i, f (a j) ≤ C * f (∑ j : Fin i, a j)

theorem memPLe_def (f : ℕ → ℝ) :
    MemPLe f ↔
      (∀ k : ℕ, 0 < f k) ∧
        ∀ i : ℕ, 1 ≤ i →
          ∃ C > 0, ∀ a : Fin i → ℕ, ∑ j : Fin i, f (a j) ≤ C * f (∑ j : Fin i, a j) := by rfl

/-- Reinforcement class $\mathcal{P}_{\ge}$ (line 934): strictly positive functions
$f : \mathbb{N} \to (0, \infty)$ such that for every arity $i \ge 1$ there exists $c_i > 0$
satisfying $c_i f(\sum_{j=1}^i a_j) \le \sum_{j=1}^i f(a_j)$ for all $a \in \mathbb{N}^i$. -/
def MemPGe (f : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < f k) ∧
    ∀ i : ℕ, 1 ≤ i → ∃ c > 0, ∀ a : Fin i → ℕ, c * f (∑ j : Fin i, a j) ≤ ∑ j : Fin i, f (a j)

theorem memPGe_def (f : ℕ → ℝ) :
    MemPGe f ↔
      (∀ k : ℕ, 0 < f k) ∧
        ∀ i : ℕ, 1 ≤ i →
          ∃ c > 0, ∀ a : Fin i → ℕ, c * f (∑ j : Fin i, a j) ≤ ∑ j : Fin i, f (a j) := by rfl

/-- Bounded-shift growth condition (`\label{eq:extraW2}`, line 937): there exists $C > 0$ such that
for all $M \in \llbracket -N, +N \rrbracket$ and $n \in \mathbb{N}$ with $n + M \ge 0$,
$W_2(n + M) \le C W_2(n)$. -/
def ShiftBounded (W₂ : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ C > 0, ∀ (n : ℕ) (M : ℤ),
    -(N : ℤ) ≤ M ∧ M ≤ N → 0 ≤ (n : ℤ) + M → W₂ ((n : ℤ) + M).toNat ≤ C * W₂ n

theorem shiftBounded_def (W₂ : ℕ → ℝ) (N : ℕ) :
    ShiftBounded W₂ N ↔
      ∃ C > 0, ∀ (n : ℕ) (M : ℤ),
        -(N : ℤ) ≤ M ∧ M ≤ N → 0 ≤ (n : ℤ) + M → W₂ ((n : ℤ) + M).toNat ≤ C * W₂ n := by rfl

/-- Equivalent symmetric formulation of `ShiftBounded W₂ N`: $W_2(m) \le C W_2(n)$ whenever
$|m - n| \le N$. -/
theorem shiftBounded_iff_abs_sub_le (W₂ : ℕ → ℝ) (N : ℕ) :
    ShiftBounded W₂ N ↔
      ∃ C > 0, ∀ m n : ℕ, |(m : ℤ) - (n : ℤ)| ≤ N → W₂ m ≤ C * W₂ n := by
  rw [shiftBounded_def]
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun m n hmn ↦ ?_⟩
    rw [abs_le] at hmn
    have hpos : 0 ≤ (n : ℤ) + ((m : ℤ) - (n : ℤ)) := by omega
    have hto : ((n : ℤ) + ((m : ℤ) - (n : ℤ))).toNat = m := by omega
    simpa [hto] using h n ((m : ℤ) - (n : ℤ)) hmn hpos
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun n M hM hnn ↦ ?_⟩
    apply h ((n : ℤ) + M).toNat n
    rw [abs_le]
    omega

/-- Positive-crossing weight sum $\Upsilon^+(\phi) = \sum_{i : \phi(i) > 0} W_1(\phi(i))$
(`\label{eq:Upsilon}`, line 957). -/
def upsilonPlus (W₁ : ℕ → ℝ) {d : ℕ} (φ : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, if 0 < φ i then W₁ (φ i).toNat else 0

theorem upsilonPlus_def (W₁ : ℕ → ℝ) {d : ℕ} (φ : Fin d → ℤ) :
    upsilonPlus W₁ φ = ∑ i : Fin d, if 0 < φ i then W₁ (φ i).toNat else 0 := by rfl

/-- Nonpositive-crossing weight sum $\Upsilon^-(\phi) = \sum_{i : \phi(i) \le 0} W_2(-\phi(i))$
(`\label{eq:Upsilon}`, line 958). -/
def upsilonMinus (W₂ : ℕ → ℝ) {d : ℕ} (φ : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, if φ i ≤ 0 then W₂ (-φ i).toNat else 0

theorem upsilonMinus_def (W₂ : ℕ → ℝ) {d : ℕ} (φ : Fin d → ℤ) :
    upsilonMinus W₂ φ = ∑ i : Fin d, if φ i ≤ 0 then W₂ (-φ i).toNat else 0 := by rfl

/-- Definition 4.2 (`\label{def:Phi}`, lines 982--992): a sequence $(\phi_n)_{n \ge 0}$ in
$\mathbb{Z}^d$ belongs to $\Phi$ (for fixed dimension $d$ and walker count $N$) if the flow bound
$\sum_{j=1}^d \phi_n(j) \in \llbracket -N, +N \rrbracket$ holds at every time $n$, and at each step
$n \to n + 1$ some positive coordinate $j_1$ increases by $1$, some nonpositive coordinate $j_2$
decreases by $1$, and all remaining coordinates stay unchanged. -/
def IsPhiSeq (N d : ℕ) (φ : ℕ → Fin d → ℤ) : Prop :=
  (∀ n : ℕ, -(N : ℤ) ≤ ∑ j : Fin d, φ n j ∧ ∑ j : Fin d, φ n j ≤ N) ∧
    ∀ n : ℕ, ∃ j₁ j₂ : Fin d,
      0 < φ n j₁ ∧ φ (n + 1) j₁ = φ n j₁ + 1 ∧
      φ n j₂ ≤ 0 ∧ φ (n + 1) j₂ = φ n j₂ - 1 ∧
      ∀ j : Fin d, j ≠ j₁ → j ≠ j₂ → φ (n + 1) j = φ n j

theorem isPhiSeq_def (N d : ℕ) (φ : ℕ → Fin d → ℤ) :
    IsPhiSeq N d φ ↔
      (∀ n : ℕ, -(N : ℤ) ≤ ∑ j : Fin d, φ n j ∧ ∑ j : Fin d, φ n j ≤ N) ∧
        ∀ n : ℕ, ∃ j₁ j₂ : Fin d,
          0 < φ n j₁ ∧ φ (n + 1) j₁ = φ n j₁ + 1 ∧
          φ n j₂ ≤ 0 ∧ φ (n + 1) j₂ = φ n j₂ - 1 ∧
          ∀ j : Fin d, j ≠ j₁ → j ≠ j₂ → φ (n + 1) j = φ n j := by rfl

theorem IsPhiSeq.two_le_dim {N d : ℕ} {φ : ℕ → Fin d → ℤ} (hφ : IsPhiSeq N d φ) : 2 ≤ d := by
  rcases hφ.2 0 with ⟨j₁, j₂, hj₁, _, hj₂, _, _⟩
  have hne : j₁ ≠ j₂ := by
    intro h; subst h; omega
  have hcard : 1 < Fintype.card (Fin d) :=
    Fintype.one_lt_card_iff.mpr ⟨j₁, j₂, hne⟩
  simp only [Fintype.card_fin] at hcard
  omega

theorem IsPhiSeq.upsilonPlus_pos {N d : ℕ} {φ : ℕ → Fin d → ℤ} (hφ : IsPhiSeq N d φ)
    {W₁ : ℕ → ℝ} (hW₁ : ∀ k, 0 < W₁ k) (n : ℕ) :
    0 < upsilonPlus W₁ (φ n) := by
  rcases hφ.2 n with ⟨j₁, _, hj₁, _, _, _, _⟩
  rw [upsilonPlus_def]
  have hnn : ∀ i : Fin d, (0 : ℝ) ≤ if 0 < φ n i then W₁ (φ n i).toNat else 0 := fun i ↦ by
    split_ifs
    · exact (hW₁ _).le
    · exact le_rfl
  have hle : (if 0 < φ n j₁ then W₁ (φ n j₁).toNat else 0) ≤
      ∑ i : Fin d, if 0 < φ n i then W₁ (φ n i).toNat else 0 :=
    Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j₁)
  have hpos : 0 < (if 0 < φ n j₁ then W₁ (φ n j₁).toNat else 0) := by
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj₁ h)]
    exact hW₁ _
  exact hpos.trans_le hle

theorem IsPhiSeq.upsilonMinus_nonneg {d : ℕ} (φ : Fin d → ℤ) {W₂ : ℕ → ℝ}
    (hW₂ : ∀ k, 0 < W₂ k) :
    0 ≤ upsilonMinus W₂ φ := by
  rw [upsilonMinus_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact (hW₂ _).le
  · exact le_rfl

/-- Uniform summable-dominance condition (`\label{eq:A2}`, line 997):
$\sup_{\phi \in \Phi} \sum_{n=0}^{+\infty} \frac{\Upsilon^-(\phi_n)}{\Upsilon^+(\phi_n)} < \infty$,
stated in `ℝ≥0∞` so both series convergence and uniform boundedness across $1 \le d \le \Delta$ and
$\phi \in \Phi$ hold without totalized `tsum`/`iSup` defaults. -/
def SatisfiesA2 (Δ N : ℕ) (W₁ W₂ : ℕ → ℝ) : Prop :=
  (⨆ (d : ℕ) (_ : 1 ≤ d ∧ d ≤ Δ) (φ : {φ : ℕ → Fin d → ℤ // IsPhiSeq N d φ}),
    seriesSum fun n ↦ upsilonMinus W₂ (φ.1 n) / upsilonPlus W₁ (φ.1 n)) < ⊤

theorem satisfiesA2_def (Δ N : ℕ) (W₁ W₂ : ℕ → ℝ) :
    SatisfiesA2 Δ N W₁ W₂ ↔
      (⨆ (d : ℕ) (_ : 1 ≤ d ∧ d ≤ Δ) (φ : {φ : ℕ → Fin d → ℤ // IsPhiSeq N d φ}),
        seriesSum fun n ↦ upsilonMinus W₂ (φ.1 n) / upsilonPlus W₁ (φ.1 n)) < ⊤ := by rfl

/-- Real-valued characterization of `SatisfiesA2 Δ N W₁ W₂` for positive weights `W₁, W₂`. -/
theorem satisfiesA2_iff_exists_bound {Δ N : ℕ} {W₁ W₂ : ℕ → ℝ}
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) :
    SatisfiesA2 Δ N W₁ W₂ ↔
      ∃ B ≥ 0, ∀ d : ℕ, 1 ≤ d → d ≤ Δ → ∀ φ : ℕ → Fin d → ℤ, IsPhiSeq N d φ →
        Summable (fun n ↦ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) ∧
          (∑' n : ℕ, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) ≤ B := by
  rw [satisfiesA2_def]
  constructor
  · intro hlt
    set S := ⨆ (d : ℕ) (_ : 1 ≤ d ∧ d ≤ Δ) (φ : {φ : ℕ → Fin d → ℤ // IsPhiSeq N d φ}),
      seriesSum fun n ↦ upsilonMinus W₂ (φ.1 n) / upsilonPlus W₁ (φ.1 n)
    refine ⟨S.toReal, ENNReal.toReal_nonneg, fun d hd₁ hd₂ φ hφ ↦ ?_⟩
    have hnn : ∀ n, 0 ≤ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) := fun n ↦
      div_nonneg (IsPhiSeq.upsilonMinus_nonneg (φ n) hW₂) (hφ.upsilonPlus_pos hW₁ n).le
    have hle_S : seriesSum (fun n ↦ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) ≤ S := by
      refine le_iSup_of_le d ?_
      refine le_iSup_of_le ⟨hd₁, hd₂⟩ ?_
      exact le_iSup (fun ψ : {φ : ℕ → Fin d → ℤ // IsPhiSeq N d φ} ↦
        seriesSum fun n ↦ upsilonMinus W₂ (ψ.1 n) / upsilonPlus W₁ (ψ.1 n)) ⟨φ, hφ⟩
    have hsum_lt : seriesSum (fun n ↦ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) < ⊤ :=
      hle_S.trans_lt hlt
    have hs : Summable (fun n ↦ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) :=
      (seriesSum_lt_top_iff hnn).mp hsum_lt
    refine ⟨hs, ?_⟩
    have heq : seriesSum (fun n ↦ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) =
        ENNReal.ofReal (∑' n, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) := by
      rw [seriesSum_def, ENNReal.ofReal_tsum_of_nonneg hnn hs]
    rw [heq] at hle_S
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle_S
  · rintro ⟨B, hB, h⟩
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B))
    refine iSup_le fun d ↦ iSup_le fun ⟨hd₁, hd₂⟩ ↦ iSup_le fun ⟨φ, hφ⟩ ↦ ?_
    have hnn : ∀ n, 0 ≤ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) := fun n ↦
      div_nonneg (IsPhiSeq.upsilonMinus_nonneg (φ n) hW₂) (hφ.upsilonPlus_pos hW₁ n).le
    rcases h d hd₁ hd₂ φ hφ with ⟨hs, hle⟩
    rw [seriesSum_def, ← ENNReal.ofReal_tsum_of_nonneg hnn hs]
    exact ENNReal.ofReal_le_ofReal hle

end Papers.arxiv_2105_00880
