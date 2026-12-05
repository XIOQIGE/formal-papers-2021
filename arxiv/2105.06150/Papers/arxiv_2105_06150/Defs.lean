module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ath. Kehagias, A. C. Papazoglou, "An
   Algorithm for Limited Visibility Graph Searching", arXiv:2105.06150,
   https://arxiv.org/abs/2105.06150. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Lattice.Fold
public import PaperLib.Combinatorics.SimpleGraph.ZeroVisibilitySearch

/-!
# Limited Visibility Graph Searching: Core Definitions

This module formalizes the preliminaries (Section 2) and the state-space formulation of the
Limited Visibility Graph Search (LVGS) problem (Section 3, Definitions 3.1–3.10 and Problem 1)
from Ath. Kehagias and A. C. Papazoglou, *An Algorithm for Limited Visibility Graph Searching*
(`arXiv:2105.06150`, `main.tex`).

## Main definitions

- `Papers.arxiv_2105_06150.PositionVec`, `ExtPositionVec`, `ContaminationVec`, `ControlVec`:
  searcher position vectors (``), null-extended positions (`λ`), contamination
  indicator vectors (``, ``), and control vectors (``).
- `Papers.arxiv_2105_06150.SearchState`, `SearchState.IsClear`, `clearStates`, `dirtyStates`:
  state space `Z = (V^K × {0, 1}^V) ∪ {(λ, 1)}` and clear/dirty partition
  (``, ``).
- `Papers.arxiv_2105_06150.distanceVisibility`, `visibleSet`, `visibleFinset`:
  distance-based visibility matrices (`main.tex:955–963`) and searcher visibility sets.
- `Papers.arxiv_2105_06150.starMul`, `starVecMul`, `starPowNat`:
  max-min star-multiplication (``).
- `Papers.arxiv_2105_06150.literalModAdjMatrix`, `visModAdjMatrix`, `reflModAdjMatrix`:
  the literal closed-neighborhood modified adjacency matrix (``), its visibility-
  filtered loopless variant, and its reflexive visibility-filtered repair used in the evolution
  equation (``, ``).
- `Papers.arxiv_2105_06150.evolveDirtySpeed`, `evolveDirtyInf`, `evolveDirtyConcurrent`,
  `stateDigraphInf`, `IsClearingSchedule`, `minClearingSteps`, `minClearingMoves`:
  state evolution, state transition digraph `G'`, and the Preliminary LVGS Problem
  (`main.tex:522–541`, sequential and concurrent variants from `main.tex:882–887`).
-/

public section

namespace Papers.arxiv_2105_06150

open SimpleGraph

universe u v

/-! ### Section 2: Indicator Vectors and Distance-Based Visibility -/

/-- The `{0, 1}`-valued indicator vector of a vertex subset `W ⊆ V` (`main.tex:207–218`). -/
def indicatorVec {V : Type u} (W : Set V) [DecidablePred (· ∈ W)] : V → ℕ :=
  fun x ↦ if x ∈ W then 1 else 0

/-- Conversion of a Boolean contamination vector to a `{0, 1}`-valued `ℕ` vector. -/
def boolToNatVec {V : Type u} (d : V → Bool) : V → ℕ :=
  fun x ↦ if d x then 1 else 0

@[simp]
theorem boolToNatVec_eq_one_iff {V : Type u} (d : V → Bool) (x : V) :
    boolToNatVec d x = 1 ↔ d x = true := by
  cases h : d x <;> simp [boolToNatVec, h]

@[simp]
theorem boolToNatVec_eq_zero_iff {V : Type u} (d : V → Bool) (x : V) :
    boolToNatVec d x = 0 ↔ d x = false := by
  cases h : d x <;> simp [boolToNatVec, h]

/-- Conversion of a Boolean matrix `B` to a `{0, 1}`-valued `ℕ` matrix. -/
def boolToNatMatrix {ι κ : Type*} (B : Matrix ι κ Bool) : Matrix ι κ ℕ :=
  Matrix.of fun x y ↦ if B x y then 1 else 0

/-- Distance-based visibility matrix of range `L`: `B x y = true` iff the graph distance
`G.edist x y ≤ L` (`main.tex:950–963`). Uses `SimpleGraph.edist` in `ℕ∞` so unreachable vertex
pairs remain mutually invisible even on disconnected graphs. -/
noncomputable def distanceVisibility {V : Type u} (G : SimpleGraph V) (L : ℕ) :
    Matrix V V Bool := by
  classical
  exact Matrix.of fun x y ↦ decide (G.edist x y ≤ (L : ℕ∞))

theorem distanceVisibility_apply_eq_true_iff {V : Type u} (G : SimpleGraph V) (L : ℕ)
    (x y : V) : distanceVisibility G L x y = true ↔ G.edist x y ≤ (L : ℕ∞) := by
  classical
  simp [distanceVisibility]

theorem distanceVisibility_apply_eq_false_iff {V : Type u} (G : SimpleGraph V) (L : ℕ)
    (x y : V) : distanceVisibility G L x y = false ↔ (L : ℕ∞) < G.edist x y := by
  classical
  simp [distanceVisibility]

theorem distanceVisibility_self {V : Type u} (G : SimpleGraph V) (L : ℕ) (x : V) :
    distanceVisibility G L x x = true := by
  rw [distanceVisibility_apply_eq_true_iff, G.edist_self]
  exact bot_le

theorem distanceVisibility_symm {V : Type u} (G : SimpleGraph V) (L : ℕ) (x y : V) :
    distanceVisibility G L x y = distanceVisibility G L y x := by
  classical
  simp [distanceVisibility, G.edist_comm]

theorem distanceVisibility_one_eq_true_iff {V : Type u} (G : SimpleGraph V) (x y : V) :
    distanceVisibility G 1 x y = true ↔ G.Adj x y ∨ x = y := by
  rw [distanceVisibility_apply_eq_true_iff]
  simpa using G.edist_le_one_iff_adj_or_eq (u := x) (v := y)

theorem distanceVisibility_zero_eq_true_iff {V : Type u} (G : SimpleGraph V) (x y : V) :
    distanceVisibility G 0 x y = true ↔ x = y := by
  rw [distanceVisibility_apply_eq_true_iff]
  simp [G.edist_eq_zero_iff]

/-! ### Section 3: Searcher Positions, Contamination, and State Space -/

/-- Position vector `x(t) = [x_1(t), ..., x_K(t)] ∈ V^K` of `K` searchers
(Definition 3.1, ``, `main.tex:337–345`). -/
abbrev PositionVec (V : Type u) (K : ℕ) : Type u := Fin K → V

/-- Position vector extended by the null position `λ` (`none`), representing that no searchers
have yet been placed at `t = 0` (Definition 3.2, `main.tex:347–351`). -/
abbrev ExtPositionVec (V : Type u) (K : ℕ) : Type u := Option (PositionVec V K)

/-- Contamination vector `d(t) ∈ {0, 1}^V` indicating dirty (`true`) versus clear (`false`)
vertices (Definitions 3.3–3.4, ``, ``, `main.tex:353–392`). -/
abbrev ContaminationVec (V : Type u) : Type u := V → Bool

/-- Control vector `u(t) = [u_1(t), ..., u_K(t)] ∈ V^K` specifying next searcher positions
(Definition 3.7, ``, `main.tex:432–444`). -/
abbrev ControlVec (V : Type u) (K : ℕ) : Type u := Fin K → V

/-- The initial all-dirty contamination vector `d(0) = [1, ..., 1]` (`main.tex:390–391`). -/
def allDirty (V : Type u) : ContaminationVec V := fun _ ↦ true

/-- The all-clear contamination vector `[0, ..., 0]` (`main.tex:422`). -/
def allClear (V : Type u) : ContaminationVec V := fun _ ↦ false

@[simp]
theorem allDirty_apply {V : Type u} (x : V) : allDirty V x = true := by rfl

@[simp]
theorem allClear_apply {V : Type u} (x : V) : allClear V x = false := by rfl

/-- The set `D(t)` of dirty vertices for contamination vector `d` (`main.tex:363–364`). -/
def dirtySet {V : Type u} (d : ContaminationVec V) : Set V := {x | d x = true}

/-- The set `C(t)` of clear vertices for contamination vector `d` (`main.tex:363–364`). -/
def clearSet {V : Type u} (d : ContaminationVec V) : Set V := {x | d x = false}

theorem mem_dirtySet_iff {V : Type u} (d : ContaminationVec V) (x : V) :
    x ∈ dirtySet d ↔ d x = true := by rfl

theorem mem_clearSet_iff {V : Type u} (d : ContaminationVec V) (x : V) :
    x ∈ clearSet d ↔ d x = false := by rfl

theorem clearSet_eq_compl_dirtySet {V : Type u} (d : ContaminationVec V) :
    clearSet d = (dirtySet d)ᶜ := by
  ext x
  simp [clearSet, dirtySet]

/-- The set of vertices visible to at least one searcher in configuration `u : Fin K → V`
under visibility matrix `B`. -/
def visibleSet {V : Type u} {K : ℕ} (B : Matrix V V Bool) (u : PositionVec V K) : Set V :=
  {y | ∃ k : Fin K, B (u k) y = true}

theorem mem_visibleSet_iff {V : Type u} {K : ℕ} (B : Matrix V V Bool) (u : PositionVec V K)
    (y : V) : y ∈ visibleSet B u ↔ ∃ k : Fin K, B (u k) y = true := by rfl

theorem mem_compl_visibleSet_iff {V : Type u} {K : ℕ} (B : Matrix V V Bool)
    (u : PositionVec V K) (y : V) :
    y ∈ (visibleSet B u)ᶜ ↔ ∀ k : Fin K, B (u k) y = false := by
  simp [visibleSet]

/-- The finite set of vertices visible to at least one searcher in configuration `u`. -/
def visibleFinset {V : Type u} {K : ℕ} [Fintype V] (B : Matrix V V Bool)
    (u : PositionVec V K) : Finset V :=
  Finset.univ.filter fun y ↦ ∃ k : Fin K, B (u k) y = true

theorem mem_visibleFinset_iff {V : Type u} {K : ℕ} [Fintype V] (B : Matrix V V Bool)
    (u : PositionVec V K) (y : V) :
    y ∈ visibleFinset B u ↔ y ∈ visibleSet B u := by
  simp [visibleFinset, visibleSet]

/-- The LVGS state space `Z = (V^K × {0, 1}^V) ∪ {[λ, 1, ..., 1]}`
(Definition 3.5, ``, `main.tex:397–412`). -/
inductive SearchState (V : Type u) (K : ℕ) : Type u where
  /-- The initial unplaced all-dirty state `[λ, 1, ..., 1]` at `t = 0`. -/
  | init : SearchState V K
  /-- A placed state `[x, d] ∈ V^K × {0, 1}^V` for `t ≥ 1`. -/
  | placed (pos : PositionVec V K) (dirty : ContaminationVec V) : SearchState V K

namespace SearchState

/-- Equivalence between `SearchState V K` and `Unit ⊕ (PositionVec V K × ContaminationVec V)`. -/
def equivSum (V : Type u) (K : ℕ) :
    SearchState V K ≃ Unit ⊕ (PositionVec V K × ContaminationVec V) where
  toFun
    | .init => Sum.inl ()
    | .placed x d => Sum.inr (x, d)
  invFun
    | Sum.inl () => .init
    | Sum.inr (x, d) => .placed x d
  left_inv
    | .init => rfl
    | .placed _ _ => rfl
  right_inv
    | Sum.inl () => rfl
    | Sum.inr (_, _) => rfl

instance instDecidableEq {V : Type u} {K : ℕ} [Fintype V] [DecidableEq V] :
    DecidableEq (SearchState V K) :=
  Equiv.decidableEq (equivSum V K)

instance instFintype {V : Type u} {K : ℕ} [Fintype V] [DecidableEq V] :
    Fintype (SearchState V K) :=
  Fintype.ofEquiv _ (equivSum V K).symm

/-- Extended position component of a search state (`none` for `init`, `some x` for `placed x d`). -/
def extPos {V : Type u} {K : ℕ} : SearchState V K → ExtPositionVec V K
  | .init => none
  | .placed x _ => some x

@[simp]
theorem extPos_init {V : Type u} {K : ℕ} :
    (SearchState.init : SearchState V K).extPos = none := by rfl

@[simp]
theorem extPos_placed {V : Type u} {K : ℕ} (x : PositionVec V K) (d : ContaminationVec V) :
    (SearchState.placed x d).extPos = some x := by rfl

/-- Contamination vector of a search state (`allDirty` at `init`). -/
def dirtyVec {V : Type u} {K : ℕ} : SearchState V K → ContaminationVec V
  | .init => allDirty V
  | .placed _ d => d

@[simp]
theorem dirtyVec_init {V : Type u} {K : ℕ} :
    (SearchState.init : SearchState V K).dirtyVec = allDirty V := by rfl

@[simp]
theorem dirtyVec_placed {V : Type u} {K : ℕ} (x : PositionVec V K) (d : ContaminationVec V) :
    (SearchState.placed x d).dirtyVec = d := by rfl

/-- Predicate identifying clear states `Z_C = {[x, [0, ..., 0]]}`
(Definition 3.6, ``, `main.tex:418–430`). -/
def IsClear {V : Type u} {K : ℕ} : SearchState V K → Prop
  | .init => False
  | .placed _ d => ∀ x : V, d x = false

@[simp]
theorem isClear_init {V : Type u} {K : ℕ} : ¬ (SearchState.init : SearchState V K).IsClear := by
  exact id

theorem isClear_placed_iff {V : Type u} {K : ℕ} (x : PositionVec V K) (d : ContaminationVec V) :
    (SearchState.placed x d).IsClear ↔ ∀ w : V, d w = false := by rfl

theorem isClear_placed_iff_eq_allClear {V : Type u} {K : ℕ} (x : PositionVec V K)
    (d : ContaminationVec V) : (SearchState.placed x d).IsClear ↔ d = allClear V := by
  simp [IsClear, funext_iff, allClear]

instance instDecidablePredIsClear {V : Type u} {K : ℕ} [Fintype V] :
    DecidablePred (IsClear (V := V) (K := K)) := fun z ↦
  match z with
  | .init => isFalse isClear_init
  | .placed x d => decidable_of_iff (∀ w : V, d w = false) (isClear_placed_iff x d).symm

end SearchState

/-- The set `Z_C` of all clear states (Definition 3.6, ``). -/
def clearStates (V : Type u) (K : ℕ) : Set (SearchState V K) :=
  {z | z.IsClear}

/-- The set `Z_D = Z \ Z_C` of all dirty states (Definition 3.6, ``). -/
def dirtyStates (V : Type u) (K : ℕ) : Set (SearchState V K) :=
  (clearStates V K)ᶜ

/-! ### Legal Searcher Moves (`` and LVGS Algorithm line 923) -/

/-- Closed-neighborhood legal single-step move (`j ∈ N[i]` when placed, arbitrary initial
placement from `init`), matching line 923 of the LVGS Algorithm (`main.tex:923`). -/
def IsLegalMove {V : Type u} {K : ℕ} (G : SimpleGraph V) :
    SearchState V K → ControlVec V K → Prop
  | .init, _ => True
  | .placed x _, u => ∀ k : Fin K, u k = x k ∨ G.Adj (x k) (u k)

/-- Strict edge-only legal single-step move (`{x_k, u_k} ∈ E` when placed, arbitrary initial
placement from `init`), matching Equation (``, `main.tex:441`). -/
def IsStrictLegalMove {V : Type u} {K : ℕ} (G : SimpleGraph V) :
    SearchState V K → ControlVec V K → Prop
  | .init, _ => True
  | .placed x _, u => ∀ k : Fin K, G.Adj (x k) (u k)

theorem isLegalMove_of_isStrictLegalMove {V : Type u} {K : ℕ} {G : SimpleGraph V}
    {z : SearchState V K} {u : ControlVec V K} (h : IsStrictLegalMove G z u) :
    IsLegalMove G z u := by
  cases z with
  | init => trivial
  | placed x d => exact fun k ↦ Or.inr (h k)

theorem isLegalMove_placed_iff_mem_closedNhdFinset {V : Type u} {K : ℕ} [Fintype V]
    {G : SimpleGraph V} {x : PositionVec V K} {d : ContaminationVec V} {u : ControlVec V K} :
    IsLegalMove G (.placed x d) u ↔ ∀ k : Fin K, u k ∈ G.closedNhdFinset {x k} := by
  simp [IsLegalMove]

@[simp]
theorem isLegalMove_init {V : Type u} {K : ℕ} (G : SimpleGraph V) (u : ControlVec V K) :
    IsLegalMove G .init u := by trivial

theorem isLegalMove_placed_iff {V : Type u} {K : ℕ} (G : SimpleGraph V) (x : PositionVec V K)
    (d : ContaminationVec V) (u : ControlVec V K) :
    IsLegalMove G (.placed x d) u ↔ ∀ k : Fin K, u k = x k ∨ G.Adj (x k) (u k) := by rfl

/-! ### Star-Multiplication and Modified Adjacency Matrices (`prp0309`, `prp0310`) -/

/-- Max-min star-multiplication `P * Q` of matrices over any linearly ordered type with bottom
element: `(P * Q)_{ln} = max_m min(P_{lm}, Q_{mn})`
(Definition 3.8, ``, `main.tex:449–457`). -/
def starMul {ι κ μ α : Type*} [Fintype κ] [LinearOrder α] [OrderBot α]
    (P : Matrix ι κ α) (Q : Matrix κ μ α) : Matrix ι μ α :=
  Matrix.of fun l n ↦ Finset.univ.sup fun m ↦ min (P l m) (Q m n)

/-- Row-vector star-multiplication `(v * Q)_n = max_m min(v_m, Q_{mn})`. -/
def starVecMul {κ μ α : Type*} [Fintype κ] [LinearOrder α] [OrderBot α]
    (v : κ → α) (Q : Matrix κ μ α) : μ → α :=
  fun n ↦ Finset.univ.sup fun m ↦ min (v m) (Q m n)

/-- `s`-fold star-power `M^{*s}` on `ℕ`-valued matrices, with `M^{*0} = I` (the `{0, 1}` identity
matrix) and `M^{*(s+1)} = M^{*s} * M`. For `{0, 1}`-valued `M`, `M^{*1} = M` and `M^{*s}` is the
`s`-fold star-product in Equation (``, `main.tex:508–509`). -/
def starPowNat {V : Type u} [Fintype V] [DecidableEq V] (M : Matrix V V ℕ) : ℕ → Matrix V V ℕ
  | 0 => Matrix.of fun x y ↦ if x = y then 1 else 0
  | s + 1 => starMul (starPowNat M s) M

theorem starPowNat_zero {V : Type u} [Fintype V] [DecidableEq V] (M : Matrix V V ℕ) (x y : V) :
    starPowNat M 0 x y = if x = y then 1 else 0 := by rfl

theorem starPowNat_succ {V : Type u} [Fintype V] [DecidableEq V] (M : Matrix V V ℕ) (s : ℕ) :
    starPowNat M (s + 1) = starMul (starPowNat M s) M := by rfl

theorem starMul_apply {ι κ μ α : Type*} [Fintype κ] [LinearOrder α] [OrderBot α]
    (P : Matrix ι κ α) (Q : Matrix κ μ α) (l : ι) (n : μ) :
    starMul P Q l n = Finset.univ.sup fun m ↦ min (P l m) (Q m n) := by rfl

theorem starVecMul_apply {κ μ α : Type*} [Fintype κ] [LinearOrder α] [OrderBot α]
    (v : κ → α) (Q : Matrix κ μ α) (n : μ) :
    starVecMul v Q n = Finset.univ.sup fun m ↦ min (v m) (Q m n) := by rfl

/-- Literal modified adjacency matrix `\overline{A}(u)` as written in Definition 3.9
(``, `main.tex:483–498`), masking by closed neighborhoods `N[u_k]` and inheriting
zeros on the diagonal of `A`. Formalized explicitly to verify the counterexamples documented in
`README.md`. -/
def literalModAdjMatrix {V : Type u} {K : ℕ} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u : PositionVec V K) : Matrix V V ℕ :=
  Matrix.of fun x y ↦
    if (∀ k : Fin K, x ≠ u k ∧ ¬ G.Adj (u k) x ∧ y ≠ u k ∧ ¬ G.Adj (u k) y) then
      G.adjMatrix ℕ x y
    else 0

theorem literalModAdjMatrix_apply {V : Type u} {K : ℕ} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u : PositionVec V K) (x y : V) :
    literalModAdjMatrix G u x y =
      if (∀ k : Fin K, x ≠ u k ∧ ¬ G.Adj (u k) x ∧ y ≠ u k ∧ ¬ G.Adj (u k) y) then
        G.adjMatrix ℕ x y
      else 0 := by rfl

/-- Loopless visibility-filtered modified adjacency matrix obtained by removing all vertices in
`visibleSet B u` and their incident edges from `G`, retaining zero diagonal entries. -/
def visModAdjMatrix {V : Type u} {K : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Matrix V V Bool) (u : PositionVec V K) : Matrix V V ℕ :=
  Matrix.of fun x y ↦
    if (∀ k : Fin K, B (u k) x = false) ∧ (∀ k : Fin K, B (u k) y = false) then
      G.adjMatrix ℕ x y
    else 0

theorem visModAdjMatrix_apply {V : Type u} {K : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Matrix V V Bool) (u : PositionVec V K) (x y : V) :
    visModAdjMatrix G B u x y =
      if (∀ k : Fin K, B (u k) x = false) ∧ (∀ k : Fin K, B (u k) y = false) then
        G.adjMatrix ℕ x y
      else 0 := by rfl

/-- Reflexive visibility-filtered modified adjacency matrix `\overline{A}^+(u)`: entry `(x, y)` is
`1` iff neither `x` nor `y` is visible from `u` and `x = y ∨ G.Adj x y`, allowing the target to
stay at an invisible vertex as well as traverse invisible edges. -/
def reflModAdjMatrix {V : Type u} {K : ℕ} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (u : PositionVec V K) : Matrix V V ℕ :=
  Matrix.of fun x y ↦
    if (∀ k : Fin K, B (u k) x = false) ∧ (∀ k : Fin K, B (u k) y = false) ∧
        (x = y ∨ G.Adj x y) then 1 else 0

theorem reflModAdjMatrix_eq_one_iff {V : Type u} {K : ℕ} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (u : PositionVec V K) (x y : V) :
    reflModAdjMatrix G B u x y = 1 ↔
      x ∈ (visibleSet B u)ᶜ ∧ y ∈ (visibleSet B u)ᶜ ∧ (x = y ∨ G.Adj x y) := by
  simp only [reflModAdjMatrix, Matrix.of_apply, ite_eq_left_iff, Nat.zero_ne_one, imp_false,
    not_not, mem_compl_visibleSet_iff]

theorem reflModAdjMatrix_eq_zero_or_one {V : Type u} {K : ℕ} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (u : PositionVec V K) (x y : V) :
    reflModAdjMatrix G B u x y = 0 ∨ reflModAdjMatrix G B u x y = 1 := by
  simp only [reflModAdjMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-! ### Graph Search Evolution Equations (``, ``–``) -/

/-- Contamination evolution for a finite target speed `s` via the repaired matrix evolution
equation `d(t + 1) = d(t) * (\overline{A}^+(u(t)))^{*s}` (``). -/
def evolveDirtySpeed {V : Type u} {K : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (s : ℕ)
    (d : ContaminationVec V) (u : PositionVec V K) : ContaminationVec V :=
  fun y ↦ decide (starVecMul (boolToNatVec d) (starPowNat (reflModAdjMatrix G B u) s) y = 1)

theorem evolveDirtySpeed_eq_true_iff {V : Type u} {K : ℕ} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : Matrix V V Bool) (s : ℕ)
    (d : ContaminationVec V) (u : PositionVec V K) (y : V) :
    evolveDirtySpeed G B s d u y = true ↔
      starVecMul (boolToNatVec d) (starPowNat (reflModAdjMatrix G B u) s) y = 1 := by
  simp [evolveDirtySpeed]

/-- Contamination evolution for an infinite-speed target (sequential moves, `main.tex:322–328`,
`882–884`): vertex `y` is dirty iff `y ∉ visibleSet B u` and `y` is reachable in
`G.induce (visibleSet B u)ᶜ` from some previously dirty invisible vertex `x`. -/
noncomputable def evolveDirtyInf {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (d : ContaminationVec V) (u : PositionVec V K) : ContaminationVec V := by
  classical
  exact fun y ↦ decide (∃ (hy : y ∈ (visibleSet B u)ᶜ) (x : V) (hx : x ∈ (visibleSet B u)ᶜ),
    d x = true ∧ (G.induce (visibleSet B u)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩)

theorem evolveDirtyInf_eq_true_iff {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (d : ContaminationVec V) (u : PositionVec V K) (y : V) :
    evolveDirtyInf G B d u y = true ↔
      ∃ (hy : y ∈ (visibleSet B u)ᶜ) (x : V) (hx : x ∈ (visibleSet B u)ᶜ),
        d x = true ∧ (G.induce (visibleSet B u)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  simp [evolveDirtyInf]

theorem evolveDirtyInf_eq_false_of_mem_visibleSet {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (d : ContaminationVec V) (u : PositionVec V K) {y : V}
    (hy : y ∈ visibleSet B u) : evolveDirtyInf G B d u y = false := by
  cases h : evolveDirtyInf G B d u y with
  | false => rfl
  | true =>
    obtain ⟨hyn, _, _, _, _⟩ := (evolveDirtyInf_eq_true_iff G B d u y).1 h
    exact absurd hy hyn

/-- Contamination evolution under concurrent searcher and target moves (footnote
`main.tex:885–887`): during a transition from `some x` to `u`, the target may traverse paths
avoiding the jointly visible set `visibleSet B x ∩ visibleSet B u`, and any vertex in
`visibleSet B u` is cleared on arrival. From `none` (`λ`), this coincides with
`evolveDirtyInf`. -/
noncomputable def evolveDirtyConcurrent {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (prev : ExtPositionVec V K) (d : ContaminationVec V)
    (u : PositionVec V K) : ContaminationVec V := by
  classical
  exact match prev with
  | none => evolveDirtyInf G B d u
  | some x =>
    fun y ↦ decide (y ∈ (visibleSet B u)ᶜ ∧
      ∃ (hy : y ∈ (visibleSet B x ∩ visibleSet B u)ᶜ)
        (w : V) (hw : w ∈ (visibleSet B x ∩ visibleSet B u)ᶜ),
        d w = true ∧
        (G.induce (visibleSet B x ∩ visibleSet B u)ᶜ).Reachable ⟨w, hw⟩ ⟨y, hy⟩)

theorem evolveDirtyConcurrent_none {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (d : ContaminationVec V) (u : PositionVec V K) :
    evolveDirtyConcurrent G B none d u = evolveDirtyInf G B d u := by
  classical
  simp [evolveDirtyConcurrent]

theorem evolveDirtyConcurrent_some_eq_true_iff {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (x : PositionVec V K) (d : ContaminationVec V)
    (u : PositionVec V K) (y : V) :
    evolveDirtyConcurrent G B (some x) d u y = true ↔
      y ∈ (visibleSet B u)ᶜ ∧
      ∃ (hy : y ∈ (visibleSet B x ∩ visibleSet B u)ᶜ)
        (w : V) (hw : w ∈ (visibleSet B x ∩ visibleSet B u)ᶜ),
        d w = true ∧
        (G.induce (visibleSet B x ∩ visibleSet B u)ᶜ).Reachable ⟨w, hw⟩ ⟨y, hy⟩ := by
  classical
  simp [evolveDirtyConcurrent]

/-- State evolution `z(t + 1) = [u(t), evolveDirtySpeed(d(t), u(t))]` for target speed `s`
(Definition 3.10, ``, `main.tex:503–512`). -/
def evolveStateSpeed {V : Type u} {K : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (s : ℕ)
    (z : SearchState V K) (u : ControlVec V K) : SearchState V K :=
  .placed u (evolveDirtySpeed G B s z.dirtyVec u)

theorem evolveStateSpeed_eq {V : Type u} {K : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (s : ℕ)
    (z : SearchState V K) (u : ControlVec V K) :
    evolveStateSpeed G B s z u = .placed u (evolveDirtySpeed G B s z.dirtyVec u) := by rfl

/-- Infinite-speed sequential state evolution. -/
noncomputable def evolveStateInf {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (z : SearchState V K) (u : ControlVec V K) : SearchState V K :=
  .placed u (evolveDirtyInf G B z.dirtyVec u)

theorem evolveStateInf_eq {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (z : SearchState V K) (u : ControlVec V K) :
    evolveStateInf G B z u = .placed u (evolveDirtyInf G B z.dirtyVec u) := by rfl

/-- Infinite-speed concurrent state evolution. -/
noncomputable def evolveStateConcurrent {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (z : SearchState V K) (u : ControlVec V K) : SearchState V K :=
  .placed u (evolveDirtyConcurrent G B z.extPos z.dirtyVec u)

theorem evolveStateConcurrent_eq {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (z : SearchState V K) (u : ControlVec V K) :
    evolveStateConcurrent G B z u =
      .placed u (evolveDirtyConcurrent G B z.extPos z.dirtyVec u) := by rfl

/-- State transition digraph `G' = (Z, E')` for infinite-speed sequential search
(`main.tex:531–541`). -/
noncomputable def stateDigraphInf {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) : Digraph (SearchState V K) where
  Adj z₁ z₂ := ∃ u : ControlVec V K, IsLegalMove G z₁ u ∧ z₂ = evolveStateInf G B z₁ u

theorem stateDigraphInf_adj_iff {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z₁ z₂ : SearchState V K) :
    (stateDigraphInf G B).Adj z₁ z₂ ↔
      ∃ u : ControlVec V K, IsLegalMove G z₁ u ∧ z₂ = evolveStateInf G B z₁ u := by rfl

/-- State transition digraph `G'` for finite target speed `s`. -/
def stateDigraphSpeed {V : Type u} {K : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (s : ℕ) : Digraph (SearchState V K) where
  Adj z₁ z₂ := ∃ u : ControlVec V K, IsLegalMove G z₁ u ∧ z₂ = evolveStateSpeed G B s z₁ u

/-! ### Search Schedules and the Preliminary LVGS Problem (`main.tex:522–527`) -/

/-- A control sequence `u = [u(0), ..., u(T-1)]` is a legal (closed-neighborhood) search schedule
if consecutive controls satisfy `u(t + 1) k ∈ N[u(t) k]` for every searcher `k`. -/
def IsLegalSchedule {V : Type u} {K : ℕ} (G : SimpleGraph V) (u : List (ControlVec V K)) :
    Prop :=
  u.IsChain fun x y ↦ ∀ k : Fin K, y k = x k ∨ G.Adj (x k) (y k)

/-- A control sequence `u` is a strict edge-only search schedule if consecutive controls satisfy
`G.Adj (u(t) k) (u(t + 1) k)` for every searcher `k` (``). -/
def IsStrictLegalSchedule {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (u : List (ControlVec V K)) : Prop :=
  u.IsChain fun x y ↦ ∀ k : Fin K, G.Adj (x k) (y k)

theorem isLegalSchedule_of_isStrictLegalSchedule {V : Type u} {K : ℕ} {G : SimpleGraph V}
    {u : List (ControlVec V K)} (h : IsStrictLegalSchedule G u) : IsLegalSchedule G u :=
  h.imp fun _ _ hxy k ↦ Or.inr (hxy k)

theorem isLegalSchedule_iff {V : Type u} {K : ℕ} (G : SimpleGraph V) (u : List (ControlVec V K)) :
    IsLegalSchedule G u ↔ u.IsChain fun x y ↦ ∀ k : Fin K, y k = x k ∨ G.Adj (x k) (y k) := by
  rfl

theorem isStrictLegalSchedule_iff {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (u : List (ControlVec V K)) :
    IsStrictLegalSchedule G u ↔ u.IsChain fun x y ↦ ∀ k : Fin K, G.Adj (x k) (y k) := by
  rfl

@[simp]
theorem isLegalSchedule_nil {V : Type u} {K : ℕ} (G : SimpleGraph V) :
    IsLegalSchedule G ([] : List (ControlVec V K)) := by
  exact List.isChain_nil

@[simp]
theorem isLegalSchedule_singleton {V : Type u} {K : ℕ} (G : SimpleGraph V) (a : ControlVec V K) :
    IsLegalSchedule G [a] := by
  exact List.isChain_singleton a

theorem isLegalSchedule_cons_cons_iff {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (a b : ControlVec V K) (l : List (ControlVec V K)) :
    IsLegalSchedule G (a :: b :: l) ↔
      (∀ k : Fin K, b k = a k ∨ G.Adj (a k) (b k)) ∧ IsLegalSchedule G (b :: l) := by
  exact List.isChain_cons_cons

@[simp]
theorem isStrictLegalSchedule_nil {V : Type u} {K : ℕ} (G : SimpleGraph V) :
    IsStrictLegalSchedule G ([] : List (ControlVec V K)) := by
  exact List.isChain_nil

@[simp]
theorem isStrictLegalSchedule_singleton {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (a : ControlVec V K) : IsStrictLegalSchedule G [a] := by
  exact List.isChain_singleton a

theorem isStrictLegalSchedule_cons_cons_iff {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (a b : ControlVec V K) (l : List (ControlVec V K)) :
    IsStrictLegalSchedule G (a :: b :: l) ↔
      (∀ k : Fin K, G.Adj (a k) (b k)) ∧ IsStrictLegalSchedule G (b :: l) := by
  exact List.isChain_cons_cons

/-- Final state reached from `z` by executing control sequence `u` under infinite-speed
sequential evolution. -/
noncomputable def runScheduleInf {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (z : SearchState V K) (u : List (ControlVec V K)) :
    SearchState V K :=
  u.foldl (evolveStateInf G B) z

/-- Final state reached from `z` by executing control sequence `u` under speed-`s` matrix
evolution. -/
def runScheduleSpeed {V : Type u} {K : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (s : ℕ)
    (z : SearchState V K) (u : List (ControlVec V K)) : SearchState V K :=
  u.foldl (evolveStateSpeed G B s) z

/-- Final state reached from `z` by executing control sequence `u` under concurrent evolution. -/
noncomputable def runScheduleConcurrent {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (z : SearchState V K) (u : List (ControlVec V K)) :
    SearchState V K :=
  u.foldl (evolveStateConcurrent G B) z

@[simp]
theorem runScheduleInf_nil {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : SearchState V K) : runScheduleInf G B z [] = z := by rfl

@[simp]
theorem runScheduleInf_cons {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : SearchState V K) (u : ControlVec V K) (us : List (ControlVec V K)) :
    runScheduleInf G B z (u :: us) = runScheduleInf G B (evolveStateInf G B z u) us := by rfl

theorem runScheduleInf_append {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : SearchState V K) (u₁ u₂ : List (ControlVec V K)) :
    runScheduleInf G B z (u₁ ++ u₂) = runScheduleInf G B (runScheduleInf G B z u₁) u₂ := by
  simp [runScheduleInf, List.foldl_append]

@[simp]
theorem runScheduleSpeed_nil {V : Type u} {K : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (s : ℕ) (z : SearchState V K) :
    runScheduleSpeed G B s z [] = z := by rfl

@[simp]
theorem runScheduleSpeed_cons {V : Type u} {K : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (s : ℕ) (z : SearchState V K)
    (u : ControlVec V K) (us : List (ControlVec V K)) :
    runScheduleSpeed G B s z (u :: us) =
      runScheduleSpeed G B s (evolveStateSpeed G B s z u) us := by rfl

@[simp]
theorem runScheduleConcurrent_nil {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : SearchState V K) : runScheduleConcurrent G B z [] = z := by rfl

@[simp]
theorem runScheduleConcurrent_cons {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : SearchState V K) (u : ControlVec V K) (us : List (ControlVec V K)) :
    runScheduleConcurrent G B z (u :: us) =
      runScheduleConcurrent G B (evolveStateConcurrent G B z u) us := by rfl

/-- A control sequence clears `(G, B)` in the Preliminary LVGS Problem (`main.tex:522–527`)
under infinite-speed sequential dynamics. -/
def IsClearingSchedule {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (u : List (ControlVec V K)) : Prop :=
  IsLegalSchedule G u ∧ (runScheduleInf G B .init u).IsClear

theorem isClearingSchedule_iff {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (u : List (ControlVec V K)) :
    IsClearingSchedule G B u ↔ IsLegalSchedule G u ∧ (runScheduleInf G B .init u).IsClear := by
  rfl

/-- A strict edge-only control sequence clearing `(G, B)`. -/
def IsStrictClearingSchedule {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (u : List (ControlVec V K)) : Prop :=
  IsStrictLegalSchedule G u ∧ (runScheduleInf G B .init u).IsClear

theorem isStrictClearingSchedule_iff {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (u : List (ControlVec V K)) :
    IsStrictClearingSchedule G B u ↔
      IsStrictLegalSchedule G u ∧ (runScheduleInf G B .init u).IsClear := by
  rfl

/-- A control sequence clearing `(G, B)` under finite target speed `s`. -/
def IsSpeedClearingSchedule {V : Type u} {K : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (s : ℕ) (u : List (ControlVec V K)) : Prop :=
  IsLegalSchedule G u ∧ (runScheduleSpeed G B s .init u).IsClear

theorem isSpeedClearingSchedule_iff {V : Type u} {K : ℕ} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (B : Matrix V V Bool) (s : ℕ)
    (u : List (ControlVec V K)) :
    IsSpeedClearingSchedule G B s u ↔
      IsLegalSchedule G u ∧ (runScheduleSpeed G B s .init u).IsClear := by
  rfl

/-- A control sequence clearing `(G, B)` under concurrent searcher/target dynamics. -/
def IsConcurrentClearingSchedule {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (u : List (ControlVec V K)) : Prop :=
  IsLegalSchedule G u ∧ (runScheduleConcurrent G B .init u).IsClear

theorem isConcurrentClearingSchedule_iff {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (u : List (ControlVec V K)) :
    IsConcurrentClearingSchedule G B u ↔
      IsLegalSchedule G u ∧ (runScheduleConcurrent G B .init u).IsClear := by
  rfl

/-- Existence of a clearing schedule for `K` searchers on `(G, B)`. -/
def IsClearable {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ) : Prop :=
  ∃ u : List (ControlVec V K), IsClearingSchedule G B u

theorem isClearable_iff {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ) :
    IsClearable G B K ↔ ∃ u : List (ControlVec V K), IsClearingSchedule G B u := by rfl

/-- Existence of a concurrent clearing schedule for `K` searchers on `(G, B)`. -/
def IsConcurrentClearable {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ) :
    Prop :=
  ∃ u : List (ControlVec V K), IsConcurrentClearingSchedule G B u

theorem isConcurrentClearable_iff {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) :
    IsConcurrentClearable G B K ↔
      ∃ u : List (ControlVec V K), IsConcurrentClearingSchedule G B u := by
  rfl

theorem length_pos_of_isClearingSchedule {V : Type u} {K : ℕ} {G : SimpleGraph V}
    {B : Matrix V V Bool} {u : List (ControlVec V K)} (hu : IsClearingSchedule G B u) :
    0 < u.length := by
  cases u with
  | nil => exact absurd hu.2 SearchState.isClear_init
  | cons _ _ => exact Nat.succ_pos _

theorem length_pos_of_isConcurrentClearingSchedule {V : Type u} {K : ℕ} {G : SimpleGraph V}
    {B : Matrix V V Bool} {u : List (ControlVec V K)}
    (hu : IsConcurrentClearingSchedule G B u) : 0 < u.length := by
  cases u with
  | nil => exact absurd hu.2 SearchState.isClear_init
  | cons _ _ => exact Nat.succ_pos _

/-- Minimum total number of control steps `T` (including the initial placement `u(0)` from `λ`)
required to clear `(G, B)` in the Preliminary LVGS Problem (`main.tex:522–527`), equal to `⊤`
when `(G, B)` is unclearable. -/
noncomputable def minClearingSteps {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) : ℕ∞ :=
  ⨅ (u : List (ControlVec V K)) (_ : IsClearingSchedule G B u), (u.length : ℕ∞)

/-- Minimum number of movement steps `T - 1` after the initial placement required to clear
`(G, B)` (matching the Section 4 convention in `main.tex:975`, Table 3, and Table 4), equal to
`⊤` when `(G, B)` is unclearable. -/
noncomputable def minClearingMoves {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) : ℕ∞ :=
  ⨅ (u : List (ControlVec V K)) (_ : IsClearingSchedule G B u), ((u.length - 1 : ℕ) : ℕ∞)

/-- Minimum number of movement steps under concurrent searcher/target dynamics. -/
noncomputable def minConcurrentClearingMoves {V : Type u} (G : SimpleGraph V)
    (B : Matrix V V Bool) (K : ℕ) : ℕ∞ :=
  ⨅ (u : List (ControlVec V K)) (_ : IsConcurrentClearingSchedule G B u),
    ((u.length - 1 : ℕ) : ℕ∞)

/-- Minimum total steps for strict edge-only schedules (``). -/
noncomputable def minStrictClearingSteps {V : Type u} (G : SimpleGraph V)
    (B : Matrix V V Bool) (K : ℕ) : ℕ∞ :=
  ⨅ (u : List (ControlVec V K)) (_ : IsStrictClearingSchedule G B u), (u.length : ℕ∞)

theorem minClearingSteps_eq_minClearingMoves_add_one {V : Type u} (G : SimpleGraph V)
    (B : Matrix V V Bool) (K : ℕ) :
    minClearingSteps G B K = minClearingMoves G B K + 1 := by
  unfold minClearingSteps minClearingMoves
  rw [ENat.iInf_add]
  refine iInf_congr fun u ↦ ?_
  rw [ENat.iInf_add]
  refine iInf_congr fun hu ↦ ?_
  have hpos := length_pos_of_isClearingSchedule hu
  norm_cast
  omega

theorem minClearingSteps_le_of_isClearingSchedule {V : Type u} {K : ℕ} {G : SimpleGraph V}
    {B : Matrix V V Bool} {u : List (ControlVec V K)} (hu : IsClearingSchedule G B u) :
    minClearingSteps G B K ≤ (u.length : ℕ∞) :=
  iInf₂_le u hu

theorem le_minClearingSteps_iff {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (c : ℕ∞) :
    c ≤ minClearingSteps G B K ↔
      ∀ u : List (ControlVec V K), IsClearingSchedule G B u → c ≤ (u.length : ℕ∞) :=
  le_iInf₂_iff

theorem minStrictClearingSteps_le_of_isStrictClearingSchedule {V : Type u} {K : ℕ}
    {G : SimpleGraph V} {B : Matrix V V Bool} {u : List (ControlVec V K)}
    (hu : IsStrictClearingSchedule G B u) :
    minStrictClearingSteps G B K ≤ (u.length : ℕ∞) :=
  iInf₂_le u hu

theorem le_minStrictClearingSteps_iff {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (c : ℕ∞) :
    c ≤ minStrictClearingSteps G B K ↔
      ∀ u : List (ControlVec V K), IsStrictClearingSchedule G B u → c ≤ (u.length : ℕ∞) :=
  le_iInf₂_iff

theorem minClearingMoves_le_of_isClearingSchedule {V : Type u} {K : ℕ} {G : SimpleGraph V}
    {B : Matrix V V Bool} {u : List (ControlVec V K)} (hu : IsClearingSchedule G B u) :
    minClearingMoves G B K ≤ ((u.length - 1 : ℕ) : ℕ∞) :=
  iInf₂_le u hu

theorem le_minClearingMoves_iff {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (c : ℕ∞) :
    c ≤ minClearingMoves G B K ↔
      ∀ u : List (ControlVec V K), IsClearingSchedule G B u → c ≤ ((u.length - 1 : ℕ) : ℕ∞) :=
  le_iInf₂_iff

theorem minConcurrentClearingMoves_le_of_isConcurrentClearingSchedule {V : Type u} {K : ℕ}
    {G : SimpleGraph V} {B : Matrix V V Bool} {u : List (ControlVec V K)}
    (hu : IsConcurrentClearingSchedule G B u) :
    minConcurrentClearingMoves G B K ≤ ((u.length - 1 : ℕ) : ℕ∞) :=
  iInf₂_le u hu

theorem le_minConcurrentClearingMoves_iff {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (c : ℕ∞) :
    c ≤ minConcurrentClearingMoves G B K ↔
      ∀ u : List (ControlVec V K), IsConcurrentClearingSchedule G B u →
        c ≤ ((u.length - 1 : ℕ) : ℕ∞) :=
  le_iInf₂_iff

theorem minConcurrentClearingMoves_eq_coe_iff {V : Type u} (G : SimpleGraph V)
    (B : Matrix V V Bool) (K m : ℕ) :
    minConcurrentClearingMoves G B K = (m : ℕ∞) ↔
      (∃ u : List (ControlVec V K), IsConcurrentClearingSchedule G B u ∧ u.length = m + 1) ∧
      ∀ u : List (ControlVec V K), IsConcurrentClearingSchedule G B u → m + 1 ≤ u.length := by
  classical
  constructor
  · intro h
    have hlb : ∀ u : List (ControlVec V K), IsConcurrentClearingSchedule G B u →
        m + 1 ≤ u.length := by
      intro u hu
      have hpos := length_pos_of_isConcurrentClearingSchedule hu
      have hle : (m : ℕ∞) ≤ ((u.length - 1 : ℕ) : ℕ∞) :=
        h ▸ minConcurrentClearingMoves_le_of_isConcurrentClearingSchedule hu
      have hle' : m ≤ u.length - 1 := Nat.cast_le.1 hle
      omega
    have hcl : IsConcurrentClearable G B K := by
      by_contra hnc
      have htop : minConcurrentClearingMoves G B K = ⊤ :=
        iInf₂_eq_top.2 fun u hu ↦ absurd ⟨u, hu⟩ hnc
      exact ENat.natCast_ne_top m (h.symm.trans htop)
    have hne : ∃ n : ℕ, ∃ u : List (ControlVec V K),
        IsConcurrentClearingSchedule G B u ∧ u.length - 1 = n := by
      obtain ⟨u, hu⟩ := hcl
      exact ⟨u.length - 1, u, hu, rfl⟩
    let k := Nat.find hne
    obtain ⟨u, hu, hlen⟩ := Nat.find_spec hne
    have hpos := length_pos_of_isConcurrentClearingSchedule hu
    have hmk : m ≤ k := by have := hlb u hu; omega
    have hkm : k ≤ m := by
      have hle : (k : ℕ∞) ≤ minConcurrentClearingMoves G B K :=
        le_iInf₂ fun v hv ↦ Nat.cast_le.2 (Nat.find_min' hne ⟨v, hv, rfl⟩)
      rw [h] at hle
      exact Nat.cast_le.1 hle
    exact ⟨⟨u, hu, by omega⟩, hlb⟩
  · rintro ⟨⟨u, hu, hlen⟩, hlb⟩
    refine le_antisymm ?_ ?_
    · have := minConcurrentClearingMoves_le_of_isConcurrentClearingSchedule hu
      rw [hlen] at this
      simpa using this
    · rw [le_minConcurrentClearingMoves_iff]
      intro v hv
      have hle := hlb v hv
      exact Nat.cast_le.2 (by omega)

theorem minClearingSteps_ne_top_iff {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) : minClearingSteps G B K ≠ ⊤ ↔ IsClearable G B K := by
  constructor
  · intro hne
    by_contra hnc
    apply hne
    unfold minClearingSteps
    exact iInf₂_eq_top.2 fun u hu ↦ absurd ⟨u, hu⟩ hnc
  · rintro ⟨u, hu⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (minClearingSteps_le_of_isClearingSchedule hu)

theorem minClearingMoves_ne_top_iff {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) : minClearingMoves G B K ≠ ⊤ ↔ IsClearable G B K := by
  rw [← minClearingSteps_ne_top_iff, minClearingSteps_eq_minClearingMoves_add_one]
  simp

theorem minClearingSteps_eq_coe_iff {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K T : ℕ) :
    minClearingSteps G B K = (T : ℕ∞) ↔
      (∃ u : List (ControlVec V K), IsClearingSchedule G B u ∧ u.length = T) ∧
      ∀ u : List (ControlVec V K), IsClearingSchedule G B u → T ≤ u.length := by
  classical
  constructor
  · intro h
    have hlb : ∀ u : List (ControlVec V K), IsClearingSchedule G B u → T ≤ u.length := by
      intro u hu
      have hle : (T : ℕ∞) ≤ (u.length : ℕ∞) := h ▸ minClearingSteps_le_of_isClearingSchedule hu
      exact Nat.cast_le.1 hle
    have hcl : IsClearable G B K :=
      (minClearingSteps_ne_top_iff G B K).1 (h ▸ ENat.natCast_ne_top T)
    have hne : ∃ n : ℕ, ∃ u : List (ControlVec V K),
        IsClearingSchedule G B u ∧ u.length = n := by
      obtain ⟨u, hu⟩ := hcl
      exact ⟨u.length, u, hu, rfl⟩
    let m := Nat.find hne
    obtain ⟨u, hu, hlen⟩ := Nat.find_spec hne
    have hTm : T ≤ m := by
      have := hlb u hu
      omega
    have hmT : m ≤ T := by
      have hle : (m : ℕ∞) ≤ minClearingSteps G B K :=
        le_iInf₂ fun v hv ↦ Nat.cast_le.2 (Nat.find_min' hne ⟨v, hv, rfl⟩)
      rw [h] at hle
      exact Nat.cast_le.1 hle
    exact ⟨⟨u, hu, by omega⟩, hlb⟩
  · rintro ⟨⟨u, hu, rfl⟩, hlb⟩
    exact le_antisymm (minClearingSteps_le_of_isClearingSchedule hu)
      (le_iInf₂ fun v hv ↦ Nat.cast_le.2 (hlb v hv))

theorem minClearingMoves_eq_coe_iff {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K m : ℕ) :
    minClearingMoves G B K = (m : ℕ∞) ↔
      (∃ u : List (ControlVec V K), IsClearingSchedule G B u ∧ u.length = m + 1) ∧
      ∀ u : List (ControlVec V K), IsClearingSchedule G B u → m + 1 ≤ u.length := by
  have h1 : minClearingMoves G B K = (m : ℕ∞) ↔
      minClearingSteps G B K = ((m + 1 : ℕ) : ℕ∞) := by
    rw [minClearingSteps_eq_minClearingMoves_add_one]
    constructor
    · intro h; rw [h, Nat.cast_add, Nat.cast_one]
    · intro h
      cases hm : minClearingMoves G B K with
      | top =>
        rw [hm, top_add] at h
        exact absurd h (ENat.natCast_ne_top _).symm
      | coe k =>
        rw [hm] at h
        have hkm : k + 1 = m + 1 := by exact_mod_cast h
        exact congrArg ((↑) : ℕ → ℕ∞) (Nat.succ.inj hkm)
  rw [h1, minClearingSteps_eq_coe_iff]

end Papers.arxiv_2105_06150
