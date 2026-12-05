module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Quiver.LengthMaximizingInvariant.MaxPathLength
public import PaperLib.Combinatorics.Quiver.LengthMaximizingInvariant.MaximizingPotential

import PaperLib.Combinatorics.Quiver.LengthMaximizingInvariant.StepPotential

/-!
# Acyclic Directed Graphs, Vertex Depth, and Vertex Height

Formalization of the directed acyclic graph setup, vertex depth, vertex height, graph height, and
consecutive-level lemma from Section 3.1 (``, ``,
``) of Hao Wu, *A Stochastic Gradient Descent Theorem and the
Back-Propagation Algorithm* (`main.tex`, lines 553–590,
`arXiv:2104.00539v1`).

## Main declarations

- `Papers.arxiv_2104_00539.digraphInputVertices`,
  `Papers.arxiv_2104_00539.digraphOutputVertices`: input (source) and output (sink) vertex sets,
  with `_def`, `@[simp]` membership, and arc-reversal API lemmas.
- `Papers.arxiv_2104_00539.digraphDepth`, `Papers.arxiv_2104_00539.digraphHeight`,
  `Papers.arxiv_2104_00539.digraphGraphHeight`: vertex depth `d(v)`, vertex height `h(v)`, and
  graph height `H(G)` via `Quiver.maxPathLengthNat`, with zero characterizations and maximum
  path-length characterizations.
- `Papers.arxiv_2104_00539.sup_digraphHeight_eq_sup_digraphDepth`: equality
  `\max_v h(v) = \max_v d(v)` (Part 1 of ``).
- `Papers.arxiv_2104_00539.range_digraphDepth_eq_Icc`,
  `Papers.arxiv_2104_00539.range_digraphHeight_eq_Icc`: consecutive value ranges
  `{0, ..., H(G)}` for depth and height (Part 2 of ``).
- `Papers.arxiv_2104_00539.digraphDepth_adj_add_one_le`,
  `Papers.arxiv_2104_00539.digraphHeight_adj_add_one_le`: edge monotonicity `d(u) + 1 ≤ d(v)` and
  `h(v) + 1 ≤ h(u)` along every directed arc `(u, v)` (Part 3 of ``).

## Source correspondence

- `main.tex` (`arXiv:2104.00539v1`, Section 3.1, lines 553–590):
  - Input and output vertices (`\mathfrak{V}_{in}`, `\mathfrak{V}_{out}`):
    `digraphInputVertices`, `digraphOutputVertices`.
  - ``: `digraphDepth`, `digraphDepth_eq_zero_iff`,
    `coe_digraphDepth_eq_maxPathLengthFrom`, `digraphDepth_eq_max_path_length`.
  - ``: `digraphHeight`, `digraphHeight_eq_zero_iff`,
    `coe_digraphHeight_eq_maxPathLengthFrom`, `digraphHeight_eq_max_path_length`.
  - ``:
    1. `sup_digraphHeight_eq_sup_digraphDepth`, `digraphGraphHeight`;
    2. `range_digraphDepth_eq_Icc`, `range_digraphHeight_eq_Icc`;
    3. `digraphDepth_adj_add_one_le`, `digraphHeight_adj_add_one_le` (and subtracted forms
       `digraphDepth_adj_le_sub_one`, `digraphHeight_adj_le_sub_one`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_00539

open Digraph PaperLib

section Definitions

variable {V : Type*}

/-- The set of input vertices of a digraph `D`, consisting of all source vertices (`D.IsSource`).
-/
def digraphInputVertices (D : Digraph V) : Set V := {v : V | D.IsSource v}

/-- Definitional unfolding of `digraphInputVertices`. -/
lemma digraphInputVertices_def (D : Digraph V) :
    digraphInputVertices D = {v : V | D.IsSource v} := by rfl

/-- Membership in `digraphInputVertices D` characterizes source vertices of `D`. -/
@[simp, grind =]
theorem mem_digraphInputVertices_iff {D : Digraph V} {v : V} :
    v ∈ digraphInputVertices D ↔ D.IsSource v := by
  rw [digraphInputVertices_def]
  exact Iff.rfl

/-- The set of output vertices of a digraph `D`, consisting of all sink vertices (`D.IsSink`). -/
def digraphOutputVertices (D : Digraph V) : Set V := {v : V | D.IsSink v}

/-- Definitional unfolding of `digraphOutputVertices`. -/
lemma digraphOutputVertices_def (D : Digraph V) :
    digraphOutputVertices D = {v : V | D.IsSink v} := by rfl

/-- Membership in `digraphOutputVertices D` characterizes sink vertices of `D`. -/
@[simp, grind =]
theorem mem_digraphOutputVertices_iff {D : Digraph V} {v : V} :
    v ∈ digraphOutputVertices D ↔ D.IsSink v := by
  rw [digraphOutputVertices_def]
  exact Iff.rfl

/-- The input vertices of `D.reverse` coincide with the output vertices of `D`. -/
@[simp]
theorem digraphInputVertices_reverse (D : Digraph V) :
    digraphInputVertices D.reverse = digraphOutputVertices D := by
  ext v
  simp

/-- The output vertices of `D.reverse` coincide with the input vertices of `D`. -/
@[simp]
theorem digraphOutputVertices_reverse (D : Digraph V) :
    digraphOutputVertices D.reverse = digraphInputVertices D := by
  ext v
  simp

/-- The depth `d(v)` of a vertex `v` in a digraph `D`, defined via `Quiver.maxPathLengthNat` on
the converse adjacency quiver `⟨D.reverse.AdjHom⟩`. -/
noncomputable def digraphDepth (D : Digraph V) (v : V) : ℕ :=
  @Quiver.maxPathLengthNat V ⟨D.reverse.AdjHom⟩ v

/-- Definitional unfolding of `digraphDepth`. -/
lemma digraphDepth_def (D : Digraph V) (v : V) :
    digraphDepth D v = @Quiver.maxPathLengthNat V ⟨D.reverse.AdjHom⟩ v := by rfl

/-- The height `h(v)` of a vertex `v` in a digraph `D`, defined via `Quiver.maxPathLengthNat` on
the adjacency quiver `⟨D.AdjHom⟩`. -/
noncomputable def digraphHeight (D : Digraph V) (v : V) : ℕ :=
  @Quiver.maxPathLengthNat V ⟨D.AdjHom⟩ v

/-- Definitional unfolding of `digraphHeight`. -/
lemma digraphHeight_def (D : Digraph V) (v : V) :
    digraphHeight D v = @Quiver.maxPathLengthNat V ⟨D.AdjHom⟩ v := by rfl

/-- The height of a vertex in `D.reverse` equals its depth in `D`. -/
@[simp]
theorem digraphHeight_reverse (D : Digraph V) (v : V) :
    digraphHeight D.reverse v = digraphDepth D v := by rfl

/-- The depth of a vertex in `D.reverse` equals its height in `D`. -/
@[simp]
theorem digraphDepth_reverse (D : Digraph V) (v : V) :
    digraphDepth D.reverse v = digraphHeight D v := by rfl

/-- The height `H(G)` of a digraph `D` on a finite nonempty vertex type, defined as the supremum of
`digraphHeight D` over all vertices. -/
noncomputable def digraphGraphHeight [Fintype V] [Nonempty V] (D : Digraph V) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (digraphHeight D)

/-- Definitional unfolding of `digraphGraphHeight`. -/
lemma digraphGraphHeight_def [Fintype V] [Nonempty V] (D : Digraph V) :
    digraphGraphHeight D = Finset.univ.sup' Finset.univ_nonempty (digraphHeight D) := by rfl

/-- Every vertex has height at most `digraphGraphHeight D`. -/
theorem digraphHeight_le_digraphGraphHeight [Fintype V] [Nonempty V] (D : Digraph V) (v : V) :
    digraphHeight D v ≤ digraphGraphHeight D := by
  rw [digraphGraphHeight_def]
  exact Finset.le_sup' (digraphHeight D) (Finset.mem_univ v)

/-- Some vertex of a finite nonempty digraph `D` attains `digraphGraphHeight D`. -/
theorem exists_digraphHeight_eq_digraphGraphHeight [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ v : V, digraphHeight D v = digraphGraphHeight D := by
  rw [digraphGraphHeight_def]
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (digraphHeight D)
  exact ⟨v, hv.symm⟩

end Definitions

section PathLengthCharacterization

variable {V : Type*}

private lemma quiverIsSink_iff_isSink {D : Digraph V} {v : V} :
    @TauCeti.Quiver.IsSink V ⟨D.AdjHom⟩ v ↔ D.IsSink v := by
  rw [@TauCeti.Quiver.isSink_iff V ⟨D.AdjHom⟩ v, isSink_iff]
  exact forall_congr' fun _ ↦ isEmpty_adjHom_iff

private lemma exists_reverse_arrowWalk_length_eq {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∃ q : TauCeti.ArrowWalk D.reverse.AdjHom v u, q.length = p.length := by
  induction p with
  | nil => exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩
  | @cons x y r e ih =>
    obtain ⟨q, hq⟩ := ih
    have e' : D.reverse.AdjHom y x := ⟨e.down⟩
    let s : TauCeti.ArrowWalk D.reverse.AdjHom y x :=
      @_root_.Quiver.Hom.toPath V ⟨D.reverse.AdjHom⟩ y x e'
    refine ⟨@_root_.Quiver.Path.comp V ⟨D.reverse.AdjHom⟩ y x u s q, ?_⟩
    have h1 : @_root_.Quiver.Path.length V ⟨D.reverse.AdjHom⟩ y u
        (@_root_.Quiver.Path.comp V ⟨D.reverse.AdjHom⟩ y x u s q) =
        1 + @_root_.Quiver.Path.length V ⟨D.reverse.AdjHom⟩ x u q := by
      rw [@_root_.Quiver.Path.length_comp V ⟨D.reverse.AdjHom⟩ y x s u q,
        @_root_.Quiver.Path.length_toPath V ⟨D.reverse.AdjHom⟩ y x e']
    have h2 : @_root_.Quiver.Path.length V ⟨D.AdjHom⟩ u y
        (@_root_.Quiver.Path.cons V ⟨D.AdjHom⟩ u x y r e) =
        @_root_.Quiver.Path.length V ⟨D.AdjHom⟩ u x r + 1 :=
      @_root_.Quiver.Path.length_cons V ⟨D.AdjHom⟩ u x y r e
    have hq' : @_root_.Quiver.Path.length V ⟨D.reverse.AdjHom⟩ x u q =
        @_root_.Quiver.Path.length V ⟨D.AdjHom⟩ u x r := hq
    change @_root_.Quiver.Path.length V ⟨D.reverse.AdjHom⟩ y u
        (@_root_.Quiver.Path.comp V ⟨D.reverse.AdjHom⟩ y x u s q) =
      @_root_.Quiver.Path.length V ⟨D.AdjHom⟩ u y
        (@_root_.Quiver.Path.cons V ⟨D.AdjHom⟩ u x y r e)
    omega

/-- On a finite acyclic digraph `D`, `digraphHeight D` is a length-maximizing invariant on the
adjacency quiver `⟨D.AdjHom⟩`. -/
theorem isLengthMaximizingInvariant_digraphHeight [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    @Quiver.IsLengthMaximizingInvariant V ⟨D.AdjHom⟩ (digraphHeight D) := by
  have hfun : digraphHeight D = @Quiver.maxPathLengthNat V ⟨D.AdjHom⟩ :=
    funext (digraphHeight_def D)
  rw [hfun]
  have hq : @TauCeti.Quiver.IsAcyclic V ⟨D.AdjHom⟩ := isAcyclic_iff_quiverIsAcyclic.mp hD
  have hne := (@Quiver.isAcyclic_iff_forall_maxPathLengthFrom_ne_top V ⟨D.AdjHom⟩ _).mp hq
  exact @Quiver.isLengthMaximizingInvariant_maxPathLengthNat V ⟨D.AdjHom⟩ hne

/-- On a finite acyclic digraph `D`, `digraphDepth D` is a length-maximizing invariant on the
converse adjacency quiver `⟨D.reverse.AdjHom⟩`. -/
theorem isLengthMaximizingInvariant_digraphDepth [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    @Quiver.IsLengthMaximizingInvariant V ⟨D.reverse.AdjHom⟩ (digraphDepth D) :=
  isLengthMaximizingInvariant_digraphHeight hD.reverse

/-- In a finite acyclic digraph `D`, casting `digraphHeight D v` to `ℕ∞` recovers the maximum
outgoing path length `@Quiver.maxPathLengthFrom V ⟨D.AdjHom⟩ v`. -/
theorem coe_digraphHeight_eq_maxPathLengthFrom [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    (v : V) :
    (digraphHeight D v : ℕ∞) = @Quiver.maxPathLengthFrom V ⟨D.AdjHom⟩ v :=
  @Quiver.IsLengthMaximizingInvariant.coe_eq_maxPathLengthFrom V ⟨D.AdjHom⟩ (digraphHeight D)
    (isLengthMaximizingInvariant_digraphHeight hD) v

/-- In a finite acyclic digraph `D`, casting `digraphDepth D v` to `ℕ∞` recovers the maximum
outgoing path length `@Quiver.maxPathLengthFrom V ⟨D.reverse.AdjHom⟩ v` in the converse quiver. -/
theorem coe_digraphDepth_eq_maxPathLengthFrom [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    (v : V) :
    (digraphDepth D v : ℕ∞) = @Quiver.maxPathLengthFrom V ⟨D.reverse.AdjHom⟩ v :=
  coe_digraphHeight_eq_maxPathLengthFrom hD.reverse v

/-- In a finite acyclic digraph `D`, a vertex has height `0` if and only if it is a sink of `D`.
-/
@[simp]
theorem digraphHeight_eq_zero_iff [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {v : V} :
    digraphHeight D v = 0 ↔ D.IsSink v :=
  (@Quiver.IsLengthMaximizingInvariant.eq_zero_iff_isSink V ⟨D.AdjHom⟩ (digraphHeight D)
    (isLengthMaximizingInvariant_digraphHeight hD) v).trans quiverIsSink_iff_isSink

/-- In a finite acyclic digraph `D`, a vertex has depth `0` if and only if it is a source of `D`.
-/
@[simp]
theorem digraphDepth_eq_zero_iff [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {v : V} :
    digraphDepth D v = 0 ↔ D.IsSource v := by
  rw [← digraphHeight_reverse, digraphHeight_eq_zero_iff hD.reverse, isSink_reverse_iff]

/-- In a finite acyclic digraph `D`, a vertex has height `0` if and only if it lies in
`digraphOutputVertices D`. -/
theorem digraphHeight_eq_zero_iff_mem_outputVertices [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) {v : V} :
    digraphHeight D v = 0 ↔ v ∈ digraphOutputVertices D := by
  simp [hD]

/-- In a finite acyclic digraph `D`, a vertex has depth `0` if and only if it lies in
`digraphInputVertices D`. -/
theorem digraphDepth_eq_zero_iff_mem_inputVertices [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) {v : V} :
    digraphDepth D v = 0 ↔ v ∈ digraphInputVertices D := by
  simp [hD]

/-- Every directed walk starting at `u` in a finite acyclic digraph `D` has length at most
`digraphHeight D u`. -/
theorem length_le_digraphHeight [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : p.length ≤ digraphHeight D u :=
  @Quiver.IsStepDecreasing.length_le V ⟨D.AdjHom⟩ (digraphHeight D)
    (@Quiver.IsLengthMaximizingInvariant.isStepDecreasing V ⟨D.AdjHom⟩ (digraphHeight D)
      (isLengthMaximizingInvariant_digraphHeight hD)) u v p

/-- Every directed walk ending at `v` in a finite acyclic digraph `D` has length at most
`digraphDepth D v`. -/
theorem length_le_digraphDepth [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : p.length ≤ digraphDepth D v := by
  obtain ⟨q, hq⟩ := exists_reverse_arrowWalk_length_eq p
  rw [← hq, ← digraphHeight_reverse]
  exact length_le_digraphHeight hD.reverse q

/-- In a finite acyclic digraph `D`, every vertex `v` is the start of a directed walk attaining
length `digraphHeight D v` and ending at an output vertex. -/
theorem exists_arrowWalk_length_eq_digraphHeight [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    (v : V) :
    ∃ (w : V) (p : TauCeti.ArrowWalk D.AdjHom v w),
      p.length = digraphHeight D v ∧ D.IsSink w := by
  obtain ⟨w, p, hp, -, hw_sink⟩ :=
    @Quiver.IsLengthMaximizingInvariant.exists_isTightPath_and_isSink V ⟨D.AdjHom⟩
      (digraphHeight D) (isLengthMaximizingInvariant_digraphHeight hD) v
  exact ⟨w, p, hp, quiverIsSink_iff_isSink.mp hw_sink⟩

/-- In a finite acyclic digraph `D`, every vertex `v` is the target of a directed walk attaining
length `digraphDepth D v` and starting at an input vertex. -/
theorem exists_arrowWalk_length_eq_digraphDepth [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    (v : V) :
    ∃ (u : V) (p : TauCeti.ArrowWalk D.AdjHom u v),
      p.length = digraphDepth D v ∧ D.IsSource u := by
  obtain ⟨u, q, hq, hu⟩ := exists_arrowWalk_length_eq_digraphHeight hD.reverse v
  obtain ⟨p, hp⟩ := exists_reverse_arrowWalk_length_eq q
  exact ⟨u, p, hp.trans (hq.trans (digraphHeight_reverse D v)), isSink_reverse_iff.mp hu⟩

/-- In a finite acyclic digraph `D`, `digraphHeight D v` equals the supremum of lengths of directed
paths in `D` starting at `v`. -/
theorem digraphHeight_eq_max_path_length [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    digraphHeight D v =
      sSup {l : ℕ | ∃ (w : V) (p : TauCeti.ArrowWalk D.AdjHom v w), p.length = l} := by
  obtain ⟨w, p, hp, -⟩ := exists_arrowWalk_length_eq_digraphHeight hD v
  let S : Set ℕ := {l : ℕ | ∃ (u : V) (q : TauCeti.ArrowWalk D.AdjHom v u), q.length = l}
  have hmem : digraphHeight D v ∈ S := ⟨w, p, hp⟩
  have hub : ∀ l ∈ S, l ≤ digraphHeight D v := by
    rintro l ⟨u, q, rfl⟩
    exact length_le_digraphHeight hD q
  exact le_antisymm (le_csSup ⟨digraphHeight D v, hub⟩ hmem)
    (csSup_le ⟨digraphHeight D v, hmem⟩ hub)

/-- In a finite acyclic digraph `D`, `digraphDepth D v` equals the supremum of lengths of directed
paths in `D` ending at `v`. -/
theorem digraphDepth_eq_max_path_length [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    digraphDepth D v =
      sSup {l : ℕ | ∃ (u : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length = l} := by
  rw [← digraphHeight_reverse, digraphHeight_eq_max_path_length hD.reverse v]
  congr 1
  ext l
  constructor
  · rintro ⟨u, q, hq⟩
    obtain ⟨p, hp⟩ := exists_reverse_arrowWalk_length_eq q
    exact ⟨u, p, hp.trans hq⟩
  · rintro ⟨u, p, hp⟩
    obtain ⟨q, hq⟩ := exists_reverse_arrowWalk_length_eq p
    exact ⟨u, q, hq.trans hp⟩

end PathLengthCharacterization

section ConsecutiveLemma

variable {V : Type*}

/-- For every directed arc `D.Adj u v` in a finite acyclic digraph `D`,
`digraphHeight D v + 1 ≤ digraphHeight D u`. -/
theorem digraphHeight_adj_add_one_le [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (huv : D.Adj u v) : digraphHeight D v + 1 ≤ digraphHeight D u :=
  @Quiver.IsStepDecreasing.step_le V ⟨D.AdjHom⟩ (digraphHeight D)
    (@Quiver.IsLengthMaximizingInvariant.isStepDecreasing V ⟨D.AdjHom⟩ (digraphHeight D)
      (isLengthMaximizingInvariant_digraphHeight hD)) u v ⟨huv⟩

/-- For every directed arc `D.Adj u v` in a finite acyclic digraph `D`,
`digraphDepth D u + 1 ≤ digraphDepth D v`. -/
theorem digraphDepth_adj_add_one_le [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (huv : D.Adj u v) : digraphDepth D u + 1 ≤ digraphDepth D v :=
  digraphHeight_adj_add_one_le hD.reverse (show D.reverse.Adj v u from huv)

/-- Subtracted form of `digraphHeight_adj_add_one_le`: for every arc `D.Adj u v` in a finite
acyclic digraph `D`, `digraphHeight D v ≤ digraphHeight D u - 1` (with `1 ≤ digraphHeight D u`).
-/
theorem digraphHeight_adj_le_sub_one [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (huv : D.Adj u v) : digraphHeight D v ≤ digraphHeight D u - 1 := by
  have h := digraphHeight_adj_add_one_le hD huv
  omega

/-- Subtracted form of `digraphDepth_adj_add_one_le`: for every arc `D.Adj u v` in a finite
acyclic digraph `D`, `digraphDepth D u ≤ digraphDepth D v - 1` (with `1 ≤ digraphDepth D v`). -/
theorem digraphDepth_adj_le_sub_one [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (huv : D.Adj u v) : digraphDepth D u ≤ digraphDepth D v - 1 := by
  have h := digraphDepth_adj_add_one_le hD huv
  omega

/-- In a finite nonempty acyclic digraph `D`, the maximum height over all vertices equals the
maximum depth over all vertices. -/
theorem sup_digraphHeight_eq_sup_digraphDepth [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsAcyclic) :
    Finset.univ.sup' Finset.univ_nonempty (digraphHeight D) =
      Finset.univ.sup' Finset.univ_nonempty (digraphDepth D) := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty (digraphHeight D) fun u _ ↦ ?_
    obtain ⟨v, p, hp, -⟩ := exists_arrowWalk_length_eq_digraphHeight hD u
    calc digraphHeight D u = p.length := hp.symm
      _ ≤ digraphDepth D v := length_le_digraphDepth hD p
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (digraphDepth D) :=
        Finset.le_sup' (digraphDepth D) (Finset.mem_univ v)
  · refine Finset.sup'_le Finset.univ_nonempty (digraphDepth D) fun v _ ↦ ?_
    obtain ⟨u, p, hp, -⟩ := exists_arrowWalk_length_eq_digraphDepth hD v
    calc digraphDepth D v = p.length := hp.symm
      _ ≤ digraphHeight D u := length_le_digraphHeight hD p
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (digraphHeight D) :=
        Finset.le_sup' (digraphHeight D) (Finset.mem_univ u)

/-- In a finite nonempty acyclic digraph `D`, `digraphGraphHeight D` equals the maximum depth over
all vertices. -/
theorem digraphGraphHeight_eq_sup_digraphDepth [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsAcyclic) :
    digraphGraphHeight D = Finset.univ.sup' Finset.univ_nonempty (digraphDepth D) := by
  rw [digraphGraphHeight_def]
  exact sup_digraphHeight_eq_sup_digraphDepth hD

/-- In a finite nonempty acyclic digraph `D`, every vertex has depth at most
`digraphGraphHeight D`. -/
theorem digraphDepth_le_digraphGraphHeight [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsAcyclic) (v : V) :
    digraphDepth D v ≤ digraphGraphHeight D := by
  rw [digraphGraphHeight_eq_sup_digraphDepth hD]
  exact Finset.le_sup' (digraphDepth D) (Finset.mem_univ v)

/-- Arc reversal preserves `digraphGraphHeight` on any finite nonempty acyclic digraph `D`. -/
theorem digraphGraphHeight_reverse [Fintype V] [Nonempty V] {D : Digraph V} (hD : D.IsAcyclic) :
    digraphGraphHeight D.reverse = digraphGraphHeight D := by
  rw [digraphGraphHeight_def, digraphGraphHeight_def]
  have hfun : digraphHeight D.reverse = digraphDepth D := funext (digraphHeight_reverse D)
  rw [hfun, ← sup_digraphHeight_eq_sup_digraphDepth hD]

private lemma exists_digraphHeight_eq_sub [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    ∀ (d : ℕ) (v : V), d ≤ digraphHeight D v →
      ∃ w : V, digraphHeight D w = digraphHeight D v - d := by
  intro d
  induction d with
  | zero =>
    intro v _
    exact ⟨v, Nat.sub_zero _⟩
  | succ d ih =>
    intro v hd
    have hne : digraphHeight D v ≠ 0 := by omega
    obtain ⟨u, hu⟩ :=
      @Quiver.IsLengthMaximizingInvariant.exists_hasTightStep_of_ne_zero V ⟨D.AdjHom⟩
        (digraphHeight D) (isLengthMaximizingInvariant_digraphHeight hD) v hne
    have hstep : digraphHeight D u + 1 = digraphHeight D v :=
      @Quiver.HasTightStep.step_eq V ⟨D.AdjHom⟩ (digraphHeight D) v u hu
    obtain ⟨w, hw⟩ := ih u (by omega)
    refine ⟨w, ?_⟩
    omega

/-- In a finite nonempty acyclic digraph `D`, the range of `digraphHeight D` is the integer
interval `Set.Icc 0 (digraphGraphHeight D)`. -/
theorem range_digraphHeight_eq_Icc [Fintype V] [Nonempty V] {D : Digraph V} (hD : D.IsAcyclic) :
    Set.range (digraphHeight D) = Set.Icc 0 (digraphGraphHeight D) := by
  ext k
  refine ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩
    exact ⟨Nat.zero_le _, digraphHeight_le_digraphGraphHeight D v⟩
  · rintro ⟨-, hk⟩
    obtain ⟨v, hv⟩ := exists_digraphHeight_eq_digraphGraphHeight D
    obtain ⟨w, hw⟩ := exists_digraphHeight_eq_sub hD (digraphGraphHeight D - k) v (by omega)
    refine ⟨w, ?_⟩
    omega

/-- In a finite nonempty acyclic digraph `D`, the range of `digraphDepth D` is the integer interval
`Set.Icc 0 (digraphGraphHeight D)`. -/
theorem range_digraphDepth_eq_Icc [Fintype V] [Nonempty V] {D : Digraph V} (hD : D.IsAcyclic) :
    Set.range (digraphDepth D) = Set.Icc 0 (digraphGraphHeight D) := by
  have h := range_digraphHeight_eq_Icc hD.reverse
  have hfun : digraphHeight D.reverse = digraphDepth D := funext (digraphHeight_reverse D)
  rwa [hfun, digraphGraphHeight_reverse hD] at h

end ConsecutiveLemma

end Papers.arxiv_2104_00539
