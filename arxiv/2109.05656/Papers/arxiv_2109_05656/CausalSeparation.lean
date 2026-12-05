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

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import Papers.arxiv_2109_05656.NonnegPsdRank

/-!
# Graphical d-Separation, Path Blocking, and Nonnegative Rank Bounds

This module formalizes the graphical causal model preliminaries, path-blocking characterization
of $d$-separation, and $d$-separation nonnegative-rank bounds of *Restricted Hidden Cardinality
Constraints in Causal Models* (`arXiv:2109.05656`, Beata Zjawin, Elie Wolfe, Robert W. Spekkens)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_05656.IsPathBlockedBy`, `Papers.arxiv_2109_05656.IsDSeparatedViaBlocking`,
  `Papers.arxiv_2109_05656.isAcyclic_forall_blocked_iff_dSeparated`,
  `Papers.arxiv_2109_05656.hasBayesianFactorization_configCondIndep_of_dSeparated`: equivalence
  between explicit fork/chain/collider path blocking and `Digraph.DSeparated`, plus the directed
  global Markov property for Bayesian networks.
- `Papers.arxiv_2109_05656.marginalProbSet`, `Papers.arxiv_2109_05656.marginalMatrixSet`,
  `Papers.arxiv_2109_05656.marginalMatrixTwo`,
  `Papers.arxiv_2109_05656.nonnegRank_marginalMatrixSet_le_card_of_dSeparated`,
  `Papers.arxiv_2109_05656.nonnegRank_marginalMatrixTwo_le_card_of_dSeparated`,
  `Papers.arxiv_2109_05656.nonnegRank_marginalMatrixTwo_le_mul_card_of_dSeparated_pair`:
  bipartite marginal matrices and the $d$-separation nonnegative-rank lower bound on hidden
  cardinalities.
- `Papers.arxiv_2109_05656.ThreeCausalVar`, `Papers.arxiv_2109_05656.threeCausalVarEquiv`,
  `Papers.arxiv_2109_05656.fig1aDigraph`, `Papers.arxiv_2109_05656.fig1bDigraph`,
  `Papers.arxiv_2109_05656.FourMediatorVar`, `Papers.arxiv_2109_05656.fourMediatorVarEquiv`,
  `Papers.arxiv_2109_05656.fig1cDigraph`: common-cause, causal-mediary, and combined
  $d$-separation DAGs with their nonnegative rank bounds.

## Source correspondence

- `example_long.tex`:
  - Section 2 (`\label{def:d-sep}`, lines 60–94): `IsPathBlockedBy`, `IsDSeparatedViaBlocking`,
    `isAcyclic_forall_blocked_iff_dSeparated`,
    `hasBayesianFactorization_configCondIndep_of_dSeparated`.
  - Section 3 (`\label{cor}`, lines 184–209):
    `marginalMatrixSet`, `marginalMatrixTwo`,
    `nonnegRank_marginalMatrixSet_le_card_of_dSeparated`,
    `nonnegRank_marginalMatrixTwo_le_card_of_dSeparated`,
    `nonnegRank_marginalMatrixTwo_le_mul_card_of_dSeparated_pair`.
- `d-sep.tex`:
  `fig1aDigraph`, `fig1bDigraph`, `fig1cDigraph`, `nonnegRank_fig1aDigraph_le`,
  `nonnegRank_fig1bDigraph_le`, `nonnegRank_fig1cDigraph_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2109_05656

/-! ### 1. Path Blocking, d-Separation Equivalence, and Markov Property -/

section DSeparationEquivalence

variable {V : Type*}

/-- Explicit path-blocking condition on a skeleton walk `p : D.toSimpleGraphInclusive.Walk a b`
by a vertex set `Z`: either an endpoint belongs to `Z`, or some interior triple `(left, mid, right)`
is a fork (`left ← mid → right`) or chain (`left → mid → right` or `left ← mid ← right`) with
`mid ∈ Z`, or a collider (`left → mid ← right`) such that neither `mid` nor any descendant of `mid`
belongs to `Z`. -/
def IsPathBlockedBy (D : Digraph V) (Z : Set V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) : Prop :=
  (a ∈ Z ∨ b ∈ Z) ∨
    ∃ k : ℕ, k + 1 < p.length ∧
      let left := p.getVert k
      let mid := p.getVert (k + 1)
      let right := p.getVert (k + 2)
      (((D.Adj mid left ∧ D.Adj mid right) ∨
        (D.Adj left mid ∧ D.Adj mid right) ∨
        (D.Adj right mid ∧ D.Adj mid left)) ∧ mid ∈ Z) ∨
      ((D.Adj left mid ∧ D.Adj right mid) ∧
        mid ∉ Z ∧ ∀ d ∈ D.descendantSet {mid}, d ∉ Z)

/-- Definitional equality unfolding `IsPathBlockedBy`. -/
lemma isPathBlockedBy_def (D : Digraph V) (Z : Set V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) :
    IsPathBlockedBy D Z p =
      ((a ∈ Z ∨ b ∈ Z) ∨
        ∃ k : ℕ, k + 1 < p.length ∧
          let left := p.getVert k
          let mid := p.getVert (k + 1)
          let right := p.getVert (k + 2)
          (((D.Adj mid left ∧ D.Adj mid right) ∨
            (D.Adj left mid ∧ D.Adj mid right) ∨
            (D.Adj right mid ∧ D.Adj mid left)) ∧ mid ∈ Z) ∨
          ((D.Adj left mid ∧ D.Adj right mid) ∧
            mid ∉ Z ∧ ∀ d ∈ D.descendantSet {mid}, d ∉ Z)) := rfl

/-- Characterization of `IsPathBlockedBy`. -/
@[simp, grind =]
lemma isPathBlockedBy_iff {D : Digraph V} {Z : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} :
    IsPathBlockedBy D Z p ↔
      (a ∈ Z ∨ b ∈ Z) ∨
        ∃ k : ℕ, k + 1 < p.length ∧
          let left := p.getVert k
          let mid := p.getVert (k + 1)
          let right := p.getVert (k + 2)
          (((D.Adj mid left ∧ D.Adj mid right) ∨
            (D.Adj left mid ∧ D.Adj mid right) ∨
            (D.Adj right mid ∧ D.Adj mid left)) ∧ mid ∈ Z) ∨
          ((D.Adj left mid ∧ D.Adj right mid) ∧
            mid ∉ Z ∧ ∀ d ∈ D.descendantSet {mid}, d ∉ Z) := Iff.rfl

/-- Explicit blocking formulation of $d$-separation: `X` and `Y` are separated by `Z` if `Z`
blocks every simple path from any vertex in `X` to any vertex in `Y`. -/
def IsDSeparatedViaBlocking (D : Digraph V) (X Y Z : Set V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ Y, ∀ p : D.toSimpleGraphInclusive.Walk a b, p.IsPath → IsPathBlockedBy D Z p

/-- Definitional equality unfolding `IsDSeparatedViaBlocking`. -/
lemma isDSeparatedViaBlocking_def (D : Digraph V) (X Y Z : Set V) :
    IsDSeparatedViaBlocking D X Y Z =
      (∀ a ∈ X, ∀ b ∈ Y, ∀ p : D.toSimpleGraphInclusive.Walk a b,
        p.IsPath → IsPathBlockedBy D Z p) := rfl

/-- Characterization of `IsDSeparatedViaBlocking`. -/
@[simp, grind =]
lemma isDSeparatedViaBlocking_iff {D : Digraph V} {X Y Z : Set V} :
    IsDSeparatedViaBlocking D X Y Z ↔
      ∀ a ∈ X, ∀ b ∈ Y, ∀ p : D.toSimpleGraphInclusive.Walk a b,
        p.IsPath → IsPathBlockedBy D Z p := Iff.rfl

private lemma toSimpleGraphInclusive_adj_eq {D : Digraph V} {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- On any walk in the skeleton of a digraph, every interior triple is a fork, a forward
chain, a backward chain, or a collider. -/
theorem walk_interior_triple_cases {D : Digraph V} {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) {k : ℕ} (hk : k + 1 < p.length) :
    (D.Adj (p.getVert (k + 1)) (p.getVert k) ∧ D.Adj (p.getVert (k + 1)) (p.getVert (k + 2))) ∨
      (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧ D.Adj (p.getVert (k + 1)) (p.getVert (k + 2))) ∨
      (D.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) ∧ D.Adj (p.getVert (k + 1)) (p.getVert k)) ∨
      (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
        D.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) := by
  have h1 := (toSimpleGraphInclusive_adj_eq.mp (p.adj_getVert_succ (by omega : k < p.length))).2
  have h2 := (toSimpleGraphInclusive_adj_eq.mp (p.adj_getVert_succ hk)).2
  rcases h1 with hlm | hml <;> rcases h2 with hmr | hrm
  · exact .inr (.inl ⟨hlm, hmr⟩)
  · exact .inr (.inr (.inr ⟨hlm, hrm⟩))
  · exact .inl ⟨hml, hmr⟩
  · exact .inr (.inr (.inl ⟨hrm, hml⟩))

/-- Membership in `D.ancestralClosure Z` holds if and only if the vertex itself lies in `Z` or some
descendant of it lies in `Z`. -/
theorem mem_ancestralClosure_iff_mem_or_exists_descendant (D : Digraph V) (Z : Set V) (m : V) :
    m ∈ D.ancestralClosure Z ↔ m ∈ Z ∨ ∃ d ∈ D.descendantSet {m}, d ∈ Z := by
  constructor
  · rintro ⟨z, hzZ, hmz⟩
    exact .inr ⟨z, ⟨m, Set.mem_singleton m, hmz⟩, hzZ⟩
  · rintro (hmZ | ⟨d, ⟨v, hv, hmd⟩, hdZ⟩)
    · exact D.subset_ancestralClosure Z hmZ
    · rw [Set.mem_singleton_iff] at hv
      subst hv
      exact ⟨d, hdZ, hmd⟩

/-- In an acyclic digraph `D`, failure of `IsPathBlockedBy D Z p` coincides with `D.IsActiveWalk Z
p` for every walk `p` in the skeleton. -/
theorem isAcyclic_not_isPathBlockedBy_iff_isActiveWalk {D : Digraph V} (hD : D.IsAcyclic)
    (Z : Set V) {a b : V} (p : D.toSimpleGraphInclusive.Walk a b) :
    ¬ IsPathBlockedBy D Z p ↔ D.IsActiveWalk Z p := by
  rw [isPathBlockedBy_iff, Digraph.isActiveWalk_iff]
  have hor := hD.isOriented
  have hnot : ∀ k, k + 1 < p.length →
      ((¬ ((((D.Adj (p.getVert (k + 1)) (p.getVert k) ∧
              D.Adj (p.getVert (k + 1)) (p.getVert (k + 2))) ∨
             (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
              D.Adj (p.getVert (k + 1)) (p.getVert (k + 2))) ∨
             (D.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) ∧
              D.Adj (p.getVert (k + 1)) (p.getVert k))) ∧ p.getVert (k + 1) ∈ Z) ∨
            ((D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
              D.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) ∧
             p.getVert (k + 1) ∉ Z ∧
             ∀ d ∈ D.descendantSet {p.getVert (k + 1)}, d ∉ Z))) ↔
        ((D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
          D.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) →
            p.getVert (k + 1) ∈ D.ancestralClosure Z) ∧
         (¬ (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
             D.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) →
            p.getVert (k + 1) ∉ Z))) := by
    intro k hk
    have hcases := walk_interior_triple_cases p hk
    have hanc := mem_ancestralClosure_iff_mem_or_exists_descendant D Z (p.getVert (k + 1))
    constructor
    · intro hno
      refine ⟨fun hc ↦ ?_, fun hnc hz ↦ ?_⟩
      · rw [hanc]
        by_contra hnot
        rw [not_or] at hnot
        push Not at hnot
        exact hno (.inr ⟨hc, hnot.1, hnot.2⟩)
      · apply hno; refine .inl ⟨?_, hz⟩
        rcases hcases with hfk | hfwd | hbwd | hc
        · exact .inl hfk
        · exact .inr (.inl hfwd)
        · exact .inr (.inr hbwd)
        · exact (hnc hc).elim
    · rintro ⟨hcol, hnon⟩
      rintro (⟨hfcb, hz⟩ | ⟨hc, hnz, hnd⟩)
      · have hnc : ¬ (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
            D.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) := by
          rintro ⟨hlm, hrm⟩
          rcases hfcb with ⟨hml, _⟩ | ⟨_, hmr⟩ | ⟨_, hml⟩
          · exact hor.not_adj_symm hlm hml
          · exact hor.not_adj_symm hrm hmr
          · exact hor.not_adj_symm hlm hml
        exact hnon hnc hz
      · have hmem := hanc.mp (hcol hc)
        rcases hmem with hz | ⟨d, hd, hdz⟩
        · exact hnz hz
        · exact hnd d hd hdz
  refine ⟨fun h ↦ ⟨fun haZ ↦ h (.inl (.inl haZ)), fun hbZ ↦ h (.inl (.inr hbZ)),
    fun k hk ↦ (hnot k hk).mp fun hblk ↦ h (.inr ⟨k, hk, hblk⟩)⟩, ?_⟩
  rintro ⟨ha, hb, hrest⟩ ((haZ | hbZ) | ⟨k, hk, hblk⟩)
  · exact ha haZ
  · exact hb hbZ
  · exact (hnot k hk).mpr (hrest k hk) hblk

/-- In an acyclic digraph `D`, blocking every simple path from `X` to `Y` by `Z` is equivalent to
`D.DSeparated X Y Z`. -/
theorem isAcyclic_forall_blocked_iff_dSeparated {D : Digraph V} (hD : D.IsAcyclic)
    (X Y Z : Set V) :
    IsDSeparatedViaBlocking D X Y Z ↔ D.DSeparated X Y Z := by
  rw [isDSeparatedViaBlocking_iff, Digraph.dSeparated_iff]
  refine ⟨fun h a ha b hb p hp ↦ ?_, fun h a ha b hb p hp ↦ ?_⟩
  · have hblk := h a ha b hb p hp.2
    exact (isAcyclic_not_isPathBlockedBy_iff_isActiveWalk hD Z p).mpr hp.1 hblk
  · by_contra hnb
    exact h ha hb p ⟨(isAcyclic_not_isPathBlockedBy_iff_isActiveWalk hD Z p).mp hnb, hp⟩

/-- For query sets disjoint from `Z` in an acyclic digraph `D`, `D.DSeparated X Y Z` holds if and
only if every simple path from `X` to `Y` contains an interior blocking triple. -/
theorem isAcyclic_forall_interiorBlocked_iff_dSeparated_of_disjoint {D : Digraph V}
    (hD : D.IsAcyclic) {X Y Z : Set V} (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    D.DSeparated X Y Z ↔
      ∀ a ∈ X, ∀ b ∈ Y, ∀ p : D.toSimpleGraphInclusive.Walk a b, p.IsPath →
        ∃ k : ℕ, k + 1 < p.length ∧
          let left := p.getVert k
          let mid := p.getVert (k + 1)
          let right := p.getVert (k + 2)
          (((D.Adj mid left ∧ D.Adj mid right) ∨
            (D.Adj left mid ∧ D.Adj mid right) ∨
            (D.Adj right mid ∧ D.Adj mid left)) ∧ mid ∈ Z) ∨
          ((D.Adj left mid ∧ D.Adj right mid) ∧
            mid ∉ Z ∧ ∀ d ∈ D.descendantSet {mid}, d ∉ Z) := by
  rw [← isAcyclic_forall_blocked_iff_dSeparated hD X Y Z, isDSeparatedViaBlocking_iff]
  refine ⟨fun h a ha b hb p hp ↦ ?_, fun h a ha b hb p hp ↦ ?_⟩
  · have haZ : a ∉ Z := Set.disjoint_left.mp hXZ ha
    have hbZ : b ∉ Z := Set.disjoint_left.mp hYZ hb
    simpa [isPathBlockedBy_iff, haZ, hbZ] using h a ha b hb p hp
  · exact .inr (h a ha b hb p hp)

/-- Verma–Pearl bridge: any Bayesian network over an acyclic digraph `D` turns $d$-separation
`D.DSeparated X Y Z` into conditional independence `configCondIndep` for pairwise disjoint query
sets `X, Y, Z`. -/
theorem hasBayesianFactorization_configCondIndep_of_dSeparated [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {D : Digraph V} (hD : D.IsAcyclic)
    {p : (∀ v, α v) → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hfac : ProbabilityTheory.HasBayesianFactorization D p) {X Y Z : Set V}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hsep : D.DSeparated X Y Z) :
    ProbabilityTheory.configCondIndep hp X Y Z :=
  hfac.isDirectedGlobalMarkov hp hD hXY hXZ hYZ hsep

end DSeparationEquivalence

/-! ### 2. Bipartite Marginal Matrices and d-Separation Rank Bounds -/

section MarginalMatricesAndRankBounds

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

private lemma hasBayesianFactorization_isProbDist_of_isAcyclic {V : Type*} [Fintype V]
    {α : V → Type*} [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {D : Digraph V}
    (hD : D.IsAcyclic) {p : (∀ v, α v) → ℝ}
    (hfac : ProbabilityTheory.HasBayesianFactorization D p) :
    ProbabilityTheory.IsProbDist p := by
  have _ : ∀ v, Nonempty (α v) := hasBayesianFactorization_nonempty_coord hD hfac
  exact hfac.isProbDist hD

section Marginals

variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]

/-- Marginal probability vector on an arbitrary subset `S : Set V`. -/
noncomputable def marginalProbSet (p : (∀ v, α v) → ℝ) (S : Set V)
    (sCfg : ∀ v : S, α v.1) : ℝ := by
  classical
  exact ∑ w : ∀ v, α v, Set.indicator {w : ∀ v, α v | ∀ v : S, w v.1 = sCfg v} p w

/-- Definitional equality unfolding `marginalProbSet`. -/
lemma marginalProbSet_def (p : (∀ v, α v) → ℝ) (S : Set V) (sCfg : ∀ v : S, α v.1) :
    marginalProbSet p S sCfg =
      (by classical
        exact ∑ w : ∀ v, α v, Set.indicator {w : ∀ v, α v | ∀ v : S, w v.1 = sCfg v} p w) := rfl

/-- Bipartite marginal probability matrix `P_{X, Y}` between vertex subsets `X, Y : Set V`. -/
noncomputable def marginalMatrixSet (p : (∀ v, α v) → ℝ) (X Y : Set V) :
    Matrix (∀ v : X, α v.1) (∀ v : Y, α v.1) ℝ := by
  classical
  exact Matrix.of fun xCfg yCfg ↦
    ∑ w : ∀ v, α v, Set.indicator
      {w : ∀ v, α v | (∀ v : X, w v.1 = xCfg v) ∧ (∀ v : Y, w v.1 = yCfg v)} p w

/-- Definitional equality unfolding `marginalMatrixSet`. -/
lemma marginalMatrixSet_def (p : (∀ v, α v) → ℝ) (X Y : Set V) :
    marginalMatrixSet p X Y =
      (by classical
        exact Matrix.of fun xCfg yCfg ↦
          ∑ w : ∀ v, α v, Set.indicator
            {w : ∀ v, α v | (∀ v : X, w v.1 = xCfg v) ∧ (∀ v : Y, w v.1 = yCfg v)} p w) := rfl

/-- Entrywise evaluation of `marginalMatrixSet`. -/
@[simp, grind =]
lemma marginalMatrixSet_apply (p : (∀ v, α v) → ℝ) (X Y : Set V)
    (xCfg : ∀ v : X, α v.1) (yCfg : ∀ v : Y, α v.1) :
    marginalMatrixSet p X Y xCfg yCfg =
      (by classical
        exact ∑ w : ∀ v, α v, Set.indicator
          {w : ∀ v, α v | (∀ v : X, w v.1 = xCfg v) ∧ (∀ v : Y, w v.1 = yCfg v)} p w) := rfl

/-- Single-variable bipartite marginal matrix `P_{xVar, yVar}` of `p`. -/
noncomputable def marginalMatrixTwo (p : (∀ v, α v) → ℝ) (xVar yVar : V) :
    Matrix (α xVar) (α yVar) ℝ := by
  classical
  exact Matrix.of fun x y ↦
    ∑ w : ∀ v, α v, Set.indicator {w : ∀ v, α v | w xVar = x ∧ w yVar = y} p w

/-- Definitional equality unfolding `marginalMatrixTwo`. -/
lemma marginalMatrixTwo_def (p : (∀ v, α v) → ℝ) (xVar yVar : V) :
    marginalMatrixTwo p xVar yVar =
      (by classical
        exact Matrix.of fun x y ↦
          ∑ w : ∀ v, α v, Set.indicator {w : ∀ v, α v | w xVar = x ∧ w yVar = y} p w) := rfl

/-- Entrywise evaluation of `marginalMatrixTwo`. -/
@[simp, grind =]
lemma marginalMatrixTwo_apply (p : (∀ v, α v) → ℝ) (xVar yVar : V)
    (x : α xVar) (y : α yVar) :
    marginalMatrixTwo p xVar yVar x y =
      (by classical
        exact ∑ w : ∀ v, α v, Set.indicator {w : ∀ v, α v | w xVar = x ∧ w yVar = y} p w) := rfl

private lemma sum_congr_fintype {β : Type*} {i j : Fintype β} {f g : β → ℝ}
    (h : ∀ x, f x = g x) :
    @Finset.sum β ℝ _ (@Finset.univ β i) f = @Finset.sum β ℝ _ (@Finset.univ β j) g := by
  rw [Subsingleton.elim i j]
  exact Finset.sum_congr rfl fun x _ ↦ h x

/-- Relation between `marginalProbSet` and `ProbabilityTheory.cylinderMarginal`. -/
lemma marginalProbSet_eq_cylinderMarginal (p : (∀ v, α v) → ℝ) (S : Set V) (w₀ : ∀ v, α v) :
    marginalProbSet p S (fun v ↦ w₀ v.1) = ProbabilityTheory.cylinderMarginal p S w₀ := by
  classical
  rw [marginalProbSet_def, ProbabilityTheory.cylinderMarginal_eq_sum]
  refine sum_congr_fintype fun w ↦ ?_
  by_cases h : ∀ v ∈ S, w v = w₀ v
  · have hm : w ∈ {w : ∀ v, α v | ∀ v : S, w v.1 = w₀ v.1} := fun v ↦ h v.1 v.2
    rw [Set.indicator_of_mem hm, ite_eq_left h]
  · have hnm : w ∉ {w : ∀ v, α v | ∀ v : S, w v.1 = w₀ v.1} :=
      fun hm ↦ h fun v hv ↦ hm ⟨v, hv⟩
    rw [Set.indicator_of_notMem hnm, ite_eq_right h]

/-- Relation between `marginalMatrixSet` and `ProbabilityTheory.cylinderMarginal`. -/
lemma marginalMatrixSet_eq_cylinderMarginal (p : (∀ v, α v) → ℝ) (X Y : Set V) (w₀ : ∀ v, α v) :
    marginalMatrixSet p X Y (fun v ↦ w₀ v.1) (fun v ↦ w₀ v.1) =
      ProbabilityTheory.cylinderMarginal p (X ∪ Y) w₀ := by
  classical
  rw [marginalMatrixSet_apply, ProbabilityTheory.cylinderMarginal_eq_sum]
  refine sum_congr_fintype fun w ↦ ?_
  by_cases h : ∀ v ∈ X ∪ Y, w v = w₀ v
  · have hm : w ∈ {w : ∀ v, α v | (∀ v : X, w v.1 = w₀ v.1) ∧ (∀ v : Y, w v.1 = w₀ v.1)} :=
      ⟨fun v ↦ h v.1 (.inl v.2), fun v ↦ h v.1 (.inr v.2)⟩
    rw [Set.indicator_of_mem hm, ite_eq_left h]
  · have hnm : w ∉ {w : ∀ v, α v | (∀ v : X, w v.1 = w₀ v.1) ∧ (∀ v : Y, w v.1 = w₀ v.1)} :=
      fun ⟨hx, hy⟩ ↦ h fun v hv ↦ hv.elim (fun hvX ↦ hx ⟨v, hvX⟩) (fun hvY ↦ hy ⟨v, hvY⟩)
    rw [Set.indicator_of_notMem hnm, ite_eq_right h]

/-- Relation between `marginalMatrixTwo` and `ProbabilityTheory.cylinderMarginal`. -/
lemma marginalMatrixTwo_eq_cylinderMarginal (p : (∀ v, α v) → ℝ) (xVar yVar : V)
    (w₀ : ∀ v, α v) :
    marginalMatrixTwo p xVar yVar (w₀ xVar) (w₀ yVar) =
      ProbabilityTheory.cylinderMarginal p {xVar, yVar} w₀ := by
  classical
  rw [marginalMatrixTwo_apply, ProbabilityTheory.cylinderMarginal_eq_sum]
  refine sum_congr_fintype fun w ↦ ?_
  by_cases h : ∀ v ∈ ({xVar, yVar} : Set V), w v = w₀ v
  · have hm : w ∈ {w : ∀ v, α v | w xVar = w₀ xVar ∧ w yVar = w₀ yVar} :=
      ⟨h xVar (by simp), h yVar (by simp)⟩
    rw [Set.indicator_of_mem hm, ite_eq_left h]
  · have hnm : w ∉ {w : ∀ v, α v | w xVar = w₀ xVar ∧ w yVar = w₀ yVar} :=
      fun ⟨hx, hy⟩ ↦ h (by rintro v (rfl | rfl) <;> assumption)
    rw [Set.indicator_of_notMem hnm, ite_eq_right h]

/-- Canonical equivalence between `α xVar` and `(∀ v : ({xVar} : Set V), α v.1)`. -/
def singletonConfigEquiv (xVar : V) : (∀ v : ({xVar} : Set V), α v.1) ≃ α xVar where
  toFun f := f ⟨xVar, Set.mem_singleton xVar⟩
  invFun x v := v.2.symm ▸ x
  left_inv f := funext fun v ↦ by
    obtain ⟨w, hw⟩ := v
    rw [Set.mem_singleton_iff] at hw
    subst hw
    rfl
  right_inv _ := rfl

/-- `marginalMatrixTwo` equals `marginalMatrixSet` on singletons up to canonical reindexing. -/
lemma marginalMatrixTwo_eq_submatrix_marginalMatrixSet (p : (∀ v, α v) → ℝ) (xVar yVar : V) :
    marginalMatrixTwo p xVar yVar =
      (marginalMatrixSet p {xVar} {yVar}).submatrix
        (singletonConfigEquiv xVar).symm (singletonConfigEquiv yVar).symm := by
  classical
  ext x y
  rw [Matrix.submatrix_apply, marginalMatrixTwo_apply, marginalMatrixSet_apply]
  refine sum_congr_fintype fun w ↦ ?_
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨v', hv'⟩ := v; rw [Set.mem_singleton_iff] at hv'; subst hv'; exact hx
    · obtain ⟨v', hv'⟩ := v; rw [Set.mem_singleton_iff] at hv'; subst hv'; exact hy
  · rintro ⟨hx, hy⟩
    exact ⟨hx ⟨xVar, Set.mem_singleton xVar⟩, hy ⟨yVar, Set.mem_singleton yVar⟩⟩

/-- The nonnegative rank of `marginalMatrixSet p {xVar} {yVar}` equals that of `marginalMatrixTwo
p xVar yVar`. -/
lemma nonnegRank_marginalMatrixSet_singleton_eq_marginalMatrixTwo
    (p : (∀ v, α v) → ℝ) (xVar yVar : V) :
    nonnegRank (marginalMatrixSet p {xVar} {yVar}) =
      nonnegRank (marginalMatrixTwo p xVar yVar) := by
  rw [marginalMatrixTwo_eq_submatrix_marginalMatrixSet,
    nonnegRank_submatrix_equiv (marginalMatrixSet p {xVar} {yVar})
      (singletonConfigEquiv xVar).symm (singletonConfigEquiv yVar).symm]

omit [Fintype V] [∀ v, Fintype (α v)] in
private lemma sum_indicator_and_cfg_eq {S : Set V} [Fintype (∀ v : S, α v.1)]
    (P : (∀ v, α v) → Prop) (p : (∀ v, α v) → ℝ) (w : ∀ v, α v) :
    (∑ sCfg : ∀ v : S, α v.1, Set.indicator
      {u : ∀ v, α v | P u ∧ ∀ v : S, u v.1 = sCfg v} p w) =
      Set.indicator {u : ∀ v, α v | P u} p w := by
  classical
  by_cases hP : P w
  · have hm : w ∈ {u : ∀ v, α v | P u} := hP
    rw [Set.indicator_of_mem hm, Finset.sum_eq_single (fun v : S ↦ w v.1)]
    · have hm2 : w ∈ {u : ∀ v, α v | P u ∧ ∀ v : S, u v.1 = w v.1} := ⟨hP, fun _ ↦ rfl⟩
      exact Set.indicator_of_mem hm2 p
    · intro sCfg _ hne
      have hnm : w ∉ {u : ∀ v, α v | P u ∧ ∀ v : S, u v.1 = sCfg v} :=
        fun ⟨_, hs⟩ ↦ hne (funext fun v ↦ (hs v).symm)
      exact Set.indicator_of_notMem hnm p
    · simp
  · have hnm : w ∉ {u : ∀ v, α v | P u} := hP
    rw [Set.indicator_of_notMem hnm]
    refine Finset.sum_eq_zero fun sCfg _ ↦ ?_
    have hnm2 : w ∉ {u : ∀ v, α v | P u ∧ ∀ v : S, u v.1 = sCfg v} := fun ⟨hPu, _⟩ ↦ hP hPu
    exact Set.indicator_of_notMem hnm2 p

omit [Fintype V] [∀ v, Fintype (α v)] in
private lemma sum_indicator_cfg_eq {S : Set V} [Fintype (∀ v : S, α v.1)]
    (p : (∀ v, α v) → ℝ) (w : ∀ v, α v) :
    (∑ sCfg : ∀ v : S, α v.1, Set.indicator
      {u : ∀ v, α v | ∀ v : S, u v.1 = sCfg v} p w) = p w := by
  have h := sum_indicator_and_cfg_eq (S := S) (fun _ ↦ True) p w
  simpa using h

/-- For any probability distribution `p` and any subsets `X, Y : Set V`, `marginalMatrixSet p X Y`
is a joint probability matrix. -/
theorem isJointProbMatrix_marginalMatrixSet {X Y : Set V} [Fintype (∀ v : X, α v.1)]
    [Fintype (∀ v : Y, α v.1)] [Fintype (∀ v, α v)]
    {p : (∀ v, α v) → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    IsJointProbMatrix (marginalMatrixSet p X Y) := by
  classical
  rw [isJointProbMatrix_iff]
  refine ⟨fun xCfg yCfg ↦ ?_, ?_⟩
  · rw [marginalMatrixSet_apply]
    exact Finset.sum_nonneg fun w _ ↦ Set.indicator_nonneg (fun _ _ ↦ hp.nonneg w) w
  · simp_rw [marginalMatrixSet_apply]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext yCfg; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hinner : ∀ w : ∀ v, α v,
        (∑ yCfg : ∀ v : Y, α v.1, ∑ xCfg : ∀ v : X, α v.1, Set.indicator
          {w : ∀ v, α v | (∀ v : X, w v.1 = xCfg v) ∧ (∀ v : Y, w v.1 = yCfg v)} p w) = p w := by
      intro w
      have hX : ∀ yCfg : ∀ v : Y, α v.1,
          (∑ xCfg : ∀ v : X, α v.1, Set.indicator
            {u : ∀ v, α v | (∀ v : X, u v.1 = xCfg v) ∧ (∀ v : Y, u v.1 = yCfg v)} p w) =
            Set.indicator {u : ∀ v, α v | ∀ v : Y, u v.1 = yCfg v} p w := fun yCfg ↦ by
        have hs : ∀ xCfg : ∀ v : X, α v.1,
            {u : ∀ v, α v | (∀ v : X, u v.1 = xCfg v) ∧ (∀ v : Y, u v.1 = yCfg v)} =
            {u : ∀ v, α v | (∀ v : Y, u v.1 = yCfg v) ∧ (∀ v : X, u v.1 = xCfg v)} :=
          fun xCfg ↦ Set.ext fun _ ↦ and_comm
        simp_rw [hs]
        exact sum_indicator_and_cfg_eq (S := X) (fun u ↦ ∀ v : Y, u v.1 = yCfg v) p w
      simp_rw [hX]
      exact sum_indicator_cfg_eq (S := Y) p w
    simp_rw [hinner]
    convert hp.sum_eq_one

/-- For any probability distribution `p` and any vertices `xVar, yVar : V`, `marginalMatrixTwo p
xVar yVar` is a joint probability matrix. -/
theorem isJointProbMatrix_marginalMatrixTwo [Fintype (∀ v, α v)]
    {p : (∀ v, α v) → ℝ} (hp : ProbabilityTheory.IsProbDist p) (xVar yVar : V) :
    IsJointProbMatrix (marginalMatrixTwo p xVar yVar) := by
  classical
  let _ : Fintype (∀ v : ({xVar} : Set V), α v.1) := inferInstance
  let _ : Fintype (∀ v : ({yVar} : Set V), α v.1) := inferInstance
  rw [marginalMatrixTwo_eq_submatrix_marginalMatrixSet, isJointProbMatrix_submatrix_equiv_iff]
  exact isJointProbMatrix_marginalMatrixSet hp

private lemma marginalProbSet_nonneg {p : (∀ v, α v) → ℝ} (hp : ∀ w, 0 ≤ p w) (S : Set V)
    (sCfg : ∀ v : S, α v.1) : 0 ≤ marginalProbSet p S sCfg := by
  classical
  rw [marginalProbSet_def]
  exact Finset.sum_nonneg fun w _ ↦ Set.indicator_nonneg (fun _ _ ↦ hp w) w

private lemma isProbDist_marginalProbSet {S : Set V} [Fintype (∀ v : S, α v.1)]
    [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    ProbabilityTheory.IsProbDist (marginalProbSet p S) := by
  classical
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun sCfg ↦ marginalProbSet_nonneg hp.nonneg S sCfg, ?_⟩
  simp_rw [marginalProbSet_def]
  rw [Finset.sum_comm]
  simp_rw [sum_indicator_cfg_eq (S := S) p]
  convert hp.sum_eq_one

private lemma sum_marginalMatrixSet_eq_marginalProbSet_right {X : Set V}
    [Fintype (∀ v : X, α v.1)] (p : (∀ v, α v) → ℝ) (Z : Set V) (zCfg : ∀ v : Z, α v.1) :
    ∑ xCfg : ∀ v : X, α v.1, marginalMatrixSet p X Z xCfg zCfg = marginalProbSet p Z zCfg := by
  classical
  simp_rw [marginalMatrixSet_apply, marginalProbSet_def]
  rw [Finset.sum_comm]
  refine sum_congr_fintype fun w ↦ ?_
  have hs : ∀ xCfg : ∀ v : X, α v.1,
      {u : ∀ v, α v | (∀ v : X, u v.1 = xCfg v) ∧ (∀ v : Z, u v.1 = zCfg v)} =
      {u : ∀ v, α v | (∀ v : Z, u v.1 = zCfg v) ∧ (∀ v : X, u v.1 = xCfg v)} :=
    fun xCfg ↦ Set.ext fun _ ↦ and_comm
  simp_rw [hs]
  exact sum_indicator_and_cfg_eq (S := X) (fun u ↦ ∀ v : Z, u v.1 = zCfg v) p w

private noncomputable def marginalTripleSet (p : (∀ v, α v) → ℝ) (X Y Z : Set V)
    (xCfg : ∀ v : X, α v.1) (yCfg : ∀ v : Y, α v.1) (zCfg : ∀ v : Z, α v.1) : ℝ := by
  classical
  exact ∑ w : ∀ v, α v, Set.indicator
    {w : ∀ v, α v | (∀ v : X, w v.1 = xCfg v) ∧ (∀ v : Y, w v.1 = yCfg v) ∧
      (∀ v : Z, w v.1 = zCfg v)} p w

private lemma sum_marginalTripleSet_eq_marginalMatrixSet {Z : Set V} [Fintype (∀ v : Z, α v.1)]
    (p : (∀ v, α v) → ℝ) (X Y : Set V) (xCfg : ∀ v : X, α v.1) (yCfg : ∀ v : Y, α v.1) :
    ∑ zCfg : ∀ v : Z, α v.1, marginalTripleSet p X Y Z xCfg yCfg zCfg =
      marginalMatrixSet p X Y xCfg yCfg := by
  classical
  simp_rw [marginalTripleSet, marginalMatrixSet_apply]
  rw [Finset.sum_comm]
  refine sum_congr_fintype fun w ↦ ?_
  have hs : ∀ zCfg : ∀ v : Z, α v.1,
      {u : ∀ v, α v | (∀ v : X, u v.1 = xCfg v) ∧ (∀ v : Y, u v.1 = yCfg v) ∧
        (∀ v : Z, u v.1 = zCfg v)} =
      {u : ∀ v, α v | ((∀ v : X, u v.1 = xCfg v) ∧ (∀ v : Y, u v.1 = yCfg v)) ∧
        (∀ v : Z, u v.1 = zCfg v)} :=
    fun zCfg ↦ Set.ext fun _ ↦ (and_assoc).symm
  simp_rw [hs]
  exact sum_indicator_and_cfg_eq (S := Z)
    (fun u ↦ (∀ v : X, u v.1 = xCfg v) ∧ (∀ v : Y, u v.1 = yCfg v)) p w

private lemma marginalTripleSet_le_marginalProbSet {p : (∀ v, α v) → ℝ} (hp : ∀ w, 0 ≤ p w)
    (X Y Z : Set V) (xCfg : ∀ v : X, α v.1) (yCfg : ∀ v : Y, α v.1)
    (zCfg : ∀ v : Z, α v.1) :
    0 ≤ marginalTripleSet p X Y Z xCfg yCfg zCfg ∧
      marginalTripleSet p X Y Z xCfg yCfg zCfg ≤ marginalProbSet p Z zCfg := by
  classical
  rw [marginalTripleSet, marginalProbSet_def]
  refine ⟨Finset.sum_nonneg fun w _ ↦ Set.indicator_nonneg (fun _ _ ↦ hp w) w, ?_⟩
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases hxyz : (∀ v : X, w v.1 = xCfg v) ∧ (∀ v : Y, w v.1 = yCfg v) ∧
      (∀ v : Z, w v.1 = zCfg v)
  · have hmXYZ : w ∈ {u : ∀ v, α v | (∀ v : X, u v.1 = xCfg v) ∧
        (∀ v : Y, u v.1 = yCfg v) ∧ (∀ v : Z, u v.1 = zCfg v)} := hxyz
    have hmZ : w ∈ {u : ∀ v, α v | ∀ v : Z, u v.1 = zCfg v} := hxyz.2.2
    rw [Set.indicator_of_mem hmXYZ, Set.indicator_of_mem hmZ]
  · have hnmXYZ : w ∉ {u : ∀ v, α v | (∀ v : X, u v.1 = xCfg v) ∧
        (∀ v : Y, u v.1 = yCfg v) ∧ (∀ v : Z, u v.1 = zCfg v)} := hxyz
    rw [Set.indicator_of_notMem hnmXYZ]
    exact Set.indicator_nonneg (fun _ _ ↦ hp w) w

private lemma isProbDist_condMargin {A B : Set V} [Fintype (∀ v : A, α v.1)]
    [DecidableEq (∀ v : A, α v.1)] [Fintype (∀ v, α v)]
    {p : (∀ v, α v) → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (a₀ : ∀ v : A, α v.1) (bCfg : ∀ v : B, α v.1) :
    ProbabilityTheory.IsProbDist (fun aCfg : ∀ v : A, α v.1 ↦
      if marginalProbSet p B bCfg = 0 then (if aCfg = a₀ then 1 else 0)
      else marginalMatrixSet p A B aCfg bCfg / marginalProbSet p B bCfg) := by
  classical
  by_cases hb : marginalProbSet p B bCfg = 0
  · simp only [hb, ↓reduceIte]; exact ProbabilityTheory.isProbDist_ite_eq a₀
  · have hb_pos : 0 < marginalProbSet p B bCfg :=
      lt_of_le_of_ne (marginalProbSet_nonneg hp.nonneg B bCfg) (Ne.symm hb)
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun aCfg ↦ ?_, ?_⟩
    · simp only [hb, ↓reduceIte]
      refine div_nonneg ?_ hb_pos.le
      rw [marginalMatrixSet_apply]
      exact Finset.sum_nonneg fun w _ ↦ Set.indicator_nonneg (fun _ _ ↦ hp.nonneg w) w
    · simp only [hb, ↓reduceIte, ← Finset.sum_div,
        sum_marginalMatrixSet_eq_marginalProbSet_right, div_self hb]

/-- Any conditional independence relation `configCondIndep hp X Y Z` with `Disjoint (X \ Z)
(Y \ Z)` produces a conditional independence decomposition of `marginalMatrixSet p X Y` over the
configuration space of `Z`. -/
theorem hasCondIndepDecompOn_marginalMatrixSet_of_configCondIndep {X Y Z : Set V}
    [Fintype (∀ v : X, α v.1)] [Fintype (∀ v : Y, α v.1)] [Fintype (∀ v : Z, α v.1)]
    [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hdisj : Disjoint (X \ Z) (Y \ Z))
    (hCI : ProbabilityTheory.configCondIndep hp X Y Z) :
    HasCondIndepDecompOn (marginalMatrixSet p X Y) (∀ v : Z, α v.1) := by
  classical
  obtain ⟨w₀⟩ := hp.nonempty
  let x₀ : ∀ v : X, α v.1 := fun v ↦ w₀ v.1
  let y₀ : ∀ v : Y, α v.1 := fun v ↦ w₀ v.1
  let pZ : (∀ v : Z, α v.1) → ℝ := marginalProbSet p Z
  let pX : (∀ v : Z, α v.1) → (∀ v : X, α v.1) → ℝ := fun zCfg xCfg ↦
    if pZ zCfg = 0 then (if xCfg = x₀ then 1 else 0)
    else marginalMatrixSet p X Z xCfg zCfg / pZ zCfg
  let pY : (∀ v : Z, α v.1) → (∀ v : Y, α v.1) → ℝ := fun zCfg yCfg ↦
    if pZ zCfg = 0 then (if yCfg = y₀ then 1 else 0)
    else marginalMatrixSet p Y Z yCfg zCfg / pZ zCfg
  refine ⟨pZ, pX, pY, isProbDist_marginalProbSet hp,
    fun zCfg ↦ isProbDist_condMargin hp x₀ zCfg,
    fun zCfg ↦ isProbDist_condMargin hp y₀ zCfg, ?_⟩
  ext xCfg yCfg
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [← sum_marginalTripleSet_eq_marginalMatrixSet (Z := Z) p X Y xCfg yCfg]
  refine Finset.sum_congr rfl fun zCfg _ ↦ ?_
  by_cases hz : pZ zCfg = 0
  · have hbd := marginalTripleSet_le_marginalProbSet hp.nonneg X Y Z xCfg yCfg zCfg
    simp [pZ, pX, pY, hz, le_antisymm (hbd.2.trans_eq hz) hbd.1]
  · simp only [pX, pY, hz, ↓reduceIte]
    by_cases hcompat :
        (∀ (v : V) (hvX : v ∈ X) (hvZ : v ∈ Z), xCfg ⟨v, hvX⟩ = zCfg ⟨v, hvZ⟩) ∧
        (∀ (v : V) (hvY : v ∈ Y) (hvZ : v ∈ Z), yCfg ⟨v, hvY⟩ = zCfg ⟨v, hvZ⟩)
    · let w : ∀ v, α v := fun v ↦
        if hvZ : v ∈ Z then zCfg ⟨v, hvZ⟩
        else if hvX : v ∈ X then xCfg ⟨v, hvX⟩
        else if hvY : v ∈ Y then yCfg ⟨v, hvY⟩
        else w₀ v
      have hwZ : ∀ v : Z, w v.1 = zCfg v := fun ⟨v, hvZ⟩ ↦ by simp [w, hvZ]
      have hwX : ∀ v : X, w v.1 = xCfg v := fun ⟨v, hvX⟩ ↦ by
        by_cases hvZ : v ∈ Z
        · simp [w, hvZ, (hcompat.1 v hvX hvZ).symm]
        · simp [w, hvZ, hvX]
      have hwY : ∀ v : Y, w v.1 = yCfg v := fun ⟨v, hvY⟩ ↦ by
        by_cases hvZ : v ∈ Z
        · simp [w, hvZ, (hcompat.2 v hvY hvZ).symm]
        · have hvX : v ∉ X := fun hx ↦ Set.disjoint_left.mp hdisj ⟨hx, hvZ⟩ ⟨hvY, hvZ⟩
          simp [w, hvZ, hvX, hvY]
      have htri : marginalTripleSet p X Y Z xCfg yCfg zCfg =
          ProbabilityTheory.cylinderMarginal p (X ∪ Y ∪ Z) w := by
        rw [marginalTripleSet, ProbabilityTheory.cylinderMarginal_eq_sum]
        refine sum_congr_fintype fun u ↦ ?_
        by_cases hu : ∀ v ∈ X ∪ Y ∪ Z, u v = w v
        · have hm : u ∈ {u : ∀ v, α v | (∀ v : X, u v.1 = xCfg v) ∧
              (∀ v : Y, u v.1 = yCfg v) ∧ (∀ v : Z, u v.1 = zCfg v)} :=
            ⟨fun v ↦ (hu v.1 (.inl (.inl v.2))).trans (hwX v),
             fun v ↦ (hu v.1 (.inl (.inr v.2))).trans (hwY v),
             fun v ↦ (hu v.1 (.inr v.2)).trans (hwZ v)⟩
          rw [Set.indicator_of_mem hm, ite_eq_left hu]
        · have hnm : u ∉ {u : ∀ v, α v | (∀ v : X, u v.1 = xCfg v) ∧
              (∀ v : Y, u v.1 = yCfg v) ∧ (∀ v : Z, u v.1 = zCfg v)} := by
            rintro ⟨hx, hy, hz'⟩; apply hu
            rintro v ((hvX | hvY) | hvZ)
            · exact (hx ⟨v, hvX⟩).trans (hwX ⟨v, hvX⟩).symm
            · exact (hy ⟨v, hvY⟩).trans (hwY ⟨v, hvY⟩).symm
            · exact (hz' ⟨v, hvZ⟩).trans (hwZ ⟨v, hvZ⟩).symm
          rw [Set.indicator_of_notMem hnm, ite_eq_right hu]
      have hXZ_eq : marginalMatrixSet p X Z xCfg zCfg =
          ProbabilityTheory.cylinderMarginal p (X ∪ Z) w := by
        rw [show marginalMatrixSet p X Z xCfg zCfg =
          marginalMatrixSet p X Z (fun v ↦ w v.1) (fun v ↦ w v.1) from by
            congr 1 <;> funext v <;> [exact (hwX v).symm; exact (hwZ v).symm],
          marginalMatrixSet_eq_cylinderMarginal]
      have hYZ_eq : marginalMatrixSet p Y Z yCfg zCfg =
          ProbabilityTheory.cylinderMarginal p (Y ∪ Z) w := by
        rw [show marginalMatrixSet p Y Z yCfg zCfg =
          marginalMatrixSet p Y Z (fun v ↦ w v.1) (fun v ↦ w v.1) from by
            congr 1 <;> funext v <;> [exact (hwY v).symm; exact (hwZ v).symm],
          marginalMatrixSet_eq_cylinderMarginal]
      have hZ_eq : pZ zCfg = ProbabilityTheory.cylinderMarginal p Z w := by
        rw [show pZ zCfg = marginalProbSet p Z (fun v ↦ w v.1) from by
            dsimp only [pZ]; congr 1; funext v; exact (hwZ v).symm,
          marginalProbSet_eq_cylinderMarginal]
      have hmarg :=
        (ProbabilityTheory.configCondIndep_iff_cylinderMarginal hp hdisj).mp hCI w
      have hU1 : (X \ Z) ∪ (Y \ Z) ∪ Z = X ∪ Y ∪ Z := by
        ext v; simp only [Set.mem_union, Set.mem_sdiff]; tauto
      rw [hU1, Set.sdiff_union_self, Set.sdiff_union_self] at hmarg
      rw [htri, hXZ_eq, hYZ_eq, hZ_eq]
      have hcmZ : ProbabilityTheory.cylinderMarginal p Z w ≠ 0 := hZ_eq ▸ hz
      field_simp [hcmZ]; linarith
    · have hzero_tri : marginalTripleSet p X Y Z xCfg yCfg zCfg = 0 := by
        rw [marginalTripleSet]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hnm : w ∉ {u : ∀ v, α v | (∀ v : X, u v.1 = xCfg v) ∧
            (∀ v : Y, u v.1 = yCfg v) ∧ (∀ v : Z, u v.1 = zCfg v)} := fun ⟨hx, hy, hzw⟩ ↦
          hcompat ⟨fun v hvX hvZ ↦ (hx ⟨v, hvX⟩).symm.trans (hzw ⟨v, hvZ⟩),
            fun v hvY hvZ ↦ (hy ⟨v, hvY⟩).symm.trans (hzw ⟨v, hvZ⟩)⟩
        exact Set.indicator_of_notMem hnm p
      have hzero_prod :
          marginalMatrixSet p X Z xCfg zCfg * marginalMatrixSet p Y Z yCfg zCfg = 0 := by
        by_cases hxcompat :
            ∀ (v : V) (hvX : v ∈ X) (hvZ : v ∈ Z), xCfg ⟨v, hvX⟩ = zCfg ⟨v, hvZ⟩
        · have hy0 : marginalMatrixSet p Y Z yCfg zCfg = 0 := by
            rw [marginalMatrixSet_apply]
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            have hnm : w ∉ {u : ∀ v, α v | (∀ v : Y, u v.1 = yCfg v) ∧
                (∀ v : Z, u v.1 = zCfg v)} := fun ⟨hy, hzw⟩ ↦
              hcompat ⟨hxcompat, fun v hvY hvZ ↦ (hy ⟨v, hvY⟩).symm.trans (hzw ⟨v, hvZ⟩)⟩
            exact Set.indicator_of_notMem hnm p
          rw [hy0, mul_zero]
        · have hx0 : marginalMatrixSet p X Z xCfg zCfg = 0 := by
            rw [marginalMatrixSet_apply]
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            have hnm : w ∉ {u : ∀ v, α v | (∀ v : X, u v.1 = xCfg v) ∧
                (∀ v : Z, u v.1 = zCfg v)} := fun ⟨hx, hzw⟩ ↦
              hxcompat fun v hvX hvZ ↦ (hx ⟨v, hvX⟩).symm.trans (hzw ⟨v, hvZ⟩)
            exact Set.indicator_of_notMem hnm p
          rw [hx0, zero_mul]
      rw [hzero_tri]
      have : pZ zCfg * ((marginalMatrixSet p X Z xCfg zCfg / pZ zCfg) *
          (marginalMatrixSet p Y Z yCfg zCfg / pZ zCfg)) =
          pZ zCfg * ((marginalMatrixSet p X Z xCfg zCfg * marginalMatrixSet p Y Z yCfg zCfg) /
            (pZ zCfg * pZ zCfg)) := by ring
      rw [this, hzero_prod, zero_div, mul_zero]

/-- Set-level $d$-separation rank bound: if `D` is an acyclic digraph, `p` admits a Bayesian
network factorization over `D`, and `Z` $d$-separates `X` and `Y` in `D`, then the nonnegative rank
of `marginalMatrixSet p X Y` is at most the cardinality of the configuration space of `Z`. -/
theorem nonnegRank_marginalMatrixSet_le_card_of_dSeparated {X Y Z : Set V}
    [Fintype (∀ v : Z, α v.1)] {D : Digraph V} (hD : D.IsAcyclic) {p : (∀ v, α v) → ℝ}
    (hfac : ProbabilityTheory.HasBayesianFactorization D p)
    (hsep : D.DSeparated X Y Z) :
    nonnegRank (marginalMatrixSet p X Y) ≤ Fintype.card (∀ v : Z, α v.1) := by
  classical
  let _ : Fintype (∀ v, α v) := inferInstance
  let _ : Fintype (∀ v : X, α v.1) := inferInstance
  let _ : Fintype (∀ v : Y, α v.1) := inferInstance
  have hp := hasBayesianFactorization_isProbDist_of_isAcyclic hD hfac
  have hGM := hfac.isDirectedGlobalMarkov hp hD
  have hCI := (ProbabilityTheory.isDirectedGlobalMarkov_configCondIndep_iff_forall_dSeparated
    hp D).mp hGM hsep
  have hdisj : Disjoint (X \ Z) (Y \ Z) := by
    rw [Set.disjoint_left]
    rintro v ⟨hvX, hvZ⟩ ⟨hvY, -⟩
    exact hsep hvX hvY .nil ⟨⟨hvZ, hvZ, fun _ hk ↦ by simp at hk⟩, SimpleGraph.Walk.IsPath.nil⟩
  have hdecomp := hasCondIndepDecompOn_marginalMatrixSet_of_configCondIndep hp hdisj hCI
  exact (isJointProbMatrix_marginalMatrixSet hp).nonnegRank_le_card_of_hasCondIndepDecompOn
    hdecomp

/-- Single-variable $d$-separation rank bound: if `{zVar}` $d$-separates `{xVar}` and `{yVar}` in
an acyclic Bayesian network `(D, p)`, then `nonnegRank (marginalMatrixTwo p xVar yVar) ≤
Fintype.card (α zVar)`. -/
theorem nonnegRank_marginalMatrixTwo_le_card_of_dSeparated {D : Digraph V} (hD : D.IsAcyclic)
    {p : (∀ v, α v) → ℝ} (hfac : ProbabilityTheory.HasBayesianFactorization D p)
    {xVar yVar zVar : V} (hsep : D.DSeparated {xVar} {yVar} {zVar}) :
    nonnegRank (marginalMatrixTwo p xVar yVar) ≤ Fintype.card (α zVar) := by
  classical
  rw [← nonnegRank_marginalMatrixSet_singleton_eq_marginalMatrixTwo p xVar yVar]
  have hle := nonnegRank_marginalMatrixSet_le_card_of_dSeparated hD hfac hsep
  simpa [Fintype.card_congr (singletonConfigEquiv zVar)] using hle

/-- Two-variable $d$-separating set specialization: if `{z₁, z₂}` $d$-separates `{xVar}` and
`{yVar}` in an acyclic Bayesian network `(D, p)`, then `nonnegRank (marginalMatrixTwo p xVar yVar)
≤ Fintype.card (α z₁) * Fintype.card (α z₂)`. -/
theorem nonnegRank_marginalMatrixTwo_le_mul_card_of_dSeparated_pair {D : Digraph V}
    (hD : D.IsAcyclic) {p : (∀ v, α v) → ℝ}
    (hfac : ProbabilityTheory.HasBayesianFactorization D p) {xVar yVar z₁ z₂ : V}
    (hsep : D.DSeparated {xVar} {yVar} {z₁, z₂}) :
    nonnegRank (marginalMatrixTwo p xVar yVar) ≤ Fintype.card (α z₁) * Fintype.card (α z₂) := by
  classical
  have _ : Nonempty (α z₁) := hasBayesianFactorization_nonempty_coord hD hfac z₁
  have _ : Nonempty (α z₂) := hasBayesianFactorization_nonempty_coord hD hfac z₂
  rw [← nonnegRank_marginalMatrixSet_singleton_eq_marginalMatrixTwo p xVar yVar]
  have hle := nonnegRank_marginalMatrixSet_le_card_of_dSeparated hD hfac hsep
  let f : (∀ v : ({z₁, z₂} : Set V), α v.1) → α z₁ × α z₂ :=
    fun c ↦ (c ⟨z₁, Set.mem_insert z₁ {z₂}⟩, c ⟨z₂, Set.mem_insert_of_mem z₁ rfl⟩)
  have hf : Function.Injective f := by
    intro c₁ c₂ heq
    funext ⟨v, hv⟩
    rcases Set.mem_insert_iff.mp hv with rfl | hv2
    · exact congrArg Prod.fst heq
    · rw [Set.mem_singleton_iff] at hv2; subst hv2
      exact congrArg Prod.snd heq
  have hcard : Fintype.card (∀ v : ({z₁, z₂} : Set V), α v.1) ≤
      Fintype.card (α z₁) * Fintype.card (α z₂) :=
    (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_prod _ _)
  exact hle.trans hcard

end Marginals

end MarginalMatricesAndRankBounds

/-! ### 3. Benchmark Three- and Four-Variable d-Separation DAGs -/

section BenchmarkDAGs

private lemma isAcyclic_of_rank {V : Type*} (D : Digraph V) (r : V → ℕ)
    (hr : ∀ {u v}, D.Adj u v → r u < r v) : D.IsAcyclic := by
  have htrans : ∀ {u v}, Relation.TransGen D.Adj u v → r u < r v := by
    intro u v huv
    induction huv with
    | single h => exact hr h
    | tail _ h ih => exact lt_trans ih (hr h)
  intro v hvv
  exact Nat.lt_irrefl (r v) (htrans hvv)

/-- Vertex set `{X, Y, Z}` for three-variable common-cause and causal-mediary DAGs. -/
inductive ThreeCausalVar : Type
  /-- Observed endpoint variable $X$. -/
  | X
  /-- Observed endpoint variable $Y$. -/
  | Y
  /-- Separating variable $Z$ (common cause or causal mediary). -/
  | Z
  deriving DecidableEq, Inhabited, Repr

/-- Equivalence between `ThreeCausalVar` and `Fin 3`. -/
def threeCausalVarEquiv : ThreeCausalVar ≃ Fin 3 where
  toFun | .X => 0 | .Y => 1 | .Z => 2
  invFun | 0 => .X | 1 => .Y | 2 => .Z
  left_inv | .X => rfl | .Y => rfl | .Z => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

/-- Finite type instance for `ThreeCausalVar`. -/
instance : Fintype ThreeCausalVar := Fintype.ofEquiv (Fin 3) threeCausalVarEquiv.symm

/-- Three-variable common-cause DAG: `Z → X` and `Z → Y`. -/
def fig1aDigraph : Digraph ThreeCausalVar where
  Adj u v := u = .Z ∧ (v = .X ∨ v = .Y)

/-- Definitional equality unfolding `fig1aDigraph`. -/
lemma fig1aDigraph_def :
    fig1aDigraph = ⟨fun u v ↦ u = .Z ∧ (v = .X ∨ v = .Y)⟩ := rfl

/-- Adjacency characterization for `fig1aDigraph`. -/
@[simp, grind =]
lemma fig1aDigraph_adj (u v : ThreeCausalVar) :
    fig1aDigraph.Adj u v ↔ u = .Z ∧ (v = .X ∨ v = .Y) := Iff.rfl

/-- `fig1aDigraph` is acyclic. -/
theorem isAcyclic_fig1aDigraph : fig1aDigraph.IsAcyclic :=
  isAcyclic_of_rank fig1aDigraph (fun | .Z => 0 | .X => 1 | .Y => 2) (by
    rintro u v ⟨rfl, rfl | rfl⟩ <;> decide)

/-- In `fig1aDigraph`, `{Z}` $d$-separates `{X}` and `{Y}`. -/
theorem dSeparated_fig1aDigraph : fig1aDigraph.DSeparated {.X} {.Y} {.Z} := by
  rintro a ha b hb p ⟨hact, -⟩
  rw [Set.mem_singleton_iff] at ha hb; subst ha hb
  match p with
  | @SimpleGraph.Walk.cons _ _ _ v _ h1 q =>
    have hv : v = .Z := by
      rcases (toSimpleGraphInclusive_adj_eq.mp h1).2 with h | h <;>
        simp only [fig1aDigraph_adj] at h
      · exact absurd h.1 (by decide)
      · exact h.1
    subst hv
    match q with
    | @SimpleGraph.Walk.cons _ _ _ w _ _ _ =>
      have hk := hact.2.2 0 (by simp)
      simp only [fig1aDigraph_adj] at hk
      exact hk.2 (by simp) rfl

/-- Three-variable causal-mediary DAG: `X → Z → Y`. -/
def fig1bDigraph : Digraph ThreeCausalVar where
  Adj u v := (u = .X ∧ v = .Z) ∨ (u = .Z ∧ v = .Y)

/-- Definitional equality unfolding `fig1bDigraph`. -/
lemma fig1bDigraph_def :
    fig1bDigraph = ⟨fun u v ↦ (u = .X ∧ v = .Z) ∨ (u = .Z ∧ v = .Y)⟩ := rfl

/-- Adjacency characterization for `fig1bDigraph`. -/
@[simp, grind =]
lemma fig1bDigraph_adj (u v : ThreeCausalVar) :
    fig1bDigraph.Adj u v ↔ (u = .X ∧ v = .Z) ∨ (u = .Z ∧ v = .Y) := Iff.rfl

/-- `fig1bDigraph` is acyclic. -/
theorem isAcyclic_fig1bDigraph : fig1bDigraph.IsAcyclic :=
  isAcyclic_of_rank fig1bDigraph (fun | .X => 0 | .Z => 1 | .Y => 2) (by
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- In `fig1bDigraph`, `{Z}` $d$-separates `{X}` and `{Y}`. -/
theorem dSeparated_fig1bDigraph : fig1bDigraph.DSeparated {.X} {.Y} {.Z} := by
  rintro a ha b hb p ⟨hact, hp⟩
  rw [Set.mem_singleton_iff] at ha hb; subst ha hb
  match p with
  | @SimpleGraph.Walk.cons _ _ _ v _ h1 q =>
    have hv : v = .Z := by
      rcases (toSimpleGraphInclusive_adj_eq.mp h1).2 with h | h <;>
        simp only [fig1bDigraph_adj] at h
      · rcases h with ⟨_, rfl⟩ | ⟨h', _⟩
        · rfl
        · exact absurd h' (by decide)
      · rcases h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> exact absurd h' (by decide)
    subst hv
    match q with
    | @SimpleGraph.Walk.cons _ _ _ w _ h2 r =>
      have hk := hact.2.2 0 (by simp)
      have hw : w = .X ∨ w = .Y := by
        rcases (toSimpleGraphInclusive_adj_eq.mp h2).2 with h | h <;>
          simp only [fig1bDigraph_adj] at h
        · rcases h with ⟨h', _⟩ | ⟨_, rfl⟩
          · exact absurd h' (by decide)
          · exact .inr rfl
        · rcases h with ⟨rfl, _⟩ | ⟨_, h'⟩
          · exact .inl rfl
          · exact absurd h' (by decide)
      rcases hw with rfl | rfl
      · have hnodup := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
        exact hnodup.1 (by simp)
      · simp only [fig1bDigraph_adj] at hk
        exact hk.2 (by simp) rfl

/-- Vertex set `{X, Y, Z₁, Z₂}` for the combined common-cause and mediary DAG. -/
inductive FourMediatorVar : Type
  /-- Observed endpoint variable $X$. -/
  | X
  /-- Observed endpoint variable $Y$. -/
  | Y
  /-- Unobserved common cause $Z_1$. -/
  | Z₁
  /-- Unobserved causal mediary $Z_2$. -/
  | Z₂
  deriving DecidableEq, Inhabited, Repr

/-- Equivalence between `FourMediatorVar` and `Fin 4`. -/
def fourMediatorVarEquiv : FourMediatorVar ≃ Fin 4 where
  toFun | .X => 0 | .Y => 1 | .Z₁ => 2 | .Z₂ => 3
  invFun | 0 => .X | 1 => .Y | 2 => .Z₁ | 3 => .Z₂
  left_inv | .X => rfl | .Y => rfl | .Z₁ => rfl | .Z₂ => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- Finite type instance for `FourMediatorVar`. -/
instance : Fintype FourMediatorVar := Fintype.ofEquiv (Fin 4) fourMediatorVarEquiv.symm

/-- Combined common-cause and mediary DAG: `Z₁ → X`, `Z₁ → Y`, `X → Z₂`, `Z₂ → Y`. -/
def fig1cDigraph : Digraph FourMediatorVar where
  Adj u v := (u = .Z₁ ∧ (v = .X ∨ v = .Y)) ∨ (u = .X ∧ v = .Z₂) ∨ (u = .Z₂ ∧ v = .Y)

/-- Definitional equality unfolding `fig1cDigraph`. -/
lemma fig1cDigraph_def :
    fig1cDigraph =
      ⟨fun u v ↦ (u = .Z₁ ∧ (v = .X ∨ v = .Y)) ∨ (u = .X ∧ v = .Z₂) ∨ (u = .Z₂ ∧ v = .Y)⟩ := rfl

/-- Adjacency characterization for `fig1cDigraph`. -/
@[simp, grind =]
lemma fig1cDigraph_adj (u v : FourMediatorVar) :
    fig1cDigraph.Adj u v ↔
      (u = .Z₁ ∧ (v = .X ∨ v = .Y)) ∨ (u = .X ∧ v = .Z₂) ∨ (u = .Z₂ ∧ v = .Y) := Iff.rfl

/-- `fig1cDigraph` is acyclic. -/
theorem isAcyclic_fig1cDigraph : fig1cDigraph.IsAcyclic :=
  isAcyclic_of_rank fig1cDigraph (fun | .Z₁ => 0 | .X => 1 | .Z₂ => 2 | .Y => 3) (by
    rintro u v (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- In `fig1cDigraph`, `{Z₁, Z₂}` $d$-separates `{X}` and `{Y}`. -/
theorem dSeparated_fig1cDigraph : fig1cDigraph.DSeparated {.X} {.Y} {.Z₁, .Z₂} := by
  rintro a ha b hb p ⟨hact, hp⟩
  rw [Set.mem_singleton_iff] at ha hb; subst ha hb
  match p with
  | @SimpleGraph.Walk.cons _ _ _ v _ h1 q =>
    have hv : v = .Z₁ ∨ v = .Z₂ := by
      rcases (toSimpleGraphInclusive_adj_eq.mp h1).2 with h | h <;>
        simp only [fig1cDigraph_adj] at h
      · rcases h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩
        · exact absurd h' (by decide)
        · exact .inr rfl
        · exact absurd h' (by decide)
      · rcases h with ⟨rfl, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
        · exact .inl rfl
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
    rcases hv with rfl | rfl
    · match q with
      | @SimpleGraph.Walk.cons _ _ _ w _ _ _ =>
        have hk := hact.2.2 0 (by simp)
        simp only [fig1cDigraph_adj] at hk
        exact hk.2 (by simp) (by simp)
    · match q with
      | @SimpleGraph.Walk.cons _ _ _ w _ h2 r =>
        have hk := hact.2.2 0 (by simp)
        have hw : w = .X ∨ w = .Y := by
          rcases (toSimpleGraphInclusive_adj_eq.mp h2).2 with h | h <;>
            simp only [fig1cDigraph_adj] at h
          · rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩
            · exact absurd h' (by decide)
            · exact absurd h' (by decide)
            · exact .inr rfl
          · rcases h with ⟨_, h'⟩ | ⟨rfl, _⟩ | ⟨_, h'⟩
            · exact absurd h' (by decide)
            · exact .inl rfl
            · exact absurd h' (by decide)
        rcases hw with rfl | rfl
        · have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          exact hnodup.1 (by simp)
        · simp only [fig1cDigraph_adj] at hk
          exact hk.2 (by simp) (by simp)

/-- Common-cause nonnegative rank bound: `nonnegRank (marginalMatrixTwo p .X .Y) ≤ |α .Z|`. -/
theorem nonnegRank_fig1aDigraph_le {α : ThreeCausalVar → Type*} [∀ v, Fintype (α v)]
    {p : (∀ v, α v) → ℝ} (hfac : ProbabilityTheory.HasBayesianFactorization fig1aDigraph p) :
    nonnegRank (marginalMatrixTwo p .X .Y) ≤ Fintype.card (α .Z) :=
  nonnegRank_marginalMatrixTwo_le_card_of_dSeparated isAcyclic_fig1aDigraph hfac
    dSeparated_fig1aDigraph

/-- Causal-mediary nonnegative rank bound: `nonnegRank (marginalMatrixTwo p .X .Y) ≤ |α .Z|`. -/
theorem nonnegRank_fig1bDigraph_le {α : ThreeCausalVar → Type*} [∀ v, Fintype (α v)]
    {p : (∀ v, α v) → ℝ} (hfac : ProbabilityTheory.HasBayesianFactorization fig1bDigraph p) :
    nonnegRank (marginalMatrixTwo p .X .Y) ≤ Fintype.card (α .Z) :=
  nonnegRank_marginalMatrixTwo_le_card_of_dSeparated isAcyclic_fig1bDigraph hfac
    dSeparated_fig1bDigraph

/-- Combined seed-and-mediary nonnegative rank bound:
`nonnegRank (marginalMatrixTwo p .X .Y) ≤ |α .Z₁| * |α .Z₂|`. -/
theorem nonnegRank_fig1cDigraph_le {α : FourMediatorVar → Type*} [∀ v, Fintype (α v)]
    {p : (∀ v, α v) → ℝ} (hfac : ProbabilityTheory.HasBayesianFactorization fig1cDigraph p) :
    nonnegRank (marginalMatrixTwo p .X .Y) ≤ Fintype.card (α .Z₁) * Fintype.card (α .Z₂) :=
  nonnegRank_marginalMatrixTwo_le_mul_card_of_dSeparated_pair isAcyclic_fig1cDigraph hfac
    dSeparated_fig1cDigraph

end BenchmarkDAGs

end Papers.arxiv_2109_05656
