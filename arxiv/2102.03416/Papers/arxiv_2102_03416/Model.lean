module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. B. Nascimento, "Multiple Phase
   Transitions for an Infinite System of Spiking Neurons", arXiv:2102.03416,
   https://arxiv.org/abs/2102.03416, DOI: https://doi.org/10.1007/s10955-022-02931-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ContactProcessPhaseTransition.TreeGeometry
public import PaperLib.Probability.ContactProcessPhaseTransition.GraphicalMarkov
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Spiking Neuron System Model, Parameters, Generator, and Finite-Box Graphical Simulator

This module formalizes the foundational objects, parameters, state space, jump operators,
Markovian generator, canonical Poisson graphical probability space, and finite-box chronological
simulator for the infinite system of spiking neurons on bounded-degree graphs and homogeneous trees
$\mathbb{T}_d$ ($d \ge 2$).

## Main declarations

* `Papers.«arxiv-2102.03416».IsValidWeightMatrix`, `Papers.«arxiv-2102.03416».lambdaSup`,
  `Papers.«arxiv-2102.03416».treeLevel`, `Papers.«arxiv-2102.03416».treeParent`,
  `Papers.«arxiv-2102.03416».childrenFinset_treeLevel`, `Papers.«arxiv-2102.03416».w1`,
  `Papers.«arxiv-2102.03416».w2`, `Papers.«arxiv-2102.03416».unitWeight`: valid interaction
  weight matrices, horocycle level structure on $\mathbb{T}_d$ ($d \ge 2$), directional weight
  suprema $w_1, w_2$, and unit-weight matrix instances.
* `Papers.«arxiv-2102.03416».NeuronConfig`, `Papers.«arxiv-2102.03416».totalPotential`,
  `Papers.«arxiv-2102.03416».unitConfig`, `Papers.«arxiv-2102.03416».spikeJump`,
  `Papers.«arxiv-2102.03416».spikeJumpOn`, `Papers.«arxiv-2102.03416».leakJump`,
  `Papers.«arxiv-2102.03416».neuronGenerator`: finite-potential state space $\mathscr{S}$,
  spiking and leakage jump maps with monotonicity and potential bounds, and the generator $L$.
* `Papers.«arxiv-2102.03416».NeuronClockIndex`, `Papers.«arxiv-2102.03416».NeuronClockSample`,
  `Papers.«arxiv-2102.03416».neuronGraphicalMeasure`, `Papers.«arxiv-2102.03416».neuronBefore`,
  `Papers.«arxiv-2102.03416».neuronRestart`, `Papers.«arxiv-2102.03416».boxNeuronProcess`:
  canonical Poisson graphical space, deterministic-time splitting/restart independence, and
  finite-box chronological simulator with initial-state and box monotonicity.

## Source correspondence

* `main.tex` (`\label{SEC2}`): weight matrix conditions,
  total potential supremum $\lambda$, state space $\mathscr{S}$, generator `\eqref{G}`, jump maps
  `\eqref{Map1}` and `\eqref{Map2}`, graphical representation clocks $N_i^*$ and $N_{i,k}^\dagger$,
  tree levels $l(i)$, directional weight bounds `\eqref{Dfabt}`, and single-active-site initial
  configuration $e_o$.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2102_03416

/-! ### Valid weight matrices, tree levels, and directional weight bounds -/

section WeightsAndTree

/-- A non-negative integer weight matrix `w : V → V → ℕ` on a locally finite graph `G` is valid if
it vanishes off edges, is at least `1` on edges, and has uniformly bounded interaction row sums. -/
class IsValidWeightMatrix {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) : Prop where
  /-- Weights vanish outside the adjacency relation of `G`. -/
  off_adj : ∀ ⦃i j : V⦄, ¬ G.Adj i j → w i j = 0
  /-- Weights are strictly positive on adjacent pairs. -/
  pos_on_adj : ∀ ⦃i j : V⦄, G.Adj i j → 1 ≤ w i j
  /-- Row sums over neighborhoods are uniformly bounded above. -/
  bddAbove_rowSum : BddAbove (Set.range fun i : V ↦ ∑ j ∈ G.neighborFinset i, w i j)

/-- Diagonal entries of a valid weight matrix vanish by looplessness. -/
theorem IsValidWeightMatrix.self_eq_zero {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℕ} [IsValidWeightMatrix G w] (i : V) : w i i = 0 :=
  IsValidWeightMatrix.off_adj (G.loopless.irrefl i)

/-- Maximum interaction weight sum `λ := sup_i ∑_{j ∈ N_i} w_{i → j}` out of any vertex. -/
def lambdaSup {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) : ℕ :=
  sSup (Set.range fun i : V ↦ ∑ j ∈ G.neighborFinset i, w i j)

/-- Definitional expansion of `lambdaSup`. -/
theorem lambdaSup_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) :
    lambdaSup G w = sSup (Set.range fun i : V ↦ ∑ j ∈ G.neighborFinset i, w i j) := rfl

/-- Each vertex's neighborhood weight sum is bounded by `lambdaSup G w`. -/
theorem sum_neighborFinset_le_lambdaSup {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℕ} [IsValidWeightMatrix G w] (i : V) :
    ∑ j ∈ G.neighborFinset i, w i j ≤ lambdaSup G w :=
  le_csSup IsValidWeightMatrix.bddAbove_rowSum ⟨i, rfl⟩

/-- Every entry `w i j` of a valid weight matrix is bounded by `lambdaSup G w`. -/
theorem le_lambdaSup {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℕ} [IsValidWeightMatrix G w] (i j : V) :
    w i j ≤ lambdaSup G w := by
  by_cases hij : G.Adj i j
  · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      ((G.mem_neighborFinset i j).mpr hij)).trans (sum_neighborFinset_le_lambdaSup i)
  · simp [IsValidWeightMatrix.off_adj hij]

/-- For a valid weight matrix, every vertex degree is bounded by `lambdaSup G w`. -/
theorem degree_le_lambdaSup {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℕ} [IsValidWeightMatrix G w] (i : V) :
    G.degree i ≤ lambdaSup G w := by
  rw [← G.card_neighborFinset_eq_degree]
  calc (G.neighborFinset i).card = ∑ _j ∈ G.neighborFinset i, 1 := by simp
    _ ≤ ∑ j ∈ G.neighborFinset i, w i j := Finset.sum_le_sum fun j hj ↦
      IsValidWeightMatrix.pos_on_adj ((G.mem_neighborFinset i j).mp hj)
    _ ≤ lambdaSup G w := sum_neighborFinset_le_lambdaSup i

/-- On `regularTreeGraph d`, `d ≤ lambdaSup (regularTreeGraph d) w` for any valid weight matrix. -/
theorem le_lambdaSup_regularTree (d : ℕ) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    d ≤ lambdaSup (regularTreeGraph d) w := by
  have hdeg := degree_le_lambdaSup (G := regularTreeGraph d) (w := w) (regularTreeRoot d)
  rwa [degree_regularTreeGraph] at hdeg

/-- On `regularTreeGraph d` (`d ≥ 2`), `2 ≤ lambdaSup (regularTreeGraph d) w`. -/
theorem two_le_lambdaSup_regularTree {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    2 ≤ lambdaSup (regularTreeGraph d) w :=
  hd.trans (le_lambdaSup_regularTree d w)

/-- Integer level assignment `l : V → ℤ` on the `d`-regular tree (`d ≥ 2`) with root at `0`. -/
def treeLevel : ∀ {d : ℕ}, 2 ≤ d → RegularTreeVertex d → ℤ
  | 0, hd, _ => absurd hd (by omega)
  | _ + 1, _, i => SimpleGraph.treeHorHeight i

/-- The root of the `d`-regular tree (`d ≥ 2`) sits at level `0`. -/
@[simp, grind =]
theorem treeLevel_root {d : ℕ} (hd : 2 ≤ d) : treeLevel hd (regularTreeRoot d) = 0 := by
  cases d with
  | zero => omega
  | succ k => rfl

/-- Unique horocycle parent of a vertex in the `d`-regular tree (`d ≥ 2`). -/
def treeParent : ∀ {d : ℕ}, 2 ≤ d → RegularTreeVertex d → RegularTreeVertex d
  | 0, hd, _ => absurd hd (by omega)
  | _ + 1, hd, i => SimpleGraph.treeHorParent (by omega) i

/-- Every vertex is adjacent to its `treeParent`. -/
theorem adj_treeParent {d : ℕ} (hd : 2 ≤ d) (i : RegularTreeVertex d) :
    (regularTreeGraph d).Adj i (treeParent hd i) := by
  cases d with
  | zero => omega
  | succ k => exact SimpleGraph.adj_treeHorParent (by omega) i

/-- Taking `treeParent` decreases `treeLevel` by `1`. -/
@[simp, grind =]
theorem treeLevel_treeParent {d : ℕ} (hd : 2 ≤ d) (i : RegularTreeVertex d) :
    treeLevel hd (treeParent hd i) = treeLevel hd i - 1 := by
  cases d with
  | zero => omega
  | succ k => exact SimpleGraph.treeHorHeight_treeHorParent (by omega) i

/-- Every vertex `i` in `regularTreeGraph d` (`d ≥ 2`) has a unique neighbor at level
`treeLevel hd i - 1`. -/
theorem exists_unique_parent_treeLevel {d : ℕ} (hd : 2 ≤ d) (i : RegularTreeVertex d) :
    ∃! p : RegularTreeVertex d,
      (regularTreeGraph d).Adj i p ∧ treeLevel hd p = treeLevel hd i - 1 := by
  refine ⟨treeParent hd i, ⟨adj_treeParent hd i, treeLevel_treeParent hd i⟩, ?_⟩
  rintro p ⟨hadj, hlev⟩
  cases d with
  | zero => omega
  | succ k =>
    have hk : 1 ≤ k := by omega
    change (regularTreeBranchGraph k).Adj i p at hadj
    rcases (SimpleGraph.regularTreeBranchGraph_adj_iff_treeHorParent hk).mp hadj with hp | hip
    · exact hp
    · have hp : treeLevel hd i = treeLevel hd p - 1 := by
        have := SimpleGraph.treeHorHeight_treeHorParent hk p
        rw [← hip] at this; exact this
      omega

/-- Every neighbor of `i` in `regularTreeGraph d` (`d ≥ 2`) has level `treeLevel hd i ± 1`. -/
theorem neighbor_treeLevel_cases {d : ℕ} (hd : 2 ≤ d) {i j : RegularTreeVertex d}
    (hij : (regularTreeGraph d).Adj i j) :
    treeLevel hd j = treeLevel hd i - 1 ∨ treeLevel hd j = treeLevel hd i + 1 := by
  cases d with
  | zero => omega
  | succ k =>
    have hk : 1 ≤ k := by omega
    change (regularTreeBranchGraph k).Adj i j at hij
    rcases (SimpleGraph.regularTreeBranchGraph_adj_iff_treeHorParent hk).mp hij with rfl | hij'
    · exact Or.inl (SimpleGraph.treeHorHeight_treeHorParent hk i)
    · have h := SimpleGraph.treeHorHeight_treeHorParent hk j
      rw [← hij'] at h
      have hi : treeLevel hd i = treeHorHeight i := rfl
      have hj : treeLevel hd j = treeHorHeight j := rfl
      right; omega

/-- Finite set of children of `i` in `regularTreeGraph d` (`d ≥ 2`), i.e., neighbors of `i` at
level `treeLevel hd i + 1`. -/
def childrenFinset_treeLevel {d : ℕ} (hd : 2 ≤ d) (i : RegularTreeVertex d) :
    Finset (RegularTreeVertex d) :=
  ((regularTreeGraph d).neighborFinset i).filter fun j ↦ treeLevel hd j = treeLevel hd i + 1

/-- Definitional expansion of `childrenFinset_treeLevel`. -/
theorem childrenFinset_treeLevel_def {d : ℕ} (hd : 2 ≤ d) (i : RegularTreeVertex d) :
    childrenFinset_treeLevel hd i =
      ((regularTreeGraph d).neighborFinset i).filter fun j ↦
        treeLevel hd j = treeLevel hd i + 1 := rfl

/-- Membership characterization for `childrenFinset_treeLevel`. -/
@[simp, grind =]
theorem mem_childrenFinset_treeLevel {d : ℕ} (hd : 2 ≤ d) {i j : RegularTreeVertex d} :
    j ∈ childrenFinset_treeLevel hd i ↔
      (regularTreeGraph d).Adj i j ∧ treeLevel hd j = treeLevel hd i + 1 := by
  simp [childrenFinset_treeLevel]

/-- The parent `treeParent hd i` does not belong to `childrenFinset_treeLevel hd i`. -/
theorem treeParent_notMem_childrenFinset {d : ℕ} (hd : 2 ≤ d) (i : RegularTreeVertex d) :
    treeParent hd i ∉ childrenFinset_treeLevel hd i := by
  intro hmem
  have hlev := ((mem_childrenFinset_treeLevel hd).mp hmem).2
  rw [treeLevel_treeParent] at hlev; omega

/-- Neighbor finset decomposition in `regularTreeGraph d` (`d ≥ 2`) into `treeParent` and
`childrenFinset_treeLevel`. -/
theorem neighborFinset_regularTreeGraph_eq {d : ℕ} (hd : 2 ≤ d) (i : RegularTreeVertex d) :
    (regularTreeGraph d).neighborFinset i =
      insert (treeParent hd i) (childrenFinset_treeLevel hd i) := by
  ext j
  rw [mem_neighborFinset, Finset.mem_insert, mem_childrenFinset_treeLevel]
  constructor
  · intro hij
    rcases neighbor_treeLevel_cases hd hij with hpar | hchild
    · exact Or.inl ((exists_unique_parent_treeLevel hd i).unique ⟨hij, hpar⟩
        ⟨adj_treeParent hd i, treeLevel_treeParent hd i⟩)
    · exact Or.inr ⟨hij, hchild⟩
  · rintro (rfl | ⟨hij, _⟩)
    · exact adj_treeParent hd i
    · exact hij

/-- Each vertex of `regularTreeGraph d` (`d ≥ 2`) has `d - 1` children at level `l(i) + 1`. -/
@[simp, grind =]
theorem card_childrenFinset_treeLevel {d : ℕ} (hd : 2 ≤ d) (i : RegularTreeVertex d) :
    (childrenFinset_treeLevel hd i).card = d - 1 := by
  have hcard : ((regularTreeGraph d).neighborFinset i).card =
      (childrenFinset_treeLevel hd i).card + 1 := by
    rw [neighborFinset_regularTreeGraph_eq hd i,
      Finset.card_insert_of_notMem (treeParent_notMem_childrenFinset hd i)]
  rw [(regularTreeGraph d).card_neighborFinset_eq_degree, degree_regularTreeGraph] at hcard
  omega

/-- Supremum `w₁` of upward (to-parent) interaction weights on `regularTreeGraph d` (`d ≥ 2`). -/
def w1 {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ) : ℕ :=
  sSup {n : ℕ | ∃ i j : RegularTreeVertex d,
    (regularTreeGraph d).Adj i j ∧ treeLevel hd j = treeLevel hd i - 1 ∧ w i j = n}

/-- Supremum `w₂` of downward (to-child) interaction weights on `regularTreeGraph d` (`d ≥ 2`). -/
def w2 {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ) : ℕ :=
  sSup {n : ℕ | ∃ i j : RegularTreeVertex d,
    (regularTreeGraph d).Adj i j ∧ treeLevel hd j = treeLevel hd i + 1 ∧ w i j = n}

private theorem bddAbove_w1_set {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    BddAbove {n : ℕ | ∃ i j : RegularTreeVertex d,
      (regularTreeGraph d).Adj i j ∧ treeLevel hd j = treeLevel hd i - 1 ∧ w i j = n} :=
  ⟨lambdaSup (regularTreeGraph d) w, fun _ ⟨_, _, _, _, hn⟩ ↦ hn ▸ le_lambdaSup _ _⟩

private theorem bddAbove_w2_set {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    BddAbove {n : ℕ | ∃ i j : RegularTreeVertex d,
      (regularTreeGraph d).Adj i j ∧ treeLevel hd j = treeLevel hd i + 1 ∧ w i j = n} :=
  ⟨lambdaSup (regularTreeGraph d) w, fun _ ⟨_, _, _, _, hn⟩ ↦ hn ▸ le_lambdaSup _ _⟩

/-- For any valid weight matrix on `regularTreeGraph d` (`d ≥ 2`), `1 ≤ w1 hd w`. -/
theorem one_le_w1 {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] : 1 ≤ w1 hd w :=
  (IsValidWeightMatrix.pos_on_adj (adj_treeParent hd (regularTreeRoot d))).trans
    (le_csSup (bddAbove_w1_set hd w) ⟨regularTreeRoot d, treeParent hd (regularTreeRoot d),
      adj_treeParent hd _, treeLevel_treeParent hd _, rfl⟩)

/-- For any valid weight matrix on `regularTreeGraph d` (`d ≥ 2`), `1 ≤ w2 hd w`. -/
theorem one_le_w2 {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] : 1 ≤ w2 hd w := by
  let o := regularTreeRoot d
  obtain ⟨c, hc⟩ : (childrenFinset_treeLevel hd o).Nonempty := by
    rw [← Finset.card_pos, card_childrenFinset_treeLevel hd o]; omega
  obtain ⟨hadj, hlev⟩ := (mem_childrenFinset_treeLevel hd).mp hc
  exact (IsValidWeightMatrix.pos_on_adj hadj).trans
    (le_csSup (bddAbove_w2_set hd w) ⟨o, c, hadj, hlev, rfl⟩)

/-- Parent-directed weights satisfy `w i j ≤ w1 hd w`. -/
theorem le_w1 {d : ℕ} (hd : 2 ≤ d) {w : RegularTreeVertex d → RegularTreeVertex d → ℕ}
    [IsValidWeightMatrix (regularTreeGraph d) w] {i j : RegularTreeVertex d}
    (hlev : treeLevel hd j = treeLevel hd i - 1) : w i j ≤ w1 hd w := by
  by_cases hij : (regularTreeGraph d).Adj i j
  · exact le_csSup (bddAbove_w1_set hd w) ⟨i, j, hij, hlev, rfl⟩
  · simp [IsValidWeightMatrix.off_adj hij]

/-- Child-directed weights satisfy `w i j ≤ w2 hd w`. -/
theorem le_w2 {d : ℕ} (hd : 2 ≤ d) {w : RegularTreeVertex d → RegularTreeVertex d → ℕ}
    [IsValidWeightMatrix (regularTreeGraph d) w] {i j : RegularTreeVertex d}
    (hlev : treeLevel hd j = treeLevel hd i + 1) : w i j ≤ w2 hd w := by
  by_cases hij : (regularTreeGraph d).Adj i j
  · exact le_csSup (bddAbove_w2_set hd w) ⟨i, j, hij, hlev, rfl⟩
  · simp [IsValidWeightMatrix.off_adj hij]

/-- Upward weight supremum `w1 hd w` is at most `lambdaSup (regularTreeGraph d) w`. -/
theorem w1_le_lambdaSup {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    w1 hd w ≤ lambdaSup (regularTreeGraph d) w := by
  let o := regularTreeRoot d
  refine csSup_le ⟨w o (treeParent hd o), o, treeParent hd o, adj_treeParent hd o,
    treeLevel_treeParent hd o, rfl⟩ ?_
  rintro _ ⟨_, _, _, _, rfl⟩; exact le_lambdaSup _ _

/-- Downward weight supremum `w2 hd w` is at most `lambdaSup (regularTreeGraph d) w`. -/
theorem w2_le_lambdaSup {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    w2 hd w ≤ lambdaSup (regularTreeGraph d) w := by
  let o := regularTreeRoot d
  obtain ⟨c, hc⟩ : (childrenFinset_treeLevel hd o).Nonempty := by
    rw [← Finset.card_pos, card_childrenFinset_treeLevel hd o]; omega
  obtain ⟨hadj, hlev⟩ := (mem_childrenFinset_treeLevel hd).mp hc
  refine csSup_le ⟨w o c, o, c, hadj, hlev, rfl⟩ ?_
  rintro _ ⟨_, _, _, _, rfl⟩; exact le_lambdaSup _ _

/-- Unit interaction weight matrix `w_{i → j} = 1{j ∈ N_i}` on a graph `G`. -/
def unitWeight {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : V → V → ℕ :=
  fun i j ↦ if G.Adj i j then 1 else 0

/-- Evaluation of `unitWeight`. -/
@[simp, grind =]
theorem unitWeight_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    unitWeight G i j = if G.Adj i j then 1 else 0 := rfl

/-- On any locally finite graph of uniformly bounded degree, `unitWeight G` is valid. -/
theorem isValidWeightMatrix_unitWeight_of_degree_le {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ i : V, G.degree i ≤ Δ) :
    IsValidWeightMatrix G (unitWeight G) where
  off_adj _ _ h := by simp [h]
  pos_on_adj _ _ h := by simp [h]
  bddAbove_rowSum := ⟨Δ, by
    rintro _ ⟨i, rfl⟩
    dsimp only
    calc ∑ j ∈ G.neighborFinset i, unitWeight G i j
        = ∑ _j ∈ G.neighborFinset i, 1 :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(G.mem_neighborFinset i j).mp hj]
      _ = G.degree i := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
      _ ≤ Δ := hdeg i⟩

/-- Decidable adjacency for `SimpleGraph.regularTreeGraph d`. -/
scoped instance instDecidableRelRegularTreeGraphAdj :
    (d : ℕ) → DecidableRel (SimpleGraph.regularTreeGraph d).Adj
  | 0 => fun _ _ ↦ inferInstanceAs (Decidable False)
  | k + 1 => SimpleGraph.instDecidableRelRegularTreeBranchGraphAdj k

/-- `unitWeight (regularTreeGraph d)` is a valid weight matrix for every `d : ℕ`. -/
instance instIsValidWeightMatrixUnitWeightRegularTree (d : ℕ) :
    IsValidWeightMatrix (regularTreeGraph d) (unitWeight (regularTreeGraph d)) :=
  isValidWeightMatrix_unitWeight_of_degree_le (regularTreeGraph d) (Δ := d) fun i ↦
    (degree_regularTreeGraph d i).le

/-- `unitWeight intLineGraph` is a valid weight matrix on the integer line graph `ℤ`. -/
instance instIsValidWeightMatrixUnitWeightIntLine :
    IsValidWeightMatrix intLineGraph (unitWeight intLineGraph) :=
  isValidWeightMatrix_unitWeight_of_degree_le intLineGraph (Δ := 2) fun z ↦
    (intLineGraph_degree z).le

/-- For `unitWeight (regularTreeGraph d)`, `lambdaSup` equals `d`. -/
@[simp]
theorem lambdaSup_unitWeight_regularTree (d : ℕ) :
    lambdaSup (regularTreeGraph d) (unitWeight (regularTreeGraph d)) = d := by
  apply le_antisymm _ (le_lambdaSup_regularTree d (unitWeight (regularTreeGraph d)))
  refine csSup_le ⟨_, regularTreeRoot d, rfl⟩ ?_
  rintro _ ⟨i, rfl⟩
  dsimp only
  calc ∑ j ∈ (regularTreeGraph d).neighborFinset i, unitWeight (regularTreeGraph d) i j
      = ∑ _j ∈ (regularTreeGraph d).neighborFinset i, 1 :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [((regularTreeGraph d).mem_neighborFinset i j).mp hj]
    _ = (regularTreeGraph d).degree i := by
        rw [Finset.sum_const, smul_eq_mul, mul_one,
          (regularTreeGraph d).card_neighborFinset_eq_degree]
    _ ≤ d := (degree_regularTreeGraph d i).le

/-- For `unitWeight (regularTreeGraph d)` (`d ≥ 2`), `w1` equals `1`. -/
@[simp]
theorem w1_unitWeight {d : ℕ} (hd : 2 ≤ d) :
    w1 hd (unitWeight (regularTreeGraph d)) = 1 := by
  apply le_antisymm _ (one_le_w1 hd (unitWeight (regularTreeGraph d)))
  refine csSup_le ⟨_, regularTreeRoot d, treeParent hd (regularTreeRoot d),
    adj_treeParent hd (regularTreeRoot d), treeLevel_treeParent hd (regularTreeRoot d), rfl⟩ ?_
  rintro _ ⟨_, _, hij, _, rfl⟩; simp [hij]

/-- For `unitWeight (regularTreeGraph d)` (`d ≥ 2`), `w2` equals `1`. -/
@[simp]
theorem w2_unitWeight {d : ℕ} (hd : 2 ≤ d) :
    w2 hd (unitWeight (regularTreeGraph d)) = 1 := by
  apply le_antisymm _ (one_le_w2 hd (unitWeight (regularTreeGraph d)))
  let o := regularTreeRoot d
  obtain ⟨c, hc⟩ : (childrenFinset_treeLevel hd o).Nonempty := by
    rw [← Finset.card_pos, card_childrenFinset_treeLevel hd o]; omega
  obtain ⟨hadj, hlev⟩ := (mem_childrenFinset_treeLevel hd).mp hc
  refine csSup_le ⟨_, o, c, hadj, hlev, rfl⟩ ?_
  rintro _ ⟨_, _, hij, _, rfl⟩; simp [hij]

end WeightsAndTree

/-! ### State space, jump maps, and Markov generator -/

section StateSpaceAndGenerator

/-- Finite-potential state space `S = {ξ ∈ ℕ^V : ∑_i ξ(i) < ∞}`, modeled as `V →₀ ℕ`. -/
abbrev NeuronConfig (V : Type*) := V →₀ ℕ

/-- Total membrane potential `|ξ| = ∑_{i ∈ V} ξ(i)` of `ξ : NeuronConfig V`. -/
def totalPotential {V : Type*} (ξ : NeuronConfig V) : ℕ := ξ.sum fun _ n ↦ n

/-- Definitional expansion of `totalPotential`. -/
theorem totalPotential_def {V : Type*} (ξ : NeuronConfig V) :
    totalPotential ξ = ξ.sum fun _ n ↦ n := rfl

/-- Total potential of the zero configuration is `0`. -/
@[simp, grind =]
theorem totalPotential_zero {V : Type*} : totalPotential (0 : NeuronConfig V) = 0 := by
  simp [totalPotential]

/-- Total potential of `Finsupp.single o n` is `n`. -/
@[simp, grind =]
theorem totalPotential_single {V : Type*} (o : V) (n : ℕ) :
    totalPotential (Finsupp.single o n) = n := Finsupp.sum_single_index rfl

/-- Additivity of `totalPotential`. -/
@[simp, grind =]
theorem totalPotential_add {V : Type*} (ξ₁ ξ₂ : NeuronConfig V) :
    totalPotential (ξ₁ + ξ₂) = totalPotential ξ₁ + totalPotential ξ₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl

/-- `totalPotential` is monotone with respect to pointwise order. -/
theorem totalPotential_le_of_le {V : Type*} {ξ₁ ξ₂ : NeuronConfig V} (h : ξ₁ ≤ ξ₂) :
    totalPotential ξ₁ ≤ totalPotential ξ₂ := by
  classical
  have h1 : totalPotential ξ₁ = ∑ i ∈ ξ₁.support ∪ ξ₂.support, ξ₁ i := by
    rw [totalPotential_def, Finsupp.sum]
    exact Finset.sum_subset Finset.subset_union_left fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi
  have h2 : totalPotential ξ₂ = ∑ i ∈ ξ₁.support ∪ ξ₂.support, ξ₂ i := by
    rw [totalPotential_def, Finsupp.sum]
    exact Finset.sum_subset Finset.subset_union_right fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi
  rw [h1, h2]
  exact Finset.sum_le_sum fun i _ ↦ h i

/-- A configuration has zero total potential iff it is `0`. -/
@[simp]
theorem totalPotential_eq_zero_iff {V : Type*} {ξ : NeuronConfig V} :
    totalPotential ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h
    ext i
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hi : i ∈ ξ.support
    · have hle : ξ i ≤ ∑ j ∈ ξ.support, ξ j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      rw [totalPotential_def, Finsupp.sum] at h; omega
    · exact Finsupp.notMem_support_iff.mp hi
  · rintro rfl; exact totalPotential_zero

/-- A configuration has strictly positive total potential iff it is nonzero. -/
@[simp]
theorem totalPotential_pos_iff {V : Type*} {ξ : NeuronConfig V} :
    0 < totalPotential ξ ↔ ξ ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, totalPotential_eq_zero_iff]

/-- Every configuration with `0 < totalPotential ξ` has an active neuron. -/
theorem exists_pos_of_totalPotential_pos {V : Type*} {ξ : NeuronConfig V}
    (h : 0 < totalPotential ξ) : ∃ i : V, 1 ≤ ξ i := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (totalPotential_pos_iff.mp h)
  exact ⟨i, Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))⟩

/-- The number of active neurons is at most `totalPotential ξ`. -/
theorem card_support_le_totalPotential {V : Type*} (ξ : NeuronConfig V) :
    ξ.support.card ≤ totalPotential ξ := by
  calc ξ.support.card = ∑ _i ∈ ξ.support, 1 := by simp
    _ ≤ ∑ i ∈ ξ.support, ξ i := Finset.sum_le_sum fun i hi ↦
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    _ = totalPotential ξ := rfl

/-- Every coordinate potential `ξ i` is bounded by `totalPotential ξ`. -/
theorem apply_le_totalPotential {V : Type*} (ξ : NeuronConfig V) (i : V) :
    ξ i ≤ totalPotential ξ := by
  by_cases hi : i ∈ ξ.support
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

/-- Single active neuron configuration `e_o` with potential `1` at `o` and `0` elsewhere. -/
def unitConfig {V : Type*} (o : V) : NeuronConfig V := Finsupp.single o 1

/-- Definitional expansion of `unitConfig`. -/
theorem unitConfig_def {V : Type*} (o : V) :
    unitConfig o = Finsupp.single o 1 := rfl

/-- Pointwise evaluation of `unitConfig o`. -/
@[simp, grind =]
theorem unitConfig_apply {V : Type*} [DecidableEq V] (o i : V) :
    unitConfig o i = if o = i then 1 else 0 := Finsupp.single_apply

/-- `unitConfig o` equals `1` at `o`. -/
theorem unitConfig_self {V : Type*} (o : V) : unitConfig o o = 1 :=
  Finsupp.single_eq_same

/-- `unitConfig o` vanishes off `o`. -/
theorem unitConfig_of_ne {V : Type*} {o i : V} (h : o ≠ i) :
    unitConfig o i = 0 := Finsupp.single_eq_of_ne h.symm

/-- `unitConfig o` has total potential `1`. -/
@[simp]
theorem totalPotential_unitConfig {V : Type*} (o : V) :
    totalPotential (unitConfig o) = 1 := totalPotential_single o 1

/-- The support of `unitConfig o` is `{o}`. -/
@[simp]
theorem support_unitConfig {V : Type*} (o : V) :
    (unitConfig o).support = {o} := by classical simp [unitConfig]

/-- Spiking jump operator `Δ_i^*`: if `1 ≤ ξ i`, resets `i` to `0` and adds `w i j` to every
neighbor `j ∈ G.neighborFinset i`; otherwise leaves `ξ` unchanged. -/
def spikeJump {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (i : V) (ξ : NeuronConfig V) : NeuronConfig V :=
  if 1 ≤ ξ i then ξ.erase i + (G.neighborFinset i).sum fun j ↦ Finsupp.single j (w i j) else ξ

/-- Definitional expansion of `spikeJump`. -/
theorem spikeJump_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (i : V) (ξ : NeuronConfig V) :
    spikeJump G w i ξ = if 1 ≤ ξ i then
      ξ.erase i + (G.neighborFinset i).sum fun j ↦ Finsupp.single j (w i j)
    else ξ := rfl

/-- When neuron `i` is quiescent (`ξ i = 0`), `spikeJump G w i` leaves `ξ` unchanged. -/
theorem spikeJump_of_eq_zero {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) {i : V} {ξ : NeuronConfig V} (h : ξ i = 0) : spikeJump G w i ξ = ξ := by
  simp [spikeJump, h]

private lemma sum_single_finset_apply {V : Type*} [DecidableEq V]
    (S : Finset V) (f : V → ℕ) (j : V) :
    ((S.sum fun x ↦ Finsupp.single x (f x)) : NeuronConfig V) j =
      if j ∈ S then f j else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hja : j = a
    · subst hja; simp [ha]
    · by_cases hjs : j ∈ s <;> simp [hja, Ne.symm hja, hjs]

private lemma erase_le_self {V : Type*} (i : V) (ξ : NeuronConfig V) : ξ.erase i ≤ ξ := fun j ↦ by
  classical by_cases h : j = i <;> simp [h]

/-- Pointwise evaluation of `spikeJump`. -/
theorem spikeJump_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (i j : V) (ξ : NeuronConfig V) :
    spikeJump G w i ξ j =
      if 1 ≤ ξ i then
        if j = i then 0 else if j ∈ G.neighborFinset i then ξ j + w i j else ξ j
      else ξ j := by
  by_cases hξ : 1 ≤ ξ i
  · simp only [spikeJump, hξ, ↓reduceIte, Finsupp.add_apply, sum_single_finset_apply]
    by_cases hji : j = i
    · subst hji; simp [G.notMem_neighborFinset_self j]
    · simp only [hji, ↓reduceIte, Finsupp.erase_ne hji]; split_ifs <;> simp
  · simp [spikeJump, hξ]

/-- An active neuron resets to `0` after spiking. -/
@[simp]
theorem spikeJump_apply_self {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (i : V) (ξ : NeuronConfig V) : spikeJump G w i ξ i = 0 := by
  classical
  by_cases h : 1 ≤ ξ i
  · simp [spikeJump_apply, h]
  · simp [spikeJump_apply, h]; omega

/-- An adjacent vertex gains `w i j` when an active neuron `i` spikes. -/
theorem spikeJump_apply_of_adj {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) {i j : V} {ξ : NeuronConfig V} (hξ : 1 ≤ ξ i) (hij : G.Adj i j) :
    spikeJump G w i ξ j = ξ j + w i j := by
  classical
  have hmem : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr hij
  simp [spikeJump_apply, hξ, hij.ne', hmem]

/-- A vertex other than `i` and its neighbors is unchanged when `i` spikes. -/
theorem spikeJump_apply_of_not_adj {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) {i j : V} (ξ : NeuronConfig V) (hji : j ≠ i)
    (hij : ¬ G.Adj i j) : spikeJump G w i ξ j = ξ j := by
  classical
  have hnot : j ∉ G.neighborFinset i := by simpa [G.mem_neighborFinset] using hij
  rw [spikeJump_apply]; split_ifs <;> simp_all

/-- `spikeJump G w i` is monotone in `ξ`. -/
theorem spikeJump_mono {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (i : V) {ξ₁ ξ₂ : NeuronConfig V} (h : ξ₁ ≤ ξ₂) :
    spikeJump G w i ξ₁ ≤ spikeJump G w i ξ₂ := by
  classical
  intro j
  rw [spikeJump_apply, spikeJump_apply]
  by_cases h1 : 1 ≤ ξ₁ i
  · have h2 : 1 ≤ ξ₂ i := h1.trans (h i)
    simp only [h1, h2, ↓reduceIte]
    split_ifs with hji hmem
    · exact le_rfl
    · exact Nat.add_le_add_right (h j) (w i j)
    · exact h j
  · have h10 : ξ₁ i = 0 := by omega
    rw [ite_eq_right h1]
    split_ifs with h2 hji hmem
    · subst hji; simp [h10]
    · exact (h j).trans (Nat.le_add_right _ _)
    · exact h j
    · exact h j

/-- Total potential after a spike jump increases by at most `lambdaSup G w`. -/
theorem totalPotential_spikeJump_le {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (i : V) (ξ : NeuronConfig V) :
    totalPotential (spikeJump G w i ξ) ≤ totalPotential ξ + lambdaSup G w := by
  classical
  by_cases hξ : 1 ≤ ξ i
  · rw [spikeJump_def, ite_eq_left hξ, totalPotential_add]
    have hsum : totalPotential ((G.neighborFinset i).sum fun j ↦ Finsupp.single j (w i j)) =
        ∑ j ∈ G.neighborFinset i, w i j := by
      simp only [totalPotential_def]
      induction G.neighborFinset i using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl, ih]
    rw [hsum]
    exact Nat.add_le_add (totalPotential_le_of_le (erase_le_self i ξ))
      (sum_neighborFinset_le_lambdaSup i)
  · rw [spikeJump_def, ite_eq_right hξ]; exact Nat.le_add_right _ _

/-- Finite-box spiking jump operator `spikeJumpOn W i`: fires only when `i ∈ W` and `1 ≤ ξ i`,
adding `w i j` only to neighbors `j ∈ W ∩ G.neighborFinset i`. -/
def spikeJumpOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (W : Finset V) (i : V) (ξ : NeuronConfig V) : NeuronConfig V :=
  if i ∈ W ∧ 1 ≤ ξ i then
    ξ.erase i + (W ∩ G.neighborFinset i).sum fun j ↦ Finsupp.single j (w i j)
  else ξ

/-- Definitional expansion of `spikeJumpOn`. -/
theorem spikeJumpOn_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (W : Finset V) (i : V) (ξ : NeuronConfig V) :
    spikeJumpOn G w W i ξ = if i ∈ W ∧ 1 ≤ ξ i then
      ξ.erase i + (W ∩ G.neighborFinset i).sum fun j ↦ Finsupp.single j (w i j)
    else ξ := rfl

/-- Outside `W`, `spikeJumpOn` leaves `ξ` unchanged. -/
theorem spikeJumpOn_of_not_mem {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) {W : Finset V} {i : V} (hi : i ∉ W) (ξ : NeuronConfig V) :
    spikeJumpOn G w W i ξ = ξ := by simp [spikeJumpOn, hi]

/-- At a quiescent vertex, `spikeJumpOn` leaves `ξ` unchanged. -/
theorem spikeJumpOn_of_eq_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (W : Finset V) {i : V} {ξ : NeuronConfig V} (h : ξ i = 0) :
    spikeJumpOn G w W i ξ = ξ := by simp [spikeJumpOn, h]

/-- Pointwise evaluation of `spikeJumpOn`. -/
theorem spikeJumpOn_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (W : Finset V) (i j : V) (ξ : NeuronConfig V) :
    spikeJumpOn G w W i ξ j =
      if i ∈ W ∧ 1 ≤ ξ i then
        if j = i then 0 else if j ∈ W ∩ G.neighborFinset i then ξ j + w i j else ξ j
      else ξ j := by
  by_cases hcond : i ∈ W ∧ 1 ≤ ξ i
  · simp only [spikeJumpOn, hcond, and_self, ↓reduceIte, Finsupp.add_apply,
      sum_single_finset_apply]
    by_cases hji : j = i
    · subst hji; simp [G.notMem_neighborFinset_self j]
    · simp only [hji, ↓reduceIte, Finsupp.erase_ne hji]; split_ifs <;> simp
  · simp [spikeJumpOn, hcond]

/-- On a vertex `i ∈ W`, `spikeJumpOn` resets `i` to `0`. -/
theorem spikeJumpOn_apply_self {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) {W : Finset V} {i : V} (hi : i ∈ W) (ξ : NeuronConfig V) :
    spikeJumpOn G w W i ξ i = 0 := by
  by_cases h : 1 ≤ ξ i
  · simp [spikeJumpOn_apply, hi, h]
  · simp [spikeJumpOn_apply, hi, h]; omega

/-- `spikeJumpOn G w W i` is monotone in `ξ`. -/
theorem spikeJumpOn_mono_config {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (W : Finset V) (i : V) {ξ₁ ξ₂ : NeuronConfig V} (h : ξ₁ ≤ ξ₂) :
    spikeJumpOn G w W i ξ₁ ≤ spikeJumpOn G w W i ξ₂ := by
  intro j
  rw [spikeJumpOn_apply, spikeJumpOn_apply]
  by_cases hiW : i ∈ W
  · by_cases h1 : 1 ≤ ξ₁ i
    · have h2 : 1 ≤ ξ₂ i := h1.trans (h i)
      simp only [hiW, h1, h2, and_self, ↓reduceIte]
      split_ifs with hji hmem
      · exact le_rfl
      · exact Nat.add_le_add_right (h j) (w i j)
      · exact h j
    · have h10 : ξ₁ i = 0 := by omega
      rw [ite_eq_right (fun hc ↦ h1 hc.2)]
      split_ifs with h2 hji hmem
      · subst hji; simp [h10]
      · exact (h j).trans (Nat.le_add_right _ _)
      · exact h j
      · exact h j
  · simp [hiW, h j]

/-- `spikeJumpOn` preserves support containment inside `W`. -/
theorem support_spikeJumpOn_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) {W : Finset V} (i : V) {ξ : NeuronConfig V}
    (hsupp : ξ.support ⊆ W) : (spikeJumpOn G w W i ξ).support ⊆ W := by
  intro j hj
  rw [Finsupp.mem_support_iff, spikeJumpOn_apply] at hj
  by_cases hjW : j ∈ W
  · exact hjW
  · exfalso
    have hj0 : ξ j = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ hjW (hsupp hm)
    split_ifs at hj with hc hji hmem
    · exact hj rfl
    · exact hjW (Finset.mem_inter.mp hmem).1
    · exact hj hj0
    · exact hj hj0

/-- `spikeJumpOn` is monotone in the box `W₁ ⊆ W₂` whenever `ξ` is supported in `W₁`. -/
theorem spikeJumpOn_mono_box {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) (i : V) {ξ : NeuronConfig V}
    (hsupp : ξ.support ⊆ W₁) : spikeJumpOn G w W₁ i ξ ≤ spikeJumpOn G w W₂ i ξ := by
  intro j
  rw [spikeJumpOn_apply, spikeJumpOn_apply]
  by_cases hi1 : i ∈ W₁
  · have hi2 : i ∈ W₂ := hW hi1
    by_cases h1 : 1 ≤ ξ i
    · simp only [hi1, hi2, h1, and_self, ↓reduceIte]
      split_ifs with hji hm1 hm2
      · exact le_rfl
      · exact Nat.add_le_add_right le_rfl (w i j)
      · exact absurd (Finset.mem_inter.mpr ⟨hW (Finset.mem_inter.mp hm1).1,
          (Finset.mem_inter.mp hm1).2⟩) hm2
      · exact Nat.le_add_right _ _
      · exact le_rfl
    · simp [h1]
  · have hi0 : ξ i = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ hi1 (hsupp hm)
    simp [hi1, hi0]

/-- Total potential after `spikeJumpOn` increases by at most `lambdaSup G w`. -/
theorem totalPotential_spikeJumpOn_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (W : Finset V) (i : V)
    (ξ : NeuronConfig V) :
    totalPotential (spikeJumpOn G w W i ξ) ≤ totalPotential ξ + lambdaSup G w := by
  by_cases hcond : i ∈ W ∧ 1 ≤ ξ i
  · rw [spikeJumpOn_def, ite_eq_left hcond, totalPotential_add]
    have hsum : totalPotential ((W ∩ G.neighborFinset i).sum fun j ↦ Finsupp.single j (w i j)) =
        ∑ j ∈ W ∩ G.neighborFinset i, w i j := by
      simp only [totalPotential_def]
      induction W ∩ G.neighborFinset i using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl, ih]
    rw [hsum]
    have hsub := Finset.sum_le_sum_of_subset (f := fun j ↦ w i j)
      (Finset.inter_subset_right : W ∩ G.neighborFinset i ⊆ G.neighborFinset i)
    exact Nat.add_le_add (totalPotential_le_of_le (erase_le_self i ξ))
      (hsub.trans (sum_neighborFinset_le_lambdaSup i))
  · rw [spikeJumpOn_def, ite_eq_right hcond]; exact Nat.le_add_right _ _

/-- When `i` and all of its neighbors lie in `W`, `spikeJumpOn` agrees with `spikeJump`. -/
theorem spikeJumpOn_eq_spikeJump {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) {W : Finset V} {i : V} (hi : i ∈ W) (hN : G.neighborFinset i ⊆ W)
    (ξ : NeuronConfig V) : spikeJumpOn G w W i ξ = spikeJump G w i ξ := by
  have hinter : W ∩ G.neighborFinset i = G.neighborFinset i := Finset.inter_eq_right.mpr hN
  simp only [spikeJumpOn_def, spikeJump_def, hi, true_and, hinter]

/-- Leakage jump operator `leakJump i k`: if `k + 1 ≤ ξ i`, subtracts `1` at `i`; else `ξ`. -/
def leakJump {V : Type*} (i : V) (k : ℕ) (ξ : NeuronConfig V) :
    NeuronConfig V :=
  if k + 1 ≤ ξ i then ξ - Finsupp.single i 1 else ξ

/-- Definitional expansion of `leakJump`. -/
theorem leakJump_def {V : Type*} (i : V) (k : ℕ) (ξ : NeuronConfig V) :
    leakJump i k ξ = if k + 1 ≤ ξ i then ξ - Finsupp.single i 1 else ξ := rfl

/-- Pointwise evaluation of `leakJump`. -/
theorem leakJump_apply {V : Type*} [DecidableEq V] (i j : V) (k : ℕ) (ξ : NeuronConfig V) :
    leakJump i k ξ j = if k + 1 ≤ ξ i ∧ j = i then ξ j - 1 else ξ j := by
  by_cases hk : k + 1 ≤ ξ i
  · simp only [leakJump, hk, ↓reduceIte, Finsupp.tsub_apply, true_and]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  · simp [leakJump, hk]

/-- If `ξ i ≤ k`, `leakJump i k` leaves `ξ` unchanged. -/
theorem leakJump_of_le {V : Type*} (i : V) {k : ℕ} {ξ : NeuronConfig V}
    (h : ξ i ≤ k) : leakJump i k ξ = ξ := by
  simp [leakJump, not_le.mpr (Nat.lt_succ_of_le h)]

/-- `leakJump i k ξ` never exceeds `ξ`. -/
theorem leakJump_le {V : Type*} (i : V) (k : ℕ) (ξ : NeuronConfig V) :
    leakJump i k ξ ≤ ξ := fun j ↦ by
  classical rw [leakJump_apply]; split_ifs <;> [exact Nat.sub_le _ _; exact le_rfl]

/-- `leakJump i k` is monotone in `ξ`. -/
theorem leakJump_mono {V : Type*} (i : V) (k : ℕ) {ξ₁ ξ₂ : NeuronConfig V}
    (h : ξ₁ ≤ ξ₂) : leakJump i k ξ₁ ≤ leakJump i k ξ₂ := by
  classical
  intro j
  rw [leakJump_apply, leakJump_apply]
  by_cases hji : j = i
  · subst hji
    by_cases h1 : k + 1 ≤ ξ₁ j
    · have h2 : k + 1 ≤ ξ₂ j := h1.trans (h j)
      simp only [h1, h2, and_self, ↓reduceIte]; exact Nat.sub_le_sub_right (h j) 1
    · rw [ite_eq_right (fun hc ↦ h1 hc.1)]
      split_ifs with hc <;> [omega; exact h j]
  · simp [hji, h j]

/-- `leakJump` shrinks support. -/
theorem support_leakJump_subset {V : Type*} (i : V) (k : ℕ) (ξ : NeuronConfig V) :
    (leakJump i k ξ).support ⊆ ξ.support := fun j hj ↦ by
  rw [Finsupp.mem_support_iff] at hj ⊢
  exact fun h0 ↦ hj (Nat.eq_zero_of_le_zero (h0 ▸ leakJump_le i k ξ j))

/-- `leakJump` never increases `totalPotential`. -/
theorem totalPotential_leakJump_le {V : Type*} (i : V) (k : ℕ)
    (ξ : NeuronConfig V) : totalPotential (leakJump i k ξ) ≤ totalPotential ξ :=
  totalPotential_le_of_le (leakJump_le i k ξ)

/-- Markov generator `L` of the spiking neuron system at leakage parameter `γ`. -/
def neuronGenerator {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (γ : ℝ) (f : NeuronConfig V → ℝ) (ξ : NeuronConfig V) : ℝ :=
  (∑ i ∈ ξ.support, (f (spikeJump G w i ξ) - f ξ)) +
    γ * ∑ i ∈ ξ.support, (ξ i : ℝ) * (f (leakJump i 0 ξ) - f ξ)

/-- Definitional expansion of `neuronGenerator`. -/
theorem neuronGenerator_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (γ : ℝ) (f : NeuronConfig V → ℝ) (ξ : NeuronConfig V) :
    neuronGenerator G w γ f ξ =
      (∑ i ∈ ξ.support, (f (spikeJump G w i ξ) - f ξ)) +
        γ * ∑ i ∈ ξ.support, (ξ i : ℝ) * (f (leakJump i 0 ξ) - f ξ) := rfl

/-- The generator vanishes at `0`. -/
@[simp]
theorem neuronGenerator_zero {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (γ : ℝ) (f : NeuronConfig V → ℝ) :
    neuronGenerator G w γ f 0 = 0 := by simp [neuronGenerator]

/-- Series form of `neuronGenerator` over all vertices `V`. -/
theorem neuronGenerator_eq_tsum {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (γ : ℝ) (f : NeuronConfig V → ℝ) (ξ : NeuronConfig V) :
    neuronGenerator G w γ f ξ =
      (∑' i : V, if 1 ≤ ξ i then f (spikeJump G w i ξ) - f ξ else 0) +
        γ * ∑' i : V, (ξ i : ℝ) * (f (leakJump i 0 ξ) - f ξ) := by
  have h1 : (∑' i : V, if 1 ≤ ξ i then f (spikeJump G w i ξ) - f ξ else 0) =
      ∑ i ∈ ξ.support, (f (spikeJump G w i ξ) - f ξ) := by
    rw [tsum_eq_sum (s := ξ.support)]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hpos : 1 ≤ ξ i :=
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        simp [hpos]
    · intro i hi; simp [Finsupp.notMem_support_iff.mp hi]
  have h2 : (∑' i : V, (ξ i : ℝ) * (f (leakJump i 0 ξ) - f ξ)) =
      ∑ i ∈ ξ.support, (ξ i : ℝ) * (f (leakJump i 0 ξ) - f ξ) :=
    tsum_eq_sum fun i hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]
  rw [neuronGenerator_def, h1, h2]

/-- Each leakage term `ξ i * (f (leakJump i 0 ξ) - f ξ)` equals the sum over the `ξ i`
individual leakage clocks `k ∈ Finset.range (ξ i)`. -/
theorem neuronGenerator_eq_sum_leak_clocks {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (f : NeuronConfig V → ℝ) (ξ : NeuronConfig V) :
    neuronGenerator G w γ f ξ =
      (∑ i ∈ ξ.support, (f (spikeJump G w i ξ) - f ξ)) +
        γ * ∑ i ∈ ξ.support, ∑ k ∈ Finset.range (ξ i), (f (leakJump i k ξ) - f ξ) := by
  rw [neuronGenerator_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∀ k ∈ Finset.range (ξ i), leakJump i k ξ = leakJump i 0 ξ := fun k hk ↦ by
    have hklt : k < ξ i := Finset.mem_range.mp hk
    simp [leakJump, Nat.succ_le_of_lt hklt, Nat.succ_le_of_lt (Nat.zero_lt_of_lt hklt)]
  calc (ξ i : ℝ) * (f (leakJump i 0 ξ) - f ξ)
      = ((Finset.range (ξ i)).card : ℝ) * (f (leakJump i 0 ξ) - f ξ) := by rw [Finset.card_range]
    _ = ∑ _k ∈ Finset.range (ξ i), (f (leakJump i 0 ξ) - f ξ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ k ∈ Finset.range (ξ i), (f (leakJump i k ξ) - f ξ) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hconst k hk]

end StateSpaceAndGenerator

/-! ### Canonical Poisson graphical probability space and finite-box simulator -/

section GraphicalSpaceAndSimulator

/-- Index type `V ⊕ (V × ℕ)` labeling rate-`1` spiking clocks and rate-`γ` leakage clocks. -/
abbrev NeuronClockIndex (V : Type*) := V ⊕ (V × ℕ)

/-- Canonical sample space of independent unit-rate exponential inter-arrival streams indexed by
`NeuronClockIndex V`. -/
abbrev NeuronClockSample (V : Type*) := NeuronClockIndex V → ℕ → ℝ

/-- Canonical product probability measure `Measure.infinitePi (fun _ ↦ poissonStreamMeasure)`. -/
def neuronGraphicalMeasure (V : Type*) : Measure (NeuronClockSample V) :=
  Measure.infinitePi fun _ : NeuronClockIndex V ↦ poissonStreamMeasure

/-- Definitional expansion of `neuronGraphicalMeasure`. -/
theorem neuronGraphicalMeasure_def (V : Type*) :
    neuronGraphicalMeasure V =
      Measure.infinitePi fun _ : NeuronClockIndex V ↦ poissonStreamMeasure := rfl

/-- `neuronGraphicalMeasure V` is a probability measure for every vertex type `V`. -/
instance instIsProbabilityMeasureNeuronGraphicalMeasure (V : Type*) :
    IsProbabilityMeasure (neuronGraphicalMeasure V) := by
  rw [neuronGraphicalMeasure_def]; infer_instance

/-- Contravariant pullback of a graphical sample along a vertex map `f : W → V`. -/
def comapNeuronSample {W V : Type*} (f : W → V) (ω : NeuronClockSample V) :
    NeuronClockSample W
  | .inl w => ω (.inl (f w))
  | .inr (w, k) => ω (.inr (f w, k))

/-- Evaluation of `comapNeuronSample` on `.inl w`. -/
@[simp, grind =]
theorem comapNeuronSample_inl {W V : Type*} (f : W → V) (ω : NeuronClockSample V) (w : W) :
    comapNeuronSample f ω (.inl w) = ω (.inl (f w)) := rfl

/-- Evaluation of `comapNeuronSample` on `.inr (w, k)`. -/
@[simp, grind =]
theorem comapNeuronSample_inr {W V : Type*} (f : W → V) (ω : NeuronClockSample V)
    (w : W) (k : ℕ) : comapNeuronSample f ω (.inr (w, k)) = ω (.inr (f w, k)) := rfl

/-- `comapNeuronSample f` is measurable. -/
theorem measurable_comapNeuronSample {W V : Type*} (f : W → V) :
    Measurable (comapNeuronSample f) :=
  measurable_pi_iff.mpr fun i ↦ match i with
    | .inl w => measurable_pi_apply (Sum.inl (f w))
    | .inr (w, k) => measurable_pi_apply (Sum.inr (f w, k))

/-- Pulling back `neuronGraphicalMeasure V` along an injective vertex map preserves the measure. -/
theorem measurePreserving_comapNeuronSample {W V : Type*} {f : W → V} (hf : Function.Injective f) :
    MeasurePreserving (comapNeuronSample f)
      (neuronGraphicalMeasure V) (neuronGraphicalMeasure W) where
  measurable := measurable_comapNeuronSample f
  map_eq := by
    have hidx : Function.Injective (Sum.map f (Prod.map f id) :
        NeuronClockIndex W → NeuronClockIndex V) :=
      hf.sumMap (hf.prodMap Function.injective_id)
    have heq : comapNeuronSample f = fun ω i ↦ ω (Sum.map f (Prod.map f id) i) := by
      funext ω i; rcases i with w | ⟨w, k⟩ <;> rfl
    rw [heq, neuronGraphicalMeasure_def, neuronGraphicalMeasure_def,
      Measure.map_infinitePi_infinitePi_of_inj hidx]

/-- Graphical sample truncated to `[0, s]` at leakage rate `γ`. -/
def neuronBefore {V : Type*} (γ s : ℝ) (ω : NeuronClockSample V) : NeuronClockSample V
  | .inl i => streamBefore s.toNNReal (ω (.inl i))
  | .inr (i, k) => streamBefore (γ * s).toNNReal (ω (.inr (i, k)))

/-- Evaluation of `neuronBefore` on `.inl i`. -/
@[simp, grind =]
theorem neuronBefore_inl {V : Type*} (γ s : ℝ) (ω : NeuronClockSample V) (i : V) :
    neuronBefore γ s ω (.inl i) = streamBefore s.toNNReal (ω (.inl i)) := rfl

/-- Evaluation of `neuronBefore` on `.inr (i, k)`. -/
@[simp, grind =]
theorem neuronBefore_inr {V : Type*} (γ s : ℝ) (ω : NeuronClockSample V) (i : V) (k : ℕ) :
    neuronBefore γ s ω (.inr (i, k)) = streamBefore (γ * s).toNNReal (ω (.inr (i, k))) := rfl

/-- Graphical sample restarted at deterministic time `s` at leakage rate `γ`. -/
def neuronRestart {V : Type*} (γ s : ℝ) (ω : NeuronClockSample V) : NeuronClockSample V
  | .inl i => streamRestart s.toNNReal (ω (.inl i))
  | .inr (i, k) => streamRestart (γ * s).toNNReal (ω (.inr (i, k)))

/-- Evaluation of `neuronRestart` on `.inl i`. -/
@[simp, grind =]
theorem neuronRestart_inl {V : Type*} (γ s : ℝ) (ω : NeuronClockSample V) (i : V) :
    neuronRestart γ s ω (.inl i) = streamRestart s.toNNReal (ω (.inl i)) := rfl

/-- Evaluation of `neuronRestart` on `.inr (i, k)`. -/
@[simp, grind =]
theorem neuronRestart_inr {V : Type*} (γ s : ℝ) (ω : NeuronClockSample V) (i : V) (k : ℕ) :
    neuronRestart γ s ω (.inr (i, k)) = streamRestart (γ * s).toNNReal (ω (.inr (i, k))) := rfl

/-- `neuronBefore γ s` is measurable. -/
theorem measurable_neuronBefore {V : Type*} (γ s : ℝ) :
    Measurable (neuronBefore (V := V) γ s) :=
  measurable_pi_iff.mpr fun i ↦ by
    rcases i with u | ⟨u, k⟩
    · exact (measurable_streamBefore s.toNNReal).comp (measurable_pi_apply (Sum.inl u))
    · exact (measurable_streamBefore (γ * s).toNNReal).comp
        (measurable_pi_apply (Sum.inr (u, k)))

/-- `neuronRestart γ s` is measurable. -/
theorem measurable_neuronRestart {V : Type*} (γ s : ℝ) :
    Measurable (neuronRestart (V := V) γ s) :=
  measurable_pi_iff.mpr fun i ↦ by
    rcases i with u | ⟨u, k⟩
    · exact (measurable_streamRestart s.toNNReal).comp (measurable_pi_apply (Sum.inl u))
    · exact (measurable_streamRestart (γ * s).toNNReal).comp
        (measurable_pi_apply (Sum.inr (u, k)))

/-- Projectivity of `neuronBefore` whenever `0 ≤ γ` and `s₁ ≤ s₂`. -/
theorem neuronBefore_neuronBefore_of_le {V : Type*} {γ s₁ s₂ : ℝ} (hγ : 0 ≤ γ)
    (hs : s₁ ≤ s₂) (ω : NeuronClockSample V) :
    neuronBefore γ s₁ (neuronBefore γ s₂ ω) = neuronBefore γ s₁ ω := by
  funext i
  rcases i with u | ⟨u, k⟩
  · exact streamBefore_streamBefore_of_le (Real.toNNReal_le_toNNReal hs) (ω (.inl u))
  · exact streamBefore_streamBefore_of_le
      (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hs hγ)) (ω (.inr (u, k)))

/-- `neuronRestart γ s` preserves `neuronGraphicalMeasure V`. -/
theorem measurePreserving_neuronRestart {V : Type*} (γ s : ℝ) :
    MeasurePreserving (neuronRestart (V := V) γ s)
      (neuronGraphicalMeasure V) (neuronGraphicalMeasure V) where
  measurable := measurable_neuronRestart γ s
  map_eq := by
    let g : NeuronClockIndex V → (ℕ → ℝ) → ℕ → ℝ
      | .inl _ => streamRestart s.toNNReal
      | .inr _ => streamRestart (γ * s).toNNReal
    have heq : neuronRestart (V := V) γ s = fun ω i ↦ g i (ω i) := by
      funext ω i; rcases i with u | ⟨u, k⟩ <;> rfl
    have hgm : ∀ i, Measurable (g i) := fun i ↦ by
      rcases i with u | ⟨u, k⟩
      · exact measurable_streamRestart s.toNNReal
      · exact measurable_streamRestart (γ * s).toNNReal
    have hmp : ∀ i, poissonStreamMeasure.map (g i) = poissonStreamMeasure := fun i ↦ by
      rcases i with u | ⟨u, k⟩
      · exact (measurePreserving_streamRestart s.toNNReal).map_eq
      · exact (measurePreserving_streamRestart (γ * s).toNNReal).map_eq
    rw [heq, neuronGraphicalMeasure_def, Measure.infinitePi_map_pi _ hgm]; simp_rw [hmp]

/-- Deterministic-time Markov independence between `neuronBefore γ s` and `neuronRestart γ s`. -/
theorem indepFun_neuronBefore_neuronRestart {V : Type*} (γ s : ℝ) :
    IndepFun (neuronBefore (V := V) γ s) (neuronRestart (V := V) γ s)
      (neuronGraphicalMeasure V) := by
  let f : NeuronClockIndex V → (ℕ → ℝ) → ℕ → ℝ
    | .inl _ => streamBefore s.toNNReal
    | .inr _ => streamBefore (γ * s).toNNReal
  let g : NeuronClockIndex V → (ℕ → ℝ) → ℕ → ℝ
    | .inl _ => streamRestart s.toNNReal
    | .inr _ => streamRestart (γ * s).toNNReal
  have hf : neuronBefore (V := V) γ s = fun ω i ↦ f i (ω i) := by
    funext ω i; rcases i with u | ⟨u, k⟩ <;> rfl
  have hg : neuronRestart (V := V) γ s = fun ω i ↦ g i (ω i) := by
    funext ω i; rcases i with u | ⟨u, k⟩ <;> rfl
  rw [hf, hg, neuronGraphicalMeasure_def]
  exact indepFun_pi_of_coordwise
    (fun i ↦ by rcases i with u | ⟨u, k⟩ <;> exact measurable_streamBefore _)
    (fun i ↦ by rcases i with u | ⟨u, k⟩ <;> exact measurable_streamRestart _)
    (fun i ↦ by rcases i with u | ⟨u, k⟩ <;> exact indepFun_streamBefore_streamRestart _)

/-- Arrival time of the `(p.2 + 1)`-st mark of clock `p.1` in `ω` at leakage rate `γ`. -/
def clockArrivalTime {V : Type*} (γ : ℝ) (ω : NeuronClockSample V)
    (p : NeuronClockIndex V × ℕ) : ℝ :=
  match p.1 with
  | .inl i => streamArrival 1 p.2 (ω (.inl i))
  | .inr (i, k) => streamArrival γ p.2 (ω (.inr (i, k)))

/-- Evaluation of `clockArrivalTime` on `.inl i`. -/
@[simp, grind =]
theorem clockArrivalTime_inl {V : Type*} (γ : ℝ) (ω : NeuronClockSample V) (i : V) (n : ℕ) :
    clockArrivalTime γ ω (.inl i, n) = streamArrival 1 n (ω (.inl i)) := rfl

/-- Evaluation of `clockArrivalTime` on `.inr (i, k)`. -/
@[simp, grind =]
theorem clockArrivalTime_inr {V : Type*} (γ : ℝ) (ω : NeuronClockSample V) (i : V) (k n : ℕ) :
    clockArrivalTime γ ω (.inr (i, k), n) = streamArrival γ n (ω (.inr (i, k))) := rfl

/-- Finite set of spiking clock arrivals `(.inl i, n)` inside box `W` during `(0, t]`. -/
def boxSpikeEvents {V : Type*} [DecidableEq V] (W : Finset V) (ω : NeuronClockSample V)
    (t : ℝ) : Finset (NeuronClockIndex V × ℕ) :=
  @Finset.filter _ (fun p ↦ 0 < clockArrivalTime 1 ω p ∧ clockArrivalTime 1 ω p ≤ t)
    (Classical.decPred _)
    (W.biUnion fun i ↦
      (Finset.range (renewalCountNat streamCoord t.toNNReal (ω (.inl i)))).image fun n ↦
        (Sum.inl i, n))

/-- Membership characterization for `boxSpikeEvents`. -/
theorem mem_boxSpikeEvents_iff {V : Type*} [DecidableEq V] {W : Finset V}
    {ω : NeuronClockSample V} {t : ℝ} {p : NeuronClockIndex V × ℕ} :
    p ∈ boxSpikeEvents W ω t ↔
      ∃ i ∈ W, ∃ n < renewalCountNat streamCoord t.toNNReal (ω (.inl i)),
        p = (.inl i, n) ∧ 0 < streamArrival 1 n (ω (.inl i)) ∧
          streamArrival 1 n (ω (.inl i)) ≤ t := by
  simp only [boxSpikeEvents, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, n, hn, rfl⟩, h0, ht⟩; exact ⟨i, hi, n, hn, rfl, h0, ht⟩
  · rintro ⟨i, hi, n, hn, rfl, h0, ht⟩; exact ⟨⟨i, hi, n, hn, rfl⟩, h0, ht⟩

/-- `boxSpikeEvents` is monotone with respect to `W₁ ⊆ W₂`. -/
theorem boxSpikeEvents_subset_of_subset {V : Type*} [DecidableEq V] {W₁ W₂ : Finset V}
    (hW : W₁ ⊆ W₂) (ω : NeuronClockSample V) (t : ℝ) :
    boxSpikeEvents W₁ ω t ⊆ boxSpikeEvents W₂ ω t := fun _ hp ↦ by
  obtain ⟨i, hi, n, hn, rfl, h0, ht⟩ := mem_boxSpikeEvents_iff.mp hp
  exact mem_boxSpikeEvents_iff.mpr ⟨i, hW hi, n, hn, rfl, h0, ht⟩

/-- `boxSpikeEvents` is empty whenever `t ≤ 0`. -/
theorem boxSpikeEvents_eq_empty_of_nonpos {V : Type*} [DecidableEq V] (W : Finset V)
    (ω : NeuronClockSample V) {t : ℝ} (ht : t ≤ 0) : boxSpikeEvents W ω t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨_, _, _, _, _, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hp; linarith

/-- Finite set of leakage clock arrivals `(.inr (i, k), n)` inside `W` during `(0, t]` below
`K = totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card`. -/
def boxLeakEvents {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (η : NeuronConfig V)
    (ω : NeuronClockSample V) (t : ℝ) : Finset (NeuronClockIndex V × ℕ) :=
  let K := totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card
  @Finset.filter _ (fun p ↦ 0 < clockArrivalTime γ ω p ∧ clockArrivalTime γ ω p ≤ t)
    (Classical.decPred _)
    (W.biUnion fun i ↦
      (Finset.range K).biUnion fun k ↦
        (Finset.range (renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i, k))))).image
          fun n ↦ (Sum.inr (i, k), n))

/-- Membership characterization for `boxLeakEvents`. -/
theorem mem_boxLeakEvents_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) {γ : ℝ} {W : Finset V} {η : NeuronConfig V}
    {ω : NeuronClockSample V} {t : ℝ} {p : NeuronClockIndex V × ℕ} :
    p ∈ boxLeakEvents G w γ W η ω t ↔
      ∃ i ∈ W, ∃ k < totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card,
        ∃ n < renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i, k))),
          p = (.inr (i, k), n) ∧ 0 < streamArrival γ n (ω (.inr (i, k))) ∧
            streamArrival γ n (ω (.inr (i, k))) ≤ t := by
  simp only [boxLeakEvents, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, k, hk, n, hn, rfl⟩, h0, ht⟩; exact ⟨i, hi, k, hk, n, hn, rfl, h0, ht⟩
  · rintro ⟨i, hi, k, hk, n, hn, rfl, h0, ht⟩; exact ⟨⟨i, hi, k, hk, n, hn, rfl⟩, h0, ht⟩

/-- `boxLeakEvents` is empty whenever `t ≤ 0`. -/
theorem boxLeakEvents_eq_empty_of_nonpos {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (η : NeuronConfig V)
    (ω : NeuronClockSample V) {t : ℝ} (ht : t ≤ 0) : boxLeakEvents G w γ W η ω t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨_, _, _, _, _, _, _, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hp; linarith

/-- `boxSpikeEvents` and `boxLeakEvents` are always disjoint. -/
theorem disjoint_boxSpikeEvents_boxLeakEvents {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (η : NeuronConfig V)
    (ω : NeuronClockSample V) (t : ℝ) :
    Disjoint (boxSpikeEvents W ω t) (boxLeakEvents G w γ W η ω t) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨i, _, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hp1
  obtain ⟨j, _, k, _, m, _, hEq, _⟩ := (mem_boxLeakEvents_iff G w).mp hp2
  cases hEq

/-- Single graphical clock event update on box `W`. -/
def applyBoxEvent {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (W : Finset V) (ξ : NeuronConfig V) (p : NeuronClockIndex V × ℕ) :
    NeuronConfig V :=
  match p.1 with
  | .inl i => spikeJumpOn G w W i ξ
  | .inr (i, k) => leakJump i k ξ

/-- `applyBoxEvent` acts as `spikeJumpOn` on spiking marks. -/
@[simp, grind =]
theorem applyBoxEvent_inl {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (W : Finset V) (ξ : NeuronConfig V) (i : V) (n : ℕ) :
    applyBoxEvent G w W ξ (.inl i, n) = spikeJumpOn G w W i ξ := rfl

/-- `applyBoxEvent` acts as `leakJump` on leakage marks. -/
@[simp, grind =]
theorem applyBoxEvent_inr {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (W : Finset V) (ξ : NeuronConfig V) (i : V) (k n : ℕ) :
    applyBoxEvent G w W ξ (.inr (i, k), n) = leakJump i k ξ := rfl

/-- Canonical sort key for `NeuronClockIndex V × ℕ`, breaking ties deterministically. -/
def neuronEventKey {V : Type*} (γ : ℝ) (ω : NeuronClockSample V)
    (p : NeuronClockIndex V × ℕ) : ℝ ×ₗ (Bool ×ₗ (V ×ₗ (ℕ ×ₗ ℕ))) :=
  match p.1 with
  | .inl i => toLex (clockArrivalTime γ ω p, toLex (false, toLex (i, toLex (0, p.2))))
  | .inr (i, k) => toLex (clockArrivalTime γ ω p, toLex (true, toLex (i, toLex (k, p.2))))

/-- Injectivity of the canonical event sort key `neuronEventKey`. -/
theorem injective_neuronEventKey {V : Type*} (γ : ℝ) (ω : NeuronClockSample V) :
    Function.Injective (neuronEventKey γ ω) := by
  rintro ⟨c₁, n₁⟩ ⟨c₂, n₂⟩ h
  rcases c₁ with i₁ | ⟨i₁, k₁⟩ <;> rcases c₂ with i₂ | ⟨i₂, k₂⟩
  · simp only [neuronEventKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, _, rfl⟩; rfl
  · simp [neuronEventKey] at h
  · simp [neuronEventKey] at h
  · simp only [neuronEventKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, rfl, rfl⟩; rfl

/-- Canonical linear order on `NeuronClockIndex V × ℕ` ordered by arrival time and tie-broken
by clock and index. -/
@[instance_reducible]
def neuronEventLinearOrder {V : Type*} (γ : ℝ) (ω : NeuronClockSample V) :
    LinearOrder (NeuronClockIndex V × ℕ) :=
  let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  LinearOrder.lift' (neuronEventKey γ ω) (injective_neuronEventKey γ ω)

/-- Finite-box graphical simulator `boxNeuronProcess`: folds `applyBoxEvent` chronologically
over all spike and bounded-threshold leak arrivals in `W × (0, t]`. -/
def boxNeuronProcess {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (η : NeuronConfig V)
    (ω : NeuronClockSample V) (t : ℝ) : NeuronConfig V :=
  let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
  let evs := (boxSpikeEvents W ω t ∪ boxLeakEvents G w γ W η ω t).sort (· ≤ ·)
  evs.foldl (applyBoxEvent G w W) η

/-- Definitional expansion of `boxNeuronProcess`. -/
theorem boxNeuronProcess_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (η : NeuronConfig V)
    (ω : NeuronClockSample V) (t : ℝ) :
    boxNeuronProcess G w γ W η ω t =
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
      ((boxSpikeEvents W ω t ∪ boxLeakEvents G w γ W η ω t).sort (· ≤ ·)).foldl
        (applyBoxEvent G w W) η := rfl

/-- For any `t ≤ 0`, `boxNeuronProcess` equals the initial configuration `η`. -/
theorem boxNeuronProcess_of_nonpos {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (η : NeuronConfig V)
    (ω : NeuronClockSample V) {t : ℝ} (ht : t ≤ 0) :
    boxNeuronProcess G w γ W η ω t = η := by
  simp [boxNeuronProcess, boxSpikeEvents_eq_empty_of_nonpos W ω ht,
    boxLeakEvents_eq_empty_of_nonpos G w γ W η ω ht]

/-- At `t = 0`, `boxNeuronProcess` equals `η` everywhere. -/
@[simp]
theorem boxNeuronProcess_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (η : NeuronConfig V)
    (ω : NeuronClockSample V) : boxNeuronProcess G w γ W η ω 0 = η :=
  boxNeuronProcess_of_nonpos G w γ W η ω le_rfl

/-- `boxNeuronProcess` preserves support inside `W`. -/
theorem support_boxNeuronProcess_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) {W : Finset V} {η : NeuronConfig V}
    (hsupp : η.support ⊆ W) (ω : NeuronClockSample V) (t : ℝ) :
    (boxNeuronProcess G w γ W η ω t).support ⊆ W := by
  dsimp only [boxNeuronProcess]
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V),
      ξ.support ⊆ W → (l.foldl (applyBoxEvent G w W) ξ).support ⊆ W := by
    intro l
    induction l with
    | nil => exact fun _ hξ ↦ hξ
    | cons p l ih =>
      intro ξ hξ
      apply ih
      rcases p with ⟨c, n⟩
      rcases c with i | ⟨i, k⟩
      · exact support_spikeJumpOn_subset G w i hξ
      · exact (support_leakJump_subset i k ξ).trans hξ
  exact hfold _ η hsupp

private def spikeCountList {V : Type*} (l : List (NeuronClockIndex V × ℕ)) : ℕ :=
  (l.filter fun p ↦ p.1.isLeft).length

private lemma spikeCountList_cons_inl {V : Type*} (i : V) (n : ℕ)
    (l : List (NeuronClockIndex V × ℕ)) :
    spikeCountList ((Sum.inl i, n) :: l) = spikeCountList l + 1 := by
  simp [spikeCountList, show (Sum.inl i : NeuronClockIndex V).isLeft = true from rfl]

private lemma spikeCountList_cons_inr {V : Type*} (i : V) (k n : ℕ)
    (l : List (NeuronClockIndex V × ℕ)) :
    spikeCountList ((Sum.inr (i, k), n) :: l) = spikeCountList l := by
  simp [spikeCountList, show (Sum.inr (i, k) : NeuronClockIndex V).isLeft = false from rfl]

private lemma spikeCountList_sort_union {V : Type*} [DecidableEq V]
    (lo : LinearOrder (NeuronClockIndex V × ℕ)) (S L : Finset (NeuronClockIndex V × ℕ))
    (hS : ∀ p ∈ S, p.1.isLeft = true) (hL : ∀ p ∈ L, p.1.isLeft = false) :
    spikeCountList ((S ∪ L).sort (· ≤ ·)) = S.card := by
  have hfilter : (((S ∪ L).sort (· ≤ ·)).filter fun p ↦ p.1.isLeft).Perm
      ((S ∪ L).toList.filter fun p ↦ p.1.isLeft) := (Finset.sort_perm_toList _ _).filter _
  rw [spikeCountList, hfilter.length_eq]
  have hfnodup := (Finset.nodup_toList (S ∪ L)).filter fun p ↦ p.1.isLeft
  have heq : ((S ∪ L).toList.filter fun p ↦ p.1.isLeft).toFinset = S := by
    ext p; simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_union]
    exact ⟨fun ⟨hp, _⟩ ↦ hp.elim id fun h ↦ by have := hL p h; simp_all,
      fun hpS ↦ ⟨Or.inl hpS, hS p hpS⟩⟩
  rw [← List.toFinset_card_of_nodup hfnodup, heq]

/-- Total potential of `boxNeuronProcess` never exceeds
`totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card`. -/
theorem totalPotential_boxNeuronProcess_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ) (W : Finset V)
    (η : NeuronConfig V) (ω : NeuronClockSample V) (t : ℝ) :
    totalPotential (boxNeuronProcess G w γ W η ω t) ≤
      totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card := by
  dsimp only [boxNeuronProcess]
  let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V),
      totalPotential (l.foldl (applyBoxEvent G w W) ξ) ≤
        totalPotential ξ + lambdaSup G w * spikeCountList l := by
    intro l; induction l with
    | nil => intro ξ; simp [spikeCountList]
    | cons p l ih =>
      intro ξ; rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
      · simp only [List.foldl_cons, applyBoxEvent, spikeCountList_cons_inl]
        have hstep := totalPotential_spikeJumpOn_le G w W i ξ
        have hrest := ih (spikeJumpOn G w W i ξ)
        linarith [show lambdaSup G w * (spikeCountList l + 1) =
          lambdaSup G w + lambdaSup G w * spikeCountList l by ring]
      · simp only [List.foldl_cons, applyBoxEvent, spikeCountList_cons_inr]
        exact (ih (leakJump i k ξ)).trans
          (Nat.add_le_add_right (totalPotential_leakJump_le i k ξ) _)
  have hsc := spikeCountList_sort_union (neuronEventLinearOrder γ ω)
    (boxSpikeEvents W ω t) (boxLeakEvents G w γ W η ω t)
    (fun p hp ↦ by obtain ⟨i, _, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hp; rfl)
    (fun p hp ↦ by obtain ⟨i, _, k, _, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hp; rfl)
  exact (hfold _ η).trans_eq (by rw [hsc])

private lemma finset_sort_eq_filter_of_subset {α : Type*} [DecidableEq α] (lo : LinearOrder α)
    {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂) :
    E₁.sort (· ≤ ·) = (E₂.sort (· ≤ ·)).filter (fun e ↦ decide (e ∈ E₁)) := by
  let l := (E₂.sort (· ≤ ·)).filter (fun e ↦ decide (e ∈ E₁))
  have hnodup : l.Nodup := (E₂.sort_nodup (· ≤ ·)).filter _
  have hpair : l.Pairwise (· ≤ ·) := (E₂.pairwise_sort (· ≤ ·)).filter _
  have htoFin : l.toFinset = E₁ := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  have hsort : l.toFinset.sort (· ≤ ·) = l := (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  rwa [htoFin] at hsort

private lemma boxNeuronProcess_mono_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ)
    {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) {η₁ η₂ : NeuronConfig V} (hη : η₁ ≤ η₂)
    (hmode : W₁ = W₂ ∨ η₁.support ⊆ W₁) (ω : NeuronClockSample V) (t : ℝ) :
    boxNeuronProcess G w γ W₁ η₁ ω t ≤ boxNeuronProcess G w γ W₂ η₂ ω t := by
  dsimp only [boxNeuronProcess]
  let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
  let S₁ := boxSpikeEvents W₁ ω t
  let S₂ := boxSpikeEvents W₂ ω t
  let E₁ := S₁ ∪ boxLeakEvents G w γ W₁ η₁ ω t
  let E₂ := S₂ ∪ boxLeakEvents G w γ W₂ η₂ ω t
  let K₁ := totalPotential η₁ + lambdaSup G w * S₁.card
  have hSsub : S₁ ⊆ S₂ := boxSpikeEvents_subset_of_subset hW ω t
  have hKle : K₁ ≤ totalPotential η₂ + lambdaSup G w * S₂.card :=
    Nat.add_le_add (totalPotential_le_of_le hη) (Nat.mul_le_mul_left _ (Finset.card_le_card hSsub))
  have hEsub : E₁ ⊆ E₂ := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpS | hpL
    · exact Finset.mem_union_left _ (hSsub hpS)
    · obtain ⟨i, hi, k, hk, n, hn, rfl, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      exact Finset.mem_union_right _ ((mem_boxLeakEvents_iff G w).mpr
        ⟨i, hW hi, k, hk.trans_le hKle, n, hn, rfl, h0, hle⟩)
  let q : NeuronClockIndex V × ℕ → Bool := fun p ↦ decide (p ∈ E₁)
  have hsort_eq : E₁.sort (· ≤ ·) = (E₂.sort (· ≤ ·)).filter q :=
    finset_sort_eq_filter_of_subset (neuronEventLinearOrder γ ω) hEsub
  rw [hsort_eq]
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ₁ ξ₂ : NeuronConfig V),
      ξ₁ ≤ ξ₂ → (W₁ = W₂ ∨ ξ₁.support ⊆ W₁) →
      totalPotential ξ₁ + lambdaSup G w * spikeCountList (l.filter q) ≤ K₁ →
      (∀ p ∈ l, q p = true → match p.1 with
        | .inl i => i ∈ W₁
        | .inr (i, k) => i ∈ W₁ ∧ k < K₁) →
      (∀ p ∈ l, q p = false → match p.1 with
        | .inl i => i ∈ W₂ ∧ i ∉ W₁
        | .inr (i, k) => i ∈ W₂ ∧ (i ∉ W₁ ∨ K₁ ≤ k)) →
      (l.filter q).foldl (applyBoxEvent G w W₁) ξ₁ ≤
        l.foldl (applyBoxEvent G w W₂) ξ₂ := by
    intro l
    induction l with
    | nil => exact fun _ _ hξ _ _ _ _ ↦ hξ
    | cons p l ih =>
      intro ξ₁ ξ₂ hξ hm hpot hin hout
      by_cases hqp : q p = true
      · simp only [List.filter_cons, hqp, ↓reduceIte, List.foldl_cons] at hpot ⊢
        have hp_in := hin p List.mem_cons_self hqp
        rcases p with ⟨c, n⟩
        rcases c with i | ⟨i, k⟩
        · dsimp only at hp_in
          have hstep : spikeJumpOn G w W₁ i ξ₁ ≤ spikeJumpOn G w W₂ i ξ₂ := by
            refine (spikeJumpOn_mono_config G w W₁ i hξ).trans fun j ↦ ?_
            rw [spikeJumpOn_apply, spikeJumpOn_apply]
            have hi2 : i ∈ W₂ := hW hp_in
            by_cases h1 : 1 ≤ ξ₂ i
            · simp only [hp_in, hi2, h1, and_self, ↓reduceIte]
              split_ifs with hji hm1 hm2
              · exact le_rfl
              · exact Nat.add_le_add_right le_rfl (w i j)
              · exact absurd (Finset.mem_inter.mpr ⟨hW (Finset.mem_inter.mp hm1).1,
                  (Finset.mem_inter.mp hm1).2⟩) hm2
              · exact Nat.le_add_right _ _
              · exact le_rfl
            · simp [h1]
          rw [spikeCountList_cons_inl] at hpot
          have hup := totalPotential_spikeJumpOn_le G w W₁ i ξ₁
          have hpot' : totalPotential (spikeJumpOn G w W₁ i ξ₁) +
              lambdaSup G w * spikeCountList (l.filter q) ≤ K₁ := by nlinarith
          exact ih _ _ hstep (hm.imp id fun hs ↦ support_spikeJumpOn_subset G w i hs) hpot'
            (fun r hr ↦ hin r (List.mem_cons_of_mem _ hr))
            (fun r hr ↦ hout r (List.mem_cons_of_mem _ hr))
        · rw [spikeCountList_cons_inr] at hpot
          exact ih _ _ (leakJump_mono i k hξ)
            (hm.imp id fun hs ↦ (support_leakJump_subset i k ξ₁).trans hs)
            ((Nat.add_le_add_right (totalPotential_leakJump_le i k ξ₁) _).trans hpot)
            (fun r hr ↦ hin r (List.mem_cons_of_mem _ hr))
            (fun r hr ↦ hout r (List.mem_cons_of_mem _ hr))
      · have hqfalse : q p = false := Bool.eq_false_iff.mpr hqp
        simp only [List.filter_cons, hqp, Bool.false_eq_true, ↓reduceIte, List.foldl_cons] at hpot ⊢
        have hp_out := hout p List.mem_cons_self hqfalse
        have hstep : ξ₁ ≤ applyBoxEvent G w W₂ ξ₂ p := by
          rcases p with ⟨c, n⟩
          rcases c with i | ⟨i, k⟩
          · obtain ⟨hi2, hi1⟩ := hp_out
            have hi0 : ξ₁ i = 0 := hm.elim (fun h ↦ absurd (h ▸ hi2) hi1)
              fun hs ↦ Finsupp.notMem_support_iff.mp fun h ↦ hi1 (hs h)
            intro j
            rw [applyBoxEvent, spikeJumpOn_apply]
            by_cases hji : j = i
            · subst hji; simp [hi0]
            · simp only [hji, ↓reduceIte]
              split_ifs
              · exact (hξ j).trans (Nat.le_add_right _ _)
              · exact hξ j
              · exact hξ j
          · obtain ⟨hi2, hcase⟩ := hp_out
            have hik : ξ₁ i ≤ k := hcase.elim
              (fun hi1 ↦ by
                have hi0 : ξ₁ i = 0 := hm.elim (fun h ↦ absurd (h ▸ hi2) hi1)
                  fun hs ↦ Finsupp.notMem_support_iff.mp fun h ↦ hi1 (hs h)
                omega)
              fun hk ↦ (apply_le_totalPotential ξ₁ i).trans
                (le_trans (Nat.le_add_right _ _) (hpot.trans hk))
            intro j
            rw [applyBoxEvent, leakJump_apply]
            split_ifs with hc
            · rw [hc.2]; omega
            · exact hξ j
        exact ih _ _ hstep hm hpot
          (fun r hr ↦ hin r (List.mem_cons_of_mem _ hr))
          (fun r hr ↦ hout r (List.mem_cons_of_mem _ hr))
  refine hfold (E₂.sort (· ≤ ·)) η₁ η₂ hη hmode ?_ ?_ ?_
  · rw [← hsort_eq]
    rw [spikeCountList_sort_union (neuronEventLinearOrder γ ω) S₁ _
      (fun p hp ↦ by obtain ⟨i, _, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hp; rfl)
      (fun p hp ↦ by obtain ⟨i, _, k, _, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hp; rfl)]
  · intro p _ hqp
    rcases Finset.mem_union.mp (of_decide_eq_true hqp) with hpS | hpL
    · obtain ⟨i, hi, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS; exact hi
    · obtain ⟨i, hi, k, hk, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL; exact ⟨hi, hk⟩
  · intro p hp hpq
    have hpE₂ : p ∈ E₂ := (E₂.mem_sort (· ≤ ·)).mp hp
    have hpnot : p ∉ E₁ := fun hmem ↦ by simp [q, hmem] at hpq
    rcases Finset.mem_union.mp hpE₂ with hpS | hpL
    · obtain ⟨i, hi2, n, hn, rfl, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hpS
      exact ⟨hi2, fun hi1 ↦ hpnot (Finset.mem_union_left _
        (mem_boxSpikeEvents_iff.mpr ⟨i, hi1, n, hn, rfl, h0, hle⟩))⟩
    · obtain ⟨i, hi2, k, _, n, hn, rfl, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      refine ⟨hi2, ?_⟩
      by_cases hi1 : i ∈ W₁
      · right; by_contra hlt
        exact hpnot (Finset.mem_union_right _
          ((mem_boxLeakEvents_iff G w).mpr
            ⟨i, hi1, k, Nat.lt_of_not_le hlt, n, hn, rfl, h0, hle⟩))
      · exact Or.inl hi1

/-- Initial-configuration monotonicity of `boxNeuronProcess`. -/
theorem boxNeuronProcess_mono_init {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ) (W : Finset V)
    {η₁ η₂ : NeuronConfig V} (hη : η₁ ≤ η₂) (ω : NeuronClockSample V) (t : ℝ) :
    boxNeuronProcess G w γ W η₁ ω t ≤ boxNeuronProcess G w γ W η₂ ω t :=
  boxNeuronProcess_mono_aux G w γ Subset.rfl hη (Or.inl rfl) ω t

/-- Box monotonicity of `boxNeuronProcess` when `η` is supported in `W₁`. -/
theorem boxNeuronProcess_mono_box {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ)
    {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) {η : NeuronConfig V} (hsupp : η.support ⊆ W₁)
    (ω : NeuronClockSample V) (t : ℝ) :
    boxNeuronProcess G w γ W₁ η ω t ≤ boxNeuronProcess G w γ W₂ η ω t :=
  boxNeuronProcess_mono_aux G w γ hW le_rfl (Or.inr hsupp) ω t

end GraphicalSpaceAndSimulator

end Papers.arxiv_2102_03416
