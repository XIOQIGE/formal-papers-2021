module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Gao, Changqing Xi, Jun Yue, "The
   restrained double Roman domination and graph operations", arXiv:2111.04363 (v1),
   https://arxiv.org/abs/2111.04363. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Coalition
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Double Roman Domination and Restrained Double Roman Domination Foundations

Foundational definitions, structural laws, degree and connectivity bounds, and exact values on
edgeless, complete, path, and cycle graphs for double Roman domination and restrained double Roman
domination under standard Lean axioms.

## Main declarations

- **Core predicates, weights, layers, and parameters**:
  `IsDoubleRomanDominating`, `IsRestrainedDoubleRomanDominating`,
  `IsDoubleRomanDominating.three_le_sum_closedNeighborFinset`,
  `forall_adj_zero_iff_forall_not_isIsolated_induce`,
  `isRestrainedDoubleRomanDominating_iff_forall_not_isIsolated`,
  `drdWeight`, `drdLayer`, `card_drdLayer_sum`, `drdWeight_eq_card_layers`,
  `doubleRomanDominationNumber`, `restrainedDoubleRomanDominationNumber`,
  `IsMinDRDFunction`, `IsMinRDRDFunction`.
- **Structural laws and parameter comparisons**:
  `doubleRomanDominationNumber_anti`, `restrainedDoubleRomanDominationNumber_anti`,
  `doubleRomanDominationNumber_congr`, `restrainedDoubleRomanDominationNumber_congr`,
  `doubleRomanDominationNumber_sum`, `restrainedDoubleRomanDominationNumber_sum`,
  `two_mul_dominationNumber_le_doubleRomanDominationNumber`,
  `doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber`,
  `restrainedDominationNumber_le_restrainedDoubleRomanDominationNumber`.
- **Connectivity and maximum-degree bounds**:
  `restrainedDoubleRomanDominationNumber_le_two_mul_card_sub_two`,
  `three_mul_card_le_maxDegree_add_one_mul_doubleRomanDominationNumber`,
  `ceil_three_mul_card_div_maxDegree_add_one_le_doubleRomanDominationNumber`.
- **Exact values on edgeless, complete, path, and cycle graphs**:
  `doubleRomanDominationNumber_bot`, `restrainedDoubleRomanDominationNumber_bot`,
  `doubleRomanDominationNumber_top_of_two_le_card`,
  `restrainedDoubleRomanDominationNumber_top_of_two_le_card`,
  `restrainedDoubleRomanDominationNumber_pathGraph`,
  `restrainedDoubleRomanDominationNumber_cycleGraph`.

## Source correspondence

Corresponds to the source e-print `arXiv:2111.04363v1`
(`The-restrained-double-Roman-domination-number-and-graph-operations.tex`):
- Section 1 (lines 68–80): definitions of double Roman dominating functions, restrained double
  Roman dominating functions, ordered partition $(V_0, V_1, V_2, V_3)$, weights, $\gamma_{dR}(G)$,
  and $\gamma_{rdR}(G)$, together with comparisons to $\gamma(G)$ and $\gamma_r(G)$.
- Section 3, `` (lines 176–178): upper bound $\gamma_{rdR}(G) \le 2n - 2$ for connected
  graphs of order $n \ge 3$.
- Section 4, `` (lines 325–339): exact values $\gamma_{rdR}(P_n) = n + 2$ ($n \ge 4$)
  and $\gamma_{rdR}(C_n)$ ($n \ge 3$).
- Section 4 (line 348): Volkmann's lower bound
  $\gamma_{dR}(G) \ge \lceil 3n / (\Delta(G) + 1) \rceil$ for $\Delta(G) \ge 1$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_04363

/-! ### 1. Core DRD and RDRD Definitions, Weights, Layers, and Parameters -/

section Core

variable {V W : Type*}

/-- A function $f : V \to \mathbb{N}$ is a **double Roman dominating function** (DRD-function) on a
simple graph `G` if $f(v) \le 3$ for every vertex $v$, every vertex with $f(v) = 0$ has either two
distinct neighbors assigned $2$ or a neighbor assigned $3$, and every vertex with $f(v) = 1$ has a
neighbor assigned at least $2$. -/
def IsDoubleRomanDominating (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 3) ∧
    (∀ v, f v = 0 →
      (∃ u₁ u₂, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ f u₁ = 2 ∧ f u₂ = 2) ∨
        (∃ u, G.Adj v u ∧ f u = 3)) ∧
    (∀ v, f v = 1 → ∃ u, G.Adj v u ∧ 2 ≤ f u)

/-- Unfolding equation for `IsDoubleRomanDominating`. -/
lemma isDoubleRomanDominating_def (G : SimpleGraph V) (f : V → ℕ) :
    IsDoubleRomanDominating G f = ((∀ v, f v ≤ 3) ∧
      (∀ v, f v = 0 → (∃ u₁ u₂, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ f u₁ = 2 ∧ f u₂ = 2) ∨
        (∃ u, G.Adj v u ∧ f u = 3)) ∧
      (∀ v, f v = 1 → ∃ u, G.Adj v u ∧ 2 ≤ f u)) := rfl

/-- Characterization of `IsDoubleRomanDominating` by its three defining clauses. -/
@[simp, grind =]
lemma isDoubleRomanDominating_iff (G : SimpleGraph V) (f : V → ℕ) :
    IsDoubleRomanDominating G f ↔ (∀ v, f v ≤ 3) ∧
      (∀ v, f v = 0 → (∃ u₁ u₂, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ f u₁ = 2 ∧ f u₂ = 2) ∨
        (∃ u, G.Adj v u ∧ f u = 3)) ∧
      (∀ v, f v = 1 → ∃ u, G.Adj v u ∧ 2 ≤ f u) := Iff.rfl

/-- Every vertex receives label at most `3` under a double Roman dominating function. -/
lemma IsDoubleRomanDominating.le_three {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDoubleRomanDominating G f) (v : V) : f v ≤ 3 := hf.1 v

/-- Domination clause at vertices labeled `0` under a double Roman dominating function. -/
lemma IsDoubleRomanDominating.zero_dom {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDoubleRomanDominating G f) {v : V} (hv : f v = 0) :
    (∃ u₁ u₂, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ f u₁ = 2 ∧ f u₂ = 2) ∨
      (∃ u, G.Adj v u ∧ f u = 3) := hf.2.1 v hv

/-- Domination clause at vertices labeled `1` under a double Roman dominating function. -/
lemma IsDoubleRomanDominating.one_dom {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDoubleRomanDominating G f) {v : V} (hv : f v = 1) :
    ∃ u, G.Adj v u ∧ 2 ≤ f u := hf.2.2 v hv

/-- A function $f : V \to \mathbb{N}$ is a **restrained double Roman dominating function**
(RDRD-function) on `G` if it is a DRD-function and every vertex with $f(v) = 0$ is adjacent to
another vertex with $f(u) = 0$. -/
def IsRestrainedDoubleRomanDominating (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsDoubleRomanDominating G f ∧ ∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 0

/-- Unfolding equation for `IsRestrainedDoubleRomanDominating`. -/
lemma isRestrainedDoubleRomanDominating_def (G : SimpleGraph V) (f : V → ℕ) :
    IsRestrainedDoubleRomanDominating G f =
      (IsDoubleRomanDominating G f ∧ ∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 0) := rfl

/-- Characterization of `IsRestrainedDoubleRomanDominating`. -/
@[simp, grind =]
lemma isRestrainedDoubleRomanDominating_iff (G : SimpleGraph V) (f : V → ℕ) :
    IsRestrainedDoubleRomanDominating G f ↔
      IsDoubleRomanDominating G f ∧ ∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 0 := Iff.rfl

/-- Every RDRD-function is in particular a DRD-function. -/
lemma IsRestrainedDoubleRomanDominating.isDoubleRomanDominating {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsRestrainedDoubleRomanDominating G f) : IsDoubleRomanDominating G f := hf.1

/-- Every vertex receives label at most `3` under an RDRD-function. -/
lemma IsRestrainedDoubleRomanDominating.le_three {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsRestrainedDoubleRomanDominating G f) (v : V) : f v ≤ 3 := hf.1.le_three v

/-- Domination clause at vertices labeled `0` under an RDRD-function. -/
lemma IsRestrainedDoubleRomanDominating.zero_dom {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsRestrainedDoubleRomanDominating G f) {v : V} (hv : f v = 0) :
    (∃ u₁ u₂, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ f u₁ = 2 ∧ f u₂ = 2) ∨
      (∃ u, G.Adj v u ∧ f u = 3) := hf.1.zero_dom hv

/-- Domination clause at vertices labeled `1` under an RDRD-function. -/
lemma IsRestrainedDoubleRomanDominating.one_dom {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsRestrainedDoubleRomanDominating G f) {v : V} (hv : f v = 1) :
    ∃ u, G.Adj v u ∧ 2 ≤ f u := hf.1.one_dom hv

/-- Restrained clause: every `0`-labeled vertex under an RDRD-function has a `0`-neighbor. -/
lemma IsRestrainedDoubleRomanDominating.zero_adj_zero {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsRestrainedDoubleRomanDominating G f) {v : V} (hv : f v = 0) :
    ∃ u, G.Adj v u ∧ f u = 0 := hf.2 v hv

/-- No isolated vertex can be assigned `0` or `1` under a DRD-function. -/
lemma IsDoubleRomanDominating.two_le_of_isIsolated {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDoubleRomanDominating G f) {v : V} (hiso : G.IsIsolated v) : 2 ≤ f v := by
  by_contra hlt
  rcases (by omega : f v = 0 ∨ f v = 1) with hv0 | hv1
  · rcases hf.zero_dom hv0 with ⟨u₁, _, _, hadj, _⟩ | ⟨u, hadj, _⟩
    · exact hiso u₁ hadj
    · exact hiso u hadj
  · obtain ⟨u, hadj, _⟩ := hf.one_dom hv1; exact hiso u hadj

/-- No leaf (degree-`1` vertex) can be assigned `0` under an RDRD-function. -/
lemma IsRestrainedDoubleRomanDominating.one_le_of_degree_eq_one {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsRestrainedDoubleRomanDominating G f) {v : V} [Fintype (G.neighborSet v)]
    (hdeg : G.degree v = 1) : 1 ≤ f v := by
  by_contra hlt
  have hv0 : f v = 0 := by omega
  obtain ⟨u₀, hadj₀, hu₀⟩ := hf.zero_adj_zero hv0
  obtain ⟨w, _, hwuniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hdeg
  have hu₀w : u₀ = w := hwuniq u₀ hadj₀; subst hu₀w
  rcases hf.zero_dom hv0 with ⟨u₁, _, _, hadj₁, _, hu₁, _⟩ | ⟨u, hadj, hu⟩
  · rw [hwuniq u₁ hadj₁] at hu₁; omega
  · rw [hwuniq u hadj] at hu; omega

/-- Under a DRD-function, every vertex `v` with `f v ≤ 1` has closed-neighborhood sum `≥ 3`. -/
theorem IsDoubleRomanDominating.three_le_sum_closedNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℕ} (hf : IsDoubleRomanDominating G f)
    {v : V} (hv : f v ≤ 1) : 3 ≤ ∑ u ∈ insert v (G.neighborFinset v), f u := by
  rcases (by omega : f v = 0 ∨ f v = 1) with hv0 | hv1
  · rcases hf.zero_dom hv0 with ⟨u₁, u₂, hne, hadj₁, hadj₂, hu₁, hu₂⟩ | ⟨u, hadj, hu⟩
    · have hsub : ({u₁, u₂} : Finset V) ⊆ insert v (G.neighborFinset v) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx <;> rw [hx]
        · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v u₁).mpr hadj₁)
        · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v u₂).mpr hadj₂)
      have hsum := Finset.sum_le_sum_of_subset (f := f) hsub
      rw [Finset.sum_pair hne, hu₁, hu₂] at hsum; omega
    · have hmem : u ∈ insert v (G.neighborFinset v) :=
        Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hadj)
      have hle := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hmem; omega
  · obtain ⟨u, hadj, hu⟩ := hf.one_dom hv1
    have hsub : ({v, u} : Finset V) ⊆ insert v (G.neighborFinset v) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx <;> rw [hx]
      · exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hadj)
    have hsum := Finset.sum_le_sum_of_subset (f := f) hsub
    rw [Finset.sum_pair hadj.ne, hv1] at hsum; omega

/-- Equivalence between `(∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 0)` and the absence of isolated
vertices in `G.induce {v : V | f v = 0}`. -/
theorem forall_adj_zero_iff_forall_not_isIsolated_induce (G : SimpleGraph V) (f : V → ℕ) :
    (∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 0) ↔
      ∀ x : {v : V // f v = 0}, ¬ (G.induce {v : V | f v = 0}).IsIsolated x := by
  refine ⟨fun h ⟨v, hv⟩ hiso ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨u, hadj, hu⟩ := h v hv; exact hiso ⟨u, hu⟩ hadj
  · obtain ⟨⟨u, hu⟩, hadj⟩ := (SimpleGraph.exists_adj_iff_not_isIsolated).mpr (h ⟨v, hv⟩)
    exact ⟨u, hadj, hu⟩

/-- Characterization of `IsRestrainedDoubleRomanDominating` via `G.induce {v : V | f v = 0}`
having no isolated vertices. -/
theorem isRestrainedDoubleRomanDominating_iff_forall_not_isIsolated (G : SimpleGraph V)
    (f : V → ℕ) : IsRestrainedDoubleRomanDominating G f ↔
      IsDoubleRomanDominating G f ∧
        ∀ x : {v : V // f v = 0}, ¬ (G.induce {v : V | f v = 0}).IsIsolated x := by
  rw [isRestrainedDoubleRomanDominating_iff, forall_adj_zero_iff_forall_not_isIsolated_induce]

/-- Decidability of `IsDoubleRomanDominating` on a finite decidable graph. -/
instance decidableIsDoubleRomanDominating [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) : Decidable (IsDoubleRomanDominating G f) :=
  decidable_of_iff' _ (isDoubleRomanDominating_iff G f)

/-- Decidability of `IsRestrainedDoubleRomanDominating` on a finite decidable graph. -/
instance decidableIsRestrainedDoubleRomanDominating [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) :
    Decidable (IsRestrainedDoubleRomanDominating G f) :=
  decidable_of_iff' _ (isRestrainedDoubleRomanDominating_iff G f)

/-- The **weight** $f(V) = \sum_{v \in V} f(v)$ of a vertex labeling $f : V \to \mathbb{N}$. -/
def drdWeight [Fintype V] (f : V → ℕ) : ℕ := ∑ v, f v

/-- Unfolding equation for `drdWeight`. -/
lemma drdWeight_def [Fintype V] (f : V → ℕ) : drdWeight f = ∑ v, f v := rfl

/-- Evaluation of `drdWeight` on a constant vertex labeling. -/
@[simp]
lemma drdWeight_const [Fintype V] (c : ℕ) : drdWeight (fun _ : V ↦ c) = c * Fintype.card V := by
  simp [drdWeight, Nat.mul_comm]

/-- Weight on an empty vertex type is `0`. -/
@[simp]
lemma drdWeight_of_isEmpty [Fintype V] [IsEmpty V] (f : V → ℕ) : drdWeight f = 0 := by
  simp [drdWeight]

/-- Layer $V_i = \{v \in V \mid f(v) = i\}$ of a labeling $f : V \to \mathbb{N}$. -/
noncomputable def drdLayer [Fintype V] (f : V → ℕ) (i : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ f v = i

/-- Membership in `drdLayer f i`. -/
@[simp, grind =]
lemma mem_drdLayer [Fintype V] (f : V → ℕ) (i : ℕ) (v : V) :
    v ∈ drdLayer f i ↔ f v = i := by classical simp [drdLayer]

/-- Distinct layers `drdLayer f i` and `drdLayer f j` (`i ≠ j`) are disjoint. -/
lemma disjoint_drdLayer [Fintype V] (f : V → ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (drdLayer f i) (drdLayer f j) := by
  classical
  refine Finset.disjoint_left.mpr fun v hvi hvj ↦ hij ?_
  rw [mem_drdLayer] at hvi hvj; exact hvi.symm.trans hvj

/-- For any $f : V \to \{0, 1, 2, 3\}$, $|V_0| + |V_1| + |V_2| + |V_3| = |V|$. -/
theorem card_drdLayer_sum [Fintype V] {f : V → ℕ} (hf : ∀ v, f v ≤ 3) :
    (drdLayer f 0).card + (drdLayer f 1).card + (drdLayer f 2).card + (drdLayer f 3).card =
      Fintype.card V := by
  classical
  have hunion : drdLayer f 0 ∪ drdLayer f 1 ∪ drdLayer f 2 ∪ drdLayer f 3 = Finset.univ := by
    ext v; simp only [Finset.mem_union, mem_drdLayer, Finset.mem_univ, iff_true]
    have := hf v; omega
  have hd01 : Disjoint (drdLayer f 0) (drdLayer f 1) := disjoint_drdLayer f (by decide)
  have hd012 : Disjoint (drdLayer f 0 ∪ drdLayer f 1) (drdLayer f 2) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_drdLayer f (by decide), disjoint_drdLayer f (by decide)⟩
  have hd0123 : Disjoint (drdLayer f 0 ∪ drdLayer f 1 ∪ drdLayer f 2) (drdLayer f 3) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨disjoint_drdLayer f (by decide), disjoint_drdLayer f (by decide)⟩,
       disjoint_drdLayer f (by decide)⟩
  rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hd0123,
    Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]

/-- For any $f : V \to \{0, 1, 2, 3\}$, $f(V) = |V_1| + 2|V_2| + 3|V_3|$. -/
theorem drdWeight_eq_card_layers [Fintype V] {f : V → ℕ} (hf : ∀ v, f v ≤ 3) :
    drdWeight f =
      (drdLayer f 1).card + 2 * (drdLayer f 2).card + 3 * (drdLayer f 3).card := by
  classical
  rw [drdWeight, ← Finset.sum_fiberwise_of_maps_to
    (g := f) (t := Finset.range 4) (fun v _ ↦ Finset.mem_range.mpr (by have := hf v; omega))]
  have hsum : ∀ i, ∑ x ∈ Finset.univ.filter (fun v ↦ f v = i), f x = i * (drdLayer f i).card := by
    intro i
    have hflt : Finset.univ.filter (fun v ↦ f v = i) = drdLayer f i := by ext v; simp [mem_drdLayer]
    rw [hflt, Finset.sum_congr rfl (fun v hv ↦ (mem_drdLayer f i v).mp hv),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  simp [Finset.sum_range_succ, hsum]

/-- Identity $f(V) + |V_0| = |V| + |V_2| + 2|V_3|$ for any $f : V \to \{0, 1, 2, 3\}$. -/
theorem drdWeight_add_card_drdLayer_zero [Fintype V] {f : V → ℕ} (hf : ∀ v, f v ≤ 3) :
    drdWeight f + (drdLayer f 0).card =
      Fintype.card V + (drdLayer f 2).card + 2 * (drdLayer f 3).card := by
  have := card_drdLayer_sum hf; have := drdWeight_eq_card_layers hf; omega

/-- The **double Roman domination number** $\gamma_{dR}(G)$ of a finite graph `G`. -/
noncomputable def doubleRomanDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : V → ℕ, IsDoubleRomanDominating G f ∧ drdWeight f = k}

/-- Unfolding equation for `doubleRomanDominationNumber`. -/
lemma doubleRomanDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    doubleRomanDominationNumber G =
      sInf {k : ℕ | ∃ f : V → ℕ, IsDoubleRomanDominating G f ∧ drdWeight f = k} := rfl

/-- The **restrained double Roman domination number** $\gamma_{rdR}(G)$ of a finite graph `G`. -/
noncomputable def restrainedDoubleRomanDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : V → ℕ, IsRestrainedDoubleRomanDominating G f ∧ drdWeight f = k}

/-- Unfolding equation for `restrainedDoubleRomanDominationNumber`. -/
lemma restrainedDoubleRomanDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    restrainedDoubleRomanDominationNumber G =
      sInf {k : ℕ | ∃ f : V → ℕ, IsRestrainedDoubleRomanDominating G f ∧ drdWeight f = k} := rfl

/-- A $\gamma_{dR}(G)$-function: a double Roman dominating function of minimum weight. -/
def IsMinDRDFunction [Fintype V] (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsDoubleRomanDominating G f ∧ drdWeight f = doubleRomanDominationNumber G

/-- Unfolding equation for `IsMinDRDFunction`. -/
lemma isMinDRDFunction_def [Fintype V] (G : SimpleGraph V) (f : V → ℕ) :
    IsMinDRDFunction G f =
      (IsDoubleRomanDominating G f ∧ drdWeight f = doubleRomanDominationNumber G) := rfl

/-- Characterization of `IsMinDRDFunction`. -/
@[simp, grind =]
lemma isMinDRDFunction_iff [Fintype V] (G : SimpleGraph V) (f : V → ℕ) :
    IsMinDRDFunction G f ↔
      IsDoubleRomanDominating G f ∧ drdWeight f = doubleRomanDominationNumber G := Iff.rfl

/-- A $\gamma_{rdR}(G)$-function: an RDRD-function of minimum weight. -/
def IsMinRDRDFunction [Fintype V] (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsRestrainedDoubleRomanDominating G f ∧ drdWeight f = restrainedDoubleRomanDominationNumber G

/-- Unfolding equation for `IsMinRDRDFunction`. -/
lemma isMinRDRDFunction_def [Fintype V] (G : SimpleGraph V) (f : V → ℕ) :
    IsMinRDRDFunction G f = (IsRestrainedDoubleRomanDominating G f ∧
      drdWeight f = restrainedDoubleRomanDominationNumber G) := rfl

/-- Characterization of `IsMinRDRDFunction`. -/
@[simp, grind =]
lemma isMinRDRDFunction_iff [Fintype V] (G : SimpleGraph V) (f : V → ℕ) :
    IsMinRDRDFunction G f ↔ IsRestrainedDoubleRomanDominating G f ∧
      drdWeight f = restrainedDoubleRomanDominationNumber G := Iff.rfl

/-- The constant function `2` is always a restrained double Roman dominating function on `G`. -/
theorem isRestrainedDoubleRomanDominating_const_two (G : SimpleGraph V) :
    IsRestrainedDoubleRomanDominating G (fun _ ↦ 2) :=
  ⟨⟨fun _ ↦ Nat.le_succ 2, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩, fun _ h ↦ by simp at h⟩

/-- The constant function `2` is always a double Roman dominating function on `G`. -/
theorem isDoubleRomanDominating_const_two (G : SimpleGraph V) :
    IsDoubleRomanDominating G (fun _ ↦ 2) :=
  (isRestrainedDoubleRomanDominating_const_two G).isDoubleRomanDominating

/-- Upper bound `doubleRomanDominationNumber G ≤ drdWeight f` for any DRD-function `f`. -/
theorem doubleRomanDominationNumber_le_of_isDoubleRomanDominating [Fintype V]
    {G : SimpleGraph V} {f : V → ℕ} (hf : IsDoubleRomanDominating G f) :
    doubleRomanDominationNumber G ≤ drdWeight f := Nat.sInf_le ⟨f, hf, rfl⟩

/-- Upper bound `restrainedDoubleRomanDominationNumber G ≤ drdWeight f` for any RDRD-function
`f`. -/
theorem restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating [Fintype V]
    {G : SimpleGraph V} {f : V → ℕ} (hf : IsRestrainedDoubleRomanDominating G f) :
    restrainedDoubleRomanDominationNumber G ≤ drdWeight f := Nat.sInf_le ⟨f, hf, rfl⟩

/-- Every finite graph admits a minimum-weight DRD-function ($\gamma_{dR}(G)$-function). -/
theorem exists_isMinDRDFunction [Fintype V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsMinDRDFunction G f :=
  let ⟨f, hf, hEq⟩ := Nat.sInf_mem (s := {k | ∃ f, IsDoubleRomanDominating G f ∧ drdWeight f = k})
    ⟨drdWeight (fun _ : V ↦ 2), _, isDoubleRomanDominating_const_two G, rfl⟩
  ⟨f, hf, hEq⟩

/-- Every finite graph admits a minimum-weight RDRD-function ($\gamma_{rdR}(G)$-function). -/
theorem exists_isMinRDRDFunction [Fintype V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsMinRDRDFunction G f :=
  let ⟨f, hf, hEq⟩ := Nat.sInf_mem
    (s := {k | ∃ f, IsRestrainedDoubleRomanDominating G f ∧ drdWeight f = k})
    ⟨drdWeight (fun _ : V ↦ 2), _, isRestrainedDoubleRomanDominating_const_two G, rfl⟩
  ⟨f, hf, hEq⟩

/-- Trivial upper bound $\gamma_{rdR}(G) \le 2|V|$ on any finite graph `G`. -/
theorem restrainedDoubleRomanDominationNumber_le_two_mul_card [Fintype V] (G : SimpleGraph V) :
    restrainedDoubleRomanDominationNumber G ≤ 2 * Fintype.card V :=
  (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
    (isRestrainedDoubleRomanDominating_const_two G)).trans_eq (drdWeight_const 2)

/-- Trivial upper bound $\gamma_{dR}(G) \le 2|V|$ on any finite graph `G`. -/
theorem doubleRomanDominationNumber_le_two_mul_card [Fintype V] (G : SimpleGraph V) :
    doubleRomanDominationNumber G ≤ 2 * Fintype.card V :=
  (doubleRomanDominationNumber_le_of_isDoubleRomanDominating
    (isDoubleRomanDominating_const_two G)).trans_eq (drdWeight_const 2)

/-- Characterization of lower bounds on $\gamma_{dR}(G)$. -/
theorem le_doubleRomanDominationNumber_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ doubleRomanDominationNumber G ↔
      ∀ f : V → ℕ, IsDoubleRomanDominating G f → k ≤ drdWeight f :=
  ⟨fun hk _ hf ↦ hk.trans (doubleRomanDominationNumber_le_of_isDoubleRomanDominating hf),
    fun h ↦ let ⟨f, hf, hEq⟩ := exists_isMinDRDFunction G; hEq ▸ h f hf⟩

/-- Characterization of lower bounds on $\gamma_{rdR}(G)$. -/
theorem le_restrainedDoubleRomanDominationNumber_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ restrainedDoubleRomanDominationNumber G ↔
      ∀ f : V → ℕ, IsRestrainedDoubleRomanDominating G f → k ≤ drdWeight f :=
  ⟨fun hk _ hf ↦
      hk.trans (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf),
    fun h ↦ let ⟨f, hf, hEq⟩ := exists_isMinRDRDFunction G; hEq ▸ h f hf⟩

@[simp]
lemma doubleRomanDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    doubleRomanDominationNumber G = 0 :=
  Nat.eq_zero_of_le_zero <|
    (doubleRomanDominationNumber_le_two_mul_card G).trans (by simp [Fintype.card_eq_zero])

@[simp]
lemma restrainedDoubleRomanDominationNumber_of_isEmpty [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : restrainedDoubleRomanDominationNumber G = 0 :=
  Nat.eq_zero_of_le_zero <|
    (restrainedDoubleRomanDominationNumber_le_two_mul_card G).trans (by simp [Fintype.card_eq_zero])

end Core

/-! ### 2. Structural Laws and Parameter Comparison Inequalities -/

section Structural

variable {V W : Type*}

/-- Every DRD-function on `G` remains a DRD-function on any spanning supergraph `H` (`G ≤ H`). -/
theorem IsDoubleRomanDominating.mono {G H : SimpleGraph V} (hGH : G ≤ H) {f : V → ℕ}
    (hf : IsDoubleRomanDominating G f) : IsDoubleRomanDominating H f := by
  refine ⟨hf.le_three, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rcases hf.zero_dom hv with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, ha, hu⟩
    · exact Or.inl ⟨u₁, u₂, hne, hGH ha₁, hGH ha₂, hu₁, hu₂⟩
    · exact Or.inr ⟨u, hGH ha, hu⟩
  · obtain ⟨u, ha, hu⟩ := hf.one_dom hv; exact ⟨u, hGH ha, hu⟩

/-- Every RDRD-function on `G` remains an RDRD-function on any spanning supergraph `H` (`G ≤ H`). -/
theorem IsRestrainedDoubleRomanDominating.mono {G H : SimpleGraph V} (hGH : G ≤ H) {f : V → ℕ}
    (hf : IsRestrainedDoubleRomanDominating G f) : IsRestrainedDoubleRomanDominating H f :=
  ⟨hf.1.mono hGH, fun _ hv ↦ let ⟨u, ha, hu⟩ := hf.zero_adj_zero hv; ⟨u, hGH ha, hu⟩⟩

/-- Antitonicity of $\gamma_{dR}$ with respect to spanning subgraphs: if `G ≤ H`, then
$\gamma_{dR}(H) \le \gamma_{dR}(G)$. -/
theorem doubleRomanDominationNumber_anti [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    doubleRomanDominationNumber H ≤ doubleRomanDominationNumber G :=
  let ⟨_, hf, hEq⟩ := exists_isMinDRDFunction G
  hEq ▸ doubleRomanDominationNumber_le_of_isDoubleRomanDominating (hf.mono hGH)

/-- Antitonicity of $\gamma_{rdR}$ with respect to spanning subgraphs: if `G ≤ H`, then
$\gamma_{rdR}(H) \le \gamma_{rdR}(G)$. -/
theorem restrainedDoubleRomanDominationNumber_anti [Fintype V] {G H : SimpleGraph V}
    (hGH : G ≤ H) :
    restrainedDoubleRomanDominationNumber H ≤ restrainedDoubleRomanDominationNumber G :=
  let ⟨_, hf, hEq⟩ := exists_isMinRDRDFunction G
  hEq ▸ restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating (hf.mono hGH)

/-- Pulling back a DRD-function along a graph isomorphism `e : G ≃g H` preserves the DRD
property. -/
theorem IsDoubleRomanDominating.comp_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : W → ℕ} (hf : IsDoubleRomanDominating H f) :
    IsDoubleRomanDominating G (f ∘ e) := by
  refine ⟨fun v ↦ hf.le_three (e v), fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rcases hf.zero_dom hv with ⟨w₁, w₂, hne, ha₁, ha₂, hw₁, hw₂⟩ | ⟨w, ha, hw⟩
    · exact Or.inl ⟨e.symm w₁, e.symm w₂, fun hEq ↦ hne (by simpa using congrArg e hEq),
        e.map_adj_iff.mp (by simpa using ha₁), e.map_adj_iff.mp (by simpa using ha₂),
        by simpa using hw₁, by simpa using hw₂⟩
    · exact Or.inr ⟨e.symm w, e.map_adj_iff.mp (by simpa using ha), by simpa using hw⟩
  · obtain ⟨w, ha, hw⟩ := hf.one_dom hv
    exact ⟨e.symm w, e.map_adj_iff.mp (by simpa using ha), by simpa using hw⟩

/-- Equivalence of `IsDoubleRomanDominating` under precomposition with `e : G ≃g H`. -/
theorem isDoubleRomanDominating_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : W → ℕ) :
    IsDoubleRomanDominating G (f ∘ e) ↔ IsDoubleRomanDominating H f :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_iso e.symm, fun h ↦ h.comp_iso e⟩

/-- Pushing forward a DRD-function along `e : G ≃g H` via `f ∘ e.symm`. -/
theorem IsDoubleRomanDominating.comp_iso_symm {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {f : V → ℕ} (hf : IsDoubleRomanDominating G f) :
    IsDoubleRomanDominating H (f ∘ e.symm) :=
  hf.comp_iso e.symm

/-- Pulling back an RDRD-function along `e : G ≃g H` preserves the RDRD property. -/
theorem IsRestrainedDoubleRomanDominating.comp_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {f : W → ℕ} (hf : IsRestrainedDoubleRomanDominating H f) :
    IsRestrainedDoubleRomanDominating G (f ∘ e) :=
  ⟨hf.1.comp_iso e, fun _ hv ↦
    let ⟨w, ha, hw⟩ := hf.zero_adj_zero hv
    ⟨e.symm w, e.map_adj_iff.mp (by simpa using ha), by simpa using hw⟩⟩

/-- Equivalence of `IsRestrainedDoubleRomanDominating` under precomposition with `e : G ≃g H`. -/
theorem isRestrainedDoubleRomanDominating_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : W → ℕ) :
    IsRestrainedDoubleRomanDominating G (f ∘ e) ↔ IsRestrainedDoubleRomanDominating H f :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_iso e.symm, fun h ↦ h.comp_iso e⟩

/-- Pushing forward an RDRD-function along `e : G ≃g H` via `f ∘ e.symm`. -/
theorem IsRestrainedDoubleRomanDominating.comp_iso_symm {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {f : V → ℕ} (hf : IsRestrainedDoubleRomanDominating G f) :
    IsRestrainedDoubleRomanDominating H (f ∘ e.symm) :=
  hf.comp_iso e.symm

/-- Weight invariance under a bijection `e : V ≃ W`. -/
@[simp]
lemma drdWeight_comp_equiv [Fintype V] [Fintype W] (e : V ≃ W) (f : W → ℕ) :
    drdWeight (f ∘ e) = drdWeight f :=
  Equiv.sum_comp e f

/-- Isomorphism invariance of the double Roman domination number $\gamma_{dR}$. -/
theorem doubleRomanDominationNumber_congr [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    doubleRomanDominationNumber G = doubleRomanDominationNumber H := by
  apply le_antisymm
  · obtain ⟨f, hf, hEq⟩ := exists_isMinDRDFunction H
    exact (doubleRomanDominationNumber_le_of_isDoubleRomanDominating (hf.comp_iso e)).trans_eq
      ((drdWeight_comp_equiv e.toEquiv f).trans hEq)
  · obtain ⟨f, hf, hEq⟩ := exists_isMinDRDFunction G
    exact (doubleRomanDominationNumber_le_of_isDoubleRomanDominating (hf.comp_iso_symm e)).trans_eq
      ((drdWeight_comp_equiv e.symm.toEquiv f).trans hEq)

/-- Isomorphism invariance of the restrained double Roman domination number $\gamma_{rdR}$. -/
theorem restrainedDoubleRomanDominationNumber_congr [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    restrainedDoubleRomanDominationNumber G = restrainedDoubleRomanDominationNumber H := by
  apply le_antisymm
  · obtain ⟨f, hf, hEq⟩ := exists_isMinRDRDFunction H
    exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
      (hf.comp_iso e)).trans_eq ((drdWeight_comp_equiv e.toEquiv f).trans hEq)
  · obtain ⟨f, hf, hEq⟩ := exists_isMinRDRDFunction G
    exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
      (hf.comp_iso_symm e)).trans_eq ((drdWeight_comp_equiv e.symm.toEquiv f).trans hEq)

/-- Weight of `Sum.elim f_G f_H` on `V ⊕ W` equals `drdWeight f_G + drdWeight f_H`. -/
@[simp]
lemma drdWeight_sumElim [Fintype V] [Fintype W] (fG : V → ℕ) (fH : W → ℕ) :
    drdWeight (Sum.elim fG fH) = drdWeight fG + drdWeight fH := by
  simp [drdWeight, Fintype.sum_sum_type]

private lemma isDoubleRomanDominating_of_sum_left {G : SimpleGraph V} {H : SimpleGraph W}
    {fG : V → ℕ} {fH : W → ℕ} (h : IsDoubleRomanDominating (G ⊕g H) (Sum.elim fG fH)) :
    IsDoubleRomanDominating G fG := by
  refine ⟨fun v ↦ h.le_three (.inl v), fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rcases h.zero_dom (v := .inl v) hv with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, ha, hu⟩
    · cases u₁ with
      | inl x₁ =>
        cases u₂ with
        | inl x₂ =>
          exact Or.inl ⟨x₁, x₂, fun hEq ↦ hne (congrArg Sum.inl hEq),
            by simpa using ha₁, by simpa using ha₂, hu₁, hu₂⟩
        | inr _ => simp at ha₂
      | inr _ => simp at ha₁
    · cases u with | inl x => exact Or.inr ⟨x, by simpa using ha, hu⟩ | inr _ => simp at ha
  · obtain ⟨u, ha, hu⟩ := h.one_dom (v := .inl v) hv
    cases u with | inl x => exact ⟨x, by simpa using ha, hu⟩ | inr _ => simp at ha

/-- Characterization of DRD-functions on a disjoint sum `G ⊕g H` via `Sum.elim fG fH`. -/
theorem isDoubleRomanDominating_sum_elim_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (fG : V → ℕ) (fH : W → ℕ) :
    IsDoubleRomanDominating (G ⊕g H) (Sum.elim fG fH) ↔
      IsDoubleRomanDominating G fG ∧ IsDoubleRomanDominating H fH := by
  refine ⟨fun h ↦ ⟨isDoubleRomanDominating_of_sum_left h, ?_⟩, fun ⟨hG, hH⟩ ↦ ?_⟩
  · let e : H ⊕g G ≃g G ⊕g H := SimpleGraph.Iso.sumComm
    have hswap : Sum.elim fG fH ∘ e = Sum.elim fH fG := by ext (w | v) <;> rfl
    exact isDoubleRomanDominating_of_sum_left (hswap ▸ h.comp_iso e)
  · refine ⟨fun x ↦ by cases x with | inl v => exact hG.le_three v | inr w => exact hH.le_three w,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · cases x with
      | inl v =>
        rcases hG.zero_dom hx with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, ha, hu⟩
        · exact Or.inl ⟨.inl u₁, .inl u₂, fun hEq ↦ hne (Sum.inl.inj hEq),
            by simpa using ha₁, by simpa using ha₂, hu₁, hu₂⟩
        · exact Or.inr ⟨.inl u, by simpa using ha, hu⟩
      | inr w =>
        rcases hH.zero_dom hx with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, ha, hu⟩
        · exact Or.inl ⟨.inr u₁, .inr u₂, fun hEq ↦ hne (Sum.inr.inj hEq),
            by simpa using ha₁, by simpa using ha₂, hu₁, hu₂⟩
        · exact Or.inr ⟨.inr u, by simpa using ha, hu⟩
    · cases x with
      | inl v => obtain ⟨u, ha, hu⟩ := hG.one_dom hx; exact ⟨.inl u, by simpa using ha, hu⟩
      | inr w => obtain ⟨u, ha, hu⟩ := hH.one_dom hx; exact ⟨.inr u, by simpa using ha, hu⟩

/-- Characterization of RDRD-functions on a disjoint sum `G ⊕g H` via `Sum.elim fG fH`. -/
theorem isRestrainedDoubleRomanDominating_sum_elim_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (fG : V → ℕ) (fH : W → ℕ) :
    IsRestrainedDoubleRomanDominating (G ⊕g H) (Sum.elim fG fH) ↔
      IsRestrainedDoubleRomanDominating G fG ∧ IsRestrainedDoubleRomanDominating H fH := by
  rw [isRestrainedDoubleRomanDominating_iff, isRestrainedDoubleRomanDominating_iff,
    isRestrainedDoubleRomanDominating_iff, isDoubleRomanDominating_sum_elim_iff]
  refine ⟨fun ⟨⟨hG, hH⟩, h0⟩ ↦ ⟨⟨hG, fun v hv ↦ ?_⟩, ⟨hH, fun w hw ↦ ?_⟩⟩,
    fun ⟨⟨hG, hG0⟩, ⟨hH, hH0⟩⟩ ↦ ⟨⟨hG, hH⟩, fun x hx ↦ ?_⟩⟩
  · obtain ⟨u, ha, hu⟩ := h0 (.inl v) hv
    cases u with | inl x => exact ⟨x, by simpa using ha, hu⟩ | inr _ => simp at ha
  · obtain ⟨u, ha, hu⟩ := h0 (.inr w) hw
    cases u with | inl _ => simp at ha | inr y => exact ⟨y, by simpa using ha, hu⟩
  · cases x with
    | inl v => obtain ⟨u, ha, hu⟩ := hG0 v hx; exact ⟨.inl u, by simpa using ha, hu⟩
    | inr w => obtain ⟨u, ha, hu⟩ := hH0 w hx; exact ⟨.inr u, by simpa using ha, hu⟩

/-- Additivity of the double Roman domination number across disjoint sums:
$\gamma_{dR}(G \oplus H) = \gamma_{dR}(G) + \gamma_{dR}(H)$. -/
theorem doubleRomanDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    doubleRomanDominationNumber (G ⊕g H) =
      doubleRomanDominationNumber G + doubleRomanDominationNumber H := by
  apply le_antisymm
  · obtain ⟨fG, hfG, hEqG⟩ := exists_isMinDRDFunction G
    obtain ⟨fH, hfH, hEqH⟩ := exists_isMinDRDFunction H
    exact (doubleRomanDominationNumber_le_of_isDoubleRomanDominating
      ((isDoubleRomanDominating_sum_elim_iff fG fH).mpr ⟨hfG, hfH⟩)).trans_eq
      ((drdWeight_sumElim fG fH).trans (by rw [hEqG, hEqH]))
  · rw [le_doubleRomanDominationNumber_iff]; intro f hf
    have heq : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by ext (v | w) <;> rfl
    rw [← heq] at hf ⊢
    obtain ⟨hfG, hfH⟩ := (isDoubleRomanDominating_sum_elim_iff _ _).mp hf
    rw [drdWeight_sumElim]
    exact Nat.add_le_add (doubleRomanDominationNumber_le_of_isDoubleRomanDominating hfG)
      (doubleRomanDominationNumber_le_of_isDoubleRomanDominating hfH)

/-- Additivity of the restrained double Roman domination number across disjoint sums:
$\gamma_{rdR}(G \oplus H) = \gamma_{rdR}(G) + \gamma_{rdR}(H)$. -/
theorem restrainedDoubleRomanDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    restrainedDoubleRomanDominationNumber (G ⊕g H) =
      restrainedDoubleRomanDominationNumber G + restrainedDoubleRomanDominationNumber H := by
  apply le_antisymm
  · obtain ⟨fG, hfG, hEqG⟩ := exists_isMinRDRDFunction G
    obtain ⟨fH, hfH, hEqH⟩ := exists_isMinRDRDFunction H
    exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
      ((isRestrainedDoubleRomanDominating_sum_elim_iff fG fH).mpr ⟨hfG, hfH⟩)).trans_eq
      ((drdWeight_sumElim fG fH).trans (by rw [hEqG, hEqH]))
  · rw [le_restrainedDoubleRomanDominationNumber_iff]; intro f hf
    have heq : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by ext (v | w) <;> rfl
    rw [← heq] at hf ⊢
    obtain ⟨hfG, hfH⟩ := (isRestrainedDoubleRomanDominating_sum_elim_iff _ _).mp hf
    rw [drdWeight_sumElim]
    exact Nat.add_le_add
      (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hfG)
      (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hfH)

/-- Under any DRD-function `f`, $\{v \mid 2 \le f(v)\} = V_2 \cup V_3$ dominates `G`. -/
theorem IsDoubleRomanDominating.isDominatingSet_two_le {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDoubleRomanDominating G f) : G.IsDominatingSet {v : V | 2 ≤ f v} := by
  intro v hv; simp only [Set.mem_ofPred_eq, not_le] at hv
  rcases (by omega : f v = 0 ∨ f v = 1) with hv0 | hv1
  · rcases hf.zero_dom hv0 with ⟨u₁, _, _, ha₁, _, hu₁, _⟩ | ⟨u, ha, hu⟩
    · exact ⟨u₁, by simp [hu₁], ha₁⟩
    · exact ⟨u, by simp [hu], ha⟩
  · obtain ⟨u, ha, hu⟩ := hf.one_dom hv1; exact ⟨u, hu, ha⟩

/-- Fundamental comparison $2\gamma(G) \le \gamma_{dR}(G)$ on any finite graph `G`. -/
theorem two_mul_dominationNumber_le_doubleRomanDominationNumber [Fintype V] (G : SimpleGraph V) :
    2 * G.dominationNumber ≤ doubleRomanDominationNumber G := by
  classical
  obtain ⟨f, hf, hEq⟩ := exists_isMinDRDFunction G
  let D : Finset V := drdLayer f 2 ∪ drdLayer f 3
  have hcoe : (D : Set V) = {v : V | 2 ≤ f v} := by
    ext v; simp only [D, Finset.coe_union, Finset.mem_coe, Set.mem_union, mem_drdLayer,
      Set.mem_ofPred_eq]; have := hf.le_three v; omega
  have hle := G.dominationNumber_le_of_isDominatingSet (hcoe ▸ hf.isDominatingSet_two_le)
  have hcardD : D.card = (drdLayer f 2).card + (drdLayer f 3).card :=
    Finset.card_union_of_disjoint (disjoint_drdLayer f (by decide))
  have hw := drdWeight_eq_card_layers hf.le_three; omega

/-- Every RDRD-function is a DRD-function, so $\gamma_{dR}(G) \le \gamma_{rdR}(G)$. -/
theorem doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    doubleRomanDominationNumber G ≤ restrainedDoubleRomanDominationNumber G :=
  let ⟨_, hf, hEq⟩ := exists_isMinRDRDFunction G
  hEq ▸ doubleRomanDominationNumber_le_of_isDoubleRomanDominating hf.isDoubleRomanDominating

/-- Corollary comparison $2\gamma(G) \le \gamma_{rdR}(G)$ on any finite graph `G`. -/
theorem two_mul_dominationNumber_le_restrainedDoubleRomanDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    2 * G.dominationNumber ≤ restrainedDoubleRomanDominationNumber G :=
  (two_mul_dominationNumber_le_doubleRomanDominationNumber G).trans
    (doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber G)

/-- Under any RDRD-function `f`, $\{v \mid 1 \le f(v)\}$ is a restrained dominating set of `G`. -/
theorem IsRestrainedDoubleRomanDominating.isRestrainedDominatingSet_one_le {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsRestrainedDoubleRomanDominating G f) :
    G.IsRestrainedDominatingSet {v : V | 1 ≤ f v} := by
  refine ⟨hf.1.isDominatingSet_two_le.mono fun u hu ↦ by
    simp only [Set.mem_ofPred_eq] at hu ⊢; omega, fun v hv ↦ ?_⟩
  have hv0 : f v = 0 := by change ¬ 1 ≤ f v at hv; omega
  obtain ⟨u, ha, hu⟩ := hf.zero_adj_zero hv0; exact ⟨u, by simp [hu], ha⟩

/-- Comparison $\gamma_r(G) \le \gamma_{rdR}(G)$ on any finite graph `G`. -/
theorem restrainedDominationNumber_le_restrainedDoubleRomanDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    G.restrainedDominationNumber ≤ restrainedDoubleRomanDominationNumber G := by
  classical
  obtain ⟨f, hf, hEq⟩ := exists_isMinRDRDFunction G
  let D : Finset V := Finset.univ.filter fun v ↦ 1 ≤ f v
  have hcoe : (D : Set V) = {v : V | 1 ≤ f v} := by ext v; simp [D]
  have hle := G.restrainedDominationNumber_le_of_isRestrainedDominatingSet
    (hcoe ▸ hf.isRestrainedDominatingSet_one_le)
  have hDle : D.card ≤ drdWeight f := by
    calc D.card = ∑ _v ∈ D, 1 := by simp
      _ ≤ ∑ v ∈ D, f v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ ≤ drdWeight f := Finset.sum_le_sum_of_subset (Finset.subset_univ D)
  exact hle.trans (hDle.trans_eq hEq)

end Structural

/-! ### 3. Connectivity Upper Bound and Volkmann's Maximum-Degree Lower Bound -/

section Bounds

variable {V : Type*}

private lemma exists_two_le_degree_of_connected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ c : V, 2 ≤ G.degree c := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn x y
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ w _ hadj _ =>
    have hlt : ({x, w} : Finset V).card < (Finset.univ : Finset V).card := by
      have hc1 := Finset.card_insert_le x {w}
      rw [Finset.card_singleton] at hc1; rw [Finset.card_univ]; omega
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨q⟩ := hconn x z
    obtain ⟨d, -, hd1, hd2⟩ := q.exists_boundary_dart ({x, w} : Set V) (by simp) (by simpa using hz)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd1 hd2
    rcases hd1 with hdx | hdw
    · exact ⟨x, Finset.one_lt_card.mpr ⟨w, (G.mem_neighborFinset x w).mpr hadj,
        d.snd, (G.mem_neighborFinset x d.snd).mpr (hdx ▸ d.adj), fun hEq ↦ hd2.2 hEq.symm⟩⟩
    · exact ⟨w, Finset.one_lt_card.mpr ⟨x, (G.mem_neighborFinset w x).mpr hadj.symm,
        d.snd, (G.mem_neighborFinset w d.snd).mpr (hdw ▸ d.adj), fun hEq ↦ hd2.1 hEq.symm⟩⟩

/-- For any connected graph `G` of order $n \ge 3$, $\gamma_{rdR}(G) \le 2n - 2$. -/
theorem restrainedDoubleRomanDominationNumber_le_two_mul_card_sub_two [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    restrainedDoubleRomanDominationNumber G ≤ 2 * Fintype.card V - 2 := by
  classical
  obtain ⟨c, hc⟩ := exists_two_le_degree_of_connected hconn hcard
  let f : V → ℕ := fun v ↦ if G.Adj c v then 1 else 2
  have hf : IsRestrainedDoubleRomanDominating G f := by
    refine ⟨⟨fun v ↦ by dsimp [f]; split_ifs <;> decide,
      fun v hv ↦ by dsimp [f] at hv; split_ifs at hv,
      fun v hv ↦ ?_⟩, fun v hv ↦ by dsimp [f] at hv; split_ifs at hv⟩
    by_cases hadj : G.Adj c v
    · exact ⟨c, hadj.symm, by simp [f]⟩
    · simp [f, hadj] at hv
  have hlt : G.degree c < Fintype.card V := G.degree_lt_card_verts c
  have hw : drdWeight f = 2 * Fintype.card V - G.degree c := by
    have hsplit := (Finset.sum_add_sum_compl (G.neighborFinset c) f).symm
    have hs1 : ∑ v ∈ G.neighborFinset c, f v = G.degree c := by
      have hc1 : ∑ v ∈ G.neighborFinset c, f v = ∑ _v ∈ G.neighborFinset c, 1 :=
        Finset.sum_congr rfl fun v hv ↦ by have := (G.mem_neighborFinset c v).mp hv; simp [f, this]
      rw [hc1, Finset.sum_const, smul_eq_mul, Nat.mul_one,
        SimpleGraph.card_neighborFinset_eq_degree]
    have hs2 : ∑ v ∈ (G.neighborFinset c)ᶜ, f v = 2 * (Fintype.card V - G.degree c) := by
      have hc2 : ∑ v ∈ (G.neighborFinset c)ᶜ, f v = ∑ _v ∈ (G.neighborFinset c)ᶜ, 2 :=
        Finset.sum_congr rfl fun v hv ↦ by
          rw [Finset.mem_compl, G.mem_neighborFinset] at hv; simp [f, hv]
      rw [hc2, Finset.sum_const, smul_eq_mul, Finset.card_compl,
        SimpleGraph.card_neighborFinset_eq_degree, Nat.mul_comm]
    rw [drdWeight, hsplit, hs1, hs2]; omega
  exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf).trans
    (by omega)

private lemma sum_card_neighborFinset_inter_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, (G.neighborFinset x ∩ B).card = ∑ y ∈ B, (G.neighborFinset y ∩ A).card := by
  have hflt : ∀ (u : V) (S : Finset V), G.neighborFinset u ∩ S = S.filter (G.Adj u) :=
    fun u S ↦ by ext w; simp [and_comm]
  simp_rw [hflt, Finset.card_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by simp [G.adj_comm]

private lemma sum_card_neighborFinset_inter_le_maxDegree_mul_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, (G.neighborFinset x ∩ B).card ≤ G.maxDegree * B.card := by
  rw [sum_card_neighborFinset_inter_eq]
  calc ∑ y ∈ B, (G.neighborFinset y ∩ A).card
      ≤ ∑ y ∈ B, (G.neighborFinset y).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card Finset.inter_subset_left
    _ = ∑ y ∈ B, G.degree y := by simp [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ ∑ _y ∈ B, G.maxDegree := Finset.sum_le_sum fun y _ ↦ G.degree_le_maxDegree y
    _ = G.maxDegree * B.card := by simp [Nat.mul_comm]

/-- Volkmann's maximum-degree bound in multiplicative form: for any finite graph `G` with
$\Delta(G) \ge 1$, $3|V| \le (\Delta(G) + 1)\,\gamma_{dR}(G)$. -/
theorem three_mul_card_le_maxDegree_add_one_mul_doubleRomanDominationNumber [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    3 * Fintype.card V ≤ (G.maxDegree + 1) * doubleRomanDominationNumber G := by
  classical
  obtain ⟨f, hf, hEq⟩ := exists_isMinDRDFunction G; rw [← hEq]
  by_cases hΔ1 : G.maxDegree = 1
  · rw [hΔ1]
    have hpt : ∀ v : V, 3 ≤ (2 - G.degree v) * f v + ∑ u ∈ G.neighborFinset v, f u := by
      intro v
      have hdeg_le : G.degree v ≤ 1 := (G.degree_le_maxDegree v).trans_eq hΔ1
      rcases Nat.eq_zero_or_pos (G.degree v) with hdeg0 | hdeg_pos
      · have hiso : G.IsIsolated v := (G.degree_eq_zero v).mp hdeg0
        have := hf.two_le_of_isIsolated hiso
        rw [hdeg0, hiso.neighborFinset_eq_empty, Finset.sum_empty]; omega
      · have hdeg1 : G.degree v = 1 := by omega
        rw [hdeg1]
        by_cases hfv1 : f v ≤ 1
        · have h3 := hf.three_le_sum_closedNeighborFinset hfv1
          rw [Finset.sum_insert (G.notMem_neighborFinset_self v)] at h3; omega
        · obtain ⟨u, hadj, _⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hdeg1
          have hle_sum : f u ≤ ∑ w ∈ G.neighborFinset v, f w :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ((G.mem_neighborFinset v u).mpr hadj)
          by_cases hfu0 : f u = 0
          · have hdegu1 : G.degree u = 1 := by
              have := (G.degree_le_maxDegree u).trans_eq hΔ1
              have := hadj.symm.degree_pos_left; omega
            obtain ⟨w, _, hwuniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hdegu1
            rcases hf.zero_dom hfu0 with ⟨u₁, u₂, hne, ha₁, ha₂, _⟩ | ⟨z, haz, hfz⟩
            · exact absurd ((hwuniq u₁ ha₁).trans (hwuniq u₂ ha₂).symm) hne
            · rw [(hwuniq z haz).trans (hwuniq v hadj.symm).symm] at hfz; omega
          · omega
    have hsum_nbhd : ∑ v : V, ∑ u ∈ G.neighborFinset v, f u = ∑ u : V, G.degree u * f u := by
      simp_rw [show ∀ v : V, ∑ u ∈ G.neighborFinset v, f u = ∑ u : V, if G.Adj v u then f u else 0
        from fun v ↦ by rw [← Finset.sum_filter, G.neighborFinset_eq_filter]]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsym : (∑ v : V, if G.Adj v u then f u else 0) = ∑ v ∈ G.neighborFinset u, f u := by
        rw [G.neighborFinset_eq_filter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [G.adj_comm]
      rw [hsym, Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    have htot := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) ↦ hpt v
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm _ 3, Finset.sum_add_distrib,
      hsum_nbhd, ← Finset.sum_add_distrib] at htot
    have hpoint_eq : ∑ u : V, ((2 - G.degree u) * f u + G.degree u * f u) = 2 * drdWeight f := by
      rw [drdWeight, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      have := (G.degree_le_maxDegree u).trans_eq hΔ1
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [hpoint_eq] at htot; simpa using htot
  · have hΔ2 : 2 ≤ G.maxDegree := by omega
    have hV0_pt : ∀ x ∈ drdLayer f 0, 2 ≤ (G.neighborFinset x ∩ drdLayer f 2).card +
        2 * (G.neighborFinset x ∩ drdLayer f 3).card := by
      intro x hx
      rcases hf.zero_dom ((mem_drdLayer f 0 x).mp hx) with
        ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, ha, hu⟩
      · have := Finset.one_lt_card.mpr
          ⟨u₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u₁).mpr ha₁,
              (mem_drdLayer f 2 u₁).mpr hu₁⟩,
           u₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u₂).mpr ha₂,
              (mem_drdLayer f 2 u₂).mpr hu₂⟩, hne⟩
        omega
      · have := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset x u).mpr ha, (mem_drdLayer f 3 u).mpr hu⟩⟩
        omega
    have hV0_sum := Finset.sum_le_sum hV0_pt
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm _ 2, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hV0_sum
    have hb2 := sum_card_neighborFinset_inter_le_maxDegree_mul_card G (drdLayer f 0) (drdLayer f 2)
    have hb3 := sum_card_neighborFinset_inter_le_maxDegree_mul_card G (drdLayer f 0) (drdLayer f 3)
    have h2V0 : 2 * (drdLayer f 0).card ≤
        G.maxDegree * (drdLayer f 2).card + 2 * (G.maxDegree * (drdLayer f 3).card) := by omega
    have hc := card_drdLayer_sum hf.le_three
    have hw := drdWeight_eq_card_layers hf.le_three; nlinarith

/-- Volkmann's maximum-degree lower bound: for any finite graph `G` with $\Delta(G) \ge 1$,
$\lceil 3|V| / (\Delta(G) + 1) \rceil \le \gamma_{dR}(G)$. -/
theorem ceil_three_mul_card_div_maxDegree_add_one_le_doubleRomanDominationNumber [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    ⌈(3 * Fintype.card V : ℚ) / (G.maxDegree + 1 : ℚ)⌉₊ ≤ doubleRomanDominationNumber G := by
  have hmul := three_mul_card_le_maxDegree_add_one_mul_doubleRomanDominationNumber G hΔ
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  have hq : ((3 * Fintype.card V : ℕ) : ℚ) ≤
      (((G.maxDegree + 1) * doubleRomanDominationNumber G : ℕ) : ℚ) := by exact_mod_cast hmul
  push_cast at hq; linarith

end Bounds

/-! ### 4. Exact Values on Edgeless, Complete, Path, and Cycle Graphs -/

section ExactValues

variable {V : Type*}

/-- On the edgeless graph `⊥`, $\gamma_{dR}(\bot) = 2|V|$. -/
@[simp]
theorem doubleRomanDominationNumber_bot [Fintype V] :
    doubleRomanDominationNumber (⊥ : SimpleGraph V) = 2 * Fintype.card V := by
  apply le_antisymm (doubleRomanDominationNumber_le_two_mul_card _)
  rw [le_doubleRomanDominationNumber_iff]; intro f hf
  calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [Nat.mul_comm]
    _ ≤ drdWeight f :=
        Finset.sum_le_sum fun v _ ↦ hf.two_le_of_isIsolated SimpleGraph.IsIsolated.bot

/-- On the edgeless graph `⊥`, $\gamma_{rdR}(\bot) = 2|V|$. -/
@[simp]
theorem restrainedDoubleRomanDominationNumber_bot [Fintype V] :
    restrainedDoubleRomanDominationNumber (⊥ : SimpleGraph V) = 2 * Fintype.card V :=
  le_antisymm (restrainedDoubleRomanDominationNumber_le_two_mul_card _)
    ((doubleRomanDominationNumber_bot (V := V)).symm.trans_le
      (doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber _))

/-- On any subsingleton vertex type (`|V| ≤ 1`), $\gamma_{dR}(G) = 2|V|$. -/
theorem doubleRomanDominationNumber_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : doubleRomanDominationNumber G = 2 * Fintype.card V := by
  rw [Subsingleton.elim G ⊥, doubleRomanDominationNumber_bot]

/-- On any subsingleton vertex type (`|V| ≤ 1`), $\gamma_{rdR}(G) = 2|V|$. -/
theorem restrainedDoubleRomanDominationNumber_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : restrainedDoubleRomanDominationNumber G = 2 * Fintype.card V := by
  rw [Subsingleton.elim G ⊥, restrainedDoubleRomanDominationNumber_bot]

private lemma restrainedDoubleRomanDominationNumber_top_le_three [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    restrainedDoubleRomanDominationNumber (⊤ : SimpleGraph V) ≤ 3 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases h2 : Fintype.card V = 2
  · obtain ⟨u, w, huw⟩ := exists_pair_ne V
    let f : V → ℕ := fun v ↦ if v = u then 2 else 1
    have hf : IsRestrainedDoubleRomanDominating (⊤ : SimpleGraph V) f := by
      refine ⟨⟨fun v ↦ by dsimp [f]; split_ifs <;> decide,
        fun v hv ↦ by dsimp [f] at hv; split_ifs at hv, fun v hv ↦ ?_⟩,
        fun v hv ↦ by dsimp [f] at hv; split_ifs at hv⟩
      by_cases hvu : v = u
      · simp [f, hvu] at hv
      · exact ⟨u, by simp [hvu], by simp [f]⟩
    have huniv : (Finset.univ : Finset V) = {u, w} := (Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by rw [Finset.card_univ, h2, Finset.card_pair huw])).symm
    have hle := restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf
    exact hle.trans_eq (by rw [drdWeight, huniv, Finset.sum_pair huw]; simp [f, huw.symm])
  · obtain ⟨u, _, _⟩ := exists_pair_ne V
    let f : V → ℕ := fun v ↦ if v = u then 3 else 0
    have hf : IsRestrainedDoubleRomanDominating (⊤ : SimpleGraph V) f := by
      refine ⟨⟨fun v ↦ by dsimp [f]; split_ifs <;> decide, fun v hv ↦ ?_,
        fun v hv ↦ by dsimp [f] at hv; split_ifs at hv; omega⟩, fun v hv ↦ ?_⟩
      · by_cases hvu : v = u
        · simp [f, hvu] at hv
        · exact Or.inr ⟨u, by simp [hvu], by simp [f]⟩
      · by_cases hvu : v = u
        · simp [f, hvu] at hv
        · have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
            have hc1 := Finset.card_insert_le u {v}
            rw [Finset.card_singleton] at hc1; rw [Finset.card_univ]; omega
          obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          exact ⟨z, by simp [Ne.symm hz.2], by simp [f, hz.1]⟩
    have hle := restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf
    exact hle.trans_eq (by simp [drdWeight, f])

/-- For `2 ≤ Fintype.card V`, the complete graph has $\gamma_{dR}(K_n) = 3$. -/
theorem doubleRomanDominationNumber_top_of_two_le_card [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    doubleRomanDominationNumber (⊤ : SimpleGraph V) = 3 := by
  classical
  refine le_antisymm ((doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber _).trans
    (restrainedDoubleRomanDominationNumber_top_le_three hcard)) ?_
  rw [le_doubleRomanDominationNumber_iff]; intro f hf
  by_cases hall : ∀ v : V, 2 ≤ f v
  · have hsum : 2 * Fintype.card V ≤ drdWeight f := by
      calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [Nat.mul_comm]
        _ ≤ drdWeight f := Finset.sum_le_sum fun v _ ↦ hall v
    omega
  · push Not at hall; obtain ⟨v, hv⟩ := hall
    exact (hf.three_le_sum_closedNeighborFinset (Nat.le_of_lt_succ hv)).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

/-- For `2 ≤ Fintype.card V`, the complete graph has $\gamma_{rdR}(K_n) = 3$. -/
theorem restrainedDoubleRomanDominationNumber_top_of_two_le_card [Fintype V]
    (hcard : 2 ≤ Fintype.card V) : restrainedDoubleRomanDominationNumber (⊤ : SimpleGraph V) = 3 :=
  le_antisymm (restrainedDoubleRomanDominationNumber_top_le_three hcard)
    ((doubleRomanDominationNumber_top_of_two_le_card hcard).symm.trans_le
      (doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber _))

/-- Exact value $\gamma_{dR}(P_0) = 0$ on the empty path graph. -/
theorem doubleRomanDominationNumber_pathGraph_zero :
    doubleRomanDominationNumber (SimpleGraph.pathGraph 0) = 0 := by simp

/-- Exact value $\gamma_{rdR}(P_0) = 0$ on the empty path graph. -/
theorem restrainedDoubleRomanDominationNumber_pathGraph_zero :
    restrainedDoubleRomanDominationNumber (SimpleGraph.pathGraph 0) = 0 := by simp

/-- Exact value $\gamma_{dR}(P_1) = 2$ on the `1`-vertex path graph. -/
@[simp] theorem doubleRomanDominationNumber_pathGraph_one :
    doubleRomanDominationNumber (SimpleGraph.pathGraph 1) = 2 := by
  simp [doubleRomanDominationNumber_of_subsingleton]

/-- Exact value $\gamma_{rdR}(P_1) = 2$ on the `1`-vertex path graph. -/
@[simp] theorem restrainedDoubleRomanDominationNumber_pathGraph_one :
    restrainedDoubleRomanDominationNumber (SimpleGraph.pathGraph 1) = 2 := by
  simp [restrainedDoubleRomanDominationNumber_of_subsingleton]

/-- Exact value $\gamma_{dR}(P_2) = 3$ on the `2`-vertex path graph. -/
@[simp] theorem doubleRomanDominationNumber_pathGraph_two :
    doubleRomanDominationNumber (SimpleGraph.pathGraph 2) = 3 :=
  SimpleGraph.pathGraph_two_eq_top ▸ doubleRomanDominationNumber_top_of_two_le_card (by simp)

/-- Exact value $\gamma_{rdR}(P_2) = 3$ on the `2`-vertex path graph. -/
@[simp] theorem restrainedDoubleRomanDominationNumber_pathGraph_two :
    restrainedDoubleRomanDominationNumber (SimpleGraph.pathGraph 2) = 3 :=
  SimpleGraph.pathGraph_two_eq_top ▸
    restrainedDoubleRomanDominationNumber_top_of_two_le_card (by simp)

/-- Exact value $\gamma_{rdR}(P_3) = 4$ on the `3`-vertex path graph. -/
@[simp]
theorem restrainedDoubleRomanDominationNumber_pathGraph_three :
    restrainedDoubleRomanDominationNumber (SimpleGraph.pathGraph 3) = 4 := by
  apply le_antisymm
  · let f : Fin 3 → ℕ := ![1, 2, 1]
    have hf : IsRestrainedDoubleRomanDominating (SimpleGraph.pathGraph 3) f := by
      refine ⟨⟨fun v ↦ by fin_cases v <;> decide,
        fun v hv ↦ by fin_cases v <;> simp [f] at hv, fun v hv ↦ ⟨1, ?_, by decide⟩⟩,
        fun v hv ↦ by fin_cases v <;> simp [f] at hv⟩
      fin_cases v <;> simp [f, SimpleGraph.pathGraph_adj] at hv ⊢
    exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf).trans
      (by decide)
  · rw [le_restrainedDoubleRomanDominationNumber_iff]; intro f hf
    let v0 : Fin 3 := ⟨0, by decide⟩
    let v1 : Fin 3 := ⟨1, by decide⟩
    let v2 : Fin 3 := ⟨2, by decide⟩
    have hf0 : 1 ≤ f v0 := hf.one_le_of_degree_eq_one (by decide)
    have hf2 : 1 ≤ f v2 := hf.one_le_of_degree_eq_one (by decide)
    have hf1 : 1 ≤ f v1 := by
      by_contra hlt
      obtain ⟨u, hadj, hu⟩ := hf.zero_adj_zero (v := v1) (by omega)
      rw [SimpleGraph.pathGraph_adj] at hadj; dsimp [v1] at hadj
      have hu_lt : u.1 < 3 := u.2
      rcases (by omega : u.1 = 0 ∨ u.1 = 2) with hu0 | hu2
      · rw [show u = v0 from Fin.ext hu0] at hu; omega
      · rw [show u = v2 from Fin.ext hu2] at hu; omega
    have hw : drdWeight f = f v0 + f v1 + f v2 := by
      simp [drdWeight, Fin.sum_univ_three, v0, v1, v2]
    by_contra hlt4
    have hall1 : f v0 = 1 ∧ f v1 = 1 ∧ f v2 = 1 := by omega
    obtain ⟨u, hadj, hu⟩ := hf.one_dom hall1.1
    rw [SimpleGraph.pathGraph_adj] at hadj
    rw [show u = v1 from Fin.ext (by dsimp [v0, v1] at hadj ⊢; omega)] at hu; omega

private lemma sum_range_ite_mod_three (q : ℕ) :
    ∑ j ∈ Finset.range (3 * q), (if j % 3 = 0 then 3 else 0) = 3 * q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [show 3 * (q + 1) = 3 * q + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show (3 * q) % 3 = 0 by omega, show (3 * q + 1) % 3 = 1 by omega,
      show (3 * q + 2) % 3 = 2 by omega]
    simp

private lemma sum_range_ite_mod_three_add_one (q : ℕ) :
    ∑ j ∈ Finset.range (3 * q + 1), (if j % 3 = 0 then 3 else 0) = 3 * q + 3 := by
  rw [Finset.sum_range_succ, sum_range_ite_mod_three, show (3 * q) % 3 = 0 by omega]; simp

private lemma restrainedDoubleRomanDominationNumber_pathGraph_le (n : ℕ) (hn : 4 ≤ n) :
    restrainedDoubleRomanDominationNumber (SimpleGraph.pathGraph n) ≤ n + 2 := by
  have hadjL : ∀ (i : Fin n) (h : 1 ≤ i.1), (SimpleGraph.pathGraph n).Adj i ⟨i.1 - 1, by omega⟩ :=
    fun i h ↦ SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp; omega))
  have hadjR : ∀ (i : Fin n) (h : i.1 + 1 < n), (SimpleGraph.pathGraph n).Adj i ⟨i.1 + 1, h⟩ :=
    fun _ _ ↦ SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  rcases (by omega : n % 3 = 1 ∨ n % 3 = 2 ∨ n % 3 = 0) with hm1 | hm2 | hm0
  · let f : Fin n → ℕ := fun i ↦ if i.1 % 3 = 0 then 3 else 0
    have hf : IsRestrainedDoubleRomanDominating (SimpleGraph.pathGraph n) f := by
      refine ⟨⟨fun i ↦ by dsimp [f]; split_ifs <;> decide, fun i hi ↦ ?_,
        fun i hi ↦ by dsimp [f] at hi; split_ifs at hi; omega⟩, fun i hi ↦ ?_⟩
      · have h0 : i.1 % 3 ≠ 0 := fun h ↦ by simp [f, h] at hi
        rcases (by omega : i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hr1 | hr2
        · exact Or.inr ⟨_, hadjL i (by omega), by dsimp [f]; split_ifs <;> omega⟩
        · exact Or.inr ⟨_, hadjR i (by omega), by dsimp [f]; split_ifs <;> omega⟩
      · have h0 : i.1 % 3 ≠ 0 := fun h ↦ by simp [f, h] at hi
        rcases (by omega : i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hr1 | hr2
        · exact ⟨_, hadjR i (by omega), by dsimp [f]; split_ifs <;> omega⟩
        · exact ⟨_, hadjL i (by omega), by dsimp [f]; split_ifs <;> omega⟩
    have hw : drdWeight f = n + 2 := by
      rw [drdWeight, Fin.sum_univ_eq_sum_range (fun j ↦ if j % 3 = 0 then 3 else 0),
        show n = 3 * (n / 3) + 1 by omega, sum_range_ite_mod_three_add_one]
    exact
      (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf).trans_eq hw
  · let f : Fin n → ℕ := fun i ↦ if i.1 = n - 1 then 1 else if i.1 % 3 = 0 then 3 else 0
    have hf : IsRestrainedDoubleRomanDominating (SimpleGraph.pathGraph n) f := by
      refine ⟨⟨fun i ↦ by dsimp [f]; split_ifs <;> decide, fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
        fun i hi ↦ ?_⟩
      · have hlast : i.1 ≠ n - 1 := fun h ↦ by simp [f, h] at hi
        have h0 : i.1 % 3 ≠ 0 := fun h ↦ by simp [f, hlast, h] at hi
        rcases (by omega : i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hr1 | hr2
        · exact Or.inr ⟨_, hadjL i (by omega), by dsimp [f]; split_ifs <;> omega⟩
        · exact Or.inr ⟨_, hadjR i (by omega), by dsimp [f]; split_ifs <;> omega⟩
      · have hlast : i.1 = n - 1 := by by_contra h; dsimp [f] at hi; split_ifs at hi; omega
        exact ⟨_, hadjL i (by omega), by dsimp [f]; split_ifs <;> omega⟩
      · have hlast : i.1 ≠ n - 1 := fun h ↦ by simp [f, h] at hi
        have h0 : i.1 % 3 ≠ 0 := fun h ↦ by simp [f, hlast, h] at hi
        rcases (by omega : i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hr1 | hr2
        · exact ⟨_, hadjR i (by omega), by dsimp [f]; split_ifs <;> omega⟩
        · exact ⟨_, hadjL i (by omega), by dsimp [f]; split_ifs <;> omega⟩
    have hw : drdWeight f = n + 2 := by
      let g : ℕ → ℕ := fun j ↦ if j = n - 1 then 1 else if j % 3 = 0 then 3 else 0
      rw [drdWeight, Fin.sum_univ_eq_sum_range g]
      conv_lhs => rw [show n = (3 * (n / 3) + 1) + 1 by omega, Finset.sum_range_succ]
      have hcongr : ∑ x ∈ Finset.range (3 * (n / 3) + 1), g x =
          ∑ x ∈ Finset.range (3 * (n / 3) + 1), (if x % 3 = 0 then 3 else 0) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Finset.mem_range] at hx; dsimp [g]; split_ifs <;> omega
      have hlast_g : g (3 * (n / 3) + 1) = 1 := by dsimp [g]; split_ifs <;> omega
      rw [hcongr, sum_range_ite_mod_three_add_one, hlast_g]; omega
    exact
      (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf).trans_eq hw
  · let f : Fin n → ℕ :=
      fun i ↦ if i.1 = 0 then 1 else if i.1 = n - 1 then 1 else if i.1 % 3 = 1 then 3 else 0
    have hn6 : 6 ≤ n := by omega
    have hf : IsRestrainedDoubleRomanDominating (SimpleGraph.pathGraph n) f := by
      refine ⟨⟨fun i ↦ by dsimp [f]; split_ifs <;> decide, fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
        fun i hi ↦ ?_⟩
      · have hi0 : i.1 ≠ 0 := fun h ↦ by simp [f, h] at hi
        have hil : i.1 ≠ n - 1 := fun h ↦ by simp [f, h] at hi
        have h1 : i.1 % 3 ≠ 1 := fun h ↦ by simp [f, hi0, hil, h] at hi
        rcases (by omega : i.1 % 3 = 2 ∨ i.1 % 3 = 0) with hr2 | hr0
        · exact Or.inr ⟨_, hadjL i (by omega), by dsimp [f]; split_ifs <;> omega⟩
        · exact Or.inr ⟨_, hadjR i (by omega), by dsimp [f]; split_ifs <;> omega⟩
      · have hend : i.1 = 0 ∨ i.1 = n - 1 := by
          by_contra h; push Not at h; dsimp [f] at hi; split_ifs at hi <;> omega
        rcases hend with hi0 | hilast
        · exact ⟨_, hadjR i (by omega), by dsimp [f]; split_ifs <;> omega⟩
        · exact ⟨_, hadjL i (by omega), by dsimp [f]; split_ifs <;> omega⟩
      · have hi0 : i.1 ≠ 0 := fun h ↦ by simp [f, h] at hi
        have hil : i.1 ≠ n - 1 := fun h ↦ by simp [f, h] at hi
        have h1 : i.1 % 3 ≠ 1 := fun h ↦ by simp [f, hi0, hil, h] at hi
        rcases (by omega : i.1 % 3 = 2 ∨ i.1 % 3 = 0) with hr2 | hr0
        · exact ⟨_, hadjR i (by omega), by dsimp [f]; split_ifs <;> omega⟩
        · exact ⟨_, hadjL i (by omega), by dsimp [f]; split_ifs <;> omega⟩
    have hw : drdWeight f = n + 2 := by
      let g : ℕ → ℕ :=
        fun j ↦ if j = 0 then 1 else if j = n - 1 then 1 else if j % 3 = 1 then 3 else 0
      rw [drdWeight, Fin.sum_univ_eq_sum_range g]
      conv_lhs =>
        rw [show n = (3 * (n / 3 - 1) + 1) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ']
      have hmid : ∑ k ∈ Finset.range (3 * (n / 3 - 1) + 1), g (k + 1) =
          ∑ k ∈ Finset.range (3 * (n / 3 - 1) + 1), (if k % 3 = 0 then 3 else 0) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk; dsimp [g]; split_ifs <;> omega
      have hg0 : g 0 = 1 := rfl
      have hglast : g (3 * (n / 3 - 1) + 1 + 1) = 1 := by dsimp [g]; split_ifs <;> omega
      rw [hmid, sum_range_ite_mod_three_add_one, hg0, hglast]; omega
    exact
      (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf).trans_eq hw

private lemma card_le_three_mul_layers_of_closedNeighbor_le_three [Fintype V]
    {G : SimpleGraph V} {f : V → ℕ} (hf : IsDoubleRomanDominating G f)
    (hcn : ∀ v : V, by classical exact (G.closedNeighborFinset v).card ≤ 3) :
    Fintype.card V ≤ 3 * ((drdLayer f 2).card + (drdLayer f 3).card) := by
  classical
  let D : Finset V := drdLayer f 2 ∪ drdLayer f 3
  have hcoe : (D : Set V) = {v : V | 2 ≤ f v} := by
    ext v; simp only [D, Finset.coe_union, Finset.mem_coe, Set.mem_union, mem_drdLayer,
      Set.mem_ofPred_eq]; have := hf.le_three v; omega
  have huniv : G.finsetClosedNeighborFinset D = Finset.univ :=
    (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ D).mp
      (hcoe ▸ hf.isDominatingSet_two_le)
  rw [← Finset.card_union_of_disjoint (disjoint_drdLayer f (by decide) : Disjoint (drdLayer f 2) _)]
  calc Fintype.card V = (D.biUnion G.closedNeighborFinset).card := by
        rw [← Finset.card_univ, ← huniv,
          SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    _ ≤ ∑ v ∈ D, (G.closedNeighborFinset v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ D, 3 := Finset.sum_le_sum fun v _ ↦ hcn v
    _ = 3 * D.card := by simp [Nat.mul_comm]

private lemma card_closedNeighborFinset_pathGraph_le_three {n : ℕ} (v : Fin n) :
    ((SimpleGraph.pathGraph n).closedNeighborFinset v).card ≤ 3 := by
  have hn : 0 < n := v.pos
  have hsub : (SimpleGraph.pathGraph n).closedNeighborFinset v ⊆
      {v, ⟨v.1 - 1, by omega⟩, ⟨min (v.1 + 1) (n - 1), by omega⟩} := by
    intro u hu; rw [SimpleGraph.mem_closedNeighborFinset, SimpleGraph.pathGraph_adj] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hu with rfl | h1 | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
    · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))

private lemma pathGraph_zero_neighbors {n : ℕ} {f : Fin n → ℕ}
    (hf : IsRestrainedDoubleRomanDominating (SimpleGraph.pathGraph n) f) {i : Fin n}
    (hi : f i = 0) : ∃ u v : Fin n, u.1 + 1 = i.1 ∧ i.1 + 1 = v.1 ∧
      ((f u = 3 ∧ f v = 0) ∨ (f u = 0 ∧ f v = 3)) := by
  obtain ⟨u₀, hadj₀, hu₀⟩ := hf.zero_adj_zero hi
  rw [SimpleGraph.pathGraph_adj] at hadj₀
  have h1 : 1 ≤ i.1 := by
    by_contra h0
    rcases hf.zero_dom hi with ⟨u₁, u₂, hne, ha₁, ha₂, _⟩ | ⟨u, ha, hu⟩
    · rw [SimpleGraph.pathGraph_adj] at ha₁ ha₂; exact hne (Fin.ext (by omega))
    · rw [SimpleGraph.pathGraph_adj] at ha; rw [show u = u₀ from Fin.ext (by omega)] at hu; omega
  have h2 : i.1 + 1 < n := by
    by_contra hlast
    rcases hf.zero_dom hi with ⟨u₁, u₂, hne, ha₁, ha₂, _⟩ | ⟨u, ha, hu⟩
    · rw [SimpleGraph.pathGraph_adj] at ha₁ ha₂; exact hne (Fin.ext (by omega))
    · rw [SimpleGraph.pathGraph_adj] at ha; rw [show u = u₀ from Fin.ext (by omega)] at hu; omega
  let prev : Fin n := ⟨i.1 - 1, by omega⟩
  let next : Fin n := ⟨i.1 + 1, h2⟩
  refine ⟨prev, next, by dsimp [prev]; omega, rfl, ?_⟩
  have h_nb : ∀ w : Fin n, (SimpleGraph.pathGraph n).Adj i w → w = prev ∨ w = next := by
    intro w hw; rw [SimpleGraph.pathGraph_adj] at hw
    rcases hw with h | h
    · exact Or.inr (Fin.ext (by dsimp [next]; omega))
    · exact Or.inl (Fin.ext (by dsimp [prev]; omega))
  have hu₀_c : u₀ = prev ∨ u₀ = next := h_nb u₀ (SimpleGraph.pathGraph_adj.mpr hadj₀)
  rcases hf.zero_dom hi with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, ha, hu⟩
  · rcases h_nb u₁ ha₁ with e1 | e1 <;> rcases h_nb u₂ ha₂ with e2 | e2
    · exact absurd (e1.trans e2.symm) hne
    · rw [e1] at hu₁; rw [e2] at hu₂; rcases hu₀_c with e0 | e0 <;> (rw [e0] at hu₀; omega)
    · rw [e1] at hu₁; rw [e2] at hu₂; rcases hu₀_c with e0 | e0 <;> (rw [e0] at hu₀; omega)
    · exact absurd (e1.trans e2.symm) hne
  · rcases h_nb u ha with eu | eu <;> rcases hu₀_c with e0 | e0 <;>
      (rw [eu] at hu; rw [e0] at hu₀; omega)

/-- For every path graph $P_n$ on $n \ge 4$ vertices, $\gamma_{rdR}(P_n) = n + 2$. -/
theorem restrainedDoubleRomanDominationNumber_pathGraph (n : ℕ) (hn : 4 ≤ n) :
    restrainedDoubleRomanDominationNumber (SimpleGraph.pathGraph n) = n + 2 := by
  classical
  apply le_antisymm (restrainedDoubleRomanDominationNumber_pathGraph_le n hn)
  rw [le_restrainedDoubleRomanDominationNumber_iff]; intro f hf
  have hident := drdWeight_add_card_drdLayer_zero hf.le_three
  rw [Fintype.card_fin] at hident
  by_cases hV0 : (drdLayer f 0).Nonempty
  · let L : Finset (Fin n) := (drdLayer f 0).filter fun i ↦ ∃ j : Fin n, j.1 + 1 = i.1 ∧ f j = 3
    let R : Finset (Fin n) := (drdLayer f 0).filter fun i ↦ ∃ j : Fin n, i.1 + 1 = j.1 ∧ f j = 3
    have hLR_union : drdLayer f 0 = L ∪ R := by
      ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, mem_drdLayer]
      refine ⟨fun hi ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      obtain ⟨u, v, hu, hv, hcases⟩ := pathGraph_zero_neighbors hf hi
      rcases hcases with ⟨hu3, _⟩ | ⟨_, hv3⟩
      · exact Or.inl ⟨hi, u, hu, hu3⟩
      · exact Or.inr ⟨hi, v, hv, hv3⟩
    have hLR_disj : Disjoint L R := by
      refine Finset.disjoint_left.mpr fun i hiL hiR ↦ ?_
      simp only [L, R, Finset.mem_filter, mem_drdLayer] at hiL hiR
      obtain ⟨hi0, ⟨j₁, hj₁, hfj₁⟩⟩ := hiL; obtain ⟨_, ⟨j₂, hj₂, hfj₂⟩⟩ := hiR
      obtain ⟨u, v, hu, hv, hcases⟩ := pathGraph_zero_neighbors hf hi0
      rw [show j₁ = u from Fin.ext (by omega)] at hfj₁
      rw [show j₂ = v from Fin.ext (by omega)] at hfj₂
      rcases hcases with ⟨_, h0⟩ | ⟨h0, _⟩ <;> omega
    let shift : Fin n → Fin n := fun i ↦ ⟨min (i.1 + 1) (n - 1), by omega⟩
    have hshift_val : ∀ i ∈ drdLayer f 0, (shift i).1 = i.1 + 1 := by
      intro i hi
      obtain ⟨_, v, _, hv, _⟩ := pathGraph_zero_neighbors hf ((mem_drdLayer f 0 i).mp hi)
      have := v.2; dsimp [shift]; omega
    have hmaps : ∀ i ∈ L, shift i ∈ R := by
      intro i hiL
      have hsv := hshift_val i (Finset.mem_filter.mp hiL).1
      simp only [L, R, Finset.mem_filter, mem_drdLayer] at hiL ⊢
      obtain ⟨hi0, ⟨j₁, hj₁, hfj₁⟩⟩ := hiL
      obtain ⟨u, v, hu, hv, hcases⟩ := pathGraph_zero_neighbors hf hi0
      rw [show j₁ = u from Fin.ext (by omega)] at hfj₁
      rw [show shift i = v from Fin.ext (by omega)]
      have hfv0 : f v = 0 := by rcases hcases with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      obtain ⟨u', v', hu', hv', hcases'⟩ := pathGraph_zero_neighbors hf hfv0
      rw [show u' = i from Fin.ext (by omega)] at hcases'
      rcases hcases' with ⟨hp, _⟩ | ⟨_, hn3⟩
      · omega
      · exact ⟨hfv0, v', hv', hn3⟩
    have hbij : L.card = R.card := by
      refine Finset.card_bij (fun i _ ↦ shift i) hmaps (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
        (fun w hwR ↦ ?_)
      · have := hshift_val i₁ (Finset.mem_filter.mp hi₁).1
        have := hshift_val i₂ (Finset.mem_filter.mp hi₂).1
        have := congrArg Fin.val heq; exact Fin.ext (by omega)
      · simp only [L, R, Finset.mem_filter, mem_drdLayer] at hwR ⊢
        obtain ⟨hw0, ⟨j₂, hj₂, hfj₂⟩⟩ := hwR
        obtain ⟨u, v, hu, hv, hcases⟩ := pathGraph_zero_neighbors hf hw0
        rw [show j₂ = v from Fin.ext (by omega)] at hfj₂
        have hfu0 : f u = 0 := by rcases hcases with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
        obtain ⟨u', v', hu', hv', hcases'⟩ := pathGraph_zero_neighbors hf hfu0
        rw [show v' = w from Fin.ext (by omega)] at hcases'
        have hsu := hshift_val u ((mem_drdLayer f 0 u).mpr hfu0)
        refine ⟨u, ⟨hfu0, ?_⟩, Fin.ext (by omega)⟩
        rcases hcases' with ⟨hp3, _⟩ | ⟨_, hn3⟩
        · exact ⟨u', hu', hp3⟩
        · omega
    have hV0_card : (drdLayer f 0).card = 2 * L.card := by
      rw [hLR_union, Finset.card_union_of_disjoint hLR_disj, ← hbij]; omega
    have hLne : L.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hV0; omega)
    let leftOf : Fin n → Fin n := fun i ↦ ⟨i.1 - 1, by have := i.2; omega⟩
    have hleft_sub : L.image leftOf ⊆ drdLayer f 3 := by
      intro x hx; obtain ⟨i, hiL, rfl⟩ := Finset.mem_image.mp hx
      simp only [L, Finset.mem_filter, mem_drdLayer] at hiL ⊢
      obtain ⟨_, ⟨j, hj, hfj⟩⟩ := hiL
      rwa [show leftOf i = j from Fin.ext (by dsimp [leftOf]; omega)]
    have hleft_inj : Set.InjOn leftOf (L : Set (Fin n)) := by
      intro i₁ hi₁ i₂ hi₂ heq
      obtain ⟨_, ⟨j₁, hj₁, _⟩⟩ := Finset.mem_filter.mp hi₁
      obtain ⟨_, ⟨j₂, hj₂, _⟩⟩ := Finset.mem_filter.mp hi₂
      have := congrArg Fin.val heq; dsimp [leftOf] at this; exact Fin.ext (by omega)
    let m : Fin n := L.max' hLne
    have hmL : m ∈ L := Finset.max'_mem L hLne
    have hsmR : shift m ∈ R := hmaps m hmL
    have hm_shift := hshift_val m (Finset.mem_filter.mp hmL).1
    simp only [R, Finset.mem_filter, mem_drdLayer] at hsmR
    obtain ⟨_, ⟨z, hz, hfz⟩⟩ := hsmR
    have hz_notMem : z ∉ L.image leftOf := by
      intro hmem; obtain ⟨i, hiL, hiz⟩ := Finset.mem_image.mp hmem
      have him : i.1 ≤ m.1 := Finset.le_max' L i hiL
      have := congrArg Fin.val hiz; dsimp [leftOf] at this; omega
    have hV3_card : L.card + 1 ≤ (drdLayer f 3).card := by
      calc L.card + 1 = (L.image leftOf).card + 1 := by rw [Finset.card_image_of_injOn hleft_inj]
        _ = (insert z (L.image leftOf)).card := (Finset.card_insert_of_notMem hz_notMem).symm
        _ ≤ (drdLayer f 3).card :=
            Finset.card_le_card (Finset.insert_subset ((mem_drdLayer f 3 z).mpr hfz) hleft_sub)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hV0
    have hV0_card : (drdLayer f 0).card = 0 := by simp [hV0]
    have hn_le := card_le_three_mul_layers_of_closedNeighbor_le_three hf.1 fun v ↦ by
      convert card_closedNeighborFinset_pathGraph_le_three v
    rw [Fintype.card_fin] at hn_le; omega

private lemma cycleGraph_zero_neighbors {m : ℕ} {f : Fin (m + 3) → ℕ}
    (hf : IsRestrainedDoubleRomanDominating (SimpleGraph.cycleGraph (m + 3)) f)
    {v : Fin (m + 3)} (hv : f v = 0) :
    (f (v - 1) = 3 ∧ f (v + 1) = 0) ∨ (f (v - 1) = 0 ∧ f (v + 1) = 3) := by
  have hnb : ∀ u, (SimpleGraph.cycleGraph (m + 3)).Adj v u → u = v - 1 ∨ u = v + 1 := fun u hu ↦ by
    rwa [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
  obtain ⟨u₀, ha₀, hu₀⟩ := hf.zero_adj_zero hv
  rcases hf.zero_dom hv with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, ha, hu⟩
  · rcases hnb u₁ ha₁ with rfl | rfl <;> rcases hnb u₂ ha₂ with rfl | rfl
    · exact absurd rfl hne
    · rcases hnb u₀ ha₀ with rfl | rfl <;> omega
    · rcases hnb u₀ ha₀ with rfl | rfl <;> omega
    · exact absurd rfl hne
  · rcases hnb u ha with rfl | rfl <;> rcases hnb u₀ ha₀ with rfl | rfl <;> omega

/-- For every cycle graph $C_n$ on $n \ge 3$ vertices, $\gamma_{rdR}(C_n) = n$ when
$n \equiv 0 \pmod{3}$ and $\gamma_{rdR}(C_n) = n + 2$ otherwise. -/
theorem restrainedDoubleRomanDominationNumber_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    restrainedDoubleRomanDominationNumber (SimpleGraph.cycleGraph n) =
      if n % 3 = 0 then n else n + 2 := by
  classical
  have hub : restrainedDoubleRomanDominationNumber (SimpleGraph.cycleGraph n) ≤
      if n % 3 = 0 then n else n + 2 := by
    split_ifs with hmod
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      let f : Fin (m + 3) → ℕ := fun i ↦ if i.1 % 3 = 0 then 3 else 0
      have hdvd : 3 ∣ m + 3 := Nat.dvd_of_mod_eq_zero hmod
      have hsucc_mod : ∀ a : Fin (m + 3), (a + 1).1 % 3 = (a.1 + 1) % 3 := fun a ↦ by
        rw [Fin.val_add, Fin.val_one, Nat.mod_mod_of_dvd _ hdvd]
      have hadj_prev : ∀ i : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).Adj i (i - 1) := by
        intro i; rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet]; simp
      have hadj_next : ∀ i : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).Adj i (i + 1) := by
        intro i; rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet]; simp
      have hf : IsRestrainedDoubleRomanDominating (SimpleGraph.cycleGraph (m + 3)) f := by
        refine ⟨⟨fun i ↦ by dsimp [f]; split_ifs <;> decide, fun i hi ↦ ?_,
          fun i hi ↦ by dsimp [f] at hi; split_ifs at hi; omega⟩, fun i hi ↦ ?_⟩
        · have h0 : i.1 % 3 ≠ 0 := fun h ↦ by simp [f, h] at hi
          have hprev := hsucc_mod (i - 1); rw [sub_add_cancel] at hprev
          have hnext := hsucc_mod i
          rcases (by omega : i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hr1 | hr2
          · exact Or.inr ⟨i - 1, hadj_prev i, by dsimp [f]; split_ifs <;> omega⟩
          · exact Or.inr ⟨i + 1, hadj_next i, by dsimp [f]; split_ifs <;> omega⟩
        · have h0 : i.1 % 3 ≠ 0 := fun h ↦ by simp [f, h] at hi
          have hprev := hsucc_mod (i - 1); rw [sub_add_cancel] at hprev
          have hnext := hsucc_mod i
          rcases (by omega : i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hr1 | hr2
          · exact ⟨i + 1, hadj_next i, by dsimp [f]; split_ifs <;> omega⟩
          · exact ⟨i - 1, hadj_prev i, by dsimp [f]; split_ifs <;> omega⟩
      have hw : drdWeight f = m + 3 := by
        have hm_eq : m + 3 = 3 * ((m + 3) / 3) := by omega
        rw [drdWeight, Fin.sum_univ_eq_sum_range (fun j ↦ if j % 3 = 0 then 3 else 0),
          hm_eq, sum_range_ite_mod_three]
      exact
        (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf).trans_eq
          hw
    · have hle := restrainedDoubleRomanDominationNumber_anti
        (SimpleGraph.pathGraph_le_cycleGraph (n := n))
      exact hle.trans_eq (restrainedDoubleRomanDominationNumber_pathGraph n (by omega))
  apply le_antisymm hub
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [le_restrainedDoubleRomanDominationNumber_iff]; intro f hf
  let G := SimpleGraph.cycleGraph (m + 3)
  have hadj_prev : ∀ v : Fin (m + 3), G.Adj v (v - 1) := by
    intro v; rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet]; simp
  have hadj_next : ∀ v : Fin (m + 3), G.Adj v (v + 1) := by
    intro v; rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet]; simp
  have hident := drdWeight_add_card_drdLayer_zero hf.le_three
  rw [Fintype.card_fin] at hident
  let L : Finset (Fin (m + 3)) := (drdLayer f 0).filter fun v ↦ f (v + 1) = 0
  let R : Finset (Fin (m + 3)) := (drdLayer f 0).filter fun v ↦ f (v + 1) = 3
  have hLR_union : drdLayer f 0 = L ∪ R := by
    ext v; simp only [L, R, Finset.mem_union, Finset.mem_filter, mem_drdLayer]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases cycleGraph_zero_neighbors hf hv with ⟨_, h0⟩ | ⟨_, h3⟩
    · exact Or.inl ⟨hv, h0⟩
    · exact Or.inr ⟨hv, h3⟩
  have hLR_disj : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun v hvL hvR ↦ ?_
    simp only [L, R, Finset.mem_filter] at hvL hvR; omega
  have hbij : L.card = R.card := by
    refine Finset.card_bij (fun v _ ↦ v + 1) (fun v hvL ↦ ?_)
      (fun _ _ _ _ heq ↦ add_right_cancel heq) (fun w hwR ↦ ?_)
    · simp only [L, R, Finset.mem_filter, mem_drdLayer] at hvL ⊢
      rcases cycleGraph_zero_neighbors hf hvL.2 with ⟨hp3, _⟩ | ⟨_, hn3⟩
      · rw [add_sub_cancel_right] at hp3; omega
      · exact ⟨hvL.2, hn3⟩
    · simp only [L, R, Finset.mem_filter, mem_drdLayer] at hwR ⊢
      rcases cycleGraph_zero_neighbors hf hwR.1 with ⟨_, h0⟩ | ⟨hp0, _⟩
      · omega
      · exact ⟨w - 1, ⟨hp0, by simpa using hwR.1⟩, sub_add_cancel w 1⟩
  have hV0_card : (drdLayer f 0).card = 2 * L.card := by
    rw [hLR_union, Finset.card_union_of_disjoint hLR_disj, ← hbij]; omega
  have hpt_3 : ∀ v ∈ drdLayer f 0, 1 ≤ (G.neighborFinset v ∩ drdLayer f 3).card := by
    intro v hv
    rcases cycleGraph_zero_neighbors hf ((mem_drdLayer f 0 v).mp hv) with ⟨hp3, _⟩ | ⟨_, hn3⟩
    · exact Finset.card_pos.mpr ⟨v - 1, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset v _).mpr (hadj_prev v), (mem_drdLayer f 3 _).mpr hp3⟩⟩
    · exact Finset.card_pos.mpr ⟨v + 1, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset v _).mpr (hadj_next v), (mem_drdLayer f 3 _).mpr hn3⟩⟩
  have hdeg_z : ∀ z ∈ drdLayer f 3, (G.neighborFinset z ∩ drdLayer f 0).card ≤ 2 := fun z _ ↦
    (Finset.card_le_card Finset.inter_subset_left).trans_eq
      ((SimpleGraph.card_neighborFinset_eq_degree G z).trans SimpleGraph.cycleGraph_degree_three_le)
  have hsum_ge :
      (drdLayer f 0).card ≤ ∑ v ∈ drdLayer f 0, (G.neighborFinset v ∩ drdLayer f 3).card := by
    simpa using Finset.sum_le_sum hpt_3
  have hsum_le : ∑ z ∈ drdLayer f 3, (G.neighborFinset z ∩ drdLayer f 0).card ≤
      2 * (drdLayer f 3).card := by simpa [Nat.mul_comm] using Finset.sum_le_sum hdeg_z
  have hsum_eq := sum_card_neighborFinset_inter_eq G (drdLayer f 0) (drdLayer f 3)
  split_ifs with hmod
  · omega
  · by_cases hlt : L.card < (drdLayer f 3).card
    · omega
    · have hLV3 : (drdLayer f 3).card = L.card := by omega
      rcases Nat.eq_zero_or_pos L.card with hL0 | hLpos
      · have hn_le := card_le_three_mul_layers_of_closedNeighbor_le_three hf.1 fun v ↦ by
          have hc : (G.closedNeighborFinset v).card ≤ 3 := by
            rw [G.closedNeighborFinset_def]
            exact (Finset.card_insert_le v _).trans
              (by rw [SimpleGraph.card_neighborFinset_eq_degree,
                    SimpleGraph.cycleGraph_degree_three_le])
          convert hc
        rw [Fintype.card_fin] at hn_le; omega
      · have hsum_tight : ∑ z ∈ drdLayer f 3, (G.neighborFinset z ∩ drdLayer f 0).card =
            ∑ _z ∈ drdLayer f 3, 2 := by simp only [Finset.sum_const, smul_eq_mul]; omega
        have hz_eq : ∀ z ∈ drdLayer f 3, (G.neighborFinset z ∩ drdLayer f 0).card = 2 :=
          (Finset.sum_eq_sum_iff_of_le hdeg_z).mp hsum_tight
        let S : Finset (Fin (m + 3)) := drdLayer f 0 ∪ drdLayer f 3
        have hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
          intro x hx y hxy; simp only [S, Finset.mem_union, mem_drdLayer] at hx ⊢
          rcases hx with hx0 | hx3
          · have hy_nb : y = x - 1 ∨ y = x + 1 := by
              rwa [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet,
                Set.mem_insert_iff, Set.mem_singleton_iff] at hxy
            rcases cycleGraph_zero_neighbors hf hx0 with ⟨hp3, hn0⟩ | ⟨hp0, hn3⟩ <;>
              rcases hy_nb with rfl | rfl <;> omega
          · have hinter_eq : G.neighborFinset x ∩ drdLayer f 0 = G.neighborFinset x :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left
                (by rw [hz_eq x ((mem_drdLayer f 3 x).mpr hx3),
                      SimpleGraph.card_neighborFinset_eq_degree,
                      SimpleGraph.cycleGraph_degree_three_le])
            have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
            rw [← hinter_eq, Finset.mem_inter, mem_drdLayer] at hy_mem; exact Or.inl hy_mem.2
        obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < (drdLayer f 3).card)
        have hSuniv : S = Finset.univ := by
          ext y; simp only [Finset.mem_univ, iff_true]; by_contra hyS
          obtain ⟨q⟩ := SimpleGraph.connected_cycleGraph_add_one (n := m + 2) z₀ y
          obtain ⟨d, -, hd1, hd2⟩ := q.exists_boundary_dart (S : Set _)
            (Finset.mem_coe.mpr (Finset.mem_union_right _ hz₀)) (Finset.mem_coe.not.mpr hyS)
          exact hd2 (hclosed d.fst hd1 d.snd d.adj)
        have hScard : S.card = m + 3 := by rw [hSuniv]; simp
        have hScard2 : S.card = (drdLayer f 0).card + (drdLayer f 3).card :=
          Finset.card_union_of_disjoint (disjoint_drdLayer f (by decide))
        omega

end ExactValues

end Papers.arxiv_2111_04363
