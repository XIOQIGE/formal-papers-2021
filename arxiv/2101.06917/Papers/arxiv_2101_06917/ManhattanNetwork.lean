module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Gangqiang Li,
   Shengli Zhang, and Xiaohui Lin, "Detection of Insider Attacks in Distributed Projected
   Subgradient Algorithms", arXiv:2101.06917 (v1), https://arxiv.org/abs/2101.06917. Original
   paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2101_06917.GossipAttackModel
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Manhattan Torus Network, Irregular-Degree Cuts, and Gossip Spectrum

This module formalizes the $9$-agent $3 \times 3$ Manhattan torus network (`Fig. 4`), the
irregular-degree edge-cut networks (`p ∈ {1, 2}`, Section V-C), and the asynchronous gossip
transition matrix and exact spectrum (`\label{alg:1}`, Section V) from Wu, Li, Zhang, and Lin,
*"Detection of Insider Attacks in Distributed Projected Subgradient Algorithms"*
(`arXiv:2101.06917v1`), using standard Lean axioms:

1. **Manhattan torus (`manhattanGraph`, `manhattanNetwork`, `manhattanSingleAttackerPartition`)**:
   `4`-regular graph on `Fin 9`, canonical isomorphisms `manhattanGraph ≃g ⊤ □ ⊤` and
   `manhattanGraph ≃g cycleGraph 3 □ cycleGraph 3`, connectivity, periodic self-loop doubly
   stochastic weights (`ζ = 1 / 5`, `B₀ = 1`), and single-attacker connectivity (`B₁ = B₂ = 1`).
2. **Irregular-degree cuts (`manhattanCutEdge12`, `manhattanCutEdge125`, Section V-C)**:
   agent `1` (`2` in paper) with `p = 1` (degree `3`, `![0, 4, 7]`) and `p = 2` (degree `2`,
   `![0, 7]`).
3. **Gossip spectrum (`manhattanTransition`, `expectedManhattanGossip`, Section V)**:
   closed-form `\mathbb{E}[A(t)]`, exact eigenvalues `{1, 11/12, 5/6}`, and Rayleigh bounds on
   `\mathbf{1}⊥`.
-/

public section

open Filter Finset Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2101_06917

/-! ### 1. Manhattan $3 \times 3$ Torus Network (`Fig. 4`) -/

section ManhattanTopology

/-- Grid coordinate embedding `(r, c) : Fin 3 × Fin 3 ↦ 3 * r + c : Fin 9` for the
$3 \times 3$ Manhattan torus (`Fig. 4`, where `0..8` correspond to agents `1..9`). -/
def manhattanGridIdx (r c : Fin 3) : Fin 9 := ⟨3 * r.val + c.val, by omega⟩

/-- Definitional unfolding of `manhattanGridIdx`. -/
theorem manhattanGridIdx_def (r c : Fin 3) :
    manhattanGridIdx r c = ⟨3 * r.val + c.val, by omega⟩ := by unfold manhattanGridIdx; rfl

/-- Row index `v / 3 : Fin 3` of vertex `v : Fin 9` in the $3 \times 3$ Manhattan grid. -/
def manhattanRow (v : Fin 9) : Fin 3 := ⟨v.val / 3, by omega⟩

/-- Definitional unfolding of `manhattanRow`. -/
theorem manhattanRow_def (v : Fin 9) : manhattanRow v = ⟨v.val / 3, by omega⟩ := by
  unfold manhattanRow; rfl

/-- Column index `v % 3 : Fin 3` of vertex `v : Fin 9` in the $3 \times 3$ Manhattan grid. -/
def manhattanCol (v : Fin 9) : Fin 3 := ⟨v.val % 3, by omega⟩

/-- Definitional unfolding of `manhattanCol`. -/
theorem manhattanCol_def (v : Fin 9) : manhattanCol v = ⟨v.val % 3, by omega⟩ := by
  unfold manhattanCol; rfl

@[simp, grind =]
theorem manhattanRow_gridIdx (r c : Fin 3) : manhattanRow (manhattanGridIdx r c) = r := by
  ext; simp [manhattanRow, manhattanGridIdx]; omega

@[simp, grind =]
theorem manhattanCol_gridIdx (r c : Fin 3) : manhattanCol (manhattanGridIdx r c) = c := by
  ext; simp [manhattanCol, manhattanGridIdx]

@[simp, grind =]
theorem manhattanGridIdx_row_col (v : Fin 9) :
    manhattanGridIdx (manhattanRow v) (manhattanCol v) = v := by
  ext; simp [manhattanRow, manhattanCol, manhattanGridIdx]; omega

/-- Coordinate equivalence `(Fin 3 × Fin 3) ≃ Fin 9` for the $3 \times 3$ Manhattan grid. -/
def manhattanGridEquiv : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun p := manhattanGridIdx p.1 p.2
  invFun u := (manhattanRow u, manhattanCol u)
  left_inv p := by ext <;> simp
  right_inv u := manhattanGridIdx_row_col u

@[simp]
theorem manhattanGridEquiv_apply (p : Fin 3 × Fin 3) :
    manhattanGridEquiv p = manhattanGridIdx p.1 p.2 := by unfold manhattanGridEquiv; rfl

@[simp]
theorem manhattanGridEquiv_symm_apply (u : Fin 9) :
    manhattanGridEquiv.symm u = (manhattanRow u, manhattanCol u) := by
  unfold manhattanGridEquiv; rfl

/-- Adjacency relation of the $3 \times 3$ Manhattan torus $C_3 \square C_3$ (`Fig. 4`):
two agents `u, v : Fin 9` are connected iff they share a row with distinct columns or share a
column with distinct rows. -/
def manhattanAdj (u v : Fin 9) : Prop :=
  (manhattanRow u = manhattanRow v ∧ manhattanCol u ≠ manhattanCol v) ∨
    (manhattanCol u = manhattanCol v ∧ manhattanRow u ≠ manhattanRow v)

/-- Definitional unfolding of `manhattanAdj`. -/
theorem manhattanAdj_def (u v : Fin 9) :
    manhattanAdj u v =
      ((manhattanRow u = manhattanRow v ∧ manhattanCol u ≠ manhattanCol v) ∨
        (manhattanCol u = manhattanCol v ∧ manhattanRow u ≠ manhattanRow v)) := by
  unfold manhattanAdj; rfl

instance instDecidableRelManhattanAdj : DecidableRel manhattanAdj := fun u v ↦
  inferInstanceAs (Decidable ((manhattanRow u = manhattanRow v ∧ manhattanCol u ≠ manhattanCol v) ∨
    (manhattanCol u = manhattanCol v ∧ manhattanRow u ≠ manhattanRow v)))

/-- The $9$-agent Manhattan torus `SimpleGraph (Fin 9)` (`Fig. 4`). -/
def manhattanGraph : SimpleGraph (Fin 9) where
  Adj := manhattanAdj
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · exact Or.inl ⟨hr.symm, hc.symm⟩
    · exact Or.inr ⟨hc.symm, hr.symm⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h rfl⟩

instance instDecidableRelManhattanGraphAdj : DecidableRel manhattanGraph.Adj :=
  inferInstanceAs (DecidableRel manhattanAdj)

@[simp]
theorem manhattanGraph_adj_iff (u v : Fin 9) :
    manhattanGraph.Adj u v ↔
      (u.val / 3 = v.val / 3 ∧ u.val % 3 ≠ v.val % 3) ∨
        (u.val % 3 = v.val % 3 ∧ u.val / 3 ≠ v.val / 3) := by
  simp [manhattanGraph, manhattanAdj, manhattanRow, manhattanCol, Fin.ext_iff]

/-- Canonical graph isomorphism between `manhattanGraph` and the box product `K₃ □ K₃`. -/
def manhattanGraph_iso_boxProd :
    manhattanGraph ≃g (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := manhattanGridEquiv.symm
  map_rel_iff' {u v} := by
    simp only [manhattanGridEquiv_symm_apply, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, ne_eq]
    change ((manhattanRow u ≠ manhattanRow v ∧ manhattanCol u = manhattanCol v) ∨
        (manhattanCol u ≠ manhattanCol v ∧ manhattanRow u = manhattanRow v)) ↔
      manhattanAdj u v
    unfold manhattanAdj
    tauto

/-- Canonical graph isomorphism between `manhattanGraph` and the torus `C₃ □ C₃`. -/
def manhattanGraph_iso_cycleBoxProd :
    manhattanGraph ≃g (SimpleGraph.cycleGraph 3) □ (SimpleGraph.cycleGraph 3) := by
  have htop : SimpleGraph.cycleGraph 3 = (⊤ : SimpleGraph (Fin 3)) :=
    SimpleGraph.cycleGraph_eq_top_iff.mpr (by decide)
  simpa only [htop] using manhattanGraph_iso_boxProd

/-- Every agent in the $3 \times 3$ Manhattan torus has exact degree $4$. -/
theorem manhattanGraph_degree (v : Fin 9) : manhattanGraph.degree v = 4 := by
  fin_cases v <;> decide

/-- Explicit neighbor list `[1, 2, 3, 6]` (agents `2, 3, 4, 7`) of agent `0` (agent `1`). -/
def manhattanNbr0 : Fin 4 → Fin 9 := ![1, 2, 3, 6]

/-- Definitional unfolding of `manhattanNbr0`. -/
theorem manhattanNbr0_def : manhattanNbr0 = ![1, 2, 3, 6] := by unfold manhattanNbr0; rfl

/-- Explicit neighbor list `[0, 2, 4, 7]` (agents `1, 3, 5, 8`) of agent `1` (agent `2`). -/
def manhattanNbr1 : Fin 4 → Fin 9 := ![0, 2, 4, 7]

/-- Definitional unfolding of `manhattanNbr1`. -/
theorem manhattanNbr1_def : manhattanNbr1 = ![0, 2, 4, 7] := by unfold manhattanNbr1; rfl

/-- Explicit neighbor list `[3, 5, 1, 7]` (agents `4, 6, 2, 8`) of agent `4` (agent `5`). -/
def manhattanNbr4 : Fin 4 → Fin 9 := ![3, 5, 1, 7]

/-- Definitional unfolding of `manhattanNbr4`. -/
theorem manhattanNbr4_def : manhattanNbr4 = ![3, 5, 1, 7] := by unfold manhattanNbr4; rfl

theorem manhattanNbr1_injective : Function.Injective manhattanNbr1 := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [manhattanNbr1]

theorem manhattanNbr4_injective : Function.Injective manhattanNbr4 := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [manhattanNbr4]

theorem manhattanNbr1_adj (k : Fin 4) : manhattanGraph.Adj 1 (manhattanNbr1 k) := by
  fin_cases k <;> decide

theorem manhattanNbr4_adj (k : Fin 4) : manhattanGraph.Adj 4 (manhattanNbr4 k) := by
  fin_cases k <;> decide

/-- Agent `1` (`2` in `Fig. 4`) is next to attacker `0` (`1` in `Fig. 4`), while agent `4`
(`5` in `Fig. 4`) is far from attacker `0` (Section V, lines 612–615). -/
theorem manhattan_next_and_far_from_attacker :
    manhattanGraph.Adj 0 1 ∧ ¬ manhattanGraph.Adj 0 4 := by decide

/-- The $3 \times 3$ Manhattan torus is connected (with diameter $2$). -/
theorem manhattanGraph_connected : manhattanGraph.Connected where
  preconnected u v := by
    let w : Fin 9 := manhattanGridIdx (manhattanRow u) (manhattanCol v)
    have huw : manhattanGraph.Reachable u w := by
      by_cases hc : manhattanCol u = manhattanCol v
      · have heq : u = w := by rw [← manhattanGridIdx_row_col u]; simp [w, hc]
        rw [heq]
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨by simp [w], by simpa [w] using hc⟩)
    have hwv : manhattanGraph.Reachable w v := by
      by_cases hr : manhattanRow u = manhattanRow v
      · have heq : w = v := by rw [← manhattanGridIdx_row_col v]; simp [w, hr]
        rw [heq]
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨by simp [w], by simpa [w] using hr⟩)
    exact huw.trans hwv
  nonempty := ⟨0⟩

/-- Uniform closed-neighborhood doubly stochastic weight matrix `A_{uv} = 1 / 5` on `u = v` or
`manhattanGraph.Adj u v`, and `0` otherwise. -/
noncomputable def manhattanWeight : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun u v ↦ if u = v ∨ manhattanGraph.Adj u v then (1 / 5 : ℝ) else 0

/-- Definitional unfolding of `manhattanWeight`. -/
theorem manhattanWeight_def :
    manhattanWeight =
      Matrix.of fun u v ↦ if u = v ∨ manhattanGraph.Adj u v then (1 / 5 : ℝ) else 0 := by
  unfold manhattanWeight; rfl

@[simp, grind =]
theorem manhattanWeight_apply (u v : Fin 9) :
    manhattanWeight u v = if u = v ∨ manhattanGraph.Adj u v then (1 / 5 : ℝ) else 0 := by
  unfold manhattanWeight; rfl

theorem manhattanWeight_isSymm : manhattanWeight.IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, manhattanWeight_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, false_or]
    by_cases hadj : manhattanGraph.Adj u v
    · simp only [hadj, hadj.symm, ↓reduceIte]
    · have hadj' : ¬ manhattanGraph.Adj v u := fun h ↦ hadj h.symm
      simp only [hadj, hadj', ↓reduceIte]

theorem manhattanWeight_row_sum (u : Fin 9) : ∑ v : Fin 9, manhattanWeight u v = 1 := by
  have hsub : ∀ v : Fin 9, manhattanWeight u v =
      (if v = u then (1 / 5 : ℝ) else 0) + (if manhattanGraph.Adj u v then (1 / 5 : ℝ) else 0) := by
    intro v; simp only [manhattanWeight_apply]
    by_cases hvu : v = u
    · subst hvu; simp only [true_or, manhattanGraph.loopless.irrefl, ↓reduceIte, add_zero]
    · simp only [Ne.symm hvu, hvu, false_or, ↓reduceIte, zero_add]
  simp_rw [hsub, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ u (fun _ ↦ (1 / 5 : ℝ))]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hnbr : (Finset.univ.filter fun v ↦ manhattanGraph.Adj u v) =
      manhattanGraph.neighborFinset u := by ext v; simp [SimpleGraph.mem_neighborFinset]
  have hdeg : (∑ v : Fin 9, if manhattanGraph.Adj u v then (1 / 5 : ℝ) else 0) =
      (manhattanGraph.degree u : ℝ) * (1 / 5 : ℝ) := by
    rw [← Finset.sum_filter, hnbr, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      nsmul_eq_mul]
  rw [hdeg, manhattanGraph_degree u]; norm_num

theorem manhattanWeight_mem_doublyStochastic : manhattanWeight ∈ doublyStochastic ℝ (Fin 9) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun u v ↦ ?_, manhattanWeight_row_sum, fun v ↦ ?_⟩
  · simp only [manhattanWeight_apply]; split_ifs <;> norm_num
  · simpa only [manhattanWeight_isSymm.apply] using manhattanWeight_row_sum v

/-- Time-invariant Manhattan communication network with self-loop weight `1 / 5` (`B₀ = 1`). -/
noncomputable def manhattanNetwork : TimeVaryingNetwork (Fin 9) where
  adj _ := manhattanGraph
  weight _ := manhattanWeight
  weight_eq_zero_of_not_adj _ _ u v huv hnot := by
    simp only [manhattanWeight_apply, huv, hnot, or_self, ↓reduceIte]

@[simp]
theorem manhattanNetwork_adj (t : ℕ) : manhattanNetwork.adj t = manhattanGraph := by
  unfold manhattanNetwork; rfl

@[simp]
theorem manhattanNetwork_weight (t : ℕ) : manhattanNetwork.weight t = manhattanWeight := by
  unfold manhattanNetwork; rfl

/-- `manhattanNetwork` satisfies `IsPeriodicNetworkWithSelfLoops` with `ζ = 1 / 5` and `B₀ = 1`. -/
theorem manhattanNetwork_isPeriodicWithSelfLoops :
    IsPeriodicNetworkWithSelfLoops manhattanNetwork (1 / 5) 1 := by
  rw [isPeriodicNetworkWithSelfLoops_def, isPeriodicNetwork_def]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, le_rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t _ u v hadj
    change manhattanGraph.Adj u v at hadj
    simp only [manhattanNetwork_weight, manhattanWeight_apply, hadj, or_true, ↓reduceIte, le_refl]
  · exact fun _ _ ↦ manhattanWeight_mem_doublyStochastic
  · exact fun _ _ ↦ manhattanWeight_isSymm
  · intro t _
    have hunion : unionGraphFrom manhattanNetwork.adj t 1 = manhattanGraph := by
      ext u v; simp [unionGraphFrom_adj]
    rw [hunion]; exact manhattanGraph_connected
  · intro _ _ u; simp [manhattanWeight_apply]

/-- Single-attacker agent partition on the $9$-agent Manhattan network (`Fig. 4`): agent `0` (`1`)
is malicious and agents `{1, ..., 8}` (`2..9`) are trustworthy. -/
def manhattanSingleAttackerPartition : AgentPartition (Fin 9) where
  trustworthy := Finset.univ.erase 0
  malicious := {0}
  disjoint := by decide
  union_eq := by decide

@[simp]
theorem manhattanSingleAttackerPartition_trustworthy :
    manhattanSingleAttackerPartition.trustworthy = Finset.univ.erase 0 := by
  unfold manhattanSingleAttackerPartition; rfl

@[simp]
theorem manhattanSingleAttackerPartition_malicious :
    manhattanSingleAttackerPartition.malicious = {0} := by
  unfold manhattanSingleAttackerPartition; rfl

/-- Under `manhattanSingleAttackerPartition` (agent `0` malicious), the $8$ trustworthy agents
remain connected and adjacent to the attacker at every step (`IsAttackConnected` with
`B₁ = 1, B₂ = 1`). -/
theorem manhattanSingleAttacker_isAttackConnected :
    IsAttackConnected manhattanNetwork manhattanSingleAttackerPartition 1 1 := by
  rw [isAttackConnected_def]
  refine ⟨le_rfl, le_rfl, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hunion :
        unionGraphFrom (fun s ↦ (manhattanNetwork.adj s).induce
          (manhattanSingleAttackerPartition.trustworthy : Set (Fin 9))) t 1 =
          manhattanGraph.induce (manhattanSingleAttackerPartition.trustworthy : Set (Fin 9)) := by
      ext u v; simp [unionGraphFrom_adj]
    rw [hunion]
    let T : Set (Fin 9) := (manhattanSingleAttackerPartition.trustworthy : Set (Fin 9))
    have h8 : (8 : Fin 9) ∈ T := by decide
    have mkEdge : ∀ {a b : Fin 9} (ha : a ∈ T) (hb : b ∈ T),
        manhattanGraph.Adj a b → (manhattanGraph.induce T).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
      fun _ _ h ↦ SimpleGraph.induce_adj.mpr h
    have hreach8 : ∀ u : T, (manhattanGraph.induce T).Reachable u ⟨8, h8⟩ := by
      rintro ⟨u, hu⟩
      fin_cases u
      · exact False.elim (by revert hu; decide)
      · have h2 : (2 : Fin 9) ∈ T := by decide
        exact (mkEdge hu h2 (by decide)).reachable.trans (mkEdge h2 h8 (by decide)).reachable
      · exact (mkEdge hu h8 (by decide)).reachable
      · have h6 : (6 : Fin 9) ∈ T := by decide
        exact (mkEdge hu h6 (by decide)).reachable.trans (mkEdge h6 h8 (by decide)).reachable
      · have h5 : (5 : Fin 9) ∈ T := by decide
        exact (mkEdge hu h5 (by decide)).reachable.trans (mkEdge h5 h8 (by decide)).reachable
      · exact (mkEdge hu h8 (by decide)).reachable
      · exact (mkEdge hu h8 (by decide)).reachable
      · exact (mkEdge hu h8 (by decide)).reachable
      · exact SimpleGraph.Reachable.refl _
    exact {
      preconnected := fun u v ↦ (hreach8 u).trans (hreach8 v).symm
      nonempty := ⟨⟨8, h8⟩⟩
    }
  · refine ⟨0, Finset.mem_range.mpr zero_lt_one, 1, by decide, 0, by decide, ?_⟩
    change manhattanGraph.Adj 1 0; decide

end ManhattanTopology

/-! ### 2. Irregular-Degree Modified Manhattan Graphs (`p = 1, 2`, Section V-C) -/

section IrregularManhattan

/-- Modified Manhattan graph for `p = 1` (Section V-C, lines 806–807), cutting edge `{1, 2}`
(`{2, 3}` in the paper). -/
def manhattanCutEdge12 : SimpleGraph (Fin 9) :=
  manhattanGraph.deleteEdges ({s((1 : Fin 9), 2)} : Set (Sym2 (Fin 9)))

/-- Definitional unfolding of `manhattanCutEdge12`. -/
theorem manhattanCutEdge12_def :
    manhattanCutEdge12 =
      manhattanGraph.deleteEdges ({s((1 : Fin 9), 2)} : Set (Sym2 (Fin 9))) := by
  unfold manhattanCutEdge12; rfl

@[simp]
theorem manhattanCutEdge12_adj_iff (u v : Fin 9) :
    manhattanCutEdge12.Adj u v ↔ manhattanGraph.Adj u v ∧ s(u, v) ≠ s((1 : Fin 9), 2) := by
  simp [manhattanCutEdge12_def, SimpleGraph.deleteEdges_adj]

instance instDecidableRelManhattanCutEdge12Adj : DecidableRel manhattanCutEdge12.Adj :=
  fun u v ↦ decidable_of_iff (manhattanGraph.Adj u v ∧ s(u, v) ≠ s((1 : Fin 9), 2))
    (manhattanCutEdge12_adj_iff u v).symm

/-- Explicit `3`-neighbor list `[0, 4, 7]` (agents `1, 5, 8`) of test agent `1` (`2` in the paper)
under `manhattanCutEdge12` (`p = 1`). -/
def manhattanNbr1Cut12 : Fin 3 → Fin 9 := ![0, 4, 7]

/-- Definitional unfolding of `manhattanNbr1Cut12`. -/
theorem manhattanNbr1Cut12_def : manhattanNbr1Cut12 = ![0, 4, 7] := by
  unfold manhattanNbr1Cut12; rfl

theorem manhattanNbr1Cut12_injective : Function.Injective manhattanNbr1Cut12 := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [manhattanNbr1Cut12]

theorem manhattanNbr1Cut12_adj (k : Fin 3) :
    manhattanCutEdge12.Adj 1 (manhattanNbr1Cut12 k) := by fin_cases k <;> decide

/-- Under `manhattanCutEdge12` (`p = 1`), test agent `1` (`2` in the paper) has degree `3`. -/
theorem manhattanCutEdge12_degree_one : manhattanCutEdge12.degree 1 = 3 := by decide

/-- Modified Manhattan graph for `p = 2` (Section V-C, lines 807–808), cutting edges `{1, 2}` and
`{1, 4}` (`{2, 3}` and `{2, 5}` in the paper). -/
def manhattanCutEdge125 : SimpleGraph (Fin 9) :=
  manhattanGraph.deleteEdges ({s((1 : Fin 9), 2), s((1 : Fin 9), 4)} : Set (Sym2 (Fin 9)))

/-- Definitional unfolding of `manhattanCutEdge125`. -/
theorem manhattanCutEdge125_def :
    manhattanCutEdge125 =
      manhattanGraph.deleteEdges
        ({s((1 : Fin 9), 2), s((1 : Fin 9), 4)} : Set (Sym2 (Fin 9))) := by
  unfold manhattanCutEdge125; rfl

@[simp]
theorem manhattanCutEdge125_adj_iff (u v : Fin 9) :
    manhattanCutEdge125.Adj u v ↔
      manhattanGraph.Adj u v ∧ s(u, v) ≠ s((1 : Fin 9), 2) ∧ s(u, v) ≠ s((1 : Fin 9), 4) := by
  simp [manhattanCutEdge125_def, SimpleGraph.deleteEdges_adj, not_or]

instance instDecidableRelManhattanCutEdge125Adj : DecidableRel manhattanCutEdge125.Adj :=
  fun u v ↦ decidable_of_iff
    (manhattanGraph.Adj u v ∧ s(u, v) ≠ s((1 : Fin 9), 2) ∧ s(u, v) ≠ s((1 : Fin 9), 4))
    (manhattanCutEdge125_adj_iff u v).symm

/-- Explicit `2`-neighbor list `[0, 7]` (agents `1, 8`) of test agent `1` (`2` in the paper) under
`manhattanCutEdge125` (`p = 2`). -/
def manhattanNbr1Cut125 : Fin 2 → Fin 9 := ![0, 7]

/-- Definitional unfolding of `manhattanNbr1Cut125`. -/
theorem manhattanNbr1Cut125_def : manhattanNbr1Cut125 = ![0, 7] := by
  unfold manhattanNbr1Cut125; rfl

theorem manhattanNbr1Cut125_injective : Function.Injective manhattanNbr1Cut125 := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [manhattanNbr1Cut125]

theorem manhattanNbr1Cut125_adj (k : Fin 2) :
    manhattanCutEdge125.Adj 1 (manhattanNbr1Cut125 k) := by fin_cases k <;> decide

/-- Under `manhattanCutEdge125` (`p = 2`), test agent `1` (`2` in the paper) has degree `2`. -/
theorem manhattanCutEdge125_degree_one : manhattanCutEdge125.degree 1 = 2 := by decide

end IrregularManhattan

/-! ### 3. Expected Asynchronous Gossip Matrix and Exact Eigenvalues (Section V) -/

section ManhattanSpectrum

/-- Asynchronous gossip neighbor selection matrix `P_{ij} = 1 / |\mathcal{N}_i| = 1 / 4` for
`manhattanGraph.Adj i j` and `0` otherwise (`\label{alg:1}`, Section V, line 597). -/
noncomputable def manhattanTransition : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j ↦ if manhattanGraph.Adj i j then (1 / 4 : ℝ) else 0

/-- Definitional unfolding of `manhattanTransition`. -/
theorem manhattanTransition_def :
    manhattanTransition =
      Matrix.of fun i j ↦ if manhattanGraph.Adj i j then (1 / 4 : ℝ) else 0 := by
  unfold manhattanTransition; rfl

@[simp, grind =]
theorem manhattanTransition_apply (i j : Fin 9) :
    manhattanTransition i j = if manhattanGraph.Adj i j then (1 / 4 : ℝ) else 0 := by
  unfold manhattanTransition; rfl

theorem manhattanTransition_diag (i : Fin 9) : manhattanTransition i i = 0 := by
  simp only [manhattanTransition_apply, manhattanGraph.loopless.irrefl, ↓reduceIte]

theorem manhattanTransition_isSymm : manhattanTransition.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, manhattanTransition_apply]
  by_cases hadj : manhattanGraph.Adj i j
  · simp only [hadj, hadj.symm, ↓reduceIte]
  · have hadj' : ¬ manhattanGraph.Adj j i := fun h ↦ hadj h.symm
    simp only [hadj, hadj', ↓reduceIte]

theorem manhattanTransition_row_sum (i : Fin 9) : ∑ j : Fin 9, manhattanTransition i j = 1 := by
  have hnbr : (Finset.univ.filter fun j ↦ manhattanGraph.Adj i j) =
      manhattanGraph.neighborFinset i := by ext j; simp [SimpleGraph.mem_neighborFinset]
  have hdeg : (∑ j : Fin 9, manhattanTransition i j) =
      (manhattanGraph.degree i : ℝ) * (1 / 4 : ℝ) := by
    simp only [manhattanTransition_apply]
    rw [← Finset.sum_filter, hnbr, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      nsmul_eq_mul]
  rw [hdeg, manhattanGraph_degree i]; norm_num

/-- Expected gossip transition matrix `\mathbb{E}[\mathbf{A}(t)]` on the $9$-agent Manhattan
network (`\label{alg:1}`, Section V, line 598). -/
noncomputable def expectedManhattanGossip : Matrix (Fin 9) (Fin 9) ℝ :=
  (Fintype.card (Fin 9) : ℝ)⁻¹ •
    ∑ i : Fin 9, ∑ j : Fin 9, manhattanTransition i j • gossipMatrix i j

/-- Definitional unfolding of `expectedManhattanGossip`. -/
theorem expectedManhattanGossip_def :
    expectedManhattanGossip =
      (Fintype.card (Fin 9) : ℝ)⁻¹ •
        ∑ i : Fin 9, ∑ j : Fin 9, manhattanTransition i j • gossipMatrix i j := by
  unfold expectedManhattanGossip; rfl

/-- Closed-form matrix formula `\mathbb{E}[\mathbf{A}(t)] = \mathbf{I} -
\frac{1}{2n}\boldsymbol{\Sigma} + \frac{\mathbf{P} + \mathbf{P}^\top}{2n}` specialized to
`manhattanTransition`. -/
theorem expectedManhattanGossip_eq :
    expectedManhattanGossip =
      1 - (18 : ℝ)⁻¹ • Matrix.diagonal (fun _ : Fin 9 ↦ (2 : ℝ)) +
        (18 : ℝ)⁻¹ • (manhattanTransition + manhattanTransitionᵀ) := by
  rw [expectedManhattanGossip_def,
    expectedGossipMatrix_eq_sum manhattanTransition manhattanTransition_diag
      manhattanTransition_row_sum]
  have h2n : 2 * (Fintype.card (Fin 9) : ℝ) = 18 := by norm_num
  have hsigma :
      (fun u : Fin 9 ↦ ∑ v : Fin 9, (manhattanTransition u v + manhattanTransition v u)) =
        fun _ : Fin 9 ↦ (2 : ℝ) := by
    funext u
    simp_rw [Finset.sum_add_distrib, manhattanTransition_row_sum u]
    have hcol : ∑ v : Fin 9, manhattanTransition v u = 1 := by
      simpa only [manhattanTransition_isSymm.apply] using manhattanTransition_row_sum u
    rw [hcol]; norm_num
  rw [h2n, hsigma]

/-- Entrywise values of `expectedManhattanGossip`: `8 / 9` on the diagonal, `1 / 36` on edges of
`manhattanGraph`, and `0` on non-edges. -/
theorem expectedManhattanGossip_apply (u v : Fin 9) :
    expectedManhattanGossip u v =
      if u = v then (8 / 9 : ℝ) else if manhattanGraph.Adj u v then (1 / 36 : ℝ) else 0 := by
  rw [expectedManhattanGossip_eq]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, smul_eq_mul, manhattanTransition_isSymm.apply]
  rcases eq_or_ne u v with rfl | huv
  · simp only [↓reduceIte, manhattanTransition_diag, add_zero, mul_zero]; norm_num
  · simp only [huv, ↓reduceIte, zero_sub]
    by_cases hadj : manhattanGraph.Adj u v
    · simp only [hadj, manhattanTransition_apply, ↓reduceIte]; norm_num
    · simp only [hadj, manhattanTransition_apply, ↓reduceIte]; norm_num

theorem expectedManhattanGossip_isSymm : expectedManhattanGossip.IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, expectedManhattanGossip_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte]
    by_cases hadj : manhattanGraph.Adj u v
    · simp only [hadj, hadj.symm, ↓reduceIte]
    · have hadj' : ¬ manhattanGraph.Adj v u := fun h ↦ hadj h.symm
      simp only [hadj, hadj', ↓reduceIte]

/-- Row sum `R_r(x) = \sum_{c=0}^2 x_{r, c}` of a vector `x : Fin 9 → ℝ`. -/
def manhattanRowSum (x : Fin 9 → ℝ) (r : Fin 3) : ℝ := ∑ c : Fin 3, x (manhattanGridIdx r c)

/-- Definitional unfolding of `manhattanRowSum`. -/
theorem manhattanRowSum_def (x : Fin 9 → ℝ) (r : Fin 3) :
    manhattanRowSum x r = ∑ c : Fin 3, x (manhattanGridIdx r c) := by unfold manhattanRowSum; rfl

/-- Column sum `C_c(x) = \sum_{r=0}^2 x_{r, c}` of a vector `x : Fin 9 → ℝ`. -/
def manhattanColSum (x : Fin 9 → ℝ) (c : Fin 3) : ℝ := ∑ r : Fin 3, x (manhattanGridIdx r c)

/-- Definitional unfolding of `manhattanColSum`. -/
theorem manhattanColSum_def (x : Fin 9 → ℝ) (c : Fin 3) :
    manhattanColSum x c = ∑ r : Fin 3, x (manhattanGridIdx r c) := by unfold manhattanColSum; rfl

/-- Total sum of `x : Fin 9 → ℝ` expressed via row sums. -/
theorem sum_eq_sum_manhattanRowSum (x : Fin 9 → ℝ) :
    ∑ u : Fin 9, x u = ∑ r : Fin 3, manhattanRowSum x r := by
  rw [← Fintype.sum_equiv manhattanGridEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]; rfl

/-- Total sum of `x : Fin 9 → ℝ` expressed via column sums. -/
theorem sum_eq_sum_manhattanColSum (x : Fin 9 → ℝ) :
    ∑ u : Fin 9, x u = ∑ c : Fin 3, manhattanColSum x c := by
  rw [sum_eq_sum_manhattanRowSum]; simp only [manhattanRowSum,
    manhattanColSum]; rw [Finset.sum_comm]

private theorem sum_mul_manhattanRowSum (x : Fin 9 → ℝ) :
    (∑ u : Fin 9, x u * manhattanRowSum x (manhattanRow u)) =
      ∑ r : Fin 3, manhattanRowSum x r ^ 2 := by
  rw [sum_eq_sum_manhattanRowSum (fun u ↦ x u * manhattanRowSum x (manhattanRow u))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [manhattanRowSum, manhattanRow_gridIdx, ← Finset.sum_mul, sq]

private theorem sum_mul_manhattanColSum (x : Fin 9 → ℝ) :
    (∑ u : Fin 9, x u * manhattanColSum x (manhattanCol u)) =
      ∑ c : Fin 3, manhattanColSum x c ^ 2 := by
  rw [sum_eq_sum_manhattanColSum (fun u ↦ x u * manhattanColSum x (manhattanCol u))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [manhattanColSum, manhattanCol_gridIdx, ← Finset.sum_mul, sq]

/-- Sum of `x` over the $4$ Manhattan neighbors of `u` equals
`R_{row(u)}(x) + C_{col(u)}(x) - 2 x_u`. -/
theorem sum_manhattan_neighbors (x : Fin 9 → ℝ) (u : Fin 9) :
    (∑ v : Fin 9, if manhattanGraph.Adj u v then x v else 0) =
      manhattanRowSum x (manhattanRow u) + manhattanColSum x (manhattanCol u) - 2 * x u := by
  rw [← Fintype.sum_equiv manhattanGridEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hadj : ∀ r c : Fin 3,
      (if manhattanGraph.Adj u (manhattanGridEquiv (r, c)) then
        x (manhattanGridEquiv (r, c)) else 0) =
      if (r = manhattanRow u ∧ c ≠ manhattanCol u) ∨
          (c = manhattanCol u ∧ r ≠ manhattanRow u) then
        x (manhattanGridIdx r c)
      else 0 := by
    intro r c
    change (if manhattanGraph.Adj u (manhattanGridIdx r c) then
      x (manhattanGridIdx r c) else 0) = _
    refine if_congr ?_ rfl rfl
    nth_rw 1 [← manhattanGridIdx_row_col u]
    simp only [manhattanGraph, manhattanAdj, manhattanRow_gridIdx, manhattanCol_gridIdx]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      [exact Or.inl ⟨h1.symm, h2.symm⟩; exact Or.inr ⟨h1.symm, h2.symm⟩;
       exact Or.inl ⟨h1.symm, h2.symm⟩; exact Or.inr ⟨h1.symm, h2.symm⟩]
  simp_rw [hadj]
  have hsum3 : ∀ (r₀ c₀ : Fin 3) (f : Fin 3 → Fin 3 → ℝ),
      (∑ r : Fin 3, ∑ c : Fin 3,
        if (r = r₀ ∧ c ≠ c₀) ∨ (c = c₀ ∧ r ≠ r₀) then f r c else 0) =
      (∑ c : Fin 3, f r₀ c) + (∑ r : Fin 3, f r c₀) - 2 * f r₀ c₀ := by
    intro r₀ c₀ f
    fin_cases r₀ <;> fin_cases c₀ <;>
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq,
        Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_self, and_false, and_true,
        or_false, false_or, ↓reduceIte] <;>
      ring
  rw [hsum3 (manhattanRow u) (manhattanCol u) (fun r c ↦ x (manhattanGridIdx r c))]
  simp only [manhattanRowSum, manhattanColSum, manhattanGridIdx_row_col]

/-- **Exact action of `\mathbb{E}[\mathbf{A}(t)]` on any vector `x ∈ ℝ^9`**:
`(\mathbb{E}[\mathbf{A}(t)] x)_u = \frac{5}{6} x_u + \frac{1}{36} R_{row(u)}(x) +
\frac{1}{36} C_{col(u)}(x)`. -/
theorem expectedManhattanGossip_mulVec (x : Fin 9 → ℝ) (u : Fin 9) :
    expectedManhattanGossip.mulVec x u =
      (5 / 6 : ℝ) * x u + (1 / 36 : ℝ) * manhattanRowSum x (manhattanRow u) +
        (1 / 36 : ℝ) * manhattanColSum x (manhattanCol u) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ v : Fin 9, expectedManhattanGossip u v * x v =
      (if v = u then (8 / 9 : ℝ) * x u else 0) +
        (1 / 36 : ℝ) * (if manhattanGraph.Adj u v then x v else 0) := by
    intro v; rw [expectedManhattanGossip_apply]
    by_cases hvu : v = u
    · subst hvu; simp
    · simp only [Ne.symm hvu, hvu, ↓reduceIte, zero_add]; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ u (fun _ ↦ (8 / 9 : ℝ) * x u)]
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, sum_manhattan_neighbors x u]; ring

/-- **Eigenvalue `1` of `\mathbb{E}[\mathbf{A}(t)]`** (multiplicity $1$, consensus eigenvector
`\mathbf{1}`). -/
theorem expectedManhattanGossip_eigenvalue_one :
    expectedManhattanGossip.mulVec (fun _ : Fin 9 ↦ (1 : ℝ)) =
      (1 : ℝ) • (fun _ : Fin 9 ↦ (1 : ℝ)) := by
  ext u; rw [expectedManhattanGossip_mulVec]; simp [manhattanRowSum, manhattanColSum]; norm_num

theorem expectedManhattanGossip_mem_doublyStochastic :
    expectedManhattanGossip ∈ doublyStochastic ℝ (Fin 9) := by
  have hrow : ∀ u : Fin 9, ∑ v : Fin 9, expectedManhattanGossip u v = 1 := by
    intro u
    simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] using
      congrFun expectedManhattanGossip_eigenvalue_one u
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun u v ↦ ?_, hrow, fun v ↦ ?_⟩
  · rw [expectedManhattanGossip_apply]; split_ifs <;> norm_num
  · simpa only [expectedManhattanGossip_isSymm.apply] using hrow v

/-- **Second largest eigenvalue `\lambda_2 = 11 / 12` of `\mathbb{E}[\mathbf{A}(t)]`**
(Section V, line 599): achieved by any row-constant (or column-constant) zero-sum vector
`x_u = a_{row(u)}` with `\sum_{r=0}^2 a_r = 0`. -/
theorem expectedManhattanGossip_eigenvalue_eleven_twelfths (a : Fin 3 → ℝ)
    (ha : a 0 + a 1 + a 2 = 0) :
    let v : Fin 9 → ℝ := fun u ↦ a (manhattanRow u)
    expectedManhattanGossip.mulVec v = (11 / 12 : ℝ) • v := by
  intro v; ext u; rw [expectedManhattanGossip_mulVec]
  have hrow : manhattanRowSum v (manhattanRow u) = 3 * a (manhattanRow u) := by
    simp [v, manhattanRowSum]
  have hcol : manhattanColSum v (manhattanCol u) = 0 := by
    simp only [v, manhattanColSum, Fin.sum_univ_three, manhattanRow_gridIdx]; exact ha
  simp only [Pi.smul_apply, smul_eq_mul, hrow, hcol]; dsimp [v]; ring

/-- **Third eigenvalue `\lambda_{\min} = 5 / 6` of `\mathbb{E}[\mathbf{A}(t)]`** (multiplicity
$4$): achieved by any rank-one tensor product `x_u = a_{row(u)} b_{col(u)}` with
`\sum_r a_r = 0` and `\sum_c b_c = 0`. -/
theorem expectedManhattanGossip_eigenvalue_five_sixths (a b : Fin 3 → ℝ)
    (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0) :
    let v : Fin 9 → ℝ := fun u ↦ a (manhattanRow u) * b (manhattanCol u)
    expectedManhattanGossip.mulVec v = (5 / 6 : ℝ) • v := by
  intro v; ext u; rw [expectedManhattanGossip_mulVec]
  have hrow : manhattanRowSum v (manhattanRow u) = 0 := by
    simp only [v, manhattanRowSum, Fin.sum_univ_three, manhattanRow_gridIdx, manhattanCol_gridIdx]
    calc a (manhattanRow u) * b 0 + a (manhattanRow u) * b 1 + a (manhattanRow u) * b 2
        = a (manhattanRow u) * (b 0 + b 1 + b 2) := by ring
      _ = 0 := by rw [hb, mul_zero]
  have hcol : manhattanColSum v (manhattanCol u) = 0 := by
    simp only [v, manhattanColSum, Fin.sum_univ_three, manhattanRow_gridIdx, manhattanCol_gridIdx]
    calc a 0 * b (manhattanCol u) + a 1 * b (manhattanCol u) + a 2 * b (manhattanCol u)
        = (a 0 + a 1 + a 2) * b (manhattanCol u) := by ring
      _ = 0 := by rw [ha, zero_mul]
  simp only [Pi.smul_apply, smul_eq_mul, hrow, hcol]; dsimp [v]; ring

/-- Exact quadratic-form identity for `\mathbb{E}[\mathbf{A}(t)]`:
`\langle x, \mathbb{E}[\mathbf{A}(t)] x \rangle = \frac{5}{6}\sum_u x_u^2 +
\frac{1}{36}\sum_{r=0}^2 R_r(x)^2 + \frac{1}{36}\sum_{c=0}^2 C_c(x)^2`. -/
theorem expectedManhattanGossip_quadForm (x : Fin 9 → ℝ) :
    (∑ u : Fin 9, x u * expectedManhattanGossip.mulVec x u) =
      (5 / 6 : ℝ) * (∑ u : Fin 9, x u ^ 2) +
        (1 / 36 : ℝ) * (∑ r : Fin 3, manhattanRowSum x r ^ 2) +
        (1 / 36 : ℝ) * (∑ c : Fin 3, manhattanColSum x c ^ 2) := by
  simp_rw [expectedManhattanGossip_mulVec]
  have hterm : ∀ u : Fin 9,
      x u * ((5 / 6 : ℝ) * x u + (1 / 36 : ℝ) * manhattanRowSum x (manhattanRow u) +
        (1 / 36 : ℝ) * manhattanColSum x (manhattanCol u)) =
      (5 / 6 : ℝ) * x u ^ 2 + (1 / 36 : ℝ) * (x u * manhattanRowSum x (manhattanRow u)) +
        (1 / 36 : ℝ) * (x u * manhattanColSum x (manhattanCol u)) := fun u ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_mul_manhattanRowSum, sum_mul_manhattanColSum]

/-- **Sharp Rayleigh-quotient bounds on `\mathbf{1}^\perp` (`\sum_u x_u = 0`)**:
`\frac{5}{6} \sum_u x_u^2 \le \langle x, \mathbb{E}[\mathbf{A}(t)] x \rangle \le
\frac{11}{12} \sum_u x_u^2`, proving that `\lambda_2 = 11 / 12` is the exact second largest
eigenvalue of `\mathbb{E}[\mathbf{A}(t)]` and `\lambda_{\min} = 5 / 6` is the smallest. -/
theorem expectedManhattanGossip_rayleigh_bounds (x : Fin 9 → ℝ) (hzero : ∑ u : Fin 9, x u = 0) :
    (5 / 6 : ℝ) * (∑ u : Fin 9, x u ^ 2) ≤ (∑ u : Fin 9, x u * expectedManhattanGossip.mulVec x u) ∧
      (∑ u : Fin 9, x u * expectedManhattanGossip.mulVec x u) ≤
        (11 / 12 : ℝ) * (∑ u : Fin 9, x u ^ 2) := by
  rw [expectedManhattanGossip_quadForm x]
  have hr_nn : 0 ≤ ∑ r : Fin 3, manhattanRowSum x r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_nn : 0 ≤ ∑ c : Fin 3, manhattanColSum x c ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by linarith, ?_⟩
  have hproj_nn : 0 ≤ ∑ u : Fin 9,
      (x u - (1 / 3 : ℝ) * manhattanRowSum x (manhattanRow u) -
        (1 / 3 : ℝ) * manhattanColSum x (manhattanCol u)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : (∑ u : Fin 9,
      (x u - (1 / 3 : ℝ) * manhattanRowSum x (manhattanRow u) -
        (1 / 3 : ℝ) * manhattanColSum x (manhattanCol u)) ^ 2) =
      (∑ u : Fin 9, x u ^ 2) - (1 / 3 : ℝ) * (∑ r : Fin 3, manhattanRowSum x r ^ 2) -
        (1 / 3 : ℝ) * (∑ c : Fin 3, manhattanColSum x c ^ 2) +
        (2 / 9 : ℝ) * (∑ u : Fin 9, x u) ^ 2 := by
    have hsq_exp : ∀ u : Fin 9,
        (x u - (1 / 3 : ℝ) * manhattanRowSum x (manhattanRow u) -
          (1 / 3 : ℝ) * manhattanColSum x (manhattanCol u)) ^ 2 =
        x u ^ 2 - (2 / 3 : ℝ) * (x u * manhattanRowSum x (manhattanRow u)) -
          (2 / 3 : ℝ) * (x u * manhattanColSum x (manhattanCol u)) +
          (1 / 9 : ℝ) * manhattanRowSum x (manhattanRow u) ^ 2 +
          (1 / 9 : ℝ) * manhattanColSum x (manhattanCol u) ^ 2 +
          (2 / 9 : ℝ) * (manhattanRowSum x (manhattanRow u) *
            manhattanColSum x (manhattanCol u)) := fun u ↦ by ring
    simp_rw [hsq_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h3 : (∑ u : Fin 9, manhattanRowSum x (manhattanRow u) ^ 2) =
        3 * ∑ r : Fin 3, manhattanRowSum x r ^ 2 := by
      rw [sum_eq_sum_manhattanRowSum (fun u ↦ manhattanRowSum x (manhattanRow u) ^ 2)]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
      simp [manhattanRowSum, Finset.sum_const, nsmul_eq_mul]
    have h4 : (∑ u : Fin 9, manhattanColSum x (manhattanCol u) ^ 2) =
        3 * ∑ c : Fin 3, manhattanColSum x c ^ 2 := by
      rw [sum_eq_sum_manhattanColSum (fun u ↦ manhattanColSum x (manhattanCol u) ^ 2)]
      refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
      simp [manhattanColSum, Finset.sum_const, nsmul_eq_mul]
    have h5 : (∑ u : Fin 9,
          manhattanRowSum x (manhattanRow u) * manhattanColSum x (manhattanCol u)) =
        (∑ u : Fin 9, x u) ^ 2 := by
      rw [← Fintype.sum_equiv manhattanGridEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp only [manhattanGridEquiv_apply, manhattanRow_gridIdx, manhattanCol_gridIdx]
      rw [← Finset.sum_mul_sum, ← sum_eq_sum_manhattanRowSum x, ← sum_eq_sum_manhattanColSum x, sq]
    rw [sum_mul_manhattanRowSum, sum_mul_manhattanColSum, h3, h4, h5]; ring
  rw [hzero] at hid; linarith

end ManhattanSpectrum

end Papers.arxiv_2101_06917
