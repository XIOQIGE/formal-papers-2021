module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Sharp bounds on
   the zeroth-order general Randić index of trees in terms of domination number",
   arXiv:2103.15288v1, https://arxiv.org/abs/2103.15288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Tree
public import PaperLib.Combinatorics.TopologicalIndex.ZerothOrder

/-!
# Preliminaries and Dominating-Set Edge Partitions (`arXiv:2103.15288v1`)

Formalization (under standard Lean axioms) of Section 2 (Preliminaries) of Chang Liu and Jianping
Li, *Sharp bounds on the zeroth-order general Randić index of trees in terms of domination number*
(`Zeroth-order.tex`, `arXiv:2103.15288v1`).

## Main declarations

- **Section 2 discrete power-sum majorization (``, ``)**:
  - `Papers.arxiv_2103_15288.powerSum`, `Papers.arxiv_2103_15288.transferTuple`,
    `Papers.arxiv_2103_15288.powerSum_lt_transfer`,
    `Papers.arxiv_2103_15288.powerSum_gt_transfer`,
    `Papers.arxiv_2103_15288.powerSum_le_of_isBalanced`,
    `Papers.arxiv_2103_15288.powerSum_eq_iff_isBalanced_of_Ioo`,
    `Papers.arxiv_2103_15288.powerSum_ge_of_isBalanced`,
    `Papers.arxiv_2103_15288.powerSum_eq_iff_isBalanced_of_compl`.
- **Section 2 dominating-set edge partition (`\eqref{sys1}`, `\eqref{sum1}`, `\eqref{eqbasis}`,
  `\eqref{ineq1}`)**:
  - `Papers.arxiv_2103_15288.domCrossEdges`, `Papers.arxiv_2103_15288.domInternalEdges`,
    `Papers.arxiv_2103_15288.domComplEdges`, `Papers.arxiv_2103_15288.domEdgeCounts_sum`,
    `Papers.arxiv_2103_15288.sum_degree_dom_eq`, `Papers.arxiv_2103_15288.sum_degree_compl_eq`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_split_dom`,
    `Papers.arxiv_2103_15288.card_compl_le_card_domCrossEdges`,
    `Papers.arxiv_2103_15288.add_domInternal_domCompl_le`,
    `Papers.arxiv_2103_15288.abs_sub_domInternal_domCompl_le`,
    `Papers.arxiv_2103_15288.domPartitionBound`,
    `Papers.arxiv_2103_15288.domPartitionBound_eq_explicit`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_le_domPartitionBound`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_domPartitionBound_iff`,
    `Papers.arxiv_2103_15288.domPartitionBound_le_genZerothOrderRandicIndex`,
    `Papers.arxiv_2103_15288.domPartitionBound_eq_genZerothOrderRandicIndex_iff`,
    `Papers.arxiv_2103_15288.domPartitionBoundLiteral`,
    `Papers.arxiv_2103_15288.erratum_ineq1_literal_counterexample`.

## Source correspondence

- `Zeroth-order.tex` (`arXiv:2103.15288v1`):
  - Section 2, Lemma 2.1 (``, lines 153–185): `powerSum_lt_transfer`,
    `powerSum_gt_transfer`.
  - Section 2, Corollary 2.2 (``, lines 188–194): `powerSum_le_of_isBalanced`,
    `powerSum_eq_iff_isBalanced_of_Ioo`, `powerSum_ge_of_isBalanced`,
    `powerSum_eq_iff_isBalanced_of_compl`.
  - Section 2, Equations `\eqref{sys1}`, `\eqref{sum1}`, `\eqref{eqbasis}`, `\eqref{ineq1}`
    (lines 195–238): `domCrossEdges`, `domInternalEdges`, `domComplEdges`, `domEdgeCounts_sum`,
    `sum_degree_dom_eq`, `sum_degree_compl_eq`, `genZerothOrderRandicIndex_split_dom`,
    `card_compl_le_card_domCrossEdges`, `abs_sub_domInternal_domCompl_le`, `domPartitionBound`,
    `domPartitionBound_eq_explicit`, `genZerothOrderRandicIndex_le_domPartitionBound`,
    `domPartitionBound_le_genZerothOrderRandicIndex`.

## Formalization Notes

1. **Equation `\eqref{ineq1}` second-line sign (`Zeroth-order.tex`, lines 224 and 231)**: the factor
   multiplying $(\lfloor (n - 1 + l_3 - l_2)/(n - \gamma) \rfloor + 1)^\alpha -
   (\lfloor (n - 1 + l_3 - l_2)/(n - \gamma) \rfloor)^\alpha$ is printed with $+ l_2 - l_3$ instead
   of $+ l_3 - l_2$; witnessed false on `pathGraph 5` at $\alpha = 1 / 2$ in
   `erratum_ineq1_literal_counterexample` and repaired in `domPartitionBound` (see
   `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2103_15288

open SimpleGraph
open scoped Finset

/-! ### 1. Section 2: Discrete Power-Sum Transfer (``, ``) -/

section PowerSum

/-- The symmetric power sum $f(x) = \sum_{i = 1}^k x_i^\alpha$ on $k$-tuples of natural numbers. -/
noncomputable def powerSum {k : ℕ} (α : ℝ) (x : Fin k → ℕ) : ℝ :=
  ∑ i : Fin k, (x i : ℝ) ^ α

theorem powerSum_def {k : ℕ} (α : ℝ) (x : Fin k → ℕ) :
    powerSum α x = ∑ i : Fin k, (x i : ℝ) ^ α := by rfl

@[simp]
theorem powerSum_zero_exp {k : ℕ} (x : Fin k → ℕ) :
    powerSum 0 x = (k : ℝ) := by
  simp [powerSum_def]

/-- Updating entries `i ≠ j` of `x` by `(x i - 1, x j + 1)`. -/
def transferTuple {k : ℕ} (x : Fin k → ℕ) (i j : Fin k) : Fin k → ℕ :=
  Function.update (Function.update x i (x i - 1)) j (x j + 1)

theorem transferTuple_def {k : ℕ} (x : Fin k → ℕ) (i j : Fin k) :
    transferTuple x i j = Function.update (Function.update x i (x i - 1)) j (x j + 1) := by rfl

@[simp]
theorem transferTuple_apply_first {k : ℕ} (x : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) :
    transferTuple x i j i = x i - 1 := by
  simp [transferTuple_def, hij]

@[simp]
theorem transferTuple_apply_second {k : ℕ} (x : Fin k → ℕ) (i j : Fin k) :
    transferTuple x i j j = x j + 1 := by
  simp [transferTuple_def]

@[simp]
theorem transferTuple_apply_other {k : ℕ} (x : Fin k → ℕ) {i j l : Fin k}
    (hli : l ≠ i) (hlj : l ≠ j) :
    transferTuple x i j l = x l := by
  simp [transferTuple_def, hli, hlj]

/-- Preserving the coordinate sum under `transferTuple` when `1 ≤ x i` and `i ≠ j`. -/
theorem sum_transferTuple {k : ℕ} (x : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) (hxi : 1 ≤ x i) :
    ∑ l : Fin k, transferTuple x i j l = ∑ l : Fin k, x l := by
  have hi : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset (Fin k)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
  symm
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
  simp only [transferTuple_apply_first x hij, transferTuple_apply_second x i j]
  have hrest : ∑ l ∈ ((Finset.univ : Finset (Fin k)).erase i).erase j, transferTuple x i j l =
      ∑ l ∈ ((Finset.univ : Finset (Fin k)).erase i).erase j, x l :=
    Finset.sum_congr rfl fun l hl ↦
      transferTuple_apply_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        (Finset.mem_erase.mp hl).1
  rw [hrest]
  omega

private lemma powerSum_transferTuple_sub {k : ℕ} (α : ℝ) (x : Fin k → ℕ) {i j : Fin k}
    (hij : i ≠ j) :
    powerSum α (transferTuple x i j) - powerSum α x =
      (((x i - 1 : ℕ) : ℝ) ^ α + ((x j + 1 : ℕ) : ℝ) ^ α) -
        ((x i : ℝ) ^ α + (x j : ℝ) ^ α) := by
  rw [powerSum_def, powerSum_def]
  have hi : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset (Fin k)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
  have h2 : ∑ l : Fin k, (x l : ℝ) ^ α =
      (x i : ℝ) ^ α + ((x j : ℝ) ^ α +
        ∑ l ∈ ((Finset.univ : Finset (Fin k)).erase i).erase j, (x l : ℝ) ^ α) := by
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
  rw [h2]
  simp only [transferTuple_apply_first x hij, transferTuple_apply_second x i j]
  have hrest :
      ∑ l ∈ ((Finset.univ : Finset (Fin k)).erase i).erase j, (transferTuple x i j l : ℝ) ^ α =
        ∑ l ∈ ((Finset.univ : Finset (Fin k)).erase i).erase j, (x l : ℝ) ^ α :=
    Finset.sum_congr rfl fun l hl ↦ by
      rw [transferTuple_apply_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        (Finset.mem_erase.mp hl).1]
  rw [hrest]
  ring

/-- For $0 < \alpha < 1$ and positive integers $x_1, \dots, x_k$ with $x_i - x_j \ge 2$,
transferring one unit from $x_i$ to $x_j$ ($i \ne j$) strictly increases `powerSum α`. -/
theorem powerSum_lt_transfer {k : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {x : Fin k → ℕ}
    (hx : ∀ l : Fin k, 1 ≤ x l) {i j : Fin k} (hij : i ≠ j) (hdiff : x j + 2 ≤ x i) :
    powerSum α x < powerSum α (transferTuple x i j) := by
  have hstep := Real.rpow_add_rpow_lt_transfer h0 h1 (hx j) hdiff
  have hsub := powerSum_transferTuple_sub α x hij
  linarith

/-- For $\alpha < 0$ or $\alpha > 1$ and positive integers $x_1, \dots, x_k$ with
$x_i - x_j \ge 2$, transferring one unit from $x_i$ to $x_j$ ($i \ne j$) strictly decreases
`powerSum α`. -/
theorem powerSum_gt_transfer {k : ℕ} {α : ℝ} (hα : α < 0 ∨ 1 < α) {x : Fin k → ℕ}
    (hx : ∀ l : Fin k, 1 ≤ x l) {i j : Fin k} (hij : i ≠ j) (hdiff : x j + 2 ≤ x i) :
    powerSum α (transferTuple x i j) < powerSum α x := by
  have hstep := Real.rpow_transfer_lt_add_rpow hα (hx j) hdiff
  have hsub := powerSum_transferTuple_sub α x hij
  linarith

/-- For $0 < \alpha < 1$, among positive integer $k$-tuples with fixed sum $N$, any balanced tuple
$y$ ($y_a \le y_b + 1$) maximizes `powerSum α`. -/
theorem powerSum_le_of_isBalanced {k N : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {x y : Fin k → ℕ} (hx : ∀ i, 1 ≤ x i) (hxN : ∑ i, x i = N)
    (hyN : ∑ i, y i = N) (hbal : ∀ i j, y i ≤ y j + 1) :
    powerSum α x ≤ powerSum α y := by
  rw [powerSum_def, powerSum_def,
    Real.balancedRpowSum_eq_of_isBalanced Finset.univ hyN (fun i _ j _ ↦ hbal i j) α]
  exact Real.sum_rpow_le_balancedRpowSum Finset.univ (fun i _ ↦ hx i) hxN h0 h1

/-- Equality characterization for `powerSum_le_of_isBalanced` when $0 < \alpha < 1$: equality holds
if and only if $x$ is balanced ($x_i \le x_j + 1$ for all $i, j$). -/
theorem powerSum_eq_iff_isBalanced_of_Ioo {k N : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {x y : Fin k → ℕ} (hx : ∀ i, 1 ≤ x i) (hxN : ∑ i, x i = N)
    (hyN : ∑ i, y i = N) (hbal : ∀ i j, y i ≤ y j + 1) :
    powerSum α x = powerSum α y ↔ ∀ i j, x i ≤ x j + 1 := by
  rw [powerSum_def, powerSum_def,
    Real.balancedRpowSum_eq_of_isBalanced Finset.univ hyN (fun i _ j _ ↦ hbal i j) α,
    Finset.card_univ, Fintype.card_fin]
  simpa using Real.sum_rpow_eq_balancedRpowSum_iff Finset.univ (fun i _ ↦ hx i) hxN h0 h1

/-- For $\alpha < 0$ or $\alpha > 1$, among positive integer $k$-tuples with fixed sum $N$, any
balanced tuple $y$ ($y_a \le y_b + 1$) minimizes `powerSum α`. -/
theorem powerSum_ge_of_isBalanced {k N : ℕ} {α : ℝ} (hα : α < 0 ∨ 1 < α)
    {x y : Fin k → ℕ} (hx : ∀ i, 1 ≤ x i) (hxN : ∑ i, x i = N)
    (hyN : ∑ i, y i = N) (hbal : ∀ i j, y i ≤ y j + 1) :
    powerSum α y ≤ powerSum α x := by
  rw [powerSum_def, powerSum_def,
    Real.balancedRpowSum_eq_of_isBalanced Finset.univ hyN (fun i _ j _ ↦ hbal i j) α]
  exact Real.balancedRpowSum_le_sum_rpow Finset.univ (fun i _ ↦ hx i) hxN hα

/-- Equality characterization for `powerSum_ge_of_isBalanced` when $\alpha < 0$ or $\alpha > 1$:
equality holds if and only if $x$ is balanced ($x_i \le x_j + 1$ for all $i, j$). -/
theorem powerSum_eq_iff_isBalanced_of_compl {k N : ℕ} {α : ℝ} (hα : α < 0 ∨ 1 < α)
    {x y : Fin k → ℕ} (hx : ∀ i, 1 ≤ x i) (hxN : ∑ i, x i = N)
    (hyN : ∑ i, y i = N) (hbal : ∀ i j, y i ≤ y j + 1) :
    powerSum α y = powerSum α x ↔ ∀ i j, x i ≤ x j + 1 := by
  rw [powerSum_def, powerSum_def,
    Real.balancedRpowSum_eq_of_isBalanced Finset.univ hyN (fun i _ j _ ↦ hbal i j) α,
    Finset.card_univ, Fintype.card_fin]
  simpa using Real.balancedRpowSum_eq_sum_rpow_iff Finset.univ (fun i _ ↦ hx i) hxN hα

end PowerSum

/-! ### 2. Section 2: Dominating-Set Edge Partition and Simplified Bound $h(l_2 - l_3)$ -/

section DominationPartition

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cross edges $E_1 = \{uv \in E(G) : u \in D, v \notin D\}$ between $D$ and $\overline{D}$. -/
def domCrossEdges (D : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ (decide (u ∈ D) && decide (v ∉ D)) || (decide (u ∉ D) && decide (v ∈ D)),
      fun u v ↦ by dsimp only; rw [Bool.and_comm (decide (u ∈ D)), Bool.and_comm (decide (u ∉ D)),
        Bool.or_comm]⟩ e

/-- Internal edges $E_2 = \{uv \in E(G) : u \in D, v \in D\}$ inside $D$. -/
def domInternalEdges (D : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (u ∈ D) && decide (v ∈ D),
      fun _ _ ↦ by dsimp only; rw [Bool.and_comm]⟩ e

/-- Complement edges $E_3 = \{uv \in E(G) : u \notin D, v \notin D\}$ inside $\overline{D}$. -/
def domComplEdges (D : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (u ∉ D) && decide (v ∉ D),
      fun _ _ ↦ by dsimp only; rw [Bool.and_comm]⟩ e

@[simp]
theorem mem_domCrossEdges {D : Finset V} {u v : V} :
    s(u, v) ∈ domCrossEdges G D ↔ G.Adj u v ∧ ((u ∈ D ∧ v ∉ D) ∨ (u ∉ D ∧ v ∈ D)) := by
  simp [domCrossEdges]

@[simp]
theorem mem_domInternalEdges {D : Finset V} {u v : V} :
    s(u, v) ∈ domInternalEdges G D ↔ G.Adj u v ∧ u ∈ D ∧ v ∈ D := by
  simp [domInternalEdges]

@[simp]
theorem mem_domComplEdges {D : Finset V} {u v : V} :
    s(u, v) ∈ domComplEdges G D ↔ G.Adj u v ∧ u ∉ D ∧ v ∉ D := by
  simp [domComplEdges]

/-- Edge-partition cardinality identity $l_1 + l_2 + l_3 = |E(G)|$ (and $= n - 1$ on trees). -/
theorem domEdgeCounts_sum (D : Finset V) :
    (domCrossEdges G D).card + (domInternalEdges G D).card + (domComplEdges G D).card =
      G.edgeFinset.card := by
  have hd12 : Disjoint (domCrossEdges G D) (domInternalEdges G D) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with | _ u v =>
      rw [mem_domCrossEdges] at h1
      rw [mem_domInternalEdges] at h2
      rcases h1.2 with ⟨_, hvn⟩ | ⟨hun, _⟩
      · exact hvn h2.2.2
      · exact hun h2.2.1
  have hd123 : Disjoint (domCrossEdges G D ∪ domInternalEdges G D) (domComplEdges G D) := by
    rw [Finset.disjoint_left]
    intro e h12 h3
    induction e using Sym2.ind with | _ u v =>
      rw [Finset.mem_union, mem_domCrossEdges, mem_domInternalEdges] at h12
      rw [mem_domComplEdges] at h3
      rcases h12 with ⟨_, ⟨hu, _⟩ | ⟨_, hv⟩⟩ | ⟨_, hu, _⟩
      · exact h3.2.1 hu
      · exact h3.2.2 hv
      · exact h3.2.1 hu
  have hunion : domCrossEdges G D ∪ domInternalEdges G D ∪ domComplEdges G D = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_union, mem_domCrossEdges, mem_domInternalEdges, mem_domComplEdges,
        mem_edgeFinset]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hu : u ∈ D <;> by_cases hv : v ∈ D
        · exact Or.inl (Or.inr ⟨h, hu, hv⟩)
        · exact Or.inl (Or.inl ⟨h, Or.inl ⟨hu, hv⟩⟩)
        · exact Or.inl (Or.inl ⟨h, Or.inr ⟨hu, hv⟩⟩)
        · exact Or.inr ⟨h, hu, hv⟩
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hunion]

private lemma card_Cross_eq_bipartite (D : Finset V) :
    (domCrossEdges G D).card = ∑ u ∈ D, (G.neighborFinset u ∩ (Finset.univ \ D)).card := by
  let S : Finset (V × V) := (D ×ˢ (Finset.univ \ D)).filter fun p ↦ G.Adj p.1 p.2
  have hS_eq : S.card = ∑ u ∈ D, (G.neighborFinset u ∩ (Finset.univ \ D)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun (p : V × V) _ ↦ (⟨p.1, p.2⟩ : (_ : V) × V)) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product] at hp
      simp [Finset.mem_sigma, mem_neighborFinset, hp.1.1, hp.1.2, hp.2]
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; cases h; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_inter, mem_neighborFinset] at hq
      exact ⟨(q.1, q.2), by simp [S, hq.1, hq.2.2, hq.2.1], rfl⟩
  rw [← hS_eq]
  symm
  refine Finset.card_bij (fun (p : V × V) _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp
    exact (mem_domCrossEdges G).mpr ⟨hp.2, Or.inl ⟨hp.1.1, hp.1.2⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp₁.1.1) hp₂.1.2
  · intro e he
    induction e using Sym2.ind with | _ u v =>
      rw [mem_domCrossEdges] at he
      rcases he with ⟨huv, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact ⟨(u, v), by simp [S, hu, hv, huv], rfl⟩
      · exact ⟨(v, u), by simp [S, hu, hv, huv.symm], Sym2.eq_swap⟩

private lemma twice_card_Internal_eq (D : Finset V) :
    2 * (domInternalEdges G D).card = ∑ u ∈ D, (G.neighborFinset u ∩ D).card := by
  let S : Finset (V × V) := (D ×ˢ D).filter fun p ↦ G.Adj p.1 p.2
  have hS_sum : S.card = ∑ u ∈ D, (G.neighborFinset u ∩ D).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun (p : V × V) _ ↦ (⟨p.1, p.2⟩ : (_ : V) × V)) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product] at hp
      simp [Finset.mem_sigma, mem_neighborFinset, hp.1.1, hp.1.2, hp.2]
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; cases h; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_inter, mem_neighborFinset] at hq
      exact ⟨(q.1, q.2), by simp [S, hq.1, hq.2.2, hq.2.1], rfl⟩
  rw [← hS_sum]
  have hfib : ∀ e ∈ domInternalEdges G D,
      (S.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
      rw [mem_domInternalEdges] at he
      rcases he with ⟨huv, hu, hv⟩
      have hset : S.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Sym2.eq_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hu, hv⟩, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hv, hu⟩, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro h
      exact huv.ne (Prod.mk.inj h).1
  have hunion : S = (domInternalEdges G D).biUnion (fun e ↦ S.filter fun p ↦ s(p.1, p.2) = e) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨s(a, b), (mem_domInternalEdges G).mpr ⟨hab, ha, hb⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    · rintro ⟨_, _, h, _⟩; exact h
  have hdisj : (domInternalEdges G D : Set (Sym2 V)).PairwiseDisjoint
      (fun e ↦ S.filter fun p ↦ s(p.1, p.2) = e) := by
    intro e₁ _ e₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  conv_rhs => rw [hunion]
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    mul_comm]

/-- Degree-sum identity on $D$: $\sum_{v \in D} d_v = l_1 + 2 l_2$. -/
theorem sum_degree_dom_eq (D : Finset V) :
    ∑ v ∈ D, G.degree v = (domCrossEdges G D).card + 2 * (domInternalEdges G D).card := by
  rw [card_Cross_eq_bipartite, twice_card_Internal_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← G.card_neighborFinset_eq_degree u]
  have hd : Disjoint (G.neighborFinset u ∩ (Finset.univ \ D)) (G.neighborFinset u ∩ D) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw1).2).2 (Finset.mem_inter.mp hw2).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext w
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ if hw : w ∈ D then Or.inr ⟨h, hw⟩ else Or.inl ⟨h, hw⟩,
    fun h ↦ h.elim And.left And.left⟩

/-- Symmetry of cross edges under vertex-set complementation. -/
theorem domCrossEdges_compl (D : Finset V) :
    domCrossEdges G (Finset.univ \ D) = domCrossEdges G D := by
  ext e
  induction e using Sym2.ind with | _ u v =>
    simp only [mem_domCrossEdges, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    exact ⟨fun ⟨h, h2⟩ ↦ ⟨h, h2.symm⟩, fun ⟨h, h2⟩ ↦ ⟨h, h2.symm⟩⟩

private lemma domInternalEdges_compl (D : Finset V) :
    domInternalEdges G (Finset.univ \ D) = domComplEdges G D := by
  ext e
  induction e using Sym2.ind with | _ u v =>
    simp [mem_domInternalEdges, mem_domComplEdges]

/-- Degree-sum identity on $\overline{D}$: $\sum_{v' \in \overline{D}} d_{v'} = l_1 + 2 l_3$. -/
theorem sum_degree_compl_eq (D : Finset V) :
    ∑ v ∈ Finset.univ \ D, G.degree v =
      (domCrossEdges G D).card + 2 * (domComplEdges G D).card := by
  simpa only [domCrossEdges_compl, domInternalEdges_compl] using
    sum_degree_dom_eq G (Finset.univ \ D)

/-- Splitting $^0R_\alpha(G) = \sum_{v \in D} d_v^\alpha + \sum_{v' \in \overline{D}} d_{v'}^\alpha$
across $D$ and $\overline{D}$. -/
theorem genZerothOrderRandicIndex_split_dom (D : Finset V) (α : ℝ) :
    G.genZerothOrderRandicIndex α =
      (∑ v ∈ D, (G.degree v : ℝ) ^ α) + ∑ v ∈ Finset.univ \ D, (G.degree v : ℝ) ^ α := by
  rw [genZerothOrderRandicIndex_eq_sum]
  have hd : Disjoint D (Finset.univ \ D) := disjoint_sdiff_self_right
  have hu : D ∪ (Finset.univ \ D) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ D)
  rw [← Finset.sum_union hd, hu]

/-- Domination lower bound on cross edges: for any dominating set $D$,
$|\overline{D}| \le |E_1| = l_1$. -/
theorem card_compl_le_card_domCrossEdges {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) :
    (Finset.univ \ D).card ≤ (domCrossEdges G D).card := by
  rw [← domCrossEdges_compl G D, card_Cross_eq_bipartite]
  have hsdiff : Finset.univ \ (Finset.univ \ D) = D := by
    ext x; simp
  rw [hsdiff]
  calc (Finset.univ \ D).card
      = ∑ _v ∈ Finset.univ \ D, 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ \ D, (G.neighborFinset v ∩ D).card := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hvD : v ∉ (D : Set V) := by
          rw [Finset.mem_coe]
          exact (Finset.mem_sdiff.mp hv).2
        obtain ⟨u, huD, hvu⟩ := hD v hvD
        exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset v u).mpr hvu, Finset.mem_coe.mp huD⟩⟩

end DominationPartition

section DominationPartitionBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If $D$ dominates a finite tree $G$, then $l_2 + l_3 \le |D| - 1$. -/
theorem add_domInternal_domCompl_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) :
    (domInternalEdges G D).card + (domComplEdges G D).card ≤ D.card - 1 := by
  have hsum := domEdgeCounts_sum G D
  have hedge := hT.card_edgeFinset
  have hcross := card_compl_le_card_domCrossEdges G hD
  have hcard : (Finset.univ \ D).card = Fintype.card V - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
  have hle : D.card ≤ Fintype.card V := Finset.card_le_univ D
  omega

/-- Absolute difference bound $|(l_2 : \mathbb{Z}) - (l_3 : \mathbb{Z})| \le |D| - 1$ on any finite
tree $G$ with dominating set $D$. -/
theorem abs_sub_domInternal_domCompl_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) :
    |((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ)| ≤ (D.card - 1 : ℕ) := by
  have hadd := add_domInternal_domCompl_le hT hD
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- The simplified two-part balanced bound function $h(d)$ for $d = l_2 - l_3 \in \mathbb{Z}$:
$h(d) = B_\alpha(\gamma, (n - 1 + d).\mathrm{toNat}) +
B_\alpha(n - \gamma, (n - 1 - d).\mathrm{toNat})$. -/
noncomputable def domPartitionBound (n γ : ℕ) (α : ℝ) (d : ℤ) : ℝ :=
  Real.balancedRpowSum γ (Int.toNat ((n : ℤ) - 1 + d)) α +
    Real.balancedRpowSum (n - γ) (Int.toNat ((n : ℤ) - 1 - d)) α

theorem domPartitionBound_def (n γ : ℕ) (α : ℝ) (d : ℤ) :
    domPartitionBound n γ α d =
      Real.balancedRpowSum γ (Int.toNat ((n : ℤ) - 1 + d)) α +
        Real.balancedRpowSum (n - γ) (Int.toNat ((n : ℤ) - 1 - d)) α := by rfl

/-- Explicit expansion of `Real.balancedRpowSum` in the form
$(N - k q)((q + 1)^\alpha - q^\alpha) + k q^\alpha$ for $k \ge 1$. -/
theorem balancedRpowSum_eq_explicit {k N : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    Real.balancedRpowSum k N α =
      ((N : ℝ) - (k : ℝ) * ((N / k : ℕ) : ℝ)) *
          ((((N / k : ℕ) : ℝ) + 1) ^ α - ((N / k : ℕ) : ℝ) ^ α) +
        (k : ℝ) * ((N / k : ℕ) : ℝ) ^ α := by
  rw [Real.balancedRpowSum_def]
  have hlt : N % k < k := Nat.mod_lt N hk
  have hmod : ((N % k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) * ((N / k : ℕ) : ℝ) := by
    have h := Nat.div_add_mod N k
    have hr : (k : ℝ) * ((N / k : ℕ) : ℝ) + ((N % k : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h
    linarith
  rw [Nat.cast_sub hlt.le, hmod, Nat.cast_add, Nat.cast_one]
  ring

/-- Explicit quotient-and-remainder expansion of `domPartitionBound n γ α ((l₂ : ℤ) - (l₃ : ℤ))`
when $1 \le \gamma < n$ and $l_2 + l_3 \le \gamma - 1$, with $+ l_2 - l_3$ in the $D$-summand and
$+ l_3 - l_2$ in the $\overline{D}$-summand. -/
theorem domPartitionBound_eq_explicit {n γ l₂ l₃ : ℕ} (hγ : 1 ≤ γ) (hγn : γ < n)
    (hl : l₂ + l₃ ≤ γ - 1) (α : ℝ) :
    let q : ℕ := Int.toNat ((n : ℤ) - 1 + (l₂ : ℤ) - (l₃ : ℤ)) / γ
    let q' : ℕ := Int.toNat ((n : ℤ) - 1 + (l₃ : ℤ) - (l₂ : ℤ)) / (n - γ)
    domPartitionBound n γ α ((l₂ : ℤ) - (l₃ : ℤ)) =
      (((n : ℝ) - 1 + (l₂ : ℝ) - (l₃ : ℝ) - (γ : ℝ) * (q : ℝ)) *
          (((q : ℝ) + 1) ^ α - (q : ℝ) ^ α)) +
        (((n : ℝ) - 1 + (l₃ : ℝ) - (l₂ : ℝ) - ((n - γ : ℕ) : ℝ) * (q' : ℝ)) *
          (((q' : ℝ) + 1) ^ α - (q' : ℝ) ^ α)) +
        (γ : ℝ) * (q : ℝ) ^ α + ((n - γ : ℕ) : ℝ) * (q' : ℝ) ^ α := by
  dsimp only
  rw [domPartitionBound_def, balancedRpowSum_eq_explicit hγ,
    balancedRpowSum_eq_explicit (show 1 ≤ n - γ by omega)]
  have h1 : Int.toNat ((n : ℤ) - 1 + ((l₂ : ℤ) - (l₃ : ℤ))) = n - 1 + l₂ - l₃ := by omega
  have h2 : Int.toNat ((n : ℤ) - 1 - ((l₂ : ℤ) - (l₃ : ℤ))) = n - 1 + l₃ - l₂ := by omega
  have h1' : Int.toNat ((n : ℤ) - 1 + (l₂ : ℤ) - (l₃ : ℤ)) = n - 1 + l₂ - l₃ := by omega
  have h2' : Int.toNat ((n : ℤ) - 1 + (l₃ : ℤ) - (l₂ : ℤ)) = n - 1 + l₃ - l₂ := by omega
  rw [h1, h2, h1', h2']
  have hc1 : ((n - 1 + l₂ - l₃ : ℕ) : ℝ) = (n : ℝ) - 1 + (l₂ : ℝ) - (l₃ : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have hc2 : ((n - 1 + l₃ - l₂ : ℕ) : ℝ) = (n : ℝ) - 1 + (l₃ : ℝ) - (l₂ : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc1, hc2]
  ring

private lemma degree_sum_dom_eq_toNat {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) :
    ∑ v ∈ D, G.degree v =
      Int.toNat ((Fintype.card V : ℤ) - 1 +
        (((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ))) := by
  have h1 := sum_degree_dom_eq G D
  have h2 := domEdgeCounts_sum G D
  have h3 := hT.card_edgeFinset
  have h4 := add_domInternal_domCompl_le hT hD
  have h5 : D.card ≤ Fintype.card V := Finset.card_le_univ D
  have : Nonempty V := hT.connected.nonempty
  have h6 : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

private lemma degree_sum_compl_eq_toNat {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) :
    ∑ v ∈ Finset.univ \ D, G.degree v =
      Int.toNat ((Fintype.card V : ℤ) - 1 -
        (((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ))) := by
  have h1 := sum_degree_compl_eq G D
  have h2 := domEdgeCounts_sum G D
  have h3 := hT.card_edgeFinset
  have h4 := add_domInternal_domCompl_le hT hD
  have h5 : D.card ≤ Fintype.card V := Finset.card_le_univ D
  have : Nonempty V := hT.connected.nonempty
  have h6 : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

private lemma domPartition_parts_Ioo {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    let d := ((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ)
    (∑ v ∈ D, (G.degree v : ℝ) ^ α ≤
        Real.balancedRpowSum D.card (Int.toNat ((Fintype.card V : ℤ) - 1 + d)) α) ∧
      (∑ v ∈ Finset.univ \ D, (G.degree v : ℝ) ^ α ≤
        Real.balancedRpowSum (Fintype.card V - D.card)
          (Int.toNat ((Fintype.card V : ℤ) - 1 - d)) α) ∧
      ((∑ v ∈ D, (G.degree v : ℝ) ^ α =
          Real.balancedRpowSum D.card (Int.toNat ((Fintype.card V : ℤ) - 1 + d)) α) ↔
        ∀ u ∈ D, ∀ v ∈ D, G.degree u ≤ G.degree v + 1) ∧
      ((∑ v ∈ Finset.univ \ D, (G.degree v : ℝ) ^ α =
          Real.balancedRpowSum (Fintype.card V - D.card)
            (Int.toNat ((Fintype.card V : ℤ) - 1 - d)) α) ↔
        ∀ u ∈ Finset.univ \ D, ∀ v ∈ Finset.univ \ D, G.degree u ≤ G.degree v + 1) := by
  have hdeg : ∀ v : V, 1 ≤ G.degree v := hT.one_le_degree hn
  have hsD := degree_sum_dom_eq_toNat hT hD
  have hsC := degree_sum_compl_eq_toNat hT hD
  have hcardC : (Finset.univ \ D).card = Fintype.card V - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
  refine ⟨Real.sum_rpow_le_balancedRpowSum D (fun v _ ↦ hdeg v) hsD h0 h1, ?_,
    Real.sum_rpow_eq_balancedRpowSum_iff D (fun v _ ↦ hdeg v) hsD h0 h1, ?_⟩
  · simpa only [hcardC] using
      Real.sum_rpow_le_balancedRpowSum (Finset.univ \ D) (fun v _ ↦ hdeg v) hsC h0 h1
  · simpa only [hcardC] using
      Real.sum_rpow_eq_balancedRpowSum_iff (Finset.univ \ D) (fun v _ ↦ hdeg v) hsC h0 h1

private lemma domPartition_parts_compl {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    let d := ((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ)
    (Real.balancedRpowSum D.card (Int.toNat ((Fintype.card V : ℤ) - 1 + d)) α ≤
        ∑ v ∈ D, (G.degree v : ℝ) ^ α) ∧
      (Real.balancedRpowSum (Fintype.card V - D.card)
          (Int.toNat ((Fintype.card V : ℤ) - 1 - d)) α ≤
        ∑ v ∈ Finset.univ \ D, (G.degree v : ℝ) ^ α) ∧
      ((Real.balancedRpowSum D.card (Int.toNat ((Fintype.card V : ℤ) - 1 + d)) α =
          ∑ v ∈ D, (G.degree v : ℝ) ^ α) ↔
        ∀ u ∈ D, ∀ v ∈ D, G.degree u ≤ G.degree v + 1) ∧
      ((Real.balancedRpowSum (Fintype.card V - D.card)
            (Int.toNat ((Fintype.card V : ℤ) - 1 - d)) α =
          ∑ v ∈ Finset.univ \ D, (G.degree v : ℝ) ^ α) ↔
        ∀ u ∈ Finset.univ \ D, ∀ v ∈ Finset.univ \ D, G.degree u ≤ G.degree v + 1) := by
  have hdeg : ∀ v : V, 1 ≤ G.degree v := hT.one_le_degree hn
  have hsD := degree_sum_dom_eq_toNat hT hD
  have hsC := degree_sum_compl_eq_toNat hT hD
  have hcardC : (Finset.univ \ D).card = Fintype.card V - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
  refine ⟨Real.balancedRpowSum_le_sum_rpow D (fun v _ ↦ hdeg v) hsD hα, ?_,
    Real.balancedRpowSum_eq_sum_rpow_iff D (fun v _ ↦ hdeg v) hsD hα, ?_⟩
  · simpa only [hcardC] using
      Real.balancedRpowSum_le_sum_rpow (Finset.univ \ D) (fun v _ ↦ hdeg v) hsC hα
  · simpa only [hcardC] using
      Real.balancedRpowSum_eq_sum_rpow_iff (Finset.univ \ D) (fun v _ ↦ hdeg v) hsC hα

/-- Two-part balanced upper bound on $^0R_\alpha(G)$ for $0 < \alpha < 1$: on any finite tree $G$
on $n \ge 2$ vertices and any dominating set $D$, $^0R_\alpha(G) \le h(l_2 - l_3)$. -/
theorem genZerothOrderRandicIndex_le_domPartitionBound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    G.genZerothOrderRandicIndex α ≤
      domPartitionBound (Fintype.card V) D.card α
        (((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ)) := by
  rw [genZerothOrderRandicIndex_split_dom G D α, domPartitionBound_def]
  obtain ⟨hbD, hbC, _, _⟩ := domPartition_parts_Ioo hT hn hD h0 h1
  linarith

/-- Equality characterization for `genZerothOrderRandicIndex_le_domPartitionBound` when
$0 < \alpha < 1$: equality holds iff the degrees are balanced within $D$ and balanced within
$\overline{D}$. -/
theorem genZerothOrderRandicIndex_eq_domPartitionBound_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    G.genZerothOrderRandicIndex α =
        domPartitionBound (Fintype.card V) D.card α
          (((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ)) ↔
      (∀ u ∈ D, ∀ v ∈ D, G.degree u ≤ G.degree v + 1) ∧
        (∀ u ∈ Finset.univ \ D, ∀ v ∈ Finset.univ \ D, G.degree u ≤ G.degree v + 1) := by
  rw [genZerothOrderRandicIndex_split_dom G D α, domPartitionBound_def]
  obtain ⟨hbD, hbC, heqD, heqC⟩ := domPartition_parts_Ioo hT hn hD h0 h1
  rw [← heqD, ← heqC]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h_1, h_2⟩ ↦ by linarith⟩

/-- Two-part balanced lower bound on $^0R_\alpha(G)$ for $\alpha < 0$ or $\alpha > 1$: on any
finite tree $G$ on $n \ge 2$ vertices and any dominating set $D$,
$h(l_2 - l_3) \le {^0R_\alpha}(G)$. -/
theorem domPartitionBound_le_genZerothOrderRandicIndex {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    domPartitionBound (Fintype.card V) D.card α
        (((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ)) ≤
      G.genZerothOrderRandicIndex α := by
  rw [genZerothOrderRandicIndex_split_dom G D α, domPartitionBound_def]
  obtain ⟨hbD, hbC, _, _⟩ := domPartition_parts_compl hT hn hD hα
  linarith

/-- Equality characterization for `domPartitionBound_le_genZerothOrderRandicIndex` when
$\alpha < 0$ or $\alpha > 1$. -/
theorem domPartitionBound_eq_genZerothOrderRandicIndex_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    domPartitionBound (Fintype.card V) D.card α
        (((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ)) =
      G.genZerothOrderRandicIndex α ↔
      (∀ u ∈ D, ∀ v ∈ D, G.degree u ≤ G.degree v + 1) ∧
        (∀ u ∈ Finset.univ \ D, ∀ v ∈ Finset.univ \ D, G.degree u ≤ G.degree v + 1) := by
  rw [genZerothOrderRandicIndex_split_dom G D α, domPartitionBound_def]
  obtain ⟨hbD, hbC, heqD, heqC⟩ := domPartition_parts_compl hT hn hD hα
  rw [← heqD, ← heqC]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h_1, h_2⟩ ↦ by linarith⟩

/-- The literal printed expression with $+ l_2 - l_3$ in the second bracket instead of
$+ l_3 - l_2$. -/
noncomputable def domPartitionBoundLiteral (n γ l₂ l₃ : ℕ) (α : ℝ) : ℝ :=
  let q : ℕ := Int.toNat ((n : ℤ) - 1 + (l₂ : ℤ) - (l₃ : ℤ)) / γ
  let q' : ℕ := Int.toNat ((n : ℤ) - 1 + (l₃ : ℤ) - (l₂ : ℤ)) / (n - γ)
  (((n : ℝ) - 1 + (l₂ : ℝ) - (l₃ : ℝ) - (γ : ℝ) * (q : ℝ)) *
      (((q : ℝ) + 1) ^ α - (q : ℝ) ^ α)) +
    (((n : ℝ) - 1 + (l₂ : ℝ) - (l₃ : ℝ) - ((n - γ : ℕ) : ℝ) * (q' : ℝ)) *
      (((q' : ℝ) + 1) ^ α - (q' : ℝ) ^ α)) +
    (γ : ℝ) * (q : ℝ) ^ α + ((n - γ : ℕ) : ℝ) * (q' : ℝ) ^ α

/-- Counterexample to `domPartitionBoundLiteral` as an upper bound for $0 < \alpha < 1$: on the
$5$-vertex path tree `pathGraph 5` ($n = 5$, $\gamma = 2$) with minimum dominating set
$D = \{1, 4\}$, one has $l_1 = 3$, $l_2 = 0$, $l_3 = 1$, and at $\alpha = 1 / 2 \in (0, 1)$,
$^0R_{1/2}(P_5) = 3\sqrt{2} + 2 > \sqrt{2} + 4 =
\mathrm{domPartitionBoundLiteral}(5, 2, 0, 1, 1 / 2)$. -/
theorem erratum_ineq1_literal_counterexample :
    let G := pathGraph 5
    let D : Finset (Fin 5) := {1, 4}
    G.IsTree ∧ G.dominationNumber = 2 ∧ G.IsDominatingSet (D : Set (Fin 5)) ∧ D.card = 2 ∧
      (domInternalEdges G D).card = 0 ∧ (domComplEdges G D).card = 1 ∧
      domPartitionBoundLiteral 5 2 0 1 (1 / 2) < G.genZerothOrderRandicIndex (1 / 2) := by
  refine ⟨isTree_pathGraph.mpr (by decide), ?_, ?_, by decide, ?_, ?_, ?_⟩
  · simpa using dominationNumber_pathGraph 5
  · intro u hu
    fin_cases u
    · exact ⟨1, by simp, by decide⟩
    · exact absurd (by simp : (1 : Fin 5) ∈ (({1, 4} : Finset (Fin 5)) : Set (Fin 5))) hu
    · exact ⟨1, by simp, by decide⟩
    · exact ⟨4, by simp, by decide⟩
    · exact absurd (by simp : (4 : Fin 5) ∈ (({1, 4} : Finset (Fin 5)) : Set (Fin 5))) hu
  · decide
  · decide
  · rw [genZerothOrderRandicIndex_pathGraph (by decide)]
    simp only [domPartitionBoundLiteral]
    norm_num
    have hsq : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    linarith

end DominationPartitionBounds

end Papers.arxiv_2103_15288
