module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, "A continuous
   generalization of domination-like invariants", arXiv:2101.04349 (v1),
   https://arxiv.org/abs/2101.04349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04349.Defs
public import Papers.arxiv_2101_04349.GoodEdges
public import PaperLib.Combinatorics.Domination.Corona
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Circulant

import PaperLib.Combinatorics.Domination.SuperDominationGallai
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Tree Chains, Corona Characterizations, and Sharpness of $c$-Self-Domination Bounds

This module establishes the sharpness of all upper bounds on the $c$-self-domination number
$\gamma^c(G)$ across the parameter range $c \in (0, \infty]$, proved under standard Lean axioms:

1. **Extremal tree chains $T_p^s$**: `TreeChainVert p s` and `treeChain p s` construct the graph
   obtained from $s$ copies $L_p^l$ of $T_{p,0}$ (`treePQ p 0`) by joining consecutive roots along
   `SimpleGraph.pathGraph s`. For $s \ge 1$, `treeChain p s` is a tree of order $s(2p + 1)$.
2. **Sharpness for $\frac{1}{2} \le c < 1$**: every $c$-SDF of $T_p^s$ has block weight at least
   $\min(cp + 1, p)$, yielding exact values and infinite connected extremal families on $T_{m+1}^s$
   and $T_{m+2}^s$.
3. **Sharpness for $c = 1$ and the Fink–Jacobson–Kinch–Roberts / Payan–Xuong theorem**: a finite
   connected graph $G$ satisfies $2\gamma(G) = |V(G)|$ iff $G$ is isomorphic to $C_4$
   (`SimpleGraph.cycleGraph 4`) or to the corona $H \circ K_1$ (`H.corona (⊥ : SimpleGraph Unit)`)
   of a connected graph $H$, yielding infinitely many connected extremal graphs with
   $\gamma^1(G) = \frac{1}{2}|V(G)|$.
4. **Sharpness for $1 < c \le 2$ and $c > 2$**: every $c$-SDF of $T_p^s$ for $1 < c \le 2$ has
   block weight at least $\min(p + 1, cp)$, giving exact values and infinite connected extremal
   families on $T_{m+1}^s$, $T_m^s$, and (for all $c \ge 2$, including $c = \infty$) $T_1^s$.
5. **Sharpness on paths for $0 < c \le \frac{1}{3}$**: maximizing $|\{u : f(u) = c\}|$ among
   $\{0, 1, c\}$-valued $\gamma^c$-functions proves $\gamma^c(G) = c|V(G)|$ whenever every vertex
   has degree at most $2$, giving $\gamma^c(P_n) = cn$.

## Main declarations

- **Extremal Tree Chains $T_p^s$**: `TreeChainVert`, `card_treeChainVert`,
  `three_le_card_treeChainVert`, `treeChain`, `instDecidableRelTreeChainAdj`, `treeChain_def`,
  `treeChain_adj_root_iff`, `treeChain_adj_arm_zero_iff`, `treeChain_adj_arm_one_iff`,
  `connected_treeChain`, `isTree_treeChain`, `blockWeight`, `blockWeight_def`,
  `weight_treeChain_eq_sum_blockWeight`, `selfDominationNumber_treeChain_le_mul_of_treePQ`,
  `selfDominationNumber_treeChain_le_mul_add_one`, `selfDominationNumber_treeChain_le_mul_nat`,
  `selfDominationNumber_treeChain_le_mul_succ`, `selfDominationNumber_treeChain_le_mul_param_mul`.
- **Sharpness for $\frac{1}{2} \le c < 1$**: `IsSelfDominating.min_le_blockWeight_of_sub_one`,
  `IsMinSelfDominating.min_le_blockWeight_of_sub_one`,
  `selfDominationNumber_treeChain_sub_one_left`, `exists_infinite_connected_eq_case1`,
  `selfDominationNumber_treeChain_sub_one_right`, `exists_infinite_connected_eq_case2`.
- **Sharpness for $c = 1$ & Corona Characterization**: `dominationNumber_cycleGraph_four`,
  `selfDominationNumber_cycleGraph_four_one`, `Connected.corona_bot_unit`,
  `two_mul_dominationNumber_corona_bot_unit`, `selfDominationNumber_corona_bot_unit_one`,
  `exists_infinite_connected_eq_case3`, `Connected.two_mul_dominationNumber_eq_card_iff`.
- **Sharpness for $1 < c \le 2$ and $c > 2$**: `IsSelfDominating.min_le_blockWeight_of_one_to_two`,
  `IsMinSelfDominating.min_le_blockWeight_of_one_to_two`,
  `selfDominationNumber_treeChain_one_to_two_left`, `exists_infinite_connected_eq_case4`,
  `selfDominationNumber_treeChain_one_to_two_right`, `exists_infinite_connected_eq_case5`,
  `selfDominationNumber_treeChain_one_ge_two`, `exists_infinite_connected_eq_case6`.
- **Sharpness for $0 < c \le \frac{1}{3}$**:
  `selfDominationNumber_eq_mul_card_of_ncard_neighborSet_le_two`,
  `selfDominationNumber_pathGraph_eq_mul_card`,
  `connected_and_selfDominationNumber_pathGraph_eq_mul_card`,
  `exists_infinite_connected_eq_mul_card`.

## Source correspondence

Corresponds to Michitaka Furuya, *A continuous generalization of domination-like invariants*,
`arXiv:2101.04349v1`: Section 6 (`\label{sec6}`), Subsections 6.1–6.4 (`\label{sec6.1}`–
`\label{sec6.4}`, Lemma 6.1 `\label{lem6.1-1}`, Lemma 6.2 `\label{lem6.3-1}`), and Section 7
(`\label{sec-cm}`, pp. 18–19).
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2101_04349

open SimpleGraph

/-! ### 1. Extremal Tree Chain $T_p^s$ -/

section TreeChain

/-- Vertex type of the extremal tree chain $T_p^s$, consisting of $s$ blocks `{l} × TreePQVert p 0`
indexed by `l : Fin s`. -/
abbrev TreeChainVert (p s : ℕ) : Type := Fin s × TreePQVert p 0

/-- `TreeChainVert p s` has cardinality `s * (2 * p + 1)`. -/
theorem card_treeChainVert (p s : ℕ) : Fintype.card (TreeChainVert p s) = s * (2 * p + 1) := by
  simp [TreeChainVert]

/-- Whenever `1 ≤ p` and `1 ≤ s`, `TreeChainVert p s` has at least `3` vertices. -/
theorem three_le_card_treeChainVert {p s : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) :
    3 ≤ Fintype.card (TreeChainVert p s) := by
  rw [card_treeChainVert]
  exact (show 3 = 1 * 3 by ring) ▸ Nat.mul_le_mul hs (by omega)

/-- The extremal tree chain $T_p^s$ obtained from $s$ vertex-disjoint copies $L_p^l$ of $T_{p,0}$
(`treePQ p 0`) by joining the roots `(l, .root)` along `SimpleGraph.pathGraph s`. -/
def treeChain (p s : ℕ) : SimpleGraph (TreeChainVert p s) where
  Adj x y :=
    (x.1 = y.1 ∧ (treePQ p 0).Adj x.2 y.2) ∨
      (x.2 = .root ∧ y.2 = .root ∧ (SimpleGraph.pathGraph s).Adj x.1 y.1)
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, (treePQ p 0).adj_symm h2⟩)
    fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, (SimpleGraph.pathGraph s).adj_symm h3⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, h2⟩ ↦ (treePQ p 0).loopless.irrefl _ h2)
    fun ⟨_, _, h3⟩ ↦ (SimpleGraph.pathGraph s).loopless.irrefl _ h3⟩

/-- Definitional unfolding of adjacency in `treeChain p s`. -/
theorem treeChain_def (p s : ℕ) (x y : TreeChainVert p s) :
    (treeChain p s).Adj x y =
      ((x.1 = y.1 ∧ (treePQ p 0).Adj x.2 y.2) ∨
        (x.2 = .root ∧ y.2 = .root ∧ (SimpleGraph.pathGraph s).Adj x.1 y.1)) :=
  rfl

/-- Logical equivalence for adjacency in `treeChain p s`. -/
@[grind =]
theorem treeChain_adj_iff {p s : ℕ} {x y : TreeChainVert p s} :
    (treeChain p s).Adj x y ↔
      (x.1 = y.1 ∧ (treePQ p 0).Adj x.2 y.2) ∨
        (x.2 = .root ∧ y.2 = .root ∧ (SimpleGraph.pathGraph s).Adj x.1 y.1) :=
  Iff.rfl

/-- Decidable adjacency instance on `treeChain p s`. -/
instance instDecidableRelTreeChainAdj (p s : ℕ) : DecidableRel (treeChain p s).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable
    ((x.1 = y.1 ∧ (treePQ p 0).Adj x.2 y.2) ∨
      (x.2 = .root ∧ y.2 = .root ∧ (SimpleGraph.pathGraph s).Adj x.1 y.1))

/-- Characterization of neighbors of a block root `(l, .root)` in `treeChain p s`. -/
@[simp, grind =]
theorem treeChain_adj_root_iff {p s : ℕ} {l : Fin s} {y : TreeChainVert p s} :
    (treeChain p s).Adj (l, .root) y ↔
      (y.1 = l ∧ ∃ i : Fin p, y.2 = .arm i 0) ∨
        (y.2 = .root ∧ (SimpleGraph.pathGraph s).Adj l y.1) := by
  rcases y with ⟨l', u⟩
  cases u with
  | root => simp [treeChain]
  | arm i j => fin_cases j <;> simp [treeChain, eq_comm]
  | leaf k => exact Fin.elim0 k

/-- Characterization of neighbors of an arm midpoint `(l, .arm i 0)` in `treeChain p s`. -/
@[simp, grind =]
theorem treeChain_adj_arm_zero_iff {p s : ℕ} {l : Fin s} {i : Fin p} {y : TreeChainVert p s} :
    (treeChain p s).Adj (l, .arm i 0) y ↔ y = (l, .root) ∨ y = (l, .arm i 1) := by
  rcases y with ⟨l', u⟩
  cases u with
  | root => simp [treeChain, Prod.ext_iff, eq_comm]
  | arm i' j' => fin_cases j' <;> simp [treeChain, Prod.ext_iff, eq_comm]
  | leaf k => exact Fin.elim0 k

/-- Characterization of the unique neighbor of an arm leaf `(l, .arm i 1)` in `treeChain p s`. -/
@[simp, grind =]
theorem treeChain_adj_arm_one_iff {p s : ℕ} {l : Fin s} {i : Fin p} {y : TreeChainVert p s} :
    (treeChain p s).Adj (l, .arm i 1) y ↔ y = (l, .arm i 0) := by
  rcases y with ⟨l', u⟩
  cases u with
  | root => simp [treeChain]
  | arm i' j' => fin_cases j' <;> simp [treeChain, Prod.ext_iff, eq_comm]
  | leaf k => exact Fin.elim0 k

/-- Whenever `1 ≤ s`, the graph `treeChain p s` is connected. -/
theorem connected_treeChain {p s : ℕ} (hs : 1 ≤ s) : (treeChain p s).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let l₀ : Fin s := ⟨0, hs⟩
  refine ⟨(l₀, .root), fun ⟨l, u⟩ ↦ ?_⟩
  obtain ⟨w₁⟩ := SimpleGraph.preconnected_pathGraph s l₀ l
  obtain ⟨w₂⟩ := (isTree_treePQ p 0).connected .root u
  let rootHom : SimpleGraph.pathGraph s →g treeChain p s :=
    ⟨fun m ↦ (m, .root), fun h ↦ Or.inr ⟨rfl, rfl, h⟩⟩
  let blkHom : treePQ p 0 →g treeChain p s :=
    ⟨fun v ↦ (l, v), fun h ↦ Or.inl ⟨rfl, h⟩⟩
  exact Reachable.trans ⟨w₁.map rootHom⟩ ⟨w₂.map blkHom⟩

private lemma not_reachable_deleteEdges_of_closed {V : Type*} {G : SimpleGraph V} {x y : V}
    {S : Set V} (hx : x ∈ S) (hy : y ∉ S)
    (hcl : ∀ a ∈ S, ∀ b, (G.deleteEdges {s(x, y)}).Adj a b → b ∈ S) :
    ¬ (G.deleteEdges {s(x, y)}).Reachable x y := by
  rintro ⟨w⟩
  suffices ∀ a b (q : (G.deleteEdges {s(x, y)}).Walk a b), a ∈ S → b ∈ S from hy (this x y w hx)
  intro a b q; induction q with
  | nil => exact id
  | cons hab _ ih => exact fun ha ↦ ih (hcl _ ha _ hab)

private lemma isBridge_treeChain_arm_one {p s : ℕ} (l : Fin s) (i : Fin p) :
    (treeChain p s).IsBridge s((l, .arm i 1), (l, .arm i 0)) := by
  rw [isBridge_iff]
  refine not_reachable_deleteEdges_of_closed (S := {(l, .arm i 1)})
    (Set.mem_singleton _) (by simp) fun a ha b hab ↦ ?_
  rw [Set.mem_singleton_iff] at ha; subst ha
  rw [deleteEdges_adj, Set.mem_singleton_iff, treeChain_adj_arm_one_iff] at hab
  exact (hab.2 (congrArg (s((l, .arm i 1), ·)) hab.1)).elim

private lemma isBridge_treeChain_arm_zero {p s : ℕ} (l : Fin s) (i : Fin p) :
    (treeChain p s).IsBridge s((l, .arm i 0), (l, .root)) := by
  rw [isBridge_iff]
  refine not_reachable_deleteEdges_of_closed (S := {(l, .arm i 0), (l, .arm i 1)})
    (Set.mem_insert _ _) (by simp) fun a ha b hab ↦ ?_
  rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
  rcases ha with rfl | rfl
  · rw [treeChain_adj_arm_zero_iff] at hab
    rcases hab.1 with rfl | rfl
    · exact (hab.2 rfl).elim
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · rw [treeChain_adj_arm_one_iff] at hab
    exact hab.1 ▸ Set.mem_insert _ _

private lemma isBridge_treeChain_roots {p s : ℕ} {l₁ l₂ : Fin s} (h : l₁.val + 1 = l₂.val) :
    (treeChain p s).IsBridge s((l₁, .root), (l₂, .root)) := by
  rw [isBridge_iff]
  refine not_reachable_deleteEdges_of_closed (S := {z : TreeChainVert p s | z.1 ≤ l₁})
    (show l₁ ≤ l₁ from le_rfl)
    (fun hle ↦ by have h' : l₂.val ≤ l₁.val := Fin.le_def.mp hle; omega) ?_
  rintro ⟨la, ua⟩ ha ⟨lb, ub⟩ hab
  rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
  rcases hab.1 with ⟨hl, _⟩ | ⟨ha₂, hb₂, hpath⟩
  · dsimp at hl ha ⊢; exact hl ▸ ha
  · dsimp at ha₂ hb₂ hpath ha ⊢
    rw [SimpleGraph.pathGraph_adj] at hpath
    rw [Fin.le_def] at ha ⊢
    rcases hpath with hab1 | hba1
    · by_cases hlt : la.val < l₁.val
      · omega
      · have hla : la = l₁ := Fin.ext (by omega)
        have hlb : lb = l₂ := Fin.ext (by omega)
        exact (hab.2 (by rw [hla, hlb, ha₂, hb₂])).elim
    · omega

private lemma isAcyclic_treeChain (p s : ℕ) : (treeChain p s).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro ⟨l₁, u₁⟩ ⟨l₂, u₂⟩ hadj
  rcases hadj with ⟨rfl, htu⟩ | ⟨rfl, rfl, hpath⟩
  · rw [treePQ_def] at htu
    rcases htu with ⟨i, heq⟩ | ⟨i, heq⟩ | ⟨k, _⟩
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Sym2.eq_swap]; exact isBridge_treeChain_arm_zero l₁ i
      · exact isBridge_treeChain_arm_zero l₁ i
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Sym2.eq_swap]; exact isBridge_treeChain_arm_one l₁ i
      · exact isBridge_treeChain_arm_one l₁ i
    · exact Fin.elim0 k
  · rw [SimpleGraph.pathGraph_adj] at hpath
    rcases hpath with h12 | h21
    · exact isBridge_treeChain_roots h12
    · rw [Sym2.eq_swap]; exact isBridge_treeChain_roots h21

/-- Whenever `1 ≤ s`, the graph `treeChain p s` is a tree. -/
theorem isTree_treeChain {p s : ℕ} (hs : 1 ≤ s) : (treeChain p s).IsTree :=
  ⟨connected_treeChain hs, isAcyclic_treeChain p s⟩

/-- Total weight $\sum_{u \in V(L_p^l)} f(u)$ of `f` on the $l$-th block $L_p^l$ of `treeChain p s`.
-/
noncomputable def blockWeight {p s : ℕ} (f : TreeChainVert p s → ℝ≥0∞) (l : Fin s) : ℝ≥0∞ :=
  ∑ u : TreePQVert p 0, f (l, u)

/-- Definitional equality for `blockWeight`. -/
theorem blockWeight_def {p s : ℕ} (f : TreeChainVert p s → ℝ≥0∞) (l : Fin s) :
    blockWeight f l = ∑ u : TreePQVert p 0, f (l, u) :=
  rfl

/-- Decomposes `blockWeight f l` into the root value `f (l, .root)` and the `p` two-vertex arms. -/
theorem blockWeight_eq_add_sum_arms {p s : ℕ} (f : TreeChainVert p s → ℝ≥0∞) (l : Fin s) :
    blockWeight f l = f (l, .root) + ∑ i : Fin p, (f (l, .arm i 0) + f (l, .arm i 1)) := by
  simp [blockWeight, sum_treePQVert]

/-- The total weight of `f` on `treeChain p s` equals the sum of its block weights over `l : Fin s`.
-/
theorem weight_treeChain_eq_sum_blockWeight {p s : ℕ} (f : TreeChainVert p s → ℝ≥0∞) :
    weight f = ∑ l : Fin s, blockWeight f l := by
  simp [weight, blockWeight, Fintype.sum_prod_type]

/-- Repeating any $c$-SDF of `treePQ p 0` across all $s$ blocks yields a $c$-SDF of `treeChain p s`,
bounding `selfDominationNumber (treeChain p s) c` by `s * selfDominationNumber (treePQ p 0) c`. -/
theorem selfDominationNumber_treeChain_le_mul_of_treePQ (p s : ℕ) (c : ℝ≥0∞) :
    selfDominationNumber (treeChain p s) c ≤
      (s : ℝ≥0∞) * selfDominationNumber (treePQ p 0) c := by
  obtain ⟨g, hg⟩ := exists_isMinSelfDominating (treePQ p 0) c
  have hsdf : IsSelfDominating (treeChain p s) c (fun x ↦ g x.2) := fun ⟨l, u⟩ ↦
    (hg.1 u).imp id fun ⟨v, hadj, hgv⟩ ↦ ⟨(l, v), Or.inl ⟨rfl, hadj⟩, hgv⟩
  exact (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq
    (by rw [weight_treeChain_eq_sum_blockWeight]; simp [blockWeight, ← weight_def, hg.2])

private def armProfile (p : ℕ) (r a₀ a₁ : ℝ≥0∞) : TreePQVert p 0 → ℝ≥0∞
  | .root => r
  | .arm _ j => if j = 0 then a₀ else a₁
  | .leaf k => Fin.elim0 k

private lemma weight_armProfile (p : ℕ) (r a₀ a₁ : ℝ≥0∞) :
    weight (armProfile p r a₀ a₁) = r + (p : ℝ≥0∞) * (a₀ + a₁) := by
  simp [weight_def, sum_treePQVert, armProfile]; ring

/-- For `c ≤ 1`, assigning `1` to each block root and `c` to each arm tip bounds
`selfDominationNumber (treeChain p s) c` above by `s * (c * p + 1)`. -/
theorem selfDominationNumber_treeChain_le_mul_add_one (p s : ℕ) {c : ℝ≥0∞} (hc : c ≤ 1) :
    selfDominationNumber (treeChain p s) c ≤ (s : ℝ≥0∞) * (c * p + 1) := by
  refine (selfDominationNumber_treeChain_le_mul_of_treePQ p s c).trans ?_; gcongr
  have hsdf : IsSelfDominating (treePQ p 0) c (armProfile p 1 0 c) := fun u ↦ by
    cases u with
    | root => exact Or.inl hc
    | arm i j =>
      fin_cases j <;> [exact Or.inr ⟨.root, by simp, le_rfl⟩; exact Or.inl le_rfl]
    | leaf k => exact Fin.elim0 k
  exact (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq
    (by rw [weight_armProfile]; ring)

/-- For `1 ≤ p` and `c ≤ 1`, assigning `1` to every arm midpoint `y_{i,1}` bounds
`selfDominationNumber (treeChain p s) c` above by `s * p`. -/
theorem selfDominationNumber_treeChain_le_mul_nat {p : ℕ} (hp : 1 ≤ p) (s : ℕ) {c : ℝ≥0∞}
    (hc : c ≤ 1) :
    selfDominationNumber (treeChain p s) c ≤ (s : ℝ≥0∞) * p := by
  refine (selfDominationNumber_treeChain_le_mul_of_treePQ p s c).trans ?_; gcongr
  have hsdf : IsSelfDominating (treePQ p 0) c (armProfile p 0 1 0) := fun u ↦ by
    cases u with
    | root => exact Or.inr ⟨.arm ⟨0, hp⟩ 0, by simp, le_rfl⟩
    | arm i j =>
      fin_cases j <;> [exact Or.inl hc; exact Or.inr ⟨.arm i 0, by simp, le_rfl⟩]
    | leaf k => exact Fin.elim0 k
  exact (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq
    (by rw [weight_armProfile]; simp)

/-- For `1 ≤ p` and every `c : ℝ≥0∞` (including `c = ⊤`), assigning `1` to the root and every arm
midpoint `y_{i,1}` bounds `selfDominationNumber (treeChain p s) c` above by `s * (p + 1)`. -/
theorem selfDominationNumber_treeChain_le_mul_succ {p : ℕ} (hp : 1 ≤ p) (s : ℕ) (c : ℝ≥0∞) :
    selfDominationNumber (treeChain p s) c ≤ (s : ℝ≥0∞) * (p + 1) := by
  refine (selfDominationNumber_treeChain_le_mul_of_treePQ p s c).trans ?_; gcongr
  have hsdf : IsSelfDominating (treePQ p 0) c (armProfile p 1 1 0) := fun u ↦ by
    cases u with
    | root => exact Or.inr ⟨.arm ⟨0, hp⟩ 0, by simp, le_rfl⟩
    | arm i j =>
      fin_cases j <;> [exact Or.inr ⟨.root, by simp, le_rfl⟩;
        exact Or.inr ⟨.arm i 0, by simp, le_rfl⟩]
    | leaf k => exact Fin.elim0 k
  exact (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq
    (by rw [weight_armProfile]; ring)

/-- For `1 ≤ p` and `1 ≤ c`, assigning `c` to every arm midpoint `y_{i,1}` bounds
`selfDominationNumber (treeChain p s) c` above by `s * (c * p)`. -/
theorem selfDominationNumber_treeChain_le_mul_param_mul {p : ℕ} (hp : 1 ≤ p) (s : ℕ) {c : ℝ≥0∞}
    (hc : 1 ≤ c) :
    selfDominationNumber (treeChain p s) c ≤ (s : ℝ≥0∞) * (c * p) := by
  refine (selfDominationNumber_treeChain_le_mul_of_treePQ p s c).trans ?_; gcongr
  have hsdf : IsSelfDominating (treePQ p 0) c (armProfile p 0 c 0) := fun u ↦ by
    cases u with
    | root => exact Or.inr ⟨.arm ⟨0, hp⟩ 0, by simp, hc⟩
    | arm i j =>
      fin_cases j <;> [exact Or.inl le_rfl; exact Or.inr ⟨.arm i 0, by simp, hc⟩]
    | leaf k => exact Fin.elim0 k
  exact (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq
    (by rw [weight_armProfile]; ring)

private lemma mul_le_selfDominationNumber_treeChain {p s : ℕ} {c B : ℝ≥0∞}
    (hB : ∀ {f : TreeChainVert p s → ℝ≥0∞},
      IsSelfDominating (treeChain p s) c f → ∀ l : Fin s, B ≤ blockWeight f l) :
    (s : ℝ≥0∞) * B ≤ selfDominationNumber (treeChain p s) c := by
  refine le_iInf₂ fun f hf ↦ ?_
  rw [weight_treeChain_eq_sum_blockWeight]
  exact (Finset.sum_le_sum fun l _ ↦ hB hf l).trans_eq' (by simp)

private lemma div_mul_nat_mul_cancel (a : ℝ≥0∞) (s d : ℕ) (hd : d ≠ 0) :
    (a / (d : ℝ≥0∞)) * ((s * d : ℕ) : ℝ≥0∞) = (s : ℝ≥0∞) * a := by
  push_cast
  rw [← mul_assoc, mul_comm (a / d) (s : ℝ≥0∞), mul_assoc,
    ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hd) (ENNReal.natCast_ne_top d)]

private lemma exists_fin_graph_of_treeChain {p : ℕ} (hp : 1 ≤ p) {c α : ℝ≥0∞}
    (heq : ∀ s : ℕ, selfDominationNumber (treeChain p s) c =
      α * (Fintype.card (TreeChainVert p s) : ℝ≥0∞))
    (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ 3 ≤ n ∧ G.Connected ∧ selfDominationNumber G c = α * n := by
  let s : ℕ := max N 1
  have hs : 1 ≤ s := le_max_right N 1
  let n : ℕ := Fintype.card (TreeChainVert p s)
  let G : SimpleGraph (Fin n) := (treeChain p s).overFin rfl
  have hiso : treeChain p s ≃g G := (treeChain p s).overFinIso rfl
  have hnN : N ≤ n := (le_max_left N 1).trans
    ((Nat.mul_one s).symm.trans_le (Nat.mul_le_mul_left s (by omega)) |>.trans_eq
      (card_treeChainVert p s).symm)
  exact ⟨n, G, hnN, three_le_card_treeChainVert hp hs,
    hiso.connected_iff.mp (connected_treeChain hs),
    (Iso.selfDominationNumber_eq hiso c).symm.trans (heq s)⟩

end TreeChain

/-! ### 2. Sharpness for $\frac{1}{2} \le c < 1$ -/

section SubOne

/-- For $\frac{1}{2} \le c < 1$, every $c$-SDF `f` of `treeChain p s` has block weight at least
$\min(cp + 1, p)$ on every block `l : Fin s`. -/
theorem IsSelfDominating.min_le_blockWeight_of_sub_one {p s : ℕ} {c : ℝ≥0∞}
    (hc₁ : 1 / 2 ≤ c) (hc₂ : c < 1) {f : TreeChainVert p s → ℝ≥0∞}
    (hf : IsSelfDominating (treeChain p s) c f) (l : Fin s) :
    min (c * p + 1) p ≤ blockWeight f l := by
  rw [blockWeight_eq_add_sum_arms]
  by_cases hroot : 1 ≤ f (l, .root)
  · refine (min_le_left _ _).trans ?_
    have harm : ∀ i : Fin p, c ≤ f (l, .arm i 0) + f (l, .arm i 1) := fun i ↦ by
      rcases hf (l, .arm i 1) with hc_arm | ⟨v, hadj, hfv⟩
      · exact hc_arm.trans le_add_self
      · rw [treeChain_adj_arm_one_iff] at hadj; subst hadj
        exact (hc₂.le.trans hfv).trans le_self_add
    calc c * p + 1 = 1 + ∑ _i : Fin p, c := by simp [mul_comm, add_comm]
      _ ≤ f (l, .root) + ∑ i : Fin p, (f (l, .arm i 0) + f (l, .arm i 1)) :=
          add_le_add hroot (Finset.sum_le_sum fun i _ ↦ harm i)
  · refine (min_le_right _ _).trans ?_
    have h2c : (1 : ℝ≥0∞) ≤ c + c := by
      calc (1 : ℝ≥0∞) = 2 * (1 / 2) := (ENNReal.mul_div_cancel (by norm_num) (by simp)).symm
        _ ≤ 2 * c := by gcongr
        _ = c + c := two_mul c
    have harm : ∀ i : Fin p, 1 ≤ f (l, .arm i 0) + f (l, .arm i 1) := fun i ↦ by
      by_cases h0 : 1 ≤ f (l, .arm i 0)
      · exact h0.trans le_self_add
      · have h1c : c ≤ f (l, .arm i 1) := (hf (l, .arm i 1)).resolve_right
          fun ⟨v, hadj, hfv⟩ ↦ h0 (treeChain_adj_arm_one_iff.mp hadj ▸ hfv)
        rcases hf (l, .arm i 0) with h0c | ⟨v, hadj, hfv⟩
        · exact h2c.trans (add_le_add h0c h1c)
        · rcases treeChain_adj_arm_zero_iff.mp hadj with rfl | rfl
          · exact absurd hfv hroot
          · exact hfv.trans le_add_self
    calc (p : ℝ≥0∞) = ∑ _i : Fin p, 1 := by simp
      _ ≤ ∑ i : Fin p, (f (l, .arm i 0) + f (l, .arm i 1)) :=
          Finset.sum_le_sum fun i _ ↦ harm i
      _ ≤ f (l, .root) + ∑ i : Fin p, (f (l, .arm i 0) + f (l, .arm i 1)) := le_add_self

/-- For $\frac{1}{2} \le c < 1$, every $\gamma^c$-function `f` of `treeChain p s` satisfies
$\min(cp + 1, p) \le \sum_{u \in V(L_p^l)} f(u)$ on every block `l : Fin s`. -/
theorem IsMinSelfDominating.min_le_blockWeight_of_sub_one {p s : ℕ} {c : ℝ≥0∞}
    (hc₁ : 1 / 2 ≤ c) (hc₂ : c < 1) {f : TreeChainVert p s → ℝ≥0∞}
    (hf : IsMinSelfDominating (treeChain p s) c f) (l : Fin s) :
    min (c * p + 1) p ≤ blockWeight f l :=
  hf.1.min_le_blockWeight_of_sub_one hc₁ hc₂ l

private lemma half_le_nat_div_succ {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ≥0∞) ≤ (m : ℝ≥0∞) / (m + 1) := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp [ENNReal.add_eq_top])),
    div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by simp))]
  norm_cast; omega

private lemma nat_succ_div_add_two_lt_one (m : ℕ) :
    (m + 1 : ℝ≥0∞) / (m + 2) < 1 :=
  ENNReal.div_lt_of_lt_mul (by norm_cast; omega)

/-- Exact evaluation of $\gamma^c(T_{m+1}^s)$ for $m \ge 1$ and
$\frac{m}{m+1} \le c < \frac{2m+1}{2m+3}$:
$\gamma^c(T_{m+1}^s) = \frac{m+1}{2m+3}|V(T_{m+1}^s)|$. -/
theorem selfDominationNumber_treeChain_sub_one_left {m s : ℕ} {c : ℝ≥0∞} (hm : 1 ≤ m)
    (hc₁ : (m : ℝ≥0∞) / (m + 1) ≤ c) (hc₂ : c < (2 * m + 1) / (2 * m + 3)) :
    selfDominationNumber (treeChain (m + 1) s) c =
      ((m + 1 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card (TreeChainVert (m + 1) s) : ℝ≥0∞) := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ c := (half_le_nat_div_succ hm).trans hc₁
  have hlt1 : c < 1 :=
    hc₂.trans ((sub_one_interval_midpoint_lt_right m).trans (nat_succ_div_add_two_lt_one m))
  have hcm : ((m + 1 : ℕ) : ℝ≥0∞) ≤ c * ((m + 1 : ℕ) : ℝ≥0∞) + 1 := by
    have hm_le : (m : ℝ≥0∞) ≤ c * (m + 1) :=
      (ENNReal.div_le_iff_le_mul (Or.inl (by positivity))
        (Or.inl (by simp [ENNReal.add_eq_top]))).mp hc₁
    push_cast; exact add_le_add hm_le le_rfl
  have hrhs : ((m + 1 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card (TreeChainVert (m + 1) s) : ℝ≥0∞) =
      (s : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞) := by
    rw [card_treeChainVert, show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
    simpa [Nat.cast_add, Nat.cast_mul] using
      div_mul_nat_mul_cancel (m + 1 : ℝ≥0∞) s (2 * m + 3) (by omega)
  rw [hrhs]
  refine le_antisymm (selfDominationNumber_treeChain_le_mul_nat (by omega) s hlt1.le)
    (mul_le_selfDominationNumber_treeChain fun hf l ↦ ?_)
  have hmin := hf.min_le_blockWeight_of_sub_one hhalf hlt1 l
  rwa [min_eq_right hcm] at hmin

/-- For every integer $m \ge 1$ and $\frac{m}{m+1} \le c < \frac{2m+1}{2m+3}$, there exist
arbitrarily large finite connected graphs achieving $\gamma^c(G) = \frac{m+1}{2m+3}|V(G)|$. -/
theorem exists_infinite_connected_eq_case1 {m : ℕ} {c : ℝ≥0∞} (hm : 1 ≤ m)
    (hc₁ : (m : ℝ≥0∞) / (m + 1) ≤ c) (hc₂ : c < (2 * m + 1) / (2 * m + 3)) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ 3 ≤ n ∧ G.Connected ∧
        selfDominationNumber G c = ((m + 1 : ℝ≥0∞) / (2 * m + 3)) * n :=
  exists_fin_graph_of_treeChain (p := m + 1) (by omega)
    (fun _ ↦ selfDominationNumber_treeChain_sub_one_left hm hc₁ hc₂) N

/-- Exact evaluation of $\gamma^c(T_{m+2}^s)$ for $m \ge 1$ and
$\frac{2m+1}{2m+3} \le c < \frac{m+1}{m+2}$:
$\gamma^c(T_{m+2}^s) = \frac{cm + 2c + 1}{2m + 5}|V(T_{m+2}^s)|$. -/
theorem selfDominationNumber_treeChain_sub_one_right {m s : ℕ} {c : ℝ≥0∞} (hm : 1 ≤ m)
    (hc₁ : (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) ≤ c) (hc₂ : c < (m + 1) / (m + 2)) :
    selfDominationNumber (treeChain (m + 2) s) c =
      ((c * m + 2 * c + 1) / (2 * m + 5)) * (Fintype.card (TreeChainVert (m + 2) s) : ℝ≥0∞) := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ c :=
    ((half_le_nat_div_succ hm).trans (sub_one_interval_left_lt_midpoint m).le).trans hc₁
  have hlt1 : c < 1 := hc₂.trans (nat_succ_div_add_two_lt_one m)
  have hcm : c * ((m + 2 : ℕ) : ℝ≥0∞) + 1 ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
    have hlt : c * (m + 2 : ℝ≥0∞) < m + 1 := ENNReal.mul_lt_of_lt_div hc₂
    calc c * ((m + 2 : ℕ) : ℝ≥0∞) + 1 = c * (m + 2 : ℝ≥0∞) + 1 := by push_cast; rfl
      _ ≤ (m + 1 : ℝ≥0∞) + 1 := add_le_add hlt.le le_rfl
      _ = ((m + 2 : ℕ) : ℝ≥0∞) := by norm_cast
  have hlin : c * m + 2 * c + 1 = c * ((m + 2 : ℕ) : ℝ≥0∞) + 1 := by push_cast; ring
  have hrhs :
      ((c * m + 2 * c + 1) / (2 * m + 5)) * (Fintype.card (TreeChainVert (m + 2) s) : ℝ≥0∞) =
        (s : ℝ≥0∞) * (c * ((m + 2 : ℕ) : ℝ≥0∞) + 1) := by
    rw [hlin, card_treeChainVert, show 2 * (m + 2) + 1 = 2 * m + 5 by ring]
    simpa [Nat.cast_add, Nat.cast_mul] using
      div_mul_nat_mul_cancel (c * ((m + 2 : ℕ) : ℝ≥0∞) + 1) s (2 * m + 5) (by omega)
  rw [hrhs]
  refine le_antisymm (selfDominationNumber_treeChain_le_mul_add_one (m + 2) s hlt1.le)
    (mul_le_selfDominationNumber_treeChain fun hf l ↦ ?_)
  have hmin := hf.min_le_blockWeight_of_sub_one hhalf hlt1 l
  rwa [min_eq_left hcm] at hmin

/-- For every integer $m \ge 1$ and $\frac{2m+1}{2m+3} \le c < \frac{m+1}{m+2}$, there exist
arbitrarily large finite connected graphs achieving
$\gamma^c(G) = \frac{cm + 2c + 1}{2m + 5}|V(G)|$. -/
theorem exists_infinite_connected_eq_case2 {m : ℕ} {c : ℝ≥0∞} (hm : 1 ≤ m)
    (hc₁ : (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) ≤ c) (hc₂ : c < (m + 1) / (m + 2)) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ 3 ≤ n ∧ G.Connected ∧
        selfDominationNumber G c = ((c * m + 2 * c + 1) / (2 * m + 5)) * n :=
  exists_fin_graph_of_treeChain (p := m + 2) (by omega)
    (fun _ ↦ selfDominationNumber_treeChain_sub_one_right hm hc₁ hc₂) N

end SubOne

/-! ### 3. Sharpness for $c = 1$ and the Corona–$C_4$ Characterization -/

section CaseOne

/-- The $4$-cycle `SimpleGraph.cycleGraph 4` has domination number `2`. -/
theorem dominationNumber_cycleGraph_four : (SimpleGraph.cycleGraph 4).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : (SimpleGraph.cycleGraph 4).IsDominatingSet (({0, 2} : Finset (Fin 4)) : Set _) := by
      intro u hu; fin_cases u <;>
        [exact absurd (by simp) hu; exact ⟨0, by simp, by decide⟩;
         exact absurd (by simp) hu; exact ⟨2, by simp, by decide⟩]
    exact ((SimpleGraph.cycleGraph 4).dominationNumber_le_of_isDominatingSet hdom).trans_eq
      (by decide)
  · obtain ⟨S, hSdom, hScard⟩ :=
      (SimpleGraph.cycleGraph 4).exists_isDominatingSet_card_eq_dominationNumber
    have hpos : 1 ≤ S.card :=
      hScard ▸ (SimpleGraph.cycleGraph 4).one_le_dominationNumber_of_nonempty
    by_contra hlt
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    fin_cases a <;>
      [obtain ⟨v, hv, hadj⟩ := hSdom 2 (by simp);
       obtain ⟨v, hv, hadj⟩ := hSdom 3 (by simp);
       obtain ⟨v, hv, hadj⟩ := hSdom 0 (by simp);
       obtain ⟨v, hv, hadj⟩ := hSdom 1 (by simp)] <;>
      (rw [Finset.mem_coe, Finset.mem_singleton] at hv; subst hv; exact absurd hadj (by decide))

/-- At $c = 1$, the $1$-self-domination number of `SimpleGraph.cycleGraph 4` equals
$\frac{1}{2} \cdot 4 = 2$. -/
theorem selfDominationNumber_cycleGraph_four_one :
    selfDominationNumber (SimpleGraph.cycleGraph 4) 1 = (1 / 2 : ℝ≥0∞) * 4 := by
  rw [selfDominationNumber_one, dominationNumber_cycleGraph_four,
    show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
    ENNReal.div_mul_cancel (by norm_num) (by simp), one_mul]
  norm_num

/-- For any connected graph `H`, the unit-fiber corona `H.corona (⊥ : SimpleGraph Unit)` ($H \circ
K_1$) is connected. -/
theorem Connected.corona_bot_unit {W : Type*} {H : SimpleGraph W} (hH : H.Connected) :
    (H.corona (⊥ : SimpleGraph Unit)).Connected :=
  hH.corona (⊥ : SimpleGraph Unit)

/-- For any finite graph `H`, twice the domination number of `H.corona (⊥ : SimpleGraph Unit)`
equals its vertex cardinality `|V(H ∘ K_1)|`. -/
theorem two_mul_dominationNumber_corona_bot_unit {W : Type*} [Fintype W] (H : SimpleGraph W) :
    2 * (H.corona (⊥ : SimpleGraph Unit)).dominationNumber = Fintype.card (W ⊕ W × Unit) := by
  rw [SimpleGraph.dominationNumber_corona]; simp [two_mul]

/-- At $c = 1$, the $1$-self-domination number of `H.corona (⊥ : SimpleGraph Unit)` equals half its
order. -/
theorem selfDominationNumber_corona_bot_unit_one {W : Type*} [Fintype W] (H : SimpleGraph W) :
    selfDominationNumber (H.corona (⊥ : SimpleGraph Unit)) 1 =
      (1 / 2 : ℝ≥0∞) * (Fintype.card (W ⊕ W × Unit) : ℝ≥0∞) := by
  rw [selfDominationNumber_one, SimpleGraph.dominationNumber_corona,
    show (Fintype.card (W ⊕ W × Unit) : ℝ≥0∞) = 2 * (Fintype.card W : ℝ≥0∞) by simp [two_mul],
    ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by simp), one_mul]

/-- There exist arbitrarily large finite connected graphs achieving
$\gamma^1(G) = \frac{1}{2}|V(G)|$. -/
theorem exists_infinite_connected_eq_case3 (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ 3 ≤ n ∧ G.Connected ∧ selfDominationNumber G 1 = (1 / 2 : ℝ≥0∞) * n := by
  let k : ℕ := max N 2
  have hk2 : 2 ≤ k := le_max_right N 2
  have hkN : N ≤ k := le_max_left N 2
  let K := (SimpleGraph.pathGraph k).corona (⊥ : SimpleGraph Unit)
  have hKconn : K.Connected :=
    Connected.corona_bot_unit (SimpleGraph.connected_pathGraph.mpr (by omega))
  let n : ℕ := Fintype.card (Fin k ⊕ Fin k × Unit)
  have hn_eq : n = 2 * k := by simp [n, two_mul]
  let G : SimpleGraph (Fin n) := K.overFin rfl
  have hiso : K ≃g G := K.overFinIso rfl
  refine ⟨n, G, by omega, by omega, hiso.connected_iff.mp hKconn, ?_⟩
  rw [← Iso.selfDominationNumber_eq hiso 1]
  exact selfDominationNumber_corona_bot_unit_one (SimpleGraph.pathGraph k)

private def IsCoronaPairing {V : Type*} (G : SimpleGraph V) (k : ℕ) (u ℓ : Fin k → V) : Prop :=
  Function.Bijective (Sum.elim u (fun p : Fin k × Unit ↦ ℓ p.1)) ∧
    ∀ (i : Fin k) (x : V), G.Adj (ℓ i) x ↔ x = u i

private lemma IsCoronaPairing.u_injective {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {u ℓ : Fin k → V} (h : IsCoronaPairing G k u ℓ) : Function.Injective u :=
  fun _ _ heq ↦ Sum.inl_injective (h.1.1 heq)

private lemma IsCoronaPairing.u_ne_ell {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {u ℓ : Fin k → V} (h : IsCoronaPairing G k u ℓ) (i j : Fin k) : u i ≠ ℓ j :=
  fun heq ↦ Sum.inl_ne_inr (h.1.1 (a₁ := .inl i) (a₂ := .inr (j, ())) heq)

private noncomputable def IsCoronaPairing.isoCorona {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {u ℓ : Fin k → V} (h : IsCoronaPairing G k u ℓ) :
    G ≃g (G.comap u).corona (⊥ : SimpleGraph Unit) :=
  SimpleGraph.Iso.symm
    { toEquiv := Equiv.ofBijective (Sum.elim u (fun p : Fin k × Unit ↦ ℓ p.1)) h.1
      map_rel_iff' := fun {x y} ↦ by
        rcases x with i | ⟨i, ⟨⟩⟩ <;> rcases y with j | ⟨j, ⟨⟩⟩
        · rfl
        · simp only [Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, corona_adj_inl_inr]
          rw [G.adj_comm, h.2 j (u i), h.u_injective.eq_iff, eq_comm]
        · simp only [Equiv.ofBijective_apply, Sum.elim_inr, Sum.elim_inl, corona_adj_inr_inl]
          rw [h.2 i (u j), h.u_injective.eq_iff, eq_comm]
        · simp only [Equiv.ofBijective_apply, Sum.elim_inr, corona_adj_inr_inr, bot_adj, and_false,
            iff_false]
          rw [h.2 i (ℓ j)]; exact (h.u_ne_ell i j).symm }

private lemma connected_of_connected_corona_bot_unit {W : Type*} {H : SimpleGraph W}
    (h : (H.corona (⊥ : SimpleGraph Unit)).Connected) : H.Connected := by
  let π : W ⊕ W × Unit → W | .inl w => w | .inr p => p.1
  have hstep : ∀ x y, (H.corona (⊥ : SimpleGraph Unit)).Adj x y → H.Reachable (π x) (π y) := by
    rintro (u | ⟨u, ⟨⟩⟩) (v | ⟨v, ⟨⟩⟩) hadj
    · exact (corona_adj_inl_inl.mp hadj).reachable
    · obtain rfl : u = v := corona_adj_inl_inr.mp hadj; exact .rfl
    · obtain rfl : u = v := corona_adj_inr_inl.mp hadj; exact .rfl
    · exact False.elim (corona_adj_inr_inr.mp hadj).2
  have hwalk : ∀ x y (w : (H.corona (⊥ : SimpleGraph Unit)).Walk x y),
      H.Reachable (π x) (π y) := fun x y w ↦ by
    induction w with
    | nil => exact .rfl
    | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
  have : Nonempty W := ⟨π h.nonempty.some⟩
  exact ⟨fun u v ↦ let ⟨w⟩ := h (.inl u) (.inl v); hwalk (.inl u) (.inl v) w⟩

private lemma coronaPairing_step_swap_of_adj {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hacyc : F.IsAcyclic) {k : ℕ} (hdom : F.dominationNumber = k + 1)
    {v₀ ℓ₀ : V} (hℓv : F.Adj ℓ₀ v₀) {U : Set V}
    (hU_mem_iff : ∀ x : V, x ∈ U ↔ x ≠ v₀ ∧ x ≠ ℓ₀)
    {u' ℓ' : Fin k → U} (hpair' : IsCoronaPairing (F.induce U) k u' ℓ')
    {i : Fin k} (hvℓ : F.Adj v₀ (ℓ' i).1) :
    ¬ F.Adj v₀ (u' i).1 ∧ ∀ y : U, (F.induce U).Adj (u' i) y ↔ y = ℓ' i := by
  classical
  let F' := F.induce U
  have hno_base_adj_of_v₀ : ∀ j : Fin k, ¬ F'.Adj (u' i) (u' j) := fun j hij ↦ by
    have hji : j ≠ i := fun h ↦ F'.loopless.irrefl (u' i) (h ▸ hij)
    let gU : Fin k → V := fun s ↦ (u' s).1
    let S : Finset V := insert v₀ ((Finset.univ.erase i).image gU)
    have hmemS : ∀ {s : Fin k}, s ≠ i → gU s ∈ (S : Set V) := fun hs ↦
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gU (by simp [hs])))
    have hS_dom : F.IsDominatingSet (S : Set V) := fun x hx ↦ by
      have hxv : x ≠ v₀ := fun h ↦ hx (by simp [S, h])
      by_cases hxℓ : x = ℓ₀
      · subst hxℓ; exact ⟨v₀, by simp [S], hℓv⟩
      · have hxU : x ∈ U := (hU_mem_iff x).mpr ⟨hxv, hxℓ⟩
        obtain ⟨s | ⟨s, ⟨⟩⟩, hs_eq⟩ := hpair'.1.2 ⟨x, hxU⟩ <;> dsimp at hs_eq
        · have hx_eq : x = gU s := congrArg Subtype.val hs_eq.symm
          by_cases hsi : s = i
          · subst hsi; rw [hx_eq]; exact ⟨gU j, hmemS hji, hij⟩
          · exact absurd (hx_eq ▸ hmemS hsi) hx
        · rw [show x = (ℓ' s).1 from congrArg Subtype.val hs_eq.symm]
          by_cases hsi : s = i
          · subst hsi; exact ⟨v₀, by simp [S], hvℓ.symm⟩
          · exact ⟨gU s, hmemS hsi, (hpair'.2 s (u' s)).mpr rfl⟩
    have hkpos : 1 ≤ k := Fin.pos i
    have hScard : S.card ≤ k := by
      calc S.card ≤ ((Finset.univ.erase i).image gU).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.univ.erase i).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = (k - 1) + 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        _ = k := by omega
    have hle := F.dominationNumber_le_of_isDominatingSet hS_dom; omega
  refine ⟨fun hvu ↦ ?_, fun y ↦ ⟨fun hadj ↦ ?_, fun hy ↦ hy ▸ ((hpair'.2 i (u' i)).mpr rfl).symm⟩⟩
  · have huℓ : F.Adj (u' i).1 (ℓ' i).1 := ((hpair'.2 i (u' i)).mpr rfl).symm
    have hne1 : s(v₀, (ℓ' i).1) ≠ s(v₀, (u' i).1) := fun h ↦
      hpair'.u_ne_ell i i (Subtype.ext ((Sym2.congr_right.mp h).symm))
    have hne2 : s((ℓ' i).1, (u' i).1) ≠ s(v₀, (u' i).1) := fun h ↦
      ((hU_mem_iff (ℓ' i).1).mp (ℓ' i).2).1 (Sym2.congr_left.mp h)
    have hadj1 : (F.deleteEdges {s(v₀, (u' i).1)}).Adj v₀ (ℓ' i).1 :=
      deleteEdges_adj.mpr ⟨hvℓ, by simp [hne1]⟩
    have hadj2 : (F.deleteEdges {s(v₀, (u' i).1)}).Adj (ℓ' i).1 (u' i).1 :=
      deleteEdges_adj.mpr ⟨huℓ.symm, by simp [hne2]⟩
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hacyc hvu)
      (hadj1.reachable.trans hadj2.reachable)
  · obtain ⟨j | ⟨j, ⟨⟩⟩, hj⟩ := hpair'.1.2 y <;> dsimp at hj <;> subst hj
    · exact absurd hadj (hno_base_adj_of_v₀ j)
    · exact congrArg ℓ' (hpair'.u_injective ((hpair'.2 j (u' i)).mp hadj.symm).symm)

private lemma exists_coronaPairing_of_isAcyclic_isIsolateFree :
    ∀ (k : ℕ) {V : Type*} [Fintype V] {F : SimpleGraph V},
      F.IsAcyclic → F.IsIsolateFree → F.dominationNumber = k → Fintype.card V = 2 * k →
      ∃ u ℓ : Fin k → V, IsCoronaPairing F k u ℓ
  | 0, V, _, F, _, _, _, hcard => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨Fin.elim0, Fin.elim0, ⟨⟨fun x ↦ ?_, fun v ↦ isEmptyElim v⟩, fun i ↦ Fin.elim0 i⟩⟩
    rcases x with i | ⟨i, _⟩ <;> exact Fin.elim0 i
  | k + 1, V, _, F, hacyc, hiso, hdom, hcard => by
    classical
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let c₀ : F.ConnectedComponent := F.connectedComponentMk ‹Nonempty V›.some
    have hc₀_tree : c₀.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent c₀
    have hc₀_nontriv : Nontrivial c₀.supp := by
      obtain ⟨x, hx⟩ := c₀.nonempty_supp
      obtain ⟨y, hxy⟩ := hiso x
      exact ⟨⟨x, hx⟩, ⟨y, (ConnectedComponent.mem_supp_iff _ _).mpr
        ((ConnectedComponent.sound hxy.reachable).symm.trans
          ((ConnectedComponent.mem_supp_iff _ _).mp hx))⟩,
        fun h ↦ F.ne_of_adj hxy (congrArg Subtype.val h)⟩
    obtain ⟨⟨ℓ₀, hℓ₀c⟩, hdeg1⟩ := hc₀_tree.exists_vert_degree_one_of_nontrivial
    obtain ⟨⟨v₀, _⟩, hadj_c, huniq_c⟩ :=
      (c₀.toSimpleGraph.degree_eq_one_iff_existsUnique_adj (v := ⟨ℓ₀, hℓ₀c⟩)).mp hdeg1
    have hℓv : F.Adj ℓ₀ v₀ := hadj_c
    have hℓ_uniq : ∀ x : V, F.Adj ℓ₀ x ↔ x = v₀ := fun x ↦
      ⟨fun h ↦ congrArg Subtype.val (huniq_c ⟨x, (ConnectedComponent.mem_supp_iff _ _).mpr
        ((ConnectedComponent.sound h.reachable).symm.trans hℓ₀c)⟩ h), fun h ↦ h ▸ hℓv⟩
    let L : Finset V := Finset.univ.filter fun z : V ↦ F.Adj v₀ z ∧ ∀ w : V, F.Adj z w → w = v₀
    have hℓL : ℓ₀ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓv.symm,
      fun w hw ↦ (hℓ_uniq w).mp hw⟩
    have hvL : v₀ ∉ L := fun h ↦ F.loopless.irrefl v₀ (Finset.mem_filter.mp h).2.1
    let Ufin : Finset V := (insert v₀ L)ᶜ
    let U : Set V := (Ufin : Set V)
    have hU_mem : ∀ x : V, x ∈ U ↔ x ≠ v₀ ∧ x ∉ L := fun x ↦ by simp [U, Ufin]
    have hU_iso : (F.induce U).IsIsolateFree := by
      rintro ⟨u, hu⟩
      obtain ⟨huv₀, huL⟩ := (hU_mem u).mp hu
      by_contra hno
      rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hno
      obtain ⟨w₀, huw₀⟩ := hiso u
      have hall : ∀ w : V, F.Adj u w → w = v₀ := fun w huw ↦ by_contra fun hwne ↦
        hno ⟨w, (hU_mem w).mpr ⟨hwne, fun hwL ↦
          huv₀ ((Finset.mem_filter.mp hwL).2.2 u huw.symm)⟩⟩ huw
      exact huL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hall w₀ huw₀ ▸ huw₀).symm, hall⟩)
    have hOre := hU_iso.two_mul_dominationNumber_le_card
    obtain ⟨DU, hDU_dom, hDU_card⟩ := (F.induce U).exists_isDominatingSet_card_eq_dominationNumber
    let D : Finset V := insert v₀ (DU.map ⟨Subtype.val, Subtype.val_injective⟩)
    have hD_dom : F.IsDominatingSet (D : Set V) := fun x hx ↦ by
      have hxv : x ≠ v₀ := fun h ↦ hx (by simp [D, h])
      by_cases hxL : x ∈ L
      · exact ⟨v₀, by simp [D], (Finset.mem_filter.mp hxL).2.1.symm⟩
      · have hxU : x ∈ U := (hU_mem x).mpr ⟨hxv, hxL⟩
        obtain ⟨⟨y, hyU⟩, hyDU, hxy⟩ := hDU_dom ⟨x, hxU⟩
          (fun h ↦ hx (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨⟨x, hxU⟩, h, rfl⟩))))
        exact ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨⟨y, hyU⟩, hyDU, rfl⟩)), hxy⟩
    have hk_le : k + 1 ≤ (F.induce U).dominationNumber + 1 := by
      calc k + 1 = F.dominationNumber := hdom.symm
        _ ≤ D.card := F.dominationNumber_le_of_isDominatingSet hD_dom
        _ ≤ DU.card + 1 := (Finset.card_insert_le _ _).trans (by simp)
        _ = (F.induce U).dominationNumber + 1 := by rw [hDU_card]
    have hcard_split : Fintype.card U + (1 + L.card) = Fintype.card V := by
      dsimp [U]; rw [Fintype.card_coe]
      have hc := Finset.card_compl_add_card (insert v₀ L)
      rwa [Finset.card_insert_of_notMem hvL, add_comm L.card 1] at hc
    have hLPos : 1 ≤ L.card := Finset.card_pos.mpr ⟨ℓ₀, hℓL⟩
    have hU_dom : (F.induce U).dominationNumber = k := by omega
    have hU_card : Fintype.card U = 2 * k := by omega
    have hL_eq : L = {ℓ₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hℓL, fun z hz ↦ by
      by_contra hne
      have h2 : 2 ≤ L.card := Finset.one_lt_card_iff.mpr ⟨z, ℓ₀, hz, hℓL, hne⟩
      omega⟩
    have hU_mem_iff : ∀ x : V, x ∈ U ↔ x ≠ v₀ ∧ x ≠ ℓ₀ := fun x ↦ by simp [hU_mem, hL_eq]
    obtain ⟨u', ℓ', hpair'⟩ := exists_coronaPairing_of_isAcyclic_isIsolateFree k
      (hacyc.induce U) hU_iso hU_dom hU_card
    let F' := F.induce U
    have hswap : ∀ i : Fin k, F.Adj v₀ (ℓ' i).1 →
        ¬ F.Adj v₀ (u' i).1 ∧ ∀ y : U, F'.Adj (u' i) y ↔ y = ℓ' i :=
      fun _ hvℓ ↦ coronaPairing_step_swap_of_adj hacyc hdom hℓv hU_mem_iff hpair' hvℓ
    let baseU (i : Fin k) : U := if F.Adj v₀ (ℓ' i).1 then ℓ' i else u' i
    let leafU (i : Fin k) : U := if F.Adj v₀ (ℓ' i).1 then u' i else ℓ' i
    let u : Fin (k + 1) → V := Fin.cases v₀ (fun i ↦ (baseU i).1)
    let ℓ : Fin (k + 1) → V := Fin.cases ℓ₀ (fun i ↦ (leafU i).1)
    have hbijU : Function.Bijective (Sum.elim baseU (fun p : Fin k × Unit ↦ leafU p.1)) := by
      let swapMap : Fin k ⊕ Fin k × Unit → Fin k ⊕ Fin k × Unit
        | .inl i => if F.Adj v₀ (ℓ' i).1 then .inr (i, ()) else .inl i
        | .inr (i, ()) => if F.Adj v₀ (ℓ' i).1 then .inl i else .inr (i, ())
      have hinv : Function.Involutive swapMap := fun x ↦ by
        rcases x with i | ⟨i, ⟨⟩⟩ <;> dsimp only [swapMap] <;>
          split_ifs with hvℓ <;> dsimp only [swapMap] <;> simp [hvℓ]
      have hcomp : Sum.elim baseU (fun p : Fin k × Unit ↦ leafU p.1) =
          Sum.elim u' (fun p : Fin k × Unit ↦ ℓ' p.1) ∘ swapMap := by
        ext (i | ⟨i, ⟨⟩⟩) <;> dsimp [swapMap, baseU, leafU] <;> split_ifs <;> rfl
      rw [hcomp]; exact hpair'.1.comp hinv.bijective
    have hsurj : Function.Surjective (Sum.elim u (fun p : Fin (k + 1) × Unit ↦ ℓ p.1)) := fun x ↦ by
      by_cases hxv : x = v₀
      · exact ⟨.inl 0, by simp [u, hxv]⟩
      · by_cases hxℓ : x = ℓ₀
        · exact ⟨.inr (0, ()), by simp [ℓ, hxℓ]⟩
        · obtain ⟨j | ⟨j, ⟨⟩⟩, hj⟩ := hbijU.2 ⟨x, (hU_mem_iff x).mpr ⟨hxv, hxℓ⟩⟩
          · exact ⟨.inl j.succ, by simpa [u] using congrArg Subtype.val hj⟩
          · exact ⟨.inr (j.succ, ()), by simpa [ℓ] using congrArg Subtype.val hj⟩
    have hbij : Function.Bijective (Sum.elim u (fun p : Fin (k + 1) × Unit ↦ ℓ p.1)) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by simp [hcard, two_mul]⟩
    refine ⟨u, ℓ, hbij, fun i x ↦ Fin.cases (by simpa [u, ℓ] using hℓ_uniq x) (fun j ↦ ?_) i⟩
    simp only [u, ℓ, Fin.cases_succ]
    have hnv : ¬ F.Adj v₀ (leafU j).1 := by
      dsimp [leafU]; split_ifs with hvℓ; exacts [(hswap j hvℓ).1, hvℓ]
    have hnl : ¬ F.Adj ℓ₀ (leafU j).1 := fun h ↦
      ((hU_mem_iff (leafU j).1).mp (leafU j).2).1 ((hℓ_uniq _).mp h)
    by_cases hxv : x = v₀
    · subst hxv
      exact iff_of_false (fun h ↦ hnv h.symm)
        (fun h ↦ ((hU_mem_iff (baseU j).1).mp (baseU j).2).1 h.symm)
    · by_cases hxℓ : x = ℓ₀
      · subst hxℓ
        exact iff_of_false (fun h ↦ hnl h.symm)
          (fun h ↦ ((hU_mem_iff (baseU j).1).mp (baseU j).2).2 h.symm)
      · have hxU : x ∈ U := (hU_mem_iff x).mpr ⟨hxv, hxℓ⟩
        have heq_iff : x = (baseU j).1 ↔ (⟨x, hxU⟩ : U) = baseU j :=
          ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
        rw [heq_iff]
        change F'.Adj (leafU j) ⟨x, hxU⟩ ↔ (⟨x, hxU⟩ : U) = baseU j
        dsimp [leafU, baseU]; split_ifs with hvℓ
        · exact (hswap j hvℓ).2 ⟨x, hxU⟩
        · exact hpair'.2 j ⟨x, hxU⟩

private lemma not_adj_ell_u_of_ne {V : Type*} [Fintype V] {G T : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) (hTG : T ≤ G) (hdom : G.dominationNumber = k)
    {u ℓ : Fin k → V} (hpair : IsCoronaPairing T k u ℓ)
    (hH₀ : (T.comap u).Connected) {i j : Fin k} (hne : j ≠ i) :
    ¬ G.Adj (ℓ i) (u j) := by
  classical
  intro hadj
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨y, hyi⟩ := exists_ne i
  obtain ⟨wlk⟩ := hH₀ i y
  have hr_ex : ∃ r : Fin k, r ≠ i ∧ G.Adj (u i) (u r) := by
    cases wlk with
    | nil => exact absurd rfl hyi.symm
    | cons hstep _ =>
      rename_i w₂ _
      exact ⟨w₂, fun h ↦ (T.comap u).loopless.irrefl i (by rwa [h] at hstep), hTG hstep⟩
  obtain ⟨r, hri, huir⟩ := hr_ex
  let S : Finset V := (Finset.univ.erase i).image u
  have hmemS : ∀ {s : Fin k}, s ≠ i → u s ∈ (S : Set V) := fun hs ↦
    Finset.mem_coe.mpr (Finset.mem_image_of_mem u (by simp [hs]))
  have hS_dom : G.IsDominatingSet (S : Set V) := fun x hx ↦ by
    obtain ⟨s | ⟨s, ⟨⟩⟩, rfl⟩ := hpair.1.2 x
    · by_cases hsi : s = i
      · subst hsi; exact ⟨u r, hmemS hri, huir⟩
      · exact absurd (hmemS hsi) hx
    · dsimp
      by_cases hsi : s = i
      · subst hsi; exact ⟨u j, hmemS hne, hadj⟩
      · exact ⟨u s, hmemS hsi, hTG ((hpair.2 s (u s)).mpr rfl)⟩
  have hScard : S.card ≤ k - 1 := Finset.card_image_le.trans_eq
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin])
  have hle := G.dominationNumber_le_of_isDominatingSet hS_dom; omega

private lemma false_of_adj_ell_ell_of_adj_base {V : Type*} [Fintype V] {G T : SimpleGraph V}
    {k : ℕ} (hk : 3 ≤ k) (hTG : T ≤ G) (hdom : G.dominationNumber = k)
    {u ℓ : Fin k → V} (hpair : IsCoronaPairing T k u ℓ)
    {a b r : Fin k} (hab : a ≠ b) (hra : r ≠ a) (hrb : r ≠ b)
    (hℓab : G.Adj (ℓ a) (ℓ b)) (hbr : (T.comap u).Adj b r) : False := by
  classical
  let S : Finset V := insert (ℓ a) ((Finset.univ \ ({a, b} : Finset (Fin k))).image u)
  have hmemS : ∀ {s : Fin k}, s ≠ a → s ≠ b → u s ∈ (S : Set V) := fun ha hb ↦
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem u (by simp [ha, hb])))
  have hS_dom : G.IsDominatingSet (S : Set V) := fun x hx ↦ by
    obtain ⟨s | ⟨s, ⟨⟩⟩, rfl⟩ := hpair.1.2 x
    · by_cases hsa : s = a
      · subst hsa; exact ⟨ℓ s, by simp [S], (hTG ((hpair.2 s (u s)).mpr rfl)).symm⟩
      · by_cases hsb : s = b
        · subst hsb; exact ⟨u r, hmemS hra hrb, hTG hbr⟩
        · exact absurd (hmemS hsa hsb) hx
    · dsimp
      by_cases hsa : s = a
      · subst hsa; exact absurd (by simp [S]) hx
      · by_cases hsb : s = b
        · subst hsb; exact ⟨ℓ a, by simp [S], hℓab.symm⟩
        · exact ⟨u s, hmemS hsa hsb, hTG ((hpair.2 s (u s)).mpr rfl)⟩
  have hAB : (Finset.univ \ ({a, b} : Finset (Fin k))).card = k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, Finset.card_pair hab]
  have hScard : S.card ≤ k - 1 := by
    calc S.card ≤ ((Finset.univ \ ({a, b} : Finset (Fin k))).image u).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ \ ({a, b} : Finset (Fin k))).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = (k - 2) + 1 := by rw [hAB]
      _ = k - 1 := by omega
  have hle := G.dominationNumber_le_of_isDominatingSet hS_dom; omega

/-- **Fink–Jacobson–Kinch–Roberts (1985) and Payan–Xuong (1982)**: a finite connected graph `G`
satisfies $2\gamma(G) = |V(G)|$ if and only if `G` is isomorphic to either the $4$-cycle
`SimpleGraph.cycleGraph 4` or the unit-fiber corona `H.corona (⊥ : SimpleGraph Unit)` of a
connected graph `H : SimpleGraph (Fin k)`. -/
theorem Connected.two_mul_dominationNumber_eq_card_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    2 * G.dominationNumber = Fintype.card V ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph 4) ∨
        ∃ (k : ℕ) (H : SimpleGraph (Fin k)),
          H.Connected ∧ Nonempty (G ≃g H.corona (⊥ : SimpleGraph Unit)) := by
  refine ⟨fun hdom ↦ ?_, ?_⟩
  · classical
    have : Nonempty V := hG.nonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    obtain ⟨k, hdom_k⟩ : ∃ k : ℕ, G.dominationNumber = k := ⟨G.dominationNumber, rfl⟩
    have hcard : Fintype.card V = 2 * k := hdom_k ▸ hdom.symm
    have hk1 : 1 ≤ k := by omega
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hT_iso : T.IsIsolateFree := fun x ↦ by
      obtain ⟨y, hyx⟩ := exists_ne x
      obtain ⟨wlk⟩ := hT.connected x y
      cases wlk with
      | nil => exact absurd rfl hyx.symm
      | cons hstep _ => exact ⟨_, hstep⟩
    have hT_le : k ≤ T.dominationNumber := by
      obtain ⟨S, hSdom, hScard⟩ := T.exists_isDominatingSet_card_eq_dominationNumber
      exact hdom_k ▸ hScard ▸ G.dominationNumber_le_of_isDominatingSet (hSdom.of_le hTG)
    have hT_ore := hT_iso.two_mul_dominationNumber_le_card
    have hT_dom : T.dominationNumber = k := by omega
    obtain ⟨u, ℓ, hpair⟩ := exists_coronaPairing_of_isAcyclic_isIsolateFree k
      hT.isAcyclic hT_iso hT_dom hcard
    have hH₀_conn : (T.comap u).Connected :=
      connected_of_connected_corona_bot_unit (hpair.isoCorona.connected_iff.mp hT.connected)
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have hpairG : IsCoronaPairing G 1 u ℓ := ⟨hpair.1, fun i x ↦ by
        fin_cases i
        obtain ⟨j | ⟨j, ⟨⟩⟩, rfl⟩ := hpair.1.2 x <;> fin_cases j
        · exact iff_of_true (hTG ((hpair.2 0 (u 0)).mpr rfl)) rfl
        · exact iff_of_false (G.loopless.irrefl _) (hpair.u_ne_ell 0 0).symm⟩
      exact Or.inr ⟨1, G.comap u,
        connected_of_connected_corona_bot_unit (hpairG.isoCorona.connected_iff.mp hG),
        ⟨hpairG.isoCorona⟩⟩
    · by_cases hk_eq2 : k = 2
      · subst hk_eq2
        have hnot01 : ¬ G.Adj (ℓ 0) (u 1) :=
          not_adj_ell_u_of_ne le_rfl hTG hdom_k hpair hH₀_conn (by decide)
        have hnot10 : ¬ G.Adj (ℓ 1) (u 0) :=
          not_adj_ell_u_of_ne le_rfl hTG hdom_k hpair hH₀_conn (by decide)
        by_cases hℓ01 : G.Adj (ℓ 0) (ℓ 1)
        · have hu01 : G.Adj (u 0) (u 1) := by
            obtain ⟨wlk⟩ := hH₀_conn 0 1
            cases wlk with
            | cons hstep _ =>
              rename_i z _; fin_cases z
              · exact absurd hstep ((T.comap u).loopless.irrefl 0)
              · exact hTG hstep
          have hℓ0u0 : G.Adj (ℓ 0) (u 0) := hTG ((hpair.2 0 (u 0)).mpr rfl)
          have hℓ1u1 : G.Adj (ℓ 1) (u 1) := hTG ((hpair.2 1 (u 1)).mpr rfl)
          let φ : Fin 4 → V
            | 0 => u 0
            | 1 => u 1
            | 2 => ℓ 1
            | 3 => ℓ 0
          have hφ_surj : Function.Surjective φ := fun x ↦ by
            obtain ⟨i | ⟨i, ⟨⟩⟩, rfl⟩ := hpair.1.2 x <;> fin_cases i
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨3, rfl⟩
            · exact ⟨2, rfl⟩
          have hφ_bij : Function.Bijective φ :=
            (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, by simp [hcard]⟩
          refine Or.inl ⟨SimpleGraph.Iso.symm
            { toEquiv := Equiv.ofBijective φ hφ_bij
              map_rel_iff' := fun {a b} ↦ ?_ }⟩
          simp only [Equiv.ofBijective_apply]
          fin_cases a <;> fin_cases b <;> dsimp [φ]
          · exact iff_of_false (G.loopless.irrefl _) (by decide)
          · exact iff_of_true hu01 (by decide)
          · exact iff_of_false (fun h ↦ hnot10 h.symm) (by decide)
          · exact iff_of_true hℓ0u0.symm (by decide)
          · exact iff_of_true hu01.symm (by decide)
          · exact iff_of_false (G.loopless.irrefl _) (by decide)
          · exact iff_of_true hℓ1u1.symm (by decide)
          · exact iff_of_false (fun h ↦ hnot01 h.symm) (by decide)
          · exact iff_of_false hnot10 (by decide)
          · exact iff_of_true hℓ1u1 (by decide)
          · exact iff_of_false (G.loopless.irrefl _) (by decide)
          · exact iff_of_true hℓ01.symm (by decide)
          · exact iff_of_true hℓ0u0 (by decide)
          · exact iff_of_false hnot01 (by decide)
          · exact iff_of_true hℓ01 (by decide)
          · exact iff_of_false (G.loopless.irrefl _) (by decide)
        · have hpairG : IsCoronaPairing G 2 u ℓ := ⟨hpair.1, fun i x ↦ by
            obtain ⟨j | ⟨j, ⟨⟩⟩, rfl⟩ := hpair.1.2 x <;> dsimp
            · fin_cases i <;> fin_cases j
              · exact iff_of_true (hTG ((hpair.2 0 (u 0)).mpr rfl)) rfl
              · exact iff_of_false hnot01 (fun h ↦ by simpa using hpair.u_injective h)
              · exact iff_of_false hnot10 (fun h ↦ by simpa using hpair.u_injective h)
              · exact iff_of_true (hTG ((hpair.2 1 (u 1)).mpr rfl)) rfl
            · fin_cases i <;> fin_cases j
              · exact iff_of_false (G.loopless.irrefl _) (hpair.u_ne_ell 0 0).symm
              · exact iff_of_false hℓ01 (hpair.u_ne_ell 0 1).symm
              · exact iff_of_false (fun h ↦ hℓ01 h.symm) (hpair.u_ne_ell 1 0).symm
              · exact iff_of_false (G.loopless.irrefl _) (hpair.u_ne_ell 1 1).symm⟩
          exact Or.inr ⟨2, G.comap u,
            connected_of_connected_corona_bot_unit (hpairG.isoCorona.connected_iff.mp hG),
            ⟨hpairG.isoCorona⟩⟩
      · have hk3 : 3 ≤ k := by omega
        have hpairG : IsCoronaPairing G k u ℓ := ⟨hpair.1, fun i x ↦ by
          refine ⟨fun hadj ↦ ?_, fun hx ↦ hx ▸ hTG ((hpair.2 i (u i)).mpr rfl)⟩
          obtain ⟨j | ⟨j, ⟨⟩⟩, rfl⟩ := hpair.1.2 x <;> dsimp at hadj ⊢
          · by_cases hji : j = i
            · exact congrArg u hji
            · exact absurd hadj (not_adj_ell_u_of_ne (by omega) hTG hdom_k hpair hH₀_conn hji)
          · exfalso
            have hij : i ≠ j := fun h ↦ G.loopless.irrefl (ℓ i) (h ▸ hadj)
            have hw_ex : ∃ w : Fin k, w ∉ ({i, j} : Finset (Fin k)) := by
              by_contra hall; push Not at hall
              have h2 : ({i, j} : Finset (Fin k)).card = k := by
                rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_fin]
              have hle2 : ({i, j} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
              omega
            obtain ⟨w, hw⟩ := hw_ex
            obtain ⟨wlk⟩ := hH₀_conn i w
            obtain ⟨d, _, hd1, hd2⟩ := wlk.exists_boundary_dart
              (({i, j} : Finset (Fin k)) : Set (Fin k)) (by simp) (by simpa using hw)
            have hdr : d.snd ≠ i ∧ d.snd ≠ j := by simpa [not_or] using hd2
            rcases (by simpa using hd1 : d.fst = i ∨ d.fst = j) with hdi | hdj
            · exact false_of_adj_ell_ell_of_adj_base hk3 hTG hdom_k hpair hij.symm hdr.2 hdr.1
                hadj.symm (hdi ▸ d.adj)
            · exact false_of_adj_ell_ell_of_adj_base hk3 hTG hdom_k hpair hij hdr.1 hdr.2
                hadj (hdj ▸ d.adj)⟩
        exact Or.inr ⟨k, G.comap u,
          connected_of_connected_corona_bot_unit (hpairG.isoCorona.connected_iff.mp hG),
          ⟨hpairG.isoCorona⟩⟩
  · rintro (h | ⟨k, H, _, ⟨e⟩⟩)
    · obtain ⟨e⟩ := h
      rw [e.dominationNumber_eq, dominationNumber_cycleGraph_four,
        Fintype.card_congr e.toEquiv, Fintype.card_fin]
    · rw [e.dominationNumber_eq, Fintype.card_congr e.toEquiv]
      exact two_mul_dominationNumber_corona_bot_unit H

end CaseOne

/-! ### 4. Sharpness for $1 < c \le 2$ -/

section OneToTwo

/-- For $1 < c \le 2$, every $c$-SDF `f` of `treeChain p s` has block weight at least
$\min(p + 1, cp)$ on every block `l : Fin s`. -/
theorem IsSelfDominating.min_le_blockWeight_of_one_to_two {p s : ℕ} {c : ℝ≥0∞}
    (hc₁ : 1 < c) (hc₂ : c ≤ 2) {f : TreeChainVert p s → ℝ≥0∞}
    (hf : IsSelfDominating (treeChain p s) c f) (l : Fin s) :
    min ((p : ℝ≥0∞) + 1) (c * p) ≤ blockWeight f l := by
  rw [blockWeight_eq_add_sum_arms]
  by_cases hroot : 1 ≤ f (l, .root)
  · refine (min_le_left _ _).trans ?_
    have harm : ∀ i : Fin p, 1 ≤ f (l, .arm i 0) + f (l, .arm i 1) := fun i ↦ by
      rcases hf (l, .arm i 1) with hc_arm | ⟨v, hadj, hfv⟩
      · exact (hc₁.le.trans hc_arm).trans le_add_self
      · rw [treeChain_adj_arm_one_iff] at hadj; subst hadj
        exact hfv.trans le_self_add
    calc (p : ℝ≥0∞) + 1 = 1 + ∑ _i : Fin p, 1 := by simp [add_comm]
      _ ≤ f (l, .root) + ∑ i : Fin p, (f (l, .arm i 0) + f (l, .arm i 1)) :=
          add_le_add hroot (Finset.sum_le_sum fun i _ ↦ harm i)
  · refine (min_le_right _ _).trans ?_
    have harm : ∀ i : Fin p, c ≤ f (l, .arm i 0) + f (l, .arm i 1) := fun i ↦ by
      rcases hf (l, .arm i 0) with h0c | ⟨v, hadj, hfv⟩
      · exact h0c.trans le_self_add
      · rcases treeChain_adj_arm_zero_iff.mp hadj with rfl | rfl
        · exact absurd hfv hroot
        · rcases hf (l, .arm i 1) with h1c | ⟨w, hadj', hfw⟩
          · exact h1c.trans le_add_self
          · rw [treeChain_adj_arm_one_iff] at hadj'; subst hadj'
            exact hc₂.trans ((by norm_num : (2 : ℝ≥0∞) = 1 + 1) ▸ add_le_add hfw hfv)
    calc c * p = ∑ _i : Fin p, c := by simp [mul_comm]
      _ ≤ ∑ i : Fin p, (f (l, .arm i 0) + f (l, .arm i 1)) :=
          Finset.sum_le_sum fun i _ ↦ harm i
      _ ≤ f (l, .root) + ∑ i : Fin p, (f (l, .arm i 0) + f (l, .arm i 1)) := le_add_self

/-- For $1 < c \le 2$, every $\gamma^c$-function `f` of `treeChain p s` satisfies
$\min(p + 1, cp) \le \sum_{u \in V(L_p^l)} f(u)$ on every block `l : Fin s`. -/
theorem IsMinSelfDominating.min_le_blockWeight_of_one_to_two {p s : ℕ} {c : ℝ≥0∞}
    (hc₁ : 1 < c) (hc₂ : c ≤ 2) {f : TreeChainVert p s → ℝ≥0∞}
    (hf : IsMinSelfDominating (treeChain p s) c f) (l : Fin s) :
    min ((p : ℝ≥0∞) + 1) (c * p) ≤ blockWeight f l :=
  hf.1.min_le_blockWeight_of_one_to_two hc₁ hc₂ l

private lemma one_lt_nat_add_two_div_succ (m : ℕ) :
    1 < (m + 2 : ℝ≥0∞) / (m + 1) :=
  (ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity))
    (Or.inl (by simp [ENNReal.add_eq_top]))).mpr (by norm_cast; omega)

private lemma nat_succ_div_le_two {m : ℕ} (hm : 1 ≤ m) :
    (m + 1 : ℝ≥0∞) / m ≤ 2 :=
  ENNReal.div_le_of_le_mul (by norm_cast; omega)

/-- Exact evaluation of $\gamma^c(T_{m+1}^s)$ for $m \ge 1$ and
$\frac{m+2}{m+1} < c \le \frac{(2m+1)(m+2)}{(2m+3)m}$:
$\gamma^c(T_{m+1}^s) = \frac{m+2}{2m+3}|V(T_{m+1}^s)|$. -/
theorem selfDominationNumber_treeChain_one_to_two_left {m s : ℕ} {c : ℝ≥0∞} (hm : 1 ≤ m)
    (hc₁ : (m + 2 : ℝ≥0∞) / (m + 1) < c)
    (hc₂ : c ≤ ((2 * m + 1) * (m + 2)) / ((2 * m + 3) * m)) :
    selfDominationNumber (treeChain (m + 1) s) c =
      ((m + 2 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card (TreeChainVert (m + 1) s) : ℝ≥0∞) := by
  have h1lt : 1 < c := (one_lt_nat_add_two_div_succ m).trans hc₁
  have hle2 : c ≤ 2 :=
    hc₂.trans ((one_to_two_interval_midpoint_lt_right hm).le.trans (nat_succ_div_le_two hm))
  have hcm : ((m + 1 : ℕ) : ℝ≥0∞) + 1 ≤ c * ((m + 1 : ℕ) : ℝ≥0∞) := by
    have hlt : (m + 2 : ℝ≥0∞) < c * (m + 1) :=
      (ENNReal.div_lt_iff (Or.inl (by positivity))
        (Or.inl (by simp [ENNReal.add_eq_top]))).mp hc₁
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hlt.le
  have hrhs : ((m + 2 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card (TreeChainVert (m + 1) s) : ℝ≥0∞) =
      (s : ℝ≥0∞) * (((m + 1 : ℕ) : ℝ≥0∞) + 1) := by
    rw [card_treeChainVert, show 2 * (m + 1) + 1 = 2 * m + 3 by ring,
      show ((m + 1 : ℕ) : ℝ≥0∞) + 1 = (m + 2 : ℝ≥0∞) by push_cast; ring]
    simpa [Nat.cast_add, Nat.cast_mul] using
      div_mul_nat_mul_cancel (m + 2 : ℝ≥0∞) s (2 * m + 3) (by omega)
  rw [hrhs]
  refine le_antisymm (selfDominationNumber_treeChain_le_mul_succ (by omega) s c)
    (mul_le_selfDominationNumber_treeChain fun hf l ↦ ?_)
  have hmin := hf.min_le_blockWeight_of_one_to_two h1lt hle2 l
  rwa [min_eq_left hcm] at hmin

/-- For every integer $m \ge 1$ and $\frac{m+2}{m+1} < c \le \frac{(2m+1)(m+2)}{(2m+3)m}$, there
exist arbitrarily large finite connected graphs achieving $\gamma^c(G) = \frac{m+2}{2m+3}|V(G)|$.
-/
theorem exists_infinite_connected_eq_case4 {m : ℕ} {c : ℝ≥0∞} (hm : 1 ≤ m)
    (hc₁ : (m + 2 : ℝ≥0∞) / (m + 1) < c)
    (hc₂ : c ≤ ((2 * m + 1) * (m + 2)) / ((2 * m + 3) * m)) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ 3 ≤ n ∧ G.Connected ∧
        selfDominationNumber G c = ((m + 2 : ℝ≥0∞) / (2 * m + 3)) * n :=
  exists_fin_graph_of_treeChain (p := m + 1) (by omega)
    (fun _ ↦ selfDominationNumber_treeChain_one_to_two_left hm hc₁ hc₂) N

/-- Exact evaluation of $\gamma^c(T_m^s)$ for $m \ge 1$ and
$\frac{(2m+1)(m+2)}{(2m+3)m} < c \le \frac{m+1}{m}$:
$\gamma^c(T_m^s) = \frac{cm}{2m+1}|V(T_m^s)|$. -/
theorem selfDominationNumber_treeChain_one_to_two_right {m s : ℕ} {c : ℝ≥0∞} (hm : 1 ≤ m)
    (hc₁ : ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) < c)
    (hc₂ : c ≤ (m + 1) / m) :
    selfDominationNumber (treeChain m s) c =
      (c * m / (2 * m + 1)) * (Fintype.card (TreeChainVert m s) : ℝ≥0∞) := by
  have h1lt : 1 < c :=
    ((one_lt_nat_add_two_div_succ m).trans (one_to_two_interval_left_lt_midpoint hm)).trans hc₁
  have hle2 : c ≤ 2 := hc₂.trans (nat_succ_div_le_two hm)
  have hcm : c * (m : ℝ≥0∞) ≤ (m : ℝ≥0∞) + 1 := ENNReal.mul_le_of_le_div hc₂
  have hrhs : (c * m / (2 * m + 1)) * (Fintype.card (TreeChainVert m s) : ℝ≥0∞) =
      (s : ℝ≥0∞) * (c * m) := by
    rw [card_treeChainVert]
    simpa [Nat.cast_add, Nat.cast_mul] using
      div_mul_nat_mul_cancel (c * m) s (2 * m + 1) (by omega)
  rw [hrhs]
  refine le_antisymm (selfDominationNumber_treeChain_le_mul_param_mul hm s h1lt.le)
    (mul_le_selfDominationNumber_treeChain fun hf l ↦ ?_)
  have hmin := hf.min_le_blockWeight_of_one_to_two h1lt hle2 l
  rwa [min_eq_right hcm] at hmin

/-- For every integer $m \ge 1$ and $\frac{(2m+1)(m+2)}{(2m+3)m} < c \le \frac{m+1}{m}$, there
exist arbitrarily large finite connected graphs achieving $\gamma^c(G) = \frac{cm}{2m+1}|V(G)|$. -/
theorem exists_infinite_connected_eq_case5 {m : ℕ} {c : ℝ≥0∞} (hm : 1 ≤ m)
    (hc₁ : ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) < c)
    (hc₂ : c ≤ (m + 1) / m) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ 3 ≤ n ∧ G.Connected ∧
        selfDominationNumber G c = (c * m / (2 * m + 1)) * n :=
  exists_fin_graph_of_treeChain (p := m) hm
    (fun _ ↦ selfDominationNumber_treeChain_one_to_two_right hm hc₁ hc₂) N

end OneToTwo

/-! ### 5. Sharpness for $c \ge 2$ (Including $c = \infty$) -/

section GtTwo

private lemma two_le_blockWeight_treeChain_one {s : ℕ} {c : ℝ≥0∞} (hc : 2 ≤ c)
    {f : TreeChainVert 1 s → ℝ≥0∞} (hf : IsSelfDominating (treeChain 1 s) c f) (l : Fin s) :
    2 ≤ blockWeight f l := by
  rw [blockWeight_eq_add_sum_arms, Fin.sum_univ_one]
  by_cases hroot : 1 ≤ f (l, .root)
  · have harm : 1 ≤ f (l, .arm 0 0) + f (l, .arm 0 1) := by
      rcases hf (l, .arm 0 1) with hc_arm | ⟨v, hadj, hfv⟩
      · exact (((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hc).trans hc_arm).trans le_add_self
      · rw [treeChain_adj_arm_one_iff] at hadj; subst hadj
        exact hfv.trans le_self_add
    exact (by norm_num : (2 : ℝ≥0∞) = 1 + 1) ▸ add_le_add hroot harm
  · have harm : 2 ≤ f (l, .arm 0 0) + f (l, .arm 0 1) := by
      rcases hf (l, .arm 0 0) with h0c | ⟨v, hadj, hfv⟩
      · exact (hc.trans h0c).trans le_self_add
      · rcases treeChain_adj_arm_zero_iff.mp hadj with rfl | rfl
        · exact absurd hfv hroot
        · rcases hf (l, .arm 0 1) with h1c | ⟨w, hadj', hfw⟩
          · exact (hc.trans h1c).trans le_add_self
          · rw [treeChain_adj_arm_one_iff] at hadj'; subst hadj'
            exact (by norm_num : (2 : ℝ≥0∞) = 1 + 1) ▸ add_le_add hfw hfv
    exact harm.trans le_add_self

/-- For every parameter `2 ≤ c` in `ℝ≥0∞` (including `c = ⊤`),
$\gamma^c(T_1^s) = \frac{2}{3}|V(T_1^s)|$. -/
theorem selfDominationNumber_treeChain_one_ge_two {s : ℕ} {c : ℝ≥0∞} (hc : 2 ≤ c) :
    selfDominationNumber (treeChain 1 s) c =
      (2 / 3 : ℝ≥0∞) * (Fintype.card (TreeChainVert 1 s) : ℝ≥0∞) := by
  have hrhs : (2 / 3 : ℝ≥0∞) * (Fintype.card (TreeChainVert 1 s) : ℝ≥0∞) =
      (s : ℝ≥0∞) * 2 := by
    rw [card_treeChainVert, show 2 * 1 + 1 = 3 by ring]
    simpa using div_mul_nat_mul_cancel (2 : ℝ≥0∞) s 3 (by omega)
  rw [hrhs]
  exact le_antisymm
    ((selfDominationNumber_treeChain_le_mul_succ le_rfl s c).trans_eq (by norm_num))
    (mul_le_selfDominationNumber_treeChain fun hf l ↦ two_le_blockWeight_treeChain_one hc hf l)

/-- For every parameter $c > 2$ in `ℝ≥0∞` (including $c = \infty$), there exist arbitrarily large
finite connected graphs achieving $\gamma^c(G) = \frac{2}{3}|V(G)|$. -/
theorem exists_infinite_connected_eq_case6 {c : ℝ≥0∞} (hc : 2 < c) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ 3 ≤ n ∧ G.Connected ∧ selfDominationNumber G c = (2 / 3 : ℝ≥0∞) * n :=
  exists_fin_graph_of_treeChain (p := 1) le_rfl
    (fun _ ↦ selfDominationNumber_treeChain_one_ge_two hc.le) N

end GtTwo

/-! ### 6. Sharpness on Paths for $0 < c \le \frac{1}{3}$ -/

section SubThird

/-- For every finite simple graph `G` of maximum degree at most `2` and every parameter `c` with
`0 < c` and `c ≤ 1 / 3`, $\gamma^c(G) = c|V(G)|$. -/
theorem selfDominationNumber_eq_mul_card_of_ncard_neighborSet_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ 2) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc₁ : c ≤ 1 / 3) :
    selfDominationNumber G c = c * (Fintype.card V : ℝ≥0∞) := by
  classical
  have hc_lt1 : c < 1 := hc₁.trans_lt (ENNReal.div_lt_of_lt_mul (by norm_num))
  have h3c : 3 * c ≤ 1 := (by gcongr : 3 * c ≤ 3 * (1 / 3 : ℝ≥0∞)).trans_eq
    (ENNReal.mul_div_cancel (by norm_num) (by simp))
  let A : Finset ℝ≥0∞ := {0, 1, c}
  let toFun : (V → A) → V → ℝ≥0∞ := fun g u ↦ (g u).1
  let ℱ : Finset (V → A) := Finset.univ.filter fun g ↦ IsMinSelfDominating G c (toFun g)
  have hℱne : ℱ.Nonempty := by
    obtain ⟨f₀, hf₀, hmem₀⟩ := exists_isMinSelfDominating_range_subset G c
    exact ⟨fun u ↦ ⟨f₀ u, by rcases hmem₀ u with h | h | h <;> simp [A, h]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
  let cCount (g : V → A) : ℕ := (Finset.univ.filter fun u : V ↦ (g u).1 = c).card
  obtain ⟨g, hg_mem, hg_max⟩ := Finset.exists_max_image ℱ cCount hℱne
  let f : V → ℝ≥0∞ := toFun g
  have hf : IsMinSelfDominating G c f := (Finset.mem_filter.mp hg_mem).2
  have hrange : ∀ u : V, f u = 0 ∨ f u = 1 ∨ f u = c := fun u ↦ by
    simpa only [A, Finset.mem_insert, Finset.mem_singleton] using (g u).2
  suffices hall : ∀ u : V, f u = c by
    rw [← hf.2, weight_def, Finset.sum_congr rfl fun u _ ↦ hall u]; simp [mul_comm]
  by_contra hnot_all; push Not at hnot_all
  obtain ⟨u₀, hu₀⟩ := hnot_all
  have hex1 : ∃ x : V, f x = 1 := by
    rcases hrange u₀ with h0 | h1 | hc_eq
    · rcases hf.1 u₀ with hle | ⟨x, _, hfx⟩
      · rw [h0] at hle; exact absurd (hle.trans_lt hc₀) (lt_irrefl c)
      · rcases hrange x with hx0 | hx1 | hxc
        · rw [hx0] at hfx; exact absurd hfx (by simp)
        · exact ⟨x, hx1⟩
        · rw [hxc] at hfx; exact absurd (hfx.trans_lt hc_lt1) (lt_irrefl 1)
    · exact ⟨u₀, h1⟩
    · exact absurd hc_eq hu₀
  obtain ⟨x, hfx1⟩ := hex1
  let f' : V → ℝ≥0∞ := fun u ↦
    if u = x then c else if G.Adj x u then max (f u) c else f u
  have hf'_mem : ∀ u : V, f' u ∈ A := fun u ↦ by
    dsimp [f']; split_ifs
    · simp [A]
    · rcases hrange u with h0 | h1 | hc_eq <;> simp [A, *, max_eq_left hc_lt1.le]
    · exact (g u).2
  have hf'_sdf : IsSelfDominating G c f' := fun u ↦ by
    by_cases hux : u = x
    · subst hux; exact Or.inl (by simp [f'])
    · by_cases hxu : G.Adj x u
      · exact Or.inl (by simp [f', hux, hxu])
      · refine (hf.1 u).imp (fun h ↦ by simpa [f', hux, hxu] using h) fun ⟨v, huv, hfv⟩ ↦ ?_
        have hvx : v ≠ x := fun h ↦ hxu (h ▸ huv.symm)
        have hle_fv : f v ≤ f' v := by
          dsimp [f']; split_ifs; exacts [absurd ‹v = x› hvx, le_max_left _ _, le_rfl]
        exact ⟨v, huv, hfv.trans hle_fv⟩
  let N : Finset V := G.neighborFinset x
  have hxN : x ∉ N := by simp [N]
  have hN_card : N.card ≤ 2 := by
    have hnc := hdeg x
    rwa [← G.coe_neighborFinset x, Set.ncard_coe_finset] at hnc
  have hw_le : weight f' ≤ weight f := by
    let R : Finset V := (insert x N)ᶜ
    have huniv : (Finset.univ : Finset V) = insert x N ∪ R := by ext v; simp [R]; tauto
    have hsum_split : ∀ h : V → ℝ≥0∞,
        weight h = (h x + ∑ u ∈ N, h u) + ∑ u ∈ R, h u := fun h ↦ by
      rw [weight_def, huniv, Finset.sum_union disjoint_compl_right, Finset.sum_insert hxN]
    rw [hsum_split f', hsum_split f]
    have hR_eq : ∑ u ∈ R, f' u = ∑ u ∈ R, f u := Finset.sum_congr rfl fun u hu ↦ by
      have hnot : u ≠ x ∧ ¬ G.Adj x u := by simpa [R, N, not_or] using hu
      simp [f', hnot.1, hnot.2]
    rw [hR_eq]
    refine add_le_add ?_ le_rfl
    have hN_le : ∑ u ∈ N, f' u ≤ (∑ u ∈ N, f u) + 2 * c := by
      calc ∑ u ∈ N, f' u
          ≤ ∑ u ∈ N, (f u + c) := Finset.sum_le_sum fun u hu ↦ by
            have hadj : G.Adj x u := (G.mem_neighborFinset x u).mp hu
            simp only [f', (G.ne_of_adj hadj).symm, ↓reduceIte, hadj]
            exact max_le le_self_add le_add_self
        _ = (∑ u ∈ N, f u) + N.card * c := by simp [Finset.sum_add_distrib]
        _ ≤ (∑ u ∈ N, f u) + 2 * c := by gcongr; exact Nat.cast_le.mpr hN_card
    calc f' x + ∑ u ∈ N, f' u
        ≤ c + ((∑ u ∈ N, f u) + 2 * c) := add_le_add (by simp [f']) hN_le
      _ = 3 * c + ∑ u ∈ N, f u := by ring
      _ ≤ 1 + ∑ u ∈ N, f u := add_le_add h3c le_rfl
      _ = f x + ∑ u ∈ N, f u := by rw [hfx1]
  have hf'_min : IsMinSelfDominating G c f' :=
    ⟨hf'_sdf, le_antisymm (hw_le.trans_eq hf.2) (selfDominationNumber_le_of_isSelfDominating
      hf'_sdf)⟩
  let g' : V → A := fun u ↦ ⟨f' u, hf'_mem u⟩
  have hg'_mem : g' ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'_min⟩
  have hsub : (Finset.univ.filter fun u : V ↦ f u = c) ⊂
      (Finset.univ.filter fun u : V ↦ f' u = c) := by
    refine Finset.ssubset_iff_of_subset (fun u hu ↦ ?_) |>.mpr ⟨x, ?_, ?_⟩
    · have hfuc : f u = c := (Finset.mem_filter.mp hu).2
      have hux : u ≠ x := fun h ↦ hc_lt1.ne (hfuc.symm.trans (h ▸ hfx1))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      dsimp [f']; split_ifs; exacts [absurd ‹u = x› hux, by simp [hfuc], hfuc]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [f']⟩
    · exact fun hx_in ↦ hc_lt1.ne ((Finset.mem_filter.mp hx_in).2.symm.trans hfx1)
  exact Nat.not_lt_of_ge (hg_max g' hg'_mem) (Finset.card_lt_card hsub)

private lemma ncard_neighborSet_pathGraph_le_two (n : ℕ) (u : Fin n) :
    ((SimpleGraph.pathGraph n).neighborSet u).ncard ≤ 2 := by
  classical
  let dir : (SimpleGraph.pathGraph n).neighborSet u → Fin 2 :=
    fun v ↦ if u < v.1 then 0 else 1
  have hinj : Function.Injective dir := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    dsimp [dir] at heq
    rw [mem_neighborSet, SimpleGraph.pathGraph_adj] at hv₁ hv₂
    by_cases h1 : u < v₁ <;> by_cases h2 : u < v₂
    · rw [Fin.lt_def] at h1 h2
      have hv : v₁ = v₂ := Fin.ext (by rcases hv₁ with h | h <;> rcases hv₂ with h' | h' <;> omega)
      exact Subtype.ext hv
    · simp [h1, h2] at heq
    · simp [h1, h2] at heq
    · simp only [Fin.lt_def, not_lt] at h1 h2
      have hv : v₁ = v₂ := Fin.ext (by rcases hv₁ with h | h <;> rcases hv₂ with h' | h' <;> omega)
      exact Subtype.ext hv
  calc ((SimpleGraph.pathGraph n).neighborSet u).ncard
      = Nat.card ((SimpleGraph.pathGraph n).neighborSet u) := rfl
    _ ≤ Nat.card (Fin 2) := Nat.card_le_card_of_injective dir hinj
    _ = 2 := by simp

/-- For every `n : ℕ` and every parameter `c` with `0 < c` and `c ≤ 1 / 3`, the path graph
`SimpleGraph.pathGraph n` satisfies $\gamma^c(P_n) = cn$. -/
theorem selfDominationNumber_pathGraph_eq_mul_card (n : ℕ) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc₁ : c ≤ 1 / 3) :
    selfDominationNumber (SimpleGraph.pathGraph n) c = c * (n : ℝ≥0∞) := by
  simpa using selfDominationNumber_eq_mul_card_of_ncard_neighborSet_le_two
    (SimpleGraph.pathGraph n) (ncard_neighborSet_pathGraph_le_two n) hc₀ hc₁

/-- For every `n ≥ 1` and `0 < c ≤ 1 / 3`, `SimpleGraph.pathGraph n` is connected and achieves
$\gamma^c(P_n) = cn$. -/
theorem connected_and_selfDominationNumber_pathGraph_eq_mul_card {n : ℕ} (hn : 1 ≤ n) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc₁ : c ≤ 1 / 3) :
    (SimpleGraph.pathGraph n).Connected ∧
      selfDominationNumber (SimpleGraph.pathGraph n) c = c * (n : ℝ≥0∞) :=
  ⟨SimpleGraph.connected_pathGraph.mpr (by omega),
    selfDominationNumber_pathGraph_eq_mul_card n hc₀ hc₁⟩

/-- For every parameter `0 < c ≤ 1 / 3`, there exist arbitrarily large connected path graphs
`SimpleGraph.pathGraph n` achieving $\gamma^c(P_n) = cn$. -/
theorem exists_infinite_connected_eq_mul_card {c : ℝ≥0∞} (hc₀ : 0 < c) (hc₁ : c ≤ 1 / 3)
    (N : ℕ) :
    ∃ n ≥ N, 1 ≤ n ∧ (SimpleGraph.pathGraph n).Connected ∧
      selfDominationNumber (SimpleGraph.pathGraph n) c = c * (n : ℝ≥0∞) := by
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  exact ⟨n, le_max_left N 1, hn1,
    connected_and_selfDominationNumber_pathGraph_eq_mul_card hn1 hc₀ hc₁⟩

end SubThird

end Papers.arxiv_2101_04349
