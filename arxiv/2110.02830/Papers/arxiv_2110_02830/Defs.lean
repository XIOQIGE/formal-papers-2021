module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugyani Mahapatra, Manikandan Narayanan, N
   S Narayanaswamy, "Parameterized Algorithms for the Steiner Arborescence Problem on a
   Hypercube", arXiv:2110.02830, https://arxiv.org/abs/2110.02830. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.InformationTheory.Hamming
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Directed Hypercube and Steiner Arborescence Definitions

Core mathematical definitions and structural API for the Minimum Steiner Arborescence (MSA)
problem on the directed `m`-dimensional hypercube `Q⃗_m` from Mahapatra, Narayanan,
Narayanaswamy, and Ramamoorthi (`arXiv:2110.02830`, Sections 1–2).

## Main definitions

* `Papers.arxiv_2110_02830.QVertex`: hypercube vertices `{0, 1}^m` (`Fin m → Bool`).
* `Papers.arxiv_2110_02830.zeroVertex`, `Papers.arxiv_2110_02830.unitVertex`,
  `Papers.arxiv_2110_02830.level`: the root `0^m`, level-1 vertices, and Hamming level.
* `Papers.arxiv_2110_02830.directedHypercube`: the directed `m`-hypercube `Q⃗_m`, oriented from
  lower level to higher level along `SimpleGraph.hypercubeGraph m`.
* `Papers.arxiv_2110_02830.IsAncestor`, `Papers.arxiv_2110_02830.ancestors`,
  `Papers.arxiv_2110_02830.parents`, `Papers.arxiv_2110_02830.descendants`,
  `Papers.arxiv_2110_02830.children`, `Papers.arxiv_2110_02830.lca`: partial-order and
  least-common-ancestor definitions (`main.tex:391-402`).
* `Papers.arxiv_2110_02830.osePath`: Ordered Star Expansion path (`main.tex:382-389`).
* `Papers.arxiv_2110_02830.SteinerArborescence`: valid Steiner arborescences rooted at `r`
  spanning `R` in `Q⃗_m`, formalized via `Digraph.IsOutArborescence`.
* `Papers.arxiv_2110_02830.optCostFrom`, `Papers.arxiv_2110_02830.optCost`,
  `Papers.arxiv_2110_02830.optSteinerNodes`, `Papers.arxiv_2110_02830.optPenalty`,
  `Papers.arxiv_2110_02830.HasAssumption1`, `Papers.arxiv_2110_02830.maxLevel`: optimal cost,
  parameters `p_opt` and `q_opt`, standing Assumption 1 (`main.tex:554-557`), and maximum level.

## Main results

* `Papers.arxiv_2110_02830.isAncestor_iff_reflTransGen`: bitwise dominance equals directed
  reachability in `Q⃗_m`.
* `Papers.arxiv_2110_02830.SteinerArborescence.cost_eq_verts_card_sub_one`: the number of edges
  equals `|V(T)| - 1`.
* `Papers.arxiv_2110_02830.exists_arborescence_of_arcs`: extracting a valid Steiner
  arborescence from any finite set of arcs of `Q⃗_m` reaching all terminals.
* `Papers.arxiv_2110_02830.SteinerArborescence.sum_mutationCount_eq_cost`: summing character
  mutation counts recovers `COST(T)`.
-/

public section

namespace Papers.arxiv_2110_02830

/-! ### Vertices, Levels, and Bitwise Operations -/

/-- A vertex of the `m`-dimensional hypercube `{0, 1}^m`. -/
abbrev QVertex (m : ℕ) : Type := Fin m → Bool

/-- The all-zeros root vertex `0^m` of `Q⃗_m`. -/
@[expose] def zeroVertex (m : ℕ) : QVertex m := fun _ ↦ false

/-- The level-1 vertex of `Q⃗_m` having `true` solely at bit `c`. -/
@[expose] def unitVertex (m : ℕ) (c : Fin m) : QVertex m :=
  Function.update (zeroVertex m) c true

/-- Bitwise OR of two hypercube vertices. -/
@[expose] def bitOr {m : ℕ} (u v : QVertex m) : QVertex m := fun c ↦ u c || v c

/-- Bitwise AND of two hypercube vertices. -/
@[expose] def bitAnd {m : ℕ} (u v : QVertex m) : QVertex m := fun c ↦ u c && v c

/-- The level `level(v)` of a vertex `v ∈ V(Q⃗_m)`: the number of `1`-bits in `v`. -/
@[expose] def level {m : ℕ} (v : QVertex m) : ℕ :=
  (Finset.univ.filter fun c : Fin m ↦ v c = true).card

@[simp]
theorem zeroVertex_apply {m : ℕ} (c : Fin m) : zeroVertex m c = false := rfl

@[simp]
theorem unitVertex_apply {m : ℕ} (c j : Fin m) :
    unitVertex m c j = decide (j = c) := by
  by_cases h : j = c
  · subst h; simp [unitVertex]
  · simp [unitVertex, h]

@[simp]
theorem bitOr_apply {m : ℕ} (u v : QVertex m) (c : Fin m) :
    bitOr u v c = (u c || v c) := rfl

@[simp]
theorem bitAnd_apply {m : ℕ} (u v : QVertex m) (c : Fin m) :
    bitAnd u v c = (u c && v c) := rfl

/-- `level(v)` equals the Hamming distance `d(0^m, v)`. -/
theorem level_eq_hammingDist_zero {m : ℕ} (v : QVertex m) :
    level v = hammingDist (zeroVertex m) v := by
  simp only [level, hammingDist, zeroVertex_apply]
  congr 1
  ext c
  cases v c <;> simp

@[simp]
theorem level_zero (m : ℕ) : level (zeroVertex m) = 0 := by
  simp [level]

/-- A vertex is at level `0` iff it equals `0^m`. -/
theorem level_eq_zero_iff {m : ℕ} {v : QVertex m} : level v = 0 ↔ v = zeroVertex m := by
  rw [level_eq_hammingDist_zero, hammingDist_eq_zero, eq_comm]

@[simp]
theorem level_unitVertex {m : ℕ} (c : Fin m) : level (unitVertex m c) = 1 := by
  have hset : (Finset.univ.filter fun j : Fin m ↦ unitVertex m c j = true) = {c} := by
    ext j
    simp [unitVertex_apply]
  rw [level, hset, Finset.card_singleton]

/-- Every vertex of `Q⃗_m` has level at most `m`. -/
theorem level_le_dim {m : ℕ} (v : QVertex m) : level v ≤ m := by
  calc level v ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := by simp

/-- Flipping a `0`-bit `c` to `1` increases `level` by `1`. -/
theorem level_update_true {m : ℕ} {u : QVertex m} {c : Fin m} (hc : u c = false) :
    level (Function.update u c true) = level u + 1 := by
  have hset : (Finset.univ.filter fun j : Fin m ↦ Function.update u c true j = true) =
      insert c (Finset.univ.filter fun j : Fin m ↦ u j = true) := by
    ext j
    by_cases hj : j = c
    · subst hj; simp
    · simp [hj]
  have hnotmem : c ∉ Finset.univ.filter fun j : Fin m ↦ u j = true := by simp [hc]
  rw [level, hset, Finset.card_insert_of_notMem hnotmem, level]

/-- Flipping a `1`-bit `c` to `0` decreases `level` by `1`. -/
theorem level_update_false {m : ℕ} {u : QVertex m} {c : Fin m} (hc : u c = true) :
    level (Function.update u c false) + 1 = level u := by
  have hset : (Finset.univ.filter fun j : Fin m ↦ Function.update u c false j = true) =
      (Finset.univ.filter fun j : Fin m ↦ u j = true).erase c := by
    ext j
    by_cases hj : j = c
    · subst hj; simp
    · simp [hj]
  have hmem : c ∈ Finset.univ.filter fun j : Fin m ↦ u j = true := by simp [hc]
  rw [level, hset, level, Finset.card_erase_add_one hmem]

/-! ### The Directed Hypercube `Q⃗_m` -/

/-- The directed `m`-dimensional hypercube `Q⃗_m`: edges of `SimpleGraph.hypercubeGraph m`
oriented from lower level to higher level (`main.tex:169-173`). -/
@[expose] def directedHypercube (m : ℕ) : Digraph (QVertex m) where
  Adj u v := (SimpleGraph.hypercubeGraph m).Adj u v ∧ level v = level u + 1

/-- Adjacency in `Q⃗_m` holds iff `v` is obtained from `u` by flipping one `0`-bit to `1`. -/
theorem directedHypercube_adj_iff_exists_update {m : ℕ} {u v : QVertex m} :
    (directedHypercube m).Adj u v ↔ ∃ c : Fin m, u c = false ∧ v = Function.update u c true := by
  constructor
  · rintro ⟨hadj, hlev⟩
    obtain ⟨c, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj
    cases huc : u c
    · exact ⟨c, huc, by simp⟩
    · have hdec : level (Function.update u c (!u c)) + 1 = level u := by
        simpa [huc] using level_update_false huc
      omega
  · rintro ⟨c, huc, rfl⟩
    refine ⟨?_, level_update_true huc⟩
    exact SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨c, by simp [huc]⟩

/-- Computable decidability of adjacency in `Q⃗_m`. -/
instance instDecidableRelDirectedHypercube (m : ℕ) :
    DecidableRel (directedHypercube m).Adj :=
  fun u v ↦ decidable_of_iff (∃ c : Fin m, u c = false ∧ v = Function.update u c true)
    directedHypercube_adj_iff_exists_update.symm

/-- Every arc `(u, v)` of `Q⃗_m` mutates a unique bit `c` from `false` to `true`. -/
theorem directedHypercube_adj_existsUnique_bit {m : ℕ} {u v : QVertex m}
    (h : (directedHypercube m).Adj u v) :
    ∃! c : Fin m, u c = false ∧ v c = true := by
  obtain ⟨c, huc, rfl⟩ := directedHypercube_adj_iff_exists_update.mp h
  refine ⟨c, ⟨huc, by simp⟩, fun j ⟨huj, hvj⟩ ↦ ?_⟩
  by_contra hne
  simp [Function.update_of_ne hne, huj] at hvj

/-- Along an arc of `Q⃗_m`, all bits are monotone (`u j = true → v j = true`). -/
theorem bit_mono_of_adj {m : ℕ} {u v : QVertex m} (h : (directedHypercube m).Adj u v)
    (j : Fin m) (hu : u j = true) : v j = true := by
  obtain ⟨c, huc, rfl⟩ := directedHypercube_adj_iff_exists_update.mp h
  by_cases hjc : j = c
  · subst hjc; simp
  · simpa [Function.update_of_ne hjc] using hu

/-- Along an arc `(u, v)` of `Q⃗_m`, `level v = level u + 1`. -/
theorem level_eq_add_one_of_adj {m : ℕ} {u v : QVertex m}
    (h : (directedHypercube m).Adj u v) : level v = level u + 1 :=
  h.2

/-- Along an arc `(u, v)` of `Q⃗_m`, `level u < level v`. -/
theorem level_lt_of_adj {m : ℕ} {u v : QVertex m}
    (h : (directedHypercube m).Adj u v) : level u < level v := by
  have := h.2; omega

/-- Every arc `(u, v)` of `Q⃗_m` has unit Hamming distance. -/
theorem hammingDist_eq_one_of_adj {m : ℕ} {u v : QVertex m}
    (h : (directedHypercube m).Adj u v) : hammingDist u v = 1 :=
  SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mp h.1

/-- `Q⃗_m` is acyclic (a DAG). -/
theorem directedHypercube_acyclic {m : ℕ} (v : QVertex m) :
    ¬ Relation.TransGen (directedHypercube m).Adj v v := by
  intro h
  have hlt : ∀ {x y : QVertex m}, Relation.TransGen (directedHypercube m).Adj x y →
      level x < level y := by
    intro x y hxy
    induction hxy with
    | single hstep => exact level_lt_of_adj hstep
    | tail _ hstep ih => exact ih.trans (level_lt_of_adj hstep)
  exact Nat.lt_irrefl _ (hlt h)

/-- Arc from `0^m` to `unitVertex m c`. -/
theorem adj_zero_unitVertex {m : ℕ} (c : Fin m) :
    (directedHypercube m).Adj (zeroVertex m) (unitVertex m c) :=
  directedHypercube_adj_iff_exists_update.mpr ⟨c, rfl, rfl⟩

/-! ### Ancestors, Descendants, Parents, Children, and LCA -/

/-- Bitwise ancestor relation in `Q⃗_m`: `u` is an ancestor of `v` iff every `1`-bit of `u` is a
`1`-bit of `v`. -/
@[expose] def IsAncestor {m : ℕ} (u v : QVertex m) : Prop :=
  ∀ c : Fin m, u c = true → v c = true

instance instDecidableRelIsAncestor (m : ℕ) : DecidableRel (@IsAncestor m) :=
  fun _ _ ↦ Fintype.decidableForallFintype

theorem isAncestor_refl {m : ℕ} (u : QVertex m) : IsAncestor u u := fun _ h ↦ h

theorem isAncestor_trans {m : ℕ} {u v w : QVertex m}
    (huv : IsAncestor u v) (hvw : IsAncestor v w) : IsAncestor u w :=
  fun c hc ↦ hvw c (huv c hc)

theorem isAncestor_antisymm {m : ℕ} {u v : QVertex m}
    (huv : IsAncestor u v) (hvu : IsAncestor v u) : u = v := by
  funext c
  cases hu : u c <;> cases hv : v c
  · rfl
  · exact absurd (hvu c hv) (by simp [hu])
  · exact absurd (huv c hu) (by simp [hv])
  · rfl

@[simp]
theorem isAncestor_zero {m : ℕ} (v : QVertex m) : IsAncestor (zeroVertex m) v :=
  fun _ h ↦ Bool.noConfusion h

theorem isAncestor_of_adj {m : ℕ} {u v : QVertex m}
    (h : (directedHypercube m).Adj u v) : IsAncestor u v :=
  fun c hc ↦ bit_mono_of_adj h c hc

theorem level_le_of_isAncestor {m : ℕ} {u v : QVertex m} (h : IsAncestor u v) :
    level u ≤ level v := by
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact h c hc

/-- When `u` is an ancestor of `v`, `d(u, v) = level(v) - level(u)`. -/
theorem hammingDist_eq_level_sub_of_isAncestor {m : ℕ} {u v : QVertex m} (h : IsAncestor u v) :
    hammingDist u v = level v - level u := by
  have hsub : (Finset.univ.filter fun c : Fin m ↦ u c = true) ⊆
      (Finset.univ.filter fun c : Fin m ↦ v c = true) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact h c hc
  have hdiff : (Finset.univ.filter fun c : Fin m ↦ u c ≠ v c) =
      (Finset.univ.filter fun c : Fin m ↦ v c = true) \
        (Finset.univ.filter fun c : Fin m ↦ u c = true) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    cases hu : u c <;> cases hv : v c
    · simp
    · simp
    · exact absurd (h c hu) (by simp [hv])
    · simp
  rw [hammingDist, hdiff, Finset.card_sdiff_of_subset hsub, level, level]

/-- `IsAncestor u v` coincides with directed reachability in `Q⃗_m` (`main.tex:392`). -/
theorem isAncestor_iff_reflTransGen {m : ℕ} {u v : QVertex m} :
    IsAncestor u v ↔ Relation.ReflTransGen (directedHypercube m).Adj u v := by
  constructor
  · intro huv
    suffices ∀ k : ℕ, ∀ x : QVertex m, IsAncestor x v → level v - level x = k →
        Relation.ReflTransGen (directedHypercube m).Adj x v from
      this (level v - level u) u huv rfl
    intro k
    induction k with
    | zero =>
      intro x hxv hdiff
      have hle := level_le_of_isAncestor hxv
      have hcard : level x = level v := by omega
      have hsub : (Finset.univ.filter fun c : Fin m ↦ x c = true) ⊆
          (Finset.univ.filter fun c : Fin m ↦ v c = true) := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hxv c hc
      have heqset := Finset.eq_of_subset_of_card_le hsub hcard.ge
      have hxv_eq : x = v := by
        funext c
        have hmem := Finset.ext_iff.mp heqset c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hx : x c <;> cases hv : v c <;> simp_all
      subst hxv_eq
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro x hxv hdiff
      have hlt : level x < level v := by omega
      have hne : x ≠ v := fun h ↦ by subst h; omega
      have hex : ∃ c : Fin m, x c = false ∧ v c = true := by
        by_contra hall
        push Not at hall
        apply hne
        funext c
        cases hx : x c
        · cases hv : v c
          · rfl
          · exact absurd hv (hall c hx)
        · exact (hxv c hx).symm
      obtain ⟨c, hxc, hvc⟩ := hex
      let x' := Function.update x c true
      have hadj : (directedHypercube m).Adj x x' :=
        directedHypercube_adj_iff_exists_update.mpr ⟨c, hxc, rfl⟩
      have hx'v : IsAncestor x' v := by
        intro j hj
        by_cases hjc : j = c
        · subst hjc; exact hvc
        · exact hxv j (by simpa [x', Function.update_of_ne hjc] using hj)
      have hlev' : level x' = level x + 1 := level_update_true hxc
      exact Relation.ReflTransGen.head hadj (ih x' hx'v (by omega))
  · intro h
    induction h with
    | refl => exact isAncestor_refl _
    | tail _ hstep ih => exact isAncestor_trans ih (isAncestor_of_adj hstep)

/-- The set `Ancestor(t)` of ancestors of `t` in `Q⃗_m` (`main.tex:392`). -/
@[expose] def ancestors {m : ℕ} (t : QVertex m) : Finset (QVertex m) :=
  Finset.univ.filter fun u ↦ IsAncestor u t

/-- The set `Descendant(t)` of descendants of `t` in `Q⃗_m` (`main.tex:393`). -/
@[expose] def descendants {m : ℕ} (t : QVertex m) : Finset (QVertex m) :=
  Finset.univ.filter fun v ↦ IsAncestor t v

/-- The set `parent(t)` of parents of `t` in `Q⃗_m` (`main.tex:392`). -/
@[expose] def parents {m : ℕ} (t : QVertex m) : Finset (QVertex m) :=
  Finset.univ.filter fun u ↦ (directedHypercube m).Adj u t

/-- The set `child(t)` of children of `t` in `Q⃗_m` (`main.tex:393`). -/
@[expose] def children {m : ℕ} (t : QVertex m) : Finset (QVertex m) :=
  Finset.univ.filter fun v ↦ (directedHypercube m).Adj t v

@[simp]
theorem mem_ancestors {m : ℕ} {u t : QVertex m} : u ∈ ancestors t ↔ IsAncestor u t := by
  simp [ancestors]

@[simp]
theorem mem_descendants {m : ℕ} {t v : QVertex m} : v ∈ descendants t ↔ IsAncestor t v := by
  simp [descendants]

@[simp]
theorem mem_parents {m : ℕ} {u t : QVertex m} :
    u ∈ parents t ↔ (directedHypercube m).Adj u t := by
  simp [parents]

@[simp]
theorem mem_children {m : ℕ} {t v : QVertex m} :
    v ∈ children t ↔ (directedHypercube m).Adj t v := by
  simp [children]

/-- A vertex `t` has exactly `level(t)` parents in `Q⃗_m`. -/
theorem card_parents_eq_level {m : ℕ} (t : QVertex m) : (parents t).card = level t := by
  symm
  rw [level, parents]
  refine Finset.card_bij (fun c _ ↦ Function.update t c false) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    refine directedHypercube_adj_iff_exists_update.mpr ⟨c, by simp, ?_⟩
    funext j
    by_cases hj : j = c
    · subst hj; simp [hc]
    · simp [Function.update_of_ne hj]
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    by_contra hne
    have hval := congrFun heq c₁
    simp [Function.update_of_ne hne, hc₁] at hval
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨c, huc, rfl⟩ := directedHypercube_adj_iff_exists_update.mp hu
    refine ⟨c, by simp, ?_⟩
    funext j
    by_cases hj : j = c
    · subst hj; simp [huc]
    · simp [Function.update_of_ne hj]

/-- The least common ancestor `LCA(S)` of a set of nodes `S ⊆ V(Q⃗_m)`, computed by bitwise AND
(`main.tex:395-402`). -/
@[expose] def lca {m : ℕ} (S : Finset (QVertex m)) : QVertex m :=
  fun c ↦ decide (∀ t ∈ S, t c = true)

@[simp]
theorem lca_apply_eq_true {m : ℕ} {S : Finset (QVertex m)} {c : Fin m} :
    lca S c = true ↔ ∀ t ∈ S, t c = true := by
  simp [lca]

theorem lca_apply_eq_false {m : ℕ} {S : Finset (QVertex m)} {c : Fin m} :
    lca S c = false ↔ ∃ t ∈ S, t c = false := by
  simp [lca]

theorem lca_isAncestor {m : ℕ} {S : Finset (QVertex m)} {t : QVertex m} (ht : t ∈ S) :
    IsAncestor (lca S) t :=
  fun _ hc ↦ (lca_apply_eq_true.mp hc) t ht

theorem isAncestor_lca_of_forall {m : ℕ} {S : Finset (QVertex m)} {u : QVertex m}
    (hu : ∀ t ∈ S, IsAncestor u t) : IsAncestor u (lca S) :=
  fun c huc ↦ lca_apply_eq_true.mpr fun t ht ↦ hu t ht c huc

@[simp]
theorem lca_singleton {m : ℕ} (t : QVertex m) : lca {t} = t := by
  funext c
  cases h : t c <;> simp [lca, h]

/-! ### Ordered Star Expansion (`OSE`, `main.tex:382-389`) -/

/-- Auxiliary builder for `osePath` walking from `cur` to `t` along an ordered list of bits. -/
@[expose] def osePathAux {m : ℕ} (cur t : QVertex m) : List (Fin m) → List (QVertex m)
  | [] => [cur]
  | c :: cs =>
    if cur c = false ∧ t c = true then
      cur :: osePathAux (Function.update cur c true) t cs
    else
      osePathAux cur t cs

/-- Ordered Star Expansion path `OSE(t_a, t, f)` from ancestor `t_a` to `t`, mutating differing
characters in the order `f : Fin m ≃ Fin m` (`main.tex:382-389`). -/
@[expose] def osePath {m : ℕ} (t_a t : QVertex m) (f : Fin m ≃ Fin m) : List (QVertex m) :=
  osePathAux t_a t ((List.finRange m).map f)

/-- Directed arc list extracted from a vertex path `[v₀, v₁, ..., v_k]`. -/
@[expose] def pathArcs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | u :: v :: rest => (u, v) :: pathArcs (v :: rest)

private theorem osePathAux_ne_nil {m : ℕ} (cur t : QVertex m) (cs : List (Fin m)) :
    osePathAux cur t cs ≠ [] := by
  induction cs generalizing cur with
  | nil => simp [osePathAux]
  | cons c cs ih =>
    unfold osePathAux
    split_ifs
    · simp
    · exact ih cur

private theorem osePathAux_head {m : ℕ} (cur t : QVertex m) (cs : List (Fin m)) :
    (osePathAux cur t cs).head (osePathAux_ne_nil cur t cs) = cur := by
  induction cs generalizing cur with
  | nil => rfl
  | cons c cs ih =>
    unfold osePathAux
    split_ifs
    · rfl
    · exact ih cur

private theorem osePathAux_last {m : ℕ} (cur t : QVertex m) (cs : List (Fin m))
    (hanc : IsAncestor cur t)
    (hcov : ∀ c : Fin m, cur c = false → t c = true → c ∈ cs) :
    (osePathAux cur t cs).getLast (osePathAux_ne_nil cur t cs) = t := by
  induction cs generalizing cur with
  | nil =>
    simp only [osePathAux, List.getLast_singleton]
    funext c
    cases hc : cur c
    · cases ht : t c
      · rfl
      · exact absurd (hcov c hc ht) (by simp)
    · exact (hanc c hc).symm
  | cons c cs ih =>
    unfold osePathAux
    split_ifs with h
    · have hne := osePathAux_ne_nil (Function.update cur c true) t cs
      rw [List.getLast_cons hne]
      apply ih
      · intro j hj
        by_cases hjc : j = c
        · subst hjc; exact h.2
        · exact hanc j (by simpa [Function.update_of_ne hjc] using hj)
      · intro j hj0 hj1
        have hjc : j ≠ c := by
          intro heq; subst heq; simp at hj0
        have hmem := hcov j (by simpa [Function.update_of_ne hjc] using hj0) hj1
        exact (List.mem_cons.mp hmem).resolve_left hjc
    · apply ih cur hanc
      intro j hj0 hj1
      have hjc : j ≠ c := by
        intro heq; subst heq; exact h ⟨hj0, hj1⟩
      exact (List.mem_cons.mp (hcov j hj0 hj1)).resolve_left hjc

private theorem osePathAux_arcs_directed {m : ℕ} (cur t : QVertex m) (cs : List (Fin m)) :
    ∀ e ∈ pathArcs (osePathAux cur t cs), (directedHypercube m).Adj e.1 e.2 := by
  induction cs generalizing cur with
  | nil => simp [osePathAux, pathArcs]
  | cons c cs ih =>
    unfold osePathAux
    split_ifs with h
    · have hhead := osePathAux_head (Function.update cur c true) t cs
      cases hnext : osePathAux (Function.update cur c true) t cs with
      | nil => exact absurd hnext (osePathAux_ne_nil _ _ _)
      | cons w ws =>
        have hw : w = Function.update cur c true := by
          simpa [hnext] using hhead
        intro e he
        simp only [pathArcs, List.mem_cons] at he
        rcases he with rfl | he'
        · rw [hw]
          exact directedHypercube_adj_iff_exists_update.mpr ⟨c, h.1, rfl⟩
        · exact ih (Function.update cur c true) e (hnext ▸ he')
    · exact ih cur

private theorem pathArcs_length {α : Type*} (l : List α) :
    (pathArcs l).length = l.length - 1 := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: v :: rest =>
    simp only [pathArcs, List.length_cons]
    have ih := pathArcs_length (v :: rest)
    simp only [List.length_cons] at ih
    omega

private theorem osePathAux_length {m : ℕ} (cur t : QVertex m) (cs : List (Fin m))
    (hnd : cs.Nodup) (hanc : IsAncestor cur t)
    (hcov : ∀ c : Fin m, cur c = false → t c = true → c ∈ cs) :
    (osePathAux cur t cs).length = hammingDist cur t + 1 := by
  induction cs generalizing cur with
  | nil =>
    have heq : cur = t := by
      funext c
      cases hc : cur c
      · cases ht : t c
        · rfl
        · exact absurd (hcov c hc ht) (by simp)
      · exact (hanc c hc).symm
    subst heq
    simp [osePathAux]
  | cons c cs ih =>
    rw [List.nodup_cons] at hnd
    unfold osePathAux
    split_ifs with h
    · let cur' := Function.update cur c true
      have hanc' : IsAncestor cur' t := by
        intro j hj
        by_cases hjc : j = c
        · subst hjc; exact h.2
        · exact hanc j (by simpa [cur', Function.update_of_ne hjc] using hj)
      have hcov' : ∀ j : Fin m, cur' j = false → t j = true → j ∈ cs := by
        intro j hj0 hj1
        have hjc : j ≠ c := fun heq ↦ by subst heq; simp [cur'] at hj0
        exact (List.mem_cons.mp (hcov j (by simpa [cur', Function.update_of_ne hjc] using hj0)
          hj1)).resolve_left hjc
      have hrec := ih cur' hnd.2 hanc' hcov'
      have hlev' : level cur' = level cur + 1 := level_update_true h.1
      have hd1 := hammingDist_eq_level_sub_of_isAncestor hanc
      have hd2 := hammingDist_eq_level_sub_of_isAncestor hanc'
      have hle' := level_le_of_isAncestor hanc'
      dsimp only [cur'] at hrec hlev' hd2 hle'
      simp only [List.length_cons]
      omega
    · apply ih cur hnd.2 hanc
      intro j hj0 hj1
      have hjc : j ≠ c := fun heq ↦ by subst heq; exact h ⟨hj0, hj1⟩
      exact (List.mem_cons.mp (hcov j hj0 hj1)).resolve_left hjc

private theorem reachable_of_pathArcs {α : Type*} (l : List α) (hne : l ≠ [])
    {E : Finset (α × α)} (hsub : ∀ e ∈ pathArcs l, e ∈ E) :
    Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) (l.head hne) (l.getLast hne) := by
  match l with
  | [] => exact absurd rfl hne
  | [x] => exact Relation.ReflTransGen.refl
  | u :: v :: rest =>
    have huv : (u, v) ∈ E := hsub (u, v) (by simp [pathArcs])
    have hrest : ∀ e ∈ pathArcs (v :: rest), e ∈ E :=
      fun e he ↦ hsub e (by simp [pathArcs, he])
    have ih := reachable_of_pathArcs (v :: rest) (List.cons_ne_nil v rest) hrest
    simpa [List.getLast_cons (List.cons_ne_nil v rest)] using Relation.ReflTransGen.head huv ih

/-- `osePath t_a t f` is non-empty. -/
theorem osePath_ne_nil {m : ℕ} (t_a t : QVertex m) (f : Fin m ≃ Fin m) :
    osePath t_a t f ≠ [] :=
  osePathAux_ne_nil _ _ _

/-- `osePath t_a t f` starts at `t_a`. -/
theorem osePath_head {m : ℕ} (t_a t : QVertex m) (f : Fin m ≃ Fin m) :
    (osePath t_a t f).head (osePath_ne_nil t_a t f) = t_a :=
  osePathAux_head _ _ _

/-- When `t_a` is an ancestor of `t`, `osePath t_a t f` ends at `t`. -/
theorem osePath_last {m : ℕ} {t_a t : QVertex m} (h : IsAncestor t_a t) (f : Fin m ≃ Fin m) :
    (osePath t_a t f).getLast (osePath_ne_nil t_a t f) = t :=
  osePathAux_last t_a t _ h fun c _ _ ↦
    List.mem_map.mpr ⟨f.symm c, List.mem_finRange _, f.apply_symm_apply c⟩

/-- Every consecutive pair along `osePath t_a t f` is an arc of `Q⃗_m`. -/
theorem osePath_arcs_directed {m : ℕ} (t_a t : QVertex m) (f : Fin m ≃ Fin m) :
    ∀ e ∈ pathArcs (osePath t_a t f), (directedHypercube m).Adj e.1 e.2 :=
  osePathAux_arcs_directed _ _ _

/-- When `t_a` is an ancestor of `t`, `osePath t_a t f` has exactly `d(t_a, t)` edges. -/
theorem osePath_arcs_length {m : ℕ} {t_a t : QVertex m} (h : IsAncestor t_a t)
    (f : Fin m ≃ Fin m) :
    (pathArcs (osePath t_a t f)).length = hammingDist t_a t := by
  rw [pathArcs_length, osePath, osePathAux_length]
  · omega
  · exact (List.nodup_finRange m).map f.injective
  · exact h
  · intro c _ _
    exact List.mem_map.mpr ⟨f.symm c, List.mem_finRange _, f.apply_symm_apply c⟩

/-- All vertices on `osePath t_a t f` reach `t` from `t_a` using its arcs. -/
theorem osePath_reachable {m : ℕ} {t_a t : QVertex m} (h : IsAncestor t_a t)
    (f : Fin m ≃ Fin m) {E : Finset (QVertex m × QVertex m)}
    (hsub : ∀ e ∈ pathArcs (osePath t_a t f), e ∈ E) :
    Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) t_a t := by
  have hr := reachable_of_pathArcs (osePath t_a t f) (osePath_ne_nil t_a t f) hsub
  rwa [osePath_head, osePath_last h] at hr

/-- If `t_a` and `t` already agree at coordinate `c`, then no arc of `osePath t_a t f` mutates
coordinate `c`. -/
theorem osePath_no_flip_of_eq {m : ℕ} {t_a t : QVertex m} {c : Fin m} (h : t_a c = t c)
    (f : Fin m ≃ Fin m) :
    ∀ e ∈ pathArcs (osePath t_a t f), (!e.1 c && e.2 c) = false := by
  suffices ∀ (cur : QVertex m) (cs : List (Fin m)), cur c = t c →
      ∀ e ∈ pathArcs (osePathAux cur t cs), (!e.1 c && e.2 c) = false from
    this t_a _ h
  intro cur cs
  induction cs generalizing cur with
  | nil => simp [osePathAux, pathArcs]
  | cons d ds ih =>
    intro hcur
    unfold osePathAux
    split_ifs with hd
    · have hdc : d ≠ c := by
        intro heq; subst heq; rw [hcur] at hd; exact Bool.noConfusion (hd.1.symm.trans hd.2)
      have hcur' : Function.update cur d true c = t c := by
        rwa [Function.update_of_ne hdc.symm]
      cases hnext : osePathAux (Function.update cur d true) t ds with
      | nil => exact absurd hnext (osePathAux_ne_nil _ _ _)
      | cons w ws =>
        have hw : w = Function.update cur d true := by
          simpa [hnext] using osePathAux_head (Function.update cur d true) t ds
        intro e he
        simp only [pathArcs, List.mem_cons] at he
        rcases he with rfl | he'
        · rw [hw]
          simp only [Function.update_of_ne hdc.symm]
          cases cur c <;> rfl
        · exact ih (Function.update cur d true) hcur' e (hnext ▸ he')
    · exact ih cur hcur

/-! ### Steiner Arborescences on `Q⃗_m` -/

/-- The digraph induced by a finite arc set `E` on a vertex finset `V`. -/
@[expose] def toSubDigraph {m : ℕ} (V : Finset (QVertex m))
    (E : Finset (QVertex m × QVertex m)) : Digraph {v // v ∈ V} where
  Adj u v := (u.val, v.val) ∈ E

instance instDecidableRelToSubDigraph {m : ℕ} (V : Finset (QVertex m))
    (E : Finset (QVertex m × QVertex m)) :
    DecidableRel (toSubDigraph V E).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val, v.val) ∈ E))

/-- A valid Steiner arborescence in `Q⃗_m` rooted at `r` spanning terminal set `R`
(`main.tex:165, 175-182`), formalized directly via `Digraph.IsOutArborescence`. -/
@[ext]
structure SteinerArborescence (m : ℕ) (r : QVertex m) (R : Finset (QVertex m)) where
  /-- The finite vertex set `V(T) ⊆ V(Q⃗_m)`. -/
  verts : Finset (QVertex m)
  /-- The root belongs to `V(T)`. -/
  root_mem : r ∈ verts
  /-- Every terminal in `R` belongs to `V(T)`. -/
  terminals_subset : R ⊆ verts
  /-- The finite directed arc set `E(T) ⊆ E(Q⃗_m)`. -/
  edges : Finset (QVertex m × QVertex m)
  /-- Both endpoints of every arc in `E(T)` belong to `V(T)`. -/
  edges_mem_verts : ∀ e ∈ edges, e.1 ∈ verts ∧ e.2 ∈ verts
  /-- Every arc in `E(T)` is a directed edge of `Q⃗_m`. -/
  edges_directed : ∀ e ∈ edges, (directedHypercube m).Adj e.1 e.2
  /-- `(V(T), E(T))` is a spanning out-arborescence rooted at `r`. -/
  isOutArborescence : (toSubDigraph verts edges).IsOutArborescence ⟨r, root_mem⟩

namespace SteinerArborescence

variable {m : ℕ} {r : QVertex m} {R : Finset (QVertex m)}

/-- The cost `COST(T) = |E(T)|` of a Steiner arborescence `T` (`main.tex:175`). -/
@[expose] def cost (T : SteinerArborescence m r R) : ℕ := T.edges.card

/-- The set of Steiner nodes `V(T) \ R` of `T` (`main.tex:208`). -/
@[expose] def steinerNodes (T : SteinerArborescence m r R) : Finset (QVertex m) :=
  T.verts \ R

/-- The number of Steiner nodes `p = |V(T) \ R|` in `T`. -/
@[expose] def numSteinerNodes (T : SteinerArborescence m r R) : ℕ :=
  T.steinerNodes.card

/-- The underlying digraph on `T.verts` is a branching (`Digraph.IsBranching`). -/
theorem isBranching (T : SteinerArborescence m r R) :
    (toSubDigraph T.verts T.edges).IsBranching := by
  refine Digraph.IsBranching.of_rank (rk := fun v : {v // v ∈ T.verts} ↦ level v.val) ?_ ?_
  · intro u w huw
    exact level_lt_of_adj (T.edges_directed (u.val, w.val) huw)
  · intro u₁ u₂ w h₁ h₂
    have hspec := (Digraph.isOutArborescence_iff.mp T.isOutArborescence)
    by_cases hwr : w = ⟨r, T.root_mem⟩
    · subst hwr
      exact absurd h₁ (hspec.1 u₁)
    · obtain ⟨u, _, huniq⟩ := hspec.2.1 w hwr
      exact (huniq u₁ h₁).trans (huniq u₂ h₂).symm

/-- The number of edges of `T` equals `|V(T)| - 1`. -/
theorem cost_eq_verts_card_sub_one (T : SteinerArborescence m r R) :
    T.cost = T.verts.card - 1 := by
  have : Nonempty {v // v ∈ T.verts} := ⟨⟨r, T.root_mem⟩⟩
  have hcard :=
    (T.isBranching.isOutArborescence_iff_card_arcs).mp ⟨⟨r, T.root_mem⟩, T.isOutArborescence⟩
  have hbij : T.edges.card =
      (Finset.univ.filter fun e : {v // v ∈ T.verts} × {v // v ∈ T.verts} ↦
        (toSubDigraph T.verts T.edges).Adj e.1 e.2).card := by
    refine Finset.card_bij
      (fun e he ↦ (⟨e.1, (T.edges_mem_verts e he).1⟩, ⟨e.2, (T.edges_mem_verts e he).2⟩))
      ?_ ?_ ?_
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    · intro e₁ _ e₂ _ heq
      have h1 := congrArg (fun p ↦ p.1.val) heq
      have h2 := congrArg (fun p ↦ p.2.val) heq
      exact Prod.ext h1 h2
    · intro p hp
      exact ⟨(p.1.val, p.2.val), (Finset.mem_filter.mp hp).2, rfl⟩
  rw [cost, hbij, hcard, Fintype.card_coe]

/-- When `R` is non-empty, `COST(T) = |R| - 1 + |V(T) \ R|` (`main.tex:576`). -/
theorem cost_eq_terminals_add_steiner (T : SteinerArborescence m r R) (hR : R.Nonempty) :
    T.cost = R.card - 1 + T.numSteinerNodes := by
  have hcard := T.cost_eq_verts_card_sub_one
  have hsub := Finset.card_sdiff_add_card_eq_card T.terminals_subset
  have hpos : 1 ≤ R.card := Finset.one_le_card.mpr hR
  rw [numSteinerNodes, steinerNodes]
  omega

/-- Every vertex in `T.verts` is reachable from `r` via arcs in `T.edges`. -/
theorem reachable_of_mem_verts (T : SteinerArborescence m r R) {v : QVertex m} (hv : v ∈ T.verts) :
    Relation.ReflTransGen (fun x y ↦ (x, y) ∈ T.edges) r v := by
  have hreach := (Digraph.isOutArborescence_iff.mp T.isOutArborescence).2.2 ⟨v, hv⟩
  have hmap : ∀ {a b : {x // x ∈ T.verts}},
      Relation.ReflTransGen (toSubDigraph T.verts T.edges).Adj a b →
      Relation.ReflTransGen (fun x y ↦ (x, y) ∈ T.edges) a.val b.val := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih hstep
  exact hmap hreach

/-- Every vertex in `T.verts` has `r` as an ancestor in `Q⃗_m`. -/
theorem isAncestor_of_mem_verts (T : SteinerArborescence m r R) {v : QVertex m}
    (hv : v ∈ T.verts) : IsAncestor r v := by
  have hr := T.reachable_of_mem_verts hv
  exact isAncestor_iff_reflTransGen.mpr
    (Relation.ReflTransGen.mono (fun x y hxy ↦ T.edges_directed (x, y) hxy) r v hr)

/-- Every non-root vertex in `T.verts` has a unique incoming edge in `T.edges`. -/
theorem existsUnique_parent (T : SteinerArborescence m r R) {v : QVertex m}
    (hv : v ∈ T.verts) (hne : v ≠ r) :
    ∃! u : QVertex m, (u, v) ∈ T.edges := by
  have hspec := (Digraph.isOutArborescence_iff.mp T.isOutArborescence).2.1
    ⟨v, hv⟩ (fun h ↦ hne (congrArg Subtype.val h))
  obtain ⟨u, hu, huniq⟩ := hspec
  refine ⟨u.val, hu, fun w hw ↦ ?_⟩
  have hwv : w ∈ T.verts := (T.edges_mem_verts (w, v) hw).1
  exact congrArg Subtype.val (huniq ⟨w, hwv⟩ hw)

/-- No edge in `T.edges` enters the root `r`. -/
theorem not_mem_edges_root (T : SteinerArborescence m r R) (u : QVertex m) :
    (u, r) ∉ T.edges := by
  intro h
  have hu : u ∈ T.verts := (T.edges_mem_verts (u, r) h).1
  exact (Digraph.isOutArborescence_iff.mp T.isOutArborescence).1 ⟨u, hu⟩ h

/-- Unique incoming edge in `T`: two edges with the same head coincide. -/
theorem eq_of_mem_edges_same_head (T : SteinerArborescence m r R) {u₁ u₂ v : QVertex m}
    (h₁ : (u₁, v) ∈ T.edges) (h₂ : (u₂, v) ∈ T.edges) : u₁ = u₂ := by
  have hv : v ∈ T.verts := (T.edges_mem_verts (u₁, v) h₁).2
  by_cases hvr : v = r
  · subst hvr; exact absurd h₁ (T.not_mem_edges_root u₁)
  · obtain ⟨u, _, huniq⟩ := T.existsUnique_parent hv hvr
    exact (huniq u₁ h₁).trans (huniq u₂ h₂).symm

/-- Predicate testing whether arc `e` flips bit `c` from `0` to `1`. -/
@[expose] def edgeFlipsBit (e : QVertex m × QVertex m) (c : Fin m) : Bool :=
  !e.1 c && e.2 c

/-- The edges of `T` on which character `c` mutates. -/
@[expose] def mutationEdges (T : SteinerArborescence m r R) (c : Fin m) :
    Finset (QVertex m × QVertex m) :=
  T.edges.filter fun e ↦ edgeFlipsBit e c = true

/-- The number of edges of `T` on which character `c` mutates. -/
@[expose] def mutationCount (T : SteinerArborescence m r R) (c : Fin m) : ℕ :=
  (T.mutationEdges c).card

/-- The set `GOOD(T)` of good characters of `T` (mutating exactly once, `main.tex:410-411`). -/
@[expose] def goodChars (T : SteinerArborescence m r R) : Finset (Fin m) :=
  Finset.univ.filter fun c ↦ T.mutationCount c = 1

/-- The set `BAD(T)` of bad characters of `T` (not mutating exactly once, `main.tex:410-411`). -/
@[expose] def badChars (T : SteinerArborescence m r R) : Finset (Fin m) :=
  Finset.univ.filter fun c ↦ T.mutationCount c ≠ 1

theorem edgeFlipsBit_eq_true_iff {m : ℕ} {e : QVertex m × QVertex m} {c : Fin m} :
    edgeFlipsBit e c = true ↔ e.1 c = false ∧ e.2 c = true := by
  simp [edgeFlipsBit]

theorem mem_mutationEdges_iff (T : SteinerArborescence m r R) {e : QVertex m × QVertex m}
    {c : Fin m} :
    e ∈ T.mutationEdges c ↔ e ∈ T.edges ∧ e.1 c = false ∧ e.2 c = true := by
  simp [mutationEdges, edgeFlipsBit]

theorem mem_goodChars_iff (T : SteinerArborescence m r R) {c : Fin m} :
    c ∈ T.goodChars ↔ T.mutationCount c = 1 := by
  simp [goodChars]

theorem mem_badChars_iff (T : SteinerArborescence m r R) {c : Fin m} :
    c ∈ T.badChars ↔ T.mutationCount c ≠ 1 := by
  simp [badChars]

theorem card_goodChars_add_badChars (T : SteinerArborescence m r R) :
    T.goodChars.card + T.badChars.card = m := by
  rw [goodChars, badChars, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fin]

/-- Summing character mutation counts across all `c : Fin m` equals `COST(T)`. -/
theorem sum_mutationCount_eq_cost (T : SteinerArborescence m r R) :
    ∑ c : Fin m, T.mutationCount c = T.cost := by
  have h1 : ∑ c : Fin m, T.mutationCount c =
      ∑ e ∈ T.edges, (Finset.univ.filter fun c : Fin m ↦ edgeFlipsBit e c = true).card := by
    simp only [mutationCount, mutationEdges, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [h1, cost]
  have hone : ∀ e ∈ T.edges,
      (Finset.univ.filter fun c : Fin m ↦ edgeFlipsBit e c = true).card = 1 := by
    intro e he
    obtain ⟨c, ⟨h1c, h2c⟩, huniq⟩ :=
      directedHypercube_adj_existsUnique_bit (T.edges_directed e he)
    have hset : (Finset.univ.filter fun j : Fin m ↦ edgeFlipsBit e j = true) = {c} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        edgeFlipsBit, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨fun hj ↦ huniq j hj, fun hj ↦ hj ▸ ⟨h1c, h2c⟩⟩
    rw [hset, Finset.card_singleton]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]

/-- Along any path in `T` from `x` to `y` where `x c = false` and `y c = true`, there is an arc
on the path flipping bit `c`. -/
theorem exists_mutationEdge_along_path (T : SteinerArborescence m r R) {x y : QVertex m}
    (hpath : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) x y) {c : Fin m}
    (hx : x c = false) (hy : y c = true) :
    ∃ e ∈ T.mutationEdges c,
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) x e.1 ∧
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) e.2 y := by
  induction hpath with
  | refl => simp [hx] at hy
  | @tail u v hxu huv ih =>
    cases hu : u c
    · refine ⟨(u, v), (T.mem_mutationEdges_iff).mpr ⟨huv, hu, hy⟩, hxu,
        Relation.ReflTransGen.refl⟩
    · obtain ⟨e, he, hxe, heu⟩ := ih hu
      exact ⟨e, he, hxe, Relation.ReflTransGen.tail heu huv⟩

/-- If `x` reaches `y` in `T`, then `x` is an ancestor of `y`. -/
theorem isAncestor_of_reachable (T : SteinerArborescence m r R) {x y : QVertex m}
    (h : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) x y) : IsAncestor x y :=
  isAncestor_iff_reflTransGen.mpr
    (Relation.ReflTransGen.mono (fun a b hab ↦ T.edges_directed (a, b) hab) x y h)

/-- If two vertices `u, v` both reach a common vertex `w` in `T`, then one reaches the other
(tree ancestor comparability). -/
theorem reachable_total_of_common_descendant (T : SteinerArborescence m r R) {u v w : QVertex m}
    (hu : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) u w)
    (hv : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) v w) :
    Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) u v ∨
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) v u := by
  suffices ∀ k : ℕ, ∀ x y z : QVertex m,
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) x z →
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) y z →
      level z - level x + (level z - level y) = k →
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) x y ∨
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) y x from
    this _ u v w hu hv rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x y z hxz hyz hk
    rcases Relation.ReflTransGen.cases_tail hxz with rfl | ⟨x', hxx', hx'z⟩
    · exact Or.inr hyz
    · rcases Relation.ReflTransGen.cases_tail hyz with rfl | ⟨y', hyy', hy'z⟩
      · exact Or.inl (Relation.ReflTransGen.tail hxx' hx'z)
      · have hxy' : x' = y' := T.eq_of_mem_edges_same_head hx'z hy'z
        subst hxy'
        have hlev : level z = level x' + 1 :=
          level_eq_add_one_of_adj (T.edges_directed (x', z) hx'z)
        have hle1 := level_le_of_isAncestor (T.isAncestor_of_reachable hxx')
        have hle2 := level_le_of_isAncestor (T.isAncestor_of_reachable hyy')
        exact ih (level x' - level x + (level x' - level y)) (by omega) x y x' hxx' hyy' rfl

end SteinerArborescence

/-! ### DAG-to-Arborescence Extraction and Existence -/

/-- From any finite set `E` of arcs of `Q⃗_m` in which every `t ∈ R` is reachable from `r`,
extract a valid `SteinerArborescence m r R` using only a subset of arcs of `E`. -/
theorem exists_arborescence_of_arcs {m : ℕ} {r : QVertex m} {R : Finset (QVertex m)}
    (E : Finset (QVertex m × QVertex m))
    (hdir : ∀ e ∈ E, (directedHypercube m).Adj e.1 e.2)
    (hreach : ∀ t ∈ R, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) r t) :
    ∃ T : SteinerArborescence m r R, T.edges ⊆ E ∧
      ∀ v ∈ T.verts, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) r v := by
  classical
  let V : Finset (QVertex m) :=
    Finset.univ.filter fun v ↦ Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) r v
  have hrV : r ∈ V := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, Relation.ReflTransGen.refl⟩
  have hRV : R ⊆ V := by
    intro t ht
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hreach t ht
  have hexPar : ∀ v : {x // x ∈ V}, v.val ≠ r →
      ∃ u : {x // x ∈ V}, (u.val, v.val) ∈ E := by
    intro v hne
    have hv : Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) r v.val :=
      (Finset.mem_filter.mp v.property).2
    rcases Relation.ReflTransGen.cases_tail hv with hEq | ⟨u, hru, huv⟩
    · exact absurd hEq hne
    · exact ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hru⟩⟩, huv⟩
  let p : {x // x ∈ V} → {x // x ∈ V} := fun v ↦
    if h : v.val = r then ⟨r, hrV⟩ else Classical.choose (hexPar v h)
  have hp_edge : ∀ v : {x // x ∈ V}, v.val ≠ r → ((p v).val, v.val) ∈ E := by
    intro v hne
    simp only [p, hne, ↓reduceDIte]
    exact Classical.choose_spec (hexPar v hne)
  have hp_root : p ⟨r, hrV⟩ = ⟨r, hrV⟩ := by simp [p]
  have hp_lt : ∀ v : {x // x ∈ V}, v.val ≠ r → level (p v).val < level v.val := by
    intro v hne
    exact level_lt_of_adj (hdir _ (hp_edge v hne))
  have hp_iter : ∀ v : {x // x ∈ V}, ∃ n : ℕ, p^[n] v = ⟨r, hrV⟩ := by
    intro v
    suffices ∀ k : ℕ, ∀ x : {x // x ∈ V}, level x.val = k → ∃ n, p^[n] x = ⟨r, hrV⟩ from
      this (level v.val) v rfl
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x hkx
      by_cases hxr : x.val = r
      · exact ⟨0, Subtype.ext hxr⟩
      · obtain ⟨n, hn⟩ := ih (level (p x).val) (hkx ▸ hp_lt x hxr) (p x) rfl
        exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩
  let E' : Finset (QVertex m × QVertex m) :=
    (V.attach.filter fun v ↦ v.val ≠ r).image fun v ↦ ((p v).val, v.val)
  have hE'_sub : E' ⊆ E := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    exact hp_edge v (Finset.mem_filter.mp hv).2
  have hE'_mem : ∀ e ∈ E', e.1 ∈ V ∧ e.2 ∈ V := by
    intro e he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨(p v).property, v.property⟩
  have hdig : toSubDigraph V E' = Digraph.outParentDigraph ⟨r, hrV⟩ p := by
    ext u v
    simp only [toSubDigraph, Digraph.outParentDigraph_adj, ne_eq, Subtype.ext_iff, E',
      Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨w, hwr, hwEq⟩
      have hvw : w = v := Subtype.ext (congrArg Prod.snd hwEq)
      subst hvw
      exact ⟨hwr, congrArg Prod.fst hwEq⟩
    · rintro ⟨hvr, hpu⟩
      exact ⟨v, hvr, Prod.ext hpu rfl⟩
  have harb : (toSubDigraph V E').IsOutArborescence ⟨r, hrV⟩ := by
    rw [hdig, Digraph.isOutArborescence_outParentDigraph_iff]
    exact hp_iter
  refine ⟨⟨V, hrV, hRV, E', hE'_mem, fun e he ↦ hdir e (hE'_sub he), harb⟩, hE'_sub, ?_⟩
  intro v hv
  exact (Finset.mem_filter.mp hv).2

/-- Existence of a Steiner arborescence via union of OSE paths whenever `r` is a common ancestor
of `R`, with cost at most `∑ t ∈ R, d(r, t)`. -/
theorem exists_steinerArborescence_le_sum_dist {m : ℕ} {r : QVertex m} {R : Finset (QVertex m)}
    (h : ∀ t ∈ R, IsAncestor r t) :
    ∃ T : SteinerArborescence m r R, T.cost ≤ ∑ t ∈ R, hammingDist r t := by
  classical
  let E : Finset (QVertex m × QVertex m) :=
    R.biUnion fun t ↦ (pathArcs (osePath r t (Equiv.refl (Fin m)))).toFinset
  have hdir : ∀ e ∈ E, (directedHypercube m).Adj e.1 e.2 := by
    intro e he
    obtain ⟨t, _, het⟩ := Finset.mem_biUnion.mp he
    exact osePath_arcs_directed r t (Equiv.refl (Fin m)) e (List.mem_toFinset.mp het)
  have hreach : ∀ t ∈ R, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) r t := by
    intro t ht
    refine osePath_reachable (h t ht) (Equiv.refl (Fin m)) fun e he ↦ ?_
    exact Finset.mem_biUnion.mpr ⟨t, ht, List.mem_toFinset.mpr he⟩
  obtain ⟨T, hsub, _⟩ := exists_arborescence_of_arcs E hdir hreach
  refine ⟨T, ?_⟩
  calc T.cost ≤ E.card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ R, ((pathArcs (osePath r t (Equiv.refl (Fin m)))).toFinset).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ t ∈ R, (pathArcs (osePath r t (Equiv.refl (Fin m)))).length := by
      refine Finset.sum_le_sum fun t _ ↦ List.toFinset_card_le _
    _ = ∑ t ∈ R, hammingDist r t := by
      refine Finset.sum_congr rfl fun t ht ↦ osePath_arcs_length (h t ht) (Equiv.refl (Fin m))

/-- Every MSA instance rooted at `0^m` admits a valid Steiner arborescence of cost at most
`|R| * m` (`main.tex:621`). -/
theorem exists_steinerArborescence_zero (m : ℕ) (R : Finset (QVertex m)) :
    ∃ T : SteinerArborescence m (zeroVertex m) R, T.cost ≤ R.card * m := by
  obtain ⟨T, hT⟩ := exists_steinerArborescence_le_sum_dist (r := zeroVertex m) (R := R)
    (fun t _ ↦ isAncestor_zero t)
  refine ⟨T, hT.trans ?_⟩
  calc ∑ t ∈ R, hammingDist (zeroVertex m) t
      = ∑ t ∈ R, level t := Finset.sum_congr rfl fun t _ ↦ (level_eq_hammingDist_zero t).symm
    _ ≤ ∑ _t ∈ R, m := Finset.sum_le_sum fun t _ ↦ level_le_dim t
    _ = R.card * m := by simp

/-! ### Optimal Cost, Parameters `p_opt` and `q_opt`, and Standing Assumption 1 -/

/-- The minimum cost `COST(OPT)` of a Steiner arborescence in `Q⃗_m` rooted at `r` spanning `R`
(equals `0` if `r` is not a common ancestor of `R`). -/
noncomputable def optCostFrom (m : ℕ) (r : QVertex m) (R : Finset (QVertex m)) : ℕ :=
  sInf {k : ℕ | ∃ T : SteinerArborescence m r R, T.cost = k}

/-- The optimal cost `COST(OPT_R)` of a Steiner arborescence rooted at `0^m` spanning `R`. -/
noncomputable def optCost (m : ℕ) (R : Finset (QVertex m)) : ℕ :=
  optCostFrom m (zeroVertex m) R

/-- The optimal number of Steiner nodes `p_opt = COST(OPT) - (|R| - 1)` (`main.tex:576, 585`). -/
noncomputable def optSteinerNodes (m : ℕ) (R : Finset (QVertex m)) : ℕ :=
  optCost m R - (R.card - 1)

/-- The optimal penalty `q_opt = COST(OPT) - m` (`main.tex:576, 585`). -/
noncomputable def optPenalty (m : ℕ) (R : Finset (QVertex m)) : ℕ :=
  optCost m R - m

/-- Standing Assumption 1 (`assump:1`, `main.tex:554-557`): every character `c ∈ [m]` takes both
values `0` and `1` across the terminal set `R`. -/
def HasAssumption1 {m : ℕ} (R : Finset (QVertex m)) : Prop :=
  ∀ c : Fin m, (∃ t₁ ∈ R, t₁ c = false) ∧ (∃ t₂ ∈ R, t₂ c = true)

theorem hasAssumption1_iff {m : ℕ} {R : Finset (QVertex m)} :
    HasAssumption1 R ↔ ∀ c : Fin m, (∃ t₁ ∈ R, t₁ c = false) ∧ (∃ t₂ ∈ R, t₂ c = true) :=
  Iff.rfl

theorem optCost_eq_optCostFrom (m : ℕ) (R : Finset (QVertex m)) :
    optCost m R = optCostFrom m (zeroVertex m) R := by rfl

theorem optSteinerNodes_eq_sub (m : ℕ) (R : Finset (QVertex m)) :
    optSteinerNodes m R = optCost m R - (R.card - 1) := by rfl

theorem optPenalty_eq_sub (m : ℕ) (R : Finset (QVertex m)) :
    optPenalty m R = optCost m R - m := by rfl

/-- Maximum level `ℓ = max_{t ∈ R} level(t)` of a terminal set `R` (`main.tex:258`). -/
@[expose] def maxLevel {m : ℕ} (R : Finset (QVertex m)) : ℕ :=
  R.sup level

theorem optCostFrom_le {m : ℕ} {r : QVertex m} {R : Finset (QVertex m)}
    (T : SteinerArborescence m r R) : optCostFrom m r R ≤ T.cost :=
  Nat.sInf_le ⟨T, rfl⟩

theorem exists_opt_arborescence_from {m : ℕ} {r : QVertex m} {R : Finset (QVertex m)}
    (h : ∀ t ∈ R, IsAncestor r t) :
    ∃ T : SteinerArborescence m r R, T.cost = optCostFrom m r R := by
  obtain ⟨T₀, _⟩ := exists_steinerArborescence_le_sum_dist h
  exact Nat.sInf_mem (s := {k : ℕ | ∃ T : SteinerArborescence m r R, T.cost = k}) ⟨T₀.cost, T₀, rfl⟩

theorem optCost_le {m : ℕ} {R : Finset (QVertex m)}
    (T : SteinerArborescence m (zeroVertex m) R) : optCost m R ≤ T.cost :=
  optCostFrom_le T

theorem exists_opt_arborescence (m : ℕ) (R : Finset (QVertex m)) :
    ∃ T : SteinerArborescence m (zeroVertex m) R, T.cost = optCost m R :=
  exists_opt_arborescence_from (fun t _ ↦ isAncestor_zero t)

/-- Adding the root `r` to the terminal set does not change the optimal cost from `r`. -/
theorem optCostFrom_insert_root {m : ℕ} {r : QVertex m} {R : Finset (QVertex m)}
    (h : ∀ t ∈ R, IsAncestor r t) :
    optCostFrom m r (insert r R) = optCostFrom m r R := by
  have h' : ∀ t ∈ insert r R, IsAncestor r t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | htR
    · exact isAncestor_refl t
    · exact h t htR
  obtain ⟨T₁, hT₁⟩ := exists_opt_arborescence_from h'
  obtain ⟨T₂, hT₂⟩ := exists_opt_arborescence_from h
  have hle1 : optCostFrom m r R ≤ optCostFrom m r (insert r R) := by
    rw [← hT₁]
    exact optCostFrom_le ⟨T₁.verts, T₁.root_mem,
      (Finset.subset_insert r R).trans T₁.terminals_subset, T₁.edges, T₁.edges_mem_verts,
      T₁.edges_directed, T₁.isOutArborescence⟩
  have hle2 : optCostFrom m r (insert r R) ≤ optCostFrom m r R := by
    rw [← hT₂]
    refine optCostFrom_le ⟨T₂.verts, T₂.root_mem, ?_, T₂.edges, T₂.edges_mem_verts,
      T₂.edges_directed, T₂.isOutArborescence⟩
    exact Finset.insert_subset_iff.mpr ⟨T₂.root_mem, T₂.terminals_subset⟩
  omega

theorem optCost_insert_zero (m : ℕ) (R : Finset (QVertex m)) :
    optCost m (insert (zeroVertex m) R) = optCost m R :=
  optCostFrom_insert_root (fun t _ ↦ isAncestor_zero t)

theorem optCostFrom_singleton {m : ℕ} (t : QVertex m) : optCostFrom m t {t} = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hT : ∃ T : SteinerArborescence m t {t}, T.cost ≤ ∑ x ∈ ({t} : Finset _), hammingDist t x :=
    exists_steinerArborescence_le_sum_dist (by simp [isAncestor_refl])
  obtain ⟨T, hcost⟩ := hT
  simpa using (optCostFrom_le T).trans hcost

/-- For a non-empty terminal set `R`, `optSteinerNodes m R` equals `T.numSteinerNodes` for any
optimal arborescence `T`. -/
theorem optSteinerNodes_eq_of_opt {m : ℕ} {R : Finset (QVertex m)} (hR : R.Nonempty)
    {T : SteinerArborescence m (zeroVertex m) R} (hopt : T.cost = optCost m R) :
    optSteinerNodes m R = T.numSteinerNodes := by
  have h := T.cost_eq_terminals_add_steiner hR
  rw [optSteinerNodes, ← hopt, h]
  omega

/-- For any valid Steiner arborescence `T` on non-empty `R`, `optSteinerNodes m R ≤ p(T)`. -/
theorem optSteinerNodes_le {m : ℕ} {R : Finset (QVertex m)} (hR : R.Nonempty)
    (T : SteinerArborescence m (zeroVertex m) R) :
    optSteinerNodes m R ≤ T.numSteinerNodes := by
  have h1 := optCost_le T
  have h2 := T.cost_eq_terminals_add_steiner hR
  rw [optSteinerNodes]
  omega

/-- Under Assumption 1, `lca R = 0^m` (`main.tex:559`). -/
theorem lca_eq_zero_of_assumption1 {m : ℕ} {R : Finset (QVertex m)} (h : HasAssumption1 R) :
    lca R = zeroVertex m := by
  funext c
  rw [zeroVertex_apply]
  obtain ⟨⟨t₁, ht₁, h0⟩, _⟩ := h c
  simp only [lca, decide_eq_false_iff_not, not_forall]
  exact ⟨t₁, ht₁, by simp [h0]⟩

theorem level_le_maxLevel {m : ℕ} {R : Finset (QVertex m)} {t : QVertex m} (ht : t ∈ R) :
    level t ≤ maxLevel R :=
  Finset.le_sup (f := level) ht

theorem exists_mem_level_eq_maxLevel {m : ℕ} {R : Finset (QVertex m)} (hR : R.Nonempty) :
    ∃ t ∈ R, level t = maxLevel R := by
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_sup R hR level
  exact ⟨t, ht, heq.symm⟩

end Papers.arxiv_2110_02830

