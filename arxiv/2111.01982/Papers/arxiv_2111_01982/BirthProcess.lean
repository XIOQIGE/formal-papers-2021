module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Lanchier, Axel La Salle, "First and
   second moments of the size distribution of bond percolation clusters on regular graphs",
   arXiv:2111.01982, https://arxiv.org/abs/2111.01982. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Discrete-Time Birth Process and Cluster Exhaustion

This module formalizes the sequential discrete-time birth process $(\xi_n)_{n \ge 0}$ coupled to
a bond percolation configuration $\omega : G.\mathrm{edgeSet} \to \mathrm{Bool}$ on a finite
graph $G = (V, E)$, and proves that the process exhausts the open cluster starting at $x \in V$
by generation $N - 1$ where $N = |V|$.

## Main declarations

- `Papers.arxiv_2111_01982.birthChildren`: sorted list (with respect to a tie-breaking linear
  order `r : LinearOrder V`) of unoccupied open-edge neighbors of a particle `z`.
- `Papers.arxiv_2111_01982.birthGenFold`: sequential fold across the particles of generation
  $n$, updating the occupied vertex set and collecting generation $n + 1$ in order.
- `Papers.arxiv_2111_01982.birthState`, `Papers.arxiv_2111_01982.birthOccupied`,
  `Papers.arxiv_2111_01982.birthFrontierList`, `Papers.arxiv_2111_01982.birthGenCount`:
  joint state $(\xi_n, [x_{n,1}, \dots, x_{n,Y_n}])$, occupied vertex set $\xi_n$, ordered
  generation frontier list, and generation particle count $Y_n$.
- `Papers.arxiv_2111_01982.mem_birthOccupied_iff_exists_walk_le` and
  `Papers.arxiv_2111_01982.mem_birthFrontierList_iff`: graph-distance characterizations of $\xi_n$
  and $\xi_n \setminus \xi_{n - 1}$.
- `Papers.arxiv_2111_01982.birthGenCount_eq_zero_of_le`,
  `Papers.arxiv_2111_01982.birthOccupied_sub_one_eq_clusterFinset`, and
  `Papers.arxiv_2111_01982.wet_particle_clusterSize_eq`: extinction after generation $N - 1$,
  identification of $\xi_{N - 1}$ with `G.bondCluster ω x`, and the cluster-size decomposition
  $|C_x| = |\xi_{N - 1}| = \sum_{n = 0}^{N - 1} Y_n$.
- `Papers.arxiv_2111_01982.birthOccupied_congr_order` and
  `Papers.arxiv_2111_01982.birthGenCount_congr_order`: independence of $\xi_n$ and $Y_n$ from
  the tie-breaking linear order `r`.

## Source correspondence

- `lanchier_lasalle.tex`, Section 3 (lines 126–173):
  - Construction of the sequential birth process $(\xi_n)$ and generation counts $(Y_n)$:
    `birthChildren`, `birthGenFold`, `birthState`, `birthOccupied`, `birthFrontierList`,
    `birthGenCount`.
  - Shortest-path characterization in the proof of Lemma 1:
    `mem_birthOccupied_iff_exists_walk_le`, `mem_birthFrontierList_iff`.
  - Extinction bound (Equation (2)): `birthGenCount_eq_zero_of_le`.
  - Lemma 1 and cluster-size decomposition (Equation (1)):
    `birthOccupied_sub_one_eq_clusterFinset`, `wet_particle_clusterSize_eq`,
    `ncard_bondCluster_eq_sum_birthGenCount`.
-/

@[expose] public section

namespace Papers.arxiv_2111_01982

section BirthProcessDefinitions

/-- Sorted list (with respect to `r.le`) of unoccupied vertices adjacent to `z` in the open
bond subgraph `G.bondOpenGraph ω`. -/
noncomputable def birthChildren {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (occ : Finset V) (z : V) : List V := by
  let _ := r
  classical
  exact (Finset.univ.filter fun y ↦ y ∉ occ ∧ (G.bondOpenGraph ω).Adj z y).sort r.le

/-- Definitional expansion of `birthChildren`. -/
theorem birthChildren_def {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (occ : Finset V) (z : V) :
    birthChildren r G ω occ z = by
      let _ := r
      classical
      exact (Finset.univ.filter fun y ↦ y ∉ occ ∧ (G.bondOpenGraph ω).Adj z y).sort r.le :=
  rfl

/-- A vertex `y` belongs to `birthChildren r G ω occ z` iff `y ∉ occ` and `z` is adjacent to `y`
in `G.bondOpenGraph ω`. -/
@[simp, grind =]
theorem mem_birthChildren {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (occ : Finset V) (z y : V) :
    y ∈ birthChildren r G ω occ z ↔ y ∉ occ ∧ (G.bondOpenGraph ω).Adj z y := by
  let _ := r
  classical
  simp [birthChildren]

/-- `birthChildren r G ω occ z` contains no duplicate vertices. -/
@[simp]
theorem birthChildren_nodup {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (occ : Finset V) (z : V) :
    (birthChildren r G ω occ z).Nodup := by
  let _ := r
  classical
  exact Finset.sort_nodup _ _

/-- `birthChildren r G ω occ z` is sorted in nondecreasing order with respect to `r.le`. -/
theorem birthChildren_pairwise {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (occ : Finset V) (z : V) :
    (birthChildren r G ω occ z).Pairwise r.le := by
  let _ := r
  classical
  exact Finset.pairwise_sort _ _

/-- Sequential fold over a generation frontier list `zs`, updating the occupied vertex set with
each particle's open-edge children and appending those children in order. -/
noncomputable def birthGenFold {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) : Finset V → List V → Finset V × List V
  | occ, [] => (occ, [])
  | occ, z :: zs => by
    classical
    let children := birthChildren r G ω occ z
    let next := birthGenFold r G ω (occ ∪ children.toFinset) zs
    exact (next.1, children ++ next.2)

/-- Base case of `birthGenFold` on an empty frontier list. -/
@[simp]
theorem birthGenFold_nil {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (occ : Finset V) :
    birthGenFold r G ω occ [] = (occ, []) := rfl

/-- Recursive step of `birthGenFold` on a nonempty frontier list. -/
theorem birthGenFold_cons {V : Type*} [Fintype V] [DecidableEq V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (occ : Finset V) (z : V) (zs : List V) :
    birthGenFold r G ω occ (z :: zs) =
      let children := birthChildren r G ω occ z
      let next := birthGenFold r G ω (occ ∪ children.toFinset) zs
      (next.1, children ++ next.2) := by
  rw [birthGenFold]
  congr!

/-- A vertex `y` appears in the new frontier list produced by `birthGenFold r G ω occ zs` iff
`y ∉ occ` and `y` is adjacent in `G.bondOpenGraph ω` to some vertex `z ∈ zs`. -/
@[simp]
theorem mem_birthGenFold_snd {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (occ : Finset V) (zs : List V) (y : V) :
    y ∈ (birthGenFold r G ω occ zs).2 ↔
      y ∉ occ ∧ ∃ z ∈ zs, (G.bondOpenGraph ω).Adj z y := by
  classical
  induction zs generalizing occ with
  | nil => simp
  | cons z zs ih =>
    rw [birthGenFold_cons, List.mem_append, ih, mem_birthChildren, Finset.mem_union,
      List.mem_toFinset, mem_birthChildren]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

/-- A vertex `y` belongs to the updated occupied set produced by `birthGenFold r G ω occ zs` iff
`y ∈ occ` or `y` is adjacent in `G.bondOpenGraph ω` to some vertex `z ∈ zs`. -/
theorem mem_birthGenFold_fst {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (occ : Finset V) (zs : List V) (y : V) :
    y ∈ (birthGenFold r G ω occ zs).1 ↔
      y ∈ occ ∨ ∃ z ∈ zs, (G.bondOpenGraph ω).Adj z y := by
  classical
  induction zs generalizing occ with
  | nil => simp
  | cons z zs ih =>
    rw [birthGenFold_cons, ih, Finset.mem_union, List.mem_toFinset, mem_birthChildren]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

/-- `birthGenFold` monotonically enlarges the occupied vertex set. -/
theorem subset_birthGenFold_fst {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (occ : Finset V) (zs : List V) :
    occ ⊆ (birthGenFold r G ω occ zs).1 :=
  fun y hy ↦ (mem_birthGenFold_fst r G ω occ zs y).mpr (Or.inl hy)

/-- The frontier list produced by `birthGenFold` has no duplicate vertices. -/
theorem birthGenFold_snd_nodup {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (occ : Finset V) (zs : List V) :
    (birthGenFold r G ω occ zs).2.Nodup := by
  classical
  induction zs generalizing occ with
  | nil => simp
  | cons z zs ih =>
    rw [birthGenFold_cons]
    refine List.nodup_append.mpr ⟨birthChildren_nodup r G ω occ z, ih _, ?_⟩
    rintro y hyc _ hyn rfl
    rw [mem_birthGenFold_snd, Finset.mem_union, List.mem_toFinset] at hyn
    exact hyn.1 (Or.inr hyc)

/-- Joint state `(ξₙ, frontierₙ)` of the discrete-time birth process starting at `x` at time
`n`, pairing the occupied vertex set `ξₙ` with the ordered generation-`n` particle list. -/
noncomputable def birthState {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) : ℕ → Finset V × List V
  | 0 => ({x}, [x])
  | n + 1 => birthGenFold r G ω (birthState r G ω x n).1 (birthState r G ω x n).2

/-- Set `ξₙ` of vertices occupied by a particle up to generation `n` in the birth process
starting at `x`. -/
noncomputable def birthOccupied {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) (n : ℕ) : Finset V :=
  (birthState r G ω x n).1

/-- Ordered list `[x_{n,1}, ..., x_{n,Y_n}]` of generation-`n` particles in the birth process
starting at `x`. -/
noncomputable def birthFrontierList {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) : List V :=
  (birthState r G ω x n).2

/-- Number `Y_n` of generation-`n` particles in the birth process starting at `x`. -/
noncomputable def birthGenCount {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) (n : ℕ) : ℕ :=
  (birthFrontierList r G ω x n).length

end BirthProcessDefinitions

section BasicAPI

/-- At generation `0`, the occupied set is the singleton `{x}`. -/
@[simp]
theorem birthOccupied_zero {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) :
    birthOccupied r G ω x 0 = {x} := rfl

/-- Recurrence relation for the occupied vertex set `ξ_{n + 1}`. -/
theorem birthOccupied_succ {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) (n : ℕ) :
    birthOccupied r G ω x (n + 1) =
      (birthGenFold r G ω (birthOccupied r G ω x n) (birthFrontierList r G ω x n)).1 := rfl

/-- At generation `0`, the frontier list is `[x]`. -/
@[simp]
theorem birthFrontierList_zero {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) :
    birthFrontierList r G ω x 0 = [x] := rfl

/-- Recurrence relation for the generation-`n + 1` frontier list. -/
theorem birthFrontierList_succ {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) (n : ℕ) :
    birthFrontierList r G ω x (n + 1) =
      (birthGenFold r G ω (birthOccupied r G ω x n) (birthFrontierList r G ω x n)).2 := rfl

/-- Definitional expansion of `birthGenCount`. -/
theorem birthGenCount_def {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) (n : ℕ) :
    birthGenCount r G ω x n = (birthFrontierList r G ω x n).length := rfl

/-- At generation `0`, there is a single particle (`Y_0 = 1`). -/
@[simp]
theorem birthGenCount_zero {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) :
    birthGenCount r G ω x 0 = 1 := rfl

/-- Every generation frontier list has no duplicate vertices. -/
@[simp]
theorem birthFrontierList_nodup {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) :
    (birthFrontierList r G ω x n).Nodup := by
  cases n with
  | zero => simp
  | succ n =>
    rw [birthFrontierList_succ]
    exact birthGenFold_snd_nodup r G ω _ _

/-- One-step inclusion `ξ_n ⊆ ξ_{n + 1}` of occupied vertex sets. -/
theorem birthOccupied_step_subset {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) :
    birthOccupied r G ω x n ⊆ birthOccupied r G ω x (n + 1) := by
  rw [birthOccupied_succ]
  exact subset_birthGenFold_fst r G ω _ _

/-- The occupied vertex set `ξ_n` grows monotonically with `n`. -/
theorem birthOccupied_mono {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) : Monotone (birthOccupied r G ω x) :=
  monotone_nat_of_le_succ fun n ↦ birthOccupied_step_subset r G ω x n

/-- Membership characterization of `birthFrontierList` at step `n + 1` via frontier adjacency. -/
theorem mem_birthFrontierList_succ {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) (y : V) :
    y ∈ birthFrontierList r G ω x (n + 1) ↔
      y ∉ birthOccupied r G ω x n ∧
        ∃ z ∈ birthFrontierList r G ω x n, (G.bondOpenGraph ω).Adj z y := by
  rw [birthFrontierList_succ, mem_birthGenFold_snd]

/-- Membership characterization of `birthOccupied` at step `n + 1` via frontier adjacency. -/
theorem mem_birthOccupied_succ {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) (y : V) :
    y ∈ birthOccupied r G ω x (n + 1) ↔
      y ∈ birthOccupied r G ω x n ∨
        ∃ z ∈ birthFrontierList r G ω x n, (G.bondOpenGraph ω).Adj z y := by
  rw [birthOccupied_succ, mem_birthGenFold_fst]

private lemma mem_birthFrontierList_succ_iff_sdiff {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) (y : V) :
    y ∈ birthFrontierList r G ω x (n + 1) ↔
      y ∈ birthOccupied r G ω x (n + 1) ∧ y ∉ birthOccupied r G ω x n := by
  rw [mem_birthFrontierList_succ, mem_birthOccupied_succ]
  tauto

/-- The generation-`0` frontier finset is `{x}`. -/
theorem birthFrontierList_toFinset_zero {V : Type*} [Fintype V] [DecidableEq V]
    (r : LinearOrder V) (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) :
    (birthFrontierList r G ω x 0).toFinset = {x} := by
  simp

/-- For every `n`, the generation-`n + 1` frontier finset equals `ξ_{n + 1} \ ξ_n`. -/
@[simp]
theorem birthFrontierList_toFinset_succ {V : Type*} [Fintype V] [DecidableEq V]
    (r : LinearOrder V) (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) :
    (birthFrontierList r G ω x (n + 1)).toFinset =
      birthOccupied r G ω x (n + 1) \ birthOccupied r G ω x n := by
  ext y
  simp only [List.mem_toFinset, Finset.mem_sdiff, mem_birthFrontierList_succ_iff_sdiff]

/-- For every `n`, the generation-`n + 1` particle count equals `(ξ_{n + 1} \ ξ_n).card`. -/
theorem birthGenCount_succ_eq_card_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (r : LinearOrder V) (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) :
    birthGenCount r G ω x (n + 1) =
      (birthOccupied r G ω x (n + 1) \ birthOccupied r G ω x n).card := by
  rw [birthGenCount_def, ← List.toFinset_card_of_nodup (birthFrontierList_nodup r G ω x (n + 1)),
    birthFrontierList_toFinset_succ]

end BasicAPI

section WalkCharacterizationAndExhaustion

private lemma mem_birthOccupied_succ_iff_adj {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) (y : V) :
    y ∈ birthOccupied r G ω x (n + 1) ↔
      y ∈ birthOccupied r G ω x n ∨
        ∃ z ∈ birthOccupied r G ω x n, (G.bondOpenGraph ω).Adj z y := by
  induction n generalizing y with
  | zero => simp [mem_birthOccupied_succ]
  | succ n ih =>
    rw [mem_birthOccupied_succ]
    constructor
    · rintro (hy | ⟨z, hz, hadj⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨z, (mem_birthFrontierList_succ_iff_sdiff r G ω x n z).mp hz |>.1, hadj⟩
    · rintro (hy | ⟨z, hz, hadj⟩)
      · exact Or.inl hy
      · by_cases hzn : z ∈ birthOccupied r G ω x n
        · exact Or.inl ((ih y).mpr (Or.inr ⟨z, hzn, hadj⟩))
        · exact Or.inr ⟨z, (mem_birthFrontierList_succ_iff_sdiff r G ω x n z).mpr
            ⟨hz, hzn⟩, hadj⟩

private lemma walk_concat_decomp {V : Type*} {H : SimpleGraph V} :
    ∀ {x y : V} (w : H.Walk x y),
      (∃ h : x = y, w = h ▸ .nil) ∨
        ∃ (z : V) (q : H.Walk x z), q.length + 1 = w.length ∧ H.Adj z y
  | _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons h w => by
    obtain ⟨rfl, rfl⟩ | ⟨z, q, hlen, hadj⟩ := walk_concat_decomp w
    · exact Or.inr ⟨_, .nil, rfl, h⟩
    · exact Or.inr ⟨z, .cons h q, by simp [hlen], hadj⟩

/-- A vertex `y` belongs to `ξ_n` iff there exists an open walk from `x` to `y` in
`G.bondOpenGraph ω` of length at most `n`. -/
theorem mem_birthOccupied_iff_exists_walk_le {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x y : V) (n : ℕ) :
    y ∈ birthOccupied r G ω x n ↔
      ∃ w : (G.bondOpenGraph ω).Walk x y, w.length ≤ n := by
  induction n generalizing y with
  | zero =>
    simp only [birthOccupied_zero, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · rintro ⟨w, hw⟩
      cases w with
      | nil => rfl
      | cons _ _ => simp at hw
  | succ n ih =>
    rw [mem_birthOccupied_succ_iff_adj]
    constructor
    · rintro (hy | ⟨z, hz, hadj⟩)
      · obtain ⟨w, hw⟩ := (ih y).mp hy
        exact ⟨w, hw.trans (Nat.le_succ n)⟩
      · obtain ⟨w, hw⟩ := (ih z).mp hz
        exact ⟨w.concat hadj, by simpa using Nat.succ_le_succ hw⟩
    · rintro ⟨w, hw⟩
      obtain ⟨rfl, _⟩ | ⟨z, q, hlen, hadj⟩ := walk_concat_decomp w
      · exact Or.inl ((ih _).mpr ⟨SimpleGraph.Walk.nil, Nat.zero_le n⟩)
      · have hq : q.length ≤ n := by omega
        exact Or.inr ⟨z, (ih z).mpr ⟨q, hq⟩, hadj⟩

/-- A vertex `y` belongs to the generation-`n` frontier list iff `y ∈ ξ_n` and, whenever
`0 < n`, `y ∉ ξ_{n - 1}`. -/
theorem mem_birthFrontierList_iff {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) (y : V) :
    y ∈ birthFrontierList r G ω x n ↔
      y ∈ birthOccupied r G ω x n ∧ (0 < n → y ∉ birthOccupied r G ω x (n - 1)) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.zero_lt_succ, forall_true_left, Nat.add_one_sub_one]
    exact mem_birthFrontierList_succ_iff_sdiff r G ω x n y

/-- For every `m ≥ Fintype.card V - 1`, the occupied set stabilizes (`ξ_{m + 1} = ξ_m`). -/
theorem birthOccupied_succ_eq_self_of_le {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) {m : ℕ}
    (hm : Fintype.card V - 1 ≤ m) :
    birthOccupied r G ω x (m + 1) = birthOccupied r G ω x m := by
  classical
  apply Finset.Subset.antisymm _ (birthOccupied_step_subset r G ω x m)
  intro y hy
  rw [mem_birthOccupied_iff_exists_walk_le] at hy ⊢
  obtain ⟨w, _⟩ := hy
  refine ⟨w.bypass, ?_⟩
  have hlen : w.bypass.support.length ≤ Fintype.card V :=
    w.bypass_isPath.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support] at hlen
  omega

/-- For all `n ≥ Fintype.card V`, no new particles are born (`Y_n = 0`) and `ξ_n = ξ_{n - 1}`. -/
theorem birthGenCount_eq_zero_of_le {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) {n : ℕ} (hn : Fintype.card V ≤ n) :
    birthGenCount r G ω x n = 0 ∧ birthOccupied r G ω x n = birthOccupied r G ω x (n - 1) := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hocc : birthOccupied r G ω x (m + 1) = birthOccupied r G ω x m :=
    birthOccupied_succ_eq_self_of_le r G ω x (by omega)
  refine ⟨?_, by simpa using hocc⟩
  rw [birthGenCount_succ_eq_card_sdiff, hocc, Finset.sdiff_self, Finset.card_empty]

/-- For a finite nonempty graph with `N = Fintype.card V`, the occupied vertex set `ξ_{N - 1}`
coincides with the open bond cluster `G.bondCluster ω x`. -/
theorem birthOccupied_sub_one_eq_clusterFinset {V : Type*} [Fintype V]
    (r : LinearOrder V) (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) :
    (birthOccupied r G ω x (Fintype.card V - 1) : Set V) = G.bondCluster ω x := by
  classical
  ext y
  rw [Finset.mem_coe, mem_birthOccupied_iff_exists_walk_le, SimpleGraph.mem_bondCluster]
  constructor
  · rintro ⟨w, _⟩
    exact ⟨w⟩
  · rintro ⟨w⟩
    refine ⟨w.bypass, ?_⟩
    have hlen : w.bypass.support.length ≤ Fintype.card V :=
      w.bypass_isPath.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support] at hlen
    omega

/-- At any time `k`, `(ξ_k).card` equals the sum of generation sizes `∑ n ∈ range (k + 1), Y_n`. -/
theorem birthOccupied_card_eq_sum {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (k : ℕ) :
    (birthOccupied r G ω x k).card =
      ∑ n ∈ Finset.range (k + 1), birthGenCount r G ω x n := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, birthGenCount_succ_eq_card_sdiff,
      ← Finset.card_sdiff_add_card_eq_card (birthOccupied_step_subset r G ω x k), add_comm]

/-- **Cluster exhaustion by the discrete-time birth process**: on a finite nonempty graph with
`N = Fintype.card V`, the size `(G.bondCluster ω x).ncard` of the open bond cluster starting at
`x` equals `(ξ_{N - 1}).card` and decomposes as `∑ n ∈ Finset.range N, Y_n`. -/
theorem wet_particle_clusterSize_eq {V : Type*} [Fintype V] [Nonempty V]
    (r : LinearOrder V) (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) :
    (G.bondCluster ω x).ncard = (birthOccupied r G ω x (Fintype.card V - 1)).card ∧
      (birthOccupied r G ω x (Fintype.card V - 1)).card =
        ∑ n ∈ Finset.range (Fintype.card V), birthGenCount r G ω x n := by
  refine ⟨?_, ?_⟩
  · rw [← birthOccupied_sub_one_eq_clusterFinset r G ω x, Set.ncard_coe_finset]
  · have hN : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel Fintype.card_pos
    simpa [hN] using birthOccupied_card_eq_sum r G ω x (Fintype.card V - 1)

/-- The open bond cluster size `(G.bondCluster ω x).ncard` equals `∑ n ∈ range N, Y_n` where
`N = Fintype.card V`. -/
theorem ncard_bondCluster_eq_sum_birthGenCount {V : Type*} [Fintype V] [Nonempty V]
    (r : LinearOrder V) (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) :
    (G.bondCluster ω x).ncard =
      ∑ n ∈ Finset.range (Fintype.card V), birthGenCount r G ω x n :=
  (wet_particle_clusterSize_eq r G ω x).1.trans (wet_particle_clusterSize_eq r G ω x).2

end WalkCharacterizationAndExhaustion

section OrderInvarianceAndWitness

/-- The occupied vertex sets `ξ_n` are independent of the tie-breaking linear order `r`. -/
theorem birthOccupied_congr_order {V : Type*} [Fintype V] (r₁ r₂ : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) :
    birthOccupied r₁ G ω x n = birthOccupied r₂ G ω x n := by
  ext y
  rw [mem_birthOccupied_iff_exists_walk_le r₁, mem_birthOccupied_iff_exists_walk_le r₂]

/-- The generation particle counts `Y_n` are independent of the tie-breaking linear order `r`. -/
theorem birthGenCount_congr_order {V : Type*} [Fintype V] (r₁ r₂ : LinearOrder V)
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x : V) (n : ℕ) :
    birthGenCount r₁ G ω x n = birthGenCount r₂ G ω x n := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    rw [birthGenCount_succ_eq_card_sdiff, birthGenCount_succ_eq_card_sdiff,
      birthOccupied_congr_order r₁ r₂ G ω x (n + 1), birthOccupied_congr_order r₁ r₂ G ω x n]

/-- Non-vacuity and sequential collision-avoidance witness on the complete graph on `Fin 3` with
all edges open: starting from `0`, `Y_0 = 1`, `Y_1 = 2`, `Y_2 = 0`, and the open bond cluster has
size `3`. -/
theorem exists_nonempty_birthProcess_witness :
    ∃ (G : SimpleGraph (Fin 3)) (ω : G.edgeSet → Bool) (r : LinearOrder (Fin 3)) (x : Fin 3),
      (G.bondCluster ω x).ncard = 3 ∧
        birthGenCount r G ω x 0 = 1 ∧
        birthGenCount r G ω x 1 = 2 ∧
        birthGenCount r G ω x 2 = 0 := by
  refine ⟨⊤, fun _ ↦ true, inferInstance, 0, ?_⟩
  have h1 : birthOccupied (inferInstance : LinearOrder (Fin 3))
      (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ true) 0 1 = Finset.univ := by
    ext y
    rw [mem_birthOccupied_iff_exists_walk_le]
    simp only [Finset.mem_univ, iff_true]
    fin_cases y
    · exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · exact ⟨SimpleGraph.Adj.toWalk (by simp), by simp⟩
    · exact ⟨SimpleGraph.Adj.toWalk (by simp), by simp⟩
  have h2 : birthOccupied (inferInstance : LinearOrder (Fin 3))
      (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ true) 0 2 = Finset.univ := by
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    rw [← h1]
    exact birthOccupied_step_subset _ _ _ _ _
  have hc : (⊤ : SimpleGraph (Fin 3)).bondCluster (fun _ ↦ true) 0 = Set.univ := by
    ext y
    simp only [SimpleGraph.mem_bondCluster, Set.mem_univ, iff_true]
    fin_cases y
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
  refine ⟨by simp [hc], by simp, ?_, ?_⟩
  · rw [birthGenCount_succ_eq_card_sdiff, h1, birthOccupied_zero]
    decide
  · rw [birthGenCount_succ_eq_card_sdiff, h2, h1, Finset.sdiff_self, Finset.card_empty]

end OrderInvarianceAndWitness

end Papers.arxiv_2111_01982
