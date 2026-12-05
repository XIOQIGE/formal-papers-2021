module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhua Lyu, "A note on extremal digraphs
   containing at most $t$ walks of length $k$ with the same endpoints", arXiv:2106.00212,
   https://arxiv.org/abs/2106.00212, DOI: https://doi.org/10.1007/s00373-021-02449-9. Original
   paper copyright (c) 2022 Zhenhua Lyu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00212.ExtremalDefs
public import PaperLib.Combinatorics.Digraph.MetricGirth

/-!
# Cycle Walk Multiplicity Bounds, Girth Trichotomy, and Incident-Degree Bound (`arXiv:2106.00212`)

This module formalizes the four structural lemmas in Section 2 of the paper (`\ref{le12}`,
`\ref{le1}`, `\ref{le3}`, and `\ref{le5}`), together with supporting `Digraph.IndexedCycle`
walk-stepping and binary subset-counting helpers:

- `IndexedCycle.toDigraph`, `IndexedCycle.reverse`, `IndexedCycle.walkVertex`: subdigraph,
  arc reversal, and modular stepping along an indexed directed cycle
- `not_isWalkFamilyFree_of_joint_indexedCycle`: joint cycles
  (`IndexedCycle.toDigraph C₁ ≠ IndexedCycle.toDigraph C₂` sharing a vertex) force `t + 1`
  equal-length walks for `k ≥ L * Nat.clog 2 (t + 1)` (``)
- `not_isWalkFamilyFree_of_arc_connected_indexedCycle`: distinct cycles joined by an arc
  force `t + 1` equal-length walks for `k ≥ t * L + 1` (``)
- `isTransTournament_or_egirth_le_three`: a finite loopless digraph with
  `n.choose 2` arcs is either a transitive tournament or satisfies `D.egirth ≤ 3` (``)
- `incidentDegree_le_card_of_isWalkFamilyFree`: `\mathscr{F}_{k, t+1}`-freeness for
  `k ≥ 2 * Nat.clog 2 (t + 1)` bounds `incidentDegree D u ≤ Fintype.card V` (``)

## Source correspondence

- `main.tex`:
  - Section 2 (``, lines 106–110):
    `not_isWalkFamilyFree_of_joint_indexedCycle`
  - Section 2 (``, lines 112–115):
    `not_isWalkFamilyFree_of_arc_connected_indexedCycle`
  - Section 2 (``, lines 117–120):
    `isTransTournament_or_egirth_le_three`
  - Section 2 (``, lines 133–136):
    `incidentDegree_le_card_of_isWalkFamilyFree`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00212

open Finset Function Digraph

section IndexedCycleHelpers
variable {V : Type*}

/-- Spanning subdigraph of `D` formed by the `m` cyclic arcs of an `IndexedCycle` `C`. -/
def IndexedCycle.toDigraph {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) : Digraph V where
  Adj u v := ∃ i : Fin m,
    C.vertex i = u ∧ C.vertex ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ = v

/-- Definitional unfolding of `IndexedCycle.toDigraph`. -/
lemma IndexedCycle.toDigraph_def {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) :
    IndexedCycle.toDigraph C = ⟨fun u v ↦ ∃ i : Fin m, C.vertex i = u ∧
      C.vertex ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ = v⟩ := rfl

/-- Adjacency characterization for `IndexedCycle.toDigraph`. -/
@[simp, grind =] theorem IndexedCycle.toDigraph_adj {D : Digraph V} {m : ℕ}
    (C : D.IndexedCycle m) (u v : V) :
    (IndexedCycle.toDigraph C).Adj u v ↔ ∃ i : Fin m, C.vertex i = u ∧
      C.vertex ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ = v := .rfl

/-- Every arc of `IndexedCycle.toDigraph C` is an arc of `D`. -/
theorem IndexedCycle.toDigraph_le {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) :
    IndexedCycle.toDigraph C ≤ D := by
  rintro u v ⟨i, rfl, rfl⟩
  exact C.adj_step i

private lemma fin_rev_succ_mod {m : ℕ} (i : Fin m) :
    ((Fin.rev ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩).val + 1) % m =
      i.rev.val := by
  simp only [Fin.val_rev]
  have hi := i.isLt
  by_cases hil : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hil, show m - (i.val + 1 + 1) + 1 = m - (i.val + 1) by omega,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + 1 = m by omega, Nat.mod_self, show m - (0 + 1) + 1 = m by omega,
      Nat.mod_self]
    omega

/-- Reverse an indexed directed cycle `C : D.IndexedCycle m` into an indexed directed cycle
of `D.reverse`. -/
def IndexedCycle.reverse {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) :
    D.reverse.IndexedCycle m where
  vertex i := C.vertex i.rev
  injective := C.injective.comp Fin.rev_injective
  adj_step i := by
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
    have hadj := C.adj_step j.rev
    rw [show (⟨(j.rev.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = i.rev from
      Fin.ext (fin_rev_succ_mod i)] at hadj
    exact hadj

/-- Evaluation of `(IndexedCycle.reverse C).vertex` at `i`. -/
@[simp] theorem IndexedCycle.reverse_vertex {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m)
    (i : Fin m) : (IndexedCycle.reverse C).vertex i = C.vertex i.rev := rfl

/-- The cycle subdigraph of `IndexedCycle.reverse C` equals `(IndexedCycle.toDigraph C).reverse`. -/
@[simp] theorem IndexedCycle.toDigraph_reverse {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) :
    IndexedCycle.toDigraph (IndexedCycle.reverse C) = (IndexedCycle.toDigraph C).reverse := by
  ext u v
  simp only [toDigraph_adj, reverse_adj, reverse_vertex]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
    exact ⟨j.rev, rfl, congrArg C.vertex (Fin.ext (fin_rev_succ_mod i))⟩
  · rintro ⟨i, rfl, rfl⟩
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
    refine ⟨j.rev, ?_, ?_⟩
    · rw [Fin.rev_rev]
    · rw [show (⟨(j.rev.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = i.rev from
        Fin.ext (fin_rev_succ_mod i), Fin.rev_rev]

/-- Disjointness of vertex ranges implies distinctness of cycle subdigraphs. -/
theorem IndexedCycle.toDigraph_ne_of_disjoint {D : Digraph V} {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (C₁ : D.IndexedCycle m₁) (C₂ : D.IndexedCycle m₂)
    (hdisj : Disjoint (Set.range C₁.vertex) (Set.range C₂.vertex)) :
    IndexedCycle.toDigraph C₁ ≠ IndexedCycle.toDigraph C₂ := by
  intro heq
  let i₀ : Fin m₁ := ⟨0, hm₁⟩
  let i₁ : Fin m₁ := ⟨1 % m₁, Nat.mod_lt _ hm₁⟩
  have hadj : (IndexedCycle.toDigraph C₁).Adj (C₁.vertex i₀) (C₁.vertex i₁) := ⟨i₀, rfl, rfl⟩
  rw [heq] at hadj
  obtain ⟨j, hj, -⟩ := hadj
  exact Set.disjoint_left.mp hdisj ⟨i₀, rfl⟩ ⟨j, hj⟩

/-- The vertex reached after `s` forward steps along `C : D.IndexedCycle m` starting from `i₀`. -/
def IndexedCycle.walkVertex {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) (i₀ : Fin m)
    (s : ℕ) : V :=
  C.vertex ⟨(i₀.val + s) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)⟩

/-- At step `0`, `IndexedCycle.walkVertex C i₀ 0 = C.vertex i₀`. -/
@[simp] theorem IndexedCycle.walkVertex_zero {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m)
    (i₀ : Fin m) : IndexedCycle.walkVertex C i₀ 0 = C.vertex i₀ := by
  simp [walkVertex, Nat.mod_eq_of_lt i₀.isLt]

/-- Consecutive vertices along `IndexedCycle.walkVertex C i₀` are adjacent in
`IndexedCycle.toDigraph C`. -/
theorem IndexedCycle.toDigraph_adj_walkVertex {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m)
    (i₀ : Fin m) (s : ℕ) :
    (IndexedCycle.toDigraph C).Adj (IndexedCycle.walkVertex C i₀ s)
      (IndexedCycle.walkVertex C i₀ (s + 1)) := by
  have hm : 0 < m := Nat.zero_lt_of_lt i₀.isLt
  refine ⟨⟨(i₀.val + s) % m, Nat.mod_lt _ hm⟩, rfl, ?_⟩
  apply congrArg C.vertex
  apply Fin.ext
  change ((i₀.val + s) % m + 1) % m = (i₀.val + (s + 1)) % m
  rw [Nat.mod_add_mod, add_assoc]

/-- Consecutive vertices along `IndexedCycle.walkVertex C i₀` are adjacent in `D`. -/
theorem IndexedCycle.adj_walkVertex {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m)
    (i₀ : Fin m) (s : ℕ) :
    D.Adj (IndexedCycle.walkVertex C i₀ s) (IndexedCycle.walkVertex C i₀ (s + 1)) :=
  IndexedCycle.toDigraph_le C (IndexedCycle.toDigraph_adj_walkVertex C i₀ s)

/-- Stepping by any multiple of `m` returns to the starting vertex `C.vertex i₀`. -/
@[simp] theorem IndexedCycle.walkVertex_add_mul {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m)
    (i₀ : Fin m) (a s : ℕ) :
    IndexedCycle.walkVertex C i₀ (a * m + s) = IndexedCycle.walkVertex C i₀ s := by
  simp only [walkVertex]
  apply congrArg C.vertex
  apply Fin.ext
  have h : (i₀.val + (a * m + s)) % m = (i₀.val + s) % m := by
    rw [show i₀.val + (a * m + s) = (i₀.val + s) + m * a by ring, Nat.add_mul_mod_self_left]
  exact h

/-- Stepping by any multiple of `m` returns to `C.vertex i₀`. -/
@[simp] theorem IndexedCycle.walkVertex_mul {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m)
    (i₀ : Fin m) (a : ℕ) :
    IndexedCycle.walkVertex C i₀ (a * m) = C.vertex i₀ := by
  simpa using IndexedCycle.walkVertex_add_mul C i₀ a 0

/-- Stepping backwards along `IndexedCycle.walkVertex C i₀` using modular arithmetic so
`IndexedCycle.walkVertexBack C i₀ s` arrives at `C.vertex i₀` after `s` steps. -/
def IndexedCycle.walkVertexBack {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) (i₀ : Fin m)
    (s t : ℕ) : V :=
  IndexedCycle.walkVertex C i₀ (s * m - s % m + t)

/-- Stepping forward from `IndexedCycle.walkVertexBack C i₀ s` is adjacent in `D`. -/
theorem IndexedCycle.adj_walkVertexBack {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m)
    (i₀ : Fin m) (s t : ℕ) :
    D.Adj (IndexedCycle.walkVertexBack C i₀ s t) (IndexedCycle.walkVertexBack C i₀ s (t + 1)) := by
  simpa [walkVertexBack, add_assoc] using IndexedCycle.adj_walkVertex C i₀ (s * m - s % m + t)

/-- After `s` steps from `IndexedCycle.walkVertexBack C i₀ s 0`, the walk reaches `C.vertex i₀`. -/
@[simp] theorem IndexedCycle.walkVertexBack_self {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m)
    (i₀ : Fin m) (s : ℕ) :
    IndexedCycle.walkVertexBack C i₀ s s = C.vertex i₀ := by
  have hm : 0 < m := Nat.zero_lt_of_lt i₀.isLt
  have hmod_le : s % m ≤ s := Nat.mod_le s m
  have hmul_le : s % m ≤ s * m := hmod_le.trans (Nat.le_mul_of_pos_right s hm)
  have hdiv : m * (s / m) + s % m = s := Nat.div_add_mod s m
  have hmul : (s + s / m) * m = s * m + m * (s / m) := by ring
  have heq : s * m - s % m + s = (s + s / m) * m := by omega
  simp [walkVertexBack, heq]

/-- Every vertex reached by `IndexedCycle.walkVertex C i₀ s` lies in `Set.range C.vertex`. -/
theorem IndexedCycle.walkVertex_mem_range {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m)
    (i₀ : Fin m) (s : ℕ) : IndexedCycle.walkVertex C i₀ s ∈ Set.range C.vertex :=
  ⟨_, rfl⟩

end IndexedCycleHelpers

section MainSectionTwoLemmas
variable {V : Type*}

/-- If two distinct directed cycles `C₁` (length `m₁ ≥ 1`) and `C₂` (length `m₂ ≥ 1`) in `D` share
at least one vertex, then `D` is not `\mathscr{F}_{k, t+1}`-free for any
`k ≥ Nat.lcm m₁ m₂ * Nat.clog 2 (t + 1)`. -/
theorem not_isWalkFamilyFree_of_joint_indexedCycle {D : Digraph V} {m₁ m₂ k t : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (C₁ : D.IndexedCycle m₁) (C₂ : D.IndexedCycle m₂)
    (hne : IndexedCycle.toDigraph C₁ ≠ IndexedCycle.toDigraph C₂)
    (hjoint : ∃ (i₁ : Fin m₁) (i₂ : Fin m₂), C₁.vertex i₁ = C₂.vertex i₂)
    (hk : Nat.lcm m₁ m₂ * Nat.clog 2 (t + 1) ≤ k) :
    ¬ IsWalkFamilyFree D k (t + 1) := by
  obtain ⟨i₁, i₂, hv⟩ := hjoint
  let L := Nat.lcm m₁ m₂
  let q := Nat.clog 2 (t + 1)
  have hL_pos : 0 < L := Nat.lcm_pos hm₁ hm₂
  have hm₁L : m₁ ∣ L := Nat.dvd_lcm_left m₁ m₂
  have hm₂L : m₂ ∣ L := Nat.dvd_lcm_right m₁ m₂
  obtain ⟨a₁, ha₁⟩ := hm₁L
  obtain ⟨a₂, ha₂⟩ := hm₂L
  have hwalk_ne : ∃ r : ℕ, r < L ∧
      IndexedCycle.walkVertex C₁ i₁ r ≠ IndexedCycle.walkVertex C₂ i₂ r := by
    by_contra hall
    push Not at hall
    have hall' : ∀ r : ℕ, r ≤ L →
        IndexedCycle.walkVertex C₁ i₁ r = IndexedCycle.walkVertex C₂ i₂ r := by
      intro r hr
      rcases lt_or_eq_of_le hr with hlt | rfl
      · exact hall r hlt
      · have hL1 : IndexedCycle.walkVertex C₁ i₁ L = C₁.vertex i₁ := by
          simpa [L, ha₁, mul_comm] using IndexedCycle.walkVertex_mul C₁ i₁ a₁
        have hL2 : IndexedCycle.walkVertex C₂ i₂ L = C₂.vertex i₂ := by
          simpa [L, ha₂, mul_comm] using IndexedCycle.walkVertex_mul C₂ i₂ a₂
        rw [hL1, hL2, hv]
    have hsub12 : IndexedCycle.toDigraph C₁ ≤ IndexedCycle.toDigraph C₂ := by
      rintro x y ⟨j, rfl, rfl⟩
      let s := (j.val + m₁ - i₁.val) % m₁
      have hs_lt : s < m₁ := Nat.mod_lt _ hm₁
      have hm₁_le : m₁ ≤ L := Nat.le_of_dvd hL_pos (Nat.dvd_lcm_left m₁ m₂)
      have hs_le : s + 1 ≤ L := by omega
      have hidx : (⟨(i₁.val + s) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) = j := by
        apply Fin.ext
        have hjlt := j.isLt
        have hi₁lt := i₁.isLt
        dsimp only [s]
        rw [Nat.add_mod_mod, show i₁.val + (j.val + m₁ - i₁.val) = j.val + m₁ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
      have hx_eq : IndexedCycle.walkVertex C₁ i₁ s = C₁.vertex j := by
        change C₁.vertex ⟨(i₁.val + s) % m₁, _⟩ = C₁.vertex j
        exact congrArg C₁.vertex hidx
      have hy_eq : IndexedCycle.walkVertex C₁ i₁ (s + 1) =
          C₁.vertex ⟨(j.val + 1) % m₁, Nat.mod_lt _ hm₁⟩ := by
        change C₁.vertex ⟨(i₁.val + (s + 1)) % m₁, _⟩ = _
        apply congrArg C₁.vertex
        apply Fin.ext
        have : (i₁.val + s) % m₁ = j.val := congrArg Fin.val hidx
        change (i₁.val + (s + 1)) % m₁ = (j.val + 1) % m₁
        rw [← add_assoc, ← Nat.mod_add_mod (i₁.val + s) m₁ 1, this]
      rw [← hx_eq, ← hy_eq, hall' s (by omega), hall' (s + 1) hs_le]
      exact IndexedCycle.toDigraph_adj_walkVertex C₂ i₂ s
    have hsub21 : IndexedCycle.toDigraph C₂ ≤ IndexedCycle.toDigraph C₁ := by
      rintro x y ⟨j, rfl, rfl⟩
      let s := (j.val + m₂ - i₂.val) % m₂
      have hs_lt : s < m₂ := Nat.mod_lt _ hm₂
      have hm₂_le : m₂ ≤ L := Nat.le_of_dvd hL_pos (Nat.dvd_lcm_right m₁ m₂)
      have hs_le : s + 1 ≤ L := by omega
      have hidx : (⟨(i₂.val + s) % m₂, Nat.mod_lt _ hm₂⟩ : Fin m₂) = j := by
        apply Fin.ext
        have hjlt := j.isLt
        have hi₂lt := i₂.isLt
        dsimp only [s]
        rw [Nat.add_mod_mod, show i₂.val + (j.val + m₂ - i₂.val) = j.val + m₂ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
      have hx_eq : IndexedCycle.walkVertex C₂ i₂ s = C₂.vertex j := by
        change C₂.vertex ⟨(i₂.val + s) % m₂, _⟩ = C₂.vertex j
        exact congrArg C₂.vertex hidx
      have hy_eq : IndexedCycle.walkVertex C₂ i₂ (s + 1) =
          C₂.vertex ⟨(j.val + 1) % m₂, Nat.mod_lt _ hm₂⟩ := by
        change C₂.vertex ⟨(i₂.val + (s + 1)) % m₂, _⟩ = _
        apply congrArg C₂.vertex
        apply Fin.ext
        have : (i₂.val + s) % m₂ = j.val := congrArg Fin.val hidx
        change (i₂.val + (s + 1)) % m₂ = (j.val + 1) % m₂
        rw [← add_assoc, ← Nat.mod_add_mod (i₂.val + s) m₂ 1, this]
      rw [← hx_eq, ← hy_eq, ← hall' s (by omega), ← hall' (s + 1) hs_le]
      exact IndexedCycle.toDigraph_adj_walkVertex C₁ i₁ s
    exact hne (le_antisymm hsub12 hsub21)
  obtain ⟨r₀, hr₀_lt, hr₀_ne⟩ := hwalk_ne
  let v := C₁.vertex i₁
  let vEnd := IndexedCycle.walkVertex C₁ i₁ (k - q * L)
  have hk_ge : q * L ≤ k := by simpa [L, q, mul_comm] using hk
  let block : Bool → ℕ → V := fun b r ↦
    if b then IndexedCycle.walkVertex C₂ i₂ r else IndexedCycle.walkVertex C₁ i₁ r
  have hblock_zero (b : Bool) : block b 0 = v := by
    cases b <;> simp [block, v, hv]
  have hblock_L (b : Bool) : block b L = v := by
    cases b
    · simpa [block, L, ha₁, mul_comm, v] using IndexedCycle.walkVertex_mul C₁ i₁ a₁
    · simpa [block, L, ha₂, mul_comm, v, hv] using IndexedCycle.walkVertex_mul C₂ i₂ a₂
  have hblock_adj (b : Bool) (r : ℕ) : D.Adj (block b r) (block b (r + 1)) := by
    cases b
    · exact IndexedCycle.adj_walkVertex C₁ i₁ r
    · exact IndexedCycle.adj_walkVertex C₂ i₂ r
  let seq : Fin (t + 1) → Fin (k + 1) → V := fun j idx ↦
    if hlt : idx.val < q * L then
      block (Nat.testBit j.val (idx.val / L)) (idx.val % L)
    else
      IndexedCycle.walkVertex C₁ i₁ (idx.val - q * L)
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  push Not
  refine ⟨v, vEnd, seq, fun j₁ j₂ heq ↦ ?_, fun j ↦ ⟨?_, ?_, fun idx ↦ ?_⟩⟩
  · apply Fin.ext
    by_contra hj_ne
    have hpow : t + 1 ≤ 2 ^ q := Nat.le_pow_clog (by decide : 1 < 2) (t + 1)
    have hdiff : ∃ d : ℕ, d < q ∧ Nat.testBit j₁.val d ≠ Nat.testBit j₂.val d := by
      by_contra hsame
      push Not at hsame
      apply hj_ne
      apply Nat.eq_of_testBit_eq
      intro d
      by_cases hd : d < q
      · exact hsame d hd
      · have h1 : j₁.val < 2 ^ d := lt_of_lt_of_le (j₁.isLt.trans_le hpow)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hd))
        have h2 : j₂.val < 2 ^ d := lt_of_lt_of_le (j₂.isLt.trans_le hpow)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hd))
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    obtain ⟨d, hdq, hbit⟩ := hdiff
    have hpos_lt : d * L + r₀ < q * L := by
      have : (d + 1) * L ≤ q * L := Nat.mul_le_mul_right L hdq
      nlinarith
    have hidx_lt : d * L + r₀ < k + 1 := by omega
    have hval := congrFun heq ⟨d * L + r₀, hidx_lt⟩
    simp only [seq, hpos_lt, ↓reduceDIte] at hval
    have hdiv : (d * L + r₀) / L = d := by
      rw [mul_comm d L, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hr₀_lt, add_zero]
    have hmod : (d * L + r₀) % L = r₀ := by
      rw [mul_comm d L, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt]
    rw [hdiv, hmod] at hval
    cases hb₁ : Nat.testBit j₁.val d <;> cases hb₂ : Nat.testBit j₂.val d
    · exact absurd (hb₁.trans hb₂.symm) hbit
    · rw [hb₁, hb₂] at hval
      exact hr₀_ne hval
    · rw [hb₁, hb₂] at hval
      exact hr₀_ne hval.symm
    · exact absurd (hb₁.trans hb₂.symm) hbit
  · by_cases hq0 : q = 0
    · simp [seq, hq0, v]
    · have hpos : 0 < q * L := Nat.mul_pos (Nat.pos_of_ne_zero hq0) hL_pos
      simp [seq, hpos, hblock_zero]
  · have hnot : ¬ k < q * L := by omega
    simp [seq, hnot, vEnd]
  · change D.Adj (seq j ⟨idx.val, by omega⟩) (seq j ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 < q * L
    · have h0 : idx.val < q * L := by omega
      simp only [seq, h0, h1, ↓reduceDIte]
      by_cases hwrap : idx.val % L + 1 < L
      · have hdiv_eq : (idx.val + 1) / L = idx.val / L := by
          have hstep : idx.val + 1 = L * (idx.val / L) + (idx.val % L + 1) := by
            have := Nat.div_add_mod idx.val L; omega
          rw [hstep, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hwrap, add_zero]
        have hmod_eq : (idx.val + 1) % L = idx.val % L + 1 := by
          have hstep : idx.val + 1 = L * (idx.val / L) + (idx.val % L + 1) := by
            have := Nat.div_add_mod idx.val L; omega
          rw [hstep, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
        rw [hdiv_eq, hmod_eq]
        exact hblock_adj _ _
      · have hlast : idx.val % L + 1 = L := by have := Nat.mod_lt idx.val hL_pos; omega
        have hstep : idx.val + 1 = (idx.val / L + 1) * L := by
          have := Nat.div_add_mod idx.val L; nlinarith
        have hmod_eq : (idx.val + 1) % L = 0 := by rw [hstep, Nat.mul_mod_left]
        rw [hmod_eq, hblock_zero]
        have hadj := hblock_adj (Nat.testBit j.val (idx.val / L)) (idx.val % L)
        rwa [hlast, hblock_L] at hadj
    · by_cases h0 : idx.val < q * L
      · have heq : idx.val + 1 = q * L := by omega
        have hlast : idx.val % L + 1 = L := by
          by_contra hneL
          have hwrap : idx.val % L + 1 < L := by have := Nat.mod_lt idx.val hL_pos; omega
          have hdiv_mod := Nat.div_add_mod idx.val L
          have hmod_1 : (idx.val + 1) % L = idx.val % L + 1 := by
            rw [show idx.val + 1 = L * (idx.val / L) + (idx.val % L + 1) by omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
          have hmod_0 : (idx.val + 1) % L = 0 := by rw [heq, Nat.mul_mod_left]
          omega
        simp only [seq, h0, ↓reduceDIte, heq, lt_irrefl, Nat.sub_self,
          IndexedCycle.walkVertex_zero C₁]
        have hadj := hblock_adj (Nat.testBit j.val (idx.val / L)) (idx.val % L)
        rwa [hlast, hblock_L] at hadj
      · simp only [seq, h0, h1, ↓reduceDIte]
        have hsub : idx.val + 1 - q * L = (idx.val - q * L) + 1 := by omega
        rw [hsub]
        exact IndexedCycle.adj_walkVertex C₁ i₁ _

/-- If two distinct directed cycles `C₁` (`m₁ ≥ 1`) and `C₂` (`m₂ ≥ 1`) in `D` are connected by a
directed arc, then `D` is not `\mathscr{F}_{k, t+1}`-free for any
`k ≥ t * Nat.lcm m₁ m₂ + 1`. -/
theorem not_isWalkFamilyFree_of_arc_connected_indexedCycle {D : Digraph V} {m₁ m₂ k t : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (C₁ : D.IndexedCycle m₁) (C₂ : D.IndexedCycle m₂)
    (hne : IndexedCycle.toDigraph C₁ ≠ IndexedCycle.toDigraph C₂)
    (hconn : ∃ (i₁ : Fin m₁) (i₂ : Fin m₂),
      D.Adj (C₁.vertex i₁) (C₂.vertex i₂) ∨ D.Adj (C₂.vertex i₂) (C₁.vertex i₁))
    (hk : t * Nat.lcm m₁ m₂ + 1 ≤ k) :
    ¬ IsWalkFamilyFree D k (t + 1) := by
  by_cases hinter : ∃ (i₁ : Fin m₁) (i₂ : Fin m₂), C₁.vertex i₁ = C₂.vertex i₂
  · have hclog : Nat.clog 2 (t + 1) ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · apply Nat.clog_le_of_le_pow
        have hpow : t + 1 ≤ 2 ^ t := by
          clear * -
          induction t with
          | zero => simp
          | succ n ih => rw [pow_succ]; omega
        exact hpow
    have hL := Nat.mul_le_mul_left (Nat.lcm m₁ m₂) hclog
    have hk' : Nat.lcm m₁ m₂ * Nat.clog 2 (t + 1) ≤ k := by nlinarith
    exact not_isWalkFamilyFree_of_joint_indexedCycle hm₁ hm₂ C₁ C₂ hne hinter hk'
  · push Not at hinter
    have hdisj : Disjoint (Set.range C₁.vertex) (Set.range C₂.vertex) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i₁, rfl⟩ ⟨i₂, heq⟩
      exact hinter i₁ i₂ heq.symm
    have hdir : ∀ {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
        (A : D.IndexedCycle n₁) (B : D.IndexedCycle n₂)
        (hdisjAB : Disjoint (Set.range A.vertex) (Set.range B.vertex))
        {i₀ : Fin n₁} {j₀ : Fin n₂} (hadj : D.Adj (A.vertex i₀) (B.vertex j₀))
        (hkAB : t * Nat.lcm n₁ n₂ + 1 ≤ k),
        ¬ IsWalkFamilyFree D k (t + 1) := by
      intro n₁ n₂ hn₁ hn₂ A B hdisjAB i₀ j₀ hadj hkAB
      let L := Nat.lcm n₁ n₂
      obtain ⟨a₁, ha₁⟩ := Nat.dvd_lcm_left n₁ n₂
      obtain ⟨a₂, ha₂⟩ := Nat.dvd_lcm_right n₁ n₂
      change L = n₁ * a₁ at ha₁
      change L = n₂ * a₂ at ha₂
      have hk_L : t * L + 1 ≤ k := hkAB
      let u := A.vertex i₀
      let vEnd := IndexedCycle.walkVertex B j₀ (k - 1)
      let seq : Fin (t + 1) → Fin (k + 1) → V := fun b idx ↦
        if idx.val ≤ b.val * L then IndexedCycle.walkVertex A i₀ idx.val
        else IndexedCycle.walkVertex B j₀ (idx.val - (b.val * L + 1))
      rw [isWalkFamilyFree_iff_not_exists_fin_seq]
      push Not
      refine ⟨u, vEnd, seq, fun b₁ b₂ heq ↦ ?_, fun b ↦ ⟨?_, ?_, fun idx ↦ ?_⟩⟩
      · by_contra hbne
        wlog hlt : b₁.val < b₂.val generalizing b₁ b₂
        · exact this b₂ b₁ heq.symm (Ne.symm hbne) (lt_of_le_of_ne (Nat.le_of_not_gt hlt)
            (fun h ↦ hbne (Fin.ext h.symm)))
        have hL_pos : 0 < L := Nat.lcm_pos hn₁ hn₂
        have hb₁L : b₁.val * L + 1 ≤ b₂.val * L := by
          have : (b₁.val + 1) * L ≤ b₂.val * L := Nat.mul_le_mul_right L hlt
          nlinarith
        have hble : b₁.val * L ≤ t * L := Nat.mul_le_mul_right L (Nat.le_of_lt_succ b₁.isLt)
        have hk_b₁ : b₁.val * L + 1 < k + 1 := by omega
        have hval := congrFun heq ⟨b₁.val * L + 1, hk_b₁⟩
        have hnot : ¬ b₁.val * L + 1 ≤ b₁.val * L := by omega
        simp only [seq, hnot, ↓reduceIte, hb₁L] at hval
        exact Set.disjoint_left.mp hdisjAB (IndexedCycle.walkVertex_mem_range A i₀ _)
          (hval ▸ IndexedCycle.walkVertex_mem_range B j₀ _)
      · simp [seq, u]
      · have hble : b.val * L ≤ t * L := Nat.mul_le_mul_right L (Nat.le_of_lt_succ b.isLt)
        have hb_le : b.val * L + 1 ≤ k := by omega
        have hnot : ¬ k ≤ b.val * L := by omega
        simp only [seq, Fin.val_last, hnot, ↓reduceIte]
        have hstep : k - 1 = (b.val * a₂) * n₂ + (k - (b.val * L + 1)) := by
          have hLmul : b.val * L = (b.val * a₂) * n₂ := by
            calc
              b.val * L = b.val * (n₂ * a₂) := by rw [ha₂]
              _ = (b.val * a₂) * n₂ := by ring
          omega
        dsimp only [vEnd]
        rw [hstep, IndexedCycle.walkVertex_add_mul B]
      · change D.Adj (seq b ⟨idx.val, by omega⟩) (seq b ⟨idx.val + 1, by omega⟩)
        by_cases h1 : idx.val + 1 ≤ b.val * L
        · have h0 : idx.val ≤ b.val * L := by omega
          simp only [seq, h0, h1, ↓reduceIte]
          exact IndexedCycle.adj_walkVertex A i₀ _
        · by_cases h0 : idx.val ≤ b.val * L
          · have heq : idx.val = b.val * L := by omega
            simp only [seq, heq, le_rfl, ↓reduceIte, show ¬ b.val * L + 1 ≤ b.val * L by omega,
              Nat.sub_self, IndexedCycle.walkVertex_zero B]
            have hA : IndexedCycle.walkVertex A i₀ (b.val * L) = A.vertex i₀ := by
              rw [show b.val * L = (b.val * a₁) * n₁ by rw [ha₁]; ring]
              exact IndexedCycle.walkVertex_mul A i₀ (b.val * a₁)
            rwa [hA]
          · simp only [seq, h0, h1, ↓reduceIte]
            have hsub : idx.val + 1 - (b.val * L + 1) = (idx.val - (b.val * L + 1)) + 1 := by
              omega
            rw [hsub]
            exact IndexedCycle.adj_walkVertex B j₀ _
    obtain ⟨i₁, i₂, hadj | hadj⟩ := hconn
    · exact hdir hm₁ hm₂ C₁ C₂ hdisj hadj hk
    · exact hdir hm₂ hm₁ C₂ C₁ hdisj.symm hadj (by simpa [Nat.lcm_comm] using hk)

/-- Any loopless finite digraph `D` with `(Fintype.card V).choose 2` arcs is either a transitive
tournament or has extended digirth `D.egirth ≤ 3`. -/
theorem isTransTournament_or_egirth_le_three {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (harc : D.arcCount = (Fintype.card V).choose 2) :
    IsTransTournament D ∨ D.egirth ≤ 3 := by
  classical
  by_cases h3 : D.egirth ≤ 3
  · exact .inr h3
  · refine .inl ?_
    have hgt3 : (3 : ℕ∞) < D.egirth := lt_of_not_ge h3
    have hno2 : ∀ u v : V, ¬ (D.Adj u v ∧ D.Adj v u) := by
      intro u v ⟨huv, hvu⟩
      have hne : u ≠ v := hloop.ne_of_adj huv
      let C : D.IndexedCycle 2 :=
        ⟨fun i ↦ if i = 0 then u else v,
          fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [hne.symm],
          fun i ↦ by fin_cases i <;> simpa using ‹_›⟩
      have heg2 : D.egirth ≤ (2 : ℕ) :=
        egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mpr ⟨2, by decide, le_rfl, ⟨C⟩⟩
      exact not_lt_of_ge (heg2.trans (by decide : (2 : ℕ∞) ≤ 3)) hgt3
    have hori : D.IsOriented := isOriented_iff.mpr fun u v huv hvu ↦ hno2 u v ⟨huv, hvu⟩
    have hDori : D.IsOrientationOf D.toSimpleGraphInclusive :=
      isOrientationOf_iff_inf_reverse_and_sup_reverse.mpr ⟨by
        ext u v
        simp only [inf_adj, reverse_adj, bot_adj, iff_false, not_and]
        exact fun huv hvu ↦ hno2 u v ⟨huv, hvu⟩, by
        ext u v
        simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj, toSimpleGraphInclusive,
          SimpleGraph.fromRel_adj]
        exact ⟨fun h ↦ h.elim (fun huv ↦ ⟨hloop.ne_of_adj huv, .inl huv⟩)
            (fun hvu ↦ ⟨(hloop.ne_of_adj hvu).symm, .inr hvu⟩),
          fun ⟨_, h⟩ ↦ h⟩⟩
    have hcard_edge : #D.toSimpleGraphInclusive.edgeFinset = #(⊤ : SimpleGraph V).edgeFinset := by
      rw [← hDori.arcCount_eq_card_edgeFinset, harc,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    have htop : D.toSimpleGraphInclusive = ⊤ :=
      SimpleGraph.edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le (fun e he ↦ by
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        induction e with
        | h x y => exact D.toSimpleGraphInclusive.ne_of_adj he) hcard_edge.ge)
    have htourn : D.IsTournament := by rwa [isTournament_iff, ← htop]
    refine ⟨htourn, ⟨fun u v w huv hvw ↦ ?_⟩⟩
    have huv_ne : u ≠ v := htourn.isLoopless.ne_of_adj huv
    have hvw_ne : v ≠ w := htourn.isLoopless.ne_of_adj hvw
    have huw_ne : u ≠ w := fun heq ↦ htourn.isOriented.not_adj_symm huv (heq ▸ hvw)
    exact (htourn.adj_or_adj huw_ne).resolve_right fun hwu ↦ by
      let C : D.IndexedCycle 3 :=
        ⟨fun i ↦ match i with | 0 => u | 1 => v | 2 => w,
          fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all,
          fun i ↦ by fin_cases i <;> assumption⟩
      have heg3 : D.egirth ≤ (3 : ℕ) :=
        egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mpr ⟨3, by decide, le_rfl, ⟨C⟩⟩
      exact h3 (by simpa using heg3)

/-- If `D` is `\mathscr{F}_{k, t+1}`-free with `k ≥ 2 * Nat.clog 2 (t + 1)`, then
`incidentDegree D u ≤ Fintype.card V` for every vertex `u`. -/
theorem incidentDegree_le_card_of_isWalkFamilyFree {V : Type*} [Fintype V] {D : Digraph V}
    {k t : ℕ} (hfree : IsWalkFamilyFree D k (t + 1)) (hk : 2 * Nat.clog 2 (t + 1) ≤ k) (u : V) :
    incidentDegree D u ≤ Fintype.card V := by
  classical
  by_contra hgt
  have hge : Fintype.card V + 1 ≤ incidentDegree D u := by omega
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  by_cases hloop : D.Adj u u
  · let outS := (Finset.univ.filter fun w ↦ D.Adj u w).erase u
    let inS := (Finset.univ.filter fun w ↦ D.Adj w u).erase u
    have hout : #outS + 1 = D.outDegree u := by
      rw [outDegree_eq_card_filter]
      exact Finset.card_erase_add_one (mem_filter.mpr ⟨mem_univ u, hloop⟩)
    have hin : #inS + 1 = D.inDegree u := by
      rw [inDegree_eq_card_filter]
      exact Finset.card_erase_add_one (mem_filter.mpr ⟨mem_univ u, hloop⟩)
    have hdeg : incidentDegree D u = D.outDegree u + D.inDegree u - 1 := by
      rw [incidentDegree_def]
      split_ifs
      rfl
    have hsum : Fintype.card V ≤ #outS + #inS := by omega
    have hunion : #(outS ∪ inS) ≤ Fintype.card V - 1 := by
      have hsub : outS ∪ inS ⊆ Finset.univ.erase u := by
        intro w hw
        simp only [outS, inS, mem_union, mem_erase, ne_eq, mem_filter, mem_univ, and_true]
          at hw ⊢
        rcases hw with ⟨hne, _⟩ | ⟨hne, _⟩ <;> exact hne
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (mem_univ u))
    have hinter : 1 ≤ #(outS ∩ inS) := by
      have := Finset.card_union_add_card_inter outS inS
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hinter
    simp only [outS, inS, mem_inter, mem_erase, mem_filter, mem_univ, true_and] at hv
    have huv_ne : v ≠ u := hv.1.1
    let C₁ : D.IndexedCycle 1 := ⟨fun _ ↦ u, fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ hloop⟩
    let C₂ : D.IndexedCycle 2 :=
      ⟨fun i ↦ if i = 0 then u else v,
        fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [huv_ne.symm],
        fun i ↦ by fin_cases i <;> [exact hv.1.2; exact hv.2.2]⟩
    have hne : IndexedCycle.toDigraph C₁ ≠ IndexedCycle.toDigraph C₂ := by
      intro heq
      have hadj : (IndexedCycle.toDigraph C₂).Adj u v := ⟨0, rfl, rfl⟩
      rw [← heq] at hadj
      obtain ⟨i, hi1, hi2⟩ := hadj
      exact huv_ne (hi1.symm.trans hi2).symm
    have hL : Nat.lcm 1 2 = 2 := by decide
    exact absurd hfree (not_isWalkFamilyFree_of_joint_indexedCycle le_rfl (by decide) C₁ C₂ hne
      ⟨0, 0, rfl⟩ (by simpa [hL] using hk))
  · let outS := Finset.univ.filter fun w ↦ D.Adj u w
    let inS := Finset.univ.filter fun w ↦ D.Adj w u
    have hout : #outS = D.outDegree u := by rw [outDegree_eq_card_filter]
    have hin : #inS = D.inDegree u := by rw [inDegree_eq_card_filter]
    have hdeg : incidentDegree D u = #outS + #inS := by
      rw [incidentDegree_def]
      split_ifs
      rw [hout, hin]
    have hsub : outS ∪ inS ⊆ Finset.univ.erase u := by
      intro w hw
      simp only [outS, inS, mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq,
        and_true] at hw ⊢
      rcases hw with huw | hwu
      · exact fun heq ↦ hloop (heq ▸ huw)
      · exact fun heq ↦ hloop (heq ▸ hwu)
    have hunion : #(outS ∪ inS) ≤ Fintype.card V - 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (mem_univ u))
    have hinter : 2 ≤ #(outS ∩ inS) := by
      have := Finset.card_union_add_card_inter outS inS
      omega
    obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hinter)
    simp only [outS, inS, mem_inter, mem_filter, mem_univ, true_and] at hv₁ hv₂
    have hv₁u : v₁ ≠ u := fun heq ↦ hloop (heq ▸ hv₁.1)
    have hv₂u : v₂ ≠ u := fun heq ↦ hloop (heq ▸ hv₂.1)
    let C₁ : D.IndexedCycle 2 :=
      ⟨fun i ↦ if i = 0 then u else v₁,
        fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [hv₁u.symm],
        fun i ↦ by fin_cases i <;> [exact hv₁.1; exact hv₁.2]⟩
    let C₂ : D.IndexedCycle 2 :=
      ⟨fun i ↦ if i = 0 then u else v₂,
        fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [hv₂u.symm],
        fun i ↦ by fin_cases i <;> [exact hv₂.1; exact hv₂.2]⟩
    have hne : IndexedCycle.toDigraph C₁ ≠ IndexedCycle.toDigraph C₂ := by
      intro heq
      have hadj : (IndexedCycle.toDigraph C₁).Adj u v₁ := ⟨0, rfl, rfl⟩
      rw [heq] at hadj
      obtain ⟨i, hi1, hi2⟩ := hadj
      fin_cases i
      · exact hvne hi2.symm
      · dsimp [C₂] at hi1; exact hv₂u hi1
    have hL : Nat.lcm 2 2 = 2 := by decide
    exact absurd hfree (not_isWalkFamilyFree_of_joint_indexedCycle (by decide) (by decide) C₁ C₂ hne
      ⟨0, 0, rfl⟩ (by simpa [hL] using hk))

end MainSectionTwoLemmas

section SubsetWalkHelpers

/-- If a finite set `S` has cardinality at least `q`, then `2 ^ q ≤ #{T : Finset α | T ⊆ S}`
is witnessed by an injection `Fin (2 ^ q) → {T : Finset α // T ⊆ S}`. -/
theorem exists_inj_fin_two_pow_to_subset {α : Type*} {S : Finset α} {q : ℕ}
    (hq : q ≤ #S) :
    ∃ f : Fin (2 ^ q) → {T : Finset α // T ⊆ S}, Function.Injective f := by
  classical
  let e : Fin (#S.powerset) ≃ S.powerset :=
    ((Fintype.equivFin S.powerset).trans (finCongr (Fintype.card_coe S.powerset))).symm
  have hpow : 2 ^ q ≤ #S.powerset := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) hq
  refine ⟨fun i ↦ ⟨(e ⟨i.val, i.isLt.trans_le hpow⟩).1,
      Finset.mem_powerset.mp (e ⟨i.val, i.isLt.trans_le hpow⟩).2⟩,
    fun i j hij ↦ Fin.ext ?_⟩
  have hsub : e ⟨i.val, i.isLt.trans_le hpow⟩ = e ⟨j.val, j.isLt.trans_le hpow⟩ :=
    Subtype.ext (congrArg (fun x : {T : Finset α // T ⊆ S} ↦ x.1) hij)
  exact congrArg (@Fin.val (#S.powerset)) (e.injective hsub)

/-- Among subsets of a nonempty finite set `S` (`1 ≤ #S`), each parity class
`#{T ∈ S.powerset | #T % 2 = p}` (`p < 2`) has cardinality `2 ^ (#S - 1)`. -/
theorem card_powerset_filter_mod_two {α : Type*} {S : Finset α}
    (hS : 1 ≤ #S) (p : ℕ) (hp : p < 2) :
    #{T ∈ S.powerset | #T % 2 = p} = 2 ^ (#S - 1) := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hS
  let S' := S.erase a
  have haS' : a ∉ S' := Finset.notMem_erase a S
  have hS'_card : #S' = #S - 1 := Finset.card_erase_of_mem ha
  refine (Finset.card_bij (t := S'.powerset)
    (fun T _ ↦ T.erase a)
    (fun T hT ↦ Finset.mem_powerset.mpr
      (Finset.erase_subset_erase a (Finset.mem_powerset.mp (mem_filter.mp hT).1)))
    (fun T₁ hT₁ T₂ hT₂ h ↦ by
      have hT₁' := (mem_filter.mp hT₁).2
      have hT₂' := (mem_filter.mp hT₂).2
      by_cases h1 : a ∈ T₁ <;> by_cases h2 : a ∈ T₂
      · rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, h]
      · exfalso
        have hc1 : #(T₁.erase a) + 1 = #T₁ := Finset.card_erase_add_one h1
        have hc2 : T₂.erase a = T₂ := Finset.erase_eq_of_notMem h2
        rw [h, hc2] at hc1
        omega
      · exfalso
        have hc1 : T₁.erase a = T₁ := Finset.erase_eq_of_notMem h1
        have hc2 : #(T₂.erase a) + 1 = #T₂ := Finset.card_erase_add_one h2
        rw [← h, hc1] at hc2
        omega
      · rwa [Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2] at h)
    (fun U hU ↦ by
      have hUS' := Finset.mem_powerset.mp hU
      have haU : a ∉ U := fun h ↦ haS' (hUS' h)
      by_cases hpar : #U % 2 = p
      · refine ⟨U, mem_filter.mpr ⟨Finset.mem_powerset.mpr (hUS'.trans (Finset.erase_subset a S)),
          hpar⟩, Finset.erase_eq_of_notMem haU⟩
      · refine ⟨insert a U, mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
          Finset.erase_insert haU⟩
        · exact Finset.insert_subset_iff.mpr ⟨ha, hUS'.trans (Finset.erase_subset a S)⟩
        · rw [Finset.card_insert_of_notMem haU]
          omega)).trans ?_
  rw [Finset.card_powerset, hS'_card]

/-- If `1 ≤ #S` and `q ≤ #S - 1`, then for any `p < 2`, there is an injection from `Fin (2 ^ q)`
into subsets `T ⊆ S` satisfying `#T % 2 = p`. -/
theorem exists_inj_fin_two_pow_to_subset_parity {α : Type*} {S : Finset α}
    (hS : 1 ≤ #S) {q : ℕ} (hq : q ≤ #S - 1) (p : ℕ) (hp : p < 2) :
    ∃ f : Fin (2 ^ q) → {T : Finset α // T ⊆ S ∧ #T % 2 = p}, Function.Injective f := by
  classical
  let F := {T ∈ S.powerset | #T % 2 = p}
  have hcard : Fintype.card (Fin (2 ^ q)) ≤ Fintype.card F := by
    rw [Fintype.card_fin, Fintype.card_coe, card_powerset_filter_mod_two hS p hp]
    exact Nat.pow_le_pow_right (by decide) hq
  let e := (Function.Embedding.nonempty_of_card_le hcard).some
  refine ⟨fun i ↦ ⟨(e i).1, Finset.mem_powerset.mp (mem_filter.mp (e i).2).1,
    (mem_filter.mp (e i).2).2⟩, fun i j hij ↦ e.injective ?_⟩
  exact Subtype.ext (congrArg (fun x : {T : Finset α // T ⊆ S ∧ #T % 2 = p} ↦ x.1) hij)

end SubsetWalkHelpers

end Papers.arxiv_2106_00212
