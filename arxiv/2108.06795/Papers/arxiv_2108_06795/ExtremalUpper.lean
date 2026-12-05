module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.Counting
public import Papers.arxiv_2108_06795.SimpleSixCycle
public import Papers.arxiv_2108_06795.EdgeNeighborhood

import Mathlib.Data.Finset.Powerset

/-!
# Extremal Upper Bound $T(v) \leq 3v$ for Symmetric Configurations $v_3$

Formalizes under standard Lean axioms Theorem 3.1 (``), the edge-girth-regularity
equality characterization (`triangleCount P L = 3v ↔ ∀ e, edgeSixCycleCount P L e = 6`), Fano
uniqueness at $4v$, and the Möbius–Kantor $8_3$ witness ($T(8) = 24$) from Section 3
(``) of Erskine, Griggs, and Širáň, *"Fragments in symmetric configurations
with block size 3"* (`arXiv:2108.06795v1` / `arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.IsEdhSubgraph`,
  `Papers.arxiv_2108_06795.exists_edhSubgraph_of_edgeSixCycleCount_eq_seven`,
  `Papers.arxiv_2108_06795.disjoint_of_isEdhSubgraph_ne`:
  induced `14`-vertex edge-deleted Heawood subgraphs around edges lying in `7` six-cycles, their
  two-edge boundary structure, zero `6`-cycles on boundary edges, and vertex disjointness.
- `Papers.arxiv_2108_06795.triangleCount_lt_of_exists_seven`,
  `Papers.arxiv_2108_06795.triangleCount_le_three_mul`,
  `Papers.arxiv_2108_06795.maxTriangleCount_le_three_mul`:
  strict inequality `t < 3v` when an edge lies in `7` six-cycles, and Theorem 3.1 (`T(v) ≤ 3v`
  for all `v ≥ 8`).
- `Papers.arxiv_2108_06795.triangleCount_eq_three_mul_iff`,
  `Papers.arxiv_2108_06795.triangleCount_eq_four_mul_iff`,
  `Papers.arxiv_2108_06795.maxTriangleCount_eq_four_mul_iff`:
  edge-girth-regularity characterization of `t = 3v` (`v ≥ 8`) and uniqueness of `v = 7` at `4v`.
- `Papers.arxiv_2108_06795.MobiusKantorLine`,
  `Papers.arxiv_2108_06795.isConnectedSymmetricConfig_mobiusKantor`,
  `Papers.arxiv_2108_06795.mobiusKantor_triangleCount_eq`,
  `Papers.arxiv_2108_06795.maxTriangleCount_eight_eq`,
  `Papers.arxiv_2108_06795.mobiusKantor_edgeSixCycleCount_eq_six`:
  the Möbius–Kantor configuration $8_3$ attaining $T(8) = 24$ with every Levi edge in `6`
  six-cycles.

## Source correspondence

- `Fragments.tex`:
  - Section ``, line 97: uniqueness of $7_3$ attaining $4v$.
  - Section ``, Theorem `` (lines 158–178): proof of $T(v) \le 3v$
    for $v \ge 8$, edge-girth-regularity equality condition, and the $8_3$ Möbius–Kantor witness.
- `EDH.tex`: Figure ``.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

section EdhSubgraphDecomposition

/-- A `14`-vertex subset `S : Finset (P ⊕ L)` is an edge-deleted Heawood subgraph of
`Configuration.leviGraph P L` if `S.card = 14` and the induced subgraph on `S` is isomorphic to
`edhGraph`. -/
@[expose] def IsEdhSubgraph (P L : Type*) [Membership P L] (S : Finset (P ⊕ L)) : Prop :=
  S.card = 14 ∧ Nonempty (edhGraph ≃g (Configuration.leviGraph P L).induce S)

/-- Definitional unfolding of `IsEdhSubgraph`. -/
lemma isEdhSubgraph_def (P L : Type*) [Membership P L] (S : Finset (P ⊕ L)) :
    IsEdhSubgraph P L S =
      (S.card = 14 ∧ Nonempty (edhGraph ≃g (Configuration.leviGraph P L).induce S)) := rfl

/-- Explicit characterization of `IsEdhSubgraph`. -/
@[simp, grind =] lemma isEdhSubgraph_iff (P L : Type*) [Membership P L] {S : Finset (P ⊕ L)} :
    IsEdhSubgraph P L S ↔
      S.card = 14 ∧ Nonempty (edhGraph ≃g (Configuration.leviGraph P L).induce S) := Iff.rfl

private lemma pair_sum_three_cases {α : Type*} [DecidableEq α] {X : Finset α} (hX : X.card = 2)
    {f : α → ℕ} (hf : ∀ x ∈ X, f x ≤ 2) (hsum : ∑ x ∈ X, f x = 3) :
    ∃ x₁ x₂ : α, x₁ ≠ x₂ ∧ X = {x₁, x₂} ∧ f x₁ = 2 ∧ f x₂ = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX
  rw [Finset.sum_pair hab] at hsum
  have ha := hf a (Finset.mem_insert_self _ _)
  have hb := hf b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  by_cases ha2 : f a = 2
  · exact ⟨a, b, hab, rfl, ha2, by omega⟩
  · exact ⟨b, a, hab.symm, Finset.pair_comm a b, by omega, by omega⟩

private lemma pair_sum_four_cases {α : Type*} {X : Finset α} (hX : X.card = 2)
    {f : α → ℕ} (hf : ∀ x ∈ X, f x ≤ 2) (hsum : ∑ x ∈ X, f x = 4) :
    ∀ x ∈ X, f x = 2 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX
  rw [Finset.sum_pair hab] at hsum
  have ha := hf a (Finset.mem_insert_self _ _)
  have hb := hf b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · omega
  · rw [Finset.mem_singleton.mp hx]; omega

private structure EdhNormalized (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)] (a : P) (b : L) where
  p₁ : P
  p₂ : P
  q₁ : P
  q₂ : P
  q₃ : P
  u : P
  l₁ : L
  l₂ : L
  m₁ : L
  m₂ : L
  m₃ : L
  v : L
  hpts : ([u, q₂, a, p₂, q₁, p₁, q₃] : List P).Nodup
  hlns : ([v, l₁, b, m₃, m₁, m₂, l₂] : List L).Nodup
  hb : (Finset.univ.filter fun p : P ↦ p ∈ b) = {a, p₁, p₂}
  hl₁ : (Finset.univ.filter fun p : P ↦ p ∈ l₁) = {a, q₁, q₂}
  hl₂ : (Finset.univ.filter fun p : P ↦ p ∈ l₂) = {a, q₃, u}
  hm₁ : (Finset.univ.filter fun p : P ↦ p ∈ m₁) = {p₁, q₁, u}
  hm₂ : (Finset.univ.filter fun p : P ↦ p ∈ m₂) = {p₁, q₂, q₃}
  hm₃ : (Finset.univ.filter fun p : P ↦ p ∈ m₃) = {p₂, q₁, q₃}
  hp₂v : p₂ ∈ v
  hq₂v : q₂ ∈ v
  huv : u ∉ v
  ha_lns : (Finset.univ.filter fun l : L ↦ a ∈ l) = {b, l₁, l₂}
  hp₁_lns : (Finset.univ.filter fun l : L ↦ p₁ ∈ l) = {b, m₁, m₂}
  hq₁_lns : (Finset.univ.filter fun l : L ↦ q₁ ∈ l) = {l₁, m₁, m₃}
  hq₃_lns : (Finset.univ.filter fun l : L ↦ q₃ ∈ l) = {l₂, m₂, m₃}

private lemma exists_ordered_nbhd {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    {a : P} {b : L} (hab : a ∈ b) (h7 : edgeSixCycleCount P L s(Sum.inl a, Sum.inr b) = 7) :
    ∃ N : EdgeNbhd P L a b hab,
      (N.B₂.filter fun m ↦ N.q₁₁ ∈ m).card = 2 ∧
      (N.B₂.filter fun m ↦ N.q₁₂ ∈ m).card = 2 ∧
      (N.B₂.filter fun m ↦ N.q₂₁ ∈ m).card = 2 ∧
      (N.B₂.filter fun m ↦ N.q₂₂ ∈ m).card = 1 ∧
      (N.A₂.filter fun q ↦ q ∈ N.m₁₁).card = 2 ∧
      (N.A₂.filter fun q ↦ q ∈ N.m₁₂).card = 2 ∧
      (N.A₂.filter fun q ↦ q ∈ N.m₂₁).card = 2 ∧
      (N.A₂.filter fun q ↦ q ∈ N.m₂₂).card = 1 := by
  obtain ⟨N₀⟩ := exists_edgeNbhd a b hab
  let degB : P → ℕ := fun q ↦ (N₀.B₂.filter fun m : L ↦ q ∈ m).card
  let degA : L → ℕ := fun m ↦ (N₀.A₂.filter fun q : P ↦ q ∈ m).card
  have hA₂_disj : Disjoint ({N₀.q₁₁, N₀.q₁₂} : Finset P) ({N₀.q₂₁, N₀.q₂₂} : Finset P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_insert.mp hx1 with rfl | hx1 <;>
      rcases Finset.mem_insert.mp hx2 with h2 | hx2
    · exact N₀.q₁₁_ne_q₂₁ h2
    · exact N₀.q₁₁_ne_q₂₂ (Finset.mem_singleton.mp hx2)
    · exact N₀.q₁₂_ne_q₂₁ ((Finset.mem_singleton.mp hx1).symm.trans h2)
    · exact N₀.q₁₂_ne_q₂₂
        ((Finset.mem_singleton.mp hx1).symm.trans (Finset.mem_singleton.mp hx2))
  have hB₂_disj : Disjoint ({N₀.m₁₁, N₀.m₁₂} : Finset L) ({N₀.m₂₁, N₀.m₂₂} : Finset L) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_insert.mp hx1 with rfl | hx1 <;>
      rcases Finset.mem_insert.mp hx2 with h2 | hx2
    · exact N₀.m₁₁_ne_m₂₁ h2
    · exact N₀.m₁₁_ne_m₂₂ (Finset.mem_singleton.mp hx2)
    · exact N₀.m₁₂_ne_m₂₁ ((Finset.mem_singleton.mp hx1).symm.trans h2)
    · exact N₀.m₁₂_ne_m₂₂
        ((Finset.mem_singleton.mp hx1).symm.trans (Finset.mem_singleton.mp hx2))
  have hA₂_eq : N₀.A₂ = {N₀.q₁₁, N₀.q₁₂} ∪ {N₀.q₂₁, N₀.q₂₂} := by
    ext x
    simp only [EdgeNbhd.mem_A₂_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hB₂_eq : N₀.B₂ = {N₀.m₁₁, N₀.m₁₂} ∪ {N₀.m₂₁, N₀.m₂₂} := by
    ext x
    simp only [EdgeNbhd.mem_B₂_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hsumB : (∑ q ∈ ({N₀.q₁₁, N₀.q₁₂} : Finset P), degB q) +
      (∑ q ∈ ({N₀.q₂₁, N₀.q₂₂} : Finset P), degB q) = 7 := by
    rw [← Finset.sum_union hA₂_disj, ← hA₂_eq, ← N₀.edgeSixCycleCount_eq_sum_A₂, h7]
  have hsumA : (∑ m ∈ ({N₀.m₁₁, N₀.m₁₂} : Finset L), degA m) +
      (∑ m ∈ ({N₀.m₂₁, N₀.m₂₂} : Finset L), degA m) = 7 := by
    rw [← Finset.sum_union hB₂_disj, ← hB₂_eq, ← N₀.edgeSixCycleCount_eq_sum_B₂, h7]
  have hsB1 : ∑ q ∈ ({N₀.q₁₁, N₀.q₁₂} : Finset P), degB q ≤ 4 :=
    (Finset.sum_le_sum fun q hq ↦ N₀.card_B₂_filter_le_two
      (hA₂_eq ▸ Finset.mem_union_left _ hq)).trans (by simp [Finset.card_pair N₀.hq₁])
  have hsB2 : ∑ q ∈ ({N₀.q₂₁, N₀.q₂₂} : Finset P), degB q ≤ 4 :=
    (Finset.sum_le_sum fun q hq ↦ N₀.card_B₂_filter_le_two
      (hA₂_eq ▸ Finset.mem_union_right _ hq)).trans (by simp [Finset.card_pair N₀.hq₂])
  have hsA1 : ∑ m ∈ ({N₀.m₁₁, N₀.m₁₂} : Finset L), degA m ≤ 4 :=
    (Finset.sum_le_sum fun m hm ↦ N₀.card_A₂_filter_le_two
      (hB₂_eq ▸ Finset.mem_union_left _ hm)).trans (by simp [Finset.card_pair N₀.hm₁])
  have hsA2 : ∑ m ∈ ({N₀.m₂₁, N₀.m₂₂} : Finset L), degA m ≤ 4 :=
    (Finset.sum_le_sum fun m hm ↦ N₀.card_A₂_filter_le_two
      (hB₂_eq ▸ Finset.mem_union_right _ hm)).trans (by simp [Finset.card_pair N₀.hm₂])
  obtain ⟨l₁, l₂, hl₁₂, hl₁b, hl₂b, hal₁, hal₂, hl_eq, q₁₁, q₁₂, hq₁, hq₁₁a, hq₁₂a, hq₁₁l, hq₁₂l,
      hq₁_eq, q₂₁, q₂₂, hq₂, hq₂₁a, hq₂₂a, hq₂₁l, hq₂₂l, hq₂_eq, hA₂_u,
      hdq11, hdq12, hdq21, hdq22⟩ :
      ∃ l₁ l₂ : L, l₁ ≠ l₂ ∧ l₁ ≠ b ∧ l₂ ≠ b ∧ a ∈ l₁ ∧ a ∈ l₂ ∧
        (Finset.univ.filter fun l : L ↦ a ∈ l) = {b, l₁, l₂} ∧
        ∃ q₁₁ q₁₂ : P, q₁₁ ≠ q₁₂ ∧ q₁₁ ≠ a ∧ q₁₂ ≠ a ∧ q₁₁ ∈ l₁ ∧ q₁₂ ∈ l₁ ∧
          (Finset.univ.filter fun p : P ↦ p ∈ l₁) = {a, q₁₁, q₁₂} ∧
          ∃ q₂₁ q₂₂ : P, q₂₁ ≠ q₂₂ ∧ q₂₁ ≠ a ∧ q₂₂ ≠ a ∧ q₂₁ ∈ l₂ ∧ q₂₂ ∈ l₂ ∧
            (Finset.univ.filter fun p : P ↦ p ∈ l₂) = {a, q₂₁, q₂₂} ∧
            ({q₁₁, q₁₂} ∪ {q₂₁, q₂₂} : Finset P) = N₀.A₂ ∧
            degB q₁₁ = 2 ∧ degB q₁₂ = 2 ∧ degB q₂₁ = 2 ∧ degB q₂₂ = 1 := by
    by_cases h4 : ∑ q ∈ ({N₀.q₁₁, N₀.q₁₂} : Finset P), degB q = 4
    · have hall2 := pair_sum_four_cases (f := degB) (Finset.card_pair N₀.hq₁)
        (fun q hq ↦ N₀.card_B₂_filter_le_two (hA₂_eq ▸ Finset.mem_union_left _ hq)) h4
      obtain ⟨x₁, x₂, hxne, hxeq, hx1, hx2⟩ := pair_sum_three_cases (f := degB)
        (Finset.card_pair N₀.hq₂)
        (fun q hq ↦ N₀.card_B₂_filter_le_two (hA₂_eq ▸ Finset.mem_union_right _ hq)) (by omega)
      have hx1_mem : x₁ ∈ ({N₀.q₂₁, N₀.q₂₂} : Finset P) := hxeq ▸ Finset.mem_insert_self _ _
      have hx2_mem : x₂ ∈ ({N₀.q₂₁, N₀.q₂₂} : Finset P) :=
        hxeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hmem_l2 : ∀ x ∈ ({N₀.q₂₁, N₀.q₂₂} : Finset P), x ≠ a ∧ x ∈ N₀.l₂ := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨N₀.hq₂₁a, N₀.hq₂₁l⟩
        · rw [Finset.mem_singleton.mp hx]; exact ⟨N₀.hq₂₂a, N₀.hq₂₂l⟩
      exact ⟨N₀.l₁, N₀.l₂, N₀.hl₁₂, N₀.hl₁b, N₀.hl₂b, N₀.hal₁, N₀.hal₂, N₀.hl_eq,
        N₀.q₁₁, N₀.q₁₂, N₀.hq₁, N₀.hq₁₁a, N₀.hq₁₂a, N₀.hq₁₁l, N₀.hq₁₂l, N₀.hq₁_eq,
        x₁, x₂, hxne, (hmem_l2 x₁ hx1_mem).1, (hmem_l2 x₂ hx2_mem).1,
        (hmem_l2 x₁ hx1_mem).2, (hmem_l2 x₂ hx2_mem).2, by rw [N₀.hq₂_eq, ← hxeq],
        by rw [← hxeq, ← hA₂_eq],
        hall2 N₀.q₁₁ (Finset.mem_insert_self _ _),
        hall2 N₀.q₁₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hx1, hx2⟩
    · have hall2 := pair_sum_four_cases (f := degB) (Finset.card_pair N₀.hq₂)
        (fun q hq ↦ N₀.card_B₂_filter_le_two (hA₂_eq ▸ Finset.mem_union_right _ hq)) (by omega)
      obtain ⟨x₁, x₂, hxne, hxeq, hx1, hx2⟩ := pair_sum_three_cases (f := degB)
        (Finset.card_pair N₀.hq₁)
        (fun q hq ↦ N₀.card_B₂_filter_le_two (hA₂_eq ▸ Finset.mem_union_left _ hq)) (by omega)
      have hx1_mem : x₁ ∈ ({N₀.q₁₁, N₀.q₁₂} : Finset P) := hxeq ▸ Finset.mem_insert_self _ _
      have hx2_mem : x₂ ∈ ({N₀.q₁₁, N₀.q₁₂} : Finset P) :=
        hxeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hmem_l1 : ∀ x ∈ ({N₀.q₁₁, N₀.q₁₂} : Finset P), x ≠ a ∧ x ∈ N₀.l₁ := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨N₀.hq₁₁a, N₀.hq₁₁l⟩
        · rw [Finset.mem_singleton.mp hx]; exact ⟨N₀.hq₁₂a, N₀.hq₁₂l⟩
      exact ⟨N₀.l₂, N₀.l₁, N₀.hl₁₂.symm, N₀.hl₂b, N₀.hl₁b, N₀.hal₂, N₀.hal₁,
        by rw [N₀.hl_eq]; exact congrArg (insert b) (Finset.pair_comm _ _),
        N₀.q₂₁, N₀.q₂₂, N₀.hq₂, N₀.hq₂₁a, N₀.hq₂₂a, N₀.hq₂₁l, N₀.hq₂₂l, N₀.hq₂_eq,
        x₁, x₂, hxne, (hmem_l1 x₁ hx1_mem).1, (hmem_l1 x₂ hx2_mem).1,
        (hmem_l1 x₁ hx1_mem).2, (hmem_l1 x₂ hx2_mem).2, by rw [N₀.hq₁_eq, ← hxeq],
        by rw [← hxeq, Finset.union_comm, ← hA₂_eq],
        hall2 N₀.q₂₁ (Finset.mem_insert_self _ _),
        hall2 N₀.q₂₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hx1, hx2⟩
  obtain ⟨p₁, p₂, hp₁₂, hp₁a, hp₂a, hp₁b, hp₂b, hp_eq, m₁₁, m₁₂, hm₁, hm₁₁b, hm₁₂b, hp₁m₁₁,
      hp₁m₁₂, hm₁_eq, m₂₁, m₂₂, hm₂, hm₂₁b, hm₂₂b, hp₂m₂₁, hp₂m₂₂, hm₂_eq, hB₂_u,
      hdm11, hdm12, hdm21, hdm22⟩ :
      ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ p₁ ≠ a ∧ p₂ ≠ a ∧ p₁ ∈ b ∧ p₂ ∈ b ∧
        (Finset.univ.filter fun p : P ↦ p ∈ b) = {a, p₁, p₂} ∧
        ∃ m₁₁ m₁₂ : L, m₁₁ ≠ m₁₂ ∧ m₁₁ ≠ b ∧ m₁₂ ≠ b ∧ p₁ ∈ m₁₁ ∧ p₁ ∈ m₁₂ ∧
          (Finset.univ.filter fun l : L ↦ p₁ ∈ l) = {b, m₁₁, m₁₂} ∧
          ∃ m₂₁ m₂₂ : L, m₂₁ ≠ m₂₂ ∧ m₂₁ ≠ b ∧ m₂₂ ≠ b ∧ p₂ ∈ m₂₁ ∧ p₂ ∈ m₂₂ ∧
            (Finset.univ.filter fun l : L ↦ p₂ ∈ l) = {b, m₂₁, m₂₂} ∧
            ({m₁₁, m₁₂} ∪ {m₂₁, m₂₂} : Finset L) = N₀.B₂ ∧
            degA m₁₁ = 2 ∧ degA m₁₂ = 2 ∧ degA m₂₁ = 2 ∧ degA m₂₂ = 1 := by
    by_cases h4 : ∑ m ∈ ({N₀.m₁₁, N₀.m₁₂} : Finset L), degA m = 4
    · have hall2 := pair_sum_four_cases (f := degA) (Finset.card_pair N₀.hm₁)
        (fun m hm ↦ N₀.card_A₂_filter_le_two (hB₂_eq ▸ Finset.mem_union_left _ hm)) h4
      obtain ⟨y₁, y₂, hyne, hyeq, hy1, hy2⟩ := pair_sum_three_cases (f := degA)
        (Finset.card_pair N₀.hm₂)
        (fun m hm ↦ N₀.card_A₂_filter_le_two (hB₂_eq ▸ Finset.mem_union_right _ hm)) (by omega)
      have hy1_mem : y₁ ∈ ({N₀.m₂₁, N₀.m₂₂} : Finset L) := hyeq ▸ Finset.mem_insert_self _ _
      have hy2_mem : y₂ ∈ ({N₀.m₂₁, N₀.m₂₂} : Finset L) :=
        hyeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hmem_p2 : ∀ y ∈ ({N₀.m₂₁, N₀.m₂₂} : Finset L), y ≠ b ∧ N₀.p₂ ∈ y := fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ⟨N₀.hm₂₁b, N₀.hp₂m₂₁⟩
        · rw [Finset.mem_singleton.mp hy]; exact ⟨N₀.hm₂₂b, N₀.hp₂m₂₂⟩
      exact ⟨N₀.p₁, N₀.p₂, N₀.hp₁₂, N₀.hp₁a, N₀.hp₂a, N₀.hp₁b, N₀.hp₂b, N₀.hp_eq,
        N₀.m₁₁, N₀.m₁₂, N₀.hm₁, N₀.hm₁₁b, N₀.hm₁₂b, N₀.hp₁m₁₁, N₀.hp₁m₁₂, N₀.hm₁_eq,
        y₁, y₂, hyne, (hmem_p2 y₁ hy1_mem).1, (hmem_p2 y₂ hy2_mem).1,
        (hmem_p2 y₁ hy1_mem).2, (hmem_p2 y₂ hy2_mem).2, by rw [N₀.hm₂_eq, ← hyeq],
        by rw [← hyeq, ← hB₂_eq],
        hall2 N₀.m₁₁ (Finset.mem_insert_self _ _),
        hall2 N₀.m₁₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hy1, hy2⟩
    · have hall2 := pair_sum_four_cases (f := degA) (Finset.card_pair N₀.hm₂)
        (fun m hm ↦ N₀.card_A₂_filter_le_two (hB₂_eq ▸ Finset.mem_union_right _ hm)) (by omega)
      obtain ⟨y₁, y₂, hyne, hyeq, hy1, hy2⟩ := pair_sum_three_cases (f := degA)
        (Finset.card_pair N₀.hm₁)
        (fun m hm ↦ N₀.card_A₂_filter_le_two (hB₂_eq ▸ Finset.mem_union_left _ hm)) (by omega)
      have hy1_mem : y₁ ∈ ({N₀.m₁₁, N₀.m₁₂} : Finset L) := hyeq ▸ Finset.mem_insert_self _ _
      have hy2_mem : y₂ ∈ ({N₀.m₁₁, N₀.m₁₂} : Finset L) :=
        hyeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hmem_p1 : ∀ y ∈ ({N₀.m₁₁, N₀.m₁₂} : Finset L), y ≠ b ∧ N₀.p₁ ∈ y := fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ⟨N₀.hm₁₁b, N₀.hp₁m₁₁⟩
        · rw [Finset.mem_singleton.mp hy]; exact ⟨N₀.hm₁₂b, N₀.hp₁m₁₂⟩
      exact ⟨N₀.p₂, N₀.p₁, N₀.hp₁₂.symm, N₀.hp₂a, N₀.hp₁a, N₀.hp₂b, N₀.hp₁b,
        by rw [N₀.hp_eq]; exact congrArg (insert a) (Finset.pair_comm _ _),
        N₀.m₂₁, N₀.m₂₂, N₀.hm₂, N₀.hm₂₁b, N₀.hm₂₂b, N₀.hp₂m₂₁, N₀.hp₂m₂₂, N₀.hm₂_eq,
        y₁, y₂, hyne, (hmem_p1 y₁ hy1_mem).1, (hmem_p1 y₂ hy2_mem).1,
        (hmem_p1 y₁ hy1_mem).2, (hmem_p1 y₂ hy2_mem).2, by rw [N₀.hm₁_eq, ← hyeq],
        by rw [← hyeq, Finset.union_comm, ← hB₂_eq],
        hall2 N₀.m₂₁ (Finset.mem_insert_self _ _),
        hall2 N₀.m₂₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hy1, hy2⟩
  let N : EdgeNbhd P L a b hab :=
    ⟨l₁, l₂, hl₁₂, hl₁b, hl₂b, hal₁, hal₂, hl_eq, p₁, p₂, hp₁₂, hp₁a, hp₂a, hp₁b, hp₂b, hp_eq,
     q₁₁, q₁₂, hq₁, hq₁₁a, hq₁₂a, hq₁₁l, hq₁₂l, hq₁_eq,
     q₂₁, q₂₂, hq₂, hq₂₁a, hq₂₂a, hq₂₁l, hq₂₂l, hq₂_eq,
     m₁₁, m₁₂, hm₁, hm₁₁b, hm₁₂b, hp₁m₁₁, hp₁m₁₂, hm₁_eq,
     m₂₁, m₂₂, hm₂, hm₂₁b, hm₂₂b, hp₂m₂₁, hp₂m₂₂, hm₂_eq⟩
  have hA₂_N : N.A₂ = N₀.A₂ := by
    rw [← hA₂_u]; ext x
    simp only [EdgeNbhd.mem_A₂_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      or_assoc]
    exact Iff.rfl
  have hB₂_N : N.B₂ = N₀.B₂ := by
    rw [← hB₂_u]; ext x
    simp only [EdgeNbhd.mem_B₂_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      or_assoc]
    exact Iff.rfl
  refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [degB, degA] at * <;>
    [rw [hB₂_N]; rw [hB₂_N]; rw [hB₂_N]; rw [hB₂_N];
     rw [hA₂_N]; rw [hA₂_N]; rw [hA₂_N]; rw [hA₂_N]] <;>
    assumption

private lemma exists_edhNormalized {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    {a : P} {b : L} (hab : a ∈ b) (h7 : edgeSixCycleCount P L s(Sum.inl a, Sum.inr b) = 7) :
    Nonempty (EdhNormalized P L a b) := by
  obtain ⟨N, hdq11, hdq12, hdq21, hdq22, hdm11, hdm12, hdm21, hdm22⟩ := exists_ordered_nbhd hab h7
  have hdisj_m12 : Disjoint (N.A₂.filter fun q ↦ q ∈ N.m₁₁) (N.A₂.filter fun q ↦ q ∈ N.m₁₂) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact N.hm₁ (Configuration.PartialLinear.eq_of_ne_point
      (fun heq : q = N.p₁ ↦ N.p₁_notMem_A₂ (heq ▸ h1.1)) h1.2 N.hp₁m₁₁ h2.2 N.hp₁m₁₂)
  have hunion_m12 : (N.A₂.filter fun q ↦ q ∈ N.m₁₁) ∪ (N.A₂.filter fun q ↦ q ∈ N.m₁₂) = N.A₂ := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    rw [Finset.card_union_of_disjoint hdisj_m12, hdm11, hdm12, N.card_A₂]
  have huA₂ : N.q₂₂ ∈ N.A₂ := by simp
  have hq₂₁A₂ : N.q₂₁ ∈ N.A₂ := by simp
  have hq₁₁A₂ : N.q₁₁ ∈ N.A₂ := by simp
  have hq₁₂A₂ : N.q₁₂ ∈ N.A₂ := by simp
  have hm₁₁B₂ : N.m₁₁ ∈ N.B₂ := by simp
  have hm₁₂B₂ : N.m₁₂ ∈ N.B₂ := by simp
  have hm₂₁B₂ : N.m₂₁ ∈ N.B₂ := by simp
  have hm₂₂B₂ : N.m₂₂ ∈ N.B₂ := by simp
  have hu_or : N.q₂₂ ∈ N.m₁₁ ∨ N.q₂₂ ∈ N.m₁₂ := by
    have hmem := hunion_m12 ▸ huA₂
    rcases Finset.mem_union.mp hmem with h | h <;>
      [exact Or.inl (Finset.mem_filter.mp h).2; exact Or.inr (Finset.mem_filter.mp h).2]
  obtain ⟨m₁, m₂, hm₁₂, hm₁_mem, hm₂_mem, hp₁m₁, hp₁m₂, hum₁, hdm₁⟩ :
      ∃ m₁ m₂ : L, m₁ ≠ m₂ ∧ m₁ ∈ ({N.m₁₁, N.m₁₂} : Finset L) ∧
        m₂ ∈ ({N.m₁₁, N.m₁₂} : Finset L) ∧ N.p₁ ∈ m₁ ∧ N.p₁ ∈ m₂ ∧
        N.q₂₂ ∈ m₁ ∧ (N.A₂.filter fun q ↦ q ∈ m₁).card = 2 := by
    rcases hu_or with hu1 | hu2
    · exact ⟨N.m₁₁, N.m₁₂, N.hm₁, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), N.hp₁m₁₁, N.hp₁m₁₂, hu1, hdm11⟩
    · exact ⟨N.m₁₂, N.m₁₁, N.hm₁.symm, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Finset.mem_insert_self _ _, N.hp₁m₁₂, N.hp₁m₁₁, hu2, hdm12⟩
  have hm₁B₂ : m₁ ∈ N.B₂ := by
    rcases Finset.mem_insert.mp hm₁_mem with rfl | h
    · exact hm₁₁B₂
    · rw [Finset.mem_singleton.mp h]; exact hm₁₂B₂
  have hm₂B₂ : m₂ ∈ N.B₂ := by
    rcases Finset.mem_insert.mp hm₂_mem with rfl | h
    · exact hm₁₁B₂
    · rw [Finset.mem_singleton.mp h]; exact hm₁₂B₂
  have hu_only_m₁ : ∀ m ∈ N.B₂, N.q₂₂ ∈ m → m = m₁ := fun m hm hum ↦ by
    by_contra hne
    have hsub : ({m₁, m} : Finset L) ⊆ N.B₂.filter fun m' ↦ N.q₂₂ ∈ m' := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨hm₁B₂, hum₁⟩
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨hm, hum⟩
    have hc := (Finset.card_pair (Ne.symm hne)).symm ▸ Finset.card_le_card hsub
    omega
  have hu_not_m₂ : N.q₂₂ ∉ m₂ := fun h ↦ hm₁₂ (hu_only_m₁ m₂ hm₂B₂ h).symm
  have hu_not_m₂₁ : N.q₂₂ ∉ N.m₂₁ := fun h ↦ by
    have heq := hu_only_m₁ N.m₂₁ hm₂₁B₂ h
    rcases Finset.mem_insert.mp hm₁_mem with rfl | h1
    · exact N.m₁₁_ne_m₂₁ heq.symm
    · exact N.m₁₂_ne_m₂₁ ((Finset.mem_singleton.mp h1) ▸ heq.symm)
  have huv : N.q₂₂ ∉ N.m₂₂ := fun h ↦ by
    have heq := hu_only_m₁ N.m₂₂ hm₂₂B₂ h
    rcases Finset.mem_insert.mp hm₁_mem with rfl | h1
    · exact N.m₁₁_ne_m₂₂ heq.symm
    · exact N.m₁₂_ne_m₂₂ ((Finset.mem_singleton.mp h1) ▸ heq.symm)
  have hm₁_l₂ : m₁ ≠ N.l₂ := by
    rcases Finset.mem_insert.mp hm₁_mem with rfl | h
    · exact N.m₁₁_ne_l₂
    · rw [Finset.mem_singleton.mp h]; exact N.m₁₂_ne_l₂
  have hq₂₁_not_m₁ : N.q₂₁ ∉ m₁ := fun h ↦
    hm₁_l₂ (Configuration.PartialLinear.eq_of_ne_point N.hq₂ N.hq₂₁l N.hq₂₂l h hum₁).symm
  have hq₁₂_or : N.q₁₁ ∈ m₁ ∨ N.q₁₂ ∈ m₁ := by
    by_contra hneither; push Not at hneither
    have hsub : (N.A₂.filter fun q ↦ q ∈ m₁) ⊆ {N.q₂₂} := fun q hq ↦ by
      rw [Finset.mem_filter] at hq
      have hq4 := hq.1
      simp only [EdgeNbhd.mem_A₂_iff, Finset.mem_singleton] at hq4 ⊢
      rcases hq4 with rfl | rfl | rfl | rfl
      · exact absurd hq.2 hneither.1
      · exact absurd hq.2 hneither.2
      · exact absurd hq.2 hq₂₁_not_m₁
      · rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc; omega
  obtain ⟨q₁, q₂, hq₁₂, hq₁_mem, hq₂_mem, hq_pair, hq₁l₁, hq₂l₁, hq₁m₁⟩ :
      ∃ q₁ q₂ : P, q₁ ≠ q₂ ∧ q₁ ∈ ({N.q₁₁, N.q₁₂} : Finset P) ∧
        q₂ ∈ ({N.q₁₁, N.q₁₂} : Finset P) ∧ ({q₁, q₂} : Finset P) = {N.q₁₁, N.q₁₂} ∧
        q₁ ∈ N.l₁ ∧ q₂ ∈ N.l₁ ∧ q₁ ∈ m₁ := by
    rcases hq₁₂_or with h1 | h2
    · exact ⟨N.q₁₁, N.q₁₂, N.hq₁, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl, N.hq₁₁l, N.hq₁₂l, h1⟩
    · exact ⟨N.q₁₂, N.q₁₁, N.hq₁.symm, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Finset.mem_insert_self _ _, Finset.pair_comm _ _, N.hq₁₂l, N.hq₁₁l, h2⟩
  have hq₁A₂ : q₁ ∈ N.A₂ := by
    rcases Finset.mem_insert.mp hq₁_mem with rfl | h
    · exact hq₁₁A₂
    · rw [Finset.mem_singleton.mp h]; exact hq₁₂A₂
  have hq₂A₂ : q₂ ∈ N.A₂ := by
    rcases Finset.mem_insert.mp hq₂_mem with rfl | h
    · exact hq₁₁A₂
    · rw [Finset.mem_singleton.mp h]; exact hq₁₂A₂
  have hq₁_ne_u : q₁ ≠ N.q₂₂ := by
    rcases Finset.mem_insert.mp hq₁_mem with rfl | h
    · exact N.q₁₁_ne_q₂₂
    · rw [Finset.mem_singleton.mp h]; exact N.q₁₂_ne_q₂₂
  have hq₂_ne_u : q₂ ≠ N.q₂₂ := by
    rcases Finset.mem_insert.mp hq₂_mem with rfl | h
    · exact N.q₁₁_ne_q₂₂
    · rw [Finset.mem_singleton.mp h]; exact N.q₁₂_ne_q₂₂
  have hq₁_ne_q₂₁ : q₁ ≠ N.q₂₁ := by
    rcases Finset.mem_insert.mp hq₁_mem with rfl | h
    · exact N.q₁₁_ne_q₂₁
    · rw [Finset.mem_singleton.mp h]; exact N.q₁₂_ne_q₂₁
  have hq₂_ne_q₂₁ : q₂ ≠ N.q₂₁ := by
    rcases Finset.mem_insert.mp hq₂_mem with rfl | h
    · exact N.q₁₁_ne_q₂₁
    · rw [Finset.mem_singleton.mp h]; exact N.q₁₂_ne_q₂₁
  have hq₁_ne_a : q₁ ≠ a := fun h ↦ N.a_notMem_A₂ (h ▸ hq₁A₂)
  have hq₂_ne_a : q₂ ≠ a := fun h ↦ N.a_notMem_A₂ (h ▸ hq₂A₂)
  have hq₁_ne_p₁ : q₁ ≠ N.p₁ := fun h ↦ N.p₁_notMem_A₂ (h ▸ hq₁A₂)
  have hq₂_ne_p₁ : q₂ ≠ N.p₁ := fun h ↦ N.p₁_notMem_A₂ (h ▸ hq₂A₂)
  have hq₁_ne_p₂ : q₁ ≠ N.p₂ := fun h ↦ N.p₂_notMem_A₂ (h ▸ hq₁A₂)
  have hq₂_ne_p₂ : q₂ ≠ N.p₂ := fun h ↦ N.p₂_notMem_A₂ (h ▸ hq₂A₂)
  have hq₂_not_m₁ : q₂ ∉ m₁ := fun h ↦ by
    have hsub : ({q₁, q₂, N.q₂₂} : Finset P) ⊆ N.A₂.filter fun q ↦ q ∈ m₁ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hq₁A₂, hq₁m₁⟩
      · exact Finset.mem_filter.mpr ⟨hq₂A₂, h⟩
      · exact Finset.mem_filter.mpr ⟨huA₂, hum₁⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem, Finset.card_pair hq₂_ne_u] at hc
    · omega
    · simp [hq₁₂, hq₁_ne_u]
  have hm₁₂_union : (N.A₂.filter fun q ↦ q ∈ m₁) ∪ (N.A₂.filter fun q ↦ q ∈ m₂) = N.A₂ := by
    rcases Finset.mem_insert.mp hm₁_mem with rfl | h1 <;>
      rcases Finset.mem_insert.mp hm₂_mem with rfl | h2
    · exact absurd rfl hm₁₂
    · rw [Finset.mem_singleton.mp h2]; exact hunion_m12
    · rw [Finset.mem_singleton.mp h1, Finset.union_comm]; exact hunion_m12
    · exact absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) hm₁₂
  have hq₂m₂ : q₂ ∈ m₂ := by
    have hm := hm₁₂_union ▸ hq₂A₂
    rcases Finset.mem_union.mp hm with h | h
    · exact absurd (Finset.mem_filter.mp h).2 hq₂_not_m₁
    · exact (Finset.mem_filter.mp h).2
  have hq₂₁m₂ : N.q₂₁ ∈ m₂ := by
    have hm := hm₁₂_union ▸ hq₂₁A₂
    rcases Finset.mem_union.mp hm with h | h
    · exact absurd (Finset.mem_filter.mp h).2 hq₂₁_not_m₁
    · exact (Finset.mem_filter.mp h).2
  have hm₂₁_l₁ : N.m₂₁ ≠ N.l₁ := N.m₂₁_ne_l₁
  have hm₂₁_m₂ : N.m₂₁ ≠ m₂ := by
    rcases Finset.mem_insert.mp hm₂_mem with rfl | h
    · exact N.m₁₁_ne_m₂₁.symm
    · rw [Finset.mem_singleton.mp h]; exact N.m₁₂_ne_m₂₁.symm
  have hdisj_m3v : Disjoint (N.A₂.filter fun q ↦ q ∈ N.m₂₁) (N.A₂.filter fun q ↦ q ∈ N.m₂₂) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact N.hm₂ (Configuration.PartialLinear.eq_of_ne_point
      (fun heq : q = N.p₂ ↦ N.p₂_notMem_A₂ (heq ▸ h1.1)) h1.2 N.hp₂m₂₁ h2.2 N.hp₂m₂₂)
  have hunion_m3v :
      (N.A₂.filter fun q ↦ q ∈ N.m₂₁) ∪ (N.A₂.filter fun q ↦ q ∈ N.m₂₂) = {q₁, q₂, N.q₂₁} := by
    refine Finset.eq_of_subset_of_card_le (fun q hq ↦ ?_) ?_
    · have hq' : q ∈ N.A₂ ∧ q ≠ N.q₂₂ := by
        rcases Finset.mem_union.mp hq with h | h <;> rw [Finset.mem_filter] at h
        · exact ⟨h.1, fun heq ↦ hu_not_m₂₁ (heq ▸ h.2)⟩
        · exact ⟨h.1, fun heq ↦ huv (heq ▸ h.2)⟩
      have hmem12 : q ∈ ({N.q₁₁, N.q₁₂} : Finset P) ∨ q = N.q₂₁ := by
        rcases (EdgeNbhd.mem_A₂_iff N).mp hq'.1 with rfl | rfl | rfl | rfl
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Or.inr rfl
        · exact absurd rfl hq'.2
      rw [← hq_pair] at hmem12
      rcases hmem12 with h12 | rfl
      · rcases Finset.mem_insert.mp h12 with rfl | h2
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp h2]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rw [Finset.card_union_of_disjoint hdisj_m3v, hdm21, hdm22,
        Finset.card_insert_of_notMem, Finset.card_pair hq₂_ne_q₂₁]
      simp [hq₁₂, hq₁_ne_q₂₁]
  have hq₂₁m₂₁ : N.q₂₁ ∈ N.m₂₁ := by
    by_contra hnot
    have hsub : (N.A₂.filter fun q ↦ q ∈ N.m₂₁) ⊆ {q₁, q₂} := fun q hq ↦ by
      have hu' := hunion_m3v ▸ Finset.mem_union_left _ hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
      rcases hu' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (Finset.mem_filter.mp hq).2 hnot
    have hq₁m₂₁ : q₁ ∈ N.m₂₁ := by
      by_contra h1
      have hsub1 : (N.A₂.filter fun q ↦ q ∈ N.m₂₁) ⊆ {q₂} := fun q hq ↦ by
        rcases Finset.mem_insert.mp (hsub hq) with rfl | h2
        · exact absurd (Finset.mem_filter.mp hq).2 h1
        · exact h2
      have hc := Finset.card_le_card hsub1
      rw [Finset.card_singleton] at hc; omega
    have hq₂m₂₁ : q₂ ∈ N.m₂₁ := by
      by_contra h2
      have hsub2 : (N.A₂.filter fun q ↦ q ∈ N.m₂₁) ⊆ {q₁} := fun q hq ↦ by
        rcases Finset.mem_insert.mp (hsub hq) with rfl | h2'
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_filter.mp hq).2 (Finset.mem_singleton.mp h2' ▸ h2)
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_singleton] at hc; omega
    exact hm₂₁_l₁ (Configuration.PartialLinear.eq_of_ne_point hq₁₂ hq₁m₂₁ hq₂m₂₁ hq₁l₁ hq₂l₁)
  have hq₂_not_m₂₁ : q₂ ∉ N.m₂₁ := fun h ↦
    hm₂₁_m₂ (Configuration.PartialLinear.eq_of_ne_point hq₂_ne_q₂₁ h hq₂₁m₂₁ hq₂m₂ hq₂₁m₂)
  have hq₂v : q₂ ∈ N.m₂₂ := by
    have hm : q₂ ∈ (N.A₂.filter fun q ↦ q ∈ N.m₂₁) ∪ (N.A₂.filter fun q ↦ q ∈ N.m₂₂) := by
      rw [hunion_m3v]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases Finset.mem_union.mp hm with h | h
    · exact absurd (Finset.mem_filter.mp h).2 hq₂_not_m₂₁
    · exact (Finset.mem_filter.mp h).2
  have hq₁m₂₁ : q₁ ∈ N.m₂₁ := by
    by_contra h1
    have hsub : (N.A₂.filter fun q ↦ q ∈ N.m₂₁) ⊆ {N.q₂₁} := fun q hq ↦ by
      have hu' := hunion_m3v ▸ Finset.mem_union_left _ hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
      rcases hu' with rfl | rfl | rfl
      · exact absurd (Finset.mem_filter.mp hq).2 h1
      · exact absurd (Finset.mem_filter.mp hq).2 hq₂_not_m₂₁
      · rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc; omega
  have hpc : ∀ l : L, (Finset.univ.filter fun p : P ↦ p ∈ l).card = 3 := fun l ↦ by
    simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l
  have hlc : ∀ p : P, (Finset.univ.filter fun l : L ↦ p ∈ l).card = 3 := fun p ↦ by
    simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p
  have hpts_nd : ([N.q₂₂, q₂, a, N.p₂, q₁, N.p₁, N.q₂₁] : List P).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hq₂_ne_u.symm, N.hq₂₂a, N.q₂₂_ne_p₂, hq₁_ne_u.symm, N.q₂₂_ne_p₁, N.hq₂.symm⟩,
      ⟨hq₂_ne_a, hq₂_ne_p₂, hq₁₂.symm, hq₂_ne_p₁, hq₂_ne_q₂₁⟩,
      ⟨N.hp₂a.symm, hq₁_ne_a.symm, N.hp₁a.symm, N.hq₂₁a.symm⟩,
      ⟨hq₁_ne_p₂.symm, N.hp₁₂.symm, N.q₂₁_ne_p₂.symm⟩,
      ⟨hq₁_ne_p₁, hq₁_ne_q₂₁⟩, N.q₂₁_ne_p₁.symm⟩
  have hlns_nd : ([N.m₂₂, N.l₁, b, N.m₂₁, m₁, m₂, N.l₂] : List L).Nodup := by
    have hbm₁ : b ≠ m₁ := fun h ↦ N.b_notMem_B₂ (h ▸ hm₁B₂)
    have hbm₂ : b ≠ m₂ := fun h ↦ N.b_notMem_B₂ (h ▸ hm₂B₂)
    have hl₁m₁ : N.l₁ ≠ m₁ := fun h ↦ N.l₁_notMem_B₂ (h ▸ hm₁B₂)
    have hl₁m₂ : N.l₁ ≠ m₂ := fun h ↦ N.l₁_notMem_B₂ (h ▸ hm₂B₂)
    have hl₂m₂ : N.l₂ ≠ m₂ := fun h ↦ N.l₂_notMem_B₂ (h ▸ hm₂B₂)
    have hm₁v : m₁ ≠ N.m₂₂ := fun h ↦ huv (h ▸ hum₁)
    have hm₂v : m₂ ≠ N.m₂₂ := fun h ↦ by
      rcases Finset.mem_insert.mp hm₂_mem with h2 | h2
      · exact N.m₁₁_ne_m₂₂ (h2.symm.trans h)
      · exact N.m₁₂_ne_m₂₂ ((Finset.mem_singleton.mp h2).symm.trans h)
    have hm₁m₃ : m₁ ≠ N.m₂₁ := fun h ↦ hu_not_m₂₁ (h ▸ hum₁)
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨N.m₂₂_ne_l₁, N.hm₂₂b, N.hm₂.symm, hm₁v.symm, hm₂v.symm, N.m₂₂_ne_l₂⟩,
      ⟨N.hl₁b, hm₂₁_l₁.symm, hl₁m₁, hl₁m₂, N.hl₁₂⟩,
      ⟨N.hm₂₁b.symm, hbm₁, hbm₂, N.hl₂b.symm⟩,
      ⟨hm₁m₃.symm, hm₂₁_m₂, N.m₂₁_ne_l₂⟩,
      ⟨hm₁₂, hm₁_l₂⟩, hl₂m₂.symm⟩
  refine ⟨⟨N.p₁, N.p₂, q₁, q₂, N.q₂₁, N.q₂₂, N.l₁, N.l₂, m₁, m₂, N.m₂₁, N.m₂₂,
    hpts_nd, hlns_nd, N.hp_eq, ?_, N.hq₂_eq, ?_, ?_, ?_, N.hp₂m₂₂, hq₂v, huv,
    N.hl_eq, ?_, ?_, ?_⟩⟩
  · exact eq_triple_of_card_three (hpc N.l₁) hq₁_ne_a.symm hq₂_ne_a.symm hq₁₂
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.hal₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁l₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₂l₁⟩)
  · exact eq_triple_of_card_three (hpc m₁) hq₁_ne_p₁.symm N.q₂₂_ne_p₁.symm hq₁_ne_u
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁m₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁m₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hum₁⟩)
  · exact eq_triple_of_card_three (hpc m₂) hq₂_ne_p₁.symm N.q₂₁_ne_p₁.symm hq₂_ne_q₂₁
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁m₂⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₂m₂⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₂₁m₂⟩)
  · exact eq_triple_of_card_three (hpc N.m₂₁) hq₁_ne_p₂.symm N.q₂₁_ne_p₂.symm hq₁_ne_q₂₁
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.hp₂m₂₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁m₂₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₂₁m₂₁⟩)
  · exact eq_triple_of_card_three (hlc N.p₁) (fun h : b = m₁ ↦ N.b_notMem_B₂ (h.symm ▸ hm₁B₂))
      (fun h : b = m₂ ↦ N.b_notMem_B₂ (h.symm ▸ hm₂B₂)) hm₁₂
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.hp₁b⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁m₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁m₂⟩)
  · exact eq_triple_of_card_three (hlc q₁) (fun h : N.l₁ = m₁ ↦ N.l₁_notMem_B₂ (h.symm ▸ hm₁B₂))
      hm₂₁_l₁.symm (fun h : m₁ = N.m₂₁ ↦ hu_not_m₂₁ (h ▸ hum₁))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁l₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁m₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁m₂₁⟩)
  · exact eq_triple_of_card_three (hlc N.q₂₁) (fun h : N.l₂ = m₂ ↦ N.l₂_notMem_B₂ (h.symm ▸ hm₂B₂))
      N.m₂₁_ne_l₂.symm hm₂₁_m₂.symm
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.hq₂₁l⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₂₁m₂⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₂₁m₂₁⟩)

private lemma zmod7_cases (i : ZMod 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  revert i; decide

private def fin7Inv {α : Type*} [DecidableEq α] (f : ZMod 7 → α) (x : α) : ZMod 7 :=
  if x = f 0 then 0 else if x = f 1 then 1 else if x = f 2 then 2
  else if x = f 3 then 3 else if x = f 4 then 4 else if x = f 5 then 5 else 6

private lemma fin7Inv_apply {α : Type*} [DecidableEq α] {f : ZMod 7 → α}
    (hf : ([f 0, f 1, f 2, f 3, f 4, f 5, f 6] : List α).Nodup) (i : ZMod 7) :
    fin7Inv f (f i) = i := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hf
  rcases hf with ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩,
    ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩
  rcases zmod7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [fin7Inv]
  · simp [fin7Inv, Ne.symm h01]
  · simp [fin7Inv, Ne.symm h02, Ne.symm h12]
  · simp [fin7Inv, Ne.symm h03, Ne.symm h13, Ne.symm h23]
  · simp [fin7Inv, Ne.symm h04, Ne.symm h14, Ne.symm h24, Ne.symm h34]
  · simp [fin7Inv, Ne.symm h05, Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45]
  · simp [fin7Inv, Ne.symm h06, Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56]

private lemma apply_fin7Inv {α : Type*} [DecidableEq α] {f : ZMod 7 → α}
    {x : α} (hx : x ∈ ({f 0, f 1, f 2, f 3, f 4, f 5, f 6} : Finset α)) :
    f (fin7Inv f x) = x := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [fin7Inv] <;> split_ifs <;> simp_all

private lemma card_fin7_set {α : Type*} [DecidableEq α] {f : ZMod 7 → α}
    (hf : ([f 0, f 1, f 2, f 3, f 4, f 5, f 6] : List α).Nodup) :
    ({f 0, f 1, f 2, f 3, f 4, f 5, f 6} : Finset α).card = 7 := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hf
  rcases hf with ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩,
    ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h56] <;>
    simp [h01, h02, h03, h04, h05, h06, h12, h13, h14, h15, h16, h23, h24, h25, h26,
      h34, h35, h36, h45, h46]

private lemma triple_perm_cab {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} := by ext; simp; tauto

private lemma triple_perm_acb {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {a, c, b} := by ext; simp; tauto

private lemma triple_perm_bac {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := by ext; simp; tauto

private lemma triple_perm_bca {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by ext; simp; tauto

/-- If an edge `e` of `Configuration.leviGraph P L` lies in `7` six-cycles, then `e` is contained
in an induced `14`-vertex edge-deleted Heawood subgraph `S`. -/
theorem exists_edhSubgraph_of_edgeSixCycleCount_eq_seven {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    {e : Sym2 (P ⊕ L)} (he : e ∈ (Configuration.leviGraph P L).edgeFinset)
    (h7 : edgeSixCycleCount P L e = 7) :
    ∃ S : Finset (P ⊕ L), IsEdhSubgraph P L S ∧ ∀ z ∈ e, z ∈ S := by
  classical
  rw [SimpleGraph.mem_edgeFinset] at he
  have haux : ∀ (a : P) (b : L) (hab : a ∈ b),
      edgeSixCycleCount P L s(Sum.inl a, Sum.inr b) = 7 →
      ∃ S : Finset (P ⊕ L), IsEdhSubgraph P L S ∧
        ∀ z ∈ s(Sum.inl a, Sum.inr b), z ∈ S := by
    intro a b hab h7'
    obtain ⟨E⟩ := exists_edhNormalized hab h7'
    let fP : ZMod 7 → P
      | 0 => E.u | 1 => E.q₂ | 2 => a | 3 => E.p₂ | 4 => E.q₁ | 5 => E.p₁ | 6 => E.q₃
    let fL : ZMod 7 → L
      | 0 => E.v | 1 => E.l₁ | 2 => b | 3 => E.m₃ | 4 => E.m₁ | 5 => E.m₂ | 6 => E.l₂
    have hfP_inj : Function.Injective fP := fun i j hij ↦ by
      have h1 := fin7Inv_apply (f := fP) E.hpts i
      have h2 := fin7Inv_apply (f := fP) E.hpts j
      rw [← h1, ← h2, hij]
    let P_S : Finset P := {fP 0, fP 1, fP 2, fP 3, fP 4, fP 5, fP 6}
    let L_S : Finset L := {fL 0, fL 1, fL 2, fL 3, fL 4, fL 5, fL 6}
    let S : Finset (P ⊕ L) :=
      P_S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ L_S.map ⟨Sum.inr, Sum.inr_injective⟩
    have hcardS : S.card = 14 := by
      rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
        card_fin7_set (f := fP) E.hpts, card_fin7_set (f := fL) E.hlns]
      rw [Finset.disjoint_left]
      intro _ hz1 hz2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hz2
      exact Sum.inl_ne_inr h.symm
    have hmem_triple : ∀ (j j₁ j₃ : ZMod 7) {c₁ c₂ c₃ : P},
        j + 1 = j₁ → j + 3 = j₃ →
        (Finset.univ.filter fun p : P ↦ p ∈ fL j) = {c₁, c₂, c₃} →
        ({c₁, c₂, c₃} : Finset P) = {fP j, fP j₁, fP j₃} →
        ∀ i : ZMod 7, fP i ∈ fL j ↔ i = j ∨ i = j + 1 ∨ i = j + 3 := by
      intro j j₁ j₃ c₁ c₂ c₃ hj₁ hj₃ hfilt hset i
      have hm : fP i ∈ Finset.univ.filter (· ∈ fL j) ↔
          fP i ∈ ({fP j, fP j₁, fP j₃} : Finset P) := by rw [hfilt, hset]
      rw [← hj₁, ← hj₃] at hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hfP_inj.eq_iff] at hm
      exact hm
    have hmem_iff : ∀ i j : ZMod 7,
        fP i ∈ fL j ↔ (i - j ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (i = 0 ∧ j = 0)) := by
      intro i j
      have hnz : ∀ j₀ : ZMod 7, j₀ ≠ 0 →
          (∀ k : ZMod 7, fP k ∈ fL j₀ ↔ k = j₀ ∨ k = j₀ + 1 ∨ k = j₀ + 3) →
          ∀ k : ZMod 7, fP k ∈ fL j₀ ↔
            (k - j₀ ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (k = 0 ∧ j₀ = 0)) := by
        intro j₀ hj₀ hk k
        rw [hk k]
        simp only [Finset.mem_insert, Finset.mem_singleton, hj₀, and_false, not_false_eq_true,
          and_true, sub_eq_iff_eq_add, zero_add, add_comm (1 : ZMod 7) j₀,
          add_comm (3 : ZMod 7) j₀]
      rcases zmod7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hnot : ∀ {p : P} {x₁ x₂ x₃ : L},
            (Finset.univ.filter fun l : L ↦ p ∈ l) = {x₁, x₂, x₃} →
            E.v ≠ x₁ → E.v ≠ x₂ → E.v ≠ x₃ → p ∉ E.v := by
          intro p x₁ x₂ x₃ hfl h1 h2 h3 hpv
          have hm : E.v ∈ Finset.univ.filter (fun l : L ↦ p ∈ l) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩
          rw [hfl] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> contradiction
        have hnd := E.hlns
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hnd
        rcases zmod7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [fP, fL, E.huv, E.hq₂v, E.hp₂v,
            hnot E.ha_lns hnd.1.2.1 hnd.1.1 hnd.1.2.2.2.2.2,
            hnot E.hq₁_lns hnd.1.1 hnd.1.2.2.2.1 hnd.1.2.2.1,
            hnot E.hp₁_lns hnd.1.2.1 hnd.1.2.2.2.1 hnd.1.2.2.2.2.1,
            hnot E.hq₃_lns hnd.1.2.2.2.2.2 hnd.1.2.2.2.2.1 hnd.1.2.2.1,
            Finset.mem_insert, Finset.mem_singleton, true_iff, false_iff] <;> decide
      · exact hnz 1 (by decide)
          (hmem_triple 1 2 4 (by decide) (by decide) E.hl₁ (triple_perm_cab a E.q₁ E.q₂)) i
      · exact hnz 2 (by decide)
          (hmem_triple 2 3 5 (by decide) (by decide) E.hb (triple_perm_acb a E.p₁ E.p₂)) i
      · exact hnz 3 (by decide)
          (hmem_triple 3 4 6 (by decide) (by decide) E.hm₃ rfl) i
      · exact hnz 4 (by decide)
          (hmem_triple 4 5 0 (by decide) (by decide) E.hm₁ (triple_perm_bac E.p₁ E.q₁ E.u)) i
      · exact hnz 5 (by decide)
          (hmem_triple 5 6 1 (by decide) (by decide) E.hm₂ (triple_perm_acb E.p₁ E.q₂ E.q₃)) i
      · exact hnz 6 (by decide)
          (hmem_triple 6 0 2 (by decide) (by decide) E.hl₂ (triple_perm_bca a E.q₃ E.u)) i
    have hfP_mem : ∀ i : ZMod 7, Sum.inl (fP i) ∈ S := fun i ↦
      Finset.mem_union_left _ (Finset.mem_map.mpr ⟨fP i,
        by rcases zmod7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [P_S, fP],
        rfl⟩)
    have hfL_mem : ∀ j : ZMod 7, Sum.inr (fL j) ∈ S := fun j ↦
      Finset.mem_union_right _ (Finset.mem_map.mpr ⟨fL j,
        by rcases zmod7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L_S, fL],
        rfl⟩)
    let φ : edhGraph ≃g (Configuration.leviGraph P L).induce S :=
      { toFun := fun u ↦ match u with
          | Sum.inl i => ⟨Sum.inl (fP i), hfP_mem i⟩
          | Sum.inr j => ⟨Sum.inr (fL j), hfL_mem j⟩
        invFun := fun z ↦ match z.1 with
          | Sum.inl p => Sum.inl (fin7Inv fP p)
          | Sum.inr l => Sum.inr (fin7Inv fL l)
        left_inv := fun u ↦ by
          rcases u with i | j
          · exact congrArg Sum.inl (fin7Inv_apply (f := fP) E.hpts i)
          · exact congrArg Sum.inr (fin7Inv_apply (f := fL) E.hlns j)
        right_inv := fun ⟨z, hz⟩ ↦ by
          rcases Finset.mem_union.mp hz with h1 | h2
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp h1
            exact Subtype.ext (congrArg Sum.inl (apply_fin7Inv hp))
          · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp h2
            exact Subtype.ext (congrArg Sum.inr (apply_fin7Inv hl))
        map_rel_iff' := by
          intro u v
          rcases u with i | j <;> rcases v with i' | j'
          · simp
          · simp [hmem_iff]
          · simp [hmem_iff]
          · simp }
    refine ⟨S, ⟨hcardS, ⟨φ⟩⟩, fun z hz ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hfP_mem 2
    · exact hfL_mem 2
  refine Sym2.ind (fun u v (huv : (Configuration.leviGraph P L).Adj u v) (h7' : _) ↦ ?_) e he h7
  rcases u with a | b <;> rcases v with p | l
  · exact absurd huv Configuration.not_leviGraph_adj_inl_inl
  · exact haux a l huv h7'
  · rw [Sym2.eq_swap] at h7' ⊢
    exact haux p b huv h7'
  · exact absurd huv Configuration.not_leviGraph_adj_inr_inr

private lemma leviGraph_degree_three {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.IsSymmetricConfig P L 3] (w : P ⊕ L) :
    (Finset.univ.filter fun z : P ⊕ L ↦ (Configuration.leviGraph P L).Adj w z).card = 3 := by
  have hreg := (Configuration.isRegularOfDegree_leviGraph_iff (P := P) (L := L) (k := 3)).mpr
    ‹Configuration.IsSymmetricConfig P L 3›
  have hdeg := hreg w
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def] at hdeg
  convert hdeg using 2
  ext z; simp

private lemma edhSubgraph_internal_deg {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    {S : Finset (P ⊕ L)} (φ : edhGraph ≃g (Configuration.leviGraph P L).induce S)
    (w₀ : ZMod 7 ⊕ ZMod 7) :
    ((Finset.univ.filter fun z : P ⊕ L ↦
      (Configuration.leviGraph P L).Adj (φ w₀).1 z).filter (· ∈ S)).card =
      edhGraph.degree w₀ := by
  rw [SimpleGraph.degree]
  refine (Finset.card_bij (fun a _ ↦ (φ a).1) ?_ ?_ ?_).symm
  · intro a ha
    rw [SimpleGraph.mem_neighborFinset] at ha
    have hadj : (Configuration.leviGraph P L).Adj (φ w₀).1 (φ a).1 := φ.map_rel_iff.mpr ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, (φ a).2⟩
  · intro a₁ _ a₂ _ h
    exact φ.injective (Subtype.ext h)
  · intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hz_adj, hzS⟩ := hz
    rw [Finset.mem_filter] at hz_adj
    refine ⟨φ.symm ⟨z, hzS⟩, ?_, congrArg Subtype.val (φ.apply_symm_apply ⟨z, hzS⟩)⟩
    rw [SimpleGraph.mem_neighborFinset, ← φ.map_rel_iff, φ.apply_symm_apply]
    exact hz_adj.2

private lemma edhSubgraph_boundary_edges {P L : Type*} [Membership P L]
    [Finite P] [Finite L] [Configuration.IsSymmetricConfig P L 3]
    {S : Finset (P ⊕ L)} (hS : IsEdhSubgraph P L S) :
    ∃ (u v' x y : P ⊕ L) (hu : u ∈ S) (hv' : v' ∈ S),
      u ≠ v' ∧ x ∉ S ∧ y ∉ S ∧ x ≠ y ∧
      (Configuration.leviGraph P L).Adj u x ∧ (Configuration.leviGraph P L).Adj v' y ∧
      (∀ a b : P ⊕ L, a ∈ S → b ∉ S → (Configuration.leviGraph P L).Adj a b →
        (a = u ∧ b = x) ∨ (a = v' ∧ b = y)) ∧
      (∀ w : ((Configuration.leviGraph P L).induce S).Walk ⟨u, hu⟩ ⟨v', hv'⟩,
        5 ≤ w.length) := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  obtain ⟨_, ⟨φ⟩⟩ := hS
  let G := Configuration.leviGraph P L
  let u : P ⊕ L := (φ (Sum.inl 0)).1
  let hu : u ∈ S := (φ (Sum.inl 0)).2
  let v' : P ⊕ L := (φ (Sum.inr 0)).1
  let hv' : v' ∈ S := (φ (Sum.inr 0)).2
  have huv_ne : u ≠ v' := fun h ↦
    Sum.inl_ne_inr (φ.injective (Subtype.ext h))
  let outN : (P ⊕ L) → Finset (P ⊕ L) := fun z₀ ↦
    (Finset.univ.filter fun z : P ⊕ L ↦ G.Adj z₀ z).filter (· ∉ S)
  have hout_card : ∀ w₀ : ZMod 7 ⊕ ZMod 7,
      edhGraph.degree w₀ + (outN (φ w₀).1).card = 3 := fun w₀ ↦ by
    rw [← edhSubgraph_internal_deg φ w₀]
    exact Finset.card_filter_add_card_filter_not _
      (s := Finset.univ.filter fun z : P ⊕ L ↦ G.Adj (φ w₀).1 z) |>.trans
      (leviGraph_degree_three (φ w₀).1)
  have hu_card : (outN u).card = 1 := by
    have h := hout_card (Sum.inl 0)
    change edhGraph.degree (Sum.inl 0) + (outN u).card = 3 at h
    rw [degree_edhGraph_inl_zero] at h; omega
  have hv_card : (outN v').card = 1 := by
    have h := hout_card (Sum.inr 0)
    change edhGraph.degree (Sum.inr 0) + (outN v').card = 3 at h
    rw [degree_edhGraph_inr_zero] at h; omega
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hu_card
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hv_card
  have hx_mem : x ∈ outN u := hx_eq ▸ Finset.mem_singleton_self x
  have hy_mem : y ∈ outN v' := hy_eq ▸ Finset.mem_singleton_self y
  have hx_notS : x ∉ S := (Finset.mem_filter.mp hx_mem).2
  have hy_notS : y ∉ S := (Finset.mem_filter.mp hy_mem).2
  have hux : G.Adj u x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx_mem).1).2
  have hvy : G.Adj v' y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy_mem).1).2
  have hxy_ne : x ≠ y := fun hxy ↦ by
    subst hxy
    have e1 : edhGraph.Adj (Sum.inl 0) (Sum.inr 6) := by decide
    have e2 : edhGraph.Adj (Sum.inr 6) (Sum.inl 6) := by decide
    have e3 : edhGraph.Adj (Sum.inl 6) (Sum.inr 3) := by decide
    have e4 : edhGraph.Adj (Sum.inr 3) (Sum.inl 3) := by decide
    have e5 : edhGraph.Adj (Sum.inl 3) (Sum.inr 0) := by decide
    let w7 : G.Walk u u :=
      .cons (φ.map_rel_iff.mpr e1)
        (.cons (φ.map_rel_iff.mpr e2)
          (.cons (φ.map_rel_iff.mpr e3)
            (.cons (φ.map_rel_iff.mpr e4)
              (.cons (φ.map_rel_iff.mpr e5)
                (.cons hvy (.cons hux.symm .nil))))))
    obtain ⟨k, hk⟩ := Configuration.even_length_walk_leviGraph_self w7
    change 7 = k + k at hk
    omega
  refine ⟨u, v', x, y, hu, hv', huv_ne, hx_notS, hy_notS, hxy_ne, hux, hvy, ?_, ?_⟩
  · intro a b ha hb hab
    let w₀ := φ.symm ⟨a, ha⟩
    have hφw : (φ w₀).1 = a := congrArg Subtype.val (φ.apply_symm_apply ⟨a, ha⟩)
    have hb_out : b ∈ outN (φ w₀).1 := by
      rw [hφw]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, hb⟩
    by_cases hw1 : w₀ = Sum.inl 0
    · left
      have hau : a = u := by rw [← hφw, hw1]
      refine ⟨hau, Finset.mem_singleton.mp ?_⟩
      rw [← hx_eq, ← hau, ← hφw]
      exact hb_out
    · by_cases hw2 : w₀ = Sum.inr 0
      · right
        have hav : a = v' := by rw [← hφw, hw2]
        refine ⟨hav, Finset.mem_singleton.mp ?_⟩
        rw [← hy_eq, ← hav, ← hφw]
        exact hb_out
      · have hdeg3 := degree_edhGraph_of_ne hw1 hw2
        have hc0 := hout_card w₀
        have hpos : 0 < (outN (φ w₀).1).card := Finset.card_pos.mpr ⟨b, hb_out⟩
        omega
  · intro w
    have hmap : (w.map φ.symm.toHom).length = w.length := w.length_map _
    have hu_symm : φ.symm ⟨u, hu⟩ = Sum.inl 0 := φ.symm_apply_apply (Sum.inl 0)
    have hv_symm : φ.symm ⟨v', hv'⟩ = Sum.inr 0 := φ.symm_apply_apply (Sum.inr 0)
    let w₀ : edhGraph.Walk (Sum.inl 0) (Sum.inr 0) :=
      (w.map φ.symm.toHom).copy hu_symm hv_symm
    have h5 := edhGraph_walk_length_ge_five w₀
    simpa [w₀, hmap] using h5

private def walkToInduce {V : Type*} {G : SimpleGraph V} (S : Finset V) :
    ∀ {u v : V} (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ S),
      (G.induce S).Walk ⟨u, hw u w.start_mem_support⟩ ⟨v, hw v w.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | u, _, .cons hadj q, hw =>
      .cons (SimpleGraph.induce_adj.mpr hadj)
        (walkToInduce S q fun z hz ↦ hw z (List.mem_cons_of_mem u hz))

private lemma walkToInduce_length {V : Type*} {G : SimpleGraph V} (S : Finset V) :
    ∀ {u v : V} (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ S),
      (walkToInduce S w hw).length = w.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, _ => by
      rw [walkToInduce, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
        walkToInduce_length S q]

private lemma walkToInduce_support {V : Type*} {G : SimpleGraph V} (S : Finset V) :
    ∀ {u v : V} (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ S),
      (walkToInduce S w hw).support.map Subtype.val = w.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, _ => by
      rw [walkToInduce, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
        List.map_cons, walkToInduce_support S q]

private lemma walkToInduce_edges {V : Type*} {G : SimpleGraph V} (S : Finset V) :
    ∀ {u v : V} (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ S),
      (walkToInduce S w hw).edges.map (Sym2.map Subtype.val) = w.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, _ => by
      rw [walkToInduce, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons,
        List.map_cons, Sym2.map_mk, walkToInduce_edges S q]

private lemma edgeSixCycleCount_eq_zero_of_crossing {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [Configuration.IsSymmetricConfig P L 3]
    {S : Finset (P ⊕ L)} (hS : IsEdhSubgraph P L S) {a b : P ⊕ L} (ha : a ∈ S) (hb : b ∉ S)
    (hab : (Configuration.leviGraph P L).Adj a b) : edgeSixCycleCount P L s(a, b) = 0 := by
  classical
  obtain ⟨u, v', x, y, hu, hv', _, hx, hy, _, _, _, hcut_all, hdist_S⟩ :=
    edhSubgraph_boundary_edges hS
  rw [edgeSixCycleCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro C _ hmem
  obtain ⟨z₀, w, hw, hlen, hE⟩ := (isLeviSixCycleEdges_iff P L).mp C.2
  have he_w : s(a, b) ∈ w.edges := (hE s(a, b)).mp hmem
  rcases hcut_all a b ha hb hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hge7 : 7 ≤ w.length :=
      seven_le_length_of_isCycle_two_exits (· ∈ S) hu hx
        (fun a' b' ha' hb' hab' ↦ (hcut_all a' b' ha' hb' hab').imp
          (fun ⟨h1, h2⟩ ↦ by rw [h1, h2]) And.left)
        (fun p₁ hp₁ ↦ walkToInduce_length S p₁ hp₁ ▸ hdist_S (walkToInduce S p₁ hp₁)) hw he_w
    omega
  · have hge7 : 7 ≤ w.length :=
      seven_le_length_of_isCycle_two_exits (· ∈ S) hv' hy
        (fun a' b' ha' hb' hab' ↦ (hcut_all a' b' ha' hb' hab').symm.imp
          (fun ⟨h1, h2⟩ ↦ by rw [h1, h2]) And.left)
        (fun p₁ hp₁ ↦ ((walkToInduce S p₁ hp₁).length_reverse.trans
          (walkToInduce_length S p₁ hp₁)) ▸ hdist_S (walkToInduce S p₁ hp₁).reverse) hw he_w
    omega

private def internalEdges (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (S : Finset (P ⊕ L)) : Finset (Sym2 (P ⊕ L)) :=
  (Configuration.leviGraph P L).edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ S

private lemma edgeSixCycleCount_induce_eq {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.IsSymmetricConfig P L 3] {S : Finset (P ⊕ L)} (hS : IsEdhSubgraph P L S)
    {e_S : Sym2 S} (he_S : e_S ∈ ((Configuration.leviGraph P L).induce S).edgeFinset) :
    simpleEdgeSixCycleCount ((Configuration.leviGraph P L).induce S) e_S =
      edgeSixCycleCount P L (Sym2.map Subtype.val e_S) := by
  classical
  let G := Configuration.leviGraph P L
  rw [← simpleEdgeSixCycleCount_leviGraph, simpleEdgeSixCycleCount_eq_card_filter,
    simpleEdgeSixCycleCount_eq_card_filter]
  let emb : Sym2 S ↪ Sym2 (P ⊕ L) :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hmap_cyc : ∀ C : SimpleSixCycle (G.induce S), IsSimpleSixCycleEdges G (C.1.map emb) := by
    intro C
    obtain ⟨u₀, w, hw, hlen, hE⟩ := C.2
    have hadj : ∀ a b : S, s(a, b) ∈ w.edges → G.Adj a.1 b.1 :=
      fun a b hmem ↦ w.edges_subset_edgeSet hmem
    refine ⟨u₀.1, walkLift G Subtype.val w hadj, walkLift_isCycle G Subtype.val_injective hw hadj,
      (walkLift_length G Subtype.val w hadj).trans hlen, fun e ↦ ?_⟩
    rw [walkLift_edges, List.mem_map, Finset.mem_map]
    exact ⟨fun ⟨e₀, h1, h2⟩ ↦ ⟨e₀, (hE e₀).mp h1, h2⟩,
      fun ⟨e₀, h1, h2⟩ ↦ ⟨e₀, (hE e₀).mpr h1, h2⟩⟩
  refine Finset.card_bij (fun C _ ↦ ⟨C.1.map emb, hmap_cyc C⟩)
    (fun C hC ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_map_of_mem emb (Finset.mem_filter.mp hC).2⟩)
    (fun C₁ _ C₂ _ h ↦ Subtype.ext <| Finset.ext fun e₀ ↦ by
      simpa [emb] using Finset.ext_iff.mp (Subtype.mk.inj h) (emb e₀)) ?_
  intro C' hC'
  rw [Finset.mem_filter] at hC'
  obtain ⟨z₀, w, hw, hlen, hE⟩ := C'.2
  have hall_S : ∀ z ∈ w.support, z ∈ S := by
    intro z hz_sup
    by_contra hz_not
    have ha₀_mem : ∃ a₀ ∈ S, a₀ ∈ w.support := by
      refine Sym2.ind (fun x y (_ : s(x, y) ∈ _) (hm : Sym2.map Subtype.val s(x, y) ∈ C'.1) ↦ ?_)
        e_S he_S hC'.2
      rw [Sym2.map_mk] at hm
      exact ⟨x.1, x.2, (mem_support_of_mem_edges w ((hE s(x.1, y.1)).mp hm)).1⟩
    obtain ⟨a₀, ha₀S, ha₀_sup⟩ := ha₀_mem
    obtain ⟨p, hp_sub⟩ := exists_walk_of_closed_walk w ha₀_sup hz_sup
    obtain ⟨a, b, haS, hb_not, hab, hab_p⟩ := exists_crossing_edge_of_walk S p ha₀S hz_not
    have hab_C : s(a, b) ∈ C'.1 := (hE s(a, b)).mpr (hp_sub _ hab_p)
    have hzero := edgeSixCycleCount_eq_zero_of_crossing hS haS hb_not hab
    rw [← simpleEdgeSixCycleCount_leviGraph, simpleEdgeSixCycleCount_eq_card_filter] at hzero
    have hpos : 0 <
        ((@Finset.univ (SimpleSixCycle (Configuration.leviGraph P L)) _).filter
          fun D ↦ s(a, b) ∈ D.1).card :=
      Finset.card_pos.mpr ⟨C', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_C⟩⟩
    omega
  let wS := walkToInduce S w hall_S
  have hwS_cyc : wS.IsCycle := by
    have hnn : ¬ wS.Nil := by rw [← SimpleGraph.Walk.length_eq_zero_iff, walkToInduce_length]; omega
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, walkToInduce_length]
    refine ⟨?_, hw.three_le_length⟩
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ hnn]
    have hsup_eq := walkToInduce_support S w hall_S
    cases hsup : wS.support with
    | nil => exact absurd hsup wS.support_ne_nil
    | cons hd tl =>
      rw [hsup, List.map_cons] at hsup_eq
      have hnd := hw.support_nodup
      rw [← hsup_eq, List.tail_cons] at hnd
      exact List.Nodup.of_map Subtype.val hnd
  let E_S : Finset (Sym2 S) := wS.edges.toFinset
  have hC_S : IsSimpleSixCycleEdges (G.induce S) E_S :=
    ⟨_, wS, hwS_cyc, (walkToInduce_length S w hall_S).trans hlen, fun _ ↦ List.mem_toFinset⟩
  have hmap_eq : E_S.map emb = C'.1 := by
    ext e
    rw [Finset.mem_map, hE, ← walkToInduce_edges S w hall_S, List.mem_map]
    simp only [E_S, wS, emb, List.mem_toFinset, Function.Embedding.coeFn_mk]
    exact Iff.rfl
  refine ⟨⟨E_S, hC_S⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext hmap_eq⟩
  have hm : emb e_S ∈ E_S.map emb := hmap_eq.symm ▸ hC'.2
  exact Finset.mem_map.mp hm |>.choose_spec.2 |> emb.injective |> fun h ↦
    h ▸ (Finset.mem_map.mp hm).choose_spec.1

private lemma card_and_sum_internalEdges {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.IsSymmetricConfig P L 3]
    {S : Finset (P ⊕ L)} (hS : IsEdhSubgraph P L S) :
    (internalEdges P L S).card = 20 ∧
    (∀ e ∈ internalEdges P L S, 4 ≤ edgeSixCycleCount P L e) ∧
    (∑ e ∈ internalEdges P L S, edgeSixCycleCount P L e) = 120 := by
  have ⟨_, ⟨φ⟩⟩ := hS
  let f : Sym2 (ZMod 7 ⊕ ZMod 7) → Sym2 (P ⊕ L) := Sym2.map (fun w ↦ (φ w).1)
  have hf_inj : Function.Injective f :=
    Sym2.map.injective (Subtype.val_injective.comp φ.injective)
  have hf_mem : ∀ e₀ ∈ edhGraph.edgeFinset, f e₀ ∈ internalEdges P L S := by
    intro e₀ he₀
    rw [SimpleGraph.mem_edgeFinset] at he₀
    refine Sym2.ind (fun u v (huv : edhGraph.Adj u v) ↦ ?_) e₀ he₀
    have hadj : (Configuration.leviGraph P L).Adj (φ u).1 (φ v).1 := φ.map_rel_iff.mpr huv
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, fun z hz ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact (φ u).2
    · exact (φ v).2
  have hf_surj : ∀ e ∈ internalEdges P L S,
      ∃ e₀, ∃ (_ : e₀ ∈ edhGraph.edgeFinset), f e₀ = e := by
    intro e he
    rw [internalEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    refine Sym2.ind (fun a b (h : _) ↦ ?_) e he
    have ha : a ∈ S := h.2 a (Sym2.mem_mk_left a b)
    have hb : b ∈ S := h.2 b (Sym2.mem_mk_right a b)
    let w₁ := φ.symm ⟨a, ha⟩
    let w₂ := φ.symm ⟨b, hb⟩
    have hadj_edh : edhGraph.Adj w₁ w₂ := by
      rw [← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]
      exact h.1
    refine ⟨s(w₁, w₂), SimpleGraph.mem_edgeFinset.mpr hadj_edh, ?_⟩
    simp only [f, Sym2.map_mk]
    rw [congrArg Subtype.val (φ.apply_symm_apply ⟨a, ha⟩),
      congrArg Subtype.val (φ.apply_symm_apply ⟨b, hb⟩)]
  have hf_val : ∀ e₀ ∈ edhGraph.edgeFinset,
      edgeSixCycleCount P L (f e₀) = simpleEdgeSixCycleCount edhGraph e₀ := by
    intro e₀ he₀
    have he_S : Sym2.map φ e₀ ∈ ((Configuration.leviGraph P L).induce S).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset] at he₀ ⊢
      refine Sym2.ind (fun u v huv ↦ φ.map_rel_iff.mpr huv) e₀ he₀
    have h1 := edgeSixCycleCount_induce_eq hS he_S
    have h2 := simpleEdgeSixCycleCount_iso φ e₀
    have hmap : Sym2.map Subtype.val (Sym2.map φ e₀) = f e₀ := by simp [f, Sym2.map_map]
    exact hmap ▸ h1.symm.trans h2
  have hcard : (internalEdges P L S).card = 20 := by
    rw [← card_edgeFinset_edhGraph]
    exact (Finset.card_bij (fun e₀ _ ↦ f e₀) hf_mem (fun _ _ _ _ h ↦ hf_inj h) hf_surj).symm
  have hge4 : ∀ e ∈ internalEdges P L S, 4 ≤ edgeSixCycleCount P L e := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := hf_surj e he
    rw [hf_val e₀ he₀]
    exact four_le_simpleEdgeSixCycleCount_edhGraph he₀
  have hsum : (∑ e ∈ internalEdges P L S, edgeSixCycleCount P L e) = 120 := by
    rw [← sum_simpleEdgeSixCycleCount_edhGraph]
    exact (Finset.sum_bij (fun e₀ _ ↦ f e₀) hf_mem
      (fun _ _ _ _ h ↦ hf_inj h) hf_surj (fun e₀ he₀ ↦ (hf_val e₀ he₀).symm)).symm
  exact ⟨hcard, hge4, hsum⟩

/-- Distinct edge-deleted Heawood subgraphs in `Configuration.leviGraph P L` are vertex-disjoint. -/
theorem disjoint_of_isEdhSubgraph_ne {P L : Type*} [Membership P L]
    [Finite P] [Finite L] [Configuration.IsSymmetricConfig P L 3]
    {S₁ S₂ : Finset (P ⊕ L)} (hS₁ : IsEdhSubgraph P L S₁) (hS₂ : IsEdhSubgraph P L S₂)
    (hne : S₁ ≠ S₂) : Disjoint S₁ S₂ := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  rw [Finset.disjoint_left]
  intro z₀ hz₁ hz₂
  have hnot_sub : ¬ S₂ ⊆ S₁ := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hS₁.1, hS₂.1])).symm
  obtain ⟨z₁, hz₁_S₂, hz₁_not_S₁⟩ := Finset.not_subset.mp hnot_sub
  have ⟨_, ⟨φ₂⟩⟩ := hS₂
  obtain ⟨w_edh⟩ := edhGraph_connected.preconnected (φ₂.symm ⟨z₀, hz₂⟩) (φ₂.symm ⟨z₁, hz₁_S₂⟩)
  let w_S₂ : ((Configuration.leviGraph P L).induce S₂).Walk ⟨z₀, hz₂⟩ ⟨z₁, hz₁_S₂⟩ :=
    (w_edh.map φ₂.toHom).copy (φ₂.apply_symm_apply _) (φ₂.apply_symm_apply _)
  have hadj_lift : ∀ a b : S₂, s(a, b) ∈ w_S₂.edges →
      (Configuration.leviGraph P L).Adj a.1 b.1 :=
    fun a b hmem ↦ w_S₂.edges_subset_edgeSet hmem
  let w_G := walkLift (Configuration.leviGraph P L) Subtype.val w_S₂ hadj_lift
  obtain ⟨a, b, ha_S₁, hb_not_S₁, hab_adj, hab_mem⟩ :=
    exists_crossing_edge_of_walk S₁ w_G hz₁ hz₁_not_S₁
  rw [walkLift_edges, List.mem_map] at hab_mem
  obtain ⟨e₂, he₂_mem, he₂_eq⟩ := hab_mem
  have hab_S₂ : a ∈ S₂ ∧ b ∈ S₂ := by
    refine Sym2.ind (fun x y (_ : _) (heq : s(x.1, y.1) = s(a, b)) ↦ ?_) e₂ he₂_mem he₂_eq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x.2, y.2⟩
    · exact ⟨y.2, x.2⟩
  have he_int : s(a, b) ∈ internalEdges P L S₂ := by
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hab_adj, fun z hz ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hab_S₂.1
    · exact hab_S₂.2
  have hge4 := (card_and_sum_internalEdges hS₂).2.1 s(a, b) he_int
  have hzero := edgeSixCycleCount_eq_zero_of_crossing hS₁ ha_S₁ hb_not_S₁ hab_adj
  omega

end EdhSubgraphDecomposition

section ExtremalBoundsAndWitness

/-- If a connected symmetric configuration `v_3` with `8 ≤ v` has at least one Levi edge lying in
`7` six-cycles, then `triangleCount P L < 3 * Fintype.card P`. -/
theorem triangleCount_lt_of_exists_seven {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (hConn : IsConnectedSymmetricConfig P L) (hv : 8 ≤ Fintype.card P)
    (hex : ∃ e ∈ (Configuration.leviGraph P L).edgeFinset, edgeSixCycleCount P L e = 7) :
    triangleCount P L < 3 * Fintype.card P := by
  classical
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  let G := Configuration.leviGraph P L
  let Hset : Finset (Finset (P ⊕ L)) :=
    @Finset.filter (Finset (P ⊕ L)) (IsEdhSubgraph P L) (Classical.decPred _)
      (Finset.univ : Finset (P ⊕ L)).powerset
  obtain ⟨e₀, he₀, h7⟩ := hex
  obtain ⟨S₀, hS₀, _⟩ := exists_edhSubgraph_of_edgeSixCycleCount_eq_seven he₀ h7
  have hS₀_mem : S₀ ∈ Hset :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS₀⟩
  have hdisj_edges : (Hset : Set (Finset (P ⊕ L))).PairwiseDisjoint (internalEdges P L) := by
    intro S₁ h₁ S₂ h₂ hne
    have hdisj := disjoint_of_isEdhSubgraph_ne
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hne
    rw [Finset.disjoint_left] at hdisj
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rw [internalEdges, Finset.mem_filter] at he₁ he₂
    refine Sym2.ind (fun a b h1 h2 ↦ hdisj (h1.2 a (Sym2.mem_mk_left a b))
      (h2.2 a (Sym2.mem_mk_left a b))) e he₁ he₂
  let E_in : Finset (Sym2 (P ⊕ L)) := Hset.biUnion (internalEdges P L)
  have hE_in_sub : E_in ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨S, _, heS⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp heS).1
  have hsum_in : (∑ e ∈ E_in, edgeSixCycleCount P L e) = 6 * E_in.card := by
    rw [Finset.sum_biUnion hdisj_edges, Finset.card_biUnion hdisj_edges, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨hc, _, hs⟩ := card_and_sum_internalEdges (Finset.mem_filter.mp hS).2
    rw [hc, hs]; omega
  let E_out : Finset (Sym2 (P ⊕ L)) := G.edgeFinset \ E_in
  have hle6_out : ∀ e ∈ E_out, edgeSixCycleCount P L e ≤ 6 := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have hle7 := edgeSixCycleCount_le_seven hConn hv e
    have hne7 : edgeSixCycleCount P L e ≠ 7 := fun heq7 ↦ by
      obtain ⟨S, hS, hzS⟩ := exists_edhSubgraph_of_edgeSixCycleCount_eq_seven he.1 heq7
      have hS_mem : S ∈ Hset :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS⟩
      exact he.2 (Finset.mem_biUnion.mpr ⟨S, hS_mem, Finset.mem_filter.mpr ⟨he.1, hzS⟩⟩)
    omega
  obtain ⟨u₀, _, x₀, _, hu₀, _, _, hx₀, _, _, hux₀, _, _, _⟩ := edhSubgraph_boundary_edges hS₀
  have he_bd_zero : edgeSixCycleCount P L s(u₀, x₀) = 0 :=
    edgeSixCycleCount_eq_zero_of_crossing hS₀ hu₀ hx₀ hux₀
  have he_bd_out : s(u₀, x₀) ∈ E_out := by
    refine Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hux₀, fun hmem ↦ ?_⟩
    obtain ⟨S, hS, heS⟩ := Finset.mem_biUnion.mp hmem
    have hge4 := (card_and_sum_internalEdges (Finset.mem_filter.mp hS).2).2.1 _ heS
    omega
  have hlt_out : (∑ e ∈ E_out, edgeSixCycleCount P L e) < 6 * E_out.card := by
    calc (∑ e ∈ E_out, edgeSixCycleCount P L e)
        < ∑ _ ∈ E_out, 6 := Finset.sum_lt_sum hle6_out ⟨s(u₀, x₀), he_bd_out, by omega⟩
      _ = 6 * E_out.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hunion : E_in ∪ E_out = G.edgeFinset := Finset.union_sdiff_of_subset hE_in_sub
  have hdisj_io : Disjoint E_in E_out := Finset.disjoint_sdiff
  have htotal := sum_edgeSixCycleCount_eq P L
  rw [← hunion, Finset.sum_union hdisj_io, hsum_in] at htotal
  have hcards : E_in.card + E_out.card = 3 * Fintype.card P := by
    rw [← Finset.card_union_of_disjoint hdisj_io, hunion, card_edgeFinset_leviGraph P L]
  omega

/-- For any connected symmetric configuration `v_3` on `v ≥ 8` points, `triangleCount P L ≤ 3 * v`.
-/
theorem triangleCount_le_three_mul {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (hConn : IsConnectedSymmetricConfig P L) (hv : 8 ≤ Fintype.card P) :
    triangleCount P L ≤ 3 * Fintype.card P := by
  by_cases hex : ∃ e ∈ (Configuration.leviGraph P L).edgeFinset, edgeSixCycleCount P L e = 7
  · exact Nat.le_of_lt (triangleCount_lt_of_exists_seven hConn hv hex)
  · push Not at hex
    have _ := hConn.partialLinear
    have _ := hConn.isSymmetricConfig
    have hle6 : ∀ e ∈ (Configuration.leviGraph P L).edgeFinset, edgeSixCycleCount P L e ≤ 6 := by
      intro e he
      have hle7 := edgeSixCycleCount_le_seven hConn hv e
      have hne7 := hex e he
      omega
    have hsum : (∑ e ∈ (Configuration.leviGraph P L).edgeFinset, edgeSixCycleCount P L e) ≤
        ∑ _ ∈ (Configuration.leviGraph P L).edgeFinset, 6 := Finset.sum_le_sum hle6
    rw [sum_edgeSixCycleCount_eq P L, Finset.sum_const, card_edgeFinset_leviGraph P L,
      smul_eq_mul] at hsum
    omega

/-- **Theorem 3.1**: For any `v ≥ 8`, the maximum number of triangles `T(v)` in a connected
symmetric configuration `v_3` satisfies `maxTriangleCount v ≤ 3 * v`. -/
theorem maxTriangleCount_le_three_mul {v : ℕ} (hv : 8 ≤ v) :
    maxTriangleCount v ≤ 3 * v := by
  by_cases hne : (achievableTriangleCounts v).Nonempty
  · refine csSup_le hne ?_
    rintro t ⟨P, L, _, _, _, _, rfl, hPL, hSym, hConn, rfl⟩
    exact triangleCount_le_three_mul ⟨hPL, hSym, hConn⟩ hv
  · rw [maxTriangleCount_def, Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Edge-girth-regularity characterization of equality in `triangleCount P L ≤ 3 * v`: for a
connected symmetric configuration `v_3` with `8 ≤ v`, `triangleCount P L = 3 * Fintype.card P` if
and only if every edge of the Levi graph lies in `6` six-cycles. -/
theorem triangleCount_eq_three_mul_iff {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (hConn : IsConnectedSymmetricConfig P L) (hv : 8 ≤ Fintype.card P) :
    triangleCount P L = 3 * Fintype.card P ↔
      ∀ e ∈ (Configuration.leviGraph P L).edgeFinset, edgeSixCycleCount P L e = 6 := by
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  constructor
  · intro heq
    have hno7 : ∀ e ∈ (Configuration.leviGraph P L).edgeFinset, edgeSixCycleCount P L e ≠ 7 := by
      intro e he h7
      have hlt := triangleCount_lt_of_exists_seven hConn hv ⟨e, he, h7⟩
      omega
    have hle6 : ∀ e ∈ (Configuration.leviGraph P L).edgeFinset, edgeSixCycleCount P L e ≤ 6 := by
      intro e he
      have hle7 := edgeSixCycleCount_le_seven hConn hv e
      have hne7 := hno7 e he
      omega
    intro e₀ he₀
    by_contra hne6
    have hlt : (∑ e ∈ (Configuration.leviGraph P L).edgeFinset, edgeSixCycleCount P L e) <
        ∑ _ ∈ (Configuration.leviGraph P L).edgeFinset, 6 :=
      Finset.sum_lt_sum hle6 ⟨e₀, he₀, lt_of_le_of_ne (hle6 e₀ he₀) hne6⟩
    rw [sum_edgeSixCycleCount_eq P L, heq, Finset.sum_const, card_edgeFinset_leviGraph P L,
      smul_eq_mul] at hlt
    omega
  · intro hall
    have hsum := sum_edgeSixCycleCount_eq P L
    rw [Finset.sum_congr rfl hall, Finset.sum_const, card_edgeFinset_leviGraph P L,
      smul_eq_mul] at hsum
    omega

/-- A connected symmetric configuration `v_3` attains the global upper bound `4 * v` if and only if
`v = 7`. -/
theorem triangleCount_eq_four_mul_iff {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (hConn : IsConnectedSymmetricConfig P L) :
    triangleCount P L = 4 * Fintype.card P ↔ Fintype.card P = 7 := by
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have _ := hConn.nonempty_points
  have hv7 : 7 ≤ Fintype.card P := (seven_le_card_points (P := P) (L := L)).1
  constructor
  · intro heq
    by_contra hne7
    have hv8 : 8 ≤ Fintype.card P := by omega
    have hle3 := triangleCount_le_three_mul hConn hv8
    omega
  · intro hv_eq
    have hb2 := fragCountB2_add P L
    have hle4 := triangleCount_le_four_mul P L
    rw [hv_eq] at hb2 hle4 ⊢
    omega

/-- For `v ≥ 7`, `maxTriangleCount v = 4 * v` if and only if `v = 7`. -/
theorem maxTriangleCount_eq_four_mul_iff {v : ℕ} (hv : 7 ≤ v) :
    maxTriangleCount v = 4 * v ↔ v = 7 := by
  constructor
  · intro heq
    by_contra hne7
    have hv8 : 8 ≤ v := by omega
    have hle3 := maxTriangleCount_le_three_mul hv8
    omega
  · rintro rfl
    exact fanoCyclic_counts.2.2.2.1

/-- Line type of the cyclic Möbius–Kantor configuration `8_3` generated by `{0, 1, 3}` on
`ZMod 8`. -/
abbrev MobiusKantorLine : Type := Configuration.CyclicLine 8 ({0, 1, 3} : Finset (ZMod 8))

private lemma mobiusKantor_partialLinear :
    Configuration.PartialLinear (ZMod 8) MobiusKantorLine := by
  have hall : ∀ p₁ p₂ l₁ l₂ : ZMod 8,
      (p₁ - l₁ = 0 ∨ p₁ - l₁ = 1 ∨ p₁ - l₁ = 3) →
      (p₂ - l₁ = 0 ∨ p₂ - l₁ = 1 ∨ p₂ - l₁ = 3) →
      (p₁ - l₂ = 0 ∨ p₁ - l₂ = 1 ∨ p₁ - l₂ = 3) →
      (p₂ - l₂ = 0 ∨ p₂ - l₂ = 1 ∨ p₂ - l₂ = 3) →
      p₁ = p₂ ∨ l₁ = l₂ := by decide
  refine ⟨fun {p₁ p₂ l₁ l₂} h11 h21 h12 h22 ↦ ?_⟩
  simp only [Configuration.CyclicLine.mem_iff, Finset.mem_insert, Finset.mem_singleton]
    at h11 h21 h12 h22
  exact (hall p₁ p₂ l₁.shift l₂.shift h11 h21 h12 h22).imp id fun hs ↦ by ext; exact hs

private lemma mobiusKantor_connected :
    (Configuration.leviGraph (ZMod 8) MobiusKantorLine).Connected := by
  let G := Configuration.leviGraph (ZMod 8) MobiusKantorLine
  have hstep : ∀ n : ℕ, G.Reachable (Sum.inl (0 : ZMod 8)) (Sum.inl (n : ZMod 8)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      let l : MobiusKantorLine := ⟨(n : ZMod 8)⟩
      have h0 : (n : ZMod 8) ∈ l := by
        rw [Configuration.CyclicLine.mem_iff, sub_self]
        exact Finset.mem_insert_self 0 {1, 3}
      have h1 : ((n + 1 : ℕ) : ZMod 8) ∈ l := by
        rw [Configuration.CyclicLine.mem_iff]
        have hsub : ((n + 1 : ℕ) : ZMod 8) - (n : ZMod 8) = 1 := by push_cast; ring
        rw [hsub]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 {3})
      exact ih.trans ((Configuration.leviGraph_adj_inl_inr.mpr h0).reachable.trans
        (Configuration.leviGraph_adj_inr_inl.mpr h1).reachable)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl 0, fun u ↦ ?_⟩
  rcases u with p | l
  · simpa using hstep (ZMod.val p)
  · have hl : l.shift ∈ l := by
      rw [Configuration.CyclicLine.mem_iff, sub_self]
      exact Finset.mem_insert_self 0 {1, 3}
    have hrl : G.Reachable (Sum.inl (0 : ZMod 8)) (Sum.inl l.shift) := by
      simpa using hstep (ZMod.val l.shift)
    exact hrl.trans (Configuration.leviGraph_adj_inl_inr.mpr hl).reachable

/-- The Möbius–Kantor configuration `(ZMod 8, MobiusKantorLine)` is a connected symmetric
configuration `8_3`. -/
theorem isConnectedSymmetricConfig_mobiusKantor :
    IsConnectedSymmetricConfig (ZMod 8) MobiusKantorLine := by
  have hcard : ({0, 1, 3} : Finset (ZMod 8)).card = 3 := by decide
  have hSym : Configuration.IsSymmetricConfig (ZMod 8) MobiusKantorLine 3 :=
    { pointCount_eq := fun l ↦ (Configuration.CyclicLine.pointCount_eq _ l).trans hcard
      lineCount_eq := fun p ↦ (Configuration.CyclicLine.lineCount_eq _ p).trans hcard }
  exact ⟨mobiusKantor_partialLinear, hSym, mobiusKantor_connected⟩

/-- The Möbius–Kantor configuration `8_3` contains `24 = 3 * 8` triangles. -/
theorem mobiusKantor_triangleCount_eq :
    triangleCount (ZMod 8) MobiusKantorLine = 24 := by decide

/-- Exact extremal triangle count `T(8) = 24`, attained by the Möbius–Kantor configuration `8_3`. -/
theorem maxTriangleCount_eight_eq : maxTriangleCount 8 = 24 := by
  refine le_antisymm (maxTriangleCount_le_three_mul (by decide)) ?_
  have hConn := isConnectedSymmetricConfig_mobiusKantor
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have hle := triangleCount_le_maxTriangleCount (ZMod 8) MobiusKantorLine hConn.connected_leviGraph
  rw [mobiusKantor_triangleCount_eq, ZMod.card 8] at hle
  exact hle

/-- Every edge of the Möbius–Kantor Levi graph lies in `6` six-cycles (edge-girth-regularity). -/
theorem mobiusKantor_edgeSixCycleCount_eq_six :
    ∀ e ∈ (Configuration.leviGraph (ZMod 8) MobiusKantorLine).edgeFinset,
      edgeSixCycleCount (ZMod 8) MobiusKantorLine e = 6 := by
  refine (triangleCount_eq_three_mul_iff isConnectedSymmetricConfig_mobiusKantor ?_).mp ?_
  · rw [ZMod.card 8]
  · rw [mobiusKantor_triangleCount_eq, ZMod.card 8]

end ExtremalBoundsAndWitness

end Papers.arxiv_2108_06795

end
