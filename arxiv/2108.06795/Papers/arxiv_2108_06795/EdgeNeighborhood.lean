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

/-!
# Distance-2 Edge Neighborhoods in Symmetric Configurations $v_3$

Formalizes under standard Lean axioms the distance-`2` neighborhood decomposition (`EdgeNbhd`)
around an incident point-line flag `a ∈ b` in the Levi graph of a symmetric configuration $v_3$,
proving `edgeSixCycleCount P L e ≤ 8`, uniqueness of `v = 7` when an edge lies in `8` six-cycles,
and `edgeSixCycleCount P L e ≤ 7` for `8 ≤ v` from Section 3 (``) of Erskine,
Griggs, and Širáň, *"Fragments in symmetric configurations with block size 3"*
(`arXiv:2108.06795v1` / `arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.exists_two_other_of_card_three`,
  `Papers.arxiv_2108_06795.eq_triple_of_card_three`:
  three-element finset decomposition helpers.
- `Papers.arxiv_2108_06795.EdgeNbhd`,
  `Papers.arxiv_2108_06795.exists_edgeNbhd`,
  `Papers.arxiv_2108_06795.EdgeNbhd.A₂`,
  `Papers.arxiv_2108_06795.EdgeNbhd.B₂`,
  `Papers.arxiv_2108_06795.EdgeNbhd.edgeSixCycleCount_eq_sum_A₂`,
  `Papers.arxiv_2108_06795.EdgeNbhd.edgeSixCycleCount_eq_sum_B₂`:
  distance-`2` incidence neighborhood around `a ∈ b` and exact `6`-cycle sum identities.
- `Papers.arxiv_2108_06795.edgeSixCycleCount_le_eight`,
  `Papers.arxiv_2108_06795.card_points_eq_seven_of_edgeSixCycleCount_eq_eight`,
  `Papers.arxiv_2108_06795.edgeSixCycleCount_le_seven`:
  per-edge `6`-cycle upper bounds (`≤ 8` in general, `= 8 → v = 7`, and `≤ 7` for `8 ≤ v`).

## Source correspondence

- `Fragments.tex`: Section ``, first two
  paragraphs of the proof of Theorem ``.
- `EDH.tex`: Figure ``.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

section SixCycleEdgeNeighborhood

/-- Extracts the two other elements of a `3`-element finset containing `x₀`. -/
lemma exists_two_other_of_card_three {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 3) {x₀ : α} (hx₀ : x₀ ∈ s) :
    ∃ x₁ x₂ : α, x₁ ≠ x₂ ∧ x₁ ≠ x₀ ∧ x₂ ≠ x₀ ∧ x₁ ∈ s ∧ x₂ ∈ s ∧ s = {x₀, x₁, x₂} := by
  have he : (s.erase x₀).card = 2 := by rw [Finset.card_erase_of_mem hx₀, hs]
  obtain ⟨x₁, x₂, hne, her⟩ := Finset.card_eq_two.mp he
  have hx₁ : x₁ ∈ s.erase x₀ := her ▸ Finset.mem_insert_self _ _
  have hx₂ : x₂ ∈ s.erase x₀ := her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine ⟨x₁, x₂, hne, (Finset.mem_erase.mp hx₁).1, (Finset.mem_erase.mp hx₂).1,
    (Finset.mem_erase.mp hx₁).2, (Finset.mem_erase.mp hx₂).2, ?_⟩
  rw [← Finset.insert_erase hx₀, her]

/-- Identifies a `3`-element finset containing three pairwise distinct elements with
`{x₀, x₁, x₂}`. -/
lemma eq_triple_of_card_three {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 3) {x₀ x₁ x₂ : α} (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂)
    (hx₀ : x₀ ∈ s) (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) : s = {x₀, x₁, x₂} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hs, Finset.card_insert_of_notMem, Finset.card_pair h₁₂]
    simp [h₀₁, h₀₂]

/-- Distance-`2` incidence neighborhood around an incident point-line flag `a ∈ b` in a
`3`-symmetric partial linear configuration. -/
structure EdgeNbhd (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (a : P) (b : L) (hab : a ∈ b) where
  /-- First line through `a` distinct from `b`. -/
  l₁ : L
  /-- Second line through `a` distinct from `b`. -/
  l₂ : L
  /-- `l₁ ≠ l₂`. -/
  hl₁₂ : l₁ ≠ l₂
  /-- `l₁ ≠ b`. -/
  hl₁b : l₁ ≠ b
  /-- `l₂ ≠ b`. -/
  hl₂b : l₂ ≠ b
  /-- `a ∈ l₁`. -/
  hal₁ : a ∈ l₁
  /-- `a ∈ l₂`. -/
  hal₂ : a ∈ l₂
  /-- Lines through `a` are `{b, l₁, l₂}`. -/
  hl_eq : (Finset.univ.filter fun l : L ↦ a ∈ l) = {b, l₁, l₂}
  /-- First point on `b` distinct from `a`. -/
  p₁ : P
  /-- Second point on `b` distinct from `a`. -/
  p₂ : P
  /-- `p₁ ≠ p₂`. -/
  hp₁₂ : p₁ ≠ p₂
  /-- `p₁ ≠ a`. -/
  hp₁a : p₁ ≠ a
  /-- `p₂ ≠ a`. -/
  hp₂a : p₂ ≠ a
  /-- `p₁ ∈ b`. -/
  hp₁b : p₁ ∈ b
  /-- `p₂ ∈ b`. -/
  hp₂b : p₂ ∈ b
  /-- Points on `b` are `{a, p₁, p₂}`. -/
  hp_eq : (Finset.univ.filter fun p : P ↦ p ∈ b) = {a, p₁, p₂}
  /-- First point on `l₁` distinct from `a`. -/
  q₁₁ : P
  /-- Second point on `l₁` distinct from `a`. -/
  q₁₂ : P
  /-- `q₁₁ ≠ q₁₂`. -/
  hq₁ : q₁₁ ≠ q₁₂
  /-- `q₁₁ ≠ a`. -/
  hq₁₁a : q₁₁ ≠ a
  /-- `q₁₂ ≠ a`. -/
  hq₁₂a : q₁₂ ≠ a
  /-- `q₁₁ ∈ l₁`. -/
  hq₁₁l : q₁₁ ∈ l₁
  /-- `q₁₂ ∈ l₁`. -/
  hq₁₂l : q₁₂ ∈ l₁
  /-- Points on `l₁` are `{a, q₁₁, q₁₂}`. -/
  hq₁_eq : (Finset.univ.filter fun p : P ↦ p ∈ l₁) = {a, q₁₁, q₁₂}
  /-- First point on `l₂` distinct from `a`. -/
  q₂₁ : P
  /-- Second point on `l₂` distinct from `a`. -/
  q₂₂ : P
  /-- `q₂₁ ≠ q₂₂`. -/
  hq₂ : q₂₁ ≠ q₂₂
  /-- `q₂₁ ≠ a`. -/
  hq₂₁a : q₂₁ ≠ a
  /-- `q₂₂ ≠ a`. -/
  hq₂₂a : q₂₂ ≠ a
  /-- `q₂₁ ∈ l₂`. -/
  hq₂₁l : q₂₁ ∈ l₂
  /-- `q₂₂ ∈ l₂`. -/
  hq₂₂l : q₂₂ ∈ l₂
  /-- Points on `l₂` are `{a, q₂₁, q₂₂}`. -/
  hq₂_eq : (Finset.univ.filter fun p : P ↦ p ∈ l₂) = {a, q₂₁, q₂₂}
  /-- First line through `p₁` distinct from `b`. -/
  m₁₁ : L
  /-- Second line through `p₁` distinct from `b`. -/
  m₁₂ : L
  /-- `m₁₁ ≠ m₁₂`. -/
  hm₁ : m₁₁ ≠ m₁₂
  /-- `m₁₁ ≠ b`. -/
  hm₁₁b : m₁₁ ≠ b
  /-- `m₁₂ ≠ b`. -/
  hm₁₂b : m₁₂ ≠ b
  /-- `p₁ ∈ m₁₁`. -/
  hp₁m₁₁ : p₁ ∈ m₁₁
  /-- `p₁ ∈ m₁₂`. -/
  hp₁m₁₂ : p₁ ∈ m₁₂
  /-- Lines through `p₁` are `{b, m₁₁, m₁₂}`. -/
  hm₁_eq : (Finset.univ.filter fun l : L ↦ p₁ ∈ l) = {b, m₁₁, m₁₂}
  /-- First line through `p₂` distinct from `b`. -/
  m₂₁ : L
  /-- Second line through `p₂` distinct from `b`. -/
  m₂₂ : L
  /-- `m₂₁ ≠ m₂₂`. -/
  hm₂ : m₂₁ ≠ m₂₂
  /-- `m₂₁ ≠ b`. -/
  hm₂₁b : m₂₁ ≠ b
  /-- `m₂₂ ≠ b`. -/
  hm₂₂b : m₂₂ ≠ b
  /-- `p₂ ∈ m₂₁`. -/
  hp₂m₂₁ : p₂ ∈ m₂₁
  /-- `p₂ ∈ m₂₂`. -/
  hp₂m₂₂ : p₂ ∈ m₂₂
  /-- Lines through `p₂` are `{b, m₂₁, m₂₂}`. -/
  hm₂_eq : (Finset.univ.filter fun l : L ↦ p₂ ∈ l) = {b, m₂₁, m₂₂}

/-- Constructs an `EdgeNbhd` around any incident flag `a ∈ b`. -/
lemma exists_edgeNbhd {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.IsSymmetricConfig P L 3] (a : P) (b : L) (hab : a ∈ b) :
    Nonempty (EdgeNbhd P L a b hab) := by
  have hlc : ∀ p : P, (Finset.univ.filter fun l : L ↦ p ∈ l).card = 3 := fun p ↦ by
    simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p
  have hpc : ∀ l : L, (Finset.univ.filter fun p : P ↦ p ∈ l).card = 3 := fun l ↦ by
    simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l
  obtain ⟨l₁, l₂, hl₁₂, hl₁b, hl₂b, hal₁', hal₂', hl_eq⟩ := exists_two_other_of_card_three
    (hlc a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  have hal₁ : a ∈ l₁ := (Finset.mem_filter.mp hal₁').2
  have hal₂ : a ∈ l₂ := (Finset.mem_filter.mp hal₂').2
  obtain ⟨p₁, p₂, hp₁₂, hp₁a, hp₂a, hp₁b', hp₂b', hp_eq⟩ := exists_two_other_of_card_three
    (hpc b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  have hp₁b : p₁ ∈ b := (Finset.mem_filter.mp hp₁b').2
  have hp₂b : p₂ ∈ b := (Finset.mem_filter.mp hp₂b').2
  obtain ⟨q₁₁, q₁₂, hq₁, hq₁₁a, hq₁₂a, hq₁₁l', hq₁₂l', hq₁_eq⟩ := exists_two_other_of_card_three
    (hpc l₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal₁⟩)
  obtain ⟨q₂₁, q₂₂, hq₂, hq₂₁a, hq₂₂a, hq₂₁l', hq₂₂l', hq₂_eq⟩ := exists_two_other_of_card_three
    (hpc l₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal₂⟩)
  obtain ⟨m₁₁, m₁₂, hm₁, hm₁₁b, hm₁₂b, hp₁m₁₁', hp₁m₁₂', hm₁_eq⟩ :=
    exists_two_other_of_card_three (hlc p₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁b⟩)
  obtain ⟨m₂₁, m₂₂, hm₂, hm₂₁b, hm₂₂b, hp₂m₂₁', hp₂m₂₂', hm₂_eq⟩ :=
    exists_two_other_of_card_three (hlc p₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂b⟩)
  exact ⟨⟨l₁, l₂, hl₁₂, hl₁b, hl₂b, hal₁, hal₂, hl_eq,
    p₁, p₂, hp₁₂, hp₁a, hp₂a, hp₁b, hp₂b, hp_eq,
    q₁₁, q₁₂, hq₁, hq₁₁a, hq₁₂a, (Finset.mem_filter.mp hq₁₁l').2,
    (Finset.mem_filter.mp hq₁₂l').2, hq₁_eq,
    q₂₁, q₂₂, hq₂, hq₂₁a, hq₂₂a, (Finset.mem_filter.mp hq₂₁l').2,
    (Finset.mem_filter.mp hq₂₂l').2, hq₂_eq,
    m₁₁, m₁₂, hm₁, hm₁₁b, hm₁₂b, (Finset.mem_filter.mp hp₁m₁₁').2,
    (Finset.mem_filter.mp hp₁m₁₂').2, hm₁_eq,
    m₂₁, m₂₂, hm₂, hm₂₁b, hm₂₂b, (Finset.mem_filter.mp hp₂m₂₁').2,
    (Finset.mem_filter.mp hp₂m₂₂').2, hm₂_eq⟩⟩

namespace EdgeNbhd

/-- The four points at distance `3` from `b` on the lines through `a` other than `b`. -/
@[expose] def A₂ {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    {a : P} {b : L} {hab : a ∈ b}
    (N : EdgeNbhd P L a b hab) : Finset P := {N.q₁₁, N.q₁₂, N.q₂₁, N.q₂₂}

/-- The four lines at distance `3` from `a` through the points on `b` other than `a`. -/
@[expose] def B₂ {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    {a : P} {b : L} {hab : a ∈ b}
    (N : EdgeNbhd P L a b hab) : Finset L := {N.m₁₁, N.m₁₂, N.m₂₁, N.m₂₂}

private def pts {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [DecidableEq P]
    [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {a : P} {b : L} {hab : a ∈ b}
    (N : EdgeNbhd P L a b hab) : Finset P := {a, N.p₁, N.p₂, N.q₁₁, N.q₁₂, N.q₂₁, N.q₂₂}

private def lns {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [DecidableEq P]
    [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {a : P} {b : L} {hab : a ∈ b}
    (N : EdgeNbhd P L a b hab) : Finset L := {b, N.l₁, N.l₂, N.m₁₁, N.m₁₂, N.m₂₁, N.m₂₂}

private def verts {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [DecidableEq P]
    [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {a : P} {b : L} {hab : a ∈ b}
    (N : EdgeNbhd P L a b hab) : Finset (P ⊕ L) :=
  N.pts.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ N.lns.map ⟨Sum.inr, Sum.inr_injective⟩

private lemma ne_pt_of_lines {P L : Type*} [Membership P L] [Configuration.PartialLinear P L]
    {a x y : P} {l l' : L} (hll' : l ≠ l') (hxa : x ≠ a) (hal : a ∈ l) (hal' : a ∈ l')
    (hxl : x ∈ l) (hyl' : y ∈ l') : x ≠ y := by
  intro h; subst h; exact hll' (Configuration.PartialLinear.eq_of_ne_point hxa hxl hal hyl' hal')

private lemma ne_ln_of_pts {P L : Type*} [Membership P L] [Configuration.PartialLinear P L]
    {p p' : P} {b l m : L} (hpp' : p ≠ p') (hlb : l ≠ b) (hpb : p ∈ b) (hp'b : p' ∈ b)
    (hpl : p ∈ l) (hp'm : p' ∈ m) : l ≠ m := by
  intro h; subst h; exact hpp' (Configuration.PartialLinear.eq_of_ne_line hlb hpl hp'm hpb hp'b)

section Distinctness

variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
  [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
  [Configuration.PartialLinear P L] {a : P} {b : L} {hab : a ∈ b} (N : EdgeNbhd P L a b hab)

/-- `N.q₁₁ ≠ N.q₂₁`. -/
lemma q₁₁_ne_q₂₁ : N.q₁₁ ≠ N.q₂₁ := ne_pt_of_lines N.hl₁₂ N.hq₁₁a N.hal₁ N.hal₂ N.hq₁₁l N.hq₂₁l
/-- `N.q₁₁ ≠ N.q₂₂`. -/
lemma q₁₁_ne_q₂₂ : N.q₁₁ ≠ N.q₂₂ := ne_pt_of_lines N.hl₁₂ N.hq₁₁a N.hal₁ N.hal₂ N.hq₁₁l N.hq₂₂l
/-- `N.q₁₂ ≠ N.q₂₁`. -/
lemma q₁₂_ne_q₂₁ : N.q₁₂ ≠ N.q₂₁ := ne_pt_of_lines N.hl₁₂ N.hq₁₂a N.hal₁ N.hal₂ N.hq₁₂l N.hq₂₁l
/-- `N.q₁₂ ≠ N.q₂₂`. -/
lemma q₁₂_ne_q₂₂ : N.q₁₂ ≠ N.q₂₂ := ne_pt_of_lines N.hl₁₂ N.hq₁₂a N.hal₁ N.hal₂ N.hq₁₂l N.hq₂₂l
/-- `N.q₁₁ ≠ N.p₁`. -/
lemma q₁₁_ne_p₁ : N.q₁₁ ≠ N.p₁ := ne_pt_of_lines N.hl₁b N.hq₁₁a N.hal₁ hab N.hq₁₁l N.hp₁b
/-- `N.q₁₁ ≠ N.p₂`. -/
lemma q₁₁_ne_p₂ : N.q₁₁ ≠ N.p₂ := ne_pt_of_lines N.hl₁b N.hq₁₁a N.hal₁ hab N.hq₁₁l N.hp₂b
/-- `N.q₁₂ ≠ N.p₁`. -/
lemma q₁₂_ne_p₁ : N.q₁₂ ≠ N.p₁ := ne_pt_of_lines N.hl₁b N.hq₁₂a N.hal₁ hab N.hq₁₂l N.hp₁b
/-- `N.q₁₂ ≠ N.p₂`. -/
lemma q₁₂_ne_p₂ : N.q₁₂ ≠ N.p₂ := ne_pt_of_lines N.hl₁b N.hq₁₂a N.hal₁ hab N.hq₁₂l N.hp₂b
/-- `N.q₂₁ ≠ N.p₁`. -/
lemma q₂₁_ne_p₁ : N.q₂₁ ≠ N.p₁ := ne_pt_of_lines N.hl₂b N.hq₂₁a N.hal₂ hab N.hq₂₁l N.hp₁b
/-- `N.q₂₁ ≠ N.p₂`. -/
lemma q₂₁_ne_p₂ : N.q₂₁ ≠ N.p₂ := ne_pt_of_lines N.hl₂b N.hq₂₁a N.hal₂ hab N.hq₂₁l N.hp₂b
/-- `N.q₂₂ ≠ N.p₁`. -/
lemma q₂₂_ne_p₁ : N.q₂₂ ≠ N.p₁ := ne_pt_of_lines N.hl₂b N.hq₂₂a N.hal₂ hab N.hq₂₂l N.hp₁b
/-- `N.q₂₂ ≠ N.p₂`. -/
lemma q₂₂_ne_p₂ : N.q₂₂ ≠ N.p₂ := ne_pt_of_lines N.hl₂b N.hq₂₂a N.hal₂ hab N.hq₂₂l N.hp₂b

/-- `N.m₁₁ ≠ N.m₂₁`. -/
lemma m₁₁_ne_m₂₁ : N.m₁₁ ≠ N.m₂₁ := ne_ln_of_pts N.hp₁₂ N.hm₁₁b N.hp₁b N.hp₂b N.hp₁m₁₁ N.hp₂m₂₁
/-- `N.m₁₁ ≠ N.m₂₂`. -/
lemma m₁₁_ne_m₂₂ : N.m₁₁ ≠ N.m₂₂ := ne_ln_of_pts N.hp₁₂ N.hm₁₁b N.hp₁b N.hp₂b N.hp₁m₁₁ N.hp₂m₂₂
/-- `N.m₁₂ ≠ N.m₂₁`. -/
lemma m₁₂_ne_m₂₁ : N.m₁₂ ≠ N.m₂₁ := ne_ln_of_pts N.hp₁₂ N.hm₁₂b N.hp₁b N.hp₂b N.hp₁m₁₂ N.hp₂m₂₁
/-- `N.m₁₂ ≠ N.m₂₂`. -/
lemma m₁₂_ne_m₂₂ : N.m₁₂ ≠ N.m₂₂ := ne_ln_of_pts N.hp₁₂ N.hm₁₂b N.hp₁b N.hp₂b N.hp₁m₁₂ N.hp₂m₂₂
/-- `N.m₁₁ ≠ N.l₁`. -/
lemma m₁₁_ne_l₁ : N.m₁₁ ≠ N.l₁ := ne_ln_of_pts N.hp₁a N.hm₁₁b N.hp₁b hab N.hp₁m₁₁ N.hal₁
/-- `N.m₁₁ ≠ N.l₂`. -/
lemma m₁₁_ne_l₂ : N.m₁₁ ≠ N.l₂ := ne_ln_of_pts N.hp₁a N.hm₁₁b N.hp₁b hab N.hp₁m₁₁ N.hal₂
/-- `N.m₁₂ ≠ N.l₁`. -/
lemma m₁₂_ne_l₁ : N.m₁₂ ≠ N.l₁ := ne_ln_of_pts N.hp₁a N.hm₁₂b N.hp₁b hab N.hp₁m₁₂ N.hal₁
/-- `N.m₁₂ ≠ N.l₂`. -/
lemma m₁₂_ne_l₂ : N.m₁₂ ≠ N.l₂ := ne_ln_of_pts N.hp₁a N.hm₁₂b N.hp₁b hab N.hp₁m₁₂ N.hal₂
/-- `N.m₂₁ ≠ N.l₁`. -/
lemma m₂₁_ne_l₁ : N.m₂₁ ≠ N.l₁ := ne_ln_of_pts N.hp₂a N.hm₂₁b N.hp₂b hab N.hp₂m₂₁ N.hal₁
/-- `N.m₂₁ ≠ N.l₂`. -/
lemma m₂₁_ne_l₂ : N.m₂₁ ≠ N.l₂ := ne_ln_of_pts N.hp₂a N.hm₂₁b N.hp₂b hab N.hp₂m₂₁ N.hal₂
/-- `N.m₂₂ ≠ N.l₁`. -/
lemma m₂₂_ne_l₁ : N.m₂₂ ≠ N.l₁ := ne_ln_of_pts N.hp₂a N.hm₂₂b N.hp₂b hab N.hp₂m₂₂ N.hal₁
/-- `N.m₂₂ ≠ N.l₂`. -/
lemma m₂₂_ne_l₂ : N.m₂₂ ≠ N.l₂ := ne_ln_of_pts N.hp₂a N.hm₂₂b N.hp₂b hab N.hp₂m₂₂ N.hal₂

/-- `N.p₁ ∉ N.A₂`. -/
lemma p₁_notMem_A₂ : N.p₁ ∉ N.A₂ := by
  simp [A₂, N.q₁₁_ne_p₁.symm, N.q₁₂_ne_p₁.symm, N.q₂₁_ne_p₁.symm, N.q₂₂_ne_p₁.symm]
/-- `N.p₂ ∉ N.A₂`. -/
lemma p₂_notMem_A₂ : N.p₂ ∉ N.A₂ := by
  simp [A₂, N.q₁₁_ne_p₂.symm, N.q₁₂_ne_p₂.symm, N.q₂₁_ne_p₂.symm, N.q₂₂_ne_p₂.symm]
/-- `N.l₁ ∉ N.B₂`. -/
lemma l₁_notMem_B₂ : N.l₁ ∉ N.B₂ := by
  simp [B₂, N.m₁₁_ne_l₁.symm, N.m₁₂_ne_l₁.symm, N.m₂₁_ne_l₁.symm, N.m₂₂_ne_l₁.symm]
/-- `N.l₂ ∉ N.B₂`. -/
lemma l₂_notMem_B₂ : N.l₂ ∉ N.B₂ := by
  simp [B₂, N.m₁₁_ne_l₂.symm, N.m₁₂_ne_l₂.symm, N.m₂₁_ne_l₂.symm, N.m₂₂_ne_l₂.symm]

/-- `N.A₂` has cardinality `4`. -/
lemma card_A₂ : N.A₂.card = 4 := by
  rw [A₂, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair N.hq₂]
  · simp [N.q₁₂_ne_q₂₁, N.q₁₂_ne_q₂₂]
  · simp [N.hq₁, N.q₁₁_ne_q₂₁, N.q₁₁_ne_q₂₂]

/-- `N.B₂` has cardinality `4`. -/
lemma card_B₂ : N.B₂.card = 4 := by
  rw [B₂, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair N.hm₂]
  · simp [N.m₁₂_ne_m₂₁, N.m₁₂_ne_m₂₂]
  · simp [N.hm₁, N.m₁₁_ne_m₂₁, N.m₁₁_ne_m₂₂]

end Distinctness

section MembershipFacts

variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
  [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
  {a : P} {b : L} {hab : a ∈ b} (N : EdgeNbhd P L a b hab)

/-- `a ∉ N.A₂`. -/
lemma a_notMem_A₂ : a ∉ N.A₂ := by
  simp [A₂, N.hq₁₁a.symm, N.hq₁₂a.symm, N.hq₂₁a.symm, N.hq₂₂a.symm]

/-- `b ∉ N.B₂`. -/
lemma b_notMem_B₂ : b ∉ N.B₂ := by
  simp [B₂, N.hm₁₁b.symm, N.hm₁₂b.symm, N.hm₂₁b.symm, N.hm₂₂b.symm]

/-- Membership characterization of `EdgeNbhd.A₂`. -/
@[simp, grind =] lemma mem_A₂_iff {x : P} :
    x ∈ N.A₂ ↔ x = N.q₁₁ ∨ x = N.q₁₂ ∨ x = N.q₂₁ ∨ x = N.q₂₂ := by
  simp [A₂]

/-- Membership characterization of `EdgeNbhd.B₂`. -/
@[simp, grind =] lemma mem_B₂_iff {x : L} :
    x ∈ N.B₂ ↔ x = N.m₁₁ ∨ x = N.m₁₂ ∨ x = N.m₂₁ ∨ x = N.m₂₂ := by
  simp [B₂]

private lemma mem_pts_of_mem_lns {l : L} (hl : l ∈ N.lns) {q : P} (hq : q ∈ l)
    (hB₂ : l ∈ N.B₂ → q ∈ N.pts) : q ∈ N.pts := by
  simp only [lns, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | h
  · have hmem : q ∈ ({a, N.p₁, N.p₂} : Finset P) := by
      rw [← N.hp_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
    simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto
  · have hmem : q ∈ ({a, N.q₁₁, N.q₁₂} : Finset P) := by
      rw [← N.hq₁_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
    simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto
  · have hmem : q ∈ ({a, N.q₂₁, N.q₂₂} : Finset P) := by
      rw [← N.hq₂_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
    simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto
  · exact hB₂ (by simp only [B₂, Finset.mem_insert, Finset.mem_singleton]; exact h)

private lemma mem_lns_of_mem_pts {q : P} (hq : q ∈ N.pts) {l : L} (hl : q ∈ l)
    (hA₂ : q ∈ N.A₂ → l ∈ N.lns) : l ∈ N.lns := by
  simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | h
  · have hmem : l ∈ ({b, N.l₁, N.l₂} : Finset L) := by
      rw [← N.hl_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    simp only [lns, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto
  · have hmem : l ∈ ({b, N.m₁₁, N.m₁₂} : Finset L) := by
      rw [← N.hm₁_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    simp only [lns, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto
  · have hmem : l ∈ ({b, N.m₂₁, N.m₂₂} : Finset L) := by
      rw [← N.hm₂_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    simp only [lns, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto
  · exact hA₂ (by simp only [A₂, Finset.mem_insert, Finset.mem_singleton]; exact h)

end MembershipFacts

section CountingAndBounds

variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
  [DecidableEq P] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
  [Configuration.PartialLinear P L] {a : P} {b : L} {hab : a ∈ b} (N : EdgeNbhd P L a b hab)

private lemma card_pts : N.pts.card = 7 := by
  rw [pts, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem]
  · exact congrArg (· + 3) N.card_A₂
  · exact N.p₂_notMem_A₂
  · rw [Finset.mem_insert, not_or]; exact ⟨N.hp₁₂, N.p₁_notMem_A₂⟩
  · rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
    exact ⟨N.hp₁a.symm, N.hp₂a.symm, N.a_notMem_A₂⟩

private lemma card_lns : N.lns.card = 7 := by
  rw [lns, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem]
  · exact congrArg (· + 3) N.card_B₂
  · exact N.l₂_notMem_B₂
  · rw [Finset.mem_insert, not_or]; exact ⟨N.hl₁₂, N.l₁_notMem_B₂⟩
  · rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
    exact ⟨N.hl₁b.symm, N.hl₂b.symm, N.b_notMem_B₂⟩

private lemma card_verts : N.verts.card = 14 := by
  rw [verts, Finset.card_union_of_disjoint]
  · rw [Finset.card_map, Finset.card_map, N.card_pts, N.card_lns]
  · rw [Finset.disjoint_left]
    intro _ hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2
    exact Sum.inr_ne_inl h

private lemma mem_A₂_line {q : P} (hq : q ∈ N.A₂) :
    let l := if q = N.q₁₁ ∨ q = N.q₁₂ then N.l₁ else N.l₂
    l ∈ ({N.l₁, N.l₂} : Finset L) ∧ a ∈ l ∧ l ≠ b ∧ q ∈ l ∧ l ∉ N.B₂ := by
  simp only [A₂, Finset.mem_insert, Finset.mem_singleton] at hq
  split_ifs with h
  · refine ⟨Finset.mem_insert_self _ _, N.hal₁, N.hl₁b, ?_, N.l₁_notMem_B₂⟩
    rcases h with rfl | rfl <;> [exact N.hq₁₁l; exact N.hq₁₂l]
  · refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), N.hal₂, N.hl₂b, ?_,
      N.l₂_notMem_B₂⟩
    rcases hq with rfl | rfl | rfl | rfl
    · exact absurd (Or.inl rfl) h
    · exact absurd (Or.inr rfl) h
    · exact N.hq₂₁l
    · exact N.hq₂₂l

private lemma mem_B₂_pt {m : L} (hm : m ∈ N.B₂) :
    let p := if m = N.m₁₁ ∨ m = N.m₁₂ then N.p₁ else N.p₂
    p ∈ ({N.p₁, N.p₂} : Finset P) ∧ p ∈ b ∧ p ≠ a ∧ p ∈ m ∧ p ∉ N.A₂ := by
  simp only [B₂, Finset.mem_insert, Finset.mem_singleton] at hm
  split_ifs with h
  · refine ⟨Finset.mem_insert_self _ _, N.hp₁b, N.hp₁a, ?_, N.p₁_notMem_A₂⟩
    rcases h with rfl | rfl <;> [exact N.hp₁m₁₁; exact N.hp₁m₁₂]
  · refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), N.hp₂b, N.hp₂a, ?_,
      N.p₂_notMem_A₂⟩
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd (Or.inl rfl) h
    · exact absurd (Or.inr rfl) h
    · exact N.hp₂m₂₁
    · exact N.hp₂m₂₂

private lemma edgeSixCycleCount_eq_card_pairs :
    edgeSixCycleCount P L s(Sum.inl a, Sum.inr b) =
      ((N.A₂ ×ˢ N.B₂).filter fun qm : P × L ↦ qm.1 ∈ qm.2).card := by
  rw [edgeSixCycleCount_eq_card_filter]
  refine (Finset.card_bij (fun qm hqm ↦ by
    rw [Finset.mem_filter, Finset.mem_product] at hqm
    let l := if qm.1 = N.q₁₁ ∨ qm.1 = N.q₁₂ then N.l₁ else N.l₂
    let p := if qm.2 = N.m₁₁ ∨ qm.2 = N.m₁₂ then N.p₁ else N.p₂
    have hl := N.mem_A₂_line hqm.1.1
    have hp := N.mem_B₂_pt hqm.1.2
    exact ⟨sixCycleSet a p qm.1 b qm.2 l, (isLeviSixCycleEdges_iff P L).mpr
      (sixCycleSet_isSimpleSixCycleEdges hp.2.2.1.symm
        (fun heq ↦ N.a_notMem_A₂ (heq.symm ▸ hqm.1.1))
        (fun heq ↦ hp.2.2.2.2 (by change p ∈ N.A₂; rw [heq]; exact hqm.1.1))
        (fun heq ↦ N.b_notMem_B₂ (heq.symm ▸ hqm.1.2))
        hl.2.2.1.symm
        (fun heq ↦ hl.2.2.2.2 (by change l ∈ N.B₂; rw [← heq]; exact hqm.1.2))
        hab hp.2.1 hp.2.2.2.1 hqm.2 hl.2.2.2.1 hl.2.1)⟩) ?_ ?_ ?_).symm
  · intro _ _
    exact Finset.mem_filter.mpr ⟨mem_leviSixCycleFinset P L _, by simp⟩
  · rintro ⟨q₁, m₁⟩ h₁ ⟨q₂, m₂⟩ h₂ heq
    rw [Finset.mem_filter, Finset.mem_product] at h₁ h₂
    have hset := congrArg Subtype.val heq
    dsimp only at hset h₁ h₂
    have hmem1 : s(Sum.inl q₁, Sum.inr m₁) ∈
        sixCycleSet a (if m₂ = N.m₁₁ ∨ m₂ = N.m₁₂ then N.p₁ else N.p₂) q₂ b m₂
          (if q₂ = N.q₁₁ ∨ q₂ = N.q₁₂ then N.l₁ else N.l₂) := by
      rw [← hset]; simp
    simp only [mem_sixCycleSet, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false, false_or, or_false] at hmem1
    rcases hmem1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact absurd h₁.1.1 N.a_notMem_A₂
    · exact absurd h₁.1.2 N.b_notMem_B₂
    · exact absurd h₁.1.1 (by split_ifs <;> [exact N.p₁_notMem_A₂; exact N.p₂_notMem_A₂])
    · rfl
    · exact absurd h₁.1.2 (by split_ifs <;> [exact N.l₁_notMem_B₂; exact N.l₂_notMem_B₂])
    · exact absurd h₁.1.1 N.a_notMem_A₂
  · intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨p, q, l, m, _, haq, _, _, hbm, _, _, hpb, hpm, hqm, hql, hal, hCeq⟩ :=
      exists_sixCycleSet_of_mem hC.2
    have hp_mem : p ∈ ({N.p₁, N.p₂} : Finset P) := by
      have hp' : p ∈ ({a, N.p₁, N.p₂} : Finset P) := by
        rw [← N.hp_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢; tauto
    have hl_mem : l ∈ ({N.l₁, N.l₂} : Finset L) := by
      have hl' : l ∈ ({b, N.l₁, N.l₂} : Finset L) := by
        rw [← N.hl_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl' ⊢; tauto
    have hqA₂ : q ∈ N.A₂ := by
      rcases Finset.mem_insert.mp hl_mem with rfl | hl'
      · have hq' : q ∈ ({a, N.q₁₁, N.q₁₂} : Finset P) := by
          rw [← N.hq₁_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hql⟩
        simp only [A₂, Finset.mem_insert, Finset.mem_singleton] at hq' ⊢; tauto
      · rw [Finset.mem_singleton.mp hl'] at hql
        have hq' : q ∈ ({a, N.q₂₁, N.q₂₂} : Finset P) := by
          rw [← N.hq₂_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hql⟩
        simp only [A₂, Finset.mem_insert, Finset.mem_singleton] at hq' ⊢; tauto
    have hmB₂ : m ∈ N.B₂ := by
      rcases Finset.mem_insert.mp hp_mem with rfl | hp'
      · have hm' : m ∈ ({b, N.m₁₁, N.m₁₂} : Finset L) := by
          rw [← N.hm₁_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm⟩
        simp only [B₂, Finset.mem_insert, Finset.mem_singleton] at hm' ⊢; tauto
      · rw [Finset.mem_singleton.mp hp'] at hpm
        have hm' : m ∈ ({b, N.m₂₁, N.m₂₂} : Finset L) := by
          rw [← N.hm₂_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm⟩
        simp only [B₂, Finset.mem_insert, Finset.mem_singleton] at hm' ⊢; tauto
    refine ⟨(q, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqA₂, hmB₂⟩, hqm⟩, ?_⟩
    apply LeviSixCycle.ext; dsimp only
    have hleq : (if q = N.q₁₁ ∨ q = N.q₁₂ then N.l₁ else N.l₂) = l := by
      have hline := N.mem_A₂_line hqA₂
      exact Configuration.PartialLinear.eq_of_ne_point haq.symm hline.2.2.2.1 hline.2.1 hql hal
    have hpeq : (if m = N.m₁₁ ∨ m = N.m₁₂ then N.p₁ else N.p₂) = p := by
      have hpt := N.mem_B₂_pt hmB₂
      exact Configuration.PartialLinear.eq_of_ne_line hbm.symm hpt.2.2.2.1 hpm hpt.2.1 hpb
    rw [hleq, hpeq, hCeq]

/-- Expresses `edgeSixCycleCount P L s(Sum.inl a, Sum.inr b)` as the sum over `q ∈ N.A₂` of
the number of lines in `N.B₂` incident to `q`. -/
lemma edgeSixCycleCount_eq_sum_A₂ :
    edgeSixCycleCount P L s(Sum.inl a, Sum.inr b) =
      ∑ q ∈ N.A₂, (N.B₂.filter fun m : L ↦ q ∈ m).card := by
  rw [N.edgeSixCycleCount_eq_card_pairs, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.card_filter]

/-- Expresses `edgeSixCycleCount P L s(Sum.inl a, Sum.inr b)` as the sum over `m ∈ N.B₂` of
the number of points in `N.A₂` incident to `m`. -/
lemma edgeSixCycleCount_eq_sum_B₂ :
    edgeSixCycleCount P L s(Sum.inl a, Sum.inr b) =
      ∑ m ∈ N.B₂, (N.A₂.filter fun q : P ↦ q ∈ m).card := by
  rw [N.edgeSixCycleCount_eq_sum_A₂]
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

section RegularBounds

variable [Configuration.IsSymmetricConfig P L 3]

/-- Each point in `N.A₂` is incident to at most `2` lines in `N.B₂`. -/
lemma card_B₂_filter_le_two {q : P} (hq : q ∈ N.A₂) :
    (N.B₂.filter fun m : L ↦ q ∈ m).card ≤ 2 := by
  let l := if q = N.q₁₁ ∨ q = N.q₁₂ then N.l₁ else N.l₂
  have hl := N.mem_A₂_line hq
  have hsub : (N.B₂.filter fun m : L ↦ q ∈ m) ⊆
      (Finset.univ.filter fun m : L ↦ q ∈ m).erase l := fun m hm ↦ by
    rw [Finset.mem_filter] at hm
    exact Finset.mem_erase.mpr ⟨fun heq ↦ by rw [heq] at hm; exact hl.2.2.2.2 hm.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩⟩
  have hcard3 : (Finset.univ.filter fun m : L ↦ q ∈ m).card = 3 := by
    simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) q
  have hmeml : l ∈ Finset.univ.filter fun m : L ↦ q ∈ m :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.2.2.2.1⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmeml, hcard3] at hle
  exact hle

/-- Each line in `N.B₂` is incident to at most `2` points in `N.A₂`. -/
lemma card_A₂_filter_le_two {m : L} (hm : m ∈ N.B₂) :
    (N.A₂.filter fun q : P ↦ q ∈ m).card ≤ 2 := by
  let p := if m = N.m₁₁ ∨ m = N.m₁₂ then N.p₁ else N.p₂
  have hp := N.mem_B₂_pt hm
  have hsub : (N.A₂.filter fun q : P ↦ q ∈ m) ⊆
      (Finset.univ.filter fun q : P ↦ q ∈ m).erase p := fun q hq ↦ by
    rw [Finset.mem_filter] at hq
    exact Finset.mem_erase.mpr ⟨fun heq ↦ by rw [heq] at hq; exact hp.2.2.2.2 hq.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩⟩
  have hcard3 : (Finset.univ.filter fun q : P ↦ q ∈ m).card = 3 := by
    simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) m
  have hmemp : p ∈ Finset.univ.filter fun q : P ↦ q ∈ m :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.2.1⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmemp, hcard3] at hle
  exact hle

private lemma mem_lns_of_card_B₂_filter_eq_two {q : P} (hq : q ∈ N.A₂)
    (hcard : (N.B₂.filter fun m : L ↦ q ∈ m).card = 2) {m : L} (hqm : q ∈ m) :
    m ∈ N.lns := by
  let l := if q = N.q₁₁ ∨ q = N.q₁₂ then N.l₁ else N.l₂
  have hl := N.mem_A₂_line hq
  have hcard3 : (Finset.univ.filter fun m' : L ↦ q ∈ m').card = 3 := by
    simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) q
  have hmeml : l ∈ Finset.univ.filter fun m' : L ↦ q ∈ m' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.2.2.2.1⟩
  have heq : (N.B₂.filter fun m' : L ↦ q ∈ m') =
      (Finset.univ.filter fun m' : L ↦ q ∈ m').erase l := by
    refine Finset.eq_of_subset_of_card_le (fun m' hm' ↦ ?_) ?_
    · rw [Finset.mem_filter] at hm'
      exact Finset.mem_erase.mpr ⟨fun he ↦ by rw [he] at hm'; exact hl.2.2.2.2 hm'.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.2⟩⟩
    · rw [Finset.card_erase_of_mem hmeml, hcard3, hcard]
  by_cases hml : m = l
  · subst hml
    simp only [lns, Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_insert.mp hl.1 with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp h2)))
  · have hm_er : m ∈ N.B₂.filter fun m' : L ↦ q ∈ m' := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hml, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqm⟩⟩
    rw [Finset.mem_filter] at hm_er
    simp only [B₂, lns, Finset.mem_insert, Finset.mem_singleton] at hm_er ⊢; tauto

private lemma mem_pts_of_card_A₂_filter_eq_two {m : L} (hm : m ∈ N.B₂)
    (hcard : (N.A₂.filter fun q : P ↦ q ∈ m).card = 2) {q : P} (hqm : q ∈ m) :
    q ∈ N.pts := by
  let p := if m = N.m₁₁ ∨ m = N.m₁₂ then N.p₁ else N.p₂
  have hp := N.mem_B₂_pt hm
  have hcard3 : (Finset.univ.filter fun q' : P ↦ q' ∈ m).card = 3 := by
    simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) m
  have hmemp : p ∈ Finset.univ.filter fun q' : P ↦ q' ∈ m :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.2.1⟩
  have heq : (N.A₂.filter fun q' : P ↦ q' ∈ m) =
      (Finset.univ.filter fun q' : P ↦ q' ∈ m).erase p := by
    refine Finset.eq_of_subset_of_card_le (fun q' hq' ↦ ?_) ?_
    · rw [Finset.mem_filter] at hq'
      exact Finset.mem_erase.mpr ⟨fun he ↦ by rw [he] at hq'; exact hp.2.2.2.2 hq'.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'.2⟩⟩
    · rw [Finset.card_erase_of_mem hmemp, hcard3, hcard]
  by_cases hqp : q = p
  · subst hqp
    simp only [pts, Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_insert.mp hp.1 with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp h2)))
  · have hq_er : q ∈ N.A₂.filter fun q' : P ↦ q' ∈ m := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqm⟩⟩
    rw [Finset.mem_filter] at hq_er
    simp only [A₂, pts, Finset.mem_insert, Finset.mem_singleton] at hq_er ⊢; tauto

end RegularBounds

end CountingAndBounds

private lemma edgeSixCycleCount_le_eight_nbhd {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3]
    {a : P} {b : L} {hab : a ∈ b} (N : EdgeNbhd P L a b hab) :
    edgeSixCycleCount P L s(Sum.inl a, Sum.inr b) ≤ 8 := by
  rw [N.edgeSixCycleCount_eq_sum_A₂]
  calc (∑ q ∈ N.A₂, (N.B₂.filter fun m : L ↦ q ∈ m).card)
      ≤ ∑ _ ∈ N.A₂, 2 := Finset.sum_le_sum fun q hq ↦ N.card_B₂_filter_le_two hq
    _ = 8 := by rw [Finset.sum_const, N.card_A₂, smul_eq_mul]

private lemma card_points_le_seven_of_eq_eight {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] {a : P} {b : L} {hab : a ∈ b}
    (N : EdgeNbhd P L a b hab) (hconn : (Configuration.leviGraph P L).Connected)
    (heq : edgeSixCycleCount P L s(Sum.inl a, Sum.inr b) = 8) :
    Fintype.card P ≤ 7 := by
  have hA₂_eq : ∀ q ∈ N.A₂, (N.B₂.filter fun m : L ↦ q ∈ m).card = 2 := by
    by_contra hnot; push Not at hnot
    obtain ⟨q₀, hq₀, hne⟩ := hnot
    have hsum : (∑ q ∈ N.A₂, (N.B₂.filter fun m : L ↦ q ∈ m).card) < ∑ _ ∈ N.A₂, 2 :=
      Finset.sum_lt_sum (fun q hq ↦ N.card_B₂_filter_le_two hq)
        ⟨q₀, hq₀, lt_of_le_of_ne (N.card_B₂_filter_le_two hq₀) hne⟩
    rw [← N.edgeSixCycleCount_eq_sum_A₂, heq, Finset.sum_const, N.card_A₂, smul_eq_mul] at hsum
    omega
  have hB₂_eq : ∀ m ∈ N.B₂, (N.A₂.filter fun q : P ↦ q ∈ m).card = 2 := by
    by_contra hnot; push Not at hnot
    obtain ⟨m₀, hm₀, hne⟩ := hnot
    have hsum : (∑ m ∈ N.B₂, (N.A₂.filter fun q : P ↦ q ∈ m).card) < ∑ _ ∈ N.B₂, 2 :=
      Finset.sum_lt_sum (fun m hm ↦ N.card_A₂_filter_le_two hm)
        ⟨m₀, hm₀, lt_of_le_of_ne (N.card_A₂_filter_le_two hm₀) hne⟩
    rw [← N.edgeSixCycleCount_eq_sum_B₂, heq, Finset.sum_const, N.card_B₂, smul_eq_mul] at hsum
    omega
  have hadj_closed : ∀ u ∈ N.verts, ∀ v : P ⊕ L, (Configuration.leviGraph P L).Adj u v →
      v ∈ N.verts := by
    intro u hu v huv
    rcases u with p | l <;> rcases v with q | m
    · exact False.elim huv
    · have hp : p ∈ N.pts := by
        rcases Finset.mem_union.mp hu with h1 | h2
        · obtain ⟨p', hp', h⟩ := Finset.mem_map.mp h1
          exact Sum.inl.inj h ▸ hp'
        · obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; exact absurd h Sum.inr_ne_inl
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨m, N.mem_lns_of_mem_pts hp huv
        fun hqA₂ ↦ N.mem_lns_of_card_B₂_filter_eq_two hqA₂ (hA₂_eq p hqA₂) huv, rfl⟩)
    · have hl : l ∈ N.lns := by
        rcases Finset.mem_union.mp hu with h1 | h2
        · obtain ⟨_, _, h⟩ := Finset.mem_map.mp h1; exact absurd h Sum.inl_ne_inr
        · obtain ⟨l', hl', h⟩ := Finset.mem_map.mp h2
          exact Sum.inr.inj h ▸ hl'
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨q, N.mem_pts_of_mem_lns hl huv
        fun hmB₂ ↦ N.mem_pts_of_card_A₂_filter_eq_two hmB₂ (hB₂_eq l hmB₂) huv, rfl⟩)
    · exact False.elim huv
  have hwalk_closed : ∀ {u v : P ⊕ L}, (Configuration.leviGraph P L).Walk u v →
      u ∈ N.verts → v ∈ N.verts := fun w ↦ by
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hu ↦ ih (hadj_closed _ hu _ hadj)
  have huniv : (Finset.univ : Finset (P ⊕ L)) ⊆ N.verts := fun v _ ↦
    hwalk_closed (hconn.preconnected (Sum.inl a) v).some
      (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, Finset.mem_insert_self _ _, rfl⟩))
  have hle := Finset.card_le_card huniv
  rw [Finset.card_univ, Fintype.card_sum, N.card_verts,
    (Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
      (P := P) (L := L) (k := 3) (by decide)).symm] at hle
  omega

end EdgeNbhd

/-- For any pair `e` in `Sym2 (P ⊕ L)` of a finite partial linear `3`-symmetric configuration
`(P, L)`, at most `8` six-cycles contain `e`. -/
theorem edgeSixCycleCount_le_eight {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (e : Sym2 (P ⊕ L)) :
    edgeSixCycleCount P L e ≤ 8 := by
  classical
  refine Sym2.ind (fun u v ↦ ?_) e
  rcases u with a | b <;> rcases v with p | l
  · rw [edgeSixCycleCount_eq_zero_of_not_adj Configuration.not_leviGraph_adj_inl_inl]; omega
  · by_cases hab : a ∈ l
    · obtain ⟨N⟩ := exists_edgeNbhd a l hab; exact N.edgeSixCycleCount_le_eight_nbhd
    · rw [edgeSixCycleCount_eq_zero_of_not_adj (by simpa using hab)]; omega
  · rw [Sym2.eq_swap]
    by_cases hpb : p ∈ b
    · obtain ⟨N⟩ := exists_edgeNbhd p b hpb; exact N.edgeSixCycleCount_le_eight_nbhd
    · rw [edgeSixCycleCount_eq_zero_of_not_adj (by simpa using hpb)]; omega
  · rw [edgeSixCycleCount_eq_zero_of_not_adj Configuration.not_leviGraph_adj_inr_inr]; omega

/-- If an edge of a connected symmetric configuration `v_3` lies in `8` six-cycles of the Levi
graph, then `v = 7`. -/
theorem card_points_eq_seven_of_edgeSixCycleCount_eq_eight {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] (hConn : IsConnectedSymmetricConfig P L) {e : Sym2 (P ⊕ L)}
    (he : edgeSixCycleCount P L e = 8) :
    Fintype.card P = 7 := by
  classical
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have _ := hConn.nonempty_points
  have hle7 : Fintype.card P ≤ 7 := by
    refine Sym2.ind (fun u v (h : edgeSixCycleCount P L s(u, v) = 8) ↦ ?_) e he
    rcases u with a | b <;> rcases v with p | l
    · rw [edgeSixCycleCount_eq_zero_of_not_adj Configuration.not_leviGraph_adj_inl_inl] at h; omega
    · by_cases hab : a ∈ l
      · obtain ⟨N⟩ := exists_edgeNbhd a l hab
        exact N.card_points_le_seven_of_eq_eight hConn.connected_leviGraph h
      · rw [edgeSixCycleCount_eq_zero_of_not_adj (by simpa using hab)] at h; omega
    · rw [Sym2.eq_swap] at h
      by_cases hpb : p ∈ b
      · obtain ⟨N⟩ := exists_edgeNbhd p b hpb
        exact N.card_points_le_seven_of_eq_eight hConn.connected_leviGraph h
      · rw [edgeSixCycleCount_eq_zero_of_not_adj (by simpa using hpb)] at h; omega
    · rw [edgeSixCycleCount_eq_zero_of_not_adj Configuration.not_leviGraph_adj_inr_inr] at h; omega
  have hge7 : 7 ≤ Fintype.card P := (seven_le_card_points (P := P) (L := L)).1
  omega

/-- For any connected symmetric configuration `v_3` with `8 ≤ v`, every edge of the Levi graph
lies in at most `7` six-cycles. -/
theorem edgeSixCycleCount_le_seven {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (hConn : IsConnectedSymmetricConfig P L) (hv : 8 ≤ Fintype.card P)
    (e : Sym2 (P ⊕ L)) :
    edgeSixCycleCount P L e ≤ 7 := by
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have hle8 := edgeSixCycleCount_le_eight e
  have hne8 : edgeSixCycleCount P L e ≠ 8 := fun h8 ↦ by
    have h7 := card_points_eq_seven_of_edgeSixCycleCount_eq_eight hConn h8
    omega
  omega

end SixCycleEdgeNeighborhood

end Papers.arxiv_2108_06795

end
