module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin Vu, Sara Migliorini, Ahmed Eldawy,
   Alberto Belussi, "Spatial Data Generators", arXiv:2107.08297,
   https://arxiv.org/abs/2107.08297. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08297.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parcel Distribution: Recursive Binary Space Partitioning and Dithering (`arXiv:2107.08297`)

This module formalizes Section 2.6 and Algorithm 4 (`algo:parcel`, `main.tex:460-500`) from
Tin Vu, Sara Migliorini, Ahmed Eldawy, and Alberto Belussi, *Spatial Data Generators*
(`arXiv:2107.08297`, `main.tex`).

## Main definitions

* `Papers.arxiv_2107_08297.splitBox`: splits a `Box2D` along its longer axis by a ratio in
  `[0, 1]` (`main.tex:481-489`).
* `Papers.arxiv_2107_08297.parcelSplitStep`, `parcelTiling`: Loop 1 FIFO-queue binary space
  partitioning of `Box(0, 0, 1, 1)` into `card` boxes (`main.tex:478-492`).
* `Papers.arxiv_2107_08297.ditherBox`, `parcelDither`, `parcelGenerate`: Loop 2 independent
  dimension dithering and full Algorithm 4 (`main.tex:493-497`).
* `Papers.arxiv_2107_08297.IsUnitSquareTiling`: exact partition invariant (nonnegative
  dimensions, pairwise interior-disjointness, exact union `[0, 1]^2`, and unit total area).

## Main results

* `Papers.arxiv_2107_08297.parcelTiling_length` and `parcelGenerate_length`: Loop 1 executes
  `card - 1` iterations and produces exactly `card` boxes for `card ≥ 1` (`main.tex:469`).
* `Papers.arxiv_2107_08297.parcelTiling_isUnitSquareTiling`: for `card ≥ 1`, `r ∈ [0, 1/2]`,
  and draws in `[0, 1]`, Loop 1 yields an exact interior-disjoint tiling of `[0, 1]^2` with
  total area `1`.
* `Papers.arxiv_2107_08297.splitBox_half_area`: when `r = 1/2`, every split bisects the
  longer axis and divides box area equally (`main.tex:465`).
* `Papers.arxiv_2107_08297.parcelGenerate_subset_unitSquareSet`,
  `parcelGenerate_pairwise_disjoint`, `parcelGenerate_sum_area_bounds`,
  `parcelGenerate_dither_zero`: dithering containment, disjointness, area bounds
  `[(1 - d)^2, 1]`, and exact identity at `d = 0` (`main.tex:466, 471, 493-496`).
-/

public section

namespace Papers.arxiv_2107_08297

/-- Split a rectangle `b` along its longer axis (`b.w > b.h` splits width, otherwise height) at
fraction `ratio` (Algorithm 4, `main.tex:481-489`). -/
noncomputable def splitBox (b : Box2D) (ratio : ℝ) : Box2D × Box2D :=
  @ite (Box2D × Box2D) (b.h < b.w) (Classical.propDecidable _)
    (let splitSize := b.w * ratio
     (⟨b.x, b.y, splitSize, b.h⟩, ⟨b.x + splitSize, b.y, b.w - splitSize, b.h⟩))
    (let splitSize := b.h * ratio
     (⟨b.x, b.y, b.w, splitSize⟩, ⟨b.x, b.y + splitSize, b.w, b.h - splitSize⟩))

/-- Horizontal-split branch of `splitBox` when `b.h < b.w`. -/
theorem splitBox_of_gt {b : Box2D} {ratio : ℝ} (hgt : b.h < b.w) :
    splitBox b ratio =
      (⟨b.x, b.y, b.w * ratio, b.h⟩, ⟨b.x + b.w * ratio, b.y, b.w - b.w * ratio, b.h⟩) := by
  classical
  simp [splitBox, hgt]

/-- Vertical-split branch of `splitBox` when `b.w ≤ b.h`. -/
theorem splitBox_of_le {b : Box2D} {ratio : ℝ} (hle : b.w ≤ b.h) :
    splitBox b ratio =
      (⟨b.x, b.y, b.w, b.h * ratio⟩, ⟨b.x, b.y + b.h * ratio, b.w, b.h - b.h * ratio⟩) := by
  classical
  simp [splitBox, not_lt.mpr hle]

/-- Both halves of `splitBox` have nonnegative dimensions when `b` has nonnegative dimensions
and `ratio ∈ [0, 1]`. -/
theorem splitBox_nonnegDims {b : Box2D} {ratio : ℝ} (hb : b.NonnegDims)
    (hr0 : 0 ≤ ratio) (hr1 : ratio ≤ 1) :
    (splitBox b ratio).1.NonnegDims ∧ (splitBox b ratio).2.NonnegDims := by
  rw [Box2D.nonnegDims_iff] at hb
  by_cases hgt : b.h < b.w
  · rw [splitBox_of_gt hgt]
    simp only [Box2D.nonnegDims_iff]
    refine ⟨⟨mul_nonneg hb.1 hr0, hb.2⟩, ⟨?_, hb.2⟩⟩
    nlinarith
  · rw [splitBox_of_le (le_of_not_gt hgt)]
    simp only [Box2D.nonnegDims_iff]
    refine ⟨⟨hb.1, mul_nonneg hb.2 hr0⟩, ⟨hb.1, ?_⟩⟩
    nlinarith

/-- Both halves of `splitBox` have strictly positive dimensions when `b.PosDims` and
`ratio ∈ (0, 1)`. -/
theorem splitBox_posDims {b : Box2D} {ratio : ℝ} (hb : b.PosDims)
    (hr0 : 0 < ratio) (hr1 : ratio < 1) :
    (splitBox b ratio).1.PosDims ∧ (splitBox b ratio).2.PosDims := by
  rw [Box2D.posDims_iff] at hb
  by_cases hgt : b.h < b.w
  · rw [splitBox_of_gt hgt]
    simp only [Box2D.posDims_iff]
    refine ⟨⟨mul_pos hb.1 hr0, hb.2⟩, ⟨?_, hb.2⟩⟩
    nlinarith
  · rw [splitBox_of_le (le_of_not_gt hgt)]
    simp only [Box2D.posDims_iff]
    refine ⟨⟨hb.1, mul_pos hb.2 hr0⟩, ⟨hb.1, ?_⟩⟩
    nlinarith

/-- Exact area conservation for a single parcel split. -/
theorem splitBox_area_add (b : Box2D) (ratio : ℝ) :
    (splitBox b ratio).1.area + (splitBox b ratio).2.area = b.area := by
  by_cases hgt : b.h < b.w
  · rw [splitBox_of_gt hgt]
    simp only [Box2D.area_eq_mul]
    ring
  · rw [splitBox_of_le (le_of_not_gt hgt)]
    simp only [Box2D.area_eq_mul]
    ring

/-- Area bounds for the two children of `splitBox`: their areas are `ratio * b.area` and
`(1 - ratio) * b.area`. -/
theorem splitBox_areas (b : Box2D) (ratio : ℝ) :
    (splitBox b ratio).1.area = ratio * b.area ∧
      (splitBox b ratio).2.area = (1 - ratio) * b.area := by
  by_cases hgt : b.h < b.w
  · rw [splitBox_of_gt hgt]
    simp only [Box2D.area_eq_mul]
    constructor <;> ring
  · rw [splitBox_of_le (le_of_not_gt hgt)]
    simp only [Box2D.area_eq_mul]
    constructor <;> ring

/-- At `r = 1/2`, `U(1/2, 1 - 1/2) = 1/2`, so every parcel split bisects the box into two
equal-area halves (`main.tex:465`). -/
theorem splitBox_half_area (b : Box2D) (u : ℝ) :
    let ratio := uniformSample (1 / 2) (1 - 1 / 2) u
    (splitBox b ratio).1.area = b.area / 2 ∧ (splitBox b ratio).2.area = b.area / 2 := by
  have hrat : uniformSample (1 / 2) (1 - 1 / 2) u = 1 / 2 := by
    rw [uniformSample_apply]; ring
  dsimp only
  rw [hrat]
  have h := splitBox_areas b (1 / 2)
  constructor <;> linarith [h.1, h.2]

/-- The closed rectangles of the two split halves partition `b.toSet` exactly when
`b.NonnegDims` and `ratio ∈ [0, 1]`. -/
theorem splitBox_toSet_union {b : Box2D} {ratio : ℝ} (hb : b.NonnegDims)
    (hr0 : 0 ≤ ratio) (hr1 : ratio ≤ 1) :
    (splitBox b ratio).1.toSet ∪ (splitBox b ratio).2.toSet = b.toSet := by
  rw [Box2D.nonnegDims_iff] at hb
  by_cases hgt : b.h < b.w
  · rw [splitBox_of_gt hgt]
    ext p
    simp only [Set.mem_union, Box2D.mem_toSet_iff]
    have hs0 : 0 ≤ b.w * ratio := mul_nonneg hb.1 hr0
    have hs1 : b.w * ratio ≤ b.w := by nlinarith
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, by linarith, h3, h4⟩
      · exact ⟨by linarith, by linarith, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hp : p.1 ≤ b.x + b.w * ratio
      · exact Or.inl ⟨h1, hp, h3, h4⟩
      · exact Or.inr ⟨le_of_not_ge hp, by linarith, h3, h4⟩
  · rw [splitBox_of_le (le_of_not_gt hgt)]
    ext p
    simp only [Set.mem_union, Box2D.mem_toSet_iff]
    have hs0 : 0 ≤ b.h * ratio := mul_nonneg hb.2 hr0
    have hs1 : b.h * ratio ≤ b.h := by nlinarith
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, h2, h3, by linarith⟩
      · exact ⟨h1, h2, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hp : p.2 ≤ b.y + b.h * ratio
      · exact Or.inl ⟨h1, h2, h3, hp⟩
      · exact Or.inr ⟨h1, h2, le_of_not_ge hp, by linarith⟩

/-- The open interiors of both halves of `splitBox` lie inside `b.interiorSet`. -/
theorem splitBox_interiorSet_subset {b : Box2D} {ratio : ℝ} (hb : b.NonnegDims)
    (hr0 : 0 ≤ ratio) (hr1 : ratio ≤ 1) :
    (splitBox b ratio).1.interiorSet ⊆ b.interiorSet ∧
      (splitBox b ratio).2.interiorSet ⊆ b.interiorSet := by
  rw [Box2D.nonnegDims_iff] at hb
  by_cases hgt : b.h < b.w
  · rw [splitBox_of_gt hgt]
    have hs0 : 0 ≤ b.w * ratio := mul_nonneg hb.1 hr0
    have hs1 : b.w * ratio ≤ b.w := by nlinarith
    constructor <;> intro p hp <;> rw [Box2D.mem_interiorSet_iff] at hp ⊢
    · exact ⟨hp.1, by linarith, hp.2.2.1, hp.2.2.2⟩
    · exact ⟨by linarith, by linarith, hp.2.2.1, hp.2.2.2⟩
  · rw [splitBox_of_le (le_of_not_gt hgt)]
    have hs0 : 0 ≤ b.h * ratio := mul_nonneg hb.2 hr0
    have hs1 : b.h * ratio ≤ b.h := by nlinarith
    constructor <;> intro p hp <;> rw [Box2D.mem_interiorSet_iff] at hp ⊢
    · exact ⟨hp.1, hp.2.1, hp.2.2.1, by linarith⟩
    · exact ⟨hp.1, hp.2.1, by linarith, by linarith⟩

/-- The two halves of `splitBox` have disjoint open interiors. -/
theorem splitBox_interiorSet_disjoint (b : Box2D) (ratio : ℝ) :
    Disjoint (splitBox b ratio).1.interiorSet (splitBox b ratio).2.interiorSet := by
  rw [Set.disjoint_left]
  by_cases hgt : b.h < b.w
  · rw [splitBox_of_gt hgt]
    intro p h1 h2
    rw [Box2D.mem_interiorSet_iff] at h1 h2
    linarith
  · rw [splitBox_of_le (le_of_not_gt hgt)]
    intro p h1 h2
    rw [Box2D.mem_interiorSet_iff] at h1 h2
    linarith

/-- One FIFO-queue iteration of Loop 1 in Algorithm 4 (`algo:parcel`, `main.tex:480-491`):
dequeue the front box `b`, split it at `ratio`, and enqueue `(b₁, b₂)` at the back. -/
noncomputable def parcelSplitStep (q : List Box2D) (ratio : ℝ) : List Box2D :=
  match q with
  | [] => []
  | b :: rest =>
      let halves := splitBox b ratio
      rest ++ [halves.1, halves.2]

/-- Loop 1 of Algorithm 4 (`algo:parcel`, `main.tex:478-492`): perform `n` splits starting from
queue `q` using uniform draws `us`. -/
noncomputable def parcelTilingAux (r : ℝ) (us : ℕ → ℝ) : ℕ → List Box2D → List Box2D
  | 0, q => q
  | n + 1, q =>
      parcelSplitStep (parcelTilingAux r us n q) (uniformSample r (1 - r) (us n))

/-- Loop 1 of Algorithm 4 (`algo:parcel`, `main.tex:478-492`): starting from
`{Box(0, 0, 1, 1)}`, execute `card - 1` split iterations to tile `[0, 1]^2` into `card`
boxes. -/
noncomputable def parcelTiling (card : ℕ) (r : ℝ) (us : ℕ → ℝ) : List Box2D :=
  parcelTilingAux r us (card - 1) [Box2D.unitSquare]

/-- Loop 2 dithering of a single box: shrink width by `1 - U(0, d)` and height by `1 - U(0, d)`
(`main.tex:493-496`). -/
def ditherBox (d uW uH : ℝ) (b : Box2D) : Box2D :=
  ⟨b.x, b.y, b.w * (1 - uniformSample 0 d uW), b.h * (1 - uniformSample 0 d uH)⟩

/-- Loop 2 of Algorithm 4 (`algo:parcel`, `main.tex:493-496`): independently dither each box in
the parcel tiling. -/
def parcelDither (d : ℝ) (uW uH : ℕ → ℝ) (bs : List Box2D) : List Box2D :=
  bs.mapIdx fun k b ↦ ditherBox d (uW k) (uH k) b

/-- Full Algorithm 4 (`G_parcel(r, d)`, `main.tex:473-500`): Loop 1 recursive partitioning
followed by Loop 2 dithering. -/
noncomputable def parcelGenerate (card : ℕ) (r d : ℝ) (us uW uH : ℕ → ℝ) : List Box2D :=
  parcelDither d uW uH (parcelTiling card r us)

/-- Exact unit-square tiling predicate for a list of boxes: nonnegative dimensions, pairwise
interior-disjointness, exact union equal to `unitSquareSet`, and total area equal to `1`. -/
structure IsUnitSquareTiling (bs : List Box2D) : Prop where
  /-- Every box has nonnegative width and height. -/
  nonnegDims : ∀ b ∈ bs, b.NonnegDims
  /-- Distinct boxes in the list have disjoint open interiors. -/
  pairwiseDisjoint : bs.Pairwise fun b₁ b₂ ↦ Disjoint b₁.interiorSet b₂.interiorSet
  /-- The union of the closed boxes equals `[0, 1]^2`. -/
  unionEq : (⋃ b ∈ bs, b.toSet) = unitSquareSet
  /-- The sum of box areas equals `1`. -/
  sumAreaEq : (bs.map Box2D.area).sum = 1

/-- The initial singleton queue `[Box(0, 0, 1, 1)]` is a valid unit-square tiling. -/
theorem isUnitSquareTiling_unitSquare : IsUnitSquareTiling [Box2D.unitSquare] where
  nonnegDims := by
    intro b hb
    simp only [List.mem_singleton] at hb
    rw [hb]
    exact Box2D.nonnegDims_unitSquare
  pairwiseDisjoint := by simp
  unionEq := by simp
  sumAreaEq := by simp

/-- Each non-empty `parcelSplitStep` increases queue length by `1` (`main.tex:469`). -/
theorem parcelSplitStep_length {q : List Box2D} (hq : q ≠ []) (ratio : ℝ) :
    (parcelSplitStep q ratio).length = q.length + 1 := by
  cases q with
  | nil => exact absurd rfl hq
  | cons b rest => simp [parcelSplitStep]

/-- `parcelSplitStep` preserves `IsUnitSquareTiling` for any split ratio `ratio ∈ [0, 1]`. -/
theorem parcelSplitStep_isUnitSquareTiling {q : List Box2D} (hq : IsUnitSquareTiling q)
    {ratio : ℝ} (hr0 : 0 ≤ ratio) (hr1 : ratio ≤ 1) :
    IsUnitSquareTiling (parcelSplitStep q ratio) := by
  cases q with
  | nil =>
      simpa [parcelSplitStep] using hq
  | cons b rest =>
      have hb_nn : b.NonnegDims := hq.nonnegDims b (List.mem_cons_self ..)
      have hrest_nn : ∀ c ∈ rest, c.NonnegDims :=
        fun c hc ↦ hq.nonnegDims c (List.mem_cons_of_mem b hc)
      have hhalves_nn := splitBox_nonnegDims hb_nn hr0 hr1
      have hhalves_sub := splitBox_interiorSet_subset hb_nn hr0 hr1
      have hhalves_disj := splitBox_interiorSet_disjoint b ratio
      have hpw := List.pairwise_cons.mp hq.pairwiseDisjoint
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        simp only [parcelSplitStep, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hc
        rcases hc with hc | rfl | rfl
        · exact hrest_nn c hc
        · exact hhalves_nn.1
        · exact hhalves_nn.2
      · simp only [parcelSplitStep]
        rw [List.pairwise_append]
        refine ⟨hpw.2, ?_, ?_⟩
        · simp [hhalves_disj]
        · intro c hc d hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          have hcb : Disjoint c.interiorSet b.interiorSet := (hpw.1 c hc).symm
          rcases hd with rfl | rfl
          · exact hcb.mono_right hhalves_sub.1
          · exact hcb.mono_right hhalves_sub.2
      · have hunion : (⋃ c ∈ parcelSplitStep (b :: rest) ratio, c.toSet) =
            ⋃ c ∈ b :: rest, c.toSet := by
          ext p
          simp only [parcelSplitStep, Set.mem_iUnion, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false]
          have hsplit := splitBox_toSet_union hb_nn hr0 hr1
          constructor
          · rintro ⟨c, hc | rfl | rfl, hp⟩
            · exact ⟨c, Or.inr hc, hp⟩
            · exact ⟨b, Or.inl rfl, hsplit ▸ Or.inl hp⟩
            · exact ⟨b, Or.inl rfl, hsplit ▸ Or.inr hp⟩
          · rintro ⟨c, rfl | hc, hp⟩
            · rw [← hsplit] at hp
              rcases hp with hp | hp
              · exact ⟨(splitBox c ratio).1, Or.inr (Or.inl rfl), hp⟩
              · exact ⟨(splitBox c ratio).2, Or.inr (Or.inr rfl), hp⟩
            · exact ⟨c, Or.inl hc, hp⟩
        rw [hunion, hq.unionEq]
      · simp only [parcelSplitStep, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        have hsum := hq.sumAreaEq
        simp only [List.map_cons, List.sum_cons] at hsum
        linarith [splitBox_area_add b ratio]

private lemma parcelTilingAux_length (r : ℝ) (us : ℕ → ℝ) :
    ∀ n (q : List Box2D), q ≠ [] → (parcelTilingAux r us n q).length = q.length + n
  | 0, q, _ => by simp [parcelTilingAux]
  | n + 1, q, hq => by
      have hlen := parcelTilingAux_length r us n q hq
      have hne : parcelTilingAux r us n q ≠ [] := by
        intro hemp
        rw [hemp, List.length_nil] at hlen
        have hqpos : 0 < q.length := List.length_pos_iff.mpr hq
        omega
      rw [parcelTilingAux, parcelSplitStep_length hne, hlen]
      omega

/-- Loop 1 of Algorithm 4 (`main.tex:469, 478-492`) outputs exactly `card` boxes for any
`card ≥ 1`. -/
theorem parcelTiling_length {card : ℕ} (hcard : 1 ≤ card) (r : ℝ) (us : ℕ → ℝ) :
    (parcelTiling card r us).length = card := by
  have h := parcelTilingAux_length r us (card - 1) [Box2D.unitSquare] (List.cons_ne_nil _ _)
  simp only [parcelTiling, List.length_singleton] at h ⊢
  omega

private lemma parcelTilingAux_isUnitSquareTiling {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2)
    {us : ℕ → ℝ} (hus : ∀ k, us k ∈ Set.Icc (0 : ℝ) 1) :
    ∀ n {q : List Box2D}, IsUnitSquareTiling q →
      IsUnitSquareTiling (parcelTilingAux r us n q)
  | 0, _, hq => hq
  | n + 1, q, hq => by
      have hprev := parcelTilingAux_isUnitSquareTiling hr0 hr1 hus n hq
      have hrat := uniformSample_mem_Icc (a := r) (b := 1 - r) (by linarith) (hus n).1 (hus n).2
      exact parcelSplitStep_isUnitSquareTiling hprev (by linarith [hrat.1]) (by linarith [hrat.2])

/-- Main tiling theorem for Algorithm 4 Loop 1 (`main.tex:465-492`): for `r ∈ [0, 1/2]` and
draws in `[0, 1]`, `parcelTiling card r us` is an exact unit-square tiling (nonnegative
dimensions, pairwise interior-disjoint, exact union `[0, 1]^2`, total area `1`). -/
theorem parcelTiling_isUnitSquareTiling (card : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2)
    {us : ℕ → ℝ} (hus : ∀ k, us k ∈ Set.Icc (0 : ℝ) 1) :
    IsUnitSquareTiling (parcelTiling card r us) :=
  parcelTilingAux_isUnitSquareTiling hr0 hr1 hus (card - 1) isUnitSquareTiling_unitSquare

/-- Every box produced by Loop 1 is contained in `unitSquareSet`. -/
theorem parcelTiling_subset_unitSquareSet (card : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2)
    {us : ℕ → ℝ} (hus : ∀ k, us k ∈ Set.Icc (0 : ℝ) 1) {b : Box2D}
    (hb : b ∈ parcelTiling card r us) :
    b.toSet ⊆ unitSquareSet := by
  have ht := parcelTiling_isUnitSquareTiling card hr0 hr1 hus
  rw [← ht.unionEq]
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨b, hb, hp⟩

/-! ### Loop 2: Dithering Invariants -/

/-- When `d = 0`, `ditherBox` leaves every box unchanged (`main.tex:466, 471`). -/
@[simp]
theorem ditherBox_zero (uW uH : ℝ) (b : Box2D) : ditherBox 0 uW uH b = b := by
  ext <;> simp [ditherBox]

/-- Dithering with `0 ≤ d` and `uW, uH ∈ [0, 1]` shrinks a box inside itself. -/
theorem ditherBox_toSet_subset {d uW uH : ℝ} (hd0 : 0 ≤ d)
    (huW : uW ∈ Set.Icc (0 : ℝ) 1) (huH : uH ∈ Set.Icc (0 : ℝ) 1)
    {b : Box2D} (hb : b.NonnegDims) :
    (ditherBox d uW uH b).toSet ⊆ b.toSet := by
  rw [Box2D.nonnegDims_iff] at hb
  have hw := uniformSample_mem_Icc hd0 huW.1 huW.2
  have hh := uniformSample_mem_Icc hd0 huH.1 huH.2
  intro p hp
  rw [Box2D.mem_toSet_iff] at hp ⊢
  dsimp [ditherBox] at hp
  refine ⟨hp.1, ?_, hp.2.2.1, ?_⟩
  · nlinarith [hw.1, hw.2]
  · nlinarith [hh.1, hh.2]

/-- Dithering preserves interior containment `(ditherBox d uW uH b).interiorSet ⊆ b.interiorSet`. -/
theorem ditherBox_interiorSet_subset {d uW uH : ℝ} (hd0 : 0 ≤ d)
    (huW : uW ∈ Set.Icc (0 : ℝ) 1) (huH : uH ∈ Set.Icc (0 : ℝ) 1)
    {b : Box2D} (hb : b.NonnegDims) :
    (ditherBox d uW uH b).interiorSet ⊆ b.interiorSet := by
  rw [Box2D.nonnegDims_iff] at hb
  have hw := uniformSample_mem_Icc hd0 huW.1 huW.2
  have hh := uniformSample_mem_Icc hd0 huH.1 huH.2
  intro p hp
  rw [Box2D.mem_interiorSet_iff] at hp ⊢
  dsimp [ditherBox] at hp
  refine ⟨hp.1, ?_, hp.2.2.1, ?_⟩
  · nlinarith [hw.1, hw.2]
  · nlinarith [hh.1, hh.2]

/-- Dithering preserves `NonnegDims`. -/
theorem ditherBox_nonnegDims {d uW uH : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huW : uW ∈ Set.Icc (0 : ℝ) 1) (huH : uH ∈ Set.Icc (0 : ℝ) 1)
    {b : Box2D} (hb : b.NonnegDims) :
    (ditherBox d uW uH b).NonnegDims := by
  rw [Box2D.nonnegDims_iff] at hb ⊢
  have hw := uniformSample_mem_Icc hd0 huW.1 huW.2
  have hh := uniformSample_mem_Icc hd0 huH.1 huH.2
  dsimp [ditherBox]
  exact ⟨mul_nonneg hb.1 (by linarith [hw.2]), mul_nonneg hb.2 (by linarith [hh.2])⟩

/-- Area bounds for a single dithered box: `(1 - d)^2 * b.area ≤ (ditherBox d uW uH b).area ≤
b.area`. -/
theorem ditherBox_area_bounds {d uW uH : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huW : uW ∈ Set.Icc (0 : ℝ) 1) (huH : uH ∈ Set.Icc (0 : ℝ) 1)
    {b : Box2D} (hb : b.NonnegDims) :
    (1 - d) ^ 2 * b.area ≤ (ditherBox d uW uH b).area ∧
      (ditherBox d uW uH b).area ≤ b.area := by
  have harea_nn : 0 ≤ b.area := Box2D.area_nonneg hb
  have hw := uniformSample_mem_Icc hd0 huW.1 huW.2
  have hh := uniformSample_mem_Icc hd0 huH.1 huH.2
  have hEq : (ditherBox d uW uH b).area =
      (1 - uniformSample 0 d uW) * (1 - uniformSample 0 d uH) * b.area := by
    simp only [ditherBox, Box2D.area_eq_mul]
    ring
  rw [hEq]
  have hf1_lo : 1 - d ≤ 1 - uniformSample 0 d uW := by linarith [hw.2]
  have hf2_lo : 1 - d ≤ 1 - uniformSample 0 d uH := by linarith [hh.2]
  have hf1_hi : 1 - uniformSample 0 d uW ≤ 1 := by linarith [hw.1]
  have hf2_hi : 1 - uniformSample 0 d uH ≤ 1 := by linarith [hh.1]
  have h1d : 0 ≤ 1 - d := sub_nonneg.mpr hd1
  have hprod_lo : (1 - d) ^ 2 ≤ (1 - uniformSample 0 d uW) * (1 - uniformSample 0 d uH) := by
    rw [sq]
    exact mul_le_mul hf1_lo hf2_lo h1d (le_trans h1d hf1_lo)
  have hprod_hi : (1 - uniformSample 0 d uW) * (1 - uniformSample 0 d uH) ≤ 1 := by
    have : (1 - uniformSample 0 d uW) * (1 - uniformSample 0 d uH) ≤ 1 * 1 :=
      mul_le_mul hf1_hi hf2_hi (le_trans h1d hf2_lo) zero_le_one
    linarith
  exact ⟨mul_le_mul_of_nonneg_right hprod_lo harea_nn,
    by simpa using mul_le_mul_of_nonneg_right hprod_hi harea_nn⟩

/-- Full Algorithm 4 (`G_parcel`, `main.tex:473-500`) outputs exactly `card` boxes for
`card ≥ 1`. -/
theorem parcelGenerate_length {card : ℕ} (hcard : 1 ≤ card) (r d : ℝ) (us uW uH : ℕ → ℝ) :
    (parcelGenerate card r d us uW uH).length = card := by
  simp [parcelGenerate, parcelDither, parcelTiling_length hcard r us]

/-- When `d = 0`, dithering has no effect and `parcelGenerate` equals the exact unit-square
tiling `parcelTiling` (`main.tex:466, 471`). -/
theorem parcelGenerate_dither_zero (card : ℕ) (r : ℝ) (us uW uH : ℕ → ℝ) :
    parcelGenerate card r 0 us uW uH = parcelTiling card r us := by
  apply List.ext_getElem
  · simp [parcelGenerate, parcelDither]
  · intro i hi _
    simp [parcelGenerate, parcelDither]

/-- Every box produced by Algorithm 4 (`parcelGenerate`) lies inside `unitSquareSet` and has
nonnegative dimensions (`main.tex:460-500`). -/
theorem parcelGenerate_subset_unitSquareSet (card : ℕ) {r d : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {us uW uH : ℕ → ℝ} (hus : ∀ k, us k ∈ Set.Icc (0 : ℝ) 1)
    (huW : ∀ k, uW k ∈ Set.Icc (0 : ℝ) 1) (huH : ∀ k, uH k ∈ Set.Icc (0 : ℝ) 1)
    {b : Box2D} (hb : b ∈ parcelGenerate card r d us uW uH) :
    b.NonnegDims ∧ b.toSet ⊆ unitSquareSet := by
  have ht := parcelTiling_isUnitSquareTiling card hr0 hr1 hus
  rw [parcelGenerate, parcelDither, List.mem_iff_getElem] at hb
  rcases hb with ⟨k, hk, rfl⟩
  simp only [List.length_mapIdx] at hk
  simp only [List.getElem_mapIdx]
  set orig := (parcelTiling card r us)[k]
  have horig_mem : orig ∈ parcelTiling card r us := List.getElem_mem hk
  have horig_nn : orig.NonnegDims := ht.nonnegDims orig horig_mem
  have horig_sub : orig.toSet ⊆ unitSquareSet :=
    parcelTiling_subset_unitSquareSet card hr0 hr1 hus horig_mem
  exact ⟨ditherBox_nonnegDims hd0 hd1 (huW k) (huH k) horig_nn,
    (ditherBox_toSet_subset hd0 (huW k) (huH k) horig_nn).trans horig_sub⟩

/-- All boxes produced by Algorithm 4 (`parcelGenerate`) remain pairwise interior-disjoint after
dithering (`main.tex:460-500`). -/
theorem parcelGenerate_pairwise_disjoint (card : ℕ) {r d : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (hd0 : 0 ≤ d)
    {us uW uH : ℕ → ℝ} (hus : ∀ k, us k ∈ Set.Icc (0 : ℝ) 1)
    (huW : ∀ k, uW k ∈ Set.Icc (0 : ℝ) 1) (huH : ∀ k, uH k ∈ Set.Icc (0 : ℝ) 1) :
    (parcelGenerate card r d us uW uH).Pairwise
      fun b₁ b₂ ↦ Disjoint b₁.interiorSet b₂.interiorSet := by
  have ht := parcelTiling_isUnitSquareTiling card hr0 hr1 hus
  rw [parcelGenerate, parcelDither, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_mapIdx] at hi hj
  simp only [List.getElem_mapIdx]
  have hpw := (List.pairwise_iff_getElem.mp ht.pairwiseDisjoint) i j hi hj hij
  have hi_nn := ht.nonnegDims _ (List.getElem_mem hi)
  have hj_nn := ht.nonnegDims _ (List.getElem_mem hj)
  exact hpw.mono
    (ditherBox_interiorSet_subset hd0 (huW i) (huH i) hi_nn)
    (ditherBox_interiorSet_subset hd0 (huW j) (huH j) hj_nn)

private lemma list_sum_mapIdx_bounds {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {uW uH : ℕ → ℝ} (huW : ∀ k, uW k ∈ Set.Icc (0 : ℝ) 1) (huH : ∀ k, uH k ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (bs : List Box2D) (offset : ℕ), (∀ b ∈ bs, b.NonnegDims) →
      (1 - d) ^ 2 * (bs.map Box2D.area).sum ≤
        ((bs.mapIdx fun k b ↦ ditherBox d (uW (offset + k)) (uH (offset + k)) b).map
          Box2D.area).sum ∧
      ((bs.mapIdx fun k b ↦ ditherBox d (uW (offset + k)) (uH (offset + k)) b).map
          Box2D.area).sum ≤
        (bs.map Box2D.area).sum
  | [], _, _ => by simp
  | b :: rest, offset, hnn => by
      have hb_nn : b.NonnegDims := hnn b (List.mem_cons_self ..)
      have hrest_nn : ∀ c ∈ rest, c.NonnegDims := fun c hc ↦ hnn c (List.mem_cons_of_mem b hc)
      have hb_bds := ditherBox_area_bounds hd0 hd1 (huW (offset + 0)) (huH (offset + 0)) hb_nn
      have hrec := list_sum_mapIdx_bounds hd0 hd1 huW huH rest (offset + 1) hrest_nn
      have hshift :
          ((b :: rest).mapIdx fun k c ↦ ditherBox d (uW (offset + k)) (uH (offset + k)) c) =
            ditherBox d (uW (offset + 0)) (uH (offset + 0)) b ::
              rest.mapIdx fun k c ↦
                ditherBox d (uW (offset + 1 + k)) (uH (offset + 1 + k)) c := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          cases i with
          | zero => simp
          | succ k =>
              simp only [List.getElem_mapIdx, List.getElem_cons_succ]
              congr 2 <;> omega
      rw [hshift]
      simp only [List.map_cons, List.sum_cons]
      constructor <;> linarith [hb_bds.1, hb_bds.2, hrec.1, hrec.2]

/-- Total area of the dithered parcel dataset lies in `[(1 - d)^2, 1]` (`main.tex:466, 493-496`). -/
theorem parcelGenerate_sum_area_bounds (card : ℕ) {r d : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {us uW uH : ℕ → ℝ} (hus : ∀ k, us k ∈ Set.Icc (0 : ℝ) 1)
    (huW : ∀ k, uW k ∈ Set.Icc (0 : ℝ) 1) (huH : ∀ k, uH k ∈ Set.Icc (0 : ℝ) 1) :
    (1 - d) ^ 2 ≤ ((parcelGenerate card r d us uW uH).map Box2D.area).sum ∧
      ((parcelGenerate card r d us uW uH).map Box2D.area).sum ≤ 1 := by
  have ht := parcelTiling_isUnitSquareTiling card hr0 hr1 hus
  have hbds := list_sum_mapIdx_bounds hd0 hd1 huW huH (parcelTiling card r us) 0 ht.nonnegDims
  have hzero : (fun k b ↦ ditherBox d (uW (0 + k)) (uH (0 + k)) b) =
      fun k b ↦ ditherBox d (uW k) (uH k) b := by
    ext k b <;> simp
  rw [hzero, ht.sumAreaEq, mul_one] at hbds
  exact hbds

/-- At maximum dithering `d = 1`, for any `ε ∈ (0, 1]` taking draws `uW = uH = 1 - ε` shrinks
a box's width and height by `ε`, and at the endpoint `uW = uH = 1` shrinks the box to the
single point `{(b.x, b.y)}` (`main.tex:466, 471`). -/
theorem ditherBox_max_shrink (b : Box2D) :
    (ditherBox 1 1 1 b).toSet = {(b.x, b.y)} := by
  ext p
  rw [Box2D.mem_toSet_iff, Set.mem_singleton_iff, Prod.ext_iff]
  simp only [ditherBox, uniformSample_zero_one, sub_self, mul_zero, add_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨le_antisymm h2 h1, le_antisymm h4 h3⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩

end Papers.arxiv_2107_08297
