module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Tight multiple twins in permutations", arXiv:2105.02591,
   https://arxiv.org/abs/2105.02591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02591.ThirdPointOfViewBounds

import Mathlib.Combinatorics.Hall.Basic

/-!
# $6 \times 6$ Grid Partition, Corner Matchings, and Bitmask Hall Bounds

Grid partition definitions, corner Hall matchings, and $6 \times 6$ cell-graph expansion bounds
for Theorem `6.1` (`\ref{r2Pi}`) of Dudek, Grytczuk, and Ruciński (*Tight multiple twins in
permutations*, `arXiv:2105.02591`):

1. **$6 \times 6$ grid partition (`gridBand`, `gridCell`, `IsGoodGrid`)**:
   Equipartition of `Fin (2 * r)` into six bands of sizes $\lfloor 2r / 6 \rfloor$ or
   $\lceil 2r / 6 \rceil$, together with the regularity conditions `IsGoodGrid r s c π` (empty
   extreme corners, prefix/suffix domination in `(0, 5)` and `(5, 0)`, and cell-count
   concentration).
2. **Corner matchings (`hall_matching_corner_tl`, `hall_matching_corner_br`, `matching_tl_head`,
   `matching_br_tail`)**:
   Hall matchings for the top-left and bottom-right corner cells and catch matchings for the
   extreme head and tail elements.
3. **$6 \times 6$ Hall expansion bounds and integer cube root (`natCbrt`)**:
   Bitmask-verified neighborhood lower bounds on the $6 \times 6$ cell graph and integer cube
   root utilities.

## Main declarations

- `gridBand`, `mem_gridBand_iff`, `gridCell`, `mem_gridCell_iff`, `IsGoodGrid`, `isGoodGrid_def`
- `hall_matching_corner_tl`, `hall_matching_corner_br`, `matching_tl_head`, `matching_br_tail`
- `card_upPairs_biUnion_dom_bounds`, `card_lowPairs_biUnion_dom_bounds`, `natCbrt`

## Source correspondence & errata

- `main.tex` (`arXiv:2105.02591`): deterministic grid partition
  and corner matching setup in the proof of Theorem `6.1` (`\ref{r2Pi}`). Source discrepancies:
  None.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2105_02591

/-! ### 1. $6 \times 6$ Grid Partition and Corner Matchings -/

section GridHallMatching

/-- The `i`-th sixth-band `[⌊i * 2r / 6⌋, ⌊(i + 1) * 2r / 6⌋)` of `Fin (2 * r)`. -/
def gridBand (r : ℕ) (i : Fin 6) : Finset (Fin (2 * r)) :=
  Finset.univ.filter fun x : Fin (2 * r) ↦
    i.1 * (2 * r) / 6 ≤ x.1 ∧ x.1 < (i.1 + 1) * (2 * r) / 6

/-- Membership characterization for `gridBand`. -/
@[simp]
theorem mem_gridBand_iff {r : ℕ} {i : Fin 6} {x : Fin (2 * r)} :
    x ∈ gridBand r i ↔ i.1 * (2 * r) / 6 ≤ x.1 ∧ x.1 < (i.1 + 1) * (2 * r) / 6 := by
  simp [gridBand]

private lemma lt_of_mem_gridBand {r : ℕ} {i j : Fin 6} (hij : i < j)
    {x y : Fin (2 * r)} (hx : x ∈ gridBand r i) (hy : y ∈ gridBand r j) : x < y := by
  rw [mem_gridBand_iff] at hx hy
  have hdiv : (i.1 + 1) * (2 * r) / 6 ≤ j.1 * (2 * r) / 6 :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)
  exact Fin.mk_lt_mk.mpr (by omega)

/-- Elements of `Fin (2 * r)` lie in at most one sixth-band. -/
lemma gridBand_inj {r : ℕ} {i j : Fin 6} {x : Fin (2 * r)}
    (hx : x ∈ gridBand r i) (hy : x ∈ gridBand r j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd (lt_of_mem_gridBand hlt hx hy) (lt_irrefl x)
  · exact heq
  · exact absurd (lt_of_mem_gridBand hgt hy hx) (lt_irrefl x)

/-- Every element of `Fin (2 * r)` lies in some sixth-band `gridBand r i`. -/
lemma exists_mem_gridBand (r : ℕ) (x : Fin (2 * r)) : ∃ i : Fin 6, x ∈ gridBand r i := by
  have hx : x.1 < 2 * r := x.2
  by_cases h1 : x.1 < 1 * (2 * r) / 6; · exact ⟨0, mem_gridBand_iff.mpr ⟨by omega, h1⟩⟩
  by_cases h2 : x.1 < 2 * (2 * r) / 6; · exact ⟨1, mem_gridBand_iff.mpr ⟨by omega, h2⟩⟩
  by_cases h3 : x.1 < 3 * (2 * r) / 6; · exact ⟨2, mem_gridBand_iff.mpr ⟨by omega, h3⟩⟩
  by_cases h4 : x.1 < 4 * (2 * r) / 6; · exact ⟨3, mem_gridBand_iff.mpr ⟨by omega, h4⟩⟩
  by_cases h5 : x.1 < 5 * (2 * r) / 6; · exact ⟨4, mem_gridBand_iff.mpr ⟨by omega, h5⟩⟩
  exact ⟨5, mem_gridBand_iff.mpr ⟨by omega, by omega⟩⟩

/-- Cardinality of the initial segment `{x : Fin N | x.1 < m}` for `m ≤ N`. -/
lemma card_filter_lt_fin {N m : ℕ} (hm : m ≤ N) :
    #(Finset.univ.filter fun x : Fin N ↦ x.1 < m) = m := by
  have hbij : #(Finset.univ.filter fun x : Fin N ↦ x.1 < m) = #(Finset.univ : Finset (Fin m)) :=
    Finset.card_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun y _ ↦ ⟨⟨y.1, lt_of_lt_of_le y.2 hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, Fin.ext rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma card_gridBand_eq (r : ℕ) (i : Fin 6) :
    #(gridBand r i) = (i.1 + 1) * (2 * r) / 6 - i.1 * (2 * r) / 6 := by
  let A := Finset.univ.filter fun x : Fin (2 * r) ↦ x.1 < (i.1 + 1) * (2 * r) / 6
  let B := Finset.univ.filter fun x : Fin (2 * r) ↦ x.1 < i.1 * (2 * r) / 6
  have hsub : B ⊆ A := fun x hx ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have := Nat.div_le_div_right (c := 6)
      (Nat.mul_le_mul_right (2 * r) (show i.1 ≤ i.1 + 1 by omega)); omega
  have heq : gridBand r i = A \ B := by
    ext x
    simp only [gridBand, A, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    omega
  have hm1 : (i.1 + 1) * (2 * r) ≤ 6 * (2 * r) := Nat.mul_le_mul_right (2 * r) i.2
  have hm2 : i.1 * (2 * r) ≤ 6 * (2 * r) := Nat.mul_le_mul_right (2 * r) i.2.le
  rw [heq, Finset.card_sdiff_of_subset hsub, card_filter_lt_fin (by omega),
    card_filter_lt_fin (by omega)]

/-- Uniform cardinality bounds on each sixth-band `gridBand r i`. -/
lemma card_gridBand_bounds (r : ℕ) (i : Fin 6) :
    (2 * r - 5) / 6 ≤ #(gridBand r i) ∧ #(gridBand r i) ≤ (2 * r + 5) / 6 := by
  rw [card_gridBand_eq]; fin_cases i <;> dsimp only <;> omega

/-- The `(i, j)` cell of the $6 \times 6$ grid partition of `π : Equiv.Perm (Fin (2 * r))`:
positions `x ∈ gridBand r i` whose value `π x` lies in `gridBand r j`. -/
def gridCell (r : ℕ) (π : Equiv.Perm (Fin (2 * r))) (i j : Fin 6) : Finset (Fin (2 * r)) :=
  (gridBand r i).filter fun x ↦ π x ∈ gridBand r j

/-- Membership characterization for `gridCell`. -/
@[simp]
theorem mem_gridCell_iff {r : ℕ} {π : Equiv.Perm (Fin (2 * r))} {i j : Fin 6} {x : Fin (2 * r)} :
    x ∈ gridCell r π i j ↔ x ∈ gridBand r i ∧ π x ∈ gridBand r j := by simp [gridCell]

/-- Elements of `Fin (2 * r)` lie in at most one grid cell of `π`. -/
lemma gridCell_inj {r : ℕ} {π : Equiv.Perm (Fin (2 * r))} {i₁ j₁ i₂ j₂ : Fin 6}
    {x : Fin (2 * r)} (h1 : x ∈ gridCell r π i₁ j₁) (h2 : x ∈ gridCell r π i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  rw [mem_gridCell_iff] at h1 h2; exact ⟨gridBand_inj h1.1 h2.1, gridBand_inj h1.2 h2.2⟩

/-- Every element of `Fin (2 * r)` lies in some grid cell of `π`. -/
lemma exists_mem_gridCell {r : ℕ} (π : Equiv.Perm (Fin (2 * r))) (x : Fin (2 * r)) :
    ∃ p : Fin 6 × Fin 6, x ∈ gridCell r π p.1 p.2 := by
  obtain ⟨i, hi⟩ := exists_mem_gridBand r x; obtain ⟨j, hj⟩ := exists_mem_gridBand r (π x)
  exact ⟨(i, j), mem_gridCell_iff.mpr ⟨hi, hj⟩⟩

/-- Strict grid-cell domination implies simultaneous position and value domination. -/
lemma lt_and_map_lt_of_gridCell {r : ℕ} {π : Equiv.Perm (Fin (2 * r))}
    {i₁ j₁ i₂ j₂ : Fin 6} (hi : i₁ < i₂) (hj : j₁ < j₂)
    {x y : Fin (2 * r)} (hx : x ∈ gridCell r π i₁ j₁) (hy : y ∈ gridCell r π i₂ j₂) :
    x < y ∧ π x < π y := by
  rw [mem_gridCell_iff] at hx hy
  exact ⟨lt_of_mem_gridBand hi hx.1 hy.1, lt_of_mem_gridBand hj hx.2 hy.2⟩

/-- Coordinate bounds for pairs on the interior anti-diagonal `{(1,4), (2,3), (3,2), (4,1)}`. -/
lemma diag_bounds {p : Fin 6 × Fin 6}
    (hp : p ∈ ({(1, 4), (2, 3), (3, 2), (4, 1)} : Finset (Fin 6 × Fin 6))) :
    1 ≤ p.1.1 ∧ p.1.1 ≤ 4 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ 4 ∧ p.1.1 + p.2.1 = 5 := by
  fin_cases p <;> simp at hp <;> decide

/-- Regularity conditions on the $6 \times 6$ grid of `π : Equiv.Perm (Fin (2 * r))` with
deviation tolerance `s` and corner margin `8 * c`, ensuring a global ascending matching. -/
structure IsGoodGrid (r s c : ℕ) (π : Equiv.Perm (Fin (2 * r))) : Prop where
  no_tl_extreme : ∀ x : Fin (2 * r), x.1 < 8 * c → (π x).1 < 2 * r - 8 * c
  no_br_extreme : ∀ x : Fin (2 * r), 2 * r - 8 * c ≤ x.1 → 8 * c ≤ (π x).1
  tl_head_le : #{x ∈ gridCell r π 0 5 | x.1 < 8 * c} ≤ 2 * c
  tl_catch_ge : 2 * c ≤
    #{z : Fin (2 * r) | 2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ 2 * r - 8 * c ≤ (π z).1}
  br_tail_le : #{x ∈ gridCell r π 5 0 | 2 * r - 8 * c ≤ x.1} ≤ 2 * c
  br_catch_ge : 2 * c ≤
    #{z : Fin (2 * r) | 2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ (π z).1 < 8 * c}
  pref_dom : ∀ t : ℕ, 8 * c ≤ t → t < (2 * r) / 6 →
    #{x ∈ gridCell r π 0 5 | x.1 ≤ t} ≤ #{x ∈ gridBand r 0 \ gridCell r π 0 5 | x.1 < t}
  suff_dom : ∀ t : ℕ, 5 * (2 * r) / 6 ≤ t → t < 2 * r - 8 * c →
    #{x ∈ gridCell r π 5 0 | t ≤ x.1} ≤ #{x ∈ gridBand r 5 \ gridCell r π 5 0 | t < x.1}
  cell_bounds : ∀ i j : Fin 6,
    ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) - s ≤ #(gridCell r π i j) ∧
      #(gridCell r π i j) ≤ ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) + s + 1

/-- Explicit witness that `IsGoodGrid r r 0 1` holds on the identity permutation `1 ∈ S_{2r}`. -/
lemma isGoodGrid_one (r : ℕ) : IsGoodGrid r r 0 1 := by
  have hcell05 : gridCell r 1 0 5 = ∅ := by
    ext x
    simp only [mem_gridCell_iff, Equiv.Perm.one_apply, notMem_empty, iff_false, not_and]
    intro hx0 hx5
    exact absurd (lt_of_mem_gridBand (by decide : (0 : Fin 6) < 5) hx0 hx5) (lt_irrefl x)
  have hcell50 : gridCell r 1 5 0 = ∅ := by
    ext x
    simp only [mem_gridCell_iff, Equiv.Perm.one_apply, notMem_empty, iff_false, not_and]
    intro hx5 hx0
    exact absurd (lt_of_mem_gridBand (by decide : (0 : Fin 6) < 5) hx0 hx5) (lt_irrefl x)
  refine ⟨fun x hx ↦ by simp at hx, fun x hx ↦ by simp,
    by rw [hcell05]; simp, by simp, by rw [hcell50]; simp, by simp,
    fun t _ _ ↦ by rw [hcell05]; simp, fun t _ _ ↦ by rw [hcell50]; simp, fun i j ↦ ?_⟩
  have hi := card_gridBand_bounds r i
  have hj := card_gridBand_bounds r j
  have hdiv : (#(gridBand r i) * #(gridBand r j)) / (2 * r) ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have hmul : #(gridBand r i) * #(gridBand r j) ≤ (2 * r) * r := by
        have hi_le : #(gridBand r i) ≤ 2 * r := by omega
        have hj_le : #(gridBand r j) ≤ r := by omega
        exact Nat.mul_le_mul hi_le hj_le
      exact Nat.div_le_of_le_mul hmul
  have hcell_le : #(gridCell r 1 i j) ≤ #(gridBand r i) :=
    Finset.card_filter_le _ _
  have hi_le : #(gridBand r i) ≤ r := by omega
  have hlo : (#(gridBand r i) * #(gridBand r j)) / (2 * r) - r ≤ #(gridCell r 1 i j) := by
    have hzero : (#(gridBand r i) * #(gridBand r j)) / (2 * r) - r = 0 := Nat.sub_eq_zero_of_le hdiv
    rw [hzero]
    exact Nat.zero_le _
  have hhi : #(gridCell r 1 i j) ≤
      (#(gridBand r i) * #(gridBand r j)) / (2 * r) + r + 1 :=
    hcell_le.trans (hi_le.trans (Nat.le_add_left _ _ |>.trans (Nat.le_succ _)))
  exact ⟨hlo, hhi⟩

/-- Characterization of `IsGoodGrid` in terms of its nine grid regularity conditions. -/
theorem isGoodGrid_def {r s c : ℕ} {π : Equiv.Perm (Fin (2 * r))} :
    IsGoodGrid r s c π ↔
      (∀ x : Fin (2 * r), x.1 < 8 * c → (π x).1 < 2 * r - 8 * c) ∧
      (∀ x : Fin (2 * r), 2 * r - 8 * c ≤ x.1 → 8 * c ≤ (π x).1) ∧
      (#{x ∈ gridCell r π 0 5 | x.1 < 8 * c} ≤ 2 * c) ∧
      (2 * c ≤
        #{z : Fin (2 * r) | 2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ 2 * r - 8 * c ≤ (π z).1}) ∧
      (#{x ∈ gridCell r π 5 0 | 2 * r - 8 * c ≤ x.1} ≤ 2 * c) ∧
      (2 * c ≤
        #{z : Fin (2 * r) | 2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ (π z).1 < 8 * c}) ∧
      (∀ t : ℕ, 8 * c ≤ t → t < (2 * r) / 6 →
        #{x ∈ gridCell r π 0 5 | x.1 ≤ t} ≤ #{x ∈ gridBand r 0 \ gridCell r π 0 5 | x.1 < t}) ∧
      (∀ t : ℕ, 5 * (2 * r) / 6 ≤ t → t < 2 * r - 8 * c →
        #{x ∈ gridCell r π 5 0 | t ≤ x.1} ≤ #{x ∈ gridBand r 5 \ gridCell r π 5 0 | t < x.1}) ∧
      (∀ i j : Fin 6,
        ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) - s ≤ #(gridCell r π i j) ∧
          #(gridCell r π i j) ≤ ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) + s + 1) :=
  ⟨fun h ↦ ⟨h.no_tl_extreme, h.no_br_extreme, h.tl_head_le, h.tl_catch_ge,
      h.br_tail_le, h.br_catch_ge, h.pref_dom, h.suff_dom, h.cell_bounds⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- An injective map between finite types of equal cardinality is bijective. -/
lemma bijective_of_card_eq_of_injective {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = Fintype.card β) {f : α → β} (hinj : Function.Injective f) :
    Function.Bijective f := by
  let e : α ≃ β := Fintype.equivOfCardEq hcard
  have hbij' : Function.Bijective (e.symm ∘ f) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨e.symm.injective.comp hinj, rfl⟩
  simpa using e.bijective.comp hbij'

private lemma hall_matching_of_dom {α : Type*} [DecidableEq α]
    {A B : Finset α} {r : α → α → Prop} [DecidableRel r]
    (hdom : ∀ S : Finset A, S.Nonempty →
      #S ≤ #(S.biUnion fun a ↦ Finset.univ.filter fun b : B ↦ r a.1 b.1)) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a : A, r a.1 (f a).1 := by
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp fun S ↦ by
    rcases S.eq_empty_or_nonempty with rfl | hS; · simp
    · exact hdom S hS
  exact ⟨f, hfinj, fun a ↦ (Finset.mem_filter.mp (hfmem a)).2⟩

/-- Hall matching for the non-extreme part of the top-left corner cell `(0, 5)` into band `0`. -/
lemma hall_matching_corner_tl {r s c : ℕ} {π : Equiv.Perm (Fin (2 * r))}
    (hgood : IsGoodGrid r s c π) :
    ∃ f₁ : ↥((gridCell r π 0 5).filter fun x ↦ 8 * c ≤ x.1) →
        ↥(gridBand r 0 \ gridCell r π 0 5),
      Function.Injective f₁ ∧
        ∀ b : ↥((gridCell r π 0 5).filter fun x ↦ 8 * c ≤ x.1),
          (f₁ b).1 < b.1 ∧ π (f₁ b).1 < π b.1 := by
  let A₁ := (gridCell r π 0 5).filter fun x ↦ 8 * c ≤ x.1
  let B₁ := gridBand r 0 \ gridCell r π 0 5
  obtain ⟨f₁, hf₁_inj, hf₁_lt⟩ := hall_matching_of_dom (A := A₁) (B := B₁)
    (r := fun b a ↦ a < b) fun S hS ↦ by
      let bmax : A₁ := S.max' hS
      have hbmax_f := Finset.mem_filter.mp bmax.2
      have hbmax_mem := mem_gridCell_iff.mp hbmax_f.1
      have ht_lo : 8 * c ≤ bmax.1.1 := hbmax_f.2
      have ht_hi : bmax.1.1 < (2 * r) / 6 := by
        have := (mem_gridBand_iff.mp hbmax_mem.1).2; omega
      have hS_sub : S.image Subtype.val ⊆ {x ∈ gridCell r π 0 5 | x.1 ≤ bmax.1.1} := fun _ hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨b, hbS, rfl⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp b.2).1,
          Subtype.coe_le_coe.mpr (Finset.le_max' S b hbS)⟩
      have hU_sub : {x ∈ B₁ | x.1 < bmax.1.1} ⊆
          (S.biUnion fun b : A₁ ↦ Finset.univ.filter fun a : B₁ ↦ a.1 < b.1).image Subtype.val :=
        fun x hx ↦ by
          rcases Finset.mem_filter.mp hx with ⟨hxB, hxlt⟩
          exact Finset.mem_image.mpr ⟨⟨x, hxB⟩, Finset.mem_biUnion.mpr
            ⟨bmax, Finset.max'_mem S hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxlt⟩⟩, rfl⟩
      exact ((Finset.card_image_of_injective S Subtype.val_injective).symm.trans_le
        (Finset.card_le_card hS_sub)).trans ((hgood.pref_dom bmax.1.1 ht_lo ht_hi).trans
        ((Finset.card_le_card hU_sub).trans
          (Finset.card_image_of_injective _ Subtype.val_injective).le))
  refine ⟨f₁, hf₁_inj, fun b ↦ ⟨hf₁_lt b, ?_⟩⟩
  have ha_sdiff := Finset.mem_sdiff.mp (f₁ b).2
  have ha_not5 : π (f₁ b).1 ∉ gridBand r 5 :=
    fun h5 ↦ ha_sdiff.2 (mem_gridCell_iff.mpr ⟨ha_sdiff.1, h5⟩)
  obtain ⟨j, hj⟩ := exists_mem_gridBand r (π (f₁ b).1)
  have hj_lt : j < 5 := by have hne : j ≠ 5 := fun heq ↦ ha_not5 (heq ▸ hj); omega
  exact lt_of_mem_gridBand hj_lt hj (mem_gridCell_iff.mp (Finset.mem_filter.mp b.2).1).2

/-- Hall matching for the non-extreme part of the bottom-right corner cell `(5, 0)` into
band `5`. -/
lemma hall_matching_corner_br {r s c : ℕ} {π : Equiv.Perm (Fin (2 * r))}
    (hgood : IsGoodGrid r s c π) :
    ∃ f₂ : ↥((gridCell r π 5 0).filter fun x ↦ x.1 < 2 * r - 8 * c) →
        ↥(gridBand r 5 \ gridCell r π 5 0),
      Function.Injective f₂ ∧
        ∀ a : ↥((gridCell r π 5 0).filter fun x ↦ x.1 < 2 * r - 8 * c),
          a.1 < (f₂ a).1 ∧ π a.1 < π (f₂ a).1 := by
  let A₂ := (gridCell r π 5 0).filter fun x ↦ x.1 < 2 * r - 8 * c
  let B₂ := gridBand r 5 \ gridCell r π 5 0
  obtain ⟨f₂, hf₂_inj, hf₂_lt⟩ := hall_matching_of_dom (A := A₂) (B := B₂)
    (r := fun a b ↦ a < b) fun S hS ↦ by
      let amin : A₂ := S.min' hS
      have hamin_f := Finset.mem_filter.mp amin.2
      have hamin_mem := mem_gridCell_iff.mp hamin_f.1
      have ht_lo : 5 * (2 * r) / 6 ≤ amin.1.1 := (mem_gridBand_iff.mp hamin_mem.1).1
      have ht_hi : amin.1.1 < 2 * r - 8 * c := hamin_f.2
      have hS_sub : S.image Subtype.val ⊆ {x ∈ gridCell r π 5 0 | amin.1.1 ≤ x.1} := fun _ hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨a, haS, rfl⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a.2).1,
          Subtype.coe_le_coe.mpr (Finset.min'_le S a haS)⟩
      have hU_sub : {x ∈ B₂ | amin.1.1 < x.1} ⊆
          (S.biUnion fun a : A₂ ↦ Finset.univ.filter fun b : B₂ ↦ a.1 < b.1).image Subtype.val :=
        fun x hx ↦ by
          rcases Finset.mem_filter.mp hx with ⟨hxB, hxgt⟩
          exact Finset.mem_image.mpr ⟨⟨x, hxB⟩, Finset.mem_biUnion.mpr
            ⟨amin, Finset.min'_mem S hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxgt⟩⟩, rfl⟩
      exact ((Finset.card_image_of_injective S Subtype.val_injective).symm.trans_le
        (Finset.card_le_card hS_sub)).trans ((hgood.suff_dom amin.1.1 ht_lo ht_hi).trans
        ((Finset.card_le_card hU_sub).trans
          (Finset.card_image_of_injective _ Subtype.val_injective).le))
  refine ⟨f₂, hf₂_inj, fun a ↦ ⟨hf₂_lt a, ?_⟩⟩
  have hb_sdiff := Finset.mem_sdiff.mp (f₂ a).2
  have hb_not0 : π (f₂ a).1 ∉ gridBand r 0 :=
    fun h0 ↦ hb_sdiff.2 (mem_gridCell_iff.mpr ⟨hb_sdiff.1, h0⟩)
  obtain ⟨j, hj⟩ := exists_mem_gridBand r (π (f₂ a).1)
  have hj_pos : (0 : Fin 6) < j := Fin.pos_of_ne_zero fun heq ↦ hb_not0 (heq ▸ hj)
  exact lt_of_mem_gridBand hj_pos (mem_gridCell_iff.mp (Finset.mem_filter.mp a.2).1).2 hj

/-- Catch matching pairing the extreme head of cell `(0, 5)` into high-value middle positions. -/
lemma matching_tl_head {r s c : ℕ} (hc48 : 48 * c ≤ 2 * r)
    {π : Equiv.Perm (Fin (2 * r))} (hgood : IsGoodGrid r s c π) :
    ∃ (T₁ : Finset (Fin (2 * r)))
      (f₁_head : ↥((gridCell r π 0 5).filter fun x ↦ x.1 < 8 * c) → T₁),
      (∀ z ∈ T₁, 2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ 2 * r - 8 * c ≤ (π z).1) ∧
      #T₁ = #((gridCell r π 0 5).filter fun x ↦ x.1 < 8 * c) ∧
      Function.Injective f₁_head ∧
      ∀ a : ↥((gridCell r π 0 5).filter fun x ↦ x.1 < 8 * c),
        a.1 < (f₁_head a).1 ∧ π a.1 < π (f₁_head a).1 := by
  let A₁_head := (gridCell r π 0 5).filter fun x ↦ x.1 < 8 * c
  obtain ⟨T₁, hT₁_sub, hT₁_card⟩ :=
    Finset.exists_subset_card_eq (hgood.tl_head_le.trans hgood.tl_catch_ge)
  let eA := A₁_head.orderIsoOfFin rfl
  let eT := T₁.orderIsoOfFin hT₁_card
  let f : A₁_head → T₁ := fun a ↦ eT (eA.symm a)
  have hf_inj : Function.Injective f := fun a b hab ↦ eA.symm.injective (eT.injective hab)
  refine ⟨T₁, f, fun z hz ↦ (Finset.mem_filter.mp (hT₁_sub hz)).2, hT₁_card, hf_inj, fun a ↦ ?_⟩
  have ha_lt : a.1.1 < 8 * c := (Finset.mem_filter.mp a.2).2
  have hz_spec := (Finset.mem_filter.mp (hT₁_sub (f a).2)).2
  have hpi_a : (π a.1).1 < 2 * r - 8 * c := hgood.no_tl_extreme a.1 ha_lt
  exact ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- Catch matching pairing low-value middle positions into the extreme tail of cell `(5, 0)`. -/
lemma matching_br_tail {r s c : ℕ} (hc48 : 48 * c ≤ 2 * r)
    {π : Equiv.Perm (Fin (2 * r))} (hgood : IsGoodGrid r s c π) :
    ∃ (T₂ : Finset (Fin (2 * r)))
      (f₂_tail : T₂ → ↥((gridCell r π 5 0).filter fun x ↦ 2 * r - 8 * c ≤ x.1)),
      (∀ z ∈ T₂, 2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ (π z).1 < 8 * c) ∧
      #T₂ = #((gridCell r π 5 0).filter fun x ↦ 2 * r - 8 * c ≤ x.1) ∧
      Function.Injective f₂_tail ∧
      ∀ z : T₂, z.1 < (f₂_tail z).1 ∧ π z.1 < π (f₂_tail z).1 := by
  let A₂_tail := (gridCell r π 5 0).filter fun x ↦ 2 * r - 8 * c ≤ x.1
  obtain ⟨T₂, hT₂_sub, hT₂_card⟩ :=
    Finset.exists_subset_card_eq (hgood.br_tail_le.trans hgood.br_catch_ge)
  let eT := T₂.orderIsoOfFin hT₂_card
  let eA := A₂_tail.orderIsoOfFin rfl
  let f : T₂ → A₂_tail := fun z ↦ eA (eT.symm z)
  have hf_inj : Function.Injective f := fun a b hab ↦ eT.symm.injective (eA.injective hab)
  refine ⟨T₂, f, fun z hz ↦ (Finset.mem_filter.mp (hT₂_sub hz)).2, hT₂_card, hf_inj, fun z ↦ ?_⟩
  have hz_spec := (Finset.mem_filter.mp (hT₂_sub z.2)).2
  have ha_ge : 2 * r - 8 * c ≤ (f z).1.1 := (Finset.mem_filter.mp (f z).2).2
  have hpi_a : 8 * c ≤ (π (f z).1).1 := hgood.no_br_extreme (f z).1 ha_ge
  exact ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- Lower-triangle grid cell indices `i + j ≤ 4`. -/
def lowPairs : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1.1 + p.2.1 ≤ 4

/-- Upper-triangle grid cell indices `i + j ≥ 6`. -/
def upPairs : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ 6 ≤ p.1.1 + p.2.1

/-- Interior anti-diagonal grid cell indices `{(1,4), (2,3), (3,2), (4,1)}`. -/
def diagPairs : Finset (Fin 6 × Fin 6) := {(1, 4), (2, 3), (3, 2), (4, 1)}

/-- Cardinality of `lowPairs`. -/
lemma card_lowPairs : #lowPairs = 15 := by decide

/-- Cardinality of `diagPairs`. -/
lemma card_diagPairs : #diagPairs = 4 := by decide

private lemma card_upPairs_gt_ge4 :
    ∀ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦
      p.1.1 ≤ 4 ∧ p.2.1 ≤ 4 ∧ p.1.1 + p.2.1 ≤ 5),
      4 ≤ #(upPairs.filter fun q : Fin 6 × Fin 6 ↦ p.1 < q.1 ∧ p.2 < q.2) := by decide
private lemma card_lowPairs_lt_ge4 :
    ∀ q ∈ Finset.univ.filter (fun q : Fin 6 × Fin 6 ↦
      1 ≤ q.1.1 ∧ 1 ≤ q.2.1 ∧ 5 ≤ q.1.1 + q.2.1),
      4 ≤ #(lowPairs.filter fun p : Fin 6 × Fin 6 ↦ p.1 < q.1 ∧ p.2 < q.2) := by decide

/-- Non-lower, non-corner pairs in `lowDom` lie in `diagPairs`. -/
lemma mem_diagPairs_of_low_rem :
    ∀ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦
      p.1.1 ≤ 4 ∧ p.2.1 ≤ 4 ∧ p.1.1 + p.2.1 ≤ 5 ∧ ¬ p.1.1 + p.2.1 ≤ 4 ∧
        p ≠ (0, 4) ∧ p ≠ (4, 0)), p ∈ diagPairs := by decide

/-- Lower domain of cell indices contributing to `Umid`. -/
def lowDom : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1.1 ≤ 4 ∧ p.2.1 ≤ 4 ∧ p.1.1 + p.2.1 ≤ 5

/-- Upper domain of cell indices contributing to `Wmid`. -/
def upDom : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun q : Fin 6 × Fin 6 ↦ 1 ≤ q.1.1 ∧ 1 ≤ q.2.1 ∧ 5 ≤ q.1.1 + q.2.1
private def lowBulk : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1.1 + p.2.1 ≤ 3
private def lowDiag5 : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p : Fin 6 × Fin 6 ↦
    p.1.1 ≤ 4 ∧ p.2.1 ≤ 4 ∧ (p.1.1 + p.2.1 = 4 ∨ p.1.1 + p.2.1 = 5)
private def upBulk : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun q : Fin 6 × Fin 6 ↦ 7 ≤ q.1.1 + q.2.1
private def upDiag5 : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun q : Fin 6 × Fin 6 ↦
    1 ≤ q.1.1 ∧ 1 ≤ q.2.1 ∧ (q.1.1 + q.2.1 = 5 ∨ q.1.1 + q.2.1 = 6)
private def lowBulkVec : Fin 10 → Fin 6 × Fin 6
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (0, 3) | 4 => (1, 0)
  | 5 => (1, 1) | 6 => (1, 2) | 7 => (2, 0) | 8 => (2, 1) | 9 => (3, 0)
private def lowDiag5Vec : Fin 9 → Fin 6 × Fin 6
  | 0 => (0, 4) | 1 => (1, 3) | 2 => (1, 4) | 3 => (2, 2) | 4 => (2, 3)
  | 5 => (3, 1) | 6 => (3, 2) | 7 => (4, 0) | 8 => (4, 1)
private def upBulkVec : Fin 10 → Fin 6 × Fin 6
  | 0 => (2, 5) | 1 => (3, 4) | 2 => (3, 5) | 3 => (4, 3) | 4 => (4, 4)
  | 5 => (4, 5) | 6 => (5, 2) | 7 => (5, 3) | 8 => (5, 4) | 9 => (5, 5)
private def upDiag5Vec : Fin 9 → Fin 6 × Fin 6
  | 0 => (1, 4) | 1 => (1, 5) | 2 => (2, 3) | 3 => (2, 4) | 4 => (3, 2)
  | 5 => (3, 3) | 6 => (4, 1) | 7 => (4, 2) | 8 => (5, 1)
private lemma lowBulkVec_inj : Function.Injective lowBulkVec := by decide
private lemma lowDiag5Vec_inj : Function.Injective lowDiag5Vec := by decide
private lemma upBulkVec_inj : Function.Injective upBulkVec := by decide
private lemma upDiag5Vec_inj : Function.Injective upDiag5Vec := by decide
private lemma mem_lowBulk_iff_exists {p : Fin 6 × Fin 6} :
    p ∈ lowBulk ↔ ∃ i : Fin 10, lowBulkVec i = p := by fin_cases p <;> decide
private lemma mem_lowDiag5_iff_exists {p : Fin 6 × Fin 6} :
    p ∈ lowDiag5 ↔ ∃ i : Fin 9, lowDiag5Vec i = p := by fin_cases p <;> decide
private lemma mem_upBulk_iff_exists {q : Fin 6 × Fin 6} :
    q ∈ upBulk ↔ ∃ i : Fin 10, upBulkVec i = q := by fin_cases q <;> decide
private lemma mem_upDiag5_iff_exists {q : Fin 6 × Fin 6} :
    q ∈ upDiag5 ↔ ∃ i : Fin 9, upDiag5Vec i = q := by fin_cases q <;> decide
private def bitMask {N : ℕ} (I : Finset (Fin N)) : ℕ := ∑ i ∈ I, 2 ^ i.1
private lemma bitMask_lt {N : ℕ} (I : Finset (Fin N)) : bitMask I < 2 ^ N := by
  induction N with
  | zero =>
    have hI : I = ∅ := Finset.eq_empty_of_isEmpty I; simp [bitMask, hI]
  | succ n ih =>
    let I_lt := I.filter fun i : Fin (n + 1) ↦ i.1 < n
    let I_eq := I.filter fun i : Fin (n + 1) ↦ i.1 = n
    have hsp : bitMask I = ∑ i ∈ I_lt, 2 ^ i.1 + ∑ i ∈ I_eq, 2 ^ i.1 := by
      have heq_f : I_eq = I.filter fun i : Fin (n + 1) ↦ ¬ i.1 < n := by
        ext ⟨iv, hiv⟩; simp only [I_eq, Finset.mem_filter, and_congr_right_iff]; intro _; omega
      rw [bitMask, heq_f, Finset.sum_filter_add_sum_filter_not]
    let I' : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ⟨j.1, by omega⟩ ∈ I
    have hlt_eq : ∑ i ∈ I_lt, 2 ^ i.1 = bitMask I' := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hj).2, j.2⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have heq_sub : I_eq ⊆ {Fin.last n} := fun i hi ↦
      Finset.mem_singleton.mpr (Fin.ext (Finset.mem_filter.mp hi).2)
    have heq_le : ∑ i ∈ I_eq, 2 ^ i.1 ≤ 2 ^ n := by
      conv_rhs => rw [← Fin.val_last n]
      exact (Finset.sum_le_sum_of_subset_of_nonneg heq_sub fun _ _ _ ↦ Nat.zero_le _).trans
        (by simp only [Finset.sum_singleton, le_rfl])
    have hih := ih I'; rw [hsp, hlt_eq, pow_succ]; omega
private lemma bitMask_bit_iff {N : ℕ} (I : Finset (Fin N)) (k : Fin N) :
    (bitMask I / 2 ^ k.1) % 2 = 1 ↔ k ∈ I := by
  let I_ge := I.filter fun i : Fin N ↦ k.1 ≤ i.1
  let I_lo := I.filter fun i : Fin N ↦ i.1 < k.1
  let I_gt := I_ge.filter fun i : Fin N ↦ i.1 ≠ k.1
  let I_eq := I_ge.filter fun i : Fin N ↦ i.1 = k.1
  have hsplit1 : bitMask I = ∑ i ∈ I_ge, 2 ^ i.1 + ∑ i ∈ I_lo, 2 ^ i.1 := by
    simpa only [bitMask, I_ge, I_lo, not_le] using
      (Finset.sum_filter_add_sum_filter_not I (fun i : Fin N ↦ k.1 ≤ i.1) (fun i ↦ 2 ^ i.1)).symm
  have hsplit2 : ∑ i ∈ I_ge, 2 ^ i.1 = ∑ i ∈ I_gt, 2 ^ i.1 + ∑ i ∈ I_eq, 2 ^ i.1 := by
    have heq_f : I_eq = I_ge.filter fun i : Fin N ↦ ¬ i.1 ≠ k.1 := by
      ext i; simp only [I_eq, Finset.mem_filter, Classical.not_not]
    rw [heq_f, Finset.sum_filter_add_sum_filter_not]
  have hgt : ∑ i ∈ I_gt, 2 ^ i.1 = 2 ^ k.1 * (2 * ∑ i ∈ I_gt, 2 ^ (i.1 - (k.1 + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hge : k.1 ≤ i.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hne : i.1 ≠ k.1 := (Finset.mem_filter.mp hi).2
    rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
  have heq_set : I_eq = if k ∈ I then {k} else ∅ := by
    ext i; by_cases hk : k ∈ I <;> simp only [I_eq, I_ge, Finset.mem_filter, hk, ↓reduceIte,
      Finset.mem_singleton, Finset.notMem_empty, Fin.ext_iff, and_iff_right_iff_imp]
    · exact fun h ↦ ⟨Fin.ext h ▸ hk, h.ge⟩
    · exact iff_of_false (fun ⟨⟨hi, _⟩, heq⟩ ↦ hk (Fin.ext heq ▸ hi)) id
  have heq : ∑ i ∈ I_eq, 2 ^ i.1 = 2 ^ k.1 * (if k ∈ I then 1 else 0) := by
    rw [heq_set]; split_ifs <;> simp
  have hlo_lt : ∑ i ∈ I_lo, 2 ^ i.1 < 2 ^ k.1 := by
    let I' : Finset (Fin k.1) := Finset.univ.filter fun j : Fin k.1 ↦ ⟨j.1, by omega⟩ ∈ I
    have hlo_eq : ∑ i ∈ I_lo, 2 ^ i.1 = bitMask I' := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hj).2, j.2⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hlo_eq]; exact bitMask_lt I'
  have htot : bitMask I = ∑ i ∈ I_lo, 2 ^ i.1 +
      2 ^ k.1 * (2 * ∑ i ∈ I_gt, 2 ^ (i.1 - (k.1 + 1)) + if k ∈ I then 1 else 0) := by
    rw [hsplit1, hsplit2, hgt, heq]; ring
  rw [htot, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k.1), Nat.div_eq_of_lt hlo_lt, zero_add]
  split_ifs <;> simp <;> omega
private lemma bitMask_union {N : ℕ} (A B : Finset (Fin N)) :
    bitMask (A ∪ B) = bitMask A ||| bitMask B := by
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  rw [Nat.testBit_or]
  by_cases hj : j < N
  · simp only [Nat.testBit_eq_decide_div_mod_eq, bitMask_bit_iff _ ⟨j, hj⟩, Finset.mem_union]
    by_cases hA : (⟨j, hj⟩ : Fin N) ∈ A <;> by_cases hB : (⟨j, hj⟩ : Fin N) ∈ B <;> simp [hA, hB]
  · have hN : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hd : ∀ S : Finset (Fin N), bitMask S / 2 ^ j = 0 :=
      fun S ↦ Nat.div_eq_of_lt ((bitMask_lt S).trans_le hN)
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hd]
private def countBitsAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => (if (m / 2 ^ k) % 2 = 1 then 1 else 0) + countBitsAux k m
private def unionMaskAux {M : ℕ} (g : Fin M → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m =>
    let rest := unionMaskAux g k m
    if h : k < M then (if (m / 2 ^ k) % 2 = 1 then g ⟨k, h⟩ ||| rest else rest) else rest
private lemma filter_lt_succ_fin {N : ℕ} (I : Finset (Fin N)) {k : ℕ} (hkN : k < N) :
    (I.filter fun i : Fin N ↦ i.1 < k + 1) =
      (if (⟨k, hkN⟩ : Fin N) ∈ I then {⟨k, hkN⟩} else ∅) ∪
        (I.filter fun i : Fin N ↦ i.1 < k) := by
  ext ⟨iv, hiv⟩; simp only [Finset.mem_filter, Finset.mem_union]
  by_cases hik : iv = k
  · subst hik; by_cases hmem : (⟨iv, hkN⟩ : Fin N) ∈ I <;> simp [hmem]
  · by_cases hmem : (⟨k, hkN⟩ : Fin N) ∈ I <;> simp [hmem, Fin.ext_iff, hik] <;> omega
private lemma countBitsAux_bitMask {N : ℕ} (I : Finset (Fin N)) :
    ∀ n ≤ N, countBitsAux n (bitMask I) = #(I.filter fun i : Fin N ↦ i.1 < n)
  | 0, _ => by simp [countBitsAux]
  | k + 1, hk => by
    have hkN : k < N := by omega
    have hdisj : Disjoint (if (⟨k, hkN⟩ : Fin N) ∈ I then ({⟨k, hkN⟩} : Finset (Fin N)) else ∅)
        (I.filter fun i : Fin N ↦ i.1 < k) := by split_ifs <;> simp
    rw [countBitsAux, countBitsAux_bitMask I k (by omega), filter_lt_succ_fin I hkN,
      Finset.card_union_of_disjoint hdisj]
    have hbit := bitMask_bit_iff I ⟨k, hkN⟩
    by_cases hmem : (⟨k, hkN⟩ : Fin N) ∈ I
    · have h1 : (bitMask I / 2 ^ k) % 2 = 1 := hbit.mpr hmem; simp [h1, hmem]
    · have h0 : ¬ ((bitMask I / 2 ^ k) % 2 = 1) := fun h ↦ hmem (hbit.mp h); simp [h0, hmem]
private lemma unionMaskAux_bitMask {M N : ℕ} (f : Fin M → Finset (Fin N)) (I : Finset (Fin M)) :
    ∀ n ≤ M, unionMaskAux (fun i ↦ bitMask (f i)) n (bitMask I) =
      bitMask ((I.filter fun i : Fin M ↦ i.1 < n).biUnion f)
  | 0, _ => by simp [unionMaskAux, bitMask]
  | k + 1, hk => by
    have hkM : k < M := by omega
    simp only [unionMaskAux, hkM, ↓reduceDIte, unionMaskAux_bitMask f I k (by omega),
      filter_lt_succ_fin I hkM]
    have hbit := bitMask_bit_iff I ⟨k, hkM⟩
    by_cases hmem : (⟨k, hkM⟩ : Fin M) ∈ I
    · have h1 : (bitMask I / 2 ^ k) % 2 = 1 := hbit.mpr hmem; simp [h1, hmem, bitMask_union]
    · have h0 : ¬ ((bitMask I / 2 ^ k) % 2 = 1) := fun h ↦ hmem (hbit.mp h); simp [h0, hmem]
private def maskOfPredAux (p : Fin 36 → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let rest := maskOfPredAux p k
    if h : k < 36 then (if p ⟨k, h⟩ then 2 ^ k + rest else rest) else rest
private lemma maskOfPredAux_eq (p : Fin 36 → Bool) :
    ∀ n ≤ 36, maskOfPredAux p n =
      bitMask (Finset.univ.filter fun x : Fin 36 ↦ x.1 < n ∧ p x = true)
  | 0, _ => by simp [maskOfPredAux, bitMask]
  | k + 1, hk => by
    have hk36 : k < 36 := by omega
    have hset : (Finset.univ.filter fun x : Fin 36 ↦ x.1 < k + 1 ∧ p x = true) =
        (if p ⟨k, hk36⟩ then {⟨k, hk36⟩} else ∅) ∪
          (Finset.univ.filter fun x : Fin 36 ↦ x.1 < k ∧ p x = true) := by
      ext ⟨xv, hxv⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hxk : xv = k
      · subst hxk; by_cases hp : p ⟨xv, hk36⟩ <;> simp [hp]
      · by_cases hp : p ⟨k, hk36⟩ <;> simp [hp, Fin.ext_iff, hxk] <;> omega
    have hdisj : Disjoint (if p ⟨k, hk36⟩ then ({⟨k, hk36⟩} : Finset (Fin 36)) else ∅)
        (Finset.univ.filter fun x : Fin 36 ↦ x.1 < k ∧ p x = true) := by split_ifs <;> simp
    simp only [maskOfPredAux, hk36, ↓reduceDIte, maskOfPredAux_eq p k (by omega), hset, bitMask,
      Finset.sum_union hdisj]
    by_cases hp : p ⟨k, hk36⟩ <;> simp [hp]
private def upNbrMaskBulk (i : Fin 10) : ℕ :=
  maskOfPredAux (fun x : Fin 36 ↦
    decide (6 ≤ x.1 / 6 + x.1 % 6 ∧ (lowBulkVec i).1.1 < x.1 / 6 ∧ (lowBulkVec i).2.1 < x.1 % 6)) 36
private def upNbrMaskDiag (i : Fin 9) : ℕ :=
  maskOfPredAux (fun x : Fin 36 ↦
    decide (6 ≤ x.1 / 6 + x.1 % 6 ∧
      (lowDiag5Vec i).1.1 < x.1 / 6 ∧ (lowDiag5Vec i).2.1 < x.1 % 6)) 36
private def lowNbrMaskBulk (i : Fin 10) : ℕ :=
  maskOfPredAux (fun x : Fin 36 ↦
    decide (x.1 / 6 + x.1 % 6 ≤ 4 ∧ x.1 / 6 < (upBulkVec i).1.1 ∧ x.1 % 6 < (upBulkVec i).2.1)) 36
private def lowNbrMaskDiag (i : Fin 9) : ℕ :=
  maskOfPredAux (fun x : Fin 36 ↦
    decide (x.1 / 6 + x.1 % 6 ≤ 4 ∧
      x.1 / 6 < (upDiag5Vec i).1.1 ∧ x.1 % 6 < (upDiag5Vec i).2.1)) 36
private lemma maskOfPredAux_pair_eq (P : Fin 6 × Fin 6 → Prop) [DecidablePred P]
    (p : Fin 36 → Bool)
    (hp : ∀ a b : Fin 6, p ⟨a.1 * 6 + b.1, by omega⟩ = true ↔ P (a, b)) :
    maskOfPredAux p 36 = bitMask ((Finset.univ.filter P).image finProdFinEquiv) := by
  rw [maskOfPredAux_eq _ 36 le_rfl]; congr 1
  ext x; obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).surjective x
  have hfin : finProdFinEquiv (a, b) = ⟨a.1 * 6 + b.1, by omega⟩ :=
    Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  rw [hfin]
  simpa [show a.1 * 6 + b.1 < 36 by omega] using hp a b
private lemma upNbrMaskBulk_eq (i : Fin 10) :
    upNbrMaskBulk i = bitMask ((upPairs.filter fun q ↦
      (lowBulkVec i).1 < q.1 ∧ (lowBulkVec i).2 < q.2).image finProdFinEquiv) := by
  rw [upPairs, Finset.filter_filter]
  exact maskOfPredAux_pair_eq _ _ fun a b ↦ by
    have := a.2; have := b.2; simp only [Fin.lt_def, decide_eq_true_eq]; omega
private lemma upNbrMaskDiag_eq (i : Fin 9) :
    upNbrMaskDiag i = bitMask ((upPairs.filter fun q ↦
      (lowDiag5Vec i).1 < q.1 ∧ (lowDiag5Vec i).2 < q.2).image finProdFinEquiv) := by
  rw [upPairs, Finset.filter_filter]
  exact maskOfPredAux_pair_eq _ _ fun a b ↦ by
    have := a.2; have := b.2; simp only [Fin.lt_def, decide_eq_true_eq]; omega
private lemma lowNbrMaskBulk_eq (i : Fin 10) :
    lowNbrMaskBulk i = bitMask ((lowPairs.filter fun p ↦
      p.1 < (upBulkVec i).1 ∧ p.2 < (upBulkVec i).2).image finProdFinEquiv) := by
  rw [lowPairs, Finset.filter_filter]
  exact maskOfPredAux_pair_eq _ _ fun a b ↦ by
    have := a.2; have := b.2; simp only [Fin.lt_def, decide_eq_true_eq]; omega
private lemma lowNbrMaskDiag_eq (i : Fin 9) :
    lowNbrMaskDiag i = bitMask ((lowPairs.filter fun p ↦
      p.1 < (upDiag5Vec i).1 ∧ p.2 < (upDiag5Vec i).2).image finProdFinEquiv) := by
  rw [lowPairs, Finset.filter_filter]
  exact maskOfPredAux_pair_eq _ _ fun a b ↦ by
    have := a.2; have := b.2; simp only [Fin.lt_def, decide_eq_true_eq]; omega
private lemma upNbr_bulk_mask_split :
    ∀ (a b : Fin 16) (c : Fin 4),
      let m := a.1 * 64 + b.1 * 4 + c.1
      (1 ≤ countBitsAux 10 m → 9 ≤ countBitsAux 36 (unionMaskAux upNbrMaskBulk 10 m)) ∧
      (2 ≤ countBitsAux 10 m → 12 ≤ countBitsAux 36 (unionMaskAux upNbrMaskBulk 10 m)) := by
  decide
private lemma upNbr_diag_mask_split :
    ∀ (a b : Fin 16) (c : Fin 2),
      let m := a.1 * 32 + b.1 * 2 + c.1
      1 ≤ countBitsAux 9 m →
        min (countBitsAux 9 m + 3) 11 ≤ countBitsAux 36 (unionMaskAux upNbrMaskDiag 9 m) := by
  decide
private lemma lowNbr_bulk_mask_split :
    ∀ (a b : Fin 16) (c : Fin 4),
      let m := a.1 * 64 + b.1 * 4 + c.1
      (1 ≤ countBitsAux 10 m → 9 ≤ countBitsAux 36 (unionMaskAux lowNbrMaskBulk 10 m)) ∧
      (2 ≤ countBitsAux 10 m → 12 ≤ countBitsAux 36 (unionMaskAux lowNbrMaskBulk 10 m)) := by
  decide
private lemma lowNbr_diag_mask_split :
    ∀ (a b : Fin 16) (c : Fin 2),
      let m := a.1 * 32 + b.1 * 2 + c.1
      1 ≤ countBitsAux 9 m →
        min (countBitsAux 9 m + 3) 11 ≤ countBitsAux 36 (unionMaskAux lowNbrMaskDiag 9 m) := by
  decide
private lemma card_biUnion_mask_eq {M : ℕ} {dom : Finset (Fin 6 × Fin 6)}
    {vec : Fin M → Fin 6 × Fin 6} (hinj : Function.Injective vec)
    (hmem : ∀ p ∈ dom, ∃ i : Fin M, vec i = p)
    (nbr : Fin 6 × Fin 6 → Finset (Fin 6 × Fin 6))
    {B : Finset (Fin 6 × Fin 6)} (hB : B ⊆ dom) :
    let I : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ vec i ∈ B
    countBitsAux M (bitMask I) = #B ∧
      countBitsAux 36
        (unionMaskAux (fun i ↦ bitMask ((nbr (vec i)).image finProdFinEquiv)) M (bitMask I)) =
        #(B.biUnion nbr) := by
  intro I
  have hI_img : I.image vec = B := by
    ext p; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hpB ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hmem p (hB hpB); exact ⟨i, hpB, rfl⟩
  have hbi_eq : (B.biUnion nbr).image finProdFinEquiv =
      I.biUnion (fun i ↦ (nbr (vec i)).image finProdFinEquiv) := by
    rw [← hI_img, Finset.biUnion_image, Finset.image_biUnion]
  have hfilt : (I.filter fun i : Fin M ↦ i.1 < M) = I :=
    Finset.filter_true_of_mem fun i _ ↦ i.2
  refine ⟨?_, ?_⟩
  · simpa [← hI_img, Finset.card_image_of_injective _ hinj] using countBitsAux_bitMask I M le_rfl
  · rw [unionMaskAux_bitMask _ I M le_rfl, hfilt, ← hbi_eq, countBitsAux_bitMask _ 36 le_rfl,
      Finset.filter_true_of_mem (fun x _ ↦ x.2),
      Finset.card_image_of_injective _ finProdFinEquiv.injective]
private lemma card_upPairs_biUnion_bulk_bounds {B : Finset (Fin 6 × Fin 6)} (hB : B ⊆ lowBulk) :
    (1 ≤ #B → 9 ≤ #(B.biUnion fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2)) ∧
    (2 ≤ #B → 12 ≤ #(B.biUnion fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2)) := by
  obtain ⟨hc, hu⟩ := card_biUnion_mask_eq lowBulkVec_inj (fun _ h ↦ mem_lowBulk_iff_exists.mp h)
    (fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2) hB
  let I : Finset (Fin 10) := Finset.univ.filter fun i : Fin 10 ↦ lowBulkVec i ∈ B
  have hfn : (fun i ↦ bitMask (((fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2)
      (lowBulkVec i)).image finProdFinEquiv)) = upNbrMaskBulk :=
    funext fun i ↦ (upNbrMaskBulk_eq i).symm
  rw [hfn] at hu; rw [← hc, ← hu]
  have hm_lt : bitMask I < 1024 := bitMask_lt I
  have hm : bitMask I = (bitMask I / 64) * 64 + ((bitMask I % 64) / 4) * 4 + bitMask I % 4 := by
    omega
  rw [hm]; exact upNbr_bulk_mask_split ⟨bitMask I / 64, by omega⟩ ⟨(bitMask I % 64) / 4, by omega⟩
    ⟨bitMask I % 4, by omega⟩
private lemma card_upPairs_biUnion_diag_bounds {B : Finset (Fin 6 × Fin 6)} (hB : B ⊆ lowDiag5)
    (hB1 : 1 ≤ #B) :
    min (#B + 3) 11 ≤ #(B.biUnion fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2) := by
  obtain ⟨hc, hu⟩ := card_biUnion_mask_eq lowDiag5Vec_inj (fun _ h ↦ mem_lowDiag5_iff_exists.mp h)
    (fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2) hB
  let I : Finset (Fin 9) := Finset.univ.filter fun i : Fin 9 ↦ lowDiag5Vec i ∈ B
  have hfn : (fun i ↦ bitMask (((fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2)
      (lowDiag5Vec i)).image finProdFinEquiv)) = upNbrMaskDiag :=
    funext fun i ↦ (upNbrMaskDiag_eq i).symm
  rw [hfn] at hu; rw [← hc, ← hu]
  have hm_lt : bitMask I < 512 := bitMask_lt I
  have hm : bitMask I = (bitMask I / 32) * 32 + ((bitMask I % 32) / 2) * 2 + bitMask I % 2 := by
    omega
  have hm1 : 1 ≤ countBitsAux 9 (bitMask I) := by rw [hc]; exact hB1
  rw [hm] at hm1 ⊢
  exact upNbr_diag_mask_split ⟨bitMask I / 32, by omega⟩ ⟨(bitMask I % 32) / 2, by omega⟩
    ⟨bitMask I % 2, by omega⟩ hm1
private lemma card_lowPairs_biUnion_bulk_bounds {B : Finset (Fin 6 × Fin 6)} (hB : B ⊆ upBulk) :
    (1 ≤ #B → 9 ≤ #(B.biUnion fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2)) ∧
    (2 ≤ #B → 12 ≤ #(B.biUnion fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2)) := by
  obtain ⟨hc, hu⟩ := card_biUnion_mask_eq upBulkVec_inj (fun _ h ↦ mem_upBulk_iff_exists.mp h)
    (fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2) hB
  let I : Finset (Fin 10) := Finset.univ.filter fun i : Fin 10 ↦ upBulkVec i ∈ B
  have hfn : (fun i ↦ bitMask (((fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2)
      (upBulkVec i)).image finProdFinEquiv)) = lowNbrMaskBulk :=
    funext fun i ↦ (lowNbrMaskBulk_eq i).symm
  rw [hfn] at hu; rw [← hc, ← hu]
  have hm_lt : bitMask I < 1024 := bitMask_lt I
  have hm : bitMask I = (bitMask I / 64) * 64 + ((bitMask I % 64) / 4) * 4 + bitMask I % 4 := by
    omega
  rw [hm]; exact lowNbr_bulk_mask_split ⟨bitMask I / 64, by omega⟩ ⟨(bitMask I % 64) / 4, by omega⟩
    ⟨bitMask I % 4, by omega⟩
private lemma card_lowPairs_biUnion_diag_bounds {B : Finset (Fin 6 × Fin 6)} (hB : B ⊆ upDiag5)
    (hB1 : 1 ≤ #B) :
    min (#B + 3) 11 ≤ #(B.biUnion fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2) := by
  obtain ⟨hc, hu⟩ := card_biUnion_mask_eq upDiag5Vec_inj (fun _ h ↦ mem_upDiag5_iff_exists.mp h)
    (fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2) hB
  let I : Finset (Fin 9) := Finset.univ.filter fun i : Fin 9 ↦ upDiag5Vec i ∈ B
  have hfn : (fun i ↦ bitMask (((fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2)
      (upDiag5Vec i)).image finProdFinEquiv)) = lowNbrMaskDiag :=
    funext fun i ↦ (lowNbrMaskDiag_eq i).symm
  rw [hfn] at hu; rw [← hc, ← hu]
  have hm_lt : bitMask I < 512 := bitMask_lt I
  have hm : bitMask I = (bitMask I / 32) * 32 + ((bitMask I % 32) / 2) * 2 + bitMask I % 2 := by
    omega
  have hm1 : 1 ≤ countBitsAux 9 (bitMask I) := by rw [hc]; exact hB1
  rw [hm] at hm1 ⊢
  exact lowNbr_diag_mask_split ⟨bitMask I / 32, by omega⟩ ⟨(bitMask I % 32) / 2, by omega⟩
    ⟨bitMask I % 2, by omega⟩ hm1
/-- Hall expansion bound on upper-triangle neighborhoods of nonempty subsets of `lowDom`. -/
lemma card_upPairs_biUnion_dom_bounds {B : Finset (Fin 6 × Fin 6)} (hB : B ⊆ lowDom)
    (hB1 : 1 ≤ #B) :
    min (#B + 2) 11 ≤ #(B.biUnion fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2) := by
  let B₁ := B ∩ lowBulk; let B₂ := B \ lowBulk
  have hB_eq : B₁ ∪ B₂ = B := by
    ext x; simp only [B₁, B₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj12 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hcard_eq : #B = #B₁ + #B₂ := by
    rw [← hB_eq, Finset.card_union_of_disjoint hdisj12]
  have hB₁_sub : B₁ ⊆ lowBulk := Finset.inter_subset_right
  have hB₂_sub : B₂ ⊆ lowDiag5 := fun p hp ↦ by
    obtain ⟨hpB, hpNot⟩ := Finset.mem_sdiff.mp hp
    have hpD := (Finset.mem_filter.mp (hB hpB)).2
    simp only [lowBulk, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hpNot
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpD.1, hpD.2.1, by omega⟩
  have hsub₁ : (B₁.biUnion fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2) ⊆
      (B.biUnion fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2) :=
    Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_left
  have hsub₂ : (B₂.biUnion fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2) ⊆
      (B.biUnion fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2) :=
    Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset
  rcases lt_or_ge #B₁ 2 with h1_lt2 | h1_ge2
  · rcases Nat.eq_zero_or_pos #B₁ with h1_0 | h1_pos
    · have h2_pos : 1 ≤ #B₂ := by omega
      have hb2 := card_upPairs_biUnion_diag_bounds hB₂_sub h2_pos
      have hle2 := Finset.card_le_card hsub₂
      omega
    · have hb1 := (card_upPairs_biUnion_bulk_bounds hB₁_sub).1 h1_pos
      have hle1 := Finset.card_le_card hsub₁
      rcases lt_or_ge #B₂ 7 with h2_lt7 | h2_ge7
      · omega
      · have hb2 := card_upPairs_biUnion_diag_bounds hB₂_sub (by omega)
        have hle2 := Finset.card_le_card hsub₂
        omega
  · have hb1 := (card_upPairs_biUnion_bulk_bounds hB₁_sub).2 h1_ge2
    have hle1 := Finset.card_le_card hsub₁
    omega

/-- Hall expansion bound on lower-triangle neighborhoods of nonempty subsets of `upDom`. -/
lemma card_lowPairs_biUnion_dom_bounds {B : Finset (Fin 6 × Fin 6)} (hB : B ⊆ upDom)
    (hB1 : 1 ≤ #B) :
    min (#B + 2) 11 ≤ #(B.biUnion fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2) := by
  let B₁ := B ∩ upBulk; let B₂ := B \ upBulk
  have hB_eq : B₁ ∪ B₂ = B := by
    ext x; simp only [B₁, B₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj12 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hcard_eq : #B = #B₁ + #B₂ := by
    rw [← hB_eq, Finset.card_union_of_disjoint hdisj12]
  have hB₁_sub : B₁ ⊆ upBulk := Finset.inter_subset_right
  have hB₂_sub : B₂ ⊆ upDiag5 := fun q hq ↦ by
    obtain ⟨hqB, hqNot⟩ := Finset.mem_sdiff.mp hq
    have hqD := (Finset.mem_filter.mp (hB hqB)).2
    simp only [upBulk, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hqNot
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqD.1, hqD.2.1, by omega⟩
  have hsub₁ : (B₁.biUnion fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2) ⊆
      (B.biUnion fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2) :=
    Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_left
  have hsub₂ : (B₂.biUnion fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2) ⊆
      (B.biUnion fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2) :=
    Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset
  rcases lt_or_ge #B₁ 2 with h1_lt2 | h1_ge2
  · rcases Nat.eq_zero_or_pos #B₁ with h1_0 | h1_pos
    · have h2_pos : 1 ≤ #B₂ := by omega
      have hb2 := card_lowPairs_biUnion_diag_bounds hB₂_sub h2_pos
      have hle2 := Finset.card_le_card hsub₂
      omega
    · have hb1 := (card_lowPairs_biUnion_bulk_bounds hB₁_sub).1 h1_pos
      have hle1 := Finset.card_le_card hsub₁
      rcases lt_or_ge #B₂ 7 with h2_lt7 | h2_ge7
      · omega
      · have hb2 := card_lowPairs_biUnion_diag_bounds hB₂_sub (by omega)
        have hle2 := Finset.card_le_card hsub₂
        omega
  · have hb1 := (card_lowPairs_biUnion_bulk_bounds hB₁_sub).2 h1_ge2
    have hle1 := Finset.card_le_card hsub₁
    omega

/-- Existence of an integer strictly exceeding `r ^ (1 / 3)`. -/
theorem exists_lt_cube (r : ℕ) : ∃ m : ℕ, r < m ^ 3 :=
  ⟨r + 1, by induction r with | zero => decide | succ k ih => nlinarith⟩

/-- Integer cube root $\lfloor r^{1/3} \rfloor$ on `ℕ`. -/
def natCbrt (r : ℕ) : ℕ := Nat.find (exists_lt_cube r) - 1
private lemma natCbrt_find_pos (r : ℕ) : 0 < Nat.find (exists_lt_cube r) := by
  have hspec := Nat.find_spec (exists_lt_cube r)
  by_contra h0; have heq : Nat.find (exists_lt_cube r) = 0 := by omega
  simp [heq] at hspec

/-- Lower bound `(natCbrt r) ^ 3 ≤ r`. -/
theorem natCbrt_cube_le (r : ℕ) : natCbrt r ^ 3 ≤ r := by
  have hlt := Nat.find_min (exists_lt_cube r) (Nat.sub_lt (natCbrt_find_pos r) Nat.one_pos)
  dsimp only [natCbrt]; omega

/-- Upper bound `r < (natCbrt r + 1) ^ 3`. -/
theorem lt_succ_natCbrt_cube (r : ℕ) : r < (natCbrt r + 1) ^ 3 := by
  have hspec := Nat.find_spec (exists_lt_cube r)
  dsimp only [natCbrt]; rwa [Nat.sub_add_cancel (natCbrt_find_pos r)]

/-- `natCbrt r → ∞` as `r → ∞`. -/
theorem tendsto_natCbrt_atTop : Tendsto natCbrt atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b; refine ⟨b ^ 3, fun r hr ↦ ?_⟩
  have hlt := lt_succ_natCbrt_cube r; by_contra hlt_b
  have hpow : (natCbrt r + 1) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega

end GridHallMatching

end Papers.arxiv_2105_02591
