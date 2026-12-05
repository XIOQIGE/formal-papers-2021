module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Linearly ordered coarse
   spaces", arXiv:2110.01377 (v1), https://arxiv.org/abs/2110.01377. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_01377.Defs

/-!
# Linearly Ordered Coarse Spaces: Maximal Locally Convex Structure and Universal Local Finiteness

This module formalizes, under standard Lean axioms, Section 2, Example 2 and the Section 3
coincidence with the universal locally finite coarse structure on `ℕ` from Igor Protasov,
*Linearly ordered coarse spaces* (`arXiv:2110.01377v1`).

Given a nonempty linearly ordered set `X`, we define admissible order-convex set-valued maps
(`Papers.arxiv_2110_01377.IsAdmissibleConvexMap`), their associated relations (`relOfMap`), the
coarse base `maxLocallyConvexBase X`, and the maximal locally convex coarse structure
`maxLocallyConvexCoarse X` (`↑ℰ_≤`) compatible with `@orderBornology X _ _`. We prove coarse
connectedness, bornology compatibility, local convexity, order compatibility, and maximality among
connected order-compatible coarse structures sharing `@orderBornology X _ _`, together with the
comparison `minLocallyConvexCoarse X ≤ maxLocallyConvexCoarse X` and the `ℤ` counterexample
`phiNeg` demonstrating why `∀ x, x ∈ φ x` is required in Example 2. On `ℕ`, we construct the
universal locally finite coarse structure `univLocallyFiniteCoarse`, prove its coincidence with
`maxLocallyConvexCoarse ℕ`, establish compatibility with `Bornology.cofinite` and controlledness
of the unit-step entourage, and deduce strict separation
`minLocallyConvexCoarse ℕ < maxLocallyConvexCoarse ℕ`.

## Main declarations

- `Papers.arxiv_2110_01377.IsAdmissibleConvexMap`, `Papers.arxiv_2110_01377.relOfMap`,
  `Papers.arxiv_2110_01377.maxLocallyConvexBase`,
  `Papers.arxiv_2110_01377.maxLocallyConvexCoarse`: the strongest locally convex coarse
  structure `↑ℰ_≤` compatible with `@orderBornology X _ _` on a nonempty linearly ordered set `X`.
- `Papers.arxiv_2110_01377.le_maxLocallyConvexCoarse_of_isCompatibleBornology`,
  `Papers.arxiv_2110_01377.minLocallyConvexCoarse_le_maxLocallyConvexCoarse`: maximality of
  `maxLocallyConvexCoarse X` among connected order-compatible coarse structures compatible with
  `@orderBornology X _ _`.
- `Papers.arxiv_2110_01377.phiNeg`,
  `Papers.arxiv_2110_01377.phiNeg_satisfies_source_conditions`,
  `Papers.arxiv_2110_01377.not_isAdmissibleConvexMap_phiNeg`,
  `Papers.arxiv_2110_01377.not_isControlled_relOfMap_phiNeg`: explicit counterexample on `ℤ`
  showing why `∀ x, x ∈ φ x` is required in Example 2.
- `Papers.arxiv_2110_01377.IsLocallyFiniteRel`,
  `Papers.arxiv_2110_01377.univLocallyFiniteCoarse`,
  `Papers.arxiv_2110_01377.maxLocallyConvexCoarse_nat_eq_univLocallyFiniteCoarse`,
  `Papers.arxiv_2110_01377.isCompatibleBornology_maxLocallyConvexCoarse_nat_cofinite`,
  `Papers.arxiv_2110_01377.isControlled_step_univLocallyFiniteCoarse`,
  `Papers.arxiv_2110_01377.minLocallyConvexCoarse_lt_maxLocallyConvexCoarse_nat`: coincidence
  of `maxLocallyConvexCoarse ℕ` with the universal locally finite coarse structure on `ℕ` and
  strict separation from `minLocallyConvexCoarse ℕ`.

## Source correspondence

- Section 2, Example 2 (`main.tex`, lines 287–296): `IsAdmissibleConvexMap`, `relOfMap`,
  `maxLocallyConvexBase`, `maxLocallyConvexCoarse`, `isBase_maxLocallyConvexCoarse`,
  `isConnected_maxLocallyConvexCoarse`, `isCompatibleBornology_maxLocallyConvexCoarse`,
  `isLocallyConvex_maxLocallyConvexCoarse`, `isOrderCompatible_maxLocallyConvexCoarse`,
  `le_maxLocallyConvexCoarse_of_isCompatibleBornology`,
  `minLocallyConvexCoarse_le_maxLocallyConvexCoarse`.
- Section 3 (`main.tex`, lines 388–390): `IsLocallyFiniteRel`, `univLocallyFiniteCoarse`,
  `isConnected_univLocallyFiniteCoarse`, `isCompatibleBornology_univLocallyFiniteCoarse`,
  `maxLocallyConvexCoarse_nat_eq_univLocallyFiniteCoarse`,
  `isCompatibleBornology_maxLocallyConvexCoarse_nat_cofinite`,
  `isControlled_step_univLocallyFiniteCoarse`,
  `minLocallyConvexCoarse_lt_maxLocallyConvexCoarse_nat`.

## Formalization Notes

- Section 2, Example 2 (`main.tex`, lines 290–295, `arXiv:2110.01377v1`) defines the family `Φ`
  of maps `φ : X → 𝒞_≤` without requiring `x ∈ φ(x)` for all `x ∈ X`. Without `x ∈ φ(x)`, the map
  `φ(n) = {-n}` on `ℤ` satisfies all literally stated boundedness, convexity, image-boundedness,
  and preimage-boundedness conditions (`phiNeg_satisfies_source_conditions`), yet `E_φ` is not
  controlled in any order-compatible coarse structure on `ℤ` compatible with
  `@orderBornology ℤ _ _` (`not_isControlled_relOfMap_phiNeg`). Requiring `∀ x, x ∈ φ x` in
  `IsAdmissibleConvexMap` repairs Example 2 so that `{E_φ : φ ∈ Φ}` contains the diagonal and
  forms a base for `↑ℰ_≤`.
-/

public section

namespace Papers.arxiv_2110_01377

open CoarseSpace Set
open scoped SetRel

/-! ### 1. Maximal Locally Convex Coarse Structure (`↑ℰ_≤`) -/

section MaxLocallyConvexCoarse

/-- Admissibility conditions for a set-valued map `φ : X → Set X` on a linear order `X` to
generate a basic entourage of the maximal locally convex coarse structure compatible with the
interval bornology: each `φ x` contains `x`, is order-bounded and order-connected, and `φ` maps
bounded closed intervals to bounded unions and pulls back bounded closed intervals to bounded
sets. -/
def IsAdmissibleConvexMap {X : Type*} [LinearOrder X] (φ : X → Set X) : Prop :=
  (∀ x : X, x ∈ φ x) ∧
  (∀ x : X, BddBelow (φ x) ∧ BddAbove (φ x)) ∧
  (∀ x : X, (φ x).OrdConnected) ∧
  (∀ a b : X, BddBelow (⋃ x ∈ Set.Icc a b, φ x) ∧ BddAbove (⋃ x ∈ Set.Icc a b, φ x)) ∧
  (∀ a b : X,
    BddBelow {x : X | (φ x ∩ Set.Icc a b).Nonempty} ∧
      BddAbove {x : X | (φ x ∩ Set.Icc a b).Nonempty})

/-- Definitional unfolding of `IsAdmissibleConvexMap`. -/
theorem isAdmissibleConvexMap_def {X : Type*} [LinearOrder X] (φ : X → Set X) :
    IsAdmissibleConvexMap φ ↔
      (∀ x : X, x ∈ φ x) ∧
      (∀ x : X, BddBelow (φ x) ∧ BddAbove (φ x)) ∧
      (∀ x : X, (φ x).OrdConnected) ∧
      (∀ a b : X, BddBelow (⋃ x ∈ Set.Icc a b, φ x) ∧ BddAbove (⋃ x ∈ Set.Icc a b, φ x)) ∧
      (∀ a b : X,
        BddBelow {x : X | (φ x ∩ Set.Icc a b).Nonempty} ∧
          BddAbove {x : X | (φ x ∩ Set.Icc a b).Nonempty}) :=
  .rfl

/-- The binary relation `E_φ = {(x, y) | y ∈ φ x}` associated with a map `φ : X → Set X`. -/
@[expose] def relOfMap {X : Type*} (φ : X → Set X) : SetRel X X :=
  {p : X × X | p.2 ∈ φ p.1}

/-- Definitional unfolding of `relOfMap`. -/
theorem relOfMap_def {X : Type*} (φ : X → Set X) :
    relOfMap φ = {p : X × X | p.2 ∈ φ p.1} :=
  rfl

/-- Membership characterization for `relOfMap`. -/
@[simp] theorem mem_relOfMap_iff {X : Type*} {φ : X → Set X} {p : X × X} :
    p ∈ relOfMap φ ↔ p.2 ∈ φ p.1 :=
  Iff.rfl

/-- The singleton slice `(relOfMap φ).image {x}` equals `φ x`. -/
@[simp] theorem image_singleton_relOfMap {X : Type*} (φ : X → Set X) (x : X) :
    (relOfMap φ).image {x} = φ x := by
  ext y
  simp

private lemma ordConnected_union_of_mem {X : Type*} [LinearOrder X] {s t : Set X} {x : X}
    (hs : s.OrdConnected) (ht : t.OrdConnected) (hxs : x ∈ s) (hxt : x ∈ t) :
    (s ∪ t).OrdConnected := by
  refine ⟨fun u hu v hv z hz ↦ ?_⟩
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hs.out hu hv hz)
  · rcases le_total z x with hzx | hxz
    · exact Or.inl (hs.out hu hxs ⟨hz.1, hzx⟩)
    · exact Or.inr (ht.out hxt hv ⟨hxz, hz.2⟩)
  · rcases le_total z x with hzx | hxz
    · exact Or.inr (ht.out hu hxt ⟨hz.1, hzx⟩)
    · exact Or.inl (hs.out hxs hv ⟨hxz, hz.2⟩)
  · exact Or.inr (ht.out hu hv hz)

private lemma isAdmissibleConvexMap_singleton {X : Type*} [LinearOrder X] :
    IsAdmissibleConvexMap (fun x : X ↦ {x}) := by
  refine ⟨fun x ↦ mem_singleton x, fun x ↦ ⟨bddBelow_singleton, bddAbove_singleton⟩,
    fun _ ↦ Set.ordConnected_singleton, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have hsub : (⋃ x ∈ Set.Icc a b, ({x} : Set X)) ⊆ Set.Icc a b :=
      iUnion₂_subset fun x hx ↦ singleton_subset_iff.mpr hx
    exact ⟨bddBelow_Icc.mono hsub, bddAbove_Icc.mono hsub⟩
  · have hsub : {x : X | (({x} : Set X) ∩ Set.Icc a b).Nonempty} ⊆ Set.Icc a b := by
      rintro x ⟨y, hy1, hy2⟩
      rw [mem_singleton_iff] at hy1
      exact hy1 ▸ hy2
    exact ⟨bddBelow_Icc.mono hsub, bddAbove_Icc.mono hsub⟩

private lemma isAdmissibleConvexMap_union {X : Type*} [LinearOrder X] {φ₁ φ₂ : X → Set X}
    (h₁ : IsAdmissibleConvexMap φ₁) (h₂ : IsAdmissibleConvexMap φ₂) :
    IsAdmissibleConvexMap (fun x ↦ φ₁ x ∪ φ₂ x) := by
  refine ⟨fun x ↦ Or.inl (h₁.1 x),
    fun x ↦ ⟨(h₁.2.1 x).1.union (h₂.2.1 x).1, (h₁.2.1 x).2.union (h₂.2.1 x).2⟩,
    fun x ↦ ordConnected_union_of_mem (h₁.2.2.1 x) (h₂.2.2.1 x) (h₁.1 x) (h₂.1 x),
    fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have heq : (⋃ x ∈ Set.Icc a b, φ₁ x ∪ φ₂ x) =
        (⋃ x ∈ Set.Icc a b, φ₁ x) ∪ (⋃ x ∈ Set.Icc a b, φ₂ x) := by
      ext y
      simp only [mem_iUnion, mem_union, exists_prop]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy.elim (fun h ↦ Or.inl ⟨x, hx, h⟩)
        (fun h ↦ Or.inr ⟨x, hx, h⟩),
        fun h ↦ h.elim (fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, Or.inl hy⟩)
          (fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, Or.inr hy⟩)⟩
    rw [heq]
    exact ⟨(h₁.2.2.2.1 a b).1.union (h₂.2.2.2.1 a b).1,
      (h₁.2.2.2.1 a b).2.union (h₂.2.2.2.1 a b).2⟩
  · have heq : {x : X | ((φ₁ x ∪ φ₂ x) ∩ Set.Icc a b).Nonempty} =
        {x : X | (φ₁ x ∩ Set.Icc a b).Nonempty} ∪
          {x : X | (φ₂ x ∩ Set.Icc a b).Nonempty} := by
      ext x
      simp only [mem_ofPred_eq, mem_union, Set.Nonempty, mem_inter_iff]
      exact ⟨fun ⟨y, hy, hyab⟩ ↦ hy.elim (fun h ↦ Or.inl ⟨y, h, hyab⟩)
        (fun h ↦ Or.inr ⟨y, h, hyab⟩),
        fun h ↦ h.elim (fun ⟨y, h, hyab⟩ ↦ ⟨y, Or.inl h, hyab⟩)
          (fun ⟨y, h, hyab⟩ ↦ ⟨y, Or.inr h, hyab⟩)⟩
    rw [heq]
    exact ⟨(h₁.2.2.2.2 a b).1.union (h₂.2.2.2.2 a b).1,
      (h₁.2.2.2.2 a b).2.union (h₂.2.2.2.2 a b).2⟩

private lemma isAdmissibleConvexMap_inv {X : Type*} [LinearOrder X] {φ : X → Set X}
    (hφ : IsAdmissibleConvexMap φ) :
    ∃ ψ : X → Set X, IsAdmissibleConvexMap ψ ∧ (relOfMap φ).inv ⊆ relOfMap ψ := by
  let ψ : X → Set X := fun x ↦
    {z : X | ∃ y₁ : X, x ∈ φ y₁ ∧ ∃ y₂ : X, x ∈ φ y₂ ∧ y₁ ≤ z ∧ z ≤ y₂}
  refine ⟨ψ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    exact ⟨x, hφ.1 x, x, hφ.1 x, le_rfl, le_rfl⟩
  · intro x
    obtain ⟨u, hu⟩ := (hφ.2.2.2.2 x x).1
    obtain ⟨v, hv⟩ := (hφ.2.2.2.2 x x).2
    have hmem : ∀ y : X, x ∈ φ y → y ∈ {w : X | (φ w ∩ Set.Icc x x).Nonempty} :=
      fun y hy ↦ ⟨x, hy, le_rfl, le_rfl⟩
    exact ⟨⟨u, fun z ⟨y₁, hy₁, _, _, hy₁z, _⟩ ↦ (hu (hmem y₁ hy₁)).trans hy₁z⟩,
      ⟨v, fun z ⟨_, _, y₂, hy₂, _, hzy₂⟩ ↦ hzy₂.trans (hv (hmem y₂ hy₂))⟩⟩
  · intro x
    refine ⟨fun z₁ ⟨y₁, hy₁, _, _, hy₁z₁, _⟩ z₂ ⟨_, _, y₂, hy₂, _, hz₂y₂⟩ z hz ↦ ?_⟩
    exact ⟨y₁, hy₁, y₂, hy₂, hy₁z₁.trans hz.1, hz.2.trans hz₂y₂⟩
  · intro a b
    obtain ⟨u, hu⟩ := (hφ.2.2.2.2 a b).1
    obtain ⟨v, hv⟩ := (hφ.2.2.2.2 a b).2
    refine ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩
    · rintro z ⟨_, ⟨x, rfl⟩, _, ⟨hxab, rfl⟩, y₁, hy₁, _, _, hy₁z, _⟩
      exact (hu ⟨x, hy₁, hxab⟩).trans hy₁z
    · rintro z ⟨_, ⟨x, rfl⟩, _, ⟨hxab, rfl⟩, _, _, y₂, hy₂, _, hzy₂⟩
      exact hzy₂.trans (hv ⟨x, hy₂, hxab⟩)
  · intro a b
    let T : Set X := {y : X | (φ y ∩ Set.Icc a b).Nonempty}
    obtain ⟨c, hc⟩ := (hφ.2.2.2.2 a b).1
    obtain ⟨d, hd⟩ := (hφ.2.2.2.2 a b).2
    obtain ⟨u, hu⟩ := (hφ.2.2.2.1 c d).1
    obtain ⟨v, hv⟩ := (hφ.2.2.2.1 c d).2
    have hmemU : ∀ {x y : X}, y ∈ T → x ∈ φ y → x ∈ ⋃ w ∈ Set.Icc c d, φ w :=
      fun hy hx ↦ mem_iUnion₂.mpr ⟨_, ⟨hc hy, hd hy⟩, hx⟩
    have hbound : ∀ x : X, (ψ x ∩ Set.Icc a b).Nonempty →
        min a u ≤ x ∧ x ≤ max b v := by
      rintro x ⟨z, ⟨y₁, hy₁, y₂, hy₂, hy₁z, hzy₂⟩, hza, hzb⟩
      rcases lt_trichotomy x a with hxa | rfl | hax
      · have ha_mem : a ∈ φ y₂ :=
          (hφ.2.2.1 y₂).out hy₂ (hφ.1 y₂) ⟨hxa.le, hza.trans hzy₂⟩
        have hy₂T : y₂ ∈ T := ⟨a, ha_mem, le_rfl, hza.trans hzb⟩
        exact ⟨min_le_of_right_le (hu (hmemU hy₂T hy₂)),
          le_max_of_le_right (hv (hmemU hy₂T hy₂))⟩
      · exact ⟨min_le_left x u, le_max_of_le_left (hza.trans hzb)⟩
      · rcases le_or_gt x b with hxb | hbx
        · exact ⟨min_le_of_left_le hax.le, le_max_of_le_left hxb⟩
        · have hb_mem : b ∈ φ y₁ :=
            (hφ.2.2.1 y₁).out (hφ.1 y₁) hy₁ ⟨hy₁z.trans hzb, hbx.le⟩
          have hy₁T : y₁ ∈ T := ⟨b, hb_mem, hza.trans hzb, le_rfl⟩
          exact ⟨min_le_of_right_le (hu (hmemU hy₁T hy₁)),
            le_max_of_le_right (hv (hmemU hy₁T hy₁))⟩
    exact ⟨⟨min a u, fun x hx ↦ (hbound x hx).1⟩, ⟨max b v, fun x hx ↦ (hbound x hx).2⟩⟩
  · rintro ⟨x, y⟩ hxy
    exact ⟨y, hxy, y, hxy, le_rfl, le_rfl⟩

private lemma isAdmissibleConvexMap_comp {X : Type*} [LinearOrder X] {φ₁ φ₂ : X → Set X}
    (h₁ : IsAdmissibleConvexMap φ₁) (h₂ : IsAdmissibleConvexMap φ₂) :
    ∃ ψ : X → Set X, IsAdmissibleConvexMap ψ ∧
      relOfMap φ₁ ○ relOfMap φ₂ ⊆ relOfMap ψ := by
  let ψ : X → Set X := fun x ↦
    {z : X | ∃ y₁ ∈ φ₁ x, ∃ u ∈ φ₂ y₁, ∃ y₂ ∈ φ₁ x, ∃ v ∈ φ₂ y₂, u ≤ z ∧ z ≤ v}
  refine ⟨ψ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    exact ⟨x, h₁.1 x, x, h₂.1 x, x, h₁.1 x, x, h₂.1 x, le_rfl, le_rfl⟩
  · intro x
    obtain ⟨c, hc⟩ := (h₁.2.1 x).1
    obtain ⟨d, hd⟩ := (h₁.2.1 x).2
    obtain ⟨u₀, hu₀⟩ := (h₂.2.2.2.1 c d).1
    obtain ⟨v₀, hv₀⟩ := (h₂.2.2.2.1 c d).2
    refine ⟨⟨u₀, ?_⟩, ⟨v₀, ?_⟩⟩
    · rintro z ⟨y₁, hy₁, u, hu, _, _, _, _, huz, _⟩
      exact (hu₀ (mem_iUnion₂.mpr ⟨y₁, ⟨hc hy₁, hd hy₁⟩, hu⟩)).trans huz
    · rintro z ⟨_, _, _, _, y₂, hy₂, v, hv, _, hzv⟩
      exact hzv.trans (hv₀ (mem_iUnion₂.mpr ⟨y₂, ⟨hc hy₂, hd hy₂⟩, hv⟩))
  · intro x
    refine ⟨fun z₁ ⟨y₁, hy₁, u, hu, _, _, _, _, huz₁, _⟩
        z₂ ⟨_, _, _, _, y₂, hy₂, v, hv, _, hz₂v⟩ z hz ↦ ?_⟩
    exact ⟨y₁, hy₁, u, hu, y₂, hy₂, v, hv, huz₁.trans hz.1, hz.2.trans hz₂v⟩
  · intro a b
    obtain ⟨c, hc⟩ := (h₁.2.2.2.1 a b).1
    obtain ⟨d, hd⟩ := (h₁.2.2.2.1 a b).2
    obtain ⟨u₀, hu₀⟩ := (h₂.2.2.2.1 c d).1
    obtain ⟨v₀, hv₀⟩ := (h₂.2.2.2.1 c d).2
    refine ⟨⟨u₀, ?_⟩, ⟨v₀, ?_⟩⟩
    · rintro z ⟨_, ⟨x, rfl⟩, _, ⟨hxab, rfl⟩, y₁, hy₁, u, hu, _, _, _, _, huz, _⟩
      have hy₁cd : y₁ ∈ Set.Icc c d :=
        ⟨hc (mem_iUnion₂.mpr ⟨x, hxab, hy₁⟩), hd (mem_iUnion₂.mpr ⟨x, hxab, hy₁⟩)⟩
      exact (hu₀ (mem_iUnion₂.mpr ⟨y₁, hy₁cd, hu⟩)).trans huz
    · rintro z ⟨_, ⟨x, rfl⟩, _, ⟨hxab, rfl⟩, _, _, _, _, y₂, hy₂, v, hv, _, hzv⟩
      have hy₂cd : y₂ ∈ Set.Icc c d :=
        ⟨hc (mem_iUnion₂.mpr ⟨x, hxab, hy₂⟩), hd (mem_iUnion₂.mpr ⟨x, hxab, hy₂⟩)⟩
      exact hzv.trans (hv₀ (mem_iUnion₂.mpr ⟨y₂, hy₂cd, hv⟩))
  · intro a b
    let T₂ : Set X := {y : X | (φ₂ y ∩ Set.Icc a b).Nonempty}
    obtain ⟨c, hc⟩ := (h₂.2.2.2.2 a b).1
    obtain ⟨d, hd⟩ := (h₂.2.2.2.2 a b).2
    let c' : X := min a c
    let d' : X := max b d
    have hab_sub : Set.Icc a b ⊆ Set.Icc c' d' :=
      Set.Icc_subset_Icc (min_le_left a c) (le_max_left b d)
    have hT₂_sub : T₂ ⊆ Set.Icc c' d' :=
      fun y hy ↦ ⟨(min_le_right a c).trans (hc hy), (hd hy).trans (le_max_right b d)⟩
    have hsub : {x : X | (ψ x ∩ Set.Icc a b).Nonempty} ⊆
        {x : X | (φ₁ x ∩ Set.Icc c' d').Nonempty} := by
      rintro x ⟨z, ⟨y₁, hy₁, u, hu, y₂, hy₂, v, hv, huz, hzv⟩, hza, hzb⟩
      have hab : a ≤ b := hza.trans hzb
      by_cases hy₁_ge : a ≤ y₁
      · by_cases hy₁_le : y₁ ≤ b
        · exact ⟨y₁, hy₁, hab_sub ⟨hy₁_ge, hy₁_le⟩⟩
        · have hb_lt : b < y₁ := lt_of_not_ge hy₁_le
          have hb_mem : b ∈ φ₂ y₁ :=
            (h₂.2.2.1 y₁).out hu (h₂.1 y₁) ⟨huz.trans hzb, hb_lt.le⟩
          exact ⟨y₁, hy₁, hT₂_sub ⟨b, hb_mem, hab, le_rfl⟩⟩
      · have hy₁_lt : y₁ < a := lt_of_not_ge hy₁_ge
        rcases lt_trichotomy y₂ a with hy₂_lt | rfl | ha_lt_y₂
        · have ha_mem : a ∈ φ₂ y₂ :=
            (h₂.2.2.1 y₂).out (h₂.1 y₂) hv ⟨hy₂_lt.le, hza.trans hzv⟩
          exact ⟨y₂, hy₂, hT₂_sub ⟨a, ha_mem, le_rfl, hab⟩⟩
        · exact ⟨y₂, hy₂, hab_sub ⟨le_rfl, hab⟩⟩
        · have ha_mem : a ∈ φ₁ x :=
            (h₁.2.2.1 x).out hy₁ hy₂ ⟨hy₁_lt.le, ha_lt_y₂.le⟩
          exact ⟨a, ha_mem, hab_sub ⟨le_rfl, hab⟩⟩
    exact ⟨(h₁.2.2.2.2 c' d').1.mono hsub, (h₁.2.2.2.2 c' d').2.mono hsub⟩
  · rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    exact ⟨y, hxy, z, hyz, y, hxy, z, hyz, le_rfl, le_rfl⟩

/-- The family of relations `relOfMap φ` indexed by admissible order-convex set-valued maps
`φ : X → Set X` on a linear order `X`. -/
@[expose] def maxLocallyConvexBase (X : Type*) [LinearOrder X] : Set (SetRel X X) :=
  {E : SetRel X X | ∃ φ : X → Set X, IsAdmissibleConvexMap φ ∧ E = relOfMap φ}

/-- Definitional unfolding of `maxLocallyConvexBase`. -/
theorem maxLocallyConvexBase_def (X : Type*) [LinearOrder X] :
    maxLocallyConvexBase X =
      {E : SetRel X X | ∃ φ : X → Set X, IsAdmissibleConvexMap φ ∧ E = relOfMap φ} :=
  rfl

/-- Membership characterization for `maxLocallyConvexBase`. -/
@[simp] theorem mem_maxLocallyConvexBase_iff {X : Type*} [LinearOrder X] {E : SetRel X X} :
    E ∈ maxLocallyConvexBase X ↔
      ∃ φ : X → Set X, IsAdmissibleConvexMap φ ∧ E = relOfMap φ :=
  Iff.rfl

/-- The strongest locally convex coarse structure `↑ℰ_≤` generated by admissible bounded
order-connected maps on a linearly ordered set `X` (compatible with `@orderBornology X _ _` when
`X` is nonempty). -/
@[instance_reducible] def maxLocallyConvexCoarse (X : Type*) [LinearOrder X] : CoarseSpace X :=
  ofBase (maxLocallyConvexBase X)
    ⟨SetRel.id, fun x ↦ {x}, isAdmissibleConvexMap_singleton, by ext ⟨x, y⟩; simp [eq_comm]⟩
    ⟨SetRel.id, ⟨fun x ↦ {x}, isAdmissibleConvexMap_singleton, by ext ⟨x, y⟩; simp [eq_comm]⟩,
      Subset.rfl⟩
    (by
      rintro _ ⟨φ₁, h₁, rfl⟩ _ ⟨φ₂, h₂, rfl⟩
      refine ⟨relOfMap (fun x ↦ φ₁ x ∪ φ₂ x),
        ⟨_, isAdmissibleConvexMap_union h₁ h₂, rfl⟩, ?_⟩
      rintro ⟨x, y⟩ (h | h)
      · exact Or.inl h
      · exact Or.inr h)
    (by
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨ψ, hψ, hsub⟩ := isAdmissibleConvexMap_inv hφ
      exact ⟨relOfMap ψ, ⟨ψ, hψ, rfl⟩, hsub⟩)
    (by
      rintro _ ⟨φ₁, h₁, rfl⟩ _ ⟨φ₂, h₂, rfl⟩
      obtain ⟨ψ, hψ, hsub⟩ := isAdmissibleConvexMap_comp h₁ h₂
      exact ⟨relOfMap ψ, ⟨ψ, hψ, rfl⟩, hsub⟩)

/-- `maxLocallyConvexBase X` is a coarse base for `maxLocallyConvexCoarse X`. -/
theorem isBase_maxLocallyConvexCoarse (X : Type*) [LinearOrder X] :
    @IsBase X (maxLocallyConvexCoarse X) (maxLocallyConvexBase X) :=
  isBase_ofBase _ _ _ _ _

/-- Characterization of controlled entourages in `maxLocallyConvexCoarse X`. -/
@[simp] theorem isControlled_maxLocallyConvexCoarse_iff {X : Type*} [LinearOrder X]
    {E : SetRel X X} :
    @IsControlled X (maxLocallyConvexCoarse X) E ↔
      ∃ φ : X → Set X, IsAdmissibleConvexMap φ ∧ E ⊆ relOfMap φ := by
  let _ : CoarseSpace X := maxLocallyConvexCoarse X
  rw [isBase_iff_isControlled_iff.mp (isBase_maxLocallyConvexCoarse X)]
  exact ⟨fun ⟨_, ⟨φ, hφ, rfl⟩, hsub⟩ ↦ ⟨φ, hφ, hsub⟩,
    fun ⟨φ, hφ, hsub⟩ ↦ ⟨relOfMap φ, ⟨φ, hφ, rfl⟩, hsub⟩⟩

/-- `maxLocallyConvexCoarse X` is coarsely connected. -/
theorem isConnected_maxLocallyConvexCoarse (X : Type*) [LinearOrder X] :
    @IsConnected X (maxLocallyConvexCoarse X) := by
  let _ : CoarseSpace X := maxLocallyConvexCoarse X
  rw [isConnected_iff]
  intro x y
  classical
  let φ : X → Set X := fun z ↦ if z = x then Set.uIcc x y else {z}
  refine isControlled_maxLocallyConvexCoarse_iff.mpr ⟨φ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z
    dsimp only [φ]
    split_ifs with hzx
    · subst hzx; exact Set.left_mem_uIcc
    · exact mem_singleton z
  · intro z
    dsimp only [φ]
    split_ifs
    · rw [Set.uIcc]
      exact ⟨bddBelow_Icc, bddAbove_Icc⟩
    · exact ⟨bddBelow_singleton, bddAbove_singleton⟩
  · intro z
    dsimp only [φ]
    split_ifs
    · exact Set.ordConnected_uIcc
    · exact Set.ordConnected_singleton
  · intro a b
    have hsub : (⋃ z ∈ Set.Icc a b, φ z) ⊆ Set.uIcc x y ∪ Set.Icc a b := by
      rintro w ⟨_, ⟨z, rfl⟩, _, ⟨hzab, rfl⟩, hw⟩
      dsimp only [φ] at hw
      split_ifs at hw
      · exact Or.inl hw
      · rw [mem_singleton_iff] at hw
        exact Or.inr (hw ▸ hzab)
    have huIcc : BddBelow (Set.uIcc x y) ∧ BddAbove (Set.uIcc x y) := by
      rw [Set.uIcc]
      exact ⟨bddBelow_Icc, bddAbove_Icc⟩
    exact ⟨(huIcc.1.union bddBelow_Icc).mono hsub,
      (huIcc.2.union bddAbove_Icc).mono hsub⟩
  · intro a b
    have hsub : {z : X | (φ z ∩ Set.Icc a b).Nonempty} ⊆ insert x (Set.Icc a b) := by
      rintro z ⟨w, hw, hwab⟩
      dsimp only [φ] at hw
      split_ifs at hw with hzx
      · exact Or.inl hzx
      · rw [mem_singleton_iff] at hw
        exact Or.inr (hw ▸ hwab)
    exact ⟨(bddBelow_Icc.insert x).mono hsub, (bddAbove_Icc.insert x).mono hsub⟩
  · rintro ⟨a, b⟩ hab
    rw [mem_singleton_iff] at hab
    cases hab
    simp [φ, Set.right_mem_uIcc]

/-- `maxLocallyConvexCoarse X` is compatible with `@orderBornology X _ _`. -/
theorem isCompatibleBornology_maxLocallyConvexCoarse (X : Type*) [LinearOrder X] [Nonempty X] :
    @IsCompatibleBornology X (maxLocallyConvexCoarse X) (@orderBornology X _ _) := by
  let _ : CoarseSpace X := maxLocallyConvexCoarse X
  rw [isCompatibleBornology_iff_isBounded]
  intro B
  rw [orderBornology_isBounded]
  refine ⟨fun hB ↦ ?_, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_⟩
  · rw [isBounded_def] at hB
    obtain ⟨F, hF, E, hE, hsub⟩ := hB
    obtain ⟨φ, hφ, hE_sub⟩ := isControlled_maxLocallyConvexCoarse_iff.mp hE
    obtain ⟨c, hc⟩ := hF.bddBelow
    obtain ⟨d, hd⟩ := hF.bddAbove
    have hU_sub : B ⊆ ⋃ x ∈ Set.Icc c d, φ x :=
      hsub.trans fun y ⟨x, hx, hxy⟩ ↦ mem_iUnion₂.mpr ⟨x, ⟨hc hx, hd hx⟩, hE_sub hxy⟩
    exact ⟨(hφ.2.2.2.1 c d).1.mono hU_sub, (hφ.2.2.2.1 c d).2.mono hU_sub⟩
  · by_cases hB : B.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hB
      classical
      let φ : X → Set X := fun z ↦ if z = x₀ then Set.Icc a b else {z}
      have hφ_ctrl : IsControlled (relOfMap φ) := by
        refine isControlled_maxLocallyConvexCoarse_iff.mpr ⟨φ, ⟨?_, ?_, ?_, ?_, ?_⟩, Subset.rfl⟩
        · intro z
          dsimp only [φ]
          split_ifs with hzx
          · subst hzx; exact ⟨ha hx₀, hb hx₀⟩
          · exact mem_singleton z
        · intro z
          dsimp only [φ]
          split_ifs
          · exact ⟨bddBelow_Icc, bddAbove_Icc⟩
          · exact ⟨bddBelow_singleton, bddAbove_singleton⟩
        · intro z
          dsimp only [φ]
          split_ifs
          · exact Set.ordConnected_Icc
          · exact Set.ordConnected_singleton
        · intro c d
          have hsub : (⋃ z ∈ Set.Icc c d, φ z) ⊆ Set.Icc a b ∪ Set.Icc c d := by
            rintro w ⟨_, ⟨z, rfl⟩, _, ⟨hzcd, rfl⟩, hw⟩
            dsimp only [φ] at hw
            split_ifs at hw
            · exact Or.inl hw
            · rw [mem_singleton_iff] at hw
              exact Or.inr (hw ▸ hzcd)
          exact ⟨(bddBelow_Icc.union bddBelow_Icc).mono hsub,
            (bddAbove_Icc.union bddAbove_Icc).mono hsub⟩
        · intro c d
          have hsub : {z : X | (φ z ∩ Set.Icc c d).Nonempty} ⊆ insert x₀ (Set.Icc c d) := by
            rintro z ⟨w, hw, hwcd⟩
            dsimp only [φ] at hw
            split_ifs at hw with hzx
            · exact Or.inl hzx
            · rw [mem_singleton_iff] at hw
              exact Or.inr (hw ▸ hwcd)
          exact ⟨(bddBelow_Icc.insert x₀).mono hsub, (bddAbove_Icc.insert x₀).mono hsub⟩
      refine (isBounded_def B).mpr ⟨{x₀}, finite_singleton x₀, relOfMap φ, hφ_ctrl, fun y hy ↦ ?_⟩
      refine ⟨x₀, mem_singleton x₀, ?_⟩
      simp only [mem_relOfMap_iff, φ, ↓reduceIte]
      exact ⟨ha hy, hb hy⟩
    · rw [not_nonempty_iff_eq_empty] at hB
      subst hB
      exact isBounded_empty

/-- `maxLocallyConvexCoarse X` is locally convex. -/
theorem isLocallyConvex_maxLocallyConvexCoarse (X : Type*) [LinearOrder X] :
    @IsLocallyConvex X (maxLocallyConvexCoarse X) _ := by
  let _ : CoarseSpace X := maxLocallyConvexCoarse X
  rw [isLocallyConvex_def]
  refine ⟨maxLocallyConvexBase X, isBase_maxLocallyConvexCoarse X, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩ x
  rw [image_singleton_relOfMap]
  exact hφ.2.2.1 x

/-- `maxLocallyConvexCoarse X` is order-compatible with the linear order on `X`. -/
theorem isOrderCompatible_maxLocallyConvexCoarse (X : Type*) [LinearOrder X] :
    @IsOrderCompatible X (maxLocallyConvexCoarse X) _ :=
  (@isOrderCompatible_iff_isLocallyConvex X (maxLocallyConvexCoarse X) _).mpr
    (isLocallyConvex_maxLocallyConvexCoarse X)

/-- Maximality of `maxLocallyConvexCoarse X`: every coarsely connected, order-compatible coarse
structure `c` on `X` whose bornology agrees with `@orderBornology X _ _` is finer than or equal
to `maxLocallyConvexCoarse X`. -/
theorem le_maxLocallyConvexCoarse_of_isCompatibleBornology {X : Type*} [LinearOrder X]
    [Nonempty X] {c : CoarseSpace X} [hc_conn : @IsConnected X c]
    [hc_ord : @IsOrderCompatible X c _]
    (hc_born : @IsCompatibleBornology X c (@orderBornology X _ _)) :
    c ≤ maxLocallyConvexCoarse X := by
  intro E hE
  obtain ⟨E', hE'_ctrl, hEE', hE'_refl, hE'_symm, hE'_ord⟩ :=
    @IsOrderCompatible.exists_symm_refl_ordConnected X c _ hc_ord E hE
  let φ : X → Set X := fun x ↦ E'.image {x}
  have hcompat := (@isCompatibleBornology_iff_isBounded X c (@orderBornology X _ _)).mp hc_born
  have hIcc_img_bdd : ∀ a b : X,
      BddBelow (E'.image (Set.Icc a b)) ∧ BddAbove (E'.image (Set.Icc a b)) := by
    intro a b
    have hIcc_bdd : @IsBounded X c (Set.Icc a b) :=
      @isBounded_Icc_of_isOrderCompatible X c _ hc_conn hc_ord a b
    have h_img_bdd : @IsBounded X c (E'.image (Set.Icc a b)) :=
      @IsBounded.image_isControlled X c _ _ hIcc_bdd hE'_ctrl
    rw [hcompat, orderBornology_isBounded] at h_img_bdd
    exact h_img_bdd
  refine isControlled_maxLocallyConvexCoarse_iff.mpr ⟨φ, ⟨?_, ?_, hE'_ord, ?_, ?_⟩, ?_⟩
  · intro x
    exact SetRel.mem_image.mpr ⟨x, mem_singleton x, hE'_refl.refl x⟩
  · intro x
    have hx_bdd : @IsBounded X c (E'.image {x}) :=
      @IsBounded.image_isControlled X c _ _ (@isBounded_singleton X c x) hE'_ctrl
    rw [hcompat, orderBornology_isBounded] at hx_bdd
    exact hx_bdd
  · intro a b
    have heq : (⋃ x ∈ Set.Icc a b, φ x) = E'.image (Set.Icc a b) := by
      ext y
      simp only [mem_iUnion, exists_prop, SetRel.mem_image, mem_singleton_iff,
        exists_eq_left, φ]
    rw [heq]
    exact hIcc_img_bdd a b
  · intro a b
    have heq : {x : X | (φ x ∩ Set.Icc a b).Nonempty} = E'.image (Set.Icc a b) := by
      ext x
      simp only [mem_ofPred_eq, Set.Nonempty, mem_inter_iff, SetRel.mem_image,
        mem_singleton_iff, exists_eq_left, φ]
      exact ⟨fun ⟨y, hxy, hyab⟩ ↦ ⟨y, hyab, hE'_symm.symm x y hxy⟩,
        fun ⟨y, hyab, hyx⟩ ↦ ⟨y, hE'_symm.symm y x hyx, hyab⟩⟩
    rw [heq]
    exact hIcc_img_bdd a b
  · rintro ⟨x, y⟩ hxy
    exact SetRel.mem_image.mpr ⟨x, mem_singleton x, hEE' hxy⟩

/-- On any nonempty linearly ordered set `X`, `minLocallyConvexCoarse X` is finer than or equal
to `maxLocallyConvexCoarse X`. -/
theorem minLocallyConvexCoarse_le_maxLocallyConvexCoarse (X : Type*) [LinearOrder X]
    [Nonempty X] :
    minLocallyConvexCoarse X ≤ maxLocallyConvexCoarse X :=
  @le_maxLocallyConvexCoarse_of_isCompatibleBornology X _ _ (minLocallyConvexCoarse X)
    (isConnected_minLocallyConvexCoarse X) (isOrderCompatible_minLocallyConvexCoarse X)
    (isCompatibleBornology_minLocallyConvexCoarse X)

end MaxLocallyConvexCoarse

/-! ### 2. Necessity of Pointwise Reflexivity (`phiNeg`) -/

section ReflexivityCounterexample

/-- The reflection map `n ↦ {-n}` on `ℤ`, whose values are bounded order-connected singletons
that omit `n` for every nonzero integer `n`. -/
@[expose] def phiNeg : ℤ → Set ℤ :=
  fun n ↦ {-n}

/-- Definitional unfolding of `phiNeg`. -/
theorem phiNeg_def : phiNeg = fun n : ℤ ↦ {-n} :=
  rfl

/-- Evaluation of `phiNeg` at `n : ℤ`. -/
@[simp] theorem phiNeg_apply (n : ℤ) : phiNeg n = {-n} :=
  rfl

/-- The map `phiNeg` has bounded order-connected point images on `ℤ`, maps bounded closed
intervals to bounded unions, and pulls back bounded closed intervals to bounded sets. -/
theorem phiNeg_satisfies_source_conditions :
    (∀ n : ℤ, BddBelow (phiNeg n) ∧ BddAbove (phiNeg n)) ∧
    (∀ n : ℤ, (phiNeg n).OrdConnected) ∧
    (∀ a b : ℤ, BddBelow (⋃ x ∈ Set.Icc a b, phiNeg x) ∧
      BddAbove (⋃ x ∈ Set.Icc a b, phiNeg x)) ∧
    (∀ a b : ℤ, BddBelow {x : ℤ | (phiNeg x ∩ Set.Icc a b).Nonempty} ∧
      BddAbove {x : ℤ | (phiNeg x ∩ Set.Icc a b).Nonempty}) := by
  refine ⟨fun _ ↦ ⟨bddBelow_singleton, bddAbove_singleton⟩,
    fun _ ↦ Set.ordConnected_singleton, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have hsub : (⋃ x ∈ Set.Icc a b, phiNeg x) ⊆ Set.Icc (-b) (-a) := by
      rintro y ⟨_, ⟨x, rfl⟩, _, ⟨hxab, rfl⟩, hy⟩
      rw [phiNeg_apply, mem_singleton_iff] at hy
      subst hy
      exact ⟨neg_le_neg hxab.2, neg_le_neg hxab.1⟩
    exact ⟨bddBelow_Icc.mono hsub, bddAbove_Icc.mono hsub⟩
  · have hsub : {x : ℤ | (phiNeg x ∩ Set.Icc a b).Nonempty} ⊆ Set.Icc (-b) (-a) := by
      rintro x ⟨y, hy, hya, hyb⟩
      rw [phiNeg_apply, mem_singleton_iff] at hy
      subst hy
      exact ⟨by omega, by omega⟩
    exact ⟨bddBelow_Icc.mono hsub, bddAbove_Icc.mono hsub⟩

/-- The map `phiNeg` fails `IsAdmissibleConvexMap` because `1 ∉ phiNeg 1`. -/
theorem not_isAdmissibleConvexMap_phiNeg : ¬ IsAdmissibleConvexMap phiNeg := by
  intro h
  have h1 : (1 : ℤ) ∈ phiNeg 1 := h.1 1
  rw [phiNeg_apply, mem_singleton_iff] at h1
  omega

/-- Without `x ∈ φ x`, `relOfMap phiNeg` is not controlled in any order-compatible coarse
structure `c` on `ℤ` whose bornology agrees with `@orderBornology ℤ _ _`. -/
theorem not_isControlled_relOfMap_phiNeg {c : CoarseSpace ℤ}
    (hc_ord : @IsOrderCompatible ℤ c _)
    (hc_born : @IsCompatibleBornology ℤ c (@orderBornology ℤ _ _)) :
    ¬ @IsControlled ℤ c (relOfMap phiNeg) := by
  intro hctrl
  have hL :=
    (@isOrderCompatibleLeft_def ℤ c _).mp ((@isOrderCompatible_iff_left ℤ c _).mp hc_ord)
  obtain ⟨F, hF_ctrl, hFL⟩ := hL hctrl
  have h_inv_bdd : BddBelow (F.inv.image {0}) := by
    have hb : @IsBounded ℤ c (F.inv.image {0}) :=
      @IsBounded.image_isControlled ℤ c _ _ (@isBounded_singleton ℤ c 0)
        (@IsControlled.inv ℤ c _ hF_ctrl)
    have hcompat := (@isCompatibleBornology_iff_isBounded ℤ c (@orderBornology ℤ _ _)).mp hc_born
    rw [hcompat, orderBornology_isBounded] at hb
    exact hb.1
  obtain ⟨M, hM⟩ := h_inv_bdd
  let n : ℤ := max 1 (1 - M)
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (le_max_left 1 (1 - M))
  have hneg_lt_zero : -n < 0 := neg_lt_zero.mpr hn_pos
  have hn_in_slice : n ∈ (relOfMap phiNeg).image {-n} := by
    rw [image_singleton_relOfMap, phiNeg_apply, mem_singleton_iff, neg_neg]
  have h0_mem : (0 : ℤ) ∈ F.image {-n} := by
    by_contra h0_not
    have hlt := hFL hneg_lt_zero h0_not hn_in_slice
    omega
  have hneg_mem : -n ∈ F.inv.image {0} := by
    rw [SetRel.mem_image] at h0_mem ⊢
    obtain ⟨u, hu, hu0⟩ := h0_mem
    rw [mem_singleton_iff] at hu
    subst hu
    exact ⟨0, mem_singleton 0, hu0⟩
  have hle := hM hneg_mem
  have : 1 - M ≤ n := le_max_right 1 (1 - M)
  omega

end ReflexivityCounterexample

/-! ### 3. Universal Locally Finite Coarse Structure on `ℕ` (`↑ℰ_≤` on `ω`) -/

section UnivLocallyFiniteNat

/-- A binary relation `E : SetRel ℕ ℕ` is **locally finite** if every singleton slice
`E.image {n}` and inverse singleton slice `E.inv.image {n}` is finite. -/
def IsLocallyFiniteRel (E : SetRel ℕ ℕ) : Prop :=
  ∀ n : ℕ, (E.image {n}).Finite ∧ (E.inv.image {n}).Finite

/-- Definitional unfolding of `IsLocallyFiniteRel`. -/
theorem isLocallyFiniteRel_def (E : SetRel ℕ ℕ) :
    IsLocallyFiniteRel E ↔ ∀ n : ℕ, (E.image {n}).Finite ∧ (E.inv.image {n}).Finite :=
  .rfl

/-- `IsLocallyFiniteRel E` holds if and only if direct and inverse images of every finite subset
`B : Set ℕ` are finite. -/
theorem isLocallyFiniteRel_iff_forall_finite {E : SetRel ℕ ℕ} :
    IsLocallyFiniteRel E ↔
      ∀ B : Set ℕ, B.Finite → (E.image B).Finite ∧ (E.inv.image B).Finite := by
  refine ⟨fun h B hB ↦ ?_, fun h n ↦ h {n} (finite_singleton n)⟩
  have himg : E.image B = ⋃ n ∈ B, E.image {n} := by
    ext y
    simp
  have hinv : E.inv.image B = ⋃ n ∈ B, E.inv.image {n} := by
    ext y
    simp
  rw [himg, hinv]
  exact ⟨hB.biUnion fun n _ ↦ (h n).1, hB.biUnion fun n _ ↦ (h n).2⟩

/-- The **universal locally finite coarse structure** on `ℕ`, consisting of all relations
`E : SetRel ℕ ℕ` whose forward and backward singleton slices are finite. -/
@[instance_reducible] def univLocallyFiniteCoarse : CoarseSpace ℕ :=
  ofIsControlled {E : SetRel ℕ ℕ | IsLocallyFiniteRel E}
    (fun n ↦ by
      have hid : (SetRel.id : SetRel ℕ ℕ).image {n} = {n} := by
        ext y; simp [eq_comm]
      have hinv : (SetRel.id : SetRel ℕ ℕ).inv.image {n} = {n} := by
        ext y; simp [eq_comm]
      rw [hid, hinv]
      exact ⟨finite_singleton n, finite_singleton n⟩)
    (fun E F hE hFE n ↦
      ⟨(hE n).1.subset fun y ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hFE hxy⟩,
        (hE n).2.subset fun y ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hFE hxy⟩⟩)
    (fun E F hE hF n ↦ by
      have himg : (E ∪ F).image {n} = E.image {n} ∪ F.image {n} := by
        ext y; simp
      have hinv : (E ∪ F).inv.image {n} = E.inv.image {n} ∪ F.inv.image {n} := by
        ext y; simp
      rw [himg, hinv]
      exact ⟨(hE n).1.union (hF n).1, (hE n).2.union (hF n).2⟩)
    (fun E hE n ↦ ⟨(hE n).2, (hE n).1⟩)
    (fun E F hE hF n ↦ by
      have h1 : (E ○ F).image {n} = F.image (E.image {n}) := by
        ext z
        simp only [SetRel.mem_image, mem_singleton_iff, exists_eq_left, SetRel.mem_comp]
      have h2 : (E ○ F).inv.image {n} = E.inv.image (F.inv.image {n}) := by
        ext x
        simp only [SetRel.mem_image, mem_singleton_iff, exists_eq_left, SetRel.mem_inv,
          SetRel.mem_comp]
        exact ⟨fun ⟨y, hxy, hyn⟩ ↦ ⟨y, hyn, hxy⟩, fun ⟨y, hyn, hxy⟩ ↦ ⟨y, hxy, hyn⟩⟩
      rw [h1, h2]
      exact ⟨(isLocallyFiniteRel_iff_forall_finite.mp hF (E.image {n}) (hE n).1).1,
        (isLocallyFiniteRel_iff_forall_finite.mp hE (F.inv.image {n}) (hF n).2).2⟩)

/-- Characterization of controlled entourages in `univLocallyFiniteCoarse`. -/
@[simp] theorem isControlled_univLocallyFiniteCoarse_iff {E : SetRel ℕ ℕ} :
    @IsControlled ℕ univLocallyFiniteCoarse E ↔ IsLocallyFiniteRel E :=
  isControlled_ofIsControlled_iff (P := {E : SetRel ℕ ℕ | IsLocallyFiniteRel E})

/-- `univLocallyFiniteCoarse` is coarsely connected. -/
theorem isConnected_univLocallyFiniteCoarse :
    @IsConnected ℕ univLocallyFiniteCoarse := by
  let _ : CoarseSpace ℕ := univLocallyFiniteCoarse
  rw [isConnected_iff]
  intro m n
  refine isControlled_univLocallyFiniteCoarse_iff.mpr fun k ↦ ?_
  have h1 : ({(m, n)} : SetRel ℕ ℕ).image {k} ⊆ {n} := by
    rintro y ⟨u, _, hu⟩
    rw [mem_singleton_iff] at hu ⊢
    exact (Prod.ext_iff.mp hu).2
  have h2 : ({(m, n)} : SetRel ℕ ℕ).inv.image {k} ⊆ {m} := by
    rintro x ⟨u, _, hu⟩
    rw [SetRel.mem_inv, mem_singleton_iff] at hu
    rw [mem_singleton_iff]
    exact (Prod.ext_iff.mp hu).1
  exact ⟨(finite_singleton n).subset h1, (finite_singleton m).subset h2⟩

/-- The covering bornology of `univLocallyFiniteCoarse` is `Bornology.cofinite` (the finite
subsets of `ℕ`). -/
theorem isCompatibleBornology_univLocallyFiniteCoarse :
    @IsCompatibleBornology ℕ univLocallyFiniteCoarse Bornology.cofinite := by
  let _ : CoarseSpace ℕ := univLocallyFiniteCoarse
  rw [isCompatibleBornology_iff_isBounded]
  intro B
  rw [← Bornology.bot_eq_cofinite, Bornology.isBounded_bot_iff]
  refine ⟨fun hB ↦ ?_, IsBounded.of_finite⟩
  obtain ⟨F, hF, E, hE, hsub⟩ := (isBounded_def B).mp hB
  have hE_lf : IsLocallyFiniteRel E := isControlled_univLocallyFiniteCoarse_iff.mp hE
  exact (isLocallyFiniteRel_iff_forall_finite.mp hE_lf F hF).1.subset hsub

private lemma bddAbove_nat_iff_finite {S : Set ℕ} : BddAbove S ↔ S.Finite :=
  ⟨fun ⟨b, hb⟩ ↦ (Set.finite_Iic b).subset fun _ hx ↦ hb hx, Set.Finite.bddAbove⟩

/-- On `ℕ`, `maxLocallyConvexCoarse ℕ` coincides with `univLocallyFiniteCoarse`. -/
theorem maxLocallyConvexCoarse_nat_eq_univLocallyFiniteCoarse :
    maxLocallyConvexCoarse ℕ = univLocallyFiniteCoarse := by
  refine CoarseSpace.ext fun E ↦ ⟨fun hE ↦ ?_, fun hE ↦ ?_⟩
  · obtain ⟨φ, hφ, hsub⟩ := isControlled_maxLocallyConvexCoarse_iff.mp hE
    refine isControlled_univLocallyFiniteCoarse_iff.mpr fun n ↦ ⟨?_, ?_⟩
    · have h1 : E.image {n} ⊆ φ n := by
        rintro y ⟨u, hu, huy⟩
        rw [mem_singleton_iff] at hu
        exact hu ▸ hsub huy
      exact (bddAbove_nat_iff_finite.mp (hφ.2.1 n).2).subset h1
    · have h2 : E.inv.image {n} ⊆ {m : ℕ | (φ m ∩ Set.Icc n n).Nonempty} := by
        rintro m ⟨u, hu, hmu⟩
        rw [mem_singleton_iff] at hu
        rw [SetRel.mem_inv, hu] at hmu
        exact ⟨n, hsub hmu, le_rfl, le_rfl⟩
      exact (bddAbove_nat_iff_finite.mp (hφ.2.2.2.2 n n).2).subset h2
  · have hE_lf : IsLocallyFiniteRel E := isControlled_univLocallyFiniteCoarse_iff.mp hE
    let φ : ℕ → Set ℕ := fun n ↦
      {k : ℕ | ∃ u ∈ insert n (E.image {n}), ∃ v ∈ insert n (E.image {n}), u ≤ k ∧ k ≤ v}
    refine isControlled_maxLocallyConvexCoarse_iff.mpr ⟨φ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro n
      exact ⟨n, mem_insert n _, n, mem_insert n _, le_rfl, le_rfl⟩
    · intro n
      have hfin : (insert n (E.image {n})).Finite := (hE_lf n).1.insert n
      obtain ⟨M, hM⟩ := hfin.bddAbove
      exact ⟨⟨0, fun k _ ↦ Nat.zero_le k⟩,
        ⟨M, fun k ⟨_, _, v, hv, _, hkv⟩ ↦ hkv.trans (hM hv)⟩⟩
    · intro n
      refine ⟨fun k₁ ⟨u, hu, _, _, huk₁, _⟩ k₂ ⟨_, _, v, hv, _, hk₂v⟩ k hk ↦ ?_⟩
      exact ⟨u, hu, v, hv, huk₁.trans hk.1, hk.2.trans hk₂v⟩
    · intro a b
      have hfin : (⋃ n ∈ Set.Icc a b, insert n (E.image {n})).Finite :=
        (Set.finite_Icc a b).biUnion fun n _ ↦ (hE_lf n).1.insert n
      obtain ⟨M, hM⟩ := hfin.bddAbove
      refine ⟨⟨0, fun k _ ↦ Nat.zero_le k⟩, ⟨M, ?_⟩⟩
      rintro k ⟨_, ⟨n, rfl⟩, _, ⟨hnab, rfl⟩, _, _, v, hv, _, hkv⟩
      exact hkv.trans (hM (mem_iUnion₂.mpr ⟨n, hnab, hv⟩))
    · intro a b
      have hinv_fin : (E.inv.image (Set.Iic b)).Finite :=
        (isLocallyFiniteRel_iff_forall_finite.mp hE_lf (Set.Iic b) (Set.finite_Iic b)).2
      obtain ⟨M, hM⟩ := hinv_fin.bddAbove
      refine ⟨⟨0, fun n _ ↦ Nat.zero_le n⟩, ⟨max b M, ?_⟩⟩
      rintro n ⟨k, ⟨u, hu, _, _, huk, _⟩, _, hkb⟩
      by_cases hnb : n ≤ b
      · exact hnb.trans (le_max_left b M)
      · have hne : u ≠ n := by omega
        have hu_img : u ∈ E.image {n} := (mem_insert_iff.mp hu).resolve_left hne
        have hnu : (n, u) ∈ E := by
          rw [SetRel.mem_image] at hu_img
          obtain ⟨w, hw, hwu⟩ := hu_img
          rw [mem_singleton_iff] at hw
          exact hw ▸ hwu
        have hn_inv : n ∈ E.inv.image (Set.Iic b) :=
          SetRel.mem_image.mpr ⟨u, huk.trans hkb, hnu⟩
        exact (hM hn_inv).trans (le_max_right b M)
    · rintro ⟨m, n⟩ hmn
      have hn : n ∈ E.image {m} := SetRel.mem_image.mpr ⟨m, mem_singleton m, hmn⟩
      exact ⟨n, mem_insert_of_mem m hn, n, mem_insert_of_mem m hn, le_rfl, le_rfl⟩

/-- `maxLocallyConvexCoarse ℕ` is compatible with `Bornology.cofinite`. -/
theorem isCompatibleBornology_maxLocallyConvexCoarse_nat_cofinite :
    @IsCompatibleBornology ℕ (maxLocallyConvexCoarse ℕ) Bornology.cofinite :=
  maxLocallyConvexCoarse_nat_eq_univLocallyFiniteCoarse ▸
    isCompatibleBornology_univLocallyFiniteCoarse

/-- The unit-step relation `{p : ℕ × ℕ | Int.natAbs ((p.1 : ℤ) - p.2) ≤ 1}` is controlled in
`univLocallyFiniteCoarse`. -/
theorem isControlled_step_univLocallyFiniteCoarse :
    @IsControlled ℕ univLocallyFiniteCoarse
      {p : ℕ × ℕ | Int.natAbs ((p.1 : ℤ) - p.2) ≤ 1} := by
  refine isControlled_univLocallyFiniteCoarse_iff.mpr fun n ↦ ⟨?_, ?_⟩
  · refine (Set.finite_Iic (n + 1)).subset ?_
    rintro y ⟨u, hu, huy⟩
    rw [mem_singleton_iff] at hu
    subst hu
    change Int.natAbs ((u : ℤ) - y) ≤ 1 at huy
    change y ≤ u + 1
    omega
  · refine (Set.finite_Iic (n + 1)).subset ?_
    rintro x ⟨u, hu, hux⟩
    rw [mem_singleton_iff] at hu
    subst hu
    change Int.natAbs ((x : ℤ) - u) ≤ 1 at hux
    change x ≤ u + 1
    omega

/-- Strict separation on `ℕ`: `minLocallyConvexCoarse ℕ` is strictly finer than
`maxLocallyConvexCoarse ℕ`. -/
theorem minLocallyConvexCoarse_lt_maxLocallyConvexCoarse_nat :
    minLocallyConvexCoarse ℕ < maxLocallyConvexCoarse ℕ := by
  refine lt_of_le_not_ge (minLocallyConvexCoarse_le_maxLocallyConvexCoarse ℕ) fun hle ↦ ?_
  let V : SetRel ℕ ℕ := {p : ℕ × ℕ | Int.natAbs ((p.1 : ℤ) - p.2) ≤ 1}
  have hV_max : @IsControlled ℕ (maxLocallyConvexCoarse ℕ) V := by
    rw [maxLocallyConvexCoarse_nat_eq_univLocallyFiniteCoarse]
    exact isControlled_step_univLocallyFiniteCoarse
  obtain ⟨B, _, ⟨M, hM⟩, hsub⟩ := isControlled_minLocallyConvexCoarse_iff.mp (hle hV_max)
  have hmem : (M + 1, M + 2) ∈ V := by
    change Int.natAbs (((M + 1 : ℕ) : ℤ) - (M + 2 : ℕ)) ≤ 1
    omega
  rcases hsub hmem with hid | hprod
  · have heq : M + 1 = M + 2 := hid
    omega
  · have hleM : M + 1 ≤ M := hM hprod.1
    omega

end UnivLocallyFiniteNat

end Papers.arxiv_2110_01377
