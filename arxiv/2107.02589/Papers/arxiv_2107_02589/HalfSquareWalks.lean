module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, Kenneth Edwards,
   "Connections between two classes of generalized Fibonacci numbers squared and permanents of
   (0,1) Toeplitz matrices", arXiv:2107.02589, https://arxiv.org/abs/2107.02589, DOI:
   https://doi.org/10.1080/03081087.2022.2107979. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02589.CombMetatiles

/-!
# Endpoint Half-Squares and Interior-Tile Digraph Walks for `(1, m + 2)`-Combs

This module formalizes the first half of Section 3 of Michael A. Allen and Kenneth
Edwards, *Connections between two classes of generalized Fibonacci numbers squared and permanents of
(0,1) Toeplitz matrices* (`arXiv:2107.02589`, `GenFibSqr_04.tex`).
Specifically, it constructs the symbolic word representation of `(1, m + 2)`-comb tilings, proves
the unlabelled endpoint lemma (lines 271–282), defines the interior-tile digraph walk automaton, and
establishes the explicit equivalence between `{0}`-headed mixed `(1, m + 2)`-metatiles of length
`n + 1` (`1 ≤ n`) and valid walks of fence length `n`.

## Main declarations

* `combSymbolicWord`, `interiorCombParts`, `sum_card_interiorCombParts`: symbolic word ordered by
  minimum slot, interior tiles of a mixed `(1, m + 2)`-metatile, and the slot-count identity
  `2 * (l - 1)`.
* `mixedCombMetatile_pair_starts_and_ends_with_halfSquare`: unlabelled Lemma (lines 271–282)
  proving that one member of each slot-swapped pair of mixed `(1, m + 2)`-metatiles starts with
  `{0}`, ends with `{2 * l - 2}` or `{2 * l - 1}`, and has symbolic word starting and ending with
  `1` (`h`).
* `walkState`, `walkCombSlots`, `walkFenceTiles`, `IsValidSection3Walk`, `IsClosedFrontier`:
  interior-tile / fence digraph walk transition state, slot/tile potential, and closed-frontier
  predicate.
* `headZeroCombEquivWalk`: explicit bijection between `{0}`-headed mixed `(1, m + 2)`-metatiles
  of length `n + 1` (`1 ≤ n`) and valid walks `IsValidSection3Walk m n`.
* `halfSquareWalks_witness_one_three`: concrete `m = 1, l = 3` non-vacuity check.

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`, Section 3):
* Unlabelled Lemma (lines 271–282): `mixedCombMetatile_pair_starts_and_ends_with_halfSquare`,
  `combSymbolicWord`.
* Interior tiles and digraph walk correspondence (lines 284–350): `interiorCombParts`,
  `sum_card_interiorCombParts`, `IsValidSection3Walk`, `headZeroCombEquivWalk`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_02589

open Finset

/-! ### Symbolic Representation and Endpoint Half-Squares -/

section EndpointHalfSquares

private lemma combCells_two_one (a : ℕ) : combCells 2 a 1 = {a} := by
  ext x; simp [mem_combCells_iff, eq_comm]

private lemma mem_combCells_two_iff {a m x : ℕ} :
    x ∈ combCells 2 a m ↔ ∃ k < m, a + 2 * k = x := by
  simp [mem_combCells_iff, mul_comm]

/-- Every mixed `(1, m + 2)`-comb metatile has integer board length at least `2`. -/
theorem two_le_of_isMixedCombMetatile_one_add_two {m l : ℕ}
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile 1 (m + 2) l T) :
    2 ≤ l := by
  rcases hT with ⟨_, _, ⟨I, hI, a, rfl⟩⟩
  have hsub := (combCells_subset_range_iff (by omega : 0 < m + 2)).mp (T.subset hI)
  omega

private lemma no_bicomb_block_of_isMixed {m l d : ℕ}
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile 1 (m + 2) l T)
    {I₀ I₁ : Finset ℕ} (hI₀ : I₀ ∈ T.parts) (hI₁ : I₁ ∈ T.parts)
    (hc₀ : #I₀ = m + 2) (hc₁ : #I₁ = m + 2)
    (hun : ∀ x, d ≤ x ∧ x < d + 2 * (m + 2) ↔ x ∈ I₀ ∨ x ∈ I₁)
    (hd_le : d + 2 * (m + 2) ≤ 2 * l) (hd_div : d % 2 = 0)
    (hd_split : d = 0 ∨ d + 2 * (m + 2) = 2 * l) : False := by
  rcases hT with ⟨⟨_, _, hnosplit⟩, ⟨J, hJ, a, ha⟩, _⟩
  rw [combCells_two_one] at ha
  have ha_mem : a ∈ Finset.range (2 * l) := T.subset hJ (ha ▸ Finset.mem_singleton_self a)
  rw [Finset.mem_range] at ha_mem
  have hfull : d + 2 * (m + 2) = 2 * l ∧ d = 0 := by
    rcases hd_split with rfl | htop
    · rw [zero_add] at hd_le hun
      by_cases hlt : 2 * (m + 2) < 2 * l
      · exfalso
        refine hnosplit (m + 2) ⟨by omega, by omega, fun K hK ↦ ?_⟩
        by_cases c0 : K = I₀
        · exact Or.inl fun x hx ↦ ((hun x).mpr (Or.inl (c0 ▸ hx))).2
        · by_cases c1 : K = I₁
          · exact Or.inl fun x hx ↦ ((hun x).mpr (Or.inr (c1 ▸ hx))).2
          · refine Or.inr fun x hx ↦ ?_
            by_contra hxlt
            rcases (hun x).mp ⟨Nat.zero_le x, by omega⟩ with hx0 | hx1
            · exact c0 (T.eq_of_mem_parts hK hI₀ hx hx0)
            · exact c1 (T.eq_of_mem_parts hK hI₁ hx hx1)
      · exact ⟨by omega, rfl⟩
    · by_cases hd0 : d = 0
      · exact ⟨htop, hd0⟩
      · exfalso
        refine hnosplit (d / 2) ⟨by omega, by omega, fun K hK ↦ ?_⟩
        by_cases c0 : K = I₀
        · exact Or.inr fun x hx ↦ by have := ((hun x).mpr (Or.inl (c0 ▸ hx))).1; omega
        · by_cases c1 : K = I₁
          · exact Or.inr fun x hx ↦ by have := ((hun x).mpr (Or.inr (c1 ▸ hx))).1; omega
          · refine Or.inl fun x hx ↦ ?_
            by_contra hxge
            have hxlt : x < 2 * l := Finset.mem_range.mp (T.subset hK hx)
            rcases (hun x).mp ⟨by omega, by omega⟩ with hx0 | hx1
            · exact c0 (T.eq_of_mem_parts hK hI₀ hx hx0)
            · exact c1 (T.eq_of_mem_parts hK hI₁ hx hx1)
  rcases hfull with ⟨htop, rfl⟩
  rcases (hun a).mp ⟨Nat.zero_le a, by omega⟩ with ha0 | ha1
  · have hJI : J = I₀ := T.eq_of_mem_parts hJ hI₀ (ha ▸ Finset.mem_singleton_self a) ha0
    have hc := congrArg Finset.card (ha.symm.trans hJI)
    rw [Finset.card_singleton, hc₀] at hc; omega
  · have hJI : J = I₁ := T.eq_of_mem_parts hJ hI₁ (ha ▸ Finset.mem_singleton_self a) ha1
    have hc := congrArg Finset.card (ha.symm.trans hJI)
    rw [Finset.card_singleton, hc₁] at hc; omega

/-- In any mixed `(1, m + 2)`-comb metatile `T`, the first cell `{0, 1}` contains exactly one
singleton half-square `{0}` or `{1}` (and never both). -/
theorem part_zero_or_one_singleton_of_isMixed {m l : ℕ}
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile 1 (m + 2) l T) :
    ({0} ∈ T.parts ∧ {1} ∉ T.parts) ∨ ({1} ∈ T.parts ∧ {0} ∉ T.parts) := by
  have hl2 := two_le_of_isMixedCombMetatile_one_add_two hT
  have h01_xor : ¬ ({0} ∈ T.parts ∧ {1} ∈ T.parts) := by
    rintro ⟨h0, h1m⟩
    refine hT.1.2.2 1 ⟨Nat.zero_lt_one, by omega, fun I hI ↦ ?_⟩
    by_cases hI0 : I = {0}
    · subst hI0; exact Or.inl (by simp)
    · by_cases hI1 : I = {1}
      · subst hI1; exact Or.inl (by simp)
      · refine Or.inr fun x hx ↦ ?_
        by_contra hxlt
        rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
        · exact hI0 (T.eq_of_mem_parts hI h0 hx (Finset.mem_singleton_self 0))
        · exact hI1 (T.eq_of_mem_parts hI h1m hx (Finset.mem_singleton_self 1))
  have h0_or_1 : {0} ∈ T.parts ∨ {1} ∈ T.parts := by
    by_contra hnone
    push Not at hnone
    have h0r : 0 ∈ Finset.range (2 * l) := Finset.mem_range.mpr (by omega)
    have h1r : 1 ∈ Finset.range (2 * l) := Finset.mem_range.mpr (by omega)
    have hpart_C : ∀ p : ℕ, (hp : p ∈ Finset.range (2 * l)) → {p} ∉ T.parts →
        p ≤ 1 → T.part p = combCells 2 p (m + 2) := fun p hp hnot hp1 ↦ by
      rcases hT.1.2.1 (T.part p) (T.part_mem.mpr hp) with ⟨a, ha | ha⟩
      · rw [combCells_two_one] at ha
        have hap : a = p := (Finset.mem_singleton.mp (ha ▸ T.mem_part hp)).symm
        subst hap
        exact (hnot (ha ▸ T.part_mem.mpr hp)).elim
      · rcases mem_combCells_two_iff.mp (ha ▸ T.mem_part hp) with ⟨k, _, hk⟩
        have hap : a = p := by omega
        simpa [hap] using ha
    have hI₀_c := hpart_C 0 h0r hnone.1 (by omega)
    have hI₁_c := hpart_C 1 h1r hnone.2 (by omega)
    have hsub0 := (combCells_subset_range_iff (by omega : 0 < m + 2)).mp
      (hI₀_c ▸ T.subset (T.part_mem.mpr h0r))
    refine no_bicomb_block_of_isMixed hT (T.part_mem.mpr h0r) (T.part_mem.mpr h1r)
      (by rw [hI₀_c, card_combCells (by omega)]) (by rw [hI₁_c, card_combCells (by omega)])
      ?_ (by omega) rfl (Or.inl rfl)
    intro x
    rw [hI₀_c, hI₁_c, mem_combCells_two_iff, mem_combCells_two_iff]
    constructor
    · rintro ⟨_, hx2⟩
      rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
      · exact Or.inl ⟨k, by omega, by omega⟩
      · exact Or.inr ⟨k, by omega, by omega⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  rcases h0_or_1 with h0 | h1m
  · exact Or.inl ⟨h0, fun h1m ↦ h01_xor ⟨h0, h1m⟩⟩
  · exact Or.inr ⟨h1m, fun h0 ↦ h01_xor ⟨h0, h1m⟩⟩

private lemma part_last_cell_singleton_of_isMixed {m l : ℕ}
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile 1 (m + 2) l T) :
    {2 * l - 2} ∈ T.parts ∨ {2 * l - 1} ∈ T.parts := by
  have hl2 := two_le_of_isMixedCombMetatile_one_add_two hT
  by_contra hnone
  push Not at hnone
  have h2r : 2 * l - 2 ∈ Finset.range (2 * l) := Finset.mem_range.mpr (by omega)
  have h1r : 2 * l - 1 ∈ Finset.range (2 * l) := Finset.mem_range.mpr (by omega)
  have hI₀_c : 2 * (m + 2) ≤ 2 * l ∧
      T.part (2 * l - 2) = combCells 2 (2 * l - 2 * (m + 2)) (m + 2) := by
    rcases hT.1.2.1 (T.part (2 * l - 2)) (T.part_mem.mpr h2r) with ⟨a, ha | ha⟩
    · rw [combCells_two_one] at ha
      have ha2 : a = 2 * l - 2 := (Finset.mem_singleton.mp (ha ▸ T.mem_part h2r)).symm
      subst ha2
      exact (hnone.1 (ha ▸ T.part_mem.mpr h2r)).elim
    · rcases mem_combCells_two_iff.mp (ha ▸ T.mem_part h2r) with ⟨k, hk, hkeq⟩
      have hsub := (combCells_subset_range_iff (by omega : 0 < m + 2)).mp
        (ha ▸ T.subset (T.part_mem.mpr h2r))
      have ha_eq : k = m + 1 ∧ 2 * (m + 2) ≤ 2 * l ∧ a = 2 * l - 2 * (m + 2) := by omega
      exact ⟨ha_eq.2.1, by rw [ha, ha_eq.2.2]⟩
  have hI₁_c : T.part (2 * l - 1) = combCells 2 (2 * l - 2 * (m + 2) + 1) (m + 2) := by
    rcases hT.1.2.1 (T.part (2 * l - 1)) (T.part_mem.mpr h1r) with ⟨a, ha | ha⟩
    · rw [combCells_two_one] at ha
      have ha1 : a = 2 * l - 1 := (Finset.mem_singleton.mp (ha ▸ T.mem_part h1r)).symm
      subst ha1
      exact (hnone.2 (ha ▸ T.part_mem.mpr h1r)).elim
    · rcases mem_combCells_two_iff.mp (ha ▸ T.mem_part h1r) with ⟨k, hk, hkeq⟩
      have hsub := (combCells_subset_range_iff (by omega : 0 < m + 2)).mp
        (ha ▸ T.subset (T.part_mem.mpr h1r))
      have ha_eq : k = m + 1 ∧ a = 2 * l - 2 * (m + 2) + 1 := by omega
      rw [ha, ha_eq.2]
  have h2_le := hI₀_c.1
  refine no_bicomb_block_of_isMixed (d := 2 * l - 2 * (m + 2)) hT
    (T.part_mem.mpr h2r) (T.part_mem.mpr h1r)
    (by rw [hI₀_c.2, card_combCells (by omega)]) (by rw [hI₁_c, card_combCells (by omega)])
    ?_ (by omega) (by omega) (Or.inr (by omega))
  intro x
  rw [hI₀_c.2, hI₁_c, mem_combCells_two_iff, mem_combCells_two_iff]
  constructor
  · rintro ⟨hx1, hx2⟩
    rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k - (l - (m + 2)), by omega, by omega⟩
    · exact Or.inr ⟨k - (l - (m + 2)), by omega, by omega⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega

/-- Symbolic representation of a half-cell partition `T` of `Finset.range (2 * l)` ordered by the
minimum slot of each part, recording `#I` (`1` for `h`, `m + 2` for `C`). -/
@[expose] noncomputable def combSymbolicWord {l : ℕ}
    (T : Finpartition (Finset.range (2 * l))) : List ℕ :=
  (List.range (2 * l)).filterMap fun a ↦
    if ha : a < 2 * l then
      if (T.part a).min' (T.nonempty_of_mem_parts (T.part_mem.mpr (Finset.mem_range.mpr ha))) = a
      then some #(T.part a) else none
    else none

theorem combSymbolicWord_def {l : ℕ} (T : Finpartition (Finset.range (2 * l))) :
    combSymbolicWord T =
      (List.range (2 * l)).filterMap fun a ↦
        if ha : a < 2 * l then
          if (T.part a).min'
              (T.nonempty_of_mem_parts (T.part_mem.mpr (Finset.mem_range.mpr ha))) = a
          then some #(T.part a) else none
        else none := rfl

private lemma combSymbolicWord_head?_eq_one {l : ℕ} (hl : 0 < l)
    {T : Finpartition (Finset.range (2 * l))} (h0 : {0} ∈ T.parts) :
    (combSymbolicWord T).head? = some 1 := by
  have h0r : 0 ∈ Finset.range (2 * l) := Finset.mem_range.mpr (by omega)
  have hp0 : T.part 0 = {0} := T.part_eq_of_mem h0 (Finset.mem_singleton_self 0)
  have hmin : (T.part 0).min' (T.nonempty_of_mem_parts (T.part_mem.mpr h0r)) = 0 := by
    simp [hp0]
  have hlt : 0 < 2 * l := by omega
  have hr : List.range (2 * l) = 0 :: (List.range (2 * l - 1)).map Nat.succ := by
    nth_rw 1 [show 2 * l = (2 * l - 1) + 1 by omega]
    exact List.range_succ_eq_map
  rw [combSymbolicWord_def, hr, List.filterMap_cons]
  simp only [hlt, ↓reduceDIte, hp0, Finset.min'_singleton, ↓reduceIte, Finset.card_singleton,
    List.head?_cons]

private lemma combSymbolicWord_getLast?_eq_one {m l : ℕ}
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile 1 (m + 2) l T) :
    (combSymbolicWord T).getLast? = some 1 := by
  have hl2 := two_le_of_isMixedCombMetatile_one_add_two hT
  let f : ℕ → Option ℕ := fun a ↦
    if ha : a < 2 * l then
      if (T.part a).min' (T.nonempty_of_mem_parts (T.part_mem.mpr (Finset.mem_range.mpr ha))) = a
      then some #(T.part a) else none
    else none
  have hword : combSymbolicWord T = (List.range (2 * l)).filterMap f := combSymbolicWord_def T
  have hrange : List.range (2 * l) = List.range (2 * l - 2) ++ [2 * l - 2, 2 * l - 1] := by
    rw [show 2 * l = (2 * l - 1) + 1 by omega, List.range_succ,
      show 2 * l - 1 = (2 * l - 2) + 1 by omega, List.range_succ]
    simp [List.append_assoc]
  rw [hword, hrange, List.filterMap_append, List.filterMap_cons, List.filterMap_cons,
    List.filterMap_nil]
  have hf_sing : ∀ a : ℕ, a < 2 * l → {a} ∈ T.parts → f a = some 1 := fun a ha hmem ↦ by
    have hp : T.part a = {a} := T.part_eq_of_mem hmem (Finset.mem_singleton_self a)
    simp [f, ha, hp]
  rcases part_last_cell_singleton_of_isMixed hT with h2 | h1
  · have hf2 := hf_sing (2 * l - 2) (by omega) h2
    by_cases h1m : {2 * l - 1} ∈ T.parts
    · simp [hf2, hf_sing (2 * l - 1) (by omega) h1m]
    · have h1r : 2 * l - 1 ∈ Finset.range (2 * l) := Finset.mem_range.mpr (by omega)
      have hne : (T.part (2 * l - 1)).min'
          (T.nonempty_of_mem_parts (T.part_mem.mpr h1r)) ≠ 2 * l - 1 := by
        rcases hT.1.2.1 (T.part (2 * l - 1)) (T.part_mem.mpr h1r) with ⟨a, ha | ha⟩
        · rw [combCells_two_one] at ha
          have ha1 : a = 2 * l - 1 := (Finset.mem_singleton.mp (ha ▸ T.mem_part h1r)).symm
          subst ha1
          exact (h1m (ha ▸ T.part_mem.mpr h1r)).elim
        · have hsub := (combCells_subset_range_iff (by omega : 0 < m + 2)).mp
            (ha ▸ T.subset (T.part_mem.mpr h1r))
          have hmin_eq : (T.part (2 * l - 1)).min'
              (T.nonempty_of_mem_parts (T.part_mem.mpr h1r)) = a := by
            simp [ha, combCells_min' (by omega : 0 < m + 2)]
          rw [hmin_eq]; omega
      simp [hf2, show f (2 * l - 1) = none by simp [f, show 2 * l - 1 < 2 * l by omega, hne]]
  · have hf1 := hf_sing (2 * l - 1) (by omega) h1
    cases h2v : f (2 * l - 2) <;> simp [hf1]

/-- When tiling with half-squares (`1`-combs) and `(1/2, 1/2; m + 2)`-combs, every slot-swapped
pair `{T, slotSwapPartition T}` of mixed metatiles has a unique member starting with `{0}`, and
that member ends with `{2 * l - 2}` or `{2 * l - 1}` and has symbolic representation starting and
ending with `1` (`h`). -/
theorem mixedCombMetatile_pair_starts_and_ends_with_halfSquare {m l : ℕ}
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile 1 (m + 2) l T) :
    1 < l ∧
      (∃! T' ∈ ({T, slotSwapPartition T} : Finset (Finpartition (Finset.range (2 * l)))),
        {0} ∈ T'.parts) ∧
      ∀ T' ∈ ({T, slotSwapPartition T} : Finset (Finpartition (Finset.range (2 * l)))),
        {0} ∈ T'.parts →
          ({2 * l - 2} ∈ T'.parts ∨ {2 * l - 1} ∈ T'.parts) ∧
            (combSymbolicWord T').head? = some 1 ∧
            (combSymbolicWord T').getLast? = some 1 := by
  have hl2 := two_le_of_isMixedCombMetatile_one_add_two hT
  have hmem_pair : ∀ T' ∈ ({T, slotSwapPartition T} : Finset (Finpartition (Finset.range (2 * l)))),
      IsMixedCombMetatile 1 (m + 2) l T' := fun T' hT' ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hT'
    rcases hT' with rfl | rfl
    · exact hT
    · exact isMixedCombMetatile_slotSwapPartition_iff.mpr hT
  have hswap0 : {0} ∈ (slotSwapPartition T).parts ↔ {1} ∈ T.parts := by
    rw [parts_slotSwapPartition, Finset.mem_image]
    constructor
    · rintro ⟨I, hI, hIeq⟩
      have hI1 : I = {1} := by
        have hinv := congrArg (Finset.image slotSwap) hIeq
        have h1 : (I.image slotSwap).image slotSwap = I := by
          ext x; simp only [Finset.mem_image]
          exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by rw [← hx, ← hy, slotSwap_slotSwap]; exact hz,
            fun hx ↦ ⟨slotSwap x, ⟨x, hx, rfl⟩, slotSwap_slotSwap x⟩⟩
        rw [h1, Finset.image_singleton, show slotSwap 0 = 1 by decide] at hinv
        exact hinv
      rwa [← hI1]
    · intro h1
      exact ⟨{1}, h1, by rw [Finset.image_singleton, show slotSwap 1 = 0 by decide]⟩
  refine ⟨hl2, ?_, ?_⟩
  · rcases part_zero_or_one_singleton_of_isMixed hT with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · refine ⟨T, ⟨Finset.mem_insert_self _ _, h0⟩, fun T' ⟨hT', hT'0⟩ ↦ ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hT'
      rcases hT' with rfl | rfl
      · rfl
      · exact (h1 (hswap0.mp hT'0)).elim
    · refine ⟨slotSwapPartition T, ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        hswap0.mpr h1⟩, fun T' ⟨hT', hT'0⟩ ↦ ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hT'
      rcases hT' with rfl | rfl
      · exact (h0 hT'0).elim
      · rfl
  · intro T' hT' hT'0
    have hT'mix := hmem_pair T' hT'
    exact ⟨part_last_cell_singleton_of_isMixed hT'mix,
      combSymbolicWord_head?_eq_one (by omega) hT'0,
      combSymbolicWord_getLast?_eq_one hT'mix⟩

/-- The interior tiles of a `(1, m + 2)`-metatile `T` starting with `{0}`: all parts other than the
initial `{0}` and final half-square `{2 * l - 2}` or `{2 * l - 1}`. -/
@[expose] noncomputable def interiorCombParts {l : ℕ}
    (T : Finpartition (Finset.range (2 * l))) : Finset (Finset ℕ) :=
  T.parts.filter fun I ↦ I ≠ {0} ∧ I ≠ {2 * l - 2} ∧ I ≠ {2 * l - 1}

theorem interiorCombParts_def {l : ℕ} (T : Finpartition (Finset.range (2 * l))) :
    interiorCombParts T =
      T.parts.filter fun I ↦ I ≠ {0} ∧ I ≠ {2 * l - 2} ∧ I ≠ {2 * l - 1} := rfl

@[simp, grind =]
theorem mem_interiorCombParts {l : ℕ} {T : Finpartition (Finset.range (2 * l))} {I : Finset ℕ} :
    I ∈ interiorCombParts T ↔
      I ∈ T.parts ∧ I ≠ {0} ∧ I ≠ {2 * l - 2} ∧ I ≠ {2 * l - 1} := by
  simp [interiorCombParts]

/-- For any mixed `(1, m + 2)`-metatile `T` of length `l` with `{0} ∈ T.parts`, the interior
tiles cover `2 * (l - 1)` half-cell slots (total length `l - 1`). -/
theorem sum_card_interiorCombParts {m l : ℕ} {T : Finpartition (Finset.range (2 * l))}
    (hT : IsMixedCombMetatile 1 (m + 2) l T) (h0 : {0} ∈ T.parts) :
    ∑ I ∈ interiorCombParts T, #I = 2 * (l - 1) := by
  have hl2 := two_le_of_isMixedCombMetatile_one_add_two hT
  have hsum_all : ∑ I ∈ T.parts, #(id I) = 2 * l := by
    have hbi : T.parts.biUnion id = Finset.range (2 * l) := by
      ext x
      simp only [Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨I, hI, hx⟩ ↦ T.subset hI hx,
        fun hx ↦ ⟨T.part x, T.part_mem.mpr hx, T.mem_part hx⟩⟩
    rw [← Finset.card_biUnion (fun I hI J hJ hne ↦ T.disjoint hI hJ hne), hbi, Finset.card_range]
  simp only [id_eq] at hsum_all
  have h21_xor : ¬ ({2 * l - 2} ∈ T.parts ∧ {2 * l - 1} ∈ T.parts) := by
    rintro ⟨h2, h1⟩
    refine hT.1.2.2 (l - 1) ⟨by omega, by omega, fun I hI ↦ ?_⟩
    by_cases hI2 : I = {2 * l - 2}
    · subst hI2; exact Or.inr (by simp; omega)
    · by_cases hI1 : I = {2 * l - 1}
      · subst hI1; exact Or.inr (by simp; omega)
      · refine Or.inl fun x hx ↦ ?_
        have hxl : x < 2 * l := Finset.mem_range.mp (T.subset hI hx)
        by_contra hxge
        rcases (show x = 2 * l - 2 ∨ x = 2 * l - 1 by omega) with rfl | rfl
        · exact hI2 (T.eq_of_mem_parts hI h2 hx (Finset.mem_singleton_self _))
        · exact hI1 (T.eq_of_mem_parts hI h1 hx (Finset.mem_singleton_self _))
  have hne0 : ∀ k : ℕ, 0 < k → ({0} : Finset ℕ) ≠ {k} := fun k hk heq ↦ by
    have hc := congrArg (fun s : Finset ℕ ↦ 0 ∈ s) heq
    simp only [Finset.mem_singleton, eq_iff_iff, true_iff] at hc
    omega
  rcases part_last_cell_singleton_of_isMixed hT with h2 | h1
  · have hsplit : T.parts = insert {0} (insert {2 * l - 2} (interiorCombParts T)) := by
      ext I; simp only [Finset.mem_insert, mem_interiorCombParts]
      refine ⟨fun hI ↦ ?_, fun h ↦ by rcases h with rfl | rfl | ⟨hI, _⟩ <;> assumption⟩
      by_cases c0 : I = {0}; · exact Or.inl c0
      · by_cases c2 : I = {2 * l - 2}; · exact Or.inr (Or.inl c2)
        · exact Or.inr (Or.inr ⟨hI, c0, c2, fun c1 ↦ h21_xor ⟨h2, c1 ▸ hI⟩⟩)
    rw [hsplit, Finset.sum_insert, Finset.sum_insert] at hsum_all
    · simp only [Finset.card_singleton] at hsum_all; omega
    · simp [mem_interiorCombParts]
    · simp [hne0 (2 * l - 2) (by omega), mem_interiorCombParts]
  · have hsplit : T.parts = insert {0} (insert {2 * l - 1} (interiorCombParts T)) := by
      ext I; simp only [Finset.mem_insert, mem_interiorCombParts]
      refine ⟨fun hI ↦ ?_, fun h ↦ by rcases h with rfl | rfl | ⟨hI, _⟩ <;> assumption⟩
      by_cases c0 : I = {0}; · exact Or.inl c0
      · by_cases c1 : I = {2 * l - 1}; · exact Or.inr (Or.inl c1)
        · exact Or.inr (Or.inr ⟨hI, c0, fun c2 ↦ h21_xor ⟨c2 ▸ hI, h1⟩, c1⟩)
    rw [hsplit, Finset.sum_insert, Finset.sum_insert] at hsum_all
    · simp only [Finset.card_singleton] at hsum_all; omega
    · simp [mem_interiorCombParts]
    · simp [hne0 (2 * l - 1) (by omega), mem_interiorCombParts]

end EndpointHalfSquares

/-! ### Digraph Walk Automaton and Comb-Side Bijection -/

section WalkAutomaton

/-- Transition state `walkState m p w` of the Section 3 digraph walk on `{0, ..., m}` starting at
`p` along `w : List Bool` (`true` for `C`/`F`-step `p ↦ m - p`; `false` for `h`/`\bar{S}`-step
`p ↦ p - 1` when `0 < p`). -/
@[expose] def walkState (m : ℕ) : ℕ → List Bool → Option ℕ
  | p, [] => some p
  | p, true :: ws => walkState m (m - p) ws
  | p, false :: ws => if 0 < p then walkState m (p - 1) ws else none

theorem walkState_def (m p : ℕ) (w : List Bool) :
    walkState m p w = match w with
      | [] => some p
      | true :: ws => walkState m (m - p) ws
      | false :: ws => if 0 < p then walkState m (p - 1) ws else none := by
  cases w with | nil => rfl | cons b _ => cases b <;> rfl

@[simp, grind =] theorem walkState_nil (m p : ℕ) : walkState m p [] = some p := rfl
@[simp, grind =] theorem walkState_cons_true (m p : ℕ) (ws : List Bool) :
    walkState m p (true :: ws) = walkState m (m - p) ws := rfl
@[simp, grind =] theorem walkState_cons_false (m p : ℕ) (ws : List Bool) :
    walkState m p (false :: ws) = if 0 < p then walkState m (p - 1) ws else none := rfl

/-- Total interior half-cell slots (`m + 2` per `true`/`C` step, `1` per `false`/`h` step) of a
digraph walk `w`. -/
@[expose] def walkCombSlots (m : ℕ) : List Bool → ℕ
  | [] => 0
  | true :: ws => (m + 2) + walkCombSlots m ws
  | false :: ws => 1 + walkCombSlots m ws

theorem walkCombSlots_def (m : ℕ) (w : List Bool) :
    walkCombSlots m w = match w with
      | [] => 0
      | true :: ws => (m + 2) + walkCombSlots m ws
      | false :: ws => 1 + walkCombSlots m ws := by
  cases w with | nil => rfl | cons b _ => cases b <;> rfl

@[simp, grind =] theorem walkCombSlots_nil (m : ℕ) : walkCombSlots m [] = 0 := rfl
@[simp, grind =] theorem walkCombSlots_cons_true (m : ℕ) (ws : List Bool) :
    walkCombSlots m (true :: ws) = (m + 2) + walkCombSlots m ws := rfl
@[simp, grind =] theorem walkCombSlots_cons_false (m : ℕ) (ws : List Bool) :
    walkCombSlots m (false :: ws) = 1 + walkCombSlots m ws := rfl

/-- Total fence tiles (`p + 1` per `true`/`F`-block step, `1` per `false`/`\bar{S}` step) of a
digraph walk `w` starting from state `p`. -/
@[expose] def walkFenceTiles (m : ℕ) : ℕ → List Bool → ℕ
  | _, [] => 0
  | p, true :: ws => (p + 1) + walkFenceTiles m (m - p) ws
  | p, false :: ws => 1 + walkFenceTiles m (p - 1) ws

theorem walkFenceTiles_def (m p : ℕ) (w : List Bool) :
    walkFenceTiles m p w = match w with
      | [] => 0
      | true :: ws => (p + 1) + walkFenceTiles m (m - p) ws
      | false :: ws => 1 + walkFenceTiles m (p - 1) ws := by
  cases w with | nil => rfl | cons b _ => cases b <;> rfl

@[simp, grind =] theorem walkFenceTiles_nil (m p : ℕ) : walkFenceTiles m p [] = 0 := rfl
@[simp, grind =] theorem walkFenceTiles_cons_true (m p : ℕ) (ws : List Bool) :
    walkFenceTiles m p (true :: ws) = (p + 1) + walkFenceTiles m (m - p) ws := rfl
@[simp, grind =] theorem walkFenceTiles_cons_false (m p : ℕ) (ws : List Bool) :
    walkFenceTiles m p (false :: ws) = 1 + walkFenceTiles m (p - 1) ws := rfl

/-- Valid non-empty Section 3 digraph walk of fence length `n` starting and ending at state `0`. -/
@[expose] def IsValidSection3Walk (m n : ℕ) (w : List Bool) : Prop :=
  w ≠ [] ∧ walkState m 0 w = some 0 ∧ walkFenceTiles m 0 w = n

theorem isValidSection3Walk_def (m n : ℕ) (w : List Bool) :
    IsValidSection3Walk m n w =
      (w ≠ [] ∧ walkState m 0 w = some 0 ∧ walkFenceTiles m 0 w = n) := rfl

@[simp, grind =]
theorem isValidSection3Walk_iff {m n : ℕ} {w : List Bool} :
    IsValidSection3Walk m n w ↔
      w ≠ [] ∧ walkState m 0 w = some 0 ∧ walkFenceTiles m 0 w = n := Iff.rfl

/-- Telescoping potential relating `walkFenceTiles` and `walkCombSlots` along any valid walk. -/
theorem walk_potential {m p q : ℕ} (hp : p ≤ m) (w : List Bool)
    (hw : walkState m p w = some q) :
    2 * walkFenceTiles m p w + q = walkCombSlots m w + p := by
  induction w generalizing p with
  | nil => simp only [walkState_nil, Option.some.injEq] at hw; subst hw; simp
  | cons b ws ih =>
    cases b with
    | true =>
      simp only [walkState_cons_true] at hw
      have ih' := ih (p := m - p) (by omega) hw
      simp only [walkFenceTiles_cons_true, walkCombSlots_cons_true]; omega
    | false =>
      simp only [walkState_cons_false] at hw
      split_ifs at hw with hp0
      have ih' := ih (p := p - 1) (by omega) hw
      simp only [walkFenceTiles_cons_false, walkCombSlots_cons_false]; omega

/-- A walk starting and ending at `0` has `walkCombSlots m w = 2 * walkFenceTiles m 0 w`. -/
theorem walkCombSlots_eq_two_mul_of_walkState {m : ℕ} {w : List Bool}
    (hw : walkState m 0 w = some 0) :
    walkCombSlots m w = 2 * walkFenceTiles m 0 w := by
  have h := walk_potential (Nat.zero_le m) w hw; omega

/-- A walk with positive interior slot count is non-empty. -/
theorem walk_nonempty_of_combSlots_pos {m : ℕ} {w : List Bool}
    (h : 0 < walkCombSlots m w) : w ≠ [] := by rintro rfl; simp at h

/-- A walk with positive fence-tile count is non-empty. -/
theorem walk_nonempty_of_fenceTiles_pos {m p : ℕ} {w : List Bool}
    (h : 0 < walkFenceTiles m p w) : w ≠ [] := by rintro rfl; simp at h

/-- Predicate asserting that `F` is a union of parts of `T` inside `Finset.range N`. -/
@[expose] def IsClosedFrontier {N : ℕ} (T : Finpartition (Finset.range N)) (F : Finset ℕ) : Prop :=
  F ⊆ Finset.range N ∧ ∀ I ∈ T.parts, I ⊆ F ∨ Disjoint I F

theorem isClosedFrontier_def {N : ℕ} (T : Finpartition (Finset.range N)) (F : Finset ℕ) :
    IsClosedFrontier T F =
      (F ⊆ Finset.range N ∧ ∀ I ∈ T.parts, I ⊆ F ∨ Disjoint I F) := rfl

@[simp, grind =]
theorem isClosedFrontier_iff {N : ℕ} {T : Finpartition (Finset.range N)} {F : Finset ℕ} :
    IsClosedFrontier T F ↔
      F ⊆ Finset.range N ∧ ∀ I ∈ T.parts, I ⊆ F ∨ Disjoint I F := Iff.rfl

/-- Adding a part `J ∈ T.parts` preserves `IsClosedFrontier`. -/
theorem isClosedFrontier_union {N : ℕ} {T : Finpartition (Finset.range N)} {F J : Finset ℕ}
    (hF : IsClosedFrontier T F) (hJ : J ∈ T.parts) :
    IsClosedFrontier T (F ∪ J) := by
  refine ⟨Finset.union_subset hF.1 (T.subset hJ), fun I hI ↦ ?_⟩
  rcases hF.2 I hI with hIF | hdisjF
  · exact Or.inl (Finset.Subset.trans hIF Finset.subset_union_left)
  · by_cases hIJ : I = J
    · subst hIJ; exact Or.inl Finset.subset_union_right
    · exact Or.inr (Finset.disjoint_union_right.mpr ⟨hdisjF, T.disjoint hI hJ hIJ⟩)

end WalkAutomaton

section CombWalkBijection

private def frontierState (s p : ℕ) : ℕ :=
  if s % 2 = 0 then p - 1 else p

private def combFrontier (s p : ℕ) : Finset ℕ :=
  Finset.range s ∪ combCells 2 (s + 1) p

private def combAdvance (m s p : ℕ) : Bool → ℕ × ℕ
  | true => (s + 2 * p + 1, m + 1 - p)
  | false => (s + 2, p - 1)

private def combStepTile (m s : ℕ) : Bool → Finset ℕ
  | true => combCells 2 s (m + 2)
  | false => {s}

private def walkToCombParts (m : ℕ) : ℕ → ℕ → List Bool → Finset (Finset ℕ)
  | s, _, [] => {{s}}
  | s, p, b :: ws =>
    insert (combStepTile m s b)
      (walkToCombParts m (combAdvance m s p b).1 (combAdvance m s p b).2 ws)

private lemma not_mem_combFrontier_self (s p : ℕ) : s ∉ combFrontier s p := by
  simp only [combFrontier, Finset.mem_union, Finset.mem_range, mem_combCells_two_iff, not_or]
  exact ⟨lt_irrefl s, by rintro ⟨k, _, hk⟩; omega⟩

private lemma mem_combFrontier_of_lt {s p x : ℕ} (hx : x < s) : x ∈ combFrontier s p :=
  Finset.mem_union_left _ (Finset.mem_range.mpr hx)

private lemma combFrontier_union_singleton_zero {s : ℕ} :
    combFrontier s 0 ∪ {s} = Finset.range (s + 1) := by
  ext x
  simp only [combFrontier, combCells_zero, Finset.union_empty, Finset.mem_union,
    Finset.mem_range, Finset.mem_singleton]
  omega

private lemma combFrontier_union_singleton_pos {s p : ℕ} (hp : 1 ≤ p) :
    combFrontier s p ∪ {s} = combFrontier (s + 2) (p - 1) := by
  ext x
  simp only [combFrontier, Finset.mem_union, Finset.mem_range, mem_combCells_two_iff,
    Finset.mem_singleton]
  constructor
  · rintro ((hx | ⟨k, hk, rfl⟩) | rfl)
    · exact Or.inl (by omega)
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact Or.inl (by omega)
      · exact Or.inr ⟨k - 1, by omega, by omega⟩
    · exact Or.inl (by omega)
  · rintro (hx | ⟨k, hk, rfl⟩)
    · rcases (show x < s ∨ x = s ∨ x = s + 1 by omega) with h | rfl | rfl
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨0, hp, by omega⟩)
    · exact Or.inl (Or.inr ⟨k + 1, by omega, by omega⟩)

private lemma combFrontier_union_comb {m s p : ℕ} (hp : p ≤ m + 1) :
    combFrontier s p ∪ combCells 2 s (m + 2) = combFrontier (s + 2 * p + 1) (m + 1 - p) := by
  ext x
  simp only [combFrontier, Finset.mem_union, Finset.mem_range, mem_combCells_two_iff]
  constructor
  · rintro ((hx | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · by_cases hkp : k ≤ p
      · exact Or.inl (by omega)
      · exact Or.inr ⟨k - (p + 1), by omega, by omega⟩
  · rintro (hx | ⟨k, hk, rfl⟩)
    · by_cases hxs : x < s
      · exact Or.inl (Or.inl hxs)
      · by_cases hpar : (x - s) % 2 = 0
        · exact Or.inr ⟨(x - s) / 2, by omega, by omega⟩
        · exact Or.inl (Or.inr ⟨(x - s) / 2, by omega, by omega⟩)
    · exact Or.inr ⟨p + 1 + k, by omega, by omega⟩

private lemma disjoint_combStepTile_combFrontier {m s p : ℕ} (b : Bool) :
    Disjoint (combStepTile m s b) (combFrontier s p) := by
  rw [Finset.disjoint_left]
  intro x hx hxF
  cases b with
  | false =>
    rw [combStepTile, Finset.mem_singleton] at hx
    subst x
    exact not_mem_combFrontier_self s p hxF
  | true =>
    simp only [combStepTile, mem_combCells_two_iff] at hx
    rcases hx with ⟨k, _, hk⟩
    simp only [combFrontier, Finset.mem_union, Finset.mem_range, mem_combCells_two_iff] at hxF
    rcases hxF with h | ⟨k', _, h'⟩ <;> omega

private lemma combStepTile_nonempty {m s : ℕ} (b : Bool) : (combStepTile m s b).Nonempty := by
  cases b <;> [exact Finset.singleton_nonempty s; exact combCells_nonempty (by omega : 0 < m + 2)]

private lemma combStepTile_isTwoComb {m s : ℕ} (b : Bool) :
    ∃ a : ℕ, combStepTile m s b = combCells 2 a 1 ∨ combStepTile m s b = combCells 2 a (m + 2) := by
  cases b <;> [exact ⟨s, Or.inl (combCells_two_one s).symm⟩; exact ⟨s, Or.inr rfl⟩]

private lemma frontierState_inv_advance {m s p : ℕ} (b : Bool)
    (hinv : (s % 2 = 0 → 1 ≤ p) ∧ (s % 2 = 1 → p ≤ m) ∧ p ≤ m + 1)
    (hb : b = false → 0 < frontierState s p) :
    let s' := (combAdvance m s p b).1
    let p' := (combAdvance m s p b).2
    (s' % 2 = 0 → 1 ≤ p') ∧ (s' % 2 = 1 → p' ≤ m) ∧ p' ≤ m + 1 ∧
      frontierState s' p' =
        if b then m - frontierState s p else frontierState s p - 1 := by
  rcases hinv with ⟨heven, hodd, hle⟩
  cases b with
  | true =>
    dsimp only [combAdvance, frontierState]
    by_cases hs : s % 2 = 0
    · have hp1 := heven hs
      have hs' : (s + 2 * p + 1) % 2 = 1 := by omega
      simp only [hs, ↓reduceIte, hs']
      exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ by omega, by omega, by simp; omega⟩
    · have hp := hodd (by omega)
      have hs' : (s + 2 * p + 1) % 2 = 0 := by omega
      simp only [hs, ↓reduceIte, hs']
      exact ⟨fun _ ↦ by omega, fun h ↦ absurd h (by omega), by omega, by omega⟩
  | false =>
    have hfs := hb rfl
    dsimp only [combAdvance, frontierState] at hfs ⊢
    by_cases hs : s % 2 = 0
    · have hs' : (s + 2) % 2 = 0 := by omega
      simp only [hs, ↓reduceIte, hs'] at hfs ⊢
      exact ⟨fun _ ↦ by omega, fun h ↦ absurd h (by omega), by omega, by simp⟩
    · have hs' : (s + 2) % 2 = 1 := by omega
      simp only [hs, ↓reduceIte, hs'] at hfs ⊢
      exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ by omega, by omega, by simp⟩

private lemma walkToCombParts_spec {m : ℕ} (w : List Bool) :
    ∀ s p,
      (s % 2 = 0 → 1 ≤ p) → (s % 2 = 1 → p ≤ m) → p ≤ m + 1 →
      walkState m (frontierState s p) w = some 0 →
      let S := walkToCombParts m s p w
      (∀ I ∈ S, I.Nonempty) ∧
      (∀ I ∈ S, Disjoint I (combFrontier s p)) ∧
      (Set.Pairwise (S : Set (Finset ℕ)) Disjoint) ∧
      (∀ I ∈ S, ∃ a : ℕ, I = combCells 2 a 1 ∨ I = combCells 2 a (m + 2)) ∧
      (combFrontier s p ∪ S.biUnion id = Finset.range (s + p + walkCombSlots m w + 1)) ∧
      (s + p + walkCombSlots m w + 1) % 2 = 0 := by
  induction w with
  | nil =>
    intro s p heven _ _ hw
    simp only [walkState_nil, Option.some.injEq] at hw
    have hp01 : (s % 2 = 1 ∧ p = 0) ∨ (s % 2 = 0 ∧ p = 1) := by
      dsimp only [frontierState] at hw
      split_ifs at hw with hs
      · exact Or.inr ⟨hs, by have := heven hs; omega⟩
      · exact Or.inl ⟨by omega, hw⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro I hI; rw [walkToCombParts, Finset.mem_singleton] at hI; subst hI; simp
    · intro I hI; rw [walkToCombParts, Finset.mem_singleton] at hI; subst hI
      exact Finset.disjoint_singleton_left.mpr (not_mem_combFrontier_self s p)
    · intro I hI J hJ hne
      rw [walkToCombParts, Finset.coe_singleton, Set.mem_singleton_iff] at hI hJ
      exact (hne (hI.trans hJ.symm)).elim
    · intro I hI; rw [walkToCombParts, Finset.mem_singleton] at hI; subst hI
      exact ⟨s, Or.inl (combCells_two_one s).symm⟩
    · rw [walkToCombParts, Finset.singleton_biUnion, id_eq]
      simp only [walkCombSlots_nil, add_zero]
      rcases hp01 with ⟨hs1, rfl⟩ | ⟨hs0, rfl⟩
      · rw [combFrontier_union_singleton_zero, add_zero]
      · rw [combFrontier_union_singleton_pos le_rfl, show (1 : ℕ) - 1 = 0 from rfl]
        simp [combFrontier]
    · simp only [walkCombSlots_nil, add_zero]
      rcases hp01 with ⟨hs1, rfl⟩ | ⟨hs0, rfl⟩ <;> omega
  | cons b ws ih =>
    intro s p heven hodd hle hw
    have hb_pos : b = false → 0 < frontierState s p := by
      rintro rfl
      simp only [walkState_cons_false] at hw
      split_ifs at hw with hpos
      exact hpos
    have hadv := frontierState_inv_advance b ⟨heven, hodd, hle⟩ hb_pos
    rcases hadv with ⟨heven', hodd', hle', hfs'⟩
    have hw' : walkState m (frontierState (combAdvance m s p b).1 (combAdvance m s p b).2) ws =
        some 0 := by
      rw [hfs']
      cases b with
      | true => simpa using hw
      | false =>
        simp only [walkState_cons_false] at hw
        split_ifs at hw with hpos
        exact hw
    have ih' := ih (combAdvance m s p b).1 (combAdvance m s p b).2 heven' hodd' hle' hw'
    rcases ih' with ⟨hne', hdisjF', hpair', hcomb', hunion', hpar'⟩
    have hfront_eq :
        combFrontier (combAdvance m s p b).1 (combAdvance m s p b).2 =
          combFrontier s p ∪ combStepTile m s b := by
      cases b with
      | true => dsimp only [combAdvance, combStepTile]; exact (combFrontier_union_comb hle).symm
      | false =>
        have hp1 : 1 ≤ p := by
          have := hb_pos rfl; dsimp only [frontierState] at this; split_ifs at this <;> omega
        dsimp only [combAdvance, combStepTile]; exact (combFrontier_union_singleton_pos hp1).symm
    have hsum_eq :
        (combAdvance m s p b).1 + (combAdvance m s p b).2 + walkCombSlots m ws + 1 =
          s + p + walkCombSlots m (b :: ws) + 1 := by
      cases b with
      | true => dsimp only [combAdvance]; rw [walkCombSlots_cons_true]; omega
      | false =>
        have hp1 : 1 ≤ p := by
          have := hb_pos rfl; dsimp only [frontierState] at this; split_ifs at this <;> omega
        dsimp only [combAdvance]; rw [walkCombSlots_cons_false]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro I hI
      rw [walkToCombParts, Finset.mem_insert] at hI
      rcases hI with rfl | hI
      · exact combStepTile_nonempty b
      · exact hne' I hI
    · intro I hI
      rw [walkToCombParts, Finset.mem_insert] at hI
      rcases hI with rfl | hI
      · exact disjoint_combStepTile_combFrontier b
      · exact Disjoint.mono_right (by rw [hfront_eq]; exact Finset.subset_union_left) (hdisjF' I hI)
    · rw [walkToCombParts, Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hpair', fun I hI _ ↦ ?_⟩
      have hdisj := hdisjF' I hI
      rw [hfront_eq] at hdisj
      exact ⟨(Disjoint.mono_right Finset.subset_union_right hdisj).symm,
        Disjoint.mono_right Finset.subset_union_right hdisj⟩
    · intro I hI
      rw [walkToCombParts, Finset.mem_insert] at hI
      rcases hI with rfl | hI
      · exact combStepTile_isTwoComb b
      · exact hcomb' I hI
    · calc
        combFrontier s p ∪ (walkToCombParts m s p (b :: ws)).biUnion id
          = combFrontier s p ∪ (combStepTile m s b ∪
              (walkToCombParts m (combAdvance m s p b).1
                (combAdvance m s p b).2 ws).biUnion id) := by
              rw [walkToCombParts, Finset.biUnion_insert, id_eq]
        _ = (combFrontier s p ∪ combStepTile m s b) ∪
              (walkToCombParts m (combAdvance m s p b).1
                (combAdvance m s p b).2 ws).biUnion id := (Finset.union_assoc _ _ _).symm
        _ = Finset.range (s + p + walkCombSlots m (b :: ws) + 1) := by
              rw [← hfront_eq, hunion', hsum_eq]
    · rw [← hsum_eq]; exact hpar'

private noncomputable def walkToCombPartition (m n : ℕ) (w : List Bool)
    (hw_state : walkState m 0 w = some 0) (hw_len : walkFenceTiles m 0 w = n) :
    Finpartition (Finset.range (2 * (n + 1))) :=
  have hslots : walkCombSlots m w = 2 * n := by
    have h := walkCombSlots_eq_two_mul_of_walkState hw_state
    rw [hw_len] at h; exact h
  have hspec := walkToCombParts_spec w 1 0 (by omega) (fun _ ↦ Nat.zero_le m) (Nat.zero_le _)
    hw_state
  have hrange_eq : 1 + 0 + walkCombSlots m w + 1 = 2 * (n + 1) := by omega
  have hF0 : combFrontier 1 0 = {0} := by ext x; simp [combFrontier]
  have hunion : {0} ∪ (walkToCombParts m 1 0 w).biUnion id = Finset.range (2 * (n + 1)) := by
    rw [← hF0, ← hrange_eq]; exact hspec.2.2.2.2.1
  have hdisj0 : ∀ I ∈ walkToCombParts m 1 0 w, Disjoint I {0} := by
    intro I hI; rw [← hF0]; exact hspec.2.1 I hI
  Finpartition.ofExistsUnique
    (insert {0} (walkToCombParts m 1 0 w))
    (fun I hI x hx ↦ by
      rw [← hunion]
      rcases Finset.mem_insert.mp hI with rfl | hI'
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨I, hI', hx⟩))
    (fun x hx ↦ by
      rw [← hunion, Finset.mem_union] at hx
      rcases hx with hx0 | hxS
      · refine ⟨{0}, ⟨Finset.mem_insert_self _ _, hx0⟩, ?_⟩
        rintro I ⟨hI, hxI⟩
        rcases Finset.mem_insert.mp hI with rfl | hI'
        · rfl
        · exact (Finset.disjoint_left.mp (hdisj0 I hI') hxI hx0).elim
      · rcases Finset.mem_biUnion.mp hxS with ⟨I, hI, hxI⟩
        refine ⟨I, ⟨Finset.mem_insert_of_mem hI, hxI⟩, ?_⟩
        rintro J ⟨hJ, hxJ⟩
        rcases Finset.mem_insert.mp hJ with rfl | hJ'
        · exact (Finset.disjoint_left.mp (hdisj0 I hI) hxI hxJ).elim
        · by_contra hne
          exact (Finset.disjoint_left.mp (hspec.2.2.1 hJ' hI hne) hxJ hxI).elim)
    (fun h ↦ by
      rcases Finset.mem_insert.mp h with h0 | h'
      · exact (Finset.singleton_ne_empty 0 h0.symm).elim
      · exact (hspec.1 ∅ h').ne_empty rfl)

private lemma walkToCombPartition_parts {m n : ℕ} (w : List Bool)
    (hw_state : walkState m 0 w = some 0) (hw_len : walkFenceTiles m 0 w = n) :
    (walkToCombPartition m n w hw_state hw_len).parts = insert {0} (walkToCombParts m 1 0 w) := by
  dsimp only [walkToCombPartition]
  exact Finpartition.ofExistsUnique_parts _ _ _ _

private lemma walkToCombParts_not_splittable {m : ℕ} (w : List Bool) :
    ∀ s p j,
      (s % 2 = 0 → 1 ≤ p) → (s % 2 = 1 → p ≤ m) → p ≤ m + 1 →
      walkState m (frontierState s p) w = some 0 →
      2 * j < s + p + walkCombSlots m w + 1 →
      s < 2 * j →
      (∀ x ∈ combFrontier s p, x < 2 * j) →
      (∀ I ∈ walkToCombParts m s p w, (∀ x ∈ I, x < 2 * j) ∨ (∀ x ∈ I, 2 * j ≤ x)) →
      False := by
  induction w with
  | nil =>
    intro s p j heven _ _ hw hj_lt hs_lt _ _
    simp only [walkState_nil, Option.some.injEq] at hw
    simp only [walkCombSlots_nil, add_zero] at hj_lt
    dsimp only [frontierState] at hw
    split_ifs at hw with hs
    · have hp1 := heven hs
      omega
    · subst hw; omega
  | cons b ws ih =>
    intro s p j heven hodd hle hw hj_lt hs_lt hF_lt hsplit
    have hb_pos : b = false → 0 < frontierState s p := by
      rintro rfl
      simp only [walkState_cons_false] at hw
      split_ifs at hw with hpos; exact hpos
    have hadv := frontierState_inv_advance b ⟨heven, hodd, hle⟩ hb_pos
    rcases hadv with ⟨heven', hodd', hle', hfs'⟩
    have hw' : walkState m (frontierState (combAdvance m s p b).1 (combAdvance m s p b).2) ws =
        some 0 := by
      rw [hfs']
      cases b with
      | true => simpa using hw
      | false => simp only [walkState_cons_false] at hw; split_ifs at hw with hpos; exact hw
    have htile_lt : ∀ x ∈ combStepTile m s b, x < 2 * j := by
      have hmem : combStepTile m s b ∈ walkToCombParts m s p (b :: ws) := by
        rw [walkToCombParts]; exact Finset.mem_insert_self _ _
      rcases hsplit _ hmem with hlt | hge
      · exact hlt
      · have hs_in : s ∈ combStepTile m s b := by
          cases b with
          | false => exact Finset.mem_singleton_self s
          | true => exact start_mem_combCells (by omega)
        have := hge s hs_in; omega
    have hfront_eq :
        combFrontier (combAdvance m s p b).1 (combAdvance m s p b).2 =
          combFrontier s p ∪ combStepTile m s b := by
      cases b with
      | true => dsimp only [combAdvance, combStepTile]; exact (combFrontier_union_comb hle).symm
      | false =>
        have hp1 : 1 ≤ p := by
          have := hb_pos rfl; dsimp only [frontierState] at this; split_ifs at this <;> omega
        dsimp only [combAdvance, combStepTile]; exact (combFrontier_union_singleton_pos hp1).symm
    have hF_lt' : ∀ x ∈ combFrontier (combAdvance m s p b).1 (combAdvance m s p b).2,
        x < 2 * j := by
      rw [hfront_eq]
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hF_lt x h
      · exact htile_lt x h
    have hs_lt' : (combAdvance m s p b).1 < 2 * j := by
      by_cases hp' : 1 ≤ (combAdvance m s p b).2
      · exact Nat.lt_of_succ_lt (hF_lt' _ (Finset.mem_union_right _
          (mem_combCells_two_iff.mpr ⟨0, hp', rfl⟩)))
      · have hp0 : (combAdvance m s p b).2 = 0 := by omega
        have hs_odd : (combAdvance m s p b).1 % 2 = 1 := by
          by_contra hs_ev; have := heven' (by omega); omega
        have hs_pred_lt : (combAdvance m s p b).1 - 1 < 2 * j := by
          cases b with
          | false =>
            have hp1 : 1 ≤ p := by
              have := hb_pos rfl; dsimp only [frontierState] at this; split_ifs at this <;> omega
            have hs1_lt := hF_lt (s + 1) (Finset.mem_union_right _
              (mem_combCells_two_iff.mpr ⟨0, hp1, by omega⟩))
            dsimp only [combAdvance] at hs_odd ⊢; omega
          | true =>
            dsimp only [combAdvance] at hs_odd ⊢
            by_cases hp0' : p = 0
            · subst hp0'; have hlt0 := htile_lt s (start_mem_combCells (by omega)); omega
            · have hltp := htile_lt (s + 2 * p) (mem_combCells_two_iff.mpr ⟨p, by omega, rfl⟩)
              omega
        omega
    have hsum_eq :
        (combAdvance m s p b).1 + (combAdvance m s p b).2 + walkCombSlots m ws + 1 =
          s + p + walkCombSlots m (b :: ws) + 1 := by
      cases b with
      | true => dsimp only [combAdvance]; rw [walkCombSlots_cons_true]; omega
      | false =>
        have hp1 : 1 ≤ p := by
          have := hb_pos rfl; dsimp only [frontierState] at this; split_ifs at this <;> omega
        dsimp only [combAdvance]; rw [walkCombSlots_cons_false]; omega
    exact ih (combAdvance m s p b).1 (combAdvance m s p b).2 j heven' hodd' hle' hw'
      (hsum_eq ▸ hj_lt) hs_lt' hF_lt' fun I hI ↦
        hsplit I (by rw [walkToCombParts]; exact Finset.mem_insert_of_mem hI)

private lemma walkToCombPartition_isMixedCombMetatile {m n : ℕ} (hn : 1 ≤ n) (w : List Bool)
    (hw_state : walkState m 0 w = some 0) (hw_len : walkFenceTiles m 0 w = n) :
    IsMixedCombMetatile 1 (m + 2) (n + 1) (walkToCombPartition m n w hw_state hw_len) ∧
      {0} ∈ (walkToCombPartition m n w hw_state hw_len).parts := by
  let T := walkToCombPartition m n w hw_state hw_len
  have hparts : T.parts = insert {0} (walkToCombParts m 1 0 w) :=
    walkToCombPartition_parts w hw_state hw_len
  have h0 : {0} ∈ T.parts := by rw [hparts]; exact Finset.mem_insert_self _ _
  have hslots : walkCombSlots m w = 2 * n := by
    have h := walkCombSlots_eq_two_mul_of_walkState hw_state
    rw [hw_len] at h; exact h
  have hwne : w ≠ [] := walk_nonempty_of_fenceTiles_pos (hw_len.symm ▸ hn)
  obtain ⟨b, ws, rfl⟩ := List.exists_cons_of_ne_nil hwne
  have hb_true : b = true := by cases b with | true => rfl | false => simp at hw_state
  subst hb_true
  have hC : combCells 2 1 (m + 2) ∈ T.parts := by
    rw [hparts]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have htwo : IsTwoCombTiling 1 (m + 2) (n + 1) T := by
    have hspec := walkToCombParts_spec (true :: ws) 1 0 (by omega) (fun _ ↦ Nat.zero_le m)
      (Nat.zero_le _) hw_state
    intro I hI
    rw [hparts, Finset.mem_insert] at hI
    rcases hI with rfl | hI'
    · exact ⟨0, Or.inl (combCells_two_one 0).symm⟩
    · exact hspec.2.2.2.1 I hI'
  have hnosplit : ∀ j : ℕ, ¬ IsSplittableAt T j := by
    rintro j ⟨hj0, hj_lt, hsplit⟩
    refine walkToCombParts_not_splittable (true :: ws) 1 0 j (by omega) (fun _ ↦ Nat.zero_le m)
      (Nat.zero_le _) hw_state (by rw [hslots]; omega) (by omega) ?_ fun I hI ↦
      hsplit I (by rw [hparts]; exact Finset.mem_insert_of_mem hI)
    intro x hx; have hx0 : x = 0 := by simpa [combFrontier] using hx
    rw [hx0]; omega
  refine ⟨⟨⟨by omega, htwo, hnosplit⟩,
    ⟨{0}, h0, 0, (combCells_two_one 0).symm⟩,
    ⟨combCells 2 1 (m + 2), hC, 1, rfl⟩⟩, h0⟩

private noncomputable def combToWalkAux (m n : ℕ)
    (T : Finpartition (Finset.range (2 * (n + 1)))) (s p : ℕ) : List Bool :=
  if hlt : s + p < 2 * (n + 1) then
    if h1 : #(T.part s) = 1 then
      if hp : frontierState s p = 0 then []
      else
        have hdec : 2 * (n + 1) - (s + 2 + (p - 1)) < 2 * (n + 1) - (s + p) := by
          dsimp only [frontierState] at hp; split_ifs at hp <;> omega
        false :: combToWalkAux m n T (s + 2) (p - 1)
    else
      have hdec : 2 * (n + 1) - (s + 2 * p + 1 + (m + 1 - p)) < 2 * (n + 1) - (s + p) := by omega
      true :: combToWalkAux m n T (s + 2 * p + 1) (m + 1 - p)
  else []
termination_by 2 * (n + 1) - (s + p)

private lemma combToWalkAux_eq (m n : ℕ)
    (T : Finpartition (Finset.range (2 * (n + 1)))) (s p : ℕ) :
    combToWalkAux m n T s p =
      if s + p < 2 * (n + 1) then
        if #(T.part s) = 1 then
          if frontierState s p = 0 then []
          else false :: combToWalkAux m n T (s + 2) (p - 1)
        else true :: combToWalkAux m n T (s + 2 * p + 1) (m + 1 - p)
      else [] := by
  conv_lhs => rw [combToWalkAux]
  rfl

private lemma filter_disjoint_union_part {N : ℕ} {T : Finpartition (Finset.range N)}
    {F J : Finset ℕ} (hJ : J ∈ T.parts) (hdisj : Disjoint J F) :
    T.parts.filter (fun I ↦ Disjoint I F) =
      insert J (T.parts.filter fun I ↦ Disjoint I (F ∪ J)) := by
  ext I
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.disjoint_union_right]
  constructor
  · rintro ⟨hI, hId⟩
    by_cases hIJ : I = J
    · exact Or.inl hIJ
    · exact Or.inr ⟨hI, hId, T.disjoint hI hJ hIJ⟩
  · rintro (rfl | ⟨hI, hId, _⟩)
    · exact ⟨hJ, hdisj⟩
    · exact ⟨hI, hId⟩

private lemma combToWalkAux_spec {m n : ℕ} {T : Finpartition (Finset.range (2 * (n + 1)))}
    (hT : IsCombMetatile 1 (m + 2) (n + 1) T) :
    ∀ d s p, 2 * (n + 1) - (s + p) = d →
      (s % 2 = 0 → 1 ≤ p) → (s % 2 = 1 → p ≤ m) → p ≤ m + 1 →
      s < 2 * (n + 1) → IsClosedFrontier T (combFrontier s p) →
      let w := combToWalkAux m n T s p
      walkState m (frontierState s p) w = some 0 ∧
        s + p + walkCombSlots m w + 1 = 2 * (n + 1) ∧
        T.parts.filter (fun I ↦ Disjoint I (combFrontier s p)) = walkToCombParts m s p w := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro s p hd heven hodd hle hslt hclosed
    have hcl := isClosedFrontier_iff.mp hclosed
    have hsp_lt : s + p < 2 * (n + 1) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · omega
      · have hm : s + 2 * p - 1 ∈ combFrontier s p :=
          Finset.mem_union_right _ (mem_combCells_two_iff.mpr ⟨p - 1, by omega, by omega⟩)
        have hmr := Finset.mem_range.mp (hcl.1 hm)
        omega
    have hsr : s ∈ Finset.range (2 * (n + 1)) := Finset.mem_range.mpr hslt
    have hpart_mem : T.part s ∈ T.parts := T.part_mem.mpr hsr
    have hpart_disj : Disjoint (T.part s) (combFrontier s p) := by
      rcases hcl.2 (T.part s) hpart_mem with hsub | hdisj
      · exact absurd (hsub (T.mem_part hsr)) (not_mem_combFrontier_self s p)
      · exact hdisj
    have hpart_ge : ∀ x ∈ T.part s, s ≤ x := fun x hx ↦ by
      by_contra hlt
      exact Finset.disjoint_left.mp hpart_disj hx (mem_combFrontier_of_lt (Nat.lt_of_not_le hlt))
    have hpart_cases : T.part s = {s} ∨ T.part s = combCells 2 s (m + 2) := by
      rcases hT.2.1 (T.part s) hpart_mem with ⟨a, ha | ha⟩
      · rw [combCells_two_one] at ha
        have has : a = s := (Finset.mem_singleton.mp (ha ▸ T.mem_part hsr)).symm
        exact Or.inl (by rw [ha, has])
      · have hsm : s ∈ combCells 2 a (m + 2) := ha ▸ T.mem_part hsr
        rcases mem_combCells_two_iff.mp hsm with ⟨k, _, hka⟩
        have ha_ge : s ≤ a := hpart_ge a (ha ▸ start_mem_combCells (by omega))
        have has : a = s := by omega
        exact Or.inr (by rw [ha, has])
    have hsplittable_exit : ∀ N : ℕ, N % 2 = 0 → N ≤ 2 * (n + 1) → 0 < N →
        IsClosedFrontier T (Finset.range N) → N = 2 * (n + 1) := fun N hN2 hNle hN0 hNc ↦ by
      by_contra hne
      refine hT.2.2 (N / 2) ⟨by omega, by omega, fun I hI ↦ ?_⟩
      rcases (isClosedFrontier_iff.mp hNc).2 I hI with hsub | hdisj
      · exact Or.inl fun x hx ↦ by have := Finset.mem_range.mp (hsub hx); omega
      · refine Or.inr fun x hx ↦ ?_
        by_contra hlt; exact Finset.disjoint_left.mp hdisj hx (Finset.mem_range.mpr (by omega))
    rcases hpart_cases with h1 | hC
    · have hcard1 : #(T.part s) = 1 := by rw [h1, Finset.card_singleton]
      by_cases hfs0 : frontierState s p = 0
      · have hw_eq : combToWalkAux m n T s p = [] := by
          rw [combToWalkAux_eq]; simp [hsp_lt, hcard1, hfs0]
        rw [hw_eq]
        have hN_eq : s + p + 1 = 2 * (n + 1) := by
          have hcl' : IsClosedFrontier T (combFrontier s p ∪ {s}) :=
            h1 ▸ isClosedFrontier_union hclosed hpart_mem
          dsimp only [frontierState] at hfs0
          split_ifs at hfs0 with hs2
          · have hp1 : p = 1 := by have := heven hs2; omega
            subst hp1
            rw [combFrontier_union_singleton_pos le_rfl] at hcl'
            have hF' : combFrontier (s + 2) 0 = Finset.range (s + 2) := by simp [combFrontier]
            rw [hF'] at hcl'
            have hs1_lt := Finset.mem_range.mp (hcl.1 (Finset.mem_union_right _
              (mem_combCells_two_iff.mpr ⟨0, Nat.zero_lt_one, rfl⟩)))
            have := hsplittable_exit (s + 2) (by omega) (by omega) (by omega) hcl'
            omega
          · subst hfs0
            rw [combFrontier_union_singleton_zero] at hcl'
            have := hsplittable_exit (s + 1) (by omega) (by omega) (by omega) hcl'
            omega
        have hfilt : T.parts.filter (fun I ↦ Disjoint I (combFrontier s p)) = {{s}} := by
          ext I; simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hI, hIdisj⟩ ↦ ?_,
            fun hIeq ↦ by subst hIeq; exact ⟨h1 ▸ hpart_mem, h1 ▸ hpart_disj⟩⟩
          rcases T.nonempty_of_mem_parts hI with ⟨x, hxI⟩
          have hx_not : x ∉ combFrontier s p := Finset.disjoint_left.mp hIdisj hxI
          have hx_range := Finset.mem_range.mp (T.subset hI hxI)
          have hxs : x = s := by
            dsimp only [frontierState] at hfs0
            split_ifs at hfs0 with hs2
            · have hp1 : p = 1 := by have := heven hs2; omega
              subst hp1
              have hxs_ge : s ≤ x := by
                by_contra hlt; exact hx_not (mem_combFrontier_of_lt (by omega))
              have hx_ne1 : x ≠ s + 1 := by
                rintro rfl
                exact hx_not (Finset.mem_union_right _
                  (mem_combCells_two_iff.mpr ⟨0, Nat.zero_lt_one, rfl⟩))
              omega
            · subst hfs0
              have hxs_ge : s ≤ x := by
                by_contra hlt; exact hx_not (mem_combFrontier_of_lt (by omega))
              omega
          subst hxs
          exact h1 ▸ (T.part_eq_of_mem hI hxI).symm
        exact ⟨by simp [hfs0], by simp [hN_eq], by simp [walkToCombParts, hfilt]⟩
      · have hp1 : 1 ≤ p := by
          dsimp only [frontierState] at hfs0; split_ifs at hfs0 <;> omega
        have hw_eq : combToWalkAux m n T s p = false :: combToWalkAux m n T (s + 2) (p - 1) := by
          rw [combToWalkAux_eq]; simp [hsp_lt, hcard1, hfs0]
        rw [hw_eq]
        have hclosed' : IsClosedFrontier T (combFrontier (s + 2) (p - 1)) := by
          rw [← combFrontier_union_singleton_pos hp1, ← h1]
          exact isClosedFrontier_union hclosed hpart_mem
        have hs'lt : s + 2 < 2 * (n + 1) := by
          rcases Nat.eq_zero_or_pos (p - 1) with hp' | hp'
          · have hs1_lt := Finset.mem_range.mp (hcl.1 (Finset.mem_union_right _
              (mem_combCells_two_iff.mpr ⟨0, hp1, rfl⟩)))
            have hs2 : s % 2 ≠ 0 := by
              intro h; dsimp only [frontierState] at hfs0; simp [h] at hfs0; omega
            omega
          · have hs3_lt := Finset.mem_range.mp ((isClosedFrontier_iff.mp hclosed').1
              (Finset.mem_union_right _ (mem_combCells_two_iff.mpr ⟨0, hp', rfl⟩)))
            omega
        have hadv := frontierState_inv_advance (m := m) false ⟨heven, hodd, hle⟩
          (fun _ ↦ Nat.pos_of_ne_zero hfs0)
        dsimp only [combAdvance] at hadv
        have hih := ih (2 * (n + 1) - (s + 2 + (p - 1))) (by omega) (s + 2) (p - 1) rfl
          hadv.1 hadv.2.1 hadv.2.2.1 hs'lt hclosed'
        have hfilt_eq := filter_disjoint_union_part (h1 ▸ hpart_mem) (h1 ▸ hpart_disj)
        rw [combFrontier_union_singleton_pos hp1] at hfilt_eq
        refine ⟨?_, ?_, ?_⟩
        · simp only [walkState_cons_false, Nat.pos_of_ne_zero hfs0, ↓reduceIte]
          have hfs' : frontierState (s + 2) (p - 1) = frontierState s p - 1 := by
            simpa using hadv.2.2.2
          rw [← hfs']; exact hih.1
        · simp only [walkCombSlots_cons_false]; omega
        · rw [hfilt_eq, walkToCombParts]
          dsimp only [combStepTile, combAdvance]; rw [hih.2.2]
    · have hcardC : #(T.part s) ≠ 1 := by
        rw [hC, card_combCells (by omega)]; omega
      have hw_eq : combToWalkAux m n T s p =
          true :: combToWalkAux m n T (s + 2 * p + 1) (m + 1 - p) := by
        rw [combToWalkAux_eq]; simp [hsp_lt, hcardC]
      rw [hw_eq]
      have hclosed' : IsClosedFrontier T (combFrontier (s + 2 * p + 1) (m + 1 - p)) := by
        rw [← combFrontier_union_comb hle, ← hC]
        exact isClosedFrontier_union hclosed hpart_mem
      have hs'lt : s + 2 * p + 1 < 2 * (n + 1) := by
        rcases Nat.eq_zero_or_pos (m + 1 - p) with hp' | hp'
        · have hs2 : s % 2 = 0 := by by_contra hne; have := hodd (by omega); omega
          have htop : s + 2 * (m + 1) ∈ combCells 2 s (m + 2) :=
            mem_combCells_two_iff.mpr ⟨m + 1, by omega, rfl⟩
          rw [← hC] at htop
          have htop_lt := Finset.mem_range.mp (T.subset hpart_mem htop)
          omega
        · have hs1_lt := Finset.mem_range.mp ((isClosedFrontier_iff.mp hclosed').1
            (Finset.mem_union_right _ (mem_combCells_two_iff.mpr ⟨0, hp', rfl⟩)))
          omega
      have hadv := frontierState_inv_advance (m := m) true ⟨heven, hodd, hle⟩
        (fun h ↦ by cases h)
      dsimp only [combAdvance] at hadv
      have hih := ih (2 * (n + 1) - (s + 2 * p + 1 + (m + 1 - p))) (by omega)
        (s + 2 * p + 1) (m + 1 - p) rfl hadv.1 hadv.2.1 hadv.2.2.1 hs'lt hclosed'
      have hfilt_eq := filter_disjoint_union_part (hC ▸ hpart_mem) (hC ▸ hpart_disj)
      rw [combFrontier_union_comb hle] at hfilt_eq
      refine ⟨?_, ?_, ?_⟩
      · simp only [walkState_cons_true]
        have hfs' : frontierState (s + 2 * p + 1) (m + 1 - p) = m - frontierState s p := by
          simpa using hadv.2.2.2
        rw [← hfs']; exact hih.1
      · simp only [walkCombSlots_cons_true]; omega
      · rw [hfilt_eq, walkToCombParts]
        dsimp only [combStepTile, combAdvance]; rw [hih.2.2]

private lemma walkToCombParts_inj {m : ℕ} (w₁ : List Bool) :
    ∀ s p (w₂ : List Bool),
      (s % 2 = 0 → 1 ≤ p) → (s % 2 = 1 → p ≤ m) → p ≤ m + 1 →
      walkState m (frontierState s p) w₁ = some 0 →
      walkState m (frontierState s p) w₂ = some 0 →
      walkToCombParts m s p w₁ = walkToCombParts m s p w₂ →
      w₁ = w₂ := by
  induction w₁ with
  | nil =>
    intro s p w₂ _ _ _ hw₁ hw₂ heq
    simp only [walkState_nil, Option.some.injEq] at hw₁
    cases w₂ with
    | nil => rfl
    | cons b ws =>
      have hmem : combStepTile m s b ∈ walkToCombParts m s p [] := by
        rw [heq, walkToCombParts]; exact Finset.mem_insert_self _ _
      rw [walkToCombParts, Finset.mem_singleton] at hmem
      cases b with
      | true =>
        have hc := congrArg Finset.card hmem
        rw [combStepTile, card_combCells (by omega), Finset.card_singleton] at hc; omega
      | false =>
        simp only [walkState_cons_false, hw₁, lt_self_iff_false, ↓reduceIte] at hw₂; cases hw₂
  | cons b₁ ws₁ ih =>
    intro s p w₂ heven hodd hle hw₁ hw₂ heq
    cases w₂ with
    | nil =>
      simp only [walkState_nil, Option.some.injEq] at hw₂
      have hmem : combStepTile m s b₁ ∈ walkToCombParts m s p [] := by
        rw [← heq, walkToCombParts]; exact Finset.mem_insert_self _ _
      rw [walkToCombParts, Finset.mem_singleton] at hmem
      cases b₁ with
      | true =>
        have hc := congrArg Finset.card hmem
        rw [combStepTile, card_combCells (by omega), Finset.card_singleton] at hc; omega
      | false =>
        simp only [walkState_cons_false, hw₂, lt_self_iff_false, ↓reduceIte] at hw₁; cases hw₁
    | cons b₂ ws₂ =>
      have hb_pos : ∀ b (ws : List Bool), walkState m (frontierState s p) (b :: ws) = some 0 →
          b = false → 0 < frontierState s p := by
        rintro b ws hws rfl
        simp only [walkState_cons_false] at hws; split_ifs at hws with hpos; exact hpos
      have hadv₁ := frontierState_inv_advance b₁ ⟨heven, hodd, hle⟩ (hb_pos b₁ ws₁ hw₁)
      have hadv₂ := frontierState_inv_advance b₂ ⟨heven, hodd, hle⟩ (hb_pos b₂ ws₂ hw₂)
      have hw_tail : ∀ b (ws : List Bool) (hbp : b = false → 0 < frontierState s p),
          walkState m (frontierState s p) (b :: ws) = some 0 →
          walkState m (frontierState (combAdvance m s p b).1 (combAdvance m s p b).2) ws =
            some 0 := by
        intro b ws hbp hws
        rw [(frontierState_inv_advance b ⟨heven, hodd, hle⟩ hbp).2.2.2]
        cases b with
        | true => simpa using hws
        | false => simp only [walkState_cons_false] at hws; split_ifs at hws; exact hws
      have hw₁' := hw_tail b₁ ws₁ (hb_pos b₁ ws₁ hw₁) hw₁
      have hw₂' := hw_tail b₂ ws₂ (hb_pos b₂ ws₂ hw₂) hw₂
      have hnot_in_tail : ∀ b (ws : List Bool),
          (b = false → 0 < frontierState s p) →
          walkState m (frontierState (combAdvance m s p b).1 (combAdvance m s p b).2) ws =
            some 0 →
          ∀ I ∈ walkToCombParts m (combAdvance m s p b).1 (combAdvance m s p b).2 ws, s ∉ I := by
        intro b ws hbp hws I hI hsI
        have hadvb := frontierState_inv_advance b ⟨heven, hodd, hle⟩ hbp
        have hspec := walkToCombParts_spec ws (combAdvance m s p b).1 (combAdvance m s p b).2
          hadvb.1 hadvb.2.1 hadvb.2.2.1 hws
        have hsF : s ∈ combFrontier (combAdvance m s p b).1 (combAdvance m s p b).2 := by
          cases b <;> dsimp only [combAdvance] <;> exact mem_combFrontier_of_lt (by omega)
        exact Finset.disjoint_left.mp (hspec.2.1 I hI) hsI hsF
      have hstep_in : ∀ b, s ∈ combStepTile m s b := fun b ↦ by
        cases b <;> [exact Finset.mem_singleton_self s; exact start_mem_combCells (by omega)]
      have hmem₁ : combStepTile m s b₁ ∈ walkToCombParts m s p (b₂ :: ws₂) := by
        rw [← heq, walkToCombParts]; exact Finset.mem_insert_self _ _
      rw [walkToCombParts, Finset.mem_insert] at hmem₁
      have htile_eq : combStepTile m s b₁ = combStepTile m s b₂ := by
        rcases hmem₁ with h | h
        · exact h
        · exact (hnot_in_tail b₂ ws₂ (hb_pos b₂ ws₂ hw₂) hw₂' _ h (hstep_in b₁)).elim
      have hb_eq : b₁ = b₂ := by
        have hc := congrArg Finset.card htile_eq
        cases b₁ <;> cases b₂
        · rfl
        · simp [combStepTile] at hc
        · simp [combStepTile] at hc
        · rfl
      subst hb_eq
      have hnot₁ : combStepTile m s b₁ ∉
          walkToCombParts m (combAdvance m s p b₁).1 (combAdvance m s p b₁).2 ws₁ := fun h ↦
        hnot_in_tail b₁ ws₁ (hb_pos b₁ ws₁ hw₁) hw₁' _ h (hstep_in b₁)
      have hnot₂ : combStepTile m s b₁ ∉
          walkToCombParts m (combAdvance m s p b₁).1 (combAdvance m s p b₁).2 ws₂ := fun h ↦
        hnot_in_tail b₁ ws₂ (hb_pos b₁ ws₂ hw₂) hw₂' _ h (hstep_in b₁)
      have htail_eq :
          walkToCombParts m (combAdvance m s p b₁).1 (combAdvance m s p b₁).2 ws₁ =
            walkToCombParts m (combAdvance m s p b₁).1 (combAdvance m s p b₁).2 ws₂ := by
        have her := congrArg (fun S ↦ Finset.erase S (combStepTile m s b₁)) heq
        dsimp only [walkToCombParts] at her
        rwa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at her
      congr 1
      exact ih (combAdvance m s p b₁).1 (combAdvance m s p b₁).2 ws₂
        hadv₁.1 hadv₁.2.1 hadv₁.2.2.1 hw₁' hw₂' htail_eq

private lemma isClosedFrontier_combFrontier_one_zero {n : ℕ}
    {T : Finpartition (Finset.range (2 * (n + 1)))} (h0 : {0} ∈ T.parts) :
    IsClosedFrontier T (combFrontier 1 0) := by
  have hF0 : combFrontier 1 0 = {0} := by ext x; simp [combFrontier]
  rw [isClosedFrontier_iff, hF0]
  refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)), fun I hI ↦ ?_⟩
  by_cases hI0 : I = {0}
  · subst hI0; exact Or.inl Subset.rfl
  · exact Or.inr (T.disjoint hI h0 hI0)

/-- Explicit bijection between `{0}`-headed mixed `(1, m + 2)`-comb metatiles of length `n + 1`
(`1 ≤ n`) and valid Section 3 digraph walks of fence length `n`. -/
noncomputable def headZeroCombEquivWalk (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    { T : Finpartition (Finset.range (2 * (n + 1))) //
        IsMixedCombMetatile 1 (m + 2) (n + 1) T ∧ {0} ∈ T.parts } ≃
      { w : List Bool // IsValidSection3Walk m n w } where
  toFun T :=
    have hspec := combToWalkAux_spec T.2.1.1 (2 * (n + 1) - 1) 1 0 rfl (by omega)
      (fun _ ↦ Nat.zero_le m) (Nat.zero_le _) (by omega)
      (isClosedFrontier_combFrontier_one_zero T.2.2)
    have hslots : walkCombSlots m (combToWalkAux m n T.1 1 0) = 2 * n := by omega
    have hfence : walkFenceTiles m 0 (combToWalkAux m n T.1 1 0) = n := by
      have h := walkCombSlots_eq_two_mul_of_walkState hspec.1
      rw [hslots] at h; omega
    ⟨combToWalkAux m n T.1 1 0,
      isValidSection3Walk_iff.mpr
        ⟨walk_nonempty_of_combSlots_pos (by rw [hslots]; omega), hspec.1, hfence⟩⟩
  invFun w :=
    have hw := isValidSection3Walk_iff.mp w.2
    ⟨walkToCombPartition m n w.1 hw.2.1 hw.2.2,
      walkToCombPartition_isMixedCombMetatile hn w.1 hw.2.1 hw.2.2⟩
  left_inv T := by
    apply Subtype.ext; ext I
    have hspec := combToWalkAux_spec T.2.1.1 (2 * (n + 1) - 1) 1 0 rfl (by omega)
      (fun _ ↦ Nat.zero_le m) (Nat.zero_le _) (by omega)
      (isClosedFrontier_combFrontier_one_zero T.2.2)
    dsimp only
    rw [walkToCombPartition_parts, ← hspec.2.2]
    have hF0 : combFrontier 1 0 = {0} := by ext x; simp [combFrontier]
    rw [hF0]; simp only [Finset.mem_insert, Finset.mem_filter]
    refine ⟨fun h ↦ by rcases h with rfl | ⟨hI, _⟩ <;> [exact T.2.2; exact hI], fun hI ↦ ?_⟩
    by_cases hI0 : I = {0}
    · exact Or.inl hI0
    · exact Or.inr ⟨hI, T.1.disjoint hI T.2.2 hI0⟩
  right_inv w := by
    apply Subtype.ext; dsimp only
    have hw := isValidSection3Walk_iff.mp w.2
    let T := walkToCombPartition m n w.1 hw.2.1 hw.2.2
    have hT := walkToCombPartition_isMixedCombMetatile hn w.1 hw.2.1 hw.2.2
    have hspec := combToWalkAux_spec hT.1.1 (2 * (n + 1) - 1) 1 0 rfl (by omega)
      (fun _ ↦ Nat.zero_le m) (Nat.zero_le _) (by omega)
      (isClosedFrontier_combFrontier_one_zero hT.2)
    have hF0 : combFrontier 1 0 = {0} := by ext x; simp [combFrontier]
    have hspec_w := walkToCombParts_spec w.1 1 0 (by omega) (fun _ ↦ Nat.zero_le m) (Nat.zero_le _)
      hw.2.1
    have hparts_eq :
        walkToCombParts m 1 0 (combToWalkAux m n T 1 0) = walkToCombParts m 1 0 w.1 := by
      rw [← hspec.2.2, walkToCombPartition_parts, hF0]
      ext I; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hI, hdisj⟩
        · simp at hdisj
        · exact hI
      · intro hI
        exact ⟨Or.inr hI, hF0 ▸ hspec_w.2.1 I hI⟩
    exact walkToCombParts_inj (combToWalkAux m n T 1 0) 1 0 w.1 (by omega)
      (fun _ ↦ Nat.zero_le m) (Nat.zero_le _) hspec.1 hw.2.1 hparts_eq

end CombWalkBijection

/-! ### Concrete Non-Vacuity Witness (`m = 1`, `l = 3`) -/

/-- Non-vacuity witness at `m = 1`, `l = 3` (`n = 2`): the canonical `{0}`-headed mixed
`(1, 3)`-metatile `{{0}, {1, 3, 5}, {2}, {4}}` corresponds to the valid walk `[true, false]`,
has interior slot-sum `4 = 2 * (3 - 1)`, and symbolic word `[1, 3, 1, 1]`. -/
theorem halfSquareWalks_witness_one_three :
    let w : List Bool := [true, false]
    IsValidSection3Walk 1 2 w ∧
      walkCombSlots 1 w = 4 ∧
      ∃ T : Finpartition (Finset.range (2 * 3)),
        IsMixedCombMetatile 1 (1 + 2) 3 T ∧
          {0} ∈ T.parts ∧
          ({2 * 3 - 2} ∈ T.parts ∨ {2 * 3 - 1} ∈ T.parts) ∧
          (combSymbolicWord T).head? = some 1 ∧
          (combSymbolicWord T).getLast? = some 1 ∧
          ∑ I ∈ interiorCombParts T, #I = 4 := by
  let w : List Bool := [true, false]
  have hw_state : walkState 1 0 w = some 0 := by decide
  have hw_len : walkFenceTiles 1 0 w = 2 := by decide
  have hw : IsValidSection3Walk 1 2 w :=
    isValidSection3Walk_iff.mpr ⟨by decide, hw_state, hw_len⟩
  have hslots : walkCombSlots 1 w = 4 := by decide
  let T := (headZeroCombEquivWalk 1 (by omega : 1 ≤ 2)).symm ⟨w, hw⟩
  have hpair := mixedCombMetatile_pair_starts_and_ends_with_halfSquare T.2.1
  have hend := hpair.2.2 T.1 (Finset.mem_insert_self _ _) T.2.2
  have hsum := sum_card_interiorCombParts T.2.1 T.2.2
  exact ⟨hw, hslots, T.1, T.2.1, T.2.2, hend.1, hend.2.1, hend.2.2, hsum⟩

end Papers.arxiv_2107_02589
