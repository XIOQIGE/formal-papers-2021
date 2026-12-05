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
# Non-Mixed Comb Metatile Classification and Last-Metatile Decomposition

This module formalizes the classification of non-mixed `(m_1, m_2)`-comb metatiles and the general
last-metatile decomposition recurrence for `(genFibPair m_1 m_2 n)^2` used in Sections 2-4 of
Michael A. Allen and Kenneth Edwards,
*Connections between two classes of generalized Fibonacci numbers squared and permanents of (0,1)
Toeplitz matrices* (`arXiv:2107.02589`, `GenFibSqr_04.tex`).

## Main declarations

* `bicombPartition`, `parts_bicombPartition`, `isCombMetatile_bicombPartition_left`,
  `isCombMetatile_bicombPartition_right`: canonical bicomb metatile
  `{combCells 2 0 m, combCells 2 1 m}` of length `m`.
* `isCombMetatile_nonmixed_iff`, `card_combMetatiles_eq`, `mixedCombMetatileCount_eq_zero_of_lt`,
  `card_combMetatiles_one_add_two`, `card_combMetatiles_succ_add_two`: classification and count of
  non-mixed metatiles.
* `twoCombTilingLastMetatileEquiv`, `genFibPair_sq_eq_sum_combMetatiles`: last-metatile
  decomposition equivalence and recurrence for `(genFibPair m₁ m₂ n)^2`.

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`):
* Sections 2-4 (non-mixed metatile classification for `(1, m + 2)` and `(m + 1, m + 2)`):
  `bicombPartition`, `isCombMetatile_nonmixed_iff`, `card_combMetatiles_eq`,
  `card_combMetatiles_one_add_two`, `card_combMetatiles_succ_add_two`.
* Sections 3-4 (last-metatile decomposition underlying `\label{I:gen1,e:gen1}` and
  `\label{I:gen2,e:gen2}`): `twoCombTilingLastMetatileEquiv`,
  `genFibPair_sq_eq_sum_combMetatiles`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_02589

open Finset

/-! ### Non-Mixed Metatile Classification and Last-Metatile Decomposition -/

section CombMetatileDecomposition

private lemma combCells_two_zero_union_one (m : ℕ) :
    combCells 2 0 m ∪ combCells 2 1 m = Finset.range (2 * m) := by
  ext x
  simp only [Finset.mem_union, mem_combCells_iff, Finset.mem_range]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  · intro hx
    rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, by omega, by omega⟩
    · exact Or.inr ⟨k, by omega, by omega⟩

private lemma start_eq_zero_of_zero_mem_combCells {p a m : ℕ}
    (h : 0 ∈ combCells p a m) : a = 0 := by
  rcases mem_combCells_iff.mp h with ⟨k, _, hk⟩
  omega

/-- The canonical bicomb partition `{combCells 2 0 m, combCells 2 1 m}` of `Finset.range (2 * m)`
(when `0 < m`, and `⊥` when `m = 0`). -/
noncomputable def bicombPartition (m : ℕ) : Finpartition (Finset.range (2 * m)) :=
  if hm : 0 < m then
    Finpartition.ofExistsUnique
      {combCells 2 0 m, combCells 2 1 m}
      (fun I hI x hx ↦ by
        rw [Finset.mem_range]
        apply Finset.mem_range.mp
        rw [← combCells_two_zero_union_one m]
        rcases Finset.mem_insert.mp hI with rfl | hI'
        · exact Finset.mem_union_left _ hx
        · rw [Finset.mem_singleton.mp hI'] at hx
          exact Finset.mem_union_right _ hx)
      (fun x hx ↦ by
        rw [← combCells_two_zero_union_one m, Finset.mem_union] at hx
        rcases hx with hx0 | hx1
        · refine ⟨combCells 2 0 m, ⟨Finset.mem_insert_self _ _, hx0⟩, ?_⟩
          rintro I ⟨hI, hxI⟩
          rcases Finset.mem_insert.mp hI with rfl | hI'
          · rfl
          · rw [Finset.mem_singleton.mp hI'] at hxI
            rcases mem_combCells_iff.mp hx0 with ⟨k₀, _, hk₀⟩
            rcases mem_combCells_iff.mp hxI with ⟨k₁, _, hk₁⟩
            omega
        · refine ⟨combCells 2 1 m,
            ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hx1⟩, ?_⟩
          rintro I ⟨hI, hxI⟩
          rcases Finset.mem_insert.mp hI with rfl | hI'
          · rcases mem_combCells_iff.mp hxI with ⟨k₀, _, hk₀⟩
            rcases mem_combCells_iff.mp hx1 with ⟨k₁, _, hk₁⟩
            omega
          · rw [Finset.mem_singleton.mp hI'])
      (fun h ↦ by
        rcases Finset.mem_insert.mp h with h0 | h1
        · exact (combCells_nonempty hm).ne_empty h0.symm
        · exact (combCells_nonempty hm).ne_empty (Finset.mem_singleton.mp h1).symm)
  else ⊥

theorem parts_bicombPartition {m : ℕ} (hm : 0 < m) :
    (bicombPartition m).parts = {combCells 2 0 m, combCells 2 1 m} := by
  simp [bicombPartition, hm]

private lemma isCombMetatile_bicombPartition_aux {m₁ m₂ m : ℕ} (hm : 0 < m)
    (hm_or : m = m₁ ∨ m = m₂) :
    IsCombMetatile m₁ m₂ m (bicombPartition m) := by
  refine ⟨hm, fun I hI ↦ ?_, fun j ⟨hj0, hjl, hsplit⟩ ↦ ?_⟩
  · rw [parts_bicombPartition hm, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · refine ⟨0, hm_or.imp (fun h ↦ by subst h; rfl) (fun h ↦ by subst h; rfl)⟩
    · refine ⟨1, hm_or.imp (fun h ↦ by subst h; rfl) (fun h ↦ by subst h; rfl)⟩
  · have hmem : combCells 2 0 m ∈ (bicombPartition m).parts := by
      rw [parts_bicombPartition hm]
      exact Finset.mem_insert_self _ _
    rcases hsplit (combCells 2 0 m) hmem with hlt | hge
    · have hmax := hlt (0 + (m - 1) * 2) (mem_combCells_iff.mpr ⟨m - 1, by omega, rfl⟩)
      omega
    · have hmin := hge 0 (start_mem_combCells hm)
      omega

theorem isCombMetatile_bicombPartition_left {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) :
    IsCombMetatile m₁ m₂ m₁ (bicombPartition m₁) :=
  isCombMetatile_bicombPartition_aux hm₁ (Or.inl rfl)

theorem isCombMetatile_bicombPartition_right {m₁ m₂ : ℕ} (hm₂ : 0 < m₂) :
    IsCombMetatile m₁ m₂ m₂ (bicombPartition m₂) :=
  isCombMetatile_bicombPartition_aux hm₂ (Or.inr rfl)

private lemma start_eq_one_of_one_mem_combCells {a m : ℕ} (h : 1 ∈ combCells 2 a m) :
    a = 1 := by
  rcases mem_combCells_iff.mp h with ⟨k, _, hk⟩
  omega

/-- Classification of non-mixed `(m₁, m₂)`-comb metatiles (`0 < m₁ < m₂`): a metatile `T` of
length `l` is non-mixed iff `l = m₁` or `l = m₂` and `T` is the bicomb `{combCells 2 0 l,
combCells 2 1 l}`. -/
theorem isCombMetatile_nonmixed_iff {m₁ m₂ l : ℕ} (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂)
    {T : Finpartition (Finset.range (2 * l))} (hT : IsCombMetatile m₁ m₂ l T) :
    ¬ IsMixedCombMetatile m₁ m₂ l T ↔
      T.parts = {combCells 2 0 l, combCells 2 1 l} ∧ (l = m₁ ∨ l = m₂) := by
  rcases hT with ⟨hl, htwo, hnosplit⟩
  constructor
  · intro hnot
    simp only [isMixedCombMetatile_iff, not_and, not_exists] at hnot
    have hall : (∀ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₁) ∨
        (∀ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₂) := by
      by_cases h1 : ∃ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₁
      · refine Or.inl fun I hI ↦ ?_
        rcases htwo I hI with ⟨a, ha | ha⟩
        · exact ⟨a, ha⟩
        · exact (hnot ⟨hl, htwo, hnosplit⟩ h1 I hI a ha).elim
      · refine Or.inr fun I hI ↦ ?_
        rcases htwo I hI with ⟨a, ha | ha⟩
        · exact (h1 ⟨I, hI, a, ha⟩).elim
        · exact ⟨a, ha⟩
    have hmono : ∀ m : ℕ, 0 < m → (∀ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m) →
        T.parts = {combCells 2 0 l, combCells 2 1 l} ∧ l = m := by
      intro m hm hparts
      have h0_mem : 0 ∈ Finset.range (2 * l) := Finset.mem_range.mpr (by omega)
      have h1_mem : 1 ∈ Finset.range (2 * l) := Finset.mem_range.mpr (by omega)
      let I₀ := T.part 0
      let I₁ := T.part 1
      have hI₀_mem : I₀ ∈ T.parts := T.part_mem.mpr h0_mem
      have hI₁_mem : I₁ ∈ T.parts := T.part_mem.mpr h1_mem
      rcases hparts I₀ hI₀_mem with ⟨a₀, ha₀⟩
      rcases hparts I₁ hI₁_mem with ⟨a₁, ha₁⟩
      have h0I₀ : 0 ∈ I₀ := T.mem_part h0_mem
      have h1I₁ : 1 ∈ I₁ := T.mem_part h1_mem
      have ha₀_eq : a₀ = 0 := start_eq_zero_of_zero_mem_combCells (ha₀ ▸ h0I₀)
      have ha₁_eq : a₁ = 1 := start_eq_one_of_one_mem_combCells (ha₁ ▸ h1I₁)
      subst ha₀_eq
      subst ha₁_eq
      have hsub0 : I₀ ⊆ Finset.range (2 * l) := T.subset hI₀_mem
      rw [ha₀, combCells_subset_range_iff hm] at hsub0
      have hm_le : m ≤ l := by omega
      have hunion : I₀ ∪ I₁ = Finset.range (2 * m) := by
        rw [ha₀, ha₁, combCells_two_zero_union_one]
      have hm_eq : m = l := by
        by_contra hne
        have hm_lt : m < l := lt_of_le_of_ne hm_le hne
        refine hnosplit m ⟨hm, hm_lt, fun J hJ ↦ ?_⟩
        by_cases hJ0 : J = I₀
        · refine Or.inl fun x hx ↦ Finset.mem_range.mp ?_
          rw [← hunion]
          exact Finset.mem_union_left _ (hJ0 ▸ hx)
        · by_cases hJ1 : J = I₁
          · refine Or.inl fun x hx ↦ Finset.mem_range.mp ?_
            rw [← hunion]
            exact Finset.mem_union_right _ (hJ1 ▸ hx)
          · refine Or.inr fun x hx ↦ ?_
            by_contra hxlt
            have hxr : x ∈ I₀ ∪ I₁ := hunion.symm ▸ Finset.mem_range.mpr (by omega)
            rcases Finset.mem_union.mp hxr with hx0 | hx1
            · exact hJ0 (T.eq_of_mem_parts hJ hI₀_mem hx hx0)
            · exact hJ1 (T.eq_of_mem_parts hJ hI₁_mem hx hx1)
      subst hm_eq
      refine ⟨?_, rfl⟩
      ext J
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hJ
        rcases T.nonempty_of_mem_parts hJ with ⟨x, hxJ⟩
        have hxr : x ∈ I₀ ∪ I₁ := hunion.symm ▸ T.subset hJ hxJ
        rcases Finset.mem_union.mp hxr with hx0 | hx1
        · exact Or.inl (ha₀ ▸ T.eq_of_mem_parts hJ hI₀_mem hxJ hx0)
        · exact Or.inr (ha₁ ▸ T.eq_of_mem_parts hJ hI₁_mem hxJ hx1)
      · rintro (rfl | rfl)
        · exact ha₀ ▸ hI₀_mem
        · exact ha₁ ▸ hI₁_mem
    rcases hall with h | h
    · rcases hmono m₁ hm₁ h with ⟨hp, rfl⟩
      exact ⟨hp, Or.inl rfl⟩
    · rcases hmono m₂ (by omega) h with ⟨hp, rfl⟩
      exact ⟨hp, Or.inr rfl⟩
  · rintro ⟨hparts, hl_eq⟩ hmix
    rcases hmix with ⟨_, ⟨I₁, hI₁, a₁, rfl⟩, ⟨I₂, hI₂, a₂, rfl⟩⟩
    rcases hl_eq with rfl | rfl
    · rw [hparts, Finset.mem_insert, Finset.mem_singleton] at hI₂
      rcases hI₂ with h | h <;>
        have hc := congrArg Finset.card h <;>
        rw [card_combCells (by omega), card_combCells (by omega)] at hc <;>
        omega
    · rw [hparts, Finset.mem_insert, Finset.mem_singleton] at hI₁
      rcases hI₁ with h | h <;>
        have hc := congrArg Finset.card h <;>
        rw [card_combCells (by omega), card_combCells (by omega)] at hc <;>
        omega

/-- Total number of `(m₁, m₂)`-comb metatiles of length `l` (`0 < m₁ < m₂`). -/
theorem card_combMetatiles_eq {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (l : ℕ) :
    #(combMetatiles m₁ m₂ l) =
      (if l = m₁ then 1 else 0) + (if l = m₂ then 1 else 0) + mixedCombMetatileCount m₁ m₂ l := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := combMetatiles m₁ m₂ l)
    (fun T ↦ IsMixedCombMetatile m₁ m₂ l T)
  have hmix_eq : (combMetatiles m₁ m₂ l).filter (fun T ↦ IsMixedCombMetatile m₁ m₂ l T) =
      mixedCombMetatiles m₁ m₂ l := by
    ext T
    simp only [Finset.mem_filter, mem_combMetatiles, mem_mixedCombMetatiles]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1, h⟩⟩
  have hnonmix_eq :
      #((combMetatiles m₁ m₂ l).filter fun T ↦ ¬ IsMixedCombMetatile m₁ m₂ l T) =
        (if l = m₁ then 1 else 0) + (if l = m₂ then 1 else 0) := by
    by_cases hl1 : l = m₁
    · subst hl1
      simp only [↓reduceIte, show l ≠ m₂ by omega, add_zero]
      refine Finset.card_eq_one.mpr ⟨bicombPartition l, Finset.ext fun T ↦ ?_⟩
      simp only [Finset.mem_filter, mem_combMetatiles, Finset.mem_singleton]
      refine ⟨fun ⟨hT, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hcls := (isCombMetatile_nonmixed_iff hm₁ hm₁₂ hT).mp hnot
        exact Finpartition.ext (hcls.1.trans (parts_bicombPartition hm₁).symm)
      · subst h
        have hT := isCombMetatile_bicombPartition_left (m₁ := l) (m₂ := m₂) hm₁
        exact ⟨hT, (isCombMetatile_nonmixed_iff hm₁ hm₁₂ hT).mpr
          ⟨parts_bicombPartition hm₁, Or.inl rfl⟩⟩
    · by_cases hl2 : l = m₂
      · subst hl2
        simp only [hl1, ↓reduceIte, zero_add]
        refine Finset.card_eq_one.mpr ⟨bicombPartition l, Finset.ext fun T ↦ ?_⟩
        simp only [Finset.mem_filter, mem_combMetatiles, Finset.mem_singleton]
        refine ⟨fun ⟨hT, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
        · have hcls := (isCombMetatile_nonmixed_iff hm₁ hm₁₂ hT).mp hnot
          exact Finpartition.ext (hcls.1.trans (parts_bicombPartition (by omega)).symm)
        · subst h
          have hT := isCombMetatile_bicombPartition_right (m₁ := m₁) (m₂ := l) (by omega)
          exact ⟨hT, (isCombMetatile_nonmixed_iff hm₁ hm₁₂ hT).mpr
            ⟨parts_bicombPartition (by omega), Or.inr rfl⟩⟩
      · simp only [hl1, ↓reduceIte, hl2, add_zero, Finset.card_eq_zero]
        ext T
        simp only [Finset.mem_filter, mem_combMetatiles, Finset.notMem_empty, iff_false]
        rintro ⟨hT, hnot⟩
        have hcls := (isCombMetatile_nonmixed_iff hm₁ hm₁₂ hT).mp hnot
        omega
  rw [← hsplit, hmix_eq, hnonmix_eq, mixedCombMetatileCount_def]
  omega

/-- No mixed `(m₁, m₂)`-comb metatile (`0 < m₁ < m₂`) can have length strictly less than `m₂`. -/
theorem mixedCombMetatileCount_eq_zero_of_lt {m₁ m₂ l : ℕ} (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂)
    (hl : l < m₂) :
    mixedCombMetatileCount m₁ m₂ l = 0 := by
  have hm₂ : 0 < m₂ := lt_trans hm₁ hm₁₂
  rw [mixedCombMetatileCount_def, Finset.card_eq_zero]
  ext T
  simp only [mem_mixedCombMetatiles, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, ⟨I, hI, a, rfl⟩⟩
  have hsub := (combCells_subset_range_iff hm₂).mp (T.subset hI)
  omega

/-- Non-mixed metatile specialization for `(1, m + 2)`: `h^2` of length `1` and `C^2` of length
`m + 2`. -/
theorem card_combMetatiles_one_add_two (m l : ℕ) :
    #(combMetatiles 1 (m + 2) l) =
      (if l = 1 then 1 else 0) + (if l = m + 2 then 1 else 0) +
        mixedCombMetatileCount 1 (m + 2) l :=
  card_combMetatiles_eq Nat.zero_lt_one (by omega) l

/-- Non-mixed metatile specialization for `(m + 1, m + 2)` (`1 ≤ m`): `c^2` of length `m + 1` and
`C^2` of length `m + 2`. -/
theorem card_combMetatiles_succ_add_two (m l : ℕ) :
    #(combMetatiles (m + 1) (m + 2) l) =
      (if l = m + 1 then 1 else 0) + (if l = m + 2 then 1 else 0) +
        mixedCombMetatileCount (m + 1) (m + 2) l :=
  card_combMetatiles_eq (Nat.succ_pos m) (by omega) l

private noncomputable def castPartition {a b : ℕ} (h : a = b)
    (T : Finpartition (Finset.range (2 * a))) :
    Finpartition (Finset.range (2 * b)) :=
  Finpartition.ofExistsUnique T.parts
    (fun I hI x hx ↦ by subst h; exact T.subset hI hx)
    (fun _ hx ↦ by subst h; exact T.existsUnique_mem hx)
    (fun hbot ↦ (T.nonempty_of_mem_parts hbot).ne_empty rfl)

@[simp]
private lemma parts_castPartition {a b : ℕ} (h : a = b)
    (T : Finpartition (Finset.range (2 * a))) :
    (castPartition h T).parts = T.parts :=
  Finpartition.ofExistsUnique_parts _ _ _ _

private lemma isTwoCombTiling_castPartition {m₁ m₂ a b : ℕ} (h : a = b)
    {T : Finpartition (Finset.range (2 * a))} (hT : IsTwoCombTiling m₁ m₂ a T) :
    IsTwoCombTiling m₁ m₂ b (castPartition h T) := by
  intro I hI
  rw [parts_castPartition] at hI
  exact hT I hI

private lemma isSplittableAt_castPartition_iff {a b : ℕ} (h : a = b)
    {T : Finpartition (Finset.range (2 * a))} {j : ℕ} :
    IsSplittableAt (castPartition h T) j ↔ IsSplittableAt T j := by
  subst h
  simp [isSplittableAt_iff]

private noncomputable def splitLeft {l j : ℕ}
    (T : Finpartition (Finset.range (2 * l))) (hsp : IsSplittableAt T j) :
    Finpartition (Finset.range (2 * j)) :=
  Finpartition.ofExistsUnique
    (T.parts.filter fun I ↦ ∀ x ∈ I, x < 2 * j)
    (fun I hI x hx ↦ Finset.mem_range.mpr ((Finset.mem_filter.mp hI).2 x hx))
    (fun x hx ↦ by
      have hxj : x < 2 * j := Finset.mem_range.mp hx
      have hxl : x ∈ Finset.range (2 * l) := Finset.mem_range.mpr (by have := hsp.2.1; omega)
      refine ⟨T.part x, ⟨Finset.mem_filter.mpr ⟨T.part_mem.mpr hxl, ?_⟩, T.mem_part hxl⟩, ?_⟩
      · rcases hsp.2.2 (T.part x) (T.part_mem.mpr hxl) with hlt | hge
        · exact hlt
        · have := hge x (T.mem_part hxl)
          omega
      · rintro I ⟨hI, hxI⟩
        exact T.eq_of_mem_parts (Finset.mem_filter.mp hI).1 (T.part_mem.mpr hxl) hxI
          (T.mem_part hxl))
    (fun h ↦ (T.nonempty_of_mem_parts (Finset.mem_filter.mp h).1).ne_empty rfl)

@[simp]
private lemma parts_splitLeft {l j : ℕ}
    (T : Finpartition (Finset.range (2 * l))) (hsp : IsSplittableAt T j) :
    (splitLeft T hsp).parts = T.parts.filter fun I ↦ ∀ x ∈ I, x < 2 * j :=
  Finpartition.ofExistsUnique_parts _ _ _ _

private noncomputable def splitRight {l j : ℕ}
    (T : Finpartition (Finset.range (2 * l))) (hsp : IsSplittableAt T j) :
    Finpartition (Finset.range (2 * (l - j))) :=
  Finpartition.ofExistsUnique
    ((T.parts.filter fun I ↦ ∀ x ∈ I, 2 * j ≤ x).image fun I ↦ I.image (· - 2 * j))
    (fun J hJ x hx ↦ by
      rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyl : y < 2 * l := Finset.mem_range.mp (T.subset (Finset.mem_filter.mp hI).1 hy)
      have hyj : 2 * j ≤ y := (Finset.mem_filter.mp hI).2 y hy
      rw [Finset.mem_range]
      omega)
    (fun x hx ↦ by
      rw [Finset.mem_range] at hx
      have hxl : x + 2 * j ∈ Finset.range (2 * l) := by
        rw [Finset.mem_range]
        have := hsp.2.1
        omega
      let I := T.part (x + 2 * j)
      have hI_mem : I ∈ T.parts := T.part_mem.mpr hxl
      have hI_ge : ∀ y ∈ I, 2 * j ≤ y := by
        rcases hsp.2.2 I hI_mem with hlt | hge
        · have := hlt (x + 2 * j) (T.mem_part hxl)
          omega
        · exact hge
      refine ⟨I.image (· - 2 * j), ⟨Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hI_mem, hI_ge⟩), Finset.mem_image.mpr
          ⟨x + 2 * j, T.mem_part hxl, by omega⟩⟩, ?_⟩
      rintro J ⟨hJ, hxJ⟩
      rcases Finset.mem_image.mp hJ with ⟨K, hK, rfl⟩
      rcases Finset.mem_image.mp hxJ with ⟨y, hyK, hyx⟩
      have hK_ge := (Finset.mem_filter.mp hK).2 y hyK
      have hy_eq : y = x + 2 * j := by omega
      subst hy_eq
      rw [T.eq_of_mem_parts (Finset.mem_filter.mp hK).1 hI_mem hyK (T.mem_part hxl)])
    (fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨I, hI, hIe⟩
      exact (T.nonempty_of_mem_parts (Finset.mem_filter.mp hI).1).image (· - 2 * j) |>.ne_empty hIe)

@[simp]
private lemma parts_splitRight {l j : ℕ}
    (T : Finpartition (Finset.range (2 * l))) (hsp : IsSplittableAt T j) :
    (splitRight T hsp).parts =
      (T.parts.filter fun I ↦ ∀ x ∈ I, 2 * j ≤ x).image fun I ↦ I.image (· - 2 * j) :=
  Finpartition.ofExistsUnique_parts _ _ _ _

private noncomputable def glueTilings {k l : ℕ}
    (T₁ : Finpartition (Finset.range (2 * k))) (T₂ : Finpartition (Finset.range (2 * l))) :
    Finpartition (Finset.range (2 * (k + l))) :=
  Finpartition.ofExistsUnique
    (T₁.parts ∪ T₂.parts.image fun I ↦ I.image (· + 2 * k))
    (fun I hI x hx ↦ by
      rw [Finset.mem_range]
      rcases Finset.mem_union.mp hI with hI₁ | hI₂
      · have := Finset.mem_range.mp (T₁.subset hI₁ hx)
        omega
      · rcases Finset.mem_image.mp hI₂ with ⟨J, hJ, rfl⟩
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have := Finset.mem_range.mp (T₂.subset hJ hy)
        omega)
    (fun x hx ↦ by
      rw [Finset.mem_range] at hx
      by_cases hxk : x < 2 * k
      · have hxk' : x ∈ Finset.range (2 * k) := Finset.mem_range.mpr hxk
        refine ⟨T₁.part x, ⟨Finset.mem_union_left _ (T₁.part_mem.mpr hxk'), T₁.mem_part hxk'⟩, ?_⟩
        rintro I ⟨hI, hxI⟩
        rcases Finset.mem_union.mp hI with hI₁ | hI₂
        · exact T₁.eq_of_mem_parts hI₁ (T₁.part_mem.mpr hxk') hxI (T₁.mem_part hxk')
        · rcases Finset.mem_image.mp hI₂ with ⟨J, _, rfl⟩
          rcases Finset.mem_image.mp hxI with ⟨y, _, hyx⟩
          omega
      · have hxl : x - 2 * k ∈ Finset.range (2 * l) := Finset.mem_range.mpr (by omega)
        refine ⟨(T₂.part (x - 2 * k)).image (· + 2 * k),
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (T₂.part_mem.mpr hxl)),
            Finset.mem_image.mpr ⟨x - 2 * k, T₂.mem_part hxl, by omega⟩⟩, ?_⟩
        rintro I ⟨hI, hxI⟩
        rcases Finset.mem_union.mp hI with hI₁ | hI₂
        · have := Finset.mem_range.mp (T₁.subset hI₁ hxI)
          omega
        · rcases Finset.mem_image.mp hI₂ with ⟨J, hJ, rfl⟩
          rcases Finset.mem_image.mp hxI with ⟨y, hyJ, hyx⟩
          have hy_eq : y = x - 2 * k := by omega
          subst hy_eq
          rw [T₂.eq_of_mem_parts hJ (T₂.part_mem.mpr hxl) hyJ (T₂.mem_part hxl)])
    (fun h ↦ by
      rcases Finset.mem_union.mp h with h₁ | h₂
      · exact (T₁.nonempty_of_mem_parts h₁).ne_empty rfl
      · rcases Finset.mem_image.mp h₂ with ⟨J, hJ, hJe⟩
        exact (T₂.nonempty_of_mem_parts hJ).image (· + 2 * k) |>.ne_empty hJe)

@[simp]
private lemma parts_glueTilings {k l : ℕ}
    (T₁ : Finpartition (Finset.range (2 * k))) (T₂ : Finpartition (Finset.range (2 * l))) :
    (glueTilings T₁ T₂).parts = T₁.parts ∪ T₂.parts.image fun I ↦ I.image (· + 2 * k) :=
  Finpartition.ofExistsUnique_parts _ _ _ _

private lemma image_sub_combCells {a m d : ℕ} (hd : d ≤ a) :
    (combCells 2 a m).image (· - d) = combCells 2 (a - d) m := by
  ext x
  simp only [Finset.mem_image, mem_combCells_iff]
  constructor
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨a + k * 2, ⟨k, hk, rfl⟩, by omega⟩

private lemma image_add_combCells (a m d : ℕ) :
    (combCells 2 a m).image (· + d) = combCells 2 (a + d) m := by
  ext x
  simp only [Finset.mem_image, mem_combCells_iff]
  constructor
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨a + k * 2, ⟨k, hk, rfl⟩, by omega⟩

private lemma isTwoCombTiling_splitLeft {m₁ m₂ l j : ℕ}
    {T : Finpartition (Finset.range (2 * l))} (hT : IsTwoCombTiling m₁ m₂ l T)
    (hsp : IsSplittableAt T j) :
    IsTwoCombTiling m₁ m₂ j (splitLeft T hsp) := by
  intro I hI
  rw [parts_splitLeft, Finset.mem_filter] at hI
  exact hT I hI.1

private lemma isTwoCombTiling_splitRight {m₁ m₂ l j : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {T : Finpartition (Finset.range (2 * l))} (hT : IsTwoCombTiling m₁ m₂ l T)
    (hsp : IsSplittableAt T j) :
    IsTwoCombTiling m₁ m₂ (l - j) (splitRight T hsp) := by
  intro J hJ
  rw [parts_splitRight, Finset.mem_image] at hJ
  rcases hJ with ⟨I, hI, rfl⟩
  rcases Finset.mem_filter.mp hI with ⟨hI_mem, hI_ge⟩
  rcases hT I hI_mem with ⟨a, rfl | rfl⟩
  · have ha : 2 * j ≤ a := hI_ge a (start_mem_combCells hm₁)
    exact ⟨a - 2 * j, Or.inl (image_sub_combCells ha)⟩
  · have ha : 2 * j ≤ a := hI_ge a (start_mem_combCells hm₂)
    exact ⟨a - 2 * j, Or.inr (image_sub_combCells ha)⟩

private lemma isTwoCombTiling_glueTilings {m₁ m₂ k l : ℕ}
    {T₁ : Finpartition (Finset.range (2 * k))} {T₂ : Finpartition (Finset.range (2 * l))}
    (hT₁ : IsTwoCombTiling m₁ m₂ k T₁) (hT₂ : IsTwoCombTiling m₁ m₂ l T₂) :
    IsTwoCombTiling m₁ m₂ (k + l) (glueTilings T₁ T₂) := by
  intro I hI
  rw [parts_glueTilings, Finset.mem_union] at hI
  rcases hI with hI₁ | hI₂
  · exact hT₁ I hI₁
  · rcases Finset.mem_image.mp hI₂ with ⟨J, hJ, rfl⟩
    rcases hT₂ J hJ with ⟨a, rfl | rfl⟩
    · exact ⟨a + 2 * k, Or.inl (image_add_combCells a m₁ (2 * k))⟩
    · exact ⟨a + 2 * k, Or.inr (image_add_combCells a m₂ (2 * k))⟩

private lemma isSplittableAt_glueTilings_iff_right {k l r : ℕ}
    {T₁ : Finpartition (Finset.range (2 * k))} {T₂ : Finpartition (Finset.range (2 * l))}
    (hr : k < r) :
    IsSplittableAt (glueTilings T₁ T₂) r ↔ IsSplittableAt T₂ (r - k) := by
  constructor
  · rintro ⟨_, hr_lt, hsplit⟩
    refine ⟨by omega, by omega, fun J hJ ↦ ?_⟩
    have hJ' : J.image (· + 2 * k) ∈ (glueTilings T₁ T₂).parts := by
      rw [parts_glueTilings]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hJ)
    rcases hsplit _ hJ' with hlt | hge
    · refine Or.inl fun x hx ↦ ?_
      have := hlt (x + 2 * k) (Finset.mem_image_of_mem _ hx)
      omega
    · refine Or.inr fun x hx ↦ ?_
      have := hge (x + 2 * k) (Finset.mem_image_of_mem _ hx)
      omega
  · rintro ⟨hr0, hr_lt, hsplit⟩
    refine ⟨by omega, by omega, fun I hI ↦ ?_⟩
    rw [parts_glueTilings, Finset.mem_union] at hI
    rcases hI with hI₁ | hI₂
    · refine Or.inl fun x hx ↦ ?_
      have := Finset.mem_range.mp (T₁.subset hI₁ hx)
      omega
    · rcases Finset.mem_image.mp hI₂ with ⟨J, hJ, rfl⟩
      rcases hsplit J hJ with hlt | hge
      · refine Or.inl fun x hx ↦ ?_
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have := hlt y hy
        omega
      · refine Or.inr fun x hx ↦ ?_
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have := hge y hy
        omega

private lemma isSplittableAt_glueTilings_left {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (T₁ : Finpartition (Finset.range (2 * k))) (T₂ : Finpartition (Finset.range (2 * l))) :
    IsSplittableAt (glueTilings T₁ T₂) k := by
  refine ⟨hk, by omega, fun I hI ↦ ?_⟩
  rw [parts_glueTilings, Finset.mem_union] at hI
  rcases hI with hI₁ | hI₂
  · exact Or.inl fun x hx ↦ Finset.mem_range.mp (T₁.subset hI₁ hx)
  · rcases Finset.mem_image.mp hI₂ with ⟨J, _, rfl⟩
    refine Or.inr fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    omega

private lemma sigma_pair_ext {n m₁ m₂ : ℕ} {l₁ l₂ : ↥(Finset.Icc 1 n)}
    (hl : l₁.1 = l₂.1)
    {A₁ : { T₁ // T₁ ∈ twoCombTilings m₁ m₂ (n - l₁.1) } ×
      { T₂ // T₂ ∈ combMetatiles m₁ m₂ l₁.1 }}
    {A₂ : { T₁ // T₁ ∈ twoCombTilings m₁ m₂ (n - l₂.1) } ×
      { T₂ // T₂ ∈ combMetatiles m₁ m₂ l₂.1 }}
    (h1 : A₁.1.1.parts = A₂.1.1.parts) (h2 : A₁.2.1.parts = A₂.2.1.parts) :
    (⟨l₁, A₁⟩ : Σ l : ↥(Finset.Icc 1 n),
      { T₁ // T₁ ∈ twoCombTilings m₁ m₂ (n - l.1) } ×
      { T₂ // T₂ ∈ combMetatiles m₁ m₂ l.1 }) = ⟨l₂, A₂⟩ := by
  rcases l₁ with ⟨v₁, hv₁⟩
  rcases l₂ with ⟨v₂, hv₂⟩
  dsimp only at hl
  subst hl
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
  · exact Subtype.ext (Finpartition.ext h1)
  · exact Subtype.ext (Finpartition.ext h2)

private noncomputable def splitPoints (n : ℕ) (T : Finpartition (Finset.range (2 * n))) :
    Finset ℕ := by
  classical exact (Finset.Ioo 0 n).filter fun j ↦ IsSplittableAt T j

@[simp]
private lemma mem_splitPoints {n : ℕ} {T : Finpartition (Finset.range (2 * n))} {j : ℕ} :
    j ∈ splitPoints n T ↔ 0 < j ∧ j < n ∧ IsSplittableAt T j := by
  classical simp only [splitPoints, Finset.mem_filter, Finset.mem_Ioo, and_assoc]

private noncomputable def lastMetatileTo {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {n : ℕ} (hn : 0 < n)
    (T : { T : Finpartition (Finset.range (2 * n)) // T ∈ twoCombTilings m₁ m₂ n }) :
    Σ l : ↥(Finset.Icc 1 n),
      { T₁ : Finpartition (Finset.range (2 * (n - l.1))) //
        T₁ ∈ twoCombTilings m₁ m₂ (n - l.1) } ×
      { T₂ : Finpartition (Finset.range (2 * l.1)) // T₂ ∈ combMetatiles m₁ m₂ l.1 } := by
  classical
  by_cases hS : (splitPoints n T.1).Nonempty
  · let k := (splitPoints n T.1).max' hS
    have hk_mem := mem_splitPoints.mp (Finset.max'_mem (splitPoints n T.1) hS)
    have hk_lt : k < n := hk_mem.2.1
    have hk_sp : IsSplittableAt T.1 k := hk_mem.2.2
    let l := n - k
    have hl_mem : l ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let T₁ : Finpartition (Finset.range (2 * (n - l))) :=
      castPartition (by omega) (splitLeft T.1 hk_sp)
    let T₂ : Finpartition (Finset.range (2 * l)) := splitRight T.1 hk_sp
    have hT₁_mem : T₁ ∈ twoCombTilings m₁ m₂ (n - l) :=
      mem_twoCombTilings.mpr (isTwoCombTiling_castPartition (by omega)
        (isTwoCombTiling_splitLeft (mem_twoCombTilings.mp T.2) hk_sp))
    have hT₂_mem : T₂ ∈ combMetatiles m₁ m₂ l := by
      rw [mem_combMetatiles]
      refine ⟨by omega, isTwoCombTiling_splitRight hm₁ hm₂ (mem_twoCombTilings.mp T.2) hk_sp,
        fun r hr ↦ ?_⟩
      rcases hr with ⟨hr0, hr_lt, hsplit_r⟩
      have hk_plus : IsSplittableAt T.1 (k + r) := by
        refine ⟨by omega, by omega, fun I hI ↦ ?_⟩
        rcases hk_sp.2.2 I hI with hlt | hge
        · exact Or.inl fun x hx ↦ lt_trans (hlt x hx) (by omega)
        · have hI_img : I.image (· - 2 * k) ∈ T₂.parts := by
            rw [parts_splitRight]
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hI, hge⟩)
          rcases hsplit_r _ hI_img with hlt_r | hge_r
          · refine Or.inl fun x hx ↦ ?_
            have := hlt_r (x - 2 * k) (Finset.mem_image_of_mem _ hx)
            have := hge x hx
            omega
          · refine Or.inr fun x hx ↦ ?_
            have := hge_r (x - 2 * k) (Finset.mem_image_of_mem _ hx)
            have := hge x hx
            omega
      have hmem_S : k + r ∈ splitPoints n T.1 :=
        mem_splitPoints.mpr ⟨by omega, by omega, hk_plus⟩
      have := Finset.le_max' (splitPoints n T.1) (k + r) hmem_S
      omega
    exact ⟨⟨l, hl_mem⟩, ⟨T₁, hT₁_mem⟩, ⟨T₂, hT₂_mem⟩⟩
  · have hno : ∀ j : ℕ, ¬ IsSplittableAt T.1 j := fun j hj ↦
      hS ⟨j, mem_splitPoints.mpr ⟨hj.1, hj.2.1, hj⟩⟩
    let T₁ : Finpartition (Finset.range (2 * (n - n))) :=
      castPartition (Nat.sub_self n).symm (⊥ : Finpartition (Finset.range (2 * 0)))
    have hT₁_mem : T₁ ∈ twoCombTilings m₁ m₂ (n - n) := by
      rw [mem_twoCombTilings]
      refine isTwoCombTiling_castPartition (Nat.sub_self n).symm fun I hI ↦ ?_
      rw [(⊥ : Finpartition (Finset.range (2 * 0))).parts_eq_empty_iff.mpr (by simp)] at hI
      exact (Finset.notMem_empty I hI).elim
    have hT₂_mem : T.1 ∈ combMetatiles m₁ m₂ n :=
      mem_combMetatiles.mpr ⟨hn, mem_twoCombTilings.mp T.2, hno⟩
    exact ⟨⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩, ⟨T₁, hT₁_mem⟩, ⟨T.1, hT₂_mem⟩⟩

private noncomputable def lastMetatileInv {m₁ m₂ n : ℕ}
    (p : Σ l : ↥(Finset.Icc 1 n),
      { T₁ : Finpartition (Finset.range (2 * (n - l.1))) //
        T₁ ∈ twoCombTilings m₁ m₂ (n - l.1) } ×
      { T₂ : Finpartition (Finset.range (2 * l.1)) // T₂ ∈ combMetatiles m₁ m₂ l.1 }) :
    { T : Finpartition (Finset.range (2 * n)) // T ∈ twoCombTilings m₁ m₂ n } :=
  match p with
  | ⟨l, ⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩ =>
    have hln : l.1 ≤ n := (Finset.mem_Icc.mp l.2).2
    ⟨castPartition (by omega) (glueTilings T₁ T₂),
      mem_twoCombTilings.mpr (isTwoCombTiling_castPartition (by omega)
        (isTwoCombTiling_glueTilings (mem_twoCombTilings.mp hT₁)
          (mem_combMetatiles.mp hT₂).2.1))⟩

/-- Explicit last-metatile decomposition equivalence for non-empty half-cell `(m₁, m₂)`-comb
tilings (`0 < n`). -/
noncomputable def twoCombTilingLastMetatileEquiv {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {n : ℕ} (hn : 0 < n) :
    { T : Finpartition (Finset.range (2 * n)) // T ∈ twoCombTilings m₁ m₂ n } ≃
      Σ l : ↥(Finset.Icc 1 n),
        { T₁ : Finpartition (Finset.range (2 * (n - l.1))) //
          T₁ ∈ twoCombTilings m₁ m₂ (n - l.1) } ×
        { T₂ : Finpartition (Finset.range (2 * l.1)) // T₂ ∈ combMetatiles m₁ m₂ l.1 } where
  toFun := lastMetatileTo hm₁ hm₂ hn
  invFun := lastMetatileInv
  left_inv T := by
    classical
    dsimp only [lastMetatileTo]
    split_ifs with hS
    · dsimp only [lastMetatileInv]
      let k := (splitPoints n T.1).max' hS
      have hk_mem := mem_splitPoints.mp (Finset.max'_mem (splitPoints n T.1) hS)
      have hk_lt : k < n := hk_mem.2.1
      have hk_sp : IsSplittableAt T.1 k := hk_mem.2.2
      apply Subtype.ext
      ext I
      dsimp only
      rw [parts_castPartition, parts_glueTilings, parts_castPartition, parts_splitLeft,
        parts_splitRight]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro (⟨hI, _⟩ | ⟨J, ⟨K, ⟨hK, hK_ge⟩, rfl⟩, rfl⟩)
        · exact hI
        · have hK_eq : (K.image (· - 2 * k)).image (· + 2 * (n - (n - k))) = K := by
            have hk_eq : n - (n - k) = k := by omega
            rw [hk_eq]
            ext x
            simp only [Finset.mem_image]
            exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by
              have := hK_ge z hz
              have hxz : x = z := by omega
              rwa [hxz],
              fun hx ↦ ⟨x - 2 * k, ⟨x, hx, rfl⟩, by have := hK_ge x hx; omega⟩⟩
          rwa [hK_eq]
      · intro hI
        rcases hk_sp.2.2 I hI with hlt | hge
        · exact Or.inl ⟨hI, hlt⟩
        · refine Or.inr ⟨I.image (· - 2 * k), ⟨I, ⟨hI, hge⟩, rfl⟩, ?_⟩
          have hk_eq : n - (n - k) = k := by omega
          rw [hk_eq]
          ext x
          simp only [Finset.mem_image]
          exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by
            have := hge z hz
            have hxz : x = z := by omega
            rwa [hxz],
            fun hx ↦ ⟨x - 2 * k, ⟨x, hx, rfl⟩, by have := hge x hx; omega⟩⟩
    · dsimp only [lastMetatileInv]
      apply Subtype.ext
      ext I
      dsimp only
      rw [parts_castPartition, parts_glueTilings, parts_castPartition]
      have hbot : (⊥ : Finpartition (Finset.range (2 * 0))).parts = ∅ := by simp
      rw [hbot, Finset.empty_union]
      simp only [Finset.mem_image, Nat.sub_self, mul_zero, add_zero]
      exact ⟨fun ⟨J, hJ, hJe⟩ ↦ by simpa [← hJe] using hJ, fun hI ↦ ⟨I, hI, by simp⟩⟩
  right_inv p := by
    classical
    rcases p with ⟨l, ⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩
    have hl1 : 1 ≤ l.1 := (Finset.mem_Icc.mp l.2).1
    have hln : l.1 ≤ n := (Finset.mem_Icc.mp l.2).2
    have hT₂_mt := mem_combMetatiles.mp hT₂
    let T := glueTilings T₁ T₂
    let T' : Finpartition (Finset.range (2 * n)) := castPartition (by omega) T
    have hT'_mem : T' ∈ twoCombTilings m₁ m₂ n :=
      mem_twoCombTilings.mpr (isTwoCombTiling_castPartition (by omega)
        (isTwoCombTiling_glueTilings (mem_twoCombTilings.mp hT₁) hT₂_mt.2.1))
    change lastMetatileTo hm₁ hm₂ hn ⟨T', hT'_mem⟩ = ⟨l, ⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩
    have hsp_iff : ∀ j : ℕ, IsSplittableAt T' j ↔ IsSplittableAt T j := fun j ↦
      isSplittableAt_castPartition_iff (by omega)
    dsimp only [lastMetatileTo]
    split_ifs with hS_dec
    · by_cases hk0 : n - l.1 = 0
      · exfalso
        rcases hS_dec with ⟨j, hj⟩
        rcases mem_splitPoints.mp hj with ⟨_, _, hj_sp⟩
        have hj_T := (hsp_iff j).mp hj_sp
        have hj_T₂ : IsSplittableAt T₂ j := by
          have : IsSplittableAt T j ↔ IsSplittableAt T₂ (j - (n - l.1)) :=
            isSplittableAt_glueTilings_iff_right (by omega)
          simpa [hk0] using this.mp hj_T
        exact hT₂_mt.2.2 j hj_T₂
      · have hk_pos : 0 < n - l.1 := Nat.pos_of_ne_zero hk0
        have hk_sp_T : IsSplittableAt T (n - l.1) :=
          isSplittableAt_glueTilings_left hk_pos hl1 T₁ T₂
        have hk_mem_S : n - l.1 ∈ splitPoints n T' :=
          mem_splitPoints.mpr ⟨hk_pos, by omega, (hsp_iff _).mpr hk_sp_T⟩
        have hmax : (splitPoints n T').max' hS_dec = n - l.1 := by
          refine le_antisymm ?_ (Finset.le_max' (splitPoints n T') _ hk_mem_S)
          by_contra hlt
          have hm_gt : n - l.1 < (splitPoints n T').max' hS_dec := Nat.lt_of_not_le hlt
          have hm_sp := (mem_splitPoints.mp (Finset.max'_mem (splitPoints n T') hS_dec)).2.2
          have hT₂_sp := (isSplittableAt_glueTilings_iff_right hm_gt).mp ((hsp_iff _).mp hm_sp)
          exact hT₂_mt.2.2 _ hT₂_sp
        have hl_out : n - (splitPoints n T').max' hS_dec = l.1 := by rw [hmax]; omega
        refine sigma_pair_ext hl_out ?_ ?_
        · dsimp only
          rw [parts_castPartition, parts_splitLeft, parts_castPartition, parts_glueTilings]
          ext I
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hI | ⟨J, hJ, rfl⟩, hlt⟩
            · exact hI
            · rw [hmax] at hlt
              rcases T₂.nonempty_of_mem_parts hJ with ⟨y, hy⟩
              have := hlt (y + 2 * (n - l.1)) (Finset.mem_image_of_mem _ hy)
              omega
          · intro hI
            refine ⟨Or.inl hI, fun x hx ↦ ?_⟩
            rw [hmax]
            exact Finset.mem_range.mp (T₁.subset hI hx)
        · dsimp only
          rw [parts_splitRight, parts_castPartition, parts_glueTilings]
          ext J
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨I, ⟨hI₁ | ⟨K, hK, rfl⟩, hge⟩, rfl⟩
            · rw [hmax] at hge
              rcases T₁.nonempty_of_mem_parts hI₁ with ⟨x, hx⟩
              have := Finset.mem_range.mp (T₁.subset hI₁ hx)
              have := hge x hx
              omega
            · have hsub_add : (K.image (· + 2 * (n - l.1))).image
                  (· - 2 * (splitPoints n T').max' hS_dec) = K := by
                rw [hmax]
                ext x
                simp only [Finset.mem_image]
                exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by
                  have : x = z := by omega
                  rwa [this],
                  fun hx ↦ ⟨x + 2 * (n - l.1), ⟨x, hx, rfl⟩, by omega⟩⟩
              rwa [hsub_add]
          · intro hJ
            refine ⟨J.image (· + 2 * (n - l.1)), ⟨Or.inr ⟨J, hJ, rfl⟩, fun x hx ↦ ?_⟩, ?_⟩
            · rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
              rw [hmax]
              omega
            · rw [hmax]
              ext x
              simp only [Finset.mem_image]
              exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by
                have : x = z := by omega
                rwa [this],
                fun hx ↦ ⟨x + 2 * (n - l.1), ⟨x, hx, rfl⟩, by omega⟩⟩
    · by_cases hk0 : n - l.1 = 0
      · have hl_eq : n = l.1 := by omega
        refine sigma_pair_ext hl_eq ?_ ?_
        · dsimp only
          rw [parts_castPartition, T₁.parts_eq_empty_iff.mpr (by simp [hk0]),
            (⊥ : Finpartition (Finset.range (2 * 0))).parts_eq_empty_iff.mpr (by simp)]
        · dsimp only
          rw [parts_castPartition, parts_glueTilings, T₁.parts_eq_empty_iff.mpr (by simp [hk0]),
            Finset.empty_union]
          ext J
          simp [hk0]
      · exfalso
        have hk_pos : 0 < n - l.1 := Nat.pos_of_ne_zero hk0
        have hk_sp_T : IsSplittableAt T (n - l.1) :=
          isSplittableAt_glueTilings_left hk_pos hl1 T₁ T₂
        exact hS_dec ⟨n - l.1, mem_splitPoints.mpr ⟨hk_pos, by omega, (hsp_iff _).mpr hk_sp_T⟩⟩

/-- Master last-metatile decomposition for `(genFibPair m₁ m₂ n)^2` (`0 < m₁ < m₂`). -/
theorem genFibPair_sq_eq_sum_combMetatiles {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂)
    (n : ℕ) :
    (genFibPair m₁ m₂ n) ^ 2 =
      (if n = 0 then 1 else 0) +
        (genFibPair m₁ m₂ ((n : ℤ) - m₁)) ^ 2 +
        (genFibPair m₁ m₂ ((n : ℤ) - m₂)) ^ 2 +
        ∑ l ∈ Finset.Icc m₂ n, mixedCombMetatileCount m₁ m₂ l *
          (genFibPair m₁ m₂ ((n : ℤ) - l)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcc : Finset.Icc m₂ 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [↓reduceIte, hcc, Finset.sum_empty]
    rw [genFibPair_of_neg m₁ m₂ (n := ((0 : ℕ) : ℤ) - m₁) (by omega),
      genFibPair_of_neg m₁ m₂ (n := ((0 : ℕ) : ℤ) - m₂) (by omega)]
    simp
  · simp only [show n ≠ 0 by omega, ↓reduceIte, zero_add]
    rw [← card_twoCombTilings hm₁ hm₁₂ n]
    have hcard :
        #(twoCombTilings m₁ m₂ n) =
          ∑ l ∈ Finset.Icc 1 n, #(twoCombTilings m₁ m₂ (n - l)) * #(combMetatiles m₁ m₂ l) := by
      rw [← Fintype.card_coe (twoCombTilings m₁ m₂ n),
        Fintype.card_congr (twoCombTilingLastMetatileEquiv hm₁ (by omega : 0 < m₂) hn),
        Fintype.card_sigma]
      simp only [Fintype.card_prod, Fintype.card_coe]
      exact Finset.sum_coe_sort (Finset.Icc 1 n) fun l ↦
        #(twoCombTilings m₁ m₂ (n - l)) * #(combMetatiles m₁ m₂ l)
    rw [hcard]
    have hterm : ∀ l ∈ Finset.Icc 1 n,
        #(twoCombTilings m₁ m₂ (n - l)) * #(combMetatiles m₁ m₂ l) =
          ((if l = m₁ then 1 else 0) + (if l = m₂ then 1 else 0)) *
            (genFibPair m₁ m₂ ((n : ℤ) - l)) ^ 2 +
          mixedCombMetatileCount m₁ m₂ l * (genFibPair m₁ m₂ ((n : ℤ) - l)) ^ 2 := by
      intro l hl
      have hln : l ≤ n := (Finset.mem_Icc.mp hl).2
      rw [card_twoCombTilings hm₁ hm₁₂ (n - l), card_combMetatiles_eq hm₁ hm₁₂ l,
        show ((n : ℤ) - l) = ((n - l : ℕ) : ℤ) by omega]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsum1 :
        (∑ l ∈ Finset.Icc 1 n,
            ((if l = m₁ then 1 else 0) + (if l = m₂ then 1 else 0)) *
              (genFibPair m₁ m₂ ((n : ℤ) - l)) ^ 2) =
          (genFibPair m₁ m₂ ((n : ℤ) - m₁)) ^ 2 + (genFibPair m₁ m₂ ((n : ℤ) - m₂)) ^ 2 := by
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      · by_cases hm₁n : m₁ ≤ n
        · have hm₁_mem : m₁ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm₁, hm₁n⟩
          rw [Finset.sum_eq_single m₁]
          · simp
          · intro l _ hlne
            simp [hlne]
          · intro habs
            exact (habs hm₁_mem).elim
        · have hzero : ∀ l ∈ Finset.Icc 1 n,
              (if l = m₁ then 1 else 0) * (genFibPair m₁ m₂ ((n : ℤ) - l)) ^ 2 = 0 := by
            intro l hl
            have : l ≠ m₁ := by
              have := (Finset.mem_Icc.mp hl).2
              omega
            simp [this]
          rw [Finset.sum_eq_zero hzero, genFibPair_of_neg _ _ (by omega)]
          norm_num
      · by_cases hm₂n : m₂ ≤ n
        · have hm₂_mem : m₂ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hm₂n⟩
          rw [Finset.sum_eq_single m₂]
          · simp
          · intro l _ hlne
            simp [hlne]
          · intro habs
            exact (habs hm₂_mem).elim
        · have hzero : ∀ l ∈ Finset.Icc 1 n,
              (if l = m₂ then 1 else 0) * (genFibPair m₁ m₂ ((n : ℤ) - l)) ^ 2 = 0 := by
            intro l hl
            have : l ≠ m₂ := by
              have := (Finset.mem_Icc.mp hl).2
              omega
            simp [this]
          rw [Finset.sum_eq_zero hzero, genFibPair_of_neg _ _ (by omega)]
          norm_num
    have hsum2 :
        (∑ l ∈ Finset.Icc 1 n,
            mixedCombMetatileCount m₁ m₂ l * (genFibPair m₁ m₂ ((n : ℤ) - l)) ^ 2) =
          ∑ l ∈ Finset.Icc m₂ n,
            mixedCombMetatileCount m₁ m₂ l * (genFibPair m₁ m₂ ((n : ℤ) - l)) ^ 2 := by
      have hsub : Finset.Icc m₂ n ⊆ Finset.Icc 1 n := fun l hl ↦ by
        rw [Finset.mem_Icc] at hl ⊢
        exact ⟨by omega, hl.2⟩
      rw [← Finset.sum_sdiff hsub]
      have hzero : ∀ l ∈ Finset.Icc 1 n \ Finset.Icc m₂ n,
          mixedCombMetatileCount m₁ m₂ l * (genFibPair m₁ m₂ ((n : ℤ) - l)) ^ 2 = 0 := by
        intro l hl
        rcases Finset.mem_sdiff.mp hl with ⟨hl1, hnot⟩
        rw [Finset.mem_Icc] at hl1 hnot
        have hlt : l < m₂ := by omega
        rw [mixedCombMetatileCount_eq_zero_of_lt hm₁ hm₁₂ hlt, zero_mul]
      rw [Finset.sum_eq_zero hzero, zero_add]
    rw [hsum1, hsum2]

end CombMetatileDecomposition

end Papers.arxiv_2107_02589
