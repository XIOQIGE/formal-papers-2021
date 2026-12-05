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
# Adjacent-Length Comb Tilings: Boundary Lemma and Lower Vanishing

This module formalizes the boundary lemma and lower-vanishing corollary of Section 4
(`\label{s:II}`, *Tiling with `(1/2, 1/2; m+1)`- and `(1/2, 1/2; m+2)`-combs where `m ≥ 1`*) of
Michael A. Allen and Kenneth Edwards, *Connections between two classes of generalized Fibonacci
numbers squared and permanents of (0,1) Toeplitz matrices* (`arXiv:2107.02589`,
`GenFibSqr_04.tex`). The Section 4 interior digraph walk automaton
and comb-to-digraph-walk bijection are formalized in
`Papers.arxiv_2107_02589.AdjacentWalks`.

## Main declarations

* `symbolicCombWord`, `symbolicCombWord_def`: symbolic length representation of a half-cell comb
  tiling ordered by tile start slot.
* `mixedCombMetatile_succ_add_two_start_end`, `symbolicCombWord_mixedCombMetatile_succ_add_two`:
  Section 4 boundary lemma showing every mixed `(m + 1, m + 2)`-metatile (`1 ≤ m`) has length
  `2 * m + 3 ≤ l`, begins with `Cc` or `cC`, and ends with `Cc`.
* `mixedCombMetatileCount_succ_add_two_eq_zero_of_lt`: Section 4 corollary giving
  `\mu_l^{(m+1,m+2)} = 0` for `l < 2 * m + 3` when `1 ≤ m`.

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`, Section 4):
* Lines 577–586 (unlabelled lemma): `mixedCombMetatile_succ_add_two_start_end`,
  `symbolicCombWord_mixedCombMetatile_succ_add_two`.
* Lines 588–591 (unlabelled corollary, lower vanishing part):
  `mixedCombMetatileCount_succ_add_two_eq_zero_of_lt`.

## Formalization Notes

None (the Section 4 OEIS A080013 note discrepancy and `2 * P_n^{\{-2,-1,2\}}` repair are
formalized downstream together with Theorem 4.4 and Identities 4.5–4.6).
-/

public section

namespace Papers.arxiv_2107_02589

open Finset

/-! ### Unlabelled Lemma and Corollary: Start and End of Mixed `(m + 1, m + 2)`-Metatiles -/

private lemma combCells_two_min'_eq {a k : ℕ} (hk : 0 < k) :
    (combCells 2 a k).min' (combCells_nonempty hk) = a := combCells_min' hk

private lemma combCells_two_second_mem {a k : ℕ} (hk : 2 ≤ k) : a + 2 ∈ combCells 2 a k :=
  mem_combCells_iff.mpr ⟨1, by omega, by omega⟩

private lemma combCells_two_mem_mod {a k x : ℕ} (hx : x ∈ combCells 2 a k) :
    x % 2 = a % 2 ∧ a ≤ x ∧ x ≤ a + 2 * (k - 1) := by
  rcases mem_combCells_iff.mp hx with ⟨j, hj, rfl⟩
  have : j ≤ k - 1 := by omega
  exact ⟨by omega, by omega, by omega⟩

private lemma mem_parts_twoComb_succ_add_two {m l : ℕ} {T : Finpartition (Finset.range (2 * l))}
    (hT : IsTwoCombTiling (m + 1) (m + 2) l T) {I : Finset ℕ} (hI : I ∈ T.parts) :
    ∃ a k : ℕ, (k = m + 1 ∨ k = m + 2) ∧ I = combCells 2 a k := by
  rcases (isTwoCombTiling_iff.mp hT) I hI with ⟨a, rfl | rfl⟩
  · exact ⟨a, m + 1, Or.inl rfl, rfl⟩
  · exact ⟨a, m + 2, Or.inr rfl, rfl⟩

private lemma isTwoCombTiling_part_of_mem {m l x : ℕ} {T : Finpartition (Finset.range (2 * l))}
    (hT : IsTwoCombTiling (m + 1) (m + 2) l T) (hx : x < 2 * l) :
    ∃ a k : ℕ, (k = m + 1 ∨ k = m + 2) ∧ T.part x = combCells 2 a k ∧ x ∈ combCells 2 a k := by
  have hxr := Finset.mem_range.mpr hx
  rcases mem_parts_twoComb_succ_add_two hT (T.part_mem.mpr hxr) with ⟨a, k, hk, hpart⟩
  exact ⟨a, k, hk, hpart, hpart ▸ T.mem_part hxr⟩

private lemma start_eq_of_mem_combCells_two_zero_or_one {a b k : ℕ} (hb : b < 2)
    (h : b ∈ combCells 2 a k) : a = b := by have := combCells_two_mem_mod h; omega

private lemma combCells_two_union_pair_range {k : ℕ} :
    combCells 2 0 k ∪ combCells 2 1 k = Finset.range (2 * k) := by
  ext x; simp only [Finset.mem_union, mem_combCells_iff, Finset.mem_range]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  · intro hx; rcases Nat.even_or_odd' x with ⟨j, rfl | rfl⟩
    · exact Or.inl ⟨j, by omega, by omega⟩
    · exact Or.inr ⟨j, by omega, by omega⟩

private lemma combCells_two_end_union_Ico {k l : ℕ} (hkl : k ≤ l) :
    combCells 2 (2 * l - 2 * k) k ∪ combCells 2 (2 * l - 2 * k + 1) k =
      Finset.Ico (2 * (l - k)) (2 * l) := by
  ext x; simp only [Finset.mem_union, mem_combCells_iff, Finset.mem_Ico]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  · rintro ⟨h1, h2⟩; rcases Nat.even_or_odd' x with ⟨j, rfl | rfl⟩
    · exact Or.inl ⟨j - (l - k), by omega, by omega⟩
    · exact Or.inr ⟨j - (l - k), by omega, by omega⟩

private lemma end_start_of_two_mul_sub_two_mem {l a k : ℕ} (_hl : 1 ≤ l) (hk : 0 < k)
    (hsub : combCells 2 a k ⊆ Finset.range (2 * l)) (hmem : 2 * l - 2 ∈ combCells 2 a k) :
    a = 2 * l - 2 * k := by
  have := (combCells_subset_range_iff hk).mp hsub; have := combCells_two_mem_mod hmem; omega

private lemma end_start_of_two_mul_sub_one_mem {l a k : ℕ} (_hl : 1 ≤ l) (hk : 0 < k)
    (hsub : combCells 2 a k ⊆ Finset.range (2 * l)) (hmem : 2 * l - 1 ∈ combCells 2 a k) :
    a = 2 * l - 2 * k + 1 := by
  have := (combCells_subset_range_iff hk).mp hsub; have := combCells_two_mem_mod hmem; omega

/-- Symbolic length word of a half-cell tiling `T` of `Finset.range (2 * l)`: the list of part
cardinalities ordered by each part's least element. -/
@[expose] noncomputable def symbolicCombWord {l : ℕ}
    (T : Finpartition (Finset.range (2 * l))) : List ℕ :=
  ((T.parts.image fun I ↦ if h : I.Nonempty then I.min' h else 0).sort (· ≤ ·)).map
    fun a ↦ (T.part a).card

theorem symbolicCombWord_def {l : ℕ} (T : Finpartition (Finset.range (2 * l))) :
    symbolicCombWord T =
      ((T.parts.image fun I ↦ if h : I.Nonempty then I.min' h else 0).sort (· ≤ ·)).map
        fun a ↦ (T.part a).card := rfl

private lemma not_twoCombs_union_eq_range {m l j : ℕ}
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile (m + 1) (m + 2) l T)
    (hj0 : 0 < j) (hjl : j < l) {I₀ I₁ : Finset ℕ} (hI₀ : I₀ ∈ T.parts) (hI₁ : I₁ ∈ T.parts)
    (hu : I₀ ∪ I₁ = Finset.range (2 * j)) : False := by
  refine (isMixedCombMetatile_iff.mp hT).1.2.2 j (isSplittableAt_iff.mpr ⟨hj0, hjl, fun J hJ ↦ ?_⟩)
  by_cases hJ0 : J = I₀
  · exact Or.inl fun x hx ↦ Finset.mem_range.mp (hu ▸ Finset.mem_union_left _ (hJ0 ▸ hx))
  · by_cases hJ1 : J = I₁
    · exact Or.inl fun x hx ↦ Finset.mem_range.mp (hu ▸ Finset.mem_union_right _ (hJ1 ▸ hx))
    · refine Or.inr fun x hx ↦ ?_; by_contra hxlt
      rcases Finset.mem_union.mp (hu.symm ▸ Finset.mem_range.mpr (Nat.lt_of_not_le hxlt)) with
        hx0 | hx1
      · exact hJ0 (T.eq_of_mem_parts hJ hI₀ hx hx0)
      · exact hJ1 (T.eq_of_mem_parts hJ hI₁ hx hx1)

private lemma not_twoCombs_union_eq_Ico {m l j : ℕ}
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile (m + 1) (m + 2) l T)
    (hj0 : 0 < j) (hjl : j < l) {I₀ I₁ : Finset ℕ} (hI₀ : I₀ ∈ T.parts) (hI₁ : I₁ ∈ T.parts)
    (hu : I₀ ∪ I₁ = Finset.Ico (2 * j) (2 * l)) : False := by
  refine (isMixedCombMetatile_iff.mp hT).1.2.2 j (isSplittableAt_iff.mpr ⟨hj0, hjl, fun J hJ ↦ ?_⟩)
  by_cases hJ0 : J = I₀
  · exact Or.inr fun x hx ↦ (Finset.mem_Ico.mp (hu ▸ Finset.mem_union_left _ (hJ0 ▸ hx))).1
  · by_cases hJ1 : J = I₁
    · exact Or.inr fun x hx ↦ (Finset.mem_Ico.mp (hu ▸ Finset.mem_union_right _ (hJ1 ▸ hx))).1
    · refine Or.inl fun x hx ↦ ?_; by_contra hxge
      have hxl := Finset.mem_range.mp (T.subset hJ hx)
      rcases Finset.mem_union.mp
          (hu.symm ▸ Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hxge, hxl⟩) with hx0 | hx1
      · exact hJ0 (T.eq_of_mem_parts hJ hI₀ hx hx0)
      · exact hJ1 (T.eq_of_mem_parts hJ hI₁ hx hx1)

private lemma not_twoCombs_union_eq_full {m l k : ℕ}
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile (m + 1) (m + 2) l T)
    {I₀ I₁ : Finset ℕ} (hI₀ : I₀ ∈ T.parts) (hI₁ : I₁ ∈ T.parts)
    (hc0 : I₀.card = k) (hc1 : I₁.card = k) (hu : I₀ ∪ I₁ = Finset.range (2 * l)) : False := by
  rcases (isMixedCombMetatile_iff.mp hT).2 with ⟨⟨J1, hJ1, a1, rfl⟩, ⟨J2, hJ2, a2, rfl⟩⟩
  have pick : ∀ {J : Finset ℕ}, J ∈ T.parts → J.Nonempty → J.card = k := fun hJ ⟨x, hx⟩ ↦ by
    rcases Finset.mem_union.mp (hu.symm ▸ T.subset hJ hx) with hx0 | hx1
    · exact (T.eq_of_mem_parts hJ hI₀ hx hx0).symm ▸ hc0
    · exact (T.eq_of_mem_parts hJ hI₁ hx hx1).symm ▸ hc1
  have h1 := pick hJ1 (combCells_nonempty (by omega : 0 < m + 1))
  have h2 := pick hJ2 (combCells_nonempty (by omega : 0 < m + 2))
  rw [card_combCells (by omega)] at h1 h2; omega

/-- Section 4 boundary lemma (`\label{s:II}`, lines 577–586): for `1 ≤ m`, every mixed
`(m + 1, m + 2)`-comb metatile `T` of length `l` satisfies `2 * m + 3 ≤ l`, starts with `Cc` or
`cC`, and ends with `Cc`. -/
theorem mixedCombMetatile_succ_add_two_start_end {m l : ℕ} (hm : 1 ≤ m)
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile (m + 1) (m + 2) l T) :
    2 * m + 3 ≤ l ∧
      ((combCells 2 0 (m + 2) ∈ T.parts ∧ combCells 2 1 (m + 1) ∈ T.parts) ∨
        (combCells 2 0 (m + 1) ∈ T.parts ∧ combCells 2 1 (m + 2) ∈ T.parts)) ∧
      ((combCells 2 (2 * l - 2 * m - 4) (m + 2) ∈ T.parts ∧
          combCells 2 (2 * l - 2 * m - 1) (m + 1) ∈ T.parts) ∨
        (combCells 2 (2 * l - 2 * m - 3) (m + 2) ∈ T.parts ∧
          combCells 2 (2 * l - 2 * m - 2) (m + 1) ∈ T.parts)) := by
  rcases isMixedCombMetatile_iff.mp hT with ⟨hmt, _, hhas2⟩
  rcases isCombMetatile_iff.mp hmt with ⟨hlpos, htwo, _⟩
  have hm2_le : m + 2 ≤ l := by
    rcases hhas2 with ⟨I, hI, a, rfl⟩
    have := (combCells_subset_range_iff (by omega : 0 < m + 2)).mp (T.subset hI)
    omega
  rcases isTwoCombTiling_part_of_mem htwo (by omega : 0 < 2 * l) with
    ⟨a0, k0, hk0, hp0, h0mem⟩
  rcases isTwoCombTiling_part_of_mem htwo (by omega : 1 < 2 * l) with
    ⟨a1, k1, hk1, hp1, h1mem⟩
  have ha0 : a0 = 0 := start_eq_of_mem_combCells_two_zero_or_one (by omega) h0mem
  have ha1 : a1 = 1 := start_eq_of_mem_combCells_two_zero_or_one (by omega) h1mem
  subst ha0 ha1
  have h0_mem := T.part_mem.mpr (Finset.mem_range.mpr (by omega : 0 < 2 * l))
  have h1_mem := T.part_mem.mpr (Finset.mem_range.mpr (by omega : 1 < 2 * l))
  have h01_ne : k0 ≠ k1 := by
    rintro rfl
    have hsub0 := (combCells_subset_range_iff (by omega : 0 < k0)).mp (hp0 ▸ T.subset h0_mem)
    have hunion : T.part 0 ∪ T.part 1 = Finset.range (2 * k0) := by
      rw [hp0, hp1, combCells_two_union_pair_range]
    rcases lt_or_eq_of_le (by omega : k0 ≤ l) with hk0_lt | rfl
    · exact not_twoCombs_union_eq_range hT (by omega) hk0_lt h0_mem h1_mem hunion
    · exact not_twoCombs_union_eq_full hT h0_mem h1_mem
        (hp0 ▸ card_combCells (by omega)) (hp1 ▸ card_combCells (by omega)) hunion
  have hstart : (combCells 2 0 (m + 2) ∈ T.parts ∧ combCells 2 1 (m + 1) ∈ T.parts) ∨
      (combCells 2 0 (m + 1) ∈ T.parts ∧ combCells 2 1 (m + 2) ∈ T.parts) := by
    rcases hk0 with rfl | rfl <;> rcases hk1 with rfl | rfl
    · exact (h01_ne rfl).elim
    · exact Or.inr ⟨hp0 ▸ h0_mem, hp1 ▸ h1_mem⟩
    · exact Or.inl ⟨hp0 ▸ h0_mem, hp1 ▸ h1_mem⟩
    · exact (h01_ne rfl).elim
  rcases isTwoCombTiling_part_of_mem htwo (by omega : 2 * l - 2 < 2 * l) with
    ⟨ae, ke, hke, hpe, hemem⟩
  rcases isTwoCombTiling_part_of_mem htwo (by omega : 2 * l - 1 < 2 * l) with
    ⟨ao, ko, hko, hpo, homem⟩
  have he_mem := T.part_mem.mpr (Finset.mem_range.mpr (by omega : 2 * l - 2 < 2 * l))
  have ho_mem := T.part_mem.mpr (Finset.mem_range.mpr (by omega : 2 * l - 1 < 2 * l))
  have hae : ae = 2 * l - 2 * ke :=
    end_start_of_two_mul_sub_two_mem hlpos (by omega) (hpe ▸ T.subset he_mem) hemem
  have hao : ao = 2 * l - 2 * ko + 1 :=
    end_start_of_two_mul_sub_one_mem hlpos (by omega) (hpo ▸ T.subset ho_mem) homem
  subst hae hao
  have hke_le : ke ≤ l := by
    have := (combCells_subset_range_iff (by omega : 0 < ke)).mp (hpe ▸ T.subset he_mem)
    omega
  have heo_ne : ke ≠ ko := by
    rintro rfl
    have hunion : T.part (2 * l - 2) ∪ T.part (2 * l - 1) =
        Finset.Ico (2 * (l - ke)) (2 * l) := by
      rw [hpe, hpo, combCells_two_end_union_Ico hke_le]
    rcases lt_or_eq_of_le hke_le with hlt | rfl
    · exact not_twoCombs_union_eq_Ico hT (by omega) (by omega) he_mem ho_mem hunion
    · refine not_twoCombs_union_eq_full hT he_mem ho_mem
        (hpe ▸ card_combCells (by omega)) (hpo ▸ card_combCells (by omega)) ?_
      rw [hunion, Nat.sub_self, mul_zero]
      ext x; simp
  have hend :
      (combCells 2 (2 * l - 2 * m - 4) (m + 2) ∈ T.parts ∧
        combCells 2 (2 * l - 2 * m - 1) (m + 1) ∈ T.parts) ∨
      (combCells 2 (2 * l - 2 * m - 3) (m + 2) ∈ T.parts ∧
        combCells 2 (2 * l - 2 * m - 2) (m + 1) ∈ T.parts) := by
    rcases hke with rfl | rfl <;> rcases hko with rfl | rfl
    · exact (heo_ne rfl).elim
    · refine Or.inr ⟨?_, ?_⟩
      · have h := hpo ▸ ho_mem
        rwa [show 2 * l - 2 * (m + 2) + 1 = 2 * l - 2 * m - 3 by omega] at h
      · have h := hpe ▸ he_mem
        rwa [show 2 * l - 2 * (m + 1) = 2 * l - 2 * m - 2 by omega] at h
    · refine Or.inl ⟨?_, ?_⟩
      · have h := hpe ▸ he_mem
        rwa [show 2 * l - 2 * (m + 2) = 2 * l - 2 * m - 4 by omega] at h
      · have h := hpo ▸ ho_mem
        rwa [show 2 * l - 2 * (m + 1) + 1 = 2 * l - 2 * m - 1 by omega] at h
    · exact (heo_ne rfl).elim
  have hl_ge : 2 * m + 3 ≤ l := by
    have h01 : T.part 0 ≠ T.part 1 := fun h ↦ by
      rw [hp0, hp1] at h; have := combCells_inj (by omega) (by omega) (by omega) h; omega
    have heo : T.part (2 * l - 2) ≠ T.part (2 * l - 1) := fun h ↦ by
      rw [hpe, hpo] at h; have := combCells_inj (by omega) (by omega) (by omega) h; omega
    have h0_two : 2 ∈ T.part 0 := hp0 ▸ combCells_two_second_mem (by omega)
    have h1_three : 3 ∈ T.part 1 := hp1 ▸ combCells_two_second_mem (by omega)
    have hI₀_ne_e : T.part 0 ≠ T.part (2 * l - 2) := fun h ↦ by
      have h1 := h; rw [hp0, hpe] at h1
      have := combCells_inj (by omega) (by omega) (by omega) h1
      rcases hke with rfl | rfl <;> [omega; skip]
      have h3Jo : 3 ∈ T.part (2 * l - 1) := by
        rw [hpo, show ko = m + 1 by omega, show 2 * l - 2 * (m + 1) + 1 = 3 by omega]
        exact start_mem_combCells (by omega)
      have h1Jo := T.eq_of_mem_parts h1_mem ho_mem h1_three h3Jo
      rw [hp1, hpo] at h1Jo; have := combCells_inj (by omega) (by omega) (by omega) h1Jo; omega
    have hI₀_ne_o : T.part 0 ≠ T.part (2 * l - 1) := fun h ↦ by
      rw [hp0, hpo] at h; have := combCells_inj (by omega) (by omega) (by omega) h; omega
    have hI₁_ne_e : T.part 1 ≠ T.part (2 * l - 2) := fun h ↦ by
      rw [hp1, hpe] at h; have := combCells_inj (by omega) (by omega) (by omega) h; omega
    have hI₁_ne_o : T.part 1 ≠ T.part (2 * l - 1) := fun h ↦ by
      have h1 := h; rw [hp1, hpo] at h1
      have := combCells_inj (by omega) (by omega) (by omega) h1
      rcases hko with rfl | rfl <;> [omega; skip]
      have h2Je : 2 ∈ T.part (2 * l - 2) := by
        rw [hpe, show ke = m + 1 by omega, show 2 * l - 2 * (m + 1) = 2 by omega]
        exact start_mem_combCells (by omega)
      have h0Je := T.eq_of_mem_parts h0_mem he_mem h0_two h2Je
      rw [hp0, hpe] at h0Je; have := combCells_inj (by omega) (by omega) (by omega) h0Je; omega
    let S : Finset (Finset ℕ) := {T.part 0, T.part 1, T.part (2 * l - 2), T.part (2 * l - 1)}
    have hSsub : S ⊆ T.parts := fun K hK ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card (fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨K, hK, hxK⟩
      exact T.subset (hSsub hK) hxK : S.biUnion id ⊆ Finset.range (2 * l))
    rw [Finset.card_biUnion (fun A hA B hB hne ↦ T.disjoint (hSsub hA) (hSsub hB) hne),
      Finset.card_range, Finset.sum_insert (by simp [h01, hI₀_ne_e, hI₀_ne_o]),
      Finset.sum_insert (by simp [hI₁_ne_e, hI₁_ne_o]), Finset.sum_pair heo,
      hp0, hp1, hpe, hpo] at hle
    simp only [id_eq, card_combCells (by omega : 0 < 2)] at hle
    omega
  exact ⟨hl_ge, hstart, hend⟩

private lemma list_cons_of_min {α : Type*} {lt : α → α → Prop}
    (hasymm : ∀ {x y}, lt x y → ¬ lt y x) {L : List α} (hpw : L.Pairwise lt)
    {a : α} (ha : a ∈ L) (hmin : ∀ b ∈ L, b ≠ a → lt a b) :
    ∃ tl, L = a :: tl ∧ tl.Pairwise lt ∧ ∀ x, x ∈ tl ↔ x ∈ L ∧ x ≠ a := by
  cases L with
  | nil => simp at ha
  | cons x tl =>
    have hpw' := List.pairwise_cons.mp hpw
    have hxa : x = a := by
      by_contra hne
      rcases List.mem_cons.mp ha with rfl | hax
      · exact hne rfl
      · exact hasymm (hpw'.1 a hax) (hmin x List.mem_cons_self hne)
    subst hxa
    refine ⟨tl, rfl, hpw'.2, fun y ↦ ?_⟩
    constructor
    · intro hy
      exact ⟨List.mem_cons_of_mem _ hy, fun h ↦ hasymm (hpw'.1 y hy) (h ▸ hpw'.1 y hy)⟩
    · rintro ⟨hy, hne⟩
      exact (List.mem_cons.mp hy).resolve_left hne

/-- Symbolic word form of the Section 4 boundary lemma (`1 ≤ m`): `symbolicCombWord T` begins
with `[m + 2, m + 1]` or `[m + 1, m + 2]` and ends with `[m + 2, m + 1]`. -/
theorem symbolicCombWord_mixedCombMetatile_succ_add_two {m l : ℕ} (hm : 1 ≤ m)
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile (m + 1) (m + 2) l T) :
    ∃ mid : List ℕ,
      (symbolicCombWord T = (m + 2) :: (m + 1) :: mid ++ [m + 2, m + 1]) ∨
        (symbolicCombWord T = (m + 1) :: (m + 2) :: mid ++ [m + 2, m + 1]) := by
  rcases mixedCombMetatile_succ_add_two_start_end hm hT with ⟨hl_ge, hstart, hend⟩
  have htwo := (isMixedCombMetatile_iff.mp hT).1.2.1
  let S : Finset ℕ := T.parts.image fun I ↦ if h : I.Nonempty then I.min' h else 0
  let L : List ℕ := S.sort (· ≤ ·)
  have hpw : L.Pairwise (· < ·) :=
    (List.Pairwise.and (Finset.pairwise_sort S (· ≤ ·))
      (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≤ ·)))).imp
      fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
  have memL : ∀ {a k : ℕ}, 0 < k → combCells 2 a k ∈ T.parts → a ∈ L := fun hk hmem ↦ by
    rw [Finset.mem_sort, Finset.mem_image]
    exact ⟨_, hmem, by simp [combCells_nonempty hk, combCells_two_min'_eq hk]⟩
  have cardL : ∀ {a k : ℕ}, 0 < k → combCells 2 a k ∈ T.parts → (T.part a).card = k :=
    fun hk hmem ↦ by rw [T.part_eq_of_mem hmem (start_mem_combCells hk), card_combCells (by omega)]
  have hsolve : ∀ {k₀ k₁ aC ac : ℕ}, 0 < k₀ → 0 < k₁ → 2 ≤ aC → aC < ac →
      combCells 2 0 k₀ ∈ T.parts → combCells 2 1 k₁ ∈ T.parts →
      combCells 2 aC (m + 2) ∈ T.parts → combCells 2 ac (m + 1) ∈ T.parts →
      ((aC = 2 * l - 2 * m - 4 ∧ ac = 2 * l - 2 * m - 1) ∨
        (aC = 2 * l - 2 * m - 3 ∧ ac = 2 * l - 2 * m - 2)) →
      ∃ mid : List ℕ, symbolicCombWord T = k₀ :: k₁ :: mid ++ [m + 2, m + 1] := by
    intro k₀ k₁ aC ac hk₀ hk₁ haC hlt h0 h1 hC hc hcases
    rcases list_cons_of_min (fun h1 h2 ↦ by omega) hpw (memL hk₀ h0) (fun b _ hne ↦ by omega)
      with ⟨tl, hL0, hpw1, htl⟩
    rcases list_cons_of_min (fun h1 h2 ↦ by omega) hpw1 ((htl _).mpr ⟨memL hk₁ h1, by omega⟩)
      (fun b hb hne ↦ by rcases (htl b).mp hb with ⟨_, hb0⟩; omega) with ⟨rest, hL1, _, _⟩
    have hlt_other : ∀ a ∈ L, a ≠ aC → a ≠ ac → a < aC := by
      intro a ha haC hac
      rw [Finset.mem_sort, Finset.mem_image] at ha
      rcases ha with ⟨I, hI, rfl⟩
      rcases mem_parts_twoComb_succ_add_two htwo hI with ⟨a', k, hk, rfl⟩
      simp only [combCells_nonempty (by omega : 0 < k), ↓reduceDIte,
        combCells_two_min'_eq (by omega : 0 < k)] at haC hac ⊢
      have hsub := (combCells_subset_range_iff (by omega : 0 < k)).mp (T.subset hI)
      have hne_of : ∀ {d kd : ℕ}, 0 < kd → combCells 2 d kd ∈ T.parts → a' ≠ d →
          ∀ x ∈ combCells 2 a' k, x ∉ combCells 2 d kd := fun hkd hd had x hx hxd ↦
        had (combCells_inj (by omega) (by omega) hkd (T.eq_of_mem_parts hI hd hx hxd)).1
      have hmax : a' + 2 * (k - 1) < 2 * l - 2 := by
        by_contra hge
        have : a' + 2 * (k - 1) = 2 * l - 2 ∨ a' + 2 * (k - 1) = 2 * l - 1 := by omega
        have hm_mem : a' + 2 * (k - 1) ∈ combCells 2 a' k :=
          mem_combCells_iff.mpr ⟨k - 1, by omega, by omega⟩
        rcases this with he | ho <;> rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_of (by omega) hC haC _ (he ▸ hm_mem)
            (mem_combCells_iff.mpr ⟨m + 1, by omega, by omega⟩)
        · exact hne_of (by omega) hc hac _ (he ▸ hm_mem)
            (mem_combCells_iff.mpr ⟨m, by omega, by omega⟩)
        · exact hne_of (by omega) hc hac _ (ho ▸ hm_mem)
            (mem_combCells_iff.mpr ⟨m, by omega, by omega⟩)
        · exact hne_of (by omega) hC haC _ (ho ▸ hm_mem)
            (mem_combCells_iff.mpr ⟨m + 1, by omega, by omega⟩)
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1' : a' ≠ 2 * l - 2 * m - 2 := fun h ↦ by
          subst h; exact hne_of (by omega) hC haC _ (start_mem_combCells (by omega))
            (mem_combCells_iff.mpr ⟨1, by omega, by omega⟩)
        have h2' : a' ≠ 2 * l - 2 * m - 3 := fun h ↦ by
          subst h; exact hne_of (by omega) hc hac _ (combCells_two_second_mem (by omega))
            (mem_combCells_iff.mpr ⟨0, by omega, by omega⟩)
        rcases hk with rfl | rfl <;> omega
      · rcases hk with rfl | rfl <;> omega
    have hpwR : L.reverse.Pairwise fun x y ↦ y < x := List.pairwise_reverse.mpr hpw
    rcases list_cons_of_min (fun h1 h2 ↦ by omega) hpwR (List.mem_reverse.mpr (memL (by omega) hc))
        (fun a ha hne ↦ by
          by_cases haC : a = aC
          · subst haC; exact hlt
          · exact lt_trans (hlt_other a (List.mem_reverse.mp ha) haC hne) hlt) with
      ⟨tlR, hrev1, hpwR1, htlR⟩
    rcases list_cons_of_min (fun h1 h2 ↦ by omega) hpwR1
        ((htlR _).mpr ⟨List.mem_reverse.mpr (memL (by omega) hC), by omega⟩)
        (fun a ha hne ↦ by
          rcases (htlR a).mp ha with ⟨haR, ha1⟩
          exact hlt_other a (List.mem_reverse.mp haR) hne ha1) with
      ⟨frontR, htl2, _, _⟩
    have hL2 : L = frontR.reverse ++ [aC, ac] := by
      have hr : L.reverse = ac :: aC :: frontR := by rw [hrev1, htl2]
      simpa using congrArg List.reverse hr
    have hL1' : L = 0 :: 1 :: rest := by rw [hL0, hL1]
    have h0f : 0 ∈ frontR.reverse := by
      have hm : 0 ∈ frontR.reverse ++ [aC, ac] := by rw [← hL2, hL1']; simp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> [exact h; omega; omega]
    have h1f : 1 ∈ frontR.reverse := by
      have hm : 1 ∈ frontR.reverse ++ [aC, ac] := by rw [← hL2, hL1']; simp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> [exact h; omega; omega]
    have hfront : frontR.reverse.length ≥ 2 := by
      generalize hfr : frontR.reverse = fr at *
      rcases fr with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at h0f h1f ⊢
      omega
    have htake : frontR.reverse.take 2 = [0, 1] := by
      have h2 := congrArg (List.take 2) (hL1'.symm.trans hL2)
      rw [List.take_append_of_le_length hfront] at h2
      simpa using h2.symm
    refine ⟨(frontR.reverse.drop 2).map (fun a ↦ (T.part a).card), ?_⟩
    rw [symbolicCombWord_def]
    change L.map (fun a ↦ (T.part a).card) = _
    rw [hL2, show frontR.reverse = [0, 1] ++ frontR.reverse.drop 2 by
      rw [← htake, List.take_append_drop]]
    simp [cardL hk₀ h0, cardL hk₁ h1, cardL (by omega) hC, cardL (by omega) hc]
  rcases hstart with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rcases hend with ⟨hC, hc⟩ | ⟨hC, hc⟩
  · obtain ⟨mid, hm⟩ := hsolve (by omega) (by omega) (by omega) (by omega) h₀ h₁ hC hc
      (Or.inl ⟨rfl, rfl⟩); exact ⟨mid, Or.inl hm⟩
  · obtain ⟨mid, hm⟩ := hsolve (by omega) (by omega) (by omega) (by omega) h₀ h₁ hC hc
      (Or.inr ⟨rfl, rfl⟩); exact ⟨mid, Or.inl hm⟩
  · obtain ⟨mid, hm⟩ := hsolve (by omega) (by omega) (by omega) (by omega) h₀ h₁ hC hc
      (Or.inl ⟨rfl, rfl⟩); exact ⟨mid, Or.inr hm⟩
  · obtain ⟨mid, hm⟩ := hsolve (by omega) (by omega) (by omega) (by omega) h₀ h₁ hC hc
      (Or.inr ⟨rfl, rfl⟩); exact ⟨mid, Or.inr hm⟩

/-- Unlabelled Section 4 corollary (`\label{s:II}`, lines 588–591): for `1 ≤ m` and `l < 2 * m + 3`,
there are no mixed `(m + 1, m + 2)`-comb metatiles of length `l`. -/
theorem mixedCombMetatileCount_succ_add_two_eq_zero_of_lt {m l : ℕ} (hm : 1 ≤ m)
    (hl : l < 2 * m + 3) :
    mixedCombMetatileCount (m + 1) (m + 2) l = 0 := by
  rw [mixedCombMetatileCount_def, Finset.card_eq_zero]
  ext T
  simp only [mem_mixedCombMetatiles, Finset.notMem_empty, iff_false]
  intro hT
  have := (mixedCombMetatile_succ_add_two_start_end hm hT).1
  omega

end Papers.arxiv_2107_02589
