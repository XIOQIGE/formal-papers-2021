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

public import Papers.arxiv_2105_02591.ThirdPointOfViewGrid

import Mathlib.Combinatorics.Hall.Basic

/-!
# Deterministic Global Ascending Matching from $6 \times 6$ Good Grids

Middle-band Hall marriage matching and global ascending matching assembly for Theorem `6.1`
(`\ref{r2Pi}`) of Dudek, Grytczuk, and Ruciński (*Tight multiple twins in permutations*,
`arXiv:2105.02591`):

1. **Middle-band Hall marriage matching (`exists_mid_matching_of_good`)**:
   For $c \ge 2000$, $r \ge c^3$, and $s = c^2$, any `IsGoodGrid r s c π` permutation admits a
   bijection $f_3 : U_{\mathrm{mid}} \to W_{\mathrm{mid}}$ between complementary middle parts
   with $u < f_3(u)$ and $\pi(u) < \pi(f_3(u))$ for all $u \in U_{\mathrm{mid}}$.
2. **Global ascending matching (`exists_ascent_matching_of_good`)**:
   Combines the top-left and bottom-right corner Hall matchings, the extreme head/tail catch
   matchings, and the middle-band matching into a bijection $f : U \to W$ between complementary
   $r$-element subsets of `Fin (2 * r)` with $u < f(u)$ and $\pi(u) < \pi(f(u))$.

## Main declarations

- `exists_ascent_matching_of_good`

## Source correspondence & errata

- `main.tex` (`arXiv:2105.02591`): deterministic grid matching
  assembly in the proof of Theorem `6.1` (`\ref{r2Pi}`). Source discrepancies: None.
-/

@[expose] public section

open Filter Finset

namespace Papers.arxiv_2105_02591

/-! ### 1. Cell Count Bounds and Middle-Band Hall Marriage Matching -/

section GridMatchingAssembly

private lemma cell_card_lu {r c : ℕ} (hc : 2000 ≤ c) (hc3 : c ^ 3 ≤ r)
    {π : Equiv.Perm (Fin (2 * r))} (hgood : IsGoodGrid r (c ^ 2) c π) (i j : Fin 6) :
    2 * r / 36 - 2 * c ^ 2 - 2 ≤ #(gridCell r π i j) ∧
      #(gridCell r π i j) ≤ 2 * r / 36 + 2 * c ^ 2 + 3 := by
  have hc2 : 4000000 ≤ c ^ 2 := by nlinarith
  have hr_ge : 8000000000 ≤ r := by nlinarith
  have hb := hgood.cell_bounds i j
  have hi := card_gridBand_bounds r i; have hj := card_gridBand_bounds r j
  have hdiv_lo : (((2 * r - 5) / 6) * ((2 * r - 5) / 6)) / (2 * r) ≤
      (#(gridBand r i) * #(gridBand r j)) / (2 * r) :=
    Nat.div_le_div_right (Nat.mul_le_mul hi.1 hj.1)
  have hdiv_hi : (#(gridBand r i) * #(gridBand r j)) / (2 * r) ≤
      (((2 * r + 5) / 6) * ((2 * r + 5) / 6)) / (2 * r) :=
    Nat.div_le_div_right (Nat.mul_le_mul hi.2 hj.2)
  have ha1 : 2 * r / 36 - 2 ≤ (((2 * r - 5) / 6) * ((2 * r - 5) / 6)) / (2 * r) := by
    have hq : 6 * ((2 * r - 5) / 6) ≥ 2 * r - 10 := by omega
    have h36lo : 36 * (2 * r / 36 - 2) ≤ 2 * r - 72 := by omega
    have hsq : (2 * r - 10) * (2 * r - 10) ≤ 36 * (((2 * r - 5) / 6) * ((2 * r - 5) / 6)) := by
      nlinarith
    have hprod : 36 * ((2 * r / 36 - 2) * (2 * r)) ≤ (2 * r - 72) * (2 * r) := by nlinarith
    have hmid : (2 * r - 72) * (2 * r) ≤ (2 * r - 10) * (2 * r - 10) := by
      zify [show 72 ≤ 2 * r by omega, show 10 ≤ 2 * r by omega]; nlinarith
    rw [Nat.le_div_iff_mul_le (by omega)]; linarith
  have ha2 : (((2 * r + 5) / 6) * ((2 * r + 5) / 6)) / (2 * r) ≤ 2 * r / 36 + 2 := by
    have hq : 6 * ((2 * r + 5) / 6) ≤ 2 * r + 5 := by omega
    have h36hi : 2 * r + 37 ≤ 36 * (2 * r / 36 + 2) := by omega
    have hsq : 36 * (((2 * r + 5) / 6) * ((2 * r + 5) / 6)) ≤ (2 * r + 5) * (2 * r + 5) := by
      nlinarith
    have hprod : (2 * r + 37) * (2 * r) ≤ 36 * ((2 * r / 36 + 2) * (2 * r)) := by nlinarith
    have hmid : (2 * r + 5) * (2 * r + 5) ≤ (2 * r + 37) * (2 * r) := by nlinarith
    have hcomm : (2 * r) * (2 * r / 36 + 2) = (2 * r / 36 + 2) * (2 * r) := by ring
    refine (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr ?_; omega
  omega

private lemma card_biUnion_gridCell_bounds {r c : ℕ} (hc : 2000 ≤ c) (hc3 : c ^ 3 ≤ r)
    {π : Equiv.Perm (Fin (2 * r))} (hgood : IsGoodGrid r (c ^ 2) c π)
    (P : Finset (Fin 6 × Fin 6)) :
    #P * (2 * r / 36 - 2 * c ^ 2 - 2) ≤ #(P.biUnion fun p ↦ gridCell r π p.1 p.2) ∧
      #(P.biUnion fun p ↦ gridCell r π p.1 p.2) ≤ #P * (2 * r / 36 + 2 * c ^ 2 + 3) := by
  have hcells_disj :
      ((Finset.univ : Finset (Fin 6 × Fin 6)) : Set (Fin 6 × Fin 6)).PairwiseDisjoint
        (fun p ↦ gridCell r π p.1 p.2) := fun p _ q _ hpq ↦
    Finset.disjoint_left.mpr fun _ hxp hxq ↦
      hpq (Prod.ext (gridCell_inj hxp hxq).1 (gridCell_inj hxp hxq).2)
  rw [Finset.card_biUnion (hcells_disj.subset (Finset.subset_univ _))]
  have hcell_lu := cell_card_lu hc hc3 hgood
  refine ⟨?_, ?_⟩
  · calc #P * (2 * r / 36 - 2 * c ^ 2 - 2) = ∑ _p ∈ P, (2 * r / 36 - 2 * c ^ 2 - 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ P, #(gridCell r π p.1 p.2) := Finset.sum_le_sum fun p _ ↦ (hcell_lu p.1 p.2).1
  · calc ∑ p ∈ P, #(gridCell r π p.1 p.2) ≤ ∑ _p ∈ P, (2 * r / 36 + 2 * c ^ 2 + 3) :=
          Finset.sum_le_sum fun p _ ↦ (hcell_lu p.1 p.2).2
      _ = #P * (2 * r / 36 + 2 * c ^ 2 + 3) := by rw [Finset.sum_const, smul_eq_mul]

private lemma mem_lowPairs {p : Fin 6 × Fin 6} :
    p ∈ lowPairs ↔ p.1.1 + p.2.1 ≤ 4 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private lemma mem_upPairs {p : Fin 6 × Fin 6} :
    p ∈ upPairs ↔ 6 ≤ p.1.1 + p.2.1 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private lemma exists_mid_partition {r c : ℕ} (hc : 2000 ≤ c) (hc3 : c ^ 3 ≤ r)
    {π : Equiv.Perm (Fin (2 * r))} (hgood : IsGoodGrid r (c ^ 2) c π)
    {U₁ T₂ W₂ T₁ : Finset (Fin (2 * r))}
    (hU₁_sub : U₁ ⊆ gridBand r 0 \ gridCell r π 0 5)
    (hT₂_sub : T₂ ⊆ Finset.univ.filter fun z : Fin (2 * r) ↦
      2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ (π z).1 < 8 * c)
    (hW₂_sub : W₂ ⊆ gridBand r 5 \ gridCell r π 5 0)
    (hT₁_sub : T₁ ⊆ Finset.univ.filter fun z : Fin (2 * r) ↦
      2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ 2 * r - 8 * c ≤ (π z).1)
    (hU₁T₁_card : #U₁ + #T₁ = #(gridCell r π 0 5))
    (hW₂T₂_card : #W₂ + #T₂ = #(gridCell r π 5 0))
    (hT₁_le : #T₁ ≤ 2 * c) (hT₂_le : #T₂ ≤ 2 * c) :
    ∃ (Umid Wmid : Finset (Fin (2 * r))),
      let L := 2 * r / 36 - 2 * c ^ 2 - 2
      let Ucell := 2 * r / 36 + 2 * c ^ 2 + 3
      let m := r - (#(gridCell r π 0 5) + #(gridCell r π 5 0))
      #Umid = m ∧ #Wmid = m ∧ 16 * L ≤ m ∧ m ≤ 16 * L + 36 * c ^ 2 + 53 ∧
      Disjoint (U₁ ∪ gridCell r π 0 5 ∪ T₂ ∪ (gridCell r π 5 0 ∪ W₂ ∪ T₁)) (Umid ∪ Wmid) ∧
      Disjoint Umid Wmid ∧
      U₁ ∪ gridCell r π 0 5 ∪ T₂ ∪ (gridCell r π 5 0 ∪ W₂ ∪ T₁) ∪ (Umid ∪ Wmid) = Finset.univ ∧
      (∀ P : Finset (Fin 6 × Fin 6), P ⊆ upPairs →
        #P * L - (Ucell + 2 * c) ≤ #(P.biUnion (fun p ↦ gridCell r π p.1 p.2) ∩ Wmid)) ∧
      (∀ P : Finset (Fin 6 × Fin 6), P ⊆ lowPairs →
        #P * L - (Ucell + 2 * c) ≤ #(P.biUnion (fun p ↦ gridCell r π p.1 p.2) ∩ Umid)) ∧
      (∀ u : Umid, ∃ p ∈ lowDom, u.1 ∈ gridCell r π p.1 p.2) ∧
      (∀ w : Wmid, ∃ q ∈ upDom, w.1 ∈ gridCell r π q.1 q.2) := by
  have hc2 : 4000000 ≤ c ^ 2 := by nlinarith
  have hc_le_c2 : c ≤ c ^ 2 := by nlinarith
  have hr_ge : 8000000000 ≤ r := by nlinarith
  have hs_le : 2000 * c ^ 2 ≤ r := by nlinarith
  have h48c : 48 * c ≤ 2 * r := by nlinarith [show c * c ^ 2 = c ^ 3 by ring]
  let A₁ := gridCell r π 0 5; let A₂ := gridCell r π 5 0
  let M₁ := U₁ ∪ A₁ ∪ T₂; let M₂ := A₂ ∪ W₂ ∪ T₁
  have hT₂_cell : ∀ z ∈ T₂, ∃ i : Fin 6, 1 ≤ i.1 ∧ i.1 ≤ 4 ∧ z ∈ gridCell r π i 0 := by
    intro z hz
    have hzs := (Finset.mem_filter.mp (hT₂_sub hz)).2
    obtain ⟨i, hi⟩ := exists_mem_gridBand r z
    have hi_b := mem_gridBand_iff.mp hi
    have hi1 : 1 ≤ i.1 := by
      by_contra h0; have hi0 : i.1 = 0 := by omega
      rw [hi0] at hi_b; simp only [zero_add, one_mul] at hi_b; omega
    have hi4 : i.1 ≤ 4 := by
      by_contra h5; have hi5 : i.1 = 5 := by omega
      rw [hi5] at hi_b; omega
    have hpi0 : π z ∈ gridBand r 0 := mem_gridBand_iff.mpr (by
      change 0 * (2 * r) / 6 ≤ (π z).1 ∧ (π z).1 < (0 + 1) * (2 * r) / 6; omega)
    exact ⟨i, hi1, hi4, mem_gridCell_iff.mpr ⟨hi, hpi0⟩⟩
  have hT₁_cell : ∀ z ∈ T₁, ∃ i : Fin 6, 1 ≤ i.1 ∧ i.1 ≤ 4 ∧ z ∈ gridCell r π i 5 := by
    intro z hz
    have hzs := (Finset.mem_filter.mp (hT₁_sub hz)).2
    obtain ⟨i, hi⟩ := exists_mem_gridBand r z
    have hi_b := mem_gridBand_iff.mp hi
    have hi1 : 1 ≤ i.1 := by
      by_contra h0; have hi0 : i.1 = 0 := by omega
      rw [hi0] at hi_b; simp only [zero_add, one_mul] at hi_b; omega
    have hi4 : i.1 ≤ 4 := by
      by_contra h5; have hi5 : i.1 = 5 := by omega
      rw [hi5] at hi_b; omega
    have hpi5 : π z ∈ gridBand r 5 := mem_gridBand_iff.mpr (by
      have hlt := (π z).2
      change 5 * (2 * r) / 6 ≤ (π z).1 ∧ (π z).1 < (5 + 1) * (2 * r) / 6; omega)
    exact ⟨i, hi1, hi4, mem_gridCell_iff.mpr ⟨hi, hpi5⟩⟩
  have hB0_sub : U₁ ∪ A₁ ⊆ gridBand r 0 :=
    Finset.union_subset (hU₁_sub.trans Finset.sdiff_subset) (Finset.filter_subset _ _)
  have hB5_sub : A₂ ∪ W₂ ⊆ gridBand r 5 :=
    Finset.union_subset (Finset.filter_subset _ _) (hW₂_sub.trans Finset.sdiff_subset)
  have hU₁_disj_A₁ : Disjoint U₁ A₁ :=
    Finset.disjoint_left.mpr fun _ hxU hxA ↦ (Finset.mem_sdiff.mp (hU₁_sub hxU)).2 hxA
  have hA₂_disj_W₂ : Disjoint A₂ W₂ :=
    Finset.disjoint_left.mpr fun _ hxA hxW ↦ (Finset.mem_sdiff.mp (hW₂_sub hxW)).2 hxA
  have hT₂_disj_B0 : Disjoint T₂ (U₁ ∪ A₁) := Finset.disjoint_left.mpr fun z hzT hzB ↦ by
    obtain ⟨i, hi1, _, hzc⟩ := hT₂_cell z hzT
    have heq := gridBand_inj (mem_gridCell_iff.mp hzc).1 (hB0_sub hzB)
    omega
  have hT₁_disj_B5 : Disjoint T₁ (A₂ ∪ W₂) := Finset.disjoint_left.mpr fun z hzT hzB ↦ by
    obtain ⟨i, hi1, _, hzc⟩ := hT₁_cell z hzT
    have heq := gridBand_inj (mem_gridCell_iff.mp hzc).1 (hB5_sub hzB)
    omega
  have hT₁₂_disj : Disjoint T₂ T₁ := Finset.disjoint_left.mpr fun z hz2 hz1 ↦ by
    have h2 := (Finset.mem_filter.mp (hT₂_sub hz2)).2
    have h1 := (Finset.mem_filter.mp (hT₁_sub hz1)).2
    omega
  have hM₁₂_disj : Disjoint M₁ M₂ := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, hT₁₂_disj⟩⟩
    · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
        absurd (gridBand_inj (hB0_sub h1) (hB5_sub h2)) (by decide)
    · exact Finset.disjoint_left.mpr fun z h1 h2 ↦ by
        obtain ⟨i, hi1, _, hzc⟩ := hT₁_cell z h2
        have heq := gridBand_inj (hB0_sub h1) (mem_gridCell_iff.mp hzc).1
        omega
    · exact Finset.disjoint_left.mpr fun z h1 h2 ↦ by
        obtain ⟨i, _, hi4, hzc⟩ := hT₂_cell z h1
        have heq := gridBand_inj (mem_gridCell_iff.mp hzc).1 (hB5_sub h2)
        omega
  let L : ℕ := 2 * r / 36 - 2 * c ^ 2 - 2
  let Ucell : ℕ := 2 * r / 36 + 2 * c ^ 2 + 3
  have hUL : Ucell = L + 4 * c ^ 2 + 5 := by dsimp only [Ucell, L]; omega
  have hr_rel : 18 * L + 36 * c ^ 2 + 36 ≤ r ∧ r ≤ 18 * L + 36 * c ^ 2 + 53 := by
    dsimp only [L]; omega
  have hcell_lu := cell_card_lu hc hc3 hgood
  have hL_ge : 100 * c ^ 2 ≤ L := by dsimp only [L]; omega
  have hm_ge : #A₁ + #A₂ ≤ r := by
    have := (hcell_lu 0 5).2; have := (hcell_lu 5 0).2; dsimp only [A₁, A₂]; omega
  let m : ℕ := r - (#A₁ + #A₂)
  let Rem : Finset (Fin (2 * r)) := Finset.univ \ (M₁ ∪ M₂)
  have hRem_card : #Rem = 2 * m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hM₁₂_disj,
      Finset.card_union_of_disjoint hT₂_disj_B0.symm,
      Finset.card_union_of_disjoint hU₁_disj_A₁,
      Finset.card_union_of_disjoint hT₁_disj_B5.symm,
      Finset.card_union_of_disjoint hA₂_disj_W₂]
    dsimp only [m, A₁, A₂] at *; omega
  let Lower : Finset (Fin (2 * r)) := (lowPairs.biUnion fun p ↦ gridCell r π p.1 p.2) \ (M₁ ∪ M₂)
  let Diag : Finset (Fin (2 * r)) := diagPairs.biUnion fun p ↦ gridCell r π p.1 p.2
  let Upper : Finset (Fin (2 * r)) := (upPairs.biUnion fun p ↦ gridCell r π p.1 p.2) \ (M₁ ∪ M₂)
  have hDiag_disjM : Disjoint Diag (M₁ ∪ M₂) := by
    rw [Finset.disjoint_left]; intro x hxD hxM
    rcases Finset.mem_biUnion.mp hxD with ⟨p, hp, hxp⟩; have hd := diag_bounds hp
    rcases Finset.mem_union.mp hxM with hx1 | hx2
    · rcases Finset.mem_union.mp hx1 with hxB0 | hxT2
      · have hp1 : p.1.1 = 0 :=
          congrArg Fin.val (gridBand_inj (mem_gridCell_iff.mp hxp).1 (hB0_sub hxB0)); omega
      · obtain ⟨_, _, _, hzc⟩ := hT₂_cell x hxT2
        have heq := gridCell_inj hxp hzc; omega
    · rcases Finset.mem_union.mp hx2 with hxB5 | hxT1
      · have hp1 : p.1.1 = 5 :=
          congrArg Fin.val (gridBand_inj (mem_gridCell_iff.mp hxp).1 (hB5_sub hxB5)); omega
      · obtain ⟨_, _, _, hzc⟩ := hT₁_cell x hxT1
        have heq := gridCell_inj hxp hzc; omega
  have hRem_eq : Rem = Lower ∪ Diag ∪ Upper := by
    ext x
    simp only [Rem, Lower, Upper, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_biUnion, mem_lowPairs, mem_upPairs]
    refine ⟨fun hxM ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨⟨i, j⟩, hij⟩ := exists_mem_gridCell π x
      by_cases hle4 : i.1 + j.1 ≤ 4
      · exact Or.inl (Or.inl ⟨⟨(i, j), hle4, hij⟩, hxM⟩)
      · by_cases hge6 : 6 ≤ i.1 + j.1
        · exact Or.inr ⟨⟨(i, j), hge6, hij⟩, hxM⟩
        · have heq5 : i.1 + j.1 = 5 := by omega
          have hi_ne0 : i ≠ 0 := fun hi0 ↦ by
            subst hi0; have hj5 : j = 5 := Fin.ext (by omega); subst hj5
            exact hxM (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hij)))))
          have hi_ne5 : i ≠ 5 := fun hi5 ↦ by
            subst hi5; have hj0 : j = 0 := Fin.ext (by omega); subst hj0
            exact hxM (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hij)))))
          have hmemD : (i, j) ∈ diagPairs := mem_diagPairs_of_low_rem (i, j)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
              by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
              fun h04 ↦ hi_ne0 (Prod.mk.inj h04).1,
              fun h40 ↦ by
                have hj0 : j.1 = 0 := by simpa using congrArg Fin.val (Prod.mk.inj h40).2
                omega⟩)
          exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨(i, j), hmemD, hij⟩))
    · obtain (hLD | ⟨_, hxM⟩) := h
      · obtain ⟨_, hxM⟩ | hxD := hLD
        · exact hxM
        · exact fun hxM ↦ Finset.disjoint_left.mp hDiag_disjM hxD (Finset.mem_union.mpr hxM)
      · exact hxM
  have hLD_disj : Disjoint Lower Diag := Finset.disjoint_left.mpr fun _ hxL hxD ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hxL).1 with ⟨p, hp, hxp⟩
    rcases Finset.mem_biUnion.mp hxD with ⟨q, hq, hxq⟩
    have heq := gridCell_inj hxp hxq; have hd := diag_bounds hq
    have hp' := (Finset.mem_filter.mp hp).2; omega
  have hLU_disj : Disjoint Lower Upper := by
    rw [Finset.disjoint_left]; intro _ hxL hxU
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hxL).1 with ⟨p, hp, hxp⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hxU).1 with ⟨q, hq, hxq⟩
    have heq := gridCell_inj hxp hxq
    have := (Finset.mem_filter.mp hp).2; have := (Finset.mem_filter.mp hq).2; omega
  have hDU_disj : Disjoint Diag Upper := by
    rw [Finset.disjoint_left]; intro _ hxD hxU
    rcases Finset.mem_biUnion.mp hxD with ⟨p, hp, hxp⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hxU).1 with ⟨q, hq, hxq⟩
    have heq := gridCell_inj hxp hxq; have hd := diag_bounds hp
    have hq' := (Finset.mem_filter.mp hq).2; omega
  have hbi_ge : ∀ P : Finset (Fin 6 × Fin 6),
      #P * L ≤ #(P.biUnion fun p ↦ gridCell r π p.1 p.2) :=
    fun P ↦ (card_biUnion_gridCell_bounds hc hc3 hgood P).1
  have hbi_le : ∀ P : Finset (Fin 6 × Fin 6),
      #(P.biUnion fun p ↦ gridCell r π p.1 p.2) ≤ #P * Ucell :=
    fun P ↦ (card_biUnion_gridCell_bounds hc hc3 hgood P).2
  have hU₁_le_U : #U₁ ≤ Ucell := by have := (hcell_lu 0 5).2; dsimp only [A₁] at *; omega
  have hW₂_le_U : #W₂ ≤ Ucell := by have := (hcell_lu 5 0).2; dsimp only [A₂] at *; omega
  have hLower_bounds : 15 * L - (Ucell + 2 * c) ≤ #Lower ∧ #Lower ≤ 15 * Ucell := by
    have hge15 := hbi_ge lowPairs; rw [card_lowPairs] at hge15
    have hle15 := hbi_le lowPairs; rw [card_lowPairs] at hle15
    have hinter_sub : (lowPairs.biUnion fun p ↦ gridCell r π p.1 p.2) ∩ (M₁ ∪ M₂) ⊆
        U₁ ∪ T₂ := by
      intro x hx; rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1 with ⟨p, hp, hxp⟩
      have hp4 : p.1.1 + p.2.1 ≤ 4 := (Finset.mem_filter.mp hp).2
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).2 with hx1 | hx2
      · rcases Finset.mem_union.mp hx1 with hxB0 | hxT2
        · rcases Finset.mem_union.mp hxB0 with hxU1 | hxA1
          · exact Finset.mem_union.mpr (Or.inl hxU1)
          · have heq := gridCell_inj hxp hxA1; rw [heq.1, heq.2] at hp4; omega
        · exact Finset.mem_union.mpr (Or.inr hxT2)
      · rcases Finset.mem_union.mp hx2 with hxB5 | hxT1
        · have hp1 : p.1.1 = 5 :=
            congrArg Fin.val (gridBand_inj (mem_gridCell_iff.mp hxp).1 (hB5_sub hxB5))
          omega
        · obtain ⟨_, _, _, hzc⟩ := hT₁_cell x hxT1
          have heq := gridCell_inj hxp hzc; rw [heq.1, heq.2] at hp4; omega
    have hinter_le : #((lowPairs.biUnion fun p ↦ gridCell r π p.1 p.2) ∩ (M₁ ∪ M₂)) ≤
        Ucell + 2 * c :=
      (Finset.card_le_card hinter_sub).trans ((Finset.card_union_le U₁ T₂).trans (by omega))
    have hsplit := Finset.card_sdiff_add_card_inter
      (lowPairs.biUnion fun p ↦ gridCell r π p.1 p.2) (M₁ ∪ M₂)
    dsimp only [Lower]
    exact ⟨by omega, (Finset.card_le_card Finset.sdiff_subset).trans hle15⟩
  have hDiag_bounds : 4 * L ≤ #Diag ∧ #Diag ≤ 4 * Ucell := by
    have h1 := hbi_ge diagPairs; have h2 := hbi_le diagPairs; rw [card_diagPairs] at h1 h2
    exact ⟨h1, h2⟩
  have hm_bounds : 16 * L ≤ m ∧ m ≤ 16 * L + 36 * c ^ 2 + 53 := by
    have := (hcell_lu 0 5).1; have := (hcell_lu 0 5).2
    have := (hcell_lu 5 0).1; have := (hcell_lu 5 0).2; dsimp only [m, A₁, A₂] at *; omega
  let d : ℕ := m - #Lower
  have hd_bounds : d ≤ #Diag ∧ d ≤ 2 * L + 40 * c ^ 2 + 2 * c + 58 := by
    dsimp only [d]; omega
  let DiagU : Finset (Fin (2 * r)) :=
    (Finset.univ.filter fun k : Fin (#Diag) ↦ k.1 < d).image fun k ↦ (Diag.orderIsoOfFin rfl k).1
  have hDiagU_sub : DiagU ⊆ Diag := fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact (Diag.orderIsoOfFin rfl k).2
  have hDiagU_card : #DiagU = d := by
    rw [Finset.card_image_of_injective _
          (fun _ _ h ↦ (Diag.orderIsoOfFin rfl).injective (Subtype.ext h)),
        card_filter_lt_fin hd_bounds.1]
  let Umid : Finset (Fin (2 * r)) := Lower ∪ DiagU; let Wmid : Finset (Fin (2 * r)) := Rem \ Umid
  have hUmid_sub_Rem : Umid ⊆ Rem := by
    rw [hRem_eq]; exact Finset.union_subset (Finset.subset_union_left.trans
      Finset.subset_union_left)
      (hDiagU_sub.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have hUmid_card : #Umid = m := by
    rw [Finset.card_union_of_disjoint (hLD_disj.mono_right hDiagU_sub), hDiagU_card]
    dsimp only [d]; omega
  have hWmid_card : #Wmid = m := by
    rw [Finset.card_sdiff_of_subset hUmid_sub_Rem, hRem_card, hUmid_card]; omega
  have hUpper_sub_Wmid : Upper ⊆ Wmid := fun _ hxU ↦
    Finset.mem_sdiff.mpr ⟨by rw [hRem_eq]; exact Finset.mem_union.mpr (Or.inr hxU), fun hxUmid ↦ by
      obtain hxL | hxDU := Finset.mem_union.mp hxUmid
      · exact Finset.disjoint_left.mp hLU_disj hxL hxU
      · exact Finset.disjoint_left.mp hDU_disj (hDiagU_sub hxDU) hxU⟩
  have hcells_in_half : ∀ (Half RemHalf : Finset (Fin (2 * r))) (P : Finset (Fin 6 × Fin 6)),
      #RemHalf ≤ Ucell + 2 * c →
      (P.biUnion (fun p ↦ gridCell r π p.1 p.2) \ Half ⊆ RemHalf) →
      #P * L - (Ucell + 2 * c) ≤ #(P.biUnion (fun p ↦ gridCell r π p.1 p.2) ∩ Half) := by
    intro Half RemHalf P hRem_le hdiff_sub; let Pall := P.biUnion fun p ↦ gridCell r π p.1 p.2
    have h1 := hbi_ge P; have h2 : #Pall = #(Pall ∩ Half) + #(Pall \ Half) :=
      (Finset.card_inter_add_card_sdiff Pall Half).symm
    have h3 : #(Pall \ Half) ≤ Ucell + 2 * c := (Finset.card_le_card hdiff_sub).trans hRem_le
    dsimp only [Pall] at h2 h3; omega
  refine ⟨Umid, Wmid, hUmid_card, hWmid_card, hm_bounds.1, hm_bounds.2, ?_, Finset.disjoint_sdiff,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun x hxM hxUW ↦ (Finset.mem_sdiff.mp
      ((Finset.mem_union.mp hxUW).elim (fun hxU ↦ hUmid_sub_Rem hxU)
        fun hxW ↦ (Finset.mem_sdiff.mp hxW).1)).2 hxM
  · rw [Finset.union_sdiff_of_subset hUmid_sub_Rem]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  · intro P hPup
    refine hcells_in_half Wmid (W₂ ∪ T₁) P
      ((Finset.card_union_le W₂ T₁).trans (by omega)) fun x hx ↦ ?_
    obtain ⟨hxUall, hxnotW⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨p, hpP, hxp⟩ := Finset.mem_biUnion.mp hxUall
    have hxM : x ∈ M₁ ∪ M₂ := by
      by_contra hnotM; exact hxnotW (hUpper_sub_Wmid (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨p, hPup hpP, hxp⟩, hnotM⟩))
    have hp_up := (Finset.mem_filter.mp (hPup hpP)).2
    obtain hx1 | hx2 := Finset.mem_union.mp hxM
    · rcases Finset.mem_union.mp hx1 with hxB0 | hxT2
      · have hp1 : p.1.1 = 0 :=
          congrArg Fin.val (gridBand_inj (mem_gridCell_iff.mp hxp).1 (hB0_sub hxB0)); omega
      · obtain ⟨_, _, _, hzc⟩ := hT₂_cell x hxT2
        have heq := gridCell_inj hxp hzc; rw [heq.1, heq.2] at hp_up; omega
    · rcases Finset.mem_union.mp hx2 with hxB5 | hxT1
      · obtain hxA2 | hxW2 := Finset.mem_union.mp hxB5
        · have hp2 : p.2.1 = 0 :=
            congrArg Fin.val (gridBand_inj (mem_gridCell_iff.mp hxp).2 (mem_gridCell_iff.mp hxA2).2)
          omega
        · exact Finset.mem_union.mpr (Or.inl hxW2)
      · exact Finset.mem_union.mpr (Or.inr hxT1)
  · intro P hPlow
    refine hcells_in_half Umid (U₁ ∪ T₂) P
      ((Finset.card_union_le U₁ T₂).trans (by omega)) fun x hx ↦ ?_
    obtain ⟨hxLall, hxnotU⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨p, hpP, hxp⟩ := Finset.mem_biUnion.mp hxLall
    have hxM : x ∈ M₁ ∪ M₂ := by
      by_contra hnotM; exact hxnotU (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨p, hPlow hpP, hxp⟩, hnotM⟩)))
    have hp_low := (Finset.mem_filter.mp (hPlow hpP)).2
    obtain hx1 | hx2 := Finset.mem_union.mp hxM
    · rcases Finset.mem_union.mp hx1 with hxB0 | hxT2
      · obtain hxU1 | hxA1 := Finset.mem_union.mp hxB0
        · exact Finset.mem_union.mpr (Or.inl hxU1)
        · have hp2 : p.2.1 = 5 :=
            congrArg Fin.val (gridBand_inj (mem_gridCell_iff.mp hxp).2 (mem_gridCell_iff.mp hxA1).2)
          omega
      · exact Finset.mem_union.mpr (Or.inr hxT2)
    · rcases Finset.mem_union.mp hx2 with hxB5 | hxT1
      · have hp1 : p.1.1 = 5 :=
          congrArg Fin.val (gridBand_inj (mem_gridCell_iff.mp hxp).1 (hB5_sub hxB5)); omega
      · obtain ⟨_, _, _, hzc⟩ := hT₁_cell x hxT1
        have heq := gridCell_inj hxp hzc; rw [heq.1, heq.2] at hp_low; omega
  · intro u; obtain ⟨p, hp⟩ := exists_mem_gridCell π u.1
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hp⟩
    obtain huL | huDU := Finset.mem_union.mp u.2
    · obtain ⟨q, hq, huq⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp huL).1
      have heq := gridCell_inj hp huq; have hq4 : q.1.1 + q.2.1 ≤ 4 := (Finset.mem_filter.mp hq).2
      rw [heq.1, heq.2]; omega
    · obtain ⟨q, hq, huq⟩ := Finset.mem_biUnion.mp (hDiagU_sub huDU)
      have heq := gridCell_inj hp huq; have hd := diag_bounds hq; rw [heq.1, heq.2]; omega
  · intro w; obtain ⟨q, hq⟩ := exists_mem_gridCell π w.1
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hq⟩
    obtain ⟨hwRem, hwNotUm⟩ := Finset.mem_sdiff.mp w.2; rw [hRem_eq] at hwRem
    obtain hwLD | hwU := Finset.mem_union.mp hwRem
    · obtain hwL | hwD := Finset.mem_union.mp hwLD
      · exact absurd (Finset.mem_union.mpr (Or.inl hwL)) hwNotUm
      · obtain ⟨p, hpD, hwp⟩ := Finset.mem_biUnion.mp hwD
        have heq := gridCell_inj hq hwp; have hd := diag_bounds hpD; rw [heq.1, heq.2]; omega
    · obtain ⟨p, hpU, hwp⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hwU).1
      have heq := gridCell_inj hq hwp; have hp6 : 6 ≤ p.1.1 + p.2.1 := (Finset.mem_filter.mp hpU).2
      rw [heq.1, heq.2]; omega

private lemma exists_mid_matching_of_good {r c : ℕ} (hc : 2000 ≤ c) (hc3 : c ^ 3 ≤ r)
    {π : Equiv.Perm (Fin (2 * r))} (hgood : IsGoodGrid r (c ^ 2) c π)
    {U₁ T₂ W₂ T₁ : Finset (Fin (2 * r))}
    (hU₁_sub : U₁ ⊆ gridBand r 0 \ gridCell r π 0 5)
    (hT₂_sub : T₂ ⊆ Finset.univ.filter fun z : Fin (2 * r) ↦
      2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ (π z).1 < 8 * c)
    (hW₂_sub : W₂ ⊆ gridBand r 5 \ gridCell r π 5 0)
    (hT₁_sub : T₁ ⊆ Finset.univ.filter fun z : Fin (2 * r) ↦
      2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ 2 * r - 8 * c ≤ (π z).1)
    (hU₁T₁_card : #U₁ + #T₁ = #(gridCell r π 0 5))
    (hW₂T₂_card : #W₂ + #T₂ = #(gridCell r π 5 0))
    (hT₁_le : #T₁ ≤ 2 * c) (hT₂_le : #T₂ ≤ 2 * c) :
    ∃ (Umid Wmid : Finset (Fin (2 * r))) (f₃ : Umid → Wmid),
      #Umid = r - (#(gridCell r π 0 5) + #(gridCell r π 5 0)) ∧
      #Wmid = r - (#(gridCell r π 0 5) + #(gridCell r π 5 0)) ∧
      Disjoint (U₁ ∪ gridCell r π 0 5 ∪ T₂ ∪ (gridCell r π 5 0 ∪ W₂ ∪ T₁)) (Umid ∪ Wmid) ∧
      Disjoint Umid Wmid ∧
      U₁ ∪ gridCell r π 0 5 ∪ T₂ ∪ (gridCell r π 5 0 ∪ W₂ ∪ T₁) ∪ (Umid ∪ Wmid) = Finset.univ ∧
      Function.Bijective f₃ ∧
      ∀ u : Umid, u.1 < (f₃ u).1 ∧ π u.1 < π (f₃ u).1 := by
  have hc2 : 4000000 ≤ c ^ 2 := by nlinarith
  have hc_le_c2 : c ≤ c ^ 2 := by nlinarith
  have hr_ge : 8000000000 ≤ r := by nlinarith
  have hs_le : 2000 * c ^ 2 ≤ r := by nlinarith
  obtain ⟨Umid, Wmid, hUmid_card, hWmid_card, hm_lo, hm_hi, hM_UWmid_disj, hUmid_Wmid_disj,
    hM_UWmid_union, hup_cells_in_Wmid, hlow_cells_in_Umid, hu_lowDom, hw_upDom⟩ :=
    exists_mid_partition hc hc3 hgood hU₁_sub hT₂_sub hW₂_sub hT₁_sub
      hU₁T₁_card hW₂T₂_card hT₁_le hT₂_le
  let L : ℕ := 2 * r / 36 - 2 * c ^ 2 - 2; let Ucell : ℕ := 2 * r / 36 + 2 * c ^ 2 + 3
  let m : ℕ := r - (#(gridCell r π 0 5) + #(gridCell r π 5 0))
  have hUL : Ucell = L + 4 * c ^ 2 + 5 := by dsimp only [Ucell, L]; omega
  have hr_rel : 18 * L + 36 * c ^ 2 + 36 ≤ r ∧ r ≤ 18 * L + 36 * c ^ 2 + 53 := by
    dsimp only [L]; omega
  have hL_ge : 100 * c ^ 2 ≤ L := by dsimp only [L]; omega
  let t₃ : Umid → Finset Wmid := fun u ↦ Finset.univ.filter fun w : Wmid ↦ u.1 < w.1 ∧ π u.1 < π w.1
  have hhall₃ : ∀ S : Finset Umid, #S ≤ #(S.biUnion t₃) := by
    intro S; by_contra hlt_hall; push Not at hlt_hall
    have hhit_up : ∀ (P : Finset (Fin 6 × Fin 6)), P ⊆ upPairs →
        (∀ q ∈ P, ∃ u ∈ S, ∃ p : Fin 6 × Fin 6, u.1 ∈ gridCell r π p.1 p.2 ∧ p.1 < q.1 ∧ p.2 <
          q.2) →
        #P * L - (Ucell + 2 * c) ≤ #(S.biUnion t₃) := fun P hPup hcov ↦ by
      have hsub : (P.biUnion (fun q ↦ gridCell r π q.1 q.2) ∩ Wmid) ⊆ (S.biUnion t₃).image
        Subtype.val := by
        intro x hx; obtain ⟨q, hqP, hwq⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1
        obtain ⟨u, huS, p, huc, hp1, hp2⟩ := hcov q hqP
        exact Finset.mem_image.mpr ⟨⟨x, (Finset.mem_inter.mp hx).2⟩, Finset.mem_biUnion.mpr
          ⟨u, huS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_and_map_lt_of_gridCell hp1 hp2
            huc hwq⟩⟩, rfl⟩
      exact (hup_cells_in_Wmid P hPup).trans ((Finset.card_le_card hsub).trans
        (Finset.card_image_of_injective _ Subtype.val_injective).le)
    have hS_pos : 0 < #S := by omega
    let T : Finset Wmid := Finset.univ \ (S.biUnion t₃)
    let N_U : Finset Umid := Finset.univ.filter fun u : Umid ↦ ∃ w ∈ T, u.1 < w.1 ∧ π u.1 < π w.1
    have hT_card : #T = m - #(S.biUnion t₃) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe,
        hWmid_card]
    have hSN_le : #S + #N_U ≤ m := by
      have hsub : N_U ⊆ Finset.univ \ S := fun u huN ↦ by
        obtain ⟨w, hwT, hlt1, hlt2⟩ := (Finset.mem_filter.mp huN).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huS ↦ (Finset.mem_sdiff.mp hwT).2
          (Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, hlt2⟩⟩)⟩
      have hle := Finset.card_le_card hsub
      have hS_le : #S ≤ m := by simpa [hUmid_card] using (Finset.card_le_univ S)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe,
        hUmid_card] at hle; omega
    have hhit_low : ∀ (Q : Finset (Fin 6 × Fin 6)), Q ⊆ lowPairs →
        (∀ p ∈ Q, ∃ w ∈ T, ∃ q : Fin 6 × Fin 6, w.1 ∈ gridCell r π q.1 q.2 ∧ p.1 < q.1 ∧ p.2 <
          q.2) →
        #Q * L - (Ucell + 2 * c) ≤ #N_U := fun Q hQlow hcov ↦ by
      have hsub : (Q.biUnion (fun p ↦ gridCell r π p.1 p.2) ∩ Umid) ⊆ N_U.image Subtype.val := by
        intro x hx; obtain ⟨p, hpQ, hup⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1
        obtain ⟨w, hwT, q, hwc, hp1, hp2⟩ := hcov p hpQ
        exact Finset.mem_image.mpr ⟨⟨x, (Finset.mem_inter.mp hx).2⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, w, hwT, lt_and_map_lt_of_gridCell hp1 hp2 hup hwc⟩, rfl⟩
      exact (hlow_cells_in_Umid Q hQlow).trans ((Finset.card_le_card hsub).trans
        (Finset.card_image_of_injective _ Subtype.val_injective).le)
    have hT_pos : 0 < #T := by
      have hS_le_m : #S ≤ m := by simpa [hUmid_card] using (Finset.card_le_univ S)
      omega
    let C_S := lowDom.filter fun p ↦ ∃ u ∈ S, u.1 ∈ gridCell r π p.1 p.2
    let C_T := upDom.filter fun q ↦ ∃ w ∈ T, w.1 ∈ gridCell r π q.1 q.2
    have hCS_pos : 1 ≤ #C_S := by
      obtain ⟨u₀, hu₀S⟩ := Finset.card_pos.mp hS_pos
      obtain ⟨p₀, hp₀D, hu₀c⟩ := hu_lowDom u₀
      exact Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀D, u₀, hu₀S, hu₀c⟩⟩
    have hCT_pos : 1 ≤ #C_T := by
      obtain ⟨w₀, hw₀T⟩ := Finset.card_pos.mp hT_pos
      obtain ⟨q₀, hq₀D, hw₀c⟩ := hw_upDom w₀
      exact Finset.card_pos.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hq₀D, w₀, hw₀T, hw₀c⟩⟩
    have hS_le_CS : #S ≤ #C_S * Ucell := by
      have hsub : S.image Subtype.val ⊆ C_S.biUnion fun p ↦ gridCell r π p.1 p.2 := fun _ hx ↦ by
        obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨p, hpD, huc⟩ := hu_lowDom u
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpD, u, huS, huc⟩, huc⟩
      exact ((Finset.card_image_of_injective S Subtype.val_injective).symm.trans_le
        (Finset.card_le_card hsub)).trans (card_biUnion_gridCell_bounds hc hc3 hgood C_S).2
    have hT_le_CT : #T ≤ #C_T * Ucell := by
      have hsub : T.image Subtype.val ⊆ C_T.biUnion fun q ↦ gridCell r π q.1 q.2 := fun _ hx ↦ by
        obtain ⟨w, hwT, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨q, hqD, hwc⟩ := hw_upDom w
        exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqD, w, hwT, hwc⟩, hwc⟩
      exact ((Finset.card_image_of_injective T Subtype.val_injective).symm.trans_le
        (Finset.card_le_card hsub)).trans (card_biUnion_gridCell_bounds hc hc3 hgood C_T).2
    have hNS_ge : min (#C_S + 2) 11 * L - (Ucell + 2 * c) ≤ #(S.biUnion t₃) := by
      have hge := hhit_up (C_S.biUnion fun p ↦ upPairs.filter fun q ↦ p.1 < q.1 ∧ p.2 < q.2)
        (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _) fun q hq ↦ by
          obtain ⟨p, hpCS, hqF⟩ := Finset.mem_biUnion.mp hq
          obtain ⟨_, u, huS, huc⟩ := Finset.mem_filter.mp hpCS
          exact ⟨u, huS, p, huc, (Finset.mem_filter.mp hqF).2⟩
      have hb := card_upPairs_biUnion_dom_bounds (Finset.filter_subset _ _) hCS_pos
      exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right L hb) (Ucell + 2 * c)).trans hge
    have hNU_ge : min (#C_T + 2) 11 * L - (Ucell + 2 * c) ≤ #N_U := by
      have hge := hhit_low (C_T.biUnion fun q ↦ lowPairs.filter fun p ↦ p.1 < q.1 ∧ p.2 < q.2)
        (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _) fun p hp ↦ by
          obtain ⟨q, hqCT, hpF⟩ := Finset.mem_biUnion.mp hp
          obtain ⟨_, w, hwT, hwc⟩ := Finset.mem_filter.mp hqCT
          exact ⟨w, hwT, q, hwc, (Finset.mem_filter.mp hpF).2⟩
      have hb := card_lowPairs_biUnion_dom_bounds (Finset.filter_subset _ _) hCT_pos
      exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right L hb) (Ucell + 2 * c)).trans hge
    have hCS_ge10 : 10 ≤ #C_S := by
      by_contra hlt10
      have hmin : min (#C_S + 2) 11 = #C_S + 2 := Nat.min_eq_left (by omega)
      rw [hmin] at hNS_ge
      have hmul1 : (#C_S + 2) * L = #C_S * L + 2 * L := by ring
      have hmul2 : #C_S * Ucell = #C_S * L + #C_S * (4 * c ^ 2 + 5) := by
        rw [hUL]; ring
      have hmul3 : #C_S * (4 * c ^ 2 + 5) ≤ 9 * (4 * c ^ 2 + 5) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hmul1] at hNS_ge
      rw [hmul2] at hS_le_CS
      omega
    have hCT_ge10 : 10 ≤ #C_T := by
      by_contra hlt10
      have hmin : min (#C_T + 2) 11 = #C_T + 2 := Nat.min_eq_left (by omega)
      rw [hmin] at hNU_ge
      have hmul1 : (#C_T + 2) * L = #C_T * L + 2 * L := by ring
      have hmul2 : #C_T * Ucell = #C_T * L + #C_T * (4 * c ^ 2 + 5) := by
        rw [hUL]; ring
      have hmul3 : #C_T * (4 * c ^ 2 + 5) ≤ 9 * (4 * c ^ 2 + 5) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hmul1] at hNU_ge
      rw [hmul2] at hT_le_CT
      omega
    rw [Nat.min_eq_right (by omega : 11 ≤ #C_S + 2)] at hNS_ge
    rw [Nat.min_eq_right (by omega : 11 ≤ #C_T + 2)] at hNU_ge
    omega
  obtain ⟨f₃, hf₃_inj, hf₃_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t₃).mp
    hhall₃
  exact ⟨Umid, Wmid, f₃, hUmid_card, hWmid_card, hM_UWmid_disj, hUmid_Wmid_disj, hM_UWmid_union,
    bijective_of_card_eq_of_injective
      (by rw [Fintype.card_coe, Fintype.card_coe, hUmid_card, hWmid_card]) hf₃_inj,
    fun u ↦ (Finset.mem_filter.mp (hf₃_mem u)).2⟩

private lemma uw_left_union_eq {α : Type*} [DecidableEq α]
    (U₁ A₁h A₁t A₂h A₂t T₁ T₂ W₂ : Finset α) :
    ((U₁ ∪ A₁h) ∪ (A₂h ∪ T₂)) ∪ ((A₁t ∪ T₁) ∪ (W₂ ∪ A₂t)) =
      U₁ ∪ (A₁h ∪ A₁t) ∪ T₂ ∪ ((A₂h ∪ A₂t) ∪ W₂ ∪ T₁) := by
  ext x; simp only [Finset.mem_union]; tauto

private lemma fin5_tag_eq {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : Prop}
    [Decidable p₁] [Decidable p₂] [Decidable p₃] [Decidable p₄]
    [Decidable q₁] [Decidable q₂] [Decidable q₃] [Decidable q₄]
    (h : (if p₁ then (0 : Fin 5) else if p₂ then 1 else if p₃ then 2 else if p₄ then 3 else 4) =
         (if q₁ then 0 else if q₂ then 1 else if q₃ then 2 else if q₄ then 3 else 4)) :
    (p₁ ∧ q₁) ∨ (¬ p₁ ∧ ¬ q₁ ∧ p₂ ∧ q₂) ∨ (¬ p₁ ∧ ¬ q₁ ∧ ¬ p₂ ∧ ¬ q₂ ∧ p₃ ∧ q₃) ∨
      (¬ p₁ ∧ ¬ q₁ ∧ ¬ p₂ ∧ ¬ q₂ ∧ ¬ p₃ ∧ ¬ q₃ ∧ p₄ ∧ q₄) ∨
      (¬ p₁ ∧ ¬ q₁ ∧ ¬ p₂ ∧ ¬ q₂ ∧ ¬ p₃ ∧ ¬ q₃ ∧ ¬ p₄ ∧ ¬ q₄) := by
  split_ifs at h <;> simp_all

/-- Any permutation `π : Equiv.Perm (Fin (2 * r))` satisfying `IsGoodGrid r (c ^ 2) c π` with
`2000 ≤ c` and `c ^ 3 ≤ r` admits a global ascending matching `f : U → W` between complementary
`r`-element subsets of `Fin (2 * r)`. -/
theorem exists_ascent_matching_of_good {r s c : ℕ} (hc : 2000 ≤ c)
    (hc3 : c ^ 3 ≤ r) (hs_eq : s = c ^ 2) {π : Equiv.Perm (Fin (2 * r))}
    (hgood : IsGoodGrid r s c π) :
    ∃ (U W : Finset (Fin (2 * r))) (_hU : #U = r) (_hdisjUW : Disjoint U W)
      (_hunionUW : U ∪ W = Finset.univ) (f : U → W),
      Function.Bijective f ∧ (∀ u : U, u.1 < (f u).1) ∧ (∀ u : U, π u.1 < π (f u).1) := by
  subst hs_eq
  have hc2 : 2000 * c ≤ c ^ 2 := by nlinarith
  have hc48 : 48 * c ≤ 2 * r := by nlinarith [show c * c ^ 2 = c ^ 3 by ring]
  obtain ⟨f₁, hf₁_inj, hf₁_prop⟩ := hall_matching_corner_tl hgood
  obtain ⟨f₂, hf₂_inj, hf₂_prop⟩ := hall_matching_corner_br hgood
  obtain ⟨T₁, f₁_head, hT₁_sub, hT₁_card, hf₁h_inj, hf₁h_prop⟩ :=
    matching_tl_head hc48 hgood
  obtain ⟨T₂, f₂_tail, hT₂_sub, hT₂_card, hf₂t_inj, hf₂t_prop⟩ :=
    matching_br_tail hc48 hgood
  let A₁ := gridCell r π 0 5; let A₂ := gridCell r π 5 0
  let A₁_head := A₁.filter fun x ↦ x.1 < 8 * c
  let A₁_tail := A₁.filter fun x ↦ 8 * c ≤ x.1
  let A₂_tail := A₂.filter fun x ↦ 2 * r - 8 * c ≤ x.1
  let A₂_head := A₂.filter fun x ↦ x.1 < 2 * r - 8 * c
  let U₁ : Finset (Fin (2 * r)) := (Finset.univ : Finset A₁_tail).image fun b ↦ (f₁ b).1
  let W₂ : Finset (Fin (2 * r)) := (Finset.univ : Finset A₂_head).image fun a ↦ (f₂ a).1
  have hU₁_sub : U₁ ⊆ gridBand r 0 \ A₁ := fun _ hx ↦ by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx; exact (f₁ b).2
  have hW₂_sub : W₂ ⊆ gridBand r 5 \ A₂ := fun _ hx ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact (f₂ a).2
  have hU₁_card : #U₁ = #A₁_tail := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hf₁_inj (Subtype.ext h)),
      Finset.card_univ, Fintype.card_coe]
  have hW₂_card : #W₂ = #A₂_head := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hf₂_inj (Subtype.ext h)),
      Finset.card_univ, Fintype.card_coe]
  have hA₁_ht_disj : Disjoint A₁_head A₁_tail :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦
      not_le_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hA₁_ht_union : A₁_head ∪ A₁_tail = A₁ := by
    ext x; simp only [A₁_head, A₁_tail, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx; by_cases h : x.1 < 8 * c
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hA₂_ht_disj : Disjoint A₂_head A₂_tail :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦
      not_le_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hA₂_ht_union : A₂_head ∪ A₂_tail = A₂ := by
    ext x; simp only [A₂_head, A₂_tail, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx; by_cases h : x.1 < 2 * r - 8 * c
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hA₁_split : #A₁_head + #A₁_tail = #A₁ := by
    rw [← Finset.card_union_of_disjoint hA₁_ht_disj, hA₁_ht_union]
  have hA₂_split : #A₂_head + #A₂_tail = #A₂ := by
    rw [← Finset.card_union_of_disjoint hA₂_ht_disj, hA₂_ht_union]
  have hT₁_eq : #T₁ = #A₁_head := hT₁_card
  have hT₂_eq : #T₂ = #A₂_tail := hT₂_card
  have hU₁T₁_card : #U₁ + #T₁ = #A₁ := by omega
  have hW₂T₂_card : #W₂ + #T₂ = #A₂ := by omega
  have hT₁_sub' : T₁ ⊆ Finset.univ.filter fun z : Fin (2 * r) ↦
      2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ 2 * r - 8 * c ≤ (π z).1 :=
    fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₁_sub z hz⟩
  have hT₂_sub' : T₂ ⊆ Finset.univ.filter fun z : Fin (2 * r) ↦
      2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ (π z).1 < 8 * c :=
    fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₂_sub z hz⟩
  obtain ⟨Umid, Wmid, f₃, hUmid_card, hWmid_card, hM_mid_disj, hmid_disj, hM_mid_union,
    hf₃_bij, hf₃_prop⟩ :=
    exists_mid_matching_of_good hc hc3 hgood hU₁_sub hT₂_sub' hW₂_sub hT₁_sub'
      hU₁T₁_card hW₂T₂_card (hT₁_card ▸ hgood.tl_head_le) (hT₂_card ▸ hgood.br_tail_le)
  have hB0 : ∀ x ∈ U₁ ∪ A₁, x ∈ gridBand r 0 := fun x hx ↦
    (Finset.mem_union.mp hx).elim (fun h ↦ (Finset.mem_sdiff.mp (hU₁_sub h)).1)
      (fun h ↦ (mem_gridCell_iff.mp h).1)
  have hB5 : ∀ x ∈ A₂ ∪ W₂, x ∈ gridBand r 5 := fun x hx ↦
    (Finset.mem_union.mp hx).elim (fun h ↦ (mem_gridCell_iff.mp h).1)
      (fun h ↦ (Finset.mem_sdiff.mp (hW₂_sub h)).1)
  have hT₁_mid : ∀ z ∈ T₁, z ∉ gridBand r 0 ∧ z ∉ gridBand r 5 := fun z hz ↦ by
    have hzs := hT₁_sub z hz
    refine ⟨fun h0 ↦ ?_, fun h5 ↦ ?_⟩
    · have := (mem_gridBand_iff.mp h0).2
      simp only [Fin.val_zero, zero_add, one_mul] at this; omega
    · have := (mem_gridBand_iff.mp h5).1; omega
  have hT₂_mid : ∀ z ∈ T₂, z ∉ gridBand r 0 ∧ z ∉ gridBand r 5 := fun z hz ↦ by
    have hzs := hT₂_sub z hz
    refine ⟨fun h0 ↦ ?_, fun h5 ↦ ?_⟩
    · have := (mem_gridBand_iff.mp h0).2
      simp only [Fin.val_zero, zero_add, one_mul] at this; omega
    · have := (mem_gridBand_iff.mp h5).1; omega
  have hT₁₂_disj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
    have := (hT₁_sub z h1).2.2; have := (hT₂_sub z h2).2.2; omega
  have hB0_B5 : Disjoint (gridBand r 0) (gridBand r 5) :=
    Finset.disjoint_left.mpr fun _ h0 h5 ↦ absurd (gridBand_inj h0 h5) (by decide)
  have hB0_T1 : Disjoint (gridBand r 0) T₁ :=
    Finset.disjoint_left.mpr fun z h0 hz ↦ (hT₁_mid z hz).1 h0
  have hB0_T2 : Disjoint (gridBand r 0) T₂ :=
    Finset.disjoint_left.mpr fun z h0 hz ↦ (hT₂_mid z hz).1 h0
  have hB5_T1 : Disjoint (gridBand r 5) T₁ :=
    Finset.disjoint_left.mpr fun z h5 hz ↦ (hT₁_mid z hz).2 h5
  have hB5_T2 : Disjoint (gridBand r 5) T₂ :=
    Finset.disjoint_left.mpr fun z h5 hz ↦ (hT₂_mid z hz).2 h5
  have hU₁_A₁_disj : Disjoint U₁ A₁ :=
    Finset.disjoint_left.mpr fun _ hxU hxA ↦ (Finset.mem_sdiff.mp (hU₁_sub hxU)).2 hxA
  have hA₂_W₂_disj : Disjoint A₂ W₂ :=
    Finset.disjoint_left.mpr fun _ hxA hxW ↦ (Finset.mem_sdiff.mp (hW₂_sub hxW)).2 hxA
  have hU₁A₁h_B0 : U₁ ∪ A₁_head ⊆ gridBand r 0 :=
    Finset.union_subset (fun x hx ↦ hB0 x (Finset.mem_union_left _ hx))
      (fun x hx ↦ hB0 x (Finset.mem_union_right _ (Finset.filter_subset _ _ hx)))
  have hA₁t_B0 : A₁_tail ⊆ gridBand r 0 :=
    fun x hx ↦ hB0 x (Finset.mem_union_right _ (Finset.filter_subset _ _ hx))
  have hA₂h_B5 : A₂_head ⊆ gridBand r 5 :=
    fun x hx ↦ hB5 x (Finset.mem_union_left _ (Finset.filter_subset _ _ hx))
  have hW₂A₂t_B5 : W₂ ∪ A₂_tail ⊆ gridBand r 5 :=
    Finset.union_subset (fun x hx ↦ hB5 x (Finset.mem_union_right _ hx))
      (fun x hx ↦ hB5 x (Finset.mem_union_left _ (Finset.filter_subset _ _ hx)))
  have hU₁_A₁h_disj : Disjoint U₁ A₁_head := hU₁_A₁_disj.mono_right (Finset.filter_subset _ _)
  have hA₁t_T₁_disj : Disjoint A₁_tail T₁ := hB0_T1.mono_left hA₁t_B0
  have hA₂h_T₂_disj : Disjoint A₂_head T₂ := hB5_T2.mono_left hA₂h_B5
  have hW₂_A₂t_disj : Disjoint W₂ A₂_tail :=
    hA₂_W₂_disj.symm.mono_right (Finset.filter_subset _ _)
  have hm_ge : #A₁ + #A₂ ≤ r := by
    have := (cell_card_lu hc hc3 hgood 0 5).2; have := (cell_card_lu hc hc3 hgood 5 0).2
    have hc2' : 4000000 ≤ c ^ 2 := by nlinarith
    have hr_ge : 8000000000 ≤ r := by nlinarith
    have hs_le : 2000 * c ^ 2 ≤ r := by nlinarith
    dsimp only [A₁, A₂] at *; omega
  let U_left := (U₁ ∪ A₁_head) ∪ (A₂_head ∪ T₂)
  let W_left := (A₁_tail ∪ T₁) ∪ (W₂ ∪ A₂_tail)
  have hUW_left_eq : U_left ∪ W_left = U₁ ∪ A₁ ∪ T₂ ∪ (A₂ ∪ W₂ ∪ T₁) := by
    dsimp only [U_left, W_left]
    rw [← hA₁_ht_union, ← hA₂_ht_union]
    exact uw_left_union_eq U₁ A₁_head A₁_tail A₂_head A₂_tail T₁ T₂ W₂
  have hU_left_disj : Disjoint (U₁ ∪ A₁_head) (A₂_head ∪ T₂) :=
    Finset.disjoint_union_right.mpr
      ⟨hB0_B5.mono hU₁A₁h_B0 hA₂h_B5, hB0_T2.mono_left hU₁A₁h_B0⟩
  have hW_left_disj : Disjoint (A₁_tail ∪ T₁) (W₂ ∪ A₂_tail) :=
    Finset.disjoint_union_left.mpr
      ⟨hB0_B5.mono hA₁t_B0 hW₂A₂t_B5, hB5_T1.symm.mono_right hW₂A₂t_B5⟩
  have hU_left_card : #U_left = #A₁ + #A₂ := by
    dsimp only [U_left]
    rw [Finset.card_union_of_disjoint hU_left_disj,
      Finset.card_union_of_disjoint hU₁_A₁h_disj,
      Finset.card_union_of_disjoint hA₂h_T₂_disj]
    omega
  have hW_left_card : #W_left = #A₁ + #A₂ := by
    dsimp only [W_left]
    rw [Finset.card_union_of_disjoint hW_left_disj,
      Finset.card_union_of_disjoint hA₁t_T₁_disj,
      Finset.card_union_of_disjoint hW₂_A₂t_disj]
    omega
  have hUW_left_disj : Disjoint U_left W_left := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hU₁_A₁_disj.mono_right (Finset.filter_subset _ _), hA₁_ht_disj⟩,
         hB0_T1.mono_left hU₁A₁h_B0⟩
    · exact hB0_B5.mono hU₁A₁h_B0 hW₂A₂t_B5
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨hB0_B5.symm.mono hA₂h_B5 hA₁t_B0, hB5_T1.mono_left hA₂h_B5⟩,
         Finset.disjoint_union_right.mpr
          ⟨hB0_T2.symm.mono_right hA₁t_B0, hT₁₂_disj.symm⟩⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨hA₂_W₂_disj.mono_left (Finset.filter_subset _ _), hA₂_ht_disj⟩,
         hB5_T2.symm.mono_right hW₂A₂t_B5⟩
  have hU_mid_disj : Disjoint U_left Umid := by
    have hsub : U_left ⊆ U₁ ∪ A₁ ∪ T₂ ∪ (A₂ ∪ W₂ ∪ T₁) := by
      rw [← hUW_left_eq]; exact Finset.subset_union_left
    exact (hM_mid_disj.mono_left hsub).mono_right Finset.subset_union_left
  have hW_mid_disj : Disjoint W_left Wmid := by
    have hsub : W_left ⊆ U₁ ∪ A₁ ∪ T₂ ∪ (A₂ ∪ W₂ ∪ T₁) := by
      rw [← hUW_left_eq]; exact Finset.subset_union_right
    exact (hM_mid_disj.mono_left hsub).mono_right Finset.subset_union_right
  let U : Finset (Fin (2 * r)) := U_left ∪ Umid
  let W : Finset (Fin (2 * r)) := W_left ∪ Wmid
  have hU_card : #U = r := by
    rw [Finset.card_union_of_disjoint hU_mid_disj, hU_left_card, hUmid_card]
    dsimp only [A₁, A₂] at hm_ge ⊢; omega
  have hW_card : #W = r := by
    rw [Finset.card_union_of_disjoint hW_mid_disj, hW_left_card, hWmid_card]
    dsimp only [A₁, A₂] at hm_ge ⊢; omega
  have hUW_disj : Disjoint U W := by
    have hU_mW : Disjoint U_left Wmid :=
      (hM_mid_disj.mono_left (hUW_left_eq ▸ Finset.subset_union_left)).mono_right
        Finset.subset_union_right
    have hUm_W : Disjoint Umid W_left :=
      (hM_mid_disj.mono_left (hUW_left_eq ▸ Finset.subset_union_right)).symm.mono_left
        Finset.subset_union_left
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hUW_left_disj, hU_mW⟩,
       Finset.disjoint_union_right.mpr ⟨hUm_W, hmid_disj⟩⟩
  have hUW_union : U ∪ W = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hUW_disj, hU_card, hW_card, Fintype.card_fin]; omega
  let f : U → W := fun u ↦
    if hu1 : u.1 ∈ U₁ then
      let b : A₁_tail := (Finset.mem_image.mp hu1).choose
      ⟨b.1, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inl b.2)))))⟩
    else if hu1h : u.1 ∈ A₁_head then
      ⟨(f₁_head ⟨u.1, hu1h⟩).1, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inr (f₁_head ⟨u.1, hu1h⟩).2)))))⟩
    else if hu2h : u.1 ∈ A₂_head then
      ⟨(f₂ ⟨u.1, hu2h⟩).1, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_union.mpr (Or.inl
          (Finset.mem_image.mpr ⟨⟨u.1, hu2h⟩, Finset.mem_univ _, rfl⟩))))))⟩
    else if hu2t : u.1 ∈ T₂ then
      ⟨(f₂_tail ⟨u.1, hu2t⟩).1, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_union.mpr (Or.inr (f₂_tail ⟨u.1, hu2t⟩).2)))))⟩
    else (by
      have huUm : u.1 ∈ Umid := by
        rcases Finset.mem_union.mp u.2 with hxL | hxUm
        · rcases Finset.mem_union.mp hxL with hx1 | hx2
          · rcases Finset.mem_union.mp hx1 with h | h
            · exact absurd h hu1
            · exact absurd h hu1h
          · rcases Finset.mem_union.mp hx2 with h | h
            · exact absurd h hu2h
            · exact absurd h hu2t
        · exact hxUm
      exact ⟨(f₃ ⟨u.1, huUm⟩).1, Finset.mem_union.mpr (Or.inr (f₃ ⟨u.1, huUm⟩).2)⟩)
  have hf_lt_and_val : ∀ u : U, u.1 < (f u).1 ∧ π u.1 < π (f u).1 := fun u ↦ by
    dsimp only [f]; split_ifs with hu1 hu1h hu2h hu2t
    · have hspec := (Finset.mem_image.mp hu1).choose_spec
      have hp := hf₁_prop (Finset.mem_image.mp hu1).choose
      rwa [hspec.2] at hp
    · exact hf₁h_prop ⟨u.1, hu1h⟩
    · exact hf₂_prop ⟨u.1, hu2h⟩
    · exact hf₂t_prop ⟨u.1, hu2t⟩
    · exact hf₃_prop ⟨u.1, _⟩
  let wtag : Fin (2 * r) → Fin 5 := fun y ↦
    if y ∈ A₁_tail then 0 else if y ∈ T₁ then 1 else if y ∈ W₂ then 2 else
      if y ∈ A₂_tail then 3 else 4
  have hW_disj_all : Disjoint W_left Wmid :=
    (hM_mid_disj.mono_left (hUW_left_eq ▸ Finset.subset_union_right)).mono_right
      Finset.subset_union_right
  have hwtag_f : ∀ u : U, wtag (f u).1 =
      if u.1 ∈ U₁ then 0 else if u.1 ∈ A₁_head then 1 else if u.1 ∈ A₂_head then 2 else
        if u.1 ∈ T₂ then 3 else 4 := by
    intro u; dsimp only [f]
    split_ifs with hu1 hu1h hu2h hu2t
    · have hm := ((Finset.mem_image.mp hu1).choose).2
      exact ite_eq_left hm
    · have hm := (f₁_head ⟨u.1, hu1h⟩).2
      have hnot0 : (f₁_head ⟨u.1, hu1h⟩).1 ∉ A₁_tail :=
        Finset.disjoint_left.mp hA₁t_T₁_disj.symm hm
      exact (ite_eq_right hnot0).trans (ite_eq_left hm)
    · have hm : (f₂ ⟨u.1, hu2h⟩).1 ∈ W₂ :=
        Finset.mem_image.mpr ⟨⟨u.1, hu2h⟩, Finset.mem_univ _, rfl⟩
      have hnot01 : (f₂ ⟨u.1, hu2h⟩).1 ∉ A₁_tail ∪ T₁ :=
        Finset.disjoint_left.mp (hW_left_disj.mono_right Finset.subset_union_left).symm hm
      simp only [Finset.mem_union, not_or] at hnot01
      exact (ite_eq_right hnot01.1).trans ((ite_eq_right hnot01.2).trans (ite_eq_left hm))
    · have hm := (f₂_tail ⟨u.1, hu2t⟩).2
      have hnot01 : (f₂_tail ⟨u.1, hu2t⟩).1 ∉ A₁_tail ∪ T₁ :=
        Finset.disjoint_left.mp (hW_left_disj.mono_right Finset.subset_union_right).symm hm
      have hnot2 : (f₂_tail ⟨u.1, hu2t⟩).1 ∉ W₂ :=
        Finset.disjoint_left.mp hW₂_A₂t_disj.symm hm
      simp only [Finset.mem_union, not_or] at hnot01
      exact (ite_eq_right hnot01.1).trans
        ((ite_eq_right hnot01.2).trans ((ite_eq_right hnot2).trans (ite_eq_left hm)))
    · have huUm : u.1 ∈ Umid := by
        rcases Finset.mem_union.mp u.2 with hxL | hxUm
        · rcases Finset.mem_union.mp hxL with hx1 | hx2
          · rcases Finset.mem_union.mp hx1 with h | h
            · exact absurd h hu1
            · exact absurd h hu1h
          · rcases Finset.mem_union.mp hx2 with h | h
            · exact absurd h hu2h
            · exact absurd h hu2t
        · exact hxUm
      have hm := (f₃ ⟨u.1, huUm⟩).2
      have hnotL : (f₃ ⟨u.1, huUm⟩).1 ∉ W_left := Finset.disjoint_left.mp hW_disj_all.symm hm
      dsimp only [W_left] at hnotL
      simp only [Finset.mem_union, not_or] at hnotL
      exact (ite_eq_right hnotL.1.1).trans
        ((ite_eq_right hnotL.1.2).trans ((ite_eq_right hnotL.2.1).trans
          (ite_eq_right hnotL.2.2)))
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    have huv' : (f u).1 = (f v).1 := Subtype.ext_iff.mp huv
    have htag :
        (if u.1 ∈ U₁ then (0 : Fin 5) else if u.1 ∈ A₁_head then 1 else
          if u.1 ∈ A₂_head then 2 else if u.1 ∈ T₂ then 3 else 4) =
        (if v.1 ∈ U₁ then 0 else if v.1 ∈ A₁_head then 1 else
          if v.1 ∈ A₂_head then 2 else if v.1 ∈ T₂ then 3 else 4) := by
      rw [← hwtag_f u, ← hwtag_f v, huv']
    rcases fin5_tag_eq htag with
      ⟨hu1, hv1⟩ |
      ⟨hu1, hv1, hu1h, hv1h⟩ |
      ⟨hu1, hv1, hu1h, hv1h, hu2h, hv2h⟩ |
      ⟨hu1, hv1, hu1h, hv1h, hu2h, hv2h, hu2t, hv2t⟩ |
      ⟨hu1, hv1, hu1h, hv1h, hu2h, hv2h, hu2t, hv2t⟩
    · simp only [f, hu1, hv1, ↓reduceDIte] at huv'
      have hsu := (Finset.mem_image.mp hu1).choose_spec
      have hsv := (Finset.mem_image.mp hv1).choose_spec
      exact Subtype.ext (hsu.2.symm.trans
        ((congrArg (fun b : A₁_tail ↦ (f₁ b).1) (Subtype.ext huv')).trans hsv.2))
    · simp only [f, hu1, hu1h, hv1, hv1h, ↓reduceDIte] at huv'
      exact Subtype.ext (Subtype.mk.inj (hf₁h_inj (Subtype.ext huv')))
    · simp only [f, hu1, hu1h, hu2h, hv1, hv1h, hv2h, ↓reduceDIte] at huv'
      exact Subtype.ext (Subtype.mk.inj (hf₂_inj (Subtype.ext huv')))
    · simp only [f, hu1, hu1h, hu2h, hu2t, hv1, hv1h, hv2h, hv2t, ↓reduceDIte] at huv'
      exact Subtype.ext (Subtype.mk.inj (hf₂t_inj (Subtype.ext huv')))
    · have huUm : u.1 ∈ Umid := by
        rcases Finset.mem_union.mp u.2 with hxL | hxUm
        · rcases Finset.mem_union.mp hxL with hx1 | hx2
          · rcases Finset.mem_union.mp hx1 with h | h
            · exact absurd h hu1
            · exact absurd h hu1h
          · rcases Finset.mem_union.mp hx2 with h | h
            · exact absurd h hu2h
            · exact absurd h hu2t
        · exact hxUm
      have hvUm : v.1 ∈ Umid := by
        rcases Finset.mem_union.mp v.2 with hxL | hxUm
        · rcases Finset.mem_union.mp hxL with hx1 | hx2
          · rcases Finset.mem_union.mp hx1 with h | h
            · exact absurd h hv1
            · exact absurd h hv1h
          · rcases Finset.mem_union.mp hx2 with h | h
            · exact absurd h hv2h
            · exact absurd h hv2t
        · exact hxUm
      simp only [f, hu1, hu1h, hu2h, hu2t, hv1, hv1h, hv2h, hv2t, ↓reduceDIte] at huv'
      exact Subtype.ext (Subtype.mk.inj (hf₃_bij.1 (Subtype.ext huv')))
  exact ⟨U, W, hU_card, hUW_disj, hUW_union, f,
    bijective_of_card_eq_of_injective
      (by rw [Fintype.card_coe, Fintype.card_coe, hU_card, hW_card]) hf_inj,
    fun u ↦ (hf_lt_and_val u).1, fun u ↦ (hf_lt_and_val u).2⟩

end GridMatchingAssembly

end Papers.arxiv_2105_02591
