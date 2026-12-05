module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Aceval Garcia,
   "On the Number of Maximum Inner Distance Latin Squares", arXiv:2112.13912 (v1),
   https://arxiv.org/abs/2112.13912. Original paper copyright (c) 2021 Omar Aceval Garcia,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13912.PathHelpers

/-!
# Type 2 Path Balance and Sign-Block Bounds

Sign-count balance (`N = P + h`), exclusion of `1`s between the extreme zeros `[zMin, zMax]`, and
the upper bound `N ≤ m - 1` used in the Type 2 converse of Theorem 3.6 from Section 3.3 of Omar
Aceval Garcia, *On the Number of Maximum Inner Distance Latin Squares* (`arXiv:2112.13912v1`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `type2_sum_balance`: proves `N = P + h` for `h ≥ 2` mixed-sign rows.
- `type2_no_pos_between_zeros`: excludes `1` strictly between `zMin` and `zMax`.
- `type2_neg_card_lt_m`: proves `N ≤ m - 1` when no `1` lies strictly between `zMin` and `zMax`.

## Source correspondence

- Section 3.3 (`main.tex`, lines 735–764, Theorem 3.6 Step 2):
  `type2_sum_balance`, `type2_no_pos_between_zeros`, `type2_neg_card_lt_m`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

private lemma card_pos_lt_card_neg_of_no_pos_between {m : ℕ} (hm : 3 ≤ m)
    {d : Fin (2 * m) → ℤ} (hd : IsExtDiffRowMiD d) (P N : ℕ)
    (hP_def : P = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card)
    (hN_def : N = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card)
    {zMin zMax : ℕ} (hzMin_lt : zMin < 2 * m - 1) (hzMax_lt : zMax < 2 * m - 1)
    (hzMin0 : d ⟨zMin, by omega⟩ = 0) (hzMax0 : d ⟨zMax, by omega⟩ = 0)
    (hzMin_min : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ ≠ 0)
    (hzMax_max : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ ≠ 0)
    (hno_pos_mid : ∀ j : Fin (2 * m - 1),
      zMin < j.val → j.val < zMax → d ⟨j.val, by omega⟩ ≠ 1)
    (hex_neg_mid : ∃ j : Fin (2 * m - 1),
      zMin < j.val ∧ j.val < zMax ∧ d ⟨j.val, by omega⟩ = -1) :
    P < N := by
  classical
  obtain ⟨jn, hjn1, hjn2, hjn_val⟩ := hex_neg_mid
  have hz_lt : zMin < zMax := by omega
  have hbd := ((isExtDiffRowMiD_iff_spec (by omega) d).mp hd).1
  let hasPosL : Prop := ∃ j : Fin (2 * m - 1), j.val < zMin ∧ d ⟨j.val, by omega⟩ = 1
  let hasPosR : Prop := ∃ j : Fin (2 * m - 1), zMax < j.val ∧ d ⟨j.val, by omega⟩ = 1
  have hL_all : hasPosL → ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ = 1 := by
    rintro ⟨j₀, hj₀, hj₀1⟩
    rcases mono_prefix_of_no_zero (by omega) hd hzMin_lt hzMin_min with h1 | hm1
    · exact h1
    · exfalso; have := hm1 j₀ hj₀; omega
  have hR_all : hasPosR → ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = 1 := by
    rintro ⟨j₀, hj₀, hj₀1⟩
    rcases mono_suffix_of_no_zero (by omega) hd hzMax_lt hzMax_max with h1 | hm1
    · exact h1
    · exfalso; have := hm1 j₀ hj₀; omega
  set P_L : ℕ := if hasPosL then zMin else 0
  set P_R : ℕ := if hasPosR then 2 * m - 2 - zMax else 0
  have hP_le : P ≤ P_L + P_R := by
    have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1) ⊆
        (if hasPosL then Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          0 ≤ j.val ∧ j.val ≤ zMin - 1) else ∅) ∪
        (if hasPosR then Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          zMax + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2) else ∅) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
      by_cases hxL : x.val < zMin
      · left
        have hpL : hasPosL := ⟨x, hxL, hx⟩
        simp only [hpL, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.zero_le _, by omega⟩
      · have hxR : zMax < x.val := by
          by_contra hle
          by_cases hxz1 : x.val = zMin
          · have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext hxz1
            rw [heq, hzMin0] at hx; omega
          · by_cases hxz2 : x.val = zMax
            · have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext hxz2
              rw [heq, hzMax0] at hx; omega
            · exact hno_pos_mid x (by omega) (by omega) hx
        right
        have hpR : hasPosR := ⟨x, hxR, hx⟩
        simp only [hpR, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by have := x.isLt; omega⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [← hP_def] at hc
    have hcardL : (if hasPosL then Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        0 ≤ j.val ∧ j.val ≤ zMin - 1) else ∅).card = P_L := by
      by_cases hL : hasPosL
      · have ⟨j₀, hj₀, _⟩ := hL
        dsimp only [P_L]
        simp only [hL, ↓reduceIte]
        rw [card_filter_Icc_fin (by omega) (by omega)]; omega
      · simp [hL, P_L]
    have hcardR : (if hasPosR then Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        zMax + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2) else ∅).card = P_R := by
      by_cases hR : hasPosR
      · have ⟨j₀, hj₀, _⟩ := hR
        have hj₀lt := j₀.isLt
        dsimp only [P_R]
        simp only [hR, ↓reduceIte]
        rw [card_filter_Icc_fin (by omega) (by omega)]; omega
      · simp [hR, P_R]
    rw [hcardL, hcardR] at hc
    exact hc
  have hz1_ne : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      zMin < j.val ∧ d ⟨j.val, by omega⟩ = 0)).Nonempty :=
    ⟨⟨zMax, hzMax_lt⟩, by simp [hz_lt, hzMax0]⟩
  have hz2_ne : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      j.val < zMax ∧ d ⟨j.val, by omega⟩ = 0)).Nonempty :=
    ⟨⟨zMin, hzMin_lt⟩, by simp [hz_lt, hzMin0]⟩
  obtain ⟨z1Fin, _, _, hz1_prop, _, hz1_min, _, _⟩ := exists_min_max_pred hz1_ne
  obtain ⟨_, z2Fin, _, _, hz2_prop, _, hz2_max, _⟩ := exists_min_max_pred hz2_ne
  obtain ⟨z₁, hz1_lt⟩ := z1Fin
  obtain ⟨z₂, hz2_lt⟩ := z2Fin
  dsimp only at hz1_prop hz2_prop hz1_min hz2_max
  have hz1_gt : zMin < z₁ := hz1_prop.1
  have hz1_0 : d ⟨z₁, by omega⟩ = 0 := hz1_prop.2
  have hz2_lt_max : z₂ < zMax := hz2_prop.1
  have hz2_0 : d ⟨z₂, by omega⟩ = 0 := hz2_prop.2
  have hz1_le_max : z₁ ≤ zMax := by
    by_contra hgt
    exact hzMax_max ⟨z₁, hz1_lt⟩ (by dsimp; omega) hz1_0
  have hzMin_le_z2 : zMin ≤ z₂ := by
    by_contra hlt
    exact hzMin_min ⟨z₂, hz2_lt⟩ (by dsimp; omega) hz2_0
  have hz1_no_zero : ∀ (j : ℕ), zMin < j → ∀ _ : j < z₁, d ⟨j, by omega⟩ ≠ 0 := by
    intro j hj1 hj2 hz0
    exact hz1_min ⟨j, by omega⟩ hj2 ⟨hj1, hz0⟩
  have hz2_no_zero : ∀ (j : ℕ), z₂ < j → ∀ _ : j < zMax, d ⟨j, by omega⟩ ≠ 0 := by
    intro j hj1 hj2 hz0
    exact hz2_max ⟨j, by omega⟩ hj1 ⟨hj2, hz0⟩
  have hneg1 : ∀ (j : ℕ), zMin < j → ∀ _ : j < z₁, d ⟨j, by omega⟩ = -1 := by
    intro j hj1 hj2
    have hb := abs_le.mp (hbd ⟨j, by omega⟩)
    have hnz := hz1_no_zero j hj1 hj2
    have hnp := hno_pos_mid ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    dsimp only at hb hnp; omega
  have hneg2 : ∀ (j : ℕ), z₂ < j → ∀ _ : j < zMax, d ⟨j, by omega⟩ = -1 := by
    intro j hj1 hj2
    have hb := abs_le.mp (hbd ⟨j, by omega⟩)
    have hnz := hz2_no_zero j hj1 hj2
    have hnp := hno_pos_mid ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    dsimp only at hb hnp; omega
  have hgap1 : zMin + 1 < z₁ := by
    by_contra hle
    have hz1e : z₁ = zMin + 1 := by omega
    have hr := extDiff_rule1 (by omega) hd ⟨zMin, by omega⟩
    have heq : (⟨zMin + 1, by omega⟩ : Fin (2 * m)) = ⟨z₁, by omega⟩ := Fin.ext hz1e.symm
    dsimp only at hr; rw [hzMin0, heq, hz1_0] at hr; exact hr rfl
  have hgap2 : z₂ + 1 < zMax := by
    by_contra hle
    have hzm : zMax = z₂ + 1 := by omega
    have hr := extDiff_rule1 (by omega) hd ⟨z₂, by omega⟩
    have heq : (⟨z₂ + 1, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext hzm.symm
    dsimp only at hr; rw [hz2_0, heq, hzMax0] at hr; exact hr rfl
  by_cases hz1_eq_max : z₁ = zMax
  · set a : ℕ := if hasPosL then 0 else zMin
    set b : ℕ := if hasPosR then 2 * m - 2 else zMax
    have hzq : zMax ≤ b := by
      dsimp only [b]; split_ifs with hR
      · obtain ⟨j₀, hj₀, _⟩ := hR; have := j₀.isLt; omega
      · exact le_rfl
    have hb_lt : b < 2 * m - 1 := by dsimp only [b]; split_ifs <;> omega
    have hr2 := extDiff_rule2_neg (by omega) hd (a := a) (p := zMin) (q := zMax) (b := b)
      (by dsimp [a]; split_ifs <;> omega) hz_lt hzq hb_lt
      (fun j hj1 hj2 ↦ by
        by_cases hL : hasPosL
        · exact hL_all hL ⟨j, by omega⟩ hj2
        · simp only [a, hL, ↓reduceIte] at hj1; omega)
      hzMin0
      (fun j hj1 hj2 ↦ hneg1 j hj1 (by omega))
      hzMax0
      (fun j hj1 hj2 ↦ by
        by_cases hR : hasPosR
        · exact hR_all hR ⟨j + 1, by omega⟩ (by dsimp; omega)
        · simp only [b, hR, ↓reduceIte] at hj2; omega)
    have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          zMin + 1 ≤ j.val ∧ j.val ≤ zMax - 1) ⊆
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hneg1 x.val (by omega) (by omega)
    have hc := Finset.card_le_card hsub
    rw [card_filter_Icc_fin (by omega) (by omega), ← hN_def] at hc
    have hlen : (zMin - a) + (b - zMax) = P_L + P_R := by
      dsimp only [a, b, P_L, P_R]; split_ifs <;> omega
    omega
  · have hz1_lt_max : z₁ < zMax := by omega
    have hz1_le_z2 : z₁ ≤ z₂ := by
      by_contra hlt
      exact hz2_max ⟨z₁, hz1_lt⟩ (by dsimp; omega) ⟨hz1_lt_max, hz1_0⟩
    have hb1 : P_L < z₁ - zMin - 1 := by
      by_cases hL : hasPosL
      · have hr2 := extDiff_rule2_neg (by omega) hd (a := 0) (p := zMin) (q := z₁) (b := z₁)
          (Nat.zero_le _) hz1_gt le_rfl hz1_lt
          (fun j _ hj2 ↦ hL_all hL ⟨j, by omega⟩ hj2) hzMin0 hneg1 hz1_0
          (fun j hj1 hj2 ↦ False.elim (by omega))
        simpa [P_L, hL] using hr2
      · simp only [P_L, hL, ↓reduceIte]; omega
    have hb2 : P_R < zMax - z₂ - 1 := by
      by_cases hR : hasPosR
      · have hjR_lt : zMax < 2 * m - 2 := by
          obtain ⟨j₀, hj₀, _⟩ := hR; have := j₀.isLt; omega
        have hr2 := extDiff_rule2_neg (by omega) hd
          (a := z₂) (p := z₂) (q := zMax) (b := 2 * m - 2)
          le_rfl hz2_lt_max (by omega) (by omega)
          (fun j hj1 hj2 ↦ False.elim (by omega)) hz2_0 hneg2 hzMax0
          (fun j hj1 hj2 ↦ hR_all hR ⟨j + 1, by omega⟩ (by dsimp; omega))
        simpa [P_R, hR] using hr2
      · simp only [P_R, hR, ↓reduceIte]; omega
    have hsub1 : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          zMin + 1 ≤ j.val ∧ j.val ≤ z₁ - 1) ⊆
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hneg1 x.val (by omega) (by omega)
    have hsub2 : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          z₂ + 1 ≤ j.val ∧ j.val ≤ zMax - 1) ⊆
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hneg2 x.val (by omega) (by omega)
    have hdj : Disjoint
        (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ zMin + 1 ≤ j.val ∧ j.val ≤ z₁ - 1))
        (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ z₂ + 1 ≤ j.val ∧ j.val ≤ zMax - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2; omega
    have hc := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdj,
      card_filter_Icc_fin (by omega) (by omega),
      card_filter_Icc_fin (by omega) (by omega), ← hN_def] at hc
    omega

/-- For an even-order `IsExtDiffRowMiD` (`m ≥ 3`) with `h ≥ 2` containing both `1` and `-1`,
the total `-1`-count minus `1`-count equals `h` (`N = P + h`). -/
lemma type2_sum_balance {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hh2 : 2 ≤ d ⟨2 * m - 1, by omega⟩)
    (P N Z hNat : ℕ)
    (hP_def : P = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card)
    (hN_def : N = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card)
    (_hZ_def : Z = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)).card)
    (hcard_tot : P + N + Z = 2 * m - 1)
    (hhNat : (hNat : ℤ) = d ⟨2 * m - 1, by omega⟩)
    (hex_pos : ∃ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ = 1)
    (hex_neg : ∃ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ = -1) :
    N = P + hNat := by
  have hspec := (isExtDiffRowMiD_iff_spec (by omega) d).mp hd
  have hbd := hspec.1
  have hh_hi := hspec.2.1.2
  have hP_pos : 0 < P := by
    rw [hP_def]; exact Finset.card_pos.mpr ⟨hex_pos.choose, by simp [hex_pos.choose_spec]⟩
  have hN_pos : 0 < N := by
    rw [hN_def]; exact Finset.card_pos.mpr ⟨hex_neg.choose, by simp [hex_neg.choose_spec]⟩
  obtain ⟨hsum_eq, _⟩ := sum_card_init_three_vals (by omega) hbd
  have htot_sum : (∑ j : Fin (2 * m), d j) = (P : ℤ) - (N : ℤ) + (hNat : ℤ) := by
    rw [fin_sum_init_add_last (by omega), hsum_eq, ← hP_def, ← hN_def, hhNat]
  have hmod := hspec.2.2.1
  rw [htot_sum] at hmod
  rcases Int.dvd_of_emod_eq_zero hmod with ⟨q, hq⟩
  have hq_cases : q = 0 ∨ q = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h0 ↦ hne (Or.inl h0)) with hlt | hgt
    · have : ((2 * m : ℕ) : ℤ) * q ≤ -((2 * m : ℕ) : ℤ) :=
        (Int.mul_le_mul_of_nonneg_left (by omega : q ≤ -1) (by omega)).trans_eq (Int.mul_neg_one _)
      omega
    · have : 2 * ((2 * m : ℕ) : ℤ) ≤ ((2 * m : ℕ) : ℤ) * q :=
        (mul_comm 2 ((2 * m : ℕ) : ℤ)).trans_le
          (Int.mul_le_mul_of_nonneg_left (by omega : 2 ≤ q) (by omega))
      omega
  rcases hq_cases with rfl | rfl
  · omega
  · exfalso
    have hP_large : m + 2 ≤ P := by omega
    have hN_lt_P : N < P := by omega
    obtain ⟨z0, hz0⟩ := exists_zero_of_pos_and_neg (by omega) hd hex_pos hex_neg
    have hzeros_ne : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        d ⟨j.val, by omega⟩ = 0)).Nonempty := ⟨z0, by simp [hz0]⟩
    obtain ⟨zMinFin, zMaxFin, hzMin_le_max, hzMin0, hzMax0, hzMin_min, hzMax_max, _⟩ :=
      exists_min_max_pred hzeros_ne
    obtain ⟨zMin, hzMin_lt⟩ := zMinFin
    obtain ⟨zMax, hzMax_lt⟩ := zMaxFin
    dsimp only at hzMin_le_max hzMin0 hzMax0
    by_cases hex_neg_mid : ∃ j : Fin (2 * m - 1),
        zMin < j.val ∧ j.val < zMax ∧ d ⟨j.val, by omega⟩ = -1
    · have hno_pos_mid : ∀ j : Fin (2 * m - 1),
          zMin < j.val → j.val < zMax → d ⟨j.val, by omega⟩ ≠ 1 := by
        rintro j hj1 hj2 hj_val
        exact extDiff_no_mixed_zero_block (by omega) hd (a := zMin) (b := zMax)
          (by omega) (by omega) hzMin0 hzMax0 ⟨j, hj1, hj2, hj_val⟩ hex_neg_mid
      have hPltN := card_pos_lt_card_neg_of_no_pos_between hm hd P N hP_def hN_def
        hzMin_lt hzMax_lt hzMin0 hzMax0 hzMin_min hzMax_max hno_pos_mid hex_neg_mid
      omega
    · push Not at hex_neg_mid
      by_cases hasNegL : ∃ j : Fin (2 * m - 1), j.val < zMin ∧ d ⟨j.val, by omega⟩ = -1
      · have hL_neg : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ = -1 := by
          obtain ⟨j₀, hj₀, hj₀v⟩ := hasNegL
          rcases mono_prefix_of_no_zero (by omega) hd hzMin_lt hzMin_min with h1 | hm1
          · exfalso; have := h1 j₀ hj₀; omega
          · exact hm1
        have hzMin_pos : 0 < zMin := by obtain ⟨j₀, hj₀, _⟩ := hasNegL; omega
        by_cases hasNegR : ∃ j : Fin (2 * m - 1), zMax < j.val ∧ d ⟨j.val, by omega⟩ = -1
        · have hR_neg : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = -1 := by
            obtain ⟨j₀, hj₀, hj₀v⟩ := hasNegR
            rcases mono_suffix_of_no_zero (by omega) hd hzMax_lt hzMax_max with h1 | hm1
            · exfalso; have := h1 j₀ hj₀; omega
            · exact hm1
          have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1) ⊆
              Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                zMin + 1 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = 1) := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            have hlt1 : ¬ x.val < zMin := fun hlt ↦ by have := hL_neg x hlt; omega
            have hgt2 : ¬ zMax < x.val := fun hgt ↦ by have := hR_neg x hgt; omega
            have hne1 : x.val ≠ zMin := fun hxz ↦ by
              have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext hxz
              rw [heq, hzMin0] at hx; omega
            have hne2 : x.val ≠ zMax := fun hxz ↦ by
              have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext hxz
              rw [heq, hzMax0] at hx; omega
            exact ⟨by omega, by omega, hx⟩
          have hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              zMin + 1 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = 1)).card := by
            have hc := Finset.card_le_card hsub; rw [← hP_def] at hc; omega
          have hgap : zMin + 1 ≤ zMax - 1 := by
            by_contra hle
            have hemp : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                zMin + 1 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = 1) = ∅ :=
              Finset.eq_empty_of_forall_notMem fun x hx ↦ by
                simp only [Finset.mem_filter] at hx; omega
            rw [hemp, Finset.card_empty] at hm_le
            omega
          have h01 : ∀ j : ℕ, zMin + 1 ≤ j → ∀ _ : j ≤ zMax - 1,
              d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1 := fun j hj1 hj2 ↦ by
            have hb := abs_le.mp (hbd ⟨j, by omega⟩)
            have hnn := hex_neg_mid ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            dsimp only at hb hnn; omega
          have houter := (extDiff_rule3_outer_zero (by omega) hd (a := zMin + 1) (b := zMax - 1)
            hgap (by omega) h01 hm_le).1 (by omega)
          exact houter (by simpa using hzMin0)
        · have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1) ⊆
              Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                zMin + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 1) := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            have hlt1 : ¬ x.val < zMin := fun hlt ↦ by have := hL_neg x hlt; omega
            have hne1 : x.val ≠ zMin := fun hxz ↦ by
              have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext hxz
              rw [heq, hzMin0] at hx; omega
            exact ⟨by omega, by have := x.isLt; omega, hx⟩
          have hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              zMin + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 1)).card := by
            have hc := Finset.card_le_card hsub; rw [← hP_def] at hc; omega
          have hgap : zMin + 1 ≤ 2 * m - 2 := by
            by_contra hle
            have hemp : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                zMin + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 1) = ∅ :=
              Finset.eq_empty_of_forall_notMem fun x hx ↦ by
                simp only [Finset.mem_filter] at hx; omega
            rw [hemp, Finset.card_empty] at hm_le
            omega
          have h01 : ∀ j : ℕ, zMin + 1 ≤ j → ∀ _ : j ≤ 2 * m - 2,
              d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1 := fun j hj1 hj2 ↦ by
            have hb := abs_le.mp (hbd ⟨j, by omega⟩)
            have hnn : d ⟨j, by omega⟩ ≠ -1 := by
              by_cases hlt : j < zMax
              · exact hex_neg_mid ⟨j, by omega⟩ (by dsimp; omega) hlt
              · by_cases heq : j = zMax
                · have hje : (⟨j, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext heq
                  rw [hje, hzMax0]; omega
                · exact fun hneg ↦ hasNegR ⟨⟨j, by omega⟩, by dsimp; omega, hneg⟩
            dsimp only at hb; omega
          have houter := (extDiff_rule3_outer_zero (by omega) hd (a := zMin + 1) (b := 2 * m - 2)
            hgap (by omega) h01 hm_le).1 (by omega)
          exact houter (by simpa using hzMin0)
      · have hasNegR : ∃ j : Fin (2 * m - 1), zMax < j.val ∧ d ⟨j.val, by omega⟩ = -1 := by
          obtain ⟨jn, hjn⟩ := hex_neg
          by_cases hlt : jn.val < zMin
          · exact False.elim (hasNegL ⟨jn, hlt, hjn⟩)
          · by_cases hgt : zMax < jn.val
            · exact ⟨jn, hgt, hjn⟩
            · exfalso
              by_cases h1 : jn.val = zMin
              · have heq : (⟨jn.val, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext h1
                rw [heq, hzMin0] at hjn; omega
              · by_cases h2 : jn.val = zMax
                · have heq : (⟨jn.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext h2
                  rw [heq, hzMax0] at hjn; omega
                · exact hex_neg_mid jn (by omega) (by omega) hjn
        have hR_neg : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = -1 := by
          obtain ⟨j₀, hj₀, hj₀v⟩ := hasNegR
          rcases mono_suffix_of_no_zero (by omega) hd hzMax_lt hzMax_max with h1 | hm1
          · exfalso; have := h1 j₀ hj₀; omega
          · exact hm1
        have hzMax_pos : 0 < zMax := by
          obtain ⟨jp, hjp⟩ := hex_pos
          by_contra hz0'
          have hz0_eq : zMax = 0 := by omega
          by_cases hjp0 : jp.val = 0
          · have heq : (⟨jp.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq, hzMax0] at hjp; omega
          · have := hR_neg jp (by omega); omega
        have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1) ⊆
            Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              0 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = 1) := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hgt : ¬ zMax < x.val := fun hgt ↦ by have := hR_neg x hgt; omega
          have hne : x.val ≠ zMax := fun hxz ↦ by
            have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext hxz
            rw [heq, hzMax0] at hx; omega
          exact ⟨Nat.zero_le _, by omega, hx⟩
        have hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            0 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = 1)).card := by
          have hc := Finset.card_le_card hsub; rw [← hP_def] at hc; omega
        have h01 : ∀ j : ℕ, 0 ≤ j → ∀ _ : j ≤ zMax - 1,
            d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1 := fun j _ hj2 ↦ by
          have hb := abs_le.mp (hbd ⟨j, by omega⟩)
          have hnn : d ⟨j, by omega⟩ ≠ -1 := by
            by_cases hlt : j < zMin
            · exact fun hneg ↦ hasNegL ⟨⟨j, by omega⟩, hlt, hneg⟩
            · by_cases heq : j = zMin
              · have hje : (⟨j, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext heq
                rw [hje, hzMin0]; omega
              · exact hex_neg_mid ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          dsimp only at hb; omega
        have houter := (extDiff_rule3_outer_zero (by omega) hd (a := 0) (b := zMax - 1)
          (Nat.zero_le _) (by omega) h01 hm_le).2 (by omega)
        have heq : (⟨zMax - 1 + 1, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        exact houter (heq ▸ hzMax0)

/-- When `P < N`, no `1` occurs strictly between the first and last zeroes `[zMin, zMax]`. -/
lemma type2_no_pos_between_zeros {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (P N : ℕ)
    (hP_def : P = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card)
    (hN_def : N = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card)
    (hP_lt_N : P < N)
    {zMin zMax : ℕ} (hzMin_lt : zMin < 2 * m - 1) (hzMax_lt : zMax < 2 * m - 1)
    (hzMin0 : d ⟨zMin, by omega⟩ = 0) (hzMax0 : d ⟨zMax, by omega⟩ = 0)
    (hzMin_min : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ ≠ 0)
    (hzMax_max : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ ≠ 0) :
    ∀ j : Fin (2 * m - 1), zMin < j.val → j.val < zMax → d ⟨j.val, by omega⟩ ≠ 1 := by
  rintro j hj1 hj2 hj_val
  have hno_neg_mid : ∀ t : Fin (2 * m - 1),
      zMin < t.val → t.val < zMax → d ⟨t.val, by omega⟩ ≠ -1 := by
    rintro t ht1 ht2 ht_val
    exact extDiff_no_mixed_zero_block (by omega) hd (a := zMin) (b := zMax)
      (by omega) (by omega) hzMin0 hzMax0 ⟨j, hj1, hj2, hj_val⟩ ⟨t, ht1, ht2, ht_val⟩
  have hd_neg := isExtDiffRowMiD_extDiffNeg (by omega) hd
  have hP_neg : N = (Finset.univ.filter (fun t : Fin (2 * m - 1) ↦
      extDiffNeg d ⟨t.val, by omega⟩ = 1)).card := by
    rw [hN_def]
    refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [extDiffNeg_apply]
    constructor <;> intro h <;> omega
  have hN_neg : P = (Finset.univ.filter (fun t : Fin (2 * m - 1) ↦
      extDiffNeg d ⟨t.val, by omega⟩ = -1)).card := by
    rw [hP_def]
    refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [extDiffNeg_apply]
    constructor <;> intro h <;> omega
  have hNltP := card_pos_lt_card_neg_of_no_pos_between hm hd_neg N P hP_neg hN_neg
    hzMin_lt hzMax_lt (by simp [hzMin0]) (by simp [hzMax0])
    (fun t ht ↦ by simp [hzMin_min t ht])
    (fun t ht ↦ by simp [hzMax_max t ht])
    (fun t ht1 ht2 ↦ by simp only [extDiffNeg_apply]; have := hno_neg_mid t ht1 ht2; omega)
    ⟨j, hj1, hj2, by simp [hj_val]⟩
  omega

/-- Under the hypotheses of `type2_no_pos_between_zeros` with `P > 0` and `N ≥ 3`, the total count
of `-1`s satisfies `N ≤ m - 1`. -/
lemma type2_neg_card_lt_m {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (P N : ℕ)
    (hN_def : N = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card)
    (hP_def : P = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card)
    (hP_pos : 0 < P) (_hN_ge3 : 3 ≤ N)
    {zMin zMax : ℕ} (hzMin_lt : zMin < 2 * m - 1) (hzMax_lt : zMax < 2 * m - 1)
    (hz_le : zMin ≤ zMax)
    (hzMin0 : d ⟨zMin, by omega⟩ = 0) (hzMax0 : d ⟨zMax, by omega⟩ = 0)
    (hzMin_min : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ ≠ 0)
    (hzMax_max : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ ≠ 0)
    (hno_pos_mid : ∀ j : Fin (2 * m - 1),
      zMin < j.val → j.val < zMax → d ⟨j.val, by omega⟩ ≠ 1) :
    N ≤ m - 1 := by
  by_contra hge
  have hm_le_N : m ≤ N := by omega
  have hbd := ((isExtDiffRowMiD_iff_spec (by omega) d).mp hd).1
  by_cases hasNegL : ∃ j : Fin (2 * m - 1), j.val < zMin ∧ d ⟨j.val, by omega⟩ = -1 <;>
    by_cases hasNegR : ∃ j : Fin (2 * m - 1), zMax < j.val ∧ d ⟨j.val, by omega⟩ = -1
  · have hL_neg : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ = -1 := by
      obtain ⟨j₀, hj₀, hj₀v⟩ := hasNegL
      rcases mono_prefix_of_no_zero (by omega) hd hzMin_lt hzMin_min with h1 | hm1
      · exfalso; have := h1 j₀ hj₀; omega
      · exact hm1
    have hR_neg : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = -1 := by
      obtain ⟨j₀, hj₀, hj₀v⟩ := hasNegR
      rcases mono_suffix_of_no_zero (by omega) hd hzMax_lt hzMax_max with h1 | hm1
      · exfalso; have := h1 j₀ hj₀; omega
      · exact hm1
    obtain ⟨jp, hjp⟩ := Finset.card_pos.mp (by rwa [← hP_def] : 0 < _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjp
    by_cases h1 : jp.val < zMin
    · have := hL_neg jp h1; omega
    · by_cases h2 : zMax < jp.val
      · have := hR_neg jp h2; omega
      · by_cases h3 : jp.val = zMin
        · have heq : (⟨jp.val, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext h3
          rw [heq, hzMin0] at hjp; omega
        · by_cases h4 : jp.val = zMax
          · have heq : (⟨jp.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext h4
            rw [heq, hzMax0] at hjp; omega
          · exact hno_pos_mid jp (by omega) (by omega) hjp
  · have hL_neg : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ = -1 := by
      obtain ⟨j₀, hj₀, hj₀v⟩ := hasNegL
      rcases mono_prefix_of_no_zero (by omega) hd hzMin_lt hzMin_min with h1 | hm1
      · exfalso; have := h1 j₀ hj₀; omega
      · exact hm1
    have hzMin_pos : 0 < zMin := by obtain ⟨j₀, hj₀, _⟩ := hasNegL; omega
    have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1) ⊆
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          0 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = -1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hgt : ¬ zMax < x.val := fun hgt ↦ hasNegR ⟨x, hgt, hx⟩
      have hne : x.val ≠ zMax := fun hxz ↦ by
        have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext hxz
        rw [heq, hzMax0] at hx; omega
      exact ⟨Nat.zero_le _, by omega, hx⟩
    have hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        0 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = -1)).card := by
      have hc := Finset.card_le_card hsub; rw [← hN_def] at hc; omega
    have h0n1 : ∀ j : ℕ, 0 ≤ j → ∀ _ : j ≤ zMax - 1,
        d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = -1 := fun j _ hj2 ↦ by
      by_cases hj1 : j < zMin
      · right; exact hL_neg ⟨j, by omega⟩ hj1
      · by_cases heq : j = zMin
        · left; have hje : (⟨j, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext heq
          rw [hje, hzMin0]
        · have hb := abs_le.mp (hbd ⟨j, by omega⟩)
          have hnp := hno_pos_mid ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          dsimp only at hb hnp; omega
    have houter := (extDiff_rule3_outer_zero_neg (by omega) hd (a := 0) (b := zMax - 1)
      (Nat.zero_le _) (by omega) h0n1 hm_le).2 (by omega)
    have heq : (⟨zMax - 1 + 1, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    exact houter (heq ▸ hzMax0)
  · have hR_neg : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = -1 := by
      obtain ⟨j₀, hj₀, hj₀v⟩ := hasNegR
      rcases mono_suffix_of_no_zero (by omega) hd hzMax_lt hzMax_max with h1 | hm1
      · exfalso; have := h1 j₀ hj₀; omega
      · exact hm1
    have hzMax_lt2 : zMax < 2 * m - 2 := by
      obtain ⟨j₀, hj₀, _⟩ := hasNegR; have := j₀.isLt; omega
    have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1) ⊆
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          zMin + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = -1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hlt : ¬ x.val < zMin := fun hlt ↦ hasNegL ⟨x, hlt, hx⟩
      have hne : x.val ≠ zMin := fun hxz ↦ by
        have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext hxz
        rw [heq, hzMin0] at hx; omega
      exact ⟨by omega, by have := x.isLt; omega, hx⟩
    have hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        zMin + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = -1)).card := by
      have hc := Finset.card_le_card hsub; rw [← hN_def] at hc; omega
    have h0n1 : ∀ j : ℕ, zMin + 1 ≤ j → ∀ _ : j ≤ 2 * m - 2,
        d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = -1 := fun j hj1 hj2 ↦ by
      by_cases hgt : zMax < j
      · right; exact hR_neg ⟨j, by omega⟩ hgt
      · by_cases heq : j = zMax
        · left; have hje : (⟨j, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext heq
          rw [hje, hzMax0]
        · have hb := abs_le.mp (hbd ⟨j, by omega⟩)
          have hnp := hno_pos_mid ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          dsimp only at hb hnp; omega
    have houter := (extDiff_rule3_outer_zero_neg (by omega) hd (a := zMin + 1) (b := 2 * m - 2)
      (by omega) (by omega) h0n1 hm_le).1 (by omega)
    exact houter (by simpa using hzMin0)
  · have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1) ⊆
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          zMin + 1 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = -1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hlt : ¬ x.val < zMin := fun hlt ↦ hasNegL ⟨x, hlt, hx⟩
      have hgt : ¬ zMax < x.val := fun hgt ↦ hasNegR ⟨x, hgt, hx⟩
      have hne1 : x.val ≠ zMin := fun hxz ↦ by
        have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext hxz
        rw [heq, hzMin0] at hx; omega
      have hne2 : x.val ≠ zMax := fun hxz ↦ by
        have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext hxz
        rw [heq, hzMax0] at hx; omega
      exact ⟨by omega, by omega, hx⟩
    have hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        zMin + 1 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = -1)).card := by
      have hc := Finset.card_le_card hsub; rw [← hN_def] at hc; omega
    have hgap : zMin + 1 ≤ zMax - 1 := by
      by_contra hle
      have hemp : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          zMin + 1 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = -1) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          simp only [Finset.mem_filter] at hx; omega
      rw [hemp, Finset.card_empty] at hm_le
      omega
    have h0n1 : ∀ j : ℕ, zMin + 1 ≤ j → ∀ _ : j ≤ zMax - 1,
        d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = -1 := fun j hj1 hj2 ↦ by
      have hb := abs_le.mp (hbd ⟨j, by omega⟩)
      have hnp := hno_pos_mid ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      dsimp only at hb hnp; omega
    have houter := (extDiff_rule3_outer_zero_neg (by omega) hd (a := zMin + 1) (b := zMax - 1)
      hgap (by omega) h0n1 hm_le).1 (by omega)
    exact houter (by simpa using hzMin0)

end Papers.arxiv_2112_13912
