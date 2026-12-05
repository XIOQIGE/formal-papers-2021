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

public import Papers.arxiv_2112_13912.PathType1
public import Papers.arxiv_2112_13912.PathType2Bounds

import Mathlib.Tactic.Ring

/-!
# Classification of Maximum-Inner-Distance Hamiltonian Paths

Lean 4 formalization of the complete classification (Type 2 converse and both directions of
Theorem 3.6) of even-order maximum-inner-distance extended difference rows from Section 3.3 of
Omar Aceval Garcia, *On the Number of Maximum Inner Distance Latin Squares* (`arXiv:2112.13912v1`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `isExtDiffRowMiD_nonneg_classification`: Theorem 3.6 for `h ≥ 0`.
- `isExtDiffRowMiD_classification`: complete equivalence classification of `IsExtDiffRowMiD` into
  `±rowC`, Type 1, and Type 2 extended difference rows.

## Source correspondence

- Section 3.3 (`main.tex`, lines 703–778, Theorem 3.6
  `\label{classification of paths}`): `isExtDiffRowMiD_nonneg_classification`,
  `isExtDiffRowMiD_classification`.

## Formalization Notes

None in this classification module.
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Step 2: Mixed-Sign Case (`Type 2`) -/

section Type2Converse

private lemma type2_pos_ext {m hNat l : ℕ} (hm : 3 ≤ m) (hh1 : 1 ≤ hNat) (hh2 : hNat ≤ m - 2)
    (hl : l ≤ m - 1 - hNat) {d : Fin (2 * m) → ℤ}
    (hL : ∀ j : Fin (2 * m - 1), j.val < l → d ⟨j.val, by omega⟩ = 1)
    (hzMin0 : d ⟨l, by omega⟩ = 0)
    (h1 : ∀ j : Fin (2 * m - 1), l < j.val → j.val < 2 * l + 2 → d ⟨j.val, by omega⟩ = -1)
    (hmid : ∀ j : Fin (2 * m - 1), 2 * l + 2 ≤ j.val → j.val ≤ 2 * l + 2 * hNat - 2 →
      d ⟨j.val, by omega⟩ = 0 ∨ d ⟨j.val, by omega⟩ = -1)
    (hmid_zero : ∀ j : Fin (2 * m - 1), 2 * l + 2 ≤ j.val → j.val ≤ 2 * l + 2 * hNat - 2 →
      (d ⟨j.val, by omega⟩ = 0 ↔ (j.val - (2 * l + 2)) % 2 = 0))
    (h2 : ∀ j : Fin (2 * m - 1), 2 * l + 2 * hNat - 2 < j.val → j.val < m + hNat + l - 1 →
      d ⟨j.val, by omega⟩ = -1)
    (hzMax0 : d ⟨m + hNat + l - 1, by omega⟩ = 0)
    (hR : ∀ j : Fin (2 * m - 1), m + hNat + l - 1 < j.val → d ⟨j.val, by omega⟩ = 1)
    (hhNat : (hNat : ℤ) = d ⟨2 * m - 1, by omega⟩) :
    d = type2Pos m hNat l := by
  ext j
  by_cases hj : j.val < 2 * m - 1
  · rw [type2Pos_of_lt hj]
    have hdj : (⟨(⟨j.val, hj⟩ : Fin (2 * m - 1)).val, by omega⟩ : Fin (2 * m)) = j := Fin.ext rfl
    by_cases hj1 : j.val < l
    · have hval := hL ⟨j.val, hj⟩ hj1; rw [hdj] at hval; rw [hval]
      split_ifs; omega
    · by_cases hj2 : j.val = l
      · have hz0 : d j = 0 := (Fin.ext (by dsimp; omega) : j = ⟨l, by omega⟩) ▸ hzMin0
        rw [hz0]; split_ifs; omega
      · by_cases hj3 : j.val < 2 * l + 2
        · have hval := h1 ⟨j.val, hj⟩ (by dsimp; omega) hj3; rw [hdj] at hval; rw [hval]
          split_ifs; omega
        · by_cases hj4 : j.val < 2 * l + 2 * hNat
          · by_cases hj_last : j.val = 2 * l + 2 * hNat - 1
            · have hval := h2 ⟨j.val, hj⟩ (by dsimp; omega) (by dsimp; omega)
              rw [hdj] at hval; rw [hval]
              split_ifs <;> omega
            · have hm0 := hmid ⟨j.val, hj⟩ (by dsimp; omega) (by dsimp; omega)
              have hmz := hmid_zero ⟨j.val, hj⟩ (by dsimp; omega) (by dsimp; omega)
              rw [hdj] at hm0 hmz; dsimp only at hm0 hmz
              simp only [hj1, hj2, hj3, hj4, ↓reduceIte]
              have hpar : (j.val - (2 * l + 2)) % 2 = 0 ↔ j.val % 2 = 0 := by omega
              split_ifs with hev
              · exact hmz.mpr (hpar.mpr hev)
              · have hnz : d j ≠ 0 := fun h0 ↦ hev (hpar.mp (hmz.mp h0))
                omega
          · by_cases hj5 : j.val < m + hNat + l - 1
            · have hval := h2 ⟨j.val, hj⟩ (by dsimp; omega) hj5; rw [hdj] at hval; rw [hval]
              split_ifs; omega
            · by_cases hj6 : j.val = m + hNat + l - 1
              · have hz0 : d j = 0 :=
                  (Fin.ext (by dsimp; omega) : j = ⟨m + hNat + l - 1, by omega⟩) ▸ hzMax0
                rw [hz0]; split_ifs; omega
              · have hval := hR ⟨j.val, hj⟩ (by dsimp; omega); rw [hdj] at hval; rw [hval]
                split_ifs; omega
  · have hjeq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, type2Pos_last (by omega), hhNat]

private lemma type2_prefix_suffix_bounds {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d)
    (hbd : ∀ j : Fin (2 * m - 1), |d ⟨j.val, by omega⟩| ≤ 1)
    (P P_L P_R N_L N_R zMin z₁ z₂ zMax : ℕ)
    (hP_def : P = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card)
    (hPL_def : P_L = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      j.val < zMin ∧ d ⟨j.val, by omega⟩ = 1)).card)
    (hPR_def : P_R = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      zMax < j.val ∧ d ⟨j.val, by omega⟩ = 1)).card)
    (hNL_def : N_L = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      j.val < zMin ∧ d ⟨j.val, by omega⟩ = -1)).card)
    (hNR_def : N_R = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      zMax < j.val ∧ d ⟨j.val, by omega⟩ = -1)).card)
    (hzMin_lt : zMin < 2 * m - 1) (hz1_lt : z₁ < 2 * m - 1)
    (hz2_lt : z₂ < 2 * m - 1) (hzMax_lt : zMax < 2 * m - 1)
    (hzMin_lt_z1 : zMin < z₁) (hz2_lt_zMax : z₂ < zMax)
    (hzMin0 : d ⟨zMin, by omega⟩ = 0) (hz1_0 : d ⟨z₁, by omega⟩ = 0)
    (hz2_0 : d ⟨z₂, by omega⟩ = 0) (hzMax0 : d ⟨zMax, by omega⟩ = 0)
    (hzMin_min : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ ≠ 0)
    (hzMax_max : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ ≠ 0)
    (hno_pos_mid : ∀ j : Fin (2 * m - 1), zMin < j.val → j.val < zMax → d ⟨j.val, by omega⟩ ≠ 1)
    (hneg1 : ∀ j : ℕ, zMin < j → ∀ _ : j < z₁, d ⟨j, by omega⟩ = -1)
    (hneg2 : ∀ j : ℕ, z₂ < j → ∀ _ : j < zMax, d ⟨j, by omega⟩ = -1) :
    P ≤ P_L + P_R ∧ P_L + 1 ≤ z₁ - zMin - 1 ∧ P_R + 1 ≤ zMax - z₂ - 1 ∧
      (N_L = 0 → P_L = zMin ∧ ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ = 1) ∧
      (N_R = 0 → P_R = 2 * m - 2 - zMax ∧
        ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = 1) := by
  have hP_le : P ≤ P_L + P_R := by
    have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1) ⊆
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val < zMin ∧ d ⟨j.val, by omega⟩ = 1) ∪
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ zMax < j.val ∧ d ⟨j.val, by omega⟩ = 1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
      by_cases h1 : x.val < zMin
      · exact Or.inl ⟨h1, hx⟩
      · by_cases h2 : zMax < x.val
        · exact Or.inr ⟨h2, hx⟩
        · by_cases h3 : x.val = zMin
          · have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext h3
            rw [heq, hzMin0] at hx; omega
          · by_cases h4 : x.val = zMax
            · have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext h4
              rw [heq, hzMax0] at hx; omega
            · exact False.elim (hno_pos_mid x (by omega) (by omega) hx)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [← hP_def, ← hPL_def, ← hPR_def] at hc; exact hc
  have hL_bound : N_L = 0 → P_L + 1 ≤ z₁ - zMin - 1 ∧ P_L = zMin ∧
      ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ = 1 := by
    intro hNL0
    have hno_negL : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ ≠ -1 := by
      intro j hj hneg
      have hpos : 0 < N_L := by rw [hNL_def]; exact Finset.card_pos.mpr ⟨j, by simp [hj, hneg]⟩
      omega
    have hL_all1 : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ = 1 := fun j hj ↦ by
      have hb := abs_le.mp (hbd j)
      have hnz := hzMin_min j hj
      have hnn := hno_negL j hj
      omega
    have hPL_eq : P_L = zMin := by
      by_cases hz0' : zMin = 0
      · have hemp : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            j.val < zMin ∧ d ⟨j.val, by omega⟩ = 1) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun x hx ↦ by simp only [Finset.mem_filter] at hx; omega
        rw [hPL_def, hemp, Finset.card_empty, hz0']
      · have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            j.val < zMin ∧ d ⟨j.val, by omega⟩ = 1) =
            Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ 0 ≤ j.val ∧ j.val ≤ zMin - 1) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨Nat.zero_le _, by omega⟩, fun h ↦ ⟨by omega, hL_all1 x (by omega)⟩⟩
        rw [hPL_def, hflt, card_filter_Icc_fin (by omega) (by omega)]; omega
    have hr2 := extDiff_rule2_neg (by omega) hd (a := 0) (p := zMin) (q := z₁) (b := z₁)
      (Nat.zero_le _) hzMin_lt_z1 le_rfl hz1_lt
      (fun j _ hj2 ↦ hL_all1 ⟨j, by omega⟩ hj2) hzMin0 hneg1 hz1_0
      (fun j hj1 hj2 ↦ False.elim (by omega))
    exact ⟨by omega, hPL_eq, hL_all1⟩
  have hR_bound : N_R = 0 → P_R + 1 ≤ zMax - z₂ - 1 ∧ P_R = 2 * m - 2 - zMax ∧
      ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = 1 := by
    intro hNR0
    have hno_negR : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ ≠ -1 := by
      intro j hj hneg
      have hpos : 0 < N_R := by rw [hNR_def]; exact Finset.card_pos.mpr ⟨j, by simp [hj, hneg]⟩
      omega
    have hR_all1 : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = 1 := fun j hj ↦ by
      have hb := abs_le.mp (hbd j)
      have hnz := hzMax_max j hj
      have hnn := hno_negR j hj
      omega
    have hPR_eq : P_R = 2 * m - 2 - zMax := by
      by_cases hzm : 2 * m - 2 ≤ zMax
      · have hemp : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            zMax < j.val ∧ d ⟨j.val, by omega⟩ = 1) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun x hx ↦ by
            simp only [Finset.mem_filter] at hx; have := x.isLt; omega
        rw [hPR_def, hemp, Finset.card_empty]; omega
      · have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            zMax < j.val ∧ d ⟨j.val, by omega⟩ = 1) =
            Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              zMax + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := x.isLt
          exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun h ↦ ⟨by omega, hR_all1 x (by omega)⟩⟩
        rw [hPR_def, hflt, card_filter_Icc_fin (by omega) (by omega)]; omega
    have hr2 := extDiff_rule2_neg (by omega) hd (a := z₂) (p := z₂) (q := zMax) (b := 2 * m - 2)
      le_rfl hz2_lt_zMax (by omega) (by omega)
      (fun j hj1 hj2 ↦ False.elim (by omega)) hz2_0 hneg2 hzMax0
      (fun j hj1 hj2 ↦ hR_all1 ⟨j + 1, by omega⟩ (by dsimp; omega))
    exact ⟨by omega, hPR_eq, hR_all1⟩
  have h1_step : P_L + 1 ≤ z₁ - zMin - 1 := by
    by_cases hNL0 : N_L = 0
    · exact (hL_bound hNL0).1
    · have hexL : ∃ j : Fin (2 * m - 1), j.val < zMin ∧ d ⟨j.val, by omega⟩ = -1 := by
        have hpos : 0 < (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            j.val < zMin ∧ d ⟨j.val, by omega⟩ = -1)).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x, hx⟩
      have hL_allN1 : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ = -1 := by
        obtain ⟨j₀, hj₀, _⟩ := hexL
        rcases mono_prefix_of_no_zero (by omega) hd hzMin_lt hzMin_min with h1 | hm1
        · exfalso; have := h1 j₀ hj₀; omega
        · exact hm1
      have hPL0 : P_L = 0 := by
        rw [hPL_def, Finset.card_eq_zero]; refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have := hL_allN1 x hx.1; omega
      have hgap1 : zMin + 1 < z₁ := by
        by_contra hle
        have hr := extDiff_rule1 (by omega) hd ⟨zMin, by omega⟩
        have heq : (⟨zMin + 1, by omega⟩ : Fin (2 * m)) = ⟨z₁, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        dsimp only at hr; rw [hzMin0, heq, hz1_0] at hr; exact hr rfl
      omega
  have h2_step : P_R + 1 ≤ zMax - z₂ - 1 := by
    by_cases hNR0 : N_R = 0
    · exact (hR_bound hNR0).1
    · have hexR : ∃ j : Fin (2 * m - 1), zMax < j.val ∧ d ⟨j.val, by omega⟩ = -1 := by
        have hpos : 0 < (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            zMax < j.val ∧ d ⟨j.val, by omega⟩ = -1)).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x, hx⟩
      have hR_allN1 : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = -1 := by
        obtain ⟨j₀, hj₀, _⟩ := hexR
        rcases mono_suffix_of_no_zero (by omega) hd hzMax_lt hzMax_max with h1 | hm1
        · exfalso; have := h1 j₀ hj₀; omega
        · exact hm1
      have hPR0 : P_R = 0 := by
        rw [hPR_def, Finset.card_eq_zero]; refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have := hR_allN1 x hx.1; omega
      have hgap2 : z₂ + 1 < zMax := by
        by_contra hle
        have hr := extDiff_rule1 (by omega) hd ⟨z₂, by omega⟩
        have heq : (⟨z₂ + 1, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        dsimp only at hr; rw [hz2_0, heq, hzMax0] at hr; exact hr rfl
      omega
  exact ⟨hP_le, h1_step, h2_step,
    fun h ↦ ⟨(hL_bound h).2.1, (hL_bound h).2.2⟩,
    fun h ↦ ⟨(hR_bound h).2.1, (hR_bound h).2.2⟩⟩

private lemma type2_mid_interval_counts {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d)
    (hbd : ∀ j : Fin (2 * m - 1), |d ⟨j.val, by omega⟩| ≤ 1)
    (N Z N_L N_R N_M Z_M zMin z₁ z₂ zMax : ℕ)
    (hN_def : N = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card)
    (hZ_def : Z = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)).card)
    (hNL_def : N_L = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      j.val < zMin ∧ d ⟨j.val, by omega⟩ = -1)).card)
    (hNR_def : N_R = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      zMax < j.val ∧ d ⟨j.val, by omega⟩ = -1)).card)
    (hNM_def : N_M = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = -1)).card)
    (hZM_def : Z_M = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = 0)).card)
    (hzMin_lt : zMin < 2 * m - 1) (hz2_lt : z₂ < 2 * m - 1) (hzMax_lt : zMax < 2 * m - 1)
    (hzMin_lt_z1 : zMin < z₁) (hz1_le_z2 : z₁ ≤ z₂) (hz2_lt_zMax : z₂ < zMax)
    (hzMin0 : d ⟨zMin, by omega⟩ = 0) (hzMax0 : d ⟨zMax, by omega⟩ = 0)
    (hz_rng : ∀ j : Fin (2 * m - 1),
      d ⟨j.val, by omega⟩ = 0 → zMin ≤ j.val ∧ j.val ≤ zMax)
    (hz_mid_rng : ∀ j : Fin (2 * m - 1),
      zMin < j.val ∧ j.val < zMax ∧ d ⟨j.val, by omega⟩ = 0 → z₁ ≤ j.val ∧ j.val ≤ z₂)
    (hno_pos_mid : ∀ j : Fin (2 * m - 1), zMin < j.val → j.val < zMax → d ⟨j.val, by omega⟩ ≠ 1)
    (hneg1 : ∀ j : ℕ, zMin < j → ∀ _ : j < z₁, d ⟨j, by omega⟩ = -1)
    (hneg2 : ∀ j : ℕ, z₂ < j → ∀ _ : j < zMax, d ⟨j, by omega⟩ = -1) :
    N_L + (z₁ - zMin - 1) + N_M + (zMax - z₂ - 1) + N_R ≤ N ∧
      Z_M + 2 = Z ∧ Z_M + N_M = z₂ - z₁ + 1 ∧ 2 * Z_M ≤ z₂ - z₁ + 2 ∧
      ∀ j : Fin (2 * m - 1), z₁ ≤ j.val → j.val ≤ z₂ →
        d ⟨j.val, by omega⟩ = 0 ∨ d ⟨j.val, by omega⟩ = -1 := by
  have hN_ge : N_L + (z₁ - zMin - 1) + N_M + (zMax - z₂ - 1) + N_R ≤ N := by
    let SL := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val < zMin ∧ d ⟨j.val, by omega⟩ = -1)
    let S1 := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ zMin + 1 ≤ j.val ∧ j.val ≤ z₁ - 1)
    let SM := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = -1)
    let S2 := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ z₂ + 1 ≤ j.val ∧ j.val ≤ zMax - 1)
    let SR := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ zMax < j.val ∧ d ⟨j.val, by omega⟩ = -1)
    have hsub : SL ∪ S1 ∪ SM ∪ S2 ∪ SR ⊆
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, SL, S1, SM, S2,
        SR] at hx ⊢
      rcases hx with (((⟨_, h⟩ | ⟨h1, h2⟩) | ⟨_, _, h⟩) | ⟨h1, h2⟩) | ⟨_, h⟩
      · exact h
      · exact hneg1 x.val (by omega) (by omega)
      · exact h
      · exact hneg2 x.val (by omega) (by omega)
      · exact h
    have hd1 : Disjoint SL S1 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [SL, S1, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (SL ∪ S1) SM := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [SL, S1, SM, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd3 : Disjoint (SL ∪ S1 ∪ SM) S2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [SL, S1, SM, S2, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd4 : Disjoint (SL ∪ S1 ∪ SM ∪ S2) SR := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [SL, S1, SM, S2, SR, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
    have hc1 : S1.card = z₁ - zMin - 1 := by
      by_cases hgap1 : zMin + 1 ≤ z₁ - 1
      · dsimp only [S1]; rw [card_filter_Icc_fin hgap1 (by omega)]; omega
      · have hemp : S1 = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          simp only [S1, Finset.mem_filter] at hx; omega
        rw [hemp, Finset.card_empty]; omega
    have hc2 : S2.card = zMax - z₂ - 1 := by
      by_cases hgap2 : z₂ + 1 ≤ zMax - 1
      · dsimp only [S2]; rw [card_filter_Icc_fin hgap2 (by omega)]; omega
      · have hemp : S2 = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          simp only [S2, Finset.mem_filter] at hx; omega
        rw [hemp, Finset.card_empty]; omega
    rw [hc1, hc2, ← hNL_def, ← hNM_def, ← hNR_def, ← hN_def] at hc
    exact hc
  have hZM_eq : Z_M + 2 = Z := by
    have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0) =
        insert ⟨zMin, hzMin_lt⟩ (insert ⟨zMax, hzMax_lt⟩
          (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = 0))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · intro hx
        by_cases h1 : x.val = zMin
        · exact Or.inl h1
        · by_cases h2 : x.val = zMax
          · exact Or.inr (Or.inl h2)
          · have hrng := hz_rng x hx
            have hmr := hz_mid_rng x ⟨by omega, by omega, hx⟩
            exact Or.inr (Or.inr ⟨hmr.1, hmr.2, hx⟩)
      · rintro (h1 | h2 | ⟨_, _, hx⟩)
        · have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext h1
          rw [heq, hzMin0]
        · have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext h2
          rw [heq, hzMax0]
        · exact hx
    have hnot1 : (⟨zMax, hzMax_lt⟩ : Fin (2 * m - 1)) ∉ Finset.univ.filter
        (fun j : Fin (2 * m - 1) ↦ z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = 0) := by
      simp only [Finset.mem_filter]; omega
    have hnot2 : (⟨zMin, hzMin_lt⟩ : Fin (2 * m - 1)) ∉ insert (⟨zMax, hzMax_lt⟩ : Fin (2 * m - 1))
        (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = 0)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Fin.ext_iff]; omega
    have hc := congrArg Finset.card hflt
    rw [Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1,
      ← hZ_def, ← hZM_def] at hc
    omega
  have hmid_0n1 : ∀ j : Fin (2 * m - 1), z₁ ≤ j.val → j.val ≤ z₂ →
      d ⟨j.val, by omega⟩ = 0 ∨ d ⟨j.val, by omega⟩ = -1 := fun j hj1 hj2 ↦ by
    have hb := abs_le.mp (hbd j)
    have hnp := hno_pos_mid j (by omega) (by omega)
    omega
  have hmid_tot : Z_M + N_M = z₂ - z₁ + 1 := by
    have hsplit : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ z₁ ≤ j.val ∧ j.val ≤ z₂) =
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = 0) ∪
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = -1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hx1, hx2⟩
        rcases hmid_0n1 x hx1 hx2 with h0 | h1
        · exact Or.inl ⟨hx1, hx2, h0⟩
        · exact Or.inr ⟨hx1, hx2, h1⟩
      · rintro (⟨hx1, hx2, _⟩ | ⟨hx1, hx2, _⟩) <;> exact ⟨hx1, hx2⟩
    have hdj : Disjoint
        (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = 0))
        (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = -1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2; omega
    have hc := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdj, card_filter_Icc_fin hz1_le_z2 hz2_lt,
      ← hZM_def, ← hNM_def] at hc
    omega
  have hZM_no_adj := card_no_adj_le (P := fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)
    (a := z₁) (b := z₂) hz1_le_z2 hz2_lt fun j _ _ ⟨hz1, hz2⟩ ↦ by
      have hr := extDiff_rule1 (by omega) hd ⟨j, by omega⟩
      dsimp only at hr hz1 hz2; omega
  rw [← hZM_def] at hZM_no_adj
  exact ⟨hN_ge, hZM_eq, hmid_tot, by omega, hmid_0n1⟩

private lemma type2_of_pos_and_neg {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hh2 : 2 ≤ d ⟨2 * m - 1, by omega⟩)
    (hex_pos : ∃ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ = 1)
    (hex_neg : ∃ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ = -1) :
    IsType2PosExtDiff m d := by
  have hspec := (isExtDiffRowMiD_iff_spec (by omega) d).mp hd
  have hbd := hspec.1
  obtain ⟨_, hcard_eq⟩ := sum_card_init_three_vals (by omega) hbd
  obtain ⟨P, hP_def⟩ : ∃ P : ℕ,
      P = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card :=
    ⟨_, rfl⟩
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ,
      N = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card :=
    ⟨_, rfl⟩
  obtain ⟨Z, hZ_def⟩ : ∃ Z : ℕ,
      Z = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)).card :=
    ⟨_, rfl⟩
  have hcard_tot : P + N + Z = 2 * m - 1 := by rw [hP_def, hN_def, hZ_def]; exact hcard_eq
  obtain ⟨hNat, hhNat⟩ : ∃ hNat : ℕ, (hNat : ℤ) = d ⟨2 * m - 1, by omega⟩ :=
    ⟨Int.toNat (d ⟨2 * m - 1, by omega⟩), Int.toNat_of_nonneg (by omega)⟩
  have hP_pos : 0 < P := by
    rw [hP_def]; exact Finset.card_pos.mpr ⟨hex_pos.choose, by simp [hex_pos.choose_spec]⟩
  have hN_eq_sum : N = P + hNat :=
    type2_sum_balance hm hd hh2 P N Z hNat hP_def hN_def hZ_def hcard_tot hhNat hex_pos hex_neg
  obtain ⟨z0, hz0⟩ := exists_zero_of_pos_and_neg (by omega) hd hex_pos hex_neg
  have hzeros_ne : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      d ⟨j.val, by omega⟩ = 0)).Nonempty := ⟨z0, by simp [hz0]⟩
  obtain ⟨zMinFin, zMaxFin, hzMin_le_max, hzMin0, hzMax0, hzMin_min, hzMax_max, hz_rng⟩ :=
    exists_min_max_pred hzeros_ne
  obtain ⟨zMin, hzMin_lt⟩ := zMinFin
  obtain ⟨zMax, hzMax_lt⟩ := zMaxFin
  dsimp only at hzMin_le_max hzMin0 hzMax0 hz_rng
  have hno_pos_mid := type2_no_pos_between_zeros hm hd P N hP_def hN_def (by omega)
    hzMin_lt hzMax_lt hzMin0 hzMax0 hzMin_min hzMax_max
  have hN_le : N ≤ m - 1 := type2_neg_card_lt_m hm hd P N hN_def hP_def hP_pos (by omega)
    hzMin_lt hzMax_lt hzMin_le_max hzMin0 hzMax0 hzMin_min hzMax_max hno_pos_mid
  have hZ_ge : hNat + 1 ≤ Z := by omega
  have hz_mid_ne : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      zMin < j.val ∧ j.val < zMax ∧ d ⟨j.val, by omega⟩ = 0)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0) ⊆
        {⟨zMin, hzMin_lt⟩, ⟨zMax, hzMax_lt⟩} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff] at hx ⊢
      have hrng := hz_rng x hx
      by_cases h1 : x.val = zMin
      · exact Or.inl h1
      · by_cases h2 : x.val = zMax
        · exact Or.inr h2
        · exfalso
          have hx_mem : x ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              zMin < j.val ∧ j.val < zMax ∧ d ⟨j.val, by omega⟩ = 0) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, by omega, hx⟩
          rw [hemp] at hx_mem; exact Finset.notMem_empty _ hx_mem
    have hc := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [← hZ_def] at hc; omega
  obtain ⟨z1Fin, z2Fin, hz1_le_z2, hz1_prop, hz2_prop, hz1_min, hz2_max, hz_mid_rng⟩ :=
    exists_min_max_pred hz_mid_ne
  obtain ⟨z₁, hz1_lt⟩ := z1Fin
  obtain ⟨z₂, hz2_lt⟩ := z2Fin
  dsimp only at hz1_le_z2 hz1_prop hz2_prop hz1_min hz2_max hz_mid_rng
  have hzMin_lt_z1 : zMin < z₁ := hz1_prop.1
  have hz2_lt_zMax : z₂ < zMax := hz2_prop.2.1
  have hz1_0 : d ⟨z₁, by omega⟩ = 0 := hz1_prop.2.2
  have hz2_0 : d ⟨z₂, by omega⟩ = 0 := hz2_prop.2.2
  have hneg1 : ∀ (j : ℕ), zMin < j → ∀ _ : j < z₁, d ⟨j, by omega⟩ = -1 := by
    intro j hj1 hj2
    have hnz : d ⟨j, by omega⟩ ≠ 0 :=
      fun h0 ↦ hz1_min ⟨j, by omega⟩ (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega, h0⟩
    have hb := abs_le.mp (hbd ⟨j, by omega⟩)
    have hnp := hno_pos_mid ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    dsimp only at hb hnp; omega
  have hneg2 : ∀ (j : ℕ), z₂ < j → ∀ _ : j < zMax, d ⟨j, by omega⟩ = -1 := by
    intro j hj1 hj2
    have hnz : d ⟨j, by omega⟩ ≠ 0 :=
      fun h0 ↦ hz2_max ⟨j, by omega⟩ (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega, h0⟩
    have hb := abs_le.mp (hbd ⟨j, by omega⟩)
    have hnp := hno_pos_mid ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    dsimp only at hb hnp; omega
  obtain ⟨N_L, hNL_def⟩ : ∃ N_L : ℕ, N_L = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      j.val < zMin ∧ d ⟨j.val, by omega⟩ = -1)).card := ⟨_, rfl⟩
  obtain ⟨N_R, hNR_def⟩ : ∃ N_R : ℕ, N_R = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      zMax < j.val ∧ d ⟨j.val, by omega⟩ = -1)).card := ⟨_, rfl⟩
  obtain ⟨N_M, hNM_def⟩ : ∃ N_M : ℕ, N_M = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = -1)).card := ⟨_, rfl⟩
  obtain ⟨P_L, hPL_def⟩ : ∃ P_L : ℕ, P_L = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      j.val < zMin ∧ d ⟨j.val, by omega⟩ = 1)).card := ⟨_, rfl⟩
  obtain ⟨P_R, hPR_def⟩ : ∃ P_R : ℕ, P_R = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      zMax < j.val ∧ d ⟨j.val, by omega⟩ = 1)).card := ⟨_, rfl⟩
  obtain ⟨Z_M, hZM_def⟩ : ∃ Z_M : ℕ, Z_M = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = 0)).card := ⟨_, rfl⟩
  obtain ⟨hP_le, h1_step, h2_step, hL_bnd, hR_bnd⟩ :=
    type2_prefix_suffix_bounds hm hd hbd P P_L P_R N_L N_R zMin z₁ z₂ zMax
      hP_def hPL_def hPR_def hNL_def hNR_def hzMin_lt hz1_lt hz2_lt hzMax_lt
      hzMin_lt_z1 hz2_lt_zMax hzMin0 hz1_0 hz2_0 hzMax0 hzMin_min hzMax_max
      hno_pos_mid hneg1 hneg2
  obtain ⟨hN_ge, hZM_eq, hmid_tot, hZM_no_adj, hmid_0n1⟩ :=
    type2_mid_interval_counts hm hd hbd N Z N_L N_R N_M Z_M zMin z₁ z₂ zMax
      hN_def hZ_def hNL_def hNR_def hNM_def hZM_def hzMin_lt hz2_lt hzMax_lt
      hzMin_lt_z1 hz1_le_z2 hz2_lt_zMax hzMin0 hzMax0 hz_rng hz_mid_rng hno_pos_mid hneg1 hneg2
  have hNL0 : N_L = 0 := by omega
  have hNR0 : N_R = 0 := by omega
  obtain ⟨hPL_eq, hL_fin⟩ := hL_bnd hNL0
  obtain ⟨hPR_eq, hR_fin⟩ := hR_bnd hNR0
  have hh_hi : hNat ≤ m - 2 := by omega
  have hzMin_le_l : zMin ≤ m - 1 - hNat := by omega
  have hz1_eq : z₁ = 2 * zMin + 2 := by omega
  have hz2_eq : z₂ = 2 * zMin + 2 * hNat - 2 := by omega
  have hzMax_eq : zMax = m + hNat + zMin - 1 := by omega
  have hZ_mid_card : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      (2 * zMin + 2) ≤ j.val ∧ j.val ≤ (2 * zMin + 2) + 2 * (hNat - 2) ∧
        d ⟨j.val, by omega⟩ = 0)).card = (hNat - 2) + 1 := by
    have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          (2 * zMin + 2) ≤ j.val ∧ j.val ≤ (2 * zMin + 2) + 2 * (hNat - 2) ∧
            d ⟨j.val, by omega⟩ = 0) =
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          z₁ ≤ j.val ∧ j.val ≤ z₂ ∧ d ⟨j.val, by omega⟩ = 0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz1_eq, hz2_eq]
      constructor <;> intro h <;> exact ⟨by omega, by omega, h.2.2⟩
    rw [hflt, ← hZM_def]; omega
  have hmem := mem_Icc_iff_even_of_no_adj
    (P := fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)
    (a := 2 * zMin + 2) (t := hNat - 2) (by omega)
    (fun j _ _ ⟨hz1, hz2⟩ ↦ by
      have hr := extDiff_rule1 (by omega) hd ⟨j, by omega⟩
      dsimp only at hr hz1 hz2; omega) hZ_mid_card
  rw [isType2PosExtDiff_iff]
  refine ⟨hNat, zMin, by omega, hh_hi, hzMin_le_l, ?_⟩
  have hzMax_fin : (⟨m + hNat + zMin - 1, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  exact type2_pos_ext hm (by omega) hh_hi hzMin_le_l hL_fin hzMin0
    (fun j hj1 hj2 ↦ hneg1 j.val hj1 (by omega))
    (fun j hj1 hj2 ↦ hmid_0n1 j (by omega) (by omega))
    (fun j hj1 hj2 ↦ hmem j (by omega) (by omega))
    (fun j hj1 hj2 ↦ hneg2 j.val (by omega) (by omega))
    (hzMax_fin ▸ hzMax0)
    (fun j hj ↦ hR_fin j (by omega)) hhNat

end Type2Converse

/-! ### Theorem 3.6: Complete Classification of Even-Order MiD Extended Difference Rows -/

section Theorem3_6

/-- Theorem 3.6 (nonnegative tail `h ≥ 0`): every even-order `IsExtDiffRowMiD` (`m ≥ 2`) with
`0 ≤ d (2 * m - 1)` is either `±rowC (2 * m)` (`h = 0`), Type 1 (`IsType1PosExtDiff m d`), or
Type 2 (`IsType2PosExtDiff m d`). -/
theorem isExtDiffRowMiD_nonneg_classification {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hh : 0 ≤ d ⟨2 * m - 1, by omega⟩) :
    (d ⟨2 * m - 1, by omega⟩ = 0 ∧ (d = rowC (2 * m) ∨ d = extDiffNeg (rowC (2 * m)))) ∨
    (0 < d ⟨2 * m - 1, by omega⟩ ∧ (IsType1PosExtDiff m d ∨ IsType2PosExtDiff m d)) := by
  by_cases hz : d ⟨2 * m - 1, by omega⟩ = 0
  · exact Or.inl ⟨hz, isExtDiffRowMiD_eq_rowC_of_tail_zero hm hd hz⟩
  · right
    refine ⟨by omega, ?_⟩
    by_cases h1 : d ⟨2 * m - 1, by omega⟩ = 1
    · exact type1_or_type2_of_tail_one hm hd h1
    · have hh2 : 2 ≤ d ⟨2 * m - 1, by omega⟩ := by omega
      have hspec := (isExtDiffRowMiD_iff_spec (by omega) d).mp hd
      have hh_hi := hspec.2.1.2
      have hm3 : 3 ≤ m := by omega
      by_cases hex_pos : ∃ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ = 1
      · by_cases hex_neg : ∃ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ = -1
        · exact Or.inr (type2_of_pos_and_neg hm3 hd hh2 hex_pos hex_neg)
        · push Not at hex_neg
          exact Or.inl ((isType1PosExtDiff_iff).mpr (Or.inr (type1_of_no_neg hm3 hd hh2 hex_neg)))
      · push Not at hex_pos
        exact Or.inl ((isType1PosExtDiff_iff).mpr (Or.inl (type1_of_no_pos hm3 hd hh2 hex_pos)))

/-- Complete equivalence classification (Theorem 3.6, positive and negative tails): an even-order
vector `d : Fin (2 * m) → ℤ` (`m ≥ 2`) satisfies `IsExtDiffRowMiD d` if and only if it is
`rowC (2 * m)`, `extDiffNeg (rowC (2 * m))`, a Type 1 row (`IsType1ExtDiff m d`), or a Type 2 row
(`IsType2ExtDiff m d`). -/
theorem isExtDiffRowMiD_classification {m : ℕ} (hm : 2 ≤ m) (d : Fin (2 * m) → ℤ) :
    IsExtDiffRowMiD d ↔
      d = rowC (2 * m) ∨ d = extDiffNeg (rowC (2 * m)) ∨
        IsType1ExtDiff m d ∨ IsType2ExtDiff m d := by
  constructor
  · intro hd
    by_cases hh : 0 ≤ d ⟨2 * m - 1, by omega⟩
    · rcases isExtDiffRowMiD_nonneg_classification hm hd hh with
        ⟨_, h | h⟩ | ⟨_, h | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (isType1ExtDiff_iff.mpr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (isType2ExtDiff_iff.mpr (Or.inl h))))
    · have hd_neg := isExtDiffRowMiD_extDiffNeg (by omega) hd
      have hh_neg : 0 ≤ extDiffNeg d ⟨2 * m - 1, by omega⟩ := by
        simp only [extDiffNeg_apply]; omega
      rcases isExtDiffRowMiD_nonneg_classification hm hd_neg hh_neg with
        ⟨hz_neg, _⟩ | ⟨_, h | h⟩
      · simp only [extDiffNeg_apply] at hz_neg; omega
      · exact Or.inr (Or.inr (Or.inl (isType1ExtDiff_iff.mpr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (isType2ExtDiff_iff.mpr (Or.inr h))))
  · rintro (rfl | rfl | h | h)
    · exact isExtDiffRowMiD_rowC hm
    · exact isExtDiffRowMiD_extDiffNeg (by omega) (isExtDiffRowMiD_rowC hm)
    · exact isExtDiffRowMiD_of_isType1ExtDiff hm h
    · exact isExtDiffRowMiD_of_isType2ExtDiff hm h

end Theorem3_6

end Papers.arxiv_2112_13912
