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

public import Papers.arxiv_2112_13912.Neighbors

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Neighbor Classification and Determination Theorem (Lemmas 3.11, 3.13, Theorem 3.14)

Lean 4 formalization of the exact neighbor classifications for Type 1, Row A, Row C, and Type 2
extended difference rows (Lemmas 3.11 and 3.13) and the determination theorem (Theorem 3.14) from
Section 3.4 of Omar Aceval Garcia, *On the Number of Maximum Inner Distance Latin Squares*
(`arXiv:2112.13912v1`), proved under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- **Lemma 3.11**: `areNeighbors_type1Pos_iff`, `isDetermined_type1Pos_ne`,
  `isDetermined_type1_ne`.
- **Lemma 3.13**: `areNeighbors_rowA_iff`, `isDetermined_rowA_ne`,
  `lemma_rowA_neighbors_n6_counterexample`, `areNeighbors_rowC_iff`, `isDetermined_rowC_ne`,
  `not_areNeighbors_type2Pos_neg`, `type2_neighbors_lead_sub_abs_le_one`,
  `isDetermined_type2Pos_ne`.
- **Theorem 3.14**: `isDetermined_of_areNeighbors_ne`,
  `exists_minimal_determined_of_areNeighbors_ne`, `isRowProduct_iff_exists_adj_extDiffRow_eq`.

## Source correspondence

- Section 3.4 (`main.tex`, lines 880–990):
  - Lemma 3.11 (`\label{type 1 neighbors}`, lines 880–887)
  - Lemma 3.13 (`\label{type 2 neighbors, Rows A and C}`, lines 953–981)
  - Theorem 3.14 (`\label{determined theorem}`, lines 983–990)

## Formalization Notes

- Lemma 3.13(1) (`\label{type 2 neighbors, Rows A and C}`, `main.tex:955` and `main.tex:922`,
  `arXiv:2112.13912v1`) asserts that for all even `n ≥ 6`, Row A has five neighbors including
  three Type 2 rows (two with `h = 2 - n / 2` and one with `m = 1`, `h = 3 - n / 2`). At
  `n = 6` (`m = 3`), `3 - n / 2 = 0` so there is no Type 2 row with `h = 0`, and Row A has
  exactly `4` neighbors; formalized in `lemma_rowA_neighbors_n6_counterexample` and repaired by
  guarding the third Type 2 neighbor with `4 ≤ m` (`8 ≤ n`) in `areNeighbors_rowA_iff`.
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Telescoping Helper for Explicit Neighbor Witnesses -/

section WitnessHelper

private lemma sum_filter_telescoping {m : ℕ} (δ f : Fin (2 * m) → ℤ)
    (hstep : ∀ j : Fin (2 * m - 1),
      δ ⟨j.val + 1, by omega⟩ - δ ⟨j.val, by omega⟩ = f ⟨j.val, by omega⟩)
    {j₁ j₂ : Fin (2 * m)} (hle : j₁.val ≤ j₂.val) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val), f j =
      δ j₂ - δ j₁ := by
  rcases j₂ with ⟨k, hk⟩
  induction k with
  | zero =>
    have hj10 : j₁ = ⟨0, hk⟩ := Fin.ext (by dsimp at hle ⊢; omega)
    subst hj10; dsimp only
    rw [Finset.filter_eq_empty_iff.mpr (fun x _ ↦ by omega), Finset.sum_empty, sub_self]
  | succ t ih =>
    dsimp only at hle
    by_cases hjt : j₁.val = t + 1
    · have hj1eq : j₁ = ⟨t + 1, hk⟩ := Fin.ext hjt
      subst hj1eq; dsimp only
      rw [Finset.filter_eq_empty_iff.mpr (fun x _ ↦ by omega), Finset.sum_empty, sub_self]
    · have iht := ih (by omega) (by omega : j₁.val ≤ t)
      have hflt : Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < t + 1) =
          insert ⟨t, by omega⟩
            (Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < t)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hflt, Finset.sum_insert (by simp)]
      have hst := hstep ⟨t, by omega⟩; dsimp only at hst iht ⊢; omega

private lemma neighbors_determined_of_witness {m : ℕ} (hm : 3 ≤ m)
    {d₁ d₂ : Fin (2 * m) → ℤ} (hd₁ : IsExtDiffRowMiD d₁) (hd₂ : IsExtDiffRowMiD d₂)
    (δ : Fin (2 * m) → ℤ) (hbd : ∀ j, |δ j| ≤ 1)
    (hstep : ∀ j : Fin (2 * m - 1),
      δ ⟨j.val + 1, by omega⟩ - δ ⟨j.val, by omega⟩ =
        d₂ ⟨j.val, by omega⟩ - d₁ ⟨j.val, by omega⟩)
    {j₁ j₂ : Fin (2 * m)} (hlt : j₁.val < j₂.val) (hdiff : |δ j₂ - δ j₁| = 2) :
    AreNeighbors d₁ d₂ ∧ IsDetermined d₁ d₂ := by
  have hadj : AreNeighbors d₁ d₂ :=
    (areNeighbors_iff_exists_vertExt hm hd₁ hd₂).mpr ⟨δ, hbd, hstep⟩
  refine ⟨hadj, hadj, j₁, j₂, hlt, ?_⟩
  rw [sum_filter_telescoping δ (fun j ↦ d₂ j - d₁ j) hstep hlt.le, hdiff]

private lemma extDiffRev_extDiffNeg {n : ℕ} (d : Fin n → ℤ) :
    extDiffRev (extDiffNeg d) = extDiffNeg (extDiffRev d) := by
  ext j
  by_cases hj : j.val < n - 1
  · rw [extDiffRev_of_lt _ _ hj, extDiffNeg_apply, extDiffNeg_apply, extDiffRev_of_lt _ _ hj]
  · have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, extDiffRev_last hn, extDiffNeg_apply, extDiffNeg_apply, extDiffRev_last hn]

private lemma sum_filter_Icc_pair {n a : ℕ} (ha : a + 1 < n) (f : Fin n → ℤ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ a ≤ x.val ∧ x.val ≤ a + 1), f x =
      f ⟨a, by omega⟩ + f ⟨a + 1, ha⟩ := by
  have hflt : Finset.univ.filter (fun x : Fin n ↦ a ≤ x.val ∧ x.val ≤ a + 1) =
      {⟨a, by omega⟩, ⟨a + 1, ha⟩} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hflt, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]

end WitnessHelper

section Type2Helpers

private lemma type2Pos_of_lt_lead {m h l k : ℕ} (hk : k < 2 * m - 1) (hkl : k < l) :
    type2Pos m h l ⟨k, by omega⟩ = 1 := by
  rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs; omega

private lemma type2Pos_lead {m h l : ℕ} (hl : l < 2 * m - 1) :
    type2Pos m h l ⟨l, by omega⟩ = 0 := by
  rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega

private lemma type2Pos_lead_succ {m h l : ℕ} (hl : l + 1 < 2 * m - 1) :
    type2Pos m h l ⟨l + 1, by omega⟩ = -1 := by
  rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega

end Type2Helpers

/-! ### Lemma 3.11: Neighbors of Type 1 Extended Difference Rows -/

section Lemma3_11

private lemma type1Pos_outer_ones {m h : ℕ} (hm : 3 ≤ m) (hh1 : 1 ≤ h) (hh2 : h ≤ m - 1) :
    type1Pos m h ⟨0, by omega⟩ = 1 ∧ type1Pos m h ⟨1, by omega⟩ = 1 ∧
    type1Pos m h ⟨2 * m - 3, by omega⟩ = 1 ∧ type1Pos m h ⟨2 * m - 2, by omega⟩ = 1 := by
  simp only [type1Pos_apply, show 0 < 2 * m - 1 by omega, show 1 < 2 * m - 1 by omega,
    show 2 * m - 3 < 2 * m - 1 by omega, show 2 * m - 2 < 2 * m - 1 by omega, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

private lemma type1Pos_val_zero_or_one {m h k : ℕ} (hk : k < 2 * m - 1) :
    type1Pos m h ⟨k, by omega⟩ = 0 ∨ type1Pos m h ⟨k, by omega⟩ = 1 := by
  rw [type1Pos_of_lt (by dsimp; omega)]; split_ifs <;> simp

private lemma type1Pos_eq_one_of_out {m h k : ℕ} (hk : k < 2 * m - 1)
    (hout : k < m + 1 - h ∨ m + h - 1 ≤ k) :
    type1Pos m h ⟨k, by omega⟩ = 1 := by
  rw [type1Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega

private lemma type1Pos_eq_zero_of_even {m h k : ℕ} (hk : k < 2 * m - 1)
    (hlo : m + 1 - h ≤ k) (hhi : k < m + h - 1) (hev : (k - (m + 1 - h)) % 2 = 0) :
    type1Pos m h ⟨k, by omega⟩ = 0 := by
  rw [type1Pos_of_lt (by dsimp; omega)]; simp only; split_ifs with c
  · rfl
  · exact False.elim (c ⟨hlo, hhi, hev⟩)

private lemma type1Pos_eq_one_of_odd {m h k : ℕ} (hk : k < 2 * m - 1)
    (hodd : (k - (m + 1 - h)) % 2 ≠ 0) :
    type1Pos m h ⟨k, by omega⟩ = 1 := by
  rw [type1Pos_of_lt (by dsimp; omega)]; simp only; split_ifs with c
  · exact False.elim (hodd c.2.2)
  · rfl

private lemma type1Pos_add_two_neighbors {m h : ℕ} (hm : 3 ≤ m) (hh1 : 1 ≤ h)
    (hh2 : h + 2 ≤ m - 1) (hpar : h % 2 = if 2 ∣ m then 1 else 0) :
    AreNeighbors (type1Pos m h) (type1Pos m (h + 2)) ∧
      IsDetermined (type1Pos m h) (type1Pos m (h + 2)) := by
  have hd₁ : IsExtDiffRowMiD (type1Pos m h) :=
    isExtDiffRowMiD_type1Pos (by omega) hh1 (by omega) hpar
  have hd₂ : IsExtDiffRowMiD (type1Pos m (h + 2)) :=
    isExtDiffRowMiD_type1Pos (by omega) (by omega) hh2 (by omega)
  let δ : Fin (2 * m) → ℤ :=
    fun j ↦ if j.val ≤ m - 1 - h then 1 else if j.val < m + h then 0 else -1
  refine neighbors_determined_of_witness hm hd₁ hd₂ δ
    (fun j ↦ by dsimp [δ]; split_ifs <;> norm_num) (fun j ↦ ?_)
    (j₁ := ⟨m - 1 - h, by omega⟩) (j₂ := ⟨m + h, by omega⟩) (by dsimp; omega)
    (by dsimp [δ]; simp only [le_refl, show ¬ (m + h ≤ m - 1 - h) by omega,
      show ¬ (m + h < m + h) by omega, ↓reduceIte]; norm_num)
  rcases j with ⟨k, hk⟩
  have hk_lt : k < 2 * m := by omega
  change δ ⟨k + 1, by omega⟩ - δ ⟨k, hk_lt⟩ =
    type1Pos m (h + 2) ⟨k, hk_lt⟩ - type1Pos m h ⟨k, hk_lt⟩
  have hm_lo : m + 1 - (h + 2) = m - 1 - h := by omega
  by_cases h1 : k < m - 1 - h
  · rw [type1Pos_eq_one_of_out hk (Or.inl (by omega)),
      type1Pos_eq_one_of_out hk (Or.inl (by omega))]
    dsimp [δ]; split_ifs <;> omega
  · by_cases h2 : k = m - 1 - h
    · rw [type1Pos_eq_zero_of_even hk (by omega) (by omega) (by rw [hm_lo, h2, Nat.sub_self]),
        type1Pos_eq_one_of_out hk (Or.inl (by omega))]
      dsimp [δ]; split_ifs <;> omega
    · by_cases h3 : k = m - h
      · have hodd : (k - (m + 1 - (h + 2))) % 2 ≠ 0 := by
          rw [hm_lo, h3, show m - h - (m - 1 - h) = 1 by omega]; decide
        rw [type1Pos_eq_one_of_odd hk hodd, type1Pos_eq_one_of_out hk (Or.inl (by omega))]
        dsimp [δ]; split_ifs <;> omega
      · by_cases h4 : k < m + h - 1
        · have heq : type1Pos m (h + 2) ⟨k, hk_lt⟩ = type1Pos m h ⟨k, hk_lt⟩ := by
            rw [type1Pos_of_lt hk, type1Pos_of_lt hk]; simp only
            have hmod : (k - (m + 1 - (h + 2))) % 2 = (k - (m + 1 - h)) % 2 := by
              rw [hm_lo, show k - (m - 1 - h) = (k - (m + 1 - h)) + 2 by omega, Nat.add_mod_right]
            have hiff : (m + 1 - (h + 2) ≤ k ∧ k < m + (h + 2) - 1 ∧
                (k - (m + 1 - (h + 2))) % 2 = 0) ↔
                (m + 1 - h ≤ k ∧ k < m + h - 1 ∧ (k - (m + 1 - h)) % 2 = 0) := by
              rw [hmod]; omega
            simp only [hiff]
          rw [heq, sub_self]; dsimp [δ]; split_ifs <;> omega
        · by_cases h5 : k = m + h - 1
          · have hev : (k - (m + 1 - (h + 2))) % 2 = 0 := by
              rw [hm_lo, h5, show m + h - 1 - (m - 1 - h) = 2 * h by omega]; omega
            rw [type1Pos_eq_zero_of_even hk (by omega) (by omega) hev,
              type1Pos_eq_one_of_out hk (Or.inr (by omega))]
            dsimp [δ]; split_ifs <;> omega
          · have hc2 : type1Pos m (h + 2) ⟨k, hk_lt⟩ = 1 := by
              by_cases h6 : k = m + h
              · exact type1Pos_eq_one_of_odd hk
                  (by rw [hm_lo, h6, show m + h - (m - 1 - h) = 2 * h + 1 by omega]; omega)
              · exact type1Pos_eq_one_of_out hk (Or.inr (by omega))
            rw [hc2, type1Pos_eq_one_of_out hk (Or.inr (by omega))]
            dsimp [δ]; split_ifs <;> omega

private lemma type1Pos_max_rowA_neighbors {m : ℕ} (hm : 3 ≤ m) :
    AreNeighbors (type1Pos m (m - 1)) (rowA (2 * m)) ∧
      IsDetermined (type1Pos m (m - 1)) (rowA (2 * m)) := by
  have hpar : (m - 1) % 2 = if 2 ∣ m then 1 else 0 := by
    split_ifs with h2m
    · obtain ⟨t, rfl⟩ := h2m; omega
    · omega
  have hd₁ : IsExtDiffRowMiD (type1Pos m (m - 1)) :=
    isExtDiffRowMiD_type1Pos (by omega) (by omega) le_rfl hpar
  let δ : Fin (2 * m) → ℤ :=
    fun j ↦ if j.val = 0 then 1 else if j.val < 2 * m - 1 then 0 else -1
  refine neighbors_determined_of_witness hm hd₁ (isExtDiffRowMiD_rowA (by omega)) δ
    (fun j ↦ by dsimp [δ]; split_ifs <;> norm_num) (fun j ↦ ?_)
    (j₁ := ⟨0, by omega⟩) (j₂ := ⟨2 * m - 1, by omega⟩) (by dsimp; omega)
    (by
      dsimp [δ]; simp only [show 2 * m - 1 ≠ 0 by omega, lt_self_iff_false, ↓reduceIte]
      norm_num)
  rcases j with ⟨k, hk⟩
  have hk_lt : k < 2 * m := by omega
  change δ ⟨k + 1, by omega⟩ - δ ⟨k, hk_lt⟩ =
    rowA (2 * m) ⟨k, hk_lt⟩ - type1Pos m (m - 1) ⟨k, hk_lt⟩
  by_cases h0 : k = 0
  · subst h0; rw [rowA_apply, type1Pos_eq_one_of_out hk (Or.inl (by omega))]
    dsimp [δ]; simp only [hk, ↓reduceIte]; split_ifs <;> omega
  · by_cases h1 : k = 1
    · subst h1; rw [rowA_apply, type1Pos_eq_one_of_out hk (Or.inl (by omega))]
      dsimp [δ]; simp only [hk, ↓reduceIte]; split_ifs <;> omega
    · by_cases htop : k = 2 * m - 2
      · subst htop; rw [rowA_apply, type1Pos_eq_one_of_out hk (Or.inr (by omega))]
        dsimp [δ]; simp only [hk, ↓reduceIte, show (2 * m - 2) % 2 = 0 by omega]
        split_ifs <;> omega
      · have heq : rowA (2 * m) ⟨k, hk_lt⟩ = type1Pos m (m - 1) ⟨k, hk_lt⟩ := by
          rw [rowA_apply, type1Pos_of_lt hk]; simp only [hk, ↓reduceIte]
          have hiff : (m + 1 - (m - 1) ≤ k ∧ k < m + (m - 1) - 1 ∧
              (k - (m + 1 - (m - 1))) % 2 = 0) ↔ k % 2 = 0 := by
            rw [show m + 1 - (m - 1) = 2 by omega, show m + (m - 1) - 1 = 2 * m - 2 by omega]
            omega
          simp only [hiff]
        rw [heq, sub_self]; dsimp [δ]; split_ifs <;> omega

/-- Lemma 3.11: exact characterization of all neighbors of a positive-tail Type 1 extended
difference row `type1Pos m h` (`m ≥ 3`, `1 ≤ h ≤ m - 1`). -/
theorem areNeighbors_type1Pos_iff {m h : ℕ} (hm : 3 ≤ m) (hh1 : 1 ≤ h) (hh2 : h ≤ m - 1)
    (hpar : h % 2 = if 2 ∣ m then 1 else 0) (d' : Fin (2 * m) → ℤ) :
    AreNeighbors (type1Pos m h) d' ↔
      (∃ h' : ℕ, 1 ≤ h' ∧ h' ≤ m - 1 ∧ h' % 2 = (if 2 ∣ m then 1 else 0) ∧
        (h' = h ∨ h' + 2 = h ∨ h' = h + 2) ∧ d' = type1Pos m h') ∨
      (h = m - 1 ∧ d' = rowA (2 * m)) := by
  constructor
  · intro hadj
    obtain ⟨ho0, ho1, _, ho2m2⟩ := type1Pos_outer_ones hm hh1 hh2
    have hno0 := (neighbors_no_one_over_neg_one hm hadj ⟨0, by omega⟩).1 ho0
    have hno1 := (neighbors_no_one_over_neg_one hm hadj ⟨1, by omega⟩).1 ho1
    have hno2m2 := (neighbors_no_one_over_neg_one hm hadj ⟨2 * m - 2, by omega⟩).1 ho2m2
    dsimp only at hno0 hno1 hno2m2
    have hno_consec : ∀ k : ℕ, (hk : k + 1 < 2 * m - 1) →
        ¬ (d' ⟨k, by omega⟩ = -1 ∧ d' ⟨k + 1, by omega⟩ = -1) := by
      have hz : ∀ (k : ℕ) (hk : k < 2 * m - 1), d' ⟨k, by omega⟩ = -1 →
          type1Pos m h ⟨k, by omega⟩ = 0 := fun k hk hneg ↦
        (type1Pos_val_zero_or_one (m := m) (h := h) hk).resolve_right fun ho ↦
          (neighbors_no_one_over_neg_one hm hadj ⟨k, hk⟩).1 ho hneg
      intro k hk ⟨hn0, hn1⟩
      have hk0 := hz k (by omega) hn0
      have hk1 := hz (k + 1) hk hn1
      have hr := extDiff_rule1 (by omega) (isExtDiffRowMiD_type1Pos (by omega) hh1 hh2 hpar)
        ⟨k, by omega⟩
      have hfin : (⟨(⟨k, by omega⟩ : Fin (2 * m - 2)).val + 1, by omega⟩ : Fin (2 * m)) =
          ⟨k + 1, by omega⟩ := Fin.ext rfl
      rw [hfin] at hr; dsimp only at hr; omega
    have htail := adj_tail_diff hm hadj
    rw [type1Pos_last (by omega)] at htail
    rcases (isExtDiffRowMiD_classification (by omega) d').mp hadj.isExtDiffRowMiD_right with
      rfl | rfl | ht1 | ht2
    · exfalso; apply hno2m2
      simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega,
        show ¬ (2 * m - 2 < m - 1) by omega, show ¬ (2 * m - 2 = m - 1) by omega,
        show 2 * m - 2 < 2 * m - 1 by omega]
    · exfalso; apply hno0
      simp [extDiffNeg_apply, rowC_apply, show (2 * m : ℕ) / 2 = m by omega,
        show 0 < m - 1 by omega]
    · rw [isType1ExtDiff_iff] at ht1
      rcases ht1 with hpos | hneg
      · rw [isType1PosExtDiff_iff] at hpos
        rcases hpos with rfl | ⟨h', hh1', hh2', hpar', rfl⟩
        · exfalso; apply hno1
          simp [extDiffNeg_apply, rowA_apply, show 1 < 2 * m - 1 by omega]
        · left; rw [type1Pos_last (by omega)] at htail
          have hclose : |(h' : ℤ) - (h : ℤ)| ≤ 2 := by
            rcases htail with hle | ⟨_, heq⟩ <;> [exact hle; omega]
          have hmod : h' % 2 = h % 2 := hpar'.trans hpar.symm
          rw [abs_le] at hclose
          exact ⟨h', hh1', hh2', hpar', by omega, rfl⟩
      · rw [isType1PosExtDiff_iff] at hneg
        rcases hneg with heq | ⟨h', hh1', hh2', _, hneg_eq⟩
        · right
          have hd'eq : d' = rowA (2 * m) := by
            simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg heq
          subst hd'eq
          rw [rowA_apply] at htail
          simp only [lt_self_iff_false, ↓reduceIte,
            show ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) by omega] at htail
          refine ⟨?_, rfl⟩
          rcases htail with hle | ⟨habs, _⟩
          · rw [abs_le] at hle; omega
          · rw [abs_of_nonneg (by omega)] at habs; omega
        · exfalso; apply hno0
          have h0 := congrFun hneg_eq ⟨0, by omega⟩
          simp only [extDiffNeg_apply] at h0
          have ho := (type1Pos_outer_ones hm hh1' hh2').1; omega
    · exfalso
      rw [isType2ExtDiff_iff, isType2PosExtDiff_iff, isType2PosExtDiff_iff] at ht2
      rcases ht2 with ⟨h', l', hh1', hh2', hl', rfl⟩ | ⟨h', l', hh1', hh2', hl', hneg⟩
      · by_cases hl0 : l' = 0
        · subst hl0; exact hno1 (type2Pos_lead_succ (by omega))
        · apply hno_consec (l' + 1) (by omega)
          refine ⟨type2Pos_lead_succ (by omega), ?_⟩
          rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega
      · by_cases hl0 : l' = 0
        · subst hl0; apply hno2m2
          have h2m2 := congrFun hneg ⟨2 * m - 2, by omega⟩
          simp only [extDiffNeg_apply, type2Pos_apply, show 2 * m - 2 < 2 * m - 1 by omega,
            ↓reduceIte] at h2m2
          split_ifs at h2m2 <;> omega
        · apply hno0
          have h0 := congrFun hneg ⟨0, by omega⟩
          simp only [extDiffNeg_apply] at h0
          have h1 := type2Pos_of_lt_lead (m := m) (h := h') (l := l') (by omega : 0 < 2 * m - 1)
            (by omega)
          omega
  · rintro (⟨h', hh1', hh2', hpar', hc, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases hc with rfl | hsub | hadd
      · exact areNeighbors_self (by omega) (isExtDiffRowMiD_type1Pos (by omega) hh1 hh2 hpar)
      · rw [← hsub]
        exact areNeighbors_symm (type1Pos_add_two_neighbors hm hh1' (by omega) hpar').1
      · rw [hadd]
        exact (type1Pos_add_two_neighbors hm hh1 (by omega) hpar).1
    · exact (type1Pos_max_rowA_neighbors hm).1

/-- Every non-equal neighbor pair with left side `type1Pos m h` is determined. -/
theorem isDetermined_type1Pos_ne {m h : ℕ} (hm : 3 ≤ m) (hh1 : 1 ≤ h) (hh2 : h ≤ m - 1)
    (hpar : h % 2 = if 2 ∣ m then 1 else 0) {d' : Fin (2 * m) → ℤ}
    (hadj : AreNeighbors (type1Pos m h) d') (hne : type1Pos m h ≠ d') :
    IsDetermined (type1Pos m h) d' := by
  rcases (areNeighbors_type1Pos_iff hm hh1 hh2 hpar d').mp hadj with
    ⟨h', hh1', hh2', hpar', hc, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hc with rfl | hsub | hadd
    · exact False.elim (hne rfl)
    · subst hsub; exact isDetermined_symm (type1Pos_add_two_neighbors hm hh1' hh2 hpar').2
    · subst hadd; exact (type1Pos_add_two_neighbors hm hh1 hh2' hpar).2
  · exact (type1Pos_max_rowA_neighbors hm).2

end Lemma3_11

/-! ### Lemma 3.13: Neighbors of Row A, Row C, and Type 2 Extended Difference Rows -/

section Lemma3_13

private lemma rowA_type2_m2_0_neighbors {m : ℕ} (hm : 3 ≤ m) :
    AreNeighbors (rowA (2 * m)) (extDiffNeg (type2Pos m (m - 2) 0)) ∧
      IsDetermined (rowA (2 * m)) (extDiffNeg (type2Pos m (m - 2) 0)) := by
  have hd₂ : IsExtDiffRowMiD (extDiffNeg (type2Pos m (m - 2) 0)) :=
    isExtDiffRowMiD_extDiffNeg (by omega)
      (isExtDiffRowMiD_type2Pos hm (by omega) le_rfl (by omega))
  let δ : Fin (2 * m) → ℤ := fun j ↦
    if j.val ≤ 2 * m - 4 then 0 else if j.val = 2 * m - 3 then 1
    else if j.val = 2 * m - 2 then 0 else -1
  refine neighbors_determined_of_witness hm (isExtDiffRowMiD_rowA (by omega)) hd₂ δ
    (fun j ↦ by dsimp [δ]; split_ifs <;> norm_num) (fun j ↦ ?_)
    (j₁ := ⟨2 * m - 3, by omega⟩) (j₂ := ⟨2 * m - 1, by omega⟩) (by dsimp; omega)
    (by dsimp [δ]; simp only [show ¬ (2 * m - 3 ≤ 2 * m - 4) by omega,
      show ¬ (2 * m - 1 ≤ 2 * m - 4) by omega, show 2 * m - 1 ≠ 2 * m - 3 by omega,
      show 2 * m - 1 ≠ 2 * m - 2 by omega, ↓reduceIte]; norm_num)
  rcases j with ⟨k, hk⟩
  have hk_lt : k < 2 * m := by omega
  change δ ⟨k + 1, by omega⟩ - δ ⟨k, hk_lt⟩ =
    extDiffNeg (type2Pos m (m - 2) 0) ⟨k, hk_lt⟩ - rowA (2 * m) ⟨k, hk_lt⟩
  have hδ : δ ⟨k + 1, by omega⟩ - δ ⟨k, hk_lt⟩ =
      if k = 2 * m - 4 then 1 else if k = 2 * m - 3 then -1
      else if k = 2 * m - 2 then -1 else 0 := by
    dsimp [δ]; split_ifs <;> omega
  rw [hδ, extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega), rowA_apply]
  simp only [hk, ↓reduceIte, show 2 * 0 + 2 * (m - 2) = 2 * m - 4 by omega,
    show m + (m - 2) + 0 - 1 = 2 * m - 3 by omega]
  by_cases h1 : k < 2 * m - 4
  · split_ifs <;> omega
  · have hmod : (2 * m - 4) % 2 = 0 ∧ (2 * m - 3) % 2 ≠ 0 ∧ (2 * m - 2) % 2 = 0 := by omega
    rcases (by omega : k = 2 * m - 4 ∨ k = 2 * m - 3 ∨ k = 2 * m - 2) with rfl | rfl | rfl <;>
      · split_ifs <;> omega

private lemma rowA_type2_m2_1_neighbors {m : ℕ} (hm : 3 ≤ m) :
    AreNeighbors (rowA (2 * m)) (extDiffNeg (type2Pos m (m - 2) 1)) ∧
      IsDetermined (rowA (2 * m)) (extDiffNeg (type2Pos m (m - 2) 1)) := by
  have h0 := rowA_type2_m2_0_neighbors hm
  have hrev_d : extDiffRev (extDiffNeg (type2Pos m (m - 2) 0)) =
      extDiffNeg (type2Pos m (m - 2) 1) := by
    rw [extDiffRev_extDiffNeg, extDiffRev_type2Pos hm (by omega) le_rfl (by omega),
      show m - 1 - (m - 2) - 0 = 1 by omega]
  refine ⟨?_, ?_⟩
  · have h := areNeighbors_extDiffRev (by omega) h0.1; rwa [extDiffRev_rowA, hrev_d] at h
  · have h := (isDetermined_extDiffRev (by omega)).mpr h0.2; rwa [extDiffRev_rowA, hrev_d] at h

private lemma rowA_type2_m3_1_neighbors {m : ℕ} (hm : 4 ≤ m) :
    AreNeighbors (rowA (2 * m)) (extDiffNeg (type2Pos m (m - 3) 1)) ∧
      IsDetermined (rowA (2 * m)) (extDiffNeg (type2Pos m (m - 3) 1)) := by
  have hd₂ : IsExtDiffRowMiD (extDiffNeg (type2Pos m (m - 3) 1)) :=
    isExtDiffRowMiD_extDiffNeg (by omega)
      (isExtDiffRowMiD_type2Pos (by omega) (by omega) (by omega) (by omega))
  let δ₁ : Fin (2 * m) → ℤ := fun j ↦
    if j.val = 0 then 1 else if j.val = 1 then 0 else if j.val = 2 then -1 else 0
  let δ₂ : Fin (2 * m) → ℤ := fun j ↦
    if j.val ≤ 2 * m - 4 then 0 else if j.val = 2 * m - 3 then 1
    else if j.val = 2 * m - 2 then 0 else -1
  let δ : Fin (2 * m) → ℤ := fun j ↦ δ₁ j + δ₂ j
  refine neighbors_determined_of_witness (by omega) (isExtDiffRowMiD_rowA (by omega)) hd₂ δ
    (fun j ↦ by dsimp [δ, δ₁, δ₂]; split_ifs <;> (simp only [abs_le]; omega)) (fun j ↦ ?_)
    (j₁ := ⟨0, by omega⟩) (j₂ := ⟨2, by omega⟩) (by dsimp; omega)
    (by simp only [δ, δ₁, δ₂, show (0 : ℕ) ≤ 2 * m - 4 by omega,
      show (2 : ℕ) ≤ 2 * m - 4 by omega, ↓reduceIte]; norm_num)
  rcases j with ⟨k, hk⟩
  have hk_lt : k < 2 * m := by omega
  change (δ₁ ⟨k + 1, by omega⟩ + δ₂ ⟨k + 1, by omega⟩) - (δ₁ ⟨k, hk_lt⟩ + δ₂ ⟨k, hk_lt⟩) =
    extDiffNeg (type2Pos m (m - 3) 1) ⟨k, hk_lt⟩ - rowA (2 * m) ⟨k, hk_lt⟩
  by_cases hlo : k < 3
  · have hδ2_k1 : δ₂ ⟨k + 1, by omega⟩ = 0 := by
      simp only [δ₂, show k + 1 ≤ 2 * m - 4 by omega, ↓reduceIte]
    have hδ2_k : δ₂ ⟨k, hk_lt⟩ = 0 := by simp only [δ₂, show k ≤ 2 * m - 4 by omega, ↓reduceIte]
    rw [hδ2_k1, hδ2_k, add_zero, add_zero]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · have hδ1 : δ₁ ⟨0 + 1, by omega⟩ = 0 ∧ δ₁ ⟨0, hk_lt⟩ = 1 := ⟨rfl, rfl⟩
      rw [hδ1.1, hδ1.2, extDiffNeg_apply, type2Pos_of_lt_lead hk (by omega)]
      simp [rowA_apply, hk]
    · have hδ1 : δ₁ ⟨1 + 1, by omega⟩ = -1 ∧ δ₁ ⟨1, hk_lt⟩ = 0 := ⟨rfl, rfl⟩
      rw [hδ1.1, hδ1.2, extDiffNeg_apply, type2Pos_lead hk]; simp [rowA_apply, hk]
    · have hδ1 : δ₁ ⟨2 + 1, by omega⟩ = 0 ∧ δ₁ ⟨2, hk_lt⟩ = -1 := ⟨rfl, rfl⟩
      rw [hδ1.1, hδ1.2, extDiffNeg_apply, type2Pos_lead_succ hk]; simp [rowA_apply, hk]
  · have hδ1_k1 : δ₁ ⟨k + 1, by omega⟩ = 0 := by
      simp only [δ₁, show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega, show k + 1 ≠ 2 by omega,
        ↓reduceIte]
    have hδ1_k : δ₁ ⟨k, hk_lt⟩ = 0 := by
      simp only [δ₁, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, ↓reduceIte]
    rw [hδ1_k1, hδ1_k, zero_add, zero_add]
    have hδ2 : δ₂ ⟨k + 1, by omega⟩ - δ₂ ⟨k, hk_lt⟩ =
        if k = 2 * m - 4 then 1 else if k = 2 * m - 3 then -1
        else if k = 2 * m - 2 then -1 else 0 := by
      dsimp [δ₂]; split_ifs <;> omega
    rw [hδ2, extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega), rowA_apply]
    simp only [hk, ↓reduceIte, show 2 * 1 + 2 * (m - 3) = 2 * m - 4 by omega,
      show m + (m - 3) + 1 - 1 = 2 * m - 3 by omega]
    by_cases hmid : k < 2 * m - 4
    · split_ifs <;> omega
    · have hmod : (2 * m - 4) % 2 = 0 ∧ (2 * m - 3) % 2 ≠ 0 ∧ (2 * m - 2) % 2 = 0 := by omega
      rcases (by omega : k = 2 * m - 4 ∨ k = 2 * m - 3 ∨ k = 2 * m - 2) with rfl | rfl | rfl <;>
        · split_ifs <;> omega

/-- Lemma 3.13(1) (repaired for `n = 6`): exact characterization of all neighbors of
`rowA (2 * m)` for `m ≥ 3`. -/
theorem areNeighbors_rowA_iff {m : ℕ} (hm : 3 ≤ m) (d' : Fin (2 * m) → ℤ) :
    AreNeighbors (rowA (2 * m)) d' ↔
      d' = rowA (2 * m) ∨
      d' = type1Pos m (m - 1) ∨
      d' = extDiffNeg (type2Pos m (m - 2) 0) ∨
      d' = extDiffNeg (type2Pos m (m - 2) 1) ∨
      (4 ≤ m ∧ d' = extDiffNeg (type2Pos m (m - 3) 1)) := by
  constructor
  · intro hadj
    have hno_neg1_odd : ∀ k : ℕ, (hk : k < 2 * m - 1) → k % 2 = 1 →
        d' ⟨k, by omega⟩ ≠ -1 := fun k hk hodd ↦
      (neighbors_no_one_over_neg_one hm hadj ⟨k, hk⟩).1 (by simp [rowA_apply, hk, hodd])
    have htail := adj_tail_diff hm hadj
    rw [rowA_apply] at htail
    simp only [lt_self_iff_false, ↓reduceIte,
      show ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) by omega] at htail
    rcases (isExtDiffRowMiD_classification (by omega) d').mp hadj.isExtDiffRowMiD_right with
      rfl | rfl | ht1 | ht2
    · exfalso; apply hno_neg1_odd (2 * m - 3) (by omega) (by omega)
      simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega,
        show ¬ (2 * m - 3 < m - 1) by omega, show ¬ (2 * m - 3 = m - 1) by omega,
        show 2 * m - 3 < 2 * m - 1 by omega]
    · exfalso; apply hno_neg1_odd 1 (by omega) (by omega)
      simp [extDiffNeg_apply, rowC_apply, show (2 * m : ℕ) / 2 = m by omega,
        show 1 < m - 1 by omega]
    · rw [isType1ExtDiff_iff] at ht1
      rcases ht1 with hpos | hneg
      · rw [isType1PosExtDiff_iff] at hpos
        rcases hpos with rfl | ⟨h', hh1', hh2', _, rfl⟩
        · exfalso; apply hno_neg1_odd 1 (by omega) (by omega)
          simp [extDiffNeg_apply, rowA_apply, show 1 < 2 * m - 1 by omega]
        · rw [type1Pos_last (by omega)] at htail
          have hh_eq : h' = m - 1 := by
            rcases htail with hle | ⟨_, heq⟩ <;> [rw [abs_le] at hle; skip] <;> omega
          subst hh_eq; exact Or.inr (Or.inl rfl)
      · rw [isType1PosExtDiff_iff] at hneg
        rcases hneg with heq | ⟨h', hh1', hh2', _, hneg_eq⟩
        · left; simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg heq
        · exfalso; apply hno_neg1_odd 1 (by omega) (by omega)
          have h1 := congrFun hneg_eq ⟨1, by omega⟩
          simp only [extDiffNeg_apply] at h1
          have ho := (type1Pos_outer_ones hm hh1' hh2').2.1; omega
    · rw [isType2ExtDiff_iff, isType2PosExtDiff_iff, isType2PosExtDiff_iff] at ht2
      rcases ht2 with ⟨h', l', hh1', hh2', hl', rfl⟩ | ⟨h', l', hh1', hh2', hl', hneg⟩
      · exfalso; rw [type2Pos_last (by omega)] at htail
        rcases htail with hle | ⟨_, heq⟩ <;> [rw [abs_le] at hle; skip] <;> omega
      · have hd'eq : d' = extDiffNeg (type2Pos m h' l') := by
          simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg hneg
        subst hd'eq
        rw [extDiffNeg_apply, type2Pos_last (by omega)] at htail
        have hh_rng : h' = m - 2 ∨ h' = m - 3 := by
          rcases htail with hle | ⟨_, heq⟩ <;> [rw [abs_le] at hle; skip] <;> omega
        rcases hh_rng with rfl | rfl
        · rcases (by omega : l' = 0 ∨ l' = 1) with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · have hm4 : 4 ≤ m := by omega
          rcases (by omega : l' = 0 ∨ l' = 1 ∨ l' = 2) with rfl | rfl | rfl
          · exfalso; apply hno_neg1_odd (2 * m - 3) (by omega) (by omega)
            rw [extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega)]
            simp only [show 2 * 0 + 2 * (m - 3) = 2 * m - 6 by omega,
              show m + (m - 3) + 0 - 1 = 2 * m - 4 by omega]
            split_ifs <;> omega
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hm4, rfl⟩)))
          · exfalso; apply hno_neg1_odd 1 (by omega) (by omega)
            rw [extDiffNeg_apply, type2Pos_of_lt_lead (by omega) (by omega)]
  · rintro (rfl | rfl | rfl | rfl | ⟨hm4, rfl⟩)
    · exact areNeighbors_self (by omega) (isExtDiffRowMiD_rowA (by omega))
    · exact areNeighbors_symm (type1Pos_max_rowA_neighbors hm).1
    · exact (rowA_type2_m2_0_neighbors hm).1
    · exact (rowA_type2_m2_1_neighbors hm).1
    · exact (rowA_type2_m3_1_neighbors hm4).1

/-- Every non-equal neighbor pair with left side `rowA (2 * m)` is determined. -/
theorem isDetermined_rowA_ne {m : ℕ} (hm : 3 ≤ m) {d' : Fin (2 * m) → ℤ}
    (hadj : AreNeighbors (rowA (2 * m)) d') (hne : rowA (2 * m) ≠ d') :
    IsDetermined (rowA (2 * m)) d' := by
  rcases (areNeighbors_rowA_iff hm d').mp hadj with rfl | rfl | rfl | rfl | ⟨hm4, rfl⟩
  · exact False.elim (hne rfl)
  · exact isDetermined_symm (type1Pos_max_rowA_neighbors hm).2
  · exact (rowA_type2_m2_0_neighbors hm).2
  · exact (rowA_type2_m2_1_neighbors hm).2
  · exact (rowA_type2_m3_1_neighbors hm4).2

/-- Every non-equal neighbor pair with a Type 1 extended difference row on the left is determined.
-/
theorem isDetermined_type1_ne {m : ℕ} (hm : 3 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ}
    (ht1 : IsType1ExtDiff m d₁) (hadj : AreNeighbors d₁ d₂) (hne : d₁ ≠ d₂) :
    IsDetermined d₁ d₂ := by
  rw [isType1ExtDiff_iff] at ht1
  rcases ht1 with hpos | hneg
  · rw [isType1PosExtDiff_iff] at hpos
    rcases hpos with rfl | ⟨h, hh1, hh2, hpar, rfl⟩
    · rw [← isDetermined_extDiffNeg (by omega), extDiffNeg_extDiffNeg]
      exact isDetermined_rowA_ne hm (by simpa using areNeighbors_extDiffNeg (by omega) hadj)
        (fun heq ↦ hne (by simpa using congrArg extDiffNeg heq))
    · exact isDetermined_type1Pos_ne hm hh1 hh2 hpar hadj hne
  · rw [isType1PosExtDiff_iff] at hneg
    rcases hneg with heq | ⟨h, hh1, hh2, hpar, heq⟩
    · have hd1 : d₁ = rowA (2 * m) := by
        simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg heq
      subst hd1; exact isDetermined_rowA_ne hm hadj hne
    · rw [← isDetermined_extDiffNeg (by omega), heq]
      exact isDetermined_type1Pos_ne hm hh1 hh2 hpar
        (heq ▸ areNeighbors_extDiffNeg (by omega) hadj)
        (fun h' ↦ hne (by simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg (heq.trans h')))

/-- Counterexample for `n = 6` (`m = 3`) showing the erratum in Lemma 3.13(1): there is no Type 2
extended difference row of order `6` with `h = 3 - 6 / 2 = 0`, and `rowA 6` has exactly `4`
neighbors (not `5`). -/
theorem lemma_rowA_neighbors_n6_counterexample :
    (¬ ∃ d' : Fin 6 → ℤ, IsType2ExtDiff 3 d' ∧ d' ⟨5, by omega⟩ = (3 : ℤ) - 3) ∧
    Nat.card {d' : Fin 6 → ℤ // AreNeighbors (rowA 6) d'} = 4 := by
  constructor
  · rintro ⟨d', ht2, htail⟩
    rw [isType2ExtDiff_iff, isType2PosExtDiff_iff, isType2PosExtDiff_iff] at ht2
    rcases ht2 with ⟨h, l, hh1, hh2, _, rfl⟩ | ⟨h, l, hh1, hh2, _, hneg⟩
    · rw [type2Pos_last (m := 3) (by omega)] at htail; omega
    · have h5 := congrFun hneg ⟨5, by omega⟩
      simp only [extDiffNeg_apply, type2Pos_last (m := 3) (by omega)] at h5; omega
  · have hm3 : (3 : ℕ) ≤ 3 := le_rfl
    let f : Fin 4 → {d' : Fin 6 → ℤ // AreNeighbors (rowA 6) d'} := fun i ↦
      match i with
      | ⟨0, _⟩ => ⟨rowA 6, (areNeighbors_rowA_iff hm3 (rowA 6)).mpr (Or.inl rfl)⟩
      | ⟨1, _⟩ => ⟨type1Pos 3 2, (areNeighbors_rowA_iff hm3 _).mpr (Or.inr (Or.inl rfl))⟩
      | ⟨2, _⟩ => ⟨extDiffNeg (type2Pos 3 1 0),
          (areNeighbors_rowA_iff hm3 _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
      | ⟨3, _⟩ => ⟨extDiffNeg (type2Pos 3 1 1),
          (areNeighbors_rowA_iff hm3 _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun a b hab ↦ ?_, fun ⟨d', hd'⟩ ↦ ?_⟩
      · have h5 := congrFun (congrArg Subtype.val hab) ⟨5, by omega⟩
        have h0 := congrFun (congrArg Subtype.val hab) ⟨0, by omega⟩
        fin_cases a <;> fin_cases b <;>
          simp_all [f, rowA_apply, type1Pos_apply, type2Pos_apply, extDiffNeg_apply]
      · rcases (areNeighbors_rowA_iff hm3 d').mp hd' with rfl | rfl | rfl | rfl | ⟨hm4, _⟩
        · exact ⟨⟨0, by omega⟩, rfl⟩
        · exact ⟨⟨1, by omega⟩, rfl⟩
        · exact ⟨⟨2, by omega⟩, rfl⟩
        · exact ⟨⟨3, by omega⟩, rfl⟩
        · omega
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma rowC_extDiffRotate_one_apply {m : ℕ} (hm : 2 ≤ m) (j : Fin (2 * m)) :
    extDiffRotate (rowC (2 * m)) 1 j =
      if j.val = 0 then 0 else if j.val < m then 1 else if j.val = m then 0 else -1 := by
  rw [extDiffRotate_apply, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
  have hj := j.isLt; have hhalf : (2 * m : ℕ) / 2 = m := by omega
  by_cases hj0 : j.val = 0
  · rw [show (⟨(j.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
        Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ from
      Fin.ext (by dsimp; rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]), rowC_apply]
    simp [hhalf, hj0, show ¬ (2 * m - 1 < m - 1) by omega, show ¬ (2 * m - 1 = m - 1) by omega]
  · rw [show (⟨(j.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
        Fin (2 * m)) = ⟨j.val - 1, by omega⟩ from Fin.ext (by
      dsimp; rw [show j.val + 2 * m - 1 = (j.val - 1) + 2 * m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]), rowC_apply]
    simp only [hhalf]; split_ifs <;> omega

private lemma rowC_extDiffRotate_sub1_apply {m : ℕ} (hm : 2 ≤ m) (j : Fin (2 * m)) :
    extDiffRotate (rowC (2 * m)) (2 * m - 1) j =
      if j.val < m - 2 then 1 else if j.val = m - 2 then 0
      else if j.val < 2 * m - 2 then -1 else if j.val = 2 * m - 2 then 0 else 1 := by
  rw [extDiffRotate_apply, Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
  have hj := j.isLt; have hhalf : (2 * m : ℕ) / 2 = m := by omega
  by_cases hj_last : j.val = 2 * m - 1
  · rw [show (⟨(j.val + 2 * m - (2 * m - 1)) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
        Fin (2 * m)) = ⟨0, by omega⟩ from Fin.ext (by
      dsimp; rw [hj_last, show 2 * m - 1 + 2 * m - (2 * m - 1) = 2 * m by omega, Nat.mod_self]),
      rowC_apply]
    simp only [hhalf]; split_ifs <;> omega
  · rw [show (⟨(j.val + 2 * m - (2 * m - 1)) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
        Fin (2 * m)) = ⟨j.val + 1, by omega⟩ from Fin.ext (by
      dsimp; rw [show j.val + 2 * m - (2 * m - 1) = j.val + 1 by omega,
        Nat.mod_eq_of_lt (by omega)]), rowC_apply]
    simp only [hhalf]; split_ifs <;> omega

private lemma rowC_rot1_neighbors {m : ℕ} (hm : 3 ≤ m) :
    AreNeighbors (rowC (2 * m)) (extDiffRotate (rowC (2 * m)) 1) ∧
      IsDetermined (rowC (2 * m)) (extDiffRotate (rowC (2 * m)) 1) := by
  have hd₁ : IsExtDiffRowMiD (rowC (2 * m)) := isExtDiffRowMiD_rowC (by omega)
  have hcyc : |rowC (2 * m) ⟨2 * m - 1, by omega⟩| ≤ 1 := by
    simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega,
      show ¬ (2 * m - 1 < m - 1) by omega, show ¬ (2 * m - 1 = m - 1) by omega]
  have hd₂ : IsExtDiffRowMiD (extDiffRotate (rowC (2 * m)) 1) :=
    (isExtDiffRowMiD_extDiffRotate (by omega) hd₁ hcyc 1).1
  let δ : Fin (2 * m) → ℤ := fun j ↦
    if j.val = 0 then 0 else if j.val < m then -1 else if j.val = m then 0 else 1
  refine neighbors_determined_of_witness hm hd₁ hd₂ δ
    (fun j ↦ by dsimp [δ]; split_ifs <;> norm_num) (fun j ↦ ?_)
    (j₁ := ⟨m - 1, by omega⟩) (j₂ := ⟨m + 1, by omega⟩) (by dsimp; omega)
    (by
      dsimp [δ]; simp only [show m - 1 ≠ 0 by omega, show m - 1 < m by omega,
        show ¬ (m + 1 < m) by omega, show m + 1 ≠ m by omega, ↓reduceIte]; norm_num)
  rcases j with ⟨k, hk⟩
  have hk_lt : k < 2 * m := by omega
  change δ ⟨k + 1, by omega⟩ - δ ⟨k, hk_lt⟩ =
    extDiffRotate (rowC (2 * m)) 1 ⟨k, hk_lt⟩ - rowC (2 * m) ⟨k, hk_lt⟩
  have hδ : δ ⟨k + 1, by omega⟩ - δ ⟨k, hk_lt⟩ =
      if k = 0 then -1 else if k < m - 1 then 0 else if k = m - 1 then 1
      else if k = m then 1 else 0 := by
    dsimp [δ]; split_ifs <;> omega
  have hr : extDiffRotate (rowC (2 * m)) 1 ⟨k, hk_lt⟩ - rowC (2 * m) ⟨k, hk_lt⟩ =
      if k = 0 then -1 else if k < m - 1 then 0 else if k = m - 1 then 1
      else if k = m then 1 else 0 := by
    rw [rowC_extDiffRotate_one_apply (by omega), rowC_apply]
    simp only [show (2 * m : ℕ) / 2 = m by omega]; split_ifs <;> omega
  exact hδ.trans hr.symm

private lemma extDiffRev_neg_rowC_rot1 {m : ℕ} (hm : 3 ≤ m) :
    extDiffRev (extDiffNeg (extDiffRotate (rowC (2 * m)) 1)) =
      extDiffRotate (rowC (2 * m)) (2 * m - 1) := by
  ext j
  by_cases hj_lt : j.val < 2 * m - 1
  · rw [extDiffRev_of_lt _ _ hj_lt, extDiffNeg_apply,
      rowC_extDiffRotate_one_apply (by omega), rowC_extDiffRotate_sub1_apply (by omega)]
    simp only; split_ifs <;> omega
  · have hjeq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, extDiffRev_last (by omega), extDiffNeg_apply,
      rowC_extDiffRotate_one_apply (by omega), rowC_extDiffRotate_sub1_apply (by omega)]
    simp only; split_ifs <;> omega

private lemma rowC_rot_sub1_neighbors {m : ℕ} (hm : 3 ≤ m) :
    AreNeighbors (rowC (2 * m)) (extDiffRotate (rowC (2 * m)) (2 * m - 1)) ∧
      IsDetermined (rowC (2 * m)) (extDiffRotate (rowC (2 * m)) (2 * m - 1)) := by
  have h1 := rowC_rot1_neighbors hm
  have hrowC_rev : extDiffRev (extDiffNeg (rowC (2 * m))) = rowC (2 * m) := by
    rw [extDiffRev_extDiffNeg, extDiffRev_rowC (by omega), extDiffNeg_extDiffNeg]
  refine ⟨?_, ?_⟩
  · have h := areNeighbors_extDiffRev (by omega) (areNeighbors_extDiffNeg (by omega) h1.1)
    rwa [hrowC_rev, extDiffRev_neg_rowC_rot1 hm] at h
  · have h := (isDetermined_extDiffRev (by omega)).mpr
      ((isDetermined_extDiffNeg (by omega)).mpr h1.2)
    rwa [hrowC_rev, extDiffRev_neg_rowC_rot1 hm] at h

/-- Lemma 3.13(2): exact characterization of all neighbors of `rowC (2 * m)` for `m ≥ 3`. -/
theorem areNeighbors_rowC_iff {m : ℕ} (hm : 3 ≤ m) (d' : Fin (2 * m) → ℤ) :
    AreNeighbors (rowC (2 * m)) d' ↔
      d' = rowC (2 * m) ∨
      d' = extDiffRotate (rowC (2 * m)) 1 ∨
      d' = extDiffRotate (rowC (2 * m)) (2 * m - 1) := by
  constructor
  · intro hadj
    have hno_neg1_left : ∀ k : ℕ, (hk : k < m - 1) → d' ⟨k, by omega⟩ ≠ -1 := fun k hk ↦
      (neighbors_no_one_over_neg_one hm hadj ⟨k, by omega⟩).1
        (by simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega, hk])
    have hno_pos1_right : ∀ k : ℕ, m ≤ k → (hk2 : k < 2 * m - 1) →
        d' ⟨k, by omega⟩ ≠ 1 := fun k hk1 hk2 ↦
      (neighbors_no_one_over_neg_one hm hadj ⟨k, hk2⟩).2
        (by simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega, show ¬ (k < m - 1) by omega,
          show ¬ (k = m - 1) by omega, hk2])
    rcases (isExtDiffRowMiD_classification (by omega) d').mp hadj.isExtDiffRowMiD_right with
      rfl | rfl | ht1 | ht2
    · exact Or.inl rfl
    · exfalso; apply hno_neg1_left 0 (by omega)
      simp [extDiffNeg_apply, rowC_apply, show (2 * m : ℕ) / 2 = m by omega,
        show 0 < m - 1 by omega]
    · exfalso
      rw [isType1ExtDiff_iff] at ht1
      rcases ht1 with hpos | hneg
      · rw [isType1PosExtDiff_iff] at hpos
        rcases hpos with rfl | ⟨h', hh1', hh2', _, rfl⟩
        · apply hno_neg1_left 1 (by omega)
          simp [extDiffNeg_apply, rowA_apply, show 1 < 2 * m - 1 by omega]
        · exact hno_pos1_right (2 * m - 2) (by omega) (by omega)
            (type1Pos_outer_ones hm hh1' hh2').2.2.2
      · rw [isType1PosExtDiff_iff] at hneg
        rcases hneg with heq | ⟨h', hh1', hh2', _, hneg_eq⟩
        · have hd'eq : d' = rowA (2 * m) := by
            simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg heq
          subst hd'eq
          apply hno_pos1_right (2 * m - 3) (by omega) (by omega)
          simp [rowA_apply, show 2 * m - 3 < 2 * m - 1 by omega,
            show (2 * m - 3) % 2 = 1 by omega]
        · apply hno_neg1_left 0 (by omega)
          have h0 := congrFun hneg_eq ⟨0, by omega⟩
          simp only [extDiffNeg_apply] at h0
          have ho := (type1Pos_outer_ones hm hh1' hh2').1; omega
    · rw [isType2ExtDiff_iff, isType2PosExtDiff_iff, isType2PosExtDiff_iff] at ht2
      rcases ht2 with ⟨h', l', hh1', hh2', hl', rfl⟩ | ⟨h', l', hh1', hh2', hl', hneg⟩
      · by_cases hlt : l' < m - 1 - h'
        · exfalso; apply hno_pos1_right (2 * m - 2) (by omega) (by omega)
          rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega
        · have hl_eq : l' = m - 1 - h' := by omega
          by_cases hh1_eq : h' = 1
          · subst hh1_eq
            have hl_m2 : l' = m - 2 := by omega
            subst hl_m2; right; right
            rw [← extDiffRotate_rowC_eq_type2Pos hm (le_rfl : m - 2 ≤ m - 2)]
            congr 1; omega
          · exfalso; exact hno_neg1_left (l' + 1) (by omega) (type2Pos_lead_succ (by omega))
      · have hd'eq : d' = extDiffNeg (type2Pos m h' l') := by
          simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg hneg
        subst hd'eq
        by_cases hl0 : l' = 0
        · subst hl0
          by_cases hh1_eq : h' = 1
          · subst hh1_eq
            right; left; ext j
            by_cases hj_lt : j.val < 2 * m - 1
            · rw [extDiffNeg_apply, type2Pos_of_lt hj_lt, rowC_extDiffRotate_one_apply (by omega),
                show 2 * 0 + 2 * 1 = 2 by rfl, show m + 1 + 0 - 1 = m by omega]
              split_ifs <;> omega
            · have hjeq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
              rw [hjeq, extDiffNeg_apply, type2Pos_last (by omega),
                rowC_extDiffRotate_one_apply (by omega)]
              simp only; split_ifs <;> omega
          · exfalso
            have hh2_ge : 2 ≤ h' := by omega
            have hm4 : 4 ≤ m := by omega
            by_cases hcond : m < 2 * h' ∧ m % 2 = 0
            · rcases hcond with ⟨hm_lt, hm_ev⟩
              have hh3 : 3 ≤ h' := by omega
              apply hno_pos1_right (m + 1) (by omega) (by omega)
              rw [extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega)]
              simp only [not_lt_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              split_ifs <;> omega
            · rw [not_and_or] at hcond
              apply hno_pos1_right m le_rfl (by omega)
              rw [extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega)]
              simp only [not_lt_zero, ↓reduceIte]
              rcases hcond with h1 | h2 <;> split_ifs <;> omega
        · exfalso; apply hno_neg1_left 0 (by omega)
          rw [extDiffNeg_apply, type2Pos_of_lt_lead (by omega) (by omega)]
  · rintro (rfl | rfl | rfl)
    · exact areNeighbors_self (by omega) (isExtDiffRowMiD_rowC (by omega))
    · exact (rowC_rot1_neighbors hm).1
    · exact (rowC_rot_sub1_neighbors hm).1

/-- Every non-equal neighbor pair with left side `rowC (2 * m)` is determined. -/
theorem isDetermined_rowC_ne {m : ℕ} (hm : 3 ≤ m) {d' : Fin (2 * m) → ℤ}
    (hadj : AreNeighbors (rowC (2 * m)) d') (hne : rowC (2 * m) ≠ d') :
    IsDetermined (rowC (2 * m)) d' := by
  rcases (areNeighbors_rowC_iff hm d').mp hadj with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact (rowC_rot1_neighbors hm).2
  · exact (rowC_rot_sub1_neighbors hm).2

/-- Positive-tail and negative-tail Type 2 extended difference rows are never neighbors. -/
theorem not_areNeighbors_type2Pos_neg {m h₁ h₂ l₁ l₂ : ℕ} (hm : 3 ≤ m)
    (hh1_1 : 1 ≤ h₁) (hh1_2 : h₁ ≤ m - 2) (hl1 : l₁ ≤ m - 1 - h₁)
    (hh2_1 : 1 ≤ h₂) (hh2_2 : h₂ ≤ m - 2) (hl2 : l₂ ≤ m - 1 - h₂) :
    ¬ AreNeighbors (type2Pos m h₁ l₁) (extDiffNeg (type2Pos m h₂ l₂)) := by
  intro hadj
  have htail := adj_tail_diff hm hadj
  rw [type2Pos_last (by omega), extDiffNeg_apply, type2Pos_last (by omega)] at htail
  have hh_eq : h₁ = 1 ∧ h₂ = 1 := by
    rcases htail with hle | ⟨habs, _⟩
    · rw [abs_le] at hle; omega
    · rw [abs_of_nonneg (by omega)] at habs; omega
  rcases hh_eq with ⟨rfl, rfl⟩
  have hno := (neighbors_no_one_over_neg_one hm hadj ⟨m - 1, by omega⟩).2
  dsimp only at hno
  apply hno
  · rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega
  · rw [extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega

/-- Lemma 3.13(3): neighboring positive-tail Type 2 extended difference rows have leading `1`-run
lengths differing by at most `1`. -/
theorem type2_neighbors_lead_sub_abs_le_one {m h₁ h₂ l₁ l₂ : ℕ} (hm : 3 ≤ m)
    (hh1_1 : 1 ≤ h₁) (hh1_2 : h₁ ≤ m - 2) (hl1 : l₁ ≤ m - 1 - h₁)
    (hh2_1 : 1 ≤ h₂) (hh2_2 : h₂ ≤ m - 2) (hl2 : l₂ ≤ m - 1 - h₂)
    (hadj : AreNeighbors (type2Pos m h₁ l₁) (type2Pos m h₂ l₂)) :
    |(l₁ : ℤ) - (l₂ : ℤ)| ≤ 1 := by
  have himp : ∀ {ha hb la lb : ℕ}, 1 ≤ hb → hb ≤ m - 2 → lb ≤ m - 1 - hb →
      AreNeighbors (type2Pos m ha la) (type2Pos m hb lb) → la ≤ lb + 1 := by
    intro ha hb la lb _ _ _ h'; by_contra hgt
    have hidx : lb + 1 < 2 * m - 1 := by omega
    have hno := (neighbors_no_one_over_neg_one hm h' ⟨lb + 1, hidx⟩).1
    dsimp only at hno; exact hno (type2Pos_of_lt_lead hidx (by omega)) (type2Pos_lead_succ hidx)
  have h12 := himp hh2_1 hh2_2 hl2 hadj
  have h21 := himp hh1_1 hh1_2 hl1 (areNeighbors_symm hadj)
  rw [abs_le]; omega

private lemma isDetermined_type2Pos_of_lead_succ {m h₁ h₂ l : ℕ} (hm : 3 ≤ m)
    (hl : l + 1 < 2 * m - 1)
    (hadj : AreNeighbors (type2Pos m h₁ (l + 1)) (type2Pos m h₂ l)) :
    IsDetermined (type2Pos m h₁ (l + 1)) (type2Pos m h₂ l) := by
  refine ⟨hadj, ⟨l, by omega⟩, ⟨l + 2, by omega⟩, by dsimp; omega, ?_⟩
  dsimp only
  rw [show Finset.univ.filter (fun j : Fin (2 * m) ↦ l ≤ j.val ∧ j.val < l + 2) =
      Finset.univ.filter (fun j : Fin (2 * m) ↦ l ≤ j.val ∧ j.val ≤ l + 1) by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
    sum_filter_Icc_pair (by omega), type2Pos_of_lt_lead (by omega) (Nat.lt_succ_self l),
    type2Pos_lead (by omega), type2Pos_lead hl, type2Pos_lead_succ hl]
  norm_num

/-- Every unequal neighbor pair of positive-tail Type 2 extended difference rows is determined. -/
theorem isDetermined_type2Pos_ne {m h₁ h₂ l₁ l₂ : ℕ} (hm : 3 ≤ m)
    (hh1_1 : 1 ≤ h₁) (hh1_2 : h₁ ≤ m - 2) (hl1 : l₁ ≤ m - 1 - h₁)
    (hh2_1 : 1 ≤ h₂) (hh2_2 : h₂ ≤ m - 2) (hl2 : l₂ ≤ m - 1 - h₂)
    (hadj : AreNeighbors (type2Pos m h₁ l₁) (type2Pos m h₂ l₂))
    (hne : type2Pos m h₁ l₁ ≠ type2Pos m h₂ l₂) :
    IsDetermined (type2Pos m h₁ l₁) (type2Pos m h₂ l₂) := by
  have hle := type2_neighbors_lead_sub_abs_le_one hm hh1_1 hh1_2 hl1 hh2_1 hh2_2 hl2 hadj
  rw [abs_le] at hle
  by_cases hl_eq : l₁ = l₂
  · subst hl_eq
    have hrev := areNeighbors_extDiffRev (by omega) hadj
    rw [extDiffRev_type2Pos hm hh1_1 hh1_2 hl1, extDiffRev_type2Pos hm hh2_1 hh2_2 hl2] at hrev
    have hle_r := type2_neighbors_lead_sub_abs_le_one hm hh1_1 hh1_2 (by omega)
      hh2_1 hh2_2 (by omega) hrev
    rw [abs_le] at hle_r
    have hr_ne : m - 1 - h₁ - l₁ ≠ m - 1 - h₂ - l₁ := fun heq ↦ hne (by congr 1; omega)
    rw [← isDetermined_extDiffRev (by omega), extDiffRev_type2Pos hm hh1_1 hh1_2 hl1,
      extDiffRev_type2Pos hm hh2_1 hh2_2 hl2]
    rcases (by omega : m - 1 - h₁ - l₁ = (m - 1 - h₂ - l₁) + 1 ∨
        m - 1 - h₂ - l₁ = (m - 1 - h₁ - l₁) + 1) with hr | hr
    · rw [hr] at hrev ⊢; exact isDetermined_type2Pos_of_lead_succ hm (by omega) hrev
    · rw [hr] at hrev ⊢
      exact isDetermined_symm
        (isDetermined_type2Pos_of_lead_succ hm (by omega) (areNeighbors_symm hrev))
  · rcases (by omega : l₁ = l₂ + 1 ∨ l₂ = l₁ + 1) with rfl | rfl
    · exact isDetermined_type2Pos_of_lead_succ hm (by omega) hadj
    · exact isDetermined_symm
        (isDetermined_type2Pos_of_lead_succ hm (by omega) (areNeighbors_symm hadj))

end Lemma3_13

/-! ### Theorem 3.14: Determination of Unequal Neighbors and Row-Product Rigidity -/

section Theorem3_14

private lemma isDetermined_type2Pos_left_ne {m : ℕ} (hm : 3 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ}
    (ht2 : IsType2PosExtDiff m d₁) (hadj : AreNeighbors d₁ d₂) (hne : d₁ ≠ d₂) :
    IsDetermined d₁ d₂ := by
  rw [isType2PosExtDiff_iff] at ht2
  rcases ht2 with ⟨h₁, l₁, hh1_1, hh1_2, hl1, rfl⟩
  rcases (isExtDiffRowMiD_classification (by omega) d₂).mp hadj.isExtDiffRowMiD_right with
    rfl | rfl | ht1_2 | ht2_2
  · exact isDetermined_symm (isDetermined_rowC_ne hm (areNeighbors_symm hadj) hne.symm)
  · rw [← isDetermined_extDiffNeg (by omega), extDiffNeg_extDiffNeg]
    exact isDetermined_symm (isDetermined_rowC_ne hm
      (by simpa [extDiffNeg_extDiffNeg] using
        areNeighbors_extDiffNeg (by omega) (areNeighbors_symm hadj))
      (fun heq ↦ hne (by simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg heq.symm)))
  · exact isDetermined_symm (isDetermined_type1_ne hm ht1_2 (areNeighbors_symm hadj) hne.symm)
  · rw [isType2ExtDiff_iff, isType2PosExtDiff_iff, isType2PosExtDiff_iff] at ht2_2
    rcases ht2_2 with ⟨h₂, l₂, hh2_1, hh2_2, hl2, rfl⟩ | ⟨h₂, l₂, hh2_1, hh2_2, hl2, hneg⟩
    · exact isDetermined_type2Pos_ne hm hh1_1 hh1_2 hl1 hh2_1 hh2_2 hl2 hadj hne
    · have hd2 : d₂ = extDiffNeg (type2Pos m h₂ l₂) := by
        simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg hneg
      subst hd2
      exact False.elim (not_areNeighbors_type2Pos_neg hm hh1_1 hh1_2 hl1 hh2_1 hh2_2 hl2 hadj)

/-- Theorem 3.14 (part 1): every pair of distinct neighboring extended difference rows of even
order `2 * m` (`m ≥ 3`) is determined. -/
theorem isDetermined_of_areNeighbors_ne {m : ℕ} (hm : 3 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ}
    (h : AreNeighbors d₁ d₂) (hne : d₁ ≠ d₂) : IsDetermined d₁ d₂ := by
  rcases (isExtDiffRowMiD_classification (by omega) d₁).mp h.isExtDiffRowMiD_left with
    rfl | rfl | ht1 | ht2
  · exact isDetermined_rowC_ne hm h hne
  · rw [← isDetermined_extDiffNeg (by omega), extDiffNeg_extDiffNeg]
    exact isDetermined_rowC_ne hm (by simpa using areNeighbors_extDiffNeg (by omega) h)
      (fun heq ↦ hne (by simpa using congrArg extDiffNeg heq))
  · exact isDetermined_type1_ne hm ht1 h hne
  · rw [isType2ExtDiff_iff] at ht2
    rcases ht2 with hpos | hneg
    · exact isDetermined_type2Pos_left_ne hm hpos h hne
    · rw [← isDetermined_extDiffNeg (by omega)]
      exact isDetermined_type2Pos_left_ne hm hneg (areNeighbors_extDiffNeg (by omega) h)
        (fun heq ↦ hne (by simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg heq))

private lemma sum_filter_Ico_split {n : ℕ} (f : Fin n → ℤ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < c), f j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b), f j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ b ≤ j.val ∧ j.val < c), f j) := by
  rw [show Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < c) =
      Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b) ∪
      Finset.univ.filter (fun j : Fin n ↦ b ≤ j.val ∧ j.val < c) by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; omega)]

private lemma sum_filter_Ico_succ {n : ℕ} (f : Fin n → ℤ) (j : Fin n) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ j.val ≤ x.val ∧ x.val < j.val + 1), f x) =
      f j := by
  rw [show Finset.univ.filter (fun x : Fin n ↦ j.val ≤ x.val ∧ x.val < j.val + 1) = {j} by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega, Finset.sum_singleton]

/-- Minimal-interval strengthening of determination: any unequal neighbor pair `d₁, d₂` of even
order `2 * m` (`m ≥ 3`) admits `j₁ < j₂` with `|∑_{j₁ ≤ j < j₂} (d₂ j - d₁ j)| = 2` such that `d₁`
and `d₂` agree on all strict interior indices `j₁ < j < j₂ - 1`. -/
theorem exists_minimal_determined_of_areNeighbors_ne {m : ℕ} (hm : 3 ≤ m)
    {d₁ d₂ : Fin (2 * m) → ℤ} (h : AreNeighbors d₁ d₂) (hne : d₁ ≠ d₂) :
    ∃ j₁ j₂ : Fin (2 * m),
      j₁.val < j₂.val ∧
      |(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
        (d₂ j - d₁ j) : ℤ)| = 2 ∧
      ∀ j : Fin (2 * m), j₁.val < j.val → j.val + 1 < j₂.val → d₁ j = d₂ j := by
  classical
  have hdet := isDetermined_of_areNeighbors_ne hm h hne
  let P : ℕ → Prop := fun len ↦
    ∃ a b : Fin (2 * m), a.val < b.val ∧ b.val - a.val = len ∧
      |(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ a.val ≤ j.val ∧ j.val < b.val),
        (d₂ j - d₁ j) : ℤ)| = 2
  have hex : ∃ len : ℕ, P len := by
    obtain ⟨_, a, b, hlt, hsum⟩ := hdet; exact ⟨b.val - a.val, a, b, hlt, rfl, hsum⟩
  let len₀ := Nat.find hex
  obtain ⟨j₁, j₂, hlt, hlen, hsum⟩ := Nat.find_spec hex
  have hshort : ∀ a b : Fin (2 * m), a.val < b.val → b.val - a.val < len₀ →
      |(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ a.val ≤ j.val ∧ j.val < b.val),
        (d₂ j - d₁ j) : ℤ)| ≤ 1 := by
    intro a b hab hblt
    have hle := adj_sum_abs_le_two hm h hab.le
    have hne2 := Nat.find_min hex hblt
    have hne' : |(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ a.val ≤ j.val ∧ j.val < b.val),
        (d₂ j - d₁ j) : ℤ)| ≠ 2 := fun hs ↦ hne2 ⟨a, b, hab, rfl, hs⟩
    omega
  refine ⟨j₁, j₂, hlt, hsum, fun j hj1 hj2 ↦ ?_⟩
  let f : Fin (2 * m) → ℤ := fun x ↦ d₂ x - d₁ x
  let A : ℤ :=
    ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * m) ↦ j₁.val ≤ x.val ∧ x.val < j.val), f x
  let B : ℤ := f j
  let C : ℤ :=
    ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * m) ↦ j.val + 1 ≤ x.val ∧ x.val < j₂.val), f x
  have hA : |A| ≤ 1 := hshort j₁ j hj1 (by omega)
  have hC : |C| ≤ 1 := hshort ⟨j.val + 1, by omega⟩ j₂ (by dsimp; omega) (by dsimp; omega)
  have hAB_eq : A + B =
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * m) ↦ j₁.val ≤ x.val ∧ x.val < j.val + 1),
        f x := by
    rw [sum_filter_Ico_split f hj1.le (Nat.le_succ j.val), sum_filter_Ico_succ f j]
  have hAB : |A + B| ≤ 1 := by
    rw [hAB_eq]; exact hshort j₁ ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hBC : |B + C| ≤ 1 := by
    dsimp only [B, C]
    rw [← sum_filter_Ico_succ f j, ← sum_filter_Ico_split f (Nat.le_succ j.val) hj2.le]
    exact hshort j j₂ (by omega) (by omega)
  have hABC : A + B + C =
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * m) ↦ j₁.val ≤ x.val ∧ x.val < j₂.val), f x := by
    rw [sum_filter_Ico_split f (by omega : j₁.val ≤ j.val + 1) hj2.le, ← hAB_eq]
  have hB : |B| ≤ 1 := by
    have hb := neighbors_abs_sub_le_one hm h ⟨j.val, by have := j₂.isLt; omega⟩
    dsimp only [B, f]; rwa [abs_sub_comm]
  rw [← hABC] at hsum; rw [abs_le] at hA hC hAB hBC hB
  have hB0 : B = 0 := by rcases eq_or_eq_neg_of_abs_eq hsum with hpos | hneg <;> omega
  dsimp only [B, f] at hB0; omega

private lemma adj_extDiffRow_ne_prev_next {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    (hne : extDiffRow (L ⟨i.val, by omega⟩) ≠ extDiffRow (L ⟨i.val + 1, by omega⟩)) :
    (∀ _ : 0 < i.val,
      extDiffRow (L ⟨i.val - 1, by omega⟩) ≠ extDiffRow (L ⟨i.val, by omega⟩) ∧
        extDiffRow (L ⟨i.val - 1, by omega⟩) ≠ extDiffRow (L ⟨i.val + 1, by omega⟩)) ∧
    (∀ hi2 : i.val + 2 < 2 * m,
      extDiffRow (L ⟨i.val + 2, hi2⟩) ≠ extDiffRow (L ⟨i.val, by omega⟩) ∧
        extDiffRow (L ⟨i.val + 2, hi2⟩) ≠ extDiffRow (L ⟨i.val + 1, by omega⟩)) := by
  have hadj := areNeighbors_row_succ (by omega) hL i
  obtain ⟨j₁, j₂, hlt, hsum, hmid⟩ := exists_minimal_determined_of_areNeighbors_ne hm hadj hne
  exact unequal_neighbors_ne_prev_next hm hL i hlt hsum hmid

/-- Theorem 3.14 (part 2): a Latin square `L ∈ MiD (2 * m)` (`m ≥ 3`) is a row product if and only
if some two consecutive rows have equal extended difference rows. -/
theorem isRowProduct_iff_exists_adj_extDiffRow_eq {m : ℕ} (hm : 3 ≤ m)
    (L : LatinSquare (Fin (2 * m))) (hL : L ∈ MiD (2 * m)) :
    IsRowProduct L ↔
      ∃ i : Fin (2 * m - 1),
        extDiffRow (L ⟨i.val, by omega⟩) = extDiffRow (L ⟨i.val + 1, by omega⟩) := by
  rw [isRowProduct_iff_extDiffRow_eq (by omega)]
  constructor
  · intro h; exact ⟨⟨0, by omega⟩, h _ _⟩
  · rintro ⟨i₀, hi₀⟩
    have hstep_fwd : ∀ (i : Fin (2 * m - 1)) (hi2 : i.val + 2 < 2 * m),
        extDiffRow (L ⟨i.val, by omega⟩) = extDiffRow (L ⟨i.val + 1, by omega⟩) →
        extDiffRow (L ⟨i.val + 1, by omega⟩) = extDiffRow (L ⟨i.val + 2, hi2⟩) := by
      intro i hi2 heq; by_contra hne
      exact ((adj_extDiffRow_ne_prev_next hm hL ⟨i.val + 1, by omega⟩ hne).1
        (Nat.succ_pos i.val)).1 heq
    have hstep_bwd : ∀ (i : Fin (2 * m - 1)), 0 < i.val →
        extDiffRow (L ⟨i.val, by omega⟩) = extDiffRow (L ⟨i.val + 1, by omega⟩) →
        extDiffRow (L ⟨i.val - 1, by omega⟩) = extDiffRow (L ⟨i.val, by omega⟩) := by
      intro i hi0 heq; by_contra hne
      have hne' : extDiffRow (L ⟨i.val - 1, by omega⟩) ≠
          extDiffRow (L ⟨(i.val - 1) + 1, by omega⟩) :=
        fun h ↦ hne (by simpa [show i.val - 1 + 1 = i.val by omega] using h)
      exact ((adj_extDiffRow_ne_prev_next hm hL ⟨i.val - 1, by omega⟩ hne').2
        (by dsimp; omega)).2 (by simpa [show i.val - 1 + 2 = i.val + 1 by omega,
          show i.val - 1 + 1 = i.val by omega] using heq.symm)
    have hfwd : ∀ t : ℕ, (ht : i₀.val + t < 2 * m - 1) →
        extDiffRow (L ⟨i₀.val + t, by omega⟩) = extDiffRow (L ⟨i₀.val + t + 1, by omega⟩) := by
      intro t; induction t with
      | zero => intro _; exact hi₀
      | succ k ih =>
        intro hk; exact hstep_fwd ⟨i₀.val + k, by omega⟩ (by dsimp; omega) (ih (by omega))
    have hbwd : ∀ t : ℕ, t ≤ i₀.val →
        extDiffRow (L ⟨i₀.val - t, by omega⟩) = extDiffRow (L ⟨i₀.val - t + 1, by omega⟩) := by
      intro t; induction t with
      | zero => intro _; exact hi₀
      | succ k ih =>
        intro hk
        have hs := hstep_bwd ⟨i₀.val - k, by omega⟩ (by dsimp; omega) (ih (by omega))
        simpa [show i₀.val - k - 1 = i₀.val - (k + 1) by omega,
          show i₀.val - k = i₀.val - (k + 1) + 1 by omega] using hs
    have hadj_all : ∀ k : ℕ, (hk : k < 2 * m - 1) →
        extDiffRow (L ⟨k, by omega⟩) = extDiffRow (L ⟨k + 1, by omega⟩) := by
      intro k hk
      by_cases hle : i₀.val ≤ k
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle; exact hfwd t hk
      · simpa [show i₀.val - (i₀.val - k) = k by omega] using hbwd (i₀.val - k) (by omega)
    have hrow0 : ∀ (k : ℕ) (hk : k < 2 * m),
        extDiffRow (L ⟨k, hk⟩) = extDiffRow (L ⟨0, by omega⟩) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ t ih => intro ht; exact (hadj_all t (by omega)).symm.trans (ih (by omega))
    intro i₁ i₂
    exact (hrow0 i₁.val i₁.isLt).trans (hrow0 i₂.val i₂.isLt).symm

end Theorem3_14

end Papers.arxiv_2112_13912
