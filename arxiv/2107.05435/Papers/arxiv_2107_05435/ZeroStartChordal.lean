module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangjun Zhu, Yakun Zhao, Yijun Cui,
   "Freiman $t$-spread principal Borel ideals", arXiv:2107.05435,
   https://arxiv.org/abs/2107.05435. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Guangjun Zhu, Yakun Zhao, and Yijun Cui
- Title: "Freiman t-spread principal Borel ideals"
- Source: arXiv:2107.05435 (v1), https://arxiv.org/abs/2107.05435
- Copyright (c) 2021 Guangjun Zhu, Yakun Zhao, and Yijun Cui. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without warranties of any kind (CC BY 4.0, Section 5).
- Adaptation notice: AI-generated Lean 4 formalization adapted/modified from the source preprint.
- Non-endorsement notice: Adaptation does not imply endorsement by the original authors/licensor.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.RingTheory.SortableIdeal.PrincipalBorel
public import PaperLib.RingTheory.SortableIdeal.Sorting
public import PaperLib.RingTheory.SortableIdeal.TSpread

import Papers.arxiv_2107_05435.BorelSortedGraph
import Papers.arxiv_2107_05435.ShiftMap

/-!
# Recursive Sorted-Graph Chordality Classification for Initial Index `0`

For `3 ≤ d`, `1 ≤ t`, and a `t`-spread variable tuple `idx : Fin d → Fin n` with initial entry
`(idx ⟨0, _⟩).val = 0` (representing $u = x_1 \prod_{j=2}^d x_{i_j}$ in 1-based paper indexing),
this module proves the inductive sorted-graph chordality characterization (Theorem 2.7 at graph
level) from Guangjun Zhu, Yakun Zhao, and Yijun Cui, *"Freiman `t`-spread principal Borel ideals"*
(`arXiv:2107.05435v1`), reducing via `shiftTSpreadTuple` to degree `2` and the `(idx 0).val ≥ 1`
theorems.

## Main declarations

- `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_iff`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_of_eq_one_iff`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_of_two_le_iff`:
  recursive sorted-graph chordality classifications for `3 ≤ d` and `(idx ⟨0, _⟩).val = 0` over
  any nontrivial commutative semiring `R`.

## Source correspondence

Cites `main.tex` (`arXiv:2107.05435v1`, Section 2; 1-based paper
indices `i_{k+1} ∈ {1, …, n}` correspond to 0-based `(idx k).val + 1` in `Fin n`):

- `` (Theorem 2.7, graph-chordality core):
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_iff`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_of_eq_one_iff`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_of_two_le_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_05435

open MvPolynomial

/-! ### Recursive sorted-graph chordality classification for `3 ≤ d` and `(idx 0).val = 0` -/

section ZeroEqZeroChordal

private def zeroEqZeroCond {d n : ℕ} (t : ℕ) (idx : Fin d → Fin n) (_hd : 3 ≤ d) : Prop :=
  (((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
      ((idx ⟨d - 2, by omega⟩).val = (d - 2) * t ∨
        (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 1)) ∨
    (2 ≤ t ∧ (∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
      (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 2 ∧
      (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) ∨
  (∃ p : ℕ, 1 ≤ p ∧ p ≤ d - 3 ∧
    (∀ k : Fin d, k.val < p → (idx k).val = k.val * t) ∧
    (∀ k : Fin d, p ≤ k.val → k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
    ((idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 1 ∨
      (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2))

private lemma val_succ_eq_mul_add_iff {d m t : ℕ} (ht : 1 ≤ t)
    {idx : Fin (d + 1) → Fin (m + t)} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0) (k' : Fin d) (c : ℕ) :
    (idx k'.succ).val = k'.succ.val * t + c ↔
      (shiftTSpreadTuple (by omega) ht hidx h0 k').val = k'.val * t + c := by
  have hadd := val_shiftTSpreadTuple_add (by omega : 1 ≤ d + 1) ht hidx h0 k'
  have hsucc : (⟨k'.val + 1, by omega⟩ : Fin (d + 1)) = k'.succ := rfl
  rw [hsucc] at hadd
  have hmul : k'.succ.val * t = k'.val * t + t := Nat.succ_mul k'.val t
  omega

private lemma forall_lt_succ_eq_mul_iff {d m t : ℕ} (ht : 1 ≤ t)
    {idx : Fin (d + 1) → Fin (m + t)} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0) (b : ℕ) :
    (∀ k : Fin (d + 1), k.val < b + 1 → (idx k).val = k.val * t) ↔
      ∀ k' : Fin d, k'.val < b →
        (shiftTSpreadTuple (by omega) ht hidx h0 k').val = k'.val * t := by
  constructor
  · intro h k' hk'
    have hk_succ := h k'.succ (by simp [hk'])
    simpa using (val_succ_eq_mul_add_iff ht hidx h0 k' 0).mp (by simpa using hk_succ)
  · intro h k hk
    refine Fin.cases ?_ (fun k' hk' ↦ ?_) k hk
    · intro _
      simpa using h0
    · have hk'_lt : k'.val < b := by simp only [Fin.val_succ] at hk'; omega
      simpa using (val_succ_eq_mul_add_iff ht hidx h0 k' 0).mpr (h k' hk'_lt)

private lemma forall_range_succ_eq_mul_add_one_iff {d m t : ℕ} (ht : 1 ≤ t)
    {idx : Fin (d + 1) → Fin (m + t)} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0) (a b : ℕ) :
    (∀ k : Fin (d + 1), a + 1 ≤ k.val → k.val < b + 1 → (idx k).val = k.val * t + 1) ↔
      ∀ k' : Fin d, a ≤ k'.val → k'.val < b →
        (shiftTSpreadTuple (by omega) ht hidx h0 k').val = k'.val * t + 1 := by
  constructor
  · intro h k' ha' hb'
    exact (val_succ_eq_mul_add_iff ht hidx h0 k' 1).mp
      (h k'.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega))
  · intro h k ha' hb'
    refine Fin.cases (fun h0a _ ↦ by simp at h0a) (fun k' ha'' hb'' ↦ ?_) k ha' hb'
    exact (val_succ_eq_mul_add_iff ht hidx h0 k' 1).mpr
      (h k' (by simp only [Fin.val_succ] at ha''; omega)
        (by simp only [Fin.val_succ] at hb''; omega))

private lemma zeroEqZeroCond_fin_three {m t : ℕ} (ht : 1 ≤ t)
    {idx : Fin 3 → Fin (m + t)} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0) :
    (shiftTSpreadTuple (by omega) ht hidx h0 0).val ≤ 1 ∨
      (2 ≤ t ∧ (shiftTSpreadTuple (by omega) ht hidx h0 0).val = 2 ∧
        (shiftTSpreadTuple (by omega) ht hidx h0 1).val = t + 2) ↔
      zeroEqZeroCond t idx le_rfl := by
  have ha0 := val_shiftTSpreadTuple_add (by omega : 1 ≤ 3) ht hidx h0 0
  have ha1 := val_shiftTSpreadTuple_add (by omega : 1 ≤ 3) ht hidx h0 1
  set idx' := shiftTSpreadTuple (by omega) ht hidx h0
  have heq1 : (⟨(0 : Fin 2).val + 1, by omega⟩ : Fin 3) = ⟨3 - 2, by omega⟩ := rfl
  have heq2 : (⟨(1 : Fin 2).val + 1, by omega⟩ : Fin 3) = ⟨3 - 1, by omega⟩ := rfl
  rw [heq1] at ha0
  rw [heq2] at ha1
  have hinit : ∀ k : Fin 3, k.val < 3 - 2 → (idx k).val = k.val * t := fun k hk ↦ by
    have hk0 : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp; omega)
    rw [hk0]
    simpa using h0
  have hno_p : ¬ ∃ p : ℕ, 1 ≤ p ∧ p ≤ 3 - 3 ∧
      (∀ k : Fin 3, k.val < p → (idx k).val = k.val * t) ∧
      (∀ k : Fin 3, p ≤ k.val → k.val < 3 - 1 → (idx k).val = k.val * t + 1) ∧
      ((idx ⟨3 - 1, by omega⟩).val = (3 - 1) * t + 1 ∨
        (idx ⟨3 - 1, by omega⟩).val = (3 - 1) * t + 2) := by
    rintro ⟨p, hp1, hp0, -⟩
    omega
  unfold zeroEqZeroCond
  rw [or_iff_left hno_p]
  constructor
  · rintro (hle1 | ⟨ht2, heq2', heqt2⟩)
    · exact Or.inl ⟨hinit, by omega⟩
    · exact Or.inr ⟨ht2, hinit, by omega, by omega⟩
  · rintro (⟨_, h_or⟩ | ⟨ht2, _, hd2, hd1⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨ht2, by omega, by omega⟩

private lemma zeroEqZeroCond_succ_of_shift_zero {d m t : ℕ} (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin (d + 1) → Fin (m + t)} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0)
    (h0' : (shiftTSpreadTuple (by omega) ht hidx h0 ⟨0, by omega⟩).val = 0) :
    zeroEqZeroCond t (shiftTSpreadTuple (by omega) ht hidx h0) hd ↔
      zeroEqZeroCond t idx (by omega) := by
  set idx' := shiftTSpreadTuple (by omega) ht hidx h0
  have hprefix : (∀ k : Fin (d + 1), k.val < (d + 1) - 2 → (idx k).val = k.val * t) ↔
      ∀ k' : Fin d, k'.val < d - 2 → (idx' k').val = k'.val * t := by
    rw [show (d + 1) - 2 = (d - 2) + 1 by omega]
    exact forall_lt_succ_eq_mul_iff ht hidx h0 (d - 2)
  have hd2_eq (c : ℕ) :
      (idx ⟨(d + 1) - 2, by omega⟩).val = ((d + 1) - 2) * t + c ↔
        (idx' ⟨d - 2, by omega⟩).val = (d - 2) * t + c := by
    have hadd := val_shiftTSpreadTuple_add (by omega : 1 ≤ d + 1) ht hidx h0 ⟨d - 2, by omega⟩
    have heq : (⟨(⟨d - 2, by omega⟩ : Fin d).val + 1, by omega⟩ : Fin (d + 1)) =
        ⟨(d + 1) - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at hadd
    have hmul : ((d + 1) - 2) * t = (d - 2) * t + t := by
      rw [show (d + 1) - 2 = (d - 2) + 1 by omega, Nat.succ_mul]
    change (idx' ⟨d - 2, _⟩).val + t = _ at hadd
    omega
  have hd1_eq (c : ℕ) :
      (idx ⟨(d + 1) - 1, by omega⟩).val = ((d + 1) - 1) * t + c ↔
        (idx' ⟨d - 1, by omega⟩).val = (d - 1) * t + c := by
    have hadd := val_shiftTSpreadTuple_add (by omega : 1 ≤ d + 1) ht hidx h0 ⟨d - 1, by omega⟩
    have heq : (⟨(⟨d - 1, by omega⟩ : Fin d).val + 1, by omega⟩ : Fin (d + 1)) =
        ⟨(d + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at hadd
    have hmul : ((d + 1) - 1) * t = (d - 1) * t + t := by
      rw [show (d + 1) - 1 = (d - 1) + 1 by omega, Nat.succ_mul]
    change (idx' ⟨d - 1, _⟩).val + t = _ at hadd
    omega
  have hd2_0 := hd2_eq 0
  simp only [Nat.add_zero] at hd2_0
  unfold zeroEqZeroCond
  rw [hprefix, hd2_0, hd2_eq 1, hd2_eq 2, hd1_eq 1, hd1_eq 2]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨p', hp'1, hp'2, hlt', hmid', hlast'⟩
    refine ⟨p' + 1, by omega, by omega,
      (forall_lt_succ_eq_mul_iff ht hidx h0 p').mpr hlt', ?_, hlast'⟩
    rw [show (d + 1) - 1 = (d - 1) + 1 by omega]
    exact (forall_range_succ_eq_mul_add_one_iff ht hidx h0 p' (d - 1)).mpr hmid'
  · rintro ⟨p, hp1, hp2, hlt, hmid, hlast⟩
    have hp_ne_one : p ≠ 1 := by
      rintro rfl
      have h1 : (idx (⟨0, by omega⟩ : Fin d).succ).val =
          (⟨0, by omega⟩ : Fin d).succ.val * t + 1 := hmid ⟨1, by omega⟩ le_rfl (by dsimp; omega)
      have h1' := (val_succ_eq_mul_add_iff ht hidx h0 ⟨0, by omega⟩ 1).mp h1
      change (idx' ⟨0, by omega⟩).val = 0 * t + 1 at h1'
      omega
    refine ⟨p - 1, by omega, by omega, ?_, ?_, hlast⟩
    · refine (forall_lt_succ_eq_mul_iff ht hidx h0 (p - 1)).mp ?_
      rwa [show p - 1 + 1 = p by omega]
    · refine (forall_range_succ_eq_mul_add_one_iff ht hidx h0 (p - 1) (d - 1)).mp ?_
      rwa [show p - 1 + 1 = p by omega, show d - 1 + 1 = (d + 1) - 1 by omega]

private lemma zeroEqZeroCond_succ_of_shift_one {d m t : ℕ} (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin (d + 1) → Fin (m + t)} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0)
    (h0' : (shiftTSpreadTuple (by omega) ht hidx h0 ⟨0, by omega⟩).val = 1) :
    ((∀ k' : Fin d, (shiftTSpreadTuple (by omega) ht hidx h0 k').val = k'.val * t + 1) ∨
      ((∀ k' : Fin d, k'.val < d - 1 →
          (shiftTSpreadTuple (by omega) ht hidx h0 k').val = k'.val * t + 1) ∧
        (shiftTSpreadTuple (by omega) ht hidx h0 ⟨d - 1, by omega⟩).val =
          (d - 1) * t + 2)) ↔
      zeroEqZeroCond t idx (by omega) := by
  set idx' := shiftTSpreadTuple (by omega) ht hidx h0
  have h1_val : (idx ⟨1, by omega⟩).val = t + 1 := by
    have hadd := val_shiftTSpreadTuple_add (by omega : 1 ≤ d + 1) ht hidx h0 ⟨0, by omega⟩
    change (idx' ⟨0, by omega⟩).val + t = (idx ⟨1, by omega⟩).val at hadd
    omega
  have hnot_left : ¬ (((∀ k : Fin (d + 1), k.val < (d + 1) - 2 → (idx k).val = k.val * t) ∧
      ((idx ⟨(d + 1) - 2, by omega⟩).val = ((d + 1) - 2) * t ∨
        (idx ⟨(d + 1) - 2, by omega⟩).val = ((d + 1) - 2) * t + 1)) ∨
    (2 ≤ t ∧ (∀ k : Fin (d + 1), k.val < (d + 1) - 2 → (idx k).val = k.val * t) ∧
      (idx ⟨(d + 1) - 2, by omega⟩).val = ((d + 1) - 2) * t + 2 ∧
      (idx ⟨(d + 1) - 1, by omega⟩).val = ((d + 1) - 1) * t + 2)) := by
    rintro (⟨hinit, -⟩ | ⟨-, hinit, -⟩) <;>
      · have h1 := hinit ⟨1, by omega⟩ (by dsimp; omega)
        dsimp at h1
        omega
  have hd1_eq (c : ℕ) :
      (idx ⟨(d + 1) - 1, by omega⟩).val = ((d + 1) - 1) * t + c ↔
        (idx' ⟨d - 1, by omega⟩).val = (d - 1) * t + c := by
    have hadd := val_shiftTSpreadTuple_add (by omega : 1 ≤ d + 1) ht hidx h0 ⟨d - 1, by omega⟩
    have heq : (⟨(⟨d - 1, by omega⟩ : Fin d).val + 1, by omega⟩ : Fin (d + 1)) =
        ⟨(d + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at hadd
    have hmul : ((d + 1) - 1) * t = (d - 1) * t + t := by
      rw [show (d + 1) - 1 = (d - 1) + 1 by omega, Nat.succ_mul]
    change (idx' ⟨d - 1, _⟩).val + t = _ at hadd
    omega
  unfold zeroEqZeroCond
  rw [or_iff_right hnot_left]
  constructor
  · intro h
    have hmid' : ∀ k' : Fin d, k'.val < d - 1 → (idx' k').val = k'.val * t + 1 :=
      h.elim (fun hall k' _ ↦ hall k') (fun hp ↦ hp.1)
    have hlast' : (idx' ⟨d - 1, by omega⟩).val = (d - 1) * t + 1 ∨
        (idx' ⟨d - 1, by omega⟩).val = (d - 1) * t + 2 :=
      h.elim (fun hall ↦ Or.inl (hall ⟨d - 1, by omega⟩)) (fun hp ↦ Or.inr hp.2)
    refine ⟨1, le_rfl, by omega, fun k hk ↦ ?_, ?_, ?_⟩
    · have hk0 : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp; omega)
      rw [hk0]
      simpa using h0
    · rw [show (d + 1) - 1 = (d - 1) + 1 by omega]
      exact (forall_range_succ_eq_mul_add_one_iff ht hidx h0 0 (d - 1)).mpr
        (fun k' _ hk' ↦ hmid' k' hk')
    · exact hlast'.imp (hd1_eq 1).mpr (hd1_eq 2).mpr
  · rintro ⟨p, hp1, _, hlt, hmid, hlast⟩
    obtain rfl : p = 1 := by
      by_contra hp_ne
      have h1 := hlt ⟨1, by omega⟩ (by dsimp; omega)
      dsimp at h1
      omega
    have hmid' : ∀ k' : Fin d, k'.val < d - 1 → (idx' k').val = k'.val * t + 1 := by
      have hm := (forall_range_succ_eq_mul_add_one_iff ht hidx h0 0 (d - 1)).mp
        (by simpa [show d - 1 + 1 = (d + 1) - 1 by omega] using hmid)
      exact fun k' hk' ↦ hm k' (Nat.zero_le _) hk'
    rcases hlast with hl1 | hl2
    · refine Or.inl fun k' ↦ ?_
      rcases lt_or_eq_of_le (by omega : k'.val ≤ d - 1) with hk' | hk'
      · exact hmid' k' hk'
      · have hk'_eq : k' = ⟨d - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ext hk'
        rw [hk'_eq]
        dsimp
        exact (hd1_eq 1).mp hl1
    · exact Or.inr ⟨hmid', (hd1_eq 2).mp hl2⟩

private lemma not_zeroEqZeroCond_succ_of_two_le_shift {d m t : ℕ} (_hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin (d + 1) → Fin (m + t)} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0)
    (h0' : 2 ≤ (shiftTSpreadTuple (by omega) ht hidx h0 ⟨0, by omega⟩).val) :
    ¬ zeroEqZeroCond t idx (by omega) := by
  have h1_ge : t + 2 ≤ (idx ⟨1, by omega⟩).val := by
    have hadd := val_shiftTSpreadTuple_add (by omega : 1 ≤ d + 1) ht hidx h0 ⟨0, by omega⟩
    dsimp at hadd
    omega
  rintro ((⟨hinit, -⟩ | ⟨-, hinit, -⟩) | ⟨p, hp1, -, hlt, hmid, -⟩)
  · have h1 := hinit ⟨1, by omega⟩ (by dsimp; omega); dsimp at h1; omega
  · have h1 := hinit ⟨1, by omega⟩ (by dsimp; omega); dsimp at h1; omega
  · rcases eq_or_lt_of_le hp1 with rfl | hp2
    · have h1 := hmid ⟨1, by omega⟩ le_rfl (by dsimp; omega); dsimp at h1; omega
    · have h1 := hlt ⟨1, by omega⟩ (by dsimp; omega); dsimp at h1; omega

private lemma isChordal_zero_eq_zero_aux {R : Type*} [CommSemiring R] [Nontrivial R] {t : ℕ}
    (ht : 1 ≤ t) :
    ∀ (k : ℕ) {n : ℕ} {idx : Fin (k + 3) → Fin n}, Fin.IsTSpreadTuple t idx →
      (idx ⟨0, by omega⟩).val = 0 →
      ((sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal ↔
        zeroEqZeroCond t idx (by omega))
  | 0, n, idx, hidx, h0 => by
    have htn : t ≤ n := le_trans (by simpa using hidx.mul_le_val (⟨1, by omega⟩ : Fin 3))
      (idx ⟨1, by omega⟩).isLt.le
    obtain ⟨m, rfl⟩ : ∃ m, n = m + t := ⟨n - t, (Nat.sub_add_cancel htn).symm⟩
    rw [isChordal_sortedGraph_tSpreadBorel_shiftTSpreadTuple_iff (by omega) ht hidx h0,
      isChordal_sortedGraph_tSpreadBorel_degTwo_iff ht
        (isTSpreadTuple_shiftTSpreadTuple (by omega) ht hidx h0)]
    exact zeroEqZeroCond_fin_three ht hidx h0
  | k + 1, n, idx, hidx, h0 => by
    have htn : t ≤ n := le_trans (by simpa using hidx.mul_le_val (⟨1, by omega⟩ : Fin (k + 4)))
      (idx ⟨1, by omega⟩).isLt.le
    obtain ⟨m, rfl⟩ : ∃ m, n = m + t := ⟨n - t, (Nat.sub_add_cancel htn).symm⟩
    rw [isChordal_sortedGraph_tSpreadBorel_shiftTSpreadTuple_iff (by omega) ht hidx h0]
    set idx' := shiftTSpreadTuple (by omega) ht hidx h0
    have hidx' := isTSpreadTuple_shiftTSpreadTuple (by omega) ht hidx h0
    rcases (by omega : (idx' ⟨0, by omega⟩).val = 0 ∨ (idx' ⟨0, by omega⟩).val = 1 ∨
        2 ≤ (idx' ⟨0, by omega⟩).val) with h0' | h1' | h2'
    · rw [isChordal_zero_eq_zero_aux ht k hidx' h0']
      exact zeroEqZeroCond_succ_of_shift_zero (d := k + 3) (by omega) ht hidx h0 h0'
    · rw [isChordal_sortedGraph_tSpreadBorel_of_zero_eq_one_iff (by omega) ht hidx' h1']
      exact zeroEqZeroCond_succ_of_shift_one (d := k + 3) (by omega) ht hidx h0 h1'
    · exact iff_of_false
        (not_isChordal_sortedGraph_tSpreadBorel_of_two_le_zero (by omega) ht hidx' h2')
        (not_zeroEqZeroCond_succ_of_two_le_shift (d := k + 3) (by omega) ht hidx h0 h2')

/-- **Recursive sorted-graph chordality classification for `3 ≤ d` and `(idx 0).val = 0`.** Over a
nontrivial commutative semiring `R`, for `3 ≤ d`, `1 ≤ t`, and a `t`-spread tuple
`idx : Fin d → Fin n` with `(idx ⟨0, _⟩).val = 0`, the sorted graph of
`tSpreadBorel t (tupleMonomial R idx)` is chordal if and only if either:
- `(idx k).val = k.val * t` for all `k.val < d - 2` and `(idx ⟨d - 2, _⟩).val` equals
  `(d - 2) * t` or `(d - 2) * t + 1`;
- `2 ≤ t`, `(idx k).val = k.val * t` for all `k.val < d - 2`, `(idx ⟨d - 2, _⟩).val =
  (d - 2) * t + 2`, and `(idx ⟨d - 1, _⟩).val = (d - 1) * t + 2`; or
- there exists `p` with `1 ≤ p ≤ d - 3` such that `(idx k).val = k.val * t` for `k.val < p`,
  `(idx k).val = k.val * t + 1` for `p ≤ k.val < d - 1`, and `(idx ⟨d - 1, _⟩).val` equals
  `(d - 1) * t + 1` or `(d - 1) * t + 2`. -/
theorem isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_iff
    {R : Type*} [CommSemiring R] [Nontrivial R] {d n t : ℕ} (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, by omega⟩).val = 0) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal ↔
      (((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
          ((idx ⟨d - 2, by omega⟩).val = (d - 2) * t ∨
            (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 1)) ∨
        (2 ≤ t ∧ (∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
          (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 2 ∧
          (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) ∨
      (∃ p : ℕ, 1 ≤ p ∧ p ≤ d - 3 ∧
        (∀ k : Fin d, k.val < p → (idx k).val = k.val * t) ∧
        (∀ k : Fin d, p ≤ k.val → k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
        ((idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 1 ∨
          (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  exact isChordal_zero_eq_zero_aux ht k hidx h0

/-- Sorted-graph chordality classification for `3 ≤ d`, `(idx 0).val = 0`, and `t = 1` over a
nontrivial commutative semiring `R`. -/
theorem isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_of_eq_one_iff
    {R : Type*} [CommSemiring R] [Nontrivial R] {d n t : ℕ} (hd : 3 ≤ d) (ht : t = 1)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, by omega⟩).val = 0) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal ↔
      ((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
        ((idx ⟨d - 2, by omega⟩).val = (d - 2) * t ∨
          (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 1)) ∨
      (∃ p : ℕ, 1 ≤ p ∧ p ≤ d - 3 ∧
        (∀ k : Fin d, k.val < p → (idx k).val = k.val * t) ∧
        (∀ k : Fin d, p ≤ k.val → k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
        ((idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 1 ∨
          (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) := by
  subst ht
  simpa using isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_iff hd le_rfl hidx h0

/-- Sorted-graph chordality classification for `3 ≤ d`, `(idx 0).val = 0`, and `2 ≤ t` over a
nontrivial commutative semiring `R`. -/
theorem isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_of_two_le_iff
    {R : Type*} [CommSemiring R] [Nontrivial R] {d n t : ℕ} (hd : 3 ≤ d) (ht : 2 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, by omega⟩).val = 0) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal ↔
      (((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
          ((idx ⟨d - 2, by omega⟩).val = (d - 2) * t ∨
            (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 1)) ∨
        ((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
          (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 2 ∧
          (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) ∨
      (∃ q : ℕ, 1 ≤ q ∧ q ≤ d - 3 ∧
        (∀ k : Fin d, k.val < q → (idx k).val = k.val * t) ∧
        (∀ k : Fin d, q ≤ k.val → k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
        ((idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 1 ∨
          (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) := by
  simpa [ht] using isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_iff hd (by omega) hidx h0

end ZeroEqZeroChordal

end Papers.arxiv_2107_05435
