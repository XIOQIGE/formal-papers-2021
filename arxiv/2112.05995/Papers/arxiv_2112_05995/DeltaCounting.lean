module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Jianfeng Yao, Wangjun Yuan,
   "On spectral distribution of sample covariance matrices from large dimensional and large
   k-fold tensor products", arXiv:2112.05995, https://arxiv.org/abs/2112.05995, DOI:
   https://doi.org/10.1214/22-ejp825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2112_05995.Defs
public import Papers.arxiv_2112_05995.DeltaGraphs
public import TauCeti.Combinatorics.NoncrossingPartition.Basic
public import TauCeti.Combinatorics.NoncrossingPartition.Kreweras
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.NoncrossingPartition.FormPerm
import TauCeti.Combinatorics.NoncrossingPartition.Geodesic
import TauCeti.Combinatorics.NoncrossingPartition.Narayana
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.Order.Partition.Finpartition
import TauCeti.Order.Partition.FormPerm

/-!
# Noncrossing Characterization and Enumeration of $\Delta_1$, $\Delta_3$, and $\Delta_4$ Sequences

This module establishes characteristic-sequence properties of canonical sequences, proves the
noncrossing-partition and Kreweras-complement characterization of $\Delta_1$ sequences and the
Narayana cardinality of $\mathcal{C}_{s,p}^{(1)}$, proves the alternating-subsequence obstruction
and paired-edge structure of $\Delta_3$ graphs for $\alpha \in \mathcal{C}_{s,p}^{(1)}$, and
enumerates $\Delta_4$ and $\Delta_3$ row sequences via Kreweras block-merging bijections under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_05995.upCharSeq_last_eq_zero`,
  `Papers.arxiv_2112_05995.downCharSeq_first_eq_zero`,
  `Papers.arxiv_2112_05995.sum_upCharSeq_eq`, `Papers.arxiv_2112_05995.sum_downCharSeq_eq`,
  `Papers.arxiv_2112_05995.satisfiesCharRestriction_of_mem_canonicalTreeSeqs`,
  `Papers.arxiv_2112_05995.remark_charRestriction_not_sufficient`.
* `Papers.arxiv_2112_05995.inDelta1_iff_isNoncrossing_and_kreweras`,
  `Papers.arxiv_2112_05995.card_delta1Seqs_le_one`,
  `Papers.arxiv_2112_05995.mem_canonicalTreeSeqs_iff_isNoncrossing`,
  `Papers.arxiv_2112_05995.card_delta1Seqs_eq_one_of_mem_canonicalTreeSeqs`,
  `Papers.arxiv_2112_05995.mul_card_canonicalTreeSeqs`,
  `Papers.arxiv_2112_05995.card_canonicalTreeSeqs`,
  `Papers.arxiv_2112_05995.card_canonicalTreeSeqs_cast_real`.
* `Papers.arxiv_2112_05995.not_mem_canonicalTreeSeqs_of_alternating`,
  `Papers.arxiv_2112_05995.inDelta3_paired_of_mem_canonicalTreeSeqs`.
* `Papers.arxiv_2112_05995.card_delta4Seqs_eq`,
  `Papers.arxiv_2112_05995.sum_choose_two_seqDeg_le`,
  `Papers.arxiv_2112_05995.card_delta3Seqs_eq`.

## Source correspondence

* `LSD-1211.tex`, lines 240--315:
  `inDelta1_iff_isNoncrossing_and_kreweras` -- `card_canonicalTreeSeqs_cast_real`,
  `upCharSeq_last_eq_zero` -- `remark_charRestriction_not_sufficient` (`arXiv:2112.05995`).
* `LSD-1211.tex`, lines 417--515 (`\label{lemma-Delta_4}`,
  Corollary 3.1): `card_delta4Seqs_eq`,
  `not_mem_canonicalTreeSeqs_of_alternating`, `inDelta3_paired_of_mem_canonicalTreeSeqs`,
  `sum_choose_two_seqDeg_le`, `card_delta3Seqs_eq` (`arXiv:2112.05995`).

## Formalization Notes

None (Remark 3.1 on lines 313--315 of `LSD-1211.tex` itself provides the counterexample
formalized in `remark_charRestriction_not_sufficient` showing why lines 300--301 require the
reconstructed sequence from $(u, d)$ to match $\alpha$). -/

public section
noncomputable section
namespace Papers.arxiv_2112_05995

open Finset BigOperators

/-! ### Cyclic shift helpers and characteristic sequences -/

private lemma finRotate_val_of_lt {p : ℕ} (u : Fin p) (h : u.val + 1 < p) :
    (finRotate p u).val = u.val + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  exact coe_finRotate_of_ne_last fun heq ↦ by rw [heq, Fin.val_last] at h; omega

private lemma finRotate_val_of_eq {p : ℕ} (u : Fin p) (h : u.val + 1 = p) :
    (finRotate p u).val = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [show u = Fin.last m from Fin.ext (by rw [Fin.val_last]; omega), finRotate_last,
    Fin.val_zero]

/-- The last entry `u_p` of the up-innovation characteristic sequence is always `0`. -/
theorem upCharSeq_last_eq_zero {s p : ℕ} (hp : 1 ≤ p) (α : Fin p → Fin s) :
    upCharSeq α ⟨p - 1, by omega⟩ = 0 := by
  set l : Fin p := ⟨p - 1, by omega⟩; rw [upCharSeq_def, ite_eq_right_iff]; intro heq
  have hmem : finRotate p l ∈ Finset.univ.filter (· ≤ l) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by
      have := (finRotate p l).isLt; change (finRotate p l).val ≤ p - 1; omega)⟩
  have hle := Finset.le_sup (f := fun j : Fin p ↦ (α j).val) hmem; omega

/-- The first entry `d_1` of the down-closing characteristic sequence of any canonical sequence is
`0`. -/
theorem downCharSeq_first_eq_zero {s p : ℕ} {α : Fin p → Fin s}
    (hp : 1 ≤ p) (hα : α ∈ canonicalSeqs s p) : downCharSeq α ⟨0, hp⟩ = 0 := by
  rw [downCharSeq_def, ite_eq_right_iff]
  exact fun ⟨hne, _⟩ ↦ False.elim (hne ((mem_canonicalSeqs_iff.mp hα).2.1 hp))

private def firstOcc {s p : ℕ} {α : Fin p → Fin s} (hα : α ∈ canonicalSeqs s p) (t : Fin s) :
    Fin p := (Finset.univ.filter fun j : Fin p ↦ α j = t).min'
  (by obtain ⟨j, rfl⟩ := (mem_canonicalSeqs_iff.mp hα).1 t; exact ⟨j, by simp⟩)

private def lastOcc {s p : ℕ} {α : Fin p → Fin s} (hα : α ∈ canonicalSeqs s p) (t : Fin s) :
    Fin p := (Finset.univ.filter fun j : Fin p ↦ α j = t).max'
  (by obtain ⟨j, rfl⟩ := (mem_canonicalSeqs_iff.mp hα).1 t; exact ⟨j, by simp⟩)

private lemma alpha_firstOcc {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) (t : Fin s) : α (firstOcc hα t) = t := by
  rw [firstOcc]
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j ↦ α j = t) _)).2

private lemma alpha_lastOcc {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) (t : Fin s) : α (lastOcc hα t) = t := by
  rw [lastOcc]
  exact (Finset.mem_filter.mp (Finset.max'_mem (Finset.univ.filter fun j ↦ α j = t) _)).2

private lemma firstOcc_le_of_eq {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) {u : Fin p} {t : Fin s} (hu : α u = t) : firstOcc hα t ≤ u := by
  rw [firstOcc]; exact Finset.min'_le (Finset.univ.filter fun j ↦ α j = t) u
    (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

private lemma le_lastOcc_of_eq {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) {u : Fin p} {t : Fin s} (hu : α u = t) : u ≤ lastOcc hα t := by
  rw [lastOcc]; exact Finset.le_max' (Finset.univ.filter fun j ↦ α j = t) u
    (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

private lemma firstOcc_le_of_le_alpha {s p : ℕ} {α : Fin p → Fin s} (hα : α ∈ canonicalSeqs s p) :
    ∀ (u : Fin p) (t : Fin s), t ≤ α u → firstOcc hα t ≤ u := by
  obtain ⟨_, h0, hstep⟩ := mem_canonicalSeqs_iff.mp hα
  intro u; induction u using WellFounded.induction (wellFounded_lt (α := Fin p)) with
  | h u ih =>
    intro t htu; rcases htu.eq_or_lt with rfl | hlt
    · exact firstOcc_le_of_eq hα rfl
    · have hp : 0 < p := Nat.zero_lt_of_lt u.isLt
      have hu_pos : 0 < u.val := by
        by_contra hu0; have hlt_val : t.val < (α u).val := hlt
        rw [show u = ⟨0, hp⟩ from Fin.ext (show u.val = 0 by omega), h0 hp] at hlt_val; omega
      obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ.filter (· < u))
        ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_pos⟩⟩ (fun j : Fin p ↦ (α j).val)
      have hju : j < u := (Finset.mem_filter.mp hj_mem).2
      have := hstep u hu_pos; have : t.val < (α u).val := hlt
      exact (ih j hju t (Fin.le_def.mpr (by omega))).trans hju.le

private lemma firstOcc_pos_of_ne_zero {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) {t : Fin s} (ht : t.val ≠ 0) : 0 < (firstOcc hα t).val := by
  have hp : 0 < p := Nat.zero_lt_of_lt (firstOcc hα t).isLt
  by_contra h0; have hval := alpha_firstOcc hα t
  rw [show firstOcc hα t = ⟨0, hp⟩ from Fin.ext (show (firstOcc hα t).val = 0 by omega)] at hval
  exact ht (hval ▸ (mem_canonicalSeqs_iff.mp hα).2.1 hp)

private lemma upCharSeq_eq_one_iff {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) (j : Fin p) :
    upCharSeq α j = 1 ↔ ∃ t : Fin s, t.val ≠ 0 ∧ j.val + 1 = (firstOcc hα t).val := by
  have hp : 1 ≤ p := Nat.one_le_of_lt j.isLt; constructor
  · intro hj
    have hj_lt : j.val + 1 < p := by
      by_contra hge
      rw [show j = ⟨p - 1, by omega⟩ from Fin.ext (show j.val = p - 1 by omega),
        upCharSeq_last_eq_zero hp α] at hj; omega
    rw [upCharSeq_def] at hj; split_ifs at hj with hsup; swap; · omega
    let u : Fin p := ⟨j.val + 1, hj_lt⟩
    rw [show finRotate p j = u from Fin.ext (finRotate_val_of_lt j hj_lt)] at hsup
    refine ⟨α u, by omega, ?_⟩; have hge : u ≤ firstOcc hα (α u) := by
      by_contra hlt; push Not at hlt
      have hmem : firstOcc hα (α u) ∈ Finset.univ.filter (· ≤ j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by
          have : (firstOcc hα (α u)).val < j.val + 1 := hlt; omega)⟩
      have hle_sup := Finset.le_sup (f := fun x : Fin p ↦ (α x).val) hmem
      rw [alpha_firstOcc hα (α u)] at hle_sup; omega
    exact (congrArg Fin.val (le_antisymm (firstOcc_le_of_eq hα rfl) hge)).symm
  · rintro ⟨t, ht0, hj_eq⟩
    have hj_lt : j.val + 1 < p := hj_eq ▸ (firstOcc hα t).isLt
    rw [upCharSeq_def, show finRotate p j = firstOcc hα t from
      Fin.ext ((finRotate_val_of_lt j hj_lt).trans hj_eq), alpha_firstOcc hα, ite_eq_left_iff]
    intro hne; exfalso
    let t' : Fin s := ⟨t.val - 1, by omega⟩
    have ht'_le := firstOcc_le_of_le_alpha hα (firstOcc hα t) t'
      ((alpha_firstOcc hα t).symm ▸ Fin.le_def.mpr (by change t.val - 1 ≤ t.val; omega))
    have ht'_ne : firstOcc hα t' ≠ firstOcc hα t := fun h ↦ by
      have : t.val - 1 = t.val :=
        congrArg Fin.val ((alpha_firstOcc hα t').symm.trans (h ▸ alpha_firstOcc hα t))
      omega
    have ht'_lt : firstOcc hα t' < firstOcc hα t := lt_of_le_of_ne ht'_le ht'_ne
    have hmem : firstOcc hα t' ∈ Finset.univ.filter (· ≤ j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.le_def.mpr (by have : (firstOcc hα t').val < (firstOcc hα t).val := ht'_lt; omega)⟩
    have hsup_ge : t.val - 1 ≤ (Finset.univ.filter (· ≤ j)).sup (fun x ↦ (α x).val) := by
      have h := Finset.le_sup (f := fun x : Fin p ↦ (α x).val) hmem
      rwa [alpha_firstOcc hα t'] at h
    have hsup_le : (Finset.univ.filter (· ≤ j)).sup (fun x ↦ (α x).val) ≤ t.val - 1 := by
      refine Finset.sup_le fun x hx ↦ ?_
      have hxj : x ≤ j := (Finset.mem_filter.mp hx).2
      have hxt : ¬ (t ≤ α x) := fun htx ↦ by
        have : (firstOcc hα t).val ≤ j.val := le_trans (firstOcc_le_of_le_alpha hα x t htx) hxj
        omega
      have : (α x).val < t.val := not_le.mp (mt Fin.le_def.mpr hxt); omega
    exact hne (by omega)

private lemma downCharSeq_eq_neg_one_iff {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) (j : Fin p) :
    downCharSeq α j = -1 ↔ ∃ t : Fin s, t.val ≠ 0 ∧ j = lastOcc hα t := by
  rw [downCharSeq_def]; constructor
  · intro hj; split_ifs at hj with hcond
    refine ⟨α j, hcond.1, le_antisymm (le_lastOcc_of_eq hα rfl) ?_⟩
    by_contra hlt; push Not at hlt
    exact hcond.2 (lastOcc hα (α j)) hlt (alpha_lastOcc hα (α j))
  · rintro ⟨t, ht0, rfl⟩
    rw [ite_eq_left_iff]; intro hnot; exfalso
    refine hnot ⟨by rwa [alpha_lastOcc hα], fun k hk hkeq ↦ ?_⟩
    exact not_lt_of_ge (le_lastOcc_of_eq hα (hkeq.trans (alpha_lastOcc hα t))) hk

private lemma card_upCharSeq_filter_eq {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) (P : Fin p → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin p ↦ P j ∧ upCharSeq α j = 1).card =
      (Finset.univ.filter fun t : Fin s ↦
        t.val ≠ 0 ∧ P ⟨(firstOcc hα t).val - 1, by omega⟩).card := by
  have hrot_eq {j : Fin p} {t : Fin s} (hj_eq : j.val + 1 = (firstOcc hα t).val) :
      finRotate p j = firstOcc hα t :=
    Fin.ext ((finRotate_val_of_lt j (hj_eq ▸ (firstOcc hα t).isLt)).trans hj_eq)
  refine Finset.card_bij (fun j _ ↦ α (finRotate p j)) (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨hPj, hu1⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨t, ht0, hj_eq⟩ := (upCharSeq_eq_one_iff hα j).mp hu1
    rw [hrot_eq hj_eq, alpha_firstOcc hα]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0, by convert hPj using 1; ext; simp; omega⟩
  · obtain ⟨t₁, _, hj₁_eq⟩ := (upCharSeq_eq_one_iff hα j₁).mp (Finset.mem_filter.mp hj₁).2.2
    obtain ⟨t₂, _, hj₂_eq⟩ := (upCharSeq_eq_one_iff hα j₂).mp (Finset.mem_filter.mp hj₂).2.2
    rw [hrot_eq hj₁_eq, alpha_firstOcc hα, hrot_eq hj₂_eq, alpha_firstOcc hα] at heq
    subst heq; exact Fin.ext (by omega)
  · obtain ⟨ht0, hPt⟩ := (Finset.mem_filter.mp ht).2
    have hfpos := firstOcc_pos_of_ne_zero hα ht0
    let j : Fin p := ⟨(firstOcc hα t).val - 1, by omega⟩
    have hj_eq : j.val + 1 = (firstOcc hα t).val := by
      change (firstOcc hα t).val - 1 + 1 = _; omega
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPt,
      (upCharSeq_eq_one_iff hα j).mpr ⟨t, ht0, hj_eq⟩⟩, by rw [hrot_eq hj_eq, alpha_firstOcc hα]⟩

private lemma card_downCharSeq_filter_eq {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) (P : Fin p → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin p ↦ P j ∧ downCharSeq α j = -1).card =
      (Finset.univ.filter fun t : Fin s ↦ t.val ≠ 0 ∧ P (lastOcc hα t)).card := by
  refine Finset.card_bij (fun j _ ↦ α j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun t ht ↦ ?_)
  · obtain ⟨hPj, hd⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨t, ht0, rfl⟩ := (downCharSeq_eq_neg_one_iff hα j).mp hd
    rw [alpha_lastOcc hα]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0, hPj⟩
  · obtain ⟨t₁, _, rfl⟩ := (downCharSeq_eq_neg_one_iff hα j₁).mp (Finset.mem_filter.mp hj₁).2.2
    obtain ⟨t₂, _, rfl⟩ := (downCharSeq_eq_neg_one_iff hα j₂).mp (Finset.mem_filter.mp hj₂).2.2
    rw [alpha_lastOcc hα, alpha_lastOcc hα] at heq; rw [heq]
  · obtain ⟨ht0, hPt⟩ := (Finset.mem_filter.mp ht).2
    exact ⟨lastOcc hα t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPt,
      (downCharSeq_eq_neg_one_iff hα _).mpr ⟨t, ht0, rfl⟩⟩, alpha_lastOcc hα t⟩

private lemma sum_twoValued_filter {p : ℕ} (f : Fin p → ℤ) (c : ℤ)
    (hf : ∀ j, f j = c ∨ f j = 0) (P : Fin p → Prop) [DecidablePred P] :
    ∑ j ∈ Finset.univ.filter P, f j =
      ((Finset.univ.filter fun j : Fin p ↦ P j ∧ f j = c).card : ℤ) * c := by
  have hsub : ∑ j ∈ Finset.univ.filter P, f j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ P j ∧ f j = c), f j := by
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩) fun j hj hnot ↦ ?_).symm
    rcases hf j with hfc | hf0
    · exact False.elim (hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, hfc⟩))
    · exact hf0
  rw [hsub, Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2.2]; simp

private lemma card_fin_val_ne_zero {s : ℕ} (hs : 1 ≤ s) :
    (Finset.univ.filter fun t : Fin s ↦ t.val ≠ 0).card = s - 1 := by
  rw [show (Finset.univ.filter fun t : Fin s ↦ t.val ≠ 0) = Finset.univ.erase ⟨0, hs⟩ by
    ext t; simp [Fin.ext_iff], Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- For any canonical `s`-sequence `α` of positive length `p`, the sum of its up-innovation
characteristic sequence is `s - 1`. -/
theorem sum_upCharSeq_eq {s p : ℕ} {α : Fin p → Fin s}
    (hp : 1 ≤ p) (hα : α ∈ canonicalSeqs s p) :
    (∑ l : Fin p, upCharSeq α l) = (s : ℤ) - 1 := by
  have hs := (bounds_of_mem_canonicalSeqs hp hα).1
  rw [show (Finset.univ : Finset (Fin p)) = Finset.univ.filter (fun _ ↦ True) by simp,
    sum_twoValued_filter _ 1 (fun j ↦ by rw [upCharSeq_def]; split_ifs <;> simp),
    card_upCharSeq_filter_eq hα]
  simp only [and_true, mul_one]; rw [card_fin_val_ne_zero hs]; omega

/-- For any canonical `s`-sequence `α` of positive length `p`, the sum of its down-closing
characteristic sequence is `-(s - 1)`. -/
theorem sum_downCharSeq_eq {s p : ℕ} {α : Fin p → Fin s}
    (hp : 1 ≤ p) (hα : α ∈ canonicalSeqs s p) :
    (∑ l : Fin p, downCharSeq α l) = -((s : ℤ) - 1) := by
  have hs := (bounds_of_mem_canonicalSeqs hp hα).1
  rw [show (Finset.univ : Finset (Fin p)) = Finset.univ.filter (fun _ ↦ True) by simp,
    sum_twoValued_filter _ (-1) (fun j ↦ by rw [downCharSeq_def]; split_ifs <;> simp),
    card_downCharSeq_filter_eq hα]
  simp only [and_true]; rw [card_fin_val_ne_zero hs]; omega

/-- Every canonical sequence satisfies the characteristic-sequence prefix nonnegativity
restriction, because each nonzero vertex's first visit occurs as an up-innovation strictly before
or at its last visit. -/
theorem satisfiesCharRestriction_of_mem_canonicalSeqs {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) : SatisfiesCharRestriction α := by
  rw [satisfiesCharRestriction_iff]; intro l _
  rw [sum_twoValued_filter _ 1 (fun j ↦ by rw [upCharSeq_def]; split_ifs <;> simp),
    sum_twoValued_filter _ (-1) (fun j ↦ by rw [downCharSeq_def]; split_ifs <;> simp),
    card_upCharSeq_filter_eq hα, card_downCharSeq_filter_eq hα]
  have hle : (Finset.univ.filter fun t : Fin s ↦
      t.val ≠ 0 ∧ 0 < (lastOcc hα t).val ∧ lastOcc hα t ≤ l).card ≤
      (Finset.univ.filter fun t : Fin s ↦
        t.val ≠ 0 ∧ (⟨(firstOcc hα t).val - 1, by omega⟩ : Fin p) < l).card :=
    Finset.card_le_card fun t ht ↦ by
      obtain ⟨ht0, _, hlast_le⟩ := (Finset.mem_filter.mp ht).2
      have hfpos := firstOcc_pos_of_ne_zero hα ht0
      have hfle : (firstOcc hα t).val ≤ l.val :=
        le_trans (firstOcc_le_of_eq hα (alpha_lastOcc hα t)) hlast_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0, Fin.mk_lt_mk.mpr (by omega)⟩
  omega

/-- Every canonical tree sequence in $\mathcal{C}_{s,p}^{(1)}$ satisfies the
characteristic-sequence prefix nonnegativity restriction. -/
theorem satisfiesCharRestriction_of_mem_canonicalTreeSeqs {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalTreeSeqs s p) : SatisfiesCharRestriction α :=
  satisfiesCharRestriction_of_mem_canonicalSeqs (mem_canonicalTreeSeqs_iff.mp hα).1

/-! ### Biane permutation geodesics, Kreweras complements, and $\Delta_1$ enumeration -/

private lemma exists_perm_of_downEdgeMult_eq_upEdgeMult {p s r : ℕ}
    {α : Fin p → Fin s} {w : Fin p → Fin r}
    (hbal : ∀ a b, downEdgeMult α w a b = upEdgeMult α w a b) :
    ∃ τ : Equiv.Perm (Fin p), (∀ u, α (τ u) = α (finRotate p u)) ∧ ∀ u, w (τ u) = w u := by
  let f : Fin p → Fin s × Fin r := fun u ↦ (α (finRotate p u), w u)
  let g : Fin p → Fin s × Fin r := fun v ↦ (α v, w v)
  have hcard (c : Fin s × Fin r) :
      Fintype.card {u : Fin p // f u = c} = Fintype.card {v : Fin p // g v = c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype,
      show (Finset.univ.filter fun u : Fin p ↦ f u = c) =
        Finset.univ.filter (fun u : Fin p ↦ w u = c.2 ∧ α (finRotate p u) = c.1) by
        ext u; simp [f, Prod.ext_iff, and_comm],
      show (Finset.univ.filter fun v : Fin p ↦ g v = c) =
        Finset.univ.filter (fun v : Fin p ↦ α v = c.1 ∧ w v = c.2) by
        ext v; simp [g, Prod.ext_iff],
      ← upEdgeMult_def, ← downEdgeMult_def, hbal]
  let ec := fun c ↦ Fintype.equivOfCardEq (hcard c)
  let τ : Equiv.Perm (Fin p) :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight ec).trans (Equiv.sigmaFiberEquiv g))
  have hgf (u : Fin p) : g (τ u) = f u := (ec (f u) ⟨u, rfl⟩).2
  exact ⟨τ, fun u ↦ congrArg Prod.fst (hgf u), fun u ↦ congrArg Prod.snd (hgf u)⟩

private lemma ofSetoid_sameCycle_le_kerPartition {p : ℕ} {β : Type*} [DecidableEq β]
    {π : Equiv.Perm (Fin p)} [DecidableRel (Equiv.Perm.SameCycle.setoid π)]
    {h : Fin p → β} (hinv : ∀ u, h (π u) = h u) :
    Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid π) ≤ kerPartition h := by
  rw [Finpartition.le_iff_forall_part_subset]; intro u v hv
  obtain ⟨k, _, _, rfl⟩ := (Finpartition.mem_part_ofSetoid_iff_rel.mp hv).exists_pow_eq
  rw [mem_part_kerPartition_iff]; have hpow : ∀ n : ℕ, h ((π ^ n) u) = h u := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hinv, ih]
  exact (hpow k).symm

private lemma card_parts_ofSetoid_sameCycle {p : ℕ} (π : Equiv.Perm (Fin p))
    [DecidableRel (Equiv.Perm.SameCycle.setoid π)] :
    (Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid π)).parts.card =
      TauCeti.orbitCount π := by
  classical
  let q : Fin p → Quotient (Equiv.Perm.SameCycle.setoid π) :=
    Quotient.mk (Equiv.Perm.SameCycle.setoid π)
  have hker : Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid π) = kerPartition q :=
    Finpartition.ext_of_part fun u _ ↦ by
      ext v; rw [Finpartition.mem_part_ofSetoid_iff_rel, mem_part_kerPartition_iff]
      exact Quotient.eq.symm
  have himg : Finset.univ.image q = Finset.univ := Finset.eq_univ_of_forall fun z ↦ by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep z; exact Finset.mem_image_of_mem q (Finset.mem_univ u)
  rw [hker, card_parts_kerPartition, seqDistinctCount_apply, himg, Finset.card_univ,
    TauCeti.orbitCount_def, Nat.card_eq_fintype_card]

private lemma card_parts_le_of_le {p : ℕ}
    {Q P : Finpartition (Finset.univ : Finset (Fin p))} (hQP : Q ≤ P) :
    P.parts.card ≤ Q.parts.card := by
  have hsurj : Function.Surjective (Finpartition.refinementParent hQP) := fun A ↦ by
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts A.2
    exact ⟨⟨Q.part x, Q.part_mem.2 (Finset.mem_univ x)⟩,
      (Finpartition.refinementParent_eq_iff hQP).mpr
        ((P.part_eq_of_mem A.2 hx) ▸ Finpartition.part_mono hQP x)⟩
  simpa using Fintype.card_le_of_surjective _ hsurj

private lemma geodesic_partition_of_perm {p s r : ℕ} (hp : 1 ≤ p)
    {α : Fin p → Fin s} {w : Fin p → Fin r} (τ : Equiv.Perm (Fin p))
    (hατ : ∀ u, α (τ u) = α (finRotate p u)) (hwτ : ∀ u, w (τ u) = w u)
    (hsum : p ≤ (kerPartition α).parts.card + TauCeti.orbitCount τ) :
    ∃ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)),
      π.1 ≤ kerPartition α ∧ π.1.kreweras ≤ kerPartition w ∧
        (kerPartition α).parts.card ≤ π.1.parts.card ∧
        (kerPartition w).parts.card ≤ π.1.kreweras.parts.card ∧
        π.1.kreweras.parts.card = TauCeti.orbitCount τ ∧
        π.1.parts.card + π.1.kreweras.parts.card = p + 1 := by
  classical
  let σ : Equiv.Perm (Fin p) := finRotate p * τ⁻¹
  have hτ_eq : σ⁻¹ * finRotate p = τ := by
    dsimp [σ]; rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hασ (v : Fin p) : α (σ v) = α v := by
    change α (finRotate p (τ⁻¹ v)) = α v
    rw [← hατ (τ⁻¹ v), show τ (τ⁻¹ v) = v by change (τ * τ⁻¹) v = v; simp]
  have hle_α := ofSetoid_sameCycle_le_kerPartition hασ
  have hle_w := ofSetoid_sameCycle_le_kerPartition hwτ
  have hc_α := (card_parts_le_of_le hle_α).trans_eq (card_parts_ofSetoid_sameCycle σ)
  have hc_w := (card_parts_le_of_le hle_w).trans_eq (card_parts_ofSetoid_sameCycle τ)
  have horb_le : TauCeti.orbitCount σ + TauCeti.orbitCount τ ≤ p + 1 := by
    have h := Equiv.Perm.orbitCount_mul_add_orbitCount_le_orbitCount_add_card (finRotate p) τ⁻¹
    rw [Equiv.Perm.orbitCount_inv, TauCeti.orbitCount_finRotate,
      ite_eq_right_iff.mpr (by omega), Nat.card_eq_fintype_card, Fintype.card_fin] at h
    dsimp [σ]; omega
  have horb_ne_p : TauCeti.orbitCount σ + TauCeti.orbitCount τ ≠ p := fun heq ↦ by
    have hsign : Equiv.Perm.sign (σ * τ) = Equiv.Perm.sign (finRotate p) :=
      congrArg _ (by dsimp [σ]; rw [mul_assoc, inv_mul_cancel, mul_one])
    rw [map_mul, Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
      Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
      Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, TauCeti.orbitCount_finRotate,
      ite_eq_right_iff.mpr (by omega), Fintype.card_fin, ← pow_add] at hsign
    have hle1 : TauCeti.orbitCount σ ≤ p := by
      simpa [Nat.card_eq_fintype_card] using Equiv.Perm.orbitCount_le_card σ
    have hle2 : TauCeti.orbitCount τ ≤ p := by
      simpa [Nat.card_eq_fintype_card] using Equiv.Perm.orbitCount_le_card τ
    rw [show p - TauCeti.orbitCount σ + (p - TauCeti.orbitCount τ) = (p - 1) + 1 by omega,
      pow_succ] at hsign
    exact absurd (mul_left_cancel (hsign.trans (mul_one _).symm) : (-1 : ℤˣ) = 1) (by decide)
  have horb_eq : TauCeti.orbitCount σ + TauCeti.orbitCount (σ⁻¹ * finRotate p) = p + 1 := by
    rw [hτ_eq]; omega
  obtain ⟨π, hπ_form⟩ :=
    (TauCeti.NoncrossingPartition.orbitCount_add_orbitCount_inv_mul_finRotate_eq_iff
      (by omega : p ≠ 0)).mp horb_eq
  have hπ_setoid : Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ) = π.1 :=
    hπ_form ▸ Finpartition.ofSetoid_sameCycle_formPerm π.1
  have hk_setoid : Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid τ) = π.1.kreweras := by
    have hk_form : (TauCeti.NoncrossingPartition.kreweras π :
        Finpartition (Finset.univ : Finset (Fin p))).formPerm = τ := by
      rw [TauCeti.NoncrossingPartition.formPerm_kreweras, hπ_form, hτ_eq]
    rw [← TauCeti.NoncrossingPartition.coe_kreweras, ← hk_form]
    exact Finpartition.ofSetoid_sameCycle_formPerm _
  have hc_π : π.1.parts.card = TauCeti.orbitCount σ := hπ_setoid ▸ card_parts_ofSetoid_sameCycle σ
  have hc_k : π.1.kreweras.parts.card = TauCeti.orbitCount τ :=
    hk_setoid ▸ card_parts_ofSetoid_sameCycle τ
  exact ⟨π, hπ_setoid ▸ hle_α, hk_setoid ▸ hle_w, hc_π ▸ hc_α, hc_k ▸ hc_w, hc_k,
    by rw [hc_π, hc_k, ← hτ_eq]; exact horb_eq⟩

private lemma sum_active_downEdgeMult {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) :
    ∑ ab ∈ Finset.univ.filter (fun ab : Fin s × Fin r ↦ 0 < edgeMult α w ab.1 ab.2),
      downEdgeMult α w ab.1 ab.2 = p := by
  rw [Finset.sum_subset (Finset.subset_univ _) fun ab _ hnot ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeMult_apply] at hnot
    omega, Fintype.sum_prod_type]; exact sum_downEdgeMult α w

private lemma isTree_gluedGraph_iff_card_active {p s r : ℕ} (hp : 1 ≤ p)
    {α : Fin p → Fin s} {w : Fin p → Fin r} (hα : Function.Surjective α)
    (hw : Function.Surjective w) : (gluedGraph α w).IsTree ↔
      (Finset.univ.filter fun ab : Fin s × Fin r ↦ 0 < edgeMult α w ab.1 ab.2).card + 1 =
        s + r := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card, card_edgeFinset_gluedGraph, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact and_iff_right (connected_gluedGraph hp hα hw)

/-- For `α ∈ C_{s, p}` and `w ∈ C_{p + 1 - s, p}`, the graph `g(w, α)` belongs to $\Delta_1$ if
and only if `kerPartition α` is noncrossing and `kerPartition w` is its Kreweras complement. -/
theorem inDelta1_iff_isNoncrossing_and_kreweras {p s : ℕ} {α : Fin p → Fin s}
    {w : Fin p → Fin (p + 1 - s)} (hp : 1 ≤ p) (hα : α ∈ canonicalSeqs s p)
    (hw : w ∈ canonicalSeqs (p + 1 - s) p) :
    InDelta1 α w ↔
      (kerPartition α).IsNoncrossing ∧ kerPartition w = (kerPartition α).kreweras := by
  have hs_le : s ≤ p := (bounds_of_mem_canonicalSeqs hp hα).2
  have hc_α := card_parts_kerPartition_of_mem_canonicalSeqs hα
  have hc_w := card_parts_kerPartition_of_mem_canonicalSeqs hw; constructor
  · intro h1; obtain ⟨hpair, _⟩ := inDelta1_iff.mp h1
    obtain ⟨τ, hατ, hwτ⟩ := exists_perm_of_downEdgeMult_eq_upEdgeMult (fun a b ↦ (hpair a b).1)
    have hc_τ : p + 1 - s ≤ TauCeti.orbitCount τ := by
      classical
      exact hc_w ▸ (card_parts_le_of_le (ofSetoid_sameCycle_le_kerPartition hwτ)).trans_eq
        (card_parts_ofSetoid_sameCycle τ)
    obtain ⟨π, hπ_α, hπ_w, hle_α, hle_w, _, hsum⟩ :=
      geodesic_partition_of_perm hp τ hατ hwτ (by omega)
    have hπ_eq := Finpartition.eq_of_le_of_card_parts_le hπ_α (by omega)
    have hk_eq := Finpartition.eq_of_le_of_card_parts_le hπ_w (by omega)
    exact ⟨hπ_eq ▸ π.2, (hπ_eq ▸ hk_eq).symm⟩
  · rintro ⟨hnc, hker⟩; let P := kerPartition α
    let π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)) := ⟨P, hnc⟩
    let σ := P.formPerm; let τ := P.kreweras.formPerm
    have hστ (u : Fin p) : σ (τ u) = finRotate p u := by
      change (σ * τ) u = finRotate p u; have hτ_eq : τ = σ⁻¹ * finRotate p := by
        change P.kreweras.formPerm = _; rw [← TauCeti.NoncrossingPartition.coe_kreweras π]
        exact TauCeti.NoncrossingPartition.formPerm_kreweras π
      rw [hτ_eq, ← mul_assoc, mul_inv_cancel, one_mul]
    have hασ (u : Fin p) : α (σ u) = α u := ((mem_part_kerPartition_iff α u (σ u)).mp
      (P.formPerm_apply_mem_part (Finset.mem_univ u))).symm
    have hwτ (u : Fin p) : w (τ u) = w u := ((mem_part_kerPartition_iff w u (τ u)).mp
      (hker.symm ▸ P.kreweras.formPerm_apply_mem_part (Finset.mem_univ u))).symm
    have hατ (u : Fin p) : α (τ u) = α (finRotate p u) := by rw [← hστ u, hασ]
    have hbal (a : Fin s) (b : Fin (p + 1 - s)) : downEdgeMult α w a b = upEdgeMult α w a b := by
      rw [downEdgeMult_def, upEdgeMult_def]; refine Eq.symm (Finset.card_bij (fun u _ ↦ τ u)
        (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hατ u).trans (Finset.mem_filter.mp hu).2.2,
          (hwτ u).trans (Finset.mem_filter.mp hu).2.1⟩)
        (fun _ _ _ _ h ↦ τ.injective h) (fun v hv ↦ ⟨τ.symm v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            have h1 := hwτ (τ.symm v); have h2 := hατ (τ.symm v); rw [τ.apply_symm_apply] at h1 h2
            exact ⟨h1.symm.trans (Finset.mem_filter.mp hv).2.2,
              h2.symm.trans (Finset.mem_filter.mp hv).2.1⟩⟩, τ.apply_symm_apply v⟩))
    have nolt {x y : Fin p} (hxy : x < y) (hαxy : α x = α y) (hwxy : w x = w y) : False := by
      have hyK : y ∈ P.kreweras.part x := by rw [← hker, mem_part_kerPartition_iff]; exact hwxy
      have hprop := (Finpartition.mem_part_kreweras_iff.mp hyK).2.2 y x
        ((mem_part_kerPartition_iff α y x).mpr hαxy.symm)
      rw [Set.uIoc_of_le hxy.le] at hprop; exact (hprop ⟨hxy, le_rfl⟩).1.ne rfl
    have hle1 (a : Fin s) (b : Fin (p + 1 - s)) : downEdgeMult α w a b ≤ 1 := by
      rw [downEdgeMult_def]; refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
      have h1 := (Finset.mem_filter.mp hu₁).2.1.trans (Finset.mem_filter.mp hu₂).2.1.symm
      have h2 := (Finset.mem_filter.mp hu₁).2.2.trans (Finset.mem_filter.mp hu₂).2.2.symm
      rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt <;>
        [exact False.elim (nolt hlt h1 h2); rfl; exact False.elim (nolt hgt h1.symm h2.symm)]
    rw [inDelta1_iff, isTree_gluedGraph_iff_card_active hp (mem_canonicalSeqs_iff.mp hα).1
      (mem_canonicalSeqs_iff.mp hw).1]; refine ⟨fun a b ↦ ⟨hbal a b, hle1 a b⟩, ?_⟩
    let S := Finset.univ.filter fun ab : Fin s × Fin (p + 1 - s) ↦ 0 < edgeMult α w ab.1 ab.2
    have hS_sum := sum_active_downEdgeMult α w
    have hS_card : ∑ ab ∈ S, downEdgeMult α w ab.1 ab.2 = S.card :=
      (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℕ)) fun ab hab ↦ by
        have hpos := (Finset.mem_filter.mp hab).2; rw [edgeMult_apply, ← hbal ab.1 ab.2] at hpos
        have := hle1 ab.1 ab.2; omega).trans (by simp)
    change S.card + 1 = s + (p + 1 - s); change ∑ ab ∈ S, downEdgeMult α w ab.1 ab.2 = p at hS_sum
    omega

/-- For any canonical `s`-sequence `α` of positive length `p`, there is at most one canonical row
sequence `w` whose graph `g(w, α)` belongs to $\Delta_1$. -/
theorem card_delta1Seqs_le_one {p s : ℕ} {α : Fin p → Fin s}
    (hp : 1 ≤ p) (hα : α ∈ canonicalSeqs s p) : (delta1Seqs p s α).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  obtain ⟨hc₁, hd₁⟩ := mem_delta1Seqs_iff.mp hw₁; obtain ⟨hc₂, hd₂⟩ := mem_delta1Seqs_iff.mp hw₂
  rw [← seqOfPartition_kerPartition hc₁, ← seqOfPartition_kerPartition hc₂]
  congr 1; exact (((inDelta1_iff_isNoncrossing_and_kreweras hp hα hc₁).mp hd₁).2).trans
    (((inDelta1_iff_isNoncrossing_and_kreweras hp hα hc₂).mp hd₂).2).symm

/-- For `1 ≤ p`, a sequence `α` belongs to $\mathcal{C}_{s,p}^{(1)}$ if and only if `α` is a
canonical `s`-sequence whose kernel partition is noncrossing. -/
theorem mem_canonicalTreeSeqs_iff_isNoncrossing {s p : ℕ} {α : Fin p → Fin s} (hp : 1 ≤ p) :
    α ∈ canonicalTreeSeqs s p ↔ α ∈ canonicalSeqs s p ∧ (kerPartition α).IsNoncrossing := by
  rw [mem_canonicalTreeSeqs_iff]; refine ⟨fun ⟨hα, w, hw⟩ ↦ ?_, fun ⟨hα, hnc⟩ ↦ ⟨hα, ?_⟩⟩
  · obtain ⟨hwc, hwd⟩ := mem_delta1Seqs_iff.mp hw
    exact ⟨hα, ((inDelta1_iff_isNoncrossing_and_kreweras hp hα hwc).mp hwd).1⟩
  · have hsum := hnc.card_parts_add_card_parts_kreweras ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    rw [card_parts_kerPartition_of_mem_canonicalSeqs hα, Finset.card_univ,
      Fintype.card_fin] at hsum
    have hK : (kerPartition α).kreweras.parts.card = p + 1 - s := by omega
    have hwc := seqOfPartition_mem_canonicalSeqs (kerPartition α).kreweras hK
    exact ⟨seqOfPartition (kerPartition α).kreweras hK, mem_delta1Seqs_iff.mpr ⟨hwc,
      (inDelta1_iff_isNoncrossing_and_kreweras hp hα hwc).mpr
        ⟨hnc, kerPartition_seqOfPartition _ hK⟩⟩⟩

/-- Every `α ∈ C_{s,p}^{(1)}` of positive length `p` admits a unique canonical $\Delta_1$ partner
sequence. -/
theorem card_delta1Seqs_eq_one_of_mem_canonicalTreeSeqs {p s : ℕ} {α : Fin p → Fin s}
    (hp : 1 ≤ p) (hα : α ∈ canonicalTreeSeqs s p) : (delta1Seqs p s α).card = 1 :=
  le_antisymm (card_delta1Seqs_le_one hp (mem_canonicalTreeSeqs_iff.mp hα).1)
    (Finset.card_pos.mpr (mem_canonicalTreeSeqs_iff.mp hα).2)

/-- Product form `p * |C_{s,p}^{(1)}| = p.choose (s - 1) * p.choose s` of the Narayana count for
canonical tree sequences when `1 ≤ s`. -/
theorem mul_card_canonicalTreeSeqs {s p : ℕ} (hs : 1 ≤ s) :
    p * (canonicalTreeSeqs s p).card = p.choose (s - 1) * p.choose s := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [Nat.choose_eq_zero_of_lt (show 0 < s by omega)]
  · have hbij : (canonicalTreeSeqs s p).card =
        (Finset.univ.filter fun π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)) ↦
          π.1.parts.card = (s - 1) + 1).card := by
      refine Finset.card_bij
        (fun α hα ↦ ⟨kerPartition α, ((mem_canonicalTreeSeqs_iff_isNoncrossing hp).mp hα).2⟩)
        (fun α hα ↦ by
          have := card_parts_kerPartition_of_mem_canonicalSeqs
            ((mem_canonicalTreeSeqs_iff_isNoncrossing hp).mp hα).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun α₁ hα₁ α₂ hα₂ heq ↦ by
          have hc₁ := ((mem_canonicalTreeSeqs_iff_isNoncrossing hp).mp hα₁).1
          have hc₂ := ((mem_canonicalTreeSeqs_iff_isNoncrossing hp).mp hα₂).1
          have hP : kerPartition α₁ = kerPartition α₂ := Subtype.ext_iff.mp heq
          rw [← seqOfPartition_kerPartition hc₁, ← seqOfPartition_kerPartition hc₂]; congr 1)
        (fun π hπ ↦ by
          have hcard : π.1.parts.card = s := by have := (Finset.mem_filter.mp hπ).2; omega
          have hαc := seqOfPartition_mem_canonicalSeqs π.1 hcard
          have hαk := kerPartition_seqOfPartition π.1 hcard
          exact ⟨seqOfPartition π.1 hcard, (mem_canonicalTreeSeqs_iff_isNoncrossing hp).mpr
            ⟨hαc, by rw [hαk]; exact π.2⟩, Subtype.ext hαk⟩)
    rw [hbij, TauCeti.NoncrossingPartition.card_fin_mul_card_parts_eq p (s - 1),
      show s - 1 + 1 = s by omega, mul_comm]

/-- Exact cardinality `p.choose (s - 1) * p.choose s / p` of $\mathcal{C}_{s,p}^{(1)}$ for
`1 ≤ p` and `1 ≤ s`. -/
theorem card_canonicalTreeSeqs {s p : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) :
    (canonicalTreeSeqs s p).card = p.choose (s - 1) * p.choose s / p := by
  rw [← mul_card_canonicalTreeSeqs hs, mul_comm, Nat.mul_div_cancel _ hp]

/-- Real-cast Narayana formula `|C_{s,p}^{(1)}| = p⁻¹ * C(p, s - 1) * C(p, s)` for `1 ≤ p` and
`1 ≤ s`. -/
theorem card_canonicalTreeSeqs_cast_real {s p : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) :
    ((canonicalTreeSeqs s p).card : ℝ) =
      (p : ℝ)⁻¹ * (p.choose (s - 1) : ℝ) * (p.choose s : ℝ) := by
  have hmul : (p : ℝ) * ((canonicalTreeSeqs s p).card : ℝ) =
      (p.choose (s - 1) : ℝ) * (p.choose s : ℝ) := by
    exact_mod_cast mul_card_canonicalTreeSeqs (p := p) hs
  rw [mul_assoc, ← hmul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-! ### Alternating-subsequence obstruction, counterexample remark, and $\Delta_3$ pairing -/

/-- No canonical sequence containing an alternating four-term subsequence `t₁, t₂, t₁, t₂` with
`t₁ ≠ t₂` at indices `j₁ < j₂ < j₁' < j₂'` can belong to $\mathcal{C}_{s,p}^{(1)}$. -/
theorem not_mem_canonicalTreeSeqs_of_alternating {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) {t₁ t₂ : Fin s} {j₁ j₂ j₁' j₂' : Fin p}
    (hne : t₁ ≠ t₂) (h₁₂ : j₁ < j₂) (h₂₁ : j₂ < j₁') (h₁₂' : j₁' < j₂')
    (hj₁ : α j₁ = t₁) (hj₁' : α j₁' = t₁) (hj₂ : α j₂ = t₂) (hj₂' : α j₂' = t₂) :
    α ∉ canonicalTreeSeqs s p := by
  intro hmem; have hp : 1 ≤ p := Nat.one_le_of_lt j₁.isLt
  obtain ⟨_, w, hw⟩ := mem_canonicalTreeSeqs_iff.mp hmem
  obtain ⟨hwc, hwd⟩ := mem_delta1Seqs_iff.mp hw
  have hnc := ((inDelta1_iff_isNoncrossing_and_kreweras hp hα hwc).mp hwd).1
  have hp₁ := ((kerPartition α).part_eq_of_mem ((kerPartition α).part_mem.2 (Finset.mem_univ _))
    ((mem_part_kerPartition_iff α j₁ j₁').mpr (hj₁.trans hj₁'.symm))).symm
  have hp₂ := ((kerPartition α).part_eq_of_mem ((kerPartition α).part_mem.2 (Finset.mem_univ _))
    ((mem_part_kerPartition_iff α j₂ j₂').mpr (hj₂.trans hj₂'.symm))).symm
  have heq_part := hnc.part_eq_part (Finset.mem_univ j₁) (Finset.mem_univ j₂) hp₁ hp₂ h₁₂ h₂₁ h₁₂'
  have hj₂_mem : j₂ ∈ (kerPartition α).part j₁ :=
    heq_part ▸ (kerPartition α).mem_part (Finset.mem_univ j₂)
  rw [mem_part_kerPartition_iff, hj₁, hj₂] at hj₂_mem; exact hne hj₂_mem

/-- Explicit four-step example showing that `![0, 1, 0, 1]` and `![0, 1, 1, 1]` in
`canonicalSeqs 2 4` share identical characteristic sequences `u = ![1, 0, 0, 0]` and
`d = ![0, 0, 0, -1]` satisfying `SatisfiesCharRestriction`, while `![0, 1, 0, 1]` belongs to
`canonicalSeqs 2 4 \ canonicalTreeSeqs 2 4` (with self-graph in $\Delta_3$) and `![0, 1, 1, 1]`
belongs to `canonicalTreeSeqs 2 4`. -/
theorem remark_charRestriction_not_sufficient :
    let α : Fin 4 → Fin 2 := ![0, 1, 0, 1]; let α' : Fin 4 → Fin 2 := ![0, 1, 1, 1]
    α ∈ canonicalSeqs 2 4 ∧ α' ∈ canonicalSeqs 2 4 ∧
      upCharSeq α = ![1, 0, 0, 0] ∧ downCharSeq α = ![0, 0, 0, -1] ∧
      upCharSeq α' = upCharSeq α ∧ downCharSeq α' = downCharSeq α ∧
      SatisfiesCharRestriction α ∧ InDelta3 α (![0, 1, 0, 1] : Fin 4 → Fin 2) ∧
      α ∉ canonicalTreeSeqs 2 4 ∧ α' ∈ canonicalTreeSeqs 2 4 := by
  let α : Fin 4 → Fin 2 := ![0, 1, 0, 1]; let α' : Fin 4 → Fin 2 := ![0, 1, 1, 1]
  have hcan (β : Fin 4 → Fin 2) (h0 : β 0 = 0) (h1 : β 1 = 1) : β ∈ canonicalSeqs 2 4 :=
    mem_canonicalSeqs_iff.mpr ⟨fun t ↦ by fin_cases t <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩],
      fun _ ↦ congrArg Fin.val h0, fun u _ ↦ by have := (β u).isLt; omega⟩
  have hα_can := hcan α rfl rfl; have hα'_can := hcan α' rfl rfl
  have hu_α : upCharSeq α = ![1, 0, 0, 0] := by
    funext i; rw [upCharSeq_def]; fin_cases i <;> decide
  have hd_α : downCharSeq α = ![0, 0, 0, -1] := by
    funext i; rw [downCharSeq_def]; fin_cases i <;> decide
  have h3 : InDelta3 α α := inDelta3_iff.mpr
    ⟨fun a b ↦ by rw [downEdgeMult_def, upEdgeMult_def]; fin_cases a <;> fin_cases b <;> decide,
      connected_gluedGraph (by omega) (mem_canonicalSeqs_iff.mp hα_can).1
        (mem_canonicalSeqs_iff.mp hα_can).1, fun hacyc ↦ by
        have hbal := downEdgeMult_eq_upEdgeMult_of_isAcyclic hacyc (0 : Fin 2) (0 : Fin 2)
        rw [downEdgeMult_def, upEdgeMult_def] at hbal; exact absurd hbal (by decide), rfl⟩
  have hα'_tree : α' ∈ canonicalTreeSeqs 2 4 :=
    (mem_canonicalTreeSeqs_iff_isNoncrossing (by omega)).mpr
      ⟨hα'_can, Finpartition.isNoncrossing_iff_part.mpr fun a _ b _ c hc d _ hab hbc hcd ↦ by
        rw [show a = 0 from Fin.ext (show a.val = 0 by omega),
          show c = 2 from Fin.ext (show c.val = 2 by omega), mem_part_kerPartition_iff] at hc
        exact absurd hc (by decide)⟩
  exact ⟨hα_can, hα'_can, hu_α, hd_α,
    by rw [hu_α]; funext i; rw [upCharSeq_def]; fin_cases i <;> decide,
    by rw [hd_α]; funext i; rw [downCharSeq_def]; fin_cases i <;> decide,
    satisfiesCharRestriction_of_mem_canonicalSeqs hα_can, h3,
    not_mem_canonicalTreeSeqs_of_alternating hα_can (t₁ := 0) (t₂ := 1) (j₁ := 0) (j₂ := 1)
      (j₁' := 2) (j₂' := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl,
    hα'_tree⟩

private lemma orderIso_finRotate_of_next {p p' : ℕ} {T : Finset (Fin p)}
    (e : Fin p' ≃o T) (i : Fin p') {t₀ : Fin p} (ht₀ : t₀ ∈ T) (hlt : (e i).1 < t₀)
    (hmin : ∀ z ∈ T, (e i).1 < z → t₀ ≤ z) : (e (finRotate p' i)).1 = t₀ := by
  have hi_lt : i < e.symm ⟨t₀, ht₀⟩ := by rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hlt
  have hi_succ : i.val + 1 < p' := lt_of_le_of_lt hi_lt (e.symm ⟨t₀, ht₀⟩).isLt
  rw [show finRotate p' i = ⟨i.val + 1, hi_succ⟩ from Fin.ext (finRotate_val_of_lt i hi_succ)]
  have hle : (e ⟨i.val + 1, hi_succ⟩).1 ≤ (e (e.symm ⟨t₀, ht₀⟩)).1 := e.monotone (hi_lt : _ ≤ _)
  rw [e.apply_symm_apply] at hle; exact le_antisymm hle
    (hmin _ (e ⟨i.val + 1, hi_succ⟩).2 (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))))

private lemma orderIso_finRotate_of_max {p p' : ℕ} {T : Finset (Fin p)}
    (e : Fin p' ≃o T) (i : Fin p') {t₀ : Fin p} (ht₀ : t₀ ∈ T)
    (hmax : ∀ z ∈ T, z ≤ (e i).1) (hbot : ∀ z ∈ T, t₀ ≤ z) : (e (finRotate p' i)).1 = t₀ := by
  have hp'_pos : 1 ≤ p' := Nat.one_le_of_lt i.isLt; have hi_last : i.val + 1 = p' := by
    have : p' - 1 ≤ i.val :=
      e.le_iff_le.mp (hmax (e ⟨p' - 1, by omega⟩).1 (e ⟨p' - 1, by omega⟩).2)
    omega
  rw [show finRotate p' i = ⟨0, hp'_pos⟩ from Fin.ext (finRotate_val_of_eq i hi_last)]
  have hle : (e ⟨0, hp'_pos⟩).1 ≤ (e (e.symm ⟨t₀, ht₀⟩)).1 :=
    e.monotone (Fin.le_def.mpr (Nat.zero_le _))
  rw [e.apply_symm_apply] at hle; exact le_antisymm hle (hbot _ (e ⟨0, hp'_pos⟩).2)

private lemma downEdgeMult_eq_upEdgeMult_of_isNoncrossing_of_even :
    ∀ (n p s r : ℕ) (_hp : 1 ≤ p) (α : Fin p → Fin s) (w : Fin p → Fin r),
      (kerPartition α).parts.card = n → (kerPartition α).IsNoncrossing →
      (∀ a b, Even (downEdgeMult α w a b + upEdgeMult α w a b)) →
      ∀ a b, downEdgeMult α w a b = upEdgeMult α w a b := by
  intro n; induction n with
  | zero => intro p _ _ hp α _ hcard _ _
            have := Finset.card_pos.mpr ⟨_, (kerPartition α).part_mem.2 (Finset.mem_univ ⟨0, hp⟩)⟩
            omega
  | succ m ih =>
    intro p s r hp α w hcard hnc heven; let P := kerPartition α; let u₀ : Fin p := ⟨0, hp⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hconst (u : Fin p) : α u = α u₀ := by
        obtain ⟨C, hC⟩ := Finset.card_eq_one.mp hcard; have hp_eq : P.part u₀ = P.part u :=
          (Finset.mem_singleton.mp (hC ▸ P.part_mem.2 (Finset.mem_univ u₀))).trans
            (Finset.mem_singleton.mp (hC ▸ P.part_mem.2 (Finset.mem_univ u))).symm
        exact ((mem_part_kerPartition_iff α u₀ u).mp
          (hp_eq ▸ P.mem_part (Finset.mem_univ u))).symm
      intro a b; rw [downEdgeMult_def, upEdgeMult_def]; congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hconst u, hconst (finRotate p u)]
      exact and_comm
    · let S' : Finset (Fin p) := Finset.univ \ P.part u₀; have hS'_ne : S'.Nonempty := by
        have herase : 0 < (P.parts.erase (P.part u₀)).card := by
          rw [Finset.card_erase_of_mem (P.part_mem.2 (Finset.mem_univ u₀)), hcard]; omega
        obtain ⟨C, hC⟩ := Finset.card_pos.mp herase
        obtain ⟨hC_ne, hC_mem⟩ := Finset.mem_erase.mp hC
        obtain ⟨x, hxC⟩ := P.nonempty_of_mem_parts hC_mem
        exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxu₀ ↦ hC_ne
          ((P.part_eq_of_mem hC_mem hxC).symm.trans
            (P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ u₀)) hxu₀))⟩⟩
      let P' := P.restrict (Finset.subset_univ S'); obtain ⟨B, hB_parts, hB_conv_S'⟩ :=
        (hnc.restrict (Finset.subset_univ S')).exists_interval_mem_parts hS'_ne
      obtain ⟨x₀, hx₀B⟩ := P'.nonempty_of_mem_parts hB_parts
      have hB_ne : B.Nonempty := ⟨x₀, hx₀B⟩; have hx₀S' : x₀ ∈ S' := P'.le hB_parts hx₀B
      have hx₀_not_u₀ : x₀ ∉ P.part u₀ := (Finset.mem_sdiff.mp hx₀S').2; let a₀ : Fin s := α x₀
      have hB_eq_part : B = P.part x₀ := by
        rw [(P'.part_eq_of_mem hB_parts hx₀B).symm, Finpartition.part_restrict _ _ hx₀S']
        refine Finset.inter_eq_left.mpr fun y hy ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
          fun hyu₀ ↦ hx₀_not_u₀ (((P.part_eq_of_mem
            (P.part_mem.2 (Finset.mem_univ x₀)) hy).symm.trans
              (P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ u₀)) hyu₀)) ▸
                P.mem_part (Finset.mem_univ x₀))⟩
      have hmem_B_iff (u : Fin p) : u ∈ B ↔ α u = a₀ := by
        rw [hB_eq_part, mem_part_kerPartition_iff]; simp [a₀, eq_comm]
      have hu₀_notMem_B : u₀ ∉ B := fun hu₀B ↦
        hx₀_not_u₀ (by rw [hB_eq_part, P.mem_part_comm] at hu₀B; exact hu₀B)
      have hB_conv (x y z : Fin p) (hx : x ∈ B) (hy : y ∈ B) (hxz : x < z) (hzy : z < y) :
          z ∈ B := by
        by_cases hzS' : z ∈ S'
        · exact hB_conv_S' x hx y hy z hzS' hxz hzy
        · exfalso
          have hzu₀ : z ∈ P.part u₀ := by simpa [S'] using hzS'
          have hu₀_lt_x : u₀ < x := lt_of_le_of_ne (Fin.le_def.mpr (Nat.zero_le _))
            (fun h ↦ hu₀_notMem_B (h ▸ hx))
          have hp_u₀z := (P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ u₀)) hzu₀).symm
          have hp_xy := (P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ x))
            ((mem_part_kerPartition_iff α x y).mpr
              (((hmem_B_iff x).mp hx).trans ((hmem_B_iff y).mp hy).symm))).symm
          have heq_p := hnc.part_eq_part (Finset.mem_univ u₀) (Finset.mem_univ x)
            hp_u₀z hp_xy hu₀_lt_x hxz hzy
          exact hu₀_notMem_B ((hmem_B_iff u₀).mpr (((mem_part_kerPartition_iff α u₀ x).mp
            (heq_p.symm ▸ P.mem_part (Finset.mem_univ x))).trans ((hmem_B_iff x).mp hx)))
      let j₀ : Fin p := B.min' hB_ne; let j₁ : Fin p := B.max' hB_ne
      have hj₀B : j₀ ∈ B := Finset.min'_mem B hB_ne; have hj₁B : j₁ ∈ B := Finset.max'_mem B hB_ne
      have hj₀_le_j₁ : j₀ ≤ j₁ := Finset.min'_le B j₁ hj₁B
      have hB_Icc : B = Finset.Icc j₀ j₁ := by
        ext z; rw [Finset.mem_Icc]
        refine ⟨fun hz ↦ ⟨Finset.min'_le B z hz, Finset.le_max' B z hz⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
        rcases h1.eq_or_lt with rfl | h1'
        · exact hj₀B
        · rcases h2.eq_or_lt with rfl | h2' <;>
            [exact hj₁B; exact hB_conv j₀ j₁ z hj₀B hj₁B h1' h2']
      have hj₀_pos : 0 < j₀.val := Nat.pos_of_ne_zero fun h0 ↦
        hu₀_notMem_B ((show u₀ = j₀ from Fin.ext (show 0 = j₀.val by omega)) ▸ hj₀B)
      let j_prev : Fin p := ⟨j₀.val - 1, by omega⟩
      have hjprev_val : j_prev.val = j₀.val - 1 := rfl
      have hdown_set : Finset.univ.filter (fun u : Fin p ↦ α u = a₀) =
          insert j₁ (Finset.Ico j₀ j₁) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hmem_B_iff, hB_Icc,
          Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hup_set : Finset.univ.filter (fun u : Fin p ↦ α (finRotate p u) = a₀) =
          insert j_prev (Finset.Ico j₀ j₁) := by
        ext z; rw [Finset.mem_filter, ← hmem_B_iff (finRotate p z), hB_Icc, Finset.mem_Icc,
          Finset.mem_insert, Finset.mem_Ico]; simp only [Finset.mem_univ, true_and]
        by_cases hz_lt : z.val + 1 < p
        · simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff, finRotate_val_of_lt z hz_lt, hjprev_val]
          have : j₀.val ≤ j₁.val := hj₀_le_j₁; omega
        · rw [show finRotate p z = u₀ from Fin.ext (finRotate_val_of_eq z (by omega))]
          refine iff_of_false (fun ⟨h1, _⟩ ↦ by have : j₀.val ≤ 0 := h1; omega) fun h2 ↦ ?_
          rcases h2 with rfl | ⟨_, hlt2⟩
          · have := j₁.isLt; have : j₀.val ≤ j₁.val := hj₀_le_j₁; rw [hjprev_val] at hz_lt; omega
          · have : z.val < j₁.val := hlt2; have := j₁.isLt; omega
      have hcard_d (b : Fin r) : downEdgeMult α w a₀ b =
          ((Finset.Ico j₀ j₁).filter (w · = b)).card + (if w j₁ = b then 1 else 0) := by
        rw [downEdgeMult_def, show (Finset.univ.filter fun u : Fin p ↦ α u = a₀ ∧ w u = b) =
          (Finset.univ.filter (fun u : Fin p ↦ α u = a₀)).filter (w · = b) by ext u; simp,
          hdown_set, Finset.filter_insert]
        have hnot : j₁ ∉ (Finset.Ico j₀ j₁).filter (w · = b) := by simp
        split_ifs <;> [rw [Finset.card_insert_of_notMem hnot]; omega]
      have hcard_u (b : Fin r) : upEdgeMult α w a₀ b =
          ((Finset.Ico j₀ j₁).filter (w · = b)).card + (if w j_prev = b then 1 else 0) := by
        rw [upEdgeMult_def, show (Finset.univ.filter fun u : Fin p ↦ w u = b ∧
            α (finRotate p u) = a₀) =
          (Finset.univ.filter (fun u : Fin p ↦ α (finRotate p u) = a₀)).filter (w · = b) by
          ext u; simp [and_comm], hup_set, Finset.filter_insert]
        have hnot : j_prev ∉ (Finset.Ico j₀ j₁).filter (w · = b) := fun h ↦ by
          have : j₀.val ≤ j_prev.val := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1; omega
        split_ifs <;> [rw [Finset.card_insert_of_notMem hnot]; omega]
      have hw_endpoints : w j_prev = w j₁ := by
        by_contra hne; obtain ⟨k, hk⟩ := heven a₀ (w j₁)
        have hd1 := hcard_d (w j₁); simp only [↓reduceIte] at hd1
        have hu1 := hcard_u (w j₁); simp only [hne, ↓reduceIte] at hu1; omega
      let T : Finset (Fin p) := Finset.univ \ B
      have hu₀T : u₀ ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₀, hu₀_notMem_B⟩
      have hT_mem_iff (z : Fin p) : z ∈ T ↔ z < j₀ ∨ j₁ < z := by
        rw [Finset.mem_sdiff, hB_Icc, Finset.mem_Icc]
        simp only [Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]; omega
      let p' : ℕ := T.card; have hp' : 1 ≤ p' := Finset.card_pos.mpr ⟨u₀, hu₀T⟩
      let e : Fin p' ≃o T := T.orderIsoOfFin rfl; let α' : Fin p' → Fin s := fun i ↦ α (e i).1
      let w' : Fin p' → Fin r := fun i ↦ w (e i).1
      have hα'_ne (i : Fin p') : α' i ≠ a₀ := fun heq ↦
        (Finset.mem_sdiff.mp (e i).2).2 ((hmem_B_iff _).mpr heq)
      let φ : Fin p' → Fin p := fun i ↦ if (e i).1 = j_prev then j₁ else (e i).1
      have hφ_cases (i : Fin p') :
          (φ i = j₁ ∧ (e i).1 = j_prev) ∨ (φ i = (e i).1 ∧ (e i).1 ≠ j_prev) := by
        dsimp [φ]; split_ifs with h <;> [exact Or.inl ⟨rfl, h⟩; exact Or.inr ⟨rfl, h⟩]
      have he_rot (i : Fin p') : (e (finRotate p' i)).1 = finRotate p (φ i) := by
        have hei_T := (hT_mem_iff (e i).1).mp (e i).2
        have hj₀1_val : j₀.val ≤ j₁.val := hj₀_le_j₁
        by_cases hφ_lt : (φ i).val + 1 < p
        · let t₀ : Fin p := ⟨(φ i).val + 1, hφ_lt⟩
          have ht₀_val : t₀.val = (φ i).val + 1 := rfl
          rw [show finRotate p (φ i) = t₀ from Fin.ext (finRotate_val_of_lt (φ i) hφ_lt)]
          have ht₀T : t₀ ∈ T := by
            rw [hT_mem_iff]; rcases hφ_cases i with ⟨hφ1, _⟩ | ⟨hφ1, hne_p⟩
            · exact Or.inr (Fin.lt_def.mpr (by rw [ht₀_val, hφ1]; omega))
            · rcases hei_T with h1 | h2
              · have : (e i).1.val ≠ j₀.val - 1 := fun hv ↦ hne_p (Fin.ext hv)
                have : (e i).1.val < j₀.val := h1
                exact Or.inl (Fin.lt_def.mpr (by rw [ht₀_val, hφ1]; omega))
              · have : j₁.val < (e i).1.val := h2
                exact Or.inr (Fin.lt_def.mpr (by rw [ht₀_val, hφ1]; omega))
          have hlt_t₀ : (e i).1 < t₀ := by
            rcases hφ_cases i with ⟨hφ1, hei⟩ | ⟨hφ1, _⟩ <;>
              exact Fin.lt_def.mpr (by simp only [*]; omega)
          refine orderIso_finRotate_of_next e i ht₀T hlt_t₀ fun z hzT hlt ↦ ?_
          rcases hφ_cases i with ⟨hφ1, hei⟩ | ⟨hφ1, _⟩
          · rcases (hT_mem_iff z).mp hzT with h1 | h2
            · have : j_prev.val < z.val := hei ▸ hlt; have : z.val < j₀.val := h1; omega
            · have : j₁.val < z.val := h2; exact Fin.le_def.mpr (by rw [ht₀_val, hφ1]; omega)
          · have : (e i).1.val < z.val := hlt; exact Fin.le_def.mpr (by rw [ht₀_val, hφ1]; omega)
        · rw [show finRotate p (φ i) = u₀ from Fin.ext (finRotate_val_of_eq (φ i) (by omega))]
          refine orderIso_finRotate_of_max e i hu₀T (fun z hzT ↦ ?_)
            (fun _ _ ↦ Fin.le_def.mpr (Nat.zero_le _))
          rcases hφ_cases i with ⟨hφ1, hei⟩ | ⟨hφ1, _⟩
          · rw [hφ1] at hφ_lt; rw [hei]; rcases (hT_mem_iff z).mp hzT with h1 | h2
            · have : z.val < j₀.val := h1; exact Fin.le_def.mpr (by omega)
            · have : j₁.val < z.val := h2; have := z.isLt; omega
          · rw [hφ1] at hφ_lt; have := z.isLt; exact Fin.le_def.mpr (by omega)
      have hd_eq {a : Fin s} (ha : a ≠ a₀) (b : Fin r) :
          downEdgeMult α' w' a b = downEdgeMult α w a b := by
        rw [downEdgeMult_def, downEdgeMult_def]; refine Finset.card_bij (fun i _ ↦ (e i).1)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun u hu ↦ ?_)
        obtain ⟨hau, hbu⟩ := (Finset.mem_filter.mp hu).2
        have huT : u ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
          fun huB ↦ ha (hau.symm.trans ((hmem_B_iff u).mp huB))⟩
        exact ⟨e.symm ⟨u, huT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [α', w', hau, hbu]⟩, by simp⟩
      have hu_eq {a : Fin s} (ha : a ≠ a₀) (b : Fin r) :
          upEdgeMult α' w' a b = upEdgeMult α w a b := by
        rw [upEdgeMult_def, upEdgeMult_def]; have hφ_pair (i : Fin p') :
            w (φ i) = w' i ∧ α (finRotate p (φ i)) = α' (finRotate p' i) :=
          ⟨by dsimp [φ, w']; split_ifs with hip <;> [rw [hip, hw_endpoints]; rfl],
            (congrArg α (he_rot i)).symm⟩
        refine Finset.card_bij (fun i _ ↦ φ i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hφ_pair i).1.trans (Finset.mem_filter.mp hi).2.1,
            (hφ_pair i).2.trans (Finset.mem_filter.mp hi).2.2⟩)
          (fun i₁ _ i₂ _ hφeq ↦ ?_) (fun u hu ↦ ?_)
        · dsimp [φ] at hφeq; have hj₁_not_T : j₁ ∉ T := fun hT ↦ (Finset.mem_sdiff.mp hT).2 hj₁B
          split_ifs at hφeq with h1 h2 h2
          · exact e.injective (Subtype.ext (h1.trans h2.symm))
          · exact False.elim (hj₁_not_T (hφeq ▸ (e i₂).2))
          · exact False.elim (hj₁_not_T (hφeq.symm ▸ (e i₁).2))
          · exact e.injective (Subtype.ext hφeq)
        · obtain ⟨hwu, hαu⟩ := (Finset.mem_filter.mp hu).2
          have hrot_not_B : finRotate p u ∉ B := fun hrB ↦
            ha (hαu.symm.trans ((hmem_B_iff _).mp hrB))
          have hu_ne_prev : u ≠ j_prev := fun hup ↦ hrot_not_B (by
            rw [hup, show finRotate p j_prev = j₀ from Fin.ext
              ((finRotate_val_of_lt j_prev (by omega)).trans (by omega))]; exact hj₀B)
          let v : Fin p := if u = j₁ then j_prev else u; have hvT : v ∈ T := by
            dsimp [v]; split_ifs with huj₁
            · exact (hT_mem_iff j_prev).mpr (Or.inl (Fin.lt_def.mpr (by omega)))
            · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB ↦ hrot_not_B ?_⟩
              obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hB_Icc ▸ huB)
              have hlt2 : u < j₁ := lt_of_le_of_ne h2 huj₁
              have hrv := finRotate_val_of_lt u (by have : u.val < j₁.val := hlt2; omega)
              rw [hB_Icc, Finset.mem_Icc]; have : j₀.val ≤ u.val := h1
              have : u.val < j₁.val := hlt2
              exact ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
          let i₀ := e.symm ⟨v, hvT⟩; have hφ_i₀ : φ i₀ = u := by
            have hv_eq : (e i₀).1 = v := by simp [i₀]
            by_cases huj₁ : u = j₁ <;> simp [φ, hv_eq, v, huj₁, hu_ne_prev]
          refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hφ_i₀⟩
          rw [← (hφ_pair i₀).1, ← (hφ_pair i₀).2, hφ_i₀]; exact ⟨hwu, hαu⟩
      have hcard_α' : (kerPartition α').parts.card = m := by
        rw [card_parts_kerPartition, seqDistinctCount_apply]
        rw [card_parts_kerPartition, seqDistinctCount_apply] at hcard
        have himg : Finset.univ.image α' = (Finset.univ.image α).erase a₀ := by
          ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, α']
          refine ⟨fun ⟨i, hi⟩ ↦ ⟨hi ▸ hα'_ne i, ⟨(e i).1, hi⟩⟩, fun ⟨hne, u, hu⟩ ↦ ?_⟩
          have huT : u ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
            fun huB ↦ hne (hu.symm.trans ((hmem_B_iff u).mp huB))⟩
          exact ⟨e.symm ⟨u, huT⟩, by simp [hu]⟩
        rw [himg, Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨x₀, Finset.mem_univ x₀, rfl⟩),
          hcard]; omega
      have hnc_α' : (kerPartition α').IsNoncrossing := by
        rw [Finpartition.isNoncrossing_iff_part]; intro i₁ _ i₂ _ i₃ hi₃ i₄ hi₄ h12 h23 h34
        rw [mem_part_kerPartition_iff] at hi₃ hi₄
        have hp13 := (P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ _))
          ((mem_part_kerPartition_iff α _ _).mpr hi₃)).symm
        have hp24 := (P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ _))
          ((mem_part_kerPartition_iff α _ _).mpr hi₄)).symm
        have heq_p := hnc.part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)
          hp13 hp24 (e.strictMono h12) (e.strictMono h23) (e.strictMono h34)
        have hmem : (e i₂).1 ∈ P.part (e i₁).1 := heq_p ▸ P.mem_part (Finset.mem_univ _)
        exact ((kerPartition α').part_eq_of_mem ((kerPartition α').part_mem.2 (Finset.mem_univ _))
          ((mem_part_kerPartition_iff α' i₁ i₂).mpr
            ((mem_part_kerPartition_iff α _ _).mp hmem))).symm
      have heven' (a : Fin s) (b : Fin r) :
          Even (downEdgeMult α' w' a b + upEdgeMult α' w' a b) := by
        by_cases ha : a = a₀
        · subst ha; rw [downEdgeMult_def, upEdgeMult_def,
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ hα'_ne i h.1),
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ hα'_ne _ h.2)]
          exact Even.zero
        · rw [hd_eq ha b, hu_eq ha b]; exact heven a b
      have hih := ih p' s r hp' α' w' hcard_α' hnc_α' heven'; intro a b; by_cases ha : a = a₀
      · subst ha; rw [hcard_d b, hcard_u b, hw_endpoints]
      · rw [← hd_eq ha b, ← hu_eq ha b, hih a b]

/-- For any `α ∈ C_{s,p}^{(1)}` of positive length `p`, every graph `g(w, α)` in $\Delta_3$ has
paired down and up edges of multiplicity at most `1` on every vertex pair. -/
theorem inDelta3_paired_of_mem_canonicalTreeSeqs {p s r : ℕ} {α : Fin p → Fin s}
    {w : Fin p → Fin r} (hp : 1 ≤ p) (hα : α ∈ canonicalTreeSeqs s p) (h3 : InDelta3 α w) :
    ∀ a b, downEdgeMult α w a b = upEdgeMult α w a b ∧ downEdgeMult α w a b ≤ 1 := by
  obtain ⟨h02, _⟩ := inDelta3_iff.mp h3
  obtain ⟨_, hnc⟩ := (mem_canonicalTreeSeqs_iff_isNoncrossing hp).mp hα
  have heven (a : Fin s) (b : Fin r) : Even (downEdgeMult α w a b + upEdgeMult α w a b) := by
    rcases h02 a b with h0 | h2 <;> [rw [h0]; rw [h2]] <;> [exact Even.zero; exact ⟨1, rfl⟩]
  have hbal := downEdgeMult_eq_upEdgeMult_of_isNoncrossing_of_even _ p s r hp α w rfl hnc heven
  exact fun a b ↦ ⟨hbal a b, by have := h02 a b; have := hbal a b; omega⟩

/-! ### Kreweras block-merging bijection and enumeration of $\Delta_4$ and $\Delta_3$ -/

private abbrev collapsePair {m : ℕ} (b₁ b₂ x : Fin m) : Fin m := if x = b₂ then b₁ else x

private lemma card_parts_kerPartition_collapsePair {p m : ℕ} {w₀ : Fin p → Fin m}
    (hw₀ : Function.Surjective w₀) {b₁ b₂ : Fin m} (hne : b₁ ≠ b₂) :
    (kerPartition (collapsePair b₁ b₂ ∘ w₀)).parts.card = m - 1 := by
  rw [card_parts_kerPartition, seqDistinctCount_apply]
  have himg : Finset.univ.image (collapsePair b₁ b₂ ∘ w₀) = Finset.univ.erase b₂ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase,
      Function.comp_apply, collapsePair, and_true]
    refine ⟨fun ⟨u, hu⟩ ↦ by subst hu; split_ifs with h <;> [exact hne; exact h], fun hx ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hw₀ x; exact ⟨u, by simp [hx]⟩
  rw [himg, Finset.card_erase_of_mem (Finset.mem_univ b₂), Finset.card_fin]

private lemma kreweras_le_kerPartition_of_inDelta3 {p s : ℕ} {α : Fin p → Fin s}
    {w : Fin p → Fin (p - s)} (hp : 1 ≤ p) (hα : α ∈ canonicalTreeSeqs s p)
    (hw : w ∈ delta3Seqs p s α) : (kerPartition α).kreweras ≤ kerPartition w := by
  obtain ⟨hα_can, _⟩ := (mem_canonicalTreeSeqs_iff_isNoncrossing hp).mp hα
  obtain ⟨hw_can, h3⟩ := mem_delta3Seqs_iff.mp hw
  have hs_lt : s < p := by have := bounds_of_mem_canonicalSeqs hp hw_can; omega
  have hc_α := card_parts_kerPartition_of_mem_canonicalSeqs hα_can
  have hc_w := card_parts_kerPartition_of_mem_canonicalSeqs hw_can
  have hpair := inDelta3_paired_of_mem_canonicalTreeSeqs hp hα h3
  obtain ⟨τ, hατ, hwτ⟩ := exists_perm_of_downEdgeMult_eq_upEdgeMult (fun a b ↦ (hpair a b).1)
  have hc_τ : p - s ≤ TauCeti.orbitCount τ := by
    classical
    exact hc_w ▸ (card_parts_le_of_le (ofSetoid_sameCycle_le_kerPartition hwτ)).trans_eq
      (card_parts_ofSetoid_sameCycle τ)
  obtain ⟨π, hπ_α, hπ_w, hle_α, hle_w, _, hsum⟩ :=
    geodesic_partition_of_perm hp τ hατ hwτ (by omega)
  rcases (by omega : π.1.parts.card = s ∨ π.1.kreweras.parts.card = p - s) with hcs | hck
  · exact (Finpartition.eq_of_le_of_card_parts_le hπ_α (by omega)) ▸ hπ_w
  · exact (Finpartition.eq_of_le_of_card_parts_le hπ_w (by omega)) ▸
      Finpartition.kreweras_antitone hπ_α

private lemma kreweras_le_kerPartition_of_inDelta4 {p s : ℕ} {α : Fin p → Fin s}
    {w : Fin p → Fin (p - s)} (hp : 1 ≤ p) (hα : α ∈ canonicalTreeSeqs s p)
    (hw : w ∈ delta4Seqs p s α) : (kerPartition α).kreweras ≤ kerPartition w := by
  classical
  obtain ⟨hα_can, _⟩ := (mem_canonicalTreeSeqs_iff_isNoncrossing hp).mp hα
  obtain ⟨hw_can, h4⟩ := mem_delta4Seqs_iff.mp hw
  have hs_lt : s < p := by have := bounds_of_mem_canonicalSeqs hp hw_can; omega
  have hc_α := card_parts_kerPartition_of_mem_canonicalSeqs hα_can
  have hc_w := card_parts_kerPartition_of_mem_canonicalSeqs hw_can
  obtain ⟨⟨ab₀, hab₀, _⟩, _, htree⟩ := inDelta4_iff.mp h4; obtain ⟨τ₁, hατ₁, hwτ₁⟩ :=
    exists_perm_of_downEdgeMult_eq_upEdgeMult (downEdgeMult_eq_upEdgeMult_of_isTree htree)
  obtain ⟨u₁, u₂, hu_ne, hu_set⟩ :=
    Finset.card_eq_two.mp (upEdgeMult_def α w ab₀.1 ab₀.2 ▸ hab₀.2)
  obtain ⟨hwu₁, hαu₁⟩ := (Finset.mem_filter.mp (hu_set ▸ Finset.mem_insert_self u₁ {u₂})).2
  obtain ⟨hwu₂, hαu₂⟩ := (Finset.mem_filter.mp
    (hu_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))).2
  have hle_w₁ := ofSetoid_sameCycle_le_kerPartition hwτ₁
  have hc_τ₁ : p - s ≤ TauCeti.orbitCount τ₁ :=
    hc_w ▸ (card_parts_le_of_le hle_w₁).trans_eq (card_parts_ofSetoid_sameCycle τ₁)
  have hsw {n : ℕ} (g : Fin p → Fin n) (hg : g u₁ = g u₂) (u : Fin p) :
      g (Equiv.swap u₁ u₂ u) = g u := by
    rcases eq_or_ne u u₁ with rfl | h1
    · rw [Equiv.swap_apply_left, hg.symm]
    · rcases eq_or_ne u u₂ with rfl | h2 <;>
        [rw [Equiv.swap_apply_right, hg]; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]]
  have hex_τ : ∃ τ : Equiv.Perm (Fin p),
      (∀ u, α (τ u) = α (finRotate p u)) ∧ (∀ u, w (τ u) = w u) ∧
        p + 1 - s ≤ TauCeti.orbitCount τ := by
    by_cases hsc : τ₁.SameCycle u₁ u₂
    · have horb₂ := TauCeti.orbitCount_mul_swap_of_sameCycle hu_ne hsc
      exact ⟨τ₁ * Equiv.swap u₁ u₂,
        fun u ↦ (hατ₁ _).trans (hsw (fun x ↦ α (finRotate p x)) (hαu₁.trans hαu₂.symm) u),
        fun u ↦ (hwτ₁ _).trans (hsw w (hwu₁.trans hwu₂.symm) u), by omega⟩
    · refine ⟨τ₁, hατ₁, hwτ₁, by_contra fun hlt ↦ hsc ?_⟩
      have heq_P := Finpartition.eq_of_le_of_card_parts_le hle_w₁
        (by rw [card_parts_ofSetoid_sameCycle, hc_w]; omega)
      exact Finpartition.mem_part_ofSetoid_iff_rel.mp
        (heq_P ▸ (mem_part_kerPartition_iff w u₁ u₂).mpr (hwu₁.trans hwu₂.symm))
  obtain ⟨τ, hατ, hwτ, hc_τ⟩ := hex_τ; obtain ⟨π, hπ_α, hπ_w, hle_α, _, hck_τ, hsum⟩ :=
    geodesic_partition_of_perm hp τ hατ hwτ (by omega)
  exact (Finpartition.eq_of_le_of_card_parts_le hπ_α (by omega)) ▸ hπ_w

private lemma card_subtype_ne {m : ℕ} (b : Fin m) :
    Fintype.card {x : Fin m // x ≠ b} = m - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase b) (by simp),
    Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]

private lemma exists_collapsePair_of_kerPartition_le {p m r : ℕ} (hm : r + 1 = m)
    {w₀ : Fin p → Fin m} {w : Fin p → Fin r} (hw₀ : w₀ ∈ canonicalSeqs m p)
    (hw : w ∈ canonicalSeqs r p) (hle : kerPartition w₀ ≤ kerPartition w) :
    ∃ b₁ b₂ : Fin m, b₁ < b₂ ∧ kerPartition w = kerPartition (collapsePair b₁ b₂ ∘ w₀) := by
  have hw₀_surj := (mem_canonicalSeqs_iff.mp hw₀).1
  have hw_surj := (mem_canonicalSeqs_iff.mp hw).1
  let sec : Fin m → Fin p := fun b ↦ (hw₀_surj b).choose
  have hsec (b : Fin m) : w₀ (sec b) = b := (hw₀_surj b).choose_spec
  let g : Fin m → Fin r := fun b ↦ w (sec b); have hgw₀ (u : Fin p) : g (w₀ u) = w u :=
    (mem_part_kerPartition_iff w _ u).mp (Finpartition.part_mono hle _
      ((mem_part_kerPartition_iff w₀ _ u).mpr (hsec (w₀ u))))
  have hg_surj : Function.Surjective g := fun y ↦ by
    obtain ⟨u, rfl⟩ := hw_surj y; exact ⟨w₀ u, hgw₀ u⟩
  obtain ⟨x₁, x₂, hx_ne, hgx⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp [← hm])
  obtain ⟨b₁, b₂, hlt, hgb⟩ : ∃ b₁ b₂ : Fin m, b₁ < b₂ ∧ g b₁ = g b₂ := by
    rcases lt_or_gt_of_ne hx_ne with h12 | h21 <;>
      [exact ⟨x₁, x₂, h12, hgx⟩; exact ⟨x₂, x₁, h21, hgx.symm⟩]
  let g' : {x : Fin m // x ≠ b₂} → Fin r := fun x ↦ g x.1
  have hg'_surj : Function.Surjective g' := fun y ↦ by
    obtain ⟨x, rfl⟩ := hg_surj y
    by_cases hx : x = b₂ <;> [exact ⟨⟨b₁, hlt.ne⟩, hx ▸ hgb⟩; exact ⟨⟨x, hx⟩, rfl⟩]
  have hg'_inj : Function.Injective g' := ((Fintype.bijective_iff_surjective_and_card g').mpr
    ⟨hg'_surj, by rw [card_subtype_ne, Fintype.card_fin]; omega⟩).1
  have hg_col (x : Fin m) : g (collapsePair b₁ b₂ x) = g x := by
    dsimp [collapsePair]; split_ifs with hx <;> [rw [hx, hgb]; rfl]
  have hcol_ne (x : Fin m) : collapsePair b₁ b₂ x ≠ b₂ := by
    dsimp [collapsePair]; split_ifs with hx <;> [exact hlt.ne; exact hx]
  refine ⟨b₁, b₂, hlt, Finpartition.ext_of_part fun u _ ↦ ?_⟩
  ext v; rw [mem_part_kerPartition_iff, mem_part_kerPartition_iff, Function.comp_apply,
    Function.comp_apply, ← hgw₀ u, ← hgw₀ v, ← hg_col (w₀ u), ← hg_col (w₀ v)]
  exact ⟨fun h ↦ Subtype.ext_iff.mp (hg'_inj (a₁ := ⟨_, hcol_ne _⟩) (a₂ := ⟨_, hcol_ne _⟩) h),
    fun h ↦ congrArg g h⟩

private lemma common_neighbor_unique_of_isTree {p s m : ℕ} {α : Fin p → Fin s}
    {w₀ : Fin p → Fin m} (htree : (gluedGraph α w₀).IsTree) {b₁ b₂ : Fin m} (hb : b₁ ≠ b₂)
    {a₁ a₂ : Fin s} (h11 : 0 < downEdgeMult α w₀ a₁ b₁) (h12 : 0 < downEdgeMult α w₀ a₁ b₂)
    (h21 : 0 < downEdgeMult α w₀ a₂ b₁) (h22 : 0 < downEdgeMult α w₀ a₂ b₂) : a₁ = a₂ := by
  by_contra ha_ne; let G := gluedGraph α w₀
  let p₁ : G.Walk (Sum.inl a₁) (Sum.inl a₂) := SimpleGraph.Walk.cons
    ((gluedGraph_adj_inl_inr α w₀ a₁ b₁).mpr (Nat.add_pos_left h11 _))
    (SimpleGraph.Walk.cons ((gluedGraph_adj_inr_inl α w₀ b₁ a₂).mpr (Nat.add_pos_left h21 _))
      SimpleGraph.Walk.nil)
  let p₂ : G.Walk (Sum.inl a₁) (Sum.inl a₂) := SimpleGraph.Walk.cons
    ((gluedGraph_adj_inl_inr α w₀ a₁ b₂).mpr (Nat.add_pos_left h12 _))
    (SimpleGraph.Walk.cons ((gluedGraph_adj_inr_inl α w₀ b₂ a₂).mpr (Nat.add_pos_left h22 _))
      SimpleGraph.Walk.nil)
  have hp₁ : p₁.IsPath := by rw [SimpleGraph.Walk.isPath_def]; simp [p₁, ha_ne]
  have hp₂ : p₂.IsPath := by rw [SimpleGraph.Walk.isPath_def]; simp [p₂, ha_ne]
  exact hb (Sum.inr.inj (congrArg (fun q : G.Path _ _ ↦ q.1.snd)
    ((htree.isAcyclic.subsingleton_path _ _).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)))

private lemma merged_seq_edgeMult_equiv {p s m r : ℕ} (hm : r + 1 = m)
    (α : Fin p → Fin s) (w₀ : Fin p → Fin m) {b₁ b₂ : Fin m} (hlt : b₁ < b₂)
    {w : Fin p → Fin r} (hw : Function.Surjective w)
    (hker : kerPartition w = kerPartition (collapsePair b₁ b₂ ∘ w₀)) :
    ∃ ψ : Fin r ≃ {x : Fin m // x ≠ b₂}, ∀ (a : Fin s) (c : Fin r),
      (if (ψ c).1 = b₁ then
        downEdgeMult α w a c = downEdgeMult α w₀ a b₁ + downEdgeMult α w₀ a b₂ ∧
          upEdgeMult α w a c = upEdgeMult α w₀ a b₁ + upEdgeMult α w₀ a b₂
      else downEdgeMult α w a c = downEdgeMult α w₀ a (ψ c).1 ∧
          upEdgeMult α w a c = upEdgeMult α w₀ a (ψ c).1) := by
  have hcol_ne (x : Fin m) : collapsePair b₁ b₂ x ≠ b₂ := by
    dsimp [collapsePair]; split_ifs with h <;> [exact hlt.ne; exact h]
  let sec : Fin r → Fin p := fun c ↦ (hw c).choose
  have hsec (c : Fin r) : w (sec c) = c := (hw c).choose_spec
  let φ : Fin r → {x : Fin m // x ≠ b₂} := fun c ↦ ⟨collapsePair b₁ b₂ (w₀ (sec c)), hcol_ne _⟩
  have hφw (u : Fin p) : (φ (w u)).1 = collapsePair b₁ b₂ (w₀ u) := by
    have hmem := (mem_part_kerPartition_iff w _ u).mpr (hsec (w u))
    rwa [hker, mem_part_kerPartition_iff, Function.comp_apply, Function.comp_apply] at hmem
  have hφ_inj : Function.Injective φ := fun c₁ c₂ heq ↦ by
    have hmem := (mem_part_kerPartition_iff (collapsePair b₁ b₂ ∘ w₀) (sec c₁) (sec c₂)).mpr
      (Subtype.ext_iff.mp heq)
    rwa [← hker, mem_part_kerPartition_iff, hsec, hsec] at hmem
  let ψ : Fin r ≃ {x : Fin m // x ≠ b₂} := Equiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [Fintype.card_fin, card_subtype_ne]; omega⟩)
  have hψw (u : Fin p) (c : Fin r) : w u = c ↔ collapsePair b₁ b₂ (w₀ u) = (ψ c).1 :=
    ⟨fun huc ↦ huc ▸ (hφw u).symm, fun hcol ↦ ψ.injective (Subtype.ext ((hφw u).trans hcol))⟩
  have hfilter_add (Q : Fin p → Prop) [DecidablePred Q] :
      (Finset.univ.filter fun u : Fin p ↦ Q u ∧ collapsePair b₁ b₂ (w₀ u) = b₁).card =
        (Finset.univ.filter fun u : Fin p ↦ Q u ∧ w₀ u = b₁).card +
          (Finset.univ.filter fun u : Fin p ↦ Q u ∧ w₀ u = b₂).card := by
    rw [show (Finset.univ.filter fun u : Fin p ↦ Q u ∧ collapsePair b₁ b₂ (w₀ u) = b₁) =
        (Finset.univ.filter fun u : Fin p ↦ Q u ∧ w₀ u = b₁) ∪
          (Finset.univ.filter fun u : Fin p ↦ Q u ∧ w₀ u = b₂) by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        collapsePair]; by_cases h2 : w₀ u = b₂ <;> simp [h2, hlt.ne.symm],
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun u h1 h2 ↦
        hlt.ne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))]
  refine ⟨ψ, fun a c ↦ ?_⟩; split_ifs with hψ1
  · refine ⟨?_, ?_⟩
    · rw [downEdgeMult_def, downEdgeMult_def, downEdgeMult_def, ← hfilter_add (fun u ↦ α u = a)]
      congr 1; ext u; simp [hψw u c, hψ1]
    · simp only [upEdgeMult_def, and_comm (b := α _ = a),
        ← hfilter_add (fun u ↦ α (finRotate p u) = a)]
      congr 1; ext u; simp [hψw u c, hψ1]
  · have hcol_iff (x : Fin m) : collapsePair b₁ b₂ x = (ψ c).1 ↔ x = (ψ c).1 := by
      dsimp [collapsePair]; split_ifs with hx
      · exact ⟨fun h ↦ False.elim (hψ1 h.symm), fun h ↦ False.elim ((ψ c).2 (h.symm.trans hx))⟩
      · rfl
    exact ⟨by rw [downEdgeMult_def, downEdgeMult_def]; congr 1; ext u; simp [hψw u c, hcol_iff],
      by rw [upEdgeMult_def, upEdgeMult_def]; congr 1; ext u; simp [hψw u c, hcol_iff]⟩

private lemma merged_seq_class {p s : ℕ} {α : Fin p → Fin s}
    {w₀ : Fin p → Fin (p + 1 - s)} {w : Fin p → Fin (p - s)} (hp : 1 ≤ p) (hs_lt : s < p)
    (hα : α ∈ canonicalSeqs s p) (hw₀_d1 : InDelta1 α w₀) {b₁ b₂ : Fin (p + 1 - s)}
    (hlt : b₁ < b₂) (hw_can : w ∈ canonicalSeqs (p - s) p)
    (hw_ker : kerPartition w = kerPartition (collapsePair b₁ b₂ ∘ w₀)) :
    ((∃ a₀ : Fin s, 0 < downEdgeMult α w₀ a₀ b₁ ∧ 0 < downEdgeMult α w₀ a₀ b₂) →
      w ∈ delta4Seqs p s α) ∧
    (¬ (∃ a₀ : Fin s, 0 < downEdgeMult α w₀ a₀ b₁ ∧ 0 < downEdgeMult α w₀ a₀ b₂) →
      w ∈ delta3Seqs p s α) := by
  classical
  obtain ⟨hpair₀, htree₀⟩ := inDelta1_iff.mp hw₀_d1
  have hα_surj := (mem_canonicalSeqs_iff.mp hα).1
  have hw_surj := (mem_canonicalSeqs_iff.mp hw_can).1
  obtain ⟨ψ, hψ_mult⟩ := merged_seq_edgeMult_equiv (by omega : (p - s) + 1 = p + 1 - s)
    α w₀ hlt hw_surj hw_ker
  let c₀ : Fin (p - s) := ψ.symm ⟨b₁, hlt.ne⟩; have hψ_c₀ : (ψ c₀).1 = b₁ := by simp [c₀]
  have hψ_ne {c : Fin (p - s)} (hc : c ≠ c₀) : (ψ c).1 ≠ b₁ := fun heq ↦
    hc (ψ.injective (Subtype.ext (heq.trans hψ_c₀.symm)))
  have hconn := connected_gluedGraph hp hα_surj hw_surj
  let S := Finset.univ.filter fun ac : Fin s × Fin (p - s) ↦ 0 < edgeMult α w ac.1 ac.2
  have hS_sum : ∑ ac ∈ S, downEdgeMult α w ac.1 ac.2 = p := sum_active_downEdgeMult α w
  constructor
  · rintro ⟨a₀, ha₀1, ha₀2⟩
    have hab₀_two : downEdgeMult α w a₀ c₀ = 2 ∧ upEdgeMult α w a₀ c₀ = 2 := by
      have hm := hψ_mult a₀ c₀; simp only [hψ_c₀, ↓reduceIte] at hm
      have := hpair₀ a₀ b₁; have := hpair₀ a₀ b₂; omega
    have hother {a : Fin s} {c : Fin (p - s)} (hne : (a, c) ≠ (a₀, c₀)) :
        downEdgeMult α w a c = upEdgeMult α w a c ∧ downEdgeMult α w a c ≤ 1 := by
      have hm := hψ_mult a c; by_cases hc : c = c₀
      · subst hc; simp only [hψ_c₀, ↓reduceIte] at hm
        have hnb : ¬ (0 < downEdgeMult α w₀ a b₁ ∧ 0 < downEdgeMult α w₀ a b₂) := fun ⟨h1, h2⟩ ↦
          hne (Prod.ext (common_neighbor_unique_of_isTree htree₀ hlt.ne h1 h2 ha₀1 ha₀2) rfl)
        have := hpair₀ a b₁; have := hpair₀ a b₂; omega
      · simp only [hψ_ne hc, ↓reduceIte] at hm; have := hpair₀ a (ψ c).1; omega
    have hab₀_mem : (a₀, c₀) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; rw [edgeMult_apply]; omega⟩
    have herase : ∑ ac ∈ S.erase (a₀, c₀), downEdgeMult α w ac.1 ac.2 = (S.erase (a₀, c₀)).card :=
      (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℕ)) fun ac hac ↦ by
        have hpos := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hac)).2
        have := hother (Finset.ne_of_mem_erase hac); rw [edgeMult_apply] at hpos; omega).trans
          (by simp)
    have hS_card : S.card = p - 1 := by
      have hadd := Finset.add_sum_erase S (fun ac ↦ downEdgeMult α w ac.1 ac.2) hab₀_mem
      rw [hS_sum, hab₀_two.1, herase, Finset.card_erase_of_mem hab₀_mem] at hadd
      have : 1 ≤ S.card := Finset.card_pos.mpr ⟨(a₀, c₀), hab₀_mem⟩; omega
    have htree_w : (gluedGraph α w).IsTree :=
      (isTree_gluedGraph_iff_card_active hp hα_surj hw_surj).mpr
        (by change S.card + 1 = s + (p - s); omega)
    refine mem_delta4Seqs_iff.mpr ⟨hw_can, inDelta4_iff.mpr
      ⟨⟨(a₀, c₀), hab₀_two, fun ac hac ↦ ?_⟩, fun a c ↦ ?_, htree_w⟩⟩
    · by_contra hne; have := (hother hne).2; omega
    · by_cases heq : (a, c) = (a₀, c₀)
      · exact (Prod.mk.inj heq).1 ▸ (Prod.mk.inj heq).2 ▸ Or.inl hab₀_two
      · exact Or.inr (hother heq)
  · intro hno; have hall (a : Fin s) (c : Fin (p - s)) :
        downEdgeMult α w a c = upEdgeMult α w a c ∧ downEdgeMult α w a c ≤ 1 := by
      have hm := hψ_mult a c; split_ifs at hm with hc
      · have : ¬ (0 < downEdgeMult α w₀ a b₁ ∧ 0 < downEdgeMult α w₀ a b₂) := fun hb ↦ hno ⟨a, hb⟩
        have := hpair₀ a b₁; have := hpair₀ a b₂; omega
      · have := hpair₀ a (ψ c).1; omega
    have hS_card : S.card = p := by
      have hone : ∑ ac ∈ S, downEdgeMult α w ac.1 ac.2 = S.card :=
        (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℕ)) fun ac hac ↦ by
          have hpos := (Finset.mem_filter.mp hac).2; have := hall ac.1 ac.2
          rw [edgeMult_apply] at hpos; omega).trans (by simp)
      omega
    have hnacyc : ¬ (gluedGraph α w).IsAcyclic := fun hacyc ↦ by
      have hc := (isTree_gluedGraph_iff_card_active hp hα_surj hw_surj).mp ⟨hconn, hacyc⟩
      change S.card + 1 = s + (p - s) at hc; omega
    exact mem_delta3Seqs_iff.mpr ⟨hw_can, inDelta3_iff.mpr
      ⟨fun a c ↦ by have := hall a c; omega, hconn, hnacyc, by omega⟩⟩

private lemma collapsePair_inj_of_lt {p m : ℕ} {w₀ : Fin p → Fin m}
    (hw₀ : Function.Surjective w₀) {b₁ b₂ b₁' b₂' : Fin m} (hlt : b₁ < b₂) (hlt' : b₁' < b₂')
    (hker : kerPartition (collapsePair b₁ b₂ ∘ w₀) = kerPartition (collapsePair b₁' b₂' ∘ w₀)) :
    b₁ = b₁' ∧ b₂ = b₂' := by
  obtain ⟨u₁, hu₁⟩ := hw₀ b₁; obtain ⟨u₂, hu₂⟩ := hw₀ b₂
  have hmem : u₂ ∈ (kerPartition (collapsePair b₁ b₂ ∘ w₀)).part u₁ := by
    rw [mem_part_kerPartition_iff, Function.comp_apply, Function.comp_apply, hu₁, hu₂]
    simp [collapsePair, hlt.ne]
  rw [hker, mem_part_kerPartition_iff, Function.comp_apply, Function.comp_apply, hu₁, hu₂] at hmem
  dsimp [collapsePair] at hmem; split_ifs at hmem with h1 h2 h2
  · exact False.elim (hlt.ne (h1.trans h2.symm))
  · exfalso; rw [hmem, ← h1] at hlt'; exact not_lt_of_gt hlt hlt'
  · exact ⟨hmem, h2⟩
  · exact False.elim (hlt.ne hmem)

private lemma min_lt_max_of_card_two {m : ℕ} {S : Finset (Fin m)} (hS : S.card = 2) :
    let hne : S.Nonempty := Finset.card_pos.mp (by rw [hS]; omega)
    S.min' hne < S.max' hne ∧ ({S.min' hne, S.max' hne} : Finset (Fin m)) = S := by
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hS]; omega)
  have hlt : S.min' hne < S.max' hne :=
    lt_of_le_of_ne (Finset.min'_le S _ (Finset.max'_mem S hne)) fun heq ↦ by
      have hsub : S ⊆ {S.min' hne} := fun x hx ↦ Finset.mem_singleton.mpr
        (le_antisymm ((Finset.le_max' S x hx).trans heq.symm.le) (Finset.min'_le S x hx))
      have := Finset.card_le_card hsub; rw [Finset.card_singleton, hS] at this; omega
  exact ⟨hlt, Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
    ⟨Finset.min'_mem S hne, Finset.singleton_subset_iff.mpr (Finset.max'_mem S hne)⟩)
    (by rw [Finset.card_pair hlt.ne, hS])⟩

private lemma card_delta_bijection {p s : ℕ} {α : Fin p → Fin s}
    (hp : 1 ≤ p) (hs_lt : s < p) (hα : α ∈ canonicalTreeSeqs s p) :
    (delta4Seqs p s α).card = (∑ t : Fin s, (seqDeg α t).choose 2) ∧
      (∑ t : Fin s, (seqDeg α t).choose 2) ≤ (p + 1 - s).choose 2 ∧ (delta3Seqs p s α).card =
        (p + 1 - s).choose 2 - ∑ t : Fin s, (seqDeg α t).choose 2 := by
  classical
  obtain ⟨hα_can, w₀, hw₀_mem⟩ := mem_canonicalTreeSeqs_iff.mp hα
  obtain ⟨hw₀_can, hw₀_d1⟩ := mem_delta1Seqs_iff.mp hw₀_mem
  have hw₀_surj := (mem_canonicalSeqs_iff.mp hw₀_can).1
  have hw₀_ker := ((inDelta1_iff_isNoncrossing_and_kreweras hp hα_can hw₀_can).mp hw₀_d1).2
  obtain ⟨hpair₀, htree₀⟩ := inDelta1_iff.mp hw₀_d1; let m := p + 1 - s
  let AllPairs : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard 2
  have hAll_card : AllPairs.card = m.choose 2 := by simp [AllPairs, Finset.card_powersetCard]
  let N : Fin s → Finset (Fin m) := fun t ↦
    Finset.univ.filter (fun b : Fin m ↦ 0 < downEdgeMult α w₀ t b)
  have hN_card (t : Fin s) : (N t).card = seqDeg α t := by
    have hsub : ∑ b : Fin m, downEdgeMult α w₀ t b = ∑ b ∈ N t, downEdgeMult α w₀ t b :=
      (Finset.sum_subset (Finset.subset_univ _) fun b _ hnot ↦ by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega).symm
    rw [← sum_downEdgeMult_right α w₀ t, hsub,
      Finset.sum_congr rfl (g := fun _ ↦ (1 : ℕ)) fun b hb ↦ by
        have := (Finset.mem_filter.mp hb).2; have := (hpair₀ t b).2; omega]; simp
  let SharedPairs : Finset (Finset (Fin m)) :=
    Finset.univ.biUnion (fun t : Fin s ↦ (N t).powersetCard 2)
  have hShared_sub : SharedPairs ⊆ AllPairs := fun S hS ↦ by
    obtain ⟨t, _, htS⟩ := Finset.mem_biUnion.mp hS
    exact Finset.powersetCard_mono (Finset.subset_univ _) htS
  have hShared_disj :
      (Set.univ : Set (Fin s)).PairwiseDisjoint (fun t ↦ (N t).powersetCard 2) := by
    intro t₁ _ t₂ _ hne; change Disjoint ((N t₁).powersetCard 2) ((N t₂).powersetCard 2)
    rw [Finset.disjoint_powersetCard_powersetCard]
    have hle1 : ((N t₁) ∩ (N t₂)).card ≤ 1 := Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦
      by_contra fun hb_ne ↦ hne (common_neighbor_unique_of_isTree htree₀ hb_ne
        (Finset.mem_filter.mp (Finset.mem_inter.mp hb₁).1).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hb₂).1).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hb₁).2).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hb₂).2).2)
    omega
  have hShared_card : SharedPairs.card = ∑ t : Fin s, (seqDeg α t).choose 2 := by
    rw [Finset.card_biUnion
      (fun t₁ _ t₂ _ hne ↦ hShared_disj (Set.mem_univ _) (Set.mem_univ _) hne)]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.card_powersetCard, hN_card]
  have hsum_le : (∑ t : Fin s, (seqDeg α t).choose 2) ≤ (p + 1 - s).choose 2 := by
    rw [← hShared_card, ← hAll_card]; exact Finset.card_le_card hShared_sub
  have hne_of_all {S : Finset (Fin m)} (hS : S ∈ AllPairs) : S.Nonempty :=
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS).2]; omega)
  have mkCard {S : Finset (Fin m)} (hS : S ∈ AllPairs) :
      (kerPartition (collapsePair (S.min' (hne_of_all hS))
        (S.max' (hne_of_all hS)) ∘ w₀)).parts.card = p - s :=
    (card_parts_kerPartition_collapsePair hw₀_surj
      (min_lt_max_of_card_two (Finset.mem_powersetCard.mp hS).2).1.ne).trans (by omega)
  let mkSeq : ∀ S ∈ AllPairs, Fin p → Fin (p - s) := fun S hS ↦ seqOfPartition _ (mkCard hS)
  have hmk_Shared (S : Finset (Fin m)) (hS : S ∈ AllPairs) : S ∈ SharedPairs ↔
      ∃ a₀ : Fin s, 0 < downEdgeMult α w₀ a₀ (S.min' (hne_of_all hS)) ∧
        0 < downEdgeMult α w₀ a₀ (S.max' (hne_of_all hS)) := by
    have hS2 : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    simp only [SharedPairs, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, hS2, and_true]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, (Finset.mem_filter.mp (ht (Finset.min'_mem S _))).2,
      (Finset.mem_filter.mp (ht (Finset.max'_mem S _))).2⟩, fun ⟨t, h1, h2⟩ ↦ ⟨t, ?_⟩⟩
    rw [← (min_lt_max_of_card_two hS2).2]
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)⟩
  have hmk_class (S : Finset (Fin m)) (hS : S ∈ AllPairs) :
      (S ∈ SharedPairs → mkSeq S hS ∈ delta4Seqs p s α) ∧
      (S ∉ SharedPairs → mkSeq S hS ∈ delta3Seqs p s α) := by
    have hlt := (min_lt_max_of_card_two (Finset.mem_powersetCard.mp hS).2).1
    have hcls := merged_seq_class (w := mkSeq S hS) hp hs_lt hα_can hw₀_d1 hlt
      (seqOfPartition_mem_canonicalSeqs _ (mkCard hS))
      (kerPartition_seqOfPartition _ (mkCard hS))
    exact ⟨fun hsh ↦ hcls.1 ((hmk_Shared S hS).mp hsh),
      fun hnsh ↦ hcls.2 (mt (hmk_Shared S hS).mpr hnsh)⟩
  have hmk_inj {S₁ S₂ : Finset (Fin m)} (hS₁ : S₁ ∈ AllPairs) (hS₂ : S₂ ∈ AllPairs)
      (heq : mkSeq S₁ hS₁ = mkSeq S₂ hS₂) : S₁ = S₂ := by
    have h1 := min_lt_max_of_card_two (Finset.mem_powersetCard.mp hS₁).2
    have h2 := min_lt_max_of_card_two (Finset.mem_powersetCard.mp hS₂).2
    have hker : kerPartition (mkSeq S₁ hS₁) = kerPartition (mkSeq S₂ hS₂) := congrArg _ heq
    dsimp [mkSeq] at hker; rw [kerPartition_seqOfPartition, kerPartition_seqOfPartition] at hker
    obtain ⟨hb1, hb2⟩ := collapsePair_inj_of_lt hw₀_surj h1.1 h2.1 hker
    rw [← h1.2, ← h2.2, hb1, hb2]
  have hmk_surj {w : Fin p → Fin (p - s)} (hw_can : w ∈ canonicalSeqs (p - s) p)
      (hle : (kerPartition α).kreweras ≤ kerPartition w) :
      ∃ (S : Finset (Fin m)) (hS : S ∈ AllPairs), mkSeq S hS = w := by
    rw [← hw₀_ker] at hle; obtain ⟨b₁, b₂, hlt, hker⟩ := exists_collapsePair_of_kerPartition_le
      (by omega : (p - s) + 1 = m) hw₀_can hw_can hle
    let S : Finset (Fin m) := {b₁, b₂}; have hS : S ∈ AllPairs :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
    have hneS : S.Nonempty := hne_of_all hS
    have hmin : S.min' hneS = b₁ := le_antisymm (Finset.min'_le S b₁ (by simp [S])) (by
      rcases Finset.mem_insert.mp (Finset.min'_mem S hneS) with h | h
      · exact h.ge
      · exact (Finset.mem_singleton.mp h ▸ hlt).le)
    have hmax : S.max' hneS = b₂ := le_antisymm (by
      rcases Finset.mem_insert.mp (Finset.max'_mem S hneS) with h | h
      · exact (h ▸ hlt).le
      · exact (Finset.mem_singleton.mp h).le) (Finset.le_max' S b₂ (by simp [S]))
    refine ⟨S, hS, ?_⟩; have hker_mk : kerPartition (mkSeq S hS) = kerPartition w := by
      dsimp [mkSeq]; rw [kerPartition_seqOfPartition, hmin, hmax, hker]
    have hmk_can : mkSeq S hS ∈ canonicalSeqs (p - s) p :=
      seqOfPartition_mem_canonicalSeqs _ (mkCard hS)
    rw [← seqOfPartition_kerPartition hmk_can, ← seqOfPartition_kerPartition hw_can]; congr 1
  have hcard4 : (delta4Seqs p s α).card = SharedPairs.card := by
    refine Eq.symm (Finset.card_bij (fun S hS ↦ mkSeq S (hShared_sub hS))
      (fun S hS ↦ (hmk_class S (hShared_sub hS)).1 hS)
      (fun S₁ hS₁ S₂ hS₂ heq ↦ hmk_inj (hShared_sub hS₁) (hShared_sub hS₂) heq) (fun w hw ↦ ?_))
    obtain ⟨S, hS_all, rfl⟩ :=
      hmk_surj (mem_delta4Seqs_iff.mp hw).1 (kreweras_le_kerPartition_of_inDelta4 hp hα hw)
    refine ⟨S, by_contra fun hnotS ↦ (inDelta_trichotomy α (mkSeq S hS_all)).2.2.2.2.2.2.1
      ⟨(mem_delta3Seqs_iff.mp ((hmk_class S hS_all).2 hnotS)).2,
        (mem_delta4Seqs_iff.mp hw).2⟩, rfl⟩
  have hcard3 : (delta3Seqs p s α).card = (AllPairs \ SharedPairs).card := by
    refine Eq.symm (Finset.card_bij (fun S hS ↦ mkSeq S (Finset.mem_sdiff.mp hS).1)
      (fun S hS ↦ (hmk_class S (Finset.mem_sdiff.mp hS).1).2 (Finset.mem_sdiff.mp hS).2)
      (fun _ h₁ _ h₂ h ↦ hmk_inj (Finset.mem_sdiff.mp h₁).1 (Finset.mem_sdiff.mp h₂).1 h)
      (fun w hw ↦ ?_))
    obtain ⟨S, hS_all, rfl⟩ :=
      hmk_surj (mem_delta3Seqs_iff.mp hw).1 (kreweras_le_kerPartition_of_inDelta3 hp hα hw)
    refine ⟨S, Finset.mem_sdiff.mpr ⟨hS_all, fun hS_sh ↦
      (inDelta_trichotomy α (mkSeq S hS_all)).2.2.2.2.2.2.1 ⟨(mem_delta3Seqs_iff.mp hw).2,
        (mem_delta4Seqs_iff.mp ((hmk_class S hS_all).1 hS_sh)).2⟩⟩, rfl⟩
  exact ⟨hcard4.trans hShared_card, hsum_le, by
    rw [hcard3, Finset.card_sdiff_of_subset hShared_sub, hAll_card, hShared_card]⟩

private lemma sum_choose_two_seqDeg_eq_zero_of_eq {p s : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqs s p) (hsp : s = p) : ∑ t : Fin s, (seqDeg α t).choose 2 = 0 := by
  have hall (t : Fin s) : seqDeg α t = 1 := by
    have hsum : ∑ x : Fin s, (1 : ℕ) = ∑ x : Fin s, seqDeg α x := by simp [sum_seqDeg_eq, hsp]
    exact ((Finset.sum_eq_sum_iff_of_le
      (fun x _ ↦ one_le_seqDeg_of_mem_canonicalSeqs hα x)).mp hsum t (Finset.mem_univ t)).symm
  exact Finset.sum_eq_zero fun t _ ↦ by rw [hall t]; rfl

/-- For any `α ∈ C_{s,p}^{(1)}` of positive length `p`, the number of canonical row sequences `w`
whose graph `g(w, α)` belongs to $\Delta_4$ equals `∑ t, (seqDeg α t).choose 2`. -/
theorem card_delta4Seqs_eq {p s : ℕ} {α : Fin p → Fin s}
    (hp : 1 ≤ p) (hα : α ∈ canonicalTreeSeqs s p) :
    (delta4Seqs p s α).card = ∑ t : Fin s, (seqDeg α t).choose 2 := by
  have hα_can := (mem_canonicalTreeSeqs_iff.mp hα).1
  rcases (bounds_of_mem_canonicalSeqs hp hα_can).2.eq_or_lt with hsp | hs_lt
  · rw [sum_choose_two_seqDeg_eq_zero_of_eq hα_can hsp, Finset.card_eq_zero]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun w _ ↦
      Fin.elim0 ((show p - s = 0 by omega) ▸ w ⟨0, hp⟩)
  · exact (card_delta_bijection hp hs_lt hα).1

/-- For any `α ∈ C_{s,p}^{(1)}` of positive length `p`, the sum `∑ t, (seqDeg α t).choose 2` is at
most `(p + 1 - s).choose 2`. -/
theorem sum_choose_two_seqDeg_le {p s : ℕ} {α : Fin p → Fin s}
    (hp : 1 ≤ p) (hα : α ∈ canonicalTreeSeqs s p) :
    ∑ t : Fin s, (seqDeg α t).choose 2 ≤ (p + 1 - s).choose 2 := by
  have hα_can := (mem_canonicalTreeSeqs_iff.mp hα).1
  rcases (bounds_of_mem_canonicalSeqs hp hα_can).2.eq_or_lt with hsp | hs_lt
  · rw [sum_choose_two_seqDeg_eq_zero_of_eq hα_can hsp]; exact Nat.zero_le _
  · exact (card_delta_bijection hp hs_lt hα).2.1

/-- For any `α ∈ C_{s,p}^{(1)}` of positive length `p`, the number of canonical row sequences `w`
whose graph `g(w, α)` belongs to $\Delta_3$ equals
`(p + 1 - s).choose 2 - ∑ t, (seqDeg α t).choose 2`. -/
theorem card_delta3Seqs_eq {p s : ℕ} {α : Fin p → Fin s}
    (hp : 1 ≤ p) (hα : α ∈ canonicalTreeSeqs s p) :
    (delta3Seqs p s α).card = (p + 1 - s).choose 2 - ∑ t : Fin s, (seqDeg α t).choose 2 := by
  have hα_can := (mem_canonicalTreeSeqs_iff.mp hα).1
  rcases (bounds_of_mem_canonicalSeqs hp hα_can).2.eq_or_lt with hsp | hs_lt
  · rw [sum_choose_two_seqDeg_eq_zero_of_eq hα_can hsp, show p + 1 - s = 1 by omega,
      show (1 : ℕ).choose 2 = 0 from rfl, Nat.zero_sub, Finset.card_eq_zero]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun w _ ↦
      Fin.elim0 ((show p - s = 0 by omega) ▸ w ⟨0, hp⟩)
  · exact (card_delta_bijection hp hs_lt hα).2.2

end Papers.arxiv_2112_05995
end
