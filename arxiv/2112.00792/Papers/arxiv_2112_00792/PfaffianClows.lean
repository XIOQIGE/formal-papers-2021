module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.PfaffianClowBasics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MSV04 Sign-Reversing Involution and Non-Simple Clow Cancellation

This module proves the division-free Mahajan–Subramanya–Vinay (2004) cancellation theorem: over
EVERY commutative ring `R` (including characteristic `2`), the sum of `clowSeqWeight A C` over
all non-simple valid clow sequences `C` vanishes identically
(`sum_nonSimple_clowSeqWeight_eq_zero`).
-/

public section

namespace Papers.arxiv_2112_00792

open Matrix

section InvolutionProof

/-- Insert a clow `c` into a head-sorted list of clows `tail` at its unique sorted position. -/
theorem exists_unique_insert_sorted {t : ℕ} (ht : 0 < t)
    (c : List (Fin (2 * t))) (tail : List (List (Fin (2 * t))))
    (hinc : (tail.map (clowHead ht)).Pairwise (· < ·))
    (hnot : clowHead ht c ∉ tail.map (clowHead ht)) :
    ∃ t₁ t₂, tail = t₁ ++ t₂ ∧
      ((t₁ ++ c :: t₂).map (clowHead ht)).Pairwise (· < ·) := by
  induction tail with
  | nil => exact ⟨[], [], rfl, by simp⟩
  | cons d ds ih =>
    rw [List.map_cons, List.pairwise_cons] at hinc
    have hne : clowHead ht c ≠ clowHead ht d := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : clowHead ht c ∉ ds.map (clowHead ht) :=
      fun h => hnot (List.mem_cons_of_mem _ h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨[], d :: ds, rfl, ?_⟩
      rw [List.nil_append, List.map_cons, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro h hh
        rw [List.map_cons, List.mem_cons] at hh
        rcases hh with rfl | hds
        · exact hlt
        · exact lt_trans hlt (hinc.1 h hds)
      · rw [List.map_cons, List.pairwise_cons]; exact hinc
    · rcases ih hinc.2 hnot' with ⟨t₁, t₂, hEq, hpw⟩
      refine ⟨d :: t₁, t₂, by simp [hEq], ?_⟩
      rw [List.cons_append, List.map_cons, List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro h hh
      rw [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hh
      rcases hh with h1 | rfl | h2
      · exact hinc.1 h (by rw [hEq, List.map_append]; exact List.mem_append_left _ h1)
      · exact hgt
      · exact hinc.1 h (by rw [hEq, List.map_append]; exact List.mem_append_right _ h2)

/-- The MSV04 pairing relation `MSVStep ht C C'` on non-simple valid clow sequences:
`C` and `C'` are paired by one of the 3 canonical moves (Case 1 ↔ Case 2, or Case 3 ↔ Case 3). -/
def MSVStep {t : ℕ} (ht : 0 < t) (C C' : List (List (Fin (2 * t)))) : Prop :=
  ∃ pref ca tail p vr s,
    C = pref ++ ca :: tail ∧
    IsSimpleClowSeq tail ∧
    ¬IsSimpleClowSeq (ca :: tail) ∧
    ca = p ++ vr :: s ∧
    (p.map blockOf).Nodup ∧
    (∀ x ∈ p, blockOf x ∉ clowBlocks tail) ∧
    (blockOf vr ∈ clowBlocks tail ∨ blockOf vr ∈ p.map blockOf) ∧
    ( -- Case 1: `blockOf vr` hits `cb` in `tail`
      (∃ t₁ cb t₂ ws,
        tail = t₁ ++ cb :: t₂ ∧
        blockOf vr ∈ cb.map blockOf ∧
        SameOrientedCycle cb (vr :: ws) ∧
        C' = pref ++ (p ++ vr :: ws ++ vr :: s) :: (t₁ ++ t₂))
      ∨
      -- Case 2: `blockOf vr` repeats `vq = vr` in `p`
      (blockOf vr ∉ clowBlocks tail ∧
        ∃ p₁ p₂ cNew t₁ t₂,
          p = p₁ ++ vr :: p₂ ∧
          IsValidClow cNew ∧
          SameOrientedCycle (vr :: p₂) cNew ∧
          tail = t₁ ++ t₂ ∧
          ((t₁ ++ cNew :: t₂).map (clowHead ht)).Pairwise (· < ·) ∧
          C' = pref ++ (p₁ ++ vr :: s) :: (t₁ ++ cNew :: t₂))
      ∨
      -- Case 3: `blockOf vr` repeats `vq = mate vr` in `p`
      (blockOf vr ∉ clowBlocks tail ∧
        ∃ p₁ p₂,
          p = p₁ ++ mate vr :: p₂ ∧
          C' = pref ++ (p₁ ++ mate vr :: (p₂.reverse.map mate) ++ vr :: s) :: tail) )

/-- **Weight negation for `MSVStep`**: over EVERY commutative ring `R`, any pair `MSVStep ht C C'`
of a valid clow sequence `C` satisfies `clowSeqWeight A C' = -clowSeqWeight A C`. -/
theorem msvStep_weight {R : Type*} [CommRing R] {t : ℕ} (ht : 0 < t)
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    {C C' : List (List (Fin (2 * t)))} (hval : IsValidClowSeq ht C) (hstep : MSVStep ht C C') :
    clowSeqWeight A C' = -clowSeqWeight A C := by
  rcases hval with ⟨_, hclows, hincC⟩
  rcases hstep with ⟨pref, ca, tail, p, vr, s, hC, _, _, hca, _, _, _, hcase⟩
  have hca_val : IsValidClow ca := hclows ca (by rw [hC]; simp)
  have htail_val : ∀ d ∈ tail, IsValidClow d := fun d hd => hclows d (by rw [hC]; simp [hd])
  rcases hcase with
    ⟨t₁, cb, t₂, ws, htail_eq, hvr_cb, hsim_cb, hC'⟩ |
    ⟨_, p₁, p₂, cNew, t₁, t₂, hp_eq, _, hsim_cNew, htail_eq, _, hC'⟩ |
    ⟨_, p₁, p₂, hp_eq, hC'⟩
  · have hcb_val : IsValidClow cb := htail_val cb (by rw [htail_eq]; simp)
    have hlt_ca_cb : ∀ y ∈ cb, clowHead ht ca < blockOf y := by
      have hinc_tail : ((ca :: tail).map (clowHead ht)).Pairwise (· < ·) := by
        rw [hC, List.map_append, List.pairwise_append] at hincC; exact hincC.2.1
      have hlt_hd : clowHead ht ca < clowHead ht cb := by
        rw [List.map_cons, List.pairwise_cons] at hinc_tail
        exact hinc_tail.1 (clowHead ht cb) (List.mem_map_of_mem (by rw [htail_eq]; simp))
      cases cb with
      | nil => exact False.elim hcb_val
      | cons w₀ ws' =>
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hws'
        · exact hlt_hd
        · exact lt_trans hlt_hd (hcb_val.2.1 y hws')
    have hp_ne : p ≠ [] := by
      intro hp0; subst hp0; simp only [List.nil_append] at hca
      rcases List.mem_map.1 hvr_cb with ⟨y, hy, hyb⟩
      have hlt := hlt_ca_cb y hy
      rw [hca, clowHead_cons, hyb] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨v₀, p', rfl⟩ := List.exists_cons_of_ne_nil hp_ne
    have hca_eq : ca = v₀ :: (p' ++ vr :: s) := by simpa using hca
    have hca'_w : clowWeight A (v₀ :: (p' ++ vr :: ws ++ vr :: s)) =
        -clowWeight A ca * clowWeight A cb := by
      rw [sameOrientedCycle_clowWeight hA hsim_cb]
      simp only [hca_eq, clowWeight_cons]
      have h1 : p' ++ vr :: ws ++ vr :: s = p' ++ vr :: (ws ++ vr :: s) := by simp
      rw [h1, walkProd_append, walkProd_append, walkProd_append]
      ring
    rw [hC', hC, htail_eq]
    simp only [clowSeqWeight_def]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      List.cons_append, hca'_w]
    ring
  · have hp₁_ne : p₁ ≠ [] := by
      intro h0; subst h0; simp only [List.nil_append] at hp_eq
      have hca_eq : ca = vr :: (p₂ ++ vr :: s) := by rw [hca, hp_eq]; simp
      rw [hca_eq] at hca_val
      exact lt_irrefl _ (hca_val.2.1 vr (by simp))
    obtain ⟨v₀, p₁', rfl⟩ := List.exists_cons_of_ne_nil hp₁_ne
    have hca_eq : ca = v₀ :: (p₁' ++ vr :: p₂ ++ vr :: s) := by rw [hca, hp_eq]; simp
    have hca_w : clowWeight A ca =
        -clowWeight A (v₀ :: (p₁' ++ vr :: s)) * clowWeight A cNew := by
      rw [← sameOrientedCycle_clowWeight hA hsim_cNew]
      simp only [hca_eq, clowWeight_cons]
      have h1 : p₁' ++ vr :: p₂ ++ vr :: s = p₁' ++ vr :: (p₂ ++ vr :: s) := by simp
      rw [h1, walkProd_append, walkProd_append, walkProd_append]
      ring
    rw [hC', hC, htail_eq]
    simp only [clowSeqWeight_def]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      List.cons_append, hca_w]
    ring
  · have hp₁_ne : p₁ ≠ [] := by
      intro h0; subst h0; simp only [List.nil_append] at hp_eq
      have hca_eq : ca = mate vr :: (p₂ ++ vr :: s) := by rw [hca, hp_eq]; simp
      rw [hca_eq] at hca_val
      have hlt := hca_val.2.1 vr (by simp)
      rw [blockOf_mate] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨v₀, p₁', rfl⟩ := List.exists_cons_of_ne_nil hp₁_ne
    have hca_eq : ca = v₀ :: (p₁' ++ mate vr :: p₂ ++ vr :: s) := by rw [hca, hp_eq]; simp
    let p₂' := p₂.reverse.map mate
    have hca'_w : clowWeight A (v₀ :: (p₁' ++ mate vr :: p₂' ++ vr :: s)) = -clowWeight A ca := by
      simp only [hca_eq, clowWeight_cons]
      have h1 : p₁' ++ mate vr :: p₂' ++ vr :: s = p₁' ++ mate vr :: (p₂' ++ vr :: s) := by simp
      have h2 : p₁' ++ mate vr :: p₂ ++ vr :: s = p₁' ++ mate vr :: (p₂ ++ vr :: s) := by simp
      rw [h1, h2, walkProd_append, walkProd_append, walkProd_append, walkProd_append]
      have hrev := walkProd_mate_reverse_mate hA (mate vr) p₂
      rw [mate_mate] at hrev
      rw [show p₂' = p₂.reverse.map mate from rfl, hrev]
      ring
    rw [hC', hC]
    simp only [clowSeqWeight_def]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, List.cons_append]
    rw [show p₂.reverse.map mate = p₂' from rfl, hca'_w]
    ring

/-- Every non-simple valid clow sequence `C` has a UNIQUE partner `C'` satisfying `MSVStep ht C C'`,
and `C'` is valid, non-simple, `C' ≠ C`, and satisfies `MSVStep ht C' C`. -/
theorem msvStep_spec {t : ℕ} (ht : 0 < t) {C : List (List (Fin (2 * t)))}
    (hval : IsValidClowSeq ht C) (hns : ¬IsSimpleClowSeq C) :
    (∃! C', MSVStep ht C C') ∧
    ∀ C', MSVStep ht C C' →
      IsValidClowSeq ht C' ∧ ¬IsSimpleClowSeq C' ∧ C' ≠ C ∧ MSVStep ht C' C := by
  rcases hval with ⟨hlenC, hclows, hincC⟩
  have hprops : ∀ C', MSVStep ht C C' →
      IsValidClowSeq ht C' ∧ ¬IsSimpleClowSeq C' ∧ C' ≠ C ∧ MSVStep ht C' C := by
    intro C' hstep
    rcases hstep with ⟨pref, ca, tail, p, vr, s, hC, htail_s, hcat_ns, hca, hp_nd, hp_disj,
      hcoll, hcase⟩
    have hca_val : IsValidClow ca := hclows ca (by rw [hC]; simp)
    have htail_val : ∀ d ∈ tail, IsValidClow d := fun d hd => hclows d (by rw [hC]; simp [hd])
    have hpref_val : ∀ d ∈ pref, IsValidClow d := fun d hd => hclows d (by rw [hC]; simp [hd])
    rcases hcase with
      ⟨t₁, cb, t₂, ws, htail_eq, hvr_cb, hsim_cb, hC'⟩ |
      ⟨hvr_ntail, p₁, p₂, cNew, t₁, t₂, hp_eq, hcNew_val, hsim_cNew, htail_eq, hpw_new, hC'⟩ |
      ⟨hvr_ntail, p₁, p₂, hp_eq, hC'⟩
    · -- **CASE 1**
      have hcb_val : IsValidClow cb := htail_val cb (by rw [htail_eq]; simp)
      have hcb_len : cb.length = ws.length + 1 := by
        simpa using sameOrientedCycle_length hsim_cb
      have hcb_nd : (cb.map blockOf).Nodup := by
        rw [htail_eq] at htail_s
        exact ((isSimpleClowSeq_cons_iff cb t₂).1 (isSimpleClowSeq_of_append_right htail_s)).1
      have hws_nd : ((vr :: ws).map blockOf).Nodup :=
        (sameOrientedCycle_nodup_blocks hsim_cb).1 hcb_nd
      have htail'_s : IsSimpleClowSeq (t₁ ++ t₂) := by
        rw [htail_eq] at htail_s
        simp only [IsSimpleClowSeq_def] at htail_s ⊢
        rw [List.flatten_append, List.flatten_cons, List.map_append, List.map_append] at htail_s
        rw [List.flatten_append, List.map_append, List.nodup_append]
        have ha := List.nodup_append.1 htail_s
        have hb := List.nodup_append.1 ha.2.1
        exact ⟨ha.1, hb.2.1, fun b h1 b' h2 => ha.2.2 b h1 b' (List.mem_append_right _ h2)⟩
      have hcb_disj_tail' : ∀ x ∈ vr :: ws, blockOf x ∉ clowBlocks (t₁ ++ t₂) := by
        intro x hx hmem
        have hx_cb : blockOf x ∈ cb.map blockOf :=
          (sameOrientedCycle_mem_blocks hsim_cb _).2 (List.mem_map_of_mem hx)
        rw [htail_eq] at htail_s
        simp only [IsSimpleClowSeq_def] at htail_s
        rw [List.flatten_append, List.flatten_cons, List.map_append, List.map_append] at htail_s
        simp only [clowBlocks_def] at hmem
        rw [List.flatten_append, List.map_append, List.mem_append] at hmem
        have ha := List.nodup_append.1 htail_s
        have hb := List.nodup_append.1 ha.2.1
        rcases hmem with h1 | h2
        · exact ha.2.2 (blockOf x) h1 (blockOf x) (List.mem_append_left _ hx_cb) rfl
        · exact hb.2.2 (blockOf x) hx_cb (blockOf x) h2 rfl
      have hlt_ca_cb : ∀ y ∈ cb, clowHead ht ca < blockOf y := by
        have hinc_tail : ((ca :: tail).map (clowHead ht)).Pairwise (· < ·) := by
          rw [hC, List.map_append, List.pairwise_append] at hincC; exact hincC.2.1
        have hlt_hd : clowHead ht ca < clowHead ht cb := by
          rw [List.map_cons, List.pairwise_cons] at hinc_tail
          exact hinc_tail.1 (clowHead ht cb) (List.mem_map_of_mem (by rw [htail_eq]; simp))
        cases cb with
        | nil => exact False.elim hcb_val
        | cons w₀ ws' =>
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hws'
          · exact hlt_hd
          · exact lt_trans hlt_hd (hcb_val.2.1 y hws')
      have hp_ne : p ≠ [] := by
        intro hp0; subst hp0; simp only [List.nil_append] at hca
        rcases List.mem_map.1 hvr_cb with ⟨y, hy, hyb⟩
        have hlt := hlt_ca_cb y hy
        rw [hca, clowHead_cons, hyb] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨v₀, p', rfl⟩ : ∃ v₀ p', p = v₀ :: p' := List.exists_cons_of_ne_nil hp_ne
      have hca_eq : ca = v₀ :: (p' ++ vr :: s) := by simpa using hca
      let ca' : List (Fin (2 * t)) := v₀ :: (p' ++ vr :: ws ++ vr :: s)
      have hca'_val : IsValidClow ca' := by
        rw [hca_eq] at hca_val
        refine ⟨hca_val.1, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with (h1 | rfl | h2) | rfl | h3
          · exact hca_val.2.1 x (by simp [h1])
          · exact hca_val.2.1 x (by simp)
          · have hmem_cb : blockOf x ∈ cb.map blockOf :=
              (sameOrientedCycle_mem_blocks hsim_cb _).2
                (List.mem_map_of_mem (List.mem_cons_of_mem _ h2))
            rcases List.mem_map.1 hmem_cb with ⟨y, hy, hyb⟩
            have hlt := hlt_ca_cb y hy
            simpa [hca_eq, clowHead_nil, clowHead_cons, hyb] using hlt
          · exact hca_val.2.1 x (by simp)
          · exact hca_val.2.1 x (by simp [h3])
        · have hnm_ca : NoAdjMate ((v₀ :: p') ++ vr :: (s ++ [v₀])) := by
            have := hca_val.2.2; simpa [NoMateStep_nil, NoMateStep_cons] using this
          have hnm_cb : NoAdjMate (vr :: ws ++ [vr]) :=
            (sameOrientedCycle_noMateStep hsim_cb).1 (isValidClow_noMateStep hcb_val)
          rw [noAdjMate_append_cons] at hnm_ca
          change NoAdjMate ((v₀ :: p' ++ vr :: ws ++ vr :: s) ++ [v₀])
          have h1 : (v₀ :: p' ++ vr :: ws ++ vr :: s) ++ [v₀] =
              ((v₀ :: p') ++ vr :: ws) ++ vr :: (s ++ [v₀]) := by simp
          rw [h1, noAdjMate_append_cons]
          refine ⟨?_, hnm_ca.2⟩
          have h2 : ((v₀ :: p') ++ vr :: ws) ++ [vr] = (v₀ :: p') ++ vr :: (ws ++ [vr]) := by simp
          rw [h2, noAdjMate_append_cons]
          exact ⟨hnm_ca.1, hnm_cb⟩
      have hC'_val : IsValidClowSeq ht C' := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hC', List.map_append, List.map_cons, List.map_append, List.sum_append,
            List.sum_cons, List.sum_append]
          rw [hC, htail_eq, List.map_append, List.map_cons, List.map_append, List.map_cons,
            List.sum_append, List.sum_cons, List.sum_append, List.sum_cons] at hlenC
          have hlen_ca : ca.length = (v₀ :: p').length + 1 + s.length := by
            rw [hca]; simp; omega
          have hlen_ca' : ((v₀ :: p') ++ vr :: ws ++ vr :: s).length =
              (v₀ :: p').length + (ws.length + 1) + 1 + s.length := by simp; omega
          omega
        · intro d hd
          rw [hC'] at hd
          simp only [List.mem_append, List.mem_cons] at hd
          rcases hd with h1 | rfl | h2 | h3
          · exact hpref_val d h1
          · exact hca'_val
          · exact htail_val d (by rw [htail_eq]; simp [h2])
          · exact htail_val d (by rw [htail_eq]; simp [h3])
        · have hhd_eq : clowHead ht ((v₀ :: p') ++ vr :: ws ++ vr :: s) = clowHead ht ca := by
            simp [hca_eq, clowHead_cons]
          rw [hC', List.map_append, List.map_cons, hhd_eq]
          rw [hC, htail_eq, List.map_append, List.map_cons, List.map_append, List.map_cons] at hincC
          have hsub :
              (pref.map (clowHead ht) ++ clowHead ht ca :: (t₁ ++ t₂).map (clowHead ht)).Sublist
              (pref.map (clowHead ht) ++ clowHead ht ca ::
                (t₁.map (clowHead ht) ++ clowHead ht cb :: t₂.map (clowHead ht))) := by
            rw [List.map_append]
            exact List.Sublist.append (List.Sublist.refl _)
              (List.Sublist.cons_cons _ (List.Sublist.append (List.Sublist.refl _)
                (List.Sublist.cons _ (List.Sublist.refl _))))
          exact hincC.sublist hsub
      have hC'_ne : C' ≠ C := by
        intro hEq
        have := congrArg List.length hEq
        rw [hC', hC, htail_eq] at this; simp at this
      have hca't'_ns : ¬IsSimpleClowSeq (ca' :: (t₁ ++ t₂)) := by
        intro hs
        have hnd := ((isSimpleClowSeq_cons_iff ca' (t₁ ++ t₂)).1 hs).1
        have hsplit : ca' = (v₀ :: p') ++ vr :: (ws ++ vr :: s) := by simp [ca']
        rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnd
        exact (List.nodup_cons.1 hnd.2.1).1 (by simp)
      have hC'_ns : ¬IsSimpleClowSeq C' := fun hs =>
        hca't'_ns (isSimpleClowSeq_of_append_right (hC' ▸ hs))
      have hsym : MSVStep ht C' C := by
        let pNew := (v₀ :: p') ++ vr :: ws
        have hpNew_nd : (pNew.map blockOf).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hp_nd, hws_nd, fun b hb b' hb' hEq => ?_⟩
          rcases List.mem_map.1 hb with ⟨x, hx, rfl⟩
          have hb_cb : blockOf x ∈ cb.map blockOf :=
            (sameOrientedCycle_mem_blocks hsim_cb _).2 (hEq ▸ hb')
          exact hp_disj x hx (by
            simp only [clowBlocks_def]; rw [htail_eq, List.flatten_append, List.flatten_cons,
              List.map_append, List.map_append]
            exact List.mem_append_right _ (List.mem_append_left _ hb_cb))
        have hpNew_disj : ∀ x ∈ pNew, blockOf x ∉ clowBlocks (t₁ ++ t₂) := by
          intro x hx
          rcases List.mem_append.1 hx with h1 | h2
          · intro hmem
            refine hp_disj x h1 ?_
            simp only [clowBlocks_def] at hmem ⊢
            rw [htail_eq, List.flatten_append, List.flatten_cons, List.map_append, List.map_append]
            rw [List.flatten_append, List.map_append, List.mem_append] at hmem
            rcases hmem with hm | hm
            · exact List.mem_append_left _ hm
            · exact List.mem_append_right _ (List.mem_append_right _ hm)
          · exact hcb_disj_tail' x h2
        have hvr_ntail' : blockOf vr ∉ clowBlocks (t₁ ++ t₂) :=
          hcb_disj_tail' vr (List.mem_cons_self ..)
        have hpw_tail : ((t₁ ++ cb :: t₂).map (clowHead ht)).Pairwise (· < ·) := by
          rw [hC, htail_eq, List.map_append, List.map_cons, List.pairwise_append] at hincC
          exact (List.pairwise_cons.1 hincC.2.1).2
        refine ⟨pref, ca', t₁ ++ t₂, pNew, vr, s, hC', htail'_s, hca't'_ns,
          by simp [ca', pNew], hpNew_nd, hpNew_disj,
          Or.inr (by simp [pNew]), Or.inr (Or.inl ⟨hvr_ntail', v₀ :: p', ws, cb, t₁, t₂,
            rfl, hcb_val, sameOrientedCycle_symm hsim_cb, rfl, hpw_tail,
            by rw [hC, hca, htail_eq]⟩)⟩
      exact ⟨hC'_val, hC'_ns, hC'_ne, hsym⟩
    · -- **CASE 2**
      have hp₁_ne : p₁ ≠ [] := by
        intro h0; subst h0; simp only [List.nil_append] at hp_eq
        have hca_eq : ca = vr :: (p₂ ++ vr :: s) := by rw [hca, hp_eq]; simp
        rw [hca_eq] at hca_val
        exact lt_irrefl _ (hca_val.2.1 vr (by simp))
      obtain ⟨v₀, p₁', rfl⟩ : ∃ v₀ p₁', p₁ = v₀ :: p₁' := List.exists_cons_of_ne_nil hp₁_ne
      have hca_eq : ca = v₀ :: (p₁' ++ vr :: p₂ ++ vr :: s) := by rw [hca, hp_eq]; simp
      let ca' : List (Fin (2 * t)) := v₀ :: (p₁' ++ vr :: s)
      have hca'_val : IsValidClow ca' := by
        rw [hca_eq] at hca_val
        refine ⟨hca_val.1, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with h1 | h2 | h3
          · exact hca_val.2.1 x (by simp [h1])
          · rw [h2]; exact hca_val.2.1 vr (by simp)
          · exact hca_val.2.1 x (by simp [h3])
        · have hnm : NoAdjMate (((v₀ :: p₁') ++ vr :: p₂) ++ vr :: (s ++ [v₀])) := by
            have := hca_val.2.2; simpa [NoMateStep_nil, NoMateStep_cons] using this
          rw [noAdjMate_append_cons] at hnm
          have h1 := hnm.1
          have h1' : ((v₀ :: p₁') ++ vr :: p₂) ++ [vr] = (v₀ :: p₁') ++ vr :: (p₂ ++ [vr]) := by
            simp
          rw [h1', noAdjMate_append_cons] at h1
          change NoAdjMate ((v₀ :: p₁' ++ vr :: s) ++ [v₀])
          have h2 : (v₀ :: p₁' ++ vr :: s) ++ [v₀] = (v₀ :: p₁') ++ vr :: (s ++ [v₀]) := by simp
          rw [h2, noAdjMate_append_cons]
          exact ⟨h1.1, hnm.2⟩
      have hcNew_len : cNew.length = p₂.length + 1 := by
        simpa using (sameOrientedCycle_length hsim_cNew).symm
      have htail'_s : IsSimpleClowSeq (t₁ ++ cNew :: t₂) := by
        have hcyc_nd : ((vr :: p₂).map blockOf).Nodup := by
          rw [hp_eq, List.map_append, List.nodup_append] at hp_nd; exact hp_nd.2.1
        have hcNew_nd : (cNew.map blockOf).Nodup :=
          (sameOrientedCycle_nodup_blocks hsim_cNew).1 hcyc_nd
        have hcNew_disj : ∀ x ∈ cNew, blockOf x ∉ clowBlocks tail := by
          intro x hx
          have hmem : blockOf x ∈ (vr :: p₂).map blockOf :=
            (sameOrientedCycle_mem_blocks hsim_cNew _).2 (List.mem_map_of_mem hx)
          rcases List.mem_map.1 hmem with ⟨y, hy, hyb⟩
          rw [← hyb]
          exact hp_disj y (by rw [hp_eq]; exact List.mem_append_right _ hy)
        rw [htail_eq] at htail_s hcNew_disj
        simp only [IsSimpleClowSeq_def] at htail_s ⊢
        rw [List.flatten_append, List.flatten_cons, List.map_append, List.map_append,
          List.nodup_append, List.nodup_append]
        rw [List.flatten_append, List.map_append, List.nodup_append] at htail_s
        refine ⟨htail_s.1, ⟨hcNew_nd, htail_s.2.1, fun b hb b' hb' hEq => ?_⟩,
          fun b hb b' hb' hEq => ?_⟩
        · rcases List.mem_map.1 hb with ⟨x, hx, rfl⟩
          exact hcNew_disj x hx (by
            simp only [clowBlocks_def]
            rw [List.flatten_append, List.map_append]
            exact List.mem_append_right _ (hEq ▸ hb'))
        · rcases List.mem_append.1 hb' with hb'1 | hb'2
          · rcases List.mem_map.1 hb'1 with ⟨x, hx, rfl⟩
            exact hcNew_disj x hx (by
              simp only [clowBlocks_def]
              rw [List.flatten_append, List.map_append]
              exact List.mem_append_left _ (hEq.symm ▸ hb))
          · exact htail_s.2.2 b hb b' hb'2 hEq
      have hca_lt_cNew : clowHead ht ca < clowHead ht cNew := by
        cases hcn : cNew with
        | nil => rw [hcn] at hcNew_val; exact False.elim hcNew_val
        | cons w₀ ws' =>
          have hmem : blockOf w₀ ∈ (vr :: p₂).map blockOf :=
            (sameOrientedCycle_mem_blocks (hcn ▸ hsim_cNew) _).2
              (List.mem_map_of_mem (List.mem_cons_self ..))
          rcases List.mem_map.1 hmem with ⟨y, hy, hyb⟩
          rw [hca_eq] at hca_val
          have hlt := hca_val.2.1 y (by
            rcases List.mem_cons.1 hy with rfl | hy'
            · simp
            · simp [hy'])
          simpa [hca_eq, clowHead_cons, hyb] using hlt
      have hC'_val : IsValidClowSeq ht C' := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hC', List.map_append, List.map_cons, List.map_append, List.map_cons,
            List.sum_append, List.sum_cons, List.sum_append, List.sum_cons]
          rw [hC, htail_eq, List.map_append, List.map_cons, List.map_append,
            List.sum_append, List.sum_cons, List.sum_append] at hlenC
          have hlen_ca : ca.length = (v₀ :: p₁').length + (p₂.length + 1) + 1 + s.length := by
            rw [hca_eq]; simp; omega
          have hlen_ca' : ((v₀ :: p₁') ++ vr :: s).length = (v₀ :: p₁').length + 1 + s.length := by
            simp; omega
          omega
        · intro d hd
          rw [hC'] at hd
          simp only [List.mem_append, List.mem_cons] at hd
          rcases hd with h1 | rfl | h2 | rfl | h3
          · exact hpref_val d h1
          · exact hca'_val
          · exact htail_val d (by rw [htail_eq]; simp [h2])
          · exact hcNew_val
          · exact htail_val d (by rw [htail_eq]; simp [h3])
        · have hhd_eq : clowHead ht ((v₀ :: p₁') ++ vr :: s) = clowHead ht ca := by
            simp [hca_eq, clowHead_cons]
          rw [hC', List.map_append, List.map_cons, hhd_eq, List.pairwise_append]
          rw [hC, htail_eq, List.map_append, List.map_cons, List.pairwise_append] at hincC
          refine ⟨hincC.1, ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨fun h hh => ?_, hpw_new⟩
            rw [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hh
            rcases hh with h1 | rfl | h2
            · exact (List.pairwise_cons.1 hincC.2.1).1 h
                (by rw [List.map_append]; exact List.mem_append_left _ h1)
            · exact hca_lt_cNew
            · exact (List.pairwise_cons.1 hincC.2.1).1 h
                (by rw [List.map_append]; exact List.mem_append_right _ h2)
          · intro a ha b hb
            rcases List.mem_cons.1 hb with rfl | hb_tail
            · exact hincC.2.2 a ha (clowHead ht ca) (List.mem_cons_self ..)
            · rw [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hb_tail
              rcases hb_tail with h1 | rfl | h2
              · exact hincC.2.2 a ha b (List.mem_cons_of_mem _ (by
                  rw [List.map_append]; exact List.mem_append_left _ h1))
              · exact lt_trans (hincC.2.2 a ha (clowHead ht ca) (List.mem_cons_self ..)) hca_lt_cNew
              · exact hincC.2.2 a ha b (List.mem_cons_of_mem _ (by
                  rw [List.map_append]; exact List.mem_append_right _ h2))
      have hC'_ne : C' ≠ C := by
        intro hEq
        have := congrArg List.length hEq
        rw [hC', hC, htail_eq] at this; simp at this
      have hvr_in_cNew : blockOf vr ∈ cNew.map blockOf :=
        (sameOrientedCycle_mem_blocks hsim_cNew _).1 (List.mem_map_of_mem (List.mem_cons_self ..))
      have hvr_in_tail' : blockOf vr ∈ clowBlocks (t₁ ++ cNew :: t₂) := by
        simp only [clowBlocks_def]
        rw [List.flatten_append, List.flatten_cons, List.map_append, List.map_append]
        exact List.mem_append_right _ (List.mem_append_left _ hvr_in_cNew)
      have hca't'_ns : ¬IsSimpleClowSeq (ca' :: (t₁ ++ cNew :: t₂)) := by
        intro hs
        have hdisj := ((isSimpleClowSeq_cons_iff ca' (t₁ ++ cNew :: t₂)).1 hs).2.2
        exact hdisj vr (by simp [ca']) hvr_in_tail'
      have hC'_ns : ¬IsSimpleClowSeq C' := fun hs =>
        hca't'_ns (isSimpleClowSeq_of_append_right (hC' ▸ hs))
      have hsym : MSVStep ht C' C := by
        have hp₁_nd : ((v₀ :: p₁').map blockOf).Nodup := by
          rw [hp_eq, List.map_append, List.nodup_append] at hp_nd; exact hp_nd.1
        have hp₁_disj : ∀ x ∈ v₀ :: p₁', blockOf x ∉ clowBlocks (t₁ ++ cNew :: t₂) := by
          intro x hx hmem
          simp only [clowBlocks_def] at hmem
          rw [List.flatten_append, List.flatten_cons, List.map_append, List.map_append,
            List.mem_append, List.mem_append] at hmem
          rcases hmem with h1 | h2 | h3
          · exact hp_disj x (by rw [hp_eq]; exact List.mem_append_left _ hx) (by
              simp only [clowBlocks_def]; rw [htail_eq, List.flatten_append, List.map_append];
              exact List.mem_append_left _ h1)
          · have hmem' : blockOf x ∈ (vr :: p₂).map blockOf :=
              (sameOrientedCycle_mem_blocks hsim_cNew _).2 h2
            rw [hp_eq, List.map_append, List.nodup_append] at hp_nd
            exact hp_nd.2.2 (blockOf x) (List.mem_map_of_mem hx) (blockOf x) hmem' rfl
          · exact hp_disj x (by rw [hp_eq]; exact List.mem_append_left _ hx) (by
              simp only [clowBlocks_def]; rw [htail_eq, List.flatten_append, List.map_append];
              exact List.mem_append_right _ h3)
        refine ⟨pref, ca', t₁ ++ cNew :: t₂, v₀ :: p₁', vr, s, hC', htail'_s, hca't'_ns,
          rfl, hp₁_nd, hp₁_disj, Or.inl hvr_in_tail',
          Or.inl ⟨t₁, cNew, t₂, p₂, rfl, hvr_in_cNew, sameOrientedCycle_symm hsim_cNew,
            by rw [hC, hca, hp_eq, htail_eq]⟩⟩
      exact ⟨hC'_val, hC'_ns, hC'_ne, hsym⟩
    · -- **CASE 3**
      have hp₁_ne : p₁ ≠ [] := by
        intro h0; subst h0; simp only [List.nil_append] at hp_eq
        have hca_eq : ca = mate vr :: (p₂ ++ vr :: s) := by rw [hca, hp_eq]; simp
        rw [hca_eq] at hca_val
        have hlt := hca_val.2.1 vr (by simp)
        rw [blockOf_mate] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨v₀, p₁', rfl⟩ : ∃ v₀ p₁', p₁ = v₀ :: p₁' := List.exists_cons_of_ne_nil hp₁_ne
      have hca_eq : ca = v₀ :: (p₁' ++ mate vr :: p₂ ++ vr :: s) := by rw [hca, hp_eq]; simp
      let p₂' := p₂.reverse.map mate
      let ca' : List (Fin (2 * t)) := v₀ :: (p₁' ++ mate vr :: p₂' ++ vr :: s)
      have hp₂_ne : p₂ ≠ [] := by
        intro h0; subst h0
        rw [hca_eq] at hca_val
        have hnm : NoAdjMate (((v₀ :: p₁') ++ mate vr :: []) ++ vr :: (s ++ [v₀])) := by
          have := hca_val.2.2; simpa [NoMateStep_nil, NoMateStep_cons] using this
        have h1 : ((v₀ :: p₁') ++ [mate vr]) ++ vr :: (s ++ [v₀]) =
            (v₀ :: p₁') ++ mate vr :: (vr :: s ++ [v₀]) := by simp
        rw [h1, noAdjMate_append_cons] at hnm
        have h2 := hnm.2
        simp only [List.cons_append, NoAdjMate_cons_cons, mate_mate] at h2
        exact h2.1 rfl
      have hca'_val : IsValidClow ca' := by
        rw [hca_eq] at hca_val
        refine ⟨hca_val.1, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with (h1 | h2 | h3) | h4 | h5
          · exact hca_val.2.1 x (by simp [h1])
          · rw [h2]; exact hca_val.2.1 (mate vr) (by simp)
          · rcases List.mem_map.1 h3 with ⟨y, hy, rfl⟩
            rw [blockOf_mate]
            exact hca_val.2.1 y (by simp [List.mem_reverse.1 hy])
          · rw [h4]; exact hca_val.2.1 vr (by simp)
          · exact hca_val.2.1 x (by simp [h5])
        · have hnm : NoAdjMate (((v₀ :: p₁') ++ mate vr :: p₂) ++ vr :: (s ++ [v₀])) := by
            have := hca_val.2.2; simpa [NoMateStep_nil, NoMateStep_cons] using this
          rw [noAdjMate_append_cons] at hnm
          have hleft := hnm.1
          have hleft' : ((v₀ :: p₁') ++ mate vr :: p₂) ++ [vr] =
              (v₀ :: p₁') ++ mate vr :: (p₂ ++ [vr]) := by simp
          rw [hleft', noAdjMate_append_cons] at hleft
          have hrev : NoAdjMate ((mate vr :: p₂ ++ [vr]).reverse.map mate) :=
            (noAdjMate_reverse_map_mate _).2 hleft.2
          have hrev_eq : (mate vr :: p₂ ++ [vr]).reverse.map mate =
              mate vr :: p₂' ++ [vr] := by
            simp [p₂', mate_mate]
          rw [hrev_eq] at hrev
          change NoAdjMate ((v₀ :: p₁' ++ mate vr :: p₂' ++ vr :: s) ++ [v₀])
          have hsplit : (v₀ :: p₁' ++ mate vr :: p₂' ++ vr :: s) ++ [v₀] =
              ((v₀ :: p₁') ++ mate vr :: p₂') ++ vr :: (s ++ [v₀]) := by simp
          rw [hsplit, noAdjMate_append_cons]
          refine ⟨?_, hnm.2⟩
          have hsplit2 : ((v₀ :: p₁') ++ mate vr :: p₂') ++ [vr] =
              (v₀ :: p₁') ++ mate vr :: (p₂' ++ [vr]) := by simp
          rw [hsplit2, noAdjMate_append_cons]
          exact ⟨hleft.1, hrev⟩
      have hpNew_nd : (((v₀ :: p₁') ++ mate vr :: p₂').map blockOf).Nodup := by
        have hp_nd' : ((v₀ :: p₁').map blockOf ++ blockOf (mate vr) :: p₂.map blockOf).Nodup := by
          simpa [hp_eq] using hp_nd
        have hblk : p₂'.map blockOf = (p₂.map blockOf).reverse :=
          map_blockOf_reverse_map_mate p₂
        have hmap : ((v₀ :: p₁') ++ mate vr :: p₂').map blockOf =
            (v₀ :: p₁').map blockOf ++ blockOf (mate vr) :: p₂'.map blockOf := by simp
        rw [hmap, hblk, List.nodup_append]
        rw [List.nodup_append] at hp_nd'
        refine ⟨hp_nd'.1, ?_, fun b hb b' hb' => ?_⟩
        · rw [List.nodup_cons] at hp_nd' ⊢
          exact ⟨fun hm => hp_nd'.2.1.1 (List.mem_reverse.1 hm),
            List.nodup_reverse.2 hp_nd'.2.1.2⟩
        · rcases List.mem_cons.1 hb' with rfl | hrev
          · exact hp_nd'.2.2 b hb (blockOf (mate vr)) (List.mem_cons_self ..)
          · exact hp_nd'.2.2 b hb b' (List.mem_cons_of_mem _ (List.mem_reverse.1 hrev))
      have hpNew_disj : ∀ x ∈ (v₀ :: p₁') ++ mate vr :: p₂', blockOf x ∉ clowBlocks tail := by
        intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | h1) | h2 | h3
        · exact hp_disj x (by rw [hp_eq]; simp)
        · exact hp_disj x (by rw [hp_eq]; simp [h1])
        · rw [h2]; exact hp_disj (mate vr) (by rw [hp_eq]; simp)
        · rcases List.mem_map.1 h3 with ⟨y, hy, rfl⟩
          rw [blockOf_mate]
          exact hp_disj y (by rw [hp_eq]; simp [List.mem_reverse.1 hy])
      have hC'_val : IsValidClowSeq ht C' := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hC', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          rw [hC, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hlenC
          have hlen_eq : ca'.length = ca.length := by simp [ca', hca_eq, p₂']
          change (pref.map List.length).sum + (ca'.length + (tail.map List.length).sum) = t
          omega
        · intro d hd
          rw [hC'] at hd
          simp only [List.mem_append, List.mem_cons] at hd
          rcases hd with h1 | rfl | h2
          · exact hpref_val d h1
          · exact hca'_val
          · exact htail_val d h2
        · have hhd_eq : clowHead ht ca' = clowHead ht ca := by simp [ca', hca_eq, clowHead_cons]
          rw [hC']
          change ((pref ++ ca' :: tail).map (clowHead ht)).Pairwise (· < ·)
          rw [List.map_append, List.map_cons, hhd_eq]
          rw [hC, List.map_append, List.map_cons] at hincC
          exact hincC
      have hca't_ns : ¬IsSimpleClowSeq (ca' :: tail) := by
        intro hs
        have hnd := ((isSimpleClowSeq_cons_iff ca' tail).1 hs).1
        have hsplit : ca' = ((v₀ :: p₁') ++ mate vr :: p₂') ++ vr :: s := by simp [ca']
        rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnd
        exact hnd.2.2 (blockOf (mate vr)) (by simp) (blockOf vr) (List.mem_cons_self ..)
          (blockOf_mate vr)
      have hC'_ns : ¬IsSimpleClowSeq C' := fun hs =>
        hca't_ns (isSimpleClowSeq_of_append_right (hC' ▸ hs))
      have hp₂_ne_rev : p₂' ≠ p₂ := by
        intro hEq
        obtain ⟨x, rest, hx⟩ : ∃ x rest, p₂ = x :: rest := List.exists_cons_of_ne_nil hp₂_ne
        have hnd_p₂ : (p₂.map blockOf).Nodup := by
          rw [hp_eq, List.map_append, List.map_cons, List.nodup_append] at hp_nd
          exact (List.nodup_cons.1 hp_nd.2.1).2
        have hlast : p₂ = p₂.dropLast ++ [p₂.getLast hp₂_ne] :=
          (List.dropLast_append_getLast hp₂_ne).symm
        have hfirst : p₂' = mate (p₂.getLast hp₂_ne) :: (p₂.dropLast.reverse.map mate) := by
          dsimp only [p₂']
          conv_lhs => rw [hlast]
          simp
        have hhead : mate (p₂.getLast hp₂_ne) = x := by
          exact (List.cons.inj (hfirst.symm.trans (hEq.trans hx))).1
        have hblk : blockOf (p₂.getLast hp₂_ne) = blockOf x := by
          rw [← hhead, blockOf_mate]
        cases rest with
        | nil =>
          have hgl : p₂.getLast hp₂_ne = x := by simp [hx]
          rw [hgl] at hhead
          exact mate_ne x hhead
        | cons y rest' =>
          have hgl_mem : p₂.getLast hp₂_ne ∈ y :: rest' := by
            have hgl : p₂.getLast hp₂_ne = (y :: rest').getLast (List.cons_ne_nil _ _) := by
              simp [hx]
            rw [hgl]
            exact List.getLast_mem (List.cons_ne_nil y rest')
          rw [hx, List.map_cons, List.nodup_cons] at hnd_p₂
          exact hnd_p₂.1 (hblk ▸ List.mem_map_of_mem hgl_mem)
      have hC'_ne : C' ≠ C := by
        intro hEq
        rw [hC', hC] at hEq
        have hca_eq' : ca' = ca := (List.cons.inj (List.append_cancel_left hEq)).1
        simp only [ca', hca_eq] at hca_eq'
        have h1 := (List.cons.inj hca_eq').2
        have h2 : p₁' ++ mate vr :: (p₂' ++ vr :: s) = p₁' ++ mate vr :: (p₂ ++ vr :: s) := by
          simpa [List.append_assoc] using h1
        have h3 := (List.cons.inj (List.append_cancel_left h2)).2
        exact hp₂_ne_rev (List.append_cancel_right h3)
      have hsym : MSVStep ht C' C := by
        have hinv : p₂'.reverse.map mate = p₂ := reverse_map_mate_invol p₂
        refine ⟨pref, ca', tail, (v₀ :: p₁') ++ mate vr :: p₂', vr, s, hC', htail_s, hca't_ns,
          by simp [ca'], hpNew_nd, hpNew_disj,
          Or.inr (by rw [← blockOf_mate vr]; simp),
          Or.inr (Or.inr ⟨hvr_ntail, v₀ :: p₁', p₂', rfl,
            by rw [hC, hca, hp_eq, hinv]⟩)⟩
      exact ⟨hC'_val, hC'_ns, hC'_ne, hsym⟩
  -- Existence and uniqueness of `C'`
  refine ⟨?_, hprops⟩
  rcases exists_active_split C hns with ⟨pref, ca, tail, hC, htail_s, hcat_ns⟩
  rcases exists_first_collision ca tail htail_s hcat_ns with
    ⟨p, vr, s, hca, hp_nd, hp_disj, hcoll⟩
  have hex : ∃ C', MSVStep ht C C' := by
    by_cases hvr_tail : blockOf vr ∈ clowBlocks tail
    · rcases exists_clow_split_of_mem_clowBlocks hvr_tail with ⟨t₁, cb, t₂, htail_eq, hvr_cb⟩
      rcases exists_orient_to cb vr hvr_cb with ⟨ws, hsim⟩
      exact ⟨pref ++ (p ++ vr :: ws ++ vr :: s) :: (t₁ ++ t₂),
        ⟨pref, ca, tail, p, vr, s, hC, htail_s, hcat_ns, hca, hp_nd, hp_disj, hcoll,
          Or.inl ⟨t₁, cb, t₂, ws, htail_eq, hvr_cb, hsim, rfl⟩⟩⟩
    · have hvr_p : blockOf vr ∈ p.map blockOf := hcoll.resolve_left hvr_tail
      rcases exists_split_of_mem_map hvr_p with ⟨p₁, vq, p₂, hp_eq, hvq_blk⟩
      rcases blockOf_eq_iff.1 hvq_blk.symm with hvq_eq | hvq_eq
      · rw [hvq_eq] at hp_eq
        have hca_val : IsValidClow ca := hclows ca (by rw [hC]; simp)
        have hcyc_nd : ((vr :: p₂).map blockOf).Nodup := by
          rw [hp_eq, List.map_append, List.nodup_append] at hp_nd; exact hp_nd.2.1
        have hcyc_nm : NoMateStep (vr :: p₂) := by
          have hp₁_ne : p₁ ≠ [] := by
            intro h0; subst h0; simp only [List.nil_append] at hp_eq
            have hca_eq : ca = vr :: (p₂ ++ vr :: s) := by rw [hca, hp_eq]; simp
            rw [hca_eq] at hca_val
            exact lt_irrefl _ (hca_val.2.1 vr (by simp))
          obtain ⟨v₀, p₁', rfl⟩ := List.exists_cons_of_ne_nil hp₁_ne
          have hca_eq : ca = v₀ :: (p₁' ++ vr :: p₂ ++ vr :: s) := by rw [hca, hp_eq]; simp
          rw [hca_eq] at hca_val
          have hnm : NoAdjMate (((v₀ :: p₁') ++ vr :: p₂) ++ vr :: (s ++ [v₀])) := by
            have := hca_val.2.2; simpa [NoMateStep_nil, NoMateStep_cons] using this
          rw [noAdjMate_append_cons] at hnm
          have h1 := hnm.1
          have h1' : ((v₀ :: p₁') ++ vr :: p₂) ++ [vr] = (v₀ :: p₁') ++ vr :: (p₂ ++ [vr]) := by
            simp
          rw [h1', noAdjMate_append_cons] at h1
          exact h1.2
        rcases (exists_unique_validClow_equiv (vr :: p₂) (List.cons_ne_nil _ _) hcyc_nd
            hcyc_nm).exists with ⟨cNew, hcNew_val, hsim_cNew⟩
        have hinc_tail : (tail.map (clowHead ht)).Pairwise (· < ·) := by
          rw [hC, List.map_append, List.map_cons, List.pairwise_append] at hincC
          exact (List.pairwise_cons.1 hincC.2.1).2
        have hnot_hd : clowHead ht cNew ∉ tail.map (clowHead ht) := by
          intro hmem
          rcases List.mem_map.1 hmem with ⟨d, hd, hhd⟩
          cases hcn : cNew with
          | nil => rw [hcn] at hcNew_val; exact False.elim hcNew_val
          | cons w₀ ws' =>
            have hhd_tail : blockOf w₀ ∈ clowBlocks tail := by
              cases d with
              | nil => exact False.elim (hclows [] (by rw [hC]; simp [hd]))
              | cons u₀ us' =>
                have hbw : blockOf w₀ = blockOf u₀ := by
                  simpa [hcn, clowHead_cons] using hhd.symm
                rw [hbw]; simp only [clowBlocks_def]
                exact List.mem_map_of_mem (List.mem_flatten.2 ⟨u₀ :: us', hd,
                  List.mem_cons_self ..⟩)
            have hbw_cyc : blockOf w₀ ∈ (vr :: p₂).map blockOf :=
              (sameOrientedCycle_mem_blocks (hcn ▸ hsim_cNew) _).2
                (List.mem_map_of_mem (List.mem_cons_self ..))
            rcases List.mem_map.1 hbw_cyc with ⟨y, hy, hyb⟩
            exact hp_disj y (by rw [hp_eq]; exact List.mem_append_right _ hy) (hyb ▸ hhd_tail)
        rcases exists_unique_insert_sorted ht cNew tail hinc_tail hnot_hd with
          ⟨t₁, t₂, htail_eq, hpw⟩
        exact ⟨pref ++ (p₁ ++ vr :: s) :: (t₁ ++ cNew :: t₂),
          ⟨pref, ca, tail, p, vr, s, hC, htail_s, hcat_ns, hca, hp_nd, hp_disj, hcoll,
            Or.inr (Or.inl ⟨hvr_tail, p₁, p₂, cNew, t₁, t₂, hp_eq, hcNew_val, hsim_cNew,
              htail_eq, hpw, rfl⟩)⟩⟩
      · rw [hvq_eq] at hp_eq
        exact ⟨pref ++ (p₁ ++ mate vr :: (p₂.reverse.map mate) ++ vr :: s) :: tail,
          ⟨pref, ca, tail, p, vr, s, hC, htail_s, hcat_ns, hca, hp_nd, hp_disj, hcoll,
            Or.inr (Or.inr ⟨hvr_tail, p₁, p₂, hp_eq, rfl⟩)⟩⟩
  rcases hex with ⟨C₀, hC₀⟩
  refine ⟨C₀, hC₀, ?_⟩
  intro C' hC'
  rcases hC₀ with ⟨pref₁, ca₁, tail₁, p₁, vr₁, s₁, hC₁, hs₁, hns₁, hca₁, hnd₁, hdisj₁, hcoll₁, hc₁⟩
  rcases hC' with ⟨pref₂, ca₂, tail₂, p₂, vr₂, s₂, hC₂, hs₂, hns₂, hca₂, hnd₂, hdisj₂, hcoll₂, hc₂⟩
  rcases active_split_unique (hC₁.symm.trans hC₂) hs₁ hns₁ hs₂ hns₂ with ⟨rfl, rfl, rfl⟩
  rcases first_collision_unique (hca₁.symm.trans hca₂) hnd₁ hdisj₁ hcoll₁ hnd₂ hdisj₂ hcoll₂ with
    ⟨rfl, rfl, rfl⟩
  rcases hc₁ with
    ⟨t₁, cb₁, t₂, ws₁, ht1, hvb1, hsim1, hEq1⟩ |
    ⟨hnt1, q₁, r₁, cN1, u₁, u₂, hp1, hv1, hsN1, ht1, hpw1, hEq1⟩ |
    ⟨hnt1, q₁, r₁, hp1, hEq1⟩
  · rcases hc₂ with
      ⟨t₁', cb₂, t₂', ws₂, ht2, hvb2, hsim2, hEq2⟩ |
      ⟨hnt2, _⟩ |
      ⟨hnt2, _⟩
    · rcases clow_split_unique_of_simple (ht1.symm.trans ht2) (ht1 ▸ hs₁) hvb1 hvb2 with
        ⟨rfl, rfl, rfl⟩
      have hcb_nd : (cb₁.map blockOf).Nodup :=
        ((isSimpleClowSeq_cons_iff cb₁ t₂).1 (isSimpleClowSeq_of_append_right (ht1 ▸ hs₁))).1
      have hws1_nd : ((vr₁ :: ws₁).map blockOf).Nodup :=
        (sameOrientedCycle_nodup_blocks hsim1).1 hcb_nd
      have hws_eq : ws₁ = ws₂ := eq_of_sameOrientedCycle_of_head_eq hws1_nd
        (sameOrientedCycle_trans (sameOrientedCycle_symm hsim1) hsim2)
      rw [hEq2, hEq1, hws_eq]
    · exact absurd (by
        rw [ht1]; simp only [clowBlocks_def]; rw [List.flatten_append, List.flatten_cons,
        List.map_append,
          List.map_append]; exact List.mem_append_right _ (List.mem_append_left _ hvb1))
        hnt2
    · exact absurd (by
        rw [ht1]; simp only [clowBlocks_def]; rw [List.flatten_append, List.flatten_cons,
        List.map_append,
          List.map_append]; exact List.mem_append_right _ (List.mem_append_left _ hvb1))
        hnt2
  · rcases hc₂ with
      ⟨t₁', cb₂, t₂', _, ht2, hvb2, _, _⟩ |
      ⟨_, q₂, r₂, cN2, v₁, v₂, hp2, hv2, hsN2, ht2, hpw2, hEq2⟩ |
      ⟨_, q₂, r₂, hp2, _⟩
    · exact absurd (by
        rw [ht2]; simp only [clowBlocks_def]; rw [List.flatten_append, List.flatten_cons,
        List.map_append,
          List.map_append]; exact List.mem_append_right _ (List.mem_append_left _ hvb2))
        hnt1
    · rcases split_unique_of_nodup_map (hp1.symm.trans hp2) (hp1 ▸ hnd₁) rfl with ⟨rfl, _, rfl⟩
      have hcyc_nd : ((vr₁ :: r₁).map blockOf).Nodup := by
        rw [hp1, List.map_append, List.nodup_append] at hnd₁; exact hnd₁.2.1
      have hcyc_nm : NoMateStep (vr₁ :: r₁) :=
        (sameOrientedCycle_noMateStep hsN1).2 (isValidClow_noMateStep hv1)
      have hcN_eq : cN1 = cN2 :=
        (exists_unique_validClow_equiv (vr₁ :: r₁) (List.cons_ne_nil _ _) hcyc_nd hcyc_nm).unique
          ⟨hv1, hsN1⟩ ⟨hv2, hsN2⟩
      subst hcN_eq
      have hu_eq : u₁ = v₁ ∧ u₂ = v₂ := by
        have hlen : u₁.length = v₁.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hE := ht1.symm.trans ht2
            have htk := congrArg (List.take v₁.length) hE
            rw [List.take_left] at htk
            have h1 : ∃ x ∈ u₂, x ∈ v₁ := by
              have hne_u₂ : u₂ ≠ [] := by
                intro h0; subst h0; have := congrArg List.length hE; simp at this; omega
              obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne_u₂
              refine ⟨x, by simp [hx], ?_⟩
              rw [← htk, List.take_append, hx]
              cases hdiff : v₁.length - u₁.length with
              | zero => omega
              | succ k => simp
            rcases h1 with ⟨x, hxu₂, hxv₁⟩
            have hlt1 : clowHead ht cN1 < clowHead ht x := by
              rw [List.map_append, List.map_cons, List.pairwise_append] at hpw1
              exact (List.pairwise_cons.1 hpw1.2.1).1 _ (List.mem_map_of_mem hxu₂)
            have hlt2 : clowHead ht x < clowHead ht cN1 := by
              rw [List.map_append, List.map_cons, List.pairwise_append] at hpw2
              exact hpw2.2.2 _ (List.mem_map_of_mem hxv₁) _ (List.mem_cons_self ..)
            exact lt_asymm hlt1 hlt2
          · have hE := ht2.symm.trans ht1
            have htk := congrArg (List.take u₁.length) hE
            rw [List.take_left] at htk
            have h1 : ∃ x ∈ v₂, x ∈ u₁ := by
              have hne_v₂ : v₂ ≠ [] := by
                intro h0; subst h0; have := congrArg List.length hE; simp at this; omega
              obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne_v₂
              refine ⟨x, by simp [hx], ?_⟩
              rw [← htk, List.take_append, hx]
              cases hdiff : u₁.length - v₁.length with
              | zero => omega
              | succ k => simp
            rcases h1 with ⟨x, hxv₂, hxu₁⟩
            have hlt1 : clowHead ht cN1 < clowHead ht x := by
              rw [List.map_append, List.map_cons, List.pairwise_append] at hpw2
              exact (List.pairwise_cons.1 hpw2.2.1).1 _ (List.mem_map_of_mem hxv₂)
            have hlt2 : clowHead ht x < clowHead ht cN1 := by
              rw [List.map_append, List.map_cons, List.pairwise_append] at hpw1
              exact hpw1.2.2 _ (List.mem_map_of_mem hxu₁) _ (List.mem_cons_self ..)
            exact lt_asymm hlt1 hlt2
        have hE := ht1.symm.trans ht2
        have hu₁ : u₁ = v₁ := by
          have htk := congrArg (List.take u₁.length) hE
          rw [List.take_left, hlen, List.take_left] at htk; exact htk
        subst hu₁
        exact ⟨rfl, List.append_cancel_left hE⟩
      rw [hEq2, hEq1, hu_eq.1, hu_eq.2]
    · rcases split_unique_of_nodup_map (hp1.symm.trans hp2) (hp1 ▸ hnd₁)
          (blockOf_mate vr₁).symm with ⟨_, hbad, _⟩
      exact absurd hbad.symm (mate_ne vr₁)
  · rcases hc₂ with
      ⟨t₁', cb₂, t₂', _, ht2, hvb2, _, _⟩ |
      ⟨_, q₂, r₂, _, _, _, hp2, _, _, _, _, _⟩ |
      ⟨_, q₂, r₂, hp2, hEq2⟩
    · exact absurd (by
        rw [ht2]; simp only [clowBlocks_def]; rw [List.flatten_append, List.flatten_cons,
        List.map_append,
          List.map_append]; exact List.mem_append_right _ (List.mem_append_left _ hvb2))
        hnt1
    · rcases split_unique_of_nodup_map (hp1.symm.trans hp2) (hp1 ▸ hnd₁) (blockOf_mate vr₁) with
        ⟨_, hbad, _⟩
      exact absurd hbad (mate_ne vr₁)
    · rcases split_unique_of_nodup_map (hp1.symm.trans hp2) (hp1 ▸ hnd₁) rfl with ⟨rfl, _, rfl⟩
      rw [hEq2, hEq1]

/-- **MSV04 Non-Simple Clow Cancellation (division-free, over EVERY commutative ring `R`)**:
for any finite set `S` of valid clow sequences closed under `MSVStep`, the sum of
`clowSeqWeight A C` over all non-simple `C ∈ S` vanishes identically! -/
theorem sum_nonSimple_clowSeqWeight_eq_zero {R : Type*} [CommRing R] {t : ℕ} (ht : 0 < t)
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    (S : Finset (List (List (Fin (2 * t)))))
    (hS_val : ∀ C ∈ S, IsValidClowSeq ht C)
    (hS_closed : ∀ C ∈ S, ∀ C', MSVStep ht C C' → C' ∈ S) :
    ∑ C ∈ S.filter (fun C => ¬IsSimpleClowSeq C), clowSeqWeight A C = 0 := by
  classical
  let T := S.filter (fun C => ¬IsSimpleClowSeq C)
  have hT_mem : ∀ C ∈ T, IsValidClowSeq ht C ∧ ¬IsSimpleClowSeq C := fun C hC =>
    ⟨hS_val C (Finset.mem_filter.1 hC).1, (Finset.mem_filter.1 hC).2⟩
  let inv : List (List (Fin (2 * t))) → List (List (Fin (2 * t))) := fun C =>
    if h : C ∈ T then
      Classical.choose (msvStep_spec ht (hT_mem C h).1 (hT_mem C h).2).1.exists
    else C
  have hinv_step : ∀ C (hC : C ∈ T), MSVStep ht C (inv C) := by
    intro C hC
    simp only [inv, hC, ↓reduceDIte]
    exact Classical.choose_spec (msvStep_spec ht (hT_mem C hC).1 (hT_mem C hC).2).1.exists
  have hinv_mem : ∀ C ∈ T, inv C ∈ T := by
    intro C hC
    have hs := hinv_step C hC
    have hp := (msvStep_spec ht (hT_mem C hC).1 (hT_mem C hC).2).2 (inv C) hs
    exact Finset.mem_filter.2 ⟨hS_closed C (Finset.mem_filter.1 hC).1 (inv C) hs, hp.2.1⟩
  have hinv_invol : ∀ C ∈ T, inv (inv C) = C := by
    intro C hC
    have h1 := hinv_step C hC
    have hp := (msvStep_spec ht (hT_mem C hC).1 (hT_mem C hC).2).2 (inv C) h1
    have hinv_T : inv C ∈ T := hinv_mem C hC
    have h2 := hinv_step (inv C) hinv_T
    exact (msvStep_spec ht (hT_mem (inv C) hinv_T).1 (hT_mem (inv C) hinv_T).2).1.unique
      h2 hp.2.2.2
  have hinv_ne : ∀ C ∈ T, inv C ≠ C := by
    intro C hC
    exact ((msvStep_spec ht (hT_mem C hC).1 (hT_mem C hC).2).2 (inv C) (hinv_step C hC)).2.2.1
  have hinv_wt : ∀ C ∈ T, clowSeqWeight A (inv C) = -clowSeqWeight A C := by
    intro C hC
    exact msvStep_weight ht hA (hT_mem C hC).1 (hinv_step C hC)
  suffices hpeel : ∀ (n : ℕ) (U : Finset (List (List (Fin (2 * t))))),
      U.card = n →
      (∀ C ∈ U, inv C ∈ U ∧ inv (inv C) = C ∧ inv C ≠ C ∧
        clowSeqWeight A (inv C) = -clowSeqWeight A C) →
      ∑ C ∈ U, clowSeqWeight A C = 0 by
    exact hpeel T.card T rfl fun C hC =>
      ⟨hinv_mem C hC, hinv_invol C hC, hinv_ne C hC, hinv_wt C hC⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hcard hU
    by_cases hU_emp : U = ∅
    · subst hU_emp; simp
    · obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 hU_emp
      rcases hU C hC with ⟨hinvC, hinvolC, hneC, hwtC⟩
      let U' := (U.erase C).erase (inv C)
      have hinvC_mem : inv C ∈ U.erase C := Finset.mem_erase.2 ⟨hneC, hinvC⟩
      have hcard' : U'.card < n := by
        have h1 : (U.erase C).card < U.card := Finset.card_erase_lt_of_mem hC
        have h2 : U'.card < (U.erase C).card := Finset.card_erase_lt_of_mem hinvC_mem
        omega
      have hU' : ∀ D ∈ U', inv D ∈ U' ∧ inv (inv D) = D ∧ inv D ≠ D ∧
          clowSeqWeight A (inv D) = -clowSeqWeight A D := by
        intro D hD
        have hD1 : D ≠ inv C := (Finset.mem_erase.1 hD).1
        have hD2 : D ∈ U.erase C := (Finset.mem_erase.1 hD).2
        have hD3 : D ≠ C := (Finset.mem_erase.1 hD2).1
        have hDU : D ∈ U := (Finset.mem_erase.1 hD2).2
        rcases hU D hDU with ⟨hiD, hinvD, hneD, hwtD⟩
        refine ⟨Finset.mem_erase.2 ⟨fun hEq => hD3 (by rw [← hinvD, hEq, hinvolC]),
          Finset.mem_erase.2 ⟨fun hEq => hD1 (by rw [← hinvD, hEq]), hiD⟩⟩, hinvD, hneD, hwtD⟩
      have hsum' : ∑ D ∈ U', clowSeqWeight A D = 0 := ih U'.card hcard' U' rfl hU'
      have hsplit1 : ∑ D ∈ U, clowSeqWeight A D =
          clowSeqWeight A C + ∑ D ∈ U.erase C, clowSeqWeight A D :=
        (Finset.add_sum_erase U _ hC).symm
      have hsplit2 : ∑ D ∈ U.erase C, clowSeqWeight A D =
          clowSeqWeight A (inv C) + ∑ D ∈ U', clowSeqWeight A D :=
        (Finset.add_sum_erase (U.erase C) _ hinvC_mem).symm
      rw [hsplit1, hsplit2, hsum', add_zero, hwtC, add_neg_cancel]

end InvolutionProof

end Papers.arxiv_2112_00792
