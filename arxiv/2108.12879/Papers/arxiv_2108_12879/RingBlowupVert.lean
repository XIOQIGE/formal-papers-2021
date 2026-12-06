module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12879.RingBlowupPlanar

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Vertical and Horizontal Bar Wire Validity for the Chimney Layout (Lemma 9)

Proves `rbAllInternals_d_of_x_eq`, `rbPt_re_of_im_eq_bar`, `isValidHorizBar_no_vertex`,
`isValidVert_legGap`, and `isValidVert_chimneyWire`, supplying the geometric invariants for
`RingBlowupDrawing.lean`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph Complex Set

section WireValidity

/-- Exact characterization of all `t ∈ rbAllInternals` sharing `x`-coordinate with a leg vertical
(`rbXStart m c`, `rbXBase m c f + 64`, or chimney wire `rbXBase m c f + dx`). -/
theorem rbAllInternals_d_of_x_eq (A : UnweightedGraph) {t : RBTag}
    (ht : t ∈ rbAllInternals A.length (edgeListRaw A)) :
    let E := edgeListRaw A
    let m := E.length
    -- (1) At `rbXStart m c`, only `rbDTrack m` or `rbDBar m f₀ + 20` or `rbDBar m (c%m)` occur
    (∀ c, t.1.1 = rbXStart m c →
      t.1.2 = rbDTrack m ∨
      (rbLegChimneys E c (c % m) = [] ∧ t.1.2 = rbDBar m (c % m)) ∨
      (∃ hne : rbLegChimneys E c (c % m) ≠ [],
        t.1.2 = rbDBar m ((rbLegChimneys E c (c % m)).head hne) + 20)) ∧
    -- (2) At `rbXBase m c f + 64`, only `df - 20`, `d(fNext) + 20`, or `rbDBar m (c % m)`
    (∀ c f, f < m → t.1.1 = rbXBase m c f + 64 →
      t.1.2 = rbDBar m f - 20 ∨
      (∃ (i : ℕ) (hi : i + 1 < (rbLegChimneys E c (c % m)).length),
        (rbLegChimneys E c (c % m))[i]'(by omega) = f ∧
        t.1.2 = rbDBar m ((rbLegChimneys E c (c % m))[i + 1]'hi) + 20) ∨
      (∃ hne : rbLegChimneys E c (c % m) ≠ [],
        (rbLegChimneys E c (c % m)).getLast hne = f ∧
        t.1.2 = rbDBar m (c % m))) ∧
    -- (3) At chimney wire `rbXBase m c f + dx` (`dx ∈ {0,16,32,48}`), only `df`/`df±20` or `dg±4`
    (∀ c f dx, f < m → dx ∈ ({0, 16, 32, 48} : Set ℕ) → t.1.1 = rbXBase m c f + dx →
      (dx = 0 ∧ t.1.2 = rbDBar m f) ∨
      (dx = 32 ∧ t.1.2 = rbDBar m f) ∨
      (dx = 16 ∧ t.1.2 = rbDBar m f + 20) ∨
      (dx = 48 ∧ t.1.2 = rbDBar m f - 20) ∨
      (∃ g, f < g ∧ g < m ∧ (t.1.2 = rbDBar m g + 4 ∨ t.1.2 = rbDBar m g - 4))) := by
  intro E m
  have hE_eq : edgeListRaw A = E := rfl
  have hm_eq : E.length = m := rfl
  rw [hE_eq] at ht
  have hstrip_eq : ∀ {c₁ c₂ off₁ off₂ : ℕ}, off₁ < rbWidth m → off₂ < rbWidth m →
      c₁ * rbWidth m + off₁ = c₂ * rbWidth m + off₂ → c₁ = c₂ ∧ off₁ = off₂ := by
    intro c₁ c₂ off₁ off₂ h1 h2 heq
    have hd : c₁ = c₂ := by
      rw [← rbStrip_div (m := m) (c := c₁) h1, ← rbStrip_div (m := m) (c := c₂) h2, heq]
    subst hd
    exact ⟨rfl, by omega⟩
  have hmod100 : ∀ c off, (c * rbWidth m + off) % 100 = off % 100 := by
    intro c off
    have : c * rbWidth m = 100 * (c * (m + 1)) := by simp only [rbWidth_eq]; ring
    rw [this, Nat.mul_add_mod]
  simp only [rbAllInternals_eq] at ht
  simp only [List.mem_flatMap, List.mem_range] at ht
  obtain ⟨r, hr, htr⟩ := ht
  rw [hm_eq] at hr
  simp only [rbEdgeInternals_eq] at htr
  simp only [List.mem_append, List.mem_reverse] at htr
  -- Helper handling `rbLegUpPts E c' r` where `c' % m = r`:
  have hleg_case : ∀ {c' : ℕ}, c' % m = r → t ∈ rbLegUpPts E c' r →
      (∀ c, t.1.1 = rbXStart m c →
        t.1.2 = rbDTrack m ∨
        (rbLegChimneys E c (c % m) = [] ∧ t.1.2 = rbDBar m (c % m)) ∨
        (∃ hne : rbLegChimneys E c (c % m) ≠ [],
          t.1.2 = rbDBar m ((rbLegChimneys E c (c % m)).head hne) + 20)) ∧
      (∀ c f, f < m → t.1.1 = rbXBase m c f + 64 →
        t.1.2 = rbDBar m f - 20 ∨
        (∃ (i : ℕ) (hi : i + 1 < (rbLegChimneys E c (c % m)).length),
          (rbLegChimneys E c (c % m))[i]'(by omega) = f ∧
          t.1.2 = rbDBar m ((rbLegChimneys E c (c % m))[i + 1]'hi) + 20) ∨
        (∃ hne : rbLegChimneys E c (c % m) ≠ [],
          (rbLegChimneys E c (c % m)).getLast hne = f ∧
          t.1.2 = rbDBar m (c % m))) ∧
      (∀ c f dx, f < m → dx ∈ ({0, 16, 32, 48} : Set ℕ) → t.1.1 = rbXBase m c f + dx →
        (dx = 0 ∧ t.1.2 = rbDBar m f) ∨ (dx = 32 ∧ t.1.2 = rbDBar m f) ∨
        (dx = 16 ∧ t.1.2 = rbDBar m f + 20) ∨ (dx = 48 ∧ t.1.2 = rbDBar m f - 20) ∨
        (∃ g, f < g ∧ g < m ∧ (t.1.2 = rbDBar m g + 4 ∨ t.1.2 = rbDBar m g - 4))) := by
    intro c' hc'm htL
    simp only [rbLegUpPts_eq] at htL; simp only [hm_eq] at htL
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at htL
    set cs := rbLegChimneys E c' r
    rcases htL with (rfl | ⟨i, hi, hblk⟩) | rfl
    · refine ⟨fun c _ ↦ Or.inl rfl, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
      · exfalso
        have hm := congrArg (· % 100) heq
        simp only [rbXStart_eq, rbXBase_eq] at hm
        simp only [Nat.add_assoc, hmod100] at hm; omega
      · exfalso
        have hm := congrArg (· % 100) heq
        simp only [rbXStart_eq, rbXBase_eq] at hm
        simp only [Nat.add_assoc, hmod100] at hm
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
        rcases hdx with rfl | rfl | rfl | rfl <;> omega
    · set fi := cs.getD i 0
      have hfi_mem : fi ∈ cs := by
        rw [show fi = cs[i]'hi from List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      have hfi_lt : fi < m := lt_trans ((mem_rbLegChimneys_iff E c' r fi).mp hfi_mem).1 hr
      have hxP_lt : ∀ {c₀ : ℕ},
          (if i == 0 then rbXStart m c' else rbXBase m c' (cs.getD (i - 1) 0) + 64) =
          c' * rbWidth m + (if i == 0 then 10 else 100 * (cs.getD (i - 1) 0 + 1) + 64) ∧
          (if i == 0 then 10 else 100 * (cs.getD (i - 1) 0 + 1) + 64) < rbWidth m := by
        intro _
        split_ifs with h0
        · refine ⟨rfl, ?_⟩; simp only [rbWidth_eq]; omega
        · have hprev_mem : cs.getD (i - 1) 0 ∈ cs := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          have hprev_lt : cs.getD (i - 1) 0 < m :=
            lt_trans ((mem_rbLegChimneys_iff E c' r _).mp hprev_mem).1 hr
          refine ⟨by simp only [rbXBase_eq]; omega, ?_⟩; simp only [rbWidth_eq]; omega
      simp only [rbLegChimneyBlock_eq] at hblk
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range] at hblk
      rcases hblk with (((((rfl | rfl) | ⟨t', ht', rfl | rfl⟩) | (rfl | rfl)) |
        ⟨t', ht', rfl | rfl⟩) | (rfl | rfl))
      · -- `(xPrev, df_i + 20)`
        refine ⟨fun c heq ↦ ?_, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
        · dsimp only at heq
          split_ifs at heq with h0
          · have hst := hstrip_eq (by simp only [rbWidth_eq]; omega)
              (by simp only [rbWidth_eq]; omega) heq
            have hc_eq : c' = c := hst.1; subst hc_eq
            have hi0 : i = 0 := by simpa using h0
            subst hi0
            have hne_cs : rbLegChimneys E c' (c' % m) ≠ [] := by
              rw [hc'm]; exact List.ne_nil_of_mem hfi_mem
            right; right; refine ⟨hne_cs, ?_⟩
            have hhd : (rbLegChimneys E c' (c' % m)).head hne_cs = fi := by
              rw [List.head_eq_getElem_zero]
              dsimp only [fi]
              rw [List.getD_eq_getElem _ _ hi]
              simp only [hc'm]
              rfl
            rw [hhd]
          · exfalso
            have hm := congrArg (· % 100) heq
            simp only [rbXStart_eq, rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm; omega
        · dsimp only at heq
          split_ifs at heq with h0
          · exfalso
            have hm := congrArg (· % 100) heq
            simp only [rbXStart_eq, rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm; omega
          · have hi_pos : 0 < i := by
              have : i ≠ 0 := by simpa using h0
              omega
            have hprev_mem : cs.getD (i - 1) 0 ∈ cs := by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
            have hprev_lt : cs.getD (i - 1) 0 < m :=
              lt_trans ((mem_rbLegChimneys_iff E c' r _).mp hprev_mem).1 hr
            have hst := hstrip_eq
              (by simp only [rbWidth_eq]; omega) (by simp only [rbWidth_eq]; omega)
              (by simp only [rbXBase_eq] at heq; omega :
                c' * rbWidth m + (100 * (cs.getD (i - 1) 0 + 1) + 64) =
                c * rbWidth m + (100 * (f + 1) + 64))
            have hc_eq : c' = c := hst.1; subst hc_eq
            have hf_eq : cs.getD (i - 1) 0 = f := by omega
            right; left
            refine ⟨i - 1, by rw [hc'm]; change i - 1 + 1 < cs.length; omega, ?_, ?_⟩
            · simp only [hc'm]; rw [← hf_eq, List.getD_eq_getElem _ _ (by omega)]
            · simp only [hc'm, show i - 1 + 1 = i by omega]
              change rbDBar m fi + 20 = rbDBar m (cs[i]'hi) + 20
              rw [show fi = cs[i]'hi from List.getD_eq_getElem _ _ hi]
        · exfalso
          dsimp only at heq
          have hm := congrArg (· % 100) heq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
          split_ifs at hm with h0
          · simp only [rbXStart_eq, rbXBase_eq] at hm; simp only [Nat.add_assoc, hmod100] at hm
            rcases hdx with rfl | rfl | rfl | rfl <;> omega
          · simp only [rbXBase_eq] at hm; simp only [Nat.add_assoc, hmod100] at hm
            rcases hdx with rfl | rfl | rfl | rfl <;> omega
      · -- `(xb + 16, df_i + 20)`
        refine ⟨fun c heq ↦ ?_, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
          have hst := hstrip_eq
            (by simp only [rbWidth_eq]; omega)
            (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
            (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
              c' * rbWidth m + (100 * (fi + 1) + 16) = c * rbWidth m + (100 * (f + 1) + dx))
          have hdx16 : dx = 16 := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
          have hf_eq : fi = f := by omega
          right; right; left; exact ⟨hdx16, by rw [hf_eq]⟩
      · -- `(xb + 16, dh + 4)`
        refine ⟨fun c heq ↦ ?_, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
          have hst := hstrip_eq
            (by simp only [rbWidth_eq]; omega)
            (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
            (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
              c' * rbWidth m + (100 * (fi + 1) + 16) = c * rbWidth m + (100 * (f + 1) + dx))
          have hf_eq : fi = f := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
          right; right; right; right
          exact ⟨f + 1 + t', by omega, by omega, Or.inl (by rw [hf_eq])⟩
      · -- `(xb + 16, dh - 4)`
        refine ⟨fun c heq ↦ ?_, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
          have hst := hstrip_eq
            (by simp only [rbWidth_eq]; omega)
            (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
            (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
              c' * rbWidth m + (100 * (fi + 1) + 16) = c * rbWidth m + (100 * (f + 1) + dx))
          have hf_eq : fi = f := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
          right; right; right; right
          exact ⟨f + 1 + t', by omega, by omega, Or.inr (by rw [hf_eq])⟩
      · -- `(xb + 8, 0)`
        refine ⟨fun c heq ↦ ?_, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩ <;>
        · exfalso; have hm := congrArg (· % 100) heq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
          try simp only [rbXStart_eq] at hm
          simp only [rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm
          first | (rcases hdx with rfl | rfl | rfl | rfl <;> omega) | omega
      · -- `(xb + 40, 0)`
        refine ⟨fun c heq ↦ ?_, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩ <;>
        · exfalso; have hm := congrArg (· % 100) heq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
          try simp only [rbXStart_eq] at hm
          simp only [rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm
          first | (rcases hdx with rfl | rfl | rfl | rfl <;> omega) | omega
      · -- `(xb + 48, dh - 4)`
        refine ⟨fun c heq ↦ ?_, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
          have hst := hstrip_eq
            (by simp only [rbWidth_eq]; omega)
            (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
            (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
              c' * rbWidth m + (100 * (fi + 1) + 48) = c * rbWidth m + (100 * (f + 1) + dx))
          have hf_eq : fi = f := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
          right; right; right; right
          exact ⟨m - 1 - t', by omega, by omega, Or.inr rfl⟩
      · -- `(xb + 48, dh + 4)`
        refine ⟨fun c heq ↦ ?_, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
          have hst := hstrip_eq
            (by simp only [rbWidth_eq]; omega)
            (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
            (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
              c' * rbWidth m + (100 * (fi + 1) + 48) = c * rbWidth m + (100 * (f + 1) + dx))
          have hf_eq : fi = f := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
          right; right; right; right
          exact ⟨m - 1 - t', by omega, by omega, Or.inl rfl⟩
      · -- `(xb + 48, df_i - 20)`
        refine ⟨fun c heq ↦ ?_, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
          have hst := hstrip_eq
            (by simp only [rbWidth_eq]; omega)
            (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
            (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
              c' * rbWidth m + (100 * (fi + 1) + 48) = c * rbWidth m + (100 * (f + 1) + dx))
          have hdx48 : dx = 48 := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
          have hf_eq : fi = f := by omega
          right; right; right; left; exact ⟨hdx48, by rw [hf_eq]⟩
      · -- `(xb + 64, df_i - 20)`
        refine ⟨fun c heq ↦ ?_, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm; omega
        · have hst := hstrip_eq
            (by simp only [rbWidth_eq]; omega) (by simp only [rbWidth_eq]; omega)
            (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
              c' * rbWidth m + (100 * (fi + 1) + 64) = c * rbWidth m + (100 * (f + 1) + 64))
          have hf_eq : fi = f := by omega
          left; rw [hf_eq]
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
          simp only [Nat.add_assoc, hmod100] at hm
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
          rcases hdx with rfl | rfl | rfl | rfl <;> omega
    · -- `(rbXEnd E c' r, rbDBar m r)`
      refine ⟨fun c heq ↦ ?_, fun c f hf heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
      · dsimp only at heq; simp only [rbXEnd_eq] at heq
        split_ifs at heq with hemp
        · have hst := hstrip_eq (by simp only [rbWidth_eq]; omega)
            (by simp only [rbWidth_eq]; omega) heq
          have hc_eq : c' = c := hst.1; subst hc_eq
          right; left; exact ⟨by rw [hc'm]; exact List.isEmpty_iff.mp hemp, by rw [hc'm]⟩
        · exfalso
          have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
          simp only [hm_eq, Nat.add_assoc, hmod100] at hm; omega
      · dsimp only at heq; simp only [rbXEnd_eq] at heq
        split_ifs at heq with hemp
        · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
          simp only [hm_eq, Nat.add_assoc, hmod100] at hm; omega
        · have hne_cs : cs ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hemp)
          have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne_cs
          have hlast_mem : cs.getD (cs.length - 1) 0 ∈ cs := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          have hlast_lt : cs.getD (cs.length - 1) 0 < m :=
            lt_trans ((mem_rbLegChimneys_iff E c' r _).mp hlast_mem).1 hr
          have hst := hstrip_eq
            (by simp only [rbWidth_eq]; omega) (by simp only [rbWidth_eq]; omega)
            (by simp only [rbXBase_eq] at heq; omega :
              c' * rbWidth m + (100 * (cs.getD (cs.length - 1) 0 + 1) + 64) =
                c * rbWidth m + (100 * (f + 1) + 64))
          have hc_eq : c' = c := hst.1; subst hc_eq
          have hf_eq : cs.getD (cs.length - 1) 0 = f := by omega
          right; right
          refine ⟨by rw [hc'm]; exact hne_cs, ?_, by rw [hc'm]⟩
          rw [List.getLast_eq_getElem]
          simp only [hc'm]
          rw [← hf_eq, List.getD_eq_getElem _ _ (by omega)]
      · exfalso; dsimp only at heq; simp only [rbXEnd_eq] at heq
        have hm := congrArg (· % 100) heq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
        split_ifs at hm with hemp
        · simp only [rbXStart_eq, rbXBase_eq] at hm; simp only [hm_eq, Nat.add_assoc, hmod100] at hm
          rcases hdx with rfl | rfl | rfl | rfl <;> omega
        · simp only [rbXBase_eq] at hm; simp only [hm_eq, Nat.add_assoc, hmod100] at hm
          rcases hdx with rfl | rfl | rfl | rfl <;> omega
  rcases htr with (hL | hB) | hR
  · exact hleg_case (rbColL_mod E hr) hL
  · simp only [rbBarMidPts_eq] at hB
    simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, hm_eq] at hB
    obtain ⟨c', _, ⟨f', ⟨_, hfr⟩, hcb⟩ | hdet⟩ := hB
    · -- `rbBarCrossBlock`: `x % 100 ∈ {96,4,12,20,28,36,44,52}`, disjoint from `{0,10,16,32,48,64}`
      simp only [rbBarCrossBlock_eq] at hcb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcb
      have hbad : (t.1.1 + 4) % 100 ∈ ({0, 8, 16, 24, 32, 40, 48, 56} : Set ℕ) := by
        rcases hcb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only; simp only [rbXBase_eq]
          try rw [show c' * rbWidth m + 100 * (f' + 1) - 4 + 4 =
            c' * rbWidth m + 100 * (f' + 1) by omega]
          try rw [Nat.add_assoc, Nat.add_assoc]
          rw [hmod100]; simp [show ∀ k, (100 * (f' + 1) + k) % 100 = k % 100 by intro k; omega]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbad
      refine ⟨fun c heq ↦ ?_, fun c f _ heq ↦ ?_, fun c f dx _ hdx heq ↦ ?_⟩ <;> exfalso
      · rw [heq] at hbad; simp only [rbXStart_eq] at hbad; rw [Nat.add_assoc, hmod100] at hbad
        rcases hbad with h | h | h | h | h | h | h | h <;> omega
      · rw [heq] at hbad; simp only [rbXBase_eq] at hbad
        rw [Nat.add_assoc, Nat.add_assoc, hmod100] at hbad
        rcases hbad with h | h | h | h | h | h | h | h <;> omega
      · rw [heq] at hbad; simp only [rbXBase_eq] at hbad
        rw [Nat.add_assoc, Nat.add_assoc, hmod100] at hbad
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
        rcases hdx with rfl | rfl | rfl | rfl <;>
          rcases hbad with h | h | h | h | h | h | h | h <;> omega
    · split_ifs at hdet with hcond
      · simp only [rbBarDetourBlock_eq] at hdet
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hdet
        rcases hdet with ((((rfl | ⟨t', ht', rfl | rfl⟩) | (rfl | rfl)) |
          ⟨t', ht', rfl | rfl⟩) | rfl)
        · -- `(xb(c', r), dr)`
          refine ⟨fun c heq ↦ ?_, fun c f _ heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
            simp only [hmod100] at hm; omega
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm; omega
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
            have hst := hstrip_eq
              (by simp only [rbWidth_eq]; omega)
              (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
              (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
                c' * rbWidth m + 100 * (r + 1) = c * rbWidth m + (100 * (f + 1) + dx))
            have hdx0 : dx = 0 := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
            have hf_eq : r = f := by omega
            left; exact ⟨hdx0, by rw [hf_eq]⟩
        · -- `(xb(c', r), dh + 4)`
          refine ⟨fun c heq ↦ ?_, fun c f _ heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
            simp only [hmod100] at hm; omega
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm; omega
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
            have hst := hstrip_eq
              (by simp only [rbWidth_eq]; omega)
              (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
              (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
                c' * rbWidth m + 100 * (r + 1) = c * rbWidth m + (100 * (f + 1) + dx))
            have hf_eq : r = f := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
            right; right; right; right
            exact ⟨f + 1 + t', by omega, by omega, Or.inl (by rw [hf_eq])⟩
        · -- `(xb(c', r), dh - 4)`
          refine ⟨fun c heq ↦ ?_, fun c f _ heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
            simp only [hmod100] at hm; omega
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm; omega
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
            have hst := hstrip_eq
              (by simp only [rbWidth_eq]; omega)
              (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
              (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
                c' * rbWidth m + 100 * (r + 1) = c * rbWidth m + (100 * (f + 1) + dx))
            have hf_eq : r = f := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
            right; right; right; right
            exact ⟨f + 1 + t', by omega, by omega, Or.inr (by rw [hf_eq])⟩
        · -- `(xb + 8, 0)`
          refine ⟨fun c heq ↦ ?_, fun c f _ heq ↦ ?_, fun c f dx _ hdx heq ↦ ?_⟩ <;>
          · exfalso; have hm := congrArg (· % 100) heq
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
            try simp only [rbXStart_eq] at hm
            simp only [rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm
            first | (rcases hdx with rfl | rfl | rfl | rfl <;> omega) | omega
        · -- `(xb + 40, 0)`
          refine ⟨fun c heq ↦ ?_, fun c f _ heq ↦ ?_, fun c f dx _ hdx heq ↦ ?_⟩ <;>
          · exfalso; have hm := congrArg (· % 100) heq
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
            try simp only [rbXStart_eq] at hm
            simp only [rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm
            first | (rcases hdx with rfl | rfl | rfl | rfl <;> omega) | omega
        · -- `(xb + 32, dh - 4)`
          refine ⟨fun c heq ↦ ?_, fun c f _ heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm; omega
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm; omega
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
            have hst := hstrip_eq
              (by simp only [rbWidth_eq]; omega)
              (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
              (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
                c' * rbWidth m + (100 * (r + 1) + 32) = c * rbWidth m + (100 * (f + 1) + dx))
            have hf_eq : r = f := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
            right; right; right; right
            exact ⟨m - 1 - t', by omega, by omega, Or.inr rfl⟩
        · -- `(xb + 32, dh + 4)`
          refine ⟨fun c heq ↦ ?_, fun c f _ heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm; omega
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm; omega
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
            have hst := hstrip_eq
              (by simp only [rbWidth_eq]; omega)
              (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
              (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
                c' * rbWidth m + (100 * (r + 1) + 32) = c * rbWidth m + (100 * (f + 1) + dx))
            have hf_eq : r = f := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
            right; right; right; right
            exact ⟨m - 1 - t', by omega, by omega, Or.inl rfl⟩
        · -- `(xb + 32, dr)`
          refine ⟨fun c heq ↦ ?_, fun c f _ heq ↦ ?_, fun c f dx hf hdx heq ↦ ?_⟩
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXStart_eq, rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm; omega
          · exfalso; have hm := congrArg (· % 100) heq; simp only [rbXBase_eq] at hm
            simp only [Nat.add_assoc, hmod100] at hm; omega
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
            have hst := hstrip_eq
              (by simp only [rbWidth_eq]; omega)
              (by simp only [rbWidth_eq]; rcases hdx with rfl | rfl | rfl | rfl <;> omega)
              (by dsimp only at heq; simp only [rbXBase_eq] at heq; omega :
                c' * rbWidth m + (100 * (r + 1) + 32) = c * rbWidth m + (100 * (f + 1) + dx))
            have hdx32 : dx = 32 := by rcases hdx with rfl | rfl | rfl | rfl <;> omega
            have hf_eq : r = f := by omega
            right; left; exact ⟨hdx32, by rw [hf_eq]⟩
      · simp at hdet
  · exact hleg_case (rbColR_mod E hr) hR

/-- Helper: if `rbPt A v` has `im = -rbDBar m g` (`g < m`), then `re` is a natural number
equal to one of: `rbXEnd (colL g)`, `rbXEnd (colR g)`, `xw ± 4`, `xw ± 2` for some crossing at
level `g`, or `xb`, `xb + 32` for some detour at level `g`. -/
theorem rbPt_re_of_im_eq_bar (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {g : ℕ} (hg : g < (edgeListRaw A).length)
    (v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6)
    (him : (rbPt A v).im = -(rbDBar (edgeListRaw A).length g : ℝ)) :
    let E := edgeListRaw A
    let m := E.length
    (rbPt A v).re = (rbXEnd E (rbColL E g) g : ℝ) ∨
    (rbPt A v).re = (rbXEnd E (rbColR E g) g : ℝ) ∨
    (∃ c f, ((c, f), g) ∈ rbCrossingTriples A.length E ∧
      ∃ dx ∈ ({0, 16, 32, 48} : Set ℕ),
        let xw := rbXBase m c f + dx
        (rbPt A v).re = ((xw - 4 : ℕ) : ℝ) ∨ (rbPt A v).re = ((xw - 2 : ℕ) : ℝ) ∨
        (rbPt A v).re = ((xw + 2 : ℕ) : ℝ) ∨ (rbPt A v).re = ((xw + 4 : ℕ) : ℝ)) ∨
    (∃ c, (c, g) ∈ rbActiveChimneys A ∧ rbColL E g < c ∧ c < rbColR E g ∧
      ((rbPt A v).re = (rbXBase m c g : ℝ) ∨
       (rbPt A v).re = ((rbXBase m c g + 32 : ℕ) : ℝ))) := by
  dsimp only
  set E := edgeListRaw A
  have hdg_ge : 100 ≤ rbDBar E.length g := by simp only [rbDBar_eq]; omega
  cases v with
  | inl a =>
    by_cases ha : a.1 < A.length
    · exfalso
      simp only [rbPt_inl, ha, ↓reduceDIte] at him
      have h1 : (rbDBot E.length : ℝ) = (rbDBar E.length g : ℝ) := by linarith
      have h2 : rbDBot E.length = rbDBar E.length g := by exact_mod_cast h1
      simp only [rbDBot_eq, rbDBar_eq] at h2; omega
    · have hidx : a.1 - A.length < (rbAllInternals A.length E).length := by
        have := a.2; simp only [rbVertCount_eq] at this; dsimp only [E] at this ⊢; omega
      have ht_mem : (rbAllInternals A.length E)[a.1 - A.length]'hidx ∈
          rbAllInternals A.length E := List.getElem_mem hidx
      simp only [rbPt_inl, ha, ↓reduceDIte] at him ⊢
      revert ht_mem him
      generalize (rbAllInternals A.length E)[a.1 - A.length]'hidx = t
      intro ht_mem him
      have hd_r : (t.1.2 : ℝ) = (rbDBar E.length g : ℝ) := by linarith
      have hd_eq : t.1.2 = rbDBar E.length g := by exact_mod_cast hd_r
      simp only [rbAllInternals_eq] at ht_mem
      simp only [List.mem_flatMap, List.mem_range] at ht_mem
      obtain ⟨r, hr, htr⟩ := ht_mem
      simp only [rbEdgeInternals_eq] at htr
      simp only [List.mem_append, List.mem_reverse] at htr
      have hleg_d : ∀ {c : ℕ}, t ∈ rbLegUpPts E c r →
          t.1.1 = rbXEnd E c r ∧ r = g := by
        intro c htL
        simp only [rbLegUpPts_eq] at htL
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at htL
        rcases htL with (rfl | ⟨_, _, hblk⟩) | rfl
        · dsimp only at hd_eq; simp only [rbDTrack_eq, rbDBar_eq] at hd_eq; omega
        · exfalso
          simp only [rbLegChimneyBlock_eq] at hblk
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_flatMap, List.mem_range] at hblk
          rcases hblk with (((((rfl | rfl) | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) |
            ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) <;>
            (dsimp only at hd_eq; simp only [rbDBar_eq] at hd_eq; omega)
        · dsimp only at hd_eq ⊢
          simp only [rbDBar_eq] at hd_eq
          exact ⟨rfl, by omega⟩
      rcases htr with (hL | hB) | hR
      · obtain ⟨hx, rfl⟩ := hleg_d hL; left; rw [hx]
      · simp only [rbBarMidPts_eq] at hB
        simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq] at hB
        obtain ⟨c, ⟨hc_lt, ⟨hcL, hcR⟩, hc_act⟩, ⟨f, ⟨hf_mem, hfr⟩, hcb⟩ | hdet⟩ := hB
        · right; right; left
          have hrg : r = g := by
            have := (mem_rbBarCrossBlock_spec (f := f) (m := E.length) (c := c) (g := r)
              (by omega) hcb).2.2.2.1
            rw [this] at hd_eq; simp only [rbDBar_eq] at hd_eq; omega
          subst hrg
          have htr_mem : ((c, f), r) ∈ rbCrossingTriples A.length E := by
            simp only [rbCrossingTriples_eq]
            simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨c, ⟨hc_lt, hc_act⟩, f, hf_mem, r, ⟨hr, ⟨hfr, hcL⟩, hcR⟩, rfl⟩
          refine ⟨c, f, htr_mem, ?_⟩
          simp only [rbBarCrossBlock_eq] at hcb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcb
          rcases hcb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by simp, Or.inl (by dsimp only; exact_mod_cast (by omega : _ = _))⟩
          · exact ⟨0, by simp,
              Or.inr (Or.inr (Or.inr (by dsimp only)))⟩
          · exact ⟨16, by simp, Or.inl (by dsimp only; exact_mod_cast (by omega : _ = _))⟩
          · exact ⟨16, by simp,
              Or.inr (Or.inr (Or.inr (by dsimp only)))⟩
          · exact ⟨32, by simp, Or.inl (by dsimp only; exact_mod_cast (by omega : _ = _))⟩
          · exact ⟨32, by simp,
              Or.inr (Or.inr (Or.inr (by dsimp only)))⟩
          · exact ⟨48, by simp, Or.inl (by dsimp only; exact_mod_cast (by omega : _ = _))⟩
          · exact ⟨48, by simp,
              Or.inr (Or.inr (Or.inr (by dsimp only)))⟩
        · split_ifs at hdet with hcond
          · simp only [rbBarDetourBlock_eq] at hdet
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_flatMap, List.mem_range] at hdet
            rcases hdet with ((((rfl | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) |
              ⟨_, _, rfl | rfl⟩) | rfl)
            · have hrg : r = g := by dsimp only at hd_eq; simp only [rbDBar_eq] at hd_eq; omega
              subst hrg
              right; right; right
              refine ⟨c, (mem_rbActiveChimneys_iff A (c, r)).mpr ⟨hc_lt, hc_act,
                (mem_rbLegChimneys_iff E c (c % E.length) r).mpr ⟨hcond.2, hcL, hcond.1⟩⟩,
                hcL, hcond.1, Or.inl rfl⟩
            · exfalso; dsimp only at hd_eq; simp only [rbDBar_eq] at hd_eq; omega
            · exfalso; dsimp only at hd_eq; simp only [rbDBar_eq] at hd_eq; omega
            · exfalso; dsimp only at hd_eq; omega
            · exfalso; dsimp only at hd_eq; omega
            · exfalso; dsimp only at hd_eq; simp only [rbDBar_eq] at hd_eq; omega
            · exfalso; dsimp only at hd_eq; simp only [rbDBar_eq] at hd_eq; omega
            · have hrg : r = g := by dsimp only at hd_eq; simp only [rbDBar_eq] at hd_eq; omega
              subst hrg
              right; right; right
              refine ⟨c, (mem_rbActiveChimneys_iff A (c, r)).mpr ⟨hc_lt, hc_act,
                (mem_rbLegChimneys_iff E c (c % E.length) r).mpr ⟨hcond.2, hcL, hcond.1⟩⟩,
                hcL, hcond.1, Or.inr rfl⟩
          · simp at hdet
      · obtain ⟨hx, rfl⟩ := hleg_d hR; right; left; rw [hx]
  | inr ip =>
    rcases ip with ⟨i, p⟩
    have hb := rbPt_inr_bounds A hne i p
    set q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    set xw := rbXBase E.length q.1.1.1 q.1.1.2 + q.2
    set dg := rbDBar E.length q.1.2
    have hdg_eq : dg = rbDBar E.length g := by
      have h1 := hb.2.2.2.2.2.1
      rw [him] at h1
      have hlo : (rbDBar E.length g : ℝ) - 2 ≤ (dg : ℝ) := by linarith
      have hhi : (dg : ℝ) ≤ (rbDBar E.length g : ℝ) + 2 := by linarith
      have hloN : rbDBar E.length g - 2 ≤ dg := by
        have : ((rbDBar E.length g - 2 : ℕ) : ℝ) ≤ (dg : ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num; linarith
        exact_mod_cast this
      have hhiN : dg ≤ rbDBar E.length g + 2 := by
        have : (dg : ℝ) ≤ ((rbDBar E.length g + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      simp only [dg, rbDBar_eq] at hloN hhiN ⊢; omega
    have hqg : q.1.2 = g := by
      simp only [dg, rbDBar_eq] at hdg_eq; have := hb.2.2.2.1; omega
    have htr : ((q.1.1.1, q.1.1.2), g) ∈ rbCrossingTriples A.length E := by
      rw [← hqg]; exact hb.1
    have hxw_ge : 100 ≤ xw := by simp only [xw, rbXBase_eq]; omega
    right; right; left
    refine ⟨q.1.1.1, q.1.1.2, htr, q.2, hb.2.1, ?_⟩
    simp only [rbPt_inr] at him ⊢
    fin_cases p
    · exfalso; simp only [signCrossingPos_eq] at him
      rw [show rbDBar E.length q.1.2 = rbDBar E.length g from hdg_eq] at him; linarith
    · right; right; left; simp only [signCrossingPos_eq]; push_cast; rfl
    · exfalso; simp only [signCrossingPos_eq] at him
      rw [show rbDBar E.length q.1.2 = rbDBar E.length g from hdg_eq] at him; linarith
    · right; left; simp only [signCrossingPos_eq]; rw [Nat.cast_sub (by omega)]; norm_num; ring
    · exfalso; simp only [signCrossingPos_eq] at him
      rw [show rbDBar E.length q.1.2 = rbDBar E.length g from hdg_eq] at him; linarith
    · exfalso; simp only [signCrossingPos_eq] at him
      rw [show rbDBar E.length q.1.2 = rbDBar E.length g from hdg_eq] at him; linarith

/-- Every valid horizontal bar segment contains NO vertex of `rbPt A` in its open interior. -/
theorem isValidHorizBar_no_vertex (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false) {g x₁ x₂ : ℕ}
    (hval : IsValidHorizBar A g x₁ x₂)
    (v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6)
    (him : (rbPt A v).im = -(rbDBar (edgeListRaw A).length g : ℝ)) :
    ¬ ((x₁ : ℝ) < (rbPt A v).re ∧ (rbPt A v).re < (x₂ : ℝ)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hg, hL, hlt, hR, hcr, hdet⟩ := hval
  rcases rbPt_re_of_im_eq_bar A hne hg v him with h | h | ⟨c, f, htr, dx, hdx, h⟩ |
    ⟨c, hcf, hcL, hcR, h⟩
  · rw [h] at h1
    have : x₁ < rbXEnd (edgeListRaw A) (rbColL (edgeListRaw A) g) g := by exact_mod_cast h1
    omega
  · rw [h] at h2
    have : rbXEnd (edgeListRaw A) (rbColR (edgeListRaw A) g) g < x₂ := by exact_mod_cast h2
    omega
  · have hsp := hcr c f htr dx hdx
    have hxw_ge : 100 ≤ rbXBase (edgeListRaw A).length c f + dx := by simp only [rbXBase_eq]; omega
    rcases h with h | h | h | h <;> rw [h] at h1 h2
    · have h1N : x₁ < rbXBase (edgeListRaw A).length c f + dx - 4 := by exact_mod_cast h1
      have h2N : rbXBase (edgeListRaw A).length c f + dx - 4 < x₂ := by exact_mod_cast h2
      rcases hsp with (h' | h') | ⟨h', _⟩ | ⟨h', _⟩ <;> omega
    · have h1N : x₁ < rbXBase (edgeListRaw A).length c f + dx - 2 := by exact_mod_cast h1
      have h2N : rbXBase (edgeListRaw A).length c f + dx - 2 < x₂ := by exact_mod_cast h2
      rcases hsp with (h' | h') | ⟨_, h'⟩ | ⟨h', _⟩ <;> omega
    · have h1N : x₁ < rbXBase (edgeListRaw A).length c f + dx + 2 := by exact_mod_cast h1
      have h2N : rbXBase (edgeListRaw A).length c f + dx + 2 < x₂ := by exact_mod_cast h2
      rcases hsp with (h' | h') | ⟨_, h'⟩ | ⟨h', _⟩ <;> omega
    · have h1N : x₁ < rbXBase (edgeListRaw A).length c f + dx + 4 := by exact_mod_cast h1
      have h2N : rbXBase (edgeListRaw A).length c f + dx + 4 < x₂ := by exact_mod_cast h2
      rcases hsp with (h' | h') | ⟨_, h'⟩ | ⟨_, h'⟩ <;> omega
  · have hsp := hdet c hcf hcL hcR
    rcases h with h | h <;> rw [h] at h1 h2
    · have h1N : x₁ < rbXBase (edgeListRaw A).length c g := by exact_mod_cast h1
      have h2N : rbXBase (edgeListRaw A).length c g < x₂ := by exact_mod_cast h2
      omega
    · have h1N : x₁ < rbXBase (edgeListRaw A).length c g + 32 := by exact_mod_cast h1
      have h2N : rbXBase (edgeListRaw A).length c g + 32 < x₂ := by exact_mod_cast h2
      omega

/-- Helper building `IsValidVert` for any leg entry or leg-gap vertical at `x = rbXStart m c` or
`x = rbXBase m c fPrev + 64`. -/
theorem isValidVert_legGap (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {c r' x dLo dHi : ℕ} (hr' : r' < (edgeListRaw A).length) (hcm : c % (edgeListRaw A).length = r')
    (hact : rbIsActiveLeg (edgeListRaw A) c = true)
    (hx_spec :
      (x = rbXStart (edgeListRaw A).length c ∧ dHi = rbDTrack (edgeListRaw A).length ∧
        ((rbLegChimneys (edgeListRaw A) c r' = [] ∧ dLo = rbDBar (edgeListRaw A).length r') ∨
         (∃ hne_cs : rbLegChimneys (edgeListRaw A) c r' ≠ [],
           dLo = rbDBar (edgeListRaw A).length
             ((rbLegChimneys (edgeListRaw A) c r').head hne_cs) + 20))) ∨
      (∃ (i : ℕ) (hi : i < (rbLegChimneys (edgeListRaw A) c r').length),
        let f := (rbLegChimneys (edgeListRaw A) c r')[i]'hi
        x = rbXBase (edgeListRaw A).length c f + 64 ∧
        dHi = rbDBar (edgeListRaw A).length f - 20 ∧
        ((∃ hi1 : i + 1 < (rbLegChimneys (edgeListRaw A) c r').length,
            dLo = rbDBar (edgeListRaw A).length
              ((rbLegChimneys (edgeListRaw A) c r')[i + 1]'hi1) + 20) ∨
         (i + 1 = (rbLegChimneys (edgeListRaw A) c r').length ∧
            dLo = rbDBar (edgeListRaw A).length r')))) :
    IsValidVert A x dLo dHi := by
  simp only [isValidVert_iff]
  set E := edgeListRaw A
  set m := E.length
  have hmod100 : ∀ c₀ off, (c₀ * rbWidth m + off) % 100 = off % 100 := by
    intro c₀ off
    have : c₀ * rbWidth m = 100 * (c₀ * (m + 1)) := by simp only [rbWidth_eq]; ring
    rw [this, Nat.mul_add_mod]
  have hx_mod : x % 100 = 10 ∨ x % 100 = 64 := by
    rcases hx_spec with ⟨rfl, _⟩ | ⟨i, hi, rfl, _⟩
    · left; simp only [rbXStart_eq]; rw [hmod100]
    · right; simp only [rbXBase_eq]; rw [Nat.add_assoc, hmod100]; omega
  have hno_bar_in : ∀ g, dLo < rbDBar m g → rbDBar m g < dHi →
      g < m → ¬ (rbColL E g < c ∧ c < rbColR E g) ∧ g ≠ r' := by
    intro g hlo hhi hg
    rcases hx_spec with ⟨_, rfl, ⟨hemp, rfl⟩ | ⟨hne_cs, rfl⟩⟩ |
      ⟨i, hi, _, rfl, ⟨hi1, rfl⟩ | ⟨hlast, rfl⟩⟩
    · have hgr : g < r' := by simp only [rbDBar_eq] at hlo; omega
      refine ⟨fun ⟨hL, hR⟩ ↦ ?_, by omega⟩
      have hmem : g ∈ rbLegChimneys E c r' := (mem_rbLegChimneys_iff E c r' g).mpr ⟨hgr, hL, hR⟩
      rw [hemp] at hmem; simp at hmem
    · set f0 := (rbLegChimneys E c r').head hne_cs
      have hf0_lt : f0 < r' := ((mem_rbLegChimneys_iff E c r' f0).mp (List.head_mem hne_cs)).1
      have hgf0 : g < f0 := by simp only [rbDBar_eq] at hlo; omega
      refine ⟨fun ⟨hL, hR⟩ ↦ ?_, by omega⟩
      have hmem : g ∈ rbLegChimneys E c r' :=
        (mem_rbLegChimneys_iff E c r' g).mpr ⟨by omega, hL, hR⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have h0 : (rbLegChimneys E c r')[0]'(List.length_pos_of_ne_nil hne_cs) = f0 :=
        (List.head_eq_getElem_zero hne_cs).symm
      by_cases hidx0 : idx = 0
      · subst hidx0; rw [h0] at hget; omega
      · have := (List.pairwise_iff_getElem.mp (rbLegChimneys_pairwise_lt E c r'))
          0 idx (List.length_pos_of_ne_nil hne_cs) hidx (by omega)
        rw [h0, hget] at this; omega
    · set fi := (rbLegChimneys E c r')[i]'hi
      set fi1 := (rbLegChimneys E c r')[i + 1]'hi1
      have hfi_lt : fi < r' := ((mem_rbLegChimneys_iff E c r' fi).mp (List.getElem_mem hi)).1
      have hfi1_lt : fi1 < r' := ((mem_rbLegChimneys_iff E c r' fi1).mp (List.getElem_mem hi1)).1
      have hgt : fi < g := by simp only [rbDBar_eq] at hhi; omega
      have hlt : g < fi1 := by simp only [rbDBar_eq] at hlo; omega
      refine ⟨fun ⟨hL, hR⟩ ↦ ?_, by omega⟩
      have hmem : g ∈ rbLegChimneys E c r' :=
        (mem_rbLegChimneys_iff E c r' g).mpr ⟨by omega, hL, hR⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have hpw := List.pairwise_iff_getElem.mp (rbLegChimneys_pairwise_lt E c r')
      have hidx_gt : i < idx := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact absurd hget (by omega)
        · have := hpw idx i hidx hi hlt'; rw [hget] at this; omega
      have hidx_lt : idx < i + 1 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt'
        · exact absurd hget (by omega)
        · have := hpw (i + 1) idx hi1 hidx hgt'; rw [hget] at this; omega
      omega
    · set fi := (rbLegChimneys E c r')[i]'hi
      have hfi_lt : fi < r' := ((mem_rbLegChimneys_iff E c r' fi).mp (List.getElem_mem hi)).1
      have hgt : fi < g := by simp only [rbDBar_eq] at hhi; omega
      have hlt : g < r' := by simp only [rbDBar_eq] at hlo; omega
      refine ⟨fun ⟨hL, hR⟩ ↦ ?_, by omega⟩
      have hmem : g ∈ rbLegChimneys E c r' :=
        (mem_rbLegChimneys_iff E c r' g).mpr ⟨hlt, hL, hR⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have hpw := List.pairwise_iff_getElem.mp (rbLegChimneys_pairwise_lt E c r')
      rcases lt_or_eq_of_le (show idx ≤ i by omega) with hlt' | rfl
      · have := hpw idx i hidx hi hlt'; rw [hget] at this; omega
      · exact absurd hget (by omega)
  have hbounds : 96 ≤ dLo ∧ dLo < dHi ∧ dHi ≤ rbDTrack m := by
    rcases hx_spec with ⟨_, rfl, ⟨_, rfl⟩ | ⟨hne_cs, rfl⟩⟩ |
      ⟨i, hi, _, rfl, ⟨hi1, rfl⟩ | ⟨_, rfl⟩⟩
    · simp only [rbDBar_eq, rbDTrack_eq]; omega
    · have hf0 : (rbLegChimneys E c r').head hne_cs < r' :=
        ((mem_rbLegChimneys_iff E c r' _).mp (List.head_mem hne_cs)).1
      simp only [rbDBar_eq, rbDTrack_eq]; omega
    · have h1 := ((mem_rbLegChimneys_iff E c r' _).mp (List.getElem_mem hi)).1
      have h2 := ((mem_rbLegChimneys_iff E c r' _).mp (List.getElem_mem hi1)).1
      have h3 := (List.pairwise_iff_getElem.mp (rbLegChimneys_pairwise_lt E c r')) i (i + 1)
        hi hi1 (by omega)
      simp only [rbDBar_eq, rbDTrack_eq]; omega
    · have h1 := ((mem_rbLegChimneys_iff E c r' _).mp (List.getElem_mem hi)).1
      simp only [rbDBar_eq, rbDTrack_eq]; omega
  have hx_bounds : c * rbWidth m < x ∧ x < (c + 1) * rbWidth m := by
    rcases hx_spec with ⟨rfl, _⟩ | ⟨i, hi, rfl, _⟩
    · simp only [rbXStart_eq, rbWidth_eq]; constructor <;> nlinarith
    · have h1 := ((mem_rbLegChimneys_iff E c r' _).mp (List.getElem_mem hi)).1
      simp only [rbXBase_eq, rbWidth_eq]; constructor <;> nlinarith
  refine ⟨hbounds.1, hbounds.2.1, hbounds.2.2, by rcases hx_mod with h | h <;> simp [h],
    ?_, ?_, ?_, ?_⟩
  · -- No vertex of `rbPt A` in `(x, -dHi) ↔ (x, -dLo)`
    intro v hre ⟨him1, him2⟩
    rcases rbPt_re_eq_of_x_mod A hne v hre with ⟨t, ht, htx, htim⟩ | ⟨u, _, hxu, htim⟩ |
      ⟨i, p, _, hcr⟩
    · rw [htim] at him1 him2
      have hd1 : dLo < t.1.2 := by
        have : (dLo : ℝ) < (t.1.2 : ℝ) := by linarith
        exact_mod_cast this
      have hd2 : t.1.2 < dHi := by
        have : (t.1.2 : ℝ) < (dHi : ℝ) := by linarith
        exact_mod_cast this
      have hE_eq : edgeListRaw A = E := rfl
      have hm_eq : E.length = m := rfl
      have hts := rbAllInternals_d_of_x_eq A ht
      dsimp only at hts; simp only [hE_eq, hm_eq] at hts
      rcases hx_spec with ⟨rfl, rfl, ⟨hemp, rfl⟩ | ⟨hne_cs, rfl⟩⟩ |
        ⟨i, hi, rfl, rfl, ⟨hi1, rfl⟩ | ⟨hlast, rfl⟩⟩
      · rcases hts.1 c htx with h | ⟨_, h⟩ | ⟨hne_cs, h⟩
        · omega
        · rw [hcm] at h; omega
        · rw [hcm] at hne_cs; exact hne_cs hemp
      · rcases hts.1 c htx with h | ⟨hemp, _⟩ | ⟨hne_cs', h⟩
        · omega
        · rw [hcm] at hemp; exact hne_cs hemp
        · simp only [hcm] at h; omega
      · have hfi_lt : (rbLegChimneys E c r')[i]'hi < m :=
          lt_trans ((mem_rbLegChimneys_iff E c r' _).mp (List.getElem_mem hi)).1 hr'
        rcases hts.2.1 c _ hfi_lt htx with h | ⟨j, hj, hjeq, h⟩ | ⟨hne_cs, hgl, h⟩
        · omega
        · simp only [hcm] at hj hjeq h
          have hji : j = i := (List.Nodup.getElem_inj_iff (rbLegChimneys_nodup E c r')).mp hjeq
          subst hji; omega
        · simp only [hcm] at hne_cs hgl h
          rw [List.getLast_eq_getElem] at hgl
          have hji : (rbLegChimneys E c r').length - 1 = i :=
            (List.Nodup.getElem_inj_iff (rbLegChimneys_nodup E c r')).mp hgl
          omega
      · have hfi_lt : (rbLegChimneys E c r')[i]'hi < m :=
          lt_trans ((mem_rbLegChimneys_iff E c r' _).mp (List.getElem_mem hi)).1 hr'
        rcases hts.2.1 c _ hfi_lt htx with h | ⟨j, hj, hjeq, h⟩ | ⟨hne_cs, hgl, h⟩
        · omega
        · simp only [hcm] at hj hjeq h
          have hji : j = i := (List.Nodup.getElem_inj_iff (rbLegChimneys_nodup E c r')).mp hjeq
          omega
        · simp only [hcm] at h; omega
    · rw [htim] at him1
      have : rbDBot m < dHi := by
        have : (rbDBot m : ℝ) < (dHi : ℝ) := by linarith
        exact_mod_cast this
      simp only [rbDBot_eq] at this; simp only [rbDTrack_eq] at hbounds; omega
    · -- Crossing vertex has `x % 100 ∈ {0,16,32,48} ± {0,1,2}` — never `10` or `64`!
      have hE_eq : edgeListRaw A = E := rfl
      have hm_eq : E.length = m := rfl
      simp only [hE_eq, hm_eq] at hcr
      have hq2 := (rbPt_inr_bounds A hne i p).2.1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2
      have hxw_mod : (rbXBase m ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.1.1
          ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.1.2 +
          ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).2) % 100 ∈
          ({0, 16, 32, 48} : Set ℕ) := by
        simp only [rbXBase_eq]; rw [Nat.add_assoc, hmod100]
        rcases hq2 with h | h | h | h <;> rw [h] <;> simp
      have hxw_ge : 100 ≤ rbXBase m ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.1.1
          ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.1.2 +
          ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).2 := by
            simp only [rbXBase_eq]; omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxw_mod
      rcases hcr with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ |
        ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
        rcases hxw_mod with h | h | h | h <;> rcases hx_mod with hx | hx <;> omega
  · -- Never equals crossing vertical span `(dg - 2, dg + 2)` since `x % 100 ∈ {10, 64}`
    intro i ⟨hx_eq, _, _⟩
    have hq2 := (rbPt_inr_bounds A hne i 0).2.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2
    have hm := congrArg (· % 100) hx_eq
    simp only [rbXBase_eq] at hm; rw [Nat.add_assoc, hmod100] at hm
    rcases hq2 with h | h | h | h <;> rw [h] at hm <;> rcases hx_mod with hx | hx <;> omega
  · -- Never crosses `IsValidHorizBar A g x₁ x₂`
    intro g x₁ x₂ hval hlo hhi ⟨h1, h2⟩
    obtain ⟨hno, hg_ne⟩ := hno_bar_in g hlo hhi hval.1
    have hc_ne_L : c ≠ rbColL E g := fun h ↦ hg_ne (by rw [← hcm, h, rbColL_mod E hval.1])
    have hc_ne_R : c ≠ rbColR E g := fun h ↦ hg_ne (by rw [← hcm, h, rbColR_mod E hval.1])
    have hcase : c < rbColL E g ∨ rbColR E g < c := by omega
    rcases hcase with hlt | hgt
    · have hW : (c + 1) * rbWidth m ≤ rbColL E g * rbWidth m := Nat.mul_le_mul_right _ hlt
      have hL := (rbXEnd_bounds hval.1 (c := rbColL E g)).1
      have hL2 := hval.2.1; dsimp only [E, m] at hL hL2 hW hx_bounds ⊢; omega
    · have hW : (rbColR E g + 1) * rbWidth m ≤ c * rbWidth m := Nat.mul_le_mul_right _ hgt
      have hR := (rbXEnd_bounds hval.1 (c := rbColR E g)).2
      have hR2 := hval.2.2.2.1; dsimp only [E, m] at hR hR2 hW hx_bounds ⊢; omega
  · -- Never crosses a chimney horizontal turn
    intro c' f x₁ x₂ hcf ⟨h1, h2⟩
    obtain ⟨_, _, hf_mem⟩ := (mem_rbActiveChimneys_iff A (c', f)).mp hcf
    have hf_lt : f < m := lt_trans
      ((mem_rbLegChimneys_iff E c' (c' % m) f).mp hf_mem).1 (Nat.mod_lt c' (by omega))
    constructor
    · rintro ⟨hprev, hx1_ge, rfl⟩ ⟨hlo, hhi⟩
      have hc_eq : c' = c := by
        have hW_lt : x < (c' + 1) * rbWidth m := by
          simp only [rbXBase_eq, rbWidth_eq] at *; nlinarith
        have hW_gt : c' * rbWidth m < x := by
          simp only [rbXStart_eq] at hx1_ge; omega
        by_contra hne_c
        rcases lt_or_gt_of_ne hne_c with hlt | hgt
        · have : (c' + 1) * rbWidth m ≤ c * rbWidth m := Nat.mul_le_mul_right _ hlt; omega
        · have : (c + 1) * rbWidth m ≤ c' * rbWidth m := Nat.mul_le_mul_right _ hgt; omega
      subst hc_eq
      rcases hx_spec with ⟨rfl, _⟩ | ⟨i, hi, rfl, hhi_eq, hlo_sp⟩
      · omega
      · have hfi_mem : (rbLegChimneys E c' r')[i]'hi ∈ rbLegChimneys E c' (c' % m) := by
          rw [hcm]; exact List.getElem_mem hi
        by_cases hlt_f : (rbLegChimneys E c' r')[i]'hi < f
        · have := hprev _ hfi_mem hlt_f; omega
        · have hge_f : f ≤ (rbLegChimneys E c' r')[i]'hi := by omega
          have hbar_le : rbDBar m ((rbLegChimneys E c' r')[i]'hi) ≤ rbDBar m f := by
            simp only [rbDBar_eq]; omega
          omega
    · rintro ⟨rfl, rfl⟩ ⟨hlo, hhi⟩
      have hc_eq : c' = c := by
        have hW_lt : x < (c' + 1) * rbWidth m := by
          simp only [rbXBase_eq, rbWidth_eq] at *; nlinarith
        have hW_gt : c' * rbWidth m < x := by simp only [rbXBase_eq] at *; omega
        by_contra hne_c
        rcases lt_or_gt_of_ne hne_c with hlt | hgt
        · have : (c' + 1) * rbWidth m ≤ c * rbWidth m := Nat.mul_le_mul_right _ hlt; omega
        · have : (c + 1) * rbWidth m ≤ c' * rbWidth m := Nat.mul_le_mul_right _ hgt; omega
      subst hc_eq
      rcases hx_spec with ⟨rfl, _⟩ | ⟨i, hi, rfl, _⟩
      · simp only [rbXStart_eq, rbXBase_eq] at h1; omega
      · set fi := (rbLegChimneys E c' r')[i]'hi
        simp only [rbXBase_eq] at h1 h2; omega

/-- Helper building `IsValidVert` for any chimney wire vertical at `x = rbXBase m c f + dx`
(`dx ∈ {0, 16, 32, 48}`): bottom segment, inter-bar gap, crossing stub, or un-crossed span. -/
theorem isValidVert_chimneyWire (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false)
    {c f dx dLo dHi : ℕ} (hcf : (c, f) ∈ rbActiveChimneys A)
    (hdx : dx ∈ ({0, 16, 32, 48} : Set ℕ))
    (hspan :
      -- Case 1: bottom wire segment `(rbDBar m (f + 1) + 4, dBot)`
      (dLo = rbDBar (edgeListRaw A).length (f + 1) + 4 ∧
        ((dx = 0 ∧ dHi = rbDBar (edgeListRaw A).length f) ∨
         (dx = 32 ∧ dHi = rbDBar (edgeListRaw A).length f) ∨
         (dx = 16 ∧ dHi = rbDBar (edgeListRaw A).length f + 20) ∨
         (dx = 48 ∧ dHi = rbDBar (edgeListRaw A).length f - 20))) ∨
      -- Case 2: inter-bar gap `(rbDBar m (g + 1) + 4, rbDBar m g - 4)`
      (∃ g, f < g ∧ g + 1 < (edgeListRaw A).length ∧
        dLo = rbDBar (edgeListRaw A).length (g + 1) + 4 ∧
        dHi = rbDBar (edgeListRaw A).length g - 4) ∨
      -- Case 3: crossing port stub `(dg - 4, dg - 2)` or `(dg + 2, dg + 4)`
      (∃ g, f < g ∧ g < (edgeListRaw A).length ∧
        ((dLo = rbDBar (edgeListRaw A).length g - 4 ∧ dHi = rbDBar (edgeListRaw A).length g - 2) ∨
         (dLo = rbDBar (edgeListRaw A).length g + 2 ∧ dHi = rbDBar (edgeListRaw A).length g + 4))) ∨
      -- Case 4: un-crossed vertical span `(dg - 4, dg + 4)` with `((c, f), g) ∉ rbCrossingTriples`
      (∃ g, f < g ∧ g < (edgeListRaw A).length ∧
        ((c, f), g) ∉ rbCrossingTriples A.length (edgeListRaw A) ∧
        dLo = rbDBar (edgeListRaw A).length g - 4 ∧
        dHi = rbDBar (edgeListRaw A).length g + 4)) :
    IsValidVert A (rbXBase (edgeListRaw A).length c f + dx) dLo dHi := by
  simp only [isValidVert_iff]
  set E := edgeListRaw A
  set m := E.length
  obtain ⟨hc_lt, hc_act, hf_mem⟩ := (mem_rbActiveChimneys_iff A (c, f)).mp hcf
  have hm_pos : 0 < m := by
    cases h : E with
    | nil => simp [E, h] at hne
    | cons _ _ => simp [m, h]
  have hf_spec := (mem_rbLegChimneys_iff E c (c % m) f).mp hf_mem
  have hf_lt : f + 1 < m := by
    have : c % m < m := Nat.mod_lt c hm_pos
    omega
  have hmod100 : ∀ c₀ off, (c₀ * rbWidth m + off) % 100 = off % 100 := by
    intro c₀ off
    have : c₀ * rbWidth m = 100 * (c₀ * (m + 1)) := by simp only [rbWidth_eq]; ring
    rw [this, Nat.mul_add_mod]
  have hstrip_eq : ∀ {c₁ c₂ off₁ off₂ : ℕ}, off₁ < rbWidth m → off₂ < rbWidth m →
      c₁ * rbWidth m + off₁ = c₂ * rbWidth m + off₂ → c₁ = c₂ ∧ off₁ = off₂ := by
    intro c₁ c₂ off₁ off₂ h1 h2 heq
    have hd : c₁ = c₂ := by
      rw [← rbStrip_div (m := m) (c := c₁) h1, ← rbStrip_div (m := m) (c := c₂) h2, heq]
    subst hd; exact ⟨rfl, by omega⟩
  have hE_eq : edgeListRaw A = E := rfl
  have hm_eq : E.length = m := rfl
  have hbounds : 96 ≤ dLo ∧ dLo < dHi ∧ dHi ≤ rbDTrack m := by
    rcases hspan with ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
      ⟨g, _, _, rfl, rfl⟩ | ⟨g, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨g, _, _, _, rfl, rfl⟩ <;>
      simp only [rbDBar_eq, rbDTrack_eq] <;> omega
  have hx_mod : (rbXBase m c f + dx) % 100 ∈ ({0, 10, 16, 32, 48, 64} : Set ℕ) := by
    simp only [rbXBase_eq]; rw [Nat.add_assoc, hmod100]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx ⊢
    rcases hdx with rfl | rfl | rfl | rfl <;> omega
  have hdx_le : dx ≤ 48 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
    rcases hdx with rfl | rfl | rfl | rfl <;> omega
  refine ⟨hbounds.1, hbounds.2.1, hbounds.2.2, hx_mod, ?_, ?_, ?_, ?_⟩
  · -- No vertex of `rbPt A` strictly inside `(x, -dHi) ↔ (x, -dLo)`
    intro v hre ⟨him1, him2⟩
    rcases rbPt_re_eq_of_x_mod A hne v hre with ⟨t, ht, htx, htim⟩ | ⟨u, _, _, htim⟩ |
      ⟨i, p, _, hcr⟩
    · rw [htim] at him1 him2
      have hd1 : dLo < t.1.2 := by
        have : (dLo : ℝ) < (t.1.2 : ℝ) := by linarith
        exact_mod_cast this
      have hd2 : t.1.2 < dHi := by
        have : (t.1.2 : ℝ) < (dHi : ℝ) := by linarith
        exact_mod_cast this
      have hts := (rbAllInternals_d_of_x_eq A ht).2.2 c f dx
        (by dsimp only [E, m] at hf_lt; omega) hdx htx
      simp only [hE_eq, hm_eq] at hts
      rcases hspan with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨g, _, _, rfl, rfl⟩ | ⟨g, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨g, _, _, _, rfl, rfl⟩
      all_goals rcases hts with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨g', hg1, hg2, h2 | h2⟩ <;>
        (first | omega | (simp only [rbDBar_eq] at hd1 hd2 h2; omega))
    · rw [htim] at him1
      have : rbDBot m < dHi := by
        have : (rbDBot m : ℝ) < (dHi : ℝ) := by linarith
        exact_mod_cast this
      simp only [rbDBot_eq] at this; simp only [rbDTrack_eq] at hbounds; omega
    · -- Crossing vertex `(i, p)` with `re = rbXBase m c f + dx`
      simp only [hE_eq, hm_eq] at hcr
      have hb := rbPt_inr_bounds A hne i p
      set q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
      have hq2 := hb.2.1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2 hdx
      have hq2_le : q.2 ≤ 48 := by rcases hq2 with h | h | h | h <;> omega
      have hmod1 : (rbXBase m c f + dx) % 100 = dx := by
        simp only [rbXBase_eq]; rw [Nat.add_assoc, hmod100]; omega
      have hmod2 : (rbXBase m q.1.1.1 q.1.1.2 + q.2) % 100 = q.2 := by
        simp only [rbXBase_eq]; rw [Nat.add_assoc, hmod100]; omega
      have hmod_xw : ∀ k, k ∈ ({1, 2} : Set ℕ) →
          ¬ (rbXBase m c f + dx = rbXBase m q.1.1.1 q.1.1.2 + q.2 + k) ∧
          ¬ (rbXBase m c f + dx = rbXBase m q.1.1.1 q.1.1.2 + q.2 - k) := by
        intro k hk
        have hge : 100 ≤ rbXBase m q.1.1.1 q.1.1.2 + q.2 := by simp only [rbXBase_eq]; omega
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
        constructor
        · intro heq
          have hm := congrArg (· % 100) heq
          rw [hmod1, Nat.add_mod, hmod2] at hm
          rcases hdx with rfl | rfl | rfl | rfl <;> rcases hq2 with h | h | h | h <;>
            rcases hk with rfl | rfl <;> rw [h] at hm <;> omega
        · intro heq
          have heq' : rbXBase m c f + dx + k = rbXBase m q.1.1.1 q.1.1.2 + q.2 := by omega
          have hm := congrArg (· % 100) heq'
          rw [Nat.add_mod, hmod1, hmod2] at hm
          rcases hdx with rfl | rfl | rfl | rfl <;> rcases hq2 with h | h | h | h <;>
            rcases hk with rfl | rfl <;> rw [h] at hm <;> omega
      have hsame : rbXBase m c f + dx = rbXBase m q.1.1.1 q.1.1.2 + q.2 →
          c = q.1.1.1 ∧ f = q.1.1.2 := by
        intro heq
        have hq_lt : q.1.1.2 < m := by
          have h1 := hb.2.2.1; have h2 := hb.2.2.2.1; simp only [hE_eq, hm_eq] at h2; omega
        have hst := hstrip_eq
          (by simp only [rbWidth_eq]; omega)
          (by simp only [rbWidth_eq]; omega)
          (by simp only [rbXBase_eq] at heq; omega :
            c * rbWidth m + (100 * (f + 1) + dx) =
              q.1.1.1 * rbWidth m + (100 * (q.1.1.2 + 1) + q.2))
        exact ⟨hst.1,
          by rcases hdx with rfl | rfl | rfl | rfl <;> rcases hq2 with h | h | h | h <;> omega⟩
      rcases hcr with ⟨_, hx_eq, htim⟩ | ⟨_, hx_eq, htim⟩ | ⟨_, hx_eq, _⟩ | ⟨_, hx_eq, _⟩ |
        ⟨_, hx_eq, _⟩ | ⟨_, hx_eq, _⟩
      · obtain ⟨hcq, hfq⟩ := hsame hx_eq
        rw [htim] at him1 him2
        have hd1 : dLo < rbDBar m q.1.2 - 2 := by
          have : (dLo : ℝ) < ((rbDBar m q.1.2 - 2 : ℕ) : ℝ) := by linarith
          exact_mod_cast this
        have hd2 : rbDBar m q.1.2 - 2 < dHi := by
          have : ((rbDBar m q.1.2 - 2 : ℕ) : ℝ) < (dHi : ℝ) := by linarith
          exact_mod_cast this
        have hqg_lt := hb.2.2.2.1; simp only [hE_eq, hm_eq] at hqg_lt
        have hfqg : f < q.1.2 := hfq ▸ hb.2.2.1
        rcases hspan with ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
          ⟨g, _, _, rfl, rfl⟩ | ⟨g, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨g, _, _, hnot_tr, rfl, rfl⟩
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · have hqg : q.1.2 = g := by simp only [rbDBar_eq] at hd1 hd2; omega
          exact hnot_tr (by rw [hcq, hfq, ← hqg]; exact hb.1)
      · obtain ⟨hcq, hfq⟩ := hsame hx_eq
        rw [htim] at him1 him2
        have hd1 : dLo < rbDBar m q.1.2 + 2 := by
          have : (dLo : ℝ) < ((rbDBar m q.1.2 + 2 : ℕ) : ℝ) := by linarith
          exact_mod_cast this
        have hd2 : rbDBar m q.1.2 + 2 < dHi := by
          have : ((rbDBar m q.1.2 + 2 : ℕ) : ℝ) < (dHi : ℝ) := by linarith
          exact_mod_cast this
        have hqg_lt := hb.2.2.2.1; simp only [hE_eq, hm_eq] at hqg_lt
        have hfqg : f < q.1.2 := hfq ▸ hb.2.2.1
        rcases hspan with ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
          ⟨g, _, _, rfl, rfl⟩ | ⟨g, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨g, _, _, hnot_tr, rfl, rfl⟩
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · simp only [rbDBar_eq] at hd1 hd2; omega
        · have hqg : q.1.2 = g := by simp only [rbDBar_eq] at hd1 hd2; omega
          exact hnot_tr (by rw [hcq, hfq, ← hqg]; exact hb.1)
      · exact (hmod_xw 2 (by simp)).1 hx_eq
      · exact (hmod_xw 2 (by simp)).2 hx_eq
      · exact (hmod_xw 1 (by simp)).1 hx_eq
      · exact (hmod_xw 1 (by simp)).2 hx_eq
  · -- Never equals `(dg - 2, dg + 2)` since `dLo % 100 ∈ {4, 96, 2}` and `dHi - dLo ≠ 4`
    intro i ⟨_, hlo, hhi⟩
    rcases hspan with ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
      ⟨g, _, _, rfl, rfl⟩ | ⟨g, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨g, _, _, _, rfl, rfl⟩ <;>
      (simp only [rbDBar_eq] at hlo hhi; omega)
  · -- Never crosses `IsValidHorizBar A g x₁ x₂`
    intro g x₁ x₂ hval hlo hhi ⟨h1, h2⟩
    rcases hspan with ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩⟩ |
      ⟨g', _, _, rfl, rfl⟩ | ⟨g', _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨g', hg1, hg2, hnot_tr, rfl, rfl⟩
    · simp only [rbDBar_eq] at hlo hhi; omega
    · simp only [rbDBar_eq] at hlo hhi; omega
    · -- Wire 1 bottom crosses bar `f` inside bar `f`'s detour `(xb, xb + 32)`!
      have hgf : g = f := by
        simp only [rbDBar_eq] at hlo hhi; have := hval.1; simp only [hE_eq, hm_eq] at this; omega
      subst hgf
      have hdet := hval.2.2.2.2.2 c hcf hf_spec.2.1 hf_spec.2.2
      simp only [hE_eq, hm_eq] at hdet; omega
    · simp only [rbDBar_eq] at hlo hhi; omega
    · simp only [rbDBar_eq] at hlo hhi; omega
    · simp only [rbDBar_eq] at hlo hhi; omega
    · simp only [rbDBar_eq] at hlo hhi; omega
    · have hgg : g = g' := by
        simp only [rbDBar_eq] at hlo hhi; have := hval.1; simp only [hE_eq, hm_eq] at this; omega
      subst hgg
      have hnot_in : ¬ (rbColL E g < c ∧ c ≤ rbColR E g) := by
        intro ⟨hL, hR⟩
        apply hnot_tr
        simp only [rbCrossingTriples_eq]
        simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨c, ⟨hc_lt, hc_act⟩, f, hf_mem, g, ⟨hg2, ⟨hg1, hL⟩, hR⟩, rfl⟩
      have hcases : c < rbColL E g ∨ c = rbColL E g ∨ rbColR E g < c := by omega
      rcases hcases with hlt | rfl | hgt
      · have hW : (c + 1) * rbWidth m ≤ rbColL E g * rbWidth m := Nat.mul_le_mul_right _ hlt
        have hL := (rbXEnd_bounds hg2 (c := rbColL E g)).1
        have hL2 := hval.2.1
        have hcx : rbXBase m c f + dx < (c + 1) * rbWidth m := by
          simp only [rbXBase_eq, rbWidth_eq]; nlinarith
        dsimp only [E, m] at hL hL2 hW hcx h1; omega
      · have hcm : rbColL E g % m = g := rbColL_mod E hg2
        rw [hcm] at hf_mem
        have hle := rbXBase_add_64_le_rbXEnd hf_mem
        have hL2 := hval.2.1
        dsimp only [E, m] at hle hL2 h1 hdx_le; omega
      · have hW : (rbColR E g + 1) * rbWidth m ≤ c * rbWidth m := Nat.mul_le_mul_right _ hgt
        have hR := (rbXEnd_bounds hg2 (c := rbColR E g)).2
        have hR2 := hval.2.2.2.1
        have hcx : c * rbWidth m < rbXBase m c f + dx := by simp only [rbXBase_eq]; omega
        dsimp only [E, m] at hR hR2 hW hcx h2; omega
  · -- Never crosses a chimney horizontal turn
    intro c' f' x₁ x₂ hcf' ⟨h1, h2⟩
    obtain ⟨_, _, hf'_mem⟩ := (mem_rbActiveChimneys_iff A (c', f')).mp hcf'
    have hf'_lt : f' < m := lt_trans
      ((mem_rbLegChimneys_iff E c' (c' % m) f').mp hf'_mem).1 (Nat.mod_lt c' hm_pos)
    have hcx : c * rbWidth m < rbXBase m c f + dx ∧ rbXBase m c f + dx < (c + 1) * rbWidth m := by
      simp only [rbXBase_eq, rbWidth_eq]; constructor <;> nlinarith
    constructor
    · rintro ⟨hprev, hx1_ge, rfl⟩ ⟨hlo, hhi⟩
      have hc_eq : c' = c := by
        have hW_lt : rbXBase m c f + dx < (c' + 1) * rbWidth m := by
          simp only [rbXBase_eq, rbWidth_eq] at *; nlinarith
        have hW_gt : c' * rbWidth m < rbXBase m c f + dx := by
          simp only [rbXStart_eq] at hx1_ge; omega
        by_contra hne_c
        rcases lt_or_gt_of_ne hne_c with hlt | hgt
        · have : (c' + 1) * rbWidth m ≤ c * rbWidth m := Nat.mul_le_mul_right _ hlt; omega
        · have : (c + 1) * rbWidth m ≤ c' * rbWidth m := Nat.mul_le_mul_right _ hgt; omega
      subst hc_eq
      by_cases hlt_f : f < f'
      · have := hprev f hf_mem hlt_f; omega
      · by_cases heq_f : f = f'
        · subst heq_f
          rcases hspan with ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
            ⟨g, _, _, rfl, rfl⟩ | ⟨g, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨g, _, _, _, rfl, rfl⟩ <;>
            (simp only [rbDBar_eq] at hlo hhi; omega)
        · have hgt_f : f' < f := by omega
          simp only [rbXBase_eq] at h2; omega
    · rintro ⟨rfl, rfl⟩ ⟨hlo, hhi⟩
      have hc_eq : c' = c := by
        have hW_lt : rbXBase m c f + dx < (c' + 1) * rbWidth m := by
          simp only [rbXBase_eq, rbWidth_eq] at *; nlinarith
        have hW_gt : c' * rbWidth m < rbXBase m c f + dx := by simp only [rbXBase_eq] at *; omega
        by_contra hne_c
        rcases lt_or_gt_of_ne hne_c with hlt | hgt
        · have : (c' + 1) * rbWidth m ≤ c * rbWidth m := Nat.mul_le_mul_right _ hlt; omega
        · have : (c + 1) * rbWidth m ≤ c' * rbWidth m := Nat.mul_le_mul_right _ hgt; omega
      subst hc_eq
      simp only [rbXBase_eq] at h1 h2; omega

end WireValidity

end Papers.arxiv_2108_12879
