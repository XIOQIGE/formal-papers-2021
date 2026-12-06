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

public import Papers.arxiv_2108_12879.RingBlowupClassify

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Planar Straight-Line Drawing of the Chimney Layout Reduct (Lemma 9)

Proves `rbEdgeDir_no_vertex`, `rbEdgeDir_disjoint`, `rbReductGraph_isPlanarDrawing`, and
`rbReductGraph_boundary_adj` from the seven-class edge classification in `RingBlowupClassify`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph Complex Set

/-! ### 2. Open-Interior Vertex Avoidance and Edge Disjointness -/

section PlanarProof

/-- Helper: every `t ∈ rbAllInternals` with `t.1.2 % 100 ∈ {20, 80}` is one of the 4 horizontal
turn endpoints of `rbLegChimneyBlock`. -/
private theorem rbAllInternals_turn_spec (A : UnweightedGraph) {t : RBTag}
    (ht : t ∈ rbAllInternals A.length (edgeListRaw A))
    (hmod : t.1.2 % 100 = 20 ∨ t.1.2 % 100 = 80) :
    let E := edgeListRaw A
    let m := E.length
    ∃ c f, f ∈ rbLegChimneys E c (c % m) ∧
      ((t.1.2 = rbDBar m f + 20 ∧
        (t.1.1 = rbXStart m c ∨
         (∃ fPrev ∈ rbLegChimneys E c (c % m), fPrev < f ∧ t.1.1 = rbXBase m c fPrev + 64) ∨
         t.1.1 = rbXBase m c f + 16)) ∨
       (t.1.2 = rbDBar m f - 20 ∧
        (t.1.1 = rbXBase m c f + 48 ∨ t.1.1 = rbXBase m c f + 64))) := by
  set E := edgeListRaw A
  set m := E.length
  simp only [rbAllInternals_eq] at ht
  simp only [List.mem_flatMap, List.mem_range] at ht
  obtain ⟨r, hr, htr⟩ := ht
  simp only [rbEdgeInternals_eq] at htr
  simp only [List.mem_append, List.mem_reverse] at htr
  have hleg : ∀ {c : ℕ}, c % m = r → t ∈ rbLegUpPts E c r →
      ∃ c' f, f ∈ rbLegChimneys E c' (c' % m) ∧
        ((t.1.2 = rbDBar m f + 20 ∧
          (t.1.1 = rbXStart m c' ∨
           (∃ fPrev ∈ rbLegChimneys E c' (c' % m), fPrev < f ∧ t.1.1 = rbXBase m c' fPrev + 64) ∨
           t.1.1 = rbXBase m c' f + 16)) ∨
         (t.1.2 = rbDBar m f - 20 ∧
          (t.1.1 = rbXBase m c' f + 48 ∨ t.1.1 = rbXBase m c' f + 64))) := by
    intro c hcm htL
    simp only [rbLegUpPts_eq] at htL
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at htL
    set cs := rbLegChimneys E c r
    have hcs_eq : rbLegChimneys E c r = cs := rfl
    have hpw_cs : cs.Pairwise (· < ·) := hcs_eq ▸ rbLegChimneys_pairwise_lt E c r
    rcases htL with (rfl | ⟨i, hi, hblk⟩) | rfl
    · dsimp only at hmod; simp only [rbDTrack_eq] at hmod; omega
    · set fi := cs.getD i 0
      have hfi_eq : fi = cs[i]'hi := List.getD_eq_getElem _ _ hi
      have hfi_mem : fi ∈ cs := hfi_eq ▸ List.getElem_mem hi
      simp only [rbLegChimneyBlock_eq] at hblk
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range] at hblk
      rcases hblk with (((((rfl | rfl) | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) |
        ⟨_, _, rfl | rfl⟩) | (rfl | rfl))
      · refine ⟨c, fi, hcm.symm ▸ hfi_mem, Or.inl ⟨rfl, ?_⟩⟩
        dsimp only
        split_ifs with h0
        · exact Or.inl rfl
        · right; left
          have hi_pos : 0 < i := by
            have : i ≠ 0 := by simpa using h0
            omega
          have hprev_eq : cs.getD (i - 1) 0 = cs[i - 1]'(by omega) :=
            List.getD_eq_getElem _ _ (by omega)
          refine ⟨cs[i - 1]'(by omega),
            by simpa only [cs, hcm] using List.getElem_mem (l := cs) (n := i - 1) (by omega), ?_,
            by rw [hprev_eq]⟩
          rw [hfi_eq]
          exact (List.pairwise_iff_getElem.mp hpw_cs)
            (i - 1) i (by omega) hi (by omega)
      · exact ⟨c, fi, hcm.symm ▸ hfi_mem, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
      · exfalso; dsimp only at hmod; simp only [rbDBar_eq] at hmod; omega
      · exfalso; dsimp only at hmod; simp only [rbDBar_eq] at hmod; omega
      · exfalso; dsimp only at hmod; omega
      · exfalso; dsimp only at hmod; omega
      · exfalso; dsimp only at hmod; simp only [rbDBar_eq] at hmod; omega
      · exfalso; dsimp only at hmod; simp only [rbDBar_eq] at hmod; omega
      · exact ⟨c, fi, hcm.symm ▸ hfi_mem, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      · exact ⟨c, fi, hcm.symm ▸ hfi_mem, Or.inr ⟨rfl, Or.inr rfl⟩⟩
    · exfalso; dsimp only at hmod; simp only [rbDBar_eq] at hmod; omega
  rcases htr with (hL | hB) | hR
  · exact hleg (rbColL_mod E hr) hL
  · exfalso
    simp only [rbBarMidPts_eq] at hB
    simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hB
    obtain ⟨c, _, ⟨f, _, hcb⟩ | hdet⟩ := hB
    · simp only [rbBarCrossBlock_eq] at hcb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcb
      rcases hcb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only at hmod; simp only [rbDBar_eq] at hmod; omega)
    · split_ifs at hdet
      · simp only [rbBarDetourBlock_eq] at hdet
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hdet
        rcases hdet with ((((rfl | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) |
          ⟨_, _, rfl | rfl⟩) | rfl) <;>
          (dsimp only at hmod; first | omega | (simp only [rbDBar_eq] at hmod; omega))
      · simp at hdet
  · exact hleg (rbColR_mod E hr) hR

private theorem rbPt_inr_seg_mem_openBox (A : UnweightedGraph)
    (i : Fin (rbCrossingsFin A).length) {p q : Fin 6}
    (hsg : signCrossingGadget.Adj p q) {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    let m := (edgeListRaw A).length
    let qi := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    let x₀ : ℝ := ((rbXBase m qi.1.1.1 qi.1.1.2 + qi.2 : ℕ) : ℝ)
    let y₀ : ℝ := -(rbDBar m qi.1.2 : ℝ)
    x₀ - 2 < ((_root_.Path.segment (rbPt A (Sum.inr (i, p)))
      (rbPt A (Sum.inr (i, q)))) t).re ∧
    ((_root_.Path.segment (rbPt A (Sum.inr (i, p)))
      (rbPt A (Sum.inr (i, q)))) t).re < x₀ + 2 ∧
    y₀ - 2 < ((_root_.Path.segment (rbPt A (Sum.inr (i, p)))
      (rbPt A (Sum.inr (i, q)))) t).im ∧
    ((_root_.Path.segment (rbPt A (Sum.inr (i, p)))
      (rbPt A (Sum.inr (i, q)))) t).im < y₀ + 2 :=
  signCrossingPos_mem_openBox _ _ hsg ht

/-- No vertex `rbPt A w` lies in the open interior of any `RBEdgeDir A` segment. -/
theorem rbEdgeDir_no_vertex (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {z₁ z₂ : ℂ} (hdir : RBEdgeDir A z₁ z₂)
    (w : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6) :
    rbPt A w ∉ (_root_.Path.segment z₁ z₂) '' Ioo (0 : unitInterval) 1 := by
  set E := edgeListRaw A
  set m := E.length
  have hE_eq : edgeListRaw A = E := rfl
  have hm_eq : E.length = m := rfl
  have hm_pos : 0 < m := by
    cases h : E with
    | nil => simp [E, h] at hne
    | cons _ _ => simp [m, h]
  rintro ⟨t, ⟨ht0, ht1⟩, heq⟩
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0
  have ht1' : (t : ℝ) < 1 := ht1
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  rw [segment_re] at hre
  rw [segment_im] at him
  -- Helper: `rbPt A w` has `im = 0`, `im ≤ -96`, and if `im < -rbDTrack m` then `im = -rbDBot m`
  have hw_im_band : (rbPt A w).im = 0 ∨
      (-(rbDTrack m : ℝ) ≤ (rbPt A w).im ∧ (rbPt A w).im ≤ -96) ∨
      (rbPt A w).im = -(rbDBot m : ℝ) := by
    cases w with
    | inl a =>
      by_cases ha : a.1 < A.length
      · right; right; simp only [rbPt_inl, ha, ↓reduceDIte, hE_eq, hm_eq]
      · have hidx : a.1 - A.length < (rbAllInternals A.length E).length := by
          have := a.2; simp only [rbVertCount_eq] at this; simp only [hE_eq] at this; omega
        have ht_mem := List.getElem_mem hidx
        have hle := rbAllInternals_d_le A ht_mem
        simp only [rbPt_inl, ha, ↓reduceDIte]
        set d := ((rbAllInternals A.length E)[a.1 - A.length]'hidx).1.2
        by_cases hd0 : d = 0
        · left; simp [hd0]
        · right; left
          have hge96 : 96 ≤ d := by
            by_contra hlt96; push Not at hlt96
            have h0 := (rbPt_im_eq_zero_iff A hne (Sum.inl a)).2
            simp only [rbPt_inl, ha, ↓reduceDIte] at h0
            rcases h0 with h | h
            · have : (d : ℝ) = 0 := by linarith
              exact hd0 (by exact_mod_cast this)
            · have : (96 : ℝ) ≤ (d : ℝ) := by linarith
              have : 96 ≤ d := by exact_mod_cast this
              omega
          constructor
          · have : (d : ℝ) ≤ (rbDTrack m : ℝ) := by exact_mod_cast hle
            linarith
          · have : (96 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hge96
            linarith
    | inr ip =>
      right; left
      rcases ip with ⟨i, p⟩
      have hb := rbPt_inr_bounds A hne i p
      have hdg_le : rbDBar m ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.2 + 2 ≤
          rbDTrack m := by
        simp only [rbDBar_eq, rbDTrack_eq]; omega
      have h1 : (rbDBar m ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.2 + 2 : ℝ) ≤
          (rbDTrack m : ℝ) := by exact_mod_cast hdg_le
      have h2 := hb.2.2.2.2.2.1
      have h3 := hb.2.2.2.2.2.2
      constructor <;> linarith
  cases hdir with
  | fan u c hu hc_lo hc_hi =>
    dsimp only at him
    have hlt : (rbDTrack m : ℝ) < (rbDBot m : ℝ) := by
      exact_mod_cast (by simp only [rbDTrack_eq, rbDBot_eq]; omega : rbDTrack m < rbDBot m)
    have h1 : -(rbDBot m : ℝ) < (rbPt A w).im := by nlinarith
    have h2 : (rbPt A w).im < -(rbDTrack m : ℝ) := by nlinarith
    rcases hw_im_band with h | ⟨h, _⟩ | h <;> linarith
  | boundary c f hcf =>
    dsimp only at hre him
    have hw0 : (rbPt A w).im = 0 := by linarith
    have hmem := (rbPt_im_eq_zero_iff_mem_boundary A hne w).mp hw0
    simp only [rbBoundaryPts_eq] at hmem
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    obtain ⟨⟨c', f'⟩, hcf', hpt_eq⟩ := hmem
    have hre1 : ((rbXBase m c f + 8 : ℕ) : ℝ) < (rbPt A w).re := by
      have : ((rbXBase m c f + 8 : ℕ) : ℝ) < ((rbXBase m c f + 40 : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      nlinarith
    have hre2 : (rbPt A w).re < ((rbXBase m c f + 40 : ℕ) : ℝ) := by
      have : ((rbXBase m c f + 8 : ℕ) : ℝ) < ((rbXBase m c f + 40 : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      nlinarith
    have hsep : ∀ k ∈ ({8, 40} : Set ℕ),
        ¬ (rbXBase m c f + 8 < rbXBase m c' f' + k ∧ rbXBase m c' f' + k < rbXBase m c f + 40) := by
      intro k hk ⟨hl, hr⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      obtain ⟨_, _, hf_m⟩ := (mem_rbActiveChimneys_iff A (c, f)).mp hcf
      obtain ⟨_, _, hf'_m⟩ := (mem_rbActiveChimneys_iff A (c', f')).mp hcf'
      have hf_lt : f < m := lt_trans ((mem_rbLegChimneys_iff E c (c % m) f).mp hf_m).1
        (Nat.mod_lt c hm_pos)
      have hf'_lt : f' < m := lt_trans ((mem_rbLegChimneys_iff E c' (c' % m) f').mp hf'_m).1
        (Nat.mod_lt c' hm_pos)
      by_cases hc_eq : c = c'
      · subst hc_eq; simp only [rbXBase_eq] at hl hr; rcases hk with rfl | rfl <;> omega
      · rcases lt_or_gt_of_ne hc_eq with hlt | hgt
        · have hW : (c + 1) * rbWidth m ≤ c' * rbWidth m := Nat.mul_le_mul_right _ hlt
          have hW_add : (c + 1) * rbWidth m = c * rbWidth m + rbWidth m := by ring
          have hW_f : 100 * (f + 1) + 40 < rbWidth m := by simp only [rbWidth_eq]; omega
          simp only [rbXBase_eq] at hl hr; rcases hk with rfl | rfl <;> omega
        · have hW : (c' + 1) * rbWidth m ≤ c * rbWidth m := Nat.mul_le_mul_right _ hgt
          have hW_add : (c' + 1) * rbWidth m = c' * rbWidth m + rbWidth m := by ring
          have hW_f' : 100 * (f' + 1) + 40 < rbWidth m := by simp only [rbWidth_eq]; omega
          simp only [rbXBase_eq] at hl hr; rcases hk with rfl | rfl <;> omega
    rcases hpt_eq with h | h
    · rw [h] at hre1 hre2; dsimp only at hre1 hre2; simp only [hE_eq, hm_eq] at hre1 hre2
      exact hsep 8 (by simp) ⟨by exact_mod_cast hre1, by exact_mod_cast hre2⟩
    · rw [h] at hre1 hre2; dsimp only at hre1 hre2; simp only [hE_eq, hm_eq] at hre1 hre2
      exact hsep 40 (by simp) ⟨by exact_mod_cast hre1, by exact_mod_cast hre2⟩
  | topSlant c f hcf k =>
    have h1 : (-96 : ℝ) < (rbPt A w).im ∧ (rbPt A w).im < 0 := by
      fin_cases k <;> dsimp only at him <;> constructor <;> nlinarith
    rcases hw_im_band with h | ⟨_, h⟩ | h
    · linarith
    · linarith
    · have : (96 : ℝ) < (rbDBot m : ℝ) := by
        exact_mod_cast (by simp only [rbDBot_eq]; omega : 96 < rbDBot m)
      linarith
  | crossInt i p q hsg =>
    have hbox := rbPt_inr_seg_mem_openBox A i hsg ⟨ht0, ht1⟩
    dsimp only at hbox
    have hw_eq : rbPt A w = _root_.Path.segment (rbPt A (Sum.inr (i, p)))
        (rbPt A (Sum.inr (i, q))) t := heq.symm
    cases w with
    | inl a =>
      have hnot := rbPt_inl_not_mem_crossBox A hne a i
      rw [hw_eq] at hnot
      exact hnot ⟨⟨le_of_lt hbox.1, le_of_lt hbox.2.1⟩,
        ⟨le_of_lt hbox.2.2.1, le_of_lt hbox.2.2.2⟩⟩
    | inr jr =>
      rcases jr with ⟨j, r⟩
      by_cases hij : j = i
      · subst hij
        exact signCrossingPos_vertex_notMem_Ioo _ _ hsg ⟨t, ⟨ht0, ht1⟩, heq⟩
      · have hsep := rbCrMeta_box_sep A hne hij
        have hbj := rbPt_inr_bounds A hne j r
        dsimp only at hbj
        rw [hw_eq] at hbj
        rcases hsep with (h | h) | (h | h)
        · have h' := (Nat.cast_le (α := ℝ)).mpr h
          rw [Nat.cast_add, Nat.cast_ofNat] at h'
          linarith [hbox.1, hbox.2.1, hbj.2.2.2.2.1]
        · have h' := (Nat.cast_le (α := ℝ)).mpr h
          rw [Nat.cast_add, Nat.cast_ofNat] at h'
          linarith [hbox.1, hbox.2.1, hbj.2.2.2.2.1]
        · have h' := (Nat.cast_le (α := ℝ)).mpr h
          rw [Nat.cast_add, Nat.cast_ofNat] at h'
          linarith [hbox.2.2.1, hbox.2.2.2, hbj.2.2.2.2.2.1]
        · have h' := (Nat.cast_le (α := ℝ)).mpr h
          rw [Nat.cast_add, Nat.cast_ofNat] at h'
          linarith [hbox.2.2.1, hbox.2.2.2, hbj.2.2.2.2.2.1]
  | horizTurn c f x₁ x₂ d hcf hx_lt hspec =>
    simp only [hE_eq, hm_eq] at hspec
    dsimp only at hre him
    have hw_im : (rbPt A w).im = -(d : ℝ) := by linarith
    have hx_r : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast hx_lt
    have hre1 : (x₁ : ℝ) < (rbPt A w).re := by nlinarith
    have hre2 : (rbPt A w).re < (x₂ : ℝ) := by nlinarith
    obtain ⟨_, _, hf_mem⟩ := (mem_rbActiveChimneys_iff A (c, f)).mp hcf
    have hf_lt : f < m := lt_trans ((mem_rbLegChimneys_iff E c (c % m) f).mp hf_mem).1
      (Nat.mod_lt c hm_pos)
    have hd_mod : d % 100 = 20 ∨ d % 100 = 80 := by
      rcases hspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [rbDBar_eq] <;> omega
    have hd_lt_bot : d < rbDBot m := by
      rcases hspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [rbDBar_eq, rbDBot_eq] <;> omega
    cases w with
    | inl a =>
      by_cases ha : a.1 < A.length
      · simp only [rbPt_inl, ha, ↓reduceDIte, hE_eq, hm_eq] at hw_im
        have : (d : ℝ) = (rbDBot m : ℝ) := by linarith
        have : d = rbDBot m := by exact_mod_cast this
        omega
      · have hidx : a.1 - A.length < (rbAllInternals A.length E).length := by
          have := a.2; simp only [rbVertCount_eq] at this; simp only [hE_eq] at this; omega
        have ht_mem := List.getElem_mem hidx
        simp only [rbPt_inl, ha, ↓reduceDIte] at hw_im hre1 hre2
        set tv := (rbAllInternals A.length E)[a.1 - A.length]'hidx
        have htd : tv.1.2 = d := by exact_mod_cast (by linarith : (tv.1.2 : ℝ) = (d : ℝ))
        have htx1 : x₁ < tv.1.1 := by exact_mod_cast hre1
        have htx2 : tv.1.1 < x₂ := by exact_mod_cast hre2
        obtain ⟨c', f', hf'_mem, htspec⟩ := rbAllInternals_turn_spec A ht_mem (htd ▸ hd_mod)
        simp only [hE_eq, hm_eq] at hf'_mem htspec
        have hf'_lt : f' < m := lt_trans ((mem_rbLegChimneys_iff E c' (c' % m) f').mp hf'_mem).1
          (Nat.mod_lt c' hm_pos)
        have hW_c : (c + 1) * rbWidth m = c * rbWidth m + rbWidth m := by ring
        have hW_f : 100 * (f + 1) + 64 < rbWidth m := by simp only [rbWidth_eq]; omega
        have hstrip_x : c * rbWidth m < tv.1.1 ∧ tv.1.1 < (c + 1) * rbWidth m := by
          rcases hspec with ⟨_, hx1_ge, _, rfl⟩ | ⟨_, rfl, rfl⟩
          · simp only [rbXStart_eq] at hx1_ge; simp only [rbXBase_eq] at htx2; omega
          · simp only [rbXBase_eq] at htx1 htx2; omega
        have hW_c' : (c' + 1) * rbWidth m = c' * rbWidth m + rbWidth m := by ring
        have hW_f' : 100 * (f' + 1) + 64 < rbWidth m := by simp only [rbWidth_eq]; omega
        have hstrip_c' : c' * rbWidth m < tv.1.1 ∧ tv.1.1 < (c' + 1) * rbWidth m := by
          rcases htspec with ⟨_, h | ⟨fp, hfp, hlt_fp, h⟩ | h⟩ | ⟨_, h | h⟩ <;> rw [h]
          · simp only [rbXStart_eq]; omega
          · have hW_fp : 100 * (fp + 1) + 64 < rbWidth m := by simp only [rbWidth_eq]; omega
            simp only [rbXBase_eq]; omega
          · simp only [rbXBase_eq]; omega
          · simp only [rbXBase_eq]; omega
          · simp only [rbXBase_eq]; omega
        have hc_eq : c' = c := by
          by_contra hne_c
          rcases lt_or_gt_of_ne hne_c with hlt | hgt
          · have : (c' + 1) * rbWidth m ≤ c * rbWidth m := Nat.mul_le_mul_right _ hlt; omega
          · have : (c + 1) * rbWidth m ≤ c' * rbWidth m := Nat.mul_le_mul_right _ hgt; omega
        subst hc_eq
        rcases hspec with ⟨hd_eq, hx1_ge, hx1_prev, rfl⟩ | ⟨hd_eq, rfl, rfl⟩
        · rcases htspec with ⟨htd2, hx_eq | ⟨fp, hfp, hlt_fp, hx_eq⟩ | hx_eq⟩ | ⟨htd2, _⟩
          · have hf_eq : f' = f := by rw [htd, hd_eq] at htd2; simp only [rbDBar_eq] at htd2; omega
            omega
          · have hf_eq : f' = f := by rw [htd, hd_eq] at htd2; simp only [rbDBar_eq] at htd2; omega
            subst hf_eq; have := hx1_prev fp hfp hlt_fp; omega
          · have hf_eq : f' = f := by rw [htd, hd_eq] at htd2; simp only [rbDBar_eq] at htd2; omega
            subst hf_eq; omega
          · rw [htd, hd_eq] at htd2; simp only [rbDBar_eq] at htd2; omega
        · rcases htspec with ⟨htd2, _⟩ | ⟨htd2, hx_eq | hx_eq⟩
          · rw [htd, hd_eq] at htd2; simp only [rbDBar_eq] at htd2; omega
          · have hf_eq : f' = f := by rw [htd, hd_eq] at htd2; simp only [rbDBar_eq] at htd2; omega
            subst hf_eq; omega
          · have hf_eq : f' = f := by rw [htd, hd_eq] at htd2; simp only [rbDBar_eq] at htd2; omega
            subst hf_eq; omega
    | inr ip =>
      rcases ip with ⟨i, p⟩
      have hb := rbPt_inr_bounds A hne i p
      rw [hw_im] at hb
      set dg := rbDBar m ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.2
      have hdg_ge : 100 ≤ dg := by
        simp only [dg, rbDBar_eq]; have := hb.2.2.2.1; simp only [hE_eq, hm_eq] at this; omega
      have hd_lo : dg - 2 ≤ d := by
        have : ((dg - 2 : ℕ) : ℝ) ≤ (d : ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num; linarith [hb.2.2.2.2.2.1]
        exact_mod_cast this
      have hd_hi : d ≤ dg + 2 := by
        have : (d : ℝ) ≤ ((dg + 2 : ℕ) : ℝ) := by push_cast; linarith [hb.2.2.2.2.2.1]
        exact_mod_cast this
      simp only [dg, rbDBar_eq] at hd_lo hd_hi; omega
  | horizBar g x₁ x₂ hval =>
    dsimp only at hre him
    have hw_im : (rbPt A w).im = -(rbDBar m g : ℝ) := by linarith
    have hx_r : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast hval.2.2.1
    exact isValidHorizBar_no_vertex A hne hval w hw_im ⟨by nlinarith, by nlinarith⟩
  | vert x dLo dHi hval =>
    dsimp only at hre him
    have hw_re : (rbPt A w).re = (x : ℝ) := by linarith
    have hd_r : (dLo : ℝ) < (dHi : ℝ) := by exact_mod_cast hval.2.1
    exact hval.2.2.2.2.1 w hw_re ⟨by nlinarith, by nlinarith⟩

private theorem rbEdgeDir_same_horiz (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {a₁ b₁ a₂ b₂ y : ℝ} (hlt1 : a₁ < b₁) (hlt2 : a₂ < b₂)
    (hd1 : RBEdgeDir A ⟨a₁, y⟩ ⟨b₁, y⟩) (hd2 : RBEdgeDir A ⟨a₂, y⟩ ⟨b₂, y⟩)
    (ha1 : (⟨a₁, y⟩ : ℂ) ∈ Set.range (rbPt A)) (hb1 : (⟨b₁, y⟩ : ℂ) ∈ Set.range (rbPt A))
    (ha2 : (⟨a₂, y⟩ : ℂ) ∈ Set.range (rbPt A)) (hb2 : (⟨b₂, y⟩ : ℂ) ∈ Set.range (rbPt A))
    (hne_s : s((⟨a₁, y⟩ : ℂ), ⟨b₁, y⟩) ≠ s(⟨a₂, y⟩, ⟨b₂, y⟩)) :
    Disjoint ((_root_.Path.segment (⟨a₁, y⟩ : ℂ) ⟨b₁, y⟩) '' Ioo (0 : unitInterval) 1)
             ((_root_.Path.segment (⟨a₂, y⟩ : ℂ) ⟨b₂, y⟩) '' Ioo (0 : unitInterval) 1) := by
  have hno : ∀ {p q r : ℝ}, p < q → RBEdgeDir A ⟨p, y⟩ ⟨q, y⟩ →
      (⟨r, y⟩ : ℂ) ∈ Set.range (rbPt A) → ¬ (p < r ∧ r < q) := by
    rintro p q r hpq hd ⟨v, hv⟩ ⟨hpr, hrq⟩
    apply rbEdgeDir_no_vertex A hne hd v
    refine ⟨⟨(r - p) / (q - p), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩,
      ⟨by change (0 : ℝ) < (r - p) / (q - p); exact div_pos (by linarith) (by linarith),
       by change (r - p) / (q - p) < 1; exact (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    rw [hv]; apply Complex.ext
    · rw [segment_re]; dsimp only; field_simp; ring
    · rw [segment_im]; dsimp only; ring
  have hne_ab : ¬ (a₁ = a₂ ∧ b₁ = b₂) := fun ⟨h1', h2'⟩ ↦ hne_s (by subst h1'; subst h2'; rfl)
  have hsep := open_interval_disjoint_of_no_interior hlt1 hlt2 hne_ab
    (hno hlt1 hd1 ha2) (hno hlt1 hd1 hb2) (hno hlt2 hd2 ha1) (hno hlt2 hd2 hb1)
  rw [Set.disjoint_left]
  rintro _ ⟨t₁, ⟨ht10, ht11⟩, rfl⟩ ⟨t₂, ⟨ht20, ht21⟩, heq⟩
  have hre := congrArg Complex.re heq
  rw [segment_re, segment_re] at hre; dsimp only at hre
  have ht10' : (0 : ℝ) < (t₁ : ℝ) := ht10; have ht11' : (t₁ : ℝ) < 1 := ht11
  have ht20' : (0 : ℝ) < (t₂ : ℝ) := ht20; have ht21' : (t₂ : ℝ) < 1 := ht21
  rcases hsep with h | h <;> nlinarith

private theorem rbEdgeDir_same_vert (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {x y₁ y₂ y₃ y₄ : ℝ} (hlt1 : y₁ < y₂) (hlt2 : y₃ < y₄)
    (hd1 : RBEdgeDir A ⟨x, y₁⟩ ⟨x, y₂⟩) (hd2 : RBEdgeDir A ⟨x, y₃⟩ ⟨x, y₄⟩)
    (hy1 : (⟨x, y₁⟩ : ℂ) ∈ Set.range (rbPt A)) (hy2 : (⟨x, y₂⟩ : ℂ) ∈ Set.range (rbPt A))
    (hy3 : (⟨x, y₃⟩ : ℂ) ∈ Set.range (rbPt A)) (hy4 : (⟨x, y₄⟩ : ℂ) ∈ Set.range (rbPt A))
    (hne_s : s((⟨x, y₁⟩ : ℂ), ⟨x, y₂⟩) ≠ s(⟨x, y₃⟩, ⟨x, y₄⟩)) :
    Disjoint ((_root_.Path.segment (⟨x, y₁⟩ : ℂ) ⟨x, y₂⟩) '' Ioo (0 : unitInterval) 1)
             ((_root_.Path.segment (⟨x, y₃⟩ : ℂ) ⟨x, y₄⟩) '' Ioo (0 : unitInterval) 1) := by
  have hno : ∀ {p q r : ℝ}, p < q → RBEdgeDir A ⟨x, p⟩ ⟨x, q⟩ →
      (⟨x, r⟩ : ℂ) ∈ Set.range (rbPt A) → ¬ (p < r ∧ r < q) := by
    rintro p q r hpq hd ⟨v, hv⟩ ⟨hpr, hrq⟩
    apply rbEdgeDir_no_vertex A hne hd v
    refine ⟨⟨(r - p) / (q - p), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩,
      ⟨by change (0 : ℝ) < (r - p) / (q - p); exact div_pos (by linarith) (by linarith),
       by change (r - p) / (q - p) < 1; exact (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    rw [hv]; apply Complex.ext
    · rw [segment_re]; dsimp only; ring
    · rw [segment_im]; dsimp only; field_simp; ring
  have hne_y : ¬ (y₁ = y₃ ∧ y₂ = y₄) := fun ⟨h1', h2'⟩ ↦ hne_s (by subst h1'; subst h2'; rfl)
  have hsep := open_interval_disjoint_of_no_interior hlt1 hlt2 hne_y
    (hno hlt1 hd1 hy3) (hno hlt1 hd1 hy4) (hno hlt2 hd2 hy1) (hno hlt2 hd2 hy2)
  rw [Set.disjoint_left]
  rintro _ ⟨t₁, ⟨ht10, ht11⟩, rfl⟩ ⟨t₂, ⟨ht20, ht21⟩, heq⟩
  have him := congrArg Complex.im heq
  rw [segment_im, segment_im] at him; dsimp only at him
  have ht10' : (0 : ℝ) < (t₁ : ℝ) := ht10; have ht11' : (t₁ : ℝ) < 1 := ht11
  have ht20' : (0 : ℝ) < (t₂ : ℝ) := ht20; have ht21' : (t₂ : ℝ) < 1 := ht21
  rcases hsep with h | h <;> nlinarith
private theorem rbEdgeDir_im_fan (m u c : ℕ) {z : ℂ}
    (hz : z ∈ (_root_.Path.segment
      (⟨(((2 * m * u + m) * rbWidth m : ℕ) : ℝ), -(rbDBot m : ℝ)⟩ : ℂ)
      (⟨((rbXStart m c : ℕ) : ℝ), -(rbDTrack m : ℝ)⟩ : ℂ)) '' Ioo (0 : unitInterval) 1) :
    z.im < -(rbDTrack m : ℝ) := by
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
  rw [segment_im]; dsimp only
  have : (rbDTrack m : ℝ) < (rbDBot m : ℝ) := by
    exact_mod_cast (by unfold rbDTrack rbDBot; omega : rbDTrack m < rbDBot m)
  nlinarith

private theorem rbEdgeDir_im_boundary (m c f : ℕ) {z : ℂ}
    (hz : z ∈ (_root_.Path.segment
      (⟨((rbXBase m c f + 8 : ℕ) : ℝ), 0⟩ : ℂ)
      (⟨((rbXBase m c f + 40 : ℕ) : ℝ), 0⟩ : ℂ)) '' Ioo (0 : unitInterval) 1) :
    z.im = 0 := by
  rcases hz with ⟨t, _, rfl⟩; rw [segment_im]; dsimp only; ring

private theorem rbEdgeDir_im_topSlant (m c f : ℕ) (k : Fin 4) {z : ℂ}
    (hz : z ∈ (_root_.Path.segment
      (match k with
        | 0 => (⟨((rbXBase m c f : ℕ) : ℝ), -96⟩ : ℂ)
        | 1 => ⟨((rbXBase m c f + 16 : ℕ) : ℝ), -96⟩
        | 2 => ⟨((rbXBase m c f + 40 : ℕ) : ℝ), 0⟩
        | 3 => ⟨((rbXBase m c f + 40 : ℕ) : ℝ), 0⟩)
      (match k with
        | 0 => (⟨((rbXBase m c f + 8 : ℕ) : ℝ), 0⟩ : ℂ)
        | 1 => ⟨((rbXBase m c f + 8 : ℕ) : ℝ), 0⟩
        | 2 => ⟨((rbXBase m c f + 32 : ℕ) : ℝ), -96⟩
        | 3 => ⟨((rbXBase m c f + 48 : ℕ) : ℝ), -96⟩)) '' Ioo (0 : unitInterval) 1) :
    -96 < z.im ∧ z.im < 0 := by
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
  rw [segment_im]; fin_cases k <;> dsimp only <;> constructor <;> nlinarith

private theorem rbEdgeDir_topSlant_re_bound (m c f : ℕ) (k : Fin 4) {z : ℂ}
    (hz : z ∈ (_root_.Path.segment
      (match k with
        | 0 => (⟨((rbXBase m c f : ℕ) : ℝ), -96⟩ : ℂ)
        | 1 => ⟨((rbXBase m c f + 16 : ℕ) : ℝ), -96⟩
        | 2 => ⟨((rbXBase m c f + 40 : ℕ) : ℝ), 0⟩
        | 3 => ⟨((rbXBase m c f + 40 : ℕ) : ℝ), 0⟩)
      (match k with
        | 0 => (⟨((rbXBase m c f + 8 : ℕ) : ℝ), 0⟩ : ℂ)
        | 1 => ⟨((rbXBase m c f + 8 : ℕ) : ℝ), 0⟩
        | 2 => ⟨((rbXBase m c f + 32 : ℕ) : ℝ), -96⟩
        | 3 => ⟨((rbXBase m c f + 48 : ℕ) : ℝ), -96⟩)) '' Ioo (0 : unitInterval) 1) :
    (rbXBase m c f : ℝ) + (match k with | 0 => 0 | 1 => 8 | 2 => 32 | 3 => 40) < z.re ∧
    z.re < (rbXBase m c f : ℝ) + (match k with | 0 => 8 | 1 => 16 | 2 => 40 | 3 => 48) := by
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
  rw [segment_re]
  fin_cases k <;> dsimp only <;>
    simp only [Nat.cast_add, Nat.cast_ofNat] <;> constructor <;> nlinarith

private theorem rbEdgeDir_im_crossInt (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {i : Fin (rbCrossingsFin A).length} {p q : Fin 6} (hsg : signCrossingGadget.Adj p q) {z : ℂ}
    (hz : z ∈ (_root_.Path.segment (rbPt A (Sum.inr (i, p))) (rbPt A (Sum.inr (i, q)))) ''
      Ioo (0 : unitInterval) 1) :
    -(rbDTrack (edgeListRaw A).length : ℝ) < z.im ∧ z.im < -96 := by
  set m := (edgeListRaw A).length
  have hm_eq : (edgeListRaw A).length = m := rfl
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hbox := rbPt_inr_seg_mem_openBox A i hsg ⟨ht0, ht1⟩
  dsimp only at hbox
  have hdg_ge :
      100 ≤ rbDBar m ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.2 := by
    simp only [rbDBar_eq]
    have := (rbPt_inr_bounds A hne i p).2.2.2.1; simp only [hm_eq] at this; omega
  have hdg_le : rbDBar m ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.2 + 2 <
      rbDTrack m := by simp only [rbDBar_eq, rbDTrack_eq]; omega
  have h1 : (100 : ℝ) ≤
      (rbDBar m ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.2 : ℝ) := by
    exact_mod_cast hdg_ge
  have h2 : (rbDBar m ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.2 : ℝ) + 2 <
      (rbDTrack m : ℝ) := by exact_mod_cast hdg_le
  simp only [hm_eq] at hbox
  constructor <;> linarith [hbox.2.2.1, hbox.2.2.2]

private theorem rbEdgeDir_im_horizTurn (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {c f x₁ x₂ d : ℕ} (hcf : (c, f) ∈ rbActiveChimneys A)
    (hspec :
      (d = rbDBar (edgeListRaw A).length f + 20 ∧ rbXStart (edgeListRaw A).length c ≤ x₁ ∧
        (∀ f' ∈ rbLegChimneys (edgeListRaw A) c (c % (edgeListRaw A).length), f' < f →
          rbXBase (edgeListRaw A).length c f' + 64 ≤ x₁) ∧
        x₂ = rbXBase (edgeListRaw A).length c f + 16) ∨
      (d = rbDBar (edgeListRaw A).length f - 20 ∧
        x₁ = rbXBase (edgeListRaw A).length c f + 48 ∧
        x₂ = rbXBase (edgeListRaw A).length c f + 64))
    {z : ℂ} (hz : z ∈ (_root_.Path.segment (⟨(x₁ : ℝ), -(d : ℝ)⟩ : ℂ)
      (⟨(x₂ : ℝ), -(d : ℝ)⟩ : ℂ)) '' Ioo (0 : unitInterval) 1) :
    -(rbDTrack (edgeListRaw A).length : ℝ) < z.im ∧ z.im < -96 := by
  set E := edgeListRaw A; set m := E.length
  have hm_pos : 0 < m := by cases h : E with | nil => simp [E, h] at hne | cons _ _ => simp [m, h]
  rcases hz with ⟨t, _, rfl⟩
  rw [segment_im]; dsimp only
  obtain ⟨_, _, hf_mem⟩ := (mem_rbActiveChimneys_iff A (c, f)).mp hcf
  have hf_lt_mod : f < c % m := ((mem_rbLegChimneys_iff E c (c % m) f).mp hf_mem).1
  have hmod_lt : c % m < m := Nat.mod_lt c hm_pos
  have h1 : 96 < d ∧ d < rbDTrack m := by
    rcases hspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [rbDBar_eq, rbDTrack_eq] <;> omega
  have h1' : (96 : ℝ) < (d : ℝ) := by exact_mod_cast h1.1
  have h2' : (d : ℝ) < (rbDTrack m : ℝ) := by exact_mod_cast h1.2
  constructor <;> linarith

private theorem rbEdgeDir_im_horizBar (A : UnweightedGraph) {g x₁ x₂ : ℕ}
    (hval : IsValidHorizBar A g x₁ x₂) {z : ℂ}
    (hz : z ∈ (_root_.Path.segment (⟨(x₁ : ℝ), -(rbDBar (edgeListRaw A).length g : ℝ)⟩ : ℂ)
      (⟨(x₂ : ℝ), -(rbDBar (edgeListRaw A).length g : ℝ)⟩ : ℂ)) '' Ioo (0 : unitInterval) 1) :
    -(rbDTrack (edgeListRaw A).length : ℝ) < z.im ∧ z.im < -96 := by
  set m := (edgeListRaw A).length
  rcases hz with ⟨t, _, rfl⟩
  rw [segment_im]; dsimp only
  have h1 : 96 < rbDBar m g ∧ rbDBar m g < rbDTrack m := by
    simp only [rbDBar_eq, rbDTrack_eq]; have := hval.1; omega
  have h1' : (96 : ℝ) < (rbDBar m g : ℝ) := by exact_mod_cast h1.1
  have h2' : (rbDBar m g : ℝ) < (rbDTrack m : ℝ) := by exact_mod_cast h1.2
  constructor <;> linarith

private theorem rbEdgeDir_im_vert (A : UnweightedGraph) {x dLo dHi : ℕ}
    (hval : IsValidVert A x dLo dHi) {z : ℂ}
    (hz : z ∈ (_root_.Path.segment (⟨(x : ℝ), -(dHi : ℝ)⟩ : ℂ)
      (⟨(x : ℝ), -(dLo : ℝ)⟩ : ℂ)) '' Ioo (0 : unitInterval) 1) :
    -(rbDTrack (edgeListRaw A).length : ℝ) < z.im ∧ z.im < -96 := by
  set m := (edgeListRaw A).length
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
  rw [segment_im]; dsimp only
  have hlo : (96 : ℝ) ≤ (dLo : ℝ) := by exact_mod_cast hval.1
  have hlt : (dLo : ℝ) < (dHi : ℝ) := by exact_mod_cast hval.2.1
  have hhi : (dHi : ℝ) ≤ (rbDTrack m : ℝ) := by exact_mod_cast hval.2.2.1
  constructor <;> nlinarith

private theorem rbEdgeDir_cr_hbar (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (i : Fin (rbCrossingsFin A).length) (p q : Fin 6)
    (hsg : signCrossingGadget.Adj p q) (g x₁ x₂ : ℕ) (hval : IsValidHorizBar A g x₁ x₂) :
    Disjoint ((_root_.Path.segment (rbPt A (Sum.inr (i, p))) (rbPt A (Sum.inr (i, q)))) ''
                Ioo (0 : unitInterval) 1)
             ((_root_.Path.segment (⟨(x₁ : ℝ), -(rbDBar (edgeListRaw A).length g : ℝ)⟩ : ℂ)
                (⟨(x₂ : ℝ), -(rbDBar (edgeListRaw A).length g : ℝ)⟩ : ℂ)) ''
                Ioo (0 : unitInterval) 1) := by
    set E := edgeListRaw A; set m := E.length
    have hm_eq : (edgeListRaw A).length = m := rfl
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ⟨ht10, ht11⟩, rfl⟩ ⟨t₂, ⟨ht20, ht21⟩, heq⟩
    have hbox := rbPt_inr_seg_mem_openBox A i hsg ⟨ht10, ht11⟩
    dsimp only at hbox; simp only [hm_eq] at hbox
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rw [segment_re] at hre; rw [segment_im] at him; dsimp only at hre him
    have ht20' : (0 : ℝ) < (t₂ : ℝ) := ht20; have ht21' : (t₂ : ℝ) < 1 := ht21
    have hx_lt : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast hval.2.2.1
    have hre1 : (x₁ : ℝ) < ((_root_.Path.segment (rbPt A (Sum.inr (i, p)))
        (rbPt A (Sum.inr (i, q)))) t₁).re := by nlinarith
    have hre2 : ((_root_.Path.segment (rbPt A (Sum.inr (i, p)))
        (rbPt A (Sum.inr (i, q)))) t₁).re < (x₂ : ℝ) := by nlinarith
    have hb := rbPt_inr_bounds A hne i p
    set meta_i := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    set dg := rbDBar m meta_i.1.2
    have hdg_eq : meta_i.1.2 = g := by
      have h1 := hbox.2.2.1; have h2 := hbox.2.2.2
      rw [← him] at h1 h2
      have hge100 : 100 ≤ rbDBar m g := by simp only [rbDBar_eq]; have := hval.1; omega
      have hlo : rbDBar m g - 2 < dg := by
        have : ((rbDBar m g - 2 : ℕ) : ℝ) < (dg : ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num; linarith
        exact_mod_cast this
      have hhi : dg < rbDBar m g + 2 := by
        have : (dg : ℝ) < ((rbDBar m g + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      simp only [dg, rbDBar_eq] at hlo hhi; have := hb.2.2.2.1; have := hval.1; omega
    have htr_g : ((meta_i.1.1.1, meta_i.1.1.2), g) ∈ rbCrossingTriples A.length E :=
      hdg_eq ▸ hb.1
    have hsp := hval.2.2.2.2.1 meta_i.1.1.1 meta_i.1.1.2 htr_g meta_i.2 hb.2.1
    set xw := rbXBase m meta_i.1.1.1 meta_i.1.1.2 + meta_i.2
    have hxw_ge : 100 ≤ xw := by simp only [xw, rbXBase_eq]; omega
    rcases hsp with (h | h) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : (x₂ : ℝ) ≤ (xw : ℝ) - 4 := by
        have h' : (x₂ : ℝ) ≤ ((xw - 4 : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_sub (by omega)] at h'; norm_num at h'; linarith
      linarith [hbox.1]
    · have : (xw : ℝ) + 4 ≤ (x₁ : ℝ) := by
        have h' : ((xw + 4 : ℕ) : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast h
        push_cast at h'; linarith
      linarith [hbox.2.1]
    · rw [Nat.cast_sub (by omega)] at hre2; simp only [Nat.cast_ofNat] at hre2; linarith [hbox.1]
    · rw [Nat.cast_add, Nat.cast_ofNat] at hre1; linarith [hbox.2.1]

private theorem rbEdgeDir_cr_vert (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (i : Fin (rbCrossingsFin A).length) (p q : Fin 6)
    (hsg : signCrossingGadget.Adj p q) (x dLo dHi : ℕ) (hval : IsValidVert A x dLo dHi)
    (hptHi : (⟨(x : ℝ), -(dHi : ℝ)⟩ : ℂ) ∈ Set.range (rbPt A))
    (hptLo : (⟨(x : ℝ), -(dLo : ℝ)⟩ : ℂ) ∈ Set.range (rbPt A)) :
    Disjoint ((_root_.Path.segment (rbPt A (Sum.inr (i, p))) (rbPt A (Sum.inr (i, q)))) ''
                Ioo (0 : unitInterval) 1)
             ((_root_.Path.segment (⟨(x : ℝ), -(dHi : ℝ)⟩ : ℂ) (⟨(x : ℝ), -(dLo : ℝ)⟩ : ℂ)) ''
                Ioo (0 : unitInterval) 1) := by
    set E := edgeListRaw A; set m := E.length
    have hm_eq : (edgeListRaw A).length = m := rfl
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ⟨ht10, ht11⟩, rfl⟩ ⟨t₂, ⟨ht20, ht21⟩, heq⟩
    have hbox := rbPt_inr_seg_mem_openBox A i hsg ⟨ht10, ht11⟩
    dsimp only at hbox; simp only [hm_eq] at hbox
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rw [segment_re] at hre; rw [segment_im] at him; dsimp only at hre him
    have ht20' : (0 : ℝ) < (t₂ : ℝ) := ht20; have ht21' : (t₂ : ℝ) < 1 := ht21
    have hd_lt : (dLo : ℝ) < (dHi : ℝ) := by exact_mod_cast hval.2.1
    have him1 : -(dHi : ℝ) < ((_root_.Path.segment (rbPt A (Sum.inr (i, p)))
        (rbPt A (Sum.inr (i, q)))) t₁).im := by nlinarith
    have him2 : ((_root_.Path.segment (rbPt A (Sum.inr (i, p)))
        (rbPt A (Sum.inr (i, q)))) t₁).im < -(dLo : ℝ) := by nlinarith
    have hb := rbPt_inr_bounds A hne i p
    set meta_i := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    set xw := rbXBase m meta_i.1.1.1 meta_i.1.1.2 + meta_i.2
    set dg := rbDBar m meta_i.1.2
    have hxw_ge : 100 ≤ xw := by simp only [xw, rbXBase_eq]; omega
    have hdg_ge : 100 ≤ dg := by simp only [dg, rbDBar_eq]; have := hb.2.2.2.1; omega
    -- `xw - 2 < x < xw + 2` with `x % 100 ∈ {0,10,16,32,48,64}` forces `x = xw`
    have hx_eq : x = xw := by
      have h1 : (xw : ℝ) - 2 < (x : ℝ) := by linarith [hbox.1]
      have h2 : (x : ℝ) < (xw : ℝ) + 2 := by linarith [hbox.2.1]
      have h1N : xw - 2 < x := by
        have : ((xw - 2 : ℕ) : ℝ) < (x : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num; linarith
        exact_mod_cast this
      have h2N : x < xw + 2 := by
        have : (x : ℝ) < ((xw + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hxw_mod : xw % 100 ∈ ({0, 16, 32, 48} : Set ℕ) := by
        have hq2 := hb.2.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2 ⊢
        have hm100 : ∀ c₀ off, (c₀ * rbWidth m + off) % 100 = off % 100 := by
          intro c₀ off
          have : c₀ * rbWidth m = 100 * (c₀ * (m + 1)) := by simp only [rbWidth_eq]; ring
          rw [this, Nat.mul_add_mod]
        simp only [xw, rbXBase_eq]; rw [Nat.add_assoc, hm100]
        rcases hq2 with h | h | h | h <;> rw [h] <;> omega
      have hxm := hval.2.2.2.1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxm hxw_mod
      rcases hxm with hx | hx | hx | hx | hx | hx <;>
        rcases hxw_mod with hw | hw | hw | hw <;> omega
    subst hx_eq
    -- No vertex at `re = xw` has `d ∈ (dg - 2, dg + 2)`!
    have hno_in_cr : ∀ {d : ℕ}, ⟨(xw : ℝ), -(d : ℝ)⟩ ∈ Set.range (rbPt A) →
        ¬ (dg - 2 < d ∧ d < dg + 2) := by
      rintro d ⟨v, hv⟩ ⟨hd1, hd2⟩
      have hre_v : (rbPt A v).re = (xw : ℝ) := by rw [hv]
      have him_v : (rbPt A v).im = -(d : ℝ) := by rw [hv]
      rcases rbPt_re_eq_of_x_mod A hne v hre_v with ⟨t, ht, htx, htim⟩ | ⟨u, _, _, htim⟩ |
        ⟨j, r, _, hcr⟩
      · have htd : t.1.2 = d := by exact_mod_cast (by linarith : (t.1.2 : ℝ) = (d : ℝ))
        have hts := (rbAllInternals_d_of_x_eq A ht).2.2 meta_i.1.1.1 meta_i.1.1.2 meta_i.2
          (lt_trans hb.2.2.1 hb.2.2.2.1) hb.2.1 htx
        rcases hts with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨g', _, _, h | h⟩ <;>
          (rw [htd] at h; simp only [dg, rbDBar_eq, hm_eq] at hd1 hd2 h; omega)
      · have : rbDBot m = d := by exact_mod_cast (by linarith : (rbDBot m : ℝ) = (d : ℝ))
        simp only [rbDBot_eq] at this; simp only [dg, rbDBar_eq] at hd2; omega
      · let mj := (rbCrMeta A)[j.1]'(by rw [rbCrMeta_length]; exact j.2)
        have hq2 := hb.2.1; have hq2j := (rbPt_inr_bounds A hne j r).2.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2 hq2j
        have hmod4 : ∀ c₀ f₀ q₂, (q₂ = 0 ∨ q₂ = 16 ∨ q₂ = 32 ∨ q₂ = 48) →
            (rbXBase m c₀ f₀ + q₂) % 4 = 0 := by
          intro c₀ f₀ q₂ hq
          have hmul : c₀ * rbWidth m = 4 * (c₀ * (25 * (m + 1))) := by simp only [rbWidth_eq]; ring
          simp only [rbXBase_eq]; rw [Nat.add_assoc, hmul, Nat.mul_add_mod]
          rcases hq with rfl | rfl | rfl | rfl <;> omega
        have hxw_mod4 : xw % 4 = 0 := hmod4 _ _ _ hq2
        have hxwj_mod4 : (rbXBase m mj.1.1.1 mj.1.1.2 + mj.2) % 4 = 0 := hmod4 _ _ _ hq2j
        have hdg100 : dg % 100 = 0 := by simp only [dg, rbDBar_eq]; omega
        have hdgj100 : (rbDBar m mj.1.2) % 100 = 0 := by simp only [rbDBar_eq]; omega
        have hdj_ge : 100 ≤ rbDBar m mj.1.2 := by
          simp only [rbDBar_eq]; have := (rbPt_inr_bounds A hne j r).2.2.2.1
          simp only [hm_eq] at this; change mj.1.2 < m at this; omega
        rcases hcr with ⟨_, _, htim⟩ | ⟨_, _, htim⟩ | ⟨_, hxj, _⟩ | ⟨_, hxj, _⟩ |
          ⟨_, hxj, _⟩ | ⟨_, hxj, _⟩
        · simp only [hm_eq] at htim
          have hnat : d = rbDBar m mj.1.2 - 2 := by
            exact_mod_cast (by linarith [him_v, htim] :
              (d : ℝ) = ((rbDBar m mj.1.2 - 2 : ℕ) : ℝ))
          omega
        · simp only [hm_eq] at htim
          have hnat : d = rbDBar m mj.1.2 + 2 := by
            exact_mod_cast (by linarith [him_v, htim] :
              (d : ℝ) = ((rbDBar m mj.1.2 + 2 : ℕ) : ℝ))
          omega
        · simp only [hm_eq] at hxj; change xw = rbXBase m mj.1.1.1 mj.1.1.2 + mj.2 + 2 at hxj
          omega
        · simp only [hm_eq] at hxj; change xw = rbXBase m mj.1.1.1 mj.1.1.2 + mj.2 - 2 at hxj
          have : 100 ≤ rbXBase m mj.1.1.1 mj.1.1.2 + mj.2 := by simp only [rbXBase_eq]; omega
          omega
        · simp only [hm_eq] at hxj; change xw = rbXBase m mj.1.1.1 mj.1.1.2 + mj.2 + 1 at hxj
          omega
        · simp only [hm_eq] at hxj; change xw = rbXBase m mj.1.1.1 mj.1.1.2 + mj.2 - 1 at hxj
          have : 100 ≤ rbXBase m mj.1.1.1 mj.1.1.2 + mj.2 := by simp only [rbXBase_eq]; omega
          omega
    -- Also ports `0` (`-(dg - 2)`) and `2` (`-(dg + 2)`) cannot lie strictly in `(-dHi, -dLo)`!
    have hno0 : ¬ (dLo < dg - 2 ∧ dg - 2 < dHi) := by
      rintro ⟨h1, h2⟩
      apply hval.2.2.2.2.1 (Sum.inr (i, 0)) (by simp only [rbPt_inr, signCrossingPos_eq]; rfl)
      have h0im : (rbPt A (Sum.inr (i, 0))).im = -((dg - 2 : ℕ) : ℝ) := by
        simp only [rbPt_inr, signCrossingPos_eq]; rw [Nat.cast_sub (by omega)]; norm_num; ring
      rw [h0im]
      constructor
      · have : ((dg - 2 : ℕ) : ℝ) < (dHi : ℝ) := by exact_mod_cast h2
        linarith
      · have : (dLo : ℝ) < ((dg - 2 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
    have hno2 : ¬ (dLo < dg + 2 ∧ dg + 2 < dHi) := by
      rintro ⟨h1, h2⟩
      apply hval.2.2.2.2.1 (Sum.inr (i, 2)) (by simp only [rbPt_inr, signCrossingPos_eq]; rfl)
      have h2im : (rbPt A (Sum.inr (i, 2))).im = -((dg + 2 : ℕ) : ℝ) := by
        simp only [rbPt_inr, signCrossingPos_eq]; push_cast; ring
      rw [h2im]
      constructor
      · have : ((dg + 2 : ℕ) : ℝ) < (dHi : ℝ) := by exact_mod_cast h2
        linarith
      · have : (dLo : ℝ) < ((dg + 2 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
    have hne_span : ¬ (dLo = dg - 2 ∧ dHi = dg + 2) := fun ⟨h1, h2⟩ ↦
      hval.2.2.2.2.2.1 i ⟨rfl, h1, h2⟩
    have hdisj_d : dHi ≤ dg - 2 ∨ dg + 2 ≤ dLo := by
      have hsep := open_interval_disjoint_of_no_interior
        (a₁ := (dLo : ℝ)) (b₁ := (dHi : ℝ))
        (a₂ := ((dg - 2 : ℕ) : ℝ)) (b₂ := ((dg + 2 : ℕ) : ℝ))
        (by exact_mod_cast hval.2.1) (by exact_mod_cast (by omega : dg - 2 < dg + 2))
        (fun ⟨h1, h2⟩ ↦ hne_span ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
        (fun ⟨h1, h2⟩ ↦ hno0 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
        (fun ⟨h1, h2⟩ ↦ hno2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
        (fun ⟨h1, h2⟩ ↦ hno_in_cr hptLo ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
        (fun ⟨h1, h2⟩ ↦ hno_in_cr hptHi ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
      exact hsep.imp (fun h ↦ by exact_mod_cast h) (fun h ↦ by exact_mod_cast h)
    rcases hdisj_d with h | h
    · have : (dHi : ℝ) ≤ (dg : ℝ) - 2 := by
        have h' : (dHi : ℝ) ≤ ((dg - 2 : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_sub (by omega)] at h'; norm_num at h'; linarith
      linarith [hbox.2.2.2]
    · have : (dg : ℝ) + 2 ≤ (dLo : ℝ) := by
        have h' : ((dg + 2 : ℕ) : ℝ) ≤ (dLo : ℝ) := by exact_mod_cast h
        push_cast at h'; linarith
      linarith [hbox.2.2.1]
private theorem rbEdgeDir_ht_vert (A : UnweightedGraph)
    (c f x₁ x₂ d : ℕ) (hcf : (c, f) ∈ rbActiveChimneys A) (hx_lt : x₁ < x₂)
    (hspec :
      (d = rbDBar (edgeListRaw A).length f + 20 ∧ rbXStart (edgeListRaw A).length c ≤ x₁ ∧
        (∀ f' ∈ rbLegChimneys (edgeListRaw A) c (c % (edgeListRaw A).length), f' < f →
          rbXBase (edgeListRaw A).length c f' + 64 ≤ x₁) ∧
        x₂ = rbXBase (edgeListRaw A).length c f + 16) ∨
      (d = rbDBar (edgeListRaw A).length f - 20 ∧
        x₁ = rbXBase (edgeListRaw A).length c f + 48 ∧
        x₂ = rbXBase (edgeListRaw A).length c f + 64))
    (x dLo dHi : ℕ) (hval : IsValidVert A x dLo dHi) :
    Disjoint ((_root_.Path.segment (⟨(x₁ : ℝ), -(d : ℝ)⟩ : ℂ) (⟨(x₂ : ℝ), -(d : ℝ)⟩ : ℂ)) ''
                Ioo (0 : unitInterval) 1)
             ((_root_.Path.segment (⟨(x : ℝ), -(dHi : ℝ)⟩ : ℂ) (⟨(x : ℝ), -(dLo : ℝ)⟩ : ℂ)) ''
                Ioo (0 : unitInterval) 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t₁, ⟨ht10, ht11⟩, rfl⟩ ⟨t₂, ⟨ht20, ht21⟩, heq⟩
  have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
  rw [segment_re, segment_re] at hre; rw [segment_im, segment_im] at him
  dsimp only at hre him
  have ht10' : (0 : ℝ) < (t₁ : ℝ) := ht10; have ht11' : (t₁ : ℝ) < 1 := ht11
  have ht20' : (0 : ℝ) < (t₂ : ℝ) := ht20; have ht21' : (t₂ : ℝ) < 1 := ht21
  have hx_r : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast hx_lt
  have hd_r : (dLo : ℝ) < (dHi : ℝ) := by exact_mod_cast hval.2.1
  have hx1 : x₁ < x := by exact_mod_cast (by nlinarith : (x₁ : ℝ) < (x : ℝ))
  have hx2 : x < x₂ := by exact_mod_cast (by nlinarith : (x : ℝ) < (x₂ : ℝ))
  have hd1 : dLo < d := by exact_mod_cast (by nlinarith : (dLo : ℝ) < (d : ℝ))
  have hd2 : d < dHi := by exact_mod_cast (by nlinarith : (d : ℝ) < (dHi : ℝ))
  have hcl := hval.2.2.2.2.2.2.2 c f x₁ x₂ hcf ⟨hx1, hx2⟩
  rcases hspec with ⟨rfl, hx_s, hx_p, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hcl.1 ⟨hx_p, hx_s, rfl⟩ ⟨hd1, hd2⟩
  · exact hcl.2 ⟨rfl, rfl⟩ ⟨hd1, hd2⟩

private theorem rbEdgeDir_hb_vert (A : UnweightedGraph)
    (g x₁ x₂ : ℕ) (hvalH : IsValidHorizBar A g x₁ x₂)
    (x dLo dHi : ℕ) (hvalV : IsValidVert A x dLo dHi) :
    Disjoint ((_root_.Path.segment (⟨(x₁ : ℝ), -(rbDBar (edgeListRaw A).length g : ℝ)⟩ : ℂ)
                (⟨(x₂ : ℝ), -(rbDBar (edgeListRaw A).length g : ℝ)⟩ : ℂ)) ''
                Ioo (0 : unitInterval) 1)
             ((_root_.Path.segment (⟨(x : ℝ), -(dHi : ℝ)⟩ : ℂ)
                (⟨(x : ℝ), -(dLo : ℝ)⟩ : ℂ)) '' Ioo (0 : unitInterval) 1) := by
  set m := (edgeListRaw A).length
  rw [Set.disjoint_left]
  rintro _ ⟨t₁, ⟨ht10, ht11⟩, rfl⟩ ⟨t₂, ⟨ht20, ht21⟩, heq⟩
  have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
  rw [segment_re, segment_re] at hre; rw [segment_im, segment_im] at him
  dsimp only at hre him
  have ht10' : (0 : ℝ) < (t₁ : ℝ) := ht10; have ht11' : (t₁ : ℝ) < 1 := ht11
  have ht20' : (0 : ℝ) < (t₂ : ℝ) := ht20; have ht21' : (t₂ : ℝ) < 1 := ht21
  have hx_r : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast hvalH.2.2.1
  have hd_r : (dLo : ℝ) < (dHi : ℝ) := by exact_mod_cast hvalV.2.1
  exact hvalV.2.2.2.2.2.2.1 g x₁ x₂ hvalH
    (by exact_mod_cast (by nlinarith : (dLo : ℝ) < (rbDBar m g : ℝ)))
    (by exact_mod_cast (by nlinarith : (rbDBar m g : ℝ) < (dHi : ℝ)))
    ⟨by exact_mod_cast (by nlinarith : (x₁ : ℝ) < (x : ℝ)),
     by exact_mod_cast (by nlinarith : (x : ℝ) < (x₂ : ℝ))⟩

private theorem rbEdgeDir_fan_fan (m u₁ c₁ u₂ c₂ : ℕ)
    (hlo₁ : 2 * m * u₁ ≤ c₁) (hhi₁ : c₁ < 2 * m * (u₁ + 1))
    (hlo₂ : 2 * m * u₂ ≤ c₂) (hhi₂ : c₂ < 2 * m * (u₂ + 1))
    (hne_e : s((⟨(((2 * m * u₁ + m) * rbWidth m : ℕ) : ℝ), -(rbDBot m : ℝ)⟩ : ℂ),
        (⟨((rbXStart m c₁ : ℕ) : ℝ), -(rbDTrack m : ℝ)⟩ : ℂ)) ≠
      s((⟨(((2 * m * u₂ + m) * rbWidth m : ℕ) : ℝ), -(rbDBot m : ℝ)⟩ : ℂ),
        (⟨((rbXStart m c₂ : ℕ) : ℝ), -(rbDTrack m : ℝ)⟩ : ℂ))) :
    Disjoint ((_root_.Path.segment
        (⟨(((2 * m * u₁ + m) * rbWidth m : ℕ) : ℝ), -(rbDBot m : ℝ)⟩ : ℂ)
        (⟨((rbXStart m c₁ : ℕ) : ℝ), -(rbDTrack m : ℝ)⟩ : ℂ)) '' Ioo (0 : unitInterval) 1)
      ((_root_.Path.segment
        (⟨(((2 * m * u₂ + m) * rbWidth m : ℕ) : ℝ), -(rbDBot m : ℝ)⟩ : ℂ)
        (⟨((rbXStart m c₂ : ℕ) : ℝ), -(rbDTrack m : ℝ)⟩ : ℂ)) '' Ioo (0 : unitInterval) 1) := by
  have hm_pos : 0 < m := by
    by_contra h; push Not at h
    have hm0 : m = 0 := by omega
    subst hm0; simp at hhi₁
  by_cases hu : u₁ = u₂
  · subst hu
    have hc_ne : c₁ ≠ c₂ := fun h ↦ by subst h; exact hne_e rfl
    have hx_ne : rbXStart m c₁ ≠ rbXStart m c₂ := by
      intro h; apply hc_ne
      have h1 := rbStrip_div (m := m) (c := c₁) (off := 10) (by simp only [rbWidth_eq]; omega)
      have h2 := rbStrip_div (m := m) (c := c₂) (off := 10) (by simp only [rbWidth_eq]; omega)
      simp only [rbXStart_eq] at h; rw [← h1, ← h2, h]
    refine segment_disjoint_of_same_apex rfl ?_ ?_
    · intro h; dsimp only at h
      have : rbDBot m = rbDTrack m := by
        exact_mod_cast (by linarith : (rbDBot m : ℝ) = (rbDTrack m : ℝ))
      unfold rbDBot rbDTrack at this; omega
    · intro h; dsimp only at h; exact hx_ne (by exact_mod_cast h)
  · rw [Set.disjoint_left]
    rintro _ ⟨t₁, ⟨ht10, ht11⟩, rfl⟩ ⟨t₂, ⟨ht20, ht21⟩, heq⟩
    have hre := congrArg Complex.re heq
    rw [segment_re, segment_re] at hre; dsimp only at hre
    have ht10' : (0 : ℝ) < (t₁ : ℝ) := ht10; have ht11' : (t₁ : ℝ) < 1 := ht11
    have ht20' : (0 : ℝ) < (t₂ : ℝ) := ht20; have ht21' : (t₂ : ℝ) < 1 := ht21
    have hband : ∀ u c, 2 * m * u ≤ c → c < 2 * m * (u + 1) →
        2 * m * u * rbWidth m ≤ (2 * m * u + m) * rbWidth m ∧
        (2 * m * u + m) * rbWidth m < 2 * m * (u + 1) * rbWidth m ∧
        2 * m * u * rbWidth m ≤ rbXStart m c ∧
        rbXStart m c < 2 * m * (u + 1) * rbWidth m := by
      intro u c hlo hhi
      have h1 : 2 * m * u * rbWidth m ≤ c * rbWidth m := Nat.mul_le_mul_right _ hlo
      have h2 : (c + 1) * rbWidth m ≤ 2 * m * (u + 1) * rbWidth m :=
        Nat.mul_le_mul_right _ hhi
      have h3 : (2 * m * u + m) * rbWidth m < (2 * m * (u + 1)) * rbWidth m :=
        Nat.mul_lt_mul_of_pos_right (by rw [Nat.mul_add]; omega) (by simp only [rbWidth_eq]; omega)
      have h4 : 2 * m * u * rbWidth m ≤ (2 * m * u + m) * rbWidth m :=
        Nat.mul_le_mul_right _ (by omega)
      have hW_c : (c + 1) * rbWidth m = c * rbWidth m + rbWidth m := by ring
      have hW_10 : 10 < rbWidth m := by simp only [rbWidth_eq]; omega
      refine ⟨h4, h3, ?_, ?_⟩
      · simp only [rbXStart_eq]; omega
      · simp only [rbXStart_eq]; omega
    have hb1 := hband u₁ c₁ hlo₁ hhi₁
    have hb2 := hband u₂ c₂ hlo₂ hhi₂
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hsep : 2 * m * (u₁ + 1) * rbWidth m ≤ 2 * m * u₂ * rbWidth m :=
        Nat.mul_le_mul_right _ (by nlinarith)
      have h1a : (((2 * m * u₁ + m) * rbWidth m : ℕ) : ℝ) <
          ((2 * m * (u₁ + 1) * rbWidth m : ℕ) : ℝ) := by exact_mod_cast hb1.2.1
      have h1b : (rbXStart m c₁ : ℝ) < ((2 * m * (u₁ + 1) * rbWidth m : ℕ) : ℝ) := by
        exact_mod_cast hb1.2.2.2
      have h2a : ((2 * m * (u₁ + 1) * rbWidth m : ℕ) : ℝ) ≤
          (((2 * m * u₂ + m) * rbWidth m : ℕ) : ℝ) := by exact_mod_cast le_trans hsep hb2.1
      have h2b : ((2 * m * (u₁ + 1) * rbWidth m : ℕ) : ℝ) ≤ (rbXStart m c₂ : ℝ) := by
        exact_mod_cast le_trans hsep hb2.2.2.1
      nlinarith
    · have hsep : 2 * m * (u₂ + 1) * rbWidth m ≤ 2 * m * u₁ * rbWidth m :=
        Nat.mul_le_mul_right _ (by nlinarith)
      have h2a : (((2 * m * u₂ + m) * rbWidth m : ℕ) : ℝ) <
          ((2 * m * (u₂ + 1) * rbWidth m : ℕ) : ℝ) := by exact_mod_cast hb2.2.1
      have h2b : (rbXStart m c₂ : ℝ) < ((2 * m * (u₂ + 1) * rbWidth m : ℕ) : ℝ) := by
        exact_mod_cast hb2.2.2.2
      have h1a : ((2 * m * (u₂ + 1) * rbWidth m : ℕ) : ℝ) ≤
          (((2 * m * u₁ + m) * rbWidth m : ℕ) : ℝ) := by exact_mod_cast le_trans hsep hb1.1
      have h1b : ((2 * m * (u₂ + 1) * rbWidth m : ℕ) : ℝ) ≤ (rbXStart m c₁ : ℝ) := by
        exact_mod_cast le_trans hsep hb1.2.2.1
      nlinarith

private theorem rbEdgeDir_topSlant_topSlant (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false)
    (c₁ f₁ c₂ f₂ : ℕ) (hcf₁ : (c₁, f₁) ∈ rbActiveChimneys A) (hcf₂ : (c₂, f₂) ∈ rbActiveChimneys A)
    (k₁ k₂ : Fin 4)
    (hne_e : s((match k₁ with
          | 0 => (⟨((rbXBase (edgeListRaw A).length c₁ f₁ : ℕ) : ℝ), -96⟩ : ℂ)
          | 1 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 16 : ℕ) : ℝ), -96⟩
          | 2 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 40 : ℕ) : ℝ), 0⟩
          | 3 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 40 : ℕ) : ℝ), 0⟩),
        (match k₁ with
          | 0 => (⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 8 : ℕ) : ℝ), 0⟩ : ℂ)
          | 1 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 8 : ℕ) : ℝ), 0⟩
          | 2 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 32 : ℕ) : ℝ), -96⟩
          | 3 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 48 : ℕ) : ℝ), -96⟩)) ≠
      s((match k₂ with
          | 0 => (⟨((rbXBase (edgeListRaw A).length c₂ f₂ : ℕ) : ℝ), -96⟩ : ℂ)
          | 1 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 16 : ℕ) : ℝ), -96⟩
          | 2 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 40 : ℕ) : ℝ), 0⟩
          | 3 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 40 : ℕ) : ℝ), 0⟩),
        (match k₂ with
          | 0 => (⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 8 : ℕ) : ℝ), 0⟩ : ℂ)
          | 1 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 8 : ℕ) : ℝ), 0⟩
          | 2 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 32 : ℕ) : ℝ), -96⟩
          | 3 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 48 : ℕ) : ℝ), -96⟩))) :
    Disjoint ((_root_.Path.segment
        (match (generalizing := false) k₁ with
          | 0 => (⟨((rbXBase (edgeListRaw A).length c₁ f₁ : ℕ) : ℝ), -96⟩ : ℂ)
          | 1 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 16 : ℕ) : ℝ), -96⟩
          | 2 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 40 : ℕ) : ℝ), 0⟩
          | 3 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 40 : ℕ) : ℝ), 0⟩)
        (match (generalizing := false) k₁ with
          | 0 => (⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 8 : ℕ) : ℝ), 0⟩ : ℂ)
          | 1 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 8 : ℕ) : ℝ), 0⟩
          | 2 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 32 : ℕ) : ℝ), -96⟩
          | 3 => ⟨((rbXBase (edgeListRaw A).length c₁ f₁ + 48 : ℕ) : ℝ), -96⟩)) ''
        Ioo (0 : unitInterval) 1)
      ((_root_.Path.segment
        (match (generalizing := false) k₂ with
          | 0 => (⟨((rbXBase (edgeListRaw A).length c₂ f₂ : ℕ) : ℝ), -96⟩ : ℂ)
          | 1 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 16 : ℕ) : ℝ), -96⟩
          | 2 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 40 : ℕ) : ℝ), 0⟩
          | 3 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 40 : ℕ) : ℝ), 0⟩)
        (match (generalizing := false) k₂ with
          | 0 => (⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 8 : ℕ) : ℝ), 0⟩ : ℂ)
          | 1 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 8 : ℕ) : ℝ), 0⟩
          | 2 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 32 : ℕ) : ℝ), -96⟩
          | 3 => ⟨((rbXBase (edgeListRaw A).length c₂ f₂ + 48 : ℕ) : ℝ), -96⟩)) ''
        Ioo (0 : unitInterval) 1) := by
  set E := edgeListRaw A; set m := E.length
  have hm_pos : 0 < m := by cases h : E with | nil => simp [E, h] at hne | cons _ _ => simp [m, h]
  rw [Set.disjoint_left]; intro z hz1' hz2'
  have hb1 := rbEdgeDir_topSlant_re_bound m c₁ f₁ k₁ hz1'
  have hb2 := rbEdgeDir_topSlant_re_bound m c₂ f₂ k₂ hz2'
  obtain ⟨_, _, hf1_m⟩ := (mem_rbActiveChimneys_iff A (c₁, f₁)).mp hcf₁
  obtain ⟨_, _, hf2_m⟩ := (mem_rbActiveChimneys_iff A (c₂, f₂)).mp hcf₂
  have hf1_lt : f₁ < m := lt_trans ((mem_rbLegChimneys_iff E c₁ (c₁ % m) f₁).mp hf1_m).1
    (Nat.mod_lt c₁ hm_pos)
  have hf2_lt : f₂ < m := lt_trans ((mem_rbLegChimneys_iff E c₂ (c₂ % m) f₂).mp hf2_m).1
    (Nat.mod_lt c₂ hm_pos)
  by_cases hcf_eq : c₁ = c₂ ∧ f₁ = f₂
  · obtain ⟨rfl, rfl⟩ := hcf_eq
    have hk_ne : k₁ ≠ k₂ := fun h ↦ by subst h; exact hne_e rfl
    fin_cases k₁ <;> fin_cases k₂
    all_goals first
      | exact (hk_ne rfl).elim
      | (dsimp only at hb1 hb2; linarith)
  · have hsep : rbXBase m c₁ f₁ + 48 ≤ rbXBase m c₂ f₂ ∨
        rbXBase m c₂ f₂ + 48 ≤ rbXBase m c₁ f₁ := by
      by_cases hc_eq : c₁ = c₂
      · subst hc_eq; have hf_ne : f₁ ≠ f₂ := fun h ↦ hcf_eq ⟨rfl, h⟩
        simp only [rbXBase_eq]; omega
      · rcases lt_or_gt_of_ne hc_eq with hlt | hgt
        · left
          have hW : (c₁ + 1) * rbWidth m ≤ c₂ * rbWidth m := Nat.mul_le_mul_right _ hlt
          have hW_add : (c₁ + 1) * rbWidth m = c₁ * rbWidth m + rbWidth m := by ring
          have hW_f : 100 * (f₁ + 1) + 48 < rbWidth m := by simp only [rbWidth_eq]; omega
          simp only [rbXBase_eq]; omega
        · right
          have hW : (c₂ + 1) * rbWidth m ≤ c₁ * rbWidth m := Nat.mul_le_mul_right _ hgt
          have hW_add : (c₂ + 1) * rbWidth m = c₂ * rbWidth m + rbWidth m := by ring
          have hW_f : 100 * (f₂ + 1) + 48 < rbWidth m := by simp only [rbWidth_eq]; omega
          simp only [rbXBase_eq]; omega
    have hb1' : (rbXBase m c₁ f₁ : ℝ) < z.re ∧ z.re < (rbXBase m c₁ f₁ : ℝ) + 48 := by
      fin_cases k₁ <;> (dsimp only at hb1; constructor <;> linarith)
    have hb2' : (rbXBase m c₂ f₂ : ℝ) < z.re ∧ z.re < (rbXBase m c₂ f₂ : ℝ) + 48 := by
      fin_cases k₂ <;> (dsimp only at hb2; constructor <;> linarith)
    rcases hsep with h | h
    · have : (rbXBase m c₁ f₁ : ℝ) + 48 ≤ (rbXBase m c₂ f₂ : ℝ) := by exact_mod_cast h
      linarith [hb1'.2, hb2'.1]
    · have : (rbXBase m c₂ f₂ : ℝ) + 48 ≤ (rbXBase m c₁ f₁ : ℝ) := by exact_mod_cast h
      linarith [hb2'.2, hb1'.1]

private theorem rbEdgeDir_cr_cr (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (i₁ : Fin (rbCrossingsFin A).length) (p₁ q₁ : Fin 6) (hsg₁ : signCrossingGadget.Adj p₁ q₁)
    (i₂ : Fin (rbCrossingsFin A).length) (p₂ q₂ : Fin 6) (hsg₂ : signCrossingGadget.Adj p₂ q₂)
    (hne_e : s(rbPt A (Sum.inr (i₁, p₁)), rbPt A (Sum.inr (i₁, q₁))) ≠
      s(rbPt A (Sum.inr (i₂, p₂)), rbPt A (Sum.inr (i₂, q₂)))) :
    Disjoint ((_root_.Path.segment (rbPt A (Sum.inr (i₁, p₁))) (rbPt A (Sum.inr (i₁, q₁)))) ''
        Ioo (0 : unitInterval) 1)
      ((_root_.Path.segment (rbPt A (Sum.inr (i₂, p₂))) (rbPt A (Sum.inr (i₂, q₂)))) ''
        Ioo (0 : unitInterval) 1) := by
  by_cases hij : i₁ = i₂
  · subst hij
    have hne_pq : s(p₁, q₁) ≠ s(p₂, q₂) := by
      intro h; apply hne_e
      have := congrArg (Sym2.map (fun r ↦ rbPt A (Sum.inr (i₁, r)))) h
      simpa using this
    exact signCrossingPos_disjoint _ _ hsg₁ hsg₂ hne_pq
  · rw [Set.disjoint_left]
    rintro _ ⟨t₁, ⟨ht10, ht11⟩, rfl⟩ ⟨t₂, ⟨ht20, ht21⟩, heq⟩
    have hb1 := rbPt_inr_seg_mem_openBox A i₁ hsg₁ ⟨ht10, ht11⟩
    have hb2 := rbPt_inr_seg_mem_openBox A i₂ hsg₂ ⟨ht20, ht21⟩
    dsimp only at hb1 hb2
    rw [heq] at hb2
    rcases rbCrMeta_box_sep A hne hij with (h | h) | (h | h)
    · have h' := (Nat.cast_le (α := ℝ)).mpr h; rw [Nat.cast_add, Nat.cast_ofNat] at h'
      linarith [hb1.1, hb1.2.1, hb2.1, hb2.2.1]
    · have h' := (Nat.cast_le (α := ℝ)).mpr h; rw [Nat.cast_add, Nat.cast_ofNat] at h'
      linarith [hb1.1, hb1.2.1, hb2.1, hb2.2.1]
    · have h' := (Nat.cast_le (α := ℝ)).mpr h; rw [Nat.cast_add, Nat.cast_ofNat] at h'
      linarith [hb1.2.2.1, hb1.2.2.2, hb2.2.2.1, hb2.2.2.2]
    · have h' := (Nat.cast_le (α := ℝ)).mpr h; rw [Nat.cast_add, Nat.cast_ofNat] at h'
      linarith [hb1.2.2.1, hb1.2.2.2, hb2.2.2.1, hb2.2.2.2]

private theorem rbEdgeDir_cr_ht (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (i : Fin (rbCrossingsFin A).length) (p q : Fin 6) (hsg : signCrossingGadget.Adj p q)
    (c f x₁ x₂ d : ℕ)
    (hspec :
      (d = rbDBar (edgeListRaw A).length f + 20 ∧ rbXStart (edgeListRaw A).length c ≤ x₁ ∧
        (∀ f' ∈ rbLegChimneys (edgeListRaw A) c (c % (edgeListRaw A).length), f' < f →
          rbXBase (edgeListRaw A).length c f' + 64 ≤ x₁) ∧
        x₂ = rbXBase (edgeListRaw A).length c f + 16) ∨
      (d = rbDBar (edgeListRaw A).length f - 20 ∧
        x₁ = rbXBase (edgeListRaw A).length c f + 48 ∧
        x₂ = rbXBase (edgeListRaw A).length c f + 64)) :
    Disjoint ((_root_.Path.segment (rbPt A (Sum.inr (i, p))) (rbPt A (Sum.inr (i, q)))) ''
        Ioo (0 : unitInterval) 1)
      ((_root_.Path.segment (⟨(x₁ : ℝ), -(d : ℝ)⟩ : ℂ) (⟨(x₂ : ℝ), -(d : ℝ)⟩ : ℂ)) ''
        Ioo (0 : unitInterval) 1) := by
  set m := (edgeListRaw A).length
  have hm_eq : (edgeListRaw A).length = m := rfl
  rw [Set.disjoint_left]
  rintro _ ⟨t₁, ⟨ht10, ht11⟩, rfl⟩ ⟨t₂, ⟨ht20, ht21⟩, heq⟩
  have hb1 := rbPt_inr_seg_mem_openBox A i hsg ⟨ht10, ht11⟩
  dsimp only at hb1; simp only [hm_eq] at hb1
  have him := congrArg Complex.im heq
  rw [segment_im] at him; dsimp only at him
  have him_eq : ((_root_.Path.segment (rbPt A (Sum.inr (i, p)))
      (rbPt A (Sum.inr (i, q)))) t₁).im = -(d : ℝ) := by linarith
  set dg := rbDBar m ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.2
  have hdg_ge : 100 ≤ dg := by
    simp only [dg, rbDBar_eq]
    have := (rbPt_inr_bounds A hne i p).2.2.2.1; simp only [hm_eq] at this; omega
  have hd1 : dg - 2 < d := by
    have : ((dg - 2 : ℕ) : ℝ) < (d : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num; linarith [hb1.2.2.2]
    exact_mod_cast this
  have hd2 : d < dg + 2 := by
    have : (d : ℝ) < ((dg + 2 : ℕ) : ℝ) := by push_cast; linarith [hb1.2.2.1]
    exact_mod_cast this
  rcases hspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [dg, rbDBar_eq] at hd1 hd2 <;> omega

/-- Any two distinct unoriented `RBEdgeDir A` segments have disjoint open interiors. -/
theorem rbEdgeDir_disjoint (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {z₁ z₂ w₁ w₂ : ℂ}
    (hz1 : z₁ ∈ Set.range (rbPt A)) (hz2 : z₂ ∈ Set.range (rbPt A))
    (hw1 : w₁ ∈ Set.range (rbPt A)) (hw2 : w₂ ∈ Set.range (rbPt A))
    (h1 : RBEdgeDir A z₁ z₂) (h2 : RBEdgeDir A w₁ w₂)
    (hne_e : s(z₁, z₂) ≠ s(w₁, w₂)) :
    Disjoint ((_root_.Path.segment z₁ z₂) '' Ioo (0 : unitInterval) 1)
             ((_root_.Path.segment w₁ w₂) '' Ioo (0 : unitInterval) 1) := by
  set E := edgeListRaw A
  set m := E.length
  have hE_eq : edgeListRaw A = E := rfl
  have hm_eq : E.length = m := rfl
  have hTrack0 : (0 : ℝ) < (rbDTrack m : ℝ) := by
    exact_mod_cast (by simp only [rbDTrack_eq]; omega : 0 < rbDTrack m)
  have hTrack96 : (96 : ℝ) < (rbDTrack m : ℝ) := by
    exact_mod_cast (by simp only [rbDTrack_eq]; omega : 96 < rbDTrack m)
  cases h1 with
  | fan u₁ c₁ _ hlo₁ hhi₁ =>
    cases h2 with
    | fan u₂ c₂ _ hlo₂ hhi₂ => exact rbEdgeDir_fan_fan m u₁ c₁ u₂ c₂ hlo₁ hhi₁ hlo₂ hhi₂ hne_e
    | boundary _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_fan m _ _ hz1', rbEdgeDir_im_boundary m _ _ hz2']
    | topSlant _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_fan m _ _ hz1', rbEdgeDir_im_topSlant m _ _ _ hz2']
    | crossInt _ _ _ hsg =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_fan m _ _ hz1', rbEdgeDir_im_crossInt A hne hsg hz2']
    | horizTurn _ _ _ _ _ hcf _ hspec =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_fan m _ _ hz1', rbEdgeDir_im_horizTurn A hne hcf hspec hz2']
    | horizBar _ _ _ hval =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_fan m _ _ hz1', rbEdgeDir_im_horizBar A hval hz2']
    | vert _ _ _ hval =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_fan m _ _ hz1', rbEdgeDir_im_vert A hval hz2']
  | boundary c₁ f₁ hcf₁ =>
    cases h2 with
    | boundary c₂ f₂ hcf₂ =>
      exact rbEdgeDir_same_horiz A hne
        (by exact_mod_cast (by omega : rbXBase m c₁ f₁ + 8 < rbXBase m c₁ f₁ + 40))
        (by exact_mod_cast (by omega : rbXBase m c₂ f₂ + 8 < rbXBase m c₂ f₂ + 40))
        (.boundary c₁ f₁ hcf₁) (.boundary c₂ f₂ hcf₂) hz1 hz2 hw1 hw2 hne_e
    | fan _ _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_boundary m _ _ hz1', rbEdgeDir_im_fan m _ _ hz2']
    | topSlant _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_boundary m _ _ hz1', rbEdgeDir_im_topSlant m _ _ _ hz2']
    | crossInt _ _ _ hsg =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_boundary m _ _ hz1', rbEdgeDir_im_crossInt A hne hsg hz2']
    | horizTurn _ _ _ _ _ hcf _ hspec =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_boundary m _ _ hz1', rbEdgeDir_im_horizTurn A hne hcf hspec hz2']
    | horizBar _ _ _ hval =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_boundary m _ _ hz1', rbEdgeDir_im_horizBar A hval hz2']
    | vert _ _ _ hval =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_boundary m _ _ hz1', rbEdgeDir_im_vert A hval hz2']
  | topSlant c₁ f₁ hcf₁ k₁ =>
    cases h2 with
    | topSlant c₂ f₂ hcf₂ k₂ =>
      exact rbEdgeDir_topSlant_topSlant A hne c₁ f₁ c₂ f₂ hcf₁ hcf₂ k₁ k₂ hne_e
    | fan _ _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_topSlant m _ _ _ hz1', rbEdgeDir_im_fan m _ _ hz2']
    | boundary _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_topSlant m _ _ _ hz1', rbEdgeDir_im_boundary m _ _ hz2']
    | crossInt _ _ _ hsg =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_topSlant m _ _ _ hz1', rbEdgeDir_im_crossInt A hne hsg hz2']
    | horizTurn _ _ _ _ _ hcf _ hspec =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_topSlant m _ _ _ hz1', rbEdgeDir_im_horizTurn A hne hcf hspec hz2']
    | horizBar _ _ _ hval =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_topSlant m _ _ _ hz1', rbEdgeDir_im_horizBar A hval hz2']
    | vert _ _ _ hval =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_topSlant m _ _ _ hz1', rbEdgeDir_im_vert A hval hz2']
  | crossInt i₁ p₁ q₁ hsg₁ =>
    cases h2 with
    | fan _ _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_crossInt A hne hsg₁ hz1', rbEdgeDir_im_fan m _ _ hz2']
    | boundary _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_crossInt A hne hsg₁ hz1', rbEdgeDir_im_boundary m _ _ hz2']
    | topSlant _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_crossInt A hne hsg₁ hz1', rbEdgeDir_im_topSlant m _ _ _ hz2']
    | crossInt i₂ p₂ q₂ hsg₂ => exact rbEdgeDir_cr_cr A hne i₁ p₁ q₁ hsg₁ i₂ p₂ q₂ hsg₂ hne_e
    | horizTurn c f x₁ x₂ d _ _ hspec => exact rbEdgeDir_cr_ht A hne i₁ p₁ q₁ hsg₁ c f x₁ x₂ d hspec
    | horizBar g x₁ x₂ hval => exact rbEdgeDir_cr_hbar A hne i₁ p₁ q₁ hsg₁ g x₁ x₂ hval
    | vert x dLo dHi hval => exact rbEdgeDir_cr_vert A hne i₁ p₁ q₁ hsg₁ x dLo dHi hval hw1 hw2
  | horizTurn c₁ f₁ x₁ x₂ d₁ hcf₁ hx_lt₁ hspec₁ =>
    cases h2 with
    | fan _ _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_horizTurn A hne hcf₁ hspec₁ hz1', rbEdgeDir_im_fan m _ _ hz2']
    | boundary _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_horizTurn A hne hcf₁ hspec₁ hz1', rbEdgeDir_im_boundary m _ _ hz2']
    | topSlant _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_horizTurn A hne hcf₁ hspec₁ hz1', rbEdgeDir_im_topSlant m _ _ _ hz2']
    | crossInt i₂ p₂ q₂ hsg₂ =>
      exact (rbEdgeDir_cr_ht A hne i₂ p₂ q₂ hsg₂ c₁ f₁ x₁ x₂ d₁ hspec₁).symm
    | horizTurn c₂ f₂ x₃ x₄ d₂ hcf₂ hx_lt₂ hspec₂ =>
      by_cases hd : d₁ = d₂
      · subst hd
        exact rbEdgeDir_same_horiz A hne (by exact_mod_cast hx_lt₁) (by exact_mod_cast hx_lt₂)
          (.horizTurn c₁ f₁ x₁ x₂ d₁ hcf₁ hx_lt₁ hspec₁)
          (.horizTurn c₂ f₂ x₃ x₄ d₁ hcf₂ hx_lt₂ hspec₂) hz1 hz2 hw1 hw2 hne_e
      · rw [Set.disjoint_left]
        rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
        have him := congrArg Complex.im heq
        rw [segment_im, segment_im] at him; dsimp only at him
        exact hd (by exact_mod_cast (by linarith : (d₁ : ℝ) = (d₂ : ℝ)))
    | horizBar g x₃ x₄ hval =>
      rw [Set.disjoint_left]
      rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
      have him := congrArg Complex.im heq
      rw [segment_im, segment_im] at him; dsimp only at him
      have hd_eq : d₁ = rbDBar m g := by
        exact_mod_cast (by linarith : (d₁ : ℝ) = (rbDBar m g : ℝ))
      have hf₁ : f₁ < m := lt_trans
        ((mem_rbLegChimneys_iff E c₁ (c₁ % m) f₁).mp
          ((mem_rbActiveChimneys_iff A (c₁, f₁)).mp hcf₁).2.2).1
        (Nat.mod_lt c₁ (by have := hval.1; simp only [hE_eq, hm_eq] at this; omega))
      simp only [hE_eq, hm_eq] at hspec₁
      rcases hspec₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [rbDBar_eq] at hd_eq <;> omega
    | vert x dLo dHi hval =>
      exact rbEdgeDir_ht_vert A c₁ f₁ x₁ x₂ d₁ hcf₁ hx_lt₁ hspec₁ x dLo dHi hval
  | horizBar g₁ x₁ x₂ hval₁ =>
    cases h2 with
    | fan _ _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_horizBar A hval₁ hz1', rbEdgeDir_im_fan m _ _ hz2']
    | boundary _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_horizBar A hval₁ hz1', rbEdgeDir_im_boundary m _ _ hz2']
    | topSlant _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_horizBar A hval₁ hz1', rbEdgeDir_im_topSlant m _ _ _ hz2']
    | crossInt i₂ p₂ q₂ hsg₂ =>
      exact (rbEdgeDir_cr_hbar A hne i₂ p₂ q₂ hsg₂ g₁ x₁ x₂ hval₁).symm
    | horizTurn c₂ f₂ x₃ x₄ d₂ hcf₂ hx_lt₂ hspec₂ =>
      rw [Set.disjoint_left]
      rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
      have him := congrArg Complex.im heq
      rw [segment_im, segment_im] at him; dsimp only at him
      have hd_eq : d₂ = rbDBar m g₁ := by
        exact_mod_cast (by linarith : (d₂ : ℝ) = (rbDBar m g₁ : ℝ))
      have hf₂ : f₂ < m := lt_trans
        ((mem_rbLegChimneys_iff E c₂ (c₂ % m) f₂).mp
          ((mem_rbActiveChimneys_iff A (c₂, f₂)).mp hcf₂).2.2).1
        (Nat.mod_lt c₂ (by have := hval₁.1; simp only [hE_eq, hm_eq] at this; omega))
      simp only [hE_eq, hm_eq] at hspec₂
      rcases hspec₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [rbDBar_eq] at hd_eq <;> omega
    | horizBar g₂ x₃ x₄ hval₂ =>
      by_cases hg : g₁ = g₂
      · subst hg
        exact rbEdgeDir_same_horiz A hne
          (by exact_mod_cast hval₁.2.2.1) (by exact_mod_cast hval₂.2.2.1)
          (.horizBar g₁ x₁ x₂ hval₁) (.horizBar g₁ x₃ x₄ hval₂) hz1 hz2 hw1 hw2 hne_e
      · rw [Set.disjoint_left]
        rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
        have him := congrArg Complex.im heq
        rw [segment_im, segment_im] at him; dsimp only at him
        have : rbDBar m g₁ = rbDBar m g₂ := by
          exact_mod_cast (by linarith : (rbDBar m g₁ : ℝ) = (rbDBar m g₂ : ℝ))
        simp only [rbDBar_eq] at this; have h1 := hval₁.1; have h2 := hval₂.1
        simp only [hE_eq, hm_eq] at h1 h2; omega
    | vert x dLo dHi hval => exact rbEdgeDir_hb_vert A g₁ x₁ x₂ hval₁ x dLo dHi hval
  | vert x₁ dLo₁ dHi₁ hval₁ =>
    cases h2 with
    | fan _ _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_vert A hval₁ hz1', rbEdgeDir_im_fan m _ _ hz2']
    | boundary _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_vert A hval₁ hz1', rbEdgeDir_im_boundary m _ _ hz2']
    | topSlant _ _ _ _ =>
      rw [Set.disjoint_left]; intro z hz1' hz2'
      linarith [rbEdgeDir_im_vert A hval₁ hz1', rbEdgeDir_im_topSlant m _ _ _ hz2']
    | crossInt i₂ p₂ q₂ hsg₂ =>
      exact (rbEdgeDir_cr_vert A hne i₂ p₂ q₂ hsg₂ x₁ dLo₁ dHi₁ hval₁ hz1 hz2).symm
    | horizTurn c₂ f₂ x₃ x₄ d₂ hcf₂ hx_lt₂ hspec₂ =>
      exact (rbEdgeDir_ht_vert A c₂ f₂ x₃ x₄ d₂ hcf₂ hx_lt₂ hspec₂ x₁ dLo₁ dHi₁ hval₁).symm
    | horizBar g₂ x₃ x₄ hval₂ =>
      exact (rbEdgeDir_hb_vert A g₂ x₃ x₄ hval₂ x₁ dLo₁ dHi₁ hval₁).symm
    | vert x₂ dLo₂ dHi₂ hval₂ =>
      by_cases hx : x₁ = x₂
      · subst hx
        have hlt1 : -(dHi₁ : ℝ) < -(dLo₁ : ℝ) := by
          have : (dLo₁ : ℝ) < (dHi₁ : ℝ) := by exact_mod_cast hval₁.2.1
          linarith
        have hlt2 : -(dHi₂ : ℝ) < -(dLo₂ : ℝ) := by
          have : (dLo₂ : ℝ) < (dHi₂ : ℝ) := by exact_mod_cast hval₂.2.1
          linarith
        exact rbEdgeDir_same_vert A hne hlt1 hlt2
          (.vert x₁ dLo₁ dHi₁ hval₁) (.vert x₁ dLo₂ dHi₂ hval₂)
          hz1 hz2 hw1 hw2 hne_e
      · rw [Set.disjoint_left]
        rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
        have hre := congrArg Complex.re heq
        rw [segment_re, segment_re] at hre; dsimp only at hre
        exact hx (by exact_mod_cast (by linarith : (x₁ : ℝ) = (x₂ : ℝ)))

/-! ### 3. Planar Drawing Witness and Cyclic Boundary Adjacency -/

/-- The reduct graph `rbReductGraph A` admits a straight-line planar drawing with vertex positions
`Subtype.val : Set.range (rbPt A) → ℂ`. -/
theorem rbReductGraph_isPlanarDrawing (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false) :
    (rbReductGraph A).IsPlanarDrawing
      (Subtype.val : Set.range (rbPt A) → ℂ)
      (fun {w₁ w₂} _ ↦ _root_.Path.segment w₁.1 w₂.1) := by
  refine (SimpleGraph.isPlanarDrawing_iff).mpr ⟨Subtype.val_injective,
    fun {w₁ w₂} h ↦ segment_injective (fun heq ↦ h.1 (Subtype.ext heq)),
    fun {w₁ w₂} _ ↦ segment_range_symm w₁.1 w₂.1, ?_, ?_⟩
  · intro w₁ w₂ h w
    obtain ⟨hw_ne, u, v, hadj, hu, hv⟩ := h
    obtain ⟨w₀, hw₀⟩ := w.2
    have hpt_ne : rbPt A u ≠ rbPt A v :=
      fun heq ↦ hw_ne (Subtype.ext (hu.symm.trans (heq.trans hv)))
    rw [← hu, ← hv, ← hw₀]
    rcases rbReductGraph_edge_classify A hne hadj hpt_ne with hdir | hdir
    · exact rbEdgeDir_no_vertex A hne hdir w₀
    · rw [segment_image_Ioo_symm]
      exact rbEdgeDir_no_vertex A hne hdir w₀
  · intro w₁ w₂ w₃ w₄ h₁₂ h₃₄ hne_e
    obtain ⟨h12_ne, u₁, v₁, hadj₁, hu₁, hv₁⟩ := h₁₂
    obtain ⟨h34_ne, u₂, v₂, hadj₂, hu₂, hv₂⟩ := h₃₄
    have hp1 : rbPt A u₁ ≠ rbPt A v₁ :=
      fun heq ↦ h12_ne (Subtype.ext (hu₁.symm.trans (heq.trans hv₁)))
    have hp2 : rbPt A u₂ ≠ rbPt A v₂ :=
      fun heq ↦ h34_ne (Subtype.ext (hu₂.symm.trans (heq.trans hv₂)))
    have hne_c : s(w₁.1, w₂.1) ≠ s(w₃.1, w₄.1) := by
      intro h
      apply hne_e
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
    rw [← hu₁, ← hv₁, ← hu₂, ← hv₂] at hne_c ⊢
    rcases rbReductGraph_edge_classify A hne hadj₁ hp1 with hd1 | hd1 <;>
      rcases rbReductGraph_edge_classify A hne hadj₂ hp2 with hd2 | hd2
    · exact rbEdgeDir_disjoint A hne ⟨u₁, rfl⟩ ⟨v₁, rfl⟩ ⟨u₂, rfl⟩ ⟨v₂, rfl⟩ hd1 hd2 hne_c
    · rw [segment_image_Ioo_symm (rbPt A v₂) (rbPt A u₂)]
      exact rbEdgeDir_disjoint A hne ⟨u₁, rfl⟩ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩ ⟨u₂, rfl⟩ hd1 hd2
        (by rw [Sym2.eq_swap (a := rbPt A v₂)]; exact hne_c)
    · rw [segment_image_Ioo_symm (rbPt A v₁) (rbPt A u₁)]
      exact rbEdgeDir_disjoint A hne ⟨v₁, rfl⟩ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩ ⟨v₂, rfl⟩ hd1 hd2
        (by rw [Sym2.eq_swap (a := rbPt A v₁)]; exact hne_c)
    · rw [segment_image_Ioo_symm (rbPt A v₁) (rbPt A u₁),
        segment_image_Ioo_symm (rbPt A v₂) (rbPt A u₂)]
      exact rbEdgeDir_disjoint A hne ⟨v₁, rfl⟩ ⟨u₁, rfl⟩ ⟨v₂, rfl⟩ ⟨u₂, rfl⟩ hd1 hd2
        (by rw [Sym2.eq_swap (a := rbPt A v₁), Sym2.eq_swap (a := rbPt A v₂)]; exact hne_c)

/-- Every edge of `rbReductGraph A` between two boundary vertices connects consecutive elements of
`rbBoundaryVerts A hne`, hence satisfies `CyclicAdjacent`. -/
theorem rbReductGraph_boundary_adj (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {w₁ w₂ : Set.range (rbPt A)}
    (hw₁ : w₁ ∈ rbBoundaryVerts A hne) (hw₂ : w₂ ∈ rbBoundaryVerts A hne)
    (hadj : (rbReductGraph A).Adj w₁ w₂) :
    CyclicAdjacent (rbBoundaryVerts A hne) w₁ w₂ := by
  set E := edgeListRaw A
  set m := E.length
  have hE_eq : edgeListRaw A = E := rfl
  have hm_eq : E.length = m := rfl
  obtain ⟨hw_ne, u, v, hadj_uv, hu, hv⟩ := hadj
  have him₁ : w₁.1.im = 0 := rbBoundaryVerts_im A hne hw₁
  have him₂ : w₂.1.im = 0 := rbBoundaryVerts_im A hne hw₂
  have hp_ne : rbPt A u ≠ rbPt A v := fun heq ↦ hw_ne (Subtype.ext (hu.symm.trans (heq.trans hv)))
  -- Only `RBEdgeDir.boundary` has BOTH endpoints with `im = 0`!
  have hboth0 : ∀ {a b : ℂ}, RBEdgeDir A a b → a.im = 0 → b.im = 0 →
      ∃ c f, (c, f) ∈ rbActiveChimneys A ∧
        a = ⟨((rbXBase m c f + 8 : ℕ) : ℝ), 0⟩ ∧
        b = ⟨((rbXBase m c f + 40 : ℕ) : ℝ), 0⟩ := by
    intro a b hd ha hb
    cases hd with
    | boundary c f hcf => exact ⟨c, f, hcf, rfl, rfl⟩
    | fan _ _ _ _ _ =>
      dsimp only at ha
      have : (0 : ℝ) < (rbDBot m : ℝ) := by
        exact_mod_cast (by simp only [rbDBot_eq]; omega : 0 < rbDBot m)
      linarith
    | topSlant _ _ _ k => fin_cases k <;> (dsimp only at ha hb; linarith)
    | crossInt i p _ _ =>
      have := rbPt_inr_im_neg A hne i p; linarith
    | horizTurn c f _ _ d hcf _ hspec =>
      dsimp only at ha
      obtain ⟨_, _, hf_mem⟩ := (mem_rbActiveChimneys_iff A (c, f)).mp hcf
      have hm_pos : 0 < m := by
        cases h : E with | nil => simp [E, h] at hne | cons _ _ => simp [m, h]
      have hf_lt : f < m := lt_trans ((mem_rbLegChimneys_iff E c (c % m) f).mp hf_mem).1
        (Nat.mod_lt c hm_pos)
      simp only [hE_eq, hm_eq] at hspec
      have : 0 < d := by rcases hspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [rbDBar_eq] <;> omega
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast this
      linarith
    | horizBar g _ _ hval =>
      dsimp only at ha
      have : (0 : ℝ) < (rbDBar m g : ℝ) := by
        exact_mod_cast (by
          simp only [rbDBar_eq]; have := hval.1; simp only [hE_eq, hm_eq] at this; omega :
          0 < rbDBar m g)
      linarith
    | vert _ dLo _ hval =>
      dsimp only at hb
      have : (0 : ℝ) < (dLo : ℝ) := by exact_mod_cast (by have := hval.1; omega : 0 < dLo)
      linarith
  have hpair : ∃ c f, (c, f) ∈ rbActiveChimneys A ∧
      ((w₁.1 = ⟨((rbXBase m c f + 8 : ℕ) : ℝ), 0⟩ ∧ w₂.1 = ⟨((rbXBase m c f + 40 : ℕ) : ℝ), 0⟩) ∨
       (w₁.1 = ⟨((rbXBase m c f + 40 : ℕ) : ℝ), 0⟩ ∧
        w₂.1 = ⟨((rbXBase m c f + 8 : ℕ) : ℝ), 0⟩)) := by
    rcases rbReductGraph_edge_classify A hne hadj_uv hp_ne with hd | hd
    · obtain ⟨c, f, hcf, h1, h2⟩ :=
        hboth0 hd ((congrArg Complex.im hu).trans him₁) ((congrArg Complex.im hv).trans him₂)
      exact ⟨c, f, hcf, Or.inl ⟨hu.symm.trans h1, hv.symm.trans h2⟩⟩
    · obtain ⟨c, f, hcf, h1, h2⟩ :=
        hboth0 hd ((congrArg Complex.im hv).trans him₂) ((congrArg Complex.im hu).trans him₁)
      exact ⟨c, f, hcf, Or.inr ⟨hu.symm.trans h2, hv.symm.trans h1⟩⟩
  obtain ⟨c, f, hcf, h12⟩ := hpair
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hcf
  have hlen_pts : (rbBoundaryPts A).length = 2 * (rbActiveChimneys A).length := by
    simp only [rbBoundaryPts_eq]
    have : ∀ l : List (ℕ × ℕ),
        (l.flatMap fun p ↦ [(⟨((rbXBase m p.1 p.2 + 8 : ℕ) : ℝ), 0⟩ : ℂ),
                            ⟨((rbXBase m p.1 p.2 + 40 : ℕ) : ℝ), 0⟩]).length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons a tl _ => simp; omega
    exact this _
  have hlen_B : (rbBoundaryVerts A hne).length = 2 * (rbActiveChimneys A).length := by
    rw [rbBoundaryVerts_eq, List.length_pmap, hlen_pts]
  have hget_pair : ∀ (l : List (ℕ × ℕ)) (j : ℕ) (hj : j < l.length),
      let fm := l.flatMap fun p ↦ [(⟨((rbXBase m p.1 p.2 + 8 : ℕ) : ℝ), 0⟩ : ℂ),
                                    ⟨((rbXBase m p.1 p.2 + 40 : ℕ) : ℝ), 0⟩]
      have hfl : fm.length = 2 * l.length := by
        induction l with | nil => simp [fm] | cons a tl _ => simp [fm]; omega
      fm[2 * j]'(by omega) = ⟨((rbXBase m (l[j]'hj).1 (l[j]'hj).2 + 8 : ℕ) : ℝ), 0⟩ ∧
      fm[2 * j + 1]'(by omega) = ⟨((rbXBase m (l[j]'hj).1 (l[j]'hj).2 + 40 : ℕ) : ℝ), 0⟩ := by
    intro l
    induction l with
    | nil => intro j hj; simp at hj
    | cons a tl ih =>
      intro j hj
      cases j with
      | zero => exact ⟨rfl, rfl⟩
      | succ j' =>
        have hj' : j' < tl.length := by simpa using hj
        simpa [show 2 * (j' + 1) = 2 * j' + 2 by omega] using ih j' hj'
  have hgp := hget_pair (rbActiveChimneys A) idx hidx
  have hB1 : ((rbBoundaryVerts A hne)[2 * idx]'(by omega)).1 =
      ⟨((rbXBase m c f + 8 : ℕ) : ℝ), 0⟩ := by
    simp only [rbBoundaryVerts_eq, List.getElem_pmap]
    simpa [rbBoundaryPts_eq, hget] using hgp.1
  have hB2 : ((rbBoundaryVerts A hne)[2 * idx + 1]'(by omega)).1 =
      ⟨((rbXBase m c f + 40 : ℕ) : ℝ), 0⟩ := by
    simp only [rbBoundaryVerts_eq, List.getElem_pmap]
    simpa [rbBoundaryPts_eq, hget] using hgp.2
  have hmod : (2 * idx + 1) % (rbBoundaryVerts A hne).length = 2 * idx + 1 :=
    Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨2 * idx, by omega⟩, ?_⟩
  rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨Subtype.ext (hB1.trans h1.symm),
      Subtype.ext (by simp only [hmod]; exact hB2.trans h2.symm)⟩
  · right; exact ⟨Subtype.ext (hB1.trans h2.symm),
      Subtype.ext (by simp only [hmod]; exact hB2.trans h1.symm)⟩

end PlanarProof

end Papers.arxiv_2108_12879
