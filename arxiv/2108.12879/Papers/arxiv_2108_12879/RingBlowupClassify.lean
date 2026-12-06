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

public import Papers.arxiv_2108_12879.RingBlowupVert

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Planar Straight-Line Drawing of the Chimney Layout Reduct (Lemma 9)

Completes the straight-line planarity proof for `rbReductGraph A`:

1. `rbReductGraph_edge_classify`: every non-collapsed edge of
   `replaceCrossingsGraph (rbSubdivGraph A) (rbCrossingsFin A)` falls into one of the seven
   oriented geometric classes of `RBEdgeDir`.
2. `rbEdgeDir_no_vertex` and `rbEdgeDir_disjoint`: no vertex lies in the open interior of any
   edge segment, and any two distinct unoriented edge segments have disjoint open interiors.
3. `rbReductGraph_isPlanarDrawing` and `rbReductGraph_boundary_adj`: packages the
   `SimpleGraph.IsPlanarDrawing` witness and cyclic boundary adjacency along `rbBoundaryVerts`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph Complex Set

/-! ### 1. Classification of Every Reduct Edge into `RBEdgeDir` -/

section EdgeClassify

/-- Non-empty helper for `rbLegChimneyBlock`. -/
private theorem rbLegChimneyBlock_ne_nil (m c xPrev f : ℕ) :
    rbLegChimneyBlock m c xPrev f ≠ [] := by
  simp only [rbLegChimneyBlock_eq]; simp

/-- Non-empty helper for `rbBarCrossBlock`. -/
private theorem rbBarCrossBlock_ne_nil (m c f g : ℕ) :
    rbBarCrossBlock m c f g ≠ [] := by
  simp only [rbBarCrossBlock_eq]; simp

/-- Non-empty helper for `rbBarDetourBlock`. -/
private theorem rbBarDetourBlock_ne_nil (m c g : ℕ) :
    rbBarDetourBlock m c g ≠ [] := by
  simp only [rbBarDetourBlock_eq]; simp

/-- Non-empty helper for `rbLegUpPts`. -/
private theorem rbLegUpPts_ne_nil (E : List (ℕ × ℕ)) (c r' : ℕ) :
    rbLegUpPts E c r' ≠ [] := by
  simp only [rbLegUpPts_eq]; simp

/-- First element of `rbLegChimneyBlock`. -/
private theorem rbLegChimneyBlock_head (m c xPrev f : ℕ) :
    (rbLegChimneyBlock m c xPrev f).head (rbLegChimneyBlock_ne_nil m c xPrev f) =
      ((xPrev, rbDBar m f + 20), false) := by
  simp only [rbLegChimneyBlock_eq]; rfl

/-- Last element of `rbLegChimneyBlock`. -/
private theorem rbLegChimneyBlock_getLast (m c xPrev f : ℕ) :
    (rbLegChimneyBlock m c xPrev f).getLast (rbLegChimneyBlock_ne_nil m c xPrev f) =
      ((rbXBase m c f + 64, rbDBar m f - 20), false) := by
  simp only [rbLegChimneyBlock_eq]
  simp only [List.append_assoc]
  rw [List.getLast_append_of_ne_nil _ (by simp)]
  rw [List.getLast_append_of_ne_nil _ (by simp)]
  rw [List.getLast_append_of_ne_nil _ (by simp)]
  rw [List.getLast_append_of_ne_nil _ (by simp)]
  rfl

/-- First element of `rbLegUpPts`. -/
private theorem rbLegUpPts_head (E : List (ℕ × ℕ)) (c r' : ℕ) :
    (rbLegUpPts E c r').head (rbLegUpPts_ne_nil E c r') =
      ((rbXStart E.length c, rbDTrack E.length), false) := by
  simp only [rbLegUpPts_eq]; rfl

/-- Last element of `rbLegUpPts`. -/
private theorem rbLegUpPts_getLast (E : List (ℕ × ℕ)) (c r' : ℕ) :
    (rbLegUpPts E c r').getLast (rbLegUpPts_ne_nil E c r') =
      ((rbXEnd E c r', rbDBar E.length r'), false) := by
  simp only [rbLegUpPts_eq]
  rw [List.getLast_append_singleton]

/-- Helper: every crossing stub or intra-block bar segment inside `rbBarCrossBlock` is a valid
horizontal bar segment. -/
private theorem isValidHorizBar_in_crossBlock (A : UnweightedGraph)
    {c f g x₁ x₂ : ℕ} (htr : ((c, f), g) ∈ rbCrossingTriples A.length (edgeListRaw A))
    (hsub :
      (∃ dx ∈ ({0, 16, 32, 48} : Set ℕ),
        let xw := rbXBase (edgeListRaw A).length c f + dx
        (x₁ = xw - 4 ∧ x₂ = xw - 2) ∨ (x₁ = xw + 2 ∧ x₂ = xw + 4)) ∨
      (x₁ = rbXBase (edgeListRaw A).length c f + 4 ∧
        x₂ = rbXBase (edgeListRaw A).length c f + 12) ∨
      (x₁ = rbXBase (edgeListRaw A).length c f + 20 ∧
        x₂ = rbXBase (edgeListRaw A).length c f + 28) ∨
      (x₁ = rbXBase (edgeListRaw A).length c f + 36 ∧
        x₂ = rbXBase (edgeListRaw A).length c f + 44)) :
    IsValidHorizBar A g x₁ x₂ := by
  simp only [isValidHorizBar_iff]
  set E := edgeListRaw A
  set m := E.length
  have hE_eq : edgeListRaw A = E := rfl
  simp only [rbCrossingTriples_eq] at htr
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    Bool.and_eq_true, decide_eq_true_eq] at htr
  obtain ⟨c', ⟨hc_lt, hc_act⟩, f', hf_mem, g', ⟨hg_lt, ⟨hfg, hcolL⟩, hcolR⟩, heq⟩ := htr
  have h1 : c' = c := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) heq
  have h2 : f' = f := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2) heq
  have h3 : g' = g := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.2) heq
  subst c'; subst f'; subst g'
  have hp_mem : (rbXBase m c f - 4, rbXBase m c f + 52) ∈ rbBarBlockBounds A.length E g := by
    simp only [rbBarBlockBounds_eq]
    simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_append, List.mem_map,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨c, ⟨hc_lt, ⟨hcolL, hcolR⟩, hc_act⟩, Or.inl ⟨f, ⟨hf_mem, hfg⟩, rfl⟩⟩
  have hstrict := rbBarBlockBounds_strict A hg_lt
  dsimp only at hstrict
  simp only [hE_eq] at hstrict
  have hpb := hstrict.1 _ hp_mem
  dsimp only at hpb
  have hxb_ge : 100 ≤ rbXBase m c f := by simp only [rbXBase_eq]; omega
  have hspan : rbXBase m c f - 4 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ ≤ rbXBase m c f + 52 := by
    rcases hsub with ⟨dx, hdx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
      rcases hdx with rfl | rfl | rfl | rfl <;> omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
      rcases hdx with rfl | rfl | rfl | rfl <;> omega
    · omega
    · omega
    · omega
  have hother : ∀ p ∈ rbBarBlockBounds A.length E g,
      p ≠ (rbXBase m c f - 4, rbXBase m c f + 52) → x₂ ≤ p.1 ∨ p.2 ≤ x₁ := by
    intro p hp hne_p
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hp_mem
    have hne_ij : i ≠ j := fun h ↦ hne_p (by subst h; exact hgetj)
    have hpw := List.pairwise_iff_getElem.mp hstrict.2
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · right; have := hpw i j hi hj hlt; rw [hgetj] at this; dsimp only at this; omega
    · left; have := hpw j i hj hi hgt; rw [hgetj] at this; dsimp only at this; omega
  refine ⟨hg_lt, by omega, hspan.2.1, by omega, ?_, ?_⟩
  · intro c₂ f₂ htr₂ dx₂ hdx₂
    have hp₂ : (rbXBase m c₂ f₂ - 4, rbXBase m c₂ f₂ + 52) ∈ rbBarBlockBounds A.length E g := by
      simp only [rbCrossingTriples_eq] at htr₂
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq] at htr₂
      obtain ⟨c'', ⟨hc2, ha2⟩, f'', hf2, g'', ⟨_, ⟨hfg2, hL2⟩, hR2⟩, heq2⟩ := htr₂
      have hc2' : c'' = c₂ := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) heq2
      have hf2' : f'' = f₂ := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2) heq2
      have hg2' : g'' = g := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.2) heq2
      subst c''; subst f''; subst g''
      simp only [rbBarBlockBounds_eq]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_append, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨c₂, ⟨hc2, ⟨hL2, hR2⟩, ha2⟩, Or.inl ⟨f₂, ⟨hf2, hfg2⟩, rfl⟩⟩
    by_cases heqp : (rbXBase m c₂ f₂ - 4, rbXBase m c₂ f₂ + 52) =
        (rbXBase m c f - 4, rbXBase m c f + 52)
    · have hxb_eq : rbXBase m c₂ f₂ = rbXBase m c f := by
        have := congrArg Prod.snd heqp; omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx₂
      rcases hsub with ⟨dx, hdx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
        rcases hdx with rfl | rfl | rfl | rfl <;> rcases hdx₂ with rfl | rfl | rfl | rfl <;>
          first | (right; left; omega) | (left; left; omega) | (left; right; omega)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
        rcases hdx with rfl | rfl | rfl | rfl <;> rcases hdx₂ with rfl | rfl | rfl | rfl <;>
          first | (right; right; omega) | (left; left; omega) | (left; right; omega)
      · rcases hdx₂ with rfl | rfl | rfl | rfl <;>
          first | (left; left; omega) | (left; right; omega)
      · rcases hdx₂ with rfl | rfl | rfl | rfl <;>
          first | (left; left; omega) | (left; right; omega)
      · rcases hdx₂ with rfl | rfl | rfl | rfl <;>
          first | (left; left; omega) | (left; right; omega)
    · left
      have hdisj := hother _ hp₂ heqp
      dsimp only at hdisj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx₂
      rcases hdisj with hle | hle
      · left; rcases hdx₂ with rfl | rfl | rfl | rfl <;> omega
      · right; rcases hdx₂ with rfl | rfl | rfl | rfl <;> omega
  · intro c₂ hcf₂ hcL₂ hcR₂
    obtain ⟨hc2_lt, hc2_act, hf2_mem⟩ := (mem_rbActiveChimneys_iff A (c₂, g)).mp hcf₂
    have hgr₂ : g < c₂ % E.length := ((mem_rbLegChimneys_iff E c₂ (c₂ % E.length) g).mp hf2_mem).1
    have hp₂ : (rbXBase m c₂ g, rbXBase m c₂ g + 32) ∈ rbBarBlockBounds A.length E g := by
      simp only [rbBarBlockBounds_eq]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_append,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨c₂, ⟨hc2_lt, ⟨hcL₂, hcR₂.le⟩, hc2_act⟩, Or.inr ?_⟩
      simp only [hcR₂, hgr₂, and_self, ↓reduceIte, List.mem_singleton]
      rfl
    have hne_p : (rbXBase m c₂ g, rbXBase m c₂ g + 32) ≠
        (rbXBase m c f - 4, rbXBase m c f + 52) := by
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      omega
    exact hother _ hp₂ hne_p

/-- Classify any consecutive pair `(t₁, t₂)` inside `rbLegUpPts E c r'`, assuming it is not a
vertical crossing span in `rbCrMeta A`. -/
private theorem rbLegUpPts_consecPair_classify (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false)
    {c r' : ℕ} (hr' : r' < (edgeListRaw A).length)
    (hc_lt : c < 2 * (edgeListRaw A).length * A.length)
    (hc_act : rbIsActiveLeg (edgeListRaw A) c = true)
    (hcm : c % (edgeListRaw A).length = r')
    {t₁ t₂ : RBTag} (hcp : ConsecPair (rbLegUpPts (edgeListRaw A) c r') t₁ t₂)
    (hnocr : ∀ f g dx, (((c, f), g), dx) ∈ rbCrMeta A →
      ¬ ((t₁.1.1 = rbXBase (edgeListRaw A).length c f + dx ∧
          t₂.1.1 = rbXBase (edgeListRaw A).length c f + dx) ∧
         ((t₁.1.2 = rbDBar (edgeListRaw A).length g + 4 ∧
           t₂.1.2 = rbDBar (edgeListRaw A).length g - 4) ∨
          (t₁.1.2 = rbDBar (edgeListRaw A).length g - 4 ∧
           t₂.1.2 = rbDBar (edgeListRaw A).length g + 4)))) :
    let z₁ : ℂ := ⟨(t₁.1.1 : ℝ), -(t₁.1.2 : ℝ)⟩
    let z₂ : ℂ := ⟨(t₂.1.1 : ℝ), -(t₂.1.2 : ℝ)⟩
    RBEdgeDir A z₁ z₂ ∨ RBEdgeDir A z₂ z₁ := by
  set E := edgeListRaw A
  set m := E.length
  set cs := rbLegChimneys E c r'
  have hcs_eq : rbLegChimneys E c r' = cs := rfl
  have hm_eq : E.length = m := rfl
  have hcr_of_tri : ∀ {f g dx}, dx ∈ ({0, 16, 32, 48} : Set ℕ) →
      ((c, f), g) ∈ rbCrossingTriples A.length E → (((c, f), g), dx) ∈ rbCrMeta A := by
    intro f g dx hdx htr
    simp only [rbCrMeta_eq]
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
    exact ⟨((c, f), g), htr, by rcases hdx with rfl | rfl | rfl | rfl <;> simp⟩
  simp only [rbLegUpPts_eq] at hcp
  simp only [hcs_eq, hm_eq] at hcp
  rcases consecPair_append hcp with hpre | hlast_cp | ⟨hpre_ne, _, hpre_last, hlast_head⟩
  · rcases consecPair_append hpre with hfirst_cp | hblks_cp | ⟨_, hblks_ne, hfirst_last, hblks_head⟩
    · rcases hfirst_cp with ⟨j, hj, _⟩; simp at hj
    · -- Inside or between chimney blocks in `cs`
      rcases consecPair_flatMap (fun i _ ↦ rbLegChimneyBlock_ne_nil _ _ _ _) hblks_cp with
        ⟨i, hi_mem, hblk_cp⟩ | ⟨i, hi1, hblk_last, hblk_head⟩
      · -- Inside `rbLegChimneyBlock m c xPrev fi`
        rw [List.mem_range] at hi_mem
        set fi := cs.getD i 0
        have hfi_eq : fi = cs[i]'hi_mem := List.getD_eq_getElem _ _ hi_mem
        have hfi_mem : fi ∈ cs := hfi_eq ▸ List.getElem_mem hi_mem
        have hcf : (c, fi) ∈ rbActiveChimneys A :=
          (mem_rbActiveChimneys_iff A (c, fi)).mpr ⟨hc_lt, hc_act, hcm.symm ▸ hfi_mem⟩
        have hfi_lt_r : fi < r' := ((mem_rbLegChimneys_iff E c r' fi).mp hfi_mem).1
        have hm_sub : 1 ≤ m - 1 - fi := by omega
        set xPrev := if i == 0 then rbXStart m c else rbXBase m c (cs.getD (i - 1) 0) + 64
        have hpw_cs : cs.Pairwise (· < ·) := hcs_eq ▸ rbLegChimneys_pairwise_lt E c r'
        have hxPrev_lt : xPrev < rbXBase m c fi + 16 := by
          unfold xPrev; split_ifs with h0
          · simp only [rbXStart_eq, rbXBase_eq]; omega
          · have hi_pos : 0 < i := by
              have : i ≠ 0 := by simpa using h0
              omega
            have hprev_lt : cs.getD (i - 1) 0 < fi := by
              rw [hfi_eq, List.getD_eq_getElem _ _ (by omega)]
              exact (List.pairwise_iff_getElem.mp hpw_cs)
                (i - 1) i (by omega) hi_mem (by omega)
            simp only [rbXBase_eq]; omega
        have hxPrev_ge : rbXStart m c ≤ xPrev := by
          unfold xPrev; split_ifs with h0
          · exact le_rfl
          · simp only [rbXStart_eq, rbXBase_eq]; omega
        have hxPrev_all : ∀ f' ∈ rbLegChimneys E c (c % m), f' < fi →
            rbXBase m c f' + 64 ≤ xPrev := by
          intro f' hf' hlt'
          rw [hcm, hcs_eq] at hf'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf'
          have hji : j < i := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hgt
            · rw [hfi_eq] at hlt'; exact lt_irrefl _ hlt'
            · have hlt2 := (List.pairwise_iff_getElem.mp hpw_cs)
                i j hi_mem hj hgt
              rw [hfi_eq] at hlt'; exact absurd hlt2 (not_lt.mpr (le_of_lt hlt'))
          unfold xPrev
          have hi_ne : (i == 0) = false := by simp; omega
          simp only [hi_ne, Bool.false_eq_true, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by omega)]
          have hle : cs[j]'hj ≤ cs[i - 1]'(by omega) := by
            rcases eq_or_lt_of_le (show j ≤ i - 1 by omega) with rfl | hlt2
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_iff_getElem.mp hpw_cs)
                j (i - 1) hj (by omega) hlt2)
          simp only [rbXBase_eq]; omega
        simp only [rbLegChimneyBlock_eq] at hblk_cp
        have hup_ne : ((List.range (m - 1 - fi)).flatMap fun t ↦
            [((rbXBase m c fi + 16, rbDBar m (fi + 1 + t) + 4), false),
             ((rbXBase m c fi + 16, rbDBar m (fi + 1 + t) - 4), false)]) ≠ [] := by
          intro h; have := List.flatMap_eq_nil_iff.mp h 0 (List.mem_range.mpr (by omega))
          simp at this
        have hdn_ne : ((List.range (m - 1 - fi)).flatMap fun t ↦
            [((rbXBase m c fi + 48, rbDBar m (m - 1 - t) - 4), false),
             ((rbXBase m c fi + 48, rbDBar m (m - 1 - t) + 4), false)]) ≠ [] := by
          intro h; have := List.flatMap_eq_nil_iff.mp h 0 (List.mem_range.mpr (by omega))
          simp at this
        rcases consecPair_append hblk_cp with h1234 | h5 | ⟨h1234_ne, _, h1234_last, h5_head⟩
        · rcases consecPair_append h1234 with h123 | h4 | ⟨h123_ne, _, h123_last, h4_head⟩
          · rcases consecPair_append h123 with h12 | h3 | ⟨h12_ne, _, h12_last, h3_head⟩
            · rcases consecPair_append h12 with h1 | h2 | ⟨_, _, h1_last, h2_head⟩
              · -- `(xPrev, df + 20) → (xb + 16, df + 20)`
                rcases h1 with ⟨j, hj, rfl, rfl⟩
                have hj0 : j = 0 := by simp at hj; omega
                subst hj0
                exact Or.inl (.horizTurn c fi xPrev (rbXBase m c fi + 16) (rbDBar m fi + 20)
                  hcf hxPrev_lt (Or.inl ⟨rfl, hxPrev_ge, hxPrev_all, rfl⟩))
              · -- Up wire 1 (`dx = 16`)
                rcases consecPair_flatMap (fun _ _ ↦ by simp) h2 with
                  ⟨t, ht, hpair⟩ | ⟨t, ht1, hl, hh⟩
                · rw [List.mem_range] at ht
                  rcases hpair with ⟨j, hj, rfl, rfl⟩
                  have hj0 : j = 0 := by simp at hj; omega
                  subst hj0
                  by_cases htr : ((c, fi), fi + 1 + t) ∈ rbCrossingTriples A.length E
                  · exfalso
                    exact hnocr fi (fi + 1 + t) 16 (hcr_of_tri (by simp) htr)
                      ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
                  · exact Or.inl (.vert (rbXBase m c fi + 16) (rbDBar m (fi + 1 + t) - 4)
                      (rbDBar m (fi + 1 + t) + 4)
                      (isValidVert_chimneyWire A hne hcf (by simp)
                        (Or.inr (Or.inr (Or.inr ⟨fi + 1 + t, by omega,
                          by dsimp only [m, E] at ht ⊢; omega, htr, rfl, rfl⟩)))))
                · rw [List.length_range] at ht1
                  simp only [List.getElem_range] at hl hh
                  rw [List.getLast_cons (by simp), List.getLast_singleton] at hl
                  rw [List.head_cons] at hh
                  rw [← hl, ← hh]
                  exact Or.inl (.vert (rbXBase m c fi + 16) (rbDBar m (fi + 1 + (t + 1)) + 4)
                    (rbDBar m (fi + 1 + t) - 4)
                    (isValidVert_chimneyWire A hne hcf (by simp)
                      (Or.inr (Or.inl ⟨fi + 1 + t, by omega,
                        by dsimp only [m, E] at ht1 ⊢; omega, rfl, rfl⟩))))
              · -- `(xb + 16, df + 20) → (xb + 16, dBar (fi + 1) + 4)`
                rw [List.getLast_cons (by simp), List.getLast_singleton] at h1_last
                rw [head_flatMap (by simp; omega) (fun _ _ ↦ by simp) hup_ne] at h2_head
                have hhd0 : (List.range (m - 1 - fi)).head (by simp; omega) = 0 := by
                  rw [List.head_eq_getElem_zero, List.getElem_range]
                rw [hhd0, List.head_cons] at h2_head
                rw [← h1_last, ← h2_head]
                exact Or.inl (.vert (rbXBase m c fi + 16) (rbDBar m (fi + 1) + 4) (rbDBar m fi + 20)
                  (isValidVert_chimneyWire A hne hcf (by simp)
                    (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))
            · -- `(xb + 8, 0) → (xb + 40, 0)`
              rcases h3 with ⟨j, hj, rfl, rfl⟩
              have hj0 : j = 0 := by simp at hj; omega
              subst hj0
              dsimp only
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.cast_zero, neg_zero]
              exact Or.inl (.boundary c fi hcf)
            · -- `(xb + 16, 96) → (xb + 8, 0)`
              rw [List.getLast_append_of_ne_nil _ hup_ne] at h12_last
              rw [getLast_flatMap (by simp; omega) (fun _ _ ↦ by simp) hup_ne] at h12_last
              have hgl : (List.range (m - 1 - fi)).getLast (by simp; omega) = m - 1 - fi - 1 := by
                rw [List.getLast_eq_getElem, List.getElem_range, List.length_range]
              rw [hgl, List.getLast_cons (by simp), List.getLast_singleton] at h12_last
              rw [List.head_cons] at h3_head
              rw [← h12_last, ← h3_head]
              have h96 : rbDBar m (fi + 1 + (m - 1 - fi - 1)) - 4 = 96 := by
                simp only [rbDBar_eq]; omega
              dsimp only; rw [h96]; simp only [Nat.cast_ofNat, Nat.cast_zero, neg_zero]
              exact Or.inl (.topSlant c fi hcf 1)
          · -- Down wire 3 (`dx = 48`)
            rcases consecPair_flatMap (fun _ _ ↦ by simp) h4 with
              ⟨t, ht, hpair⟩ | ⟨t, ht1, hl, hh⟩
            · rw [List.mem_range] at ht
              rcases hpair with ⟨j, hj, rfl, rfl⟩
              have hj0 : j = 0 := by simp at hj; omega
              subst hj0
              by_cases htr : ((c, fi), m - 1 - t) ∈ rbCrossingTriples A.length E
              · exfalso
                exact hnocr fi (m - 1 - t) 48 (hcr_of_tri (by simp) htr)
                  ⟨⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
              · exact Or.inr (.vert (rbXBase m c fi + 48) (rbDBar m (m - 1 - t) - 4)
                  (rbDBar m (m - 1 - t) + 4)
                  (isValidVert_chimneyWire A hne hcf (by simp)
                    (Or.inr (Or.inr (Or.inr ⟨m - 1 - t, by omega,
                      by dsimp only [m, E] at ht ⊢; omega, htr, rfl, rfl⟩)))))
            · rw [List.length_range] at ht1
              simp only [List.getElem_range] at hl hh
              rw [List.getLast_cons (by simp), List.getLast_singleton] at hl
              rw [List.head_cons] at hh
              rw [← hl, ← hh]
              exact Or.inr (.vert (rbXBase m c fi + 48) (rbDBar m (m - 1 - t) + 4)
                (rbDBar m (m - 1 - (t + 1)) - 4)
                (isValidVert_chimneyWire A hne hcf (by simp)
                  (Or.inr (Or.inl ⟨m - 1 - (t + 1), by omega,
                    by dsimp only [m, E] at ht1 ⊢; omega, by congr 2; omega, rfl⟩))))
          · -- `(xb + 40, 0) → (xb + 48, 96)`
            rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons (by simp),
              List.getLast_singleton] at h123_last
            rw [head_flatMap (by simp; omega) (fun _ _ ↦ by simp) hdn_ne] at h4_head
            have hhd0 : (List.range (m - 1 - fi)).head (by simp; omega) = 0 := by
              rw [List.head_eq_getElem_zero, List.getElem_range]
            rw [hhd0, List.head_cons] at h4_head
            rw [← h123_last, ← h4_head]
            have h96 : rbDBar m (m - 1 - 0) - 4 = 96 := by simp only [rbDBar_eq]; omega
            dsimp only; rw [h96]; simp only [Nat.cast_ofNat, Nat.cast_zero, neg_zero]
            exact Or.inl (.topSlant c fi hcf 3)
        · -- `(xb + 48, df - 20) → (xb + 64, df - 20)`
          rcases h5 with ⟨j, hj, rfl, rfl⟩
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          exact Or.inl (.horizTurn c fi (rbXBase m c fi + 48) (rbXBase m c fi + 64)
            (rbDBar m fi - 20) hcf (by omega) (Or.inr ⟨rfl, rfl, rfl⟩))
        · -- `(xb + 48, dBar (fi + 1) + 4) → (xb + 48, df - 20)`
          rw [List.getLast_append_of_ne_nil _ hdn_ne] at h1234_last
          rw [getLast_flatMap (by simp; omega) (fun _ _ ↦ by simp) hdn_ne] at h1234_last
          have hgl : (List.range (m - 1 - fi)).getLast (by simp; omega) = m - 1 - fi - 1 := by
            rw [List.getLast_eq_getElem, List.getElem_range, List.length_range]
          rw [hgl, List.getLast_cons (by simp), List.getLast_singleton] at h1234_last
          rw [List.head_cons] at h5_head
          rw [← h1234_last, ← h5_head]
          have hf1 : m - 1 - (m - 1 - fi - 1) = fi + 1 := by omega
          rw [hf1]
          exact Or.inr (.vert (rbXBase m c fi + 48) (rbDBar m (fi + 1) + 4) (rbDBar m fi - 20)
            (isValidVert_chimneyWire A hne hcf (by simp)
              (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)))
      · -- Between block `i` and block `i + 1`
        rw [List.length_range] at hi1
        simp only [List.getElem_range] at hblk_last hblk_head
        rw [rbLegChimneyBlock_getLast] at hblk_last
        rw [rbLegChimneyBlock_head] at hblk_head
        have hi_ne : (i + 1 == 0) = false := by simp
        simp only [hi_ne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hblk_head
        rw [← hblk_last, ← hblk_head]
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi1]
        have hi1' : i + 1 < (rbLegChimneys (edgeListRaw A) c r').length := hi1
        exact Or.inl (.vert (rbXBase m c (cs[i]'(by omega)) + 64)
          (rbDBar m (cs[i + 1]'hi1) + 20) (rbDBar m (cs[i]'(by omega)) - 20)
          (isValidVert_legGap A hne hr' hcm hc_act
            (Or.inr ⟨i, by omega, rfl, rfl, Or.inl ⟨hi1', rfl⟩⟩)))
    · -- From `(xStart, dTrack)` to first block
      rw [List.getLast_singleton] at hfirst_last
      have hcs_ne : cs ≠ [] := by
        intro hemp; rw [hemp] at hblks_ne; simp at hblks_ne
      have hlen_pos : 0 < cs.length := List.length_pos_of_ne_nil hcs_ne
      rw [head_flatMap (by simp; omega) (fun _ _ ↦ rbLegChimneyBlock_ne_nil _ _ _ _)
        hblks_ne] at hblks_head
      have hhd0 : (List.range cs.length).head (by simp; omega) = 0 := by
        rw [List.head_eq_getElem_zero, List.getElem_range]
      rw [hhd0] at hblks_head
      rw [rbLegChimneyBlock_head] at hblks_head
      simp only [beq_self_eq_true, ↓reduceIte] at hblks_head
      rw [← hfirst_last, ← hblks_head]
      have h0 : cs.getD 0 0 = cs.head hcs_ne := by
        rw [List.getD_eq_getElem _ _ hlen_pos, List.head_eq_getElem_zero]
      rw [h0]
      exact Or.inl (.vert (rbXStart m c) (rbDBar m (cs.head hcs_ne) + 20) (rbDTrack m)
        (isValidVert_legGap A hne hr' hcm hc_act (Or.inl ⟨rfl, rfl, Or.inr ⟨hcs_ne, rfl⟩⟩)))
  · rcases hlast_cp with ⟨j, hj, _⟩; simp at hj
  · -- From end of `pre` to `(rbXEnd E c r', rbDBar m r')`
    rw [List.head_singleton] at hlast_head
    by_cases hcs_emp : cs = []
    · have hblks_nil : ((List.range cs.length).flatMap fun i ↦
          rbLegChimneyBlock m c (if i == 0 then rbXStart m c else
            rbXBase m c (cs.getD (i - 1) 0) + 64) (cs.getD i 0)) = [] := by simp [hcs_emp]
      simp only [hblks_nil, List.append_nil, List.getLast_singleton] at hpre_last
      have hxend : rbXEnd E c r' = rbXStart m c := by
        simp only [rbXEnd_eq]; simp [hcs_eq, hm_eq, hcs_emp]
      rw [← hpre_last, ← hlast_head, hxend]
      exact Or.inl (.vert (rbXStart m c) (rbDBar m r') (rbDTrack m)
        (isValidVert_legGap A hne hr' hcm hc_act (Or.inl ⟨rfl, rfl, Or.inl ⟨hcs_emp, rfl⟩⟩)))
    · have hlen_pos : 0 < cs.length := List.length_pos_of_ne_nil hcs_emp
      have hblks_ne : ((List.range cs.length).flatMap fun i ↦
          rbLegChimneyBlock m c (if i == 0 then rbXStart m c else
            rbXBase m c (cs.getD (i - 1) 0) + 64) (cs.getD i 0)) ≠ [] := by
        intro h
        have := List.flatMap_eq_nil_iff.mp h 0 (List.mem_range.mpr hlen_pos)
        exact rbLegChimneyBlock_ne_nil _ _ _ _ this
      rw [List.getLast_append_of_ne_nil _ hblks_ne] at hpre_last
      rw [getLast_flatMap (by simp; omega) (fun _ _ ↦ rbLegChimneyBlock_ne_nil _ _ _ _)
        hblks_ne] at hpre_last
      have hgl : (List.range cs.length).getLast (by simp; omega) = cs.length - 1 := by
        rw [List.getLast_eq_getElem, List.getElem_range, List.length_range]
      rw [hgl] at hpre_last
      rw [rbLegChimneyBlock_getLast] at hpre_last
      have hxend : rbXEnd E c r' = rbXBase m c (cs[cs.length - 1]'(by omega)) + 64 := by
        simp only [rbXEnd_eq]
        simp only [hcs_eq, hm_eq, List.isEmpty_iff, hcs_emp, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by omega)]
      rw [← hpre_last, ← hlast_head, hxend, List.getD_eq_getElem _ _ (by omega)]
      have hcs_len : cs.length = (rbLegChimneys (edgeListRaw A) c r').length := rfl
      exact Or.inl (.vert (rbXBase m c (cs[cs.length - 1]'(by omega)) + 64) (rbDBar m r')
        (rbDBar m (cs[cs.length - 1]'(by omega)) - 20)
        (isValidVert_legGap A hne hr' hcm hc_act
          (Or.inr ⟨cs.length - 1, by omega, rfl, rfl, Or.inr ⟨by omega, rfl⟩⟩)))

/-- Classify any consecutive pair `(t₁, t₂)` inside `rbBarDetourBlock m c g`. -/
private theorem rbBarDetourBlock_consecPair_classify (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false)
    {c g : ℕ} (hcf : (c, g) ∈ rbActiveChimneys A)
    {t₁ t₂ : RBTag} (hcp : ConsecPair (rbBarDetourBlock (edgeListRaw A).length c g) t₁ t₂)
    (hnocr : ∀ h dx, (((c, g), h), dx) ∈ rbCrMeta A →
      ¬ ((t₁.1.1 = rbXBase (edgeListRaw A).length c g + dx ∧
          t₂.1.1 = rbXBase (edgeListRaw A).length c g + dx) ∧
         ((t₁.1.2 = rbDBar (edgeListRaw A).length h + 4 ∧
           t₂.1.2 = rbDBar (edgeListRaw A).length h - 4) ∨
          (t₁.1.2 = rbDBar (edgeListRaw A).length h - 4 ∧
           t₂.1.2 = rbDBar (edgeListRaw A).length h + 4)))) :
    let z₁ : ℂ := ⟨(t₁.1.1 : ℝ), -(t₁.1.2 : ℝ)⟩
    let z₂ : ℂ := ⟨(t₂.1.1 : ℝ), -(t₂.1.2 : ℝ)⟩
    RBEdgeDir A z₁ z₂ ∨ RBEdgeDir A z₂ z₁ := by
  set E := edgeListRaw A
  set m := E.length
  have hm_pos : 0 < m := by
    cases h : E with
    | nil => simp [E, h] at hne
    | cons _ _ => simp [m, h]
  obtain ⟨_, _, hg_mem⟩ := (mem_rbActiveChimneys_iff A (c, g)).mp hcf
  have hg_lt_r : g < c % m := ((mem_rbLegChimneys_iff E c (c % m) g).mp hg_mem).1
  have hm_sub : 1 ≤ m - 1 - g := by have := Nat.mod_lt c hm_pos; omega
  have hcr_of_tri : ∀ {h dx}, dx ∈ ({0, 16, 32, 48} : Set ℕ) →
      ((c, g), h) ∈ rbCrossingTriples A.length E → (((c, g), h), dx) ∈ rbCrMeta A := by
    intro h dx hdx htr
    simp only [rbCrMeta_eq]
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
    exact ⟨((c, g), h), htr, by rcases hdx with rfl | rfl | rfl | rfl <;> simp⟩
  have hup_ne : ((List.range (m - 1 - g)).flatMap fun t ↦
      [((rbXBase m c g, rbDBar m (g + 1 + t) + 4), false),
       ((rbXBase m c g, rbDBar m (g + 1 + t) - 4), false)]) ≠ [] := by
    intro h; have := List.flatMap_eq_nil_iff.mp h 0 (List.mem_range.mpr (by omega)); simp at this
  have hdn_ne : ((List.range (m - 1 - g)).flatMap fun t ↦
      [((rbXBase m c g + 32, rbDBar m (m - 1 - t) - 4), false),
       ((rbXBase m c g + 32, rbDBar m (m - 1 - t) + 4), false)]) ≠ [] := by
    intro h; have := List.flatMap_eq_nil_iff.mp h 0 (List.mem_range.mpr (by omega)); simp at this
  simp only [rbBarDetourBlock_eq] at hcp
  rcases consecPair_append hcp with h1234 | h5 | ⟨h1234_ne, _, h1234_last, h5_head⟩
  · rcases consecPair_append h1234 with h123 | h4 | ⟨h123_ne, _, h123_last, h4_head⟩
    · rcases consecPair_append h123 with h12 | h3 | ⟨h12_ne, _, h12_last, h3_head⟩
      · rcases consecPair_append h12 with h1 | h2 | ⟨_, _, h1_last, h2_head⟩
        · rcases h1 with ⟨j, hj, _⟩; simp at hj
        · -- Up wire 0 (`dx = 0`)
          rcases consecPair_flatMap (fun _ _ ↦ by simp) h2 with
            ⟨t, ht, hpair⟩ | ⟨t, ht1, hl, hh⟩
          · rw [List.mem_range] at ht
            rcases hpair with ⟨j, hj, rfl, rfl⟩
            have hj0 : j = 0 := by simp at hj; omega
            subst hj0
            by_cases htr : ((c, g), g + 1 + t) ∈ rbCrossingTriples A.length E
            · exfalso
              exact hnocr (g + 1 + t) 0 (hcr_of_tri (by simp) htr)
                ⟨⟨by simp, by simp⟩, Or.inl ⟨rfl, rfl⟩⟩
            · have hv := isValidVert_chimneyWire A hne hcf (dx := 0) (by simp)
                (Or.inr (Or.inr (Or.inr ⟨g + 1 + t, by omega,
                  by dsimp only [m, E] at ht ⊢; omega, htr, rfl, rfl⟩)))
              exact Or.inl (.vert (rbXBase m c g) (rbDBar m (g + 1 + t) - 4)
                (rbDBar m (g + 1 + t) + 4) (by simpa using hv))
          · rw [List.length_range] at ht1
            simp only [List.getElem_range] at hl hh
            rw [List.getLast_cons (by simp), List.getLast_singleton] at hl
            rw [List.head_cons] at hh
            rw [← hl, ← hh]
            have hv := isValidVert_chimneyWire A hne hcf (dx := 0) (by simp)
              (Or.inr (Or.inl ⟨g + 1 + t, by omega,
                by dsimp only [m, E] at ht1 ⊢; omega, rfl, rfl⟩))
            exact Or.inl (.vert (rbXBase m c g) (rbDBar m (g + 1 + (t + 1)) + 4)
              (rbDBar m (g + 1 + t) - 4) (by simpa [Nat.add_assoc] using hv))
        · -- `(xb, dg) → (xb, dBar (g + 1) + 4)`
          rw [List.getLast_singleton] at h1_last
          rw [head_flatMap (by simp; omega) (fun _ _ ↦ by simp) hup_ne] at h2_head
          have hhd0 : (List.range (m - 1 - g)).head (by simp; omega) = 0 := by
            rw [List.head_eq_getElem_zero, List.getElem_range]
          rw [hhd0, List.head_cons] at h2_head
          rw [← h1_last, ← h2_head]
          have hv := isValidVert_chimneyWire A hne hcf (dx := 0) (by simp)
            (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
          exact Or.inl (.vert (rbXBase m c g) (rbDBar m (g + 1) + 4) (rbDBar m g)
            (by simpa using hv))
      · -- `(xb + 8, 0) → (xb + 40, 0)`
        rcases h3 with ⟨j, hj, rfl, rfl⟩
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        dsimp only
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.cast_zero, neg_zero]
        exact Or.inl (.boundary c g hcf)
      · -- `(xb, 96) → (xb + 8, 0)`
        rw [List.getLast_append_of_ne_nil _ hup_ne] at h12_last
        rw [getLast_flatMap (by simp; omega) (fun _ _ ↦ by simp) hup_ne] at h12_last
        have hgl : (List.range (m - 1 - g)).getLast (by simp; omega) = m - 1 - g - 1 := by
          rw [List.getLast_eq_getElem, List.getElem_range, List.length_range]
        rw [hgl, List.getLast_cons (by simp), List.getLast_singleton] at h12_last
        rw [List.head_cons] at h3_head
        rw [← h12_last, ← h3_head]
        have h96 : rbDBar m (g + 1 + (m - 1 - g - 1)) - 4 = 96 := by simp only [rbDBar_eq]; omega
        dsimp only; rw [h96]; simp only [Nat.cast_ofNat, Nat.cast_zero, neg_zero]
        exact Or.inl (.topSlant c g hcf 0)
    · -- Down wire 2 (`dx = 32`)
      rcases consecPair_flatMap (fun _ _ ↦ by simp) h4 with
        ⟨t, ht, hpair⟩ | ⟨t, ht1, hl, hh⟩
      · rw [List.mem_range] at ht
        rcases hpair with ⟨j, hj, rfl, rfl⟩
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        by_cases htr : ((c, g), m - 1 - t) ∈ rbCrossingTriples A.length E
        · exfalso
          exact hnocr (m - 1 - t) 32 (hcr_of_tri (by simp) htr)
            ⟨⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inr (.vert (rbXBase m c g + 32) (rbDBar m (m - 1 - t) - 4)
            (rbDBar m (m - 1 - t) + 4)
            (isValidVert_chimneyWire A hne hcf (by simp)
              (Or.inr (Or.inr (Or.inr ⟨m - 1 - t, by omega,
                by dsimp only [m, E] at ht ⊢; omega, htr, rfl, rfl⟩)))))
      · rw [List.length_range] at ht1
        simp only [List.getElem_range] at hl hh
        rw [List.getLast_cons (by simp), List.getLast_singleton] at hl
        rw [List.head_cons] at hh
        rw [← hl, ← hh]
        exact Or.inr (.vert (rbXBase m c g + 32) (rbDBar m (m - 1 - t) + 4)
          (rbDBar m (m - 1 - (t + 1)) - 4)
          (isValidVert_chimneyWire A hne hcf (by simp)
            (Or.inr (Or.inl ⟨m - 1 - (t + 1), by omega,
              by dsimp only [m, E] at ht1 ⊢; omega, by congr 2; omega, rfl⟩))))
    · -- `(xb + 40, 0) → (xb + 32, 96)`
      rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons (by simp),
        List.getLast_singleton] at h123_last
      rw [head_flatMap (by simp; omega) (fun _ _ ↦ by simp) hdn_ne] at h4_head
      have hhd0 : (List.range (m - 1 - g)).head (by simp; omega) = 0 := by
        rw [List.head_eq_getElem_zero, List.getElem_range]
      rw [hhd0, List.head_cons] at h4_head
      rw [← h123_last, ← h4_head]
      have h96 : rbDBar m (m - 1 - 0) - 4 = 96 := by simp only [rbDBar_eq]; omega
      dsimp only; rw [h96]; simp only [Nat.cast_ofNat, Nat.cast_zero, neg_zero]
      exact Or.inl (.topSlant c g hcf 2)
  · rcases h5 with ⟨j, hj, _⟩; simp at hj
  · -- `(xb + 32, dBar (g + 1) + 4) → (xb + 32, dg)`
    rw [List.getLast_append_of_ne_nil _ hdn_ne] at h1234_last
    rw [getLast_flatMap (by simp; omega) (fun _ _ ↦ by simp) hdn_ne] at h1234_last
    have hgl : (List.range (m - 1 - g)).getLast (by simp; omega) = m - 1 - g - 1 := by
      rw [List.getLast_eq_getElem, List.getElem_range, List.length_range]
    rw [hgl, List.getLast_cons (by simp), List.getLast_singleton] at h1234_last
    rw [List.head_singleton] at h5_head
    rw [← h1234_last, ← h5_head]
    have hf1 : m - 1 - (m - 1 - g - 1) = g + 1 := by omega
    rw [hf1]
    exact Or.inr (.vert (rbXBase m c g + 32) (rbDBar m (g + 1) + 4) (rbDBar m g)
      (isValidVert_chimneyWire A hne hcf (by simp)
        (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))

/-- Helper expressing `rbBarMidPts n E g` as a flatMap of non-empty blocks paired 1:1 with
`rbBarBlockBounds n E g`. -/
private def rbBarBlocks (n : ℕ) (E : List (ℕ × ℕ)) (g : ℕ) : List (List RBTag) :=
  let m := E.length
  let cols := (List.range (2 * m * n)).filter fun c ↦
    decide (rbColL E g < c) && decide (c ≤ rbColR E g) && rbIsActiveLeg E c
  cols.flatMap fun c ↦
    let r' := c % m
    let cs := rbLegChimneys E c r'
    let crosses := (cs.filter fun f ↦ decide (f < g)).map fun f ↦ rbBarCrossBlock m c f g
    let detour :=
      if decide (c < rbColR E g) && decide (g < r') then [rbBarDetourBlock m c g] else []
    crosses ++ detour

private theorem rbBarMidPts_eq_flatten_blocks (n : ℕ) (E : List (ℕ × ℕ)) (g : ℕ) :
    rbBarMidPts n E g = (rbBarBlocks n E g).flatMap id := by
  simp only [rbBarMidPts_eq, rbBarBlocks]
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun c _ ↦ ?_
  rw [List.flatMap_append, List.flatMap_map]
  congr 1
  split_ifs <;> simp

private theorem rbBarBlocks_ne_nil (n : ℕ) (E : List (ℕ × ℕ)) (g : ℕ) :
    ∀ blk ∈ rbBarBlocks n E g, blk ≠ [] := by
  intro blk hblk
  unfold rbBarBlocks at hblk
  simp only [List.mem_flatMap, List.mem_append, List.mem_map] at hblk
  obtain ⟨c, _, ⟨f, _, rfl⟩ | hdet⟩ := hblk
  · exact rbBarCrossBlock_ne_nil _ _ _ _
  · split_ifs at hdet
    · simp only [List.mem_singleton] at hdet; subst hdet; exact rbBarDetourBlock_ne_nil _ _ _
    · simp at hdet

private theorem rbBarBlockBounds_eq_map (n : ℕ) (E : List (ℕ × ℕ)) (g : ℕ) :
    rbBarBlockBounds n E g = (rbBarBlocks n E g).map fun blk ↦
      match h : blk with
      | [] => (0, 0)
      | _ :: _ => ((blk.head (by simp [h])).1.1, (blk.getLast (by simp [h])).1.1) := by
  simp only [rbBarBlockBounds_eq, rbBarBlocks]
  rw [List.map_flatMap]
  refine List.flatMap_congr fun c _ ↦ ?_
  rw [List.map_append, List.map_map]
  congr 1
  split_ifs
  · simp only [List.map_cons, List.map_nil]
    congr 1
    have hne : rbBarDetourBlock E.length c g ≠ [] := rbBarDetourBlock_ne_nil _ _ _
    have hhd : (rbBarDetourBlock E.length c g).head hne =
        ((rbXBase E.length c g, rbDBar E.length g), false) := by
      simp only [rbBarDetourBlock_eq]; rfl
    have hgl : (rbBarDetourBlock E.length c g).getLast hne =
        ((rbXBase E.length c g + 32, rbDBar E.length g), false) := by
      simp only [rbBarDetourBlock_eq]
      rw [List.getLast_append_singleton]
    split
    · rename_i h; exact (hne h).elim
    · simp only [hhd, hgl]
  · rfl

private theorem rbBarBlocks_head_getLast_d (n : ℕ) (E : List (ℕ × ℕ)) (g : ℕ)
    {blk : List RBTag} (hblk : blk ∈ rbBarBlocks n E g) :
    (blk.head (rbBarBlocks_ne_nil n E g blk hblk)).1.2 = rbDBar E.length g ∧
    (blk.getLast (rbBarBlocks_ne_nil n E g blk hblk)).1.2 = rbDBar E.length g := by
  unfold rbBarBlocks at hblk
  simp only [List.mem_flatMap, List.mem_append, List.mem_map] at hblk
  obtain ⟨c, _, ⟨f, _, rfl⟩ | hdet⟩ := hblk
  · exact ⟨by simp only [rbBarCrossBlock_eq]; rfl, by simp only [rbBarCrossBlock_eq]; rfl⟩
  · split_ifs at hdet
    · simp only [List.mem_singleton] at hdet; subst hdet
      refine ⟨by simp only [rbBarDetourBlock_eq]; rfl, ?_⟩
      simp only [rbBarDetourBlock_eq]
      rw [List.getLast_append_of_ne_nil _ (by simp)]; rfl
    · simp at hdet

/-- Every non-collapsed edge of `replaceCrossingsGraph (rbSubdivGraph A) (rbCrossingsFin A)` is
orientedly classified by `RBEdgeDir A`. -/
theorem rbReductGraph_edge_classify (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {u v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6}
    (hadj : (replaceCrossingsGraph (rbSubdivGraph A) (rbCrossingsFin A)).Adj u v)
    (hpt : rbPt A u ≠ rbPt A v) :
    RBEdgeDir A (rbPt A u) (rbPt A v) ∨ RBEdgeDir A (rbPt A v) (rbPt A u) := by
  set E := edgeListRaw A
  set m := E.length
  have hm_pos : 0 < m := by
    cases h : E with
    | nil => simp [E, h] at hne
    | cons _ _ => simp [m, h]
  -- Helper for `Sum.inl a ↔ Sum.inr (i, p)`
  have hport : ∀ (a : Fin (rbVertCount A)) (i : Fin (rbCrossingsFin A).length) (p : Fin 6),
      (replaceCrossingsGraph (rbSubdivGraph A) (rbCrossingsFin A)).Adj
        (Sum.inl a) (Sum.inr (i, p)) →
      RBEdgeDir A (rbPt A (Sum.inl a)) (rbPt A (Sum.inr (i, p))) ∨
      RBEdgeDir A (rbPt A (Sum.inr (i, p))) (rbPt A (Sum.inl a)) := by
    intro a i p h
    have hpt_cr := rbCrossingsFin_pt A hne i
    have hb := rbPt_inr_bounds A hne i p
    set q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    set c := q.1.1.1; set f := q.1.1.2; set g := q.1.2; set dx := q.2
    set xw := rbXBase m c f + dx; set dg := rbDBar m g
    have hdg_ge : 100 ≤ dg := by
      simp only [dg, rbDBar_eq]; have hg_lt : g < m := hb.2.2.2.1; omega
    have hxw_ge : 100 ≤ xw := by simp only [xw, rbXBase_eq]; omega
    have hcf : (c, f) ∈ rbActiveChimneys A := by
      have htr := hb.1
      simp only [rbCrossingTriples_eq] at htr
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq] at htr
      obtain ⟨c', ⟨hc1, hc2⟩, f', hf', _, _, heq⟩ := htr
      have hc' : c' = c := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) heq
      have hf'' : f' = f := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2) heq
      subst c'; subst f'
      exact (mem_rbActiveChimneys_iff A (c, f)).mpr ⟨hc1, hc2, hf'⟩
    have hpt_inr : rbPt A (Sum.inr (i, p)) = signCrossingPos (xw : ℝ) (-(dg : ℝ)) p := rfl
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `p = 0`: `(xw, -(dg - 4)) ↔ (xw, -(dg - 2))`
      rw [hpt_cr.1, hpt_inr]
      have h0 : signCrossingPos (xw : ℝ) (-(dg : ℝ)) 0 = ⟨(xw : ℝ), -((dg - 2 : ℕ) : ℝ)⟩ := by
        apply Complex.ext
        · simp only [signCrossingPos_eq]
        · simp only [signCrossingPos_eq]; rw [Nat.cast_sub (by omega)]; norm_num; ring
      rw [h0]
      exact Or.inr (.vert xw (dg - 4) (dg - 2)
        (isValidVert_chimneyWire A hne hcf hb.2.1
          (Or.inr (Or.inr (Or.inl ⟨g, hb.2.2.1, hb.2.2.2.1, Or.inl ⟨rfl, rfl⟩⟩)))))
    · -- `p = 1`: `(xw + 4, -dg) ↔ (xw + 2, -dg)`
      rw [hpt_cr.2.2.1, hpt_inr]
      have h1 : signCrossingPos (xw : ℝ) (-(dg : ℝ)) 1 = ⟨((xw + 2 : ℕ) : ℝ), -(dg : ℝ)⟩ := by
        apply Complex.ext
        · simp only [signCrossingPos_eq]; push_cast; ring
        · simp only [signCrossingPos_eq]
      rw [h1]
      exact Or.inr (.horizBar g (xw + 2) (xw + 4)
        (isValidHorizBar_in_crossBlock A hb.1 (Or.inl ⟨dx, hb.2.1, Or.inr ⟨rfl, rfl⟩⟩)))
    · -- `p = 2`: `(xw, -(dg + 4)) ↔ (xw, -(dg + 2))`
      rw [hpt_cr.2.1, hpt_inr]
      have h2 : signCrossingPos (xw : ℝ) (-(dg : ℝ)) 2 = ⟨(xw : ℝ), -((dg + 2 : ℕ) : ℝ)⟩ := by
        apply Complex.ext
        · simp only [signCrossingPos_eq]
        · simp only [signCrossingPos_eq]; push_cast; ring
      rw [h2]
      exact Or.inl (.vert xw (dg + 2) (dg + 4)
        (isValidVert_chimneyWire A hne hcf hb.2.1
          (Or.inr (Or.inr (Or.inl ⟨g, hb.2.2.1, hb.2.2.2.1, Or.inr ⟨rfl, rfl⟩⟩)))))
    · -- `p = 3`: `(xw - 4, -dg) ↔ (xw - 2, -dg)`
      rw [hpt_cr.2.2.2, hpt_inr]
      have h3 : signCrossingPos (xw : ℝ) (-(dg : ℝ)) 3 = ⟨((xw - 2 : ℕ) : ℝ), -(dg : ℝ)⟩ := by
        apply Complex.ext
        · simp only [signCrossingPos_eq]; rw [Nat.cast_sub (by omega)]; norm_num
        · simp only [signCrossingPos_eq]
      rw [h3]
      exact Or.inl (.horizBar g (xw - 4) (xw - 2)
        (isValidHorizBar_in_crossBlock A hb.1 (Or.inl ⟨dx, hb.2.1, Or.inl ⟨rfl, rfl⟩⟩)))
  cases u with
  | inr ip =>
    cases v with
    | inr jq =>
      rcases ip with ⟨i, p⟩; rcases jq with ⟨j, q⟩
      obtain ⟨rfl, hsg⟩ := hadj
      exact Or.inl (.crossInt i p q hsg)
    | inl a =>
      rcases ip with ⟨i, p⟩
      exact (hport a i p hadj.symm).symm
  | inl a =>
    cases v with
    | inr ip =>
      rcases ip with ⟨i, p⟩
      exact hport a i p hadj
    | inl b =>
      obtain ⟨hsub, hno_cr⟩ := hadj
      have hadj_iff := (rbSubdivGraph_adj_iff A a b).mp hsub
      rw [hasSubEdge_eq_true_iff] at hadj_iff
      obtain ⟨_, e, he_mem, hpue⟩ := hadj_iff
      simp only [rbSubEdges_eq] at he_mem
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he_mem
      obtain ⟨r, hr, k, hk, rfl⟩ := he_mem
      dsimp only at hpue
      simp only [pairUnorderedEq_eq] at hpue
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpue
      -- WLOG `a.1 = rbPathVertId n E r k` and `b.1 = rbPathVertId n E r (k + 1)`
      suffices hdir : ∀ (a' b' : Fin (rbVertCount A)),
          (∀ cr ∈ rbCrossingsFin A, s(a', b') ≠ s(cr.1.1, cr.1.2) ∧ s(a', b') ≠ s(cr.2.1, cr.2.2)) →
          a'.1 = rbPathVertId A.length E r k →
          b'.1 = rbPathVertId A.length E r (k + 1) →
          RBEdgeDir A (rbPt A (Sum.inl a')) (rbPt A (Sum.inl b')) ∨
          RBEdgeDir A (rbPt A (Sum.inl b')) (rbPt A (Sum.inl a')) by
        rcases hpue with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hdir a b hno_cr ha hb
        · exact (hdir b a (fun cr hcr ↦ by rw [Sym2.eq_swap]; exact hno_cr cr hcr) hb ha).symm
      intro a' b' hno_cr' ha' hb'
      have hE_eq : edgeListRaw A = E := rfl
      have hm_eq : E.length = m := rfl
      set L := rbEdgeInternals A.length E r
      have hL_ne : L ≠ [] := by
        simp only [L, rbEdgeInternals_eq]
        exact List.append_ne_nil_of_left_ne_nil
          (List.append_ne_nil_of_left_ne_nil (rbLegUpPts_ne_nil _ _ _) _) _
      have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
      have hpt_idx : ∀ (x : Fin (rbVertCount A)) (j : ℕ) (hj : j < L.length),
          x.1 = rbEdgeOffset A.length E r + j →
          rbPt A (Sum.inl x) = ⟨((L[j]'hj).1.1 : ℝ), -((L[j]'hj).1.2 : ℝ)⟩ := by
        intro x j hj hx
        have hnot : ¬ x.1 < A.length := by simp only [rbEdgeOffset_eq] at hx; omega
        simp only [rbPt_inl, hnot, ↓reduceDIte]
        have hsub_eq : x.1 - A.length = rbEdgeOffset A.length E r - A.length + j := by
          simp only [rbEdgeOffset_eq] at hx ⊢; omega
        have hget := (rbAllInternals_getElem_of_edge A.length E hr hj).2
        have hlt_x : x.1 - A.length < (rbAllInternals A.length E).length := by
          have := x.2; simp only [rbVertCount_eq] at this; simp only [hE_eq] at this; omega
        have hidx_eq : (rbAllInternals A.length E)[x.1 - A.length]'hlt_x = L[j]'hj := by
          simp only [hsub_eq]; exact hget
        rw [hidx_eq]
      have hEr_lt : (E.getD r (0, 0)).1 < A.length ∧ (E.getD r (0, 0)).2 < A.length := by
        rw [List.getD_eq_getElem _ _ hr]
        have := (mem_edgeListRaw_iff A _).mp (List.getElem_mem hr)
        exact ⟨this.1, this.2.1⟩
      by_cases hk0 : k = 0
      · -- Left fan edge: `(E[r].1)` to `(rbXStart m (rbColL E r), rbDTrack m)`
        subst hk0
        have ha_eq : a'.1 = (E.getD r (0, 0)).1 := by simpa [rbPathVertId_eq] using ha'
        have hb_eq : b'.1 = rbEdgeOffset A.length E r + 0 := by
          have hL_ne' : rbEdgeInternals A.length E r ≠ [] := hL_ne
          simpa [rbPathVertId_eq, hL_ne'] using hb'
        have hpa : rbPt A (Sum.inl a') =
            ⟨(((2 * m * (E.getD r (0, 0)).1 + m) * rbWidth m : ℕ) : ℝ), -(rbDBot m : ℝ)⟩ := by
          have hlt : a'.1 < A.length := ha_eq ▸ hEr_lt.1
          simp only [rbPt_inl, hlt, ↓reduceDIte]
          simp only [ha_eq, hE_eq, hm_eq]
        have hpb : rbPt A (Sum.inl b') = ⟨(rbXStart m (rbColL E r) : ℝ), -(rbDTrack m : ℝ)⟩ := by
          rw [hpt_idx b' 0 hL_pos hb_eq]
          have hhd : L[0]'hL_pos = ((rbXStart m (rbColL E r), rbDTrack m), false) := by
            rw [← List.head_eq_getElem_zero hL_ne]
            have h1 : rbLegUpPts E (rbColL E r) r ≠ [] := rbLegUpPts_ne_nil _ _ _
            have h12 : rbLegUpPts E (rbColL E r) r ++ rbBarMidPts A.length E r ≠ [] :=
              List.append_ne_nil_of_left_ne_nil h1 _
            simp only [L, rbEdgeInternals_eq, List.head_append_of_ne_nil h12,
              List.head_append_of_ne_nil h1, rbLegUpPts_head, hm_eq]
          rw [hhd]
        rw [hpa, hpb]
        exact Or.inl (.fan (E.getD r (0, 0)).1 (rbColL E r) hEr_lt.1
          (by simp only [rbColL_eq]; simp only [hE_eq, hm_eq] at hr ⊢; nlinarith)
          (by simp only [rbColL_eq]; simp only [hE_eq, hm_eq] at hr ⊢; nlinarith))
      · by_cases hkl : k = L.length
        · -- Right fan edge: `(rbXStart m (rbColR E r), rbDTrack m)` to `(E[r].2)`
          subst hkl
          have ha_eq : a'.1 = rbEdgeOffset A.length E r + (L.length - 1) := by
            simpa [rbPathVertId_eq, L, hk0] using ha'
          have hb_eq : b'.1 = (E.getD r (0, 0)).2 := by
            have h1 : ¬ L.length + 1 = 0 := by omega
            simpa [rbPathVertId_eq, L, h1] using hb'
          have hpa : rbPt A (Sum.inl a') = ⟨(rbXStart m (rbColR E r) : ℝ), -(rbDTrack m : ℝ)⟩ := by
            rw [hpt_idx a' (L.length - 1) (by omega) ha_eq]
            have hgl : L[L.length - 1]'(by omega) =
                ((rbXStart m (rbColR E r), rbDTrack m), false) := by
              rw [← List.getLast_eq_getElem hL_ne]
              have hR_ne : (rbLegUpPts E (rbColR E r) r).reverse ≠ [] :=
                List.reverse_ne_nil_iff.mpr (rbLegUpPts_ne_nil _ _ _)
              simp only [L, rbEdgeInternals_eq, List.getLast_append_of_ne_nil _ hR_ne,
                List.getLast_reverse, rbLegUpPts_head, hm_eq]
            rw [hgl]
          have hpb : rbPt A (Sum.inl b') =
              ⟨(((2 * m * (E.getD r (0, 0)).2 + m) * rbWidth m : ℕ) : ℝ), -(rbDBot m : ℝ)⟩ := by
            have hlt : b'.1 < A.length := hb_eq ▸ hEr_lt.2
            simp only [rbPt_inl, hlt, ↓reduceDIte]
            simp only [hb_eq, hE_eq, hm_eq]
          rw [hpa, hpb]
          exact Or.inr (.fan (E.getD r (0, 0)).2 (rbColR E r) hEr_lt.2
            (by simp only [rbColR_eq]; simp only [hE_eq, hm_eq] at hr ⊢; nlinarith)
            (by simp only [rbColR_eq]; simp only [hE_eq, hm_eq] at hr ⊢; nlinarith))
        · -- Internal consecutive edge: `0 < k < L.length`
          have hk_lt : k < L.length := by omega
          have ha_eq : a'.1 = rbEdgeOffset A.length E r + (k - 1) := by
            have hne_end : k ≠ L.length + 1 := by omega
            simpa [rbPathVertId_eq, L, hk0, hne_end] using ha'
          have hb_eq : b'.1 = rbEdgeOffset A.length E r + k := by
            have h1 : k + 1 ≠ 0 := by omega
            simpa [rbPathVertId_eq, L, h1, hkl] using hb'
          set t₁ := L[k - 1]'(by omega)
          set t₂ := L[k]'hk_lt
          have hpa : rbPt A (Sum.inl a') = ⟨(t₁.1.1 : ℝ), -(t₁.1.2 : ℝ)⟩ :=
            hpt_idx a' (k - 1) (by omega) ha_eq
          have hpb : rbPt A (Sum.inl b') = ⟨(t₂.1.1 : ℝ), -(t₂.1.2 : ℝ)⟩ :=
            hpt_idx b' k hk_lt hb_eq
          have hcp : ConsecPair L t₁ t₂ :=
            ⟨k - 1, by omega, rfl, by congr 1; omega⟩
          have hnocr_v : ∀ c f g dx, (((c, f), g), dx) ∈ rbCrMeta A →
              ¬ ((t₁.1.1 = rbXBase m c f + dx ∧ t₂.1.1 = rbXBase m c f + dx) ∧
                 ((t₁.1.2 = rbDBar m g + 4 ∧ t₂.1.2 = rbDBar m g - 4) ∨
                  (t₁.1.2 = rbDBar m g - 4 ∧ t₂.1.2 = rbDBar m g + 4))) := by
            rintro c f g dx hq ⟨⟨hx1, hx2⟩, ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩⟩
            · obtain ⟨cr, hcr, heq⟩ := not_survive_crossing_vert A hne hq
                (hpb.trans (by rw [hx2, hd2])) (hpa.trans (by rw [hx1, hd1]))
              exact (hno_cr' cr hcr).1 (by rw [Sym2.eq_swap]; exact heq)
            · obtain ⟨cr, hcr, heq⟩ := not_survive_crossing_vert A hne hq
                (hpa.trans (by rw [hx1, hd1])) (hpb.trans (by rw [hx2, hd2]))
              exact (hno_cr' cr hcr).1 heq
          have hnocr_h : ∀ c f g dx, (((c, f), g), dx) ∈ rbCrMeta A →
              ¬ (t₁.1.1 = rbXBase m c f + dx - 4 ∧ t₂.1.1 = rbXBase m c f + dx + 4 ∧
                 t₁.1.2 = rbDBar m g ∧ t₂.1.2 = rbDBar m g) := by
            intro c f g dx hq ⟨hx1, hx2, hd1, hd2⟩
            obtain ⟨cr, hcr, heq⟩ := not_survive_crossing_horiz A hne hq
              (hpa.trans (by rw [hx1, hd1])) (hpb.trans (by rw [hx2, hd2]))
            exact (hno_cr' cr hcr).2 heq
          rw [hpa, hpb]
          -- Decompose `L = legL ++ barMid ++ legR.reverse`
          simp only [L, rbEdgeInternals_eq] at hcp
          set legL := rbLegUpPts E (rbColL E r) r
          set legR := rbLegUpPts E (rbColR E r) r
          set barMid := rbBarMidPts A.length E r
          have hcolL_act : rbIsActiveLeg E (rbColL E r) = true :=
            (rbIsActiveLeg_iff A _).mpr ⟨r, hr, Or.inl rfl⟩
          have hcolR_act : rbIsActiveLeg E (rbColR E r) = true :=
            (rbIsActiveLeg_iff A _).mpr ⟨r, hr, Or.inr rfl⟩
          have hblocks_eq : barMid = (rbBarBlocks A.length E r).flatMap id :=
            rbBarMidPts_eq_flatten_blocks A.length E r
          have hbounds_eq := rbBarBlockBounds_eq_map A.length E r
          have hstrict := rbBarBlockBounds_strict A hr
          dsimp only at hstrict
          simp only [hE_eq] at hstrict
          rcases consecPair_append hcp with hLB | hRrev | ⟨_, _, hLB_last, hRrev_head⟩
          · rcases consecPair_append hLB with hLcp | hBcp | ⟨_, hB_ne, hL_last, hB_head⟩
            · -- Left leg `rbLegUpPts E (rbColL E r) r`
              exact rbLegUpPts_consecPair_classify A hne hr (rbColL_lt_bound A hr) hcolL_act
                (rbColL_mod E hr) hLcp (fun f g dx hq ↦ hnocr_v (rbColL E r) f g dx hq)
            · -- Inside `barMid`
              rw [hblocks_eq] at hBcp
              rcases consecPair_flatMap (fun blk hblk ↦ rbBarBlocks_ne_nil _ _ _ blk hblk) hBcp with
                ⟨blk, hblk_mem, hblk_cp⟩ | ⟨i, hi1, hl, hh⟩
              · -- Inside a single bar block (crossing block or detour block)
                unfold rbBarBlocks at hblk_mem
                simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_append,
                  List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at hblk_mem
                obtain ⟨c, ⟨hc_lt, ⟨hcL, hcR⟩, hc_act⟩, ⟨f, ⟨hf_mem, hfr⟩, rfl⟩ | hdet⟩ := hblk_mem
                · -- Inside `rbBarCrossBlock m c f r`
                  have htr : ((c, f), r) ∈ rbCrossingTriples A.length E := by
                    simp only [rbCrossingTriples_eq]
                    simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
                      Bool.and_eq_true, decide_eq_true_eq]
                    exact ⟨c, ⟨hc_lt, hc_act⟩, f, hf_mem, r, ⟨hr, ⟨hfr, hcL⟩, hcR⟩, rfl⟩
                  have hcr_m : ∀ dx ∈ ({0, 16, 32, 48} : Set ℕ),
                      (((c, f), r), dx) ∈ rbCrMeta A := by
                    intro dx hdx; simp only [rbCrMeta_eq]
                    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
                    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
                    exact ⟨((c, f), r), htr, by rcases hdx with rfl | rfl | rfl | rfl <;> simp⟩
                  simp only [rbBarCrossBlock_eq] at hblk_cp
                  rcases hblk_cp with ⟨j, hj, ht1, ht2⟩
                  simp only [List.length_cons, List.length_nil] at hj
                  have hj_lt : j < 7 := by omega
                  rw [← ht1, ← ht2]
                  interval_cases j
                  · exfalso
                    exact hnocr_h c f r 0 (hcr_m 0 (by simp))
                      ⟨by simp only [← ht1, List.getElem_cons_zero, Nat.add_zero, hm_eq],
                        by simp only [← ht2, List.getElem_cons_succ, List.getElem_cons_zero,
                          Nat.add_zero, hm_eq],
                        by rw [← ht1]; rfl, by rw [← ht2]; rfl⟩
                  · exact Or.inl (.horizBar r (rbXBase m c f + 4) (rbXBase m c f + 12)
                      (isValidHorizBar_in_crossBlock A htr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
                  · exfalso
                    exact hnocr_h c f r 16 (hcr_m 16 (by simp))
                      ⟨(by simp only [← ht1, List.getElem_cons_succ, List.getElem_cons_zero, hm_eq]
                           omega),
                        by simp only [← ht2, List.getElem_cons_succ, List.getElem_cons_zero, hm_eq],
                        by rw [← ht1]; rfl, by rw [← ht2]; rfl⟩
                  · exact Or.inl (.horizBar r (rbXBase m c f + 20) (rbXBase m c f + 28)
                      (isValidHorizBar_in_crossBlock A htr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
                  · exfalso
                    exact hnocr_h c f r 32 (hcr_m 32 (by simp))
                      ⟨(by simp only [← ht1, List.getElem_cons_succ, List.getElem_cons_zero, hm_eq]
                           omega),
                        by simp only [← ht2, List.getElem_cons_succ, List.getElem_cons_zero, hm_eq],
                        by rw [← ht1]; rfl, by rw [← ht2]; rfl⟩
                  · exact Or.inl (.horizBar r (rbXBase m c f + 36) (rbXBase m c f + 44)
                      (isValidHorizBar_in_crossBlock A htr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
                  · exfalso
                    exact hnocr_h c f r 48 (hcr_m 48 (by simp))
                      ⟨(by simp only [← ht1, List.getElem_cons_succ, List.getElem_cons_zero, hm_eq]
                           omega),
                        by simp only [← ht2, List.getElem_cons_succ, List.getElem_cons_zero, hm_eq],
                        by rw [← ht1]; rfl, by rw [← ht2]; rfl⟩
                · -- Inside `rbBarDetourBlock m c r`
                  split_ifs at hdet with hcond
                  · simp only [List.mem_singleton] at hdet; subst hdet
                    have hcf : (c, r) ∈ rbActiveChimneys A :=
                      (mem_rbActiveChimneys_iff A (c, r)).mpr ⟨hc_lt, hc_act,
                        (mem_rbLegChimneys_iff E c (c % m) r).mpr ⟨hcond.2, hcL, hcond.1⟩⟩
                    exact rbBarDetourBlock_consecPair_classify A hne hcf hblk_cp
                      (fun h dx hq ↦ hnocr_v c r h dx hq)
                  · simp at hdet
              · -- Between block `i` and block `i + 1` in `rbBarBlocks`
                have hd1 :=
                  (rbBarBlocks_head_getLast_d A.length E r
                    (List.getElem_mem (n := i) (by omega))).2
                have hd2 := (rbBarBlocks_head_getLast_d A.length E r (List.getElem_mem hi1)).1
                rw [hl] at hd1; rw [hh] at hd2
                have hlen_b : (rbBarBlockBounds A.length E r).length =
                    (rbBarBlocks A.length E r).length := by rw [hbounds_eq, List.length_map]
                have hbi : (rbBarBlockBounds A.length E r)[i]'(by omega) =
                    (((rbBarBlocks A.length E r)[i]'(by omega)).head
                      (rbBarBlocks_ne_nil _ _ _ _ (List.getElem_mem _)) |>.1.1,
                     t₁.1.1) := by
                  rw [List.getElem_of_eq hbounds_eq, List.getElem_map]
                  have hne_i := rbBarBlocks_ne_nil A.length E r _
                    (List.getElem_mem (n := i) (by omega))
                  split
                  · rename_i h; exact (hne_i h).elim
                  · simp only [hl]
                have hbi1 : (rbBarBlockBounds A.length E r)[i + 1]'(by omega) =
                    (t₂.1.1,
                     ((rbBarBlocks A.length E r)[i + 1]'hi1).getLast
                      (rbBarBlocks_ne_nil _ _ _ _ (List.getElem_mem _)) |>.1.1) := by
                  rw [List.getElem_of_eq hbounds_eq, List.getElem_map]
                  have hne_i1 := rbBarBlocks_ne_nil A.length E r _ (List.getElem_mem hi1)
                  split
                  · rename_i h; exact (hne_i1 h).elim
                  · simp only [hh]
                have hpw := List.pairwise_iff_getElem.mp hstrict.2
                have hlt12 : t₁.1.1 < t₂.1.1 := by
                  have := hpw i (i + 1) (by omega) (by omega) (by omega)
                  rw [hbi, hbi1] at this; exact this
                have hL1 : rbXEnd E (rbColL E r) r ≤ t₁.1.1 := by
                  have := hstrict.1 _ (List.getElem_mem (l := rbBarBlockBounds A.length E r)
                    (n := i) (by omega))
                  rw [hbi] at this; omega
                have hR2 : t₂.1.1 ≤ rbXEnd E (rbColR E r) r := by
                  have := hstrict.1 _ (List.getElem_mem (l := rbBarBlockBounds A.length E r)
                    (n := i + 1) (by omega))
                  rw [hbi1] at this; omega
                have havoid : ∀ p ∈ rbBarBlockBounds A.length E r, t₂.1.1 ≤ p.1 ∨ p.2 ≤ t₁.1.1 := by
                  intro p hp
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
                  by_cases hji : j ≤ i
                  · right
                    rcases eq_or_lt_of_le hji with rfl | hlt_ji
                    · rw [hbi]
                    · have := hpw j i hj (by omega) hlt_ji
                      have h1 := hstrict.1 _ (List.getElem_mem (l := rbBarBlockBounds A.length E r)
                        (n := i) (by omega))
                      rw [hbi] at this h1; omega
                  · left
                    rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt_ij
                    · rw [hbi1]
                    · have := hpw (i + 1) j (by omega) hj hlt_ij
                      have h1 := hstrict.1 _ (List.getElem_mem (l := rbBarBlockBounds A.length E r)
                        (n := i + 1) (by omega))
                      rw [hbi1] at this h1; omega
                rw [hd1, hd2]
                exact Or.inl (.horizBar r t₁.1.1 t₂.1.1
                  (isValidHorizBar_of_avoid_blocks A hr hL1 hlt12 hR2 havoid))
            · -- From `legL.getLast` (`rbXEnd (colL r)`) to `barMid.head`
              rw [rbLegUpPts_getLast] at hL_last
              have hblks_ne : rbBarBlocks A.length E r ≠ [] := by
                intro h; rw [hblocks_eq, h] at hB_ne; exact hB_ne rfl
              have hfm_ne : (rbBarBlocks A.length E r).flatMap id ≠ [] := hblocks_eq ▸ hB_ne
              have hB_hd : barMid.head hB_ne =
                  ((rbBarBlocks A.length E r).head hblks_ne).head
                    (rbBarBlocks_ne_nil _ _ _ _ (List.head_mem hblks_ne)) := by
                simp only [hblocks_eq]
                exact head_flatMap hblks_ne
                  (fun blk hblk ↦ rbBarBlocks_ne_nil _ _ _ blk hblk) hfm_ne
              rw [hB_hd] at hB_head
              have hd2 := (rbBarBlocks_head_getLast_d A.length E r (List.head_mem hblks_ne)).1
              rw [hB_head] at hd2
              have hlen_pos : 0 < (rbBarBlockBounds A.length E r).length := by
                rw [hbounds_eq, List.length_map]; exact List.length_pos_of_ne_nil hblks_ne
              have hb0 : (rbBarBlockBounds A.length E r)[0]'hlen_pos =
                  (t₂.1.1,
                   ((rbBarBlocks A.length E r).head hblks_ne).getLast
                    (rbBarBlocks_ne_nil _ _ _ _ (List.head_mem hblks_ne)) |>.1.1) := by
                rw [List.getElem_of_eq hbounds_eq, List.getElem_map]
                have hne0 := rbBarBlocks_ne_nil A.length E r _ (List.head_mem hblks_ne)
                rw [← List.head_eq_getElem_zero hblks_ne]
                split
                · rename_i h; exact (hne0 h).elim
                · simp only [hB_head]
              have h0b := hstrict.1 _ (List.getElem_mem hlen_pos)
              rw [hb0] at h0b
              have havoid : ∀ p ∈ rbBarBlockBounds A.length E r,
                  t₂.1.1 ≤ p.1 ∨ p.2 ≤ rbXEnd E (rbColL E r) r := by
                intro p hp
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
                left
                by_cases hj0 : j = 0
                · subst hj0; rw [hb0]
                · have := (List.pairwise_iff_getElem.mp hstrict.2) 0 j hlen_pos hj (by omega)
                  rw [hb0] at this; omega
              rw [← hL_last, hd2]
              exact Or.inl (.horizBar r (rbXEnd E (rbColL E r) r) t₂.1.1
                (isValidHorizBar_of_avoid_blocks A hr le_rfl h0b.1
                  (by simp only [hE_eq]; omega) havoid))
          · -- Right leg reversed `(rbLegUpPts E (rbColR E r) r).reverse`
            exact (rbLegUpPts_consecPair_classify A hne hr (rbColR_lt_bound A hr) hcolR_act
              (rbColR_mod E hr) (consecPair_reverse hRrev)
              (fun f g dx hq ⟨hx, hd⟩ ↦ hnocr_v (rbColR E r) f g dx hq
                ⟨⟨hx.2, hx.1⟩, hd.symm.imp (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩)⟩)).symm
          · -- From `(legL ++ barMid).getLast` to `legR.reverse.head = (rbXEnd (colR r), dr)`
            rw [List.head_reverse, rbLegUpPts_getLast] at hRrev_head
            by_cases hB_emp : barMid = []
            · simp only [hB_emp, List.append_nil] at hLB_last
              dsimp only [legL] at hLB_last
              rw [rbLegUpPts_getLast] at hLB_last
              have hlt : rbXEnd E (rbColL E r) r < rbXEnd E (rbColR E r) r := by
                have h1 := (rbXEnd_bounds hr (c := rbColL E r)).2
                have h2 := (rbXEnd_bounds hr (c := rbColR E r)).1
                have hcol := rbColL_lt_rbColR A hr
                simp only [hE_eq, hm_eq] at h1 h2 hcol
                have hW : (rbColL E r + 1) * rbWidth m ≤ rbColR E r * rbWidth m :=
                  Nat.mul_le_mul_right _ hcol
                omega
              have hbb_nil : rbBarBlockBounds A.length E r = [] := by
                rw [hbounds_eq]
                have : rbBarBlocks A.length E r = [] := by
                  cases hb : rbBarBlocks A.length E r with
                  | nil => rfl
                  | cons hd tl =>
                    exfalso
                    have := rbBarBlocks_ne_nil A.length E r hd (by rw [hb]; simp)
                    rw [hblocks_eq, hb, List.flatMap_cons] at hB_emp
                    exact this (List.append_eq_nil_iff.mp hB_emp).1
                simp [this]
              rw [← hLB_last, ← hRrev_head]
              exact Or.inl (.horizBar r (rbXEnd E (rbColL E r) r) (rbXEnd E (rbColR E r) r)
                (isValidHorizBar_of_avoid_blocks A hr le_rfl hlt le_rfl
                  (fun p hp ↦ by rw [hbb_nil] at hp; simp at hp)))
            · rw [List.getLast_append_of_ne_nil _ hB_emp] at hLB_last
              have hblks_ne : rbBarBlocks A.length E r ≠ [] := by
                intro h; rw [hblocks_eq, h] at hB_emp; exact hB_emp rfl
              have hfm_ne : (rbBarBlocks A.length E r).flatMap id ≠ [] := hblocks_eq ▸ hB_emp
              have hB_gl : barMid.getLast hB_emp =
                  ((rbBarBlocks A.length E r).getLast hblks_ne).getLast
                    (rbBarBlocks_ne_nil _ _ _ _ (List.getLast_mem hblks_ne)) := by
                simp only [hblocks_eq]
                exact getLast_flatMap hblks_ne
                  (fun blk hblk ↦ rbBarBlocks_ne_nil _ _ _ blk hblk) hfm_ne
              rw [hB_gl] at hLB_last
              have hd1 := (rbBarBlocks_head_getLast_d A.length E r (List.getLast_mem hblks_ne)).2
              rw [hLB_last] at hd1
              have hlen_pos : 0 < (rbBarBlockBounds A.length E r).length := by
                rw [hbounds_eq, List.length_map]; exact List.length_pos_of_ne_nil hblks_ne
              set lastIdx := (rbBarBlockBounds A.length E r).length - 1
              have hlast_eq : (rbBarBlockBounds A.length E r)[lastIdx]'(by omega) =
                  (((rbBarBlocks A.length E r).getLast hblks_ne).head
                    (rbBarBlocks_ne_nil _ _ _ _ (List.getLast_mem hblks_ne)) |>.1.1,
                   t₁.1.1) := by
                rw [List.getElem_of_eq hbounds_eq, List.getElem_map]
                have hneL := rbBarBlocks_ne_nil A.length E r _ (List.getLast_mem hblks_ne)
                have hlen_m : lastIdx = (rbBarBlocks A.length E r).length - 1 := by
                  simp [lastIdx, hbounds_eq]
                have hblks_pos : 0 < (rbBarBlocks A.length E r).length :=
                  List.length_pos_of_ne_nil hblks_ne
                have hge_last : (rbBarBlocks A.length E r)[lastIdx]'(by omega) =
                    (rbBarBlocks A.length E r).getLast hblks_ne := by
                  rw [List.getLast_eq_getElem]; congr 1
                rw [hge_last]
                split
                · rename_i h; exact (hneL h).elim
                · simp only [hLB_last]
              have hLb := hstrict.1 _ (List.getElem_mem (n := lastIdx) (by omega))
              rw [hlast_eq] at hLb
              have havoid : ∀ p ∈ rbBarBlockBounds A.length E r,
                  rbXEnd E (rbColR E r) r ≤ p.1 ∨ p.2 ≤ t₁.1.1 := by
                intro p hp
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
                right
                by_cases hjl : j = lastIdx
                · subst hjl; rw [hlast_eq]
                · have := (List.pairwise_iff_getElem.mp hstrict.2) j lastIdx hj (by omega)
                    (by omega)
                  rw [hlast_eq] at this; omega
              rw [hd1, ← hRrev_head]
              exact Or.inl (.horizBar r t₁.1.1 (rbXEnd E (rbColR E r) r)
                (isValidHorizBar_of_avoid_blocks A hr (by simp only [hE_eq]; omega)
                  hLb.2.2 le_rfl havoid))

end EdgeClassify

end Papers.arxiv_2108_12879
