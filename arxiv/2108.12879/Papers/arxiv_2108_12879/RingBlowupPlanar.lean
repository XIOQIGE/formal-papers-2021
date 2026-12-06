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

public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.HalfPlane
public import Papers.arxiv_2108_12879.RingBlowupPoints

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Straight-Line Planarity of the Chimney Layout Reduct (Lemma 9)

This module defines the reduct graph `rbReductGraph A` on `Set.range (rbPt A)` and its ordered
outer-face boundary list `rbBoundaryVerts A hne`, classifies every straight-line edge into seven
geometric classes (`fan`, `boundary`, `topSlant`, `crossInt`, `horizTurn`, `horizBar`, `vert`),
and proves:

1. `rbReductGraph_isPlanarDrawing`: `Subtype.val` and straight-line segments give a planar drawing
   of `rbReductGraph A` in the closed lower half-plane `{z : ℂ | z.im ≤ 0}`.
2. `rbReductGraph_boundary_adj`: any edge of `rbReductGraph A` between two boundary vertices is
   cyclically adjacent in `rbBoundaryVerts A hne`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph Complex Set

/-! ### 1. Reduct Graph, Boundary Vertices, and Segment / List Helpers -/

section ReductDefs

/-- The reduct graph `Q_hat` on `Set.range (rbPt A)` obtained by projecting every edge of
`replaceCrossingsGraph (rbSubdivGraph A) (rbCrossingsFin A)` along `rbPt A` (deleting zero-length
edges between merged twin boundary vertices). -/
@[expose] noncomputable def rbReductGraph (A : UnweightedGraph) :
    SimpleGraph (Set.range (rbPt A)) where
  Adj w₁ w₂ := w₁ ≠ w₂ ∧
    ∃ u v, (replaceCrossingsGraph (rbSubdivGraph A) (rbCrossingsFin A)).Adj u v ∧
      rbPt A u = w₁.1 ∧ rbPt A v = w₂.1
  symm := ⟨fun _ _ ⟨hne, u, v, hadj, hu, hv⟩ ↦ ⟨hne.symm, v, u, hadj.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Ordered boundary vertex list `B` of `rbReductGraph A` along `{z : ℂ | z.im = 0}`. -/
@[expose] noncomputable def rbBoundaryVerts (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false) : List (Set.range (rbPt A)) :=
  (rbBoundaryPts A).pmap (fun z hz ↦ ⟨z, hz⟩) (fun _ hz ↦ rbBoundaryPts_subset_range A hne hz)

theorem mem_rbBoundaryVerts_iff (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (w : Set.range (rbPt A)) :
    w ∈ rbBoundaryVerts A hne ↔ w.1 ∈ rbBoundaryPts A := by
  simp only [rbBoundaryVerts, List.mem_pmap]
  exact ⟨fun ⟨_, h, heq⟩ ↦ heq ▸ h, fun h ↦ ⟨w.1, h, rfl⟩⟩

theorem rbBoundaryVerts_im (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {w : Set.range (rbPt A)} (hw : w ∈ rbBoundaryVerts A hne) : w.1.im = 0 :=
  rbBoundaryPts_im A ((mem_rbBoundaryVerts_iff A hne w).mp hw)

theorem rbBoundaryVerts_mono (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (i j : Fin (rbBoundaryVerts A hne).length) (hij : i < j) :
    ((rbBoundaryVerts A hne)[i]).1.re < ((rbBoundaryVerts A hne)[j]).1.re := by
  have hpw := List.pairwise_iff_getElem.mp (rbBoundaryPts_mono A)
  have hlen : (rbBoundaryVerts A hne).length = (rbBoundaryPts A).length := List.length_pmap
  have h1 : ((rbBoundaryVerts A hne)[i]).1 = (rbBoundaryPts A)[i.1]'(by omega) := by
    change ((rbBoundaryVerts A hne)[i.1]'i.2).1 = _
    simp only [rbBoundaryVerts, List.getElem_pmap]
  have h2 : ((rbBoundaryVerts A hne)[j]).1 = (rbBoundaryPts A)[j.1]'(by omega) := by
    change ((rbBoundaryVerts A hne)[j.1]'j.2).1 = _
    simp only [rbBoundaryVerts, List.getElem_pmap]
  rw [h1, h2]
  exact hpw i.1 j.1 (by omega) (by omega) hij

theorem rbIntVert_im_neg (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (w : Set.range (rbPt A)) (hw : w ∉ rbBoundaryVerts A hne) : w.1.im < 0 := by
  obtain ⟨v, hv⟩ := w.2
  have h0 : w.1.im ≠ 0 := by
    intro h
    apply hw
    rw [mem_rbBoundaryVerts_iff, ← hv, ← rbPt_im_eq_zero_iff_mem_boundary A hne v, hv]
    exact h
  rcases (rbPt_im_eq_zero_iff A hne v).2 with h1 | h2
  · exact (h0 (hv ▸ h1)).elim
  · rw [← hv]; linarith

theorem segment_image_Ioo_symm (z₁ z₂ : ℂ) :
    (_root_.Path.segment z₂ z₁) '' Ioo (0 : unitInterval) 1 =
      (_root_.Path.segment z₁ z₂) '' Ioo (0 : unitInterval) 1 := by
  ext z
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    refine ⟨⟨1 - (t : ℝ), by linarith, by linarith⟩, ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith,
      by change 1 - (t : ℝ) < 1; linarith⟩, ?_⟩
    apply Complex.ext
    · rw [segment_re, segment_re]; dsimp only; ring
    · rw [segment_im, segment_im]; dsimp only; ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    refine ⟨⟨1 - (t : ℝ), by linarith, by linarith⟩, ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith,
      by change 1 - (t : ℝ) < 1; linarith⟩, ?_⟩
    apply Complex.ext
    · rw [segment_re, segment_re]; dsimp only; ring
    · rw [segment_im, segment_im]; dsimp only; ring

theorem signCrossingPos_vertex_notMem_Ioo (x₀ y₀ : ℝ) {p q r : Fin 6}
    (h : signCrossingGadget.Adj p q) :
    signCrossingPos x₀ y₀ r ∉
      (_root_.Path.segment (signCrossingPos x₀ y₀ p) (signCrossingPos x₀ y₀ q)) ''
        Ioo (0 : unitInterval) 1 := by
  rintro ⟨t, ht, heq⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  rw [segment_re] at hre
  rw [segment_im] at him
  fin_cases p <;> fin_cases q
  all_goals first
    | (exfalso; revert h; decide)
    | (fin_cases r <;> simp only [signCrossingPos_eq] at hre him <;> nlinarith)

/-- Consecutive elements `(x, y)` in a list `l`. -/
@[expose] def ConsecPair {α : Type*} (l : List α) (x y : α) : Prop :=
  ∃ (j : ℕ) (h : j + 1 < l.length), l[j]'(by omega) = x ∧ l[j + 1]'h = y

theorem consecPair_append {α : Type*} {l₁ l₂ : List α} {x y : α} :
    ConsecPair (l₁ ++ l₂) x y →
      ConsecPair l₁ x y ∨ ConsecPair l₂ x y ∨
      (∃ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁.getLast h₁ = x ∧ l₂.head h₂ = y) := by
  rintro ⟨j, hj, h1, h2⟩
  rw [List.length_append] at hj
  by_cases hlt : j + 1 < l₁.length
  · left
    refine ⟨j, hlt, ?_, ?_⟩
    · rwa [List.getElem_append_left (by omega)] at h1
    · rwa [List.getElem_append_left hlt] at h2
  · by_cases hge : l₁.length ≤ j
    · right; left
      refine ⟨j - l₁.length, by omega, ?_, ?_⟩
      · rwa [List.getElem_append_right hge] at h1
      · have : j + 1 - l₁.length = j - l₁.length + 1 := by omega
        rw [List.getElem_append_right (by omega)] at h2
        simpa [this] using h2
    · right; right
      have hj_eq : j + 1 = l₁.length := by omega
      have hne1 : l₁ ≠ [] := by intro h; simp [h] at hj_eq
      have hne2 : l₂ ≠ [] := by intro h; simp [h] at hj; omega
      refine ⟨hne1, hne2, ?_, ?_⟩
      · rw [List.getLast_eq_getElem]
        rw [List.getElem_append_left (by omega)] at h1
        convert h1 using 2; omega
      · rw [List.head_eq_getElem_zero]
        rw [List.getElem_append_right (by omega)] at h2
        convert h2 using 2; omega

theorem consecPair_reverse {α : Type*} {l : List α} {x y : α} :
    ConsecPair l.reverse x y → ConsecPair l y x := by
  rintro ⟨j, hj, h1, h2⟩
  rw [List.length_reverse] at hj
  rw [List.getElem_reverse] at h1 h2
  refine ⟨l.length - 1 - (j + 1), by omega, ?_, ?_⟩
  · exact h2
  · convert h1 using 2; omega

theorem consecPair_flatMap {α β : Type*} {l : List α} {f : α → List β}
    (hne : ∀ a ∈ l, f a ≠ []) {x y : β} (h : ConsecPair (l.flatMap f) x y) :
    (∃ a ∈ l, ConsecPair (f a) x y) ∨
    (∃ (i : ℕ) (hi : i + 1 < l.length),
      (f (l[i]'(by omega))).getLast (hne _ (List.getElem_mem _)) = x ∧
      (f (l[i + 1]'hi)).head (hne _ (List.getElem_mem _)) = y) := by
  induction l with
  | nil =>
    rcases h with ⟨j, hj, _⟩
    simp at hj
  | cons a tl ih =>
    rw [List.flatMap_cons] at h
    rcases consecPair_append h with hfa | htl | ⟨h1, h2, hlast, hhead⟩
    · exact Or.inl ⟨a, List.mem_cons_self, hfa⟩
    · rcases ih (fun b hb ↦ hne b (List.mem_cons_of_mem _ hb)) htl with
        ⟨b, hb, hfb⟩ | ⟨i, hi, hl, hh⟩
      · exact Or.inl ⟨b, List.mem_cons_of_mem _ hb, hfb⟩
      · exact Or.inr ⟨i + 1, by simp; omega, by simpa using hl, by simpa using hh⟩
    · cases tl with
      | nil => simp at h2
      | cons b tl' =>
        right
        refine ⟨0, by simp, ?_, ?_⟩
        · simpa using hlast
        · simp only [List.flatMap_cons, List.head_append_of_ne_nil (hne b (by simp))] at hhead
          simpa using hhead

theorem getLast_flatMap {α β : Type*} {l : List α} {f : α → List β}
    (hl : l ≠ []) (hf : ∀ a ∈ l, f a ≠ []) (hfm : l.flatMap f ≠ []) :
    (l.flatMap f).getLast hfm = (f (l.getLast hl)).getLast (hf _ (List.getLast_mem hl)) := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      have htl_ne : (b :: tl') ≠ [] := List.cons_ne_nil _ _
      have hfm' : (b :: tl').flatMap f ≠ [] := by
        rw [List.flatMap_cons]
        exact List.append_ne_nil_of_left_ne_nil (hf b (by simp)) _
      have heq : ((a :: b :: tl').flatMap f).getLast hfm = ((b :: tl').flatMap f).getLast hfm' := by
        simp only [List.flatMap_cons]
        exact List.getLast_append_of_ne_nil _ hfm'
      rw [heq, ih htl_ne (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)) hfm']
      simp

theorem head_flatMap {α β : Type*} {l : List α} {f : α → List β}
    (hl : l ≠ []) (hf : ∀ a ∈ l, f a ≠ []) (hfm : l.flatMap f ≠ []) :
    (l.flatMap f).head hfm = (f (l.head hl)).head (hf _ (List.head_mem hl)) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a tl =>
    simp only [List.flatMap_cons, List.head_cons]
    exact List.head_append_of_ne_nil (hf a (by simp))

end ReductDefs

/-! ### 2. Crossing Coordinates and Bar Span Ordering -/

section CrossingsAndSpans

/-- `rbCrossings` is `List.map` over `rbCrMeta`. -/
private theorem rbCrossings_eq_map_rbCrMeta (A : UnweightedGraph) :
    rbCrossings A.length (edgeListRaw A) (rbAllInternals A.length (edgeListRaw A)) =
      (rbCrMeta A).map fun q ↦
        let m := (edgeListRaw A).length
        let allInt := rbAllInternals A.length (edgeListRaw A)
        let xw := rbXBase m q.1.1.1 q.1.1.2 + q.2
        let dg := rbDBar m q.1.2
        ((rbFindVert A.length allInt xw (dg - 4), rbFindVert A.length allInt xw (dg + 4)),
         (rbFindVert A.length allInt (xw + 4) dg, rbFindVert A.length allInt (xw - 4) dg)) := by
  simp only [rbCrossings_eq, rbCrMeta_eq]
  rw [List.map_flatMap]
  refine List.flatMap_congr fun t _ ↦ ?_
  simp [rbTripleCrossings_eq]

/-- If `((x, d), false)` appears in `rbAllInternals`, then `rbPt` at `rbFindVert` evaluates to
`(x, -d)`. -/
private theorem rbPt_of_eq_rbFindVert (A : UnweightedGraph) {a : Fin (rbVertCount A)} {x d : ℕ}
    (hmem : ((x, d), false) ∈ rbAllInternals A.length (edgeListRaw A))
    (ha : a.1 = rbFindVert A.length (rbAllInternals A.length (edgeListRaw A)) x d) :
    rbPt A (Sum.inl a) = ⟨(x : ℝ), -(d : ℝ)⟩ := by
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
  have hfind := rbFindVert_eq_of_getElem (n := A.length) (rbAllInternals_nodup A) hj hget
  rw [hfind] at ha
  have hnot : ¬ a.1 < A.length := by omega
  simp only [rbPt_inl, hnot, ↓reduceDIte]
  have hsub : a.1 - A.length = j := by omega
  have hget' : (rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'(by
      have := a.2; simp only [rbVertCount_eq] at this; omega) = ((x, d), false) := by
    convert hget using 2
  rw [hget']

/-- Every crossing meta entry `(t, dx) ∈ rbCrMeta A` has all 4 port-neighbor grid waypoints in
`rbAllInternals`. -/
private theorem rbCrMeta_four_waypoints_mem (A : UnweightedGraph)
    {q : ((ℕ × ℕ) × ℕ) × ℕ} (hq : q ∈ rbCrMeta A) :
    let m := (edgeListRaw A).length
    let allInt := rbAllInternals A.length (edgeListRaw A)
    let xw := rbXBase m q.1.1.1 q.1.1.2 + q.2
    let dg := rbDBar m q.1.2
    ((xw, dg - 4), false) ∈ allInt ∧
    ((xw, dg + 4), false) ∈ allInt ∧
    ((xw + 4, dg), false) ∈ allInt ∧
    ((xw - 4, dg), false) ∈ allInt := by
  intro m allInt xw dg
  simp only [rbCrMeta_eq] at hq
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨⟨⟨c, f⟩, g⟩, htr, hq_eq⟩ := hq
  simp only [rbCrossingTriples_eq] at htr
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    Bool.and_eq_true, decide_eq_true_eq] at htr
  obtain ⟨c', ⟨hc_lt, hc_act⟩, f', hf_mem, g', ⟨hg_lt, ⟨hfg, hcolL⟩, hcolR⟩, heq⟩ := htr
  have h1 : c' = c := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) heq
  have h2 : f' = f := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2) heq
  have h3 : g' = g := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.2) heq
  subst c'; subst f'; subst g'
  have hm_pos : 0 < m := by omega
  have hf_spec := (mem_rbLegChimneys_iff (edgeListRaw A) c (c % m) f).mp hf_mem
  have hf_lt : f < m := lt_trans hfg hg_lt
  have hmem_of_edge : ∀ {r : ℕ}, r < m → ∀ {t : RBTag},
      t ∈ rbEdgeInternals A.length (edgeListRaw A) r → t ∈ allInt := by
    intro r hr t ht
    simp only [allInt, rbAllInternals_eq]
    exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ht⟩
  have hbarCross : ∀ {t : RBTag}, t ∈ rbBarCrossBlock m c f g → t ∈ allInt := by
    intro t ht
    apply hmem_of_edge hg_lt
    simp only [rbEdgeInternals_eq]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [rbBarMidPts_eq]
    simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨c, ⟨hc_lt, ⟨hcolL, hcolR⟩, hc_act⟩, Or.inl ⟨f, ⟨hf_mem, hfg⟩, ht⟩⟩
  have hdetour : ∀ {t : RBTag}, t ∈ rbBarDetourBlock m c f → t ∈ allInt := by
    intro t ht
    apply hmem_of_edge hf_lt
    simp only [rbEdgeInternals_eq]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [rbBarMidPts_eq]
    simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨c, ⟨hc_lt, ⟨hf_spec.2.1, hf_spec.2.2.le⟩, hc_act⟩, Or.inr ?_⟩
    have hf_lt_cm : f < c % (edgeListRaw A).length := hf_spec.1
    simp only [hf_spec.2.2, hf_lt_cm, and_self, ↓reduceIte]; exact ht
  have hleg : ∀ {t : RBTag}, t ∈ rbLegUpPts (edgeListRaw A) c (c % m) → t ∈ allInt := by
    intro t ht
    obtain ⟨r, hr, hr_eq⟩ := (rbIsActiveLeg_iff A c).mp hc_act
    have hcm : c % m = r := by
      rcases hr_eq with rfl | rfl
      · exact rbColL_mod (edgeListRaw A) hr
      · exact rbColR_mod (edgeListRaw A) hr
    rw [hcm] at ht
    apply hmem_of_edge hr
    simp only [rbEdgeInternals_eq]
    rcases hr_eq with rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ ht)
    · exact List.mem_append_right _ (List.mem_reverse.mpr ht)
  have hdet_pts : ((rbXBase m c f, rbDBar m g - 4), false) ∈ rbBarDetourBlock m c f ∧
      ((rbXBase m c f, rbDBar m g + 4), false) ∈ rbBarDetourBlock m c f ∧
      ((rbXBase m c f + 32, rbDBar m g - 4), false) ∈ rbBarDetourBlock m c f ∧
      ((rbXBase m c f + 32, rbDBar m g + 4), false) ∈ rbBarDetourBlock m c f := by
    simp only [rbBarDetourBlock_eq]
    have ht1 : g - f - 1 < m - 1 - f := by omega
    have ht2 : m - 1 - g < m - 1 - f := by omega
    have heq1 : f + 1 + (g - f - 1) = g := by omega
    have heq2 : m - 1 - (m - 1 - g) = g := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      left; left; left; right; exact ⟨g - f - 1, ht1, Or.inr (by rw [heq1])⟩
    · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      left; left; left; right; exact ⟨g - f - 1, ht1, Or.inl (by rw [heq1])⟩
    · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      left; right; exact ⟨m - 1 - g, ht2, Or.inl (by rw [heq2])⟩
    · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      left; right; exact ⟨m - 1 - g, ht2, Or.inr (by rw [heq2])⟩
  have hleg_pts : ((rbXBase m c f + 16, rbDBar m g - 4), false) ∈
        rbLegUpPts (edgeListRaw A) c (c % m) ∧
      ((rbXBase m c f + 16, rbDBar m g + 4), false) ∈
        rbLegUpPts (edgeListRaw A) c (c % m) ∧
      ((rbXBase m c f + 48, rbDBar m g - 4), false) ∈
        rbLegUpPts (edgeListRaw A) c (c % m) ∧
      ((rbXBase m c f + 48, rbDBar m g + 4), false) ∈
        rbLegUpPts (edgeListRaw A) c (c % m) := by
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hf_mem
    have hblk : ∀ t ∈ rbLegChimneyBlock m c
        (if idx == 0 then rbXStart m c
         else rbXBase m c ((rbLegChimneys (edgeListRaw A) c (c % m)).getD (idx - 1) 0) + 64) f,
        t ∈ rbLegUpPts (edgeListRaw A) c (c % m) := by
      intro t ht
      simp only [rbLegUpPts_eq]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp only [List.mem_flatMap, List.mem_range]
      refine ⟨idx, hidx, ?_⟩
      rwa [List.getD_eq_getElem _ _ hidx, hget]
    have ht1 : g - f - 1 < m - 1 - f := by omega
    have ht2 : m - 1 - g < m - 1 - f := by omega
    have heq1 : f + 1 + (g - f - 1) = g := by omega
    have heq2 : m - 1 - (m - 1 - g) = g := by omega
    refine ⟨hblk _ ?_, hblk _ ?_, hblk _ ?_, hblk _ ?_⟩
    · simp only [rbLegChimneyBlock_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      left; left; left; right; exact ⟨g - f - 1, ht1, Or.inr (by rw [heq1])⟩
    · simp only [rbLegChimneyBlock_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      left; left; left; right; exact ⟨g - f - 1, ht1, Or.inl (by rw [heq1])⟩
    · simp only [rbLegChimneyBlock_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      left; right; exact ⟨m - 1 - g, ht2, Or.inl (by rw [heq2])⟩
    · simp only [rbLegChimneyBlock_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      left; right; exact ⟨m - 1 - g, ht2, Or.inr (by rw [heq2])⟩
  rcases hq_eq with rfl | rfl | rfl | rfl
  · refine ⟨hdetour hdet_pts.1, hdetour hdet_pts.2.1, hbarCross ?_, hbarCross ?_⟩ <;>
      simp only [rbBarCrossBlock_eq] <;> simp [xw, dg]
  · refine ⟨hdetour hdet_pts.2.2.1, hdetour hdet_pts.2.2.2, hbarCross ?_, hbarCross ?_⟩ <;>
      simp only [rbBarCrossBlock_eq]
        <;> simp [xw, dg, show rbXBase m c f + 32 - 4 = rbXBase m c f + 28 by
        omega]
  · refine ⟨hleg hleg_pts.1, hleg hleg_pts.2.1, hbarCross ?_, hbarCross ?_⟩ <;>
      simp only [rbBarCrossBlock_eq]
        <;> simp [xw, dg, show rbXBase m c f + 16 - 4 = rbXBase m c f + 12 by
        omega]
  · refine ⟨hleg hleg_pts.2.2.1, hleg hleg_pts.2.2.2, hbarCross ?_, hbarCross ?_⟩ <;>
      simp only [rbBarCrossBlock_eq]
        <;> simp [xw, dg, show rbXBase m c f + 48 - 4 = rbXBase m c f + 44 by
        omega]

/-- Exact complex coordinates of the four grid neighbors of crossing `i` in `rbCrossingsFin A`. -/
theorem rbCrossingsFin_pt (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (i : Fin (rbCrossingsFin A).length) :
    let m := (edgeListRaw A).length
    let ci := (rbCrossingsFin A)[i]
    let q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    let xw := rbXBase m q.1.1.1 q.1.1.2 + q.2
    let dg := rbDBar m q.1.2
    rbPt A (Sum.inl ci.1.1) = ⟨(xw : ℝ), -((dg - 4 : ℕ) : ℝ)⟩ ∧
    rbPt A (Sum.inl ci.1.2) = ⟨(xw : ℝ), -((dg + 4 : ℕ) : ℝ)⟩ ∧
    rbPt A (Sum.inl ci.2.1) = ⟨((xw + 4 : ℕ) : ℝ), -(dg : ℝ)⟩ ∧
    rbPt A (Sum.inl ci.2.2) = ⟨((xw - 4 : ℕ) : ℝ), -(dg : ℝ)⟩ := by
  intro m ci q xw dg
  have hco := rbCrossingsFin_coords A hne i
  have hmap := rbCrossings_eq_map_rbCrMeta A
  have hi_cr : i.1 < (rbCrossings A.length (edgeListRaw A)
      (rbAllInternals A.length (edgeListRaw A))).length := by
    simpa [rbCrossingsFin_length] using i.2
  have hri : (rbCrossings A.length (edgeListRaw A)
      (rbAllInternals A.length (edgeListRaw A)))[i.1]'hi_cr =
      ((rbFindVert A.length (rbAllInternals A.length (edgeListRaw A)) xw (dg - 4),
        rbFindVert A.length (rbAllInternals A.length (edgeListRaw A)) xw (dg + 4)),
       (rbFindVert A.length (rbAllInternals A.length (edgeListRaw A)) (xw + 4) dg,
        rbFindVert A.length (rbAllInternals A.length (edgeListRaw A)) (xw - 4) dg)) := by
    rw [List.getElem_of_eq hmap, List.getElem_map]
  obtain ⟨hw1, hw2, hw3, hw4⟩ := rbCrMeta_four_waypoints_mem A (List.getElem_mem _)
  rw [hri] at hco
  exact ⟨rbPt_of_eq_rbFindVert A hw1 hco.1, rbPt_of_eq_rbFindVert A hw2 hco.2.1,
    rbPt_of_eq_rbFindVert A hw3 hco.2.2.1, rbPt_of_eq_rbFindVert A hw4 hco.2.2.2⟩

/-- Any vertical or horizontal crossing span whose `(c, f, g, dx)` appears in `rbCrMeta A` is
removed by `rbCrossingsFin A`. -/
theorem not_survive_crossing_vert (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false) {a b : Fin (rbVertCount A)}
    {c f g dx : ℕ} (hq : (((c, f), g), dx) ∈ rbCrMeta A)
    (ha : rbPt A (Sum.inl a) = ⟨((rbXBase (edgeListRaw A).length c f + dx : ℕ) : ℝ),
      -((rbDBar (edgeListRaw A).length g - 4 : ℕ) : ℝ)⟩)
    (hb : rbPt A (Sum.inl b) = ⟨((rbXBase (edgeListRaw A).length c f + dx : ℕ) : ℝ),
      -((rbDBar (edgeListRaw A).length g + 4 : ℕ) : ℝ)⟩) :
    ∃ cr ∈ rbCrossingsFin A, s(a, b) = s(cr.1.1, cr.1.2) := by
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq
  let i : Fin (rbCrossingsFin A).length := ⟨idx, by rw [← rbCrMeta_length]; exact hidx⟩
  have hpt := rbCrossingsFin_pt A hne i
  have hq_eq : (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2) = (((c, f), g), dx) := hget
  rw [hq_eq] at hpt
  have hg_lt : g < (edgeListRaw A).length := by
    have := (rbPt_inr_bounds A hne i 0).2.2.2.1; rwa [hq_eq] at this
  have hdg : 100 ≤ rbDBar (edgeListRaw A).length g := by simp only [rbDBar_eq]; omega
  have ha_neg : (rbPt A (Sum.inl a)).im < 0 := by
    rw [ha]; dsimp only
    have : (96 : ℝ) ≤ ((rbDBar (edgeListRaw A).length g - 4 : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    linarith
  have hb_neg : (rbPt A (Sum.inl b)).im < 0 := by
    rw [hb]; dsimp only
    have : (104 : ℝ) ≤ ((rbDBar (edgeListRaw A).length g + 4 : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    linarith
  have ha_eq : a = ((rbCrossingsFin A)[i]).1.1 :=
    Sum.inl.inj (rbPt_inj_of_im_neg A hne ha_neg (ha.trans hpt.1.symm))
  have hb_eq : b = ((rbCrossingsFin A)[i]).1.2 :=
    Sum.inl.inj (rbPt_inj_of_im_neg A hne hb_neg (hb.trans hpt.2.1.symm))
  exact ⟨(rbCrossingsFin A)[i], List.getElem_mem _, by rw [ha_eq, hb_eq]⟩

theorem not_survive_crossing_horiz (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false) {a b : Fin (rbVertCount A)}
    {c f g dx : ℕ} (hq : (((c, f), g), dx) ∈ rbCrMeta A)
    (ha : rbPt A (Sum.inl a) = ⟨((rbXBase (edgeListRaw A).length c f + dx - 4 : ℕ) : ℝ),
      -(rbDBar (edgeListRaw A).length g : ℝ)⟩)
    (hb : rbPt A (Sum.inl b) = ⟨((rbXBase (edgeListRaw A).length c f + dx + 4 : ℕ) : ℝ),
      -(rbDBar (edgeListRaw A).length g : ℝ)⟩) :
    ∃ cr ∈ rbCrossingsFin A, s(a, b) = s(cr.2.1, cr.2.2) := by
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq
  let i : Fin (rbCrossingsFin A).length := ⟨idx, by rw [← rbCrMeta_length]; exact hidx⟩
  have hpt := rbCrossingsFin_pt A hne i
  have hq_eq : (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2) = (((c, f), g), dx) := hget
  rw [hq_eq] at hpt
  have hg_lt : g < (edgeListRaw A).length := by
    have := (rbPt_inr_bounds A hne i 0).2.2.2.1; rwa [hq_eq] at this
  have hdg : 100 ≤ rbDBar (edgeListRaw A).length g := by simp only [rbDBar_eq]; omega
  have ha_neg : (rbPt A (Sum.inl a)).im < 0 := by
    rw [ha]; dsimp only
    have : (100 : ℝ) ≤ (rbDBar (edgeListRaw A).length g : ℝ) := by exact_mod_cast hdg
    linarith
  have hb_neg : (rbPt A (Sum.inl b)).im < 0 := by
    rw [hb]; dsimp only
    have : (100 : ℝ) ≤ (rbDBar (edgeListRaw A).length g : ℝ) := by exact_mod_cast hdg
    linarith
  have ha_eq : a = ((rbCrossingsFin A)[i]).2.2 :=
    Sum.inl.inj (rbPt_inj_of_im_neg A hne ha_neg (ha.trans hpt.2.2.2.symm))
  have hb_eq : b = ((rbCrossingsFin A)[i]).2.1 :=
    Sum.inl.inj (rbPt_inj_of_im_neg A hne hb_neg (hb.trans hpt.2.2.1.symm))
  exact ⟨(rbCrossingsFin A)[i], List.getElem_mem _, by rw [ha_eq, hb_eq, Sym2.eq_swap]⟩

/-- Bound on `rbXEnd E c r'`: strictly inside strip `c`, i.e., `c * W + 10 ≤ rbXEnd E c r' <
(c + 1) * W`. -/
theorem rbXEnd_bounds {E : List (ℕ × ℕ)} {c r' : ℕ} (hr' : r' < E.length) :
    c * rbWidth E.length + 10 ≤ rbXEnd E c r' ∧ rbXEnd E c r' < (c + 1) * rbWidth E.length := by
  simp only [rbXEnd_eq]
  set cs := rbLegChimneys E c r'
  split_ifs with hemp
  · simp only [rbXStart_eq, rbWidth_eq]; constructor <;> nlinarith
  · have hpos : 0 < cs.length :=
      List.length_pos_of_ne_nil (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hemp))
    have hmem : cs.getD (cs.length - 1) 0 ∈ cs := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hlt := ((mem_rbLegChimneys_iff E c r' _).mp hmem).1
    simp only [rbXBase_eq, rbWidth_eq]
    constructor <;> nlinarith

/-- If `f ∈ rbLegChimneys E c r'`, then `rbXBase m c f + 64 ≤ rbXEnd E c r'`. -/
theorem rbXBase_add_64_le_rbXEnd {E : List (ℕ × ℕ)} {c r' f : ℕ}
    (hf : f ∈ rbLegChimneys E c r') :
    rbXBase E.length c f + 64 ≤ rbXEnd E c r' := by
  simp only [rbXEnd_eq]
  have hne : rbLegChimneys E c r' ≠ [] := List.ne_nil_of_mem hf
  simp only [List.isEmpty_iff, hne, ↓reduceIte]
  have hpos : 0 < (rbLegChimneys E c r').length := List.length_pos_of_ne_nil hne
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf
  have hlast : (rbLegChimneys E c r').getD ((rbLegChimneys E c r').length - 1) 0 =
      (rbLegChimneys E c r')[(rbLegChimneys E c r').length - 1]'(by omega) :=
    List.getD_eq_getElem _ _ (by omega)
  rw [hlast]
  have hle : (rbLegChimneys E c r')[idx]'hidx ≤
      (rbLegChimneys E c r')[(rbLegChimneys E c r').length - 1]'(by omega) := by
    by_cases heq : idx = (rbLegChimneys E c r').length - 1
    · subst heq; exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.mp (rbLegChimneys_pairwise_lt E c r'))
        idx ((rbLegChimneys E c r').length - 1) hidx (by omega) (by omega))
  simp only [rbXBase_eq]; omega

/-- Helper predicate for a horizontal bar segment `(x₁, x₂)` at level `g < m`: it lies between the
bar's left and right leg ends, skips every crossing block `(xw - 4, xw + 4)` (or is one of its two
crossing stubs `(xw - 4, xw - 2)` / `(xw + 2, xw + 4)`), and skips every detour `(xb, xb + 32)`. -/
@[expose] def IsValidHorizBar (A : UnweightedGraph) (g x₁ x₂ : ℕ) : Prop :=
  let E := edgeListRaw A
  let m := E.length
  g < m ∧ rbXEnd E (rbColL E g) g ≤ x₁ ∧ x₁ < x₂ ∧ x₂ ≤ rbXEnd E (rbColR E g) g ∧
  (∀ c f, ((c, f), g) ∈ rbCrossingTriples A.length E →
    ∀ dx ∈ ({0, 16, 32, 48} : Set ℕ),
      let xw := rbXBase m c f + dx
      (x₂ ≤ xw - 4 ∨ xw + 4 ≤ x₁) ∨ (x₁ = xw - 4 ∧ x₂ = xw - 2) ∨
      (x₁ = xw + 2 ∧ x₂ = xw + 4)) ∧
  (∀ c, (c, g) ∈ rbActiveChimneys A → rbColL E g < c → c < rbColR E g →
    x₂ ≤ rbXBase m c g ∨ rbXBase m c g + 32 ≤ x₁)

/-- Ordered list of `x`-blocks `(xStart, xEnd)` along bar `g` (each crossing contributes
`(xb - 4, xb + 52)` and each detour contributes `(xb, xb + 32)`). -/
@[expose] def rbBarBlockBounds (n : ℕ) (E : List (ℕ × ℕ)) (g : ℕ) : List (ℕ × ℕ) :=
  let m := E.length
  let cols := (List.range (2 * m * n)).filter fun c ↦
    decide (rbColL E g < c) && decide (c ≤ rbColR E g) && rbIsActiveLeg E c
  cols.flatMap fun c ↦
    let r' := c % m
    let cs := rbLegChimneys E c r'
    let crosses := (cs.filter fun f ↦ decide (f < g)).map fun f ↦
      (rbXBase m c f - 4, rbXBase m c f + 52)
    let detour := if decide (c < rbColR E g) && decide (g < r') then
      [(rbXBase m c g, rbXBase m c g + 32)] else []
    crosses ++ detour

theorem rbBarBlockBounds_strict (A : UnweightedGraph) {g : ℕ}
    (hg : g < (edgeListRaw A).length) :
    let E := edgeListRaw A
    (∀ p ∈ rbBarBlockBounds A.length E g,
      rbXEnd E (rbColL E g) g < p.1 ∧ p.1 < p.2 ∧ p.2 < rbXEnd E (rbColR E g) g) ∧
    (rbBarBlockBounds A.length E g).Pairwise (fun p₁ p₂ ↦ p₁.2 < p₂.1) := by
  set E := edgeListRaw A
  have hm_pos : 0 < E.length := by omega
  have hcolL_lt : rbXEnd E (rbColL E g) g < (rbColL E g + 1) * rbWidth E.length :=
    (rbXEnd_bounds hg).2
  have hcolR_ge : rbColR E g * rbWidth E.length + 10 ≤ rbXEnd E (rbColR E g) g :=
    (rbXEnd_bounds hg).1
  constructor
  · intro p hp
    unfold rbBarBlockBounds at hp
    simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_append, List.mem_map,
      Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨c, ⟨_, ⟨hL, hR⟩, _⟩, ⟨f, ⟨hf_mem, hfg⟩, rfl⟩ | hdet⟩ := hp
    · have hf_lt : f < E.length := by omega
      have h1 : (rbColL E g + 1) * rbWidth E.length ≤ c * rbWidth E.length :=
        Nat.mul_le_mul_right _ hL
      have h2 : rbXBase E.length c f + 52 < rbXEnd E (rbColR E g) g := by
        rcases lt_or_eq_of_le hR with hlt | rfl
        · have h3 : (c + 1) * rbWidth E.length ≤ rbColR E g * rbWidth E.length :=
            Nat.mul_le_mul_right _ hlt
          have hcx : rbXBase E.length c f + 52 < (c + 1) * rbWidth E.length := by
            simp only [rbXBase_eq, rbWidth_eq]; nlinarith
          omega
        · have hcm : rbColR E g % E.length = g := rbColR_mod E hg
          rw [hcm] at hf_mem
          have := rbXBase_add_64_le_rbXEnd hf_mem
          omega
      have hlo : c * rbWidth E.length < rbXBase E.length c f - 4 := by
        simp only [rbXBase_eq]; omega
      refine ⟨by dsimp only; omega, by dsimp only; simp only [rbXBase_eq]; omega, h2⟩
    · split_ifs at hdet with hcond
      · simp only [List.mem_singleton] at hdet; subst hdet
        have h1 : (rbColL E g + 1) * rbWidth E.length ≤ c * rbWidth E.length :=
          Nat.mul_le_mul_right _ hL
        have h3 : (c + 1) * rbWidth E.length ≤ rbColR E g * rbWidth E.length :=
          Nat.mul_le_mul_right _ hcond.1
        have hlo : c * rbWidth E.length < rbXBase E.length c g := by simp only [rbXBase_eq]; omega
        have hhi : rbXBase E.length c g + 32 < (c + 1) * rbWidth E.length := by
          simp only [rbXBase_eq, rbWidth_eq]; nlinarith
        refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      · simp at hdet
  · unfold rbBarBlockBounds
    rw [List.pairwise_flatMap]
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        refine ((rbLegChimneys_pairwise_lt E c (c % E.length)).filter _).imp fun {f₁ f₂} hlt ↦ ?_
        simp only [rbXBase_eq]; omega
      · split_ifs <;> simp
      · intro p₁ hp₁ p₂ hp₂
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp₁
        obtain ⟨f₁, ⟨_, hfg₁⟩, rfl⟩ := hp₁
        split_ifs at hp₂ with hcond
        · simp only [List.mem_singleton] at hp₂; subst hp₂
          simp only [rbXBase_eq]; omega
        · simp at hp₂
    · refine ((List.pairwise_lt_range).filter _).imp_of_mem fun {c₁ c₂} hc₁ _ hlt p₁ hp₁ p₂ hp₂ ↦ ?_
      have hW : (c₁ + 1) * rbWidth E.length ≤ c₂ * rbWidth E.length := Nat.mul_le_mul_right _ hlt
      have hp1_lt : p₁.2 < (c₁ + 1) * rbWidth E.length := by
        simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp₁
        rcases hp₁ with ⟨f₁, ⟨_, hfg₁⟩, rfl⟩ | hdet
        · simp only [rbXBase_eq, rbWidth_eq]; nlinarith
        · split_ifs at hdet with hcond
          · simp only [List.mem_singleton] at hdet; subst hdet
            simp only [rbXBase_eq, rbWidth_eq]; nlinarith
          · simp at hdet
      have hp2_gt : c₂ * rbWidth E.length < p₂.1 := by
        simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp₂
        rcases hp₂ with ⟨f₂, _, rfl⟩ | hdet
        · simp only [rbXBase_eq]; omega
        · split_ifs at hdet with hcond
          · simp only [List.mem_singleton] at hdet; subst hdet
            simp only [rbXBase_eq]; omega
          · simp at hdet
      omega

/-- Any interval `[x₁, x₂]` between `rbXEnd (colL g)` and `rbXEnd (colR g)` that avoids the open
interior of every block in `rbBarBlockBounds A.length (edgeListRaw A) g` satisfies
`IsValidHorizBar`. -/
theorem isValidHorizBar_of_avoid_blocks (A : UnweightedGraph) {g x₁ x₂ : ℕ}
    (hg : g < (edgeListRaw A).length)
    (hL : rbXEnd (edgeListRaw A) (rbColL (edgeListRaw A) g) g ≤ x₁)
    (hlt : x₁ < x₂)
    (hR : x₂ ≤ rbXEnd (edgeListRaw A) (rbColR (edgeListRaw A) g) g)
    (havoid : ∀ p ∈ rbBarBlockBounds A.length (edgeListRaw A) g, x₂ ≤ p.1 ∨ p.2 ≤ x₁) :
    IsValidHorizBar A g x₁ x₂ := by
  refine ⟨hg, hL, hlt, hR, ?_, ?_⟩
  · intro c f htr dx hdx
    left
    have hp : (rbXBase (edgeListRaw A).length c f - 4,
        rbXBase (edgeListRaw A).length c f + 52) ∈
        rbBarBlockBounds A.length (edgeListRaw A) g := by
      simp only [rbCrossingTriples_eq] at htr
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq] at htr
      obtain ⟨c', ⟨hc_lt, hc_act⟩, f', hf_mem, g', ⟨_, ⟨hfg, hcolL⟩, hcolR⟩, heq⟩ := htr
      have h1 : c' = c := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) heq
      have h2 : f' = f := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2) heq
      have h3 : g' = g := congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.2) heq
      subst c'; subst f'; subst g'
      unfold rbBarBlockBounds
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_append, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨c, ⟨hc_lt, ⟨hcolL, hcolR⟩, hc_act⟩, Or.inl ⟨f, ⟨hf_mem, hfg⟩, rfl⟩⟩
    have hdisj := havoid _ hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdx
    rcases hdx with rfl | rfl | rfl | rfl <;> omega
  · intro c hcf hcL hcR
    obtain ⟨hc_lt, hc_act, hf_mem⟩ := (mem_rbActiveChimneys_iff A (c, g)).mp hcf
    have hgr : g < c % (edgeListRaw A).length :=
      ((mem_rbLegChimneys_iff (edgeListRaw A) c (c % (edgeListRaw A).length) g).mp hf_mem).1
    have hp : (rbXBase (edgeListRaw A).length c g, rbXBase (edgeListRaw A).length c g + 32) ∈
        rbBarBlockBounds A.length (edgeListRaw A) g := by
      unfold rbBarBlockBounds
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_append,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨c, ⟨hc_lt, ⟨hcL, hcR.le⟩, hc_act⟩, Or.inr ?_⟩
      simp [hcR, hgr]
    exact havoid _ hp

end CrossingsAndSpans

/-! ### 3. Seven-Class Geometric Classification of Reduct Edges -/

section EdgeClassification

/-- Valid vertical wire segment `(x, -dHi) ↔ (x, -dLo)` with `96 ≤ dLo < dHi ≤ rbDTrack m`. -/
@[expose] def IsValidVert (A : UnweightedGraph) (x dLo dHi : ℕ) : Prop :=
  let E := edgeListRaw A
  let m := E.length
  96 ≤ dLo ∧ dLo < dHi ∧ dHi ≤ rbDTrack m ∧
  -- `x % 100 ∈ {0, 10, 16, 32, 48, 64}` (so any crossing center `xw ≠ x` has `|x - xw| ≥ 6 > 2`)
  x % 100 ∈ ({0, 10, 16, 32, 48, 64} : Set ℕ) ∧
  -- No vertex of `rbPt A` lies strictly inside `(x, -dHi) ↔ (x, -dLo)`
  (∀ v, (rbPt A v).re = (x : ℝ) →
    ¬ (-(dHi : ℝ) < (rbPt A v).im ∧ (rbPt A v).im < -(dLo : ℝ))) ∧
  -- Never coincides with a crossing's vertical port span `(dg - 2, dg + 2)`
  (∀ i : Fin (rbCrossingsFin A).length,
    let q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    let xw := rbXBase m q.1.1.1 q.1.1.2 + q.2
    let dg := rbDBar m q.1.2
    ¬ (x = xw ∧ dLo = dg - 2 ∧ dHi = dg + 2)) ∧
  -- Never crosses any valid horizontal bar at level `g`
  (∀ g x₁ x₂, IsValidHorizBar A g x₁ x₂ →
    dLo < rbDBar m g → rbDBar m g < dHi → ¬ (x₁ < x ∧ x < x₂)) ∧
  -- Never crosses any chimney horizontal turn `(x₁, x₂)` at depth `d`
  (∀ c f x₁ x₂, (c, f) ∈ rbActiveChimneys A →
    (x₁ < x ∧ x < x₂ →
      ((∀ f' ∈ rbLegChimneys E c (c % m), f' < f → rbXBase m c f' + 64 ≤ x₁) ∧
        rbXStart m c ≤ x₁ ∧ x₂ = rbXBase m c f + 16 →
        ¬ (dLo < rbDBar m f + 20 ∧ rbDBar m f + 20 < dHi)) ∧
      (x₁ = rbXBase m c f + 48 ∧ x₂ = rbXBase m c f + 64 →
        ¬ (dLo < rbDBar m f - 20 ∧ rbDBar m f - 20 < dHi))))

/-- Canonical oriented classification of every straight-line edge of `rbReductGraph A`. -/
inductive RBEdgeDir (A : UnweightedGraph) : ℂ → ℂ → Prop
  | fan (u c : ℕ) (hu : u < A.length)
      (hc_lo : 2 * (edgeListRaw A).length * u ≤ c)
      (hc_hi : c < 2 * (edgeListRaw A).length * (u + 1)) :
      RBEdgeDir A
        ⟨(((2 * (edgeListRaw A).length * u + (edgeListRaw A).length) *
          rbWidth (edgeListRaw A).length : ℕ) : ℝ), -(rbDBot (edgeListRaw A).length : ℝ)⟩
        ⟨(rbXStart (edgeListRaw A).length c : ℝ), -(rbDTrack (edgeListRaw A).length : ℝ)⟩
  | boundary (c f : ℕ) (hcf : (c, f) ∈ rbActiveChimneys A) :
      RBEdgeDir A
        ⟨((rbXBase (edgeListRaw A).length c f + 8 : ℕ) : ℝ), 0⟩
        ⟨((rbXBase (edgeListRaw A).length c f + 40 : ℕ) : ℝ), 0⟩
  | topSlant (c f : ℕ) (hcf : (c, f) ∈ rbActiveChimneys A) (k : Fin 4) :
      RBEdgeDir A
        (match k with
         | 0 => ⟨(rbXBase (edgeListRaw A).length c f : ℝ), -96⟩
         | 1 => ⟨((rbXBase (edgeListRaw A).length c f + 16 : ℕ) : ℝ), -96⟩
         | 2 => ⟨((rbXBase (edgeListRaw A).length c f + 40 : ℕ) : ℝ), 0⟩
         | 3 => ⟨((rbXBase (edgeListRaw A).length c f + 40 : ℕ) : ℝ), 0⟩)
        (match k with
         | 0 => ⟨((rbXBase (edgeListRaw A).length c f + 8 : ℕ) : ℝ), 0⟩
         | 1 => ⟨((rbXBase (edgeListRaw A).length c f + 8 : ℕ) : ℝ), 0⟩
         | 2 => ⟨((rbXBase (edgeListRaw A).length c f + 32 : ℕ) : ℝ), -96⟩
         | 3 => ⟨((rbXBase (edgeListRaw A).length c f + 48 : ℕ) : ℝ), -96⟩)
  | crossInt (i : Fin (rbCrossingsFin A).length) (p q : Fin 6) (hadj : signCrossingGadget.Adj p q) :
      RBEdgeDir A (rbPt A (Sum.inr (i, p))) (rbPt A (Sum.inr (i, q)))
  | horizTurn (c f x₁ x₂ d : ℕ) (hcf : (c, f) ∈ rbActiveChimneys A)
      (hx_lt : x₁ < x₂)
      (hspec :
        (d = rbDBar (edgeListRaw A).length f + 20 ∧
          rbXStart (edgeListRaw A).length c ≤ x₁ ∧
          (∀ f' ∈ rbLegChimneys (edgeListRaw A) c (c % (edgeListRaw A).length),
            f' < f → rbXBase (edgeListRaw A).length c f' + 64 ≤ x₁) ∧
          x₂ = rbXBase (edgeListRaw A).length c f + 16) ∨
        (d = rbDBar (edgeListRaw A).length f - 20 ∧
          x₁ = rbXBase (edgeListRaw A).length c f + 48 ∧
          x₂ = rbXBase (edgeListRaw A).length c f + 64)) :
      RBEdgeDir A ⟨(x₁ : ℝ), -(d : ℝ)⟩ ⟨(x₂ : ℝ), -(d : ℝ)⟩
  | horizBar (g x₁ x₂ : ℕ) (hval : IsValidHorizBar A g x₁ x₂) :
      RBEdgeDir A
        ⟨(x₁ : ℝ), -(rbDBar (edgeListRaw A).length g : ℝ)⟩
        ⟨(x₂ : ℝ), -(rbDBar (edgeListRaw A).length g : ℝ)⟩
  | vert (x dLo dHi : ℕ) (hval : IsValidVert A x dLo dHi) :
      RBEdgeDir A ⟨(x : ℝ), -(dHi : ℝ)⟩ ⟨(x : ℝ), -(dLo : ℝ)⟩

/-- Helper: every vertex `v` with `(rbPt A v).re = x` where `x` lies in column `c` (`c * W ≤ x <
(c + 1) * W`) has its `(x, d)` tightly constrained! -/
theorem rbPt_re_eq_of_x_mod (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {x : ℕ} (v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6)
    (hre : (rbPt A v).re = (x : ℝ)) :
    (∃ t ∈ rbAllInternals A.length (edgeListRaw A), t.1.1 = x ∧ (rbPt A v).im = -(t.1.2 : ℝ)) ∨
    (∃ u < A.length, x = (2 * (edgeListRaw A).length * u + (edgeListRaw A).length) *
        rbWidth (edgeListRaw A).length ∧
      (rbPt A v).im = -(rbDBot (edgeListRaw A).length : ℝ)) ∨
    (∃ (i : Fin (rbCrossingsFin A).length) (p : Fin 6),
      let q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
      let xw := rbXBase (edgeListRaw A).length q.1.1.1 q.1.1.2 + q.2
      let dg := rbDBar (edgeListRaw A).length q.1.2
      rbPt A v = signCrossingPos (xw : ℝ) (-(dg : ℝ)) p ∧
      ((p = 0 ∧ x = xw ∧ (rbPt A v).im = -((dg - 2 : ℕ) : ℝ)) ∨
       (p = 2 ∧ x = xw ∧ (rbPt A v).im = -((dg + 2 : ℕ) : ℝ)) ∨
       (p = 1 ∧ x = xw + 2 ∧ (rbPt A v).im = -(dg : ℝ)) ∨
       (p = 3 ∧ x = xw - 2 ∧ (rbPt A v).im = -(dg : ℝ)) ∨
       (p = 4 ∧ x = xw + 1 ∧ (rbPt A v).im = -((dg - 1 : ℕ) : ℝ)) ∨
       (p = 5 ∧ x = xw - 1 ∧ (rbPt A v).im = -((dg + 1 : ℕ) : ℝ)))) := by
  cases v with
  | inl a =>
    by_cases ha : a.1 < A.length
    · right; left
      simp only [rbPt_inl, ha, ↓reduceDIte] at hre ⊢
      refine ⟨a.1, ha, ?_, trivial⟩
      exact_mod_cast hre.symm
    · left
      have hidx : a.1 - A.length < (rbAllInternals A.length (edgeListRaw A)).length := by
        have := a.2; simp only [rbVertCount_eq] at this; omega
      simp only [rbPt_inl, ha, ↓reduceDIte] at hre ⊢
      exact ⟨(rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidx,
        List.getElem_mem hidx, by exact_mod_cast hre, rfl⟩
  | inr ip =>
    right; right
    rcases ip with ⟨i, p⟩
    refine ⟨i, p, rfl, ?_⟩
    have hb := rbPt_inr_bounds A hne i p
    set q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    set xw := rbXBase (edgeListRaw A).length q.1.1.1 q.1.1.2 + q.2
    set dg := rbDBar (edgeListRaw A).length q.1.2
    have hdg : 100 ≤ dg := by simp only [dg, rbDBar_eq]; have := hb.2.2.2.1; omega
    have hxw : 100 ≤ xw := by simp only [xw, rbXBase_eq]; omega
    simp only [rbPt_inr] at hre ⊢
    fin_cases p
    · left; refine ⟨rfl, ?_, ?_⟩
      · simp only [signCrossingPos_eq] at hre; exact_mod_cast hre.symm
      · simp only [signCrossingPos_eq]; rw [Nat.cast_sub (by omega)]; norm_num; ring
    · right; right; left; refine ⟨rfl, ?_, ?_⟩
      · simp only [signCrossingPos_eq] at hre
        have : ((xw + 2 : ℕ) : ℝ) = (x : ℝ) := by push_cast; linarith
        exact_mod_cast this.symm
      · simp only [signCrossingPos_eq]; rfl
    · right; left; refine ⟨rfl, ?_, ?_⟩
      · simp only [signCrossingPos_eq] at hre; exact_mod_cast hre.symm
      · simp only [signCrossingPos_eq]; push_cast; ring
    · right; right; right; left; refine ⟨rfl, ?_, ?_⟩
      · simp only [signCrossingPos_eq] at hre
        have : ((xw - 2 : ℕ) : ℝ) = (x : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num; linarith
        exact_mod_cast this.symm
      · simp only [signCrossingPos_eq]; rfl
    · right; right; right; right; left; refine ⟨rfl, ?_, ?_⟩
      · simp only [signCrossingPos_eq] at hre
        have : ((xw + 1 : ℕ) : ℝ) = (x : ℝ) := by push_cast; linarith
        exact_mod_cast this.symm
      · simp only [signCrossingPos_eq]; rw [Nat.cast_sub (by omega)]; norm_num; ring
    · right; right; right; right; right; refine ⟨rfl, ?_, ?_⟩
      · simp only [signCrossingPos_eq] at hre
        have : ((xw - 1 : ℕ) : ℝ) = (x : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num; linarith
        exact_mod_cast this.symm
      · simp only [signCrossingPos_eq]; push_cast; ring


end EdgeClassification

section PlanarAPI

theorem rbBoundaryVerts_eq (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false) :
    rbBoundaryVerts A hne =
      (rbBoundaryPts A).pmap (fun z hz ↦ ⟨z, hz⟩)
        (fun _ hz ↦ rbBoundaryPts_subset_range A hne hz) := rfl

theorem isValidHorizBar_iff (A : UnweightedGraph) (g x₁ x₂ : ℕ) :
    IsValidHorizBar A g x₁ x₂ ↔
      (let E := edgeListRaw A
       let m := E.length
       g < m ∧ rbXEnd E (rbColL E g) g ≤ x₁ ∧ x₁ < x₂ ∧ x₂ ≤ rbXEnd E (rbColR E g) g ∧
       (∀ c f, ((c, f), g) ∈ rbCrossingTriples A.length E →
         ∀ dx ∈ ({0, 16, 32, 48} : Set ℕ),
           let xw := rbXBase m c f + dx
           (x₂ ≤ xw - 4 ∨ xw + 4 ≤ x₁) ∨ (x₁ = xw - 4 ∧ x₂ = xw - 2) ∨
           (x₁ = xw + 2 ∧ x₂ = xw + 4)) ∧
       (∀ c, (c, g) ∈ rbActiveChimneys A → rbColL E g < c → c < rbColR E g →
         x₂ ≤ rbXBase m c g ∨ rbXBase m c g + 32 ≤ x₁)) := Iff.rfl

theorem rbBarBlockBounds_eq (n : ℕ) (E : List (ℕ × ℕ)) (g : ℕ) :
    rbBarBlockBounds n E g =
      (let m := E.length
       let cols := (List.range (2 * m * n)).filter fun c ↦
         decide (rbColL E g < c) && decide (c ≤ rbColR E g) && rbIsActiveLeg E c
       cols.flatMap fun c ↦
         let r' := c % m
         let cs := rbLegChimneys E c r'
         let crosses := (cs.filter fun f ↦ decide (f < g)).map fun f ↦
           (rbXBase m c f - 4, rbXBase m c f + 52)
         let detour := if decide (c < rbColR E g) && decide (g < r') then
           [(rbXBase m c g, rbXBase m c g + 32)] else []
         crosses ++ detour) := rfl

theorem isValidVert_iff (A : UnweightedGraph) (x dLo dHi : ℕ) :
    IsValidVert A x dLo dHi ↔
      (let E := edgeListRaw A
       let m := E.length
       96 ≤ dLo ∧ dLo < dHi ∧ dHi ≤ rbDTrack m ∧
       x % 100 ∈ ({0, 10, 16, 32, 48, 64} : Set ℕ) ∧
       (∀ v, (rbPt A v).re = (x : ℝ) →
         ¬ (-(dHi : ℝ) < (rbPt A v).im ∧ (rbPt A v).im < -(dLo : ℝ))) ∧
       (∀ i : Fin (rbCrossingsFin A).length,
         let q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
         let xw := rbXBase m q.1.1.1 q.1.1.2 + q.2
         let dg := rbDBar m q.1.2
         ¬ (x = xw ∧ dLo = dg - 2 ∧ dHi = dg + 2)) ∧
       (∀ g x₁ x₂, IsValidHorizBar A g x₁ x₂ →
         dLo < rbDBar m g → rbDBar m g < dHi → ¬ (x₁ < x ∧ x < x₂)) ∧
       (∀ c f x₁ x₂, (c, f) ∈ rbActiveChimneys A →
         (x₁ < x ∧ x < x₂ →
           ((∀ f' ∈ rbLegChimneys E c (c % m), f' < f → rbXBase m c f' + 64 ≤ x₁) ∧
             rbXStart m c ≤ x₁ ∧ x₂ = rbXBase m c f + 16 →
             ¬ (dLo < rbDBar m f + 20 ∧ rbDBar m f + 20 < dHi)) ∧
           (x₁ = rbXBase m c f + 48 ∧ x₂ = rbXBase m c f + 64 →
             ¬ (dLo < rbDBar m f - 20 ∧ rbDBar m f - 20 < dHi))))) := Iff.rfl

end PlanarAPI

end Papers.arxiv_2108_12879
