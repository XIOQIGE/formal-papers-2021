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
public import Papers.arxiv_2108_12879.RingBlowupCount

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Point Coordinates and Injectivity for the Chimney Layout Drawing (Lemma 9)

This module defines the complex coordinates `rbPt` of every vertex in the replaced-crossing
chimney graph `replaceCrossingsGraph (rbSubdivGraph A) (rbCrossingsFin A)` and the ordered outer
boundary point list `rbBoundaryPts A` along the real axis `im = 0`. It proves:

1. Every crossing-gadget vertex lies in its open `4 × 4` box around `(xw, -dg)` (`rbPt_inr_bounds`)
   with `im ≤ -98 < 0` (`rbPt_inr_im_neg`).
2. Every non-boundary vertex has `im ≤ -96`, while boundary vertices (`im = 0`) are precisely the
   active chimney top points `(rbXBase m c f + 8, 0)` and `(rbXBase m c f + 40, 0)`
   (`rbPt_im_eq_zero_iff`).
3. `rbBoundaryPts A` lies in `Set.range (rbPt A)` (`rbBoundaryPts_subset_range`) with strictly
   increasing real parts (`rbBoundaryPts_mono`).
4. `rbPt A` is injective on all non-boundary vertices `{v | (rbPt A v).im < 0}`
   (`rbPt_inj_of_im_neg`).
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph Complex Set

section HalfPlanePoints

/-- Metadata list `((c, f, g), dx)` matching the exact order of crossings in `rbCrossingsFin A`. -/
@[expose]
def rbCrMeta (A : UnweightedGraph) : List (((ℕ × ℕ) × ℕ) × ℕ) :=
  (rbCrossingTriples A.length (edgeListRaw A)).flatMap fun t ↦
    [(t, 0), (t, 32), (t, 16), (t, 48)]

theorem rbCrMeta_length (A : UnweightedGraph) :
    (rbCrMeta A).length = (rbCrossingsFin A).length := by
  simp only [rbCrMeta, rbCrossingsFin_eq, rbCrossings_eq]
  by_cases hV : 0 < rbVertCount A
  · simp [hV, rbTripleCrossings_eq]
  · have hA0 : A.length = 0 := by simp only [rbVertCount_eq] at hV; omega
    simp only [hV, ↓reduceDIte, List.length_nil]
    have htr : rbCrossingTriples A.length (edgeListRaw A) = [] := by
      simp only [rbCrossingTriples_eq]; simp [hA0]
    simp [htr]

/-- List of all active chimneys `(c, f)` in strictly increasing lexicographical order. -/
@[expose]
def rbActiveChimneys (A : UnweightedGraph) : List (ℕ × ℕ) :=
  let E := edgeListRaw A
  let m := E.length
  ((List.range (2 * m * A.length)).filter (rbIsActiveLeg E)).flatMap fun c ↦
    (rbLegChimneys E c (c % m)).map fun f ↦ (c, f)

theorem mem_rbActiveChimneys_iff (A : UnweightedGraph) (p : ℕ × ℕ) :
    p ∈ rbActiveChimneys A ↔
      p.1 < 2 * (edgeListRaw A).length * A.length ∧
      rbIsActiveLeg (edgeListRaw A) p.1 = true ∧
      p.2 ∈ rbLegChimneys (edgeListRaw A) p.1 (p.1 % (edgeListRaw A).length) := by
  unfold rbActiveChimneys
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨c, ⟨hc1, hc2⟩, f, hf, rfl⟩
    exact ⟨hc1, hc2, hf⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p.1, ⟨h1, h2⟩, p.2, h3, rfl⟩

/-- Explicit complex coordinate of every vertex of
`replaceCrossingsGraph (rbSubdivGraph A) (rbCrossingsFin A)`. -/
@[expose] noncomputable def rbPt (A : UnweightedGraph)
    (v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6) : ℂ :=
  match v with
  | Sum.inl a =>
    if h : a.1 < A.length then
      ⟨(((2 * (edgeListRaw A).length * a.1 + (edgeListRaw A).length) *
        rbWidth (edgeListRaw A).length : ℕ) : ℝ), -(rbDBot (edgeListRaw A).length : ℝ)⟩
    else
      let t := (rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'(by
        have := a.2; simp only [rbVertCount_eq] at this; omega)
      ⟨(t.1.1 : ℝ), -(t.1.2 : ℝ)⟩
  | Sum.inr (i, p) =>
    let q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    signCrossingPos ((rbXBase (edgeListRaw A).length q.1.1.1 q.1.1.2 + q.2 : ℕ) : ℝ)
      (-(rbDBar (edgeListRaw A).length q.1.2 : ℝ)) p

/-- Strict separation of open intervals on a line when no endpoint lies in the other's open
interior. -/
theorem open_interval_disjoint_of_no_interior {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (hne : ¬ (a₁ = a₂ ∧ b₁ = b₂))
    (ha2 : ¬ (a₁ < a₂ ∧ a₂ < b₁)) (hb2 : ¬ (a₁ < b₂ ∧ b₂ < b₁))
    (ha1 : ¬ (a₂ < a₁ ∧ a₁ < b₂)) (hb1 : ¬ (a₂ < b₁ ∧ b₁ < b₂)) :
    b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra h
  push Not at h
  obtain ⟨h12, h21⟩ := h
  rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
  · exact ha2 ⟨hlt, h12⟩
  · subst heq
    rcases lt_trichotomy b₁ b₂ with hb | hbeq | hb
    · exact hb1 ⟨h1, hb⟩
    · exact hne ⟨rfl, hbeq⟩
    · exact hb2 ⟨h2, hb⟩
  · exact ha1 ⟨hgt, h21⟩

/-- Every crossing-gadget vertex `(i, p)` has `im ≤ -98` and lies in the closed box
`[xw - 2, xw + 2] × [-dg - 2, -dg + 2]`. -/
theorem rbPt_inr_bounds (A : UnweightedGraph) (_hne : (edgeListRaw A).isEmpty = false)
    (i : Fin (rbCrossingsFin A).length) (p : Fin 6) :
    let E := edgeListRaw A
    let m := E.length
    let q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    let xw := rbXBase m q.1.1.1 q.1.1.2 + q.2
    let dg := rbDBar m q.1.2
    q.1 ∈ rbCrossingTriples A.length E ∧
    q.2 ∈ ({0, 16, 32, 48} : Set ℕ) ∧
    q.1.1.2 < q.1.2 ∧ q.1.2 < m ∧
    ((xw : ℝ) - 2 ≤ (rbPt A (Sum.inr (i, p))).re ∧
      (rbPt A (Sum.inr (i, p))).re ≤ (xw : ℝ) + 2) ∧
    (-(dg : ℝ) - 2 ≤ (rbPt A (Sum.inr (i, p))).im ∧
      (rbPt A (Sum.inr (i, p))).im ≤ -(dg : ℝ) + 2) ∧
    (rbPt A (Sum.inr (i, p))).im ≤ -98 := by
  intro E m q xw dg
  have hmem : q ∈ rbCrMeta A := List.getElem_mem _
  unfold rbCrMeta at hmem
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
  obtain ⟨t, ht, hqt⟩ := hmem
  have ht' := ht
  simp only [rbCrossingTriples_eq] at ht'
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    Bool.and_eq_true, decide_eq_true_eq] at ht'
  obtain ⟨c, _, f, _, g, ⟨hg_lt, ⟨hfg, _⟩, _⟩, rfl⟩ := ht'
  have hq1 : q.1 = ((c, f), g) := by rcases hqt with h | h | h | h <;> rw [h]
  have hq2 : q.2 ∈ ({0, 16, 32, 48} : Set ℕ) := by
    rcases hqt with h | h | h | h <;> rw [h] <;> simp
  have hdg : 100 ≤ dg := by
    change 100 ≤ 100 * ((edgeListRaw A).length - q.1.2)
    rw [hq1]; dsimp only; omega
  have hdgR : (100 : ℝ) ≤ (dg : ℝ) := by exact_mod_cast hdg
  refine ⟨by rw [hq1]; exact ht, hq2, by rw [hq1]; exact hfg, by rw [hq1]; exact hg_lt,
    ?_, ?_, ?_⟩
  · fin_cases p <;> simp only [rbPt, signCrossingPos_eq, xw, q, m, E] <;> constructor <;> linarith
  · fin_cases p <;> simp only [rbPt, signCrossingPos_eq, dg, q, m, E] <;> constructor <;> linarith
  · fin_cases p <;> simp only [rbPt, signCrossingPos_eq] <;> linarith

/-- Every crossing-gadget vertex `(i, p)` has strictly negative imaginary part. -/
theorem rbPt_inr_im_neg (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (i : Fin (rbCrossingsFin A).length) (p : Fin 6) :
    (rbPt A (Sum.inr (i, p))).im < 0 := by
  have h := (rbPt_inr_bounds A hne i p).2.2.2.2.2.2
  linarith

/-- Every internal grid waypoint has depth at most `rbDTrack m`. -/
theorem rbAllInternals_d_le (A : UnweightedGraph) {t : RBTag}
    (ht : t ∈ rbAllInternals A.length (edgeListRaw A)) :
    t.1.2 ≤ rbDTrack (edgeListRaw A).length := by
  simp only [rbAllInternals_eq] at ht
  simp only [List.mem_flatMap, List.mem_range] at ht
  obtain ⟨r, _, htr⟩ := ht
  simp only [rbEdgeInternals_eq] at htr
  simp only [List.mem_append, List.mem_reverse] at htr
  have hleg_le : ∀ {c : ℕ} {t' : RBTag}, t' ∈ rbLegUpPts (edgeListRaw A) c r →
      t'.1.2 ≤ rbDTrack (edgeListRaw A).length := by
    intro c t' htL
    simp only [rbLegUpPts_eq] at htL
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at htL
    rcases htL with (rfl | ⟨_, _, hblk⟩) | rfl
    · exact le_rfl
    · simp only [rbLegChimneyBlock_eq] at hblk
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range] at hblk
      rcases hblk with (((((rfl | rfl) | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) |
        ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) <;>
        simp only [rbDTrack_eq, rbDBar_eq] <;> omega
    · simp only [rbDTrack_eq, rbDBar_eq]; omega
  rcases htr with (hL | hB) | hR
  · exact hleg_le hL
  · simp only [rbBarMidPts_eq] at hB
    simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range] at hB
    obtain ⟨c, _, ⟨f, _, hcb⟩ | hdet⟩ := hB
    · simp only [rbBarCrossBlock_eq] at hcb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcb
      rcases hcb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [rbDTrack_eq, rbDBar_eq] <;> omega
    · split_ifs at hdet with hcond
      · simp only [rbBarDetourBlock_eq] at hdet
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hdet
        rcases hdet with ((((rfl | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) |
          ⟨_, _, rfl | rfl⟩) | rfl) <;> simp only [rbDTrack_eq, rbDBar_eq] <;> omega
      · simp at hdet
  · exact hleg_le hR

private theorem mem_rbAllInternals_elim {n : ℕ} {E : List (ℕ × ℕ)} {t : RBTag}
    (ht : t ∈ rbAllInternals n E) :
    ∃ r < E.length,
      (t ∈ rbLegUpPts E (rbColL E r) r ∨ t ∈ rbBarMidPts n E r) ∨
      t ∈ rbLegUpPts E (rbColR E r) r := by
  rw [rbAllInternals_eq] at ht
  simp only [List.mem_flatMap, List.mem_range] at ht
  obtain ⟨r, hr, htr⟩ := ht
  rw [rbEdgeInternals_eq] at htr
  simp only [List.mem_append, List.mem_reverse] at htr
  exact ⟨r, hr, htr⟩

/-- Every internal grid waypoint with `d > 0` has `isLegTop = false`. -/
theorem rbAllInternals_isLegTop_false_of_pos (A : UnweightedGraph) {t : RBTag}
    (ht : t ∈ rbAllInternals A.length (edgeListRaw A)) (hpos : 0 < t.1.2) :
    t.2 = false := by
  obtain ⟨r, hr, htr⟩ := mem_rbAllInternals_elim ht
  rcases htr with (hL | hB) | hR
  · rcases (mem_rbLegUpPts_spec hr hL).2 with ⟨_, hb2⟩ | ⟨_, hd0, _⟩
    · exact hb2
    · omega
  · rw [rbBarMidPts_eq] at hB
    simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hB
    obtain ⟨c, _, ⟨f, ⟨_, hfr⟩, hcb⟩ | hdet⟩ := hB
    · exact (mem_rbBarCrossBlock_spec (by omega) hcb).2.2.2.2
    · split_ifs at hdet with hcond
      · exact (mem_rbBarDetourBlock_spec hr hdet).2.2.2
      · simp at hdet
  · rcases (mem_rbLegUpPts_spec hr hR).2 with ⟨_, hb2⟩ | ⟨_, hd0, _⟩
    · exact hb2
    · omega

/-- Every internal grid waypoint with `isLegTop = true` has `d = 0`. -/
theorem rbAllInternals_d_eq_zero_of_isLegTop (A : UnweightedGraph) {t : RBTag}
    (ht : t ∈ rbAllInternals A.length (edgeListRaw A)) (hb : t.2 = true) :
    t.1.2 = 0 := by
  by_contra hne
  have := rbAllInternals_isLegTop_false_of_pos A ht (Nat.pos_of_ne_zero hne)
  rw [hb] at this
  exact Bool.noConfusion this

private theorem rbAllInternals_zero_or_ge96 (A : UnweightedGraph) {t : RBTag}
    (ht : t ∈ rbAllInternals A.length (edgeListRaw A)) :
    (t.1.2 = 0 ∧ ∃ p ∈ rbActiveChimneys A,
      t.1.1 = rbXBase (edgeListRaw A).length p.1 p.2 + 8 ∨
      t.1.1 = rbXBase (edgeListRaw A).length p.1 p.2 + 40) ∨
    96 ≤ t.1.2 := by
  obtain ⟨r, hr, htr⟩ := mem_rbAllInternals_elim ht
  have hleg_case : ∀ {c : ℕ}, c < 2 * (edgeListRaw A).length * A.length →
      rbIsActiveLeg (edgeListRaw A) c = true →
      c % (edgeListRaw A).length = r → t ∈ rbLegUpPts (edgeListRaw A) c r →
      (t.1.2 = 0 ∧ ∃ p ∈ rbActiveChimneys A,
        t.1.1 = rbXBase (edgeListRaw A).length p.1 p.2 + 8 ∨
        t.1.1 = rbXBase (edgeListRaw A).length p.1 p.2 + 40) ∨
      96 ≤ t.1.2 := by
    intro c hc_lt hc_act hc_mod htL
    simp only [rbLegUpPts_eq] at htL
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at htL
    rcases htL with (rfl | ⟨i, hi, hmem⟩) | rfl
    · right; simp only [rbDTrack_eq]; omega
    · set cs := rbLegChimneys (edgeListRaw A) c r
      have hf_mem : cs.getD i 0 ∈ rbLegChimneys (edgeListRaw A) c (c % (edgeListRaw A).length) := by
        rw [hc_mod, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      have hf_lt : cs.getD i 0 < r := by
        have h1 := ((mem_rbLegChimneys_iff (edgeListRaw A) c (c % (edgeListRaw A).length) _).mp
          hf_mem).1
        rw [hc_mod] at h1; exact h1
      simp only [rbLegChimneyBlock_eq] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range] at hmem
      rcases hmem with (((((rfl | rfl) | ⟨t', ht', rfl | rfl⟩) | (rfl | rfl)) |
        ⟨t', ht', rfl | rfl⟩) | (rfl | rfl))
      · right; simp only [rbDBar_eq]; omega
      · right; simp only [rbDBar_eq]; omega
      · right; simp only [rbDBar_eq]; omega
      · right; simp only [rbDBar_eq]; omega
      · left
        exact ⟨rfl, (c, cs.getD i 0),
          (mem_rbActiveChimneys_iff A _).mpr ⟨hc_lt, hc_act, hf_mem⟩, Or.inl rfl⟩
      · left
        exact ⟨rfl, (c, cs.getD i 0),
          (mem_rbActiveChimneys_iff A _).mpr ⟨hc_lt, hc_act, hf_mem⟩, Or.inr rfl⟩
      · right; simp only [rbDBar_eq]; omega
      · right; simp only [rbDBar_eq]; omega
      · right; simp only [rbDBar_eq]; omega
      · right; simp only [rbDBar_eq]; omega
    · right; simp only [rbDBar_eq]; omega
  rcases htr with (hL | hB) | hR
  · exact hleg_case (rbColL_lt_bound A hr)
      ((rbIsActiveLeg_iff A _).mpr ⟨r, hr, Or.inl rfl⟩) (rbColL_mod (edgeListRaw A) hr) hL
  · simp only [rbBarMidPts_eq] at hB
    simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hB
    obtain ⟨c, ⟨hc_lt, ⟨hcL, hcR⟩, hc_act⟩, ⟨f, ⟨_, hfr⟩, hcb⟩ | hdet⟩ := hB
    · right
      have hd := (mem_rbBarCrossBlock_spec (f := f) (m := (edgeListRaw A).length) (c := c) (g := r)
        (by omega) hcb).2.2.2.1
      rw [hd]; simp only [rbDBar_eq]; omega
    · split_ifs at hdet with hcond
      · have hf_mem : r ∈ rbLegChimneys (edgeListRaw A) c (c % (edgeListRaw A).length) :=
          (mem_rbLegChimneys_iff (edgeListRaw A) c (c % (edgeListRaw A).length) r).mpr
            ⟨hcond.2, hcL, hcond.1⟩
        simp only [rbBarDetourBlock_eq] at hdet
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hdet
        rcases hdet with ((((rfl | ⟨t', ht', rfl | rfl⟩) | (rfl | rfl)) |
          ⟨t', ht', rfl | rfl⟩) | rfl)
        · right; simp only [rbDBar_eq]; omega
        · right; simp only [rbDBar_eq]; omega
        · right; simp only [rbDBar_eq]; omega
        · left
          exact ⟨rfl, (c, r),
            (mem_rbActiveChimneys_iff A _).mpr ⟨hc_lt, hc_act, hf_mem⟩, Or.inl rfl⟩
        · left
          exact ⟨rfl, (c, r),
            (mem_rbActiveChimneys_iff A _).mpr ⟨hc_lt, hc_act, hf_mem⟩, Or.inr rfl⟩
        · right; simp only [rbDBar_eq]; omega
        · right; simp only [rbDBar_eq]; omega
        · right; simp only [rbDBar_eq]; omega
      · simp at hdet
  · exact hleg_case (rbColR_lt_bound A hr)
      ((rbIsActiveLeg_iff A _).mpr ⟨r, hr, Or.inr rfl⟩) (rbColR_mod (edgeListRaw A) hr) hR

/-- Non-boundary points in `rbPt` have `im ≤ -96 < 0`, while boundary points (`im = 0`) are
precisely `(rbXBase m c f + 8, 0)` and `(rbXBase m c f + 40, 0)` for `(c, f) ∈ rbActiveChimneys A`.
-/
theorem rbPt_im_eq_zero_iff (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6) :
    ((rbPt A v).im = 0 ↔
      ∃ p ∈ rbActiveChimneys A,
        rbPt A v = ⟨(rbXBase (edgeListRaw A).length p.1 p.2 + 8 : ℕ), 0⟩ ∨
        rbPt A v = ⟨(rbXBase (edgeListRaw A).length p.1 p.2 + 40 : ℕ), 0⟩) ∧
    ((rbPt A v).im = 0 ∨ (rbPt A v).im ≤ -96) := by
  have hm_pos : 0 < (edgeListRaw A).length := by
    cases h : edgeListRaw A with
    | nil => simp [h] at hne
    | cons _ _ => simp
  cases v with
  | inr ip =>
    have hle := (rbPt_inr_bounds A hne ip.1 ip.2).2.2.2.2.2.2
    refine ⟨⟨fun h ↦ by linarith, ?_⟩, Or.inr (by linarith)⟩
    rintro ⟨p, _, h | h⟩ <;> (have := congrArg Complex.im h; dsimp only at this; linarith)
  | inl a =>
    by_cases ha : a.1 < A.length
    · have him : (rbPt A (Sum.inl a)).im = -(rbDBot (edgeListRaw A).length : ℝ) := by
        simp [rbPt, ha]
      have hbot : (100 : ℝ) ≤ (rbDBot (edgeListRaw A).length : ℝ) := by
        simp only [rbDBot_eq]; exact_mod_cast (by omega : 100 ≤ 100 * ((edgeListRaw A).length + 2))
      refine ⟨⟨fun h ↦ by linarith, ?_⟩, Or.inr (by linarith)⟩
      rintro ⟨p, _, h | h⟩ <;> (have := congrArg Complex.im h; dsimp only at this; linarith)
    · have hidx : a.1 - A.length < (rbAllInternals A.length (edgeListRaw A)).length := by
        have := a.2; simp only [rbVertCount_eq] at this; omega
      let t := (rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidx
      have ht_mem : t ∈ rbAllInternals A.length (edgeListRaw A) := List.getElem_mem hidx
      have him : (rbPt A (Sum.inl a)).im = -(t.1.2 : ℝ) := by simp [rbPt, ha, t]
      have hpt : rbPt A (Sum.inl a) = ⟨(t.1.1 : ℝ), -(t.1.2 : ℝ)⟩ := by simp [rbPt, ha, t]
      rcases rbAllInternals_zero_or_ge96 A ht_mem with ⟨hd0, p, hp, hx⟩ | hge96
      · refine ⟨⟨fun _ ↦ ⟨p, hp, ?_⟩, fun _ ↦ by rw [him, hd0]; simp⟩,
          Or.inl (by rw [him, hd0]; simp)⟩
        rcases hx with hx | hx
        · left; rw [hpt, hx, hd0]; simp
        · right; rw [hpt, hx, hd0]; simp
      · have h96 : (96 : ℝ) ≤ (t.1.2 : ℝ) := by exact_mod_cast hge96
        refine ⟨⟨fun h ↦ by linarith, ?_⟩, Or.inr (by linarith)⟩
        rintro ⟨p, _, h | h⟩ <;> (have := congrArg Complex.im h; dsimp only at this; linarith)

/-- Boundary list `B` of the reduct `Q_hat`, consisting of `(xBase + 8, 0)` and `(xBase + 40, 0)`
for every active chimney `(c, f)` in strictly increasing `x`-order. -/
@[expose] noncomputable def rbBoundaryPts (A : UnweightedGraph) : List ℂ :=
  (rbActiveChimneys A).flatMap fun p ↦
    [⟨(rbXBase (edgeListRaw A).length p.1 p.2 + 8 : ℕ), 0⟩,
     ⟨(rbXBase (edgeListRaw A).length p.1 p.2 + 40 : ℕ), 0⟩]

theorem rbBoundaryPts_im (A : UnweightedGraph) {z : ℂ} (hz : z ∈ rbBoundaryPts A) :
    z.im = 0 := by
  unfold rbBoundaryPts at hz
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hz
  obtain ⟨p, _, rfl | rfl⟩ := hz <;> rfl

theorem rbPt_im_eq_zero_iff_mem_boundary (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false)
    (v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6) :
    (rbPt A v).im = 0 ↔ rbPt A v ∈ rbBoundaryPts A := by
  rw [(rbPt_im_eq_zero_iff A hne v).1]
  unfold rbBoundaryPts
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

theorem rbBoundaryPts_mono (A : UnweightedGraph) :
    (rbBoundaryPts A).Pairwise (fun z₁ z₂ ↦ z₁.re < z₂.re) := by
  by_cases hm0 : (edgeListRaw A).length = 0
  · simp [rbBoundaryPts, rbActiveChimneys, hm0]
  have hm_pos : 0 < (edgeListRaw A).length := Nat.pos_of_ne_zero hm0
  have hchim_pw : (rbActiveChimneys A).Pairwise
      (fun p₁ p₂ ↦ rbXBase (edgeListRaw A).length p₁.1 p₁.2 + 40 <
        rbXBase (edgeListRaw A).length p₂.1 p₂.2 + 8) := by
    unfold rbActiveChimneys
    rw [List.pairwise_flatMap]
    refine ⟨fun c _ ↦ ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (rbLegChimneys_pairwise_lt (edgeListRaw A) c (c % (edgeListRaw A).length)).imp
        fun {f₁ f₂} hlt ↦ ?_
      simp only [rbXBase_eq]; omega
    · refine ((List.pairwise_lt_range).filter _).imp_of_mem fun {c₁ c₂} _ _ hlt ↦ ?_
      intro p₁ hp₁ p₂ hp₂
      simp only [List.mem_map] at hp₁ hp₂
      obtain ⟨f₁, hf₁, rfl⟩ := hp₁
      obtain ⟨f₂, hf₂, rfl⟩ := hp₂
      have h1 := ((mem_rbLegChimneys_iff (edgeListRaw A) c₁ (c₁ % (edgeListRaw A).length) f₁).mp
        hf₁).1
      have h2 : c₁ % (edgeListRaw A).length < (edgeListRaw A).length := Nat.mod_lt c₁ hm_pos
      have hf1_lt : f₁ < (edgeListRaw A).length := by omega
      simp only [rbXBase_eq, rbWidth_eq]
      have : (c₁ + 1) * (100 * ((edgeListRaw A).length + 1)) ≤
          c₂ * (100 * ((edgeListRaw A).length + 1)) := Nat.mul_le_mul_right _ hlt
      nlinarith
  unfold rbBoundaryPts
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ ↦ ?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    exact_mod_cast (by omega :
      rbXBase (edgeListRaw A).length p.1 p.2 + 8 < rbXBase (edgeListRaw A).length p.1 p.2 + 40)
  · refine hchim_pw.imp fun {p₁ p₂} hlt z₁ hz₁ z₂ hz₂ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;>
      · dsimp only; exact_mod_cast (by omega : _ < _)

theorem rbBoundaryPts_subset_range (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {z : ℂ} (hz : z ∈ rbBoundaryPts A) :
    z ∈ Set.range (rbPt A) := by
  unfold rbBoundaryPts at hz
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hz
  obtain ⟨⟨c, f⟩, hcf, hz_eq⟩ := hz
  obtain ⟨hc_lt, hc_act, hf_mem⟩ := (mem_rbActiveChimneys_iff A (c, f)).mp hcf
  have hm_pos : 0 < (edgeListRaw A).length := by
    cases h : edgeListRaw A with
    | nil => simp [h] at hne
    | cons _ _ => simp
  have hf_spec := (mem_rbLegChimneys_iff (edgeListRaw A) c (c % (edgeListRaw A).length) f).mp hf_mem
  have hf_lt : f < (edgeListRaw A).length := lt_trans hf_spec.1 (Nat.mod_lt c hm_pos)
  have hmem_bar :
      ((rbXBase (edgeListRaw A).length c f + 8, 0), false) ∈
        rbEdgeInternals A.length (edgeListRaw A) f ∧
      ((rbXBase (edgeListRaw A).length c f + 40, 0), false) ∈
        rbEdgeInternals A.length (edgeListRaw A) f := by
    have hdet_sub : ∀ t ∈ rbBarDetourBlock (edgeListRaw A).length c f,
        t ∈ rbEdgeInternals A.length (edgeListRaw A) f := by
      intro t ht
      simp only [rbEdgeInternals_eq]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp only [rbBarMidPts_eq]
      simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨c, ⟨hc_lt, ⟨hf_spec.2.1, hf_spec.2.2.le⟩, hc_act⟩, Or.inr ?_⟩
      simp only [hf_spec.2.2, hf_spec.1, and_self, ↓reduceIte, ht]
    constructor <;> apply hdet_sub <;> simp only [rbBarDetourBlock_eq] <;> simp
  have hmem_all : ∀ t, t ∈ rbEdgeInternals A.length (edgeListRaw A) f →
      ∃ a : Fin (rbVertCount A), rbPt A (Sum.inl a) = ⟨(t.1.1 : ℝ), -(t.1.2 : ℝ)⟩ := by
    intro t ht
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ht
    obtain ⟨hlt, hgetAll⟩ := rbAllInternals_getElem_of_edge A.length (edgeListRaw A) hf_lt hj
    let a : Fin (rbVertCount A) :=
      ⟨A.length + (rbEdgeOffset A.length (edgeListRaw A) f - A.length + j), by
        simp only [rbVertCount_eq]; omega⟩
    refine ⟨a, ?_⟩
    have hnot : ¬ a.1 < A.length := by simp [a]
    simp only [rbPt, hnot, ↓reduceDIte, a, Nat.add_sub_cancel_left, hgetAll, hget]
  rcases hz_eq with rfl | rfl
  · obtain ⟨a, ha⟩ := hmem_all _ hmem_bar.1
    exact ⟨Sum.inl a, by simpa using ha⟩
  · obtain ⟨a, ha⟩ := hmem_all _ hmem_bar.2
    exact ⟨Sum.inl a, by simpa using ha⟩

/-- `rbCrMeta A` has no duplicate entries. -/
theorem rbCrMeta_nodup (A : UnweightedGraph) : (rbCrMeta A).Nodup := by
  have htr_nd : (rbCrossingTriples A.length (edgeListRaw A)).Nodup := by
    simp only [rbCrossingTriples_eq]
    rw [List.nodup_flatMap]
    refine ⟨fun c _ ↦ ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun f _ ↦ (List.nodup_range.filter _).map fun _ _ h ↦ congrArg Prod.snd h, ?_⟩
      refine (rbLegChimneys_nodup (edgeListRaw A) c (c % (edgeListRaw A).length)).imp
        fun {f₁ f₂} hne ↦ ?_
      change List.Disjoint _ _; rw [List.disjoint_left]
      intro x hx1 hx2; simp only [List.mem_map] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2
      exact hne (congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2) h).symm
    · refine (List.nodup_range.filter _).imp fun {c₁ c₂} hne ↦ ?_
      change List.Disjoint _ _; rw [List.disjoint_left]
      intro x hx1 hx2; simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
      obtain ⟨_, _, _, _, rfl⟩ := hx1; obtain ⟨_, _, _, _, h⟩ := hx2
      exact hne (congrArg (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) h).symm
  unfold rbCrMeta
  rw [List.nodup_flatMap]
  refine ⟨fun _ _ ↦ by simp, ?_⟩
  refine htr_nd.imp fun {t₁ t₂} hne ↦ ?_
  change List.Disjoint _ _; rw [List.disjoint_left]
  intro x hx1 hx2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
  rcases hx1 with rfl | rfl | rfl | rfl <;> rcases hx2 with h | h | h | h <;>
    exact hne (congrArg Prod.fst h)

/-- Two distinct crossing boxes are separated by at least `16` in `x` or at least `100` in `y`. -/
theorem rbCrMeta_box_sep (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {i j : Fin (rbCrossingsFin A).length} (hij : i ≠ j) :
    let m := (edgeListRaw A).length
    let qi := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    let qj := (rbCrMeta A)[j.1]'(by rw [rbCrMeta_length]; exact j.2)
    let xi := rbXBase m qi.1.1.1 qi.1.1.2 + qi.2
    let xj := rbXBase m qj.1.1.1 qj.1.1.2 + qj.2
    let di := rbDBar m qi.1.2
    let dj := rbDBar m qj.1.2
    (xi + 16 ≤ xj ∨ xj + 16 ≤ xi) ∨ (di + 100 ≤ dj ∨ dj + 100 ≤ di) := by
  intro m qi qj xi xj di dj
  have hbi := rbPt_inr_bounds A hne i 0
  have hbj := rbPt_inr_bounds A hne j 0
  have hqne : qi ≠ qj := fun h ↦
    hij (Fin.ext ((List.Nodup.getElem_inj_iff (rbCrMeta_nodup A)).mp h))
  have hq2i : qi.2 ∈ ({0, 16, 32, 48} : Set ℕ) := hbi.2.1
  have hq2j : qj.2 ∈ ({0, 16, 32, 48} : Set ℕ) := hbj.2.1
  have hfi : qi.1.1.2 < qi.1.2 := hbi.2.2.1
  have hgi : qi.1.2 < m := hbi.2.2.2.1
  have hfj : qj.1.1.2 < qj.1.2 := hbj.2.2.1
  have hgj : qj.1.2 < m := hbj.2.2.2.1
  by_cases hg : qi.1.2 = qj.1.2
  · left
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2i hq2j
    have hqi_le : qi.2 ≤ 48 := by rcases hq2i with h | h | h | h <;> omega
    have hqj_le : qj.2 ≤ 48 := by rcases hq2j with h | h | h | h <;> omega
    by_cases hc : qi.1.1.1 = qj.1.1.1
    · simp only [xi, xj, rbXBase_eq, rbWidth_eq]
      rw [hc]
      have hne_fo : qi.1.1.2 ≠ qj.1.1.2 ∨ qi.2 ≠ qj.2 := by
        by_contra h; push Not at h
        exact hqne (Prod.ext (Prod.ext (Prod.ext hc h.1) hg) h.2)
      rcases hq2i with hi | hi | hi | hi <;> rcases hq2j with hj | hj | hj | hj <;> omega
    · rcases lt_or_gt_of_ne hc with hlt | hgt
      · left
        simp only [xi, xj, rbXBase_eq, rbWidth_eq]
        have : (qi.1.1.1 + 1) * (100 * (m + 1)) ≤ qj.1.1.1 * (100 * (m + 1)) :=
          Nat.mul_le_mul_right _ hlt
        nlinarith
      · right
        simp only [xi, xj, rbXBase_eq, rbWidth_eq]
        have : (qj.1.1.1 + 1) * (100 * (m + 1)) ≤ qi.1.1.1 * (100 * (m + 1)) :=
          Nat.mul_le_mul_right _ hgt
        nlinarith
  · right
    simp only [di, dj, rbDBar_eq]
    rcases lt_or_gt_of_ne hg with hlt | hgt
    · right; omega
    · left; omega

private theorem rbAllInternals_mod_spec (A : UnweightedGraph) {t : RBTag}
    (ht : t ∈ rbAllInternals A.length (edgeListRaw A)) :
    (t.1.2 % 100 = 0 ∧
      (t.1.1 % rbWidth (edgeListRaw A).length + 4) % 100 ∈
        ({0, 4, 8, 12, 14, 16, 24, 32, 36, 40, 44, 48, 56, 68} : Set ℕ)) ∨
    t.1.2 % 100 ∈ ({4, 20, 80, 96} : Set ℕ) := by
  simp only [rbAllInternals_eq] at ht
  simp only [List.mem_flatMap, List.mem_range] at ht
  obtain ⟨r, hr, htr⟩ := ht
  have hmod100 : ∀ x, (x % rbWidth (edgeListRaw A).length + 4) % 100 = (x + 4) % 100 := by
    intro x
    have hk : rbWidth (edgeListRaw A).length = 100 * ((edgeListRaw A).length + 1) := rfl
    have : x % (100 * ((edgeListRaw A).length + 1)) % 100 = x % 100 :=
      Nat.mod_mul_right_mod x 100 ((edgeListRaw A).length + 1)
    rw [hk]; omega
  have hleg_mod : ∀ {c : ℕ}, t ∈ rbLegUpPts (edgeListRaw A) c r →
      (t.1.2 % 100 = 0 ∧
        (t.1.1 % rbWidth (edgeListRaw A).length + 4) % 100 ∈
          ({0, 4, 8, 12, 14, 16, 24, 32, 36, 40, 44, 48, 56, 68} : Set ℕ)) ∨
      t.1.2 % 100 ∈ ({4, 20, 80, 96} : Set ℕ) := by
    intro c htL
    have hstrip100 : ∀ d, (c * rbWidth (edgeListRaw A).length + d) % 100 = d % 100 := by
      intro d
      have hW : c * rbWidth (edgeListRaw A).length = 100 * (c * ((edgeListRaw A).length + 1)) := by
        simp only [rbWidth_eq]; ring
      rw [hW]; omega
    simp only [rbLegUpPts_eq] at htL
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at htL
    rcases htL with (rfl | ⟨idx, hidx, hblk⟩) | rfl
    · left; refine ⟨by dsimp only; simp only [rbDTrack_eq]; omega, ?_⟩
      dsimp only; rw [hmod100]; simp only [rbXStart_eq]; rw [Nat.add_assoc, hstrip100]
      simp
    · have hf_lt : (rbLegChimneys (edgeListRaw A) c r).getD idx 0 < r := by
        rw [List.getD_eq_getElem _ _ hidx]
        exact ((mem_rbLegChimneys_iff (edgeListRaw A) c r _).mp (List.getElem_mem hidx)).1
      simp only [rbLegChimneyBlock_eq] at hblk
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range] at hblk
      rcases hblk with (((((rfl | rfl) | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) |
        ⟨_, _, rfl | rfl⟩) | (rfl | rfl))
      · right; dsimp only; simp only [rbDBar_eq]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · right; dsimp only; simp only [rbDBar_eq]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · right; dsimp only; simp only [rbDBar_eq]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · right; dsimp only; simp only [rbDBar_eq]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · left; refine ⟨rfl, ?_⟩
        dsimp only; rw [hmod100]; simp only [rbXBase_eq]
        rw [Nat.add_assoc, Nat.add_assoc, hstrip100]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      · left; refine ⟨rfl, ?_⟩
        dsimp only; rw [hmod100]; simp only [rbXBase_eq]
        rw [Nat.add_assoc, Nat.add_assoc, hstrip100]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      · right; dsimp only; simp only [rbDBar_eq]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · right; dsimp only; simp only [rbDBar_eq]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · right; dsimp only; simp only [rbDBar_eq]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · right; dsimp only; simp only [rbDBar_eq]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
    · left; refine ⟨by dsimp only; simp only [rbDBar_eq]; omega, ?_⟩
      dsimp only; rw [hmod100]; simp only [rbXEnd_eq]
      split_ifs
      · simp only [rbXStart_eq]; rw [Nat.add_assoc, hstrip100]; simp
      · simp only [rbXBase_eq]; rw [Nat.add_assoc, Nat.add_assoc, hstrip100]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  simp only [rbEdgeInternals_eq] at htr
  simp only [List.mem_append, List.mem_reverse] at htr
  rcases htr with (hL | hB) | hR
  · exact hleg_mod hL
  · simp only [rbBarMidPts_eq] at hB
    simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hB
    obtain ⟨c, _, ⟨f, ⟨_, hfr⟩, hcb⟩ | hdet⟩ := hB
    · left
      have hsp := mem_rbBarCrossBlock_spec (by omega) hcb
      refine ⟨by rw [hsp.2.2.2.1]; simp only [rbDBar_eq]; omega, ?_⟩
      have hr1 := hsp.2.2.1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1 ⊢; omega
    · split_ifs at hdet with hcond
      · have hsp := mem_rbBarDetourBlock_spec hr hdet
        have hx_mem : (t.1.1 % rbWidth (edgeListRaw A).length + 4) % 100 ∈
            ({0, 4, 8, 12, 14, 16, 24, 32, 36, 40, 44, 48, 56, 68} : Set ℕ) := by
          rcases hsp.2.2.1 with hr1 | ⟨hr1, _⟩ <;>
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1 ⊢ <;> omega
        simp only [rbBarDetourBlock_eq] at hdet
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hdet
        rcases hdet with ((((rfl | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) |
          ⟨_, _, rfl | rfl⟩) | rfl)
        · exact Or.inl ⟨by dsimp only; simp only [rbDBar_eq]; omega, hx_mem⟩
        · right; dsimp only; simp only [rbDBar_eq]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        · right; dsimp only; simp only [rbDBar_eq]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        · exact Or.inl ⟨rfl, hx_mem⟩
        · exact Or.inl ⟨rfl, hx_mem⟩
        · right; dsimp only; simp only [rbDBar_eq]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        · right; dsimp only; simp only [rbDBar_eq]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        · exact Or.inl ⟨by dsimp only; simp only [rbDBar_eq]; omega, hx_mem⟩
      · simp at hdet
  · exact hleg_mod hR

private theorem rbAllInternals_not_eq_crossing_base (A : UnweightedGraph) {t : RBTag}
    (ht : t ∈ rbAllInternals A.length (edgeListRaw A))
    {c f g dx : ℕ} (hfg : f < g) (hg : g < (edgeListRaw A).length)
    (hdx : dx = 0 ∨ dx = 32)
    (hx : t.1.1 = rbXBase (edgeListRaw A).length c f + dx)
    (hd : t.1.2 = rbDBar (edgeListRaw A).length g) : False := by
  have hmod100 : ∀ x, (x % rbWidth (edgeListRaw A).length + 4) % 100 = (x + 4) % 100 := by
    intro x
    have hk : rbWidth (edgeListRaw A).length = 100 * ((edgeListRaw A).length + 1) := rfl
    have : x % (100 * ((edgeListRaw A).length + 1)) % 100 = x % 100 :=
      Nat.mod_mul_right_mod x 100 ((edgeListRaw A).length + 1)
    rw [hk]; omega
  have hstrip : 100 * (f + 1) + dx < rbWidth (edgeListRaw A).length := by
    simp only [rbWidth_eq]; rcases hdx with rfl | rfl <;> omega
  have hdiv_t : t.1.1 % rbWidth (edgeListRaw A).length = 100 * (f + 1) + dx := by
    rw [hx]; simp only [rbXBase_eq]; rw [Nat.add_assoc, rbStrip_mod hstrip]
  have hx_mod : (t.1.1 + 4) % 100 = dx + 4 := by
    rw [← hmod100, hdiv_t]; rcases hdx with rfl | rfl <;> omega
  have hd_mod : t.1.2 % 100 = 0 := by rw [hd]; simp only [rbDBar_eq]; omega
  have hd_pos : 0 < t.1.2 := by rw [hd]; simp only [rbDBar_eq]; omega
  have hnot_leg : ∀ {c' r : ℕ}, r < (edgeListRaw A).length →
      t ∉ rbLegUpPts (edgeListRaw A) c' r := by
    intro c' r hr htL
    have hsp := mem_rbLegUpPts_spec hr htL
    rcases hsp.2 with ⟨hr1, _⟩ | ⟨hr1, hd0', _⟩
    · rw [hmod100] at hr1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1
      rcases hdx with rfl | rfl <;> omega
    · omega
  obtain ⟨r, hr, htr⟩ := mem_rbAllInternals_elim ht
  rcases htr with (hL | hB) | hR
  · exact hnot_leg hr hL
  · simp only [rbBarMidPts_eq] at hB
    simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hB
    obtain ⟨c', _, ⟨f', ⟨_, hfr'⟩, hcb⟩ | hdet⟩ := hB
    · have hsp := mem_rbBarCrossBlock_spec (by omega) hcb
      have hr1 := hsp.2.2.1
      rw [hmod100] at hr1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1
      rcases hdx with rfl | rfl <;> omega
    · split_ifs at hdet with hcond
      · have hsp := mem_rbBarDetourBlock_spec hr hdet
        have hr_eq_g : r = g := by
          simp only [rbBarDetourBlock_eq] at hdet
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_flatMap, List.mem_range] at hdet
          rcases hdet with ((((rfl | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) |
            ⟨_, _, rfl | rfl⟩) | rfl)
          · dsimp only at hd; simp only [rbDBar_eq] at hd; omega
          · dsimp only at hd_mod; simp only [rbDBar_eq] at hd_mod; omega
          · dsimp only at hd_mod; simp only [rbDBar_eq] at hd_mod; omega
          · dsimp only at hd_pos; omega
          · dsimp only at hd_pos; omega
          · dsimp only at hd_mod; simp only [rbDBar_eq] at hd_mod; omega
          · dsimp only at hd_mod; simp only [rbDBar_eq] at hd_mod; omega
          · dsimp only at hd; simp only [rbDBar_eq] at hd; omega
        have hbar_mod := hsp.2.1
        rcases hdx with rfl | rfl <;> omega
      · simp at hdet
  · exact hnot_leg hr hR

/-- No grid vertex (`Sum.inl a`) lies inside the closed box `[xw - 2, xw + 2] × [-dg - 2, -dg + 2]`
of any crossing gadget `i`. -/
theorem rbPt_inl_not_mem_crossBox (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (a : Fin (rbVertCount A)) (i : Fin (rbCrossingsFin A).length) :
    let m := (edgeListRaw A).length
    let q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
    let xw := rbXBase m q.1.1.1 q.1.1.2 + q.2
    let dg := rbDBar m q.1.2
    ¬ (((xw : ℝ) - 2 ≤ (rbPt A (Sum.inl a)).re ∧ (rbPt A (Sum.inl a)).re ≤ (xw : ℝ) + 2) ∧
       (-(dg : ℝ) - 2 ≤ (rbPt A (Sum.inl a)).im ∧ (rbPt A (Sum.inl a)).im ≤ -(dg : ℝ) + 2)) := by
  intro m q xw dg ⟨⟨hreL, hreR⟩, ⟨himL, himR⟩⟩
  have hb := rbPt_inr_bounds A hne i 0
  have hq2 : q.2 ∈ ({0, 16, 32, 48} : Set ℕ) := hb.2.1
  have hfl : q.1.1.2 < q.1.2 := hb.2.2.1
  have hgl : q.1.2 < m := hb.2.2.2.1
  by_cases ha : a.1 < A.length
  · simp only [rbPt, ha, ↓reduceDIte] at himL
    have hdg_le : dg ≤ 100 * m := by simp only [dg, rbDBar_eq]; omega
    have hbot : rbDBot m = 100 * (m + 2) := rfl
    have h1 : (rbDBot m : ℝ) ≤ (dg : ℝ) + 2 := by linarith
    have h2 : rbDBot m ≤ dg + 2 := by exact_mod_cast h1
    omega
  · have hidx : a.1 - A.length < (rbAllInternals A.length (edgeListRaw A)).length := by
      have := a.2; simp only [rbVertCount_eq] at this; omega
    have ht_mem : (rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidx ∈
        rbAllInternals A.length (edgeListRaw A) := List.getElem_mem _
    simp only [rbPt, ha, ↓reduceDIte] at hreL hreR himL himR
    revert ht_mem hreL hreR himL himR
    generalize (rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidx = t
    intro ht_mem hreL hreR himL himR
    have hdg_ge : 100 ≤ dg := by simp only [dg, rbDBar_eq]; omega
    have hdg_mod : dg % 100 = 0 := by simp only [dg, rbDBar_eq]; omega
    have hxw_ge : 100 ≤ xw := by simp only [xw, rbXBase_eq]; omega
    have ht_d_range : dg - 2 ≤ t.1.2 ∧ t.1.2 ≤ dg + 2 := by
      constructor
      · have h1 : ((dg - 2 : ℕ) : ℝ) ≤ (t.1.2 : ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num; linarith
        exact_mod_cast h1
      · have h1 : (t.1.2 : ℝ) ≤ ((dg + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h1
    have ht_x_range : xw - 2 ≤ t.1.1 ∧ t.1.1 ≤ xw + 2 := by
      constructor
      · have h1 : ((xw - 2 : ℕ) : ℝ) ≤ (t.1.1 : ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num; linarith
        exact_mod_cast h1
      · have h1 : (t.1.1 : ℝ) ≤ ((xw + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h1
    have ht_mod := rbAllInternals_mod_spec A ht_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2
    have hxw_mod : (xw % rbWidth m + 4) % 100 = q.2 + 4 := by
      have hoff : 100 * (q.1.1.2 + 1) + q.2 < rbWidth m := by
        simp only [rbWidth_eq]
        rcases hq2 with h | h | h | h <;> omega
      simp only [xw, rbXBase_eq]
      rw [Nat.add_assoc, rbStrip_mod hoff]
      rcases hq2 with h | h | h | h <;> omega
    have hmod100 : ∀ x, (x % rbWidth m + 4) % 100 = (x + 4) % 100 := by
      intro x
      have hk : rbWidth m = 100 * (m + 1) := rfl
      have : x % (100 * (m + 1)) % 100 = x % 100 := Nat.mod_mul_right_mod x 100 (m + 1)
      rw [hk]; omega
    rw [hmod100] at ht_mod hxw_mod
    rcases ht_mod with ⟨hd0, hxm⟩ | hdm
    · have ht_d_eq : t.1.2 = dg := by omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxm
      have ht_x_eq : t.1.1 = xw ∧ (q.2 = 0 ∨ q.2 = 32) := by
        rcases hq2 with hq | hq | hq | hq <;>
          rcases hxm with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      exact rbAllInternals_not_eq_crossing_base A ht_mem hfl hgl
        ht_x_eq.2 ht_x_eq.1 ht_d_eq
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdm
      omega

/-- Injectivity of `rbPt` on non-boundary vertices (`im < 0`). -/
theorem rbPt_inj_of_im_neg (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    {u v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6}
    (hu : (rbPt A u).im < 0) (heq : rbPt A u = rbPt A v) : u = v := by
  have hm_pos : 0 < (edgeListRaw A).length := by
    cases h : edgeListRaw A with
    | nil => simp [h] at hne
    | cons _ _ => simp
  rcases u with a | ⟨i, p⟩ <;> rcases v with b | ⟨j, q⟩
  · by_cases ha : a.1 < A.length <;> by_cases hb : b.1 < A.length
    · have hre := congrArg Complex.re heq
      simp only [rbPt, ha, hb, ↓reduceDIte] at hre
      have hnat : (2 * (edgeListRaw A).length * a.1 + (edgeListRaw A).length) *
            rbWidth (edgeListRaw A).length =
          (2 * (edgeListRaw A).length * b.1 + (edgeListRaw A).length) *
            rbWidth (edgeListRaw A).length := by
        exact_mod_cast hre
      have hW : 0 < rbWidth (edgeListRaw A).length := by simp only [rbWidth_eq]; omega
      have h1 := Nat.eq_of_mul_eq_mul_right hW hnat
      exact congrArg Sum.inl (Fin.ext (by nlinarith))
    · exfalso
      have him := congrArg Complex.im heq
      simp only [rbPt, ha, hb, ↓reduceDIte] at him
      have hidx : b.1 - A.length < (rbAllInternals A.length (edgeListRaw A)).length := by
        have := b.2; simp only [rbVertCount_eq] at this; omega
      have hnat_r : (rbDBot (edgeListRaw A).length : ℝ) =
          (((rbAllInternals A.length (edgeListRaw A))[b.1 - A.length]'hidx).1.2 : ℝ) := by
        linarith
      have hnat : rbDBot (edgeListRaw A).length =
          ((rbAllInternals A.length (edgeListRaw A))[b.1 - A.length]'hidx).1.2 := by
        exact_mod_cast hnat_r
      have hle := rbAllInternals_d_le A (List.getElem_mem hidx)
      simp only [rbDBot_eq] at hnat; simp only [rbDTrack_eq] at hle; omega
    · exfalso
      have him := congrArg Complex.im heq
      simp only [rbPt, ha, hb, ↓reduceDIte] at him
      have hidx : a.1 - A.length < (rbAllInternals A.length (edgeListRaw A)).length := by
        have := a.2; simp only [rbVertCount_eq] at this; omega
      have hnat_r :
          (((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidx).1.2 : ℝ) =
          (rbDBot (edgeListRaw A).length : ℝ) := by
        linarith
      have hnat : ((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidx).1.2 =
          rbDBot (edgeListRaw A).length := by
        exact_mod_cast hnat_r
      have hle := rbAllInternals_d_le A (List.getElem_mem hidx)
      simp only [rbDBot_eq] at hnat; simp only [rbDTrack_eq] at hle; omega
    · have hidxa : a.1 - A.length < (rbAllInternals A.length (edgeListRaw A)).length := by
        have := a.2; simp only [rbVertCount_eq] at this; omega
      have hidxb : b.1 - A.length < (rbAllInternals A.length (edgeListRaw A)).length := by
        have := b.2; simp only [rbVertCount_eq] at this; omega
      have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      simp only [rbPt, ha, hb, ↓reduceDIte] at hre him hu
      have hx_eq : ((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidxa).1.1 =
          ((rbAllInternals A.length (edgeListRaw A))[b.1 - A.length]'hidxb).1.1 := by
        exact_mod_cast hre
      have hd_r :
          (((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidxa).1.2 : ℝ) =
          (((rbAllInternals A.length (edgeListRaw A))[b.1 - A.length]'hidxb).1.2 : ℝ) := by
        linarith
      have hd_eq : ((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidxa).1.2 =
          ((rbAllInternals A.length (edgeListRaw A))[b.1 - A.length]'hidxb).1.2 := by
        exact_mod_cast hd_r
      have hda_pos : 0 < ((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidxa).1.2 := by
        have : (0 : ℝ) <
            (((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidxa).1.2 : ℝ) := by
          linarith
        exact_mod_cast this
      have hba : ((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidxa).2 = false :=
        rbAllInternals_isLegTop_false_of_pos A (List.getElem_mem hidxa) hda_pos
      have hbb : ((rbAllInternals A.length (edgeListRaw A))[b.1 - A.length]'hidxb).2 = false :=
        rbAllInternals_isLegTop_false_of_pos A (List.getElem_mem hidxb) (by omega)
      have htag_eq : (rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidxa =
          (rbAllInternals A.length (edgeListRaw A))[b.1 - A.length]'hidxb :=
        Prod.ext (Prod.ext hx_eq hd_eq) (hba.trans hbb.symm)
      have hidx := (List.Nodup.getElem_inj_iff (rbAllInternals_nodup A)).mp htag_eq
      exact congrArg Sum.inl (Fin.ext (by omega))
  · exfalso
    have hbj := rbPt_inr_bounds A hne j q
    exact rbPt_inl_not_mem_crossBox A hne a j ⟨heq ▸ hbj.2.2.2.2.1, heq ▸ hbj.2.2.2.2.2.1⟩
  · exfalso
    have hbi := rbPt_inr_bounds A hne i p
    exact rbPt_inl_not_mem_crossBox A hne b i ⟨heq.symm ▸ hbi.2.2.2.2.1, heq.symm ▸ hbi.2.2.2.2.2.1⟩
  · by_cases hij : i = j
    · subst hij
      exact congrArg Sum.inr (Prod.ext rfl (signCrossingPos_inj _ _ heq))
    · exfalso
      have hsep := rbCrMeta_box_sep A hne hij
      have hbi := rbPt_inr_bounds A hne i p
      have hbj := rbPt_inr_bounds A hne j q
      have hre1 := hbi.2.2.2.2.1; have hre2 := hbj.2.2.2.2.1
      have him1 := hbi.2.2.2.2.2.1; have him2 := hbj.2.2.2.2.2.1
      rw [heq] at hre1 him1
      rcases hsep with (hx | hx) | (hd | hd)
      · have : ((rbXBase (edgeListRaw A).length
              ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.1.1
              ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.1.2 +
              ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).2 : ℕ) : ℝ) + 16 ≤
            ((rbXBase (edgeListRaw A).length
              ((rbCrMeta A)[j.1]'(by rw [rbCrMeta_length]; exact j.2)).1.1.1
              ((rbCrMeta A)[j.1]'(by rw [rbCrMeta_length]; exact j.2)).1.1.2 +
              ((rbCrMeta A)[j.1]'(by rw [rbCrMeta_length]; exact j.2)).2 : ℕ) : ℝ) := by
          exact_mod_cast hx
        linarith
      · have : ((rbXBase (edgeListRaw A).length
              ((rbCrMeta A)[j.1]'(by rw [rbCrMeta_length]; exact j.2)).1.1.1
              ((rbCrMeta A)[j.1]'(by rw [rbCrMeta_length]; exact j.2)).1.1.2 +
              ((rbCrMeta A)[j.1]'(by rw [rbCrMeta_length]; exact j.2)).2 : ℕ) : ℝ) + 16 ≤
            ((rbXBase (edgeListRaw A).length
              ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.1.1
              ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.1.2 +
              ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).2 : ℕ) : ℝ) := by
          exact_mod_cast hx
        linarith
      · have : ((rbDBar (edgeListRaw A).length
              ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.2 : ℕ) : ℝ) + 100 ≤
            ((rbDBar (edgeListRaw A).length
              ((rbCrMeta A)[j.1]'(by rw [rbCrMeta_length]; exact j.2)).1.2 : ℕ) : ℝ) := by
          exact_mod_cast hd
        linarith
      · have : ((rbDBar (edgeListRaw A).length
              ((rbCrMeta A)[j.1]'(by rw [rbCrMeta_length]; exact j.2)).1.2 : ℕ) : ℝ) + 100 ≤
            ((rbDBar (edgeListRaw A).length
              ((rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)).1.2 : ℕ) : ℝ) := by
          exact_mod_cast hd
        linarith

end HalfPlanePoints

section PointsAPI

theorem rbCrMeta_eq (A : UnweightedGraph) :
    rbCrMeta A =
      (rbCrossingTriples A.length (edgeListRaw A)).flatMap fun t ↦
        [(t, 0), (t, 32), (t, 16), (t, 48)] := rfl

theorem rbPt_inl (A : UnweightedGraph) (a : Fin (rbVertCount A)) :
    rbPt A (Sum.inl a) =
      if h : a.1 < A.length then
        ⟨(((2 * (edgeListRaw A).length * a.1 + (edgeListRaw A).length) *
          rbWidth (edgeListRaw A).length : ℕ) : ℝ), -(rbDBot (edgeListRaw A).length : ℝ)⟩
      else
        let t := (rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'(by
          have hlt : a.1 < A.length + (rbAllInternals A.length (edgeListRaw A)).length := a.2
          omega)
        ⟨(t.1.1 : ℝ), -(t.1.2 : ℝ)⟩ := rfl

theorem rbPt_inr (A : UnweightedGraph) (i : Fin (rbCrossingsFin A).length) (p : Fin 6) :
    rbPt A (Sum.inr (i, p)) =
      (let q := (rbCrMeta A)[i.1]'(by rw [rbCrMeta_length]; exact i.2)
       signCrossingPos ((rbXBase (edgeListRaw A).length q.1.1.1 q.1.1.2 + q.2 : ℕ) : ℝ)
         (-(rbDBar (edgeListRaw A).length q.1.2 : ℝ)) p) := rfl

theorem rbBoundaryPts_eq (A : UnweightedGraph) :
    rbBoundaryPts A =
      (rbActiveChimneys A).flatMap fun p ↦
        [⟨(rbXBase (edgeListRaw A).length p.1 p.2 + 8 : ℕ), 0⟩,
         ⟨(rbXBase (edgeListRaw A).length p.1 p.2 + 40 : ℕ), 0⟩] := rfl

end PointsAPI

end Papers.arxiv_2108_12879
