module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05638.BatchRange
public import Papers.arxiv_2106_05638.Conform
public import Papers.arxiv_2106_05638.DirectSweep
import Mathlib.Tactic.Linarith
import Papers.arxiv_2106_05638.Geometry

/-!
# Cross-Safety Trees and Symmetry Homomorphisms (`main.tex:434-541`)

Formalizes:
- The 8-way quadrant-and-color symmetry transformation `transformPt`, together with its
  query-preserving comparison-algorithm homomorphism `transformCompM` and range-query
  homomorphism `transformBoxQuery`, allowing all four quadrants and both colors to share one
  `(red, NE)` cross-safety tree implementation without duplication.
- The `CrossSafetyTree` data structure (`main.tex:438-459`) and its `WellFormed` invariant
  (kd-tree cell containment, median-split balance, cross-safe leaves, minimum red box-points,
  and sorted relevant minimal blue points).
- Lemma `lemma:relevant-points-suffice` (`main.tex:486-494`).
- The two-phase batch-compatible cross-safety tree query routines `findCornerLeafM`,
  `queryInsideM` (`lemma:case-inside`), and `queryCrossSafetyTreeM` (`lemma:case-interior-node`,
  `lemma:case-leaf-side`, `lemma:case-leaf-corner`).

## Main definitions

- `transformPt`, `transformCompOp`, `transformCompM`, `transformBoxQuery`
- `KDCell`, `PointBox`, `CrossSafetyTree`, `CrossSafetyTree.WellFormed`
- `CSTQueryRes`, `findCornerLeafM`, `queryInsideM`, `queryCrossSafetyTreeM`

## Main results

- `eval_transformCompM`, `countQueries_transformCompM`, `contains_transformBoxQuery`
- `transformPt_isColorCrossSafe`, `transformPt_isColorQuadSafe`, `structuralEntropy_transformPt`
- `lemma_relevant_points_suffice`
- `findCornerLeafM_countQueries_le`, `queryInsideM_countQueries_le`
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib Cslib.Query

/-! ### Quadrant-and-color symmetry homomorphisms -/

/-- Transforms a colored point by reflecting coordinates to map quadrant `qd` to `.ne`
and optionally flipping its color. -/
@[expose] def transformPt (qd : Quad) (flipCol : Bool) (p : ColoredPoint) : ColoredPoint :=
  { x := qd.xSign * p.x
    y := qd.ySign * p.y
    color := if flipCol then p.color.flip else p.color }

theorem transformPt_involutive (qd : Quad) (flipCol : Bool) (p : ColoredPoint) :
    transformPt qd flipCol (transformPt qd flipCol p) = p := by
  have hx : qd.xSign * (qd.xSign * p.x) = p.x := by
    cases qd <;> simp
  have hy : qd.ySign * (qd.ySign * p.y) = p.y := by
    cases qd <;> simp
  have hc : (if flipCol then (if flipCol then p.color.flip else p.color).flip
      else if flipCol then p.color.flip else p.color) = p.color := by
    cases flipCol <;> simp [Color.flip_flip]
  cases p
  simp only [transformPt] at hx hy hc ⊢
  congr

theorem transformPt_injective (qd : Quad) (flipCol : Bool) :
    Function.Injective (transformPt qd flipCol) :=
  Function.LeftInverse.injective (transformPt_involutive qd flipCol)

/-- Image of a finite point set under `transformPt`. -/
noncomputable def transformSet (qd : Quad) (flipCol : Bool) (S : Finset ColoredPoint) :
    Finset ColoredPoint := by
  classical
  exact S.image (transformPt qd flipCol)

theorem mem_transformSet {qd : Quad} {flipCol : Bool} {S : Finset ColoredPoint}
    {p : ColoredPoint} :
    p ∈ transformSet qd flipCol S ↔ transformPt qd flipCol p ∈ S := by
  classical
  simp only [transformSet, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [transformPt_involutive] using hq
  · intro hp
    exact ⟨transformPt qd flipCol p, hp, transformPt_involutive qd flipCol p⟩

theorem transformSet_card (qd : Quad) (flipCol : Bool) (S : Finset ColoredPoint) :
    (transformSet qd flipCol S).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (transformPt_injective qd flipCol)

theorem transformPt_isGeneralPosition {S : Finset ColoredPoint} (qd : Quad) (flipCol : Bool)
    (hgp : IsGeneralPosition S) : IsGeneralPosition (transformSet qd flipCol S) := by
  intro a ha b hb hab
  have ha' := mem_transformSet.mp ha
  have hb' := mem_transformSet.mp hb
  have hne : transformPt qd flipCol a ≠ transformPt qd flipCol b :=
    fun h ↦ hab ((transformPt_injective qd flipCol) h)
  have hxy := hgp _ ha' _ hb' hne
  cases qd <;> simp only [transformPt, Quad.xSign_ne, Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw,
    Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw, one_mul, neg_mul] at hxy <;>
    exact ⟨fun hx ↦ hxy.1 (by linarith), fun hy ↦ hxy.2 (by linarith)⟩

theorem transformPt_isPermutationOf {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (qd : Quad) (flipCol : Bool) (hperm : IsPermutationOf σ S) :
    IsPermutationOf (transformPt qd flipCol ∘ σ) (transformSet qd flipCol S) := by
  refine ⟨(transformPt_injective qd flipCol).comp hperm.1, ?_⟩
  ext p
  simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe, mem_transformSet]
  constructor
  · rintro ⟨i, rfl⟩
    rw [transformPt_involutive]
    exact hperm.mem i
  · intro hp
    have hpR : transformPt qd flipCol p ∈ Set.range σ := by
      rw [hperm.2]; exact Finset.mem_coe.mpr hp
    obtain ⟨i, hi⟩ := hpR
    exact ⟨i, by rw [hi, transformPt_involutive]⟩

theorem transformPt_boxMem (qd : Quad) (flipCol : Bool) (B : Box) (p : ColoredPoint) :
    (B.reflect qd).mem (transformPt qd flipCol p) ↔ B.mem p := by
  cases qd <;> simp only [Box.reflect_ne, Box.reflect_nw_xMin, Box.reflect_nw_xMax,
    Box.reflect_nw_yMin, Box.reflect_nw_yMax, Box.reflect_se_xMin, Box.reflect_se_xMax,
    Box.reflect_se_yMin, Box.reflect_se_yMax, Box.reflect_sw_xMin, Box.reflect_sw_xMax,
    Box.reflect_sw_yMin, Box.reflect_sw_yMax, Box.mem_iff, transformPt, Quad.xSign_ne,
    Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se,
    Quad.ySign_sw, one_mul, neg_mul, neg_le_neg_iff] <;> constructor <;> intro h <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem transformPt_boxCross (qd : Quad) (flipCol : Bool) (B : Box) (p : ColoredPoint) :
    (B.reflect qd).cross (transformPt qd flipCol p) ↔ B.cross p := by
  cases qd <;> simp only [Box.reflect_ne, Box.reflect_nw_xMin, Box.reflect_nw_xMax,
    Box.reflect_nw_yMin, Box.reflect_nw_yMax, Box.reflect_se_xMin, Box.reflect_se_xMax,
    Box.reflect_se_yMin, Box.reflect_se_yMax, Box.reflect_sw_xMin, Box.reflect_sw_xMax,
    Box.reflect_sw_yMin, Box.reflect_sw_yMax, Box.cross_iff, transformPt, Quad.xSign_ne,
    Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se,
    Quad.ySign_sw, one_mul, neg_mul, neg_le_neg_iff] <;>
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨by linarith, by linarith⟩)
        (fun h2 ↦ Or.inr ⟨by linarith, by linarith⟩),
      fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨by linarith, by linarith⟩)
        (fun h2 ↦ Or.inr ⟨by linarith, by linarith⟩)⟩

theorem transformPt_boxQuadNE (qd : Quad) (flipCol : Bool) (B : Box) (p : ColoredPoint) :
    (B.reflect qd).quadrant .ne (transformPt qd flipCol p) ↔ B.quadrant qd p := by
  cases qd <;> simp only [Box.reflect_ne, Box.reflect_nw_xMax, Box.reflect_nw_yMax,
    Box.reflect_se_xMax, Box.reflect_se_yMax, Box.reflect_sw_xMax, Box.reflect_sw_yMax,
    Box.quadrant_ne_iff, Box.quadrant_nw_iff, Box.quadrant_se_iff, Box.quadrant_sw_iff, transformPt,
    Quad.xSign_ne, Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw,
    Quad.ySign_se, Quad.ySign_sw, one_mul, neg_mul, neg_lt_neg_iff]

theorem transformPt_dominates (qd : Quad) (flipCol : Bool) (p r : ColoredPoint) :
    Dominates (transformPt qd flipCol p) (transformPt qd flipCol r) ↔ qd.dominates p r := by
  simp only [dominates_iff, Quad.dominates_iff, transformPt]
  exact and_congr (transformPt_injective qd flipCol).ne_iff Iff.rfl

theorem transformPt_isColorCrossSafe (qd : Quad) (flipCol : Bool) (S : Finset ColoredPoint)
    (B : Box) :
    IsColorCrossSafe (transformSet qd flipCol S) .red (B.reflect qd) ↔
      IsColorCrossSafe S (if flipCol then .blue else .red) B := by
  constructor
  · intro h p hp hc
    have h1 := h (transformPt qd flipCol p)
      (mem_transformSet.mpr (by simpa only [transformPt_involutive] using hp))
      ((transformPt_boxCross qd flipCol B p).mpr hc)
    cases flipCol <;> simp only [transformPt, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    · exact h1
    · cases hcol : p.color <;> simp [hcol] at h1 ⊢
  · intro h p hp hc
    have hpS := mem_transformSet.mp hp
    have hc' := (transformPt_boxCross qd flipCol B (transformPt qd flipCol p)).mp
      (by simpa only [transformPt_involutive] using hc)
    have h1 := h _ hpS hc'
    cases flipCol <;> simp only [transformPt, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    · exact h1
    · cases hcol : p.color <;> simp [hcol] at h1 ⊢

theorem transformPt_isColorQuadSafe (qd : Quad) (flipCol : Bool) (S : Finset ColoredPoint)
    (B : Box) :
    IsColorQuadSafe (transformSet qd flipCol S) .red .ne (B.reflect qd) ↔
      IsColorQuadSafe S (if flipCol then .blue else .red) qd B := by
  classical
  simp only [isColorQuadSafe_iff, mem_quadMinimalSet_iff, isQuadMinimalIn_iff, Finset.mem_filter,
    Quad.dominates_ne_iff]
  constructor
  · intro h p ⟨⟨hpS, hpQ⟩, hmin⟩
    have h1 := h (transformPt qd flipCol p) ⟨⟨mem_transformSet.mpr
      (by simpa only [transformPt_involutive] using hpS),
      (transformPt_boxQuadNE qd flipCol B p).mpr hpQ⟩, fun r hr hdom ↦ ?_⟩
    · cases flipCol <;> simp only [transformPt, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      · exact h1
      · cases hcol : p.color <;> simp [hcol] at h1 ⊢
    · have hrS := mem_transformSet.mp hr.1
      have hrQ := (transformPt_boxQuadNE qd flipCol B (transformPt qd flipCol r)).mp
        (by simpa only [transformPt_involutive] using hr.2)
      have hdom' := (transformPt_dominates qd flipCol p (transformPt qd flipCol r)).mp
        (by simpa only [transformPt_involutive] using hdom)
      exact hmin _ ⟨hrS, hrQ⟩ hdom'
  · intro h p ⟨⟨hpT, hpQ⟩, hmin⟩
    have hpS := mem_transformSet.mp hpT
    have hpQ' := (transformPt_boxQuadNE qd flipCol B (transformPt qd flipCol p)).mp
      (by simpa only [transformPt_involutive] using hpQ)
    have h1 := h (transformPt qd flipCol p) ⟨⟨hpS, hpQ'⟩, fun r hr hdom ↦ ?_⟩
    · cases flipCol <;> simp only [transformPt, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      · exact h1
      · cases hcol : p.color <;> simp [hcol] at h1 ⊢
    · have hrT : transformPt qd flipCol r ∈ transformSet qd flipCol S :=
        mem_transformSet.mpr (by simpa only [transformPt_involutive] using hr.1)
      have hrQ' := (transformPt_boxQuadNE qd flipCol B r).mpr hr.2
      have hdom' := (transformPt_dominates qd flipCol (transformPt qd flipCol p) r).mpr hdom
      rw [transformPt_involutive] at hdom'
      exact hmin _ ⟨hrT, hrQ'⟩ hdom'

theorem transformPt_participatesIn (qd : Quad) (flipCol : Bool) {S : Finset ColoredPoint}
    {p : ColoredPoint} :
    ParticipatesIn (transformSet qd flipCol S) (transformPt qd flipCol p) ↔ ParticipatesIn S p := by
  have hop : ∀ a b r, OpenSpanBox (transformPt qd flipCol a) (transformPt qd flipCol b)
      (transformPt qd flipCol r) ↔ OpenSpanBox a b r := by
    intro a b r
    have hneg : ∀ u v w : ℝ, (min (-u) (-v) < -w ∧ -w < max (-u) (-v)) ↔
        (min u v < w ∧ w < max u v) := by
      intro u v w
      rw [min_neg_neg, max_neg_neg]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    cases qd
    · simp only [openSpanBox_iff, transformPt, Quad.xSign_ne, Quad.ySign_ne, one_mul]
    · simp only [openSpanBox_iff, transformPt, Quad.xSign_nw, Quad.ySign_nw, one_mul, neg_mul]
      constructor <;> intro ⟨h1, h2, h3, h4⟩
      · have hx := (hneg a.x b.x r.x).mp ⟨h1, h2⟩; exact ⟨hx.1, hx.2, h3, h4⟩
      · have hx := (hneg a.x b.x r.x).mpr ⟨h1, h2⟩; exact ⟨hx.1, hx.2, h3, h4⟩
    · simp only [openSpanBox_iff, transformPt, Quad.xSign_se, Quad.ySign_se, one_mul, neg_mul]
      constructor <;> intro ⟨h1, h2, h3, h4⟩
      · have hy := (hneg a.y b.y r.y).mp ⟨h3, h4⟩; exact ⟨h1, h2, hy.1, hy.2⟩
      · have hy := (hneg a.y b.y r.y).mpr ⟨h3, h4⟩; exact ⟨h1, h2, hy.1, hy.2⟩
    · simp only [openSpanBox_iff, transformPt, Quad.xSign_sw, Quad.ySign_sw, neg_mul, one_mul]
      constructor <;> intro ⟨h1, h2, h3, h4⟩
      · have hx := (hneg a.x b.x r.x).mp ⟨h1, h2⟩
        have hy := (hneg a.y b.y r.y).mp ⟨h3, h4⟩
        exact ⟨hx.1, hx.2, hy.1, hy.2⟩
      · have hx := (hneg a.x b.x r.x).mpr ⟨h1, h2⟩
        have hy := (hneg a.y b.y r.y).mpr ⟨h3, h4⟩
        exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  have hcolNe : ∀ a b : ColoredPoint,
      (transformPt qd flipCol a).color ≠ (transformPt qd flipCol b).color ↔ a.color ≠ b.color := by
    intro a b
    cases flipCol <;> cases ha : a.color <;> cases hb : b.color <;>
      simp [transformPt, ha, hb]
  constructor
  · rintro ⟨hpT, q, hqT, hqcol, _, _, hpq, hvis⟩
    have hpS : p ∈ S := by simpa only [mem_transformSet, transformPt_involutive] using hpT
    have hqS : transformPt qd flipCol q ∈ S := mem_transformSet.mp hqT
    refine ⟨hpS, transformPt qd flipCol q, hqS, ?_, hpS, hqS, ?_, fun r hr hbox ↦ ?_⟩
    · rw [← hcolNe, transformPt_involutive]; exact hqcol
    · intro h; exact hpq (by rw [h, transformPt_involutive])
    · refine hvis (transformPt qd flipCol r)
        (mem_transformSet.mpr (by simpa only [transformPt_involutive] using hr)) ?_
      have hbox' := (hop p (transformPt qd flipCol q) r).mpr hbox
      rwa [transformPt_involutive] at hbox'
  · rintro ⟨hpS, q, hqS, hqcol, _, _, hpq, hvis⟩
    have hpT : transformPt qd flipCol p ∈ transformSet qd flipCol S :=
      mem_transformSet.mpr (by simpa only [transformPt_involutive] using hpS)
    have hqT : transformPt qd flipCol q ∈ transformSet qd flipCol S :=
      mem_transformSet.mpr (by simpa only [transformPt_involutive] using hqS)
    refine ⟨hpT, transformPt qd flipCol q, hqT, (hcolNe q p).mpr hqcol, hpT, hqT,
      (transformPt_injective qd flipCol).ne hpq, fun r hr hbox ↦ ?_⟩
    refine hvis (transformPt qd flipCol r) (mem_transformSet.mp hr) ?_
    exact (hop p q (transformPt qd flipCol r)).mp
      (by simpa only [transformPt_involutive] using hbox)

theorem transformPt_conformsWith (qd : Quad) (flipCol : Bool) {S' S : Finset ColoredPoint}
    (hconf : ConformsWith S' S) :
    ConformsWith (transformSet qd flipCol S') (transformSet qd flipCol S) := by
  refine ⟨fun p hp ↦ mem_transformSet.mpr (hconf.1 (mem_transformSet.mp hp)), fun p hp ↦ ?_⟩
  rw [mem_transformSet]
  refine hconf.2 (transformPt qd flipCol p) ?_
  exact (transformPt_participatesIn qd flipCol).mp (by simpa only [transformPt_involutive] using hp)

private def quadXor : Quad → Quad → Quad
  | .ne, q => q
  | .nw, .ne => .nw | .nw, .nw => .ne | .nw, .se => .sw | .nw, .sw => .se
  | .se, .ne => .se | .se, .nw => .sw | .se, .se => .ne | .se, .sw => .nw
  | .sw, .ne => .sw | .sw, .nw => .se | .sw, .se => .nw | .sw, .sw => .ne

private theorem quadXor_inv (qd q : Quad) : quadXor qd (quadXor qd q) = q := by
  cases qd <;> cases q <;> rfl

theorem structuralEntropy_transformPt (qd : Quad) (flipCol : Bool) (S : Finset ColoredPoint) :
    structuralEntropy (transformSet qd flipCol S) = structuralEntropy S := by
  classical
  have hquad_xor : ∀ (B : Box) (q : Quad) (p : ColoredPoint),
      (B.reflect qd).quadrant q (transformPt qd flipCol p) ↔ B.quadrant (quadXor qd q) p := by
    intro B q p
    cases qd <;> cases q <;>
      simp [Box.quadrant_ne_iff, Box.quadrant_nw_iff, Box.quadrant_se_iff, Box.quadrant_sw_iff,
        transformPt, quadXor]
  have hdom_xor : ∀ (q : Quad) (p r : ColoredPoint),
      q.dominates (transformPt qd flipCol p) (transformPt qd flipCol r) ↔
        (quadXor qd q).dominates p r := by
    intro q p r
    simp only [Quad.dominates_iff, (transformPt_injective qd flipCol).ne_iff]
    refine and_congr Iff.rfl ?_
    cases qd <;> cases q <;>
      simp [transformPt, quadXor]
  have hsafe : ∀ (B : Box), IsSafe (transformSet qd flipCol S) (B.reflect qd) ↔ IsSafe S B := by
    intro B
    have hcs : ∀ c, IsColorSafe (transformSet qd flipCol S) c (B.reflect qd) ↔
        IsColorSafe S (if flipCol then c.flip else c) B := by
      intro c
      have hcr : IsColorCrossSafe (transformSet qd flipCol S) c (B.reflect qd) ↔
          IsColorCrossSafe S (if flipCol then c.flip else c) B := by
        constructor
        · intro h p hp hc
          have h1 := h (transformPt qd flipCol p)
            (mem_transformSet.mpr (by simpa only [transformPt_involutive] using hp))
            ((transformPt_boxCross qd flipCol B p).mpr hc)
          cases flipCol <;> cases c <;> cases hcp : p.color <;>
            simp [transformPt, hcp] at h1 ⊢
        · intro h p hp hc
          have h1 := h (transformPt qd flipCol p) (mem_transformSet.mp hp)
            ((transformPt_boxCross qd flipCol B _).mp
              (by simpa only [transformPt_involutive] using hc))
          cases flipCol <;> cases c <;> cases hcp : p.color <;>
            simp [transformPt, hcp] at h1 ⊢
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨hcr.mp h1, fun q2 p hpMin ↦ ?_⟩
        set q1 := quadXor qd q2
        have hq12 : quadXor qd q1 = q2 := quadXor_inv qd q2
        have hpIn := (mem_quadMinimalSet_iff q2 _ p).mp hpMin
        have hcol := h2 q1 (transformPt qd flipCol p) ((mem_quadMinimalSet_iff q1 _ _).mpr
          ⟨Finset.mem_filter.mpr ⟨mem_transformSet.mpr
            (by simpa only [transformPt_involutive] using (Finset.mem_filter.mp hpIn.1).1),
            (hquad_xor B q1 p).mpr (by rw [hq12]; exact (Finset.mem_filter.mp hpIn.1).2)⟩,
            fun r hr hdom ↦ ?_⟩)
        · cases flipCol <;> cases c <;> cases hcp : p.color <;>
            simp [transformPt, hcp] at hcol ⊢
        · have hrS := mem_transformSet.mp (Finset.mem_filter.mp hr).1
          have hrQ : B.quadrant q2 (transformPt qd flipCol r) := by
            rw [← hq12, ← hquad_xor B q1]
            simpa only [transformPt_involutive] using (Finset.mem_filter.mp hr).2
          have hdom' : q2.dominates p (transformPt qd flipCol r) := by
            rw [← hq12, ← hdom_xor q1]
            simpa only [transformPt_involutive] using hdom
          exact hpIn.2 _ (Finset.mem_filter.mpr ⟨hrS, hrQ⟩) hdom'
      · rintro ⟨h1, h2⟩
        refine ⟨hcr.mpr h1, fun q1 p hpMin ↦ ?_⟩
        set q2 := quadXor qd q1
        have hpIn := (mem_quadMinimalSet_iff q1 _ p).mp hpMin
        have hpS := mem_transformSet.mp (Finset.mem_filter.mp hpIn.1).1
        have hpQ : B.quadrant q2 (transformPt qd flipCol p) := by
          rw [← hquad_xor B q1]
          simpa only [transformPt_involutive] using (Finset.mem_filter.mp hpIn.1).2
        have hcol := h2 q2 (transformPt qd flipCol p) ((mem_quadMinimalSet_iff q2 _ _).mpr
          ⟨Finset.mem_filter.mpr ⟨hpS, hpQ⟩, fun r hr hdom ↦ ?_⟩)
        · cases flipCol <;> cases c <;> cases hcp : p.color <;>
            simp [transformPt, hcp] at hcol ⊢
        · have hrT : transformPt qd flipCol r ∈ transformSet qd flipCol S :=
            mem_transformSet.mpr (by simpa only [transformPt_involutive] using
              (Finset.mem_filter.mp hr).1)
          have hrQ := (hquad_xor B q1 r).mpr (Finset.mem_filter.mp hr).2
          have hdom' := (hdom_xor q1 (transformPt qd flipCol p) r).mpr hdom
          rw [transformPt_involutive] at hdom'
          exact hpIn.2 _ (Finset.mem_filter.mpr ⟨hrT, hrQ⟩) hdom'
    cases flipCol
    · simpa only [isSafe_iff, Bool.false_eq_true, ↓reduceIte] using
        or_congr (hcs .red) (hcs .blue)
    · simpa only [isSafe_iff, ↓reduceIte, Color.flip_red, Color.flip_blue, or_comm] using
        or_congr (hcs .red) (hcs .blue)
  have href_inv : ∀ B : Box, (B.reflect qd).reflect qd = B := by
    intro B; cases qd <;> ext <;> simp
  have hnb : ∀ B : Box, (B.reflect qd).NoBoundaryPoints (transformSet qd flipCol S) ↔
      B.NoBoundaryPoints S := by
    intro B
    constructor
    · intro h p hp
      have h1 := h (transformPt qd flipCol p)
        (mem_transformSet.mpr (by simpa only [transformPt_involutive] using hp))
      cases qd <;> simp only [Box.reflect_ne, Box.reflect_nw_xMin, Box.reflect_nw_xMax,
        Box.reflect_nw_yMin, Box.reflect_nw_yMax, Box.reflect_se_xMin, Box.reflect_se_xMax,
        Box.reflect_se_yMin, Box.reflect_se_yMax, Box.reflect_sw_xMin, Box.reflect_sw_xMax,
        Box.reflect_sw_yMin, Box.reflect_sw_yMax, transformPt, Quad.xSign_ne, Quad.xSign_nw,
        Quad.xSign_se, Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw,
        one_mul, neg_mul, ne_eq, neg_inj] at h1 ⊢
      · exact h1
      · exact ⟨h1.2.1, h1.1, h1.2.2.1, h1.2.2.2⟩
      · exact ⟨h1.1, h1.2.1, h1.2.2.2, h1.2.2.1⟩
      · exact ⟨h1.2.1, h1.1, h1.2.2.2, h1.2.2.1⟩
    · intro h p hp
      have h1 := h (transformPt qd flipCol p) (mem_transformSet.mp hp)
      cases qd <;> simp only [Box.reflect_ne, Box.reflect_nw_xMin, Box.reflect_nw_xMax,
        Box.reflect_nw_yMin, Box.reflect_nw_yMax, Box.reflect_se_xMin, Box.reflect_se_xMax,
        Box.reflect_se_yMin, Box.reflect_se_yMax, Box.reflect_sw_xMin, Box.reflect_sw_xMax,
        Box.reflect_sw_yMin, Box.reflect_sw_yMax, transformPt, Quad.xSign_ne, Quad.xSign_nw,
        Quad.xSign_se, Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw,
        one_mul, neg_mul, ne_eq] at h1 ⊢
      · exact h1
      · exact ⟨fun hx ↦ h1.2.1 (by linarith), fun hx ↦ h1.1 (by linarith), h1.2.2.1, h1.2.2.2⟩
      · exact ⟨h1.1, h1.2.1, fun hy ↦ h1.2.2.2 (by linarith), fun hy ↦ h1.2.2.1 (by linarith)⟩
      · exact ⟨fun hx ↦ h1.2.1 (by linarith), fun hx ↦ h1.1 (by linarith),
          fun hy ↦ h1.2.2.2 (by linarith), fun hy ↦ h1.2.2.1 (by linarith)⟩
  have hts_inv : transformSet qd flipCol (transformSet qd flipCol S) = S := by
    ext p; simp only [mem_transformSet, transformPt_involutive]
  have himg : ∀ (T : Finset ColoredPoint) (P : Finset (Finset ColoredPoint)),
      (∀ B : Box, IsSafe (transformSet qd flipCol T) (B.reflect qd) ↔ IsSafe T B) →
      (∀ B : Box, (B.reflect qd).NoBoundaryPoints (transformSet qd flipCol T) ↔
        B.NoBoundaryPoints T) →
      IsRespectfulPartition T P →
      IsRespectfulPartition (transformSet qd flipCol T) (P.image (transformSet qd flipCol)) ∧
      partitionEntropy (transformSet qd flipCol T).card (P.image (transformSet qd flipCol)) =
        partitionEntropy T.card P := by
    intro T P hsfT hnbT hP
    have hinj : Function.Injective (transformSet qd flipCol) := by
      intro A B hAB
      ext p
      have h := Finset.ext_iff.mp hAB (transformPt qd flipCol p)
      simpa only [mem_transformSet, transformPt_involutive] using h
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
      obtain ⟨p, hp⟩ := hP.1.1 A' hA'
      exact ⟨transformPt qd flipCol p,
        mem_transformSet.mpr (by simpa only [transformPt_involutive] using hp)⟩
    · intro A hA B hB hne
      rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
      rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
      simp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro p hpA hpB
      exact Finset.disjoint_left.mp (hP.1.2.1 hA' hB' (fun h ↦ hne (congrArg _ h)))
        (mem_transformSet.mp hpA) (mem_transformSet.mp hpB)
    · ext p
      simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, mem_transformSet]
      rw [← hP.1.2.2, Finset.mem_biUnion]
      constructor
      · rintro ⟨_, ⟨A', hA', rfl⟩, hp⟩
        exact ⟨A', hA', mem_transformSet.mp hp⟩
      · rintro ⟨A', hA', hp⟩
        exact ⟨transformSet qd flipCol A', ⟨A', hA', rfl⟩, mem_transformSet.mpr hp⟩
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
      rcases hP.2 A' hA' with h1 | ⟨B, hBnb, hBmem, hBsafe⟩
      · left; rw [transformSet_card]; exact h1
      · right
        refine ⟨B.reflect qd, (hnbT B).mpr hBnb, fun p hp ↦ ?_, (hsfT B).mpr hBsafe⟩
        have := (transformPt_boxMem qd flipCol B (transformPt qd flipCol p)).mpr
          (hBmem _ (mem_transformSet.mp hp))
        simpa only [transformPt_involutive] using this
    · rw [transformSet_card, partitionEntropy_eq_sum, partitionEntropy_eq_sum,
        Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [transformSet_card]
  apply le_antisymm
  · obtain ⟨P, hP, hEq⟩ := exists_isRespectfulPartition_eq_structuralEntropy S
    obtain ⟨h1, h2⟩ := himg S P hsafe hnb hP
    rw [hEq, ← h2]
    exact structuralEntropy_le h1
  · obtain ⟨P, hP, hEq⟩ :=
      exists_isRespectfulPartition_eq_structuralEntropy (transformSet qd flipCol S)
    have hsf2 : ∀ B : Box,
        IsSafe (transformSet qd flipCol (transformSet qd flipCol S)) (B.reflect qd) ↔
        IsSafe (transformSet qd flipCol S) B := fun B ↦ by
      rw [hts_inv]; exact (hsafe (B.reflect qd)).symm.trans (by rw [href_inv])
    have hnb2 : ∀ B : Box,
        (B.reflect qd).NoBoundaryPoints
          (transformSet qd flipCol (transformSet qd flipCol S)) ↔
        B.NoBoundaryPoints (transformSet qd flipCol S) := fun B ↦ by
      rw [hts_inv]; exact (hnb (B.reflect qd)).symm.trans (by rw [href_inv])
    obtain ⟨h1, h2⟩ := himg (transformSet qd flipCol S) P hsf2 hnb2 hP
    rw [hts_inv] at h1 h2
    rw [hEq, ← h2]
    exact structuralEntropy_le h1

/-- Homomorphism on comparison operations implementing reflection by quadrant `qd`. -/
@[expose] def transformCompOp {n : ℕ} (qd : Quad) : {ι : Type} → CompOp n ι → CompOp n ι
  | _, .cmpX i j => match qd with
      | .ne | .se => .cmpX i j
      | .nw | .sw => .cmpX j i
  | _, .cmpY i j => match qd with
      | .ne | .nw => .cmpY i j
      | .se | .sw => .cmpY j i
  | _, .step => .step

/-- Homomorphism on `FreeM (CompOp n)` computations implementing reflection by quadrant `qd`. -/
@[expose] def transformCompM {n : ℕ} {α : Type} (qd : Quad) :
    FreeM (CompOp n) α → FreeM (CompOp n) α
  | .pure a => .pure a
  | .liftBind op k => .liftBind (transformCompOp qd op) (fun b ↦ transformCompM qd (k b))

private theorem compOracle_transformCompOp {n : ℕ} (qd : Quad) (flipCol : Bool)
    (σ : Fin n → ColoredPoint) {ι : Type} (op : CompOp n ι) :
    compOracle σ (transformCompOp qd op) =
      compOracle (transformPt qd flipCol ∘ σ) op := by
  classical
  cases op with
  | cmpX i j =>
    cases qd <;>
      simp only [transformCompOp, compOracle_cmpX, Function.comp_apply, transformPt, Quad.xSign_ne,
        Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw, one_mul, neg_mul, neg_le_neg_iff]
  | cmpY i j =>
    cases qd <;>
      simp only [transformCompOp, compOracle_cmpY, Function.comp_apply, transformPt, Quad.ySign_ne,
        Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw, one_mul, neg_mul, neg_le_neg_iff]
  | step => rfl

theorem eval_transformCompM {n : ℕ} {α : Type} (qd : Quad) (flipCol : Bool)
    (σ : Fin n → ColoredPoint) (m : FreeM (CompOp n) α) :
    (transformCompM qd m).eval (compOracle σ) =
      m.eval (compOracle (transformPt qd flipCol ∘ σ)) := by
  induction m with
  | pure a => rfl
  | lift_bind op k ih =>
    change (FreeM.lift (transformCompOp qd op) >>= fun b ↦ transformCompM qd (k b)).eval
      (compOracle σ) = (FreeM.lift op >>= k).eval (compOracle (transformPt qd flipCol ∘ σ))
    simp only [FreeM.eval_liftBind, compOracle_transformCompOp qd flipCol σ op]
    exact ih _

theorem countQueries_transformCompM {n : ℕ} {α : Type} (qd : Quad) (flipCol : Bool)
    (σ : Fin n → ColoredPoint) (m : FreeM (CompOp n) α) :
    (transformCompM qd m).countQueries (compOracle σ) =
      m.countQueries (compOracle (transformPt qd flipCol ∘ σ)) := by
  induction m with
  | pure a => rfl
  | lift_bind op k ih =>
    change (FreeM.lift (transformCompOp qd op) >>= fun b ↦ transformCompM qd (k b)).countQueries
      (compOracle σ) = (FreeM.lift op >>= k).countQueries (compOracle (transformPt qd flipCol ∘ σ))
    simp only [FreeM.countQueries_liftBind, compOracle_transformCompOp qd flipCol σ op]
    exact congrArg (1 + ·) (ih _)

/-- Pullback of an orthogonal range query under `transformPt qd flipCol`. -/
@[expose] def transformBoxQuery {n : ℕ} (qd : Quad) (flipCol : Bool) (q : CompBoxQuery n) :
    CompBoxQuery n :=
  { color := q.color.map (fun c ↦ if flipCol then c.flip else c)
    xLo := match qd with | .ne | .se => q.xLo | .nw | .sw => q.xHi
    xHi := match qd with | .ne | .se => q.xHi | .nw | .sw => q.xLo
    yLo := match qd with | .ne | .nw => q.yLo | .se | .sw => q.yHi
    yHi := match qd with | .ne | .nw => q.yHi | .se | .sw => q.yLo }

theorem contains_transformBoxQuery {n : ℕ} (qd : Quad) (flipCol : Bool)
    (σ : Fin n → ColoredPoint) (q : CompBoxQuery n) (i : Fin n) :
    (transformBoxQuery qd flipCol q).contains σ i ↔
      q.contains (transformPt qd flipCol ∘ σ) i := by
  have hcol : (∀ c, (q.color.map (fun c ↦ if flipCol then c.flip else c)) = some c →
      (σ i).color = c) ↔
      (∀ c, q.color = some c → (transformPt qd flipCol (σ i)).color = c) := by
    cases hqc : q.color with
    | none => simp
    | some c0 =>
      cases flipCol <;> cases c0 <;> cases hci : (σ i).color <;>
        simp [transformPt, hci]
  have hneg : ∀ (s : Bool) (u v : ℝ),
      (if s then -u < -v else -u ≤ -v) ↔ (if s then v < u else v ≤ u) := by
    intro s u v; cases s <;> simp [neg_lt_neg_iff, neg_le_neg_iff]
  cases qd
  · simp only [CompBoxQuery.contains_iff, transformBoxQuery, Function.comp_apply, transformPt,
    Quad.xSign_ne, Quad.ySign_ne, one_mul]
    exact and_congr hcol Iff.rfl
  · simp only [CompBoxQuery.contains_iff, transformBoxQuery, Function.comp_apply, transformPt,
    Quad.xSign_nw, Quad.ySign_nw, one_mul, neg_mul, hneg]
    exact and_congr hcol ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h3, h4⟩⟩
  · simp only [CompBoxQuery.contains_iff, transformBoxQuery, Function.comp_apply, transformPt,
    Quad.xSign_se, Quad.ySign_se, one_mul, neg_mul, hneg]
    exact and_congr hcol ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h4, h3⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h4, h3⟩⟩
  · simp only [CompBoxQuery.contains_iff, transformBoxQuery, Function.comp_apply, transformPt,
    Quad.xSign_sw, Quad.ySign_sw, neg_mul, one_mul, hneg]
    exact and_congr hcol ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h4, h3⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h4, h3⟩⟩

/-! ### Half-open kd-tree cells and point-indexed bounding boxes -/

/-- Flips coordinate axis `.x ↔ .y`. -/
@[expose] def Axis.flip : Axis → Axis
  | .x => .y
  | .y => .x

/-- A half-open axis-aligned kd-tree cell `[xLo, xHi) × [yLo, yHi)` (with `none` = unbounded). -/
@[ext] structure KDCell : Type where
  /-- Optional closed lower `x`-bound. -/
  xLo : Option ℝ
  /-- Optional open upper `x`-bound. -/
  xHi : Option ℝ
  /-- Optional closed lower `y`-bound. -/
  yLo : Option ℝ
  /-- Optional open upper `y`-bound. -/
  yHi : Option ℝ

/-- Unbounded root kd-tree cell `ℝ²`. -/
@[expose] def KDCell.univ : KDCell := ⟨none, none, none, none⟩

/-- Membership of a point in a half-open kd-tree cell. -/
@[expose] def KDCell.mem (cell : KDCell) (p : ColoredPoint) : Prop :=
  (∀ a, cell.xLo = some a → a ≤ p.x) ∧
  (∀ b, cell.xHi = some b → p.x < b) ∧
  (∀ a, cell.yLo = some a → a ≤ p.y) ∧
  (∀ b, cell.yHi = some b → p.y < b)

/-- Left/bottom sub-cell after splitting along axis `ax` at coordinate `c` (`coord < c`). -/
@[expose] def KDCell.splitLeft (cell : KDCell) (ax : Axis) (c : ℝ) : KDCell :=
  match ax with
  | .x => { cell with xHi := some (match cell.xHi with | none => c | some b => min b c) }
  | .y => { cell with yHi := some (match cell.yHi with | none => c | some b => min b c) }

/-- Right/top sub-cell after splitting along axis `ax` at coordinate `c` (`c ≤ coord`). -/
@[expose] def KDCell.splitRight (cell : KDCell) (ax : Axis) (c : ℝ) : KDCell :=
  match ax with
  | .x => { cell with xLo := some (match cell.xLo with | none => c | some a => max a c) }
  | .y => { cell with yLo := some (match cell.yLo with | none => c | some a => max a c) }

theorem KDCell.mem_splitLeft (cell : KDCell) (ax : Axis) (c : ℝ) (p : ColoredPoint) :
    (cell.splitLeft ax c).mem p ↔ cell.mem p ∧ p.coord ax < c := by
  cases ax <;> simp only [KDCell.splitLeft, KDCell.mem, ColoredPoint.coord_x, ColoredPoint.coord_y]
  · cases cell.xHi <;> simp [lt_min_iff, and_assoc, and_left_comm, and_comm]
  · cases cell.yHi <;> simp [lt_min_iff, and_assoc, and_left_comm, and_comm]

theorem KDCell.mem_splitRight (cell : KDCell) (ax : Axis) (c : ℝ) (p : ColoredPoint) :
    (cell.splitRight ax c).mem p ↔ cell.mem p ∧ c ≤ p.coord ax := by
  cases ax <;> simp only [KDCell.splitRight, KDCell.mem, ColoredPoint.coord_x, ColoredPoint.coord_y]
  · cases cell.xLo <;> simp [max_le_iff, and_assoc, and_comm]
  · cases cell.yLo <;> simp [max_le_iff, and_assoc, and_left_comm, and_comm]

/-- A tight axis-aligned bounding box represented purely by four extreme point indices. -/
@[ext] structure PointBox (n : ℕ) : Type where
  /-- Index of a point achieving minimum `x`. -/
  xMinIdx : Fin n
  /-- Index of a point achieving maximum `x`. -/
  xMaxIdx : Fin n
  /-- Index of a point achieving minimum `y`. -/
  yMinIdx : Fin n
  /-- Index of a point achieving maximum `y`. -/
  yMaxIdx : Fin n
  deriving DecidableEq

/-- Real-valued closed box associated with a `PointBox`. -/
@[expose] noncomputable def PointBox.toBox {n : ℕ} (σ : Fin n → ColoredPoint)
    (b : PointBox n) : Box :=
  ⟨min (σ b.xMinIdx).x (σ b.xMaxIdx).x, max (σ b.xMinIdx).x (σ b.xMaxIdx).x,
    min (σ b.yMinIdx).y (σ b.yMaxIdx).y, max (σ b.yMinIdx).y (σ b.yMaxIdx).y,
    min_le_max, min_le_max⟩

/-- Validity of a `PointBox` for a point list `pts`: extreme indices lie in `pts` and bound all
points in `pts`. -/
@[expose] def PointBox.IsTightFor {n : ℕ} (σ : Fin n → ColoredPoint) (pts : List (Fin n))
    (b : PointBox n) : Prop :=
  b.xMinIdx ∈ pts ∧ b.xMaxIdx ∈ pts ∧ b.yMinIdx ∈ pts ∧ b.yMaxIdx ∈ pts ∧
  ∀ i ∈ pts, (σ b.xMinIdx).x ≤ (σ i).x ∧ (σ i).x ≤ (σ b.xMaxIdx).x ∧
    (σ b.yMinIdx).y ≤ (σ i).y ∧ (σ i).y ≤ (σ b.yMaxIdx).y

theorem PointBox.toBox_coords {n : ℕ} {σ : Fin n → ColoredPoint} {pts : List (Fin n)}
    {b : PointBox n} (ht : b.IsTightFor σ pts) :
    (b.toBox σ).xMin = (σ b.xMinIdx).x ∧ (b.toBox σ).xMax = (σ b.xMaxIdx).x ∧
    (b.toBox σ).yMin = (σ b.yMinIdx).y ∧ (b.toBox σ).yMax = (σ b.yMaxIdx).y := by
  have hx := (ht.2.2.2.2 b.xMinIdx ht.1).2.1
  have hy := (ht.2.2.2.2 b.yMinIdx ht.2.2.1).2.2.2
  simp [PointBox.toBox, min_eq_left hx, max_eq_right hx, min_eq_left hy, max_eq_right hy]

theorem PointBox.mem_toBox_iff {n : ℕ} {σ : Fin n → ColoredPoint} {pts : List (Fin n)}
    {b : PointBox n} (ht : b.IsTightFor σ pts) (p : ColoredPoint) :
    (b.toBox σ).mem p ↔ (σ b.xMinIdx).x ≤ p.x ∧ p.x ≤ (σ b.xMaxIdx).x ∧
      (σ b.yMinIdx).y ≤ p.y ∧ p.y ≤ (σ b.yMaxIdx).y := by
  obtain ⟨h1, h2, h3, h4⟩ := PointBox.toBox_coords ht
  simp [Box.mem_iff, h1, h2, h3, h4]

theorem PointBox.subset_kdCell {n : ℕ} {σ : Fin n → ColoredPoint} {pts : List (Fin n)}
    {b : PointBox n} {cell : KDCell} (ht : b.IsTightFor σ pts)
    (hpts : ∀ i ∈ pts, cell.mem (σ i)) {p : ColoredPoint} (hp : (b.toBox σ).mem p) :
    cell.mem p := by
  rw [PointBox.mem_toBox_iff ht] at hp
  have hxMin := hpts b.xMinIdx ht.1
  have hxMax := hpts b.xMaxIdx ht.2.1
  have hyMin := hpts b.yMinIdx ht.2.2.1
  have hyMax := hpts b.yMaxIdx ht.2.2.2.1
  exact ⟨fun a ha ↦ le_trans (hxMin.1 a ha) hp.1,
    fun c hc ↦ lt_of_le_of_lt hp.2.1 (hxMax.2.1 c hc),
    fun a ha ↦ le_trans (hyMin.2.2.1 a ha) hp.2.2.1,
    fun c hc ↦ lt_of_le_of_lt hp.2.2.2 (hyMax.2.2.2 c hc)⟩

/-- Slightly extended box of a `PointBox` having `NoBoundaryPoints S` and identical containment,
cross, quadrant, and safety predicates on `S` (`main.tex:443`). -/
theorem exists_extended_pointBox {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    {pts : List (Fin n)} {b : PointBox n} (_ht : b.IsTightFor σ pts) :
    ∃ B : Box, B.NoBoundaryPoints S ∧ (b.toBox σ).Subbox B ∧
      (∀ p ∈ S, B.mem p ↔ (b.toBox σ).mem p) ∧
      (∀ p ∈ S, B.cross p ↔ (b.toBox σ).cross p) ∧
      (∀ qd p, p ∈ S → (B.quadrant qd p ↔ (b.toBox σ).quadrant qd p)) ∧
      (∀ c, IsColorCrossSafe S c B ↔ IsColorCrossSafe S c (b.toBox σ)) ∧
      (∀ c qd, IsColorQuadSafe S c qd B ↔ IsColorQuadSafe S c qd (b.toBox σ)) ∧
      (IsSafe S B ↔ IsSafe S (b.toBox σ)) := by
  classical
  set B0 := b.toBox σ
  let F : Finset ℝ := (S.image ColoredPoint.x) ∪ (S.image ColoredPoint.y)
  obtain ⟨ε₁, hε₁, hg₁⟩ := exists_pos_gap F B0.xMin
  obtain ⟨ε₂, hε₂, hg₂⟩ := exists_pos_gap F B0.xMax
  obtain ⟨ε₃, hε₃, hg₃⟩ := exists_pos_gap F B0.yMin
  obtain ⟨ε₄, hε₄, hg₄⟩ := exists_pos_gap F B0.yMax
  set ε := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hεpos : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
  have hmemF : ∀ p ∈ S, p.x ∈ F ∧ p.y ∈ F := fun p hp ↦
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
     Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  let B : Box := ⟨B0.xMin - ε / 2, B0.xMax + ε / 2, B0.yMin - ε / 2, B0.yMax + ε / 2,
    by linarith [B0.xMin_le_xMax], by linarith [B0.yMin_le_yMax]⟩
  have hgap : ∀ r s, (r ≠ s → ε ≤ |r - s|) →
      (s - ε / 2 ≤ r ↔ s ≤ r) ∧ (r ≤ s + ε / 2 ↔ r ≤ s) ∧
      (r < s - ε / 2 ↔ r < s) ∧ (s + ε / 2 < r ↔ s < r) ∧
      r ≠ s - ε / 2 ∧ r ≠ s + ε / 2 := by
    intro r s hd
    by_cases heq : r = s
    · subst heq; refine ⟨⟨fun _ ↦ le_rfl, fun _ ↦ by linarith⟩,
        ⟨fun _ ↦ le_rfl, fun _ ↦ by linarith⟩, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, by linarith, by linarith⟩
    · have hge := hd heq
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · rw [abs_of_neg (by linarith)] at hge
        refine ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
          ⟨fun _ ↦ le_of_lt hlt, fun _ ↦ by linarith⟩,
          ⟨fun _ ↦ hlt, fun _ ↦ by linarith⟩,
          ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, by linarith, by linarith⟩
      · rw [abs_of_pos (by linarith)] at hge
        refine ⟨⟨fun _ ↦ le_of_lt hgt, fun _ ↦ by linarith⟩,
          ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
          ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
          ⟨fun _ ↦ hgt, fun _ ↦ by linarith⟩, by linarith, by linarith⟩
  have hεle : ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ :=
    ⟨le_trans (min_le_left _ _) (min_le_left _ _),
     le_trans (min_le_left _ _) (min_le_right _ _),
     le_trans (min_le_right _ _) (min_le_left _ _),
     le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hg : ∀ p ∈ S,
      (p.x ≠ B0.xMin → ε ≤ |p.x - B0.xMin|) ∧ (p.x ≠ B0.xMax → ε ≤ |p.x - B0.xMax|) ∧
      (p.y ≠ B0.yMin → ε ≤ |p.y - B0.yMin|) ∧ (p.y ≠ B0.yMax → ε ≤ |p.y - B0.yMax|) :=
    fun p hp ↦ ⟨fun h ↦ le_trans hεle.1 (hg₁ p.x (hmemF p hp).1 h),
      fun h ↦ le_trans hεle.2.1 (hg₂ p.x (hmemF p hp).1 h),
      fun h ↦ le_trans hεle.2.2.1 (hg₃ p.y (hmemF p hp).2 h),
      fun h ↦ le_trans hεle.2.2.2 (hg₄ p.y (hmemF p hp).2 h)⟩
  have hnb : B.NoBoundaryPoints S := fun p hp ↦ by
    have ⟨g1, g2, g3, g4⟩ := hg p hp
    exact ⟨(hgap _ _ g1).2.2.2.2.1, (hgap _ _ g2).2.2.2.2.2,
      (hgap _ _ g3).2.2.2.2.1, (hgap _ _ g4).2.2.2.2.2⟩
  have hsub : B0.Subbox B := by
    simp only [Box.subbox_iff, B]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hmem : ∀ p ∈ S, B.mem p ↔ B0.mem p := fun p hp ↦ by
    have ⟨g1, g2, g3, g4⟩ := hg p hp
    simp only [Box.mem_iff, B, (hgap _ _ g1).1, (hgap _ _ g2).2.1, (hgap _ _ g3).1,
      (hgap _ _ g4).2.1]
  have hcross : ∀ p ∈ S, B.cross p ↔ B0.cross p := fun p hp ↦ by
    have ⟨g1, g2, g3, g4⟩ := hg p hp
    simp only [Box.cross_iff, B, (hgap _ _ g1).1, (hgap _ _ g2).2.1, (hgap _ _ g3).1,
      (hgap _ _ g4).2.1]
  have hquad : ∀ qd p, p ∈ S → (B.quadrant qd p ↔ B0.quadrant qd p) := fun qd p hp ↦ by
    have ⟨g1, g2, g3, g4⟩ := hg p hp
    cases qd <;> simp only [Box.quadrant_ne_iff, Box.quadrant_nw_iff, Box.quadrant_se_iff,
      Box.quadrant_sw_iff, B, (hgap _ _ g1).2.2.1, (hgap _ _ g2).2.2.2.1, (hgap _ _ g3).2.2.1,
      (hgap _ _ g4).2.2.2.1]
  have hcs : ∀ c, IsColorCrossSafe S c B ↔ IsColorCrossSafe S c B0 := fun c ↦ by
    simp only [isColorCrossSafe_iff]
    exact forall_congr' fun p ↦ forall_congr' fun hp ↦ by rw [hcross p hp]
  have hqs : ∀ c qd, IsColorQuadSafe S c qd B ↔ IsColorQuadSafe S c qd B0 := fun c qd ↦ by
    have hfilt : S.filter (B.quadrant qd) = S.filter (B0.quadrant qd) := by
      ext p; simp only [Finset.mem_filter]; exact and_congr_right (hquad qd p)
    simp only [isColorQuadSafe_iff, hfilt]
  have hsafe : IsSafe S B ↔ IsSafe S B0 := by
    simp only [isSafe_iff, isColorSafe_iff, hcs, hqs]
  exact ⟨B, hnb, hsub, hmem, hcross, hquad, hcs, hqs, hsafe⟩

/-! ### Cross-safety tree data structure (`main.tex:438-459`) -/

/-- A cross-safety tree `T_S` for testing red-`NE`-safety (`main.tex:438-459`).
All coordinates are stored purely as point indices in `Fin n`. -/
inductive CrossSafetyTree (n : ℕ) : Type
  | leaf
      (pts : List (Fin n))
      (bbox : PointBox n)
      (leafColor : Color)
      (relBlueMin : Array (Fin n))
  | node
      (pts : List (Fin n))
      (bbox : PointBox n)
      (splitAxis : Axis)
      (splitIdx : Fin n)
      (redMinBoxX redMinBoxY : Option (Fin n))
      (relBlueMin : Array (Fin n))
      (left right : CrossSafetyTree n)

/-- Point list stored at a node of a cross-safety tree (`P_u`). -/
@[expose] def CrossSafetyTree.pts {n : ℕ} : CrossSafetyTree n → List (Fin n)
  | .leaf pts _ _ _ => pts
  | .node pts _ _ _ _ _ _ _ _ => pts

/-- Tight point-index bounding box stored at a node (`B_u`). -/
@[expose] def CrossSafetyTree.bbox {n : ℕ} : CrossSafetyTree n → PointBox n
  | .leaf _ bbox _ _ => bbox
  | .node _ bbox _ _ _ _ _ _ _ => bbox

/-- Index achieving the minimum `x`-coordinate among red box-points in `P_u`. -/
@[expose] def CrossSafetyTree.redMinBoxX {n : ℕ} : CrossSafetyTree n → Option (Fin n)
  | .leaf _ bbox .red _ => some bbox.xMaxIdx
  | .leaf _ _ .blue _ => none
  | .node _ _ _ _ rx _ _ _ _ => rx

/-- Index achieving the minimum `y`-coordinate among red box-points in `P_u`. -/
@[expose] def CrossSafetyTree.redMinBoxY {n : ℕ} : CrossSafetyTree n → Option (Fin n)
  | .leaf _ bbox .red _ => some bbox.yMaxIdx
  | .leaf _ _ .blue _ => none
  | .node _ _ _ _ _ ry _ _ _ => ry

/-- Sorted array of relevant blue points in the minimal set of `P_u`. -/
@[expose] def CrossSafetyTree.relBlueMin {n : ℕ} : CrossSafetyTree n → Array (Fin n)
  | .leaf _ _ _ arr => arr
  | .node _ _ _ _ _ _ arr _ _ => arr

/-- Height of a cross-safety tree (leaves have height `0`). -/
@[expose] def CrossSafetyTree.height {n : ℕ} : CrossSafetyTree n → ℕ
  | .leaf _ _ _ _ => 0
  | .node _ _ _ _ _ _ _ l r => max l.height r.height + 1

/-- Predicate stating that `p` belongs to a leaf of `t` with point list `C`, bounding box `b`,
and leaf color `c`. -/
@[expose] def CrossSafetyTree.InLeaf {n : ℕ} :
    CrossSafetyTree n → Fin n → List (Fin n) → PointBox n → Color → Prop
  | .leaf pts bbox c _, p, C, b, lc => p ∈ pts ∧ C = pts ∧ b = bbox ∧ lc = c
  | .node _ _ _ _ _ _ _ l r, p, C, b, lc => l.InLeaf p C b lc ∨ r.InLeaf p C b lc

/-- A point `p` is relevant in `t` if it achieves the minimum `x` or minimum `y` coordinate in
its leaf cell (`main.tex:447`). -/
@[expose] def CrossSafetyTree.IsRelevant {n : ℕ} (t : CrossSafetyTree n) (p : Fin n) : Prop :=
  ∃ C b c, t.InLeaf p C b c ∧ (p = b.xMinIdx ∨ p = b.yMinIdx)

/-- Well-formedness invariant of a cross-safety tree on `S` inside kd-tree cell `cell` with
next split axis `nextAxis`. -/
@[expose] def CrossSafetyTree.WellFormed {n : ℕ} (σ : Fin n → ColoredPoint)
    (S : Finset ColoredPoint) (cell : KDCell) (nextAxis : Axis) : CrossSafetyTree n → Prop
  | t@(.leaf pts bbox c arr) =>
      pts.Nodup ∧ pts ≠ [] ∧
      (∀ i : Fin n, i ∈ pts ↔ cell.mem (σ i)) ∧
      bbox.IsTightFor σ pts ∧
      IsColorCrossSafe S c (bbox.toBox σ) ∧
      (∀ a b (ha : a < arr.size) (hb : b < arr.size), a < b →
        (σ arr[a]).x < (σ arr[b]).x ∧ (σ arr[b]).y < (σ arr[a]).y) ∧
      (∀ i : Fin n, i ∈ arr.toList ↔
        i ∈ pts ∧ (σ i).color = .blue ∧ t.IsRelevant i ∧ IsMinimalIn (listPts σ pts) (σ i))
  | t@(.node pts bbox ax sp rx ry arr l r) =>
      pts.Nodup ∧ pts ≠ [] ∧
      (∀ i : Fin n, i ∈ pts ↔ cell.mem (σ i)) ∧
      bbox.IsTightFor σ pts ∧
      ax = nextAxis ∧
      l.pts.length ≤ (pts.length + 1) / 2 ∧
      r.pts.length ≤ (pts.length + 1) / 2 ∧
      l.WellFormed σ S (cell.splitLeft ax ((σ sp).coord ax)) ax.flip ∧
      r.WellFormed σ S (cell.splitRight ax ((σ sp).coord ax)) ax.flip ∧
      (rx = none ↔ ∀ i ∈ pts, (σ i).color ≠ .red) ∧
      (∀ rx0, rx = some rx0 →
        (∃ i C b, i ∈ pts ∧ (σ i).color = .red ∧ t.InLeaf i C b .red ∧ rx0 = b.xMaxIdx) ∧
        (∀ i C b, i ∈ pts → (σ i).color = .red → t.InLeaf i C b .red →
          (σ rx0).x ≤ (σ b.xMaxIdx).x)) ∧
      (ry = none ↔ ∀ i ∈ pts, (σ i).color ≠ .red) ∧
      (∀ ry0, ry = some ry0 →
        (∃ i C b, i ∈ pts ∧ (σ i).color = .red ∧ t.InLeaf i C b .red ∧ ry0 = b.yMaxIdx) ∧
        (∀ i C b, i ∈ pts → (σ i).color = .red → t.InLeaf i C b .red →
          (σ ry0).y ≤ (σ b.yMaxIdx).y)) ∧
      (∀ a b (ha : a < arr.size) (hb : b < arr.size), a < b →
        (σ arr[a]).x < (σ arr[b]).x ∧ (σ arr[b]).y < (σ arr[a]).y) ∧
      (∀ i : Fin n, i ∈ arr.toList ↔
        i ∈ pts ∧ (σ i).color = .blue ∧ t.IsRelevant i ∧ IsMinimalIn (listPts σ pts) (σ i))

theorem CrossSafetyTree.WellFormed.nodup {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) : t.pts.Nodup := by
  cases t <;> exact hwf.1

theorem CrossSafetyTree.WellFormed.ne_nil {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) : t.pts ≠ [] := by
  cases t <;> exact hwf.2.1

theorem CrossSafetyTree.WellFormed.mem_pts_iff {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) (i : Fin n) : i ∈ t.pts ↔ cell.mem (σ i) := by
  cases t <;> exact hwf.2.2.1 i

theorem CrossSafetyTree.WellFormed.bbox_tight {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) : t.bbox.IsTightFor σ t.pts := by
  cases t <;> exact hwf.2.2.2.1

theorem CrossSafetyTree.WellFormed.relBlueMin_sorted {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) :
    ∀ a b (ha : a < t.relBlueMin.size) (hb : b < t.relBlueMin.size), a < b →
      (σ t.relBlueMin[a]).x < (σ t.relBlueMin[b]).x ∧
      (σ t.relBlueMin[b]).y < (σ t.relBlueMin[a]).y := by
  cases t with
  | leaf => exact hwf.2.2.2.2.2.1
  | node => exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem CrossSafetyTree.WellFormed.relBlueMin_mem {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) (i : Fin n) :
    i ∈ t.relBlueMin.toList ↔
      i ∈ t.pts ∧ (σ i).color = .blue ∧ t.IsRelevant i ∧ IsMinimalIn (listPts σ t.pts) (σ i) := by
  cases t with
  | leaf => exact hwf.2.2.2.2.2.2 i
  | node => exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i

theorem CrossSafetyTree.WellFormed.pts_length_le {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) : t.pts.length ≤ n := by
  have h1 := List.toFinset_card_of_nodup hwf.nodup
  have h2 : t.pts.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  simp only [Fintype.card_fin] at h2
  omega

theorem CrossSafetyTree.WellFormed.relBlueMin_size_le {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) : t.relBlueMin.size ≤ n := by
  have hinj : Function.Injective (fun i : Fin t.relBlueMin.size ↦ t.relBlueMin[i.val]) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 := (hwf.relBlueMin_sorted a.val b.val a.isLt b.isLt hlt).1
      rw [hab] at h1; exact lt_irrefl _ h1
    · have h1 := (hwf.relBlueMin_sorted b.val a.val b.isLt a.isLt hgt).1
      rw [hab] at h1; exact lt_irrefl _ h1
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa using hcard

theorem CrossSafetyTree.WellFormed.height_le_clog {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) : t.height ≤ Nat.clog 2 t.pts.length := by
  induction t generalizing cell ax with
  | leaf => simp [CrossSafetyTree.height]
  | node pts bbox spAx sp rx ry arr l r ihl ihr =>
    have hl := hwf.2.2.2.2.2.2.2.1
    have hr := hwf.2.2.2.2.2.2.2.2.1
    have hll := hwf.2.2.2.2.2.1
    have hrl := hwf.2.2.2.2.2.2.1
    have hdisj : ∀ i ∈ l.pts, i ∉ r.pts := by
      intro i hiL hiR
      have h1 := ((KDCell.mem_splitLeft cell spAx _ _).mp ((hl.mem_pts_iff i).mp hiL)).2
      have h2 := ((KDCell.mem_splitRight cell spAx _ _).mp ((hr.mem_pts_iff i).mp hiR)).2
      linarith
    have hge2 : 1 < pts.length := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l.pts hl.ne_nil
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil r.pts hr.ne_nil
      have haP : a ∈ pts := (hwf.mem_pts_iff a).mpr
        ((KDCell.mem_splitLeft cell spAx _ _).mp ((hl.mem_pts_iff a).mp ha)).1
      have hbP : b ∈ pts := (hwf.mem_pts_iff b).mpr
        ((KDCell.mem_splitRight cell spAx _ _).mp ((hr.mem_pts_iff b).mp hb)).1
      have hab : a ≠ b := fun h ↦ hdisj a ha (h ▸ hb)
      have hsub : ({a, b} : Finset (Fin n)) ⊆ pts.toFinset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [haP, hbP]
      have hcard := Finset.card_le_card hsub
      have hnd : pts.Nodup := hwf.nodup
      rw [Finset.card_pair hab, List.toFinset_card_of_nodup hnd] at hcard
      omega
    have hclog : Nat.clog 2 pts.length = Nat.clog 2 ((pts.length + 1) / 2) + 1 :=
      Nat.clog_of_one_lt (by decide) hge2
    simp only [CrossSafetyTree.height, CrossSafetyTree.pts, hclog]
    have h1 := le_trans (ihl hl) (Nat.clog_mono_right 2 hll)
    have h2 := le_trans (ihr hr) (Nat.clog_mono_right 2 hrl)
    omega

theorem CrossSafetyTree.WellFormed.inLeaf_props {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S)
    {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) {p : Fin n} {C : List (Fin n)} {b : PointBox n} {c : Color}
    (hleaf : t.InLeaf p C b c) :
    p ∈ C ∧ (∀ i ∈ C, i ∈ t.pts) ∧ b.IsTightFor σ C ∧ IsColorCrossSafe S c (b.toBox σ) ∧
    (∀ i ∈ C, (σ i).color = c) := by
  induction t generalizing cell ax with
  | leaf pts bb lc arr =>
    rcases hleaf with ⟨hp, rfl, rfl, rfl⟩
    have hbt : b.IsTightFor σ C := hwf.2.2.2.1
    have hcs := hwf.2.2.2.2.1
    refine ⟨hp, fun _ h ↦ h, hbt, hcs, fun i hi ↦ ?_⟩
    have hmem : (b.toBox σ).mem (σ i) :=
      (PointBox.mem_toBox_iff hbt (σ i)).mpr (hbt.2.2.2.2 i hi)
    exact hcs (σ i) (hperm.mem i) (Box.mem_implies_cross hmem)
  | node pts bbox spAx sp rx ry arr l r ihl ihr =>
    have hl := hwf.2.2.2.2.2.2.2.1
    have hr := hwf.2.2.2.2.2.2.2.2.1
    rcases hleaf with hL | hR
    · obtain ⟨hp, hsub, hbt, hcs, hcol⟩ := ihl hl hL
      refine ⟨hp, fun i hi ↦ (hwf.mem_pts_iff i).mpr
        ((KDCell.mem_splitLeft cell spAx _ _).mp ((hl.mem_pts_iff i).mp (hsub i hi))).1,
        hbt, hcs, hcol⟩
    · obtain ⟨hp, hsub, hbt, hcs, hcol⟩ := ihr hr hR
      refine ⟨hp, fun i hi ↦ (hwf.mem_pts_iff i).mpr
        ((KDCell.mem_splitRight cell spAx _ _).mp ((hr.mem_pts_iff i).mp (hsub i hi))).1,
        hbt, hcs, hcol⟩

theorem CrossSafetyTree.WellFormed.exists_inLeaf {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) {p : Fin n} (hp : p ∈ t.pts) :
    ∃ C b c, t.InLeaf p C b c := by
  induction t generalizing cell ax with
  | leaf pts bbox lc arr =>
    exact ⟨pts, bbox, lc, hp, rfl, rfl, rfl⟩
  | node pts bbox spAx sp rx ry arr l r ihl ihr =>
    have hl := hwf.2.2.2.2.2.2.2.1
    have hr := hwf.2.2.2.2.2.2.2.2.1
    have hcell := (hwf.mem_pts_iff p).mp hp
    rcases lt_or_ge ((σ p).coord spAx) ((σ sp).coord spAx) with hlt | hge
    · obtain ⟨C, b, c, hL⟩ := ihl hl ((hl.mem_pts_iff p).mpr
        ((KDCell.mem_splitLeft cell spAx _ _).mpr ⟨hcell, hlt⟩))
      exact ⟨C, b, c, Or.inl hL⟩
    · obtain ⟨C, b, c, hR⟩ := ihr hr ((hr.mem_pts_iff p).mpr
        ((KDCell.mem_splitRight cell spAx _ _).mpr ⟨hcell, hge⟩))
      exact ⟨C, b, c, Or.inr hR⟩

theorem CrossSafetyTree.WellFormed.inLeaf_unique {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S)
    {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) {p : Fin n}
    {C₁ C₂ : List (Fin n)} {b₁ b₂ : PointBox n} {c₁ c₂ : Color}
    (h1 : t.InLeaf p C₁ b₁ c₁) (h2 : t.InLeaf p C₂ b₂ c₂) :
    C₁ = C₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  induction t generalizing cell ax with
  | leaf =>
    rcases h1 with ⟨_, rfl, rfl, rfl⟩
    rcases h2 with ⟨_, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | node pts bbox spAx sp rx ry arr l r ihl ihr =>
    have hl := hwf.2.2.2.2.2.2.2.1
    have hr := hwf.2.2.2.2.2.2.2.2.1
    rcases h1 with h1L | h1R <;> rcases h2 with h2L | h2R
    · exact ihl hl h1L h2L
    · exfalso
      have hpL := (hl.inLeaf_props hperm h1L).2.1 p (hl.inLeaf_props hperm h1L).1
      have hpR := (hr.inLeaf_props hperm h2R).2.1 p (hr.inLeaf_props hperm h2R).1
      have hlt := ((KDCell.mem_splitLeft cell spAx _ _).mp ((hl.mem_pts_iff p).mp hpL)).2
      have hge := ((KDCell.mem_splitRight cell spAx _ _).mp ((hr.mem_pts_iff p).mp hpR)).2
      linarith
    · exfalso
      have hpR := (hr.inLeaf_props hperm h1R).2.1 p (hr.inLeaf_props hperm h1R).1
      have hpL := (hl.inLeaf_props hperm h2L).2.1 p (hl.inLeaf_props hperm h2L).1
      have hlt := ((KDCell.mem_splitLeft cell spAx _ _).mp ((hl.mem_pts_iff p).mp hpL)).2
      have hge := ((KDCell.mem_splitRight cell spAx _ _).mp ((hr.mem_pts_iff p).mp hpR)).2
      linarith
    · exact ihr hr h1R h2R

theorem CrossSafetyTree.WellFormed.redMinBoxX_spec {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S)
    {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) :
    (t.redMinBoxX = none ↔ ∀ i ∈ t.pts, (σ i).color ≠ .red) ∧
    (∀ rx0, t.redMinBoxX = some rx0 →
      (∃ i C b, i ∈ t.pts ∧ (σ i).color = .red ∧ t.InLeaf i C b .red ∧ rx0 = b.xMaxIdx) ∧
      (∀ i C b, i ∈ t.pts → (σ i).color = .red → t.InLeaf i C b .red →
        (σ rx0).x ≤ (σ b.xMaxIdx).x)) := by
  cases t with
  | leaf pts bbox c arr =>
    have hbt : bbox.IsTightFor σ pts := hwf.2.2.2.1
    have hcs := hwf.2.2.2.2.1
    have hcol : ∀ i ∈ pts, (σ i).color = c := fun i hi ↦
      hcs (σ i) (hperm.mem i) (Box.mem_implies_cross ((PointBox.mem_toBox_iff hbt (σ i)).mpr
        (hbt.2.2.2.2 i hi)))
    cases c
    · simp only [CrossSafetyTree.redMinBoxX, CrossSafetyTree.pts, Option.some.injEq,
        reduceCtorEq, false_iff, not_forall, not_not]
      refine ⟨⟨bbox.xMaxIdx, hbt.2.1, hcol _ hbt.2.1⟩, fun rx0 hrx ↦ ?_⟩
      subst hrx
      refine ⟨⟨bbox.xMaxIdx, pts, bbox, hbt.2.1, hcol _ hbt.2.1,
        ⟨hbt.2.1, rfl, rfl, rfl⟩, rfl⟩, fun i C b _ _ hL ↦ ?_⟩
      rcases hL with ⟨_, rfl, rfl, _⟩; exact le_rfl
    · simp only [CrossSafetyTree.redMinBoxX, CrossSafetyTree.pts, true_iff, reduceCtorEq,
        IsEmpty.forall_iff]
      exact ⟨fun i hi ↦ by rw [hcol i hi]; decide, fun _ ↦ trivial⟩
  | node => exact ⟨hwf.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.1⟩

theorem CrossSafetyTree.WellFormed.redMinBoxY_spec {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S)
    {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) :
    (t.redMinBoxY = none ↔ ∀ i ∈ t.pts, (σ i).color ≠ .red) ∧
    (∀ ry0, t.redMinBoxY = some ry0 →
      (∃ i C b, i ∈ t.pts ∧ (σ i).color = .red ∧ t.InLeaf i C b .red ∧ ry0 = b.yMaxIdx) ∧
      (∀ i C b, i ∈ t.pts → (σ i).color = .red → t.InLeaf i C b .red →
        (σ ry0).y ≤ (σ b.yMaxIdx).y)) := by
  cases t with
  | leaf pts bbox c arr =>
    have hbt : bbox.IsTightFor σ pts := hwf.2.2.2.1
    have hcs := hwf.2.2.2.2.1
    have hcol : ∀ i ∈ pts, (σ i).color = c := fun i hi ↦
      hcs (σ i) (hperm.mem i) (Box.mem_implies_cross ((PointBox.mem_toBox_iff hbt (σ i)).mpr
        (hbt.2.2.2.2 i hi)))
    cases c
    · simp only [CrossSafetyTree.redMinBoxY, CrossSafetyTree.pts, Option.some.injEq,
        reduceCtorEq, false_iff, not_forall, not_not]
      refine ⟨⟨bbox.yMaxIdx, hbt.2.2.2.1, hcol _ hbt.2.2.2.1⟩, fun ry0 hry ↦ ?_⟩
      subst hry
      refine ⟨⟨bbox.yMaxIdx, pts, bbox, hbt.2.2.2.1, hcol _ hbt.2.2.2.1,
        ⟨hbt.2.2.2.1, rfl, rfl, rfl⟩, rfl⟩, fun i C b _ _ hL ↦ ?_⟩
      rcases hL with ⟨_, rfl, rfl, _⟩; exact le_rfl
    · simp only [CrossSafetyTree.redMinBoxY, CrossSafetyTree.pts, true_iff, reduceCtorEq,
        IsEmpty.forall_iff]
      exact ⟨fun i hi ↦ by rw [hcol i hi]; decide, fun _ ↦ trivial⟩
  | node => exact ⟨hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Open lower range `((σ xL).x, +∞) × ((σ yL).y, +∞)`. -/
@[expose] def InLowerRange {n : ℕ} (σ : Fin n → ColoredPoint) (xL yL : Fin n)
    (p : ColoredPoint) : Prop :=
  (σ xL).x < p.x ∧ (σ yL).y < p.y

/-- Closed upper range `(-∞, xU] × (-∞, yU]` with optional red point-index bounds. -/
@[expose] def InUpperRange {n : ℕ} (σ : Fin n → ColoredPoint)
    (xU yU : Option (Fin n)) (p : ColoredPoint) : Prop :=
  (∀ xu, xU = some xu → p.x ≤ (σ xu).x) ∧ (∀ yu, yU = some yu → p.y ≤ (σ yu).y)

/-- **Lemma `lemma:relevant-points-suffice`** (`main.tex:486-494`):
If `R_L` and `R_U` are bounded by red points (so their boundaries intersect no blue box of `t`),
then any blue point in the minimal set of `P_u ∩ R_L ∩ R_U` achieving minimum `x` (or minimum `y`)
among all blue minimal points is a relevant point of `t`. -/
theorem lemma_relevant_points_suffice {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n} (hwf : t.WellFormed σ S cell ax)
    {xL yL : Fin n} {xU yU : Option (Fin n)}
    (hxL : (σ xL).color = .red) (hyL : (σ yL).color = .red)
    (hxU : ∀ xu, xU = some xu → (σ xu).color = .red)
    (hyU : ∀ yu, yU = some yu → (σ yu).color = .red)
    {P : Finset ColoredPoint}
    (hP : ∀ q, q ∈ P ↔ ∃ i ∈ t.pts, q = σ i ∧ InLowerRange σ xL yL q ∧ InUpperRange σ xU yU q)
    {p : Fin n} (hpBlue : (σ p).color = .blue) (hpMin : IsMinimalIn P (σ p))
    (hExt : (∀ q, q ∈ P → q.color = .blue → IsMinimalIn P q → (σ p).x ≤ q.x) ∨
      (∀ q, q ∈ P → q.color = .blue → IsMinimalIn P q → (σ p).y ≤ q.y)) :
    t.IsRelevant p := by
  classical
  obtain ⟨i0, hi0, hpEq, hpRL, hpRU⟩ := (hP (σ p)).mp hpMin.1
  have hpPts : p ∈ t.pts := by
    have : p = i0 := hperm.1 hpEq
    rwa [this]
  obtain ⟨C, b, lc, hleaf⟩ := hwf.exists_inLeaf hpPts
  obtain ⟨hpC, hCsub, hbt, hcs, hCcol⟩ := hwf.inLeaf_props hperm hleaf
  have hlc : lc = .blue := (hCcol p hpC).symm.trans hpBlue
  subst hlc
  have hBsub : ∀ q ∈ C, σ q ∈ P := by
    intro q hqC
    refine (hP (σ q)).mpr ⟨q, hCsub q hqC, rfl, ?_, ?_⟩
    · have hltX := obs_line_through_point (hperm.mem xL) hxL (by simpa using hcs)
      have hltY := obs_line_through_point (hperm.mem yL) hyL (by simpa using hcs)
      obtain ⟨hx1, hx2, hy1, hy2⟩ := PointBox.toBox_coords hbt
      have hpB := hbt.2.2.2.2 p hpC
      have hqB := hbt.2.2.2.2 q hqC
      have hxl_lt : (σ xL).x < (σ b.xMinIdx).x := by
        by_contra hle; push Not at hle
        exact hltX.1 ⟨by linarith [hx1], by linarith [hx2, hpRL.1, hpB.2.1]⟩
      have hyl_lt : (σ yL).y < (σ b.yMinIdx).y := by
        by_contra hle; push Not at hle
        exact hltY.2 ⟨by linarith [hy1], by linarith [hy2, hpRL.2, hpB.2.2.2]⟩
      exact ⟨lt_of_lt_of_le hxl_lt hqB.1, lt_of_lt_of_le hyl_lt hqB.2.2.1⟩
    · refine ⟨fun xu hxu ↦ ?_, fun yu hyu ↦ ?_⟩
      · have hlt := obs_line_through_point (hperm.mem xu) (hxU xu hxu)
          (by simpa using hcs)
        obtain ⟨hx1, hx2, _, _⟩ := PointBox.toBox_coords hbt
        have hpB := hbt.2.2.2.2 p hpC
        have hqB := hbt.2.2.2.2 q hqC
        have hxu_gt : (σ b.xMaxIdx).x < (σ xu).x := by
          by_contra hle; push Not at hle
          exact hlt.1 ⟨by linarith [hx1, hpRU.1 xu hxu, hpB.1], by linarith [hx2]⟩
        exact le_of_lt (lt_of_le_of_lt hqB.2.1 hxu_gt)
      · have hlt := obs_line_through_point (hperm.mem yu) (hyU yu hyu)
          (by simpa using hcs)
        obtain ⟨_, _, hy1, hy2⟩ := PointBox.toBox_coords hbt
        have hpB := hbt.2.2.2.2 p hpC
        have hqB := hbt.2.2.2.2 q hqC
        have hyu_gt : (σ b.yMaxIdx).y < (σ yu).y := by
          by_contra hle; push Not at hle
          exact hlt.2 ⟨by linarith [hy1, hpRU.2 yu hyu, hpB.2.2.1], by linarith [hy2]⟩
        exact le_of_lt (lt_of_le_of_lt hqB.2.2.2 hyu_gt)
  have hnoRed : ∀ q ∈ C, ∀ r ∈ P, r.color = .red → ¬Dominates (σ q) r := by
    intro q hqC r hrP hrCol hdom
    obtain ⟨j, _, rfl, _, _⟩ := (hP r).mp hrP
    have hpMem : (b.toBox σ).mem (σ p) :=
      (PointBox.mem_toBox_iff hbt (σ p)).mpr (hbt.2.2.2.2 p hpC)
    have hqMem : (b.toBox σ).mem (σ q) :=
      (PointBox.mem_toBox_iff hbt (σ q)).mpr (hbt.2.2.2.2 q hqC)
    have hdomP := (obs_domination_in_safe_box hcs hqMem hpMem (hperm.mem j)
      (by simpa using hrCol)).1.mp hdom
    exact hpMin.2 (σ j) hrP hdomP
  have hgpP : IsGeneralPosition P := fun a ha b hb hab ↦ by
    obtain ⟨ia, _, rfl, _, _⟩ := (hP a).mp ha
    obtain ⟨ib, _, rfl, _, _⟩ := (hP b).mp hb
    exact hgp (σ ia) (hperm.mem ia) (σ ib) (hperm.mem ib) hab
  have hdomMin : ∀ q ∈ C, ∃ m ∈ P, m.color = .blue ∧ IsMinimalIn P m ∧
      m.x ≤ (σ q).x ∧ m.y ≤ (σ q).y := by
    intro q hqC
    obtain ⟨m, hmMin, hmq⟩ := exists_quadMinimal_le hgpP .ne (hBsub q hqC)
    have hmP : m ∈ P := (mem_quadMinimalSet_iff .ne P m).mp hmMin |>.1
    have hmIsMin : IsMinimalIn P m := by
      have h1 := (mem_quadMinimalSet_iff .ne P m).mp hmMin
      exact ⟨h1.1, fun r hr hdom ↦ h1.2 r hr ((Quad.dominates_ne_iff m r).mpr hdom)⟩
    rcases hmq with rfl | hdom
    · exact ⟨σ q, hmP, hCcol q hqC, hmIsMin, le_rfl, le_rfl⟩
    · have hdom' : Dominates (σ q) m := (Quad.dominates_ne_iff (σ q) m).mp hdom
      have hmBlue : m.color = .blue := by
        cases hmc : m.color
        · exact absurd hdom' (hnoRed q hqC m hmP hmc)
        · rfl
      exact ⟨m, hmP, hmBlue, hmIsMin, hdom'.2.1, hdom'.2.2⟩
  refine ⟨C, b, .blue, hleaf, ?_⟩
  rcases hExt with hMinX | hMinY
  · left
    obtain ⟨m, hmP, hmBlue, hmMin, hmx, _⟩ := hdomMin b.xMinIdx hbt.1
    have hpx_le : (σ p).x ≤ m.x := hMinX m hmP hmBlue hmMin
    have hmin_le : (σ b.xMinIdx).x ≤ (σ p).x := (hbt.2.2.2.2 p hpC).1
    have hxEq : (σ p).x = (σ b.xMinIdx).x := by linarith
    by_contra hne
    exact (hgp (σ p) (hperm.mem p) (σ b.xMinIdx) (hperm.mem b.xMinIdx) (hperm.1.ne hne)).1 hxEq
  · right
    obtain ⟨m, hmP, hmBlue, hmMin, _, hmy⟩ := hdomMin b.yMinIdx hbt.2.2.1
    have hpy_le : (σ p).y ≤ m.y := hMinY m hmP hmBlue hmMin
    have hmin_le : (σ b.yMinIdx).y ≤ (σ p).y := (hbt.2.2.2.2 p hpC).2.2.1
    have hyEq : (σ p).y = (σ b.yMinIdx).y := by linarith
    by_contra hne
    exact (hgp (σ p) (hperm.mem p) (σ b.yMinIdx) (hperm.mem b.yMinIdx) (hperm.1.ne hne)).2 hyEq

/-! ### Query routines for a cross-safety tree (`main.tex:496-541`) -/

/-- Return tuple `(rx, ry, bx, by)` of a cross-safety tree query (`main.tex:466-470`), where
`none` represents `+∞`. -/
@[ext] structure CSTQueryRes (n : ℕ) : Type where
  /-- Index achieving minimum `x` among red box-points in `P_u ∩ R_L`. -/
  rx : Option (Fin n)
  /-- Index achieving minimum `y` among red box-points in `P_u ∩ R_L`. -/
  ry : Option (Fin n)
  /-- Index achieving minimum `x` among blue points in `minimal(P_u ∩ R_L ∩ R_U)`. -/
  bx : Option (Fin n)
  /-- Index achieving minimum `y` among blue points in `minimal(P_u ∩ R_L ∩ R_U)`. -/
  by_ : Option (Fin n)
  deriving DecidableEq

/-- Minimum of two optional point indices along axis `ax`, with `none` acting as `+∞`. -/
@[expose] def minOptAxisM {n : ℕ} (ax : Axis) :
    Option (Fin n) → Option (Fin n) → FreeM (CompOp n) (Option (Fin n))
  | none, b => pure b
  | a, none => pure a
  | some i, some j => do
      let le ← cmpAxisM ax i j
      pure (if le then some i else some j)

theorem eval_minOptAxisM {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (a b : Option (Fin n)) :
    (minOptAxisM ax a b).eval (compOracle σ) =
      match a, b with
      | none, b => b
      | some i, none => some i
      | some i, some j => by
          classical exact if (σ i).coord ax ≤ (σ j).coord ax then some i else some j := by
  classical
  cases a <;> cases b <;> simp [minOptAxisM, eval_cmpAxisM]

theorem countQueries_minOptAxisM_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (a b : Option (Fin n)) :
    (minOptAxisM ax a b).countQueries (compOracle σ) ≤ 1 := by
  cases a <;> cases b <;> simp [minOptAxisM]

/-- Phase 1 of querying `t`: descends a single root-to-leaf path to locate the unique leaf (if any)
whose bounding box straddles both boundaries of `R_L`, emitting its orthogonal range-emptiness
query `B_w ∩ R_L` (`lemma:case-leaf-corner`, `main.tex:531-536`). -/
@[expose] def findCornerLeafM {n : ℕ} (xL yL : Fin n) :
    CrossSafetyTree n → FreeM (CompOp n) (Option (CompBoxQuery n))
  | .leaf _ bbox _ _ => do
      let xMinLe ← cmpAxisM .x bbox.xMinIdx xL
      let xMaxLe ← cmpAxisM .x bbox.xMaxIdx xL
      let yMinLe ← cmpAxisM .y bbox.yMinIdx yL
      let yMaxLe ← cmpAxisM .y bbox.yMaxIdx yL
      if xMinLe && !xMaxLe && yMinLe && !yMaxLe then
        pure (some
          { color := some .red
            xLo := some ⟨xL, true⟩
            xHi := some ⟨bbox.xMaxIdx, false⟩
            yLo := some ⟨yL, true⟩
            yHi := some ⟨bbox.yMaxIdx, false⟩ })
      else
        pure none
  | .node _ _ spAx sp _ _ _ l r => do
      let qIdx := match spAx with | .x => xL | .y => yL
      let spLe ← cmpAxisM spAx sp qIdx
      if !spLe then findCornerLeafM xL yL l else findCornerLeafM xL yL r

/-- `findCornerLeafM` performs at most `t.height + 4` comparisons. -/
theorem findCornerLeafM_countQueries_le {n : ℕ} (σ : Fin n → ColoredPoint) (xL yL : Fin n)
    (t : CrossSafetyTree n) :
    (findCornerLeafM xL yL t).countQueries (compOracle σ) ≤ t.height + 4 := by
  induction t with
  | leaf _ bbox _ _ =>
    simp only [findCornerLeafM, CrossSafetyTree.height, FreeM.countQueries_bind,
      countQueries_cmpAxisM]
    split <;> simp
  | node _ _ spAx sp _ _ _ l r ihl ihr =>
    simp only [findCornerLeafM, CrossSafetyTree.height, FreeM.countQueries_bind,
      countQueries_cmpAxisM]
    cases spAx <;> dsimp only <;> split
    · exact le_trans (Nat.add_le_add_left ihl 1) (by omega)
    · exact le_trans (Nat.add_le_add_left ihr 1) (by omega)
    · exact le_trans (Nat.add_le_add_left ihl 1) (by omega)
    · exact le_trans (Nat.add_le_add_left ihr 1) (by omega)

@[simp] theorem transformPt_x (qd : Quad) (fc : Bool) (p : ColoredPoint) :
    (transformPt qd fc p).x = qd.xSign * p.x := rfl
@[simp] theorem transformPt_y (qd : Quad) (fc : Bool) (p : ColoredPoint) :
    (transformPt qd fc p).y = qd.ySign * p.y := rfl
@[simp] theorem transformPt_color (qd : Quad) (fc : Bool) (p : ColoredPoint) :
    (transformPt qd fc p).color = if fc then p.color.flip else p.color := rfl
@[simp] theorem Axis.flip_x : Axis.x.flip = .y := rfl
@[simp] theorem Axis.flip_y : Axis.y.flip = .x := rfl
@[simp] theorem KDCell.univ_mem (p : ColoredPoint) : KDCell.univ.mem p := by
  simp [KDCell.univ, KDCell.mem]
@[simp] theorem KDCell.univ_xLo : KDCell.univ.xLo = none := rfl
@[simp] theorem KDCell.univ_xHi : KDCell.univ.xHi = none := rfl
@[simp] theorem KDCell.univ_yLo : KDCell.univ.yLo = none := rfl
@[simp] theorem KDCell.univ_yHi : KDCell.univ.yHi = none := rfl
@[simp] theorem KDCell.splitLeft_x (c : KDCell) (v : ℝ) :
    c.splitLeft .x v = { c with xHi := some (match c.xHi with | none => v | some b => min b v) } :=
  rfl
@[simp] theorem KDCell.splitLeft_y (c : KDCell) (v : ℝ) :
    c.splitLeft .y v = { c with yHi := some (match c.yHi with | none => v | some b => min b v) } :=
  rfl
@[simp] theorem KDCell.splitRight_x (c : KDCell) (v : ℝ) :
    c.splitRight .x v = { c with xLo := some (match c.xLo with | none => v | some a => max a v) } :=
  rfl
@[simp] theorem KDCell.splitRight_y (c : KDCell) (v : ℝ) :
    c.splitRight .y v = { c with yLo := some (match c.yLo with | none => v | some a => max a v) } :=
  rfl
theorem KDCell.mem_iff (cell : KDCell) (p : ColoredPoint) :
    cell.mem p ↔ (∀ a, cell.xLo = some a → a ≤ p.x) ∧ (∀ b, cell.xHi = some b → p.x < b) ∧
      (∀ a, cell.yLo = some a → a ≤ p.y) ∧ (∀ b, cell.yHi = some b → p.y < b) := Iff.rfl
@[simp] theorem PointBox.toBox_xMin {n : ℕ} (σ : Fin n → ColoredPoint) (b : PointBox n) :
    (b.toBox σ).xMin = min (σ b.xMinIdx).x (σ b.xMaxIdx).x := rfl
@[simp] theorem PointBox.toBox_xMax {n : ℕ} (σ : Fin n → ColoredPoint) (b : PointBox n) :
    (b.toBox σ).xMax = max (σ b.xMinIdx).x (σ b.xMaxIdx).x := rfl
@[simp] theorem PointBox.toBox_yMin {n : ℕ} (σ : Fin n → ColoredPoint) (b : PointBox n) :
    (b.toBox σ).yMin = min (σ b.yMinIdx).y (σ b.yMaxIdx).y := rfl
@[simp] theorem PointBox.toBox_yMax {n : ℕ} (σ : Fin n → ColoredPoint) (b : PointBox n) :
    (b.toBox σ).yMax = max (σ b.yMinIdx).y (σ b.yMaxIdx).y := rfl
@[simp] theorem CrossSafetyTree.pts_leaf {n : ℕ} (pts : List (Fin n)) (bb : PointBox n)
    (c : Color) (arr : Array (Fin n)) : (CrossSafetyTree.leaf pts bb c arr).pts = pts := rfl
@[simp] theorem CrossSafetyTree.pts_node {n : ℕ} (pts : List (Fin n)) (bb : PointBox n)
    (ax : Axis) (sp : Fin n) (rx ry : Option (Fin n)) (arr : Array (Fin n))
    (l r : CrossSafetyTree n) : (CrossSafetyTree.node pts bb ax sp rx ry arr l r).pts = pts := rfl
@[simp] theorem CrossSafetyTree.bbox_leaf {n : ℕ} (pts : List (Fin n)) (bb : PointBox n)
    (c : Color) (arr : Array (Fin n)) : (CrossSafetyTree.leaf pts bb c arr).bbox = bb := rfl
@[simp] theorem CrossSafetyTree.bbox_node {n : ℕ} (pts : List (Fin n)) (bb : PointBox n)
    (ax : Axis) (sp : Fin n) (rx ry : Option (Fin n)) (arr : Array (Fin n))
    (l r : CrossSafetyTree n) : (CrossSafetyTree.node pts bb ax sp rx ry arr l r).bbox = bb := rfl
theorem CrossSafetyTree.inLeaf_leaf_iff {n : ℕ} (pts : List (Fin n)) (bb : PointBox n) (c : Color)
    (arr : Array (Fin n)) (p : Fin n) (C : List (Fin n)) (b : PointBox n) (lc : Color) :
    (CrossSafetyTree.leaf pts bb c arr).InLeaf p C b lc ↔
      p ∈ pts ∧ C = pts ∧ b = bb ∧ lc = c := Iff.rfl
theorem CrossSafetyTree.inLeaf_node_iff {n : ℕ} (pts : List (Fin n)) (bb : PointBox n) (ax : Axis)
    (sp : Fin n) (rx ry : Option (Fin n)) (arr : Array (Fin n)) (l r : CrossSafetyTree n)
    (p : Fin n) (C : List (Fin n)) (b : PointBox n) (lc : Color) :
    (CrossSafetyTree.node pts bb ax sp rx ry arr l r).InLeaf p C b lc ↔
      l.InLeaf p C b lc ∨ r.InLeaf p C b lc := Iff.rfl
theorem CrossSafetyTree.isRelevant_iff {n : ℕ} (t : CrossSafetyTree n) (p : Fin n) :
    t.IsRelevant p ↔ ∃ C b c, t.InLeaf p C b c ∧ (p = b.xMinIdx ∨ p = b.yMinIdx) := Iff.rfl
theorem CrossSafetyTree.wellFormed_leaf_iff {n : ℕ} (σ : Fin n → ColoredPoint)
    (S : Finset ColoredPoint) (cell : KDCell) (nextAxis : Axis)
    (pts : List (Fin n)) (bbox : PointBox n) (c : Color) (arr : Array (Fin n)) :
    (CrossSafetyTree.leaf pts bbox c arr).WellFormed σ S cell nextAxis ↔
      pts.Nodup ∧ pts ≠ [] ∧ (∀ i : Fin n, i ∈ pts ↔ cell.mem (σ i)) ∧ bbox.IsTightFor σ pts ∧
      IsColorCrossSafe S c (bbox.toBox σ) ∧
      (∀ a b (ha : a < arr.size) (hb : b < arr.size), a < b →
        (σ arr[a]).x < (σ arr[b]).x ∧ (σ arr[b]).y < (σ arr[a]).y) ∧
      (∀ i : Fin n, i ∈ arr.toList ↔ i ∈ pts ∧ (σ i).color = .blue ∧
        (CrossSafetyTree.leaf pts bbox c arr).IsRelevant i ∧
        IsMinimalIn (listPts σ pts) (σ i)) := Iff.rfl
theorem CrossSafetyTree.wellFormed_node_iff {n : ℕ} (σ : Fin n → ColoredPoint)
    (S : Finset ColoredPoint) (cell : KDCell) (nextAxis : Axis)
    (pts : List (Fin n)) (bbox : PointBox n) (ax : Axis) (sp : Fin n) (rx ry : Option (Fin n))
    (arr : Array (Fin n)) (l r : CrossSafetyTree n) :
    (CrossSafetyTree.node pts bbox ax sp rx ry arr l r).WellFormed σ S cell nextAxis ↔
      pts.Nodup ∧ pts ≠ [] ∧ (∀ i : Fin n, i ∈ pts ↔ cell.mem (σ i)) ∧ bbox.IsTightFor σ pts ∧
      ax = nextAxis ∧ l.pts.length ≤ (pts.length + 1) / 2 ∧ r.pts.length ≤ (pts.length + 1) / 2 ∧
      l.WellFormed σ S (cell.splitLeft ax ((σ sp).coord ax)) ax.flip ∧
      r.WellFormed σ S (cell.splitRight ax ((σ sp).coord ax)) ax.flip ∧
      (rx = none ↔ ∀ i ∈ pts, (σ i).color ≠ .red) ∧
      (∀ rx0, rx = some rx0 → (∃ i C b, i ∈ pts ∧ (σ i).color = .red ∧
        (CrossSafetyTree.node pts bbox ax sp rx ry arr l r).InLeaf i C b .red ∧
        rx0 = b.xMaxIdx) ∧ (∀ i C b, i ∈ pts → (σ i).color = .red →
        (CrossSafetyTree.node pts bbox ax sp rx ry arr l r).InLeaf i C b .red →
        (σ rx0).x ≤ (σ b.xMaxIdx).x)) ∧
      (ry = none ↔ ∀ i ∈ pts, (σ i).color ≠ .red) ∧
      (∀ ry0, ry = some ry0 → (∃ i C b, i ∈ pts ∧ (σ i).color = .red ∧
        (CrossSafetyTree.node pts bbox ax sp rx ry arr l r).InLeaf i C b .red ∧
        ry0 = b.yMaxIdx) ∧ (∀ i C b, i ∈ pts → (σ i).color = .red →
        (CrossSafetyTree.node pts bbox ax sp rx ry arr l r).InLeaf i C b .red →
        (σ ry0).y ≤ (σ b.yMaxIdx).y)) ∧
      (∀ a b (ha : a < arr.size) (hb : b < arr.size), a < b →
        (σ arr[a]).x < (σ arr[b]).x ∧ (σ arr[b]).y < (σ arr[a]).y) ∧
      (∀ i : Fin n, i ∈ arr.toList ↔ i ∈ pts ∧ (σ i).color = .blue ∧
        (CrossSafetyTree.node pts bbox ax sp rx ry arr l r).IsRelevant i ∧
        IsMinimalIn (listPts σ pts) (σ i)) := Iff.rfl
theorem inLowerRange_iff {n : ℕ} (σ : Fin n → ColoredPoint) (xL yL : Fin n) (p : ColoredPoint) :
    InLowerRange σ xL yL p ↔ (σ xL).x < p.x ∧ (σ yL).y < p.y := Iff.rfl
theorem inUpperRange_iff {n : ℕ} (σ : Fin n → ColoredPoint) (xU yU : Option (Fin n))
    (p : ColoredPoint) :
    InUpperRange σ xU yU p ↔
      (∀ xu, xU = some xu → p.x ≤ (σ xu).x) ∧ (∀ yu, yU = some yu → p.y ≤ (σ yu).y) := Iff.rfl
theorem findCornerLeafM_leaf {n : ℕ} (xL yL : Fin n) (pts : List (Fin n)) (bb : PointBox n)
    (c : Color) (arr : Array (Fin n)) : findCornerLeafM xL yL (.leaf pts bb c arr) = (do
      let a ← cmpAxisM .x bb.xMinIdx xL; let b ← cmpAxisM .x bb.xMaxIdx xL
      let c' ← cmpAxisM .y bb.yMinIdx yL; let d ← cmpAxisM .y bb.yMaxIdx yL
      if a && !b && c' && !d then pure (some
        ⟨some .red, some ⟨xL, true⟩, some ⟨bb.xMaxIdx, false⟩,
          some ⟨yL, true⟩, some ⟨bb.yMaxIdx, false⟩⟩)
      else pure none) := rfl
theorem findCornerLeafM_node {n : ℕ} (xL yL : Fin n) (pts : List (Fin n)) (bb : PointBox n)
    (spAx : Axis) (sp : Fin n) (rx ry : Option (Fin n)) (arr : Array (Fin n))
    (l r : CrossSafetyTree n) : findCornerLeafM xL yL (.node pts bb spAx sp rx ry arr l r) = (do
      let spLe ← cmpAxisM spAx sp (match spAx with | .x => xL | .y => yL)
      if !spLe then findCornerLeafM xL yL l else findCornerLeafM xL yL r) := rfl

end Papers.arxiv_2106_05638
