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

public import Papers.arxiv_2106_05638.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometric Properties of Bichromatic Rectangular Visibility

Formalizes the geometric lemmas and observations of Sections 3 and 4 of arXiv:2106.05638
("An Instance-optimal Algorithm for Bichromatic Rectangular Visibility"):

## Main results

- `exists_visible_opposite_in_spanBox`: every closed box spanned by opposite-colored points
  contains a mutually visible opposite-colored pair.
- `lemma_safe` (`lemma:safe`, `main.tex:259-264`): points inside a safe box do not participate.
- `lemma_force` (`lemma:force`, `main.tex:266-271`): any point can be moved inside a non-safe box
  to participate.
- `lemma_shield` (`lemma:shield`, `main.tex:273-278`): five same-colored points can be moved
  inside any non-degenerate box so that the first does not participate.
- `obs_subbox` (`obs:subbox`, `main.tex:368-370`): sub-boxes of safe boxes are safe.
- `obs_line_through_point` (`obs:line-through-point`, `main.tex:475-478`) and
  `obs_domination_in_safe_box` (`obs:domination-in-safe-box`, `main.tex:480-482`).
-/

public section

namespace Papers.arxiv_2106_05638

/-! ### Minimal-perimeter visibility and quadrant-minimal existence -/

/-- The `L₁` semi-perimeter `|p.x - q.x| + |p.y - q.y|` of the box spanned by `p` and `q`. -/
private def spanPerimeter (p q : ColoredPoint) : ℝ :=
  |p.x - q.x| + |p.y - q.y|

/-- In any finite point set in general position, every closed axis-aligned box spanned by two
opposite-colored points of `S` contains a mutually visible opposite-colored pair of `S`. -/
theorem exists_visible_opposite_in_spanBox {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) {p q : ColoredPoint}
    (hp : p ∈ S) (hq : q ∈ S) (hcol : p.color ≠ q.color) :
    ∃ a ∈ S, ∃ b ∈ S,
      a.color = p.color ∧ b.color = q.color ∧
      min p.x q.x ≤ a.x ∧ a.x ≤ max p.x q.x ∧
      min p.y q.y ≤ a.y ∧ a.y ≤ max p.y q.y ∧
      min p.x q.x ≤ b.x ∧ b.x ≤ max p.x q.x ∧
      min p.y q.y ≤ b.y ∧ b.y ≤ max p.y q.y ∧
      VisibleIn S a b := by
  classical
  let inR (r : ColoredPoint) : Prop :=
    min p.x q.x ≤ r.x ∧ r.x ≤ max p.x q.x ∧ min p.y q.y ≤ r.y ∧ r.y ≤ max p.y q.y
  let pairs : Finset (ColoredPoint × ColoredPoint) :=
    (S ×ˢ S).filter (fun ab ↦
      ab.1.color = p.color ∧ ab.2.color = q.color ∧ inR ab.1 ∧ inR ab.2)
  have hpq_mem : (p, q) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, rfl, rfl,
      ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩,
      ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩⟩
  obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
    Finset.exists_min_image pairs (fun ab ↦ spanPerimeter ab.1 ab.2) ⟨(p, q), hpq_mem⟩
  have hab_f := Finset.mem_filter.mp hab_mem
  have hab_p := Finset.mem_product.mp hab_f.1
  rcases hab_f.2 with ⟨haCol, hbCol, haR, hbR⟩
  have haS : a ∈ S := hab_p.1
  have hbS : b ∈ S := hab_p.2
  have hab_ne : a ≠ b := fun h ↦
    hcol (haCol.symm.trans ((congrArg ColoredPoint.color h).trans hbCol))
  refine ⟨a, haS, b, hbS, haCol, hbCol, haR.1, haR.2.1, haR.2.2.1, haR.2.2.2,
    hbR.1, hbR.2.1, hbR.2.2.1, hbR.2.2.2, haS, hbS, hab_ne, ?_⟩
  intro r hrS hrbox
  rcases hrbox with ⟨hrx1, hrx2, hry1, hry2⟩
  have hrR : inR r :=
    ⟨le_trans (le_min haR.1 hbR.1) hrx1.le, le_trans hrx2.le (max_le haR.2.1 hbR.2.1),
      le_trans (le_min haR.2.2.1 hbR.2.2.1) hry1.le, le_trans hry2.le (max_le haR.2.2.2 hbR.2.2.2)⟩
  have hx_lt : |r.x - b.x| < |a.x - b.x| ∧ |a.x - r.x| < |a.x - b.x| := by
    rcases lt_or_gt_of_ne (hgp a haS b hbS hab_ne).1 with hlt | hgt
    · rw [min_eq_left hlt.le] at hrx1; rw [max_eq_right hlt.le] at hrx2
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]
      constructor <;> linarith
    · rw [min_eq_right hgt.le] at hrx1; rw [max_eq_left hgt.le] at hrx2
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]
      constructor <;> linarith
  have hy_lt : |r.y - b.y| < |a.y - b.y| ∧ |a.y - r.y| < |a.y - b.y| := by
    rcases lt_or_gt_of_ne (hgp a haS b hbS hab_ne).2 with hlt | hgt
    · rw [min_eq_left hlt.le] at hry1; rw [max_eq_right hlt.le] at hry2
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]
      constructor <;> linarith
    · rw [min_eq_right hgt.le] at hry1; rw [max_eq_left hgt.le] at hry2
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]
      constructor <;> linarith
  rcases Color.eq_or_eq_flip p.color r.color with hrp | hrp'
  · have hmem : (r, b) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrS, hbS⟩, hrp, hbCol, hrR, hbR⟩
    have hle := hab_min (r, b) hmem
    simp only [spanPerimeter] at hle
    linarith [hx_lt.1, hy_lt.1]
  · have hrq : r.color = q.color := hrp'.trans (Color.ne_iff_eq_flip.mp hcol.symm).symm
    have hmem : (a, r) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haS, hrS⟩, haCol, hrq, haR, hrR⟩
    have hle := hab_min (a, r) hmem
    simp only [spanPerimeter] at hle
    linarith [hx_lt.2, hy_lt.2]

/-- Every point in a finite general-position set `T` either lies in `quadMinimalSet q T`
or `q`-dominates some point in `quadMinimalSet q T`. -/
theorem exists_quadMinimal_le {T : Finset ColoredPoint} (hgp : IsGeneralPosition T)
    (q : Quad) {p : ColoredPoint} (hp : p ∈ T) :
    ∃ m ∈ quadMinimalSet q T, m = p ∨ q.dominates p m := by
  classical
  let below : Finset ColoredPoint := T.filter (fun r ↦ r = p ∨ q.dominates p r)
  have hp_mem : p ∈ below := Finset.mem_filter.mpr ⟨hp, Or.inl rfl⟩
  let score (r : ColoredPoint) : ℝ := q.xSign * r.x + q.ySign * r.y
  obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image below score ⟨p, hp_mem⟩
  have hmT : m ∈ T := (Finset.mem_filter.mp hm_mem).1
  have hmp : m = p ∨ q.dominates p m := (Finset.mem_filter.mp hm_mem).2
  refine ⟨m, (mem_quadMinimalSet_iff q T m).mpr ⟨hmT, ?_⟩, hmp⟩
  intro r hrT hmr
  have hr_below : r ∈ below := by
    refine Finset.mem_filter.mpr ⟨hrT, ?_⟩
    rcases hmp with rfl | hpm
    · exact Or.inr hmr
    · by_cases hrp : r = p
      · exact Or.inl hrp
      · exact Or.inr ⟨Ne.symm hrp, le_trans hmr.2.1 hpm.2.1, le_trans hmr.2.2 hpm.2.2⟩
  have hle : score m ≤ score r := hm_min r hr_below
  have hneq := hgp m hmT r hrT hmr.1
  have hstrict : q.xSign * r.x < q.xSign * m.x := by
    refine lt_of_le_of_ne hmr.2.1 ?_
    intro heq
    cases q <;> simp only [Quad.xSign_ne, Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw, one_mul,
      neg_mul, neg_inj] at heq <;> exact hneq.1 heq.symm
  simp only [score] at hle
  linarith [hmr.2.2]

/-- Every point of `ℝ²` lies in either `B.cross` or one of the four open quadrants of `B`. -/
theorem Box.cross_or_quadrant (B : Box) (p : ColoredPoint) :
    B.cross p ∨ ∃ q : Quad, B.quadrant q p := by
  by_cases hx : B.xMin ≤ p.x ∧ p.x ≤ B.xMax
  · exact Or.inl (Or.inl hx)
  · by_cases hy : B.yMin ≤ p.y ∧ p.y ≤ B.yMax
    · exact Or.inl (Or.inr hy)
    · right
      have hx' : p.x < B.xMin ∨ B.xMax < p.x := by
        rcases lt_or_ge p.x B.xMin with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (lt_of_not_ge fun h2 ↦ hx ⟨h1, h2⟩)
      have hy' : p.y < B.yMin ∨ B.yMax < p.y := by
        rcases lt_or_ge p.y B.yMin with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (lt_of_not_ge fun h2 ↦ hy ⟨h1, h2⟩)
      rcases hx' with hxl | hxr <;> rcases hy' with hyb | hyt
      · exact ⟨.sw, hxl, hyb⟩
      · exact ⟨.nw, hxl, hyt⟩
      · exact ⟨.se, hxr, hyb⟩
      · exact ⟨.ne, hxr, hyt⟩

theorem Box.mem_implies_cross {B : Box} {p : ColoredPoint} (h : B.mem p) : B.cross p :=
  Or.inl ⟨h.1, h.2.1⟩

/-- Any nonempty open interval `(a, b)` contains a real avoiding any finite set `F`. -/
theorem exists_mem_Ioo_notMem (F : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ x ∉ F := by
  obtain ⟨x, hxIoo, hxF⟩ := (Set.Ioo_infinite hab).exists_notMem_finset F
  exact ⟨x, hxIoo.1, hxIoo.2, hxF⟩

/-- Given a finite set `F` of reals and `t : ℝ`, there is `ε > 0` separating `t` from `F \ {t}`. -/
theorem exists_pos_gap (F : Finset ℝ) (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ F, z ≠ t → ε ≤ |z - t| := by
  classical
  let diffs := (F.filter (fun z ↦ z ≠ t)).image (fun z ↦ |z - t|)
  by_cases hne : diffs.Nonempty
  · obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image diffs id hne
    rcases Finset.mem_image.mp hd with ⟨z, hz, rfl⟩
    have hpos : 0 < |z - t| := abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hz).2)
    refine ⟨|z - t|, hpos, fun w hw hwt ↦ ?_⟩
    exact hmin |w - t| (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hwt⟩, rfl⟩)
  · refine ⟨1, zero_lt_one, fun w hw hwt ↦ ?_⟩
    exact (hne ⟨|w - t|, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hwt⟩, rfl⟩⟩).elim

/-! ### Reflection and coordinate-swap symmetries -/

/-- Reflecting all points of `S` by quadrant `q`. -/
noncomputable def reflectSet (q : Quad) (S : Finset ColoredPoint) :
    Finset ColoredPoint := by
  classical
  exact S.image (ColoredPoint.reflect q)

/-- Membership in `reflectSet q S` reduces to membership of the reflected point in `S`. -/
theorem mem_reflectSet {q : Quad} {S : Finset ColoredPoint} {p : ColoredPoint} :
    p ∈ reflectSet q S ↔ p.reflect q ∈ S := by
  classical
  simp only [reflectSet, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa only [ColoredPoint.reflect_reflect] using hr
  · intro hp
    exact ⟨p.reflect q, hp, ColoredPoint.reflect_reflect q p⟩

/-- Reflection by any quadrant `q` is injective on `ColoredPoint`. -/
theorem reflect_inj (q : Quad) : Function.Injective (ColoredPoint.reflect q) := by
  intro a b h
  have := congrArg (ColoredPoint.reflect q) h
  simpa only [ColoredPoint.reflect_reflect] using this

/-- Quadrant reflection preserves general position. -/
theorem isGeneralPosition_reflectSet {q : Quad} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) : IsGeneralPosition (reflectSet q S) := by
  intro a ha b hb hab
  have hxy := hgp _ (mem_reflectSet.mp ha) _ (mem_reflectSet.mp hb) ((reflect_inj q).ne hab)
  cases q <;>
    simp only [ColoredPoint.reflect_x, ColoredPoint.reflect_y, Quad.xSign_ne, Quad.xSign_nw,
      Quad.xSign_se, Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw,
      one_mul, neg_mul] at hxy ⊢
  · exact hxy
  · exact ⟨fun h ↦ hxy.1 (neg_inj.mpr h), hxy.2⟩
  · exact ⟨hxy.1, fun h ↦ hxy.2 (neg_inj.mpr h)⟩
  · exact ⟨fun h ↦ hxy.1 (neg_inj.mpr h), fun h ↦ hxy.2 (neg_inj.mpr h)⟩

/-- Quadrant `q` of `B` maps to the `NE` quadrant of `B.reflect q`. -/
theorem box_quadrant_reflect_ne (B : Box) (q : Quad) (p : ColoredPoint) :
    (B.reflect q).quadrant .ne (p.reflect q) ↔ B.quadrant q p := by
  cases q <;>
    simp only [Box.reflect_ne, Box.reflect_nw_xMax, Box.reflect_nw_yMax, Box.reflect_se_xMax,
      Box.reflect_se_yMax, Box.reflect_sw_xMax, Box.reflect_sw_yMax, Box.quadrant_ne_iff,
      Box.quadrant_nw_iff, Box.quadrant_se_iff, Box.quadrant_sw_iff, ColoredPoint.reflect_x,
      ColoredPoint.reflect_y, Quad.xSign_ne, Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw,
      Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw, one_mul, neg_mul, neg_lt_neg_iff]

/-- `q`-domination transforms into `NE`-domination under quadrant reflection. -/
theorem quad_dominates_reflect_ne (q : Quad) (a b : ColoredPoint) :
    Quad.ne.dominates (a.reflect q) (b.reflect q) ↔ q.dominates a b := by
  have hne : a.reflect q ≠ b.reflect q ↔ a ≠ b := (reflect_inj q).ne_iff
  simp only [Quad.dominates_iff, hne]
  cases q <;>
    simp only [ColoredPoint.reflect_x, ColoredPoint.reflect_y, Quad.xSign_ne, Quad.xSign_nw,
      Quad.xSign_se, Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw,
      one_mul, neg_mul, neg_le_neg_iff]

/-- The cross of `B.reflect q` pulls back to the cross of `B`. -/
theorem box_cross_reflect {B : Box} {q : Quad} {p : ColoredPoint}
    (h : (B.reflect q).cross p) : B.cross (p.reflect q) := by
  cases q <;>
    simp only [Box.cross_iff, Box.reflect_ne, Box.reflect_nw_xMin, Box.reflect_nw_xMax,
      Box.reflect_nw_yMin, Box.reflect_nw_yMax, Box.reflect_se_xMin, Box.reflect_se_xMax,
      Box.reflect_se_yMin, Box.reflect_se_yMax, Box.reflect_sw_xMin, Box.reflect_sw_xMax,
      Box.reflect_sw_yMin, Box.reflect_sw_yMax, ColoredPoint.reflect_x, ColoredPoint.reflect_y,
      Quad.xSign_ne, Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw,
      Quad.ySign_se, Quad.ySign_sw, one_mul, neg_mul] at h ⊢
  · exact h
  · rcases h with ⟨h1, h2⟩ | h2
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr h2
  · rcases h with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- Quadrant reflection preserves `c`-safety of a box. -/
theorem isColorSafe_reflectSet {S : Finset ColoredPoint} {c : Color} {B : Box} (qd : Quad)
    (h : IsColorSafe S c B) : IsColorSafe (reflectSet qd S) c (B.reflect qd) := by
  classical
  have hcross : IsColorCrossSafe (reflectSet qd S) c (B.reflect qd) := fun p hp hcp ↦ by
    simpa using
      h.1 (p.reflect qd) (mem_reflectSet.mp hp) (box_cross_reflect hcp)
  refine ⟨hcross, fun q2 p hpMin ↦ ?_⟩
  let q1 : Quad := match qd, q2 with
    | .ne, q => q
    | .nw, .ne => .nw | .nw, .nw => .ne | .nw, .se => .sw | .nw, .sw => .se
    | .se, .ne => .se | .se, .nw => .sw | .se, .se => .ne | .se, .sw => .nw
    | .sw, .ne => .sw | .sw, .nw => .se | .sw, .se => .nw | .sw, .sw => .ne
  have hq_iff : ∀ r : ColoredPoint,
      (B.reflect qd).quadrant q2 r ↔ B.quadrant q1 (r.reflect qd) := by
    intro r
    cases qd <;> cases q2 <;>
      simp only [q1, Box.reflect_ne, Box.reflect_nw_xMin, Box.reflect_nw_xMax, Box.reflect_nw_yMin,
        Box.reflect_nw_yMax, Box.reflect_se_xMin, Box.reflect_se_xMax, Box.reflect_se_yMin,
        Box.reflect_se_yMax, Box.reflect_sw_xMin, Box.reflect_sw_xMax, Box.reflect_sw_yMin,
        Box.reflect_sw_yMax, Box.quadrant_ne_iff, Box.quadrant_nw_iff, Box.quadrant_se_iff,
        Box.quadrant_sw_iff, ColoredPoint.reflect_x, ColoredPoint.reflect_y, Quad.xSign_ne,
        Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se,
        Quad.ySign_sw, one_mul, neg_mul] <;>
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hdom_iff : ∀ a b : ColoredPoint,
      q2.dominates a b ↔ q1.dominates (a.reflect qd) (b.reflect qd) := by
    intro a b
    have hne : a.reflect qd ≠ b.reflect qd ↔ a ≠ b := (reflect_inj qd).ne_iff
    simp only [Quad.dominates_iff, hne]
    cases qd <;> cases q2 <;>
      simp only [q1, ColoredPoint.reflect_x, ColoredPoint.reflect_y, Quad.xSign_ne, Quad.xSign_nw,
        Quad.xSign_se, Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw,
        one_mul, neg_mul, neg_le_neg_iff]
  have hpIn := (mem_quadMinimalSet_iff q2 _ p).mp hpMin
  have hpS : p.reflect qd ∈ S := mem_reflectSet.mp (Finset.mem_filter.mp hpIn.1).1
  have hpQ1 : B.quadrant q1 (p.reflect qd) := (hq_iff p).mp (Finset.mem_filter.mp hpIn.1).2
  have hpMin1 : p.reflect qd ∈ quadMinimalSet q1 (S.filter (B.quadrant q1)) := by
    refine (mem_quadMinimalSet_iff q1 _ _).mpr ⟨Finset.mem_filter.mpr ⟨hpS, hpQ1⟩, ?_⟩
    intro r hr hdom
    have hrS := (Finset.mem_filter.mp hr).1
    have hrQ1 := (Finset.mem_filter.mp hr).2
    have hrRef : r.reflect qd ∈ reflectSet qd S :=
      mem_reflectSet.mpr (by simpa only [ColoredPoint.reflect_reflect] using hrS)
    have hrQ2 : (B.reflect qd).quadrant q2 (r.reflect qd) :=
      (hq_iff (r.reflect qd)).mpr (by simpa only [ColoredPoint.reflect_reflect] using hrQ1)
    have hdom2 : q2.dominates p (r.reflect qd) :=
      (hdom_iff p (r.reflect qd)).mpr (by simpa only [ColoredPoint.reflect_reflect] using hdom)
    exact hpIn.2 (r.reflect qd) (Finset.mem_filter.mpr ⟨hrRef, hrQ2⟩) hdom2
  simpa using h.2 q1 (p.reflect qd) hpMin1

/-- Coordinate swap `(x, y) ↦ (y, x)` on a colored point. -/
@[expose] def swapXYPt (p : ColoredPoint) : ColoredPoint := ⟨p.y, p.x, p.color⟩

/-- Coordinate swap `(x, y) ↦ (y, x)` on an axis-aligned box. -/
@[expose] def swapXYBox (B : Box) : Box :=
  ⟨B.yMin, B.yMax, B.xMin, B.xMax, B.yMin_le_yMax, B.xMin_le_xMax⟩

/-- Coordinate swap is an involution on `ColoredPoint`. -/
theorem swapXYPt_inv (p : ColoredPoint) : swapXYPt (swapXYPt p) = p := by
  ext <;> rfl

/-- Coordinate swap is injective on `ColoredPoint`. -/
theorem swapXYPt_inj : Function.Injective swapXYPt := by
  intro a b h
  have := congrArg swapXYPt h
  simpa only [swapXYPt_inv] using this

/-- Coordinate swap applied to a finite set of colored points. -/
noncomputable def swapXYSet (S : Finset ColoredPoint) : Finset ColoredPoint := by
  classical
  exact S.image swapXYPt

/-- Membership in `swapXYSet S` reduces to membership of the swapped point in `S`. -/
theorem mem_swapXYSet {S : Finset ColoredPoint} {p : ColoredPoint} :
    p ∈ swapXYSet S ↔ swapXYPt p ∈ S := by
  classical
  simp only [swapXYSet, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa only [swapXYPt_inv] using hr
  · intro hp
    exact ⟨swapXYPt p, hp, swapXYPt_inv p⟩

/-- Coordinate swap preserves general position. -/
theorem isGeneralPosition_swapXYSet {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) : IsGeneralPosition (swapXYSet S) := by
  intro a ha b hb hab
  have hxy := hgp _ (mem_swapXYSet.mp ha) _ (mem_swapXYSet.mp hb) (swapXYPt_inj.ne hab)
  exact ⟨hxy.2, hxy.1⟩

private def swapQuad : Quad → Quad
  | .ne => .ne
  | .nw => .se
  | .se => .nw
  | .sw => .sw

/-- Coordinate swap preserves `c`-safety of a box. -/
theorem isColorSafe_swapXYSet {S : Finset ColoredPoint} {c : Color} {B : Box}
    (h : IsColorSafe S c B) : IsColorSafe (swapXYSet S) c (swapXYBox B) := by
  classical
  have hcross : IsColorCrossSafe (swapXYSet S) c (swapXYBox B) := by
    intro p hp hc
    have hpS : swapXYPt p ∈ S := mem_swapXYSet.mp hp
    have hc' : B.cross (swapXYPt p) := by
      rcases hc with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    exact h.1 (swapXYPt p) hpS hc'
  refine ⟨hcross, fun qd p hpMin ↦ ?_⟩
  have hpIn := (mem_quadMinimalSet_iff qd _ p).mp hpMin
  have hpS : swapXYPt p ∈ S := mem_swapXYSet.mp (Finset.mem_filter.mp hpIn.1).1
  have hpQ : (swapXYBox B).quadrant qd p := (Finset.mem_filter.mp hpIn.1).2
  have hq_iff : ∀ r : ColoredPoint,
      (swapXYBox B).quadrant qd r ↔ B.quadrant (swapQuad qd) (swapXYPt r) := by
    intro r
    cases qd <;> simp [swapQuad, swapXYBox, swapXYPt, Box.quadrant_ne_iff, Box.quadrant_nw_iff,
      Box.quadrant_se_iff, Box.quadrant_sw_iff, and_comm]
  have hdom_iff : ∀ a b : ColoredPoint,
      qd.dominates a b ↔ (swapQuad qd).dominates (swapXYPt a) (swapXYPt b) := by
    intro a b
    have hne : swapXYPt a ≠ swapXYPt b ↔ a ≠ b := swapXYPt_inj.ne_iff
    simp only [Quad.dominates_iff, hne]
    cases qd <;> simp only [swapQuad, swapXYPt, Quad.xSign_ne, Quad.xSign_nw, Quad.xSign_se,
      Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw] <;> tauto
  have hpMin' : swapXYPt p ∈ quadMinimalSet (swapQuad qd) (S.filter (B.quadrant (swapQuad qd)))
    := by
    refine (mem_quadMinimalSet_iff _ _ _).mpr ⟨Finset.mem_filter.mpr ⟨hpS, (hq_iff p).mp hpQ⟩, ?_⟩
    intro r hr hdom
    have hrS := (Finset.mem_filter.mp hr).1
    have hrQ := (Finset.mem_filter.mp hr).2
    have hrSw : swapXYPt r ∈ swapXYSet S := mem_swapXYSet.mpr (by simpa [swapXYPt_inv] using hrS)
    have hrQ' : (swapXYBox B).quadrant qd (swapXYPt r) :=
      (hq_iff (swapXYPt r)).mpr (by simpa [swapXYPt_inv] using hrQ)
    have hdom' : qd.dominates p (swapXYPt r) :=
      (hdom_iff p (swapXYPt r)).mpr (by simpa [swapXYPt_inv] using hdom)
    exact hpIn.2 (swapXYPt r) (Finset.mem_filter.mpr ⟨hrSw, hrQ'⟩) hdom'
  exact h.2 (swapQuad qd) (swapXYPt p) hpMin'

/-! ### Lemma `lemma:safe` (main.tex:259-264) -/

/-- **Lemma `lemma:safe`** (`main.tex:259-264`): If `p ∈ S` lies in a safe box `B` for `S`,
then `p` does not participate in `S`. -/
theorem lemma_safe {S : Finset ColoredPoint} (hgp : IsGeneralPosition S)
    {p : ColoredPoint} (hp : p ∈ S) {B : Box} (hpB : B.mem p) (hsafe : IsSafe S B) :
    ¬ParticipatesIn S p := by
  classical
  have hcSafe : IsColorSafe S p.color B := by
    rcases hsafe with hred | hblue
    · rw [hred.1 p hp (B.mem_implies_cross hpB)]; exact hred
    · rw [hblue.1 p hp (B.mem_implies_cross hpB)]; exact hblue
  rintro ⟨_, q, hqS, hqcol, hvis⟩
  rcases B.cross_or_quadrant q with hqcross | ⟨qd, hqqd⟩
  · exact hqcol (hcSafe.1 q hqS hqcross)
  · let T := S.filter (B.quadrant qd)
    have hgpT : IsGeneralPosition T := fun a ha b hb hab ↦
      hgp a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    obtain ⟨m, hmMin, hmq⟩ := exists_quadMinimal_le hgpT qd (Finset.mem_filter.mpr ⟨hqS, hqqd⟩)
    have hmCol : m.color = p.color := hcSafe.2 qd m hmMin
    have hmS : m ∈ S := (Finset.mem_filter.mp ((mem_quadMinimalSet_iff qd T m).mp hmMin).1).1
    have hmqd : B.quadrant qd m :=
      (Finset.mem_filter.mp ((mem_quadMinimalSet_iff qd T m).mp hmMin).1).2
    have hmnq : m ≠ q := fun h ↦ hqcol (h ▸ hmCol)
    have hdom : qd.dominates q m := hmq.resolve_left hmnq
    have hqneq := hgp q hqS m hmS hmnq.symm
    refine hvis.2.2.2 m hmS ?_
    rcases hpB with ⟨hpx1, hpx2, hpy1, hpy2⟩
    rcases hdom with ⟨_, hdx, hdy⟩
    cases qd <;> simp only [Box.quadrant_ne_iff, Box.quadrant_nw_iff, Box.quadrant_se_iff,
      Box.quadrant_sw_iff, Quad.xSign_ne, Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw,
      Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw] at hqqd hmqd hdx hdy
    · have hmx : m.x < q.x := lt_of_le_of_ne (by linarith) hqneq.1.symm
      have hmy : m.y < q.y := lt_of_le_of_ne (by linarith) hqneq.2.symm
      exact ⟨by rw [min_eq_left (by linarith)]; linarith,
        by rw [max_eq_right (by linarith)]; linarith,
        by rw [min_eq_left (by linarith)]; linarith,
        by rw [max_eq_right (by linarith)]; linarith⟩
    · have hmx : q.x < m.x := lt_of_le_of_ne (by linarith) hqneq.1
      have hmy : m.y < q.y := lt_of_le_of_ne (by linarith) hqneq.2.symm
      exact ⟨by rw [min_eq_right (by linarith)]; linarith,
        by rw [max_eq_left (by linarith)]; linarith,
        by rw [min_eq_left (by linarith)]; linarith,
        by rw [max_eq_right (by linarith)]; linarith⟩
    · have hmx : m.x < q.x := lt_of_le_of_ne (by linarith) hqneq.1.symm
      have hmy : q.y < m.y := lt_of_le_of_ne (by linarith) hqneq.2
      exact ⟨by rw [min_eq_left (by linarith)]; linarith,
        by rw [max_eq_right (by linarith)]; linarith,
        by rw [min_eq_right (by linarith)]; linarith,
        by rw [max_eq_left (by linarith)]; linarith⟩
    · have hmx : q.x < m.x := lt_of_le_of_ne (by linarith) hqneq.1
      have hmy : q.y < m.y := lt_of_le_of_ne (by linarith) hqneq.2
      exact ⟨by rw [min_eq_right (by linarith)]; linarith,
        by rw [max_eq_left (by linarith)]; linarith,
        by rw [min_eq_right (by linarith)]; linarith,
        by rw [max_eq_left (by linarith)]; linarith⟩

/-! ### Lemma `lemma:force` (main.tex:266-271) -/

/-- **Lemma `lemma:force`** (`main.tex:266-271`): If `B` is a non-degenerate axis-aligned box
with no points of `S` on its quadrant boundaries and `B` is not safe for `S`, then any point
`p ∈ S` can be moved to a new position `p'` inside the interior of `B` (preserving cardinality
and general position) such that `p'` participates in the resulting point set `S'`. -/
theorem lemma_force {S : Finset ColoredPoint} (hgp : IsGeneralPosition S)
    {p : ColoredPoint} (hp : p ∈ S) {B : Box} (hBnd : B.IsNonDegenerate)
    (hBbd : B.NoBoundaryPoints S) (hnotSafe : ¬IsSafe S B) :
    ∃ (p' : ColoredPoint) (S' : Finset ColoredPoint),
      p'.color = p.color ∧ B.memInterior p' ∧ S'.card = S.card ∧
      (∀ r, r ∈ S' ↔ r = p' ∨ (r ∈ S ∧ r ≠ p)) ∧
      IsGeneralPosition S' ∧ ParticipatesIn S' p' := by
  classical
  have hnotColSafe : ¬IsColorSafe S p.color B := by
    intro h
    cases hc : p.color
    · rw [hc] at h; exact hnotSafe (Or.inl h)
    · rw [hc] at h; exact hnotSafe (Or.inr h)
  let xs : Finset ℝ := S.image ColoredPoint.x
  let ys : Finset ℝ := S.image ColoredPoint.y
  have mkWitness : ∀ (x' y' : ℝ) (q : ColoredPoint),
      B.xMin < x' → x' < B.xMax → B.yMin < y' → y' < B.yMax →
      x' ∉ xs → y' ∉ ys → q ∈ S → q.color ≠ p.color →
      (∀ r ∈ S, r ≠ p → ¬OpenSpanBox ⟨x', y', p.color⟩ q r) →
      ∃ (p' : ColoredPoint) (S' : Finset ColoredPoint),
        p'.color = p.color ∧ B.memInterior p' ∧ S'.card = S.card ∧
        (∀ r, r ∈ S' ↔ r = p' ∨ (r ∈ S ∧ r ≠ p)) ∧
        IsGeneralPosition S' ∧ ParticipatesIn S' p' := by
    intro x' y' q hx1 hx2 hy1 hy2 hxF hyF hqS hqcol hno
    let p' : ColoredPoint := ⟨x', y', p.color⟩
    let S' : Finset ColoredPoint := insert p' (S.erase p)
    have hp'_notS : p' ∉ S := fun h ↦ hxF (Finset.mem_image_of_mem _ h)
    have hp'_notE : p' ∉ S.erase p := fun h ↦ hp'_notS (Finset.mem_of_mem_erase h)
    have hcard : S'.card = S.card := by
      rw [Finset.card_insert_of_notMem hp'_notE, Finset.card_erase_of_mem hp]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, hp⟩)
    have hq_ne_p : q ≠ p := fun h ↦ hqcol (congrArg ColoredPoint.color h)
    have hqS' : q ∈ S' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hq_ne_p, hqS⟩)
    have hmem : ∀ r, r ∈ S' ↔ r = p' ∨ (r ∈ S ∧ r ≠ p) := by
      intro r; simp [S', Finset.mem_insert, Finset.mem_erase, and_comm]
    have hgp' : IsGeneralPosition S' := by
      intro a ha b hb hab
      rcases (hmem a).mp ha with rfl | ⟨haS, _⟩ <;>
        rcases (hmem b).mp hb with rfl | ⟨hbS, _⟩
      · exact (hab rfl).elim
      · exact ⟨fun h ↦ hxF (by change x' = b.x at h; rw [h]; exact Finset.mem_image_of_mem _ hbS),
          fun h ↦ hyF (by change y' = b.y at h; rw [h]; exact Finset.mem_image_of_mem _ hbS)⟩
      · exact ⟨fun h ↦ hxF (by change a.x = x' at h; rw [← h]; exact Finset.mem_image_of_mem _ haS),
          fun h ↦ hyF (by change a.y = y' at h; rw [← h]; exact Finset.mem_image_of_mem _ haS)⟩
      · exact hgp a haS b hbS hab
    have hvis : VisibleIn S' p' q := by
      refine ⟨Finset.mem_insert_self _ _, hqS', fun h ↦ hp'_notS (h ▸ hqS), ?_⟩
      intro r hrS' hrbox
      rcases (hmem r).mp hrS' with rfl | ⟨hrS, hrp⟩
      · rcases le_total p'.x q.x with h | h
        · linarith [min_eq_left h, hrbox.1]
        · linarith [max_eq_left h, hrbox.2.1]
      · exact hno r hrS hrp hrbox
    exact ⟨p', S', rfl, ⟨hx1, hx2, hy1, hy2⟩, hcard, hmem, hgp',
      ⟨Finset.mem_insert_self _ _, q, hqS', hqcol, hvis⟩⟩
  by_cases hcross : IsColorCrossSafe S p.color B
  · have hnotQ : ¬∀ qd : Quad, IsColorQuadSafe S p.color qd B :=
      fun h ↦ hnotColSafe ⟨hcross, h⟩
    push Not at hnotQ
    rcases hnotQ with ⟨qd, hqbad⟩
    rw [isColorQuadSafe_iff] at hqbad; push Not at hqbad
    rcases hqbad with ⟨q, hqMin, hqcol⟩
    have hqIn := (mem_quadMinimalSet_iff qd _ q).mp hqMin
    have hqS : q ∈ S := (Finset.mem_filter.mp hqIn.1).1
    have hqqd : B.quadrant qd q := (Finset.mem_filter.mp hqIn.1).2
    obtain ⟨εxMin, hεxMin, hgxMin⟩ := exists_pos_gap xs B.xMin
    obtain ⟨εxMax, hεxMax, hgxMax⟩ := exists_pos_gap xs B.xMax
    obtain ⟨εyMin, hεyMin, hgyMin⟩ := exists_pos_gap ys B.yMin
    obtain ⟨εyMax, hεyMax, hgyMax⟩ := exists_pos_gap ys B.yMax
    cases qd
    · obtain ⟨x', hx'1, hx'2, hx'F⟩ :=
        exists_mem_Ioo_notMem xs (max_lt hBnd.1 (sub_lt_self B.xMax hεxMax))
      obtain ⟨y', hy'1, hy'2, hy'F⟩ :=
        exists_mem_Ioo_notMem ys (max_lt hBnd.2 (sub_lt_self B.yMax hεyMax))
      refine mkWitness x' y' q (lt_of_le_of_lt (le_max_left _ _) hx'1) hx'2
        (lt_of_le_of_lt (le_max_left _ _) hy'1) hy'2 hx'F hy'F hqS hqcol ?_
      intro r hrS _ hrbox
      rcases hrbox with ⟨hrx1, hrx2, hry1, hry2⟩
      have hqB : B.xMax < q.x ∧ B.yMax < q.y := hqqd
      have hrx1' : x' < r.x := by dsimp only at hrx1; rwa [min_eq_left (by linarith)] at hrx1
      have hrx2' : r.x < q.x := by dsimp only at hrx2; rwa [max_eq_right (by linarith)] at hrx2
      have hry1' : y' < r.y := by dsimp only at hry1; rwa [min_eq_left (by linarith)] at hry1
      have hry2' : r.y < q.y := by dsimp only at hry2; rwa [max_eq_right (by linarith)] at hry2
      have hrbd := hBbd r hrS
      have hrx_gt : B.xMax < r.x := by
        by_contra hle
        have hgap := hgxMax r.x (Finset.mem_image_of_mem _ hrS) hrbd.2.1
        rw [abs_of_neg (by linarith [lt_of_le_of_ne (not_lt.mp hle) hrbd.2.1])] at hgap
        linarith [lt_of_le_of_lt (le_max_right B.xMin (B.xMax - εxMax)) hx'1]
      have hry_gt : B.yMax < r.y := by
        by_contra hle
        have hgap := hgyMax r.y (Finset.mem_image_of_mem _ hrS) hrbd.2.2.2
        rw [abs_of_neg (by linarith [lt_of_le_of_ne (not_lt.mp hle) hrbd.2.2.2])] at hgap
        linarith [lt_of_le_of_lt (le_max_right B.yMin (B.yMax - εyMax)) hy'1]
      exact hqIn.2 r (Finset.mem_filter.mpr ⟨hrS, hrx_gt, hry_gt⟩)
        ⟨fun h ↦ by subst h; linarith,
          by simp only [Quad.xSign_ne, one_mul]
            ; linarith,
          by simp only [Quad.ySign_ne, one_mul]
            ; linarith⟩
    · obtain ⟨x', hx'1, hx'2, hx'F⟩ :=
        exists_mem_Ioo_notMem xs (lt_min hBnd.1 (lt_add_of_pos_right B.xMin hεxMin))
      obtain ⟨y', hy'1, hy'2, hy'F⟩ :=
        exists_mem_Ioo_notMem ys (max_lt hBnd.2 (sub_lt_self B.yMax hεyMax))
      refine mkWitness x' y' q hx'1 (lt_of_lt_of_le hx'2 (min_le_left _ _))
        (lt_of_le_of_lt (le_max_left _ _) hy'1) hy'2 hx'F hy'F hqS hqcol ?_
      intro r hrS _ hrbox
      rcases hrbox with ⟨hrx1, hrx2, hry1, hry2⟩
      have hqB : q.x < B.xMin ∧ B.yMax < q.y := hqqd
      have hrx1' : q.x < r.x := by dsimp only at hrx1; rwa [min_eq_right (by linarith)] at hrx1
      have hrx2' : r.x < x' := by dsimp only at hrx2; rwa [max_eq_left (by linarith)] at hrx2
      have hry1' : y' < r.y := by dsimp only at hry1; rwa [min_eq_left (by linarith)] at hry1
      have hry2' : r.y < q.y := by dsimp only at hry2; rwa [max_eq_right (by linarith)] at hry2
      have hrbd := hBbd r hrS
      have hrx_lt : r.x < B.xMin := by
        by_contra hge
        have hgap := hgxMin r.x (Finset.mem_image_of_mem _ hrS) hrbd.1
        rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.mp hge) hrbd.1.symm])] at hgap
        linarith [lt_of_lt_of_le hx'2 (min_le_right B.xMax (B.xMin + εxMin))]
      have hry_gt : B.yMax < r.y := by
        by_contra hle
        have hgap := hgyMax r.y (Finset.mem_image_of_mem _ hrS) hrbd.2.2.2
        rw [abs_of_neg (by linarith [lt_of_le_of_ne (not_lt.mp hle) hrbd.2.2.2])] at hgap
        linarith [lt_of_le_of_lt (le_max_right B.yMin (B.yMax - εyMax)) hy'1]
      exact hqIn.2 r (Finset.mem_filter.mpr ⟨hrS, hrx_lt, hry_gt⟩)
        ⟨fun h ↦ by subst h; linarith,
          by simp only [Quad.xSign_nw, neg_mul, one_mul]; linarith,
          by simp only [Quad.ySign_nw, one_mul]
            ; linarith⟩
    · obtain ⟨x', hx'1, hx'2, hx'F⟩ :=
        exists_mem_Ioo_notMem xs (max_lt hBnd.1 (sub_lt_self B.xMax hεxMax))
      obtain ⟨y', hy'1, hy'2, hy'F⟩ :=
        exists_mem_Ioo_notMem ys (lt_min hBnd.2 (lt_add_of_pos_right B.yMin hεyMin))
      refine mkWitness x' y' q (lt_of_le_of_lt (le_max_left _ _) hx'1) hx'2
        hy'1 (lt_of_lt_of_le hy'2 (min_le_left _ _)) hx'F hy'F hqS hqcol ?_
      intro r hrS _ hrbox
      rcases hrbox with ⟨hrx1, hrx2, hry1, hry2⟩
      have hqB : B.xMax < q.x ∧ q.y < B.yMin := hqqd
      have hrx1' : x' < r.x := by dsimp only at hrx1; rwa [min_eq_left (by linarith)] at hrx1
      have hrx2' : r.x < q.x := by dsimp only at hrx2; rwa [max_eq_right (by linarith)] at hrx2
      have hry1' : q.y < r.y := by dsimp only at hry1; rwa [min_eq_right (by linarith)] at hry1
      have hry2' : r.y < y' := by dsimp only at hry2; rwa [max_eq_left (by linarith)] at hry2
      have hrbd := hBbd r hrS
      have hrx_gt : B.xMax < r.x := by
        by_contra hle
        have hgap := hgxMax r.x (Finset.mem_image_of_mem _ hrS) hrbd.2.1
        rw [abs_of_neg (by linarith [lt_of_le_of_ne (not_lt.mp hle) hrbd.2.1])] at hgap
        linarith [lt_of_le_of_lt (le_max_right B.xMin (B.xMax - εxMax)) hx'1]
      have hry_lt : r.y < B.yMin := by
        by_contra hge
        have hgap := hgyMin r.y (Finset.mem_image_of_mem _ hrS) hrbd.2.2.1
        rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.mp hge) hrbd.2.2.1.symm])] at hgap
        linarith [lt_of_lt_of_le hy'2 (min_le_right B.yMax (B.yMin + εyMin))]
      exact hqIn.2 r (Finset.mem_filter.mpr ⟨hrS, hrx_gt, hry_lt⟩)
        ⟨fun h ↦ by subst h; linarith,
          by simp only [Quad.xSign_se, one_mul]
            ; linarith,
          by simp only [Quad.ySign_se, neg_mul, one_mul]; linarith⟩
    · obtain ⟨x', hx'1, hx'2, hx'F⟩ :=
        exists_mem_Ioo_notMem xs (lt_min hBnd.1 (lt_add_of_pos_right B.xMin hεxMin))
      obtain ⟨y', hy'1, hy'2, hy'F⟩ :=
        exists_mem_Ioo_notMem ys (lt_min hBnd.2 (lt_add_of_pos_right B.yMin hεyMin))
      refine mkWitness x' y' q hx'1 (lt_of_lt_of_le hx'2 (min_le_left _ _))
        hy'1 (lt_of_lt_of_le hy'2 (min_le_left _ _)) hx'F hy'F hqS hqcol ?_
      intro r hrS _ hrbox
      rcases hrbox with ⟨hrx1, hrx2, hry1, hry2⟩
      have hqB : q.x < B.xMin ∧ q.y < B.yMin := hqqd
      have hrx1' : q.x < r.x := by dsimp only at hrx1; rwa [min_eq_right (by linarith)] at hrx1
      have hrx2' : r.x < x' := by dsimp only at hrx2; rwa [max_eq_left (by linarith)] at hrx2
      have hry1' : q.y < r.y := by dsimp only at hry1; rwa [min_eq_right (by linarith)] at hry1
      have hry2' : r.y < y' := by dsimp only at hry2; rwa [max_eq_left (by linarith)] at hry2
      have hrbd := hBbd r hrS
      have hrx_lt : r.x < B.xMin := by
        by_contra hge
        have hgap := hgxMin r.x (Finset.mem_image_of_mem _ hrS) hrbd.1
        rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.mp hge) hrbd.1.symm])] at hgap
        linarith [lt_of_lt_of_le hx'2 (min_le_right B.xMax (B.xMin + εxMin))]
      have hry_lt : r.y < B.yMin := by
        by_contra hge
        have hgap := hgyMin r.y (Finset.mem_image_of_mem _ hrS) hrbd.2.2.1
        rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.mp hge) hrbd.2.2.1.symm])] at hgap
        linarith [lt_of_lt_of_le hy'2 (min_le_right B.yMax (B.yMin + εyMin))]
      exact hqIn.2 r (Finset.mem_filter.mpr ⟨hrS, hrx_lt, hry_lt⟩)
        ⟨fun h ↦ by subst h; linarith,
          by simp only [Quad.xSign_sw, neg_mul, one_mul]; linarith,
          by simp only [Quad.ySign_sw, neg_mul, one_mul]; linarith⟩
  · rw [isColorCrossSafe_iff] at hcross; push Not at hcross
    rcases hcross with ⟨q, hqS, hqcross, hqcol⟩
    have hqbd := hBbd q hqS
    rcases hqcross with ⟨hqx1, hqx2⟩ | ⟨hqy1, hqy2⟩
    · have hqx1' : B.xMin < q.x := lt_of_le_of_ne hqx1 hqbd.1.symm
      have hqx2' : q.x < B.xMax := lt_of_le_of_ne hqx2 hqbd.2.1
      obtain ⟨ε, hε, hgap⟩ := exists_pos_gap xs q.x
      obtain ⟨x', hx'1, hx'2, hx'F⟩ :=
        exists_mem_Ioo_notMem xs (lt_min hqx2' (lt_add_of_pos_right q.x hε))
      obtain ⟨y', hy'1, hy'2, hy'F⟩ := exists_mem_Ioo_notMem ys hBnd.2
      refine mkWitness x' y' q (lt_trans hqx1' hx'1) (lt_of_lt_of_le hx'2 (min_le_left _ _))
        hy'1 hy'2 hx'F hy'F hqS hqcol ?_
      intro r hrS _ hrbox
      rcases hrbox with ⟨hrx1, hrx2, _, _⟩
      have hrx1' : q.x < r.x := by dsimp only at hrx1; rwa [min_eq_right hx'1.le] at hrx1
      have hrx2' : r.x < x' := by dsimp only at hrx2; rwa [max_eq_left hx'1.le] at hrx2
      have hg := hgap r.x (Finset.mem_image_of_mem _ hrS) (ne_of_gt hrx1')
      rw [abs_of_pos (by linarith)] at hg
      linarith [lt_of_lt_of_le hx'2 (min_le_right B.xMax (q.x + ε))]
    · have hqy1' : B.yMin < q.y := lt_of_le_of_ne hqy1 hqbd.2.2.1.symm
      have hqy2' : q.y < B.yMax := lt_of_le_of_ne hqy2 hqbd.2.2.2
      obtain ⟨ε, hε, hgap⟩ := exists_pos_gap ys q.y
      obtain ⟨x', hx'1, hx'2, hx'F⟩ := exists_mem_Ioo_notMem xs hBnd.1
      obtain ⟨y', hy'1, hy'2, hy'F⟩ :=
        exists_mem_Ioo_notMem ys (lt_min hqy2' (lt_add_of_pos_right q.y hε))
      refine mkWitness x' y' q hx'1 hx'2 (lt_trans hqy1' hy'1)
        (lt_of_lt_of_le hy'2 (min_le_left _ _)) hx'F hy'F hqS hqcol ?_
      intro r hrS _ hrbox
      rcases hrbox with ⟨_, _, hry1, hry2⟩
      have hry1' : q.y < r.y := by dsimp only at hry1; rwa [min_eq_right hy'1.le] at hry1
      have hry2' : r.y < y' := by dsimp only at hry2; rwa [max_eq_left hy'1.le] at hry2
      have hg := hgap r.y (Finset.mem_image_of_mem _ hrS) (ne_of_gt hry1')
      rw [abs_of_pos (by linarith)] at hg
      linarith [lt_of_lt_of_le hy'2 (min_le_right B.yMax (q.y + ε))]

/-! ### Lemma `lemma:shield` (main.tex:273-278) -/

/-- **Lemma `lemma:shield`** (`main.tex:273-278`): Given five distinct same-colored points
`p : Fin 5 → ColoredPoint` in `S` and any non-degenerate box `B`, we can move these five points
to positions `q : Fin 5 → ColoredPoint` inside the interior of `B` (preserving cardinality,
colors, and general position) so that `q 0` does not participate in the modified set `S'`. -/
theorem lemma_shield {S : Finset ColoredPoint} (hgp : IsGeneralPosition S)
    {c : Color} {p : Fin 5 → ColoredPoint}
    (hpS : ∀ k, p k ∈ S) (hpCol : ∀ k, (p k).color = c) (hpInj : Function.Injective p)
    {B : Box} (hBnd : B.IsNonDegenerate) :
    ∃ (q : Fin 5 → ColoredPoint) (S' : Finset ColoredPoint),
      (∀ k, (q k).color = (p k).color) ∧
      (∀ k, B.memInterior (q k)) ∧
      Function.Injective q ∧ S'.card = S.card ∧
      (∀ r, r ∈ S' ↔ (∃ k, r = q k) ∨ (r ∈ S ∧ ∀ k, r ≠ p k)) ∧
      IsGeneralPosition S' ∧
      ¬ParticipatesIn S' (q 0) := by
  classical
  let rest : Finset ColoredPoint := S.filter (fun r ↦ ∀ k : Fin 5, r ≠ p k)
  let xs : Finset ℝ := rest.image ColoredPoint.x
  let ys : Finset ℝ := rest.image ColoredPoint.y
  obtain ⟨x0, hx01, hx02, hx0F⟩ := exists_mem_Ioo_notMem xs hBnd.1
  obtain ⟨y0, hy01, hy02, hy0F⟩ := exists_mem_Ioo_notMem ys hBnd.2
  obtain ⟨εx, hεx, hgx⟩ := exists_pos_gap xs x0
  obtain ⟨εy, hεy, hgy⟩ := exists_pos_gap ys y0
  let δ : ℝ := min (min (min (x0 - B.xMin) (B.xMax - x0)) (min (y0 - B.yMin) (B.yMax - y0)))
    (min εx εy)
  have hδpos : 0 < δ := by
    simp only [δ, lt_min_iff]
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hεx, hεy⟩
  have hδ_x1 : δ ≤ x0 - B.xMin :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_x2 : δ ≤ B.xMax - x0 :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ_y1 : δ ≤ y0 - B.yMin :=
    le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_y2 : δ ≤ B.yMax - y0 :=
    le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ_ex : δ ≤ εx := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_ey : δ ≤ εy := le_trans (min_le_right _ _) (min_le_right _ _)
  let dx : Fin 5 → ℝ
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => δ / 4
    | ⟨2, _⟩ => -(δ / 3)
    | ⟨3, _⟩ => δ / 2
    | ⟨4, _⟩ => -(δ / 5)
  let dy : Fin 5 → ℝ
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => δ / 4
    | ⟨2, _⟩ => δ / 2
    | ⟨3, _⟩ => -(δ / 3)
    | ⟨4, _⟩ => -(δ / 5)
  let q : Fin 5 → ColoredPoint := fun k ↦ ⟨x0 + dx k, y0 + dy k, c⟩
  let S' : Finset ColoredPoint := rest ∪ Finset.univ.image q
  have hdx_bound : ∀ k, |dx k| < δ := by
    intro k
    fin_cases k <;> simp only [dx, abs_neg, abs_zero] <;>
      first | exact hδpos | (rw [abs_of_pos (by positivity)]; linarith)
  have hdy_bound : ∀ k, |dy k| < δ := by
    intro k
    fin_cases k <;> simp only [dy, abs_neg, abs_zero] <;>
      first | exact hδpos | (rw [abs_of_pos (by positivity)]; linarith)
  have hdx_inj : Function.Injective dx := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [dx] at h ⊢ <;> linarith
  have hdy_inj : Function.Injective dy := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [dy] at h ⊢ <;> linarith
  have hqInj : Function.Injective q := fun a b h ↦
    hdx_inj (add_left_cancel (congrArg ColoredPoint.x h))
  have hqInB : ∀ k, B.memInterior (q k) := by
    intro k
    have hbx := abs_lt.mp (hdx_bound k)
    have hby := abs_lt.mp (hdy_bound k)
    exact ⟨by dsimp [q]; linarith, by dsimp [q]; linarith,
      by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hq_rest_disj : ∀ k, ∀ r ∈ rest, (q k).x ≠ r.x ∧ (q k).y ≠ r.y := by
    intro k r hr
    have hrxne : r.x ≠ x0 := fun h ↦ hx0F (h ▸ Finset.mem_image_of_mem _ hr)
    have hryne : r.y ≠ y0 := fun h ↦ hy0F (h ▸ Finset.mem_image_of_mem _ hr)
    have hgx' := le_trans hδ_ex (hgx r.x (Finset.mem_image_of_mem _ hr) hrxne)
    have hgy' := le_trans hδ_ey (hgy r.y (Finset.mem_image_of_mem _ hr) hryne)
    have hbx := hdx_bound k
    have hby := hdy_bound k
    constructor
    · intro heq; dsimp [q] at heq
      have : |r.x - x0| = |dx k| := by rw [← heq, add_sub_cancel_left]
      linarith
    · intro heq; dsimp [q] at heq
      have : |r.y - y0| = |dy k| := by rw [← heq, add_sub_cancel_left]
      linarith
  have hdisj_q : Disjoint rest (Finset.univ.image q) := by
    rw [Finset.disjoint_left]
    intro r hrR hrQ
    rcases Finset.mem_image.mp hrQ with ⟨k, _, rfl⟩
    exact (hq_rest_disj k (q k) hrR).1 rfl
  have hdisj_p : Disjoint rest (Finset.univ.image p) := by
    rw [Finset.disjoint_left]
    intro r hrR hrP
    rcases Finset.mem_image.mp hrP with ⟨k, _, rfl⟩
    exact (Finset.mem_filter.mp hrR).2 k rfl
  have hunion_p : rest ∪ Finset.univ.image p = S := by
    ext r
    simp only [rest, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨hrS, _⟩ | ⟨k, rfl⟩)
      · exact hrS
      · exact hpS k
    · intro hrS
      by_cases h : ∃ k, p k = r
      · exact Or.inr h
      · push Not at h
        exact Or.inl ⟨hrS, fun k ↦ Ne.symm (h k)⟩
  have hcard : S'.card = S.card := by
    rw [Finset.card_union_of_disjoint hdisj_q, Finset.card_image_of_injective _ hqInj,
      ← hunion_p, Finset.card_union_of_disjoint hdisj_p, Finset.card_image_of_injective _ hpInj]
  have hmem : ∀ r, r ∈ S' ↔ (∃ k, r = q k) ∨ (r ∈ S ∧ ∀ k, r ≠ p k) := by
    intro r
    simp only [S', rest, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, eq_comm, or_comm]
  have hgp' : IsGeneralPosition S' := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with haR | haQ <;>
      rcases Finset.mem_union.mp hb with hbR | hbQ
    · exact hgp a (Finset.mem_filter.mp haR).1 b (Finset.mem_filter.mp hbR).1 hab
    · rcases Finset.mem_image.mp hbQ with ⟨k, _, rfl⟩
      have hd := hq_rest_disj k a haR
      exact ⟨hd.1.symm, hd.2.symm⟩
    · rcases Finset.mem_image.mp haQ with ⟨k, _, rfl⟩
      exact hq_rest_disj k b hbR
    · rcases Finset.mem_image.mp haQ with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp hbQ with ⟨k2, _, rfl⟩
      have hk : k1 ≠ k2 := fun h ↦ hab (congrArg q h)
      exact ⟨fun h ↦ hk (hdx_inj (add_left_cancel h)),
        fun h ↦ hk (hdy_inj (add_left_cancel h))⟩
  refine ⟨q, S', fun k ↦ (hpCol k).symm, hqInB, hqInj, hcard, hmem, hgp', ?_⟩
  rintro ⟨_, r, hrS', hrcol, hvis⟩
  have hr_rest : r ∈ rest := by
    rcases Finset.mem_union.mp hrS' with hrR | hrQ
    · exact hrR
    · rcases Finset.mem_image.mp hrQ with ⟨k, _, rfl⟩
      exact (hrcol rfl).elim
  have hrxne : r.x ≠ x0 := fun h ↦ hx0F (h ▸ Finset.mem_image_of_mem _ hr_rest)
  have hryne : r.y ≠ y0 := fun h ↦ hy0F (h ▸ Finset.mem_image_of_mem _ hr_rest)
  have hgx' := le_trans hδ_ex (hgx r.x (Finset.mem_image_of_mem _ hr_rest) hrxne)
  have hgy' := le_trans hδ_ey (hgy r.y (Finset.mem_image_of_mem _ hr_rest) hryne)
  have hq0_x : (q 0).x = x0 := by simp [q, dx]
  have hq0_y : (q 0).y = y0 := by simp [q, dy]
  have hq_mem : ∀ k : Fin 5, q k ∈ S' := fun k ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ k))
  rcases lt_or_gt_of_ne hrxne with hxl | hxr <;> rcases lt_or_gt_of_ne hryne with hyl | hyr
  · rw [abs_of_neg (by linarith)] at hgx' hgy'
    refine hvis.2.2.2 (q 4) (hq_mem 4) ⟨?_, ?_, ?_, ?_⟩ <;> simp only [q, dx, dy]
    · rw [min_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
    · rw [min_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  · rw [abs_of_neg (by linarith)] at hgx'; rw [abs_of_pos (by linarith)] at hgy'
    refine hvis.2.2.2 (q 2) (hq_mem 2) ⟨?_, ?_, ?_, ?_⟩ <;> simp only [q, dx, dy]
    · rw [min_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
    · rw [min_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)] at hgx'; rw [abs_of_neg (by linarith)] at hgy'
    refine hvis.2.2.2 (q 3) (hq_mem 3) ⟨?_, ?_, ?_, ?_⟩ <;> simp only [q, dx, dy]
    · rw [min_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
    · rw [min_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)] at hgx' hgy'
    refine hvis.2.2.2 (q 1) (hq_mem 1) ⟨?_, ?_, ?_, ?_⟩ <;> simp only [q, dx, dy]
    · rw [min_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
    · rw [min_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith

/-! ### Observation `obs:subbox` (main.tex:368-370) -/

/-- Sub-box preserves `c`-safety for a specific color `c`. -/
theorem isColorSafe_of_subbox {S : Finset ColoredPoint} {c : Color} {B₁ B₂ : Box}
    (hsub : B₁.Subbox B₂) (h2 : IsColorSafe S c B₂) : IsColorSafe S c B₁ := by
  classical
  have hcross1 : IsColorCrossSafe S c B₁ := by
    intro p hp hcp
    refine h2.1 p hp ?_
    rcases hcp with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
    · exact Or.inl ⟨le_trans hsub.1 hx1, le_trans hx2 hsub.2.1⟩
    · exact Or.inr ⟨le_trans hsub.2.2.1 hy1, le_trans hy2 hsub.2.2.2⟩
  refine ⟨hcross1, fun qd p hpMin ↦ ?_⟩
  have hpIn := (mem_quadMinimalSet_iff qd _ p).mp hpMin
  have hpS : p ∈ S := (Finset.mem_filter.mp hpIn.1).1
  have hpQ1 : B₁.quadrant qd p := (Finset.mem_filter.mp hpIn.1).2
  by_cases hpQ2 : B₂.quadrant qd p
  · refine h2.2 qd p ((mem_quadMinimalSet_iff qd _ p).mpr ⟨Finset.mem_filter.mpr ⟨hpS, hpQ2⟩, ?_⟩)
    intro r hr
    have hrS : r ∈ S := (Finset.mem_filter.mp hr).1
    have hrQ2 : B₂.quadrant qd r := (Finset.mem_filter.mp hr).2
    have hrQ1 : B₁.quadrant qd r := by
      cases qd <;> simp only [Box.quadrant_ne_iff, Box.quadrant_nw_iff, Box.quadrant_se_iff,
        Box.quadrant_sw_iff] at hrQ2 ⊢
      · exact ⟨lt_of_le_of_lt hsub.2.1 hrQ2.1, lt_of_le_of_lt hsub.2.2.2 hrQ2.2⟩
      · exact ⟨lt_of_lt_of_le hrQ2.1 hsub.1, lt_of_le_of_lt hsub.2.2.2 hrQ2.2⟩
      · exact ⟨lt_of_le_of_lt hsub.2.1 hrQ2.1, lt_of_lt_of_le hrQ2.2 hsub.2.2.1⟩
      · exact ⟨lt_of_lt_of_le hrQ2.1 hsub.1, lt_of_lt_of_le hrQ2.2 hsub.2.2.1⟩
    exact hpIn.2 r (Finset.mem_filter.mpr ⟨hrS, hrQ1⟩)
  · refine h2.1 p hpS ?_
    cases qd <;> simp only [Box.quadrant_ne_iff, Box.quadrant_nw_iff, Box.quadrant_se_iff,
      Box.quadrant_sw_iff] at hpQ1 hpQ2
    · by_cases hx : p.x ≤ B₂.xMax
      · exact Or.inl ⟨by linarith [hsub.1, B₁.xMin_le_xMax, hpQ1.1], hx⟩
      · exact Or.inr ⟨by linarith [hsub.2.2.1, B₁.yMin_le_yMax, hpQ1.2],
          le_of_not_gt fun hy ↦ hpQ2 ⟨lt_of_not_ge hx, hy⟩⟩
    · by_cases hx : B₂.xMin ≤ p.x
      · exact Or.inl ⟨hx, by linarith [hsub.2.1, B₁.xMin_le_xMax, hpQ1.1]⟩
      · exact Or.inr ⟨by linarith [hsub.2.2.1, B₁.yMin_le_yMax, hpQ1.2],
          le_of_not_gt fun hy ↦ hpQ2 ⟨lt_of_not_ge hx, hy⟩⟩
    · by_cases hx : p.x ≤ B₂.xMax
      · exact Or.inl ⟨by linarith [hsub.1, B₁.xMin_le_xMax, hpQ1.1], hx⟩
      · exact Or.inr ⟨le_of_not_gt fun hy ↦ hpQ2 ⟨lt_of_not_ge hx, hy⟩,
          by linarith [hsub.2.2.2, B₁.yMin_le_yMax, hpQ1.2]⟩
    · by_cases hx : B₂.xMin ≤ p.x
      · exact Or.inl ⟨hx, by linarith [hsub.2.1, B₁.xMin_le_xMax, hpQ1.1]⟩
      · exact Or.inr ⟨le_of_not_gt fun hy ↦ hpQ2 ⟨lt_of_not_ge hx, hy⟩,
          by linarith [hsub.2.2.2, B₁.yMin_le_yMax, hpQ1.2]⟩

/-- **Observation `obs:subbox`** (`main.tex:368-370`): If `B₂` is safe for `S`, then any
sub-box `B₁ ⊆ B₂` is safe for `S`. -/
theorem obs_subbox {S : Finset ColoredPoint} {B₁ B₂ : Box}
    (hsub : B₁.Subbox B₂) (hsafe : IsSafe S B₂) : IsSafe S B₁ := by
  rcases hsafe with hred | hblue
  · exact Or.inl (isColorSafe_of_subbox hsub hred)
  · exact Or.inr (isColorSafe_of_subbox hsub hblue)

/-! ### Observations `obs:line-through-point` and `obs:domination-in-safe-box` -/

/-- **Observation `obs:line-through-point`** (`main.tex:475-478`): A vertical or horizontal line
passing through a point of color `c` in `S` cannot intersect any `c.flip`-cross-safe box `B`. -/
theorem obs_line_through_point {S : Finset ColoredPoint} {c : Color} {p : ColoredPoint}
    (hp : p ∈ S) (hpCol : p.color = c) {B : Box} (hB : IsColorCrossSafe S c.flip B) :
    ¬(B.xMin ≤ p.x ∧ p.x ≤ B.xMax) ∧ ¬(B.yMin ≤ p.y ∧ p.y ≤ B.yMax) :=
  ⟨fun hx ↦ Color.flip_ne_self c ((hB p hp (Or.inl hx)).symm.trans hpCol),
    fun hy ↦ Color.flip_ne_self c ((hB p hp (Or.inr hy)).symm.trans hpCol)⟩

/-- **Observation `obs:domination-in-safe-box`** (`main.tex:480-482`): If `B` is
`c`-cross-safe for `S`, then all points of `S` in `B` dominate (resp. are dominated by) the
exact same subset of `c.flip`-colored points in `S`. -/
theorem obs_domination_in_safe_box {S : Finset ColoredPoint} {c : Color} {B : Box}
    (hB : IsColorCrossSafe S c B) {p₁ p₂ q : ColoredPoint}
    (hp₁ : B.mem p₁) (hp₂ : B.mem p₂) (hqS : q ∈ S) (hqCol : q.color = c.flip) :
    (Dominates p₁ q ↔ Dominates p₂ q) ∧ (Dominates q p₁ ↔ Dominates q p₂) := by
  have hnotC : ¬B.cross q := fun hc ↦ Color.flip_ne_self c (hqCol.symm.trans (hB q hqS hc))
  have hqx : q.x < B.xMin ∨ B.xMax < q.x := by
    rcases lt_or_ge q.x B.xMin with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (lt_of_not_ge fun h2 ↦ hnotC (Or.inl ⟨h1, h2⟩))
  have hqy : q.y < B.yMin ∨ B.yMax < q.y := by
    rcases lt_or_ge q.y B.yMin with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (lt_of_not_ge fun h2 ↦ hnotC (Or.inr ⟨h1, h2⟩))
  have hne1 : p₁ ≠ q := fun h ↦ hnotC (h ▸ B.mem_implies_cross hp₁)
  have hne2 : p₂ ≠ q := fun h ↦ hnotC (h ▸ B.mem_implies_cross hp₂)
  constructor
  · constructor <;> rintro ⟨_, hx, hy⟩
    · exact ⟨hne2, by rcases hqx with h | h <;> linarith [hp₁.1, hp₁.2.1, hp₂.1, hp₂.2.1],
        by rcases hqy with h | h <;> linarith [hp₁.2.2.1, hp₁.2.2.2, hp₂.2.2.1, hp₂.2.2.2]⟩
    · exact ⟨hne1, by rcases hqx with h | h <;> linarith [hp₁.1, hp₁.2.1, hp₂.1, hp₂.2.1],
        by rcases hqy with h | h <;> linarith [hp₁.2.2.1, hp₁.2.2.2, hp₂.2.2.1, hp₂.2.2.2]⟩
  · constructor <;> rintro ⟨_, hx, hy⟩
    · exact ⟨hne2.symm, by rcases hqx with h | h <;> linarith [hp₁.1, hp₁.2.1, hp₂.1, hp₂.2.1],
        by rcases hqy with h | h <;> linarith [hp₁.2.2.1, hp₁.2.2.2, hp₂.2.2.1, hp₂.2.2.2]⟩
    · exact ⟨hne1.symm, by rcases hqx with h | h <;> linarith [hp₁.1, hp₁.2.1, hp₂.1, hp₂.2.1],
        by rcases hqy with h | h <;> linarith [hp₁.2.2.1, hp₁.2.2.2, hp₂.2.2.1, hp₂.2.2.2]⟩

@[simp] theorem swapXYPt_x (p : ColoredPoint) : (swapXYPt p).x = p.y := rfl
@[simp] theorem swapXYPt_y (p : ColoredPoint) : (swapXYPt p).y = p.x := rfl
@[simp] theorem swapXYPt_color (p : ColoredPoint) : (swapXYPt p).color = p.color := rfl
@[simp] theorem swapXYBox_xMin (B : Box) : (swapXYBox B).xMin = B.yMin := rfl
@[simp] theorem swapXYBox_xMax (B : Box) : (swapXYBox B).xMax = B.yMax := rfl
@[simp] theorem swapXYBox_yMin (B : Box) : (swapXYBox B).yMin = B.xMin := rfl
@[simp] theorem swapXYBox_yMax (B : Box) : (swapXYBox B).yMax = B.xMax := rfl

end Papers.arxiv_2106_05638
