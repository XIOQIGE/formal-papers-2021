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
import Papers.arxiv_2106_05638.Geometry

/-!
# Conforming Subsets and Safety Preservation

Formalizes Observation `obs:conform` (`main.tex:364-366`) of arXiv:2106.05638:
if a subset `S' ⊆ S` contains all participating points of `S` (`ConformsWith S' S`),
then box safety and point participation agree between `S` and `S'`.

## Main results

- `obs_conform_participates`: for `p ∈ S'`, `ParticipatesIn S p ↔ ParticipatesIn S' p`.
- `isColorSafe_of_conformsWith`: `c`-safety transfers from `S` to `S'`.
- `obs_conform_safe`: `IsSafe S B ↔ IsSafe S' B` for every axis-aligned box `B`.
- `obs_conform`: combined statement of Observation `obs:conform`.
-/

public section

namespace Papers.arxiv_2106_05638

private theorem conformsWith_swapXYSet {S S' : Finset ColoredPoint}
    (hconf : ConformsWith S' S) : ConformsWith (swapXYSet S') (swapXYSet S) := by
  refine ⟨fun p hp ↦ mem_swapXYSet.mpr (hconf.1 (mem_swapXYSet.mp hp)), fun p hp ↦ ?_⟩
  rcases hp with ⟨hpSw, q, hqSw, hqcol, hvis⟩
  have hpS := mem_swapXYSet.mp hpSw
  have hqS := mem_swapXYSet.mp hqSw
  have hvis' : VisibleIn S (swapXYPt p) (swapXYPt q) := by
    refine ⟨hpS, hqS, swapXYPt_inj.ne hvis.2.2.1, fun r hr hbox ↦ ?_⟩
    refine hvis.2.2.2 (swapXYPt r) (mem_swapXYSet.mpr (by simpa [swapXYPt_inv] using hr)) ?_
    exact ⟨hbox.2.2.1, hbox.2.2.2, hbox.1, hbox.2.1⟩
  exact mem_swapXYSet.mpr (hconf.2 _ ⟨hpS, swapXYPt q, hqS, hqcol, hvis'⟩)

private theorem conformsWith_reflectSet {S S' : Finset ColoredPoint} (qd : Quad)
    (hconf : ConformsWith S' S) : ConformsWith (reflectSet qd S') (reflectSet qd S) := by
  refine ⟨fun p hp ↦ mem_reflectSet.mpr (hconf.1 (mem_reflectSet.mp hp)), fun p hp ↦ ?_⟩
  rcases hp with ⟨hpRef, q, hqRef, hqcol, hvis⟩
  have hpS : p.reflect qd ∈ S := mem_reflectSet.mp hpRef
  have hqS : q.reflect qd ∈ S := mem_reflectSet.mp hqRef
  have hvis' : VisibleIn S (p.reflect qd) (q.reflect qd) := by
    refine ⟨hpS, hqS, (reflect_inj qd).ne hvis.2.2.1, fun r hr hbox ↦ ?_⟩
    refine hvis.2.2.2 (r.reflect qd) (mem_reflectSet.mpr (by
      simpa only [ColoredPoint.reflect_reflect] using hr)) ?_
    rcases hbox with ⟨h1, h2, h3, h4⟩
    have hneg : ∀ a b c : ℝ, min (-a) (-b) < c → c < max (-a) (-b) →
        min a b < -c ∧ -c < max a b := by
      intro a b c hc1 hc2
      rw [min_neg_neg] at hc1; rw [max_neg_neg] at hc2
      exact ⟨by linarith, by linarith⟩
    cases qd <;>
      simp only [openSpanBox_iff, ColoredPoint.reflect_x, ColoredPoint.reflect_y, Quad.xSign_ne,
        Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw, Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se,
        Quad.ySign_sw, one_mul, neg_mul]
        at h1 h2 h3 h4 ⊢
    · exact ⟨h1, h2, h3, h4⟩
    · have hx := hneg p.x q.x r.x h1 h2; exact ⟨hx.1, hx.2, h3, h4⟩
    · have hy := hneg p.y q.y r.y h3 h4; exact ⟨h1, h2, hy.1, hy.2⟩
    · have hx := hneg p.x q.x r.x h1 h2; have hy := hneg p.y q.y r.y h3 h4
      exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  exact mem_reflectSet.mpr (hconf.2 _ ⟨hpS, q.reflect qd, hqS,
    by simpa using hqcol, hvis'⟩)

/-- Part 2 of **Observation `obs:conform`** (`main.tex:365`): for any subset `S'` conforming
with `S`, a point `p ∈ S'` participates in `S` if and only if it participates in `S'`. -/
theorem obs_conform_participates {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S' S) {p : ColoredPoint} (hp : p ∈ S') :
    ParticipatesIn S p ↔ ParticipatesIn S' p := by
  constructor
  · rintro ⟨hpS, q, hqS, hqcol, hvis⟩
    have hqS' : q ∈ S' := hconf.2 q ⟨hqS, p, hpS, hqcol.symm, hvis.symm⟩
    exact ⟨hp, q, hqS', hqcol, hp, hqS', hvis.2.2.1, fun r hrS' ↦ hvis.2.2.2 r (hconf.1 hrS')⟩
  · rintro ⟨_, q, hqS', hqcol, hvis'⟩
    have hpS : p ∈ S := hconf.1 hp
    have hqS : q ∈ S := hconf.1 hqS'
    obtain ⟨a, haS, b, hbS, haCol, hbCol, hax1, hax2, hay1, hay2, _, _, _, _, hvis⟩ :=
      exists_visible_opposite_in_spanBox hgp hpS hqS hqcol.symm
    have haS' : a ∈ S' := hconf.2 a ⟨haS, b, hbS, by rw [hbCol, haCol]; exact hqcol, hvis⟩
    have ha_eq : a = p := by
      by_contra hap
      have haq : a ≠ q := fun h ↦ hqcol (haCol.symm.trans (congrArg ColoredPoint.color h)).symm
      have hne_p := hgp a haS p hpS hap
      have hne_q := hgp a haS q hqS haq
      refine hvis'.2.2.2 a haS' ⟨?_, ?_, ?_, ?_⟩
      · exact lt_of_le_of_ne hax1 (fun h ↦ by
          rcases min_choice p.x q.x with hmin | hmin <;> rw [hmin] at h
          · exact hne_p.1 h.symm
          · exact hne_q.1 h.symm)
      · exact lt_of_le_of_ne hax2 (fun h ↦ by
          rcases max_choice p.x q.x with hmax | hmax <;> rw [hmax] at h
          · exact hne_p.1 h
          · exact hne_q.1 h)
      · exact lt_of_le_of_ne hay1 (fun h ↦ by
          rcases min_choice p.y q.y with hmin | hmin <;> rw [hmin] at h
          · exact hne_p.2 h.symm
          · exact hne_q.2 h.symm)
      · exact lt_of_le_of_ne hay2 (fun h ↦ by
          rcases max_choice p.y q.y with hmax | hmax <;> rw [hmax] at h
          · exact hne_p.2 h
          · exact hne_q.2 h)
    rw [ha_eq] at hvis
    exact ⟨hpS, b, hbS, by rw [hbCol]; exact hqcol, hvis⟩

/-- A `c`-safe box for `S` remains `c`-safe for any conforming subset `S'`. -/
theorem isColorSafe_of_conformsWith {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S' S) {c : Color} {B : Box}
    (hsafe : IsColorSafe S c B) : IsColorSafe S' c B := by
  classical
  refine ⟨fun p hp hc ↦ hsafe.1 p (hconf.1 hp) hc, fun qd p hpMin' ↦ ?_⟩
  have hpIn' := (mem_quadMinimalSet_iff qd _ p).mp hpMin'
  have hpS' : p ∈ S' := (Finset.mem_filter.mp hpIn'.1).1
  have hpS : p ∈ S := hconf.1 hpS'
  have hpQ : B.quadrant qd p := (Finset.mem_filter.mp hpIn'.1).2
  by_contra hcol
  let T := S.filter (B.quadrant qd)
  have hgpT : IsGeneralPosition T := fun a ha b hb hab ↦
    hgp a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  obtain ⟨m, hmMin, hmp⟩ := exists_quadMinimal_le hgpT qd (Finset.mem_filter.mpr ⟨hpS, hpQ⟩)
  have hmCol : m.color = c := hsafe.2 qd m hmMin
  have hmS : m ∈ S := (Finset.mem_filter.mp ((mem_quadMinimalSet_iff qd T m).mp hmMin).1).1
  have hmQ : B.quadrant qd m :=
    (Finset.mem_filter.mp ((mem_quadMinimalSet_iff qd T m).mp hmMin).1).2
  have hmp_ne : m ≠ p := fun h ↦ hcol (h ▸ hmCol)
  have hdom : qd.dominates p m := hmp.resolve_left hmp_ne
  obtain ⟨a, haS, b, hbS, haCol, hbCol, hax1, hax2, hay1, hay2, _, _, _, _, hvis⟩ :=
    exists_visible_opposite_in_spanBox hgp hmS hpS (by rw [hmCol]; exact Ne.symm hcol)
  have haS' : a ∈ S' := hconf.2 a ⟨haS, b, hbS, by rw [hbCol, haCol, hmCol]; exact hcol, hvis⟩
  have ha_ne_p : p ≠ a := fun h ↦ hcol ((congrArg ColoredPoint.color h).trans (haCol.trans hmCol))
  have haQ : B.quadrant qd a := by
    cases qd <;> simp only [Box.quadrant_ne_iff, Box.quadrant_nw_iff, Box.quadrant_se_iff,
      Box.quadrant_sw_iff] at hpQ hmQ ⊢
    · exact ⟨lt_of_lt_of_le (lt_min hmQ.1 hpQ.1) hax1, lt_of_lt_of_le (lt_min hmQ.2 hpQ.2) hay1⟩
    · exact ⟨lt_of_le_of_lt hax2 (max_lt hmQ.1 hpQ.1), lt_of_lt_of_le (lt_min hmQ.2 hpQ.2) hay1⟩
    · exact ⟨lt_of_lt_of_le (lt_min hmQ.1 hpQ.1) hax1, lt_of_le_of_lt hay2 (max_lt hmQ.2 hpQ.2)⟩
    · exact ⟨lt_of_le_of_lt hax2 (max_lt hmQ.1 hpQ.1), lt_of_le_of_lt hay2 (max_lt hmQ.2 hpQ.2)⟩
  have haDom : qd.dominates p a := by
    refine ⟨ha_ne_p, ?_, ?_⟩
    · cases qd <;> simp only [Quad.xSign_ne, Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw,
      Quad.dominates_iff] at hdom ⊢
      · rw [max_eq_right (by linarith : m.x ≤ p.x)] at hax2; linarith
      · rw [min_eq_right (by linarith : p.x ≤ m.x)] at hax1; linarith
      · rw [max_eq_right (by linarith : m.x ≤ p.x)] at hax2; linarith
      · rw [min_eq_right (by linarith : p.x ≤ m.x)] at hax1; linarith
    · cases qd <;> simp only [Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw,
      Quad.dominates_iff] at hdom ⊢
      · rw [max_eq_right (by linarith : m.y ≤ p.y)] at hay2; linarith
      · rw [max_eq_right (by linarith : m.y ≤ p.y)] at hay2; linarith
      · rw [min_eq_right (by linarith : p.y ≤ m.y)] at hay1; linarith
      · rw [min_eq_right (by linarith : p.y ≤ m.y)] at hay1; linarith
  exact hpIn'.2 a (Finset.mem_filter.mpr ⟨haS', haQ⟩) haDom

/-- Helper: given `b ∈ S'` of color `c.flip` in quadrant `qd` of `B`, when `B` is `c`-safe for
`S'`, there exists a `c`-colored point `m ∈ S'` strictly `qd`-dominated by `b`. -/
private theorem exists_c_dom_of_flip_in_quad {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S' S) {c : Color} {B : Box}
    (hsafe' : IsColorSafe S' c B) {qd : Quad} {b : ColoredPoint}
    (hbS' : b ∈ S') (hbQ : B.quadrant qd b) (hbCol : b.color = c.flip) :
    ∃ m ∈ S', m.color = c ∧ B.quadrant qd m ∧ qd.dominates b m := by
  classical
  let T' := S'.filter (B.quadrant qd)
  have hgpT' : IsGeneralPosition T' := fun x hx y hy hxy ↦
    hgp x (hconf.1 (Finset.mem_filter.mp hx).1) y (hconf.1 (Finset.mem_filter.mp hy).1) hxy
  obtain ⟨m, hmMin, hmb⟩ := exists_quadMinimal_le hgpT' qd (Finset.mem_filter.mpr ⟨hbS', hbQ⟩)
  have hmCol : m.color = c := hsafe'.2 qd m hmMin
  have hmS' := (Finset.mem_filter.mp ((mem_quadMinimalSet_iff qd T' m).mp hmMin).1).1
  have hmQ := (Finset.mem_filter.mp ((mem_quadMinimalSet_iff qd T' m).mp hmMin).1).2
  have hne : m ≠ b := fun h ↦ Color.flip_ne_self c (hbCol.symm.trans (h ▸ hmCol))
  exact ⟨m, hmS', hmCol, hmQ, hmb.resolve_left hne⟩

/-- Helper for `obs_conform`: no `c`-colored point in `NE(B)` can coexist with a
`c.flip`-colored `NE`-minimal point `b` of `S ∩ NE(B)` when `B` is `c`-safe for `S'`. -/
private theorem no_c_in_ne_with_flip_ne_min {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S' S) {c : Color} {B : Box}
    (hsafe' : IsColorSafe S' c B) {b : ColoredPoint}
    (hbS : b ∈ S) (hbQ : B.quadrant .ne b) (hbCol : b.color = c.flip)
    (hbMin : ∀ r ∈ S, B.quadrant .ne r → ¬Quad.ne.dominates b r) :
    ∀ r ∈ S, B.quadrant .ne r → r.color = c → False := by
  classical
  have hno_left : ∀ r ∈ S, B.quadrant .ne r → r.color = c → ¬r.x < b.x := by
    intro r0 hr0S hr0Q hr0Col hr0x
    let cand := S.filter (fun u ↦ B.quadrant .ne u ∧ u.color = c ∧ u.x < b.x)
    obtain ⟨u, huMem, huMin⟩ := Finset.exists_min_image cand ColoredPoint.y
      ⟨r0, Finset.mem_filter.mpr ⟨hr0S, hr0Q, hr0Col, hr0x⟩⟩
    have huS := (Finset.mem_filter.mp huMem).1
    rcases (Finset.mem_filter.mp huMem).2 with ⟨huQ, huCol, hux⟩
    have huy : b.y < u.y := by
      by_contra hle
      exact hbMin u huS huQ ⟨fun h ↦ Color.flip_ne_self c (hbCol.symm.trans (h ▸ huCol)),
        by simp; linarith, by simp; linarith⟩
    obtain ⟨a, haS, b', hb'S, haCol, hb'Col, _, _, _, _, hb'x1, hb'x2, hb'y1, hb'y2, hvis⟩ :=
      exists_visible_opposite_in_spanBox hgp huS hbS
        (by rw [huCol, hbCol]; exact (Color.flip_ne_self c).symm)
    have hb'S' : b' ∈ S' := hconf.2 b' ⟨hb'S, a, haS,
      by rw [haCol, hb'Col, huCol, hbCol]; exact (Color.flip_ne_self c).symm, hvis.symm⟩
    have hb'Q : B.quadrant .ne b' := ⟨lt_of_lt_of_le (lt_min huQ.1 hbQ.1) hb'x1,
      lt_of_lt_of_le (lt_min huQ.2 hbQ.2) hb'y1⟩
    obtain ⟨m, hmS', hmCol, hmQ, hdom⟩ :=
      exists_c_dom_of_flip_in_quad hgp hconf hsafe' hb'S' hb'Q (hb'Col.trans hbCol)
    have hmb'_ne := hgp b' hb'S m (hconf.1 hmS') hdom.1
    have hmx_lt : m.x < b.x := lt_of_lt_of_le
      (lt_of_le_of_ne (by simpa using hdom.2.1) hmb'_ne.1.symm)
      (by rwa [max_eq_right hux.le] at hb'x2)
    have hmy_lt : m.y < u.y := lt_of_lt_of_le
      (lt_of_le_of_ne (by simpa using hdom.2.2) hmb'_ne.2.symm)
      (by rwa [max_eq_left huy.le] at hb'y2)
    linarith [huMin m (Finset.mem_filter.mpr ⟨hconf.1 hmS', hmQ, hmCol, hmx_lt⟩)]
  intro r0 hr0S hr0Q hr0Col
  have hne0 : r0 ≠ b := fun h ↦ Color.flip_ne_self c (hbCol.symm.trans (h ▸ hr0Col))
  rcases lt_or_gt_of_ne (hgp r0 hr0S b hbS hne0).1 with hlt | hgt
  · exact hno_left r0 hr0S hr0Q hr0Col hlt
  · let cand := S.filter (fun u ↦ B.quadrant .ne u ∧ u.color = c ∧ b.x < u.x)
    obtain ⟨u, huMem, huMin⟩ := Finset.exists_min_image cand ColoredPoint.x
      ⟨r0, Finset.mem_filter.mpr ⟨hr0S, hr0Q, hr0Col, hgt⟩⟩
    have huS := (Finset.mem_filter.mp huMem).1
    rcases (Finset.mem_filter.mp huMem).2 with ⟨huQ, huCol, hux⟩
    obtain ⟨a, haS, b', hb'S, haCol, hb'Col, _, _, _, _, hb'x1, hb'x2, hb'y1, _, hvis⟩ :=
      exists_visible_opposite_in_spanBox hgp huS hbS
        (by rw [huCol, hbCol]; exact (Color.flip_ne_self c).symm)
    have hb'S' : b' ∈ S' := hconf.2 b' ⟨hb'S, a, haS,
      by rw [haCol, hb'Col, huCol, hbCol]; exact (Color.flip_ne_self c).symm, hvis.symm⟩
    have hb'Q : B.quadrant .ne b' := ⟨lt_of_lt_of_le (lt_min huQ.1 hbQ.1) hb'x1,
      lt_of_lt_of_le (lt_min huQ.2 hbQ.2) hb'y1⟩
    obtain ⟨m, hmS', hmCol, hmQ, hdom⟩ :=
      exists_c_dom_of_flip_in_quad hgp hconf hsafe' hb'S' hb'Q (hb'Col.trans hbCol)
    have hmb'_ne := hgp b' hb'S m (hconf.1 hmS') hdom.1
    have hmx_lt : m.x < u.x := lt_of_lt_of_le
      (lt_of_le_of_ne (by simpa using hdom.2.1) hmb'_ne.1.symm)
      (by rwa [max_eq_left hux.le] at hb'x2)
    have hm_ne_b : m ≠ b := fun h ↦ Color.flip_ne_self c (hbCol.symm.trans (h ▸ hmCol))
    rcases lt_or_gt_of_ne (hgp m (hconf.1 hmS') b hbS hm_ne_b).1 with hml | hmr
    · exact hno_left m (hconf.1 hmS') hmQ hmCol hml
    · linarith [huMin m (Finset.mem_filter.mpr ⟨hconf.1 hmS', hmQ, hmCol, hmr⟩)]

/-- Helper: given opposite-colored points `u` (color `c`) and `b` (color `c.flip`) in `S`, a
conforming `c`-safe box `B` yields a conforming `c.flip`-point in `span(u, b)` outside `B.cross`. -/
private theorem exists_conforming_flip_outside_cross {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S' S) {c : Color} {B : Box}
    (hsafe' : IsColorSafe S' c B) {u b : ColoredPoint} (huS : u ∈ S) (hbS : b ∈ S)
    (huCol : u.color = c) (hbCol : b.color = c.flip) :
    ∃ b2 ∈ S', b2 ∈ S ∧ b2.color = c.flip ∧ ¬B.cross b2 ∧
      min u.x b.x ≤ b2.x ∧ b2.x ≤ max u.x b.x ∧ min u.y b.y ≤ b2.y ∧ b2.y ≤ max u.y b.y := by
  obtain ⟨a, haS, b2, hb2S, haCol, hb2Col, _, _, _, _, hx1, hx2, hy1, hy2, hvis⟩ :=
    exists_visible_opposite_in_spanBox hgp huS hbS
      (by rw [huCol, hbCol]; exact (Color.flip_ne_self c).symm)
  have hb2S' : b2 ∈ S' := hconf.2 b2 ⟨hb2S, a, haS,
    by rw [haCol, hb2Col, huCol, hbCol]; exact (Color.flip_ne_self c).symm, hvis.symm⟩
  have hb2Col' : b2.color = c.flip := hb2Col.trans hbCol
  have hb2notC : ¬B.cross b2 := fun hc ↦
    Color.flip_ne_self c (hb2Col'.symm.trans (hsafe'.1 b2 hb2S' hc))
  exact ⟨b2, hb2S', hb2S, hb2Col', hb2notC, hx1, hx2, hy1, hy2⟩

/-- Helper: if `B` is `c`-safe for conforming `S'`, a `c.flip`-point in the right horizontal
strip of `B` cannot coexist with any `c`-colored point of `S`. -/
private theorem no_rightHoriz_flip_and_c {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S' S) {c : Color} {B : Box}
    (hsafe' : IsColorSafe S' c B) {b : ColoredPoint} (hbS : b ∈ S) (hbCol : b.color = c.flip)
    (hbx : B.xMax < b.x) (hby1 : B.yMin ≤ b.y) (hby2 : b.y ≤ B.yMax)
    {r : ColoredPoint} (hrS : r ∈ S) (hrCol : r.color = c) : False := by
  classical
  have htop : ∀ (S1 S1' : Finset ColoredPoint) (B1 : Box),
      IsGeneralPosition S1 → ConformsWith S1' S1 → IsColorSafe S1' c B1 →
      ∀ b1 ∈ S1, b1.color = c.flip → B1.xMax < b1.x → B1.yMin ≤ b1.y → b1.y ≤ B1.yMax →
      ∀ r1 ∈ S1, r1.color = c → B1.yMax < r1.y → False := by
    intro S1 S1' B1 hgp1 hconf1 hsafe1' b1 hb1S hb1Col _ hb1y1 hb1y2 r1 hr1S hr1Col hr1y
    let cand := S1.filter (fun u ↦ u.color = c ∧ B1.yMax < u.y)
    obtain ⟨u, huMem, huMin⟩ := Finset.exists_min_image cand ColoredPoint.y
      ⟨r1, Finset.mem_filter.mpr ⟨hr1S, hr1Col, hr1y⟩⟩
    have huS := (Finset.mem_filter.mp huMem).1
    rcases (Finset.mem_filter.mp huMem).2 with ⟨huCol, huy⟩
    obtain ⟨b2, hb2S', hb2S, hb2Col, hb2notC, _, _, hb2y1, hb2y2⟩ :=
      exists_conforming_flip_outside_cross hgp1 hconf1 hsafe1' huS hb1S huCol hb1Col
    have hb2y : B1.yMax < b2.y := lt_of_not_ge fun hle ↦
      hb2notC (Or.inr ⟨le_trans (le_min (le_trans B1.yMin_le_yMax huy.le) hb1y1) hb2y1, hle⟩)
    rcases B1.cross_or_quadrant b2 with hbad | ⟨qd, hb2Q⟩
    · exact hb2notC hbad
    · have hqtop : qd = .ne ∨ qd = .nw := by
        cases qd
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [Box.quadrant_se_iff] at hb2Q; linarith [B1.yMin_le_yMax]
        · rw [Box.quadrant_sw_iff] at hb2Q; linarith [B1.yMin_le_yMax]
      obtain ⟨m, hmS', hmCol, hmQ, hdom⟩ :=
        exists_c_dom_of_flip_in_quad hgp1 hconf1 hsafe1' hb2S' hb2Q hb2Col
      have hmb2_ne := hgp1 b2 hb2S m (hconf1.1 hmS') hdom.1
      have hmy_le : m.y ≤ b2.y := by
        rcases hqtop with rfl | rfl <;> simpa using hdom.2.2
      have hmy_gt : B1.yMax < m.y := by rcases hqtop with rfl | rfl <;> exact hmQ.2
      have hmy_lt : m.y < u.y := lt_of_lt_of_le (lt_of_le_of_ne hmy_le hmb2_ne.2.symm)
        (by rwa [max_eq_left (le_trans hb1y2 huy.le)] at hb2y2)
      linarith [huMin m (Finset.mem_filter.mpr ⟨hconf1.1 hmS', hmCol, hmy_gt⟩)]
  by_cases hry : B.yMin ≤ r.y ∧ r.y ≤ B.yMax
  · obtain ⟨a, haS, b2, hb2S, haCol, hb2Col, _, _, _, _, _, _, hb2y1, hb2y2, hvis⟩ :=
      exists_visible_opposite_in_spanBox hgp hrS hbS
        (by rw [hrCol, hbCol]; exact (Color.flip_ne_self c).symm)
    have hb2S' : b2 ∈ S' := hconf.2 b2 ⟨hb2S, a, haS,
      by rw [haCol, hb2Col, hrCol, hbCol]; exact (Color.flip_ne_self c).symm, hvis.symm⟩
    have hb2C : B.cross b2 := Or.inr ⟨le_trans (le_min hry.1 hby1) hb2y1,
      le_trans hb2y2 (max_le hry.2 hby2)⟩
    exact Color.flip_ne_self c (hbCol.symm.trans (hb2Col.symm.trans (hsafe'.1 b2 hb2S' hb2C)))
  · rcases lt_or_gt_of_ne (show r.y ≠ B.yMax from fun h ↦ hry ⟨h ▸ B.yMin_le_yMax, h.le⟩) with
      hlt | hgt
    · have hry_lt : r.y < B.yMin := lt_of_not_ge fun hge ↦ hry ⟨hge, hlt.le⟩
      exact htop (reflectSet .se S) (reflectSet .se S') (B.reflect .se)
        (isGeneralPosition_reflectSet hgp) (conformsWith_reflectSet .se hconf)
        (isColorSafe_reflectSet .se hsafe') (b.reflect .se)
        (mem_reflectSet.mpr (by simpa only [ColoredPoint.reflect_reflect] using hbS))
        (by simpa using hbCol)
        (by simpa using hbx)
        (by simp only [Box.reflect_se_yMin, ColoredPoint.reflect_y, Quad.ySign_se, neg_mul, one_mul]
          ; linarith)
        (by simp only [Box.reflect_se_yMax, ColoredPoint.reflect_y, Quad.ySign_se, neg_mul, one_mul]
          ; linarith)
        (r.reflect .se)
        (mem_reflectSet.mpr (by simpa only [ColoredPoint.reflect_reflect] using hrS))
        (by simpa using hrCol)
        (by simp only [Box.reflect_se_yMax, ColoredPoint.reflect_y, Quad.ySign_se, neg_mul, one_mul]
          ; linarith)
    · exact htop S S' B hgp hconf hsafe' b hbS hbCol hbx hby1 hby2 r hrS hrCol hgt

/-- Helper: if `B` is `c`-safe for conforming `S'`, then `S` cannot simultaneously contain
a `c.flip`-point in `B.cross` and any `c`-colored point of `S`. -/
private theorem no_cross_flip_and_c {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S' S) {c : Color} {B : Box}
    (hsafe' : IsColorSafe S' c B) {b : ColoredPoint} (hbS : b ∈ S) (hbCol : b.color = c.flip)
    (hbCross : B.cross b) {r : ColoredPoint} (hrS : r ∈ S) (hrCol : r.color = c) : False := by
  classical
  have hno_b_in_box : ∀ b' ∈ S, b'.color = c.flip → B.mem b' → False := by
    intro b' hb'S hb'Col hb'B
    rcases B.cross_or_quadrant r with hrC | ⟨qd, hrQ⟩
    · obtain ⟨a, haS, b2, hb2S, haCol, hb2Col, _, _, _, _, hb2x1, hb2x2, hb2y1, hb2y2, hvis⟩ :=
        exists_visible_opposite_in_spanBox hgp hrS hb'S
          (by rw [hrCol, hb'Col]; exact (Color.flip_ne_self c).symm)
      have hb2S' : b2 ∈ S' := hconf.2 b2 ⟨hb2S, a, haS,
        by rw [haCol, hb2Col, hrCol, hb'Col]; exact (Color.flip_ne_self c).symm, hvis.symm⟩
      have hb2C : B.cross b2 := by
        rcases hrC with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨le_trans (le_min h1 hb'B.1) hb2x1, le_trans hb2x2 (max_le h2 hb'B.2.1)⟩
        · exact Or.inr ⟨le_trans (le_min h1 hb'B.2.2.1) hb2y1,
            le_trans hb2y2 (max_le h2 hb'B.2.2.2)⟩
      exact Color.flip_ne_self c (hb'Col.symm.trans (hb2Col.symm.trans (hsafe'.1 b2 hb2S' hb2C)))
    · let S1 := reflectSet qd S
      let S1' := reflectSet qd S'
      let B1 := B.reflect qd
      have hgp1 := isGeneralPosition_reflectSet (q := qd) hgp
      have hconf1 := conformsWith_reflectSet qd hconf
      have hsafe1' := isColorSafe_reflectSet qd hsafe'
      let b1 := b'.reflect qd
      have hb1S : b1 ∈ S1 := mem_reflectSet.mpr (by simpa [b1] using hb'S)
      have hb1Col : b1.color = c.flip := by simpa [b1] using hb'Col
      have hb1B : B1.mem b1 := by
        cases qd <;>
          simp only [B1, b1, Box.mem_iff, Box.reflect_ne, Box.reflect_nw_xMin, Box.reflect_nw_xMax,
            Box.reflect_nw_yMin, Box.reflect_nw_yMax, Box.reflect_se_xMin, Box.reflect_se_xMax,
            Box.reflect_se_yMin, Box.reflect_se_yMax, Box.reflect_sw_xMin, Box.reflect_sw_xMax,
            Box.reflect_sw_yMin, Box.reflect_sw_yMax, ColoredPoint.reflect_x,
            ColoredPoint.reflect_y, Quad.xSign_ne, Quad.xSign_nw, Quad.xSign_se, Quad.xSign_sw,
            Quad.ySign_ne, Quad.ySign_nw, Quad.ySign_se, Quad.ySign_sw, one_mul, neg_mul]
            at hb'B ⊢ <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      let cand := S1.filter (fun u ↦ B1.quadrant .ne u ∧ u.color = c)
      obtain ⟨u, huMem, huMin⟩ := Finset.exists_min_image cand (fun u ↦ u.x + u.y)
        ⟨r.reflect qd, Finset.mem_filter.mpr ⟨mem_reflectSet.mpr (by simpa using hrS),
          (box_quadrant_reflect_ne B qd r).mpr hrQ, by simpa using hrCol⟩⟩
      have huS := (Finset.mem_filter.mp huMem).1
      rcases (Finset.mem_filter.mp huMem).2 with ⟨huQ, huCol⟩
      obtain ⟨b2, hb2S', hb2S, hb2Col, hb2notC, hb2x1, hb2x2, hb2y1, hb2y2⟩ :=
        exists_conforming_flip_outside_cross hgp1 hconf1 hsafe1' huS hb1S huCol hb1Col
      have hb2Q : B1.quadrant .ne b2 :=
        ⟨lt_of_not_ge fun hle ↦ hb2notC (Or.inl
            ⟨le_trans (le_min (le_trans B1.xMin_le_xMax huQ.1.le) hb1B.1) hb2x1, hle⟩),
          lt_of_not_ge fun hle ↦ hb2notC (Or.inr
            ⟨le_trans (le_min (le_trans B1.yMin_le_yMax huQ.2.le) hb1B.2.2.1) hb2y1, hle⟩)⟩
      obtain ⟨m, hmS', hmCol, hmQ, hdom⟩ :=
        exists_c_dom_of_flip_in_quad hgp1 hconf1 hsafe1' hb2S' hb2Q hb2Col
      have hmb2_ne := hgp1 b2 hb2S m (hconf1.1 hmS') hdom.1
      have hmx_lt : m.x < u.x := lt_of_lt_of_le
        (lt_of_le_of_ne (by simpa using hdom.2.1) hmb2_ne.1.symm)
        (by rwa [max_eq_left (le_trans hb1B.2.1 huQ.1.le)] at hb2x2)
      have hmy_lt : m.y < u.y := lt_of_lt_of_le
        (lt_of_le_of_ne (by simpa using hdom.2.2) hmb2_ne.2.symm)
        (by rwa [max_eq_left (le_trans hb1B.2.2.2 huQ.2.le)] at hb2y2)
      linarith [huMin m (Finset.mem_filter.mpr ⟨hconf1.1 hmS', hmQ, hmCol⟩)]
  rcases hbCross with ⟨hbx1, hbx2⟩ | ⟨hby1, hby2⟩
  · by_cases hby : B.yMin ≤ b.y ∧ b.y ≤ B.yMax
    · exact hno_b_in_box b hbS hbCol ⟨hbx1, hbx2, hby.1, hby.2⟩
    · rcases lt_or_gt_of_ne (show b.y ≠ B.yMax from fun h ↦ hby ⟨h ▸ B.yMin_le_yMax, h.le⟩) with
        hlt | hgt
      · have hby_lt : b.y < B.yMin := lt_of_not_ge fun hge ↦ hby ⟨hge, hlt.le⟩
        let b' : ColoredPoint := swapXYPt (b.reflect .se)
        let r' : ColoredPoint := swapXYPt (r.reflect .se)
        have hb'Mem : b' ∈ swapXYSet (reflectSet .se S) := by
          rw [mem_swapXYSet, swapXYPt_inv, mem_reflectSet, ColoredPoint.reflect_reflect]
          exact hbS
        have hr'Mem : r' ∈ swapXYSet (reflectSet .se S) := by
          rw [mem_swapXYSet, swapXYPt_inv, mem_reflectSet, ColoredPoint.reflect_reflect]
          exact hrS
        exact no_rightHoriz_flip_and_c
          (isGeneralPosition_swapXYSet (isGeneralPosition_reflectSet (q := .se) hgp))
          (conformsWith_swapXYSet (conformsWith_reflectSet .se hconf))
          (isColorSafe_swapXYSet (isColorSafe_reflectSet .se hsafe'))
          hb'Mem (by simpa [b'] using hbCol)
          (by simp only [b', swapXYBox_xMax, swapXYPt_x, Box.reflect_se_yMax,
            ColoredPoint.reflect_y, Quad.ySign_se, neg_mul, one_mul]; linarith)
          (by simpa [b']
            using hbx1)
          (by simpa [b']
            using hbx2)
          hr'Mem (by simpa [r'] using hrCol)
      · let b' : ColoredPoint := swapXYPt b
        let r' : ColoredPoint := swapXYPt r
        have hb'Mem : b' ∈ swapXYSet S := by rw [mem_swapXYSet, swapXYPt_inv]; exact hbS
        have hr'Mem : r' ∈ swapXYSet S := by rw [mem_swapXYSet, swapXYPt_inv]; exact hrS
        exact no_rightHoriz_flip_and_c
          (isGeneralPosition_swapXYSet hgp) (conformsWith_swapXYSet hconf)
          (isColorSafe_swapXYSet hsafe')
          hb'Mem hbCol hgt hbx1 hbx2 hr'Mem hrCol
  · by_cases hbx : B.xMin ≤ b.x ∧ b.x ≤ B.xMax
    · exact hno_b_in_box b hbS hbCol ⟨hbx.1, hbx.2, hby1, hby2⟩
    · rcases lt_or_gt_of_ne (show b.x ≠ B.xMax from fun h ↦ hbx ⟨h ▸ B.xMin_le_xMax, h.le⟩) with
        hlt | hgt
      · have hbx_lt : b.x < B.xMin := lt_of_not_ge fun hge ↦ hbx ⟨hge, hlt.le⟩
        let b' : ColoredPoint := b.reflect .nw
        let r' : ColoredPoint := r.reflect .nw
        have hb'Mem : b' ∈ reflectSet .nw S := by
          rw [mem_reflectSet, ColoredPoint.reflect_reflect]; exact hbS
        have hr'Mem : r' ∈ reflectSet .nw S := by
          rw [mem_reflectSet, ColoredPoint.reflect_reflect]; exact hrS
        exact no_rightHoriz_flip_and_c
          (isGeneralPosition_reflectSet (q := .nw) hgp)
          (conformsWith_reflectSet .nw hconf) (isColorSafe_reflectSet .nw hsafe')
          hb'Mem (by simpa [b'] using hbCol)
          (by simp only [b', Box.reflect_nw_xMax, ColoredPoint.reflect_x, Quad.xSign_nw, neg_mul,
            one_mul]
              linarith)
          (by simpa [b'] using hby1)
          (by simpa [b'] using hby2)
          hr'Mem (by simpa [r'] using hrCol)
      · exact no_rightHoriz_flip_and_c hgp hconf hsafe' hbS hbCol hgt hby1 hby2 hrS hrCol

/-- Converse direction of `obs_conform_safe`: if `B` is `c`-safe for a conforming subset `S'`,
then `B` is safe for `S`. -/
private theorem isSafe_of_isColorSafe_conformsWith {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S' S) {c : Color} {B : Box}
    (hsafe' : IsColorSafe S' c B) : IsSafe S B := by
  classical
  by_contra hnotSafe
  have hnotC : ¬IsColorSafe S c B := fun h ↦ by
    cases c
    · exact hnotSafe (Or.inl h)
    · exact hnotSafe (Or.inr h)
  have hnotF : ¬IsColorSafe S c.flip B := fun h ↦ by
    cases c
    · exact hnotSafe (Or.inr h)
    · exact hnotSafe (Or.inl h)
  have hexR : ∃ r ∈ S, r.color = c := by
    by_cases hcF : IsColorCrossSafe S c.flip B
    · have hnotQ : ¬∀ qd : Quad, IsColorQuadSafe S c.flip qd B := fun h ↦ hnotF ⟨hcF, h⟩
      push Not at hnotQ; rcases hnotQ with ⟨qd, hq⟩
      rw [isColorQuadSafe_iff] at hq; push Not at hq
      rcases hq with ⟨r, hrMin, hrCol⟩
      exact ⟨r, (Finset.mem_filter.mp ((mem_quadMinimalSet_iff qd _ r).mp hrMin).1).1,
        by rw [Color.ne_iff_eq_flip, Color.flip_flip] at hrCol; exact hrCol⟩
    · rw [isColorCrossSafe_iff] at hcF; push Not at hcF
      rcases hcF with ⟨r, hrS, _, hrCol⟩
      exact ⟨r, hrS, by rw [Color.ne_iff_eq_flip, Color.flip_flip] at hrCol; exact hrCol⟩
  by_cases hcC : IsColorCrossSafe S c B
  · have hnotQ : ¬∀ qd : Quad, IsColorQuadSafe S c qd B := fun h ↦ hnotC ⟨hcC, h⟩
    push Not at hnotQ; rcases hnotQ with ⟨qd, hq⟩
    rw [isColorQuadSafe_iff] at hq; push Not at hq
    rcases hq with ⟨b, hbMin, hbCol⟩
    let S1 := reflectSet qd S
    let S1' := reflectSet qd S'
    let B1 := B.reflect qd
    have hgp1 := isGeneralPosition_reflectSet (q := qd) hgp
    have hconf1 := conformsWith_reflectSet qd hconf
    have hsafe1' := isColorSafe_reflectSet qd hsafe'
    have hbIn := (mem_quadMinimalSet_iff qd _ b).mp hbMin
    have hbS := (Finset.mem_filter.mp hbIn.1).1
    have hbQ := (Finset.mem_filter.mp hbIn.1).2
    let b1 := b.reflect qd
    have hb1S : b1 ∈ S1 := mem_reflectSet.mpr (by simpa [b1] using hbS)
    have hb1Q : B1.quadrant .ne b1 := (box_quadrant_reflect_ne B qd b).mpr hbQ
    have hb1Col : b1.color = c.flip := by
      simpa [b1] using Color.ne_iff_eq_flip.mp hbCol
    have hb1Min : ∀ r ∈ S1, B1.quadrant .ne r → ¬Quad.ne.dominates b1 r := by
      intro r hrS hrQ hdom
      have hrS' := mem_reflectSet.mp hrS
      have hrQ' : B.quadrant qd (r.reflect qd) :=
        (box_quadrant_reflect_ne B qd (r.reflect qd)).mp (by
          simpa only [ColoredPoint.reflect_reflect] using hrQ)
      have hdom' : qd.dominates b (r.reflect qd) :=
        (quad_dominates_reflect_ne qd b (r.reflect qd)).mp (by
          simpa only [b1, ColoredPoint.reflect_reflect] using hdom)
      exact hbIn.2 (r.reflect qd) (Finset.mem_filter.mpr ⟨hrS', hrQ'⟩) hdom'
    have hno_ne : ∀ r ∈ S1, B1.quadrant .ne r → r.color = c → False :=
      no_c_in_ne_with_flip_ne_min hgp1 hconf1 hsafe1' hb1S hb1Q hb1Col hb1Min
    have hno_nw : ∀ r ∈ S1, B1.quadrant .nw r → r.color = c → False := by
      intro r0 hr0S hr0Q hr0Col
      let cand := S1.filter (fun u ↦ B1.quadrant .nw u ∧ u.color = c)
      obtain ⟨u, huMem, huMax⟩ := Finset.exists_max_image cand ColoredPoint.x
        ⟨r0, Finset.mem_filter.mpr ⟨hr0S, hr0Q, hr0Col⟩⟩
      have huS := (Finset.mem_filter.mp huMem).1
      rcases (Finset.mem_filter.mp huMem).2 with ⟨huQ, huCol⟩
      obtain ⟨b2, hb2S', hb2S, hb2Col, hb2notC, hb2x1, _, hb2y1, _⟩ :=
        exists_conforming_flip_outside_cross hgp1 hconf1 hsafe1' huS hb1S huCol hb1Col
      have hb2y : B1.yMax < b2.y := lt_of_lt_of_le (lt_min huQ.2 hb1Q.2) hb2y1
      rcases B1.cross_or_quadrant b2 with hbad | ⟨q2, hb2Q⟩
      · exact hb2notC hbad
      · cases q2
        · obtain ⟨m, hmS', hmCol, hmQ, _⟩ :=
            exists_c_dom_of_flip_in_quad hgp1 hconf1 hsafe1' hb2S' hb2Q hb2Col
          exact hno_ne m (hconf1.1 hmS') hmQ hmCol
        · obtain ⟨m, hmS', hmCol, hmQ, hdom⟩ :=
            exists_c_dom_of_flip_in_quad hgp1 hconf1 hsafe1' hb2S' hb2Q hb2Col
          have hmb2_ne := hgp1 b2 hb2S m (hconf1.1 hmS') hdom.1
          have hmx_gt : b2.x < m.x :=
            lt_of_le_of_ne (by simpa using hdom.2.1) hmb2_ne.1
          have hux_lt : u.x < m.x := lt_of_le_of_lt
            (by rwa [min_eq_left (le_trans huQ.1.le (le_trans B1.xMin_le_xMax hb1Q.1.le))] at hb2x1)
            hmx_gt
          linarith [huMax m (Finset.mem_filter.mpr ⟨hconf1.1 hmS', hmQ, hmCol⟩)]
        · linarith [hb2Q.2, B1.yMin_le_yMax]
        · linarith [hb2Q.2, B1.yMin_le_yMax]
    have hno_se : ∀ r ∈ S1, B1.quadrant .se r → r.color = c → False := by
      intro r0 hr0S hr0Q hr0Col
      let cand := S1.filter (fun u ↦ B1.quadrant .se u ∧ u.color = c)
      obtain ⟨u, huMem, huMax⟩ := Finset.exists_max_image cand ColoredPoint.y
        ⟨r0, Finset.mem_filter.mpr ⟨hr0S, hr0Q, hr0Col⟩⟩
      have huS := (Finset.mem_filter.mp huMem).1
      rcases (Finset.mem_filter.mp huMem).2 with ⟨huQ, huCol⟩
      obtain ⟨b2, hb2S', hb2S, hb2Col, hb2notC, hb2x1, _, hb2y1, _⟩ :=
        exists_conforming_flip_outside_cross hgp1 hconf1 hsafe1' huS hb1S huCol hb1Col
      have hb2x : B1.xMax < b2.x := lt_of_lt_of_le (lt_min huQ.1 hb1Q.1) hb2x1
      rcases B1.cross_or_quadrant b2 with hbad | ⟨q2, hb2Q⟩
      · exact hb2notC hbad
      · cases q2
        · obtain ⟨m, hmS', hmCol, hmQ, _⟩ :=
            exists_c_dom_of_flip_in_quad hgp1 hconf1 hsafe1' hb2S' hb2Q hb2Col
          exact hno_ne m (hconf1.1 hmS') hmQ hmCol
        · linarith [hb2Q.1, B1.xMin_le_xMax]
        · obtain ⟨m, hmS', hmCol, hmQ, hdom⟩ :=
            exists_c_dom_of_flip_in_quad hgp1 hconf1 hsafe1' hb2S' hb2Q hb2Col
          have hmb2_ne := hgp1 b2 hb2S m (hconf1.1 hmS') hdom.1
          have hmy_gt : b2.y < m.y :=
            lt_of_le_of_ne (by simpa using hdom.2.2) hmb2_ne.2
          have huy_lt : u.y < m.y := lt_of_le_of_lt
            (by rwa [min_eq_left (le_trans huQ.2.le (le_trans B1.yMin_le_yMax hb1Q.2.le))] at hb2y1)
            hmy_gt
          linarith [huMax m (Finset.mem_filter.mpr ⟨hconf1.1 hmS', hmQ, hmCol⟩)]
        · linarith [hb2Q.1, B1.xMin_le_xMax]
    have hno_sw : ∀ r ∈ S1, B1.quadrant .sw r → r.color = c → False := by
      intro r0 hr0S hr0Q hr0Col
      let cand := S1.filter (fun u ↦ B1.quadrant .sw u ∧ u.color = c)
      obtain ⟨u, huMem, huMax⟩ := Finset.exists_max_image cand (fun u ↦ u.x + u.y)
        ⟨r0, Finset.mem_filter.mpr ⟨hr0S, hr0Q, hr0Col⟩⟩
      have huS := (Finset.mem_filter.mp huMem).1
      rcases (Finset.mem_filter.mp huMem).2 with ⟨huQ, huCol⟩
      obtain ⟨b2, hb2S', hb2S, hb2Col, hb2notC, hb2x1, _, hb2y1, _⟩ :=
        exists_conforming_flip_outside_cross hgp1 hconf1 hsafe1' huS hb1S huCol hb1Col
      rcases B1.cross_or_quadrant b2 with hbad | ⟨q2, hb2Q⟩
      · exact hb2notC hbad
      · obtain ⟨m, hmS', hmCol, hmQ, hdom⟩ :=
          exists_c_dom_of_flip_in_quad hgp1 hconf1 hsafe1' hb2S' hb2Q hb2Col
        cases q2
        · exact hno_ne m (hconf1.1 hmS') hmQ hmCol
        · exact hno_nw m (hconf1.1 hmS') hmQ hmCol
        · exact hno_se m (hconf1.1 hmS') hmQ hmCol
        · have hmb2_ne := hgp1 b2 hb2S m (hconf1.1 hmS') hdom.1
          have hmx_gt : b2.x < m.x :=
            lt_of_le_of_ne (by simpa using hdom.2.1) hmb2_ne.1
          have hmy_gt : b2.y < m.y :=
            lt_of_le_of_ne (by simpa using hdom.2.2) hmb2_ne.2
          have hux_lt : u.x < m.x := lt_of_le_of_lt
            (by rwa [min_eq_left (le_trans huQ.1.le (le_trans B1.xMin_le_xMax hb1Q.1.le))] at hb2x1)
            hmx_gt
          have huy_lt : u.y < m.y := lt_of_le_of_lt
            (by rwa [min_eq_left (le_trans huQ.2.le (le_trans B1.yMin_le_yMax hb1Q.2.le))] at hb2y1)
            hmy_gt
          linarith [huMax m (Finset.mem_filter.mpr ⟨hconf1.1 hmS', hmQ, hmCol⟩)]
    have hno_cross : ∀ r ∈ S1, B1.cross r → r.color = c → False := by
      intro r hrS _ hrCol
      obtain ⟨b2, hb2S', _, hb2Col, hb2notC, _, _, _, _⟩ :=
        exists_conforming_flip_outside_cross hgp1 hconf1 hsafe1' hrS hb1S hrCol hb1Col
      rcases B1.cross_or_quadrant b2 with hbad | ⟨q2, hb2Q⟩
      · exact hb2notC hbad
      · obtain ⟨m, hmS', hmCol, hmQ, _⟩ :=
          exists_c_dom_of_flip_in_quad hgp1 hconf1 hsafe1' hb2S' hb2Q hb2Col
        cases q2
        · exact hno_ne m (hconf1.1 hmS') hmQ hmCol
        · exact hno_nw m (hconf1.1 hmS') hmQ hmCol
        · exact hno_se m (hconf1.1 hmS') hmQ hmCol
        · exact hno_sw m (hconf1.1 hmS') hmQ hmCol
    rcases hexR with ⟨r, hrS, hrCol⟩
    have hr1S : r.reflect qd ∈ S1 :=
      mem_reflectSet.mpr (by simpa only [ColoredPoint.reflect_reflect] using hrS)
    have hr1Col : (r.reflect qd).color = c := by simpa using hrCol
    rcases B1.cross_or_quadrant (r.reflect qd) with hC | ⟨q2, hQ⟩
    · exact hno_cross _ hr1S hC hr1Col
    · cases q2
      · exact hno_ne _ hr1S hQ hr1Col
      · exact hno_nw _ hr1S hQ hr1Col
      · exact hno_se _ hr1S hQ hr1Col
      · exact hno_sw _ hr1S hQ hr1Col
  · rw [isColorCrossSafe_iff] at hcC; push Not at hcC
    rcases hcC with ⟨b, hbS, hbCross, hbCol⟩
    rcases hexR with ⟨r, hrS, hrCol⟩
    exact no_cross_flip_and_c hgp hconf hsafe' hbS (Color.ne_iff_eq_flip.mp hbCol) hbCross hrS hrCol

/-- Part 1 of **Observation `obs:conform`** (`main.tex:364-366`): if `S'` conforms with `S`,
then an axis-aligned box `B` is safe for `S` if and only if it is safe for `S'`. -/
theorem obs_conform_safe {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S' S) (B : Box) :
    IsSafe S B ↔ IsSafe S' B := by
  constructor
  · rintro (hred | hblue)
    · exact Or.inl (isColorSafe_of_conformsWith hgp hconf hred)
    · exact Or.inr (isColorSafe_of_conformsWith hgp hconf hblue)
  · rintro (hred' | hblue')
    · exact isSafe_of_isColorSafe_conformsWith hgp hconf hred'
    · exact isSafe_of_isColorSafe_conformsWith hgp hconf hblue'

/-- **Observation `obs:conform`** (`main.tex:364-366`): combined statement for both safety of
boxes and participation of points on any subset `S'` conforming with `S`. -/
theorem obs_conform {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S' S) :
    (∀ B : Box, IsSafe S B ↔ IsSafe S' B) ∧
    (∀ p ∈ S', ParticipatesIn S p ↔ ParticipatesIn S' p) :=
  ⟨obs_conform_safe hgp hconf, fun _ hp ↦ obs_conform_participates hgp hconf hp⟩

end Papers.arxiv_2106_05638
