module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Kellison, "A Machine-Checked Direct
   Proof of the Steiner-Lehmus Theorem", arXiv:2112.11182, https://arxiv.org/abs/2112.11182.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11182.Defs

/-!
# Segment Ordering, Equivalence, Collinearity, Betweenness, and Pasch

This module develops the foundational constructive theory of segment ordering, point equivalence,
collinearity, leftness, betweenness, ray-sameness (`out`), and strict outer Pasch from Axioms
U1–U13 and C1–C5 of `arXiv:2112.11182`, without classical choice.

## Main results

* `collinear_cases`: weak betweenness disjunction for collinear points (`thm:colcases`).
* `geo_intersection_unicity`: uniqueness of line intersection (`lem:consuni`).
* `geo_left_out`: ray invariance of leftness in the segment argument (`lem:leftout2`).
* `left_convex`: ray invariance of leftness in the point argument (`lem:outleft`).
* `strict_between_left_right`: crossing a line flips half-planes (`lem:lefttoright`).
* `outer_pasch_strict`: strict outer Pasch (`lem:SOP`).
-/

public section

namespace Papers.arxiv_2112_11182

universe u

variable {Point : Type u} [ConstructiveEuclideanPlane Point]

open ConstructiveGeoSpace ConstructiveEuclideanPlane

/-! ### Segment Ordering, Apartness, Equivalence, and Congruence -/

/-- No point is apart from itself. -/
theorem not_ptApart_self (a : Point) : ¬ptApart a a :=
  axU1 a a a

/-- Strict segment length ordering is irreflexive. -/
theorem not_segGt_self (a b : Point) : ¬segGt a b a b :=
  fun h ↦ axU2 a b a b h h

/-- Non-strict segment length ordering is reflexive. -/
theorem segGe_refl (a b : Point) : segGe a b a b :=
  not_segGt_self a b

/-- Reversing a segment yields a non-strictly greater-or-equal segment (`ab ≥ ba`). -/
theorem segGe_swap (a b : Point) : segGe a b b a :=
  fun h ↦ not_ptApart_self b (axU3 a b b h)

/-- Segment congruence is symmetric in endpoints (`ab ≅ ba`). -/
theorem segCong_swap (a b : Point) : segCong a b b a :=
  (segCong_iff_ge a b b a).2 ⟨segGe_swap a b, segGe_swap b a⟩

/-- Strict segment ordering is symmetric in the first segment's endpoints. -/
theorem segGt_symm_left {a b c d : Point} (h : segGt a b c d) : segGt b a c d :=
  axU5 b a a b c d (segGe_swap b a) h

/-- Strict segment ordering is symmetric in the second segment's endpoints. -/
theorem segGt_symm_right {a b c d : Point} (h : segGt a b c d) : segGt a b d c :=
  axU4 a b c d d c h (segGe_swap c d)

/-- Non-strict segment ordering is symmetric in the first segment's endpoints. -/
theorem segGe_symm_left {a b c d : Point} (h : segGe a b c d) : segGe b a c d :=
  fun hgt ↦ h (segGt_symm_right hgt)

/-- Non-strict segment ordering is symmetric in the second segment's endpoints. -/
theorem segGe_symm_right {a b c d : Point} (h : segGe a b c d) : segGe a b d c :=
  fun hgt ↦ h (segGt_symm_left hgt)

/-- Transitivity of strict segment ordering. -/
theorem segGt_trans {a b c d e f : Point}
    (h1 : segGt a b c d) (h2 : segGt c d e f) : segGt a b e f :=
  axU4 a b c d e f h1 (axU2 c d e f h2)

/-- Transitivity of non-strict segment ordering. -/
theorem segGe_trans {a b c d e f : Point}
    (h1 : segGe a b c d) (h2 : segGe c d e f) : segGe a b e f :=
  fun hgt ↦ h2 (axU4 e f a b c d hgt h1)

/-- Reflexivity of segment congruence. -/
theorem segCong_refl (a b : Point) : segCong a b a b :=
  (segCong_iff_ge a b a b).2 ⟨segGe_refl a b, segGe_refl a b⟩

/-- Symmetry of segment congruence. -/
theorem segCong_symm {a b c d : Point} (h : segCong a b c d) : segCong c d a b :=
  fun ha ↦ h (Or.symm ha)

/-- Transitivity of segment congruence. -/
theorem segCong_trans {a b c d e f : Point}
    (h1 : segCong a b c d) (h2 : segCong c d e f) : segCong a b e f := by
  rw [segCong_iff_ge] at h1 h2 ⊢
  exact ⟨segGe_trans h1.1 h2.1, segGe_trans h2.2 h1.2⟩

/-- Reversing the first segment preserves segment congruence. -/
theorem segCong_swap_left {a b c d : Point} (h : segCong a b c d) : segCong b a c d :=
  segCong_trans (segCong_swap b a) h

/-- Reversing the second segment preserves segment congruence. -/
theorem segCong_swap_right {a b c d : Point} (h : segCong a b c d) : segCong a b d c :=
  segCong_trans h (segCong_swap c d)

/-- Any two null segments are congruent. -/
theorem segCong_null (a b : Point) : segCong a a b b :=
  (segCong_iff_ge a a b b).2 ⟨axU1 b a a, axU1 a b b⟩

/-- Replacing the left segment by a congruent segment preserves `segGt`. -/
theorem segGt_of_cong_left {a b a' b' c d : Point}
    (hc : segCong a b a' b') (h : segGt a b c d) : segGt a' b' c d :=
  axU5 a' b' a b c d ((segCong_iff_ge a b a' b').1 hc).2 h

/-- Replacing the right segment by a congruent segment preserves `segGt`. -/
theorem segGt_of_cong_right {a b c d c' d' : Point}
    (h : segGt a b c d) (hc : segCong c d c' d') : segGt a b c' d' :=
  axU4 a b c d c' d' h ((segCong_iff_ge c d c' d').1 hc).1

/-- Replacing the left segment by a congruent segment preserves `segGe`. -/
theorem segGe_of_cong_left {a b a' b' c d : Point}
    (hc : segCong a b a' b') (h : segGe a b c d) : segGe a' b' c d :=
  segGe_trans ((segCong_iff_ge a b a' b').1 hc).2 h

/-- Replacing the right segment by a congruent segment preserves `segGe`. -/
theorem segGe_of_cong_right {a b c d c' d' : Point}
    (h : segGe a b c d) (hc : segCong c d c' d') : segGe a b c' d' :=
  segGe_trans h ((segCong_iff_ge c d c' d').1 hc).1

/-- Point apartness is symmetric. -/
theorem ptApart_symm {a b : Point} (h : ptApart a b) : ptApart b a :=
  axU4 b a a a b b (segGt_symm_left h) (axU1 b a a)

/-- Any segment strictly greater than another has apart endpoints. -/
theorem ptApart_of_segGt {a b c d : Point} (h : segGt a b c d) : ptApart a b :=
  axU4 a b c d a a h (axU1 a c d)

/-- Any apart pair has length strictly greater than any null segment. -/
theorem segGt_null_of_ptApart {a b c : Point} (h : ptApart a b) : segGt a b c c :=
  axU4 a b a a c c h (axU1 c a a)

/-- Segment congruence preserves endpoint apartness. -/
theorem ptApart_of_segCong {a b c d : Point} (h : ptApart a b) (hc : segCong a b c d) :
    ptApart c d :=
  axU4 c d a a c c (segGt_of_cong_left hc h) (axU1 c a a)

/-- Point equivalence is reflexive. -/
theorem ptEquiv_refl (a : Point) : ptEquiv a a :=
  not_ptApart_self a

/-- Point equivalence is symmetric. -/
theorem ptEquiv_symm {a b : Point} (h : ptEquiv a b) : ptEquiv b a :=
  fun hba ↦ h (ptApart_symm hba)

/-- Point equivalence is transitive. -/
theorem ptEquiv_trans {a b c : Point} (h1 : ptEquiv a b) (h2 : ptEquiv b c) : ptEquiv a c :=
  fun hac ↦ (axC1 a c b hac).elim h1 (fun hcb ↦ h2 (ptApart_symm hcb))

/-- Equivalent points determine congruent segments with any third point. -/
theorem segCong_of_ptEquiv_left {a a' b : Point} (h : ptEquiv a a') : segCong a b a' b := by
  rw [segCong_iff_ge]
  refine ⟨fun hgt ↦ h (ptApart_symm (axU3 b a' a (segGt_symm_right hgt))),
          fun hgt ↦ h (axU3 b a a' (segGt_symm_right hgt))⟩

/-- Equivalent endpoints determine congruent segments. -/
theorem segCong_of_ptEquiv {a a' b b' : Point}
    (ha : ptEquiv a a') (hb : ptEquiv b b') : segCong a b a' b' :=
  segCong_trans (segCong_of_ptEquiv_left ha)
    (segCong_swap_right (segCong_swap_left (segCong_of_ptEquiv_left hb)))

/-- Point equivalence characterizes congruence to a null segment. -/
theorem ptEquiv_iff_segCong_null {a b c : Point} : ptEquiv a b ↔ segCong a b c c := by
  constructor
  · intro h
    exact segCong_trans (segCong_of_ptEquiv_left h) (segCong_null b c)
  · intro hc hab
    exact not_ptApart_self c (ptApart_of_segCong hab hc)

/-- Substitution of point equivalence into `segGt`. -/
theorem segGt_congr {a b c d a' b' c' d' : Point}
    (ha : ptEquiv a a') (hb : ptEquiv b b') (hc : ptEquiv c c') (hd : ptEquiv d d')
    (h : segGt a b c d) : segGt a' b' c' d' :=
  segGt_of_cong_right (segGt_of_cong_left (segCong_of_ptEquiv ha hb) h)
    (segCong_of_ptEquiv hc hd)

/-- Substitution of point equivalence into `segGe`. -/
theorem segGe_congr {a b c d a' b' c' d' : Point}
    (ha : ptEquiv a a') (hb : ptEquiv b b') (hc : ptEquiv c c') (hd : ptEquiv d d')
    (h : segGe a b c d) : segGe a' b' c' d' :=
  fun hgt ↦ h (segGt_congr (ptEquiv_symm hc) (ptEquiv_symm hd)
    (ptEquiv_symm ha) (ptEquiv_symm hb) hgt)

/-- Substitution of point equivalence into `segCong`. -/
theorem segCong_congr {a b c d a' b' c' d' : Point}
    (ha : ptEquiv a a') (hb : ptEquiv b b') (hc : ptEquiv c c') (hd : ptEquiv d d')
    (h : segCong a b c d) : segCong a' b' c' d' :=
  segCong_trans (segCong_symm (segCong_of_ptEquiv ha hb))
    (segCong_trans h (segCong_of_ptEquiv hc hd))

/-- Substitution of point equivalence into `ptApart`. -/
theorem ptApart_congr {a b a' b' : Point}
    (ha : ptEquiv a a') (hb : ptEquiv b b') (h : ptApart a b) : ptApart a' b' :=
  ptApart_of_segCong h (segCong_of_ptEquiv ha hb)

/-- From `¬(cd > ab)`, double-negated trichotomy yields `¬¬(ab > cd ∨ ab ≅ cd)`. -/
theorem not_not_gt_or_cong_of_ge {a b c d : Point} (h : segGe a b c d) :
    ¬¬(segGt a b c d ∨ segCong a b c d) :=
  fun hn ↦ not_not_em (segGt a b c d) fun hem ↦ hem.elim
    (fun hgt ↦ hn (Or.inl hgt))
    (fun hngt ↦ hn (Or.inr ((segCong_iff_ge a b c d).2 ⟨h, hngt⟩)))

/-! ### Leftness, Collinearity, and Line Intersection Unicity -/

/-- Second cyclic permutation of `left`: `left a b c → left c a b`. -/
theorem left_cycle₂ {a b c : Point} (h : left a b c) : left c a b :=
  axU7 b c a (axU7 a b c h)

/-- First two points of `left a b c` are apart. -/
theorem left_ptApart₁₂ {a b c : Point} (h : left a b c) : ptApart a b :=
  axU8 c a b (left_cycle₂ h)

/-- First and third points of `left a b c` are apart. -/
theorem left_ptApart₁₃ {a b c : Point} (h : left a b c) : ptApart a c :=
  ptApart_symm (axU8 b c a (axU7 a b c h))

/-- Last two points of `left a b c` are apart. -/
theorem left_ptApart₂₃ {a b c : Point} (h : left a b c) : ptApart b c :=
  axU8 a b c h

/-- Symmetry of point-segment apartness in the segment endpoints. -/
theorem ptSegApart_swap₂₃ {a b c : Point} (h : ptSegApart a b c) : ptSegApart a c b :=
  Or.symm h

/-- Cyclic permutation of point-segment apartness: `a # bc → b # ca`. -/
theorem ptSegApart_cycle {a b c : Point} (h : ptSegApart a b c) : ptSegApart b c a :=
  h.elim (fun h1 ↦ Or.inl (axU7 a b c h1)) (fun h2 ↦ Or.inr (left_cycle₂ h2))

/-- Swapping the first two arguments of point-segment apartness. -/
theorem ptSegApart_swap₁₂ {a b c : Point} (h : ptSegApart a b c) : ptSegApart b a c :=
  ptSegApart_swap₂₃ (ptSegApart_cycle h)

/-- Swapping the first and third arguments of point-segment apartness. -/
theorem ptSegApart_swap₁₃ {a b c : Point} (h : ptSegApart a b c) : ptSegApart c b a :=
  ptSegApart_swap₂₃ (ptSegApart_cycle (ptSegApart_cycle h))

/-- Second cyclic permutation of point-segment apartness: `a # bc → c # ab`. -/
theorem ptSegApart_cycle₂ {a b c : Point} (h : ptSegApart a b c) : ptSegApart c a b :=
  ptSegApart_cycle (ptSegApart_cycle h)

/-- Pairwise apartness from `a # bc`: `a # b`. -/
theorem ptSegApart_ptApart₁₂ {a b c : Point} (h : ptSegApart a b c) : ptApart a b :=
  h.elim left_ptApart₁₂ left_ptApart₁₃

/-- Pairwise apartness from `a # bc`: `a # c`. -/
theorem ptSegApart_ptApart₁₃ {a b c : Point} (h : ptSegApart a b c) : ptApart a c :=
  h.elim left_ptApart₁₃ left_ptApart₁₂

/-- Pairwise apartness from `a # bc`: `b # c`. -/
theorem ptSegApart_ptApart₂₃ {a b c : Point} (h : ptSegApart a b c) : ptApart b c :=
  h.elim left_ptApart₂₃ (fun h' ↦ ptApart_symm (left_ptApart₂₃ h'))

/-- Collinearity is invariant under swapping the last two arguments. -/
theorem col_swap₂₃ {a b c : Point} (h : col a b c) : col a c b :=
  fun h' ↦ h (ptSegApart_swap₂₃ h')

/-- Collinearity is invariant under cyclic permutation: `col a b c → col b c a`. -/
theorem col_cycle {a b c : Point} (h : col a b c) : col b c a :=
  fun h' ↦ h (ptSegApart_cycle₂ h')

/-- Collinearity is invariant under second cyclic permutation: `col a b c → col c a b`. -/
theorem col_cycle₂ {a b c : Point} (h : col a b c) : col c a b :=
  fun h' ↦ h (ptSegApart_cycle h')

/-- Collinearity is invariant under swapping the first two arguments. -/
theorem col_swap₁₂ {a b c : Point} (h : col a b c) : col b a c :=
  fun h' ↦ h (ptSegApart_swap₁₂ h')

/-- Collinearity is invariant under swapping the first and third arguments. -/
theorem col_swap₁₃ {a b c : Point} (h : col a b c) : col c b a :=
  fun h' ↦ h (ptSegApart_swap₁₃ h')

/-- Any triple with the first two points equal is collinear (`col a a b`). -/
theorem col_self₁₂ (a b : Point) : col a a b :=
  fun h ↦ not_ptApart_self a (ptSegApart_ptApart₁₂ h)

/-- Any triple with the last two points equal is collinear (`col a b b`). -/
theorem col_self₂₃ (a b : Point) : col a b b :=
  fun h ↦ not_ptApart_self b (ptSegApart_ptApart₂₃ h)

/-- Any triple with the outer two points equal is collinear (`col a b a`). -/
theorem col_self₁₃ (a b : Point) : col a b a :=
  fun h ↦ not_ptApart_self a (ptSegApart_ptApart₁₃ h)

/-- Anti-symmetry of `left`: a point cannot lie on both sides of the same segment. -/
theorem left_not_swap {a b c : Point} (h1 : left a b c) (h2 : left a c b) : False := by
  obtain ⟨x, hcol, hbet⟩ := axC2 b c a a h1 h2
  have hx : left x b c := axU12 b c a a x h1 h1 hbet
  exact hcol (Or.inl (axU7 x b c hx))

/-- Leftness is invariant under point equivalence in the first argument. -/
theorem left_of_ptEquiv₁ {a a' b c : Point} (heq : ptEquiv a a') (h : left a b c) :
    left a' b c := by
  have hbet : bet a a' a :=
    ⟨col_self₁₃ a a',
     fun hgt ↦ heq (ptApart_of_segGt hgt),
     fun hgt ↦ heq (ptApart_symm (ptApart_of_segGt hgt))⟩
  exact axU12 b c a a a' h h hbet

/-- Substitution of point equivalence into `left`. -/
theorem left_congr {a b c a' b' c' : Point}
    (ha : ptEquiv a a') (hb : ptEquiv b b') (hc : ptEquiv c c')
    (h : left a b c) : left a' b' c' :=
  axU7 c' a' b' (left_of_ptEquiv₁ hc (axU7 b' c a' (left_of_ptEquiv₁ hb
    (axU7 a' b c (left_of_ptEquiv₁ ha h)))))

/-- Substitution of point equivalence into `ptSegApart`. -/
theorem ptSegApart_congr {a b c a' b' c' : Point}
    (ha : ptEquiv a a') (hb : ptEquiv b b') (hc : ptEquiv c c')
    (h : ptSegApart a b c) : ptSegApart a' b' c' :=
  h.elim (fun h1 ↦ Or.inl (left_congr ha hb hc h1))
    (fun h2 ↦ Or.inr (left_congr ha hc hb h2))

/-- Substitution of point equivalence into `col`. -/
theorem col_congr {a b c a' b' c' : Point}
    (ha : ptEquiv a a') (hb : ptEquiv b b') (hc : ptEquiv c c')
    (h : col a b c) : col a' b' c' :=
  fun h' ↦ h (ptSegApart_congr (ptEquiv_symm ha) (ptEquiv_symm hb) (ptEquiv_symm hc) h')

/-- Substitution of point equivalence into `bet`. -/
theorem bet_congr {a b c a' b' c' : Point}
    (ha : ptEquiv a a') (hb : ptEquiv b b') (hc : ptEquiv c c')
    (h : bet a b c) : bet a' b' c' :=
  ⟨col_congr ha hb hc h.1,
   segGe_congr ha hc ha hb h.2.1,
   segGe_congr ha hc hb hc h.2.2⟩

/-- Substitution of point equivalence into `sbet`. -/
theorem sbet_congr {a b c a' b' c' : Point}
    (ha : ptEquiv a a') (hb : ptEquiv b b') (hc : ptEquiv c c')
    (h : sbet a b c) : sbet a' b' c' :=
  ⟨bet_congr ha hb hc h.1, ptApart_congr ha hb h.2.1, ptApart_congr hb hc h.2.2⟩

/-- Substitution of point equivalence into `out`. -/
theorem out_congr {p a b p' a' b' : Point}
    (hp : ptEquiv p p') (ha : ptEquiv a a') (hb : ptEquiv b b')
    (h : out p a b) : out p' a' b' :=
  ⟨ptApart_congr hp ha h.1, ptApart_congr hp hb h.2.1,
   fun ⟨h1, h2⟩ ↦ h.2.2 ⟨fun hb1 ↦ h1 (bet_congr hp ha hb hb1),
     fun hb2 ↦ h2 (bet_congr hp hb ha hb2)⟩⟩

/-- Transitivity of collinearity through two apart points: `a # b → Col(a, b, c) → Col(a, b, d) →
Col(a, c, d)`. -/
theorem col_trans {a b c d : Point}
    (hab : ptApart a b) (hc : col a b c) (hd : col a b d) : col a c d := by
  intro hacd
  have h1 : ptSegApart d a c := ptSegApart_cycle₂ hacd
  have h2 : ptSegApart b a c := axU13 d a c b h1 (ptApart_symm hab) (col_swap₁₃ (col_swap₂₃ hd))
  exact hc (ptSegApart_swap₁₂ h2)

/-- Transitivity of collinearity yielding `Col(b, c, d)`. -/
theorem col_trans₂ {a b c d : Point}
    (hab : ptApart a b) (hc : col a b c) (hd : col a b d) : col b c d :=
  col_trans (ptApart_symm hab) (col_swap₁₂ hc) (col_swap₁₂ hd)

/-- Transitivity of collinearity for three points on line `ab` (`a # b`). -/
theorem col_trans₃ {a b c d e : Point}
    (hab : ptApart a b) (hc : col a b c) (hd : col a b d) (he : col a b e) : col c d e := by
  refine (col_stable c d e).by_cases (ptApart a c) (fun hac ↦ ?_) (fun hnac ↦ ?_)
  · exact col_trans₂ hac (col_trans hab hc hd) (col_trans hab hc he)
  · exact col_congr hnac (ptEquiv_refl d) (ptEquiv_refl e) (col_trans hab hd he)

/-- Replace one endpoint `b` of `p # ab` by `c` on line `ab` with `a # c`. -/
theorem ptSegApart_replace_right {p a b c : Point}
    (hp : ptSegApart p a b) (hac : ptApart a c) (hc : col a b c) : ptSegApart p a c := by
  have hb_ap : ptSegApart b a p := ptSegApart_swap₁₃ hp
  have hc_ap : ptSegApart c a p := axU13 b a p c hb_ap (ptApart_symm hac) (col_swap₁₃ hc)
  exact ptSegApart_swap₁₃ hc_ap

/-- A point apart from a line `ab` is apart from any point on `ab`. -/
theorem ptApart_of_ptSegApart_col {p a b c : Point}
    (hp : ptSegApart p a b) (hc : col a b c) : ptApart p c := by
  have hab : ptApart a b := ptSegApart_ptApart₂₃ hp
  rcases axC1 a b c hab with hac | hbc
  · exact ptSegApart_ptApart₁₃ (ptSegApart_replace_right hp hac hc)
  · exact ptSegApart_ptApart₁₃
      (ptSegApart_replace_right (ptSegApart_swap₂₃ hp) hbc (col_swap₁₂ hc))

/-- Replacing both endpoints of a line preserves point-line apartness. -/
theorem ptSegApart_of_col_col {p a b c d : Point}
    (hp : ptSegApart p a b) (hcd : ptApart c d) (hc : col a b c) (hd : col a b d) :
    ptSegApart p c d := by
  have hab : ptApart a b := ptSegApart_ptApart₂₃ hp
  rcases axC1 a b c hab with hac | hbc
  · have hpac : ptSegApart p a c := ptSegApart_replace_right hp hac hc
    have hcad : col c a d := col_swap₁₂ (col_trans hab hc hd)
    exact ptSegApart_replace_right (ptSegApart_swap₂₃ hpac) hcd hcad
  · have hpbc : ptSegApart p b c :=
      ptSegApart_replace_right (ptSegApart_swap₂₃ hp) hbc (col_swap₁₂ hc)
    have hcbd : col c b d := col_swap₁₂ (col_trans₂ hab hc hd)
    exact ptSegApart_replace_right (ptSegApart_swap₂₃ hpbc) hcd hcbd

/-- Lemma `geo-intersection-unicity` (`main.tex`, `lem:consuni`):
two distinct lines meet in at most one point (up to point equivalence). -/
theorem geo_intersection_unicity (a b c d p q : Point)
    (hnc : ¬col a b c) (hcd : ptApart c d)
    (hp1 : col a b p) (hq1 : col a b q) (hp2 : col c d p) (hq2 : col c d q) :
    ptEquiv p q := by
  intro hpq
  apply hnc
  refine (col_stable a b c).dne_elim hnc fun habc ↦ ?_
  have hab : ptApart a b := ptSegApart_ptApart₁₂ habc
  have hpqa : col p q a := col_trans₃ hab hp1 hq1 (col_self₁₃ a b)
  have hpqb : col p q b := col_trans₃ hab hp1 hq1 (col_self₂₃ a b)
  have hpqc : col p q c := col_trans₃ hcd hp2 hq2 (col_self₁₃ c d)
  exact col_trans₃ hpq hpqa hpqb hpqc

/-! ### Betweenness Basics and Collinear Cases -/

/-- Symmetry of non-strict betweenness. -/
theorem bet_symm {a b c : Point} (h : bet a b c) : bet c b a :=
  ⟨col_swap₁₃ h.1, segGe_symm_right (segGe_symm_left h.2.2),
   segGe_symm_right (segGe_symm_left h.2.1)⟩

/-- Degenerate betweenness `B(a, a, b)`. -/
theorem bet_self_left (a b : Point) : bet a a b :=
  ⟨col_self₁₂ a b, axU1 a a b, segGe_refl a b⟩

/-- Degenerate betweenness `B(a, b, b)`. -/
theorem bet_self_right (a b : Point) : bet a b b :=
  ⟨col_self₂₃ a b, segGe_refl a b, axU1 b a b⟩

/-- `B(a, b, a)` implies `a ≡ b`. -/
theorem bet_same_outer {a b : Point} (h : bet a b a) : ptEquiv a b :=
  fun hab ↦ h.2.1 hab

/-- Antisymmetry of betweenness: `B(a, b, c)` and `B(b, a, c)` imply `a ≡ b`. -/
theorem bet_antisymm {a b c : Point} (h1 : bet a b c) (h2 : bet b a c) : ptEquiv a b := by
  intro hab
  have hgt1 : segGt a c b c :=
    segGt_symm_left (segGt_symm_right (axU6 c b a (bet_symm h1) (ptApart_symm hab)))
  have hgt2 : segGt b c a c :=
    segGt_symm_left (segGt_symm_right (axU6 c a b (bet_symm h2) hab))
  exact axU2 a c b c hgt1 hgt2

/-- Outer endpoints of `B(a, b, c)` are apart when `a # b`. -/
theorem bet_ptApart_outer_of_left {a b c : Point} (h : bet a b c) (hab : ptApart a b) :
    ptApart a c :=
  ptApart_symm (ptApart_of_segGt (axU6 c b a (bet_symm h) (ptApart_symm hab)))

/-- Outer endpoints of `B(a, b, c)` are apart when `b # c`. -/
theorem bet_ptApart_outer_of_right {a b c : Point} (h : bet a b c) (hbc : ptApart b c) :
    ptApart a c :=
  ptApart_of_segGt (axU6 a b c h hbc)

/-- Symmetry of strict betweenness. -/
theorem sbet_symm {a b c : Point} (h : sbet a b c) : sbet c b a :=
  ⟨bet_symm h.1, ptApart_symm h.2.2, ptApart_symm h.2.1⟩

/-- Outer endpoints of `SB(a, b, c)` are apart. -/
theorem sbet_ptApart_outer {a b c : Point} (h : sbet a b c) : ptApart a c :=
  bet_ptApart_outer_of_left h.1 h.2.1

/-- If `Col(u, x, y)` and `B(x, z, y)`, then `Col(u, x, z)`. -/
theorem col_of_col_bet {u x y z : Point} (hcol : col u x y) (hbet : bet x z y) : col u x z := by
  intro huxz
  have hxz : ptApart x z := ptSegApart_ptApart₂₃ huxz
  have hxy : ptApart x y := bet_ptApart_outer_of_left hbet hxz
  have hxuz : col x u z := col_trans hxy (col_cycle hcol) (col_swap₂₃ hbet.1)
  exact col_swap₁₂ hxuz huxz

/-- Theorem `Collinear Cases` (`main.tex`, `thm:colcases`):
any three collinear points satisfy a double-negated weak betweenness disjunction. -/
theorem collinear_cases (a b c : Point) (hcol : col a b c) :
    ¬¬(bet a b c ∨ bet c a b ∨ bet b c a ∨ ptEquiv a b ∨ ptEquiv a c ∨ ptEquiv b c) := by
  intro hn
  have hnb1 : ¬bet a b c := fun h ↦ hn (Or.inl h)
  have hnb2 : ¬bet c a b := fun h ↦ hn (Or.inr (Or.inl h))
  have hnb3 : ¬bet b c a := fun h ↦ hn (Or.inr (Or.inr (Or.inl h)))
  have h1 : ¬¬(segGt a b a c ∨ segGt b c a c) :=
    not_not_or_of_not_and_not fun ⟨hge1, hge2⟩ ↦ hnb1 ⟨hcol, hge1, hge2⟩
  have h2 : ¬¬(segGt c a c b ∨ segGt a b c b) :=
    not_not_or_of_not_and_not fun ⟨hge1, hge2⟩ ↦ hnb2 ⟨col_cycle₂ hcol, hge1, hge2⟩
  have h3 : ¬¬(segGt b c b a ∨ segGt c a b a) :=
    not_not_or_of_not_and_not fun ⟨hge1, hge2⟩ ↦ hnb3 ⟨col_cycle hcol, hge1, hge2⟩
  refine h1 fun o1 ↦ h2 fun o2 ↦ h3 fun o3 ↦ ?_
  rcases o1 with hab_ac | hbc_ac
  · rcases o3 with hbc_ba | hca_ba
    · have hbc_ac' : segGt b c a c := segGt_trans (segGt_symm_right hbc_ba) hab_ac
      rcases o2 with hca_cb | hab_cb
      · exact axU2 b c a c hbc_ac' (segGt_symm_left (segGt_symm_right hca_cb))
      · exact axU2 b c a b (segGt_symm_right hbc_ba) (segGt_symm_right hab_cb)
    · exact axU2 a b a c hab_ac (segGt_symm_left (segGt_symm_right hca_ba))
  · rcases o2 with hca_cb | hab_cb
    · exact axU2 b c a c hbc_ac (segGt_symm_left (segGt_symm_right hca_cb))
    · have hab_ac' : segGt a b a c := segGt_trans (segGt_symm_right hab_cb) hbc_ac
      rcases o3 with hbc_ba | hca_ba
      · exact axU2 a b b c (segGt_symm_right hab_cb) (segGt_symm_right hbc_ba)
      · exact axU2 a b a c hab_ac' (segGt_symm_left (segGt_symm_right hca_ba))

/-- Reversed inner transitivity of betweenness: `B(a, b, c) → B(a, c, d) → B(b, c, d)`. -/
theorem bet_inner_trans_right {a b c d : Point}
    (h1 : bet a b c) (h2 : bet a c d) : bet b c d :=
  bet_symm (axU9 d c b a (bet_symm h2) (bet_symm h1))

/-- Transitivity of betweenness: `B(a, b, c) → B(a, c, d) → B(a, b, d)`. -/
theorem bet_trans_left {a b c d : Point}
    (h1 : bet a b c) (h2 : bet a c d) : bet a b d := by
  have hcol_abd : col a b d := by
    intro habd
    have hab : ptApart a b := ptSegApart_ptApart₁₂ habd
    have hac : ptApart a c := bet_ptApart_outer_of_left h1 hab
    exact col_trans hac (col_swap₂₃ h1.1) h2.1 habd
  have hbcd : bet b c d := bet_inner_trans_right h1 h2
  refine (bet_stable a b d).dne_elim (collinear_cases a b d hcol_abd) fun hcases ↦ ?_
  rcases hcases with h | h | h | hab | had | hbd
  · exact h
  · -- B(d, a, b), i.e. B(b, a, d); combined with B(a, c, d) yields B(b, a, c)
    have hbac : bet b a c := axU9 b a c d (bet_symm h) h2
    exact bet_congr (ptEquiv_refl a) (bet_antisymm h1 hbac) (ptEquiv_refl d)
      (bet_self_left a d)
  · -- B(b, d, a), i.e. B(a, d, b); combined with B(a, b, c) yields B(d, b, c)
    have hdbc : bet d b c := bet_inner_trans_right (bet_symm h) h1
    have hbc_eq : ptEquiv b c := bet_antisymm hbcd (bet_symm hdbc)
    exact bet_congr (ptEquiv_refl a) (ptEquiv_symm hbc_eq) (ptEquiv_refl d) h2
  · exact bet_congr (ptEquiv_refl a) hab (ptEquiv_refl d) (bet_self_left a d)
  · have hac_eq : ptEquiv a c := bet_same_outer (bet_congr (ptEquiv_refl a) (ptEquiv_refl c)
      (ptEquiv_symm had) h2)
    have hab_eq : ptEquiv a b := bet_same_outer (bet_congr (ptEquiv_refl a) (ptEquiv_refl b)
      (ptEquiv_symm hac_eq) h1)
    exact bet_congr (ptEquiv_refl a) hab_eq (ptEquiv_refl d) (bet_self_left a d)
  · exact bet_congr (ptEquiv_refl a) (ptEquiv_symm hbd) (ptEquiv_refl d) (bet_self_right a d)

/-- Transitivity of betweenness yielding `B(a, c, d)` from `B(a, b, d)` and `B(b, c, d)`. -/
theorem bet_trans_right {a b c d : Point}
    (h1 : bet a b d) (h2 : bet b c d) : bet a c d :=
  bet_symm (bet_trans_left (bet_symm h2) (bet_symm h1))

/-- Transitivity of strict betweenness: `SB(a, b, c) → B(a, c, d) → SB(a, b, d)`. -/
theorem sbet_of_sbet_bet {a b c d : Point}
    (h1 : sbet a b c) (h2 : bet a c d) : sbet a b d :=
  ⟨bet_trans_left h1.1 h2, h1.2.1,
   bet_ptApart_outer_of_left (bet_inner_trans_right h1.1 h2) h1.2.2⟩

/-- Transitivity of strict betweenness: `B(a, b, d) → SB(b, c, d) → SB(a, c, d)`. -/
theorem sbet_of_bet_sbet {a b c d : Point}
    (h1 : bet a b d) (h2 : sbet b c d) : sbet a c d :=
  ⟨bet_trans_right h1 h2.1,
   ptApart_symm (bet_ptApart_outer_of_left (bet_symm (axU9 a b c d h1 h2.1))
     (ptApart_symm h2.2.1)),
   h2.2.2⟩

/-! ### Equilateral Triangle and Existence of Off-Line Points -/

/-- Euclid I.1: on any apart segment `ab`, there exists an equilateral triangle vertex `u`
strictly to the left of `ab`. -/
theorem exists_equilateral {a b : Point} (hab : ptApart a b) :
    ∃ u : Point, segCong a b a u ∧ segCong a b b u ∧ left u a b := by
  have hba : ptApart b a := ptApart_symm hab
  obtain ⟨u, h1, h2, hleft⟩ := axC5 a b b a hab
    ⟨b, a, segCong_refl a b, segGt_null_of_ptApart hba,
     segCong_refl b a, segGt_null_of_ptApart hab⟩
  exact ⟨u, h1, segCong_trans (segCong_swap a b) h2, hleft⟩

/-- Given two apart points `a # b`, there exists a point strictly to the left of `ab`. -/
theorem exists_left {a b : Point} (hab : ptApart a b) : ∃ u : Point, left u a b := by
  obtain ⟨u, _, _, hleft⟩ := exists_equilateral hab
  exact ⟨u, hleft⟩

/-! ### Leftness Orientation Transfer Along Lines -/

/-- If `p` is left of `bc` and `B(a, b, c)` with `a # b`, then `p` is left of `ab`. -/
theorem left_of_bet_left {p a b c : Point}
    (hp : left p b c) (hbet : bet a b c) (hab : ptApart a b) : left p a b := by
  have hpab : ptSegApart p a b :=
    ptSegApart_of_col_col (Or.inl hp) hab (col_cycle hbet.1) (col_self₁₃ b c)
  rcases hpab with h | h
  · exact h
  · exfalso
    have h1 : left a p b := left_cycle₂ h
    have h2 : left c p b := left_cycle₂ hp
    have hb : left b p b := axU12 p b a c b h1 h2 hbet
    exact col_self₁₃ b p (Or.inl hb)

/-- If `p` is left of `ab` and `B(a, b, c)` with `b # c`, then `p` is left of `bc`. -/
theorem left_of_bet_right {p a b c : Point}
    (hp : left p a b) (hbet : bet a b c) (hbc : ptApart b c) : left p b c := by
  have hpbc : ptSegApart p b c :=
    ptSegApart_of_col_col (Or.inl hp) hbc (col_self₂₃ a b) hbet.1
  rcases hpbc with h | h
  · exact h
  · exfalso
    have h1 : left a b p := axU7 p a b hp
    have h2 : left c b p := axU7 p c b h
    have hb : left b b p := axU12 b p a c b h1 h2 hbet
    exact col_self₁₂ b p (Or.inl hb)

/-- If `p` is left of `ab` and `B(a, b, c)`, then `p` is left of `ac`. -/
theorem left_of_bet_outer_left {p a b c : Point}
    (hp : left p a b) (hbet : bet a b c) : left p a c := by
  have hab : ptApart a b := left_ptApart₂₃ hp
  have hac : ptApart a c := bet_ptApart_outer_of_left hbet hab
  have hpac : ptSegApart p a c :=
    ptSegApart_of_col_col (Or.inl hp) hac (col_self₁₃ a b) hbet.1
  rcases hpac with h | h
  · exact h
  · exfalso
    have hb_left : left b p a := left_cycle₂ hp
    have hc_right : left c a p := axU7 p c a h
    obtain ⟨x, hx_pa, hx_bc⟩ := axC2 p a b c hb_left hc_right
    have hx_ab : col a b x := col_of_col_bet hbet.1 hx_bc
    have hxa : ptEquiv x a :=
      geo_intersection_unicity p a b a x a
        (fun hcol ↦ hcol (Or.inl hp)) (ptApart_symm hab) hx_pa (col_self₂₃ p a)
        (col_swap₁₂ hx_ab) (col_self₂₃ b a)
    have hbac : bet b a c := bet_congr (ptEquiv_refl b) hxa (ptEquiv_refl c) hx_bc
    exact bet_antisymm hbet hbac hab

/-- If `p` is left of `bc` and `B(a, b, c)`, then `p` is left of `ac`. -/
theorem left_of_bet_outer_right {p a b c : Point}
    (hp : left p b c) (hbet : bet a b c) : left p a c := by
  have hbc : ptApart b c := left_ptApart₂₃ hp
  have hac : ptApart a c := bet_ptApart_outer_of_right hbet hbc
  have hpac : ptSegApart p a c :=
    ptSegApart_of_col_col (Or.inl hp) hac (col_cycle hbet.1) (col_self₂₃ b c)
  rcases hpac with h | h
  · exact h
  · exfalso
    have hb_right : left b c p := axU7 p b c hp
    have ha_left : left a p c := left_cycle₂ h
    obtain ⟨x, hx_pc, hx_ab⟩ := axC2 p c a b ha_left hb_right
    have hx_bc : col c b x := col_of_col_bet (col_swap₁₃ hbet.1) (bet_symm hx_ab)
    have hxc : ptEquiv x c :=
      geo_intersection_unicity p c b c x c
        (fun hcol ↦ hcol (Or.inr hp)) hbc hx_pc (col_self₂₃ p c)
        (col_swap₁₂ hx_bc) (col_self₂₃ b c)
    have hacb : bet a c b := bet_congr (ptEquiv_refl a) hxc (ptEquiv_refl b) hx_ab
    exact bet_antisymm (bet_symm hbet) (bet_symm hacb) (ptApart_symm hbc)

/-- If `p` is left of `ac` and `B(a, b, c)` with `a # b`, then `p` is left of `ab`. -/
theorem left_of_bet_inner_left {p a b c : Point}
    (hp : left p a c) (hbet : bet a b c) (hab : ptApart a b) : left p a b := by
  have hpab : ptSegApart p a b :=
    ptSegApart_of_col_col (Or.inl hp) hab (col_self₁₃ a c) (col_swap₂₃ hbet.1)
  rcases hpab with h | h
  · exact h
  · exact False.elim (left_not_swap hp (left_of_bet_outer_right h (bet_symm hbet)))

/-- If `p` is left of `ac` and `B(a, b, c)` with `b # c`, then `p` is left of `bc`. -/
theorem left_of_bet_inner_right {p a b c : Point}
    (hp : left p a c) (hbet : bet a b c) (hbc : ptApart b c) : left p b c := by
  have hpbc : ptSegApart p b c :=
    ptSegApart_of_col_col (Or.inl hp) hbc (col_swap₂₃ hbet.1) (col_self₂₃ a c)
  rcases hpbc with h | h
  · exact h
  · exact False.elim (left_not_swap hp (left_of_bet_outer_left h (bet_symm hbet)))

/-! ### Ray-Sameness (`out`) and Auxiliary Lemmas `lem:leftout2`, `lem:outleft`,
  `lem:lefttoright` -/

/-- Reflexivity of `out` for apart points. -/
theorem out_refl {p a : Point} (hpa : ptApart p a) : out p a a :=
  ⟨hpa, hpa, fun ⟨h1, _⟩ ↦ h1 (bet_self_right p a)⟩

/-- Symmetry of `out` in its last two arguments. -/
theorem out_symm {p a b : Point} (h : out p a b) : out p b a :=
  ⟨h.2.1, h.1, fun ⟨h1, h2⟩ ↦ h.2.2 ⟨h2, h1⟩⟩

/-- `out(p, a, b)` implies collinearity `Col(p, a, b)`. -/
theorem out_col {p a b : Point} (h : out p a b) : col p a b :=
  (col_stable p a b).not_and_not_elim h.2.2 (fun hb ↦ hb.1) (fun hb ↦ col_swap₂₃ hb.1)

/-- `B(p, a, b)` with `p # a` implies `out(p, a, b)`. -/
theorem out_of_bet {p a b : Point} (hbet : bet p a b) (hpa : ptApart p a) : out p a b :=
  ⟨hpa, bet_ptApart_outer_of_left hbet hpa, fun ⟨h1, _⟩ ↦ h1 hbet⟩

/-- `SB(p, a, b)` implies `out(p, a, b)`. -/
theorem out_of_sbet {p a b : Point} (hs : sbet p a b) : out p a b :=
  out_of_bet hs.1 hs.2.1

/-- Lemma `geo-left-out` (`main.tex`, `lem:leftout2`):
replacing the endpoint `b` of `ab` by a point `c` on the same ray from `a` preserves `left`. -/
theorem geo_left_out (a b c x : Point) (hx : left x a b) (hout : out a b c) : left x a c := by
  have hxac : ptSegApart x a c :=
    ptSegApart_of_col_col (Or.inl hx) hout.2.1 (col_self₁₃ a b) (out_col hout)
  rcases hxac with h | h
  · exact h
  · exfalso
    refine false_stable.not_and_not_elim hout.2.2 (fun hbet ↦ ?_) (fun hbet ↦ ?_)
    · exact left_not_swap (left_of_bet_outer_left hx hbet) h
    · exact left_not_swap (left_of_bet_inner_left hx hbet hout.2.1) h

/-- Helper for `left_convex`: moving `x` along ray `ux` keeps `left` on `uv`. -/
private theorem left_convex_first {u v x y : Point}
    (hxu : left x u v) (hu : out u x y) : left y u v := by
  have hyv : ptSegApart y u v :=
    axU13 x u v y (Or.inl hxu) (ptApart_symm hu.2.1) (col_swap₁₃ (out_col hu))
  rcases hyv with h | h
  · exact h
  · exfalso
    obtain ⟨z, hz_uv, hz_xy⟩ := axC2 u v x y hxu h
    have hcol_uxz : col u x z := col_of_col_bet (out_col hu) hz_xy
    have hzu : ptEquiv z u :=
      geo_intersection_unicity u v x u z u
        (fun hc ↦ hc (Or.inl (axU7 x u v hxu))) (ptApart_symm hu.1) hz_uv (col_self₁₃ u v)
        (col_swap₁₂ hcol_uxz) (col_self₂₃ x u)
    have hxyu : bet x u y := bet_congr (ptEquiv_refl x) hzu (ptEquiv_refl y) hz_xy
    refine false_stable.not_and_not_elim hu.2.2 (fun h1 ↦ ?_) (fun h2 ↦ ?_)
    · exact bet_antisymm h1 hxyu hu.1
    · exact bet_antisymm h2 (bet_symm hxyu) hu.2.1

/-- Lemma `left-convex` (`main.tex`, `lem:outleft`):
moving a point `x` along a ray from `a` or `b` keeps it in the same half-plane of `ab`. -/
theorem left_convex (a b x y : Point) (hx : left x a b)
    (hout : out a x y ∨ out b x y) : left y a b := by
  rcases hout with ha | hb
  · exact left_convex_first hx ha
  · have hyv : ptSegApart y a b :=
      ptSegApart_swap₂₃ (axU13 x b a y (Or.inr hx) (ptApart_symm hb.2.1)
        (col_swap₁₃ (out_col hb)))
    rcases hyv with h | h
    · exact h
    · exact False.elim (left_not_swap hx (left_convex_first h (out_symm hb)))

/-- Lemma `strict-between-left-right` (`main.tex`, `lem:lefttoright`):
if `x` is left of `ab`, `c` lies on `ab`, and `SB(x, c, y)`, then `y` is left of `ba`. -/
theorem strict_between_left_right (a b c x y : Point)
    (hx : left x a b) (hc : col a b c) (hs : sbet x c y) : left y b a := by
  have hab : ptApart a b := left_ptApart₂₃ hx
  have hyab : ptSegApart y a b := by
    rcases axC1 a b c hab with hac | hbc
    · have hxac : ptSegApart x a c := ptSegApart_replace_right (Or.inl hx) hac hc
      have hyca : ptSegApart y c a :=
        axU13 x c a y (ptSegApart_swap₂₃ hxac) (ptApart_symm hs.2.2) (col_cycle₂ hs.1.1)
      exact ptSegApart_replace_right (ptSegApart_swap₂₃ hyca) hab (col_swap₂₃ hc)
    · have hxbc : ptSegApart x b c :=
        ptSegApart_replace_right (Or.inr hx) hbc (col_swap₁₂ hc)
      have hycb : ptSegApart y c b :=
        axU13 x c b y (ptSegApart_swap₂₃ hxbc) (ptApart_symm hs.2.2) (col_cycle₂ hs.1.1)
      exact ptSegApart_swap₂₃ (ptSegApart_replace_right (ptSegApart_swap₂₃ hycb)
        (ptApart_symm hab) (col_cycle hc))
  rcases hyab with h | h
  · exfalso
    exact hc (Or.inl (axU7 c a b (axU12 a b x y c hx h hs.1)))
  · exact h

/-! ### Outer Betweenness Transitivity and Strict Outer Pasch -/

/-- Outer transitivity of betweenness: `B(a, b, c) ∧ B(b, c, d) ∧ b # c → B(a, b, d)`. -/
theorem bet_outer_trans_left {a b c d : Point}
    (h1 : bet a b c) (h2 : bet b c d) (hbc : ptApart b c) : bet a b d := by
  have hcol_abd : col a b d := col_swap₁₂ (col_trans hbc (col_cycle h1.1) h2.1)
  refine (bet_stable a b d).dne_elim (collinear_cases a b d hcol_abd) fun hcases ↦ ?_
  rcases hcases with h | h | h | hab | had | hbd
  · exact h
  · -- B(d, a, b), i.e. B(b, a, d)
    refine (bet_stable a b d).by_cases (ptApart a b) (fun hab ↦ ?_) (fun hnab ↦ ?_)
    · obtain ⟨p, hp⟩ := exists_left hbc
      have hp_ab : left p a b := left_of_bet_left hp h1 hab
      have hp_db : left p d b := left_of_bet_outer_right hp_ab h
      have hp_bd : left p b d := left_of_bet_outer_left hp h2
      exact False.elim (left_not_swap hp_bd hp_db)
    · exact bet_congr (ptEquiv_refl a) hnab (ptEquiv_refl d) (bet_self_left a d)
  · -- B(b, d, a), i.e. B(a, d, b)
    have hdbc : bet d b c := bet_inner_trans_right (bet_symm h) h1
    exact False.elim (bet_antisymm h2 (bet_symm hdbc) hbc)
  · exact bet_congr (ptEquiv_refl a) hab (ptEquiv_refl d) (bet_self_left a d)
  · have hgt : segGt a c a b := axU6 a b c h1 hbc
    have hge : segGe a b a c :=
      segGe_symm_left (segGe_symm_right (bet_congr (ptEquiv_refl b) (ptEquiv_refl c)
        (ptEquiv_symm had) h2).2.2)
    exact False.elim (hge hgt)
  · have hbc_eq : ptEquiv b c :=
      bet_same_outer (bet_congr (ptEquiv_refl b) (ptEquiv_refl c) (ptEquiv_symm hbd) h2)
    exact False.elim (hbc_eq hbc)

/-- Outer transitivity of betweenness yielding `B(a, c, d)`. -/
theorem bet_outer_trans_right {a b c d : Point}
    (h1 : bet a b c) (h2 : bet b c d) (hbc : ptApart b c) : bet a c d :=
  bet_symm (bet_outer_trans_left (bet_symm h2) (bet_symm h1) (ptApart_symm hbc))

/-- Two points extending the same ray `q # a` lie on the same ray from `a`. -/
theorem out_of_same_ray {q a x y : Point}
    (hqa : ptApart q a) (hx : bet q a x) (hy : bet q a y)
    (hax : ptApart a x) (hay : ptApart a y) : out a x y := by
  refine ⟨hax, hay, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hcol : col a x y := col_trans₂ hqa hx.1 hy.1
  refine collinear_cases a x y hcol fun hcases ↦ ?_
  rcases hcases with h | h | h | hax' | hay' | hxy'
  · exact h1 h
  · -- B(y, a, x)
    obtain ⟨p, hp⟩ := exists_left hqa
    have hpax : left p a x := left_of_bet_right hp hx hax
    have hpay : left p a y := left_of_bet_right hp hy hay
    have hpya : left p y a := left_of_bet_left hpax h (ptApart_symm hay)
    exact left_not_swap hpay hpya
  · exact h2 (bet_symm h)
  · exact hax' hax
  · exact hay' hay
  · exact h1 (bet_congr (ptEquiv_refl a) (ptEquiv_refl x) hxy' (bet_self_right a x))

/-- Transitivity of `out`. -/
theorem out_trans {p a b c : Point} (h1 : out p a b) (h2 : out p b c) : out p a c := by
  refine ⟨h1.1, h2.2.1, fun ⟨hnb1, hnb2⟩ ↦ ?_⟩
  refine false_stable.not_and_not_elim h1.2.2 (fun hab ↦ ?_) (fun hba ↦ ?_)
  · refine false_stable.not_and_not_elim h2.2.2 (fun hbc ↦ ?_) (fun hcb ↦ ?_)
    · exact hnb1 (bet_trans_left hab hbc)
    · have hcol : col p a c := col_trans h1.2.1 (col_swap₂₃ (out_col h1)) (out_col h2)
      refine collinear_cases p a c hcol fun hc ↦ ?_
      rcases hc with h | h | h | hpa | hpc | hac
      · exact hnb1 h
      · -- B(c, p, a)
        have hcpb : bet c p b := bet_outer_trans_left h hab h1.1
        exact bet_antisymm hcb hcpb h2.2.1
      · exact hnb2 (bet_symm h)
      · exact hpa h1.1
      · exact hpc h2.2.1
      · exact hnb1 (bet_congr (ptEquiv_refl p) (ptEquiv_refl a) hac (bet_self_right p a))
  · refine false_stable.not_and_not_elim h2.2.2 (fun hbc ↦ ?_) (fun hcb ↦ ?_)
    · have hcol : col p a c := col_trans h1.2.1 (col_swap₂₃ (out_col h1)) (out_col h2)
      refine collinear_cases p a c hcol fun hc ↦ ?_
      rcases hc with h | h | h | hpa | hpc | hac
      · exact hnb1 h
      · -- B(c, p, a) and B(p, b, a) yield B(b, p, c)
        have hbpc : bet b p c := bet_inner_trans_right (bet_symm hba) (bet_symm h)
        exact bet_antisymm hbc hbpc h1.2.1
      · exact hnb2 (bet_symm h)
      · exact hpa h1.1
      · exact hpc h2.2.1
      · exact hnb1 (bet_congr (ptEquiv_refl p) (ptEquiv_refl a) hac (bet_self_right p a))
    · exact hnb2 (bet_trans_left hcb hba)

/-- Two points strictly on the same side of a line `ab` from a common origin `p` on `ab`
lie on the same ray from `p` when collinear with `p`. -/
theorem out_of_left_col {p a b x y : Point}
    (hx : left x a b) (hy : left y a b) (hp : col a b p) (hcol : col p x y) : out p x y := by
  have hpx : ptApart p x := ptApart_symm (ptApart_of_ptSegApart_col (Or.inl hx) hp)
  have hpy : ptApart p y := ptApart_symm (ptApart_of_ptSegApart_col (Or.inl hy) hp)
  refine ⟨hpx, hpy, fun ⟨h1, h2⟩ ↦ ?_⟩
  refine collinear_cases p x y hcol fun hc ↦ ?_
  rcases hc with h | h | h | hpx' | hpy' | hxy'
  · exact h1 h
  · -- B(y, p, x)
    have hp_left : left p a b := axU12 a b y x p hy hx h
    exact hp (Or.inl (axU7 p a b hp_left))
  · exact h2 (bet_symm h)
  · exact hpx' hpx
  · exact hpy' hpy
  · exact h1 (bet_congr (ptEquiv_refl p) (ptEquiv_refl x) hxy' (bet_self_right p x))

/-- Plane separation upgraded to strict betweenness. -/
theorem exists_col_sbet_of_opposite_sides {a b u v : Point}
    (hu : left u a b) (hv : left v b a) : ∃ x : Point, col a b x ∧ sbet u x v := by
  obtain ⟨x, hx_col, hx_bet⟩ := axC2 a b u v hu hv
  have hux : ptApart u x := ptApart_of_ptSegApart_col (Or.inl hu) hx_col
  have hvx : ptApart v x := ptApart_of_ptSegApart_col (Or.inr hv) hx_col
  exact ⟨x, hx_col, hx_bet, hux, ptApart_symm hvx⟩

/-- Helper for strict outer Pasch when `left x b q` holds. -/
private theorem outer_pasch_strict_left {a b c x q : Point}
    (hx : left x b q) (hbc : sbet b q c) (hqa : sbet q x a) :
    ∃ p : Point, sbet b x p ∧ sbet c p a := by
  have hqxb : left q x b := left_cycle₂ hx
  have habx : left a b x :=
    strict_between_left_right x b x q a hqxb (col_self₁₃ x b) hqa
  have hcxb : left c x b :=
    left_convex x b q c hqxb (Or.inr (out_of_sbet hbc))
  obtain ⟨p, hp_bx, hp_ac⟩ := exists_col_sbet_of_opposite_sides habx hcxb
  have hpa_c : sbet c p a := sbet_symm hp_ac
  -- Show B(b, x, p) via opposite sides of line qa.
  have hbq_x : left b q x := axU7 x b q hx
  have hbq_a : left b q a := geo_left_out q x a b hbq_x (out_of_sbet hqa)
  have hca_q : left c a q :=
    strict_between_left_right q a q b c hbq_a (col_self₁₃ q a) hbc
  have hpa_q : left p a q :=
    left_convex a q c p hca_q (Or.inl (out_symm (out_of_sbet hp_ac)))
  obtain ⟨x', hx'_qa, hx'_bp⟩ := exists_col_sbet_of_opposite_sides hbq_a hpa_q
  have hbp : ptApart b p := sbet_ptApart_outer hx'_bp
  have hx_eq : ptEquiv x' x := by
    have hnc : ¬col q a b := fun h ↦ h (Or.inl (axU7 b q a hbq_a))
    exact geo_intersection_unicity q a b p x' x hnc hbp
      hx'_qa (col_swap₂₃ hqa.1.1) (col_swap₂₃ hx'_bp.1.1) (col_swap₂₃ hp_bx)
  exact ⟨p, sbet_congr (ptEquiv_refl b) hx_eq (ptEquiv_refl p) hx'_bp, hpa_c⟩

/-- Theorem `outer-pasch-strict` (`main.tex`, `lem:SOP`):
strict outer Pasch theorem. -/
theorem outer_pasch_strict (a b c x q : Point)
    (hx : ptSegApart x b q) (hbc : sbet b q c) (hqa : sbet q x a) :
    ∃ p : Point, sbet b x p ∧ sbet c p a := by
  rcases hx with hleft | hright
  · exact outer_pasch_strict_left hleft hbc hqa
  · -- Symmetric orientation: `left x q b`.
    have hqbx : left q b x := axU7 x q b hright
    have haxb : left a x b :=
      strict_between_left_right b x x q a hqbx (col_self₂₃ b x) hqa
    have hcbx : left c b x :=
      left_convex b x q c hqbx (Or.inl (out_of_sbet hbc))
    obtain ⟨p, hp_xb, hp_ca⟩ := exists_col_sbet_of_opposite_sides hcbx haxb
    have hbaq : left b a q :=
      left_cycle₂ (left_convex q b x a hright (Or.inl (out_of_sbet hqa)))
    have hcq_a : left c q a :=
      strict_between_left_right a q q b c hbaq (col_self₂₃ a q) hbc
    have hpq_a : left p q a :=
      left_convex q a c p hcq_a (Or.inr (out_symm (out_of_sbet (sbet_symm hp_ca))))
    obtain ⟨x', hx'_aq, hx'_bp⟩ := exists_col_sbet_of_opposite_sides hbaq hpq_a
    have hbp : ptApart b p := sbet_ptApart_outer hx'_bp
    have hx_eq : ptEquiv x' x := by
      have hnc : ¬col a q b := fun h ↦ h (Or.inl (axU7 b a q hbaq))
      exact geo_intersection_unicity a q b p x' x hnc hbp
        hx'_aq (col_cycle₂ hqa.1.1) (col_swap₂₃ hx'_bp.1.1) (col_swap₂₃ hp_xb)
    exact ⟨p, sbet_congr (ptEquiv_refl b) hx_eq (ptEquiv_refl p) hx'_bp, hp_ca⟩

end Papers.arxiv_2112_11182

end
