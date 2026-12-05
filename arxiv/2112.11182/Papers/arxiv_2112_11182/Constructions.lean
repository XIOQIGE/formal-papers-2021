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

public import Papers.arxiv_2112_11182.OrderAndBetweenness

/-!
# Segment Constructions, Midpoints, Angle Congruence, and Euclid I.4–I.27

This module proves segment addition and subtraction, segment extension (`geo_extend_exists`),
inner five-segment, midpoint construction (`euclid_prop10`), vertical angles
(`vert_angles_congruent`), the equivalence-relation and SAS theory of angle congruence
(`euclid_prop4`, `euclid_prop5`, `euclid_prop6`), and alternate-interior-angle parallelism
(`euclid_prop27`), all constructively without classical choice.

## Main results

* `geo_extend_exists`: segment extension (`lem:SE`).
* `euclid_prop4`: SAS triangle congruence (`thm:E4`).
* `euclid_prop5`: Pons Asinorum (`thm:E5`).
* `euclid_prop6`: converse of Pons Asinorum (`thm:E6`).
* `euclid_prop10`: segment bisection (`thm:E10`).
* `vert_angles_congruent`: vertical angles congruence (`thm:E15`).
* `euclid_prop27`: alternate interior angles imply parallelism (`thm:E27`).
-/

public section

namespace Papers.arxiv_2112_11182

universe u

variable {Point : Type u} [ConstructiveEuclideanPlane Point]

open ConstructiveGeoSpace ConstructiveEuclideanPlane

/-! ### Segment Addition, Subtraction, Uniqueness, and Extension (`lem:SE`) -/

/-- Segment addition: congruent subsegments along betweenness triples yield congruent totals. -/
theorem seg_add {a b c a' b' c' : Point}
    (h1 : bet a b c) (h2 : bet a' b' c')
    (hab : segCong a b a' b') (hbc : segCong b c b' c') : segCong a c a' c' := by
  refine (segCong_stable a c a' c').by_cases (ptApart a b) (fun hap ↦ ?_) (fun hnap ↦ ?_)
  · exact segCong_swap_right (segCong_swap_left
      (axU10 a b c a a' b' c' a' hap h1 h2 hab hbc (segCong_null a a')
        (segCong_swap_right (segCong_swap_left hab))))
  · have ha'b' : ptEquiv a' b' := fun h ↦ hnap (ptApart_of_segCong h (segCong_symm hab))
    exact segCong_congr (ptEquiv_symm hnap) (ptEquiv_refl c) (ptEquiv_symm ha'b')
      (ptEquiv_refl c') hbc

/-- Segment subtraction: congruent totals and first subsegments yield congruent remainders. -/
theorem seg_sub {a b c a' b' c' : Point}
    (h1 : bet a b c) (h2 : bet a' b' c')
    (hab : segCong a b a' b') (hac : segCong a c a' c') : segCong b c b' c' := by
  refine (segCong_stable b c b' c').by_cases (ptApart a c) (fun hap ↦ ?_) (fun hnap ↦ ?_)
  · have ha'c' : ptApart a' c' := ptApart_of_segCong hap hac
    obtain ⟨r, hrc, hbr, hpr⟩ := axC4 c a a c (ptApart_symm hap) (bet_self_left a c)
    obtain ⟨s, hsc, hbs, hps⟩ := axC4 c' a' a' c' (ptApart_symm ha'c') (bet_self_left a' c')
    have hra : ptApart r a := ptApart_symm (hpr hap)
    have hrab : bet r a b := axU9 r a b c (bet_symm hbr) h1
    have hsa'b' : bet s a' b' := axU9 s a' b' c' (bet_symm hbs) h2
    have hras : segCong r a s a' :=
      segCong_swap_right (segCong_swap_left (segCong_trans hrc (segCong_trans hac
        (segCong_symm hsc))))
    have hrbs : segCong r b s b' := seg_add hrab hsa'b' hras hab
    exact segCong_swap_right (segCong_swap_left
      (axU10 r a c b s a' c' b' hra (bet_symm hbr) (bet_symm hbs) hras hac hrbs hab))
  · have ha'c' : ptEquiv a' c' := fun h ↦ hnap (ptApart_of_segCong h (segCong_symm hac))
    have hab_eq : ptEquiv a b :=
      bet_same_outer (bet_congr (ptEquiv_refl a) (ptEquiv_refl b) (ptEquiv_symm hnap) h1)
    have ha'b'_eq : ptEquiv a' b' :=
      bet_same_outer (bet_congr (ptEquiv_refl a') (ptEquiv_refl b') (ptEquiv_symm ha'c') h2)
    exact segCong_congr hab_eq hnap ha'b'_eq ha'c' (segCong_null a a')

/-- Order comparison along a ray: if `B(q, a, x)`, `B(q, a, y)`, `q # a`, and `ay ≥ ax`,
then `B(a, x, y)`. -/
theorem bet_of_same_ray_ge {q a x y : Point}
    (hqa : ptApart q a) (hx : bet q a x) (hy : bet q a y) (hge : segGe a y a x) :
    bet a x y := by
  refine (bet_stable a x y).by_cases (ptApart a x) (fun hax ↦ ?_) (fun hnax ↦ ?_)
  · refine (bet_stable a x y).by_cases (ptApart a y) (fun hay ↦ ?_) (fun hnay ↦ ?_)
    · have hout : out a x y := out_of_same_ray hqa hx hy hax hay
      refine (bet_stable a x y).not_and_not_elim hout.2.2 (fun h ↦ h) (fun hyx ↦ ?_)
      refine (bet_stable a x y).by_cases (ptApart y x) (fun hyx_ap ↦ ?_) (fun hyx_eq ↦ ?_)
      · exact False.elim (hge (axU6 a y x hyx hyx_ap))
      · exact bet_congr (ptEquiv_refl a) hyx_eq (ptEquiv_refl y) (bet_self_right a y)
    · have hgt : segGt a x a y :=
        segGt_of_cong_right (segGt_null_of_ptApart (c := a) hax)
          (segCong_symm ((ptEquiv_iff_segCong_null (c := a)).1 hnay))
      exact False.elim (hge hgt)
  · exact bet_congr (ptEquiv_refl a) hnax (ptEquiv_refl y) (bet_self_left a y)

/-- Uniqueness of segment construction along a ray. -/
theorem seg_unique_on_ray {q a x y : Point}
    (hqa : ptApart q a) (hx : bet q a x) (hy : bet q a y) (hcong : segCong a x a y) :
    ptEquiv x y := by
  have hge := (segCong_iff_ge a x a y).1 hcong
  have h1 : bet a x y := bet_of_same_ray_ge hqa hx hy hge.2
  have h2 : bet a y x := bet_of_same_ray_ge hqa hy hx hge.1
  exact bet_antisymm (bet_symm h2) (bet_symm h1)

/-- Transport a segment `bc` to a segment starting at `a` when `a # b` (Euclid I.2 core). -/
private theorem seg_transport_apart {a b c : Point} (hab : ptApart a b) :
    ∃ x : Point, segCong a x b c := by
  obtain ⟨p, hpab, hpbc, hleft⟩ := exists_equilateral hab
  have hpb : ptApart p b := left_ptApart₁₃ hleft
  have hpa : ptApart p a := left_ptApart₁₂ hleft
  obtain ⟨u, hbu, hpbu, _⟩ := axC4 p b b c hpb (bet_self_left b c)
  obtain ⟨r, hpr, hapr, hpr_ap⟩ := axC4 a p p a (ptApart_symm hpa) (bet_self_left p a)
  have hrp : ptApart r p := ptApart_symm (hpr_ap hpa)
  obtain ⟨v, hpv, hrpv, _⟩ := axC4 r p p u hrp (bet_self_left p u)
  have hpu_ge_pb : segGe p u p b := hpbu.2.1
  have hpv_ge_pa : segGe p v p a :=
    segGe_of_cong_right (segGe_of_cong_left (segCong_symm hpv) hpu_ge_pb)
      (segCong_trans (segCong_swap_left (segCong_symm hpbc)) (segCong_swap_right hpab))
  have hpav : bet p a v := bet_of_same_ray_ge hrp (bet_symm hapr) hrpv hpv_ge_pa
  have hpa_pb : segCong p a p b :=
    segCong_swap_right (segCong_swap_left (segCong_trans (segCong_symm hpab) hpbc))
  have hav_bu : segCong a v b u := seg_sub hpav hpbu hpa_pb hpv
  exact ⟨v, segCong_trans hav_bu hbu⟩

/-- Theorem `geo-extend-exists` (`main.tex`, `lem:SE`):
from any ray `q # a`, any segment `bc` can be laid off past `a`. -/
theorem geo_extend_exists (q a b c : Point) (hqa : ptApart q a) :
    ∃ x : Point, bet q a x ∧ segCong a x b c := by
  rcases axC1 q a b hqa with hqb | hab
  · obtain ⟨y, hqy⟩ := seg_transport_apart hqb
    obtain ⟨z, haz⟩ := seg_transport_apart (ptApart_symm hqa) (c := y)
    obtain ⟨x, hax, hqax, _⟩ := axC4 q a a z hqa (bet_self_left a z)
    exact ⟨x, hqax, segCong_trans hax (segCong_trans haz hqy)⟩
  · obtain ⟨y, hay⟩ := seg_transport_apart hab
    obtain ⟨x, hax, hqax, _⟩ := axC4 q a a y hqa (bet_self_left a y)
    exact ⟨x, hqax, segCong_trans hax hay⟩

/-- Strict segment extension when `b # c`. -/
theorem exists_sbet_cong_extend {q a b c : Point} (hqa : ptApart q a) (hbc : ptApart b c) :
    ∃ x : Point, sbet q a x ∧ segCong a x b c := by
  obtain ⟨x, hbet, hcong⟩ := geo_extend_exists q a b c hqa
  exact ⟨x, ⟨hbet, hqa, ptApart_of_segCong hbc (segCong_symm hcong)⟩, hcong⟩

/-- Euclid I.3: cutting off a segment `cd` from a non-strictly greater segment `ab`. -/
theorem exists_bet_cong {a b c d : Point} (hab : ptApart a b) (hge : segGe a b c d) :
    ∃ x : Point, bet a x b ∧ segCong a x c d := by
  obtain ⟨q, hbaq, hqa_cong⟩ := geo_extend_exists b a a b (ptApart_symm hab)
  have hqa : ptApart q a := ptApart_symm (ptApart_of_segCong hab (segCong_symm hqa_cong))
  obtain ⟨x, hqax, hax⟩ := geo_extend_exists q a c d hqa
  have hab_ge_ax : segGe a b a x := segGe_of_cong_right hge (segCong_symm hax)
  exact ⟨x, bet_of_same_ray_ge hqa hqax (bet_symm hbaq) hab_ge_ax, hax⟩

/-- Strict Euclid I.3: cutting off a strictly smaller non-null segment `cd` from `ab`. -/
theorem exists_sbet_cong {a b c d : Point}
    (hcd : ptApart c d) (hgt : segGt a b c d) :
    ∃ x : Point, sbet a x b ∧ segCong a x c d := by
  have hab : ptApart a b := ptApart_of_segGt hgt
  obtain ⟨x, hbet, hax⟩ := exists_bet_cong hab (axU2 a b c d hgt)
  have hax_ap : ptApart a x := ptApart_of_segCong hcd (segCong_symm hax)
  have hxb_ap : ptApart x b :=
    ptApart_symm (axU3 a b x (segGt_symm_left (segGt_of_cong_right hgt (segCong_symm hax))))
  exact ⟨x, ⟨hbet, hax_ap, hxb_ap⟩, hax⟩

/-- Construct a point `x` on ray `pa` at distance `cd` from `p` (for `p # a`, `c # d`). -/
theorem exists_out_cong {p a c d : Point} (hpa : ptApart p a) (hcd : ptApart c d) :
    ∃ x : Point, out p a x ∧ segCong p x c d := by
  obtain ⟨q, hapq, hpq⟩ := geo_extend_exists a p p a (ptApart_symm hpa)
  have hqp : ptApart q p := ptApart_symm (ptApart_of_segCong hpa (segCong_symm hpq))
  obtain ⟨x, hqpx, hpx⟩ := geo_extend_exists q p c d hqp
  have hpx_ap : ptApart p x := ptApart_of_segCong hcd (segCong_symm hpx)
  exact ⟨x, out_of_same_ray hqp (bet_symm hapq) hqpx hpa hpx_ap, hpx⟩

/-- Uniqueness on a ray: `out(p, a, b)` and `pa ≅ pb` imply `a ≡ b`. -/
theorem ptEquiv_of_out_cong {p a b : Point} (hout : out p a b) (hcong : segCong p a p b) :
    ptEquiv a b := by
  refine (ptEquiv_stable a b).not_and_not_elim hout.2.2 (fun h1 ↦ ?_) (fun h2 ↦ ?_)
  · intro hab
    exact ((segCong_iff_ge p a p b).1 hcong).1 (axU6 p a b h1 hab)
  · intro hab
    exact ((segCong_iff_ge p a p b).1 hcong).2 (axU6 p b a h2 (ptApart_symm hab))

/-- Constructive common upper bound on a ray: from `out(p, a, b)`, construct `c` with
`B(p, a, c)` and `B(p, b, c)`. -/
theorem exists_common_upper_bound {p a b : Point} (hout : out p a b) :
    ∃ c : Point, bet p a c ∧ bet p b c := by
  obtain ⟨c, hpac, hac⟩ := geo_extend_exists p a p b hout.1
  have hpbc : bet p b c := by
    refine (bet_stable p b c).not_and_not_elim hout.2.2 (fun h1 ↦ ?_) (fun h2 ↦ ?_)
    · have hpc_ge_pb : segGe p c p b := segGe_of_cong_right hpac.2.2 hac
      obtain ⟨q, hapq, hpq⟩ := geo_extend_exists a p p a (ptApart_symm hout.1)
      have hqp : ptApart q p := ptApart_symm (ptApart_of_segCong hout.1 (segCong_symm hpq))
      have hqpb : bet q p b := bet_outer_trans_left (bet_symm hapq) h1 hout.1
      have hqpc : bet q p c := bet_outer_trans_left (bet_symm hapq) hpac hout.1
      exact bet_of_same_ray_ge hqp hqpb hqpc hpc_ge_pb
    · exact bet_trans_left h2 hpac
  exact ⟨c, hpac, hpbc⟩

/-- Non-strict monotonicity of segment addition. -/
theorem seg_add_ge {a b c a' b' c' : Point}
    (h1 : bet a b c) (h2 : bet a' b' c')
    (hab : segGe a b a' b') (hbc : segGe b c b' c') : segGe a c a' c' := by
  refine (segGe_stable a c a' c').by_cases (ptApart a b) (fun hab_ap ↦ ?_) (fun hab_eq ↦ ?_)
  · obtain ⟨b₁, hb₁, hab₁⟩ := exists_bet_cong hab_ap hab
    have hbb₁ : bet b₁ b c := bet_inner_trans_right hb₁ h1
    have hb₁c_ge_b'c' : segGe b₁ c b' c' := segGe_trans hbb₁.2.2 hbc
    refine (segGe_stable a c a' c').by_cases (ptApart b₁ c) (fun hb₁c_ap ↦ ?_) (fun hb₁c_eq ↦ ?_)
    · obtain ⟨c₁, hc₁, hb₁c₁⟩ := exists_bet_cong hb₁c_ap hb₁c_ge_b'c'
      have hab₁c : bet a b₁ c := bet_trans_left hb₁ h1
      have hab₁c₁ : bet a b₁ c₁ := axU9 a b₁ c₁ c hab₁c hc₁
      have hac₁ : segCong a c₁ a' c' := seg_add hab₁c₁ h2 hab₁ hb₁c₁
      have hac₁c : bet a c₁ c := bet_trans_right hab₁c hc₁
      exact segGe_of_cong_right hac₁c.2.1 hac₁
    · have hb'c'_eq : ptEquiv b' c' := fun h ↦ hb₁c_eq (ptApart_of_segGt
        (axU5 b₁ c b' c' b' b' hb₁c_ge_b'c' h))
      have hab_a'c' : segCong a b₁ a' c' :=
        segCong_congr (ptEquiv_refl a) (ptEquiv_refl b₁) (ptEquiv_refl a') hb'c'_eq hab₁
      have hac_ge_ab₁ : segGe a c a b₁ := (bet_trans_left hb₁ h1).2.1
      exact segGe_of_cong_right hac_ge_ab₁ hab_a'c'
  · have ha'b'_eq : ptEquiv a' b' := fun h ↦ hab_eq (ptApart_of_segGt
      (axU5 a b a' b' a' a' hab h))
    exact segGe_congr (ptEquiv_symm hab_eq) (ptEquiv_refl c) (ptEquiv_symm ha'b'_eq)
      (ptEquiv_refl c') hbc

/-- Strict monotonicity of segment addition when the second subsegment is strictly greater. -/
theorem seg_add_gt_right {a b c a' b' c' : Point}
    (h1 : bet a b c) (h2 : bet a' b' c')
    (hab : segGe a b a' b') (hbc : segGt b c b' c') : segGt a c a' c' := by
  have hbc_ap : ptApart b c := ptApart_of_segGt hbc
  obtain ⟨c₁, hc₁_bet, hbc₁⟩ := exists_bet_cong hbc_ap (axU2 b c b' c' hbc)
  have hc₁c : ptApart c₁ c :=
    ptApart_symm (axU3 b c c₁ (segGt_symm_left (segGt_of_cong_right hbc (segCong_symm hbc₁))))
  have habc₁ : bet a b c₁ := axU9 a b c₁ c h1 hc₁_bet
  have hac₁c : bet a c₁ c := bet_trans_right h1 hc₁_bet
  have hac_gt : segGt a c a c₁ := axU6 a c₁ c hac₁c hc₁c
  have hac₁_ge : segGe a c₁ a' c' :=
    seg_add_ge habc₁ h2 hab ((segCong_iff_ge b c₁ b' c').1 hbc₁).1
  exact axU4 a c a c₁ a' c' hac_gt hac₁_ge

/-! ### Inner Five-Segment, Perpendicular Bisectors, Midpoint (`thm:E10`),
  Vertical Angles (`thm:E15`) -/

/-- Inner Five-Segment theorem: congruent outer triangles and collinear subdivisions imply
congruent interior cevians. -/
theorem inner_five_segment {a b c d w x y z : Point}
    (h1 : bet a b c) (h2 : bet w x y)
    (hab : segCong a b w x) (hbc : segCong b c x y)
    (had : segCong a d w z) (hcd : segCong c d y z) : segCong b d x z := by
  refine (segCong_stable b d x z).by_cases (ptApart a c) (fun hac ↦ ?_) (fun hnac ↦ ?_)
  · have hwy : ptApart w y := ptApart_of_segCong hac (seg_add h1 h2 hab hbc)
    obtain ⟨p, hcap, hap⟩ := exists_sbet_cong_extend (ptApart_symm hac) hac
    obtain ⟨q, hywq, hwq⟩ := exists_sbet_cong_extend (ptApart_symm hwy) hac
    have hapq : segCong a p w q := segCong_trans hap (segCong_symm hwq)
    have hpd_qz : segCong p d q z :=
      axU10 c a p d y w q z (ptApart_symm hac) hcap.1 hywq.1
        (segCong_swap_right (segCong_swap_left (seg_add h1 h2 hab hbc)))
        hapq hcd had
    have hqwx : bet q w x := axU9 q w x y (bet_symm hywq.1) h2
    exact axU10 p a b d q w x z (ptApart_symm hcap.2.2)
      (axU9 p a b c (bet_symm hcap.1) h1) hqwx
      (segCong_swap_right (segCong_swap_left hapq)) hab hpd_qz had
  · have hwy_eq : ptEquiv w y :=
      fun h ↦ hnac (ptApart_of_segCong h (segCong_symm (seg_add h1 h2 hab hbc)))
    have hab_eq : ptEquiv a b :=
      bet_same_outer (bet_congr (ptEquiv_refl a) (ptEquiv_refl b) (ptEquiv_symm hnac) h1)
    have hwx_eq : ptEquiv w x :=
      bet_same_outer (bet_congr (ptEquiv_refl w) (ptEquiv_refl x) (ptEquiv_symm hwy_eq) h2)
    exact segCong_congr hab_eq (ptEquiv_refl d) hwx_eq (ptEquiv_refl z) had

/-- Any point on a line determined by two points equidistant from `x` and `y` is equidistant
from `x` and `y`. -/
theorem eq_dist_on_perp_bisector {a b c x y : Point}
    (hab : ptApart a b) (ha : segCong a x a y) (hb : segCong b x b y) (hc : col a b c) :
    segCong c x c y := by
  refine (segCong_stable c x c y).dne_elim (collinear_cases a b c hc) fun hcases ↦ ?_
  rcases hcases with h | h | h | hab' | hac | hbc
  · exact axU10 a b c x a b c y hab h h (segCong_refl a b) (segCong_refl b c) ha hb
  · exact axU10 b a c x b a c y (ptApart_symm hab) (bet_symm h) (bet_symm h)
      (segCong_refl b a) (segCong_refl a c) hb ha
  · exact inner_five_segment (bet_symm h) (bet_symm h)
      (segCong_refl a c) (segCong_refl c b) ha hb
  · exact False.elim (hab' hab)
  · exact segCong_congr hac (ptEquiv_refl x) hac (ptEquiv_refl y) ha
  · exact segCong_congr hbc (ptEquiv_refl x) hbc (ptEquiv_refl y) hb

/-- Theorem `Euclid-Prop10` (`main.tex`, `thm:E10`):
every apart segment `ab` has a strict midpoint `d` with `SB(a, d, b)` and `ad ≅ db`. -/
theorem euclid_prop10 (a b : Point) (hab : ptApart a b) :
    ∃ d : Point, sbet a d b ∧ segCong a d d b := by
  obtain ⟨u, hau, hbu, hleft_u⟩ := exists_equilateral hab
  obtain ⟨v, hbv, hav, hleft_v⟩ := exists_equilateral (ptApart_symm hab)
  obtain ⟨d, hd_col, hd_sbet⟩ := exists_col_sbet_of_opposite_sides hleft_u hleft_v
  have hua_ub : segCong u a u b :=
    segCong_swap_right (segCong_swap_left (segCong_trans (segCong_symm hau) hbu))
  have hva_vb : segCong v a v b :=
    segCong_swap_right (segCong_swap_left (segCong_trans (segCong_symm hav) hbv))
  have hda_db : segCong d a d b :=
    inner_five_segment hd_sbet.1 hd_sbet.1 (segCong_refl u d) (segCong_refl d v) hua_ub hva_vb
  have had_db : segCong a d d b := segCong_swap_left hda_db
  have had_ap : ptApart a d := by
    rcases axC1 a b d hab with h | h
    · exact h
    · exact ptApart_of_segCong (ptApart_symm h) (segCong_symm had_db)
  have hdb_ap : ptApart d b := ptApart_of_segCong had_ap had_db
  have hbet : bet a d b := by
    refine (bet_stable a d b).dne_elim (collinear_cases a d b (col_swap₂₃ hd_col)) fun hc ↦ ?_
    rcases hc with h | h | h | had' | hab' | hdb'
    · exact h
    · exact False.elim (((segCong_iff_ge d a d b).1 hda_db).1
        (axU6 d a b (bet_symm h) hab))
    · exact False.elim (((segCong_iff_ge d a d b).1 hda_db).2
        (axU6 d b a h (ptApart_symm hab)))
    · exact False.elim (had' had_ap)
    · exact False.elim (hab' hab)
    · exact False.elim (hdb' hdb_ap)
  exact ⟨d, ⟨hbet, had_ap, hdb_ap⟩, had_db⟩

/-- Single-step Five-Segment reflection lemma: equal radii on two lines crossing at `m`
produce congruent opposite chords (`a₁b₁ ≅ a₁'b₁'`). -/
theorem equal_radius_reflection {m a₁ a₁' b₁ b₁' : Point}
    (ha₁ : ptApart a₁' m) (ha : bet a₁' m a₁) (hb : bet b₁ m b₁')
    (h1 : segCong a₁' m b₁ m) (h2 : segCong m a₁ m b₁') (h3 : segCong m b₁ m a₁') :
    segCong a₁ b₁ a₁' b₁' :=
  segCong_swap_right (axU10 a₁' m a₁ b₁ b₁ m b₁' a₁' ha₁ ha hb h1 h2 (segCong_swap a₁' b₁) h3)

/-- Theorem `vert-angles-congruent` (`main.tex`, `thm:E15`):
vertical angles formed by two intersecting lines are congruent. -/
theorem vert_angles_congruent (a b c x y : Point)
    (h1 : sbet a b x) (h2 : sbet c b y) : angleCong a b c x b y := by
  have hba : ptApart b a := ptApart_symm h1.2.1
  have hbx : ptApart b x := h1.2.2
  have hbc : ptApart b c := ptApart_symm h2.2.1
  have hby : ptApart b y := h2.2.2
  obtain ⟨u1, hu1, h_au1⟩ := geo_extend_exists b a b x hba
  have hbu1 : ptApart b u1 := bet_ptApart_outer_of_left hu1 hba
  obtain ⟨u2, hu2, h_u1u2⟩ := geo_extend_exists b u1 b c hbu1
  have hbu2 : ptApart b u2 := bet_ptApart_outer_of_left hu2 hbu1
  obtain ⟨a', ha', h_u2a'⟩ := geo_extend_exists b u2 b y hbu2
  have hba' : bet b a a' := bet_trans_left hu1 (bet_trans_left hu2 ha')
  have hba'_ap : ptApart b a' := bet_ptApart_outer_of_left hba' hba
  have hge_bx : segGe b a' b x :=
    segGe_trans (bet_trans_left hu2 ha').2.1
      (segGe_trans hu1.2.2 ((segCong_iff_ge _ _ _ _).1 h_au1).1)
  have hge_bc : segGe b a' b c :=
    segGe_trans ha'.2.1 (segGe_trans hu2.2.2 ((segCong_iff_ge _ _ _ _).1 h_u1u2).1)
  have hge_by : segGe b a' b y :=
    segGe_trans ha'.2.2 ((segCong_iff_ge _ _ _ _).1 h_u2a').1
  obtain ⟨x', hx'_ray, hbx'⟩ := geo_extend_exists a b b a' h1.2.1
  obtain ⟨c', hc'_ray, hbc'⟩ := geo_extend_exists y b b a' (ptApart_symm hby)
  obtain ⟨y', hy'_ray, hby'⟩ := geo_extend_exists c b b a' h2.2.1
  have hbx'_bet : bet b x x' :=
    bet_of_same_ray_ge h1.2.1 h1.1 hx'_ray (segGe_of_cong_left (segCong_symm hbx') hge_bx)
  have hbc'_bet : bet b c c' :=
    bet_of_same_ray_ge (ptApart_symm hby) (bet_symm h2.1) hc'_ray
      (segGe_of_cong_left (segCong_symm hbc') hge_bc)
  have hby'_bet : bet b y y' :=
    bet_of_same_ray_ge h2.2.1 h2.1 hy'_ray (segGe_of_cong_left (segCong_symm hby') hge_by)
  have hx'ba' : bet x' b a' :=
    bet_outer_trans_left (bet_symm hx'_ray) hba' hba
  have hc'by' : bet c' b y' :=
    bet_outer_trans_left (bet_symm hc'_ray) hby'_bet hby
  have hx'_ap : ptApart x' b :=
    ptApart_symm (ptApart_of_segCong hba'_ap (segCong_symm hbx'))
  have ha'c'_x'y' : segCong a' c' x' y' :=
    equal_radius_reflection hx'_ap hx'ba' hc'by'
      (segCong_swap_right (segCong_swap_left (segCong_trans hbx' (segCong_symm hbc'))))
      (segCong_symm hby')
      (segCong_trans hbc' (segCong_symm hbx'))
  exact ⟨h1.2.1, hbc, ptApart_symm hbx, hby, a', c', x', y', hba', hbc'_bet, hbx'_bet, hby'_bet,
    segCong_symm hbx', segCong_trans hbc' (segCong_symm hby'), ha'c'_x'y'⟩

/-! ### Angle Congruence API and Euclid I.4, I.5, I.6, I.27 -/

/-- Substitution of point equivalence into `angleCong`. -/
theorem angleCong_congr {a b c x y z a' b' c' x' y' z' : Point}
    (ha : ptEquiv a a') (hb : ptEquiv b b') (hc : ptEquiv c c')
    (hx : ptEquiv x x') (hy : ptEquiv y y') (hz : ptEquiv z z')
    (h : angleCong a b c x y z) : angleCong a' b' c' x' y' z' := by
  obtain ⟨hab, hbc, hxy, hyz, a₁, c₁, x₁, z₁, hba₁, hbc₁, hyx₁, hyz₁, h1, h2, h3⟩ := h
  exact ⟨ptApart_congr ha hb hab, ptApart_congr hb hc hbc,
    ptApart_congr hx hy hxy, ptApart_congr hy hz hyz,
    a₁, c₁, x₁, z₁,
    bet_congr hb ha (ptEquiv_refl a₁) hba₁,
    bet_congr hb hc (ptEquiv_refl c₁) hbc₁,
    bet_congr hy hx (ptEquiv_refl x₁) hyx₁,
    bet_congr hy hz (ptEquiv_refl z₁) hyz₁,
    segCong_congr hb (ptEquiv_refl a₁) hy (ptEquiv_refl x₁) h1,
    segCong_congr hb (ptEquiv_refl c₁) hy (ptEquiv_refl z₁) h2, h3⟩

/-- Reflexivity of angle congruence for well-formed angles. -/
theorem angleCong_refl {a b c : Point} (hab : ptApart a b) (hbc : ptApart b c) :
    angleCong a b c a b c :=
  ⟨hab, hbc, hab, hbc, a, c, a, c,
   bet_self_right b a, bet_self_right b c, bet_self_right b a, bet_self_right b c,
   segCong_refl b a, segCong_refl b c, segCong_refl a c⟩

/-- Symmetry of angle congruence. -/
theorem angleCong_symm {a b c x y z : Point} (h : angleCong a b c x y z) :
    angleCong x y z a b c := by
  obtain ⟨hab, hbc, hxy, hyz, a', c', x', z', h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨hxy, hyz, hab, hbc, x', z', a', c', h3, h4, h1, h2,
    segCong_symm h5, segCong_symm h6, segCong_symm h7⟩

/-- An angle is congruent to itself with its two rays reversed (`abc ≅_a cba`). -/
theorem angleCong_symm_rays {a b c : Point} (hab : ptApart a b) (hbc : ptApart b c) :
    angleCong a b c c b a := by
  obtain ⟨a', hba', haa'⟩ := geo_extend_exists b a b c (ptApart_symm hab)
  obtain ⟨c', hbc', hcc'⟩ := geo_extend_exists b c b a hbc
  have hba'_bc' : segCong b a' b c' := by
    have h1 : segCong b a' c' b :=
      seg_add hba' (bet_symm hbc') (segCong_symm (segCong_swap_left hcc'))
        (segCong_trans haa' (segCong_swap b c))
    exact segCong_trans h1 (segCong_swap c' b)
  exact ⟨hab, hbc, ptApart_symm hbc, ptApart_symm hab, a', c', c', a',
    hba', hbc', hbc', hba', hba'_bc', segCong_symm hba'_bc', segCong_swap a' c'⟩

/-- Constructing angle congruence directly from congruent legs and base. -/
theorem angleCong_of_cong {a b c x y z : Point}
    (hab : ptApart a b) (hbc : ptApart b c) (hxy : ptApart x y) (hyz : ptApart y z)
    (h1 : segCong b a y x) (h2 : segCong b c y z) (h3 : segCong a c x z) :
    angleCong a b c x y z :=
  ⟨hab, hbc, hxy, hyz, a, c, x, z,
   bet_self_right b a, bet_self_right b c, bet_self_right y x, bet_self_right y z, h1, h2, h3⟩

/-- Core SAS segment conclusion from `angleCong` via Inner Five-Segment. -/
theorem angleCong_congr_seg {a b c x y z : Point}
    (hang : angleCong a b c x y z) (h1 : segCong b a y x) (h2 : segCong b c y z) :
    segCong a c x z := by
  obtain ⟨_, _, _, _, a', c', x', z', hba', hbc', hyx', hyz', hba'x', hbc'z', ha'c'⟩ := hang
  have haa' : segCong a a' x x' := seg_sub hba' hyx' h1 hba'x'
  have hcc' : segCong c c' z z' := seg_sub hbc' hyz' h2 hbc'z'
  have hac' : segCong a c' x z' :=
    inner_five_segment hba' hyx' h1 haa' hbc'z' ha'c'
  exact segCong_swap_right (segCong_swap_left
    (inner_five_segment hbc' hyz' h2 hcc' h1 (segCong_swap_right (segCong_swap_left hac'))))

/-- Replacing the rays of an angle by `out`-equivalent rays yields a congruent angle. -/
theorem angleCong_of_out {a b c a₁ c₁ : Point}
    (ha : out b a a₁) (hc : out b c c₁) : angleCong a b c a₁ b c₁ := by
  obtain ⟨a', hbaa', hba₁a'⟩ := exists_common_upper_bound ha
  obtain ⟨c', hbcc', hbc₁c'⟩ := exists_common_upper_bound hc
  exact ⟨ptApart_symm ha.1, hc.1, ptApart_symm ha.2.1, hc.2.1, a', c', a', c',
    hbaa', hbcc', hba₁a', hbc₁c', segCong_refl b a', segCong_refl b c', segCong_refl a' c'⟩

/-- Transitivity of angle congruence (proved constructively without classical choice). -/
theorem angleCong_trans {a b c d e f x y z : Point}
    (h1 : angleCong a b c d e f) (h2 : angleCong d e f x y z) :
    angleCong a b c x y z := by
  obtain ⟨hab, hbc, hde, hef, a₁, c₁, d₁, f₁,
    hba₁, hbc₁, hed₁, hef₁, hba₁d₁, hbc₁f₁, ha₁c₁⟩ := h1
  obtain ⟨_, _, hxy, hyz, d₂, f₂, x₂, z₂,
    hed₂, hef₂, hyx₂, hyz₂, hed₂x₂, hef₂z₂, hd₂f₂⟩ := h2
  have hed : ptApart e d := ptApart_symm hde
  have hd_out : out e d₁ d₂ :=
    out_trans (out_symm (out_of_bet hed₁ hed)) (out_of_bet hed₂ hed)
  have hf_out : out e f₁ f₂ :=
    out_trans (out_symm (out_of_bet hef₁ hef)) (out_of_bet hef₂ hef)
  obtain ⟨d₃, hed₁d₃, hed₂d₃⟩ := exists_common_upper_bound hd_out
  obtain ⟨f₃, hef₁f₃, hef₂f₃⟩ := exists_common_upper_bound hf_out
  have hba₁_ap : ptApart b a₁ := bet_ptApart_outer_of_left hba₁ (ptApart_symm hab)
  have hbc₁_ap : ptApart b c₁ := bet_ptApart_outer_of_left hbc₁ hbc
  have hyx₂_ap : ptApart y x₂ := bet_ptApart_outer_of_left hyx₂ (ptApart_symm hxy)
  have hyz₂_ap : ptApart y z₂ := bet_ptApart_outer_of_left hyz₂ hyz
  obtain ⟨a₃, hba₁a₃, ha₁a₃⟩ := geo_extend_exists b a₁ d₁ d₃ hba₁_ap
  obtain ⟨c₃, hbc₁c₃, hc₁c₃⟩ := geo_extend_exists b c₁ f₁ f₃ hbc₁_ap
  obtain ⟨x₃, hyx₂x₃, hx₂x₃⟩ := geo_extend_exists y x₂ d₂ d₃ hyx₂_ap
  obtain ⟨z₃, hyz₂z₃, hz₂z₃⟩ := geo_extend_exists y z₂ f₂ f₃ hyz₂_ap
  have hba₃_ed₃ : segCong b a₃ e d₃ := seg_add hba₁a₃ hed₁d₃ hba₁d₁ ha₁a₃
  have hbc₃_ef₃ : segCong b c₃ e f₃ := seg_add hbc₁c₃ hef₁f₃ hbc₁f₁ hc₁c₃
  have hyx₃_ed₃ : segCong y x₃ e d₃ :=
    seg_add hyx₂x₃ hed₂d₃ (segCong_symm hed₂x₂) hx₂x₃
  have hyz₃_ef₃ : segCong y z₃ e f₃ :=
    seg_add hyz₂z₃ hef₂f₃ (segCong_symm hef₂z₂) hz₂z₃
  have ha₃c₁ : segCong a₃ c₁ d₃ f₁ :=
    axU10 b a₁ a₃ c₁ e d₁ d₃ f₁ hba₁_ap hba₁a₃ hed₁d₃ hba₁d₁ ha₁a₃ hbc₁f₁ ha₁c₁
  have ha₃c₃ : segCong a₃ c₃ d₃ f₃ :=
    segCong_swap_right (segCong_swap_left
      (axU10 b c₁ c₃ a₃ e f₁ f₃ d₃ hbc₁_ap hbc₁c₃ hef₁f₃ hbc₁f₁ hc₁c₃ hba₃_ed₃
        (segCong_swap_right (segCong_swap_left ha₃c₁))))
  have hx₃z₂ : segCong x₃ z₂ d₃ f₂ :=
    axU10 y x₂ x₃ z₂ e d₂ d₃ f₂ hyx₂_ap hyx₂x₃ hed₂d₃ (segCong_symm hed₂x₂) hx₂x₃
      (segCong_symm hef₂z₂) (segCong_symm hd₂f₂)
  have hx₃z₃ : segCong x₃ z₃ d₃ f₃ :=
    segCong_swap_right (segCong_swap_left
      (axU10 y z₂ z₃ x₃ e f₂ f₃ d₃ hyz₂_ap hyz₂z₃ hef₂f₃ (segCong_symm hef₂z₂) hz₂z₃ hyx₃_ed₃
        (segCong_swap_right (segCong_swap_left hx₃z₂))))
  exact ⟨hab, hbc, hxy, hyz, a₃, c₃, x₃, z₃,
    bet_trans_left hba₁ hba₁a₃, bet_trans_left hbc₁ hbc₁c₃,
    bet_trans_left hyx₂ hyx₂x₃, bet_trans_left hyz₂ hyz₂z₃,
    segCong_trans hba₃_ed₃ (segCong_symm hyx₃_ed₃),
    segCong_trans hbc₃_ef₃ (segCong_symm hyz₃_ef₃),
    segCong_trans ha₃c₃ (segCong_symm hx₃z₃)⟩

/-- Swapping the two rays of the left angle preserves congruence. -/
theorem angleCong_comm_left {a b c x y z : Point} (h : angleCong a b c x y z) :
    angleCong c b a x y z :=
  angleCong_trans (angleCong_symm_rays (ptApart_symm h.2.1) (ptApart_symm h.1)) h

/-- Swapping the two rays of the right angle preserves congruence. -/
theorem angleCong_comm_right {a b c x y z : Point} (h : angleCong a b c x y z) :
    angleCong a b c z y x :=
  angleCong_symm (angleCong_comm_left (angleCong_symm h))

/-- Angle congruence is invariant under replacing all four rays by `out`-equivalent rays. -/
theorem angleCong_of_out_both {a b c x y z a' c' x' z' : Point}
    (h : angleCong a b c x y z)
    (ha : out b a a') (hc : out b c c') (hx : out y x x') (hz : out y z z') :
    angleCong a' b c' x' y z' :=
  angleCong_trans (angleCong_symm (angleCong_of_out ha hc))
    (angleCong_trans h (angleCong_of_out hx hz))

/-- Theorem `Euclid-Prop4` (`main.tex`, `thm:E4`): SAS triangle congruence. -/
theorem euclid_prop4 (a b c x y z : Point)
    (hab : ptApart a b) (hac : ptApart a c) (hbc : ptApart b c)
    (hxy : ptApart x y) (hxz : ptApart x z) (hyz : ptApart y z)
    (h1 : segCong a b x y) (h2 : segCong b c y z) (h3 : angleCong a b c x y z) :
    segCong a c x z ∧ angleCong b a c y x z ∧ angleCong b c a y z x := by
  have hac_xz : segCong a c x z :=
    angleCong_congr_seg h3 (segCong_swap_right (segCong_swap_left h1)) h2
  refine ⟨hac_xz, ?_, ?_⟩
  · exact angleCong_of_cong (ptApart_symm hab) hac (ptApart_symm hxy) hxz h1 hac_xz h2
  · exact angleCong_of_cong hbc (ptApart_symm hac) hyz (ptApart_symm hxz)
      (segCong_swap_right (segCong_swap_left h2))
      (segCong_swap_right (segCong_swap_left hac_xz))
      (segCong_swap_right (segCong_swap_left h1))

/-- Theorem `Euclid-Prop5` (`main.tex`, `thm:E5`): Pons Asinorum (isosceles base and under-base
angles are congruent). -/
theorem euclid_prop5 (a b c x y : Point)
    (hiso : segCong a b a c) (hnc : ptSegApart a b c)
    (hx : sbet a b x) (hy : sbet a c y) :
    angleCong a b c a c b ∧ angleCong x b c y c b := by
  have hab : ptApart a b := ptSegApart_ptApart₁₂ hnc
  have hac : ptApart a c := ptSegApart_ptApart₁₃ hnc
  have hbc : ptApart b c := ptSegApart_ptApart₂₃ hnc
  have hbac : angleCong b a c c a b := angleCong_symm_rays (ptApart_symm hab) hac
  have hbase : angleCong a b c a c b :=
    (euclid_prop4 b a c c a b (ptApart_symm hab) hbc hac
      (ptApart_symm hac) (ptApart_symm hbc) hab
      (segCong_swap_right (segCong_swap_left hiso)) (segCong_symm hiso) hbac).2.1
  obtain ⟨x', hbx', h_xx'⟩ := geo_extend_exists b x c y hx.2.2
  obtain ⟨y₁, hacy₁, hcy₁⟩ := geo_extend_exists a c b x' hac
  have hcy₁_ge_cy : segGe c y₁ c y :=
    segGe_of_cong_left (segCong_symm hcy₁) (segGe_of_cong_right hbx'.2.2 h_xx')
  have hcy_y₁ : bet c y y₁ := bet_of_same_ray_ge hac hy.1 hacy₁ hcy₁_ge_cy
  have habx' : bet a b x' := bet_outer_trans_left hx.1 hbx' hx.2.2
  have hx'c_y₁b : segCong x' c y₁ b :=
    axU10 a b x' c a c y₁ b hab habx' hacy₁ hiso (segCong_symm hcy₁)
      (segCong_symm hiso) (segCong_swap b c)
  have hunder : angleCong x b c y c b :=
    ⟨ptApart_symm hx.2.2, hbc, ptApart_symm hy.2.2, ptApart_symm hbc,
     x', c, y₁, b, hbx', bet_self_right b c, hcy_y₁, bet_self_right c b,
     segCong_symm hcy₁, segCong_swap b c, hx'c_y₁b⟩
  exact ⟨hbase, hunder⟩

/-- Uniqueness of a point on a given half-plane determined by its distances to `a` and `b`. -/
theorem same_side_eq_of_cong {a b p q : Point}
    (hp : left p a b) (hq : left q a b)
    (ha : segCong a p a q) (hb : segCong b p b q) : ptEquiv p q := by
  intro hpq
  obtain ⟨m, hm_sbet, hpm_mq⟩ := euclid_prop10 p q hpq
  have hcol : col a b m :=
    axU11 a b m p q ha hb (segCong_swap_left hpm_mq) hpq
  have hm_left : left m a b := axU12 a b p q m hp hq hm_sbet.1
  exact hcol (Or.inl (axU7 m a b hm_left))

/-- Uniqueness of an angle ray laid off on the left side of a ray `ab`. -/
theorem same_side_out_of_angleCong {a b p q : Point}
    (hp : left p a b) (hq : left q a b) (hang : angleCong p a b q a b) : out a p q := by
  have hap : ptApart a p := ptApart_symm (left_ptApart₁₂ hp)
  have haq : ptApart a q := ptApart_symm (left_ptApart₁₂ hq)
  obtain ⟨q', hout_qq', haq'⟩ := exists_out_cong haq hap
  have hq'_left : left q' a b := left_convex a b q q' hq (Or.inl hout_qq')
  have hang' : angleCong p a b q' a b :=
    angleCong_trans hang (angleCong_of_out hout_qq' (out_refl (left_ptApart₂₃ hp)))
  have hbp_bq' : segCong b p b q' :=
    segCong_swap_right (segCong_swap_left
      (angleCong_congr_seg hang' (segCong_symm haq') (segCong_refl a b)))
  have hpq' : ptEquiv p q' :=
    same_side_eq_of_cong hp hq'_left (segCong_symm haq') hbp_bq'
  exact out_congr (ptEquiv_refl a) (ptEquiv_symm hpq') (ptEquiv_refl q) (out_symm hout_qq')

/-- Uniqueness of an angle ray laid off on the right side of a ray `ab` (`left _ b a`). -/
theorem same_side_out_of_angleCong_right {a b p q : Point}
    (hp : left p b a) (hq : left q b a) (hang : angleCong p a b q a b) : out a p q := by
  have hap : ptApart a p := ptApart_symm (left_ptApart₁₃ hp)
  have haq : ptApart a q := ptApart_symm (left_ptApart₁₃ hq)
  obtain ⟨q', hout_qq', haq'⟩ := exists_out_cong haq hap
  have hq'_right : left q' b a := left_convex b a q q' hq (Or.inr hout_qq')
  have hang' : angleCong p a b q' a b :=
    angleCong_trans hang (angleCong_of_out hout_qq' (out_refl (ptApart_symm (left_ptApart₂₃ hp))))
  have hbp_bq' : segCong b p b q' :=
    segCong_swap_right (segCong_swap_left
      (angleCong_congr_seg hang' (segCong_symm haq') (segCong_refl a b)))
  have hpq' : ptEquiv p q' :=
    same_side_eq_of_cong hp hq'_right hbp_bq' (segCong_symm haq')
  exact out_congr (ptEquiv_refl a) (ptEquiv_symm hpq') (ptEquiv_refl q) (out_symm hout_qq')

/-- Theorem `Euclid-Prop6` (`main.tex`, `thm:E6`):
if two angles of a triangle are congruent, the opposite sides are congruent. -/
theorem euclid_prop6 (a b c : Point) (hnc : ptSegApart c a b) (hang : angleCong c a b c b a) :
    segCong c a c b := by
  have hcontra : ∀ u v w : Point,
      ptSegApart w u v → angleCong w u v w v u → segGt w u w v → False := by
    intro u v w hnc' hang' hgt'
    have hwv : ptApart w v := ptSegApart_ptApart₁₃ hnc'
    have huv : ptApart u v := ptSegApart_ptApart₂₃ hnc'
    obtain ⟨d, hbet, hud_wv⟩ := exists_sbet_cong hwv (segGt_symm_left hgt')
    have hdu : ptApart d u := ptApart_symm hbet.2.1
    have hout_uwd : out u w d := out_symm (out_of_sbet hbet)
    have hduv : angleCong d u v w v u :=
      angleCong_trans (angleCong_of_out (out_symm hout_uwd) (out_refl huv)) hang'
    have hdv : ptApart d v :=
      ptApart_symm (ptApart_of_ptSegApart_col (ptSegApart_swap₁₃ hnc') (col_swap₂₃ hbet.1.1))
    have hsas := euclid_prop4 d u v w v u hdu hdv huv hwv (ptSegApart_ptApart₁₂ hnc')
      (ptApart_symm huv) (segCong_swap_left hud_wv) (segCong_swap u v) hduv
    have hdvu_wvu : angleCong d v u w v u :=
      angleCong_trans (angleCong_comm_left (angleCong_comm_right hsas.2.2)) hang'
    have hout_vdw : out v d w := by
      rcases hnc' with hl | hr
      · have hdl : left d u v := left_convex u v w d hl (Or.inl hout_uwd)
        exact same_side_out_of_angleCong_right hdl hl hdvu_wvu
      · have hdr : left d v u := left_convex v u w d hr (Or.inr hout_uwd)
        exact same_side_out_of_angleCong hdr hr hdvu_wvu
    have hdw_eq : ptEquiv d w :=
      geo_intersection_unicity u w v w d w
        (fun h ↦ h (ptSegApart_swap₁₂ hnc')) (ptApart_symm hwv)
        (col_swap₂₃ hbet.1.1) (col_self₂₃ u w)
        (col_swap₂₃ (out_col hout_vdw)) (col_self₂₃ v w)
    exact hdw_eq hbet.2.2
  rw [segCong_iff_ge]
  exact ⟨fun hgt ↦ hcontra b a c (ptSegApart_swap₂₃ hnc) (angleCong_symm hang) hgt,
         fun hgt ↦ hcontra a b c hnc hang hgt⟩

/-- Helper for Euclid I.27: intersecting lines cannot form congruent alternate interior angles. -/
private theorem euclid_prop27_no_inter {a b c d x y p : Point}
    (hab : ptApart a b) (hcd : ptApart c d)
    (hxab : col x a b) (hycd : col y c d)
    (ha : left a y x) (hc : left c x y)
    (hang : angleCong a x y c y x)
    (hpab : col a b p) (hpcd : col c d p) (hpleft : left p y x) : False := by
  have hcy : ptApart c y := left_ptApart₁₃ hc
  have hxy : ptApart x y := ptApart_symm (left_ptApart₂₃ ha)
  have hcol_xap : col x a p := col_trans₃ hab (col_cycle hxab) (col_self₁₃ a b) hpab
  have hcol_ycp : col y c p := col_trans₃ hcd (col_cycle hycd) (col_self₁₃ c d) hpcd
  have hout_xap : out x a p := out_of_left_col ha hpleft (col_self₂₃ y x) hcol_xap
  obtain ⟨m, hm_sbet, hxm_my⟩ := euclid_prop10 x y hxy
  have hcol_yxm : col y x m := col_swap₁₂ (col_swap₂₃ hm_sbet.1.1)
  have hpm : ptApart p m := ptApart_of_ptSegApart_col (Or.inl hpleft) hcol_yxm
  obtain ⟨p', hp'_sbet, hmp'⟩ := exists_sbet_cong_extend hpm hpm
  have hp'_left : left p' x y :=
    strict_between_left_right y x m p p' hpleft hcol_yxm hp'_sbet
  have hvert : angleCong x m p y m p' :=
    vert_angles_congruent x m p y p' hm_sbet hp'_sbet
  have hxp : ptApart x p := ptApart_symm (left_ptApart₁₃ hpleft)
  have hyp' : ptApart y p' := ptApart_symm (left_ptApart₁₃ hp'_left)
  have hsas := euclid_prop4 x m p y m p' hm_sbet.2.1 hxp (ptApart_symm hpm)
    (ptApart_symm hm_sbet.2.2) hyp' hp'_sbet.2.2
    (segCong_swap_right hxm_my) (segCong_swap_left (segCong_symm hmp')) hvert
  have hm_out_x : out x m y := out_of_sbet hm_sbet
  have hm_out_y : out y m x := out_of_sbet (sbet_symm hm_sbet)
  have h1 : angleCong c y x a x y := angleCong_symm hang
  have h2 : angleCong a x y p x m :=
    angleCong_of_out hout_xap (out_symm hm_out_x)
  have h3 : angleCong p x m p' y m :=
    angleCong_comm_left (angleCong_comm_right hsas.2.1)
  have h4 : angleCong p' y m p' y x :=
    angleCong_of_out (out_refl hyp') hm_out_y
  have hc_p' : angleCong c y x p' y x :=
    angleCong_trans h1 (angleCong_trans h2 (angleCong_trans h3 h4))
  have hout_ycp' : out y c p' := same_side_out_of_angleCong_right hc hp'_left hc_p'
  have hcol_ypp' : col y p p' := col_trans (ptApart_symm hcy) hcol_ycp (out_col hout_ycp')
  have hpp' : ptApart p p' := sbet_ptApart_outer hp'_sbet
  have hcol_pmp' : col p p' m := col_swap₂₃ hp'_sbet.1.1
  have hcol_ypm : col y m p := col_trans₃ hpp' (col_cycle hcol_ypp') hcol_pmp' (col_self₁₃ p p')
  have hcol_yx_p : col y x p :=
    col_trans (ptApart_symm hm_sbet.2.2) (col_swap₂₃ hcol_yxm) hcol_ypm
  exact col_cycle₂ hcol_yx_p (Or.inl hpleft)

/-- Theorem `Euclid-Prop27` (`main.tex`, `thm:E27`):
alternate interior angles congruent implies parallelism. -/
theorem euclid_prop27 (a b c d x y : Point)
    (hx : col x a b) (hy : col y c d) (hab : ptApart a b) (hcd : ptApart c d)
    (ha : left a y x) (hc : left c x y) (hang : angleCong a x y c y x) :
    parallel a b c d := by
  refine ⟨hab, hcd, fun ⟨u, v, huab, hvab, hucd, hvdc⟩ ↦ ?_⟩
  obtain ⟨p, hpcd, hupv⟩ := exists_col_sbet_of_opposite_sides hucd hvdc
  have huv : ptApart u v := sbet_ptApart_outer hupv
  have hauv : col u v a := col_trans₃ hab (col_cycle huab) (col_cycle hvab) (col_self₁₃ a b)
  have hbuv : col u v b := col_trans₃ hab (col_cycle huab) (col_cycle hvab) (col_self₂₃ a b)
  have hpab : col a b p := col_trans₃ huv hauv hbuv (col_swap₂₃ hupv.1.1)
  have hcol_xap : col x a p := col_trans₃ hab (col_cycle hx) (col_self₁₃ a b) hpab
  refine false_stable.by_cases (ptApart p x) (fun hpx ↦ ?_) (fun hpx_eq ↦ ?_)
  · have hpxy : ptSegApart p y x :=
      ptSegApart_swap₂₃ (axU13 a x y p (Or.inr ha) hpx (col_swap₁₃ hcol_xap))
    rcases hpxy with hpleft | hpright
    · exact euclid_prop27_no_inter hab hcd hx hy ha hc hang hpab hpcd hpleft
    · exact euclid_prop27_no_inter hcd hab hy hx hc ha (angleCong_symm hang) hpcd hpab hpright
  · have hcol_ycx : col y c x :=
      col_congr (ptEquiv_refl y) (ptEquiv_refl c) hpx_eq
        (col_trans₃ hcd (col_cycle hy) (col_self₁₃ c d) hpcd)
    exact col_cycle hcol_ycx (Or.inl hc)

/-- Parallelism is reflexive on any apart segment. -/
theorem parallel_refl {a b : Point} (hab : ptApart a b) : parallel a b a b :=
  ⟨hab, hab, fun ⟨_, _, hxab, _, hxleft, _⟩ ↦ hxab (Or.inl hxleft)⟩

/-- Parallelism is symmetric. -/
theorem parallel_symm {a b c d : Point} (h : parallel a b c d) : parallel c d a b := by
  obtain ⟨hab, hcd, hno⟩ := h
  refine ⟨hcd, hab, fun ⟨u, v, hucd, hvcd, huab, hvba⟩ ↦ ?_⟩
  obtain ⟨p, hpab, hupv⟩ := exists_col_sbet_of_opposite_sides huab hvba
  have huv : ptApart u v := sbet_ptApart_outer hupv
  have hcuv : col u v c := col_trans₃ hcd (col_cycle hucd) (col_cycle hvcd) (col_self₁₃ c d)
  have hduv : col u v d := col_trans₃ hcd (col_cycle hucd) (col_cycle hvcd) (col_self₂₃ c d)
  have hpcd : col c d p := col_trans₃ huv hcuv hduv (col_swap₂₃ hupv.1.1)
  have hcup : col u p c := col_trans₃ huv (col_self₁₃ u v) (col_swap₂₃ hupv.1.1) hcuv
  have hdup : col u p d := col_trans₃ huv (col_self₁₃ u v) (col_swap₂₃ hupv.1.1) hduv
  rcases axC1 a b p hab with hap | hbp
  · have ha_cd : ptSegApart a c d :=
      ptSegApart_of_col_col (ptSegApart_cycle₂
        (ptSegApart_of_col_col (Or.inl huab) (ptApart_symm hap) hpab (col_self₁₃ a b)))
        hcd hcup hdup
    obtain ⟨y, hy_sbet, _⟩ := exists_sbet_cong_extend hap hap
    have hyab : col y a b :=
      col_cycle₂ (col_trans hap (col_swap₂₃ hpab) hy_sbet.1.1)
    rcases ha_cd with hal | har
    · exact hno ⟨a, y, col_self₁₂ a b, hyab, hal,
        strict_between_left_right c d p a y hal hpcd hy_sbet⟩
    · exact hno ⟨y, a, hyab, col_self₁₂ a b,
        strict_between_left_right d c p a y har (col_swap₁₂ hpcd) hy_sbet, har⟩
  · have hb_cd : ptSegApart b c d :=
      ptSegApart_of_col_col (ptSegApart_cycle₂
        (ptSegApart_of_col_col (Or.inl huab) (ptApart_symm hbp) hpab (col_self₂₃ a b)))
        hcd hcup hdup
    obtain ⟨y, hy_sbet, _⟩ := exists_sbet_cong_extend hbp hbp
    have hyab : col y a b :=
      col_swap₁₃ (col_trans hbp (col_cycle hpab) hy_sbet.1.1)
    rcases hb_cd with hbl | hbr
    · exact hno ⟨b, y, col_swap₁₂ (col_self₂₃ a b), hyab, hbl,
        strict_between_left_right c d p b y hbl hpcd hy_sbet⟩
    · exact hno ⟨y, b, hyab, col_swap₁₂ (col_self₂₃ a b),
        strict_between_left_right d c p b y hbr (col_swap₁₂ hpcd) hy_sbet, hbr⟩

end Papers.arxiv_2112_11182

end
