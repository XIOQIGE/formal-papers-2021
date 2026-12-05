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

public import Papers.arxiv_2112_11182.Angles

/-!
# The Parallelogram Lemma and the Steiner–Lehmus Theorem

This module proves the main results of Section 5 of Ariel Kellison,
*"A Machine-Checked Direct Proof of the Steiner-Lehmus Theorem"* (`arXiv:2112.11182`):

* `parallelogram_exists` (`lem:parallelogram`): double-negated existence of an auxiliary
  parallelogram constructed from two interior points on two sides of a triangle.
* `steiner_lehmus` (`thm:SL`): if two internal angle bisectors of a triangle are congruent, then
  the triangle is isosceles (`ab ≅ cb`).

Both proofs are completely constructive (zero `Classical.choice`).
-/

public section

namespace Papers.arxiv_2112_11182

universe u

variable {Point : Type u} [ConstructiveEuclideanPlane Point]

open ConstructiveGeoSpace ConstructiveEuclideanPlane

/-! ### Auxiliary Parallelogram Construction (`lem:parallelogram`) -/

/-- Reversing the endpoint order of the first segment preserves parallelism. -/
private theorem parallel_swap_left {a b c d : Point} (h : parallel a b c d) : parallel b a c d :=
  ⟨ptApart_symm h.1, h.2.1, fun ⟨u, v, hu, hv, h1, h2⟩ ↦
    h.2.2 ⟨u, v, col_swap₂₃ hu, col_swap₂₃ hv, h1, h2⟩⟩

/-- Both orientations of alternate interior angles yield `parallel a x c y`. -/
private theorem parallel_of_alt_angles {a x c y : Point}
    (hax : ptApart a x) (hcy : ptApart c y)
    (hside : (left a y x ∧ left c x y) ∨ (left a x y ∧ left c y x))
    (hang : angleCong a x y c y x) : parallel a x c y := by
  rcases hside with ⟨ha, hc⟩ | ⟨ha, hc⟩
  · exact euclid_prop27 a x c y x y (col_self₁₃ x a) (col_self₁₃ y c) hax hcy ha hc hang
  · have hxy : ptApart x y := left_ptApart₂₃ ha
    obtain ⟨a₁, ha₁_out, hxa₁⟩ := exists_out_cong (ptApart_symm hax) (ptApart_symm hcy)
    obtain ⟨a', ha'_sbet, hxa'⟩ :=
      exists_sbet_cong_extend (ptApart_symm ha₁_out.2.1) (ptApart_symm hcy)
    obtain ⟨c', hc'_sbet, hyc'⟩ := exists_sbet_cong_extend hcy (ptApart_symm hcy)
    have hang1 : angleCong a₁ x y c y x :=
      angleCong_trans (angleCong_symm (angleCong_of_out ha₁_out (out_refl hxy))) hang
    have ha₁y_cx : segCong a₁ y c x := angleCong_congr_seg hang1 hxa₁ (segCong_swap x y)
    have hxa'_yc' : segCong x a' y c' := segCong_trans hxa' (segCong_symm hyc')
    have ha'y_c'x : segCong a' y c' x :=
      axU10 a₁ x a' y c y c' x (ptApart_symm ha₁_out.2.1) ha'_sbet.1 hc'_sbet.1
        (segCong_swap_left (segCong_swap_right hxa₁)) hxa'_yc' ha₁y_cx (segCong_swap x y)
    have hang' : angleCong a' x y c' y x :=
      angleCong_of_cong (ptApart_symm ha'_sbet.2.2) hxy (ptApart_symm hc'_sbet.2.2)
        (ptApart_symm hxy) hxa'_yc' (segCong_swap x y) ha'y_c'x
    have ha₁_xy : left a₁ x y := left_convex x y a a₁ ha (Or.inl ha₁_out)
    have ha'_yx : left a' y x :=
      strict_between_left_right x y x a₁ a' ha₁_xy (col_self₁₃ x y) ha'_sbet
    have hc'_xy : left c' x y :=
      strict_between_left_right y x y c c' hc (col_self₁₃ y x) hc'_sbet
    have hpar' : parallel a' x c' y :=
      euclid_prop27 a' x c' y x y (col_self₁₃ x a') (col_self₁₃ y c')
        (ptApart_symm ha'_sbet.2.2) (ptApart_symm hc'_sbet.2.2) ha'_yx hc'_xy hang'
    have hcol_xaa' : col x a a' :=
      col_trans ha₁_out.2.1 (col_swap₂₃ (out_col ha₁_out)) (col_swap₁₂ ha'_sbet.1.1)
    refine ⟨hax, hcy, fun ⟨u, v, hu, hv, hucy, hvyc⟩ ↦ ?_⟩
    have hu' : col u a' x :=
      col_cycle₂ (col_trans₃ (ptApart_symm hax) hcol_xaa' (col_self₁₃ x a) (col_swap₁₃ hu))
    have hv' : col v a' x :=
      col_cycle₂ (col_trans₃ (ptApart_symm hax) hcol_xaa' (col_self₁₃ x a) (col_swap₁₃ hv))
    have hu_yc' : left u y c' :=
      axU7 c' u y (strict_between_left_right y u y c c' (axU7 u c y hucy) (col_self₁₃ y u) hc'_sbet)
    have hv_c'y : left v c' y :=
      left_cycle₂
        (strict_between_left_right v y y c c' (left_cycle₂ hvyc) (col_self₂₃ v y) hc'_sbet)
    exact hpar'.2.2 ⟨v, u, hv', hu', hv_c'y, hu_yc'⟩

/-- Core parallelogram construction reflecting `a` through the midpoint `m` of `xy`, showing
parallelism, congruence of opposite sides and opposite angles, `¬col t b c`, and the relative
half-plane positions of `t` with respect to lines `bc` and `ay`. -/
private theorem parallelogram_construct {a b c x y : Point}
    (hnc : ptSegApart a b c) (hx : sbet a x b) (hy : sbet c y b) :
    ∃ t : Point,
      parallel y t a x ∧ parallel x t a y ∧
      segCong a x y t ∧ segCong x t a y ∧
      angleCong x a y x t y ∧
      ptSegApart x t y ∧
      ¬col t b c ∧
      ((left a c b → ¬left t c b) ∧ (left a b c → ¬left t b c)) ∧
      ((left a b c → left x y a ∧ left t y a ∧ left c a y) ∧
       (left a c b → left x a y ∧ left t a y ∧ left c y a)) := by
  -- Step 1: Establish non-collinearity of `△bxy` and `△axy`.
  have hnc_xbc : ptSegApart x b c :=
    ptSegApart_of_out_both hnc (out_symm (out_of_sbet (sbet_symm hx)))
      (out_refl (ptSegApart_ptApart₂₃ hnc))
  have hnc_xby : ptSegApart x b y :=
    ptSegApart_of_out_both hnc_xbc (out_refl (ptApart_symm hx.2.2))
      (out_symm (out_of_sbet (sbet_symm hy)))
  have hxy : ptApart x y := ptSegApart_ptApart₁₃ hnc_xby
  have hnc_axy : ptSegApart a x y := by
    rcases hnc_xby with hl | hr
    · exact Or.inl (strict_between_left_right y x x b a (axU7 x b y hl) (col_self₂₃ y x)
        (sbet_symm hx))
    · exact Or.inr (strict_between_left_right x y x b a (left_cycle₂ hr) (col_self₁₃ x y)
        (sbet_symm hx))
  -- Step 2: Bisect `xy` at `m` and extend `am` to `t` with `mt ≅ am`.
  obtain ⟨m, hm_sbet, hxm_my⟩ := euclid_prop10 x y hxy
  have ham : ptApart a m := ptApart_vertex_of_bet (ptSegApart_swap₁₂ hnc_axy) hm_sbet.1
  obtain ⟨t, ht_sbet, hmt_am⟩ := exists_sbet_cong_extend ham ham
  -- Step 3: Vertical angles + SAS on `△xma ≅ △ymt` and `△yma ≅ △xmt`.
  have h_xma_ymt : angleCong x m a y m t :=
    vert_angles_congruent x m a y t hm_sbet ht_sbet
  have h_yma_xmt : angleCong y m a x m t :=
    vert_angles_congruent y m a x t (sbet_symm hm_sbet) ht_sbet
  have hax : ptApart a x := hx.2.1
  have hay : ptApart a y := ptSegApart_ptApart₁₃ hnc_axy
  have ht_xy_opp : (left a x y → left t y x) ∧ (left a y x → left t x y) :=
    ⟨fun h ↦ strict_between_left_right x y m a t h (col_swap₂₃ hm_sbet.1.1) ht_sbet,
     fun h ↦ strict_between_left_right y x m a t h (col_swap₁₂ (col_swap₂₃ hm_sbet.1.1)) ht_sbet⟩
  have hnc_txy : ptSegApart t x y :=
    hnc_axy.elim (fun h ↦ Or.inr (ht_xy_opp.1 h)) (fun h ↦ Or.inl (ht_xy_opp.2 h))
  have hnc_xty : ptSegApart x t y := ptSegApart_swap₁₂ hnc_txy
  have hty : ptApart t y := ptSegApart_ptApart₁₃ hnc_txy
  have htx : ptApart t x := ptSegApart_ptApart₁₂ hnc_txy
  have hsas1 := euclid_prop4 x m a y m t hm_sbet.2.1 (ptApart_symm hax) (ptApart_symm ham)
    (ptApart_symm hm_sbet.2.2) (ptApart_symm hty) ht_sbet.2.2
    (segCong_swap_right hxm_my) (segCong_swap_left (segCong_symm hmt_am)) h_xma_ymt
  have hsas2 := euclid_prop4 y m a x m t (ptApart_symm hm_sbet.2.2) (ptApart_symm hay)
    (ptApart_symm ham) hm_sbet.2.1 (ptApart_symm htx) ht_sbet.2.2
    (segCong_swap_left (segCong_symm hxm_my)) (segCong_swap_left (segCong_symm hmt_am)) h_yma_xmt
  have hax_yt : segCong a x y t := segCong_swap_left hsas1.1
  have hxt_ay : segCong x t a y := segCong_symm (segCong_swap_left hsas2.1)
  have hang_xay_xty : angleCong x a y x t y :=
    angleCong_comm_right (angleCong_of_cong (ptApart_symm hax) hay (ptApart_symm hty) htx
      (segCong_swap_right hax_yt) (segCong_swap_right (segCong_symm hxt_ay))
      (segCong_swap x y))
  -- Step 4: Alternate interior angles yield `yt ∥ ax` and `xt ∥ ay` via Euclid I.27.
  have hang_axy_tyx : angleCong a x y t y x :=
    angleCong_trans
      (angleCong_of_out (out_refl (ptApart_symm hax)) (out_symm (out_of_sbet hm_sbet)))
      (angleCong_trans (angleCong_comm_left (angleCong_comm_right hsas1.2.1))
        (angleCong_of_out (out_refl (ptApart_symm hty)) (out_of_sbet (sbet_symm hm_sbet))))
  have hang_ayx_txy : angleCong a y x t x y :=
    angleCong_trans
      (angleCong_of_out (out_refl (ptApart_symm hay)) (out_symm (out_of_sbet (sbet_symm hm_sbet))))
      (angleCong_trans (angleCong_comm_left (angleCong_comm_right hsas2.2.1))
        (angleCong_of_out (out_refl (ptApart_symm htx)) (out_of_sbet hm_sbet)))
  have hpar_yt_ax : parallel y t a x :=
    parallel_swap_left (parallel_symm (parallel_of_alt_angles hax hty
      (hnc_axy.elim (fun hl ↦ Or.inr ⟨hl, ht_xy_opp.1 hl⟩) (fun hr ↦ Or.inl ⟨hr, ht_xy_opp.2 hr⟩))
      hang_axy_tyx))
  have hpar_xt_ay : parallel x t a y :=
    parallel_swap_left (parallel_symm (parallel_of_alt_angles hay htx
      (hnc_axy.elim (fun hl ↦ Or.inl ⟨hl, ht_xy_opp.1 hl⟩) (fun hr ↦ Or.inr ⟨hr, ht_xy_opp.2 hr⟩))
      hang_ayx_txy))
  -- Step 5: Construct `p` via Outer Pasch (`SB(a, m, p)` and `SB(b, p, y)`).
  have hm_ax : ptSegApart m a x :=
    ptSegApart_swap₂₃ (ptSegApart_cycle (ptSegApart_cycle
      (ptSegApart_sub_left (ptSegApart_swap₁₂ hnc_axy) hm_sbet)))
  obtain ⟨p, hamp, hbpy⟩ := outer_pasch_strict y a b m x hm_ax hx hm_sbet
  have hbpc : sbet b p c := sbet_of_sbet_bet hbpy (sbet_symm hy).1
  -- Step 6: Rule out `Col(t, b, c)`.
  have hbc : ptApart b c := ptSegApart_ptApart₂₃ hnc
  have hncol_tbc : ¬col t b c := by
    intro hcol_tbc
    have htp : ptEquiv t p :=
      geo_intersection_unicity b c a m t p
        (fun hc ↦ hc (ptSegApart_cycle hnc)) ham
        (col_cycle hcol_tbc) (col_swap₂₃ hbpc.1.1) ht_sbet.1.1 hamp.1.1
    obtain ⟨q, hcbq, _⟩ := exists_sbet_cong_extend (ptApart_symm hbc) (ptApart_symm hbc)
    have hcol_cyt : col c y t :=
      col_trans₃ hbc (col_self₂₃ b c) (col_swap₂₃ (sbet_symm hy).1.1) (col_cycle hcol_tbc)
    have hcol_qyt : col q y t :=
      col_trans₃ hbc (col_swap₁₂ hcbq.1.1) (col_swap₂₃ (sbet_symm hy).1.1) (col_cycle hcol_tbc)
    rcases hnc with hl | hr
    · have hcax : left c a x := geo_left_out a b x c (left_cycle₂ hl) (out_symm (out_of_sbet hx))
      have hqxa : left q x a :=
        strict_between_left_right a x b c q hcax hx.1.1 hcbq
      exact hpar_yt_ax.2.2 ⟨c, q, hcol_cyt, hcol_qyt, hcax, hqxa⟩
    · have hcxa : left c x a :=
        left_out_right_end (axU7 a c b hr) (out_symm (out_of_sbet hx))
      have hqax : left q a x :=
        strict_between_left_right x a b c q hcxa (col_swap₁₂ hx.1.1) hcbq
      exact hpar_yt_ax.2.2 ⟨q, c, hcol_qyt, hcol_cyt, hqax, hcxa⟩
  -- Step 7: Show `t` cannot lie on the same side of `bc` as `a`.
  have hnot_same : (left a c b → ¬left t c b) ∧ (left a b c → ¬left t b c) := by
    have hcontra : ∀ u v : Point, left a u v → col u v b → col u v c → left t u v → False := by
      intro u v ha_uv hub huc ht_uv
      have hbuv : col b c u := col_trans₃ (left_ptApart₂₃ ha_uv) hub huc (col_self₁₃ u v)
      have hcuv : col b c v := col_trans₃ (left_ptApart₂₃ ha_uv) hub huc (col_self₂₃ u v)
      have hcol_up : col u v p := col_trans₃ hbc hbuv hcuv (col_swap₂₃ hbpc.1.1)
      have hout_at : out a t p := out_trans (out_symm (out_of_sbet ht_sbet)) (out_of_sbet hamp)
      have htp_ap : ptApart t p := ptApart_of_ptSegApart_col (Or.inl ht_uv) hcol_up
      have hbet_atp : bet a t p := by
        refine (bet_stable a t p).not_and_not_elim hout_at.2.2 (fun h ↦ h) (fun hapt ↦ ?_)
        exact False.elim (hcol_up (Or.inl (axU7 p u v (axU12 u v a t p ha_uv ht_uv hapt))))
      have hsbet_atp : sbet a t p := ⟨hbet_atp, sbet_ptApart_outer ht_sbet, htp_ap⟩
      have hm_yt : ptSegApart m y t :=
        ptSegApart_cycle
          (ptSegApart_cycle (ptSegApart_sub_right (ptSegApart_swap₁₂ hnc_txy) hm_sbet))
      have ha_yt : ptSegApart a y t :=
        ptSegApart_swap₂₃ (axU13 m t y a (ptSegApart_swap₂₃ hm_yt)
          (sbet_ptApart_outer ht_sbet) ht_sbet.1.1)
      rcases ha_yt with hayt | haty
      · have hp_ty : left p t y :=
          strict_between_left_right y t t a p hayt (col_self₂₃ y t) hsbet_atp
        have hb_ty : left b t y :=
          left_convex t y p b hp_ty (Or.inr (out_of_sbet (sbet_symm hbpy)))
        exact (parallel_symm hpar_yt_ax).2.2
          ⟨a, b, col_self₁₂ a x, col_cycle₂ hx.1.1, hayt, hb_ty⟩
      · have hp_yt : left p y t :=
          strict_between_left_right t y t a p haty (col_self₁₃ t y) hsbet_atp
        have hb_yt : left b y t :=
          left_convex y t p b hp_yt (Or.inl (out_of_sbet (sbet_symm hbpy)))
        exact (parallel_symm hpar_yt_ax).2.2
          ⟨b, a, col_cycle₂ hx.1.1, col_self₁₂ a x, hb_yt, haty⟩
    exact ⟨fun hacb htcb ↦ hcontra c b hacb (col_self₂₃ c b) (col_self₁₃ c b) htcb,
      fun habc htbc ↦ hcontra b c habc (col_self₁₃ b c) (col_self₂₃ b c) htbc⟩
  -- Step 8: Relative side of `x`, `t`, and `c` with respect to line `ay`.
  have hside_ay :
      (left a b c → left x y a ∧ left t y a ∧ left c a y) ∧
      (left a c b → left x a y ∧ left t a y ∧ left c y a) := by
    constructor
    · intro hl
      have haby : left a b y := geo_left_out b c y a hl (out_symm (out_of_sbet (sbet_symm hy)))
      have hbya : left b y a := axU7 a b y haby
      have hcay : left c a y :=
        strict_between_left_right y a y b c hbya (col_self₁₃ y a) (sbet_symm hy)
      have hxya : left x y a := left_convex y a b x hbya (Or.inr (out_symm (out_of_sbet hx)))
      have hmya : left m y a :=
        left_convex y a x m hxya (Or.inl (out_symm (out_of_sbet (sbet_symm hm_sbet))))
      have htya : left t y a := left_convex y a m t hmya (Or.inr (out_of_sbet ht_sbet))
      exact ⟨hxya, htya, hcay⟩
    · intro hr
      have hayb : left a y b := left_out_right_end hr (out_symm (out_of_sbet (sbet_symm hy)))
      have hbay : left b a y := left_cycle₂ hayb
      have hcya : left c y a :=
        strict_between_left_right a y y b c hbay (col_self₂₃ a y) (sbet_symm hy)
      have hxay : left x a y := left_convex a y b x hbay (Or.inl (out_symm (out_of_sbet hx)))
      have hmay : left m a y :=
        left_convex a y x m hxay (Or.inr (out_symm (out_of_sbet (sbet_symm hm_sbet))))
      have htay : left t a y := left_convex a y m t hmay (Or.inl (out_of_sbet ht_sbet))
      exact ⟨hxay, htay, hcya⟩
  exact ⟨t, hpar_yt_ax, hpar_xt_ay, hax_yt, hxt_ay, hang_xay_xty, hnc_xty,
    hncol_tbc, hnot_same, hside_ay⟩

/-- Lemma `lem:parallelogram` (`main.tex:423-431`): double-negated existence of a parallelogram
`ayxt` with `t # bc` constructed from interior points `x` on `ab` and `y` on `cb`. -/
theorem parallelogram_exists (a b c x y : Point)
    (hnc : ptSegApart a b c) (hx : sbet a x b) (hy : sbet c y b) :
    ¬¬∃ t : Point,
      parallel y t a x ∧ parallel x t a y ∧
      segCong a x y t ∧ segCong x t a y ∧ ptSegApart t b c := by
  obtain ⟨t, hpar_yt_ax, hpar_xt_ay, hax_yt, hxt_ay, _, _, hncol_tbc, _, _⟩ :=
    parallelogram_construct hnc hx hy
  intro hneg
  exact hncol_tbc fun htbc ↦ hneg ⟨t, hpar_yt_ax, hpar_xt_ay, hax_yt, hxt_ay, htbc⟩

/-! ### The Steiner–Lehmus Theorem (`thm:SL`) -/

/-- Asymmetric contradiction step for Steiner–Lehmus: under the bisector hypotheses,
`cy > ax` leads to a contradiction. -/
private theorem steiner_lehmus_not_gt {a b c x y : Point}
    (hnc : ptSegApart a b c) (hx : sbet a x b) (hy : sbet c y b)
    (hbis_len : segCong a y c x)
    (hbisA : angleCong x a y c a y) (hbisC : angleCong y c x a c x)
    (hgt : segGt c y a x) : False := by
  obtain ⟨t, _, _, hax_yt, hxt_ay, hang_xay_xty, hnc_xty, hncol_tbc, hnot_same, hside_ay⟩ :=
    parallelogram_construct hnc hx hy
  refine hncol_tbc fun htbc ↦ ?_
  -- Step 1: Obtain `q` on line `bc` strictly between `x` and `t`, and prove `SB(q, y, c)`.
  have hbc : ptApart b c := ptSegApart_ptApart₂₃ hnc
  obtain ⟨q, hq_col, hq_sbet⟩ : ∃ q : Point, col b c q ∧ sbet x q t := by
    rcases hnc with hl | hr
    · have hx_bc : left x b c :=
        left_convex b c a x hl (Or.inl (out_symm (out_of_sbet (sbet_symm hx))))
      have ht_cb : left t c b := htbc.elim (fun h ↦ False.elim (hnot_same.2 hl h)) id
      exact exists_col_sbet_of_opposite_sides hx_bc ht_cb
    · have hx_cb : left x c b :=
        left_convex c b a x hr (Or.inr (out_symm (out_of_sbet (sbet_symm hx))))
      have ht_bc : left t b c := htbc.elim id (fun h ↦ False.elim (hnot_same.1 hr h))
      obtain ⟨q, hc, hs⟩ := exists_col_sbet_of_opposite_sides ht_bc hx_cb
      exact ⟨q, hc, sbet_symm hs⟩
  have hsbet_qyc : sbet q y c := by
    have hcol_qcy : col q c y :=
      col_trans₃ hbc hq_col (col_self₂₃ b c) (col_swap₂₃ (sbet_symm hy).1.1)
    rcases hnc with hl | hr
    · obtain ⟨hxya, htya, hcay⟩ := hside_ay.1 hl
      have hqya : left q y a := axU12 y a x t q hxya htya hq_sbet.1
      obtain ⟨y', hy'_col, hy'_sbet⟩ := exists_col_sbet_of_opposite_sides hqya hcay
      have hyy' : ptEquiv y y' :=
        geo_intersection_unicity y a q c y y'
          (fun hc ↦ hc (Or.inl (axU7 q y a hqya))) (sbet_ptApart_outer hy'_sbet)
          (col_self₁₃ y a) hy'_col hcol_qcy (col_swap₂₃ hy'_sbet.1.1)
      exact sbet_congr (ptEquiv_refl q) (ptEquiv_symm hyy') (ptEquiv_refl c) hy'_sbet
    · obtain ⟨hxay, htay, hcya⟩ := hside_ay.2 hr
      have hqay : left q a y := axU12 a y x t q hxay htay hq_sbet.1
      obtain ⟨y', hy'_col, hy'_sbet⟩ := exists_col_sbet_of_opposite_sides hqay hcya
      have hyy' : ptEquiv y y' :=
        geo_intersection_unicity a y q c y y'
          (fun hc ↦ hc (Or.inl (axU7 q a y hqay))) (sbet_ptApart_outer hy'_sbet)
          (col_self₂₃ a y) hy'_col hcol_qcy (col_swap₂₃ hy'_sbet.1.1)
      exact sbet_congr (ptEquiv_refl q) (ptEquiv_symm hyy') (ptEquiv_refl c) hy'_sbet
  -- Step 2: Establish the required non-collinearities and angle sums.
  have hnc_tqc : ptSegApart t q c :=
    ptSegApart_of_col_col htbc (sbet_ptApart_outer hsbet_qyc) hq_col (col_self₂₃ b c)
  have hnc_xtc : ptSegApart x t c :=
    ptSegApart_of_out_both (ptSegApart_swap₁₂ hnc_tqc) (out_of_sbet (sbet_symm hq_sbet))
      (out_refl (ptSegApart_ptApart₁₃ hnc_tqc))
  have hnc_ytc : ptSegApart y t c :=
    ptSegApart_swap₁₂
      (ptSegApart_cycle (ptSegApart_sub_right (ptSegApart_swap₁₂ hnc_tqc) hsbet_qyc))
  have hnc_yct : ptSegApart y c t := ptSegApart_swap₂₃ hnc_ytc
  have hnc_xbc : ptSegApart x b c :=
    ptSegApart_of_out_both hnc (out_symm (out_of_sbet (sbet_symm hx))) (out_refl hbc)
  have hnc_xcy : ptSegApart x c y :=
    ptSegApart_of_out_both (ptSegApart_swap₂₃ hnc_xbc)
      (out_refl (ptApart_symm (ptSegApart_ptApart₁₃ hnc_xbc))) (out_symm (out_of_sbet hy))
  have hcx : ptApart c x := ptApart_symm (ptSegApart_ptApart₁₃ hnc_xbc)
  have hct : ptApart c t := ptApart_symm (ptSegApart_ptApart₁₃ hnc_tqc)
  have htx : ptApart t x := ptApart_symm (ptSegApart_ptApart₁₂ hnc_xtc)
  have hty : ptApart t y := ptApart_symm (ptSegApart_ptApart₁₂ hnc_ytc)
  have htc : ptApart t c := ptSegApart_ptApart₂₃ hnc_xtc
  have hsum_c : angleSum x c y y c t x c t :=
    ⟨q, q, x, t,
      angleCong_of_out (out_refl hcx) (out_of_sbet (sbet_symm hsbet_qyc)),
      angleCong_comm_right
        (angleCong_of_out (out_refl hct) (out_symm (out_of_sbet (sbet_symm hsbet_qyc)))),
      bet_self_right c q, out_refl hcx, out_refl hct, hq_sbet⟩
  have hsum_t : angleSum x t y y t c x t c :=
    ⟨y, y, q, c,
      angleCong_refl (ptApart_symm htx) hty,
      angleCong_symm_rays (ptApart_symm htc) hty,
      bet_self_right t y, out_symm (out_of_sbet (sbet_symm hq_sbet)), out_refl htc, hsbet_qyc⟩
  -- Step 3: Isosceles base angles `xtc ≅_a xct` via Euclid I.5.
  have hxt_xc : segCong x t x c := segCong_swap_right (segCong_trans hxt_ay hbis_len)
  obtain ⟨t', ht', _⟩ := exists_sbet_cong_extend (ptApart_symm htx) (ptApart_symm htx)
  obtain ⟨c', hc', _⟩ := exists_sbet_cong_extend (ptApart_symm hcx) (ptApart_symm hcx)
  have hang_xtc_xct : angleCong x t c x c t :=
    (euclid_prop5 x t c t' c' hxt_xc hnc_xtc ht' hc').1
  -- Step 4: Euclid I.18 on `△ytc` gives `yct <_a ytc`.
  have hgt_yc_yt : segGt y c y t := segGt_symm_left (segGt_of_cong_right hgt hax_yt)
  have hlt_yct_ytc : angleLt y c t y t c :=
    angleLt_of_angleCong_left (angleCong_symm_rays (ptApart_symm hy.2.1) hct)
      (euclid_prop18 y t c hnc_ytc hgt_yc_yt)
  -- Step 5: `hp_angle_sum_lt4` yields `xty <_a xcy`.
  have hlt_xty_xcy : angleLt x t y x c y :=
    hp_angle_sum_lt4 x t y y t c x t c x c y y c t x c t
      hsum_t hsum_c hang_xtc_xct hnc_xcy hnc_yct hnc_ytc hnc_xtc hlt_yct_ytc
  -- Step 6: Euclid I.25 on `△acy` and `△cax` yields `xcy <_a xty`, contradiction.
  have hnc_acy : ptSegApart a c y :=
    ptSegApart_of_out_both (ptSegApart_swap₂₃ hnc)
      (out_refl (ptApart_symm (ptSegApart_ptApart₁₃ hnc))) (out_symm (out_of_sbet hy))
  have hnc_cax : ptSegApart c a x :=
    ptSegApart_of_out_both (ptSegApart_cycle (ptSegApart_cycle hnc))
      (out_refl (ptSegApart_ptApart₁₃ hnc)) (out_symm (out_of_sbet hx))
  have hlt_acx_cay : angleLt a c x c a y :=
    euclid_prop25 a c y c a x hnc_acy hnc_cax (segCong_swap a c) hbis_len hgt
  have hlt_xcy_xty : angleLt x c y x t y :=
    angleLt_of_angleCong_right
      (angleLt_of_angleCong_left (angleCong_comm_left hbisC) hlt_acx_cay)
      (angleCong_trans (angleCong_symm hbisA) hang_xay_xty)
      (ptSegApart_swap₁₂ hnc_acy)
  exact angleLt_irrefl (angleLt_trans hlt_xty_xcy hlt_xcy_xty hnc_xty hnc_xcy hnc_xty)

/-- Theorem `Steiner-Lehmus` (`main.tex`, `thm:SL`): if two internal angle bisectors `ay` and
`cx` of a triangle `△abc` are congruent (`ay ≅ cx`), then `ab ≅ cb`. -/
theorem steiner_lehmus (a b c x y : Point)
    (hnc : ptSegApart a b c) (hx : sbet a x b) (hy : sbet c y b)
    (hbis_len : segCong a y c x)
    (hbisA : angleCong x a y c a y) (hbisC : angleCong y c x a c x) :
    segCong a b c b := by
  have hnot_gt1 : ¬segGt c y a x := steiner_lehmus_not_gt hnc hx hy hbis_len hbisA hbisC
  have hnc_cba : ptSegApart c b a :=
    hnc.elim (fun hl ↦ Or.inr (left_cycle₂ hl)) (fun hr ↦ Or.inl (axU7 a c b hr))
  have hnot_gt2 : ¬segGt a x c y :=
    steiner_lehmus_not_gt hnc_cba hy hx (segCong_symm hbis_len) hbisC hbisA
  have hax_cy : segCong a x c y := fun h ↦ h.elim hnot_gt2 hnot_gt1
  have hac : ptApart a c := ptSegApart_ptApart₁₃ hnc
  have hang_xac_yca : angleCong x a c y c a :=
    angleCong_of_cong (ptApart_symm hx.2.1) hac (ptApart_symm hy.2.1) (ptApart_symm hac)
      hax_cy (segCong_swap a c) (segCong_swap_right (segCong_swap_left (segCong_symm hbis_len)))
  have hang_bac_bca : angleCong b a c b c a :=
    angleCong_of_out_both hang_xac_yca (out_of_sbet hx) (out_refl hac)
      (out_of_sbet hy) (out_refl (ptApart_symm hac))
  exact segCong_swap_left (segCong_swap_right
    (euclid_prop6 a c b (ptSegApart_swap₁₂ hnc) hang_bac_bca))

end Papers.arxiv_2112_11182

end
