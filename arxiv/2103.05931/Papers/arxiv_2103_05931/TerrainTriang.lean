module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.TerrainOrient
public import Papers.arxiv_2103_05931.TerrainTriangGeom

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Triangle Constrained Triangulation

Proves `existsUnique_left_emptyTri_of_maximal` and `exists_face_constrained_triangulation`:
any admissible planar straight-line graph inside a nondegenerate triangle `Δ(p₀, p₁, p₂)` extends
to a maximal admissible triangulation (zero Steiner vertices) whose empty triangles cover
`closedTri p₀ p₁ p₂` with pairwise disjoint open interiors and unique left-side incidence on every
interior and CCW-boundary edge.
-/

public section

open scoped BigOperators Real

namespace Papers.arxiv_2103_05931


/-- Uniqueness of the empty left triangle on an oriented edge `(a, b)` of any admissible PSLG. -/
theorem left_emptyTri_unique {V : Finset ℂ} {G : SimpleGraph ↥V} (hG_adm : IsAdmissiblePSLG G)
    {a b c₁ c₂ : ↥V} (h1 : IsEmptyTri G a b c₁) (h2 : IsEmptyTri G a b c₂) : c₁ = c₂ := by
  by_contra hne
  have hab : G.Adj a b := h1.adj_ab
  have hno_v_ac : ∀ v : ↥V, v.1 ∉ openSegment ℝ a.1 c₁.1 :=
    fun v hv ↦ hG_adm.no_vert_in_openEdge c₁ a v h1.adj_ca (by rwa [openSegment_symm])
  have hno_v_bc : ∀ v : ↥V, v.1 ∉ openSegment ℝ b.1 c₁.1 :=
    fun v hv ↦ hG_adm.no_vert_in_openEdge b c₁ v h1.adj_bc hv
  set m := (1 / 2 : ℝ) • a.1 + (1 / 2 : ℝ) • b.1
  set n := Complex.I * (b.1 - a.1)
  have hba_ne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ G.ne_of_adj hab (Subtype.ext h.symm))
  have hmn_pos : ∀ {x : ℂ}, 0 < orient2D a.1 b.1 x →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, (m + ε • n) ∈ openTri a.1 b.1 x := by
    intro x hx
    have hbm : 0 < orient2D b.1 x m := by
      rw [orient2D_affine_third b.1 x a.1 b.1 (1 / 2) (1 / 2) (by norm_num)]
      simp [← orient2D_cyclic a.1 b.1 x, hx]
    have hxm : 0 < orient2D x a.1 m := by
      rw [orient2D_affine_third x a.1 a.1 b.1 (1 / 2) (1 / 2) (by norm_num)]
      simp [orient2D_cyclic x a.1 b.1, hx]
    have hcont1 : Continuous (fun ε : ℝ ↦ orient2D b.1 x (m + ε • n)) :=
      (continuous_orient2D_third b.1 x).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hcont2 : Continuous (fun ε : ℝ ↦ orient2D x a.1 (m + ε • n)) :=
      (continuous_orient2D_third x a.1).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨r1, hr1, hbr1⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont1) 0 (by simpa using hbm)
    obtain ⟨r2, hr2, hbr2⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont2) 0 (by simpa using hxm)
    refine ⟨min r1 r2, lt_min hr1 hr2, fun ε hε ↦ ?_⟩
    have h1' : 0 < orient2D a.1 b.1 (m + ε • n) := by
      have hori : orient2D a.1 b.1 (m + ε • n) =
          ε * ((b.1 - a.1).re ^ 2 + (b.1 - a.1).im ^ 2) := by
        simp only [m, n, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hori]
      have hsq : 0 < (b.1 - a.1).re ^ 2 + (b.1 - a.1).im ^ 2 := by
        have := Complex.normSq_pos.mpr hba_ne
        rw [Complex.normSq_apply] at this
        nlinarith
      exact mul_pos hε.1 hsq
    have h2' : 0 < orient2D b.1 x (m + ε • n) := hbr1 (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
      exact hε.2.trans_le (min_le_left _ _))
    have h3' : 0 < orient2D x a.1 (m + ε • n) := hbr2 (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
      exact hε.2.trans_le (min_le_right _ _))
    exact (mem_openTri_iff _ _ _ _).mpr ⟨h1', h2', h3'⟩
  obtain ⟨ε1, hε1, hm1⟩ := hmn_pos h1.orient_pos
  obtain ⟨ε2, hε2, hm2⟩ := hmn_pos h2.orient_pos
  set p := m + (min ε1 ε2 / 2) • n
  have hp1' : p ∈ openTri a.1 b.1 c₁.1 := hm1 _ ⟨half_pos (lt_min hε1 hε2), by
    linarith [min_le_left ε1 ε2, lt_min hε1 hε2]⟩
  have hp2' : p ∈ openTri a.1 b.1 c₂.1 := hm2 _ ⟨half_pos (lt_min hε1 hε2), by
    linarith [min_le_right ε1 ε2, lt_min hε1 hε2]⟩
  have hpc_sub : ∀ t ∈ Set.Ico (0 : ℝ) 1, (1 - t) • p + t • c₂.1 ∈ openTri a.1 b.1 c₂.1 := by
    intro t ht
    rw [mem_openTri_iff] at hp2' ⊢
    rw [orient2D_affine_third a.1 b.1 p c₂.1 (1 - t) t (by ring),
      orient2D_affine_third b.1 c₂.1 p c₂.1 (1 - t) t (by ring),
      orient2D_affine_third c₂.1 a.1 p c₂.1 (1 - t) t (by ring)]
    simp only [orient2D_self_right, orient2D_self_outer, mul_zero, add_zero]
    exact ⟨by nlinarith [h2.orient_pos, ht.1, ht.2],
      mul_pos (sub_pos.mpr ht.2) hp2'.2.1, mul_pos (sub_pos.mpr ht.2) hp2'.2.2⟩
  set S := {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • p + t • c₂.1 ∈ closedTri a.1 b.1 c₁.1}
  have h0S : (0 : ℝ) ∈ S := ⟨Set.left_mem_Icc.mpr zero_le_one,
    by simpa using openTri_subset_closedTri _ _ _ hp1'⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter ((isClosed_closedTri a.1 b.1 c₁.1).preimage
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)))
  set ts := sSup S
  have hts_S : ts ∈ S :=
    hS_closed.csSup_mem ⟨0, h0S⟩ (isCompact_Icc.bddAbove.mono fun _ (h : _ ∈ S) ↦ h.1)
  have hts_lt1 : ts < 1 := by
    refine lt_of_le_of_ne hts_S.1.2 fun h1' ↦ ?_
    have hc_cl : c₂.1 ∈ closedTri a.1 b.1 c₁.1 := by simpa [h1'] using hts_S.2
    rw [mem_closedTri_iff] at hc_cl
    have hnot_open := h1.no_vert_in c₂
    rw [mem_openTri_iff] at hnot_open
    have hbary := barycentric_eq a.1 b.1 c₁.1 c₂.1 h1.orient_pos.ne'
    have hsum := orient2D_sum_eq a.1 b.1 c₁.1 c₂.1
    by_cases hbc0 : orient2D b.1 c₁.1 c₂.1 = 0
    · by_cases hca0 : orient2D c₁.1 a.1 c₂.1 = 0
      · rw [hbc0, hca0, zero_div, zero_smul, zero_add, zero_smul, zero_add] at hbary
        have hab' : orient2D a.1 b.1 c₂.1 = orient2D a.1 b.1 c₁.1 := by linarith
        rw [hab', div_self h1.orient_pos.ne', one_smul] at hbary
        exact hne (Subtype.ext hbary.symm)
      · have hca_pos : 0 < orient2D c₁.1 a.1 c₂.1 := lt_of_le_of_ne hc_cl.2.2 (Ne.symm hca0)
        rw [hbc0, zero_div, zero_smul, zero_add] at hbary
        have hc_in : c₂.1 ∈ openSegment ℝ b.1 c₁.1 := by
          rw [openSegment_eq_image]
          refine ⟨orient2D a.1 b.1 c₂.1 / orient2D a.1 b.1 c₁.1,
            ⟨div_pos h2.orient_pos h1.orient_pos,
              (div_lt_one h1.orient_pos).mpr (by linarith)⟩, ?_⟩
          dsimp only
          have hc1' : 1 - orient2D a.1 b.1 c₂.1 / orient2D a.1 b.1 c₁.1 =
              orient2D c₁.1 a.1 c₂.1 / orient2D a.1 b.1 c₁.1 := by
            field_simp [h1.orient_pos.ne']; linarith
          rw [hc1', ← hbary]
        exact hno_v_bc c₂ hc_in
    · have hbc_pos : 0 < orient2D b.1 c₁.1 c₂.1 := lt_of_le_of_ne hc_cl.2.1 (Ne.symm hbc0)
      by_cases hca0 : orient2D c₁.1 a.1 c₂.1 = 0
      · rw [hca0, zero_div, zero_smul, add_zero] at hbary
        have hc_in : c₂.1 ∈ openSegment ℝ a.1 c₁.1 := by
          rw [openSegment_eq_image]
          refine ⟨orient2D a.1 b.1 c₂.1 / orient2D a.1 b.1 c₁.1,
            ⟨div_pos h2.orient_pos h1.orient_pos,
              (div_lt_one h1.orient_pos).mpr (by linarith)⟩, ?_⟩
          dsimp only
          have hc1' : 1 - orient2D a.1 b.1 c₂.1 / orient2D a.1 b.1 c₁.1 =
              orient2D b.1 c₁.1 c₂.1 / orient2D a.1 b.1 c₁.1 := by
            field_simp [h1.orient_pos.ne']; linarith
          rw [hc1', ← hbary]
        exact hno_v_ac c₂ hc_in
      · exact hnot_open ⟨h2.orient_pos, hbc_pos, lt_of_le_of_ne hc_cl.2.2 (Ne.symm hca0)⟩
  set z := (1 - ts) • p + ts • c₂.1
  have hz_open_c : z ∈ openTri a.1 b.1 c₂.1 := hpc_sub ts ⟨hts_S.1.1, hts_lt1⟩
  have hz_cl : z ∈ closedTri a.1 b.1 c₁.1 := hts_S.2
  have hz_not_open : z ∉ openTri a.1 b.1 c₁.1 := by
    intro hz_o
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • p + t • c₂.1) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp ((isOpen_openTri a.1 b.1 c₁.1).preimage hcont) ts hz_o
    set t' := min 1 (ts + r / 2)
    have ht'_gt : ts < t' := lt_min hts_lt1 (by linarith)
    have ht'_S : t' ∈ S := ⟨⟨by linarith [hts_S.1.1], min_le_left _ _⟩,
      openTri_subset_closedTri _ _ _ (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
        linarith [min_le_right (1 : ℝ) (ts + r / 2)]))⟩
    exact not_lt_of_ge (le_csSup (isCompact_Icc.bddAbove.mono fun _ (h : _ ∈ S) ↦ h.1) ht'_S) ht'_gt
  rcases mem_sides_of_mem_closedTri_not_openTri h1.orient_pos hz_cl hz_not_open with h | h | h
  · exfalso
    rw [segment_eq_image] at h
    obtain ⟨t, _, ht_eq⟩ := h
    dsimp only at ht_eq
    have h0 : orient2D a.1 b.1 z = 0 := by
      rw [← ht_eq, orient2D_affine_third a.1 b.1 a.1 b.1 (1 - t) t (by ring)]; simp
    linarith [((mem_openTri_iff _ _ _ _).mp hz_open_c).1]
  · exact Set.disjoint_left.mp (h2.no_edge_in b c₁ h1.adj_bc) hz_open_c h
  · exact Set.disjoint_left.mp (h2.no_edge_in c₁ a h1.adj_ca) hz_open_c h

/-- **Existence and uniqueness of the empty left triangle on every interior or CCW-boundary edge**
of a maximal admissible PSLG `G` on `↥V ⊆ closedTri p₀ p₁ p₂` containing `perimGraph V p₀ p₁ p₂`. -/
theorem existsUnique_left_emptyTri_of_maximal {p₀ p₁ p₂ : ℂ} (hp : 0 < orient2D p₀ p₁ p₂)
    {V : Finset ℂ} (hp0 : p₀ ∈ V) (hp1 : p₁ ∈ V) (hp2 : p₂ ∈ V)
    (hV_sub : ∀ v ∈ V, v ∈ closedTri p₀ p₁ p₂)
    {G : SimpleGraph ↥V} (hG_adm : IsAdmissiblePSLG G)
    (hG_perim : perimGraph V p₀ p₁ p₂ ≤ G)
    (hG_max : ∀ G' : SimpleGraph ↥V, G ≤ G' → IsAdmissiblePSLG G' → G' = G)
    {a b : ↥V} (hab : G.Adj a b)
    (hleft : (closedTri p₀ p₁ p₂ ∩ {z : ℂ | 0 < orient2D a.1 b.1 z}).Nonempty) :
    ∃! c : ↥V, IsEmptyTri G a b c := by
  classical
  -- Step 1: Compactness of `K := {w ∈ closedTri p₀ p₁ p₂ | 0 ≤ orient2D a b w ∧ ∀ e ∈ G, Disjoint
  -- (openTri a b w) (segment e)}`.
  let K : Set ℂ := {w ∈ closedTri p₀ p₁ p₂ | 0 ≤ orient2D a.1 b.1 w ∧
    ∀ u v : ↥V, G.Adj u v → Disjoint (openTri a.1 b.1 w) (segment ℝ u.1 v.1)}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed (closedTri p₀ p₁ p₂) := isClosed_closedTri p₀ p₁ p₂
    have h2 : IsClosed {w : ℂ | 0 ≤ orient2D a.1 b.1 w} :=
      isClosed_le continuous_const (continuous_orient2D_third a.1 b.1)
    have h3 : IsClosed {w : ℂ | ∀ u v : ↥V, G.Adj u v →
        Disjoint (openTri a.1 b.1 w) (segment ℝ u.1 v.1)} := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro w hw
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hw
      obtain ⟨u, v, huv, hndisj⟩ := hw
      rw [Set.not_disjoint_iff] at hndisj
      obtain ⟨z, hz_tri, hz_seg⟩ := hndisj
      rw [mem_openTri_iff] at hz_tri
      have hcont_bw : Continuous (fun w' : ℂ ↦ orient2D b.1 w' z) := by
        have h : (fun w' : ℂ ↦ orient2D b.1 w' z) = fun w' ↦ orient2D z b.1 w' := by
          ext w'; exact (orient2D_cyclic z b.1 w').symm
        rw [h]; exact continuous_orient2D_third z b.1
      have hcont_wa : Continuous (fun w' : ℂ ↦ orient2D w' a.1 z) := by
        have h : (fun w' : ℂ ↦ orient2D w' a.1 z) = fun w' ↦ orient2D a.1 z w' := by
          ext w'; exact orient2D_cyclic w' a.1 z
        rw [h]; exact continuous_orient2D_third a.1 z
      have hopen : IsOpen {w' : ℂ | 0 < orient2D b.1 w' z ∧ 0 < orient2D w' a.1 z} :=
        (isOpen_lt continuous_const hcont_bw).inter (isOpen_lt continuous_const hcont_wa)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen w ⟨hz_tri.2.1, hz_tri.2.2⟩
      refine ⟨r, hr, fun w' hw' ↦ ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
      refine ⟨u, v, huv, Set.not_disjoint_iff.mpr
        ⟨z, (mem_openTri_iff _ _ _ _).mpr ⟨hz_tri.1, (hball hw').1, (hball hw').2⟩, hz_seg⟩⟩
    exact (h1.inter h2).inter h3 |> fun h ↦ by
      convert h using 1; ext w; simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hK_comp : IsCompact K := by
    have hF_comp : IsCompact (closedTri p₀ p₁ p₂) := by
      rw [closedTri_eq_convexHull hp]
      exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
    exact hF_comp.of_isClosed_subset hK_closed fun _ h ↦ h.1
  -- Step 2: `K` contains a point `w₀` with `0 < orient2D a b w₀`.
  have hw0_exists : ∃ w₀ ∈ K, 0 < orient2D a.1 b.1 w₀ := by
    obtain ⟨w₀, hw₀_F, hw₀_pos, hw₀_disj⟩ :=
      exists_initial_openTri_disjoint_edges hV_sub hG_adm hab hleft
    exact ⟨w₀, ⟨hw₀_F, hw₀_pos.le, hw₀_disj⟩, hw₀_pos⟩
  -- Step 3: Maximize `orient2D a b w` on `K`, then minimize `dot(w - a, b - a)` among maximizers!
  obtain ⟨w₀, hw₀_K, hw₀_pos⟩ := hw0_exists
  obtain ⟨w_h, hw_h_K, hw_h_max⟩ :=
    hK_comp.exists_isMaxOn ⟨w₀, hw₀_K⟩ (continuous_orient2D_third a.1 b.1).continuousOn
  set hMax := orient2D a.1 b.1 w_h
  have hhMax_pos : 0 < hMax := lt_of_lt_of_le hw₀_pos (hw_h_max hw₀_K)
  let Kmax : Set ℂ := {w ∈ K | orient2D a.1 b.1 w = hMax}
  have hKmax_comp : IsCompact Kmax :=
    hK_comp.of_isClosed_subset
      (hK_closed.inter (isClosed_eq (continuous_orient2D_third a.1 b.1) continuous_const))
      fun _ h ↦ h.1
  let dotAB : ℂ → ℝ := fun w ↦ (w - a.1).re * (b.1 - a.1).re + (w - a.1).im * (b.1 - a.1).im
  have hdot_cont : Continuous dotAB :=
    ((Complex.continuous_re.sub continuous_const).mul continuous_const).add
      ((Complex.continuous_im.sub continuous_const).mul continuous_const)
  obtain ⟨wStar, hwStar_max, hwStar_min⟩ :=
    hKmax_comp.exists_isMinOn ⟨w_h, hw_h_K, rfl⟩ hdot_cont.continuousOn
  have hwStar_K : wStar ∈ K := hwStar_max.1
  have hwStar_pos : 0 < orient2D a.1 b.1 wStar := hwStar_max.2.symm ▸ hhMax_pos
  -- Step 4: Show `C_ab := {c : ↥V | 0 < orient2D a b c ∧ ∀ u v, G.Adj u v → Disjoint (openTri a b
  -- c) (segment u v)}` is nonempty!
  have hCab_ne : (Finset.univ.filter fun c : ↥V ↦ 0 < orient2D a.1 b.1 c.1 ∧
      ∀ u v : ↥V, G.Adj u v → Disjoint (openTri a.1 b.1 c.1) (segment ℝ u.1 v.1)).Nonempty := by
    by_cases hw_V : wStar ∈ V
    · exact ⟨⟨wStar, hw_V⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwStar_pos, hwStar_K.2.2⟩⟩
    · by_cases hside_V : ∃ c : ↥V, c.1 ∈ openSegment ℝ a.1 wStar ∨ c.1 ∈ openSegment ℝ b.1 wStar
      · obtain ⟨c, hc_seg⟩ := hside_V
        have hc_pos : 0 < orient2D a.1 b.1 c.1 := by
          rcases hc_seg with hc | hc <;> rw [openSegment_eq_image] at hc <;>
          obtain ⟨t, ⟨ht0, _⟩, ht_eq⟩ := hc <;> dsimp only at ht_eq <;>
          rw [← ht_eq, orient2D_affine_third a.1 b.1 _ wStar (1 -
            t) t (by ring)] <;> simp [mul_pos ht0 hwStar_pos]
        have hc_cl : c.1 ∈ closedTri a.1 b.1 wStar := by
          rcases hc_seg with hc | hc
          · rw [closedTri_cyclic a.1 b.1 wStar, closedTri_cyclic b.1 wStar a.1]
            have h1 := segment_subset_closedTri
              (show 0 < orient2D wStar a.1 b.1 by
                rw [orient2D_cyclic a.1 b.1 wStar, orient2D_cyclic b.1 wStar a.1] at hwStar_pos
                exact hwStar_pos)
            rw [segment_symm] at h1
            exact h1 (openSegment_subset_segment ℝ _ _ hc)
          · rw [closedTri_cyclic a.1 b.1 wStar]
            have h1 := segment_subset_closedTri
              (show 0 < orient2D b.1 wStar a.1 by rwa [← orient2D_cyclic a.1 b.1 wStar])
            exact h1 (openSegment_subset_segment ℝ _ _ hc)
        have hsub : openTri a.1 b.1 c.1 ⊆ openTri a.1 b.1 wStar :=
          openTri_subset_of_mem_closedTri hwStar_pos hc_cl hc_pos
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_pos, fun u v huv ↦
          (hwStar_K.2.2 u v huv).mono_left hsub⟩⟩
      · -- Contradiction with optimality of `wStar`!
        push Not at hside_V
        -- Every edge `e = {u, v}` of `G` NOT containing `wStar` misses `(a, wStar)` and `(b,
        -- wStar)`!
        have hdisj_of_not_w : ∀ u v : ↥V, G.Adj u v → wStar ∉ segment ℝ u.1 v.1 →
            ∃ r : ℝ, 0 < r ∧ ∀ w' ∈ Metric.ball wStar r,
              Disjoint (openTri a.1 b.1 w') (segment ℝ u.1 v.1) := by
          intro u v huv hw_not
          have haw : Disjoint (openSegment ℝ a.1 wStar) (segment ℝ u.1 v.1) :=
            disjoint_openSegment_of_disjoint_openTri hwStar_pos (hwStar_K.2.2 u v huv)
              (hside_V u).1 (hside_V v).1 (Or.inr hw_not)
          have hbw : Disjoint (openSegment ℝ b.1 wStar) (segment ℝ u.1 v.1) := by
            have hw_cyc2 : 0 < orient2D wStar a.1 b.1 := by
              rw [orient2D_cyclic a.1 b.1 wStar, orient2D_cyclic b.1 wStar a.1] at hwStar_pos
              exact hwStar_pos
            have hdisj_cyc2 : Disjoint (openTri wStar a.1 b.1) (segment ℝ u.1 v.1) := by
              rw [← openTri_cyclic b.1 wStar a.1, ← openTri_cyclic a.1 b.1 wStar]
              exact hwStar_K.2.2 u v huv
            have h2 := disjoint_openSegment_of_disjoint_openTri hw_cyc2 hdisj_cyc2
              (fun h ↦ (hside_V u).2 (openSegment_symm ℝ wStar b.1 ▸ h))
              (fun h ↦ (hside_V v).2 (openSegment_symm ℝ wStar b.1 ▸ h))
              (Or.inl hw_not)
            rwa [openSegment_symm] at h2
          have hab_disj : s(a.1, b.1) ≠ s(u.1, v.1) →
              Disjoint (openSegment ℝ a.1 b.1) (segment ℝ u.1 v.1) := by
            intro hne_val
            have hne : s(a, b) ≠ s(u, v) := fun heq ↦ hne_val (by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap)
            rw [Set.disjoint_left]
            intro z hz1 hz2
            rw [segment_eq_image] at hz2
            obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz2
            rcases eq_or_lt_of_le hs0 with rfl | hs0'
            · exact hG_adm.no_vert_in_openEdge a b u hab (by simpa using hz1)
            · rcases eq_or_lt_of_le hs1 with rfl | hs1'
              · exact hG_adm.no_vert_in_openEdge a b v hab (by simpa using hz1)
              · exact Set.disjoint_left.mp (hG_adm.edges_disjoint_open a b u v hab huv hne)
                  hz1 (by rw [openSegment_eq_image]; exact ⟨s, ⟨hs0', hs1'⟩, rfl⟩)
          exact exists_ball_disjoint_seg hwStar_pos (hwStar_K.2.2 u v huv) hw_not haw hbw hab_disj
        -- Now split on whether ANY edge of `G` contains `wStar`!
        by_cases hex_edge : ∃ u v : ↥V, G.Adj u v ∧ wStar ∈ segment ℝ u.1 v.1
        · obtain ⟨u, v, huv, hw_uv⟩ := hex_edge
          -- Since `wStar ∉ V`, `wStar ∈ openSegment ℝ u v`, and NO other edge of `G` contains
          -- `wStar`!
          have hw_open : wStar ∈ openSegment ℝ u.1 v.1 := by
            rw [segment_eq_image] at hw_uv
            obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hw_uv
            rcases eq_or_lt_of_le hs0 with rfl | hs0'
            · exact absurd (by simp) hw_V
            · rcases eq_or_lt_of_le hs1 with rfl | hs1'
              · exact absurd (by simp) hw_V
              · rw [openSegment_eq_image]; exact ⟨s, ⟨hs0', hs1'⟩, rfl⟩
          have hother_not : ∀ u' v' : ↥V, G.Adj u' v' → s(u', v') ≠ s(u, v) →
              wStar ∉ segment ℝ u'.1 v'.1 := by
            intro u' v' huv' hne' hmem
            rw [segment_eq_image] at hmem
            obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hmem
            rcases eq_or_lt_of_le hs0 with rfl | hs0'
            · exact hw_V (by simp)
            · rcases eq_or_lt_of_le hs1 with rfl | hs1'
              · exact hw_V (by simp)
              · exact Set.disjoint_left.mp (hG_adm.edges_disjoint_open u v u' v' huv huv' hne'.symm)
                  hw_open (by rw [openSegment_eq_image]; exact ⟨s, ⟨hs0', hs1'⟩, rfl⟩)
          -- Uniform ball radius `r > 0` avoiding all OTHER edges of `G`!
          let E_other := G.edgeFinset.erase s(u, v)
          have hball_other : ∃ r : ℝ, 0 < r ∧ ∀ w' ∈ Metric.ball wStar r,
              ∀ u' v' : ↥V, G.Adj u' v' → s(u', v') ≠ s(u, v) →
                Disjoint (openTri a.1 b.1 w') (segment ℝ u'.1 v'.1) := by
            by_cases hneE : E_other.Nonempty
            · have hch : ∀ e ∈ E_other, ∃ r : ℝ, 0 < r ∧ ∀ u' v' : ↥V, s(u', v') = e →
                  ∀ w' ∈ Metric.ball wStar r,
                    Disjoint (openTri a.1 b.1 w') (segment ℝ u'.1 v'.1) := by
                intro e he
                induction e using Sym2.ind with | _ u' v' =>
                have hne' : s(u', v') ≠ s(u, v) := (Finset.mem_erase.mp he).1
                have huv' : G.Adj u' v' := SimpleGraph.mem_edgeFinset.mp (Finset.mem_erase.mp he).2
                obtain ⟨r, hr, hbr⟩ := hdisj_of_not_w u' v' huv' (hother_not u' v' huv' hne')
                refine ⟨r, hr, fun u'' v'' heq w' hw' ↦ ?_⟩
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hbr w' hw'
                · rw [segment_symm]; exact hbr w' hw'
              choose rad hrad_pos hrad_spec using hch
              set r := E_other.inf' hneE fun e ↦ if he : e ∈ E_other then rad e he else 1
              have hr_pos : 0 < r := by
                rw [Finset.lt_inf'_iff]; intro e he; simp only [he,
                  ↓reduceDIte]; exact hrad_pos e he
              refine ⟨r, hr_pos, fun w' hw' u' v' huv' hne' ↦ ?_⟩
              have he : s(u', v') ∈ E_other :=
                Finset.mem_erase.mpr ⟨hne', SimpleGraph.mem_edgeFinset.mpr huv'⟩
              have hle : r ≤ rad s(u', v') he := by
                have := Finset.inf'_le (f :=
                  fun e' ↦ if he' : e' ∈ E_other then rad e' he' else 1) he
                simpa only [he, ↓reduceDIte] using this
              exact hrad_spec s(u', v') he u' v' rfl w' (Metric.ball_subset_ball hle hw')
            · refine ⟨1, zero_lt_one, fun _ _ u' v' huv' hne' ↦ ?_⟩
              exact absurd ⟨s(u', v'), Finset.mem_erase.mpr ⟨hne',
                SimpleGraph.mem_edgeFinset.mpr huv'⟩⟩ hneE
          obtain ⟨r, hr_pos, hbr_other⟩ := hball_other
          -- Slide `wStar` slightly along `segment u v` toward whichever endpoint increases
          -- `orient2D a b`
          -- (or decreases `dotAB` if `u v` is parallel to `a b`)!
          have hslide : ∀ x : ↥V, x = u ∨ x = v →
              ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
                let w' := (1 - δ) • wStar + δ • x.1
                w' ∈ closedTri p₀ p₁ p₂ ∧ w' ∈ segment ℝ u.1 v.1 ∧ w' ∈ Metric.ball wStar r ∧
                0 < orient2D a.1 b.1 w' := by
            intro x hx
            have hx_seg : x.1 ∈ segment ℝ u.1 v.1 := by
              rcases hx with rfl | rfl
              · exact left_mem_segment ℝ _ _
              · exact right_mem_segment ℝ _ _
            set δ : ℝ := min (1 / 2)
              (min (r / (2 * (dist x.1 wStar + 1)))
                (orient2D a.1 b.1 wStar / (2 * (|orient2D a.1 b.1 x.1 - orient2D a.1 b.1 wStar| +
                  1))))
            have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
            have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
            refine ⟨δ, hδ0, hδ1,
              (convex_closedTri p₀ p₁ p₂) hwStar_K.1 (hV_sub x.1 x.2)
                (sub_nonneg.mpr hδ1.le) hδ0.le (by ring),
              (convex_segment u.1 v.1) (openSegment_subset_segment ℝ _ _ hw_open) hx_seg
                (sub_nonneg.mpr hδ1.le) hδ0.le (by ring), ?_, ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm]
              have hsub : ((1 - δ) • wStar + δ • x.1) - wStar = δ • (x.1 - wStar) := by module
              rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0, ← dist_eq_norm]
              have hle : δ ≤ r / (2 * (dist x.1 wStar + 1)) :=
                (min_le_right _ _).trans (min_le_left _ _)
              calc δ * dist x.1 wStar ≤ (r / (2 * (dist x.1 wStar + 1))) * dist x.1 wStar :=
                    mul_le_mul_of_nonneg_right hle dist_nonneg
                _ < r := by rw [div_mul_eq_mul_div,
                  div_lt_iff₀ (by positivity)]; nlinarith [dist_nonneg (x := x.1) (y := wStar)]
            · rw [orient2D_affine_third a.1 b.1 wStar x.1 (1 - δ) δ (by ring)]
              have hle : δ ≤ orient2D a.1 b.1 wStar /
                  (2 * (|orient2D a.1 b.1 x.1 - orient2D a.1 b.1 wStar| + 1)) :=
                (min_le_right _ _).trans (min_le_right _ _)
              have hlt : δ * |orient2D a.1 b.1 x.1 -
                orient2D a.1 b.1 wStar| < orient2D a.1 b.1 wStar := by
                calc δ * |orient2D a.1 b.1 x.1 - orient2D a.1 b.1 wStar|
                    ≤ (orient2D a.1 b.1 wStar / (2 * (|orient2D a.1 b.1 x.1 -
                      orient2D a.1 b.1 wStar| + 1))) *
                        |orient2D a.1 b.1 x.1 - orient2D a.1 b.1 wStar| :=
                      mul_le_mul_of_nonneg_right hle (abs_nonneg _)
                  _ < orient2D a.1 b.1 wStar := by
                      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                      nlinarith [abs_nonneg (orient2D a.1 b.1 x.1 - orient2D a.1 b.1 wStar)]
              nlinarith [neg_abs_le (orient2D a.1 b.1 x.1 - orient2D a.1 b.1 wStar)]
          have hmemK_of_slide : ∀ (x : ↥V) (hx : x = u ∨ x = v),
              let δ := Classical.choose (hslide x hx)
              let w' := (1 - δ) • wStar + δ • x.1
              w' ∈ K := by
            intro x hx
            have hs := Classical.choose_spec (hslide x hx)
            refine ⟨hs.2.2.1, hs.2.2.2.2.2.le, fun u' v' huv' ↦ ?_⟩
            by_cases heq : s(u', v') = s(u, v)
            · have hseg_eq : segment ℝ u'.1 v'.1 = segment ℝ u.1 v.1 := by
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · exact segment_symm ℝ _ _
              rw [hseg_eq]
              exact openTri_disjoint_seg_of_slide hwStar_pos hs.2.2.2.2.2 hw_open hs.2.2.2.1
                (hwStar_K.2.2 u v huv)
            · exact hbr_other _ hs.2.2.2.2.1 u' v' huv' heq
          by_cases hu_gt : orient2D a.1 b.1 wStar < orient2D a.1 b.1 u.1
          · set δu := Classical.choose (hslide u (Or.inl rfl))
            have hs := Classical.choose_spec (hslide u (Or.inl rfl))
            have hw'K : (1 - δu) • wStar + δu • u.1 ∈ K := hmemK_of_slide u (Or.inl rfl)
            have hori_gt : hMax < orient2D a.1 b.1 ((1 - δu) • wStar + δu • u.1) := by
              rw [orient2D_affine_third a.1 b.1 wStar u.1 (1 - δu) δu (by ring), ← hwStar_max.2]
              nlinarith [hs.1, hu_gt]
            exact False.elim (not_lt_of_ge (hw_h_max hw'K) hori_gt)
          · by_cases hv_gt : orient2D a.1 b.1 wStar < orient2D a.1 b.1 v.1
            · set δv := Classical.choose (hslide v (Or.inr rfl))
              have hs := Classical.choose_spec (hslide v (Or.inr rfl))
              have hw'K : (1 - δv) • wStar + δv • v.1 ∈ K := hmemK_of_slide v (Or.inr rfl)
              have hori_gt : hMax < orient2D a.1 b.1 ((1 - δv) • wStar + δv • v.1) := by
                rw [orient2D_affine_third a.1 b.1 wStar v.1 (1 - δv) δv (by ring), ← hwStar_max.2]
                nlinarith [hs.1, hv_gt]
              exact False.elim (not_lt_of_ge (hw_h_max hw'K) hori_gt)
            · -- Both `orient2D a b u, orient2D a b v ≤ orient2D a b wStar`,
              -- while `wStar ∈ openSegment u v`, so `orient2D a b u = orient2D a b v = hMax`!
              push Not at hu_gt hv_gt
              rw [openSegment_eq_image] at hw_open
              obtain ⟨s, ⟨hs0, hs1⟩, hw_eq⟩ := hw_open
              dsimp only at hw_eq
              have hlin : (1 - s) * orient2D a.1 b.1 u.1 + s * orient2D a.1 b.1 v.1 =
                  orient2D a.1 b.1 wStar := by
                rw [← orient2D_affine_third a.1 b.1 u.1 v.1 (1 - s) s (by ring), hw_eq]
              have hu_eq : orient2D a.1 b.1 u.1 = hMax := by nlinarith [hwStar_max.2]
              have hv_eq : orient2D a.1 b.1 v.1 = hMax := by nlinarith [hwStar_max.2]
              -- Since `u ≠ v` and `orient2D a b (u - v) = 0`, `dotAB u ≠ dotAB v`!
              have hdot_ne : dotAB u.1 ≠ dotAB v.1 := by
                intro hdeq
                have huv_ne : u.1 - v.1 ≠ 0 :=
                  sub_ne_zero.mpr (fun h ↦ G.ne_of_adj huv (Subtype.ext h))
                have hab_ne : b.1 - a.1 ≠ 0 :=
                  sub_ne_zero.mpr (fun h ↦ G.ne_of_adj hab (Subtype.ext h.symm))
                have hdot0 : (u.1 - v.1).re * (b.1 - a.1).re + (u.1 - v.1).im * (b.1 - a.1).im =
                  0 := by
                  simp only [dotAB, Complex.sub_re, Complex.sub_im] at hdeq ⊢; linarith
                have hcro0 : (b.1 - a.1).re * (u.1 - v.1).im - (b.1 - a.1).im * (u.1 - v.1).re =
                  0 := by
                  have := sub_eq_zero.mpr (hu_eq.trans hv_eq.symm)
                  simp only [orient2D_def, Complex.sub_re, Complex.sub_im] at this ⊢; linarith
                have hprod : ((u.1 - v.1).re ^ 2 + (u.1 - v.1).im ^ 2) *
                    ((b.1 - a.1).re ^ 2 + (b.1 - a.1).im ^ 2) = 0 := by nlinarith
                have hp1 : 0 < (u.1 - v.1).re ^ 2 + (u.1 - v.1).im ^ 2 := by
                  have h := Complex.normSq_pos.mpr huv_ne
                  rw [Complex.normSq_apply] at h; nlinarith
                have hp2 : 0 < (b.1 - a.1).re ^ 2 + (b.1 - a.1).im ^ 2 := by
                  have h := Complex.normSq_pos.mpr hab_ne
                  rw [Complex.normSq_apply] at h; nlinarith
                nlinarith
              have hdot_w : dotAB wStar = (1 - s) * dotAB u.1 + s * dotAB v.1 := by
                rw [← hw_eq]
                simp only [dotAB, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                  Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im]
                ring
              rcases lt_or_gt_of_ne hdot_ne with hlt | hgt
              · -- `dotAB u < dotAB wStar`: slide toward `u`!
                set δu := Classical.choose (hslide u (Or.inl rfl))
                have hs := Classical.choose_spec (hslide u (Or.inl rfl))
                have hδu : 0 < δu := hs.1
                have hdu_lt : dotAB u.1 < dotAB wStar := by nlinarith
                have hw'K : (1 - δu) • wStar + δu • u.1 ∈ K := hmemK_of_slide u (Or.inl rfl)
                have hw'Kmax : (1 - δu) • wStar + δu • u.1 ∈ Kmax := ⟨hw'K, by
                  rw [orient2D_affine_third a.1 b.1 wStar u.1 (1 - δu) δu (by ring), hwStar_max.2,
                    hu_eq]; ring⟩
                have hdot_lt : dotAB ((1 - δu) • wStar + δu • u.1) < dotAB wStar := by
                  have h1 : dotAB ((1 - δu) • wStar + δu • u.1) =
                      (1 - δu) * dotAB wStar + δu * dotAB u.1 := by
                    simp only [dotAB, Complex.add_re, Complex.add_im, Complex.sub_re,
                      Complex.sub_im,
                      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                      Complex.ofReal_im]; ring
                  rw [h1]; nlinarith
                exact False.elim (not_lt_of_ge (hwStar_min hw'Kmax) hdot_lt)
              · set δv := Classical.choose (hslide v (Or.inr rfl))
                have hs := Classical.choose_spec (hslide v (Or.inr rfl))
                have hδv : 0 < δv := hs.1
                have hdv_lt : dotAB v.1 < dotAB wStar := by nlinarith
                have hw'K : (1 - δv) • wStar + δv • v.1 ∈ K := hmemK_of_slide v (Or.inr rfl)
                have hw'Kmax : (1 - δv) • wStar + δv • v.1 ∈ Kmax := ⟨hw'K, by
                  rw [orient2D_affine_third a.1 b.1 wStar v.1 (1 - δv) δv (by ring), hwStar_max.2,
                    hv_eq]; ring⟩
                have hdot_lt : dotAB ((1 - δv) • wStar + δv • v.1) < dotAB wStar := by
                  have h1 : dotAB ((1 - δv) • wStar + δv • v.1) =
                      (1 - δv) * dotAB wStar + δv * dotAB v.1 := by
                    simp only [dotAB, Complex.add_re, Complex.add_im, Complex.sub_re,
                      Complex.sub_im,
                      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                      Complex.ofReal_im]; ring
                  rw [h1]; nlinarith
                exact False.elim (not_lt_of_ge (hwStar_min hw'Kmax) hdot_lt)
        · -- No edge of `G` contains `wStar`; since `perimGraph ≤ G` covers `∂(closedTri)`,
          -- `wStar ∈ openTri p₀ p₁ p₂`, so moving `wStar` slightly in direction `n = I * (b - a)`
          -- strictly increases `orient2D a b`!
          push Not at hex_edge
          have hw_openF : wStar ∈ openTri p₀ p₁ p₂ := by
            by_contra hnot_o
            have hnot_side : ∀ {q₀ q₁ : ℂ}, q₀ ∈ V → q₁ ∈ V → q₀ ≠ q₁ →
                (∀ u v : ↥V, IsConsecOnSeg V q₀ q₁ u v → G.Adj u v) →
                wStar ∉ segment ℝ q₀ q₁ := by
              intro q₀ q₁ hq0 hq1 hne hadj_s hmem
              have hsub := side_subset_union_perimGraph hq0 hq1 hne hmem
              simp only [Set.mem_iUnion] at hsub
              obtain ⟨u, v, hcon, hseg⟩ := hsub
              exact hex_edge u v (hadj_s u v hcon) hseg
            have hp01 : p₀ ≠ p₁ := fun h ↦ by subst h; simp at hp
            have hp12 : p₁ ≠ p₂ := fun h ↦ by subst h; simp at hp
            have hp20 : p₂ ≠ p₀ := fun h ↦ by subst h; simp at hp
            rcases mem_sides_of_mem_closedTri_not_openTri hp hwStar_K.1 hnot_o with h | h | h
            · exact hnot_side hp0 hp1 hp01
                (fun _ _ hs ↦ hG_perim ((perimGraph_adj _ _ _ _ _ _).mpr (Or.inl hs))) h
            · exact hnot_side hp1 hp2 hp12
                (fun _ _ hs ↦ hG_perim ((perimGraph_adj _ _ _ _ _ _).mpr (Or.inr (Or.inl hs)))) h
            · exact hnot_side hp2 hp0 hp20
                (fun _ _ hs ↦ hG_perim ((perimGraph_adj _ _ _ _ _ _).mpr (Or.inr (Or.inr hs)))) h
          obtain ⟨rF, hrF, hballF⟩ := Metric.isOpen_iff.mp (isOpen_openTri p₀ p₁ p₂) wStar hw_openF
          -- Uniform ball radius `rE > 0` avoiding all edges of `G`.
          let E := G.edgeFinset
          have hE_ne : E.Nonempty := ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab⟩
          have hch : ∀ e ∈ E, ∃ r : ℝ, 0 < r ∧ ∀ u v : ↥V, s(u, v) = e →
              ∀ w' ∈ Metric.ball wStar r, Disjoint (openTri a.1 b.1 w') (segment ℝ u.1 v.1) := by
            intro e he
            induction e using Sym2.ind with | _ u v =>
            have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
            obtain ⟨r, hr, hbr⟩ := hdisj_of_not_w u v huv (hex_edge u v huv)
            refine ⟨r, hr, fun u' v' heq w' hw' ↦ ?_⟩
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hbr w' hw'
            · rw [segment_symm]; exact hbr w' hw'
          choose rad hrad_pos hrad_spec using hch
          set rE := E.inf' hE_ne fun e ↦ if he : e ∈ E then rad e he else 1
          have hrE_pos : 0 < rE := by
            rw [Finset.lt_inf'_iff]; intro e he; simp only [he, ↓reduceDIte]; exact hrad_pos e he
          set r := min rF rE
          have hr_pos : 0 < r := lt_min hrF hrE_pos
          set n : ℂ := Complex.I * (b.1 - a.1)
          have hba_ne : b.1 - a.1 ≠ 0 :=
            sub_ne_zero.mpr (fun h ↦ G.ne_of_adj hab (Subtype.ext h.symm))
          have hnorm_n : 0 < ‖n‖ := by simp [n, hba_ne]
          set w' : ℂ := wStar + (r / (2 * ‖n‖)) • n
          have hw'_ball : w' ∈ Metric.ball wStar r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : w' - wStar = (r / (2 * ‖n‖)) • n := by simp [w']
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            have hmul : r / (2 * ‖n‖) * ‖n‖ = r / 2 := by field_simp [hnorm_n.ne']
            linarith
          have hw'_ori : hMax < orient2D a.1 b.1 w' := by
            have h1 : orient2D a.1 b.1 w' = orient2D a.1 b.1 wStar +
                (r / (2 * ‖n‖)) * ((b.1 - a.1).re ^ 2 + (b.1 - a.1).im ^ 2) := by
              simp only [w', n, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
                Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re,
                Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
              ring
            rw [h1, hwStar_max.2]
            have hsq : 0 < (b.1 - a.1).re ^ 2 + (b.1 - a.1).im ^ 2 := by
              have := Complex.normSq_pos.mpr hba_ne; rw [Complex.normSq_apply] at this; nlinarith
            have : 0 < r / (2 * ‖n‖) := by positivity
            nlinarith
          have hw'_K : w' ∈ K := by
            refine ⟨openTri_subset_closedTri p₀ p₁ p₂
                (hballF (Metric.ball_subset_ball (min_le_left _ _) hw'_ball)),
              by linarith [hhMax_pos], fun u v huv ↦ ?_⟩
            have he : s(u, v) ∈ E := SimpleGraph.mem_edgeFinset.mpr huv
            have hle : r ≤ rad s(u, v) he := by
              have h1 := Finset.inf'_le (f := fun e' ↦ if he' : e' ∈ E then rad e' he' else 1) he
              simp only [he, ↓reduceDIte] at h1
              exact (min_le_right _ _).trans h1
            exact hrad_spec s(u, v) he u v rfl w' (Metric.ball_subset_ball hle hw'_ball)
          exact False.elim (not_lt_of_ge (hw_h_max hw'_K) hw'_ori)
  -- Step 5: Pick `cStar ∈ C_ab` minimizing `orient2D a b c`!
  let Cab := Finset.univ.filter fun c : ↥V ↦ 0 < orient2D a.1 b.1 c.1 ∧
    ∀ u v : ↥V, G.Adj u v → Disjoint (openTri a.1 b.1 c.1) (segment ℝ u.1 v.1)
  obtain ⟨cStar, hcStar_mem, hcStar_min⟩ :=
    Cab.exists_min_image (fun c : ↥V ↦ orient2D a.1 b.1 c.1) hCab_ne
  have hcStar_pos : 0 < orient2D a.1 b.1 cStar.1 := (Finset.mem_filter.mp hcStar_mem).2.1
  have hcStar_disj : ∀ u v : ↥V, G.Adj u v →
    Disjoint (openTri a.1 b.1 cStar.1) (segment ℝ u.1 v.1) :=
    (Finset.mem_filter.mp hcStar_mem).2.2
  -- No vertex of `V` lies in `openTri a b cStar`, `openSegment a cStar`, or `openSegment b cStar`!
  have hno_v_in : ∀ v : ↥V, v.1 ∉ openTri a.1 b.1 cStar.1 := by
    intro v hv
    have hv' := (mem_openTri_iff _ _ _ _).mp hv
    have hv_pos : 0 < orient2D a.1 b.1 v.1 := hv'.1
    have hsub : openTri a.1 b.1 v.1 ⊆ openTri a.1 b.1 cStar.1 :=
      openTri_subset_of_mem_closedTri hcStar_pos (openTri_subset_closedTri _ _ _ hv) hv_pos
    have hv_mem : v ∈ Cab := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_pos,
      fun u w huw ↦ (hcStar_disj u w huw).mono_left hsub⟩
    have hle := hcStar_min v hv_mem
    have hlt : orient2D a.1 b.1 v.1 < orient2D a.1 b.1 cStar.1 := by
      have := orient2D_sum_eq a.1 b.1 cStar.1 v.1; linarith [hv'.2.1, hv'.2.2]
    linarith
  have hno_v_ac : ∀ v : ↥V, v.1 ∉ openSegment ℝ a.1 cStar.1 := by
    intro v hv
    have hv_pos : 0 < orient2D a.1 b.1 v.1 := by
      rw [openSegment_eq_image] at hv; obtain ⟨t, ⟨ht0, _⟩, ht_eq⟩ := hv
      dsimp only at ht_eq
      rw [← ht_eq, orient2D_affine_third a.1 b.1 a.1 cStar.1 (1 -
        t) t (by ring)]; simp [mul_pos ht0 hcStar_pos]
    have hv_lt : orient2D a.1 b.1 v.1 < orient2D a.1 b.1 cStar.1 := by
      rw [openSegment_eq_image] at hv; obtain ⟨t, ⟨_, ht1⟩, ht_eq⟩ := hv
      dsimp only at ht_eq
      rw [← ht_eq, orient2D_affine_third a.1 b.1 a.1 cStar.1 (1 - t) t (by ring)]; simp; nlinarith
    have hv_cl : v.1 ∈ closedTri a.1 b.1 cStar.1 := by
      rw [closedTri_cyclic a.1 b.1 cStar.1, closedTri_cyclic b.1 cStar.1 a.1]
      have h1 := segment_subset_closedTri (show 0 < orient2D cStar.1 a.1 b.1 by
        rw [orient2D_cyclic a.1 b.1 cStar.1,
          orient2D_cyclic b.1 cStar.1 a.1] at hcStar_pos; exact hcStar_pos)
      rw [segment_symm] at h1
      exact h1 (openSegment_subset_segment ℝ _ _ hv)
    have hsub := openTri_subset_of_mem_closedTri hcStar_pos hv_cl hv_pos
    have hv_mem : v ∈ Cab := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_pos,
      fun u w huw ↦ (hcStar_disj u w huw).mono_left hsub⟩
    linarith [hcStar_min v hv_mem]
  have hno_v_bc : ∀ v : ↥V, v.1 ∉ openSegment ℝ b.1 cStar.1 := by
    intro v hv
    have hv_pos : 0 < orient2D a.1 b.1 v.1 := by
      rw [openSegment_eq_image] at hv; obtain ⟨t, ⟨ht0, _⟩, ht_eq⟩ := hv
      dsimp only at ht_eq
      rw [← ht_eq, orient2D_affine_third a.1 b.1 b.1 cStar.1 (1 -
        t) t (by ring)]; simp [mul_pos ht0 hcStar_pos]
    have hv_lt : orient2D a.1 b.1 v.1 < orient2D a.1 b.1 cStar.1 := by
      rw [openSegment_eq_image] at hv; obtain ⟨t, ⟨_, ht1⟩, ht_eq⟩ := hv
      dsimp only at ht_eq
      rw [← ht_eq, orient2D_affine_third a.1 b.1 b.1 cStar.1 (1 - t) t (by ring)]; simp; nlinarith
    have hv_cl : v.1 ∈ closedTri a.1 b.1 cStar.1 := by
      rw [closedTri_cyclic a.1 b.1 cStar.1]
      exact segment_subset_closedTri (orient2D_cyclic a.1 b.1 cStar.1 ▸ hcStar_pos)
        (openSegment_subset_segment ℝ _ _ hv)
    have hsub := openTri_subset_of_mem_closedTri hcStar_pos hv_cl hv_pos
    have hv_mem : v ∈ Cab := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_pos,
      fun u w huw ↦ (hcStar_disj u w huw).mono_left hsub⟩
    linarith [hcStar_min v hv_mem]
  -- By maximality of `G`, both `{a, cStar}` and `{b, cStar}` MUST already be edges of `G`!
  have hadj_of_open_disj : ∀ x y : ↥V, x ≠ y → (∀ v : ↥V, v.1 ∉ openSegment ℝ x.1 y.1) →
      (∀ u v : ↥V, G.Adj u v → s(u, v) ≠ s(x, y) →
        Disjoint (openSegment ℝ x.1 y.1) (openSegment ℝ u.1 v.1)) → G.Adj x y := by
    intro x y hxy hnov hdisj_e
    let G' : SimpleGraph ↥V := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
    have hG_le : G ≤ G' := le_sup_left
    have hG'_adm : IsAdmissiblePSLG G' := by
      have hadj_iff : ∀ u v : ↥V, G'.Adj u v ↔ G.Adj u v ∨ s(u, v) = s(x, y) := by
        intro u v
        simp only [G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · right; refine ⟨h, fun huv ↦ hxy ?_⟩
            subst huv
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      refine ⟨fun u v w huv ↦ ?_, fun u₁ v₁ u₂ v₂ h1 h2 hne ↦ ?_⟩
      · rcases (hadj_iff u v).mp huv with h | h
        · exact hG_adm.no_vert_in_openEdge u v w h
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnov w
          · rw [openSegment_symm]; exact hnov w
      · rcases (hadj_iff u₁ v₁).mp h1 with h1' | h1' <;>
          rcases (hadj_iff u₂ v₂).mp h2 with h2' | h2'
        · exact hG_adm.edges_disjoint_open u₁ v₁ u₂ v₂ h1' h2' hne
        · rcases Sym2.eq_iff.mp h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hdisj_e u₁ v₁ h1' hne).symm
          · rw [openSegment_symm ℝ u₂.1 v₂.1]
            exact (hdisj_e u₁ v₁ h1' (fun h ↦ hne (h.trans Sym2.eq_swap))).symm
        · rcases Sym2.eq_iff.mp h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdisj_e u₂ v₂ h2' hne.symm
          · rw [openSegment_symm ℝ u₁.1 v₁.1]
            exact hdisj_e u₂ v₂ h2' (fun h ↦ hne (Sym2.eq_swap.trans h.symm))
        · exact absurd (h1'.trans h2'.symm) hne
    have hEq := hG_max G' hG_le hG'_adm
    rw [← hEq]
    exact Or.inr ⟨rfl, hxy⟩
  have ha_ne_c : a ≠ cStar := fun h ↦ by subst h; simp at hcStar_pos
  have hb_ne_c : b ≠ cStar := fun h ↦ by subst h; simp at hcStar_pos
  have hopen_disj_edge : ∀ {x y z : ↥V}, 0 < orient2D x.1 y.1 z.1 →
      (∀ v : ↥V, v.1 ∉ openSegment ℝ x.1 z.1) →
      (∀ u v : ↥V, G.Adj u v → Disjoint (openTri x.1 y.1 z.1) (segment ℝ u.1 v.1)) →
      ∀ u v : ↥V, G.Adj u v → s(u, v) ≠ s(x, z) →
        Disjoint (openSegment ℝ x.1 z.1) (openSegment ℝ u.1 v.1) := by
    intro x y z hxyz hnov hdisj_t u v huv hne
    have hxz_ne : x ≠ z := fun h ↦ by subst h; simp at hxyz
    by_cases hx_in : x.1 ∈ segment ℝ u.1 v.1
    · -- Since `no_vert_in_openEdge`, `x` MUST be an endpoint `u` or `v`!
      have hx_end : x = u ∨ x = v := by
        rw [segment_eq_image] at hx_in
        obtain ⟨s, ⟨hs0, hs1⟩, hs_eq⟩ := hx_in
        rcases eq_or_lt_of_le hs0 with rfl | hs0'
        · left; exact Subtype.ext (by simpa using hs_eq.symm)
        · rcases eq_or_lt_of_le hs1 with rfl | hs1'
          · right; exact Subtype.ext (by simpa using hs_eq.symm)
          · exact absurd (by rw [openSegment_eq_image]; exact ⟨s, ⟨hs0', hs1'⟩, hs_eq⟩)
              (hG_adm.no_vert_in_openEdge u v x huv)
      -- Two rays from the same endpoint `x`: if their open segments meet, they are collinear, so
      -- one
      -- endpoint lies in the other's open segment (or they coincide)!
      rw [Set.disjoint_left]
      intro p hp1 hp2
      have hcol_disj : ∀ {w : ↥V}, G.Adj x w → w ≠ z →
          p ∈ openSegment ℝ x.1 z.1 → p ∈ openSegment ℝ x.1 w.1 → False := by
        intro w hxw hwz hpz hpw
        rw [openSegment_eq_image] at hpz hpw
        obtain ⟨sz, ⟨hsz0, hsz1⟩, hpz_eq⟩ := hpz
        obtain ⟨sw, ⟨hsw0, hsw1⟩, hpw_eq⟩ := hpw
        dsimp only at hpz_eq hpw_eq
        have hvec : sz • (z.1 - x.1) = sw • (w.1 - x.1) := by
          have h1 : p - x.1 = sz • (z.1 - x.1) := by rw [← hpz_eq]; module
          have h2 : p - x.1 = sw • (w.1 - x.1) := by rw [← hpw_eq]; module
          exact h1.symm.trans h2
        rcases lt_trichotomy sz sw with hlt | heq | hgt
        · -- `w = (1 - sz/sw) • x + (sz/sw) • z ∈ openSegment x z`!
          have hw_in : w.1 ∈ openSegment ℝ x.1 z.1 := by
            rw [openSegment_eq_image]
            refine ⟨sz / sw, ⟨div_pos hsz0 hsw0, (div_lt_one hsw0).mpr hlt⟩, ?_⟩
            dsimp only
            have hw_sub : w.1 - x.1 = (sz / sw) • (z.1 - x.1) := by
              have hsc := congrArg (sw⁻¹ • ·) hvec.symm
              rw [inv_smul_smul₀ hsw0.ne', smul_smul, inv_mul_eq_div] at hsc; exact hsc
            have : (1 - sz / sw) • x.1 + (sz / sw) • z.1 = x.1 + (sz / sw) • (z.1 - x.1) := by
              module
            rw [this, ← hw_sub]; ring
          exact hnov w hw_in
        · subst heq
          have hzw : z.1 - x.1 = w.1 - x.1 := smul_right_injective ℂ hsz0.ne' hvec
          exact hwz (Subtype.ext (by linear_combination -hzw))
        · have hz_in : z.1 ∈ openSegment ℝ x.1 w.1 := by
            rw [openSegment_eq_image]
            refine ⟨sw / sz, ⟨div_pos hsw0 hsz0, (div_lt_one hsz0).mpr hgt⟩, ?_⟩
            dsimp only
            have hz_sub : z.1 - x.1 = (sw / sz) • (w.1 - x.1) := by
              have hsc := congrArg (sz⁻¹ • ·) hvec
              rw [inv_smul_smul₀ hsz0.ne', smul_smul, inv_mul_eq_div] at hsc; exact hsc
            have : (1 - sw / sz) • x.1 + (sw / sz) • w.1 = x.1 + (sw / sz) • (w.1 - x.1) := by
              module
            rw [this, ← hz_sub]; ring
          exact hG_adm.no_vert_in_openEdge x w z hxw hz_in
      rcases hx_end with rfl | rfl
      · exact hcol_disj huv (fun h ↦ hne (by rw [h])) hp1 hp2
      · exact hcol_disj huv.symm (fun h ↦ hne (by rw [h, Sym2.eq_swap])) hp1
          (by rwa [openSegment_symm])
    · by_cases hz_in : z.1 ∈ segment ℝ u.1 v.1
      · have hz_end : z = u ∨ z = v := by
          rw [segment_eq_image] at hz_in
          obtain ⟨s, ⟨hs0, hs1⟩, hs_eq⟩ := hz_in
          rcases eq_or_lt_of_le hs0 with rfl | hs0'
          · left; exact Subtype.ext (by simpa using hs_eq.symm)
          · rcases eq_or_lt_of_le hs1 with rfl | hs1'
            · right; exact Subtype.ext (by simpa using hs_eq.symm)
            · exact absurd (by rw [openSegment_eq_image]; exact ⟨s, ⟨hs0', hs1'⟩, hs_eq⟩)
                (hG_adm.no_vert_in_openEdge u v z huv)
        rw [Set.disjoint_left]
        intro p hp1 hp2
        have hp1' : p ∈ openSegment ℝ z.1 x.1 := by rwa [openSegment_symm]
        have hcol_disj : ∀ {w : ↥V}, G.Adj z w → w ≠ x →
            p ∈ openSegment ℝ z.1 x.1 → p ∈ openSegment ℝ z.1 w.1 → False := by
          intro w hzw hwx hpz hpw
          rw [openSegment_eq_image] at hpz hpw
          obtain ⟨sx, ⟨hsx0, hsx1⟩, hpz_eq⟩ := hpz
          obtain ⟨sw, ⟨hsw0, hsw1⟩, hpw_eq⟩ := hpw
          dsimp only at hpz_eq hpw_eq
          have hvec : sx • (x.1 - z.1) = sw • (w.1 - z.1) := by
            have h1 : p - z.1 = sx • (x.1 - z.1) := by rw [← hpz_eq]; module
            have h2 : p - z.1 = sw • (w.1 - z.1) := by rw [← hpw_eq]; module
            exact h1.symm.trans h2
          rcases lt_trichotomy sx sw with hlt | heq | hgt
          · have hw_in : w.1 ∈ openSegment ℝ z.1 x.1 := by
              rw [openSegment_eq_image]
              refine ⟨sx / sw, ⟨div_pos hsx0 hsw0, (div_lt_one hsw0).mpr hlt⟩, ?_⟩
              dsimp only
              have hw_sub : w.1 - z.1 = (sx / sw) • (x.1 - z.1) := by
                have hsc := congrArg (sw⁻¹ • ·) hvec.symm
                rw [inv_smul_smul₀ hsw0.ne', smul_smul, inv_mul_eq_div] at hsc; exact hsc
              have : (1 - sx / sw) • z.1 + (sx / sw) • x.1 = z.1 + (sx / sw) • (x.1 - z.1) := by
                module
              rw [this, ← hw_sub]; ring
            exact hnov w (by rwa [openSegment_symm])
          · subst heq
            have hxw : x.1 - z.1 = w.1 - z.1 := smul_right_injective ℂ hsx0.ne' hvec
            exact hwx (Subtype.ext (by linear_combination -hxw))
          · have hx_in' : x.1 ∈ openSegment ℝ z.1 w.1 := by
              rw [openSegment_eq_image]
              refine ⟨sw / sx, ⟨div_pos hsw0 hsx0, (div_lt_one hsx0).mpr hgt⟩, ?_⟩
              dsimp only
              have hx_sub : x.1 - z.1 = (sw / sx) • (w.1 - z.1) := by
                have hsc := congrArg (sx⁻¹ • ·) hvec
                rw [inv_smul_smul₀ hsx0.ne', smul_smul, inv_mul_eq_div] at hsc; exact hsc
              have : (1 - sw / sx) • z.1 + (sw / sx) • w.1 = z.1 + (sw / sx) • (w.1 - z.1) := by
                module
              rw [this, ← hx_sub]; ring
            exact hG_adm.no_vert_in_openEdge z w x hzw hx_in'
        rcases hz_end with rfl | rfl
        · exact hcol_disj huv (fun h ↦ hne (by rw [h, Sym2.eq_swap])) hp1' hp2
        · exact hcol_disj huv.symm (fun h ↦ hne (by rw [h])) hp1' (by rwa [openSegment_symm])
      · exact (disjoint_openSegment_of_disjoint_openTri hxyz (hdisj_t u v huv)
          (hnov u) (hnov v) (Or.inl hx_in)).mono_right (openSegment_subset_segment ℝ _ _)
  have hadj_ac : G.Adj a cStar :=
    hadj_of_open_disj a cStar ha_ne_c hno_v_ac (hopen_disj_edge hcStar_pos hno_v_ac hcStar_disj)
  have hadj_bc : G.Adj b cStar := by
    have hcyc : 0 < orient2D cStar.1 a.1 b.1 := by
      rw [orient2D_cyclic a.1 b.1 cStar.1, orient2D_cyclic b.1 cStar.1 a.1] at hcStar_pos
      exact hcStar_pos
    have hdisj_cyc : ∀ u v : ↥V, G.Adj u v →
      Disjoint (openTri cStar.1 a.1 b.1) (segment ℝ u.1 v.1) := by
      intro u v huv
      rw [← openTri_cyclic b.1 cStar.1 a.1, ← openTri_cyclic a.1 b.1 cStar.1]
      exact hcStar_disj u v huv
    have hnov_cb : ∀ v : ↥V, v.1 ∉ openSegment ℝ cStar.1 b.1 := fun v hv ↦
      hno_v_bc v (by rwa [openSegment_symm])
    exact (hadj_of_open_disj cStar b hb_ne_c.symm hnov_cb
      (hopen_disj_edge hcyc hnov_cb hdisj_cyc)).symm
  have htri : IsEmptyTri G a b cStar :=
    ⟨hcStar_pos, hab, hadj_bc, hadj_ac.symm, hno_v_in, hcStar_disj⟩
  exact ⟨cStar, htri, fun c hc ↦ left_emptyTri_unique hG_adm hc htri⟩

/-- **Single-Triangle Constrained Triangulation Theorem**: given a CCW nondegenerate triangle
`Δ(p₀, p₁, p₂)`, a finite vertex set `V ⊆ closedTri p₀ p₁ p₂` containing `{p₀, p₁, p₂}`, and an
admissible PSLG `H₀` on `↥V`, there exists a maximal admissible PSLG `G ≥ H₀ ⊔ perimGraph` on `↥V`
such that:
1. Every edge `(a, b)` of `G` with `closedTri p₀ p₁ p₂ ∩ {z | 0 < orient2D a b z}` nonempty has a
   unique empty CCW triangle `(a, b, c)`;
2. Distinct empty triangles (as 3-vertex finsets) have disjoint open interiors;

3. The closed empty triangles cover `closedTri p₀ p₁ p₂`. -/
theorem exists_face_constrained_triangulation {p₀ p₁ p₂ : ℂ} (hp : 0 < orient2D p₀ p₁ p₂)
    {V : Finset ℂ} (hp0 : p₀ ∈ V) (hp1 : p₁ ∈ V) (hp2 : p₂ ∈ V)
    (hV_sub : ∀ v ∈ V, v ∈ closedTri p₀ p₁ p₂)
    {H₀ : SimpleGraph ↥V} (hH₀ : IsAdmissiblePSLG H₀) :
    ∃ G : SimpleGraph ↥V,
      H₀ ≤ G ∧
      perimGraph V p₀ p₁ p₂ ≤ G ∧
      IsAdmissiblePSLG G ∧
      (∀ a b : ↥V, G.Adj a b →
        (closedTri p₀ p₁ p₂ ∩ {z : ℂ | 0 < orient2D a.1 b.1 z}).Nonempty →
        ∃! c : ↥V, IsEmptyTri G a b c) ∧
      (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ↥V,
        IsEmptyTri G a₁ b₁ c₁ → IsEmptyTri G a₂ b₂ c₂ →
        ({a₁, b₁, c₁} : Finset ↥V) ≠ {a₂, b₂, c₂} →
        Disjoint (openTri a₁.1 b₁.1 c₁.1) (openTri a₂.1 b₂.1 c₂.1)) ∧
      (∀ z ∈ closedTri p₀ p₁ p₂, ∃ a b c : ↥V, IsEmptyTri G a b c ∧ z ∈ closedTri a.1 b.1 c.1) := by
  classical
  let baseG := H₀ ⊔ perimGraph V p₀ p₁ p₂
  have hbase_adm : IsAdmissiblePSLG baseG := isAdmissiblePSLG_sup_perimGraph hp hV_sub hH₀
  let admSet : Finset (SimpleGraph ↥V) :=
    Finset.univ.filter fun G' : SimpleGraph ↥V ↦ baseG ≤ G' ∧ IsAdmissiblePSLG G'
  have hadm_ne : admSet.Nonempty :=
    ⟨baseG, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hbase_adm⟩⟩
  obtain ⟨G, hG_mem, hG_max_card⟩ := admSet.exists_max_image (fun G' ↦ G'.edgeFinset.card) hadm_ne
  have hG_base : baseG ≤ G := (Finset.mem_filter.mp hG_mem).2.1
  have hG_adm : IsAdmissiblePSLG G := (Finset.mem_filter.mp hG_mem).2.2
  have hG_max : ∀ G' : SimpleGraph ↥V, G ≤ G' → IsAdmissiblePSLG G' → G' = G := by
    intro G' hle hG'_adm
    have hmem' : G' ∈ admSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG_base.trans hle, hG'_adm⟩
    have hcard_le : G'.edgeFinset.card ≤ G.edgeFinset.card := hG_max_card G' hmem'
    have hsub : G.edgeFinset ⊆ G'.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hle he
    have heq_edges : G.edgeFinset = G'.edgeFinset := Finset.eq_of_subset_of_card_le hsub hcard_le
    ext u v
    constructor
    · intro huv
      have : s(u, v) ∈ G.edgeFinset := heq_edges ▸ SimpleGraph.mem_edgeFinset.mpr huv
      exact SimpleGraph.mem_edgeFinset.mp this
    · exact fun huv ↦ hle huv
  have hleft_uniq : ∀ a b : ↥V, G.Adj a b →
      (closedTri p₀ p₁ p₂ ∩ {z : ℂ | 0 < orient2D a.1 b.1 z}).Nonempty →
      ∃! c : ↥V, IsEmptyTri G a b c := fun a b hab hl ↦
    existsUnique_left_emptyTri_of_maximal hp hp0 hp1 hp2 hV_sub hG_adm (le_sup_right.trans hG_base)
      hG_max hab hl
  -- Disjointness of distinct empty triangles!
  have hdisj_tris : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ↥V,
      IsEmptyTri G a₁ b₁ c₁ → IsEmptyTri G a₂ b₂ c₂ →
      ({a₁, b₁, c₁} : Finset ↥V) ≠ {a₂, b₂, c₂} →
      Disjoint (openTri a₁.1 b₁.1 c₁.1) (openTri a₂.1 b₂.1 c₂.1) := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ h1 h2 hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    -- Since `openTri a₁ b₁ c₁` is connected and misses all edges of `G` (including `∂(openTri a₂ b₂
    -- c₂)`),
    -- `openTri a₁ b₁ c₁ ⊆ openTri a₂ b₂ c₂` and symmetrically `openTri a₂ b₂ c₂ ⊆ openTri a₁ b₁
    -- c₁`!
    have hsub12 : openTri a₁.1 b₁.1 c₁.1 ⊆ openTri a₂.1 b₂.1 c₂.1 := by
      intro w hw
      by_contra hnot
      -- Segment `[z, w] ⊆ openTri a₁ b₁ c₁` starts in `openTri a₂ b₂ c₂` and ends outside it!
      let S := {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • z + t • w ∈ closedTri a₂.1 b₂.1 c₂.1}
      have hS_cl : IsClosed S :=
        isClosed_Icc.inter ((isClosed_closedTri a₂.1 b₂.1 c₂.1).preimage
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)))
      set ts := sSup S
      have hts_S : ts ∈ S := hS_cl.csSup_mem
        ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simpa using openTri_subset_closedTri _ _ _ hz2⟩
        (isCompact_Icc.bddAbove.mono fun _ h ↦ h.1)
      set q := (1 - ts) • z + ts • w
      have hq_1 : q ∈ openTri a₁.1 b₁.1 c₁.1 :=
        convex_openTri a₁.1 b₁.1 c₁.1 hz1 hw (sub_nonneg.mpr hts_S.1.2) hts_S.1.1 (by ring)
      have hq_not_2 : q ∉ openTri a₂.1 b₂.1 c₂.1 := by
        intro hqo
        rcases eq_or_lt_of_le hts_S.1.2 with h1' | hlt
        · exact hnot (by simpa [q, h1'] using hqo)
        · have hcont : Continuous (fun t : ℝ ↦ (1 - t) • z + t • w) :=
            ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          obtain ⟨r, hr, hball⟩ :=
            Metric.isOpen_iff.mp ((isOpen_openTri a₂.1 b₂.1 c₂.1).preimage hcont) ts hqo
          set t' := min 1 (ts + r / 2)
          have ht'_gt : ts < t' := lt_min hlt (by linarith)
          have ht'_S : t' ∈ S := ⟨⟨by linarith [hts_S.1.1], min_le_left _ _⟩,
            openTri_subset_closedTri _ _ _ (hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
              linarith [min_le_right (1 : ℝ) (ts + r / 2)]))⟩
          exact not_lt_of_ge
            (le_csSup (isCompact_Icc.bddAbove.mono fun _ (h : _ ∈ S) ↦ h.1) ht'_S) ht'_gt
      -- `q ∈ closedTri a₂ b₂ c₂ \ openTri a₂ b₂ c₂` lies on one of the 3 edges of `a₂ b₂ c₂`!
      have hside := mem_sides_of_mem_closedTri_not_openTri h2.orient_pos hts_S.2 hq_not_2
      rcases hside with hs | hs | hs
      · exact Set.disjoint_left.mp (h1.no_edge_in a₂ b₂ h2.adj_ab) hq_1 hs
      · exact Set.disjoint_left.mp (h1.no_edge_in b₂ c₂ h2.adj_bc) hq_1 hs
      · exact Set.disjoint_left.mp (h1.no_edge_in c₂ a₂ h2.adj_ca) hq_1 hs
    have hv_in_set : ∀ {x : ↥V} {u v w : ↥V}, IsEmptyTri G u v w → x.1 ∈ closedTri u.1 v.1 w.1 →
        x ∈ ({u, v, w} : Finset ↥V) := by
      intro x u v w ht hx
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hopen_of_seg : ∀ {p q : ↥V}, x ≠ p → x ≠ q → x.1 ∈ segment ℝ p.1 q.1 →
          x.1 ∈ openSegment ℝ p.1 q.1 := by
        intro p q hxp hxq hseg
        rw [segment_eq_image] at hseg
        obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := hseg
        dsimp only at ht_eq
        rcases eq_or_lt_of_le ht0 with rfl | ht0'
        · exact absurd (Subtype.ext (by simpa using ht_eq.symm)) hxp
        · rcases eq_or_lt_of_le ht1 with rfl | ht1'
          · exact absurd (Subtype.ext (by simpa using ht_eq.symm)) hxq
          · rw [openSegment_eq_image]; exact ⟨t, ⟨ht0', ht1'⟩, ht_eq⟩
      rcases mem_sides_of_mem_closedTri_not_openTri ht.orient_pos hx (ht.no_vert_in x) with
          hs | hs | hs
      · exact hG_adm.no_vert_in_openEdge u v x ht.adj_ab (hopen_of_seg hnot.1 hnot.2.1 hs)
      · exact hG_adm.no_vert_in_openEdge v w x ht.adj_bc (hopen_of_seg hnot.2.1 hnot.2.2 hs)
      · exact hG_adm.no_vert_in_openEdge w u x ht.adj_ca (hopen_of_seg hnot.2.2 hnot.1 hs)
    have hcl12 : closedTri a₁.1 b₁.1 c₁.1 ⊆ closedTri a₂.1 b₂.1 c₂.1 := by
      rw [← closure_openTri h1.orient_pos, ← closure_openTri h2.orient_pos]
      exact closure_mono hsub12
    have ha1_in : a₁ ∈ ({a₂, b₂, c₂} : Finset ↥V) := hv_in_set h2 (hcl12 (by
      rw [mem_closedTri_iff]; simp [← orient2D_cyclic a₁.1 b₁.1 c₁.1, h1.orient_pos.le]))
    have hb1_in : b₁ ∈ ({a₂, b₂, c₂} : Finset ↥V) := hv_in_set h2 (hcl12 (by
      rw [mem_closedTri_iff]; simp [orient2D_cyclic c₁.1 a₁.1 b₁.1, h1.orient_pos.le]))
    have hc1_in : c₁ ∈ ({a₂, b₂, c₂} : Finset ↥V) := hv_in_set h2 (hcl12 (by
      rw [mem_closedTri_iff]; simp [h1.orient_pos.le]))
    have hsub_fin : ({a₁, b₁, c₁} : Finset ↥V) ⊆ {a₂, b₂, c₂} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard1 : ({a₁, b₁, c₁} : Finset ↥V).card = 3 := by
      have hab : a₁ ≠ b₁ := G.ne_of_adj h1.adj_ab
      have hbc : b₁ ≠ c₁ := G.ne_of_adj h1.adj_bc
      have hca : c₁ ≠ a₁ := G.ne_of_adj h1.adj_ca
      rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hcard2 : ({a₂, b₂, c₂} : Finset ↥V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    exact hne (Finset.eq_of_subset_of_card_le hsub_fin (by omega))
  -- Step 6: Covering of `closedTri p₀ p₁ p₂` by the closed empty triangles of `G`!
  have hcover : ∀ z ∈ closedTri p₀ p₁ p₂, ∃ a b c : ↥V,
      IsEmptyTri G a b c ∧ z ∈ closedTri a.1 b.1 c.1 := by
    let U_cov : Set ℂ :=
      ⋃ (a : ↥V) (b : ↥V) (c : ↥V) (_ : IsEmptyTri G a b c), closedTri a.1 b.1 c.1
    have hU_closed : IsClosed U_cov := by
      refine isClosed_iUnion_of_finite fun a ↦ isClosed_iUnion_of_finite fun b ↦
        isClosed_iUnion_of_finite fun c ↦ ?_
      by_cases h : IsEmptyTri G a b c
      · simp [h, isClosed_closedTri]
      · simp [h]
    -- First show every `z ∈ openTri p₀ p₁ p₂ \ ⋃ e ∈ E(G), segment e` belongs to `U_cov`!
    let Eunion : Set ℂ := ⋃ (u : ↥V) (v : ↥V) (_ : G.Adj u v), segment ℝ u.1 v.1
    have hE_closed : IsClosed Eunion := by
      refine isClosed_iUnion_of_finite fun u ↦ isClosed_iUnion_of_finite fun v ↦ ?_
      by_cases h : G.Adj u v
      · simp [h, (seg_isCompact u.1 v.1).isClosed]
      · simp [h]
    have hopen_in_U' : ∀ z ∈ openTri p₀ p₁ p₂, z ∉ Eunion → z ∉ (V : Set ℂ) → z ∈ U_cov := by
      intro z hz_open hz_notE hz_notV
      let bad : Finset ℝ :=
        (Finset.univ.image fun v : ↥V ↦ (v.1 - z).im / (v.1 - z).re) ∪
        (Finset.univ.biUnion fun u : ↥V ↦ Finset.univ.image fun v : ↥V ↦
          (v.1 - u.1).im / (v.1 - u.1).re)
      obtain ⟨t_d, ht_not⟩ := Infinite.exists_notMem_finset bad
      let d : ℂ := ⟨1, t_d⟩
      have hd_ne : d ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [d] at this
      have hd_v : ∀ v : ↥V, orient2D 0 d (v.1 - z) ≠ 0 := by
        intro v h0
        simp only [orient2D_def, sub_zero, d] at h0
        by_cases hre : (v.1 - z).re = 0
        · rw [hre, mul_zero, sub_zero, one_mul] at h0
          exact hz_notV (sub_eq_zero.mp (Complex.ext hre h0) ▸ v.2)
        · have ht_eq : t_d = (v.1 - z).im / (v.1 - z).re := by rw [eq_div_iff hre]; linarith
          exact ht_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v,
            ht_eq.symm⟩))
      have hd_uv : ∀ u v : ↥V, u ≠ v → orient2D 0 d (v.1 - u.1) ≠ 0 := by
        intro u v huv h0
        simp only [orient2D_def, sub_zero, d] at h0
        by_cases hre : (v.1 - u.1).re = 0
        · rw [hre, mul_zero, sub_zero, one_mul] at h0
          exact huv (Subtype.ext (sub_eq_zero.mp (Complex.ext hre h0)).symm)
        · have ht_eq : t_d = (v.1 - u.1).im / (v.1 - u.1).re := by rw [eq_div_iff hre]; linarith
          exact ht_not (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_image.mpr ⟨v,
              Finset.mem_univ v, ht_eq.symm⟩⟩))
      -- Ray `t ↦ z + t • d` (`t ≥ 0`) must hit `∂(closedTri p₀ p₁ p₂) ⊆ Eunion`!
      let Sray : Set ℝ := {t : ℝ | 0 ≤ t ∧ z + t • d ∈ Eunion}
      have hSray_ne : Sray.Nonempty := by
        -- Since `closedTri p₀ p₁ p₂` is bounded and `d ≠ 0`, `z + R • d ∉ closedTri p₀ p₁ p₂` for
        -- large `R`!
        have hF_comp : IsCompact (closedTri p₀ p₁ p₂) := by
          rw [closedTri_eq_convexHull hp]
          exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
        obtain ⟨R, hR⟩ := hF_comp.isBounded.subset_closedBall z
        set tMax : ℝ := (max R 0 + 1) / ‖d‖
        have htMax_pos : 0 < tMax :=
          div_pos (by linarith [le_max_right R 0]) (norm_pos_iff.mpr hd_ne)
        have hout : z + tMax • d ∉ closedTri p₀ p₁ p₂ := fun hmem ↦ by
          have hd1 := Metric.mem_closedBall.mp (hR hmem)
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos htMax_pos, show tMax * ‖d‖ = max R 0 + 1 by
              simp only [tMax]; exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd_ne)] at hd1
          linarith [le_max_left R 0]
        let S_in : Set ℝ := {t ∈ Set.Icc 0 tMax | z + t • d ∈ closedTri p₀ p₁ p₂}
        have hSin_cl : IsClosed S_in := isClosed_Icc.inter ((isClosed_closedTri p₀ p₁ p₂).preimage
          (continuous_const.add (continuous_id.smul continuous_const)))
        set tbd := sSup S_in
        have htbd_mem : tbd ∈ S_in := hSin_cl.csSup_mem
          ⟨0, Set.left_mem_Icc.mpr htMax_pos.le,
            by simpa using openTri_subset_closedTri _ _ _ hz_open⟩
          (isCompact_Icc.bddAbove.mono fun _ h ↦ h.1)
        have htbd_not_open : z + tbd • d ∉ openTri p₀ p₁ p₂ := by
          intro ho
          have hlt : tbd < tMax := lt_of_le_of_ne htbd_mem.1.2 fun h1 ↦ hout (h1 ▸ htbd_mem.2)
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ((isOpen_openTri p₀ p₁ p₂).preimage
            (continuous_const.add (continuous_id.smul continuous_const))) tbd ho
          set t' := min tMax (tbd + r / 2)
          have ht'_gt : tbd < t' := lt_min hlt (by linarith)
          have ht'_in : t' ∈ S_in := ⟨⟨by linarith [htbd_mem.1.1], min_le_left _ _⟩,
            openTri_subset_closedTri _ _ _ (hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
              linarith [min_le_right tMax (tbd + r / 2)]))⟩
          exact not_lt_of_ge
            (le_csSup (isCompact_Icc.bddAbove.mono fun _ (h : _ ∈ S_in) ↦ h.1) ht'_in) ht'_gt
        -- `z + tbd • d ∈ ∂(closedTri p₀ p₁ p₂)` lies on one of the 3 sides, hence in `Eunion`!
        set q := z + tbd • d
        have hq_side := mem_sides_of_mem_closedTri_not_openTri hp htbd_mem.2 htbd_not_open
        have hp01 : p₀ ≠ p₁ := fun h ↦ by subst h; simp at hp
        have hp12 : p₁ ≠ p₂ := fun h ↦ by subst h; simp at hp
        have hp20 : p₂ ≠ p₀ := fun h ↦ by subst h; simp at hp
        have hq_E : q ∈ Eunion := by
          rcases hq_side with hs | hs | hs
          · obtain ⟨u, v, hcon, hseg⟩ := by
              simpa only [Set.mem_iUnion] using side_subset_union_perimGraph hp0 hp1 hp01 hs
            exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v,
              Set.mem_iUnion.mpr
                ⟨(le_sup_right.trans hG_base) ((perimGraph_adj _ _ _ _ _ _).mpr (Or.inl hcon)),
                  hseg⟩⟩⟩
          · obtain ⟨u, v, hcon, hseg⟩ := by
              simpa only [Set.mem_iUnion] using side_subset_union_perimGraph hp1 hp2 hp12 hs
            exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v,
              Set.mem_iUnion.mpr
                ⟨(le_sup_right.trans hG_base)
                  ((perimGraph_adj _ _ _ _ _ _).mpr (Or.inr (Or.inl hcon))), hseg⟩⟩⟩
          · obtain ⟨u, v, hcon, hseg⟩ := by
              simpa only [Set.mem_iUnion] using side_subset_union_perimGraph hp2 hp0 hp20 hs
            exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v,
              Set.mem_iUnion.mpr
                ⟨(le_sup_right.trans hG_base)
                  ((perimGraph_adj _ _ _ _ _ _).mpr (Or.inr (Or.inr hcon))), hseg⟩⟩⟩
        exact ⟨tbd, htbd_mem.1.1, hq_E⟩
      have hSray_cl : IsClosed Sray :=
        isClosed_Ici.inter
          (hE_closed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
      set tHit := sInf Sray
      have htHit_mem : tHit ∈ Sray := hSray_cl.csInf_mem hSray_ne ⟨0, fun _ h ↦ h.1⟩
      have htHit_pos : 0 < tHit := lt_of_le_of_ne htHit_mem.1 fun h0 ↦
        hz_notE (by simpa [← h0] using htHit_mem.2)
      set q := z + tHit • d
      have hq_E : q ∈ Eunion := htHit_mem.2
      simp only [Eunion, Set.mem_iUnion] at hq_E
      obtain ⟨u, v, huv, hq_seg⟩ := hq_E
      -- `q` cannot be `u` or `v` (since `orient2D 0 d (u - z) ≠ 0` and `q - z = tHit • d`)!
      have hq_open : q ∈ openSegment ℝ u.1 v.1 := by
        rw [segment_eq_image] at hq_seg
        obtain ⟨s, ⟨hs0, hs1⟩, hq_eq⟩ := hq_seg
        rcases eq_or_lt_of_le hs0 with rfl | hs0'
        · exfalso
          have hqu : u.1 = q := by simpa using hq_eq
          have : orient2D 0 d (u.1 - z) = 0 := by
            rw [hqu]; simp only [q, add_sub_cancel_left, orient2D_def, sub_zero, Complex.real_smul,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
          exact hd_v u this
        · rcases eq_or_lt_of_le hs1 with rfl | hs1'
          · exfalso
            have hqv : v.1 = q := by simpa using hq_eq
            have : orient2D 0 d (v.1 - z) = 0 := by
              rw [hqv]; simp only [q, add_sub_cancel_left, orient2D_def, sub_zero,
                Complex.real_smul,
                Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
            exact hd_v v this
          · rw [openSegment_eq_image]; exact ⟨s, ⟨hs0', hs1'⟩, hq_eq⟩
      -- `orient2D u v z ≠ 0` (since `q ∈ (u, v)` and `orient2D 0 d (v - u) ≠ 0`)!
      have hori_ne : orient2D u.1 v.1 z ≠ 0 := by
        intro h0
        have hq0 : orient2D u.1 v.1 q = 0 := by
          rw [openSegment_eq_image] at hq_open
          obtain ⟨s, _, hs_eq⟩ := hq_open
          dsimp only at hs_eq
          rw [← hs_eq, orient2D_affine_third u.1 v.1 u.1 v.1 (1 - s) s (by ring)]; simp
        have hdiff : tHit * orient2D 0 d (v.1 - u.1) = 0 := by
          have := sub_eq_zero.mpr (hq0.trans h0.symm)
          simp only [q, orient2D_def, sub_zero, Complex.add_re, Complex.add_im, Complex.sub_re,
            Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im] at this ⊢
          linarith
        rcases mul_eq_zero.mp hdiff with ht0 | hd0
        · linarith
        · exact hd_uv u v (G.ne_of_adj huv) hd0
      -- Orient `(a, b)` so `0 < orient2D a b z`!
      have hdir_ab : ∃ a b : ↥V, G.Adj a b ∧ q ∈ openSegment ℝ a.1 b.1 ∧
        0 < orient2D a.1 b.1 z := by
        rcases lt_or_gt_of_ne hori_ne with hlt | hgt
        · exact ⟨v, u, huv.symm, openSegment_symm ℝ u.1 v.1 ▸ hq_open,
          by rw [orient2D_swap_first]; linarith⟩
        · exact ⟨u, v, huv, hq_open, hgt⟩
      obtain ⟨a, b, hab, hq_ab, hz_ab⟩ := hdir_ab
      -- `z ∈ closedTri p₀ p₁ p₂` with `0 < orient2D a b z`, so `∃! c, IsEmptyTri G a b c`!
      obtain ⟨c, hc, _⟩ := hleft_uniq a b hab ⟨z, openTri_subset_closedTri _ _ _ hz_open, hz_ab⟩
      -- For tiny `ε > 0`, `z + (tHit - ε) • d ∈ openTri a b c`, and segment `[z, z + (tHit - ε) •
      -- d]`
      -- avoids `Eunion`, hence avoids `∂(openTri a b c)`, so `z ∈ openTri a b c`!
      have hbc_q : 0 < orient2D b.1 c.1 q := by
        rw [openSegment_eq_image] at hq_ab; obtain ⟨s, ⟨_, hs1⟩, hs_eq⟩ := hq_ab
        dsimp only at hs_eq
        rw [← hs_eq, orient2D_affine_third b.1 c.1 a.1 b.1 (1 - s) s (by ring)]
        simp [← orient2D_cyclic a.1 b.1 c.1, mul_pos (sub_pos.mpr hs1) hc.orient_pos]
      have hca_q : 0 < orient2D c.1 a.1 q := by
        rw [openSegment_eq_image] at hq_ab; obtain ⟨s, ⟨hs0, _⟩, hs_eq⟩ := hq_ab
        dsimp only at hs_eq
        rw [← hs_eq, orient2D_affine_third c.1 a.1 a.1 b.1 (1 - s) s (by ring)]
        simp [orient2D_cyclic c.1 a.1 b.1, mul_pos hs0 hc.orient_pos]
      have hcont_bc : Continuous (fun t : ℝ ↦ orient2D b.1 c.1 (z + t • d)) :=
        (continuous_orient2D_third b.1 c.1).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      have hcont_ca : Continuous (fun t : ℝ ↦ orient2D c.1 a.1 (z + t • d)) :=
        (continuous_orient2D_third c.1 a.1).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      obtain ⟨r1, hr1, hbr1⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_bc) tHit hbc_q
      obtain ⟨r2, hr2, hbr2⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_ca) tHit hca_q
      set ε := min (tHit / 2) (min r1 r2 / 2)
      have hε0 : 0 < ε := lt_min (half_pos htHit_pos) (half_pos (lt_min hr1 hr2))
      set t₀ := tHit - ε
      have ht0_pos : 0 < t₀ := by linarith [min_le_left (tHit / 2) (min r1 r2 / 2)]
      have ht0_lt : t₀ < tHit := by linarith
      have ht0_open : z + t₀ • d ∈ openTri a.1 b.1 c.1 := by
        have hq0 : orient2D a.1 b.1 q = 0 := by
          rw [openSegment_eq_image] at hq_ab; obtain ⟨s, _, hs_eq⟩ := hq_ab
          dsimp only at hs_eq
          rw [← hs_eq, orient2D_affine_third a.1 b.1 a.1 b.1 (1 - s) s (by ring)]; simp
        have h1 : 0 < orient2D a.1 b.1 (z + t₀ • d) := by
          have heq : z + t₀ • d = (ε / tHit) • z + (1 - ε / tHit) • q := by
            simp only [q, t₀, smul_add, smul_smul]
            have hc1 : (ε / tHit) + (1 - ε / tHit) = 1 := by ring
            have hc2 : (1 - ε / tHit) * tHit = tHit - ε := by field_simp [htHit_pos.ne']
            rw [← add_assoc, ← add_smul, hc1, one_smul, hc2]
          rw [heq, orient2D_affine_third a.1 b.1 z q (ε / tHit) (1 - ε / tHit) (by ring),
            hq0, mul_zero, add_zero]
          exact mul_pos (div_pos hε0 htHit_pos) hz_ab
        have hdist_r : |t₀ - tHit| < min r1 r2 := by
          rw [show t₀ - tHit = -ε by simp [t₀], abs_neg, abs_of_pos hε0]
          linarith [min_le_right (tHit / 2) (min r1 r2 / 2), lt_min hr1 hr2]
        have h2 : 0 < orient2D b.1 c.1 (z + t₀ • d) := hbr1 (by
          rw [Metric.mem_ball, Real.dist_eq]; exact hdist_r.trans_le (min_le_left _ _))
        have h3 : 0 < orient2D c.1 a.1 (z + t₀ • d) := hbr2 (by
          rw [Metric.mem_ball, Real.dist_eq]; exact hdist_r.trans_le (min_le_right _ _))
        exact (mem_openTri_iff _ _ _ _).mpr ⟨h1, h2, h3⟩
      -- Walk backward along `[0, t₀]`: if `z ∉ closedTri a b c`, `sInf {t ∈ [0, t₀] | z + t • d ∈
      -- closedTri a b c}`
      -- gives a point `z + t_b • d` (`0 ≤ t_b < t₀ < tHit`) on one of the 3 edges of `a b c ⊆
      -- Eunion`, contradicting `tHit`!
      have hz_cl_abc : z ∈ closedTri a.1 b.1 c.1 := by
        by_contra hnot
        let S_in : Set ℝ := {t ∈ Set.Icc 0 t₀ | z + t • d ∈ closedTri a.1 b.1 c.1}
        have hSin_cl : IsClosed S_in :=
          isClosed_Icc.inter ((isClosed_closedTri a.1 b.1 c.1).preimage
          (continuous_const.add (continuous_id.smul continuous_const)))
        set tb := sInf S_in
        have htb_mem : tb ∈ S_in := hSin_cl.csInf_mem
          ⟨t₀, Set.right_mem_Icc.mpr ht0_pos.le, openTri_subset_closedTri _ _ _ ht0_open⟩
          (isCompact_Icc.bddBelow.mono fun _ h ↦ h.1)
        have htb_pos : 0 < tb :=
          lt_of_le_of_ne htb_mem.1.1 fun h0 ↦ hnot (by simpa [← h0] using htb_mem.2)
        have htb_not_open : z + tb • d ∉ openTri a.1 b.1 c.1 := by
          intro ho
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ((isOpen_openTri a.1 b.1 c.1).preimage
            (continuous_const.add (continuous_id.smul continuous_const))) tb ho
          set t' := max 0 (tb - r / 2)
          have ht'_lt : t' < tb := max_lt htb_pos (by linarith)
          have ht'_in : t' ∈ S_in := ⟨⟨le_max_left _ _, ht'_lt.le.trans htb_mem.1.2⟩,
            openTri_subset_closedTri _ _ _ (hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht'_lt)]
              linarith [le_max_right (0 : ℝ) (tb - r / 2)]))⟩
          exact not_lt_of_ge
            (csInf_le (isCompact_Icc.bddBelow.mono fun _ (h : _ ∈ S_in) ↦ h.1) ht'_in) ht'_lt
        -- `z + tb • d` lies on one of the 3 edges of `a b c`, hence in `Eunion`!
        set qb := z + tb • d
        have hqb_side := mem_sides_of_mem_closedTri_not_openTri hc.orient_pos htb_mem.2 htb_not_open
        have hqb_E : qb ∈ Eunion := by
          rcases hqb_side with hs | hs | hs
          · exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hc.adj_ab, hs⟩⟩⟩
          · exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc.adj_bc, hs⟩⟩⟩
          · exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨hc.adj_ca, hs⟩⟩⟩
        have htb_ray : tb ∈ Sray := ⟨htb_pos.le, hqb_E⟩
        have hle := csInf_le ⟨0, fun _ (h : _ ∈ Sray) ↦ h.1⟩ htb_ray
        linarith [htb_mem.1.2, ht0_lt]
      exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨c,
        Set.mem_iUnion.mpr ⟨hc, hz_cl_abc⟩⟩⟩⟩
    -- Density: every ball around `z ∈ closedTri p₀ p₁ p₂` meets `openTri p₀ p₁ p₂ \ (Eunion ∪ V)`!
    intro z hz_F
    suffices hz_U : z ∈ U_cov by
      simp only [U_cov, Set.mem_iUnion] at hz_U
      obtain ⟨a, b, c, hc, hz⟩ := hz_U
      exact ⟨a, b, c, hc, hz⟩
    have hcl_sub : closedTri p₀ p₁ p₂ ⊆ closure U_cov := by
      rw [← closure_openTri hp]
      refine closure_minimal (fun y hy_open ↦ ?_) isClosed_closure
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_openTri p₀ p₁ p₂) y hy_open
      set ρ := min (ε / 2) (r / 2)
      have hρ0 : 0 < ρ := lt_min (half_pos hε) (half_pos hr)
      -- Pick `x₀` in `(y.re - ρ/2, y.re + ρ/2)` not equal to any `v.re` (`v ∈ V`)!
      have hx_exists : ∃ x₀ : ℝ, |x₀ - y.re| < ρ / 2 ∧ ∀ v : ↥V, x₀ ≠ v.1.re := by
        have hinf : (Set.Ioo (y.re - ρ / 2) (y.re + ρ / 2)).Infinite :=
          Set.Ioo_infinite (by linarith)
        obtain ⟨x₀, hx0_in, hx0_not⟩ :=
          (hinf.sdiff (Set.toFinite (V.image Complex.re : Set ℝ))).nonempty
        refine ⟨x₀, abs_lt.mpr ⟨by linarith [hx0_in.1], by linarith [hx0_in.2]⟩, fun v hEq ↦
          hx0_not (Finset.mem_image.mpr ⟨v.1, v.2, hEq.symm⟩)⟩
      obtain ⟨x₀, hx0_dist, hx0_ne⟩ := hx_exists
      -- On the vertical line `Re(w) = x₀`, every edge `segment u v` with `u ≠ v` meets it in AT
      -- MOST 1 point
      -- (because `u.re ≠ x₀` and `v.re ≠ x₀` means no vertical edge lies on `Re = x₀`)!
      let badY : Finset ℝ :=
        Finset.univ.biUnion fun u : ↥V ↦ Finset.univ.image fun v : ↥V ↦
          u.1.im + ((x₀ - u.1.re) / (v.1.re - u.1.re)) * (v.1.im - u.1.im)
      have hy_exists : ∃ y₀ : ℝ, |y₀ - y.im| < ρ / 2 ∧ y₀ ∉ badY := by
        have hinf : (Set.Ioo (y.im - ρ / 2) (y.im + ρ / 2)).Infinite :=
          Set.Ioo_infinite (by linarith)
        obtain ⟨y₀, hy0_in, hy0_not⟩ := (hinf.sdiff (Set.toFinite (badY : Set ℝ))).nonempty
        exact ⟨y₀, abs_lt.mpr ⟨by linarith [hy0_in.1], by linarith [hy0_in.2]⟩, hy0_not⟩
      obtain ⟨y₀, hy0_dist, hy0_not⟩ := hy_exists
      set w : ℂ := ⟨x₀, y₀⟩
      have hdist_wy : dist w y < ρ := by
        rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        have hsq : (w - y).re ^ 2 + (w - y).im ^ 2 < ρ ^ 2 := by
          have h1 : |(w - y).re| < ρ / 2 := by simpa [w] using hx0_dist
          have h2 : |(w - y).im| < ρ / 2 := by simpa [w] using hy0_dist
          have h1s : (w - y).re ^ 2 < (ρ / 2) ^ 2 := by
            nlinarith [sq_abs (w - y).re, abs_nonneg (w - y).re]
          have h2s : (w - y).im ^ 2 < (ρ / 2) ^ 2 := by
            nlinarith [sq_abs (w - y).im, abs_nonneg (w - y).im]
          nlinarith
        simp only [← sq]
        exact (Real.sqrt_lt' hρ0).mpr hsq
      have hw_open : w ∈ openTri p₀ p₁ p₂ :=
        hball (Metric.mem_ball.mpr (hdist_wy.trans_le (min_le_right _ _ |>.trans (by linarith))))
      have hw_notV : w ∉ (V : Set ℂ) := fun hwV ↦ hx0_ne ⟨w, hwV⟩ rfl
      have hw_notE : w ∉ Eunion := by
        intro hwE
        simp only [Eunion, Set.mem_iUnion] at hwE
        obtain ⟨u, v, _, hw_seg⟩ := hwE
        rw [segment_eq_image] at hw_seg
        obtain ⟨t, _, hw_eq⟩ := hw_seg
        have hre_eq : (1 - t) * u.1.re + t * v.1.re = x₀ := by
          have := congrArg Complex.re hw_eq
          simpa [w, Complex.real_smul] using this
        have him_eq : (1 - t) * u.1.im + t * v.1.im = y₀ := by
          have := congrArg Complex.im hw_eq
          simpa [w, Complex.real_smul] using this
        have hvu_re : v.1.re - u.1.re ≠ 0 := fun h0 ↦ by
          have heq : v.1.re = u.1.re := sub_eq_zero.mp h0
          rw [heq] at hre_eq
          exact hx0_ne u (by linarith)
        have ht_eq : t = (x₀ - u.1.re) / (v.1.re - u.1.re) := by
          rw [eq_div_iff hvu_re]; linarith
        have hy0_eq : y₀ = u.1.im + ((x₀ - u.1.re) / (v.1.re - u.1.re)) * (v.1.im - u.1.im) := by
          rw [← ht_eq]; linarith
        exact hy0_not (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
          Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hy0_eq.symm⟩⟩)
      exact ⟨w, hopen_in_U' w hw_open hw_notE hw_notV, by
        rw [dist_comm]
        exact hdist_wy.trans_le ((min_le_left _ _).trans (by linarith))⟩
    rw [hU_closed.closure_eq] at hcl_sub
    exact hcl_sub hz_F
  exact ⟨G, le_sup_left.trans hG_base, le_sup_right.trans hG_base, hG_adm,
    hleft_uniq, hdisj_tris, hcover⟩


end Papers.arxiv_2103_05931
