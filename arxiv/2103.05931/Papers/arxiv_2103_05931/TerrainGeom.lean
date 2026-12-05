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

public import Papers.arxiv_2103_05931.Defs
public import Papers.arxiv_2103_05931.GeodesicInfra

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.MetricSpace.Length

/-!
# Polyhedral Terrain Geodesic Infrastructure and Face-Chord Theorem

This module develops the intrinsic metric geometry of triangulated polyhedral terrains
(`PolyhedralTerrain`):

1. **Global Lipschitz lift and geodesic structure**: `T.height` is globally Lipschitz on the convex
   base domain `T.base.outer.region`, so `T.lift` induces a homeomorphism
   `↥T.base.outer.region ≃ₜ ↥T.surface`, `T.surface` is compact, `T.geodesicDist` is continuous,
   and `T.surface` admits constant-speed shortest paths and geodesic projections onto every
   nonempty compact subset (`T.exists_geodesicCurve`, `T.exists_isGeodesicProjection`).
2. **Face-chord theorem (`PolyhedralTerrain.geodesic_inter_faceSet_eq_segment`)**: every lifted
   straight segment inside a single face of `T.base` is a global constant-speed shortest path on
   `T.surface`, and conversely the preimage of any face along any arc-length shortest path is
   either empty or a single closed interval on which the path is identically a straight segment.
3. **Boundary disproof for `n = 1` (`thm7_false_n_eq_one`)**: the literal inequality
   `2n/9 ≤ |S_in| ≤ 2n/3` of `main.tex:679` has no integer solution when `n = 1`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2103_05931

section TerrainMetricInfra

/-- Distance between two lifted points in `ℝ³` is at least the base Euclidean distance. -/
theorem dist_le_dist_liftToR3 (z₁ z₂ : ℂ) (h₁ h₂ : ℝ) :
    dist z₁ z₂ ≤ dist (liftToR3 z₁ h₁) (liftToR3 z₂ h₂) := by
  rw [EuclideanSpace.dist_eq, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_three]
  simp only [liftToR3_apply_zero, liftToR3_apply_one, liftToR3_apply_two, Real.dist_eq, sq_abs,
    Complex.sub_re, Complex.sub_im]
  have hsq : 0 ≤ (h₁ - h₂) ^ 2 := sq_nonneg _
  nlinarith

/-- Distance between two lifted points in `ℝ³` is at most base distance plus height difference. -/
theorem dist_liftToR3_le (z₁ z₂ : ℂ) (h₁ h₂ : ℝ) :
    dist (liftToR3 z₁ h₁) (liftToR3 z₂ h₂) ≤ dist z₁ z₂ + |h₁ - h₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [liftToR3_apply_zero, liftToR3_apply_one, liftToR3_apply_two, Real.dist_eq, sq_abs]
  have hbase : (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 = dist z₁ z₂ ^ 2 := by
    rw [Complex.dist_eq, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  rw [hbase]
  have hnonneg : 0 ≤ dist z₁ z₂ + |h₁ - h₂| := add_nonneg dist_nonneg (abs_nonneg _)
  rw [Real.sqrt_le_left hnonneg]
  have h1 : 0 ≤ dist z₁ z₂ * |h₁ - h₂| := mul_nonneg dist_nonneg (abs_nonneg _)
  have h2 : |h₁ - h₂| ^ 2 = (h₁ - h₂) ^ 2 := sq_abs _
  nlinarith

/-- `liftToR3` is affine-linear in `(z, h)`. -/
theorem liftToR3_lineMap (z₁ z₂ : ℂ) (h₁ h₂ t : ℝ) :
    liftToR3 ((1 - t) • z₁ + t • z₂) ((1 - t) * h₁ + t * h₂) =
      (1 - t) • liftToR3 z₁ h₁ + t • liftToR3 z₂ h₂ := by
  ext i
  fin_cases i
  · simp [liftToR3_apply_zero, Complex.real_smul]
  · simp [liftToR3_apply_one, Complex.real_smul]
  · simp [liftToR3_apply_two]

/-- `projFromR3` is `1`-Lipschitz. -/
theorem dist_projFromR3_le (p q : EuclideanSpace ℝ (Fin 3)) :
    dist (projFromR3 p) (projFromR3 q) ≤ dist p q := by
  have h := dist_le_dist_liftToR3 (projFromR3 p) (projFromR3 q) (p 2) (q 2)
  simpa only [liftToR3_projFromR3] using h

/-- `projFromR3` is continuous. -/
theorem continuous_projFromR3 : Continuous projFromR3 := by
  rw [Metric.continuous_iff]
  intro p ε hε
  exact ⟨ε, hε, fun q hq ↦ (dist_projFromR3_le q p).trans_lt hq⟩

/-- `projFromR3` preserves affine combinations. -/
theorem projFromR3_lineMap (p q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    projFromR3 ((1 - t) • p + t • q) = (1 - t) • projFromR3 p + t • projFromR3 q := by
  apply Complex.ext
  · simp [projFromR3_re, Complex.real_smul]
  · simp [projFromR3_im, Complex.real_smul]

/-- Any `ℝ`-linear functional `L : ℂ →ₗ[ℝ] ℝ` is bounded by `|L 1| + |L I|`. -/
private lemma abs_linearMap_complex_le (L : ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    |L z| ≤ (|L 1| + |L Complex.I|) * ‖z‖ := by
  have hdecomp : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hval : L z = z.re * L 1 + z.im * L Complex.I := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  rw [hval]
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  calc |z.re * L 1 + z.im * L Complex.I|
      ≤ |z.re * L 1| + |z.im * L Complex.I| := abs_add_le _ _
    _ = |z.re| * |L 1| + |z.im| * |L Complex.I| := by rw [abs_mul, abs_mul]
    _ ≤ ‖z‖ * |L 1| + ‖z‖ * |L Complex.I| := by gcongr
    _ = (|L 1| + |L Complex.I|) * ‖z‖ := by ring

/-- Every face of a `TriangulatedConvexPolygon` is compact. -/
theorem TriangulatedConvexPolygon.isCompact_faceSet (D : TriangulatedConvexPolygon)
    (i : Fin D.numFaces) : IsCompact (D.faceSet i) := by
  rw [D.faceSet_eq_convexHull]
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range (D.faces i).points)

/-- Every face of a `TriangulatedConvexPolygon` is closed. -/
theorem TriangulatedConvexPolygon.isClosed_faceSet (D : TriangulatedConvexPolygon)
    (i : Fin D.numFaces) : IsClosed (D.faceSet i) :=
  (D.isCompact_faceSet i).isClosed

/-- Every face of a `TriangulatedConvexPolygon` is convex. -/
theorem TriangulatedConvexPolygon.convex_faceSet (D : TriangulatedConvexPolygon)
    (i : Fin D.numFaces) : Convex ℝ (D.faceSet i) := by
  rw [D.faceSet_eq_convexHull]
  exact convex_convexHull ℝ _

/-- Every `PolyhedralTerrain.height` is globally Lipschitz on `T.base.outer.region`. -/
theorem PolyhedralTerrain.exists_height_lipschitz (T : PolyhedralTerrain) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z₁ ∈ T.base.outer.region, ∀ z₂ ∈ T.base.outer.region,
      |T.height z₁ - T.height z₂| ≤ M * dist z₁ z₂ := by
  classical
  choose L c hLc using T.affineOn_faces
  let M : ℝ := ∑ i : Fin T.base.numFaces, (|L i 1| + |L i Complex.I|)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hM_ge : ∀ i : Fin T.base.numFaces, |L i 1| + |L i Complex.I| ≤ M := fun i ↦
    Finset.single_le_sum (f := fun j ↦ |L j 1| + |L j Complex.I|)
      (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  refine ⟨M, hM_nonneg, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  let seg : ℝ → ℂ := fun t ↦ (1 - t) • z₁ + t • z₂
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ T.base.outer.region := fun t ht ↦
    T.base.convex_domain hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let I : Fin T.base.numFaces → Set ℝ := fun i ↦ {t ∈ Set.Icc (0 : ℝ) 1 | seg t ∈ T.base.faceSet i}
  have hI_comp : ∀ i, IsCompact (I i) := fun i ↦
    isCompact_Icc.inter_right ((T.base.isClosed_faceSet i).preimage hseg_cont)
  have hI_conv : ∀ i, Convex ℝ (I i) := by
    intro i s hs t ht a b ha hb hab
    refine ⟨convex_Icc (0 : ℝ) 1 hs.1 ht.1 ha hb hab, ?_⟩
    have hseg_aff : seg (a • s + b • t) = a • seg s + b • seg t := by
      simp only [seg, smul_eq_mul]
      have h1 : (1 : ℝ) - (a * s + b * t) = a * (1 - s) + b * (1 - t) := by
        calc 1 - (a * s + b * t) = (a + b) - (a * s + b * t) := by rw [hab]
          _ = a * (1 - s) + b * (1 - t) := by ring
      rw [h1, add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul, mul_smul, mul_smul]
      abel
    rw [hseg_aff]
    exact T.base.convex_faceSet i hs.2 ht.2 ha hb hab
  let endpts : Fin T.base.numFaces → Finset ℝ := fun i ↦
    if (I i).Nonempty then {sInf (I i), sSup (I i)} else ∅
  let B : Finset ℝ := ({0, 1} : Finset ℝ) ∪ Finset.univ.biUnion endpts
  have h0B : (0 : ℝ) ∈ B := Finset.mem_union_left _ (by simp)
  have h1B : (1 : ℝ) ∈ B := Finset.mem_union_left _ (by simp)
  have hB_sub : ∀ t ∈ B, t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    rcases Finset.mem_union.mp ht with h01 | hbi
    · rcases Finset.mem_insert.mp h01 with rfl | h1
      · exact Set.left_mem_Icc.mpr zero_le_one
      · rw [Finset.mem_singleton.mp h1]; exact Set.right_mem_Icc.mpr zero_le_one
    · obtain ⟨i, _, hti⟩ := Finset.mem_biUnion.mp hbi
      by_cases hne : (I i).Nonempty
      · simp only [endpts, hne, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hti
        rcases hti with rfl | rfl
        · exact ((hI_comp i).isClosed.csInf_mem hne (isCompact_Icc.bddBelow.mono fun _ h ↦ h.1)).1
        · exact ((hI_comp i).isClosed.csSup_mem hne (isCompact_Icc.bddAbove.mono fun _ h ↦ h.1)).1
      · simp only [endpts, hne, ↓reduceIte, Finset.notMem_empty] at hti
  let L_sort : List ℝ := B.sort (· ≤ ·)
  have hL_len : 0 < L_sort.length := by
    rw [Finset.length_sort]
    exact Finset.card_pos.mpr ⟨0, h0B⟩
  have hL_mem : ∀ k (hk : k < L_sort.length), L_sort[k]'hk ∈ B := fun k hk ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
  have hL_lt : ∀ i j (hi : i < L_sort.length) (hj : j < L_sort.length), i < j →
      L_sort[i]'hi < L_sort[j]'hj := fun i j hi hj hij ↦
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp (B.pairwise_sort (· ≤ ·)) i j hi hj hij)
      (fun heq ↦ hij.ne ((List.Nodup.getElem_inj_iff (B.sort_nodup (· ≤ ·))).mp heq))
  have hL_head : L_sort[0]'hL_len = 0 := by
    apply le_antisymm
    · have hmem : (0 : ℝ) ∈ L_sort := (Finset.mem_sort (· ≤ ·)).mpr h0B
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
      rw [← hj_eq]
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact le_rfl
      · exact (hL_lt 0 j hL_len hj hpos).le
    · exact (hB_sub _ (hL_mem 0 hL_len)).1
  have hL_last : L_sort[L_sort.length - 1]'(Nat.sub_lt hL_len zero_lt_one) = 1 := by
    apply le_antisymm
    · exact (hB_sub _ (hL_mem _ _)).2
    · have hmem : (1 : ℝ) ∈ L_sort := (Finset.mem_sort (· ≤ ·)).mpr h1B
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
      rw [← hj_eq]
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with hlt | heq
      · exact (hL_lt j (L_sort.length - 1) hj (Nat.sub_lt hL_len zero_lt_one) hlt).le
      · simp [heq]
  have hstep : ∀ k (hk : k + 1 < L_sort.length),
      |T.height (seg (L_sort[k + 1]'hk)) - T.height (seg (L_sort[k]'(Nat.lt_of_succ_lt hk)))| ≤
        M * ((L_sort[k + 1]'hk) - (L_sort[k]'(Nat.lt_of_succ_lt hk))) * dist z₁ z₂ := by
    intro k hk
    set t₀ := L_sort[k]'(Nat.lt_of_succ_lt hk)
    set t₁ := L_sort[k + 1]'hk
    have ht01 : t₀ < t₁ := hL_lt k (k + 1) (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)
    have ht0_icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := hB_sub t₀ (hL_mem k (Nat.lt_of_succ_lt hk))
    have ht1_icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := hB_sub t₁ (hL_mem (k + 1) hk)
    let tm : ℝ := (t₀ + t₁) / 2
    have htm_btwn : t₀ < tm ∧ tm < t₁ := ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
    have htm_icc : tm ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht0_icc.1.trans htm_btwn.1.le, htm_btwn.2.le.trans ht1_icc.2⟩
    have htm_mem : seg tm ∈ T.base.outer.region := hseg_mem tm htm_icc
    rw [T.base.cover] at htm_mem
    obtain ⟨i, hi_tm⟩ := Set.mem_iUnion.mp htm_mem
    have htm_I : tm ∈ I i := ⟨htm_icc, by rwa [T.base.faceSet_eq_convexHull]⟩
    have hne : (I i).Nonempty := ⟨tm, htm_I⟩
    have hbddB : BddBelow (I i) := isCompact_Icc.bddBelow.mono fun _ h ↦ h.1
    have hbddA : BddAbove (I i) := isCompact_Icc.bddAbove.mono fun _ h ↦ h.1
    have ha_mem : sInf (I i) ∈ I i := (hI_comp i).isClosed.csInf_mem hne hbddB
    have hb_mem : sSup (I i) ∈ I i := (hI_comp i).isClosed.csSup_mem hne hbddA
    have ha_B : sInf (I i) ∈ B := Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [endpts, hne]⟩)
    have hb_B : sSup (I i) ∈ B := Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [endpts, hne]⟩)
    have hno_between : ∀ x ∈ B, x ≤ t₀ ∨ t₁ ≤ x := by
      intro x hxB
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hxB)
      rcases le_or_gt j k with hjk | hjk
      · left
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact le_rfl
        · exact (hL_lt j k hj (Nat.lt_of_succ_lt hk) hlt).le
      · right
        have hle : k + 1 ≤ j := hjk
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (hL_lt (k + 1) j hk hj hlt).le
    have ha_le : sInf (I i) ≤ t₀ := by
      have h1 : sInf (I i) ≤ tm := csInf_le hbddB htm_I
      rcases hno_between (sInf (I i)) ha_B with h | h
      · exact h
      · linarith [htm_btwn.2]
    have hb_ge : t₁ ≤ sSup (I i) := by
      have h1 : tm ≤ sSup (I i) := le_csSup hbddA htm_I
      rcases hno_between (sSup (I i)) hb_B with h | h
      · linarith [htm_btwn.1]
      · exact h
    have ht0_I : t₀ ∈ I i :=
      (hI_conv i).ordConnected.out ha_mem hb_mem ⟨ha_le, ht01.le.trans hb_ge⟩
    have ht1_I : t₁ ∈ I i :=
      (hI_conv i).ordConnected.out ha_mem hb_mem ⟨ha_le.trans ht01.le, hb_ge⟩
    rw [hLc i (seg t₁) ht1_I.2, hLc i (seg t₀) ht0_I.2]
    have hdiff_h : (L i (seg t₁) + c i) - (L i (seg t₀) + c i) = L i (seg t₁ - seg t₀) := by
      rw [map_sub]; ring
    rw [hdiff_h]
    have hseg_sub : seg t₁ - seg t₀ = (t₁ - t₀) • (z₂ - z₁) := by
      simp only [seg]; module
    have hnorm_sub : ‖seg t₁ - seg t₀‖ = (t₁ - t₀) * dist z₁ z₂ := by
      rw [hseg_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht01),
        dist_comm, dist_eq_norm]
    calc |L i (seg t₁ - seg t₀)|
        ≤ (|L i 1| + |L i Complex.I|) * ‖seg t₁ - seg t₀‖ := abs_linearMap_complex_le (L i) _
      _ = (|L i 1| + |L i Complex.I|) * ((t₁ - t₀) * dist z₁ z₂) := by rw [hnorm_sub]
      _ ≤ M * ((t₁ - t₀) * dist z₁ z₂) := by gcongr; exact hM_ge i
      _ = M * (t₁ - t₀) * dist z₁ z₂ := by ring
  have htel : ∀ m (hm : m < L_sort.length),
      |T.height (seg (L_sort[m]'hm)) - T.height (seg (L_sort[0]'hL_len))| ≤
        M * ((L_sort[m]'hm) - (L_sort[0]'hL_len)) * dist z₁ z₂ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' := Nat.lt_of_succ_lt hm
      have h1 := ih hm'
      have h2 := hstep m hm
      have htri : |T.height (seg (L_sort[m + 1]'hm)) - T.height (seg (L_sort[0]'hL_len))| ≤
          |T.height (seg (L_sort[m + 1]'hm)) - T.height (seg (L_sort[m]'hm'))| +
            |T.height (seg (L_sort[m]'hm')) - T.height (seg (L_sort[0]'hL_len))| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (T.height (seg (L_sort[m + 1]'hm)) - T.height (seg (L_sort[m]'hm')))
          (T.height (seg (L_sort[m]'hm')) - T.height (seg (L_sort[0]'hL_len)))
      linarith
  have hfinal := htel (L_sort.length - 1) (Nat.sub_lt hL_len zero_lt_one)
  rw [hL_last, hL_head] at hfinal
  have hseg0 : seg 0 = z₁ := by simp [seg]
  have hseg1 : seg 1 = z₂ := by simp [seg]
  rw [hseg1, hseg0, sub_zero, mul_one, abs_sub_comm] at hfinal
  exact hfinal

/-- `T.lift` is globally `K`-Lipschitz on `T.base.outer.region` for some `K ≥ 1`. -/
theorem PolyhedralTerrain.exists_lift_lipschitz (T : PolyhedralTerrain) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z₁ ∈ T.base.outer.region, ∀ z₂ ∈ T.base.outer.region,
      dist (T.lift z₁) (T.lift z₂) ≤ K * dist z₁ z₂ := by
  obtain ⟨M, hM, hlip⟩ := T.exists_height_lipschitz
  refine ⟨1 + M, by linarith, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [T.lift_eq_liftToR3, T.lift_eq_liftToR3]
  calc dist (liftToR3 z₁ (T.height z₁)) (liftToR3 z₂ (T.height z₂))
      ≤ dist z₁ z₂ + |T.height z₁ - T.height z₂| := dist_liftToR3_le z₁ z₂ _ _
    _ ≤ dist z₁ z₂ + M * dist z₁ z₂ := add_le_add le_rfl (hlip z₁ hz₁ z₂ hz₂)
    _ = (1 + M) * dist z₁ z₂ := by ring

/-- `T.lift` is continuous on `T.base.outer.region`. -/
theorem PolyhedralTerrain.continuousOn_lift (T : PolyhedralTerrain) :
    ContinuousOn T.lift T.base.outer.region := by
  obtain ⟨K, hK, hlip⟩ := T.exists_lift_lipschitz
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  refine ⟨ε / (K + 1), by positivity, fun w hw hdist ↦ ?_⟩
  calc dist (T.lift w) (T.lift z) ≤ K * dist w z := hlip w hw z hz
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hdist.le (by linarith)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- The terrain surface `T.surface` is compact. -/
theorem PolyhedralTerrain.isCompact_surface (T : PolyhedralTerrain) : IsCompact T.surface := by
  rw [T.surface_eq_image]
  exact T.base.outer.isCompact_region.image_of_continuousOn T.continuousOn_lift

/-- Every point of `T.surface` projects into `T.base.outer.region` and lifts back to itself. -/
theorem PolyhedralTerrain.proj_mem_base (T : PolyhedralTerrain) (p : ↥T.surface) :
    projFromR3 p.1 ∈ T.base.outer.region ∧ T.lift (projFromR3 p.1) = p.1 := by
  have hp2 : p.1 ∈ T.lift '' T.base.outer.region := T.surface_eq_image ▸ p.2
  obtain ⟨z, hz, hp⟩ := hp2
  have hproj : projFromR3 p.1 = z := by rw [← hp, lift_eq_liftToR3, projFromR3_liftToR3]
  exact ⟨hproj ▸ hz, by rw [hproj, hp]⟩

/-- Canonical homeomorphism `↥T.base.outer.region ≃ₜ ↥T.surface`. -/
noncomputable def PolyhedralTerrain.homeomorphBase (T : PolyhedralTerrain) :
    ↥T.base.outer.region ≃ₜ ↥T.surface where
  toFun z := ⟨T.lift z.1, T.surface_eq_image.symm ▸ ⟨z.1, z.2, rfl⟩⟩
  invFun p := ⟨projFromR3 p.1, (T.proj_mem_base p).1⟩
  left_inv z := Subtype.ext (by
    change projFromR3 (T.lift z.1) = z.1
    rw [T.lift_eq_liftToR3, projFromR3_liftToR3])
  right_inv p := Subtype.ext (T.proj_mem_base p).2
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp T.continuousOn_lift).subtype_mk _
  continuous_invFun := (continuous_projFromR3.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem PolyhedralTerrain.homeomorphBase_apply_val (T : PolyhedralTerrain)
    (z : ↥T.base.outer.region) : (T.homeomorphBase z).1 = T.lift z.1 := by rfl

@[simp]
theorem PolyhedralTerrain.homeomorphBase_symm_apply_val (T : PolyhedralTerrain)
    (p : ↥T.surface) : (T.homeomorphBase.symm p).1 = projFromR3 p.1 := by rfl

/-- Global Lipschitz bound for `TauCeti.intrinsicEDist` on `T.surface`. -/
theorem PolyhedralTerrain.exists_intrinsicEDist_lipschitz (T : PolyhedralTerrain) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p q : ↥T.surface,
      TauCeti.intrinsicEDist p q ≤ ENNReal.ofReal (K * dist p.1 q.1) := by
  obtain ⟨K, hK, hlip⟩ := T.exists_lift_lipschitz
  refine ⟨K, hK, fun p q ↦ ?_⟩
  have h1 := intrinsicEDist_le_of_lipschitz_convex (D := T.surface) (C := T.base.outer.region)
    T.base.convex_domain (fun z hz ↦ T.surface_eq_image.symm ▸ ⟨z, hz, rfl⟩) (by linarith) hlip
    (T.proj_mem_base p).1 (T.proj_mem_base q).1 p q
    (T.proj_mem_base p).2.symm (T.proj_mem_base q).2.symm
  exact h1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (dist_projFromR3_le p.1 q.1) (by linarith)))

/-- Every pair of points on a polyhedral terrain has finite intrinsic distance. -/
theorem PolyhedralTerrain.intrinsicEDist_ne_top (T : PolyhedralTerrain) (p q : ↥T.surface) :
    TauCeti.intrinsicEDist p q ≠ ⊤ := by
  obtain ⟨K, _, hlip⟩ := T.exists_intrinsicEDist_lipschitz
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlip p q)

/-- Basic metric properties of `T.geodesicDist`. -/
theorem PolyhedralTerrain.geodesicDist_nonneg (T : PolyhedralTerrain) (p q : ↥T.surface) :
    0 ≤ T.geodesicDist p q := by
  rw [T.geodesicDist_eq]; exact Papers.arxiv_2103_05931.geodesicDist_nonneg _ _ _

theorem PolyhedralTerrain.geodesicDist_self (T : PolyhedralTerrain) (p : ↥T.surface) :
    T.geodesicDist p p = 0 := by
  rw [T.geodesicDist_eq]; exact Papers.arxiv_2103_05931.geodesicDist_self _ _

theorem PolyhedralTerrain.geodesicDist_comm (T : PolyhedralTerrain) (p q : ↥T.surface) :
    T.geodesicDist p q = T.geodesicDist q p := by
  rw [T.geodesicDist_eq, T.geodesicDist_eq]
  exact Papers.arxiv_2103_05931.geodesicDist_comm _ _ _

theorem PolyhedralTerrain.geodesicDist_triangle (T : PolyhedralTerrain) (p q r : ↥T.surface) :
    T.geodesicDist p r ≤ T.geodesicDist p q + T.geodesicDist q r := by
  rw [T.geodesicDist_eq, T.geodesicDist_eq, T.geodesicDist_eq]
  exact Papers.arxiv_2103_05931.geodesicDist_triangle
    (T.intrinsicEDist_ne_top p q) (T.intrinsicEDist_ne_top q r)

theorem PolyhedralTerrain.dist_le_geodesicDist (T : PolyhedralTerrain) (p q : ↥T.surface) :
    dist p.1 q.1 ≤ T.geodesicDist p q := by
  rw [T.geodesicDist_eq]
  exact Papers.arxiv_2103_05931.dist_le_geodesicDist (T.intrinsicEDist_ne_top p q)

/-- `T.geodesicDist` is continuous on `↥T.surface × ↥T.surface`. -/
theorem PolyhedralTerrain.continuous_geodesicDist (T : PolyhedralTerrain) :
    Continuous (fun pq : ↥T.surface × ↥T.surface ↦ T.geodesicDist pq.1 pq.2) := by
  obtain ⟨K, hK, hlip⟩ := T.exists_intrinsicEDist_lipschitz
  have hc := continuous_geodesicDist_of_finite_closed_cover (D := T.surface)
    (F := fun _ : Fin 1 ↦ T.surface) (fun _ ↦ T.isCompact_surface.isClosed)
    (Set.iUnion_const T.surface).symm (by linarith) (fun _ x y _ _ ↦ hlip x y)
    T.intrinsicEDist_ne_top
  simpa only [← T.geodesicDist_eq] using hc

/-- Existence of a geodesic projection onto every nonempty compact subset of `↥T.surface`. -/
theorem PolyhedralTerrain.exists_isGeodesicProjection (T : PolyhedralTerrain)
    {L : Set ↥T.surface} (hL_comp : IsCompact L) (hL_ne : L.Nonempty) (p : ↥T.surface) :
    ∃ pL : ↥T.surface, IsGeodesicProjection T.surface L p pL := by
  obtain ⟨K, hK, hlip⟩ := T.exists_intrinsicEDist_lipschitz
  exact exists_isGeodesicProjection_of_finite_closed_cover (D := T.surface)
    (F := fun _ : Fin 1 ↦ T.surface) (fun _ ↦ T.isCompact_surface.isClosed)
    (Set.iUnion_const T.surface).symm (by linarith) (fun _ x y _ _ ↦ hlip x y)
    T.intrinsicEDist_ne_top hL_comp hL_ne p

/-- Existence of a constant-speed shortest path (geodesic) between any two terrain points. -/
theorem PolyhedralTerrain.exists_geodesicCurve (T : PolyhedralTerrain) (p q : ↥T.surface) :
    ∃ γ : ℝ → ↥T.surface,
      γ 0 = p ∧ γ 1 = q ∧ ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        T.geodesicDist (γ s) (γ t) = |t - s| * T.geodesicDist p q) ∧
      eVariationOn γ (Set.Icc 0 1) = TauCeti.intrinsicEDist p q := by
  obtain ⟨K, hK, hlip⟩ := T.exists_intrinsicEDist_lipschitz
  have h := exists_geodesicCurve_of_finite_closed_cover (D := T.surface) T.isCompact_surface
    (F := fun _ : Fin 1 ↦ T.surface) (fun _ ↦ T.isCompact_surface.isClosed)
    (Set.iUnion_const T.surface).symm (by linarith) (fun _ x y _ _ ↦ hlip x y)
    T.intrinsicEDist_ne_top p q
  simpa only [← T.geodesicDist_eq] using h

/-- The lifted image `T.lift '' T.base.faceSet i` of a face is convex in `ℝ³`. -/
theorem PolyhedralTerrain.convex_liftedFace (T : PolyhedralTerrain) (i : Fin T.base.numFaces) :
    Convex ℝ (T.lift '' T.base.faceSet i) := by
  obtain ⟨L, c, hLc⟩ := T.affineOn_faces i
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
  have hz_mem : a • z₁ + b • z₂ ∈ T.base.faceSet i := T.base.convex_faceSet i hz₁ hz₂ ha hb hab
  refine ⟨a • z₁ + b • z₂, hz_mem, ?_⟩
  have h1 : a = 1 - b := by linarith
  subst h1
  have hh : T.height ((1 - b) • z₁ + b • z₂) = (1 - b) * T.height z₁ + b * T.height z₂ := by
    rw [hLc _ hz_mem, hLc _ hz₁, hLc _ hz₂, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  rw [T.lift_eq_liftToR3, T.lift_eq_liftToR3, T.lift_eq_liftToR3, hh, liftToR3_lineMap]

/-- Inside a single face of `T.base`, geodesic distance on `T.surface` equals ambient `ℝ³`
Euclidean distance. -/
theorem PolyhedralTerrain.geodesicDist_eq_dist_of_mem_faceSet (T : PolyhedralTerrain)
    (i : Fin T.base.numFaces) {p q : ↥T.surface}
    (hp : projFromR3 p.1 ∈ T.base.faceSet i) (hq : projFromR3 q.1 ∈ T.base.faceSet i) :
    T.geodesicDist p q = dist p.1 q.1 := by
  have hsub : T.lift '' T.base.faceSet i ⊆ T.surface := by
    rw [T.surface_eq_image]
    exact Set.image_mono (T.base.faceSet_subset i)
  have hp' : p.1 ∈ T.lift '' T.base.faceSet i := ⟨projFromR3 p.1, hp, (T.proj_mem_base p).2⟩
  have hq' : q.1 ∈ T.lift '' T.base.faceSet i := ⟨projFromR3 q.1, hq, (T.proj_mem_base q).2⟩
  rw [T.geodesicDist_eq]
  exact (geodesicDist_eq_dist_of_convex_subset hsub (T.convex_liftedFace i) hp' hq').2

/-- The lifted straight segment between two points in the same face of `T.base` is a global
constant-speed shortest path on `T.surface`. -/
theorem PolyhedralTerrain.segment_isGeodesic_of_mem_faceSet (T : PolyhedralTerrain)
    (i : Fin T.base.numFaces) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ T.base.faceSet i) (hz₂ : z₂ ∈ T.base.faceSet i) :
    let γ : ℝ → ↥T.surface := fun t ↦
      let u := max 0 (min 1 t)
      ⟨T.lift ((1 - u) • z₁ + u • z₂),
        T.surface_eq_image.symm ▸ ⟨_, T.base.faceSet_subset i (T.base.convex_faceSet i hz₁ hz₂
          (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)))
          (le_max_left _ _) (by ring)), rfl⟩⟩
    γ 0 = T.homeomorphBase ⟨z₁, T.base.faceSet_subset i hz₁⟩ ∧
    γ 1 = T.homeomorphBase ⟨z₂, T.base.faceSet_subset i hz₂⟩ ∧
    ContinuousOn γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, projFromR3 (γ t).1 = (1 - t) • z₁ + t • z₂) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      T.geodesicDist (γ s) (γ t) = |t - s| * T.geodesicDist (γ 0) (γ 1)) := by
  intro γ
  have hclamp : ∀ t ∈ Set.Icc (0 : ℝ) 1, max (0 : ℝ) (min 1 t) = t := fun t ht ↦ by
    simp only [min_eq_right ht.2, max_eq_right ht.1]
  have hγ0 : γ 0 = T.homeomorphBase ⟨z₁, T.base.faceSet_subset i hz₁⟩ :=
    Subtype.ext (by simp [γ])
  have hγ1 : γ 1 = T.homeomorphBase ⟨z₂, T.base.faceSet_subset i hz₂⟩ :=
    Subtype.ext (by simp [γ])
  obtain ⟨L, c, hLc⟩ := T.affineOn_faces i
  have hγ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 = (1 - t) • T.lift z₁ + t • T.lift z₂ := by
    intro t ht
    have hmem : (1 - t) • z₁ + t • z₂ ∈ T.base.faceSet i :=
      T.base.convex_faceSet i hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hh : T.height ((1 - t) • z₁ + t • z₂) = (1 - t) * T.height z₁ + t * T.height z₂ := by
      rw [hLc _ hmem, hLc _ hz₁, hLc _ hz₂, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring
    change T.lift ((1 - max 0 (min 1 t)) • z₁ + max 0 (min 1 t) • z₂) = _
    rw [hclamp t ht, T.lift_eq_liftToR3, T.lift_eq_liftToR3, T.lift_eq_liftToR3, hh,
      liftToR3_lineMap]
  have hγ_face : ∀ t ∈ Set.Icc (0 : ℝ) 1, projFromR3 (γ t).1 ∈ T.base.faceSet i := by
    intro t ht
    change projFromR3 (T.lift ((1 - max 0 (min 1 t)) • z₁ + max 0 (min 1 t) • z₂)) ∈ _
    rw [hclamp t ht, T.lift_eq_liftToR3, projFromR3_liftToR3]
    exact T.base.convex_faceSet i hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have hlin : Continuous (fun t : ℝ ↦ (1 - t) • T.lift z₁ + t • T.lift z₂) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact hlin.continuousOn.congr (fun t ht ↦ hγ_eq t ht)
  refine ⟨hγ0, hγ1, hcont, fun t ht ↦ ?_, fun s hs t ht ↦ ?_⟩
  · change projFromR3 (T.lift ((1 - max 0 (min 1 t)) • z₁ + max 0 (min 1 t) • z₂)) = _
    rw [hclamp t ht, T.lift_eq_liftToR3, projFromR3_liftToR3]
  · rw [T.geodesicDist_eq_dist_of_mem_faceSet i (hγ_face s hs) (hγ_face t ht),
      T.geodesicDist_eq_dist_of_mem_faceSet i (hγ_face 0 (Set.left_mem_Icc.mpr zero_le_one))
        (hγ_face 1 (Set.right_mem_Icc.mpr zero_le_one)),
      hγ_eq s hs, hγ_eq t ht, hγ0, hγ1, homeomorphBase_apply_val, homeomorphBase_apply_val,
      dist_eq_norm, dist_eq_norm]
    have hsub : ((1 - s) • T.lift z₁ + s • T.lift z₂) - ((1 - t) • T.lift z₁ + t • T.lift z₂) =
        (t - s) • (T.lift z₁ - T.lift z₂) := by module
    rw [hsub, norm_smul, Real.norm_eq_abs]

/-- Strict convexity of Euclidean norm in `ℝ³`: if `‖u‖ + ‖v‖ = ‖u + v‖` with `‖u‖ = a` and
`‖v‖ = b`, then `b • u = a • v`. -/
private lemma eq_smul_of_norm_add_eq {u v : EuclideanSpace ℝ (Fin 3)} {a b : ℝ}
    (hu : ‖u‖ = a) (hv : ‖v‖ = b) (huv : ‖u + v‖ = a + b) :
    b • u = a • v := by
  have ha : 0 ≤ a := hu ▸ norm_nonneg u
  have hb : 0 ≤ b := hv ▸ norm_nonneg v
  have hsq : ‖u + v‖ ^ 2 = (a + b) ^ 2 := by rw [huv]
  rw [norm_add_sq_real, hu, hv] at hsq
  have hinner : @inner ℝ _ _ u v = a * b := by linarith
  have hzero : ‖b • u - a • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hb, abs_of_nonneg ha, hu, hv, inner_smul_left, inner_smul_right, hinner]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hnorm0 : ‖b • u - a • v‖ = 0 := by
    nlinarith [norm_nonneg (b • u - a • v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Face-Chord Theorem**: along any arc-length parametrized shortest path
`γ : [0, L] → ↥T.surface`, its preimage of any face `T.base.faceSet i` is either empty or a single
closed interval `[a, b]` on which `projFromR3 ∘ γ` is identically the straight Euclidean segment
`[proj(γ a), proj(γ b)]`. -/
theorem PolyhedralTerrain.geodesic_inter_faceSet_eq_segment (T : PolyhedralTerrain)
    {L : ℝ} {γ : ℝ → ↥T.surface}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 L))
    (hγ_geo : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L,
      T.geodesicDist (γ s) (γ t) = |t - s|)
    (i : Fin T.base.numFaces)
    (hne : ({t ∈ Set.Icc (0 : ℝ) L | projFromR3 (γ t).1 ∈ T.base.faceSet i}).Nonempty) :
    let S := {t ∈ Set.Icc (0 : ℝ) L | projFromR3 (γ t).1 ∈ T.base.faceSet i}
    let a := sInf S
    let b := sSup S
    a ∈ S ∧ b ∈ S ∧ S = Set.Icc a b ∧
    ∀ t ∈ Set.Icc a b,
      (a = b → t = a) ∧
      (a < b → projFromR3 (γ t).1 =
        (1 - (t - a) / (b - a)) • projFromR3 (γ a).1 +
          ((t - a) / (b - a)) • projFromR3 (γ b).1) := by
  intro S a b
  have hS_sub : S ⊆ Set.Icc 0 L := fun _ h ↦ h.1
  have hS_comp : IsCompact S := by
    have hcont : ContinuousOn (fun t ↦ projFromR3 (γ t).1) (Set.Icc 0 L) :=
      (continuous_projFromR3.comp continuous_subtype_val).comp_continuousOn hγ_cont
    have hpre : IsClosed {t : ↥(Set.Icc (0 : ℝ) L) | projFromR3 (γ t.1).1 ∈ T.base.faceSet i} :=
      (T.base.isClosed_faceSet i).preimage (continuousOn_iff_continuous_domRestrict.mp hcont)
    have hS_eq : S = Subtype.val '' {t : ↥(Set.Icc (0 : ℝ) L) |
        projFromR3 (γ t.1).1 ∈ T.base.faceSet i} := by
      ext t; constructor
      · intro ht; exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
      · rintro ⟨⟨t, ht1⟩, ht2, rfl⟩; exact ⟨ht1, ht2⟩
    rw [hS_eq]
    have : CompactSpace ↥(Set.Icc (0 : ℝ) L) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact hpre.isCompact.image continuous_subtype_val
  have hbddB : BddBelow S := isCompact_Icc.bddBelow.mono hS_sub
  have hbddA : BddAbove S := isCompact_Icc.bddAbove.mono hS_sub
  have ha_mem : a ∈ S := hS_comp.isClosed.csInf_mem hne hbddB
  have hb_mem : b ∈ S := hS_comp.isClosed.csSup_mem hne hbddA
  have hab : a ≤ b := csInf_le hbddB hb_mem
  have hseg_eq : ∀ t ∈ Set.Icc a b, a < b →
      projFromR3 (γ t).1 =
        (1 - (t - a) / (b - a)) • projFromR3 (γ a).1 +
          ((t - a) / (b - a)) • projFromR3 (γ b).1 := by
    intro t ht hlt
    have ht_icc : t ∈ Set.Icc 0 L := ⟨ha_mem.1.1.trans ht.1, ht.2.trans hb_mem.1.2⟩
    have hdist_ab : dist (γ a).1 (γ b).1 = b - a := by
      rw [← T.geodesicDist_eq_dist_of_mem_faceSet i ha_mem.2 hb_mem.2,
        hγ_geo a ha_mem.1 b hb_mem.1, abs_of_nonneg (sub_nonneg.mpr hab)]
    have hd1 : dist (γ a).1 (γ t).1 ≤ t - a := by
      have := T.dist_le_geodesicDist (γ a) (γ t)
      rwa [hγ_geo a ha_mem.1 t ht_icc, abs_of_nonneg (sub_nonneg.mpr ht.1)] at this
    have hd2 : dist (γ t).1 (γ b).1 ≤ b - t := by
      have := T.dist_le_geodesicDist (γ t) (γ b)
      rwa [hγ_geo t ht_icc b hb_mem.1, abs_of_nonneg (sub_nonneg.mpr ht.2)] at this
    have htri : b - a ≤ dist (γ a).1 (γ t).1 + dist (γ t).1 (γ b).1 := by
      rw [← hdist_ab]; exact dist_triangle _ _ _
    have heq1 : dist (γ a).1 (γ t).1 = t - a := by linarith
    have heq2 : dist (γ t).1 (γ b).1 = b - t := by linarith
    set u := (γ t).1 - (γ a).1
    set v := (γ b).1 - (γ t).1
    have hu : ‖u‖ = t - a := by rw [← dist_eq_norm, dist_comm]; exact heq1
    have hv : ‖v‖ = b - t := by rw [← dist_eq_norm, dist_comm]; exact heq2
    have huv : ‖u + v‖ = (t - a) + (b - t) := by
      have hadd : u + v = (γ b).1 - (γ a).1 := by simp only [u, v]; abel
      rw [hadd, ← dist_eq_norm, dist_comm, hdist_ab]; ring
    have hcol : (b - t) • u = (t - a) • v := eq_smul_of_norm_add_eq hu hv huv
    have hcomb : (b - a) • (γ t).1 = (b - t) • (γ a).1 + (t - a) • (γ b).1 := by
      have h1 : (b - t) • (γ t).1 - (b - t) • (γ a).1 =
          (t - a) • (γ b).1 - (t - a) • (γ t).1 := by
        simpa only [u, v, smul_sub] using hcol
      have h2 : ((b - t) + (t - a)) • (γ t).1 = (b - t) • (γ a).1 + (t - a) • (γ b).1 := by
        rw [add_smul]
        exact eq_of_sub_eq_zero (by
          have := sub_eq_zero.mpr h1
          abel_nf at this ⊢; exact this)
      rw [show (b - t) + (t - a) = b - a by ring] at h2
      exact h2
    have hba_ne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    have hγt : (γ t).1 =
        (1 - (t - a) / (b - a)) • (γ a).1 + ((t - a) / (b - a)) • (γ b).1 := by
      have hscaled := congrArg ((b - a)⁻¹ • ·) hcomb
      rw [inv_smul_smul₀ hba_ne, smul_add, smul_smul, smul_smul] at hscaled
      have hc1 : (b - a)⁻¹ * (b - t) = 1 - (t - a) / (b - a) := by field_simp; ring
      have hc2 : (b - a)⁻¹ * (t - a) = (t - a) / (b - a) := by field_simp
      rw [hc1, hc2] at hscaled
      exact hscaled
    rw [hγt, projFromR3_lineMap]
  have hS_eq : S = Set.Icc a b := by
    apply Set.Subset.antisymm
    · intro t ht; exact ⟨csInf_le hbddB ht, le_csSup hbddA ht⟩
    · intro t ht
      refine ⟨⟨ha_mem.1.1.trans ht.1, ht.2.trans hb_mem.1.2⟩, ?_⟩
      rcases eq_or_lt_of_le hab with heq | hlt
      · have hta : t = a := le_antisymm (ht.2.trans_eq heq.symm) ht.1
        rw [hta]; exact ha_mem.2
      · rw [hseg_eq t ht hlt]
        have hpos : 0 < b - a := sub_pos.mpr hlt
        have hlam0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
        have hlam1 : (t - a) / (b - a) ≤ 1 := (div_le_one hpos).mpr (by linarith [ht.2])
        exact T.base.convex_faceSet i ha_mem.2 hb_mem.2 (sub_nonneg.mpr hlam1) hlam0 (by ring)
  refine ⟨ha_mem, hb_mem, hS_eq, fun t ht ↦ ⟨fun heq ↦ le_antisymm (ht.2.trans_eq heq.symm) ht.1,
    hseg_eq t ht⟩⟩

/-- An arc-length parametrized shortest path on `T.surface` from `o` to `v`. -/
structure TerrainArcGeo (T : PolyhedralTerrain) (o v : ↥T.surface) where
  /-- Arc-length parametrized curve `[0, T.geodesicDist o v] → ↥T.surface`. -/
  curve : ℝ → ↥T.surface
  /-- Start at `o`. -/
  start_eq : curve 0 = o
  /-- End at `v`. -/
  end_eq : curve (T.geodesicDist o v) = v
  /-- Continuity on `[0, d(o, v)]`. -/
  cont : ContinuousOn curve (Set.Icc 0 (T.geodesicDist o v))
  /-- Exact unit-speed geodesic property on `[0, d(o, v)]`. -/
  isGeo : ∀ s ∈ Set.Icc (0 : ℝ) (T.geodesicDist o v),
    ∀ t ∈ Set.Icc (0 : ℝ) (T.geodesicDist o v),
      T.geodesicDist (curve s) (curve t) = |t - s|

/-- Every arc-length geodesic from `o` satisfies `T.geodesicDist o (α.curve s) = s`. -/
theorem TerrainArcGeo.dist_from_start {T : PolyhedralTerrain} {o v : ↥T.surface}
    (α : TerrainArcGeo T o v) {s : ℝ} (hs : s ∈ Set.Icc 0 (T.geodesicDist o v)) :
    T.geodesicDist o (α.curve s) = s := by
  have h := α.isGeo 0 (Set.left_mem_Icc.mpr (T.geodesicDist_nonneg o v)) s hs
  rw [α.start_eq, sub_zero, abs_of_nonneg hs.1] at h
  exact h

/-- Every pair of points `(o, v)` admits an arc-length parametrized shortest path. -/
theorem PolyhedralTerrain.exists_arcGeo (T : PolyhedralTerrain) (o v : ↥T.surface) :
    Nonempty (TerrainArcGeo T o v) := by
  obtain ⟨γ, h0, h1, hcont, hgeo, _⟩ := T.exists_geodesicCurve o v
  set L := T.geodesicDist o v
  by_cases hL0 : L = 0
  · have hov : o = v := by
      have hle := T.dist_le_geodesicDist o v
      have hd0 : dist o.1 v.1 = 0 := le_antisymm (hle.trans_eq hL0) dist_nonneg
      exact Subtype.ext (dist_eq_zero.mp hd0)
    refine ⟨⟨fun _ ↦ o, rfl, hov, continuousOn_const, fun s hs t ht ↦ ?_⟩⟩
    have hs0 : s = 0 := le_antisymm (hs.2.trans_eq hL0) hs.1
    have ht0 : t = 0 := le_antisymm (ht.2.trans_eq hL0) ht.1
    subst hs0; subst ht0
    simp [T.geodesicDist_self]
  · have hLpos : 0 < L := lt_of_le_of_ne (T.geodesicDist_nonneg o v) (Ne.symm hL0)
    let α : ℝ → ↥T.surface := fun s ↦ γ (s / L)
    refine ⟨⟨α, by simp [α, h0], by change γ (L / L) = v; rw [div_self hL0, h1], ?_, ?_⟩⟩
    · refine hcont.comp (continuous_id.div_const L).continuousOn fun s hs ↦ ?_
      exact ⟨div_nonneg hs.1 hLpos.le, (div_le_one hLpos).mpr hs.2⟩
    · intro s hs t ht
      have hs' : s / L ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hLpos.le, (div_le_one hLpos).mpr hs.2⟩
      have ht' : t / L ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hLpos.le, (div_le_one hLpos).mpr ht.2⟩
      have hg := hgeo (s / L) hs' (t / L) ht'
      change T.geodesicDist (γ (s / L)) (γ (t / L)) = |t - s|
      rw [hg, ← sub_div, abs_div, abs_of_pos hLpos, div_mul_cancel₀ _ hL0]

/-- Reparametrize an arc-length geodesic subinterval `[a, b]` to `[0, 1]`. -/
theorem reparam_arcGeo_subinterval {T : PolyhedralTerrain} {o v : ↥T.surface}
    (α : TerrainArcGeo T o v) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hbL : b ≤ T.geodesicDist o v) :
    let γ : ℝ → ↥T.surface := fun t ↦ α.curve (a + t * (b - a))
    γ 0 = α.curve a ∧ γ 1 = α.curve b ∧ ContinuousOn γ (Set.Icc 0 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      T.geodesicDist (γ s) (γ t) = |t - s| * T.geodesicDist (γ 0) (γ 1)) ∧
    γ '' Set.Icc (0 : ℝ) 1 = α.curve '' Set.Icc a b := by
  intro γ
  have hmaps : Set.MapsTo (fun t : ℝ ↦ a + t * (b - a)) (Set.Icc 0 1)
      (Set.Icc 0 (T.geodesicDist o v)) := fun t ht ↦
    ⟨by nlinarith [ht.1, hab], by nlinarith [ht.2, hab]⟩
  have hcont : ContinuousOn γ (Set.Icc 0 1) :=
    α.cont.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hmaps
  have h0 : γ 0 = α.curve a := by simp [γ]
  have h1 : γ 1 = α.curve b := by simp [γ]
  have hgeo : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      T.geodesicDist (γ s) (γ t) = |t - s| * T.geodesicDist (γ 0) (γ 1) := by
    intro s hs t ht
    rw [h0, h1, α.isGeo _ (hmaps hs) _ (hmaps ht), α.isGeo a ⟨ha0, hab.trans hbL⟩
      b ⟨ha0.trans hab, hbL⟩, abs_of_nonneg (sub_nonneg.mpr hab)]
    have hdiff : (a + t * (b - a)) - (a + s * (b - a)) = (t - s) * (b - a) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
  have himg : γ '' Set.Icc (0 : ℝ) 1 = α.curve '' Set.Icc a b := by
    ext p; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨a + t * (b - a), ⟨by nlinarith [ht.1, hab], by nlinarith [ht.2, hab]⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hsa : s = a := le_antisymm hs.2 hs.1
        subst hsa
        exact ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [γ]⟩
      · have hpos : 0 < b - a := sub_pos.mpr hlt
        refine ⟨(s - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hs.1) hpos.le,
          (div_le_one hpos).mpr (by linarith [hs.2])⟩, ?_⟩
        simp [γ, div_mul_cancel₀ _ hpos.ne']
  exact ⟨h0, h1, hcont, hgeo, himg⟩

end TerrainMetricInfra

section BoundaryDisproof

/-- **Sharpness / Boundary Disproof for Theorem 4 (`thm7`, `main.tex:679`)**:
Theorem 4 as literally stated omits `n ≥ 2`. When `n = 1`, no natural number `m` satisfies
`2 * 1 / 9 ≤ (m : ℝ) ≤ 2 * 1 / 3`, so no subset of a 1-point set on a terrain can satisfy the
balanced sp-separator count bounds. -/
theorem thm7_false_n_eq_one :
    ¬ ∃ m : ℕ, (2 * (1 : ℕ) / 9 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (2 * (1 : ℕ) / 3 : ℝ) := by
  rintro ⟨m, hlo, hhi⟩
  rcases m with _ | m
  · norm_num at hlo
  · have hge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    norm_num at hhi
    linarith

end BoundaryDisproof

end Papers.arxiv_2103_05931
