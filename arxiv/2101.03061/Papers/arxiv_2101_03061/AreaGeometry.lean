module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.InscribedBoundary

import PaperLib.Geometry.Polygon.Convex.FanDissection
import Mathlib.Analysis.Convex.Combination

/-!
# Geometric Characterization of Minimum-Area Inscribed Convex Polygons

Linear vertex-sliding area formula, single-vertex boundary sliding, and the geometric structure
theorems (Theorem 1 and Remark 1) for minimum-area convex polygons inscribed in a strictly
positively convex $n$-gon $C$ ($n \ge 5$), formalizing the geometric core of Subsection 2.1
(``) of Ködmön and Lángi (`arXiv:2101.03061`).

## Main declarations

* `signedArea_updateVertex_sub`.
* `isInscribedIn_updateVertex_of_irredundant`.
* `IsMinAreaInscribed.no_two_consec_openEdgeSet`,
  `IsMinAreaInscribed.adjacent_and_parallel_of_mem_openEdgeSet`,
  `IsMinAreaInscribed.exists_vertexOnly_minArea_snap_choose`,
  `IsMinAreaInscribed.exists_vertexOnly_minArea_snap` (``).
* `IsMinAreaInscribed.modify_parallel_sides` (``).

## Source correspondence

* `arxiv_re_revised.tex`, Section 2.1
  (``, lines 129–165):
  - ``: `IsMinAreaInscribed.no_two_consec_openEdgeSet`,
    `IsMinAreaInscribed.adjacent_and_parallel_of_mem_openEdgeSet`,
    `IsMinAreaInscribed.exists_vertexOnly_minArea_snap`.
  - ``: `IsMinAreaInscribed.modify_parallel_sides`.

## Formalization notes

None.
-/

public section

open Module Set Polygon
open scoped RealInnerProductSpace

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Linear Vertex-Sliding Area Formula -/

section SignedArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

private lemma finRotate_ne_self_of_two_le {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    finRotate m j ≠ j := by
  have : NeZero m := ⟨by omega⟩; simpa only [finRotate_apply] using TauCeti.add_one_ne_self hm j

private lemma finRotate_symm_ne_self_of_two_le {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    (finRotate m).symm j ≠ j := fun h ↦
  finRotate_ne_self_of_two_le hm j
    (((congrArg (finRotate m) h).symm).trans ((finRotate m).apply_symm_apply j))

/-- **Vertex-sliding signed-area formula**: replacing vertex `j` of `Q` with `x` changes
`Q.signedArea o` linearly in `x -ᵥ Q j` by
`(1 / 2) * o.areaForm (x -ᵥ Q j) (Q (finRotate m j) -ᵥ Q ((finRotate m).symm j))`. -/
theorem signedArea_updateVertex_sub (o : Orientation ℝ E (Fin 2)) {m : ℕ}
    (Q : Polygon E m) (j : Fin m) (x : E) :
    (updateVertex Q j x).signedArea o - Q.signedArea o =
      (1 / 2 : ℝ) *
        o.areaForm (x -ᵥ Q j) (Q (finRotate m j) -ᵥ Q ((finRotate m).symm j)) := by
  match m with
  | 0 => exact j.elim0
  | 1 =>
    rw [signedArea_of_le_two o (by omega), signedArea_of_le_two o (by omega),
      Subsingleton.elim (finRotate 1 j) ((finRotate 1).symm j), vsub_self, map_zero, mul_zero,
      sub_self]
  | 2 =>
    rw [signedArea_of_le_two o (by omega), signedArea_of_le_two o (by omega), sub_self]
    have h2 : finRotate 2 j = (finRotate 2).symm j := by fin_cases j <;> decide
    rw [h2, vsub_self, map_zero, mul_zero]
  | m' + 3 =>
    have h1 := signedArea_sub_signedArea_eraseVertex o (updateVertex Q j x) j
    have h2 := signedArea_sub_signedArea_eraseVertex o Q j
    rw [eraseVertex_updateVertex, updateVertex_apply_self,
      updateVertex_apply_of_ne Q x (finRotate_symm_ne_self_of_two_le (by omega) j),
      updateVertex_apply_of_ne Q x (finRotate_ne_self_of_two_le (by omega) j)] at h1
    set a := Q ((finRotate (m' + 3)).symm j); set b := Q (finRotate (m' + 3) j)
    have haux : ∀ p : E, o.areaForm (p -ᵥ a) (b -ᵥ p) = o.areaForm (p -ᵥ a) (b -ᵥ a) := fun p ↦ by
      rw [← vsub_sub_vsub_cancel_right b p a, map_sub, o.areaForm_apply_self, sub_zero]
    have hsub : o.areaForm (x -ᵥ a) (b -ᵥ x) - o.areaForm (Q j -ᵥ a) (b -ᵥ Q j) =
        o.areaForm (x -ᵥ Q j) (b -ᵥ a) := by
      rw [haux x, haux (Q j), ← LinearMap.sub_apply, ← map_sub, vsub_sub_vsub_cancel_right]
    linarith

end SignedArea

/-! ### Section 2: Boundary-Coordinate Convexity Criterion and Single-Vertex Sliding -/

section RotateAux

private lemma iterate_rotate_apply_aux {P : Type*} {m : ℕ} (Q : Polygon P m) (k : ℕ) (i : Fin m) :
    (Polygon.rotate^[k] Q) i = Q ((finRotate m)^[k] i) := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, rotate_apply, Function.iterate_succ_apply']

private lemma edgeSet_iterate_rotate_aux {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (k : ℕ) (C : Polygon E n) (i : Fin n) :
    (Polygon.rotate^[k] C).edgeSet ℝ i = C.edgeSet ℝ ((finRotate n)^[k] i) := by
  induction k generalizing C with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, edgeSet_rotate, Function.iterate_succ_apply']

private lemma openEdgeSet_iterate_rotate_aux {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (k : ℕ) (C : Polygon E n) (i : Fin n) :
    openEdgeSet (Polygon.rotate^[k] C) i = openEdgeSet C ((finRotate n)^[k] i) := by
  induction k generalizing C with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, openEdgeSet_rotate, Function.iterate_succ_apply']

private lemma boundary_iterate_rotate_aux {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (k : ℕ) (C : Polygon E n) : (Polygon.rotate^[k] C).boundary ℝ = C.boundary ℝ := by
  induction k generalizing C <;> simp [Function.iterate_succ_apply, *]

end RotateAux

section BoundarySliding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

private lemma isStrictlyPosConvex_iterate_rotate_iff_aux {m : ℕ} (k : ℕ) (Q : Polygon E m) :
    (Polygon.rotate^[k] Q).IsStrictlyPosConvex o ↔ Q.IsStrictlyPosConvex o := by
  induction k generalizing Q <;> simp [Function.iterate_succ_apply, *]

private lemma finRotate_val_eq_aux {n : ℕ} [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [show x = Fin.last m from Fin.ext (by have := x.isLt; simp; omega), finRotate_last]; simp

private lemma val_iterate_finRotate_aux {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', finRotate_val_eq_aux, ih, Nat.mod_add_mod, add_assoc]

private lemma mem_edgeSet_of_mem_hull_of_areaForm_eq_zero {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {e : Fin n} {x : E} (hx : x ∈ C.hull ℝ)
    (h0 : o.areaForm (C.edgeVec e) (x -ᵥ C e) = 0) : x ∈ C.edgeSet ℝ e := by
  classical
  let φ : E →ᵃ[ℝ] ℝ := AffineMap.mk' (fun p ↦ o.areaForm (C.edgeVec e) (p -ᵥ C e))
    (o.areaForm (C.edgeVec e)) (C e) fun p ↦ by simp
  have hφ_nn : ∀ k : Fin n, 0 ≤ φ (C k) := fun k ↦
    mem_closedEdgeHalfPlane_iff.mp (hC.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane e k)
  have hφ_pos : ∀ k : Fin n, k ≠ e → k ≠ finRotate n e → 0 < φ (C k) := fun k hke hkr ↦
    mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane e k hke hkr)
  rw [hull_def, vertexSet_def, convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw_nn, hw_sum, rfl⟩ := hx
  have hsum0 : ∑ k ∈ s, w k * φ (C k) = 0 := by
    have hmap := Finset.map_affineCombination s C w hw_sum φ
    rw [show φ (s.affineCombination ℝ C w) = 0 from h0,
      Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hmap
    simpa only [Function.comp_apply, smul_eq_mul] using hmap.symm
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ mul_nonneg (hw_nn k hk) (hφ_nn k)).mp
    hsum0
  have hsupp : ∀ k ∈ s, k ≠ e → k ≠ finRotate n e → w k = 0 := fun k hk hke hkr ↦
    (mul_eq_zero.mp (hall k hk)).resolve_right (hφ_pos k hke hkr).ne'
  have hne : e ≠ finRotate n e :=
    (finRotate_ne_self_of_two_le (by have := hC.three_le; omega) e).symm
  let w' : Fin n → ℝ := fun k ↦ if k ∈ s then w k else 0
  have hpair_real : ∑ k ∈ s, w k = w' e + w' (finRotate n e) := by
    have h1 : ∑ k ∈ s, w k = ∑ k : Fin n, w' k := by
      simp_rw [w', ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, ← Finset.sum_pair hne]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    dsimp only [w']; split_ifs with hks
    · exact hsupp k hks hk.1 hk.2
    · rfl
  have hpair_vec : ∑ k ∈ s, w k • C k = w' e • C e + w' (finRotate n e) • C (finRotate n e) := by
    have h1 : ∑ k ∈ s, w k • C k = ∑ k : Fin n, w' k • C k := by
      have hite : ∀ k : Fin n, w' k • C k = if k ∈ s then w k • C k else 0 := fun k ↦ by
        dsimp only [w']; split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, ← Finset.sum_pair (f := fun k ↦ w' k • C k) hne]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    dsimp only [w']; split_ifs with hks
    · rw [hsupp k hks hk.1 hk.2, zero_smul]
    · exact zero_smul ℝ _
  have hw'_nn : ∀ k, 0 ≤ w' k := fun k ↦ by
    dsimp only [w']; split_ifs with h; exacts [hw_nn k h, le_rfl]
  rw [edgeSet, affineSegment_eq_segment,
    Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
  exact ⟨w' e, w' (finRotate n e), hw'_nn e, hw'_nn _, hpair_real.symm.trans hw_sum, hpair_vec.symm⟩

private lemma boundaryParam_ne_of_lt_of_lt_add {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {s t : ℝ} (hst : s < t) (htn : t < s + n) :
    C.boundaryParam s ≠ C.boundaryParam t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let k : ℤ := ⌊s / n⌋; let s' : ℝ := s - k * n; let t' : ℝ := t - k * n
  have hs'0 : 0 ≤ s' := by
    have hmul := mul_le_mul_of_nonneg_right (Int.floor_le (s / n)) hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul; linarith
  have hs'n : s' < n := by
    have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (s / n)) hn_pos
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul; linarith
  have hper : ∀ u : ℝ, C.boundaryParam (u - k * n) = C.boundaryParam u := fun u ↦ by
    simpa [sub_eq_add_neg, zsmul_eq_mul, mul_comm, mul_neg] using
      (C.periodic_boundaryParam.zsmul (-k)) u
  rw [← hper s, ← hper t]
  by_cases ht'n : t' < n
  · exact fun heq ↦ (by linarith : s' ≠ t') (hC.isSimple.injOn_boundaryParam ⟨hs'0, hs'n⟩
      ⟨by linarith, ht'n⟩ heq)
  · push Not at ht'n
    have hper1 : C.boundaryParam (t' - n) = C.boundaryParam t' := by
      simpa [sub_add_cancel] using (C.periodic_boundaryParam (t' - n)).symm
    rw [← hper1]
    exact fun heq ↦ (by linarith : s' ≠ t' - n) (hC.isSimple.injOn_boundaryParam ⟨hs'0, hs'n⟩
      ⟨by linarith, by linarith⟩ heq)

private lemma exists_smul_eq_of_areaForm_eq_zero {u v : E} (hu : u ≠ 0)
    (h0 : o.areaForm u v = 0) : ∃ c : ℝ, v = c • u := by
  let c : ℝ := ⟪u, v⟫ / ‖u‖ ^ 2; refine ⟨c, ?_⟩
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  set w := v - c • u
  have hin : ⟪u, w⟫ = 0 := by
    dsimp [w, c]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hu2.ne', sub_self]
  have har : o.areaForm u w = 0 := by
    dsimp [w]; rw [map_sub, map_smul, o.areaForm_apply_self, smul_zero, h0, sub_self]
  have hpyth := o.inner_sq_add_areaForm_sq u w; rw [hin, har] at hpyth
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w‖])))

private lemma areaForm_boundaryParam_sub_pos {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {a v u : ℝ} (hav : a < v) (hvu : v < u) (hua : u < a + n)
    (hno : ∀ e : Fin n, ¬(C.boundaryParam a ∈ C.edgeSet ℝ e ∧
      C.boundaryParam v ∈ C.edgeSet ℝ e ∧ C.boundaryParam u ∈ C.edgeSet ℝ e)) :
    0 < o.areaForm (C.boundaryParam v -ᵥ C.boundaryParam a)
      (C.boundaryParam u -ᵥ C.boundaryParam a) := by
  refine (IsStrictlyPosConvex.areaForm_boundaryParam_sub_nonneg hC hav.le hvu.le hua.le).lt_of_ne'
    fun hzero ↦ ?_
  set x := C.boundaryParam a; set y := C.boundaryParam v; set z := C.boundaryParam u
  have hxy : x ≠ y := boundaryParam_ne_of_lt_of_lt_add hC hav (by linarith)
  have hxz : x ≠ z := boundaryParam_ne_of_lt_of_lt_add hC (hav.trans hvu) hua
  have hyz : y ≠ z := boundaryParam_ne_of_lt_of_lt_add hC hvu (by linarith)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_areaForm_eq_zero (vsub_ne_zero.mpr hxy.symm) hzero
  have hc0 : c ≠ 0 := fun h0 ↦ hxz (vsub_eq_zero_iff_eq.mp (by rw [hc, h0, zero_smul])).symm
  have hc1 : c ≠ 1 := fun h1 ↦ hyz (vsub_left_cancel (by rw [hc, h1, one_smul])).symm
  have hcol : ∀ p q r : E, p ∈ C.boundary ℝ → q ∈ C.hull ℝ → r ∈ C.hull ℝ →
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = (1 - t) • q + t • r) →
      ∃ e : Fin n, p ∈ C.edgeSet ℝ e ∧ q ∈ C.edgeSet ℝ e ∧ r ∈ C.edgeSet ℝ e := by
    rintro p q r hp hq hr ⟨t, ht0, ht1, hpqr⟩; obtain ⟨e, hpe⟩ := mem_iUnion.mp hp
    have hφ : ∀ w : E, w ∈ C.hull ℝ → 0 ≤ o.areaForm (C.edgeVec e) (w -ᵥ C e) := fun w hw ↦
      mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp
        (hull_subset_iInter_closedEdgeHalfPlane hC.isWeaklyPosConvex hw) e)
    have hφp : o.areaForm (C.edgeVec e) (p -ᵥ C e) = 0 := by
      obtain ⟨s, -, rfl⟩ := hpe
      rw [AffineMap.lineMap_apply, vadd_vsub, ← edgeVec_def, map_smul, o.areaForm_apply_self,
        smul_zero]
    have hcomb : p -ᵥ C e = (1 - t) • (q -ᵥ C e) + t • (r -ᵥ C e) := by
      change p - C e = (1 - t) • (q - C e) + t • (r - C e); rw [hpqr]; module
    rw [hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hφp
    exact ⟨e, hpe,
      mem_edgeSet_of_mem_hull_of_areaForm_eq_zero hC hq (by nlinarith [hφ q hq, hφ r hr]),
      mem_edgeSet_of_mem_hull_of_areaForm_eq_zero hC hr (by nlinarith [hφ q hq, hφ r hr])⟩
  have hx_bd := C.boundaryParam_mem_boundary a; have hy_bd := C.boundaryParam_mem_boundary v
  have hz_bd := C.boundaryParam_mem_boundary u
  have hx_h := C.boundary_subset_hull ℝ hx_bd; have hy_h := C.boundary_subset_hull ℝ hy_bd
  have hz_h := C.boundary_subset_hull ℝ hz_bd
  have hcz : z = (1 - c) • x + c • y := by
    have hc' : z - x = c • (y - x) := hc
    calc z = x + (z - x) := by abel
      _ = x + c • (y - x) := by rw [hc']
      _ = (1 - c) • x + c • y := by module
  rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
  · have h1c : 0 < 1 - c := by linarith
    obtain ⟨e, hx', hy', hz'⟩ := hcol x y z hx_bd hy_h hz_h
      ⟨1 / (1 - c), div_pos zero_lt_one h1c, by rw [div_lt_one h1c]; linarith, by
        have h1 : 1 - 1 / (1 - c) = (-c) / (1 - c) := by field_simp; ring
        have h2 : (-c) / (1 - c) + 1 / (1 - c) * c = 0 := by field_simp; ring
        have h3 : 1 / (1 - c) * (1 - c) = 1 := by field_simp
        rw [h1, hcz, smul_add, smul_smul, smul_smul, ← add_assoc, add_comm ((-c / (1 - c)) • y),
          add_assoc, ← add_smul, h3, one_smul, h2, zero_smul, add_zero]⟩
    exact hno e ⟨hx', hy', hz'⟩
  · rcases lt_or_gt_of_ne hc1 with hc_lt1 | hc_gt1
    · obtain ⟨e, hz', hx', hy'⟩ := hcol z x y hz_bd hx_h hy_h ⟨c, hc_pos, hc_lt1, hcz⟩
      exact hno e ⟨hx', hy', hz'⟩
    · obtain ⟨e, hy', hx', hz'⟩ := hcol y x z hy_bd hx_h hz_h
        ⟨c⁻¹, inv_pos.mpr hc_pos, inv_lt_one_of_one_lt₀ hc_gt1, by
          have hcne : c ≠ 0 := hc_pos.ne'
          have h1 : (1 - c⁻¹) + c⁻¹ * (1 - c) = 0 := by field_simp; ring
          rw [hcz, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, h1, zero_smul,
            zero_add, inv_mul_cancel₀ hcne, one_smul]⟩
      exact hno e ⟨hx', hy', hz'⟩

private lemma isStrictlyPosConvex_of_strictMono_boundaryCoord {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hm : 3 ≤ m)
    (hbd : Q.vertexSet ⊆ C.boundary ℝ)
    (hsm : StrictMono (fun k : Fin m ↦ boundaryCoord C (Q k)))
    (hno3 : ∀ (e : Fin n) (a b c : Fin m), a ≠ b → b ≠ c → a ≠ c →
      ¬(Q a ∈ C.edgeSet ℝ e ∧ Q b ∈ C.edgeSet ℝ e ∧ Q c ∈ C.edgeSet ℝ e)) :
    Q.IsStrictlyPosConvex o := by
  have : NeZero n := ⟨by have := hC.three_le; omega⟩; have : NeZero m := ⟨by omega⟩
  have hQ_mem : ∀ k : Fin m, Q k ∈ C.boundary ℝ := fun k ↦ hbd (Q.apply_mem_vertexSet k)
  have hbp : ∀ k : Fin m, C.boundaryParam (boundaryCoord C (Q k)) = Q k :=
    fun k ↦ boundaryParam_boundaryCoord C (hQ_mem k)
  have hbp_add : ∀ k : Fin m, C.boundaryParam (boundaryCoord C (Q k) + n) = Q k :=
    fun k ↦ (C.periodic_boundaryParam _).trans (hbp k)
  have hIco : ∀ k : Fin m, boundaryCoord C (Q k) ∈ Ico (0 : ℝ) n :=
    fun k ↦ boundaryCoord_mem_Ico C (hQ_mem k)
  refine ⟨hm, fun i k hki hkr ↦ ?_⟩; rw [mem_openEdgeHalfPlane_iff, edgeVec_def]
  have hrot_ne : finRotate m i ≠ i := finRotate_ne_self_of_two_le (by omega) i
  by_cases hil : i.val + 1 < m
  · have hlt_i : i < finRotate m i :=
      Fin.lt_def.mpr (by rw [Fin.coe_finRotate_of_add_one_lt hil]; omega)
    rcases lt_or_gt_of_ne hki with hlt_ki | hgt_ki
    · have hpos := areaForm_boundaryParam_sub_pos hC (a := boundaryCoord C (Q i))
        (v := boundaryCoord C (Q (finRotate m i))) (u := boundaryCoord C (Q k) + n) (hsm hlt_i)
        (by linarith [(hIco (finRotate m i)).2, (hIco k).1]) (by linarith [hsm hlt_ki])
        fun e ⟨h1, h2, h3⟩ ↦ hno3 e i (finRotate m i) k hrot_ne.symm hkr.symm hki.symm
          ⟨hbp i ▸ h1, hbp (finRotate m i) ▸ h2, hbp_add k ▸ h3⟩
      rwa [hbp i, hbp (finRotate m i), hbp_add k] at hpos
    · have hlt_ik : finRotate m i < k := Fin.lt_def.mpr (by
        rw [Fin.coe_finRotate_of_add_one_lt hil]; rw [Fin.lt_def] at hgt_ki
        have : i.val + 1 ≠ k.val := fun h ↦ hkr (Fin.ext (by
          rw [Fin.coe_finRotate_of_add_one_lt hil]; exact h.symm))
        omega)
      have hpos := areaForm_boundaryParam_sub_pos hC (a := boundaryCoord C (Q i))
        (v := boundaryCoord C (Q (finRotate m i))) (u := boundaryCoord C (Q k)) (hsm hlt_i)
        (hsm hlt_ik) (by linarith [(hIco k).2, (hIco i).1])
        fun e ⟨h1, h2, h3⟩ ↦ hno3 e i (finRotate m i) k hrot_ne.symm hkr.symm hki.symm
          ⟨hbp i ▸ h1, hbp (finRotate m i) ▸ h2, hbp k ▸ h3⟩
      rwa [hbp i, hbp (finRotate m i), hbp k] at hpos
  · have hrot0 : finRotate m i = 0 := Fin.ext (by
      rw [finRotate_val_eq_aux, show i.val + 1 = m by have := i.isLt; omega, Nat.mod_self,
        Fin.val_zero])
    have h0_lt_k : (0 : Fin m) < k := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦
      hkr (hrot0 ▸ Fin.ext h))
    have hk_lt_i : k < i := Fin.lt_def.mpr (by
      have := k.isLt; have := i.isLt; have := Fin.val_ne_of_ne hki; omega)
    have hpos := areaForm_boundaryParam_sub_pos hC (a := boundaryCoord C (Q i))
      (v := boundaryCoord C (Q 0) + n) (u := boundaryCoord C (Q k) + n)
      (by linarith [(hIco i).2, (hIco 0).1]) (by linarith [hsm h0_lt_k])
      (by linarith [hsm hk_lt_i]) fun e ⟨h1, h2, h3⟩ ↦ hno3 e i 0 k (hrot0 ▸ hrot_ne.symm)
        (hrot0 ▸ hkr.symm) hki.symm ⟨hbp i ▸ h1, hbp_add 0 ▸ h2, hbp_add k ▸ h3⟩
    rw [hrot0]; rwa [hbp i, hbp_add 0, hbp_add k] at hpos

private lemma areaForm_vsub_ne_zero_of_distinct {m : ℕ} {Q : Polygon E m}
    (hQ : Q.IsStrictlyPosConvex o) {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    o.areaForm (Q b -ᵥ Q a) (Q c -ᵥ Q a) ≠ 0 := by
  have : NeZero m := ⟨by have := hQ.three_le; omega⟩
  let Q' := Polygon.rotate^[a.val] Q
  have hQ' : Q'.IsStrictlyPosConvex o := (isStrictlyPosConvex_iterate_rotate_iff_aux a.val Q).mpr hQ
  have h0 : Q' 0 = Q a := (iterate_rotate_apply_aux Q a.val 0).trans (congrArg Q (Fin.ext (by
    rw [val_iterate_finRotate_aux, Fin.val_zero, zero_add, Nat.mod_eq_of_lt a.isLt])))
  let mk : Fin m → Fin m := fun x ↦ ⟨(x.val + (m - a.val)) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  have hmk : ∀ x : Fin m, Q' (mk x) = Q x := fun x ↦
    (iterate_rotate_apply_aux Q a.val (mk x)).trans (congrArg Q (Fin.ext (by
      rw [val_iterate_finRotate_aux]; dsimp [mk]
      rw [Nat.mod_add_mod, show x.val + (m - a.val) + a.val = x.val + m by have := a.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])))
  have hmk_inj : Function.Injective mk := fun x y h ↦
    hQ.injective ((hmk x).symm.trans ((congrArg Q' h).trans (hmk y)))
  have hmk_a : mk a = 0 := Fin.ext (by dsimp [mk]; rw [Nat.add_sub_cancel' a.isLt.le, Nat.mod_self])
  have hb0 : 0 < (mk b).val :=
    Nat.pos_of_ne_zero fun h ↦ hab.symm (hmk_inj ((Fin.ext h).trans hmk_a.symm))
  have hc0 : 0 < (mk c).val :=
    Nat.pos_of_ne_zero fun h ↦ hac.symm (hmk_inj ((Fin.ext h).trans hmk_a.symm))
  rw [← h0, ← hmk b, ← hmk c]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, (Nat.sub_add_cancel hQ.three_le).symm⟩
  rcases lt_or_gt_of_ne (fun h ↦ hbc (hmk_inj h)) with hlt | hgt
  · exact (hQ'.areaForm_vsub_zero_pos hb0 hlt).ne'
  · rw [o.areaForm_swap]; exact neg_ne_zero.mpr (hQ'.areaForm_vsub_zero_pos hc0 hgt).ne'

private lemma not_three_mem_edgeSet_of_isStrictlyPosConvex {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hQ : Q.IsStrictlyPosConvex o) {e : Fin n} {a b c : Fin m}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : Q a ∈ C.edgeSet ℝ e) (hb : Q b ∈ C.edgeSet ℝ e) (hc : Q c ∈ C.edgeSet ℝ e) : False := by
  obtain ⟨sa, -, hsa⟩ := ha; obtain ⟨sb, -, hsb⟩ := hb; obtain ⟨sc, -, hsc⟩ := hc
  have hba : Q b -ᵥ Q a = (sb - sa) • C.edgeVec e := by
    rw [← hsb, ← hsa, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
      vadd_vsub_vadd_cancel_right, ← sub_smul, edgeVec_def]
  have hca : Q c -ᵥ Q a = (sc - sa) • C.edgeVec e := by
    rw [← hsc, ← hsa, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
      vadd_vsub_vadd_cancel_right, ← sub_smul, edgeVec_def]
  exact areaForm_vsub_ne_zero_of_distinct hQ hab hbc hac (by
    rw [hba, hca, map_smul, map_smul, LinearMap.smul_apply, o.areaForm_apply_self, smul_zero,
      smul_zero])

private lemma iterate_rotate_updateVertex_zero {P : Type*} {m : ℕ} [NeZero m]
    (Q : Polygon P m) (j : Fin m) (x : P) :
    Polygon.rotate^[j.val] (updateVertex Q j x) = updateVertex (Polygon.rotate^[j.val] Q) 0 x := by
  ext k; rw [iterate_rotate_apply_aux]
  have hiff : (finRotate m)^[j.val] k = j ↔ k = 0 := by
    constructor
    · intro h; have hv := congrArg Fin.val h; rw [val_iterate_finRotate_aux] at hv
      have hk := k.isLt; have hj := j.isLt
      by_cases hlt : k.val + j.val < m
      · rw [Nat.mod_eq_of_lt hlt] at hv; exact Fin.ext (by rw [Fin.val_zero]; omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact Fin.ext (by rw [Fin.val_zero]; omega)
    · rintro rfl
      exact Fin.ext (by rw [val_iterate_finRotate_aux, Fin.val_zero, zero_add,
        Nat.mod_eq_of_lt j.isLt])
  by_cases hk : k = 0
  · subst hk; rw [updateVertex_apply_self, hiff.mpr rfl, updateVertex_apply_self]
  · rw [updateVertex_apply_of_ne _ _ hk, updateVertex_apply_of_ne _ _ (mt hiff.mp hk),
      iterate_rotate_apply_aux]

omit [Fact (finrank ℝ E = 2)] in
private lemma hull_updateVertex_subset {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hsub : Q.hull ℝ ⊆ C.hull ℝ) (j : Fin m) {x : E} (hx : x ∈ C.hull ℝ) :
    (updateVertex Q j x).hull ℝ ⊆ C.hull ℝ := by
  rw [hull_def]; refine convexHull_min ?_ (C.convex_hull ℝ); rintro _ ⟨k, rfl⟩
  by_cases hk : k = j
  · subst hk; rwa [updateVertex_apply_self]
  · rw [updateVertex_apply_of_ne Q x hk]; exact hsub (Q.apply_mem_hull ℝ k)

private lemma isStrictlyPosConvex_updateVertex_on_edge {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hQ : Q.IsStrictlyPosConvex o)
    (hbd : Q.vertexSet ⊆ C.boundary ℝ) {i : Fin n} {j : Fin m}
    (hj : Q j ∈ C.edgeSet ℝ i) (hno_i : ∀ k : Fin m, k ≠ j → Q k ∉ C.edgeSet ℝ i)
    (huniq_open : ∀ (e : Fin n) (a b : Fin m),
      Q a ∈ openEdgeSet C e → Q b ∈ C.edgeSet ℝ e → b = a)
    {x : E} (hx : x ∈ C.edgeSet ℝ i) :
    (updateVertex Q j x).IsStrictlyPosConvex o := by
  have hm3 : 3 ≤ m := hQ.three_le; have hn3 : 3 ≤ n := hC.three_le
  have : NeZero m := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  let C' := Polygon.rotate^[i.val] C
  have hC' : C'.IsStrictlyPosConvex o := (isStrictlyPosConvex_iterate_rotate_iff_aux i.val C).mpr hC
  have hbd' : Q.vertexSet ⊆ C'.boundary ℝ := by rw [boundary_iterate_rotate_aux]; exact hbd
  have hr0 : (finRotate n)^[i.val] 0 = i := Fin.ext (by
    rw [val_iterate_finRotate_aux, Fin.val_zero, zero_add, Nat.mod_eq_of_lt i.isLt])
  have hedge0 : C'.edgeSet ℝ 0 = C.edgeSet ℝ i := by rw [edgeSet_iterate_rotate_aux, hr0]
  let Q₀ := Polygon.rotate^[j.val] Q
  have hQ₀ : Q₀.IsStrictlyPosConvex o := (isStrictlyPosConvex_iterate_rotate_iff_aux j.val Q).mpr hQ
  have hrot_comm : ∀ k : Fin m, (finRotate m)^[k.val] j = (finRotate m)^[j.val] k := fun k ↦
    Fin.ext (by rw [val_iterate_finRotate_aux, val_iterate_finRotate_aux, add_comm])
  have hQ₀_0 : Q₀ 0 = Q j := by rw [iterate_rotate_apply_aux, ← hrot_comm 0]; rfl
  have hQ₀_ne0 : ∀ k : Fin m, k ≠ 0 → Q₀ k ∉ C'.edgeSet ℝ 0 := fun k hk hmem ↦ by
    rw [iterate_rotate_apply_aux, hedge0] at hmem
    refine hno_i ((finRotate m)^[j.val] k) (fun heq ↦ hk ?_) hmem
    exact (finRotate m).injective.iterate j.val (by rw [heq, ← hrot_comm 0]; rfl)
  have hcoord0 : boundaryCoord C' (Q₀ 0) ∈ Icc (0 : ℝ) 1 := by
    have hmem_bd : Q₀ 0 ∈ C'.boundary ℝ := hQ₀_0 ▸ hbd' (Q.apply_mem_vertexSet j)
    simpa using (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC' (i := 0)
      (by simp; omega) hmem_bd).mp (hQ₀_0 ▸ hedge0 ▸ hj)
  have hcoord_gt1 : ∀ k : Fin m, k ≠ 0 → 1 < boundaryCoord C' (Q₀ k) := fun k hk ↦ by
    have hmem_bd : Q₀ k ∈ C'.boundary ℝ := by
      rw [iterate_rotate_apply_aux]; exact hbd' (Q.apply_mem_vertexSet _)
    have hIco := boundaryCoord_mem_Ico C' hmem_bd
    by_contra hle; push Not at hle
    exact hQ₀_ne0 k hk ((IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC' (i := 0)
      (by simp; omega) hmem_bd).mpr (by simpa using ⟨hIco.1, hle⟩))
  have hsm_Q₀ : StrictMono (fun k : Fin m ↦ boundaryCoord C' (Q₀ k)) := by
    have hsh := IsStrictlyPosConvex.strictMono_shifted_boundaryCoord_of_mem_boundary hC' hQ hbd' j
    have hweq : ∀ k : Fin m, (if boundaryCoord C' (Q j) ≤
        boundaryCoord C' (Q ((finRotate m)^[k.val] j))
        then boundaryCoord C' (Q ((finRotate m)^[k.val] j))
        else boundaryCoord C' (Q ((finRotate m)^[k.val] j)) + n) = boundaryCoord C' (Q₀ k) :=
      fun k ↦ by
        rw [hrot_comm k, ← iterate_rotate_apply_aux]
        by_cases hk : k = 0
        · subst hk; rw [hQ₀_0]; simp
        · exact ite_eq_left (by rw [← hQ₀_0]; linarith [hcoord0.2, hcoord_gt1 k hk])
    intro a b hab; have hlt := hsh hab; dsimp only at hlt; rwa [hweq a, hweq b] at hlt
  let Q₀' := updateVertex Q₀ 0 x
  have hx_bd' : x ∈ C'.boundary ℝ := mem_iUnion.mpr ⟨0, hedge0 ▸ hx⟩
  have hx_coord : boundaryCoord C' x ∈ Icc (0 : ℝ) 1 := by
    simpa using (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC' (i := 0)
      (by simp; omega) hx_bd').mp (hedge0 ▸ hx)
  have hQ₀'_bd : Q₀'.vertexSet ⊆ C'.boundary ℝ := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst hk; rwa [updateVertex_apply_self]
    · rw [updateVertex_apply_of_ne Q₀ x hk, iterate_rotate_apply_aux]
      exact hbd' (Q.apply_mem_vertexSet _)
  have hsm_Q₀' : StrictMono (fun k : Fin m ↦ boundaryCoord C' (Q₀' k)) := fun a b hab ↦ by
    dsimp only [Q₀']
    by_cases ha : a = 0
    · subst ha; have hb : b ≠ 0 := hab.ne'
      rw [updateVertex_apply_self, updateVertex_apply_of_ne Q₀ x hb]
      linarith [hx_coord.2, hcoord_gt1 b hb]
    · have hb : b ≠ 0 := fun h ↦ by subst h; exact (Fin.zero_le a).not_gt hab
      rw [updateVertex_apply_of_ne Q₀ x ha, updateVertex_apply_of_ne Q₀ x hb]; exact hsm_Q₀ hab
  have htwo_not : ∀ (e : Fin n) (u v : Fin m), u ≠ 0 → v ≠ 0 → u ≠ v →
      x ∈ C'.edgeSet ℝ e → Q₀ u ∈ C'.edgeSet ℝ e → Q₀ v ∈ C'.edgeSet ℝ e → False := by
    intro e u v hu hv huv hxe hue hve
    by_cases he0 : e = 0
    · exact hQ₀_ne0 u hu (he0 ▸ hue)
    · have hnot_open : ∀ w : Fin m, Q₀ w ∈ C'.edgeSet ℝ e → Q₀ w ∉ openEdgeSet C' e :=
        fun w _ hopen ↦ by
          have he_rot : Q ((finRotate m)^[j.val] w) ∈ openEdgeSet C ((finRotate n)^[i.val] e) := by
            rwa [← openEdgeSet_iterate_rotate_aux, ← iterate_rotate_apply_aux]
          have hmem_other : ∀ w' : Fin m, Q₀ w' ∈ C'.edgeSet ℝ e → w' = w := fun w' hw' ↦ by
            have h1 : Q ((finRotate m)^[j.val] w') ∈ C.edgeSet ℝ ((finRotate n)^[i.val] e) := by
              rwa [← edgeSet_iterate_rotate_aux, ← iterate_rotate_apply_aux]
            exact hQ₀.injective (by
              rw [iterate_rotate_apply_aux, iterate_rotate_apply_aux, huniq_open _ _ _ he_rot h1])
          exact huv ((hmem_other u hue).trans (hmem_other v hve).symm)
      have hu_end : Q₀ u = C' e ∨ Q₀ u = C' (finRotate n e) := by
        rw [edgeSet_eq_openEdgeSet_union] at hue
        exact hue.resolve_left (hnot_open u (by rwa [edgeSet_eq_openEdgeSet_union]))
      have hv_end : Q₀ v = C' e ∨ Q₀ v = C' (finRotate n e) := by
        rw [edgeSet_eq_openEdgeSet_union] at hve
        exact hve.resolve_left (hnot_open v (by rwa [edgeSet_eq_openEdgeSet_union]))
      have hne_uv : Q₀ u ≠ Q₀ v := fun h ↦ huv (hQ₀.injective h)
      have hx_end : x = C' e ∨ x = C' (finRotate n e) := by
        rcases hC'.isSimple.eq_vertex_of_mem_edgeSet (Ne.symm he0) (hedge0 ▸ hx) hxe with
          ⟨-, h⟩ | ⟨h0e, h⟩
        exacts [Or.inl h, Or.inr (h0e ▸ h)]
      have hx_mem_uv : x = Q₀ u ∨ x = Q₀ v := by
        rcases hu_end with hu1 | hu2 <;> rcases hv_end with hv1 | hv2
        · exact (hne_uv (hu1.trans hv1.symm)).elim
        · rcases hx_end with hx1 | hx2
          exacts [Or.inl (hx1.trans hu1.symm), Or.inr (hx2.trans hv2.symm)]
        · rcases hx_end with hx1 | hx2
          exacts [Or.inr (hx1.trans hv1.symm), Or.inl (hx2.trans hu2.symm)]
        · exact (hne_uv (hu2.trans hv2.symm)).elim
      rcases hx_mem_uv with hx1 | hx2
      · exact hQ₀_ne0 u hu (hx1 ▸ hedge0 ▸ hx)
      · exact hQ₀_ne0 v hv (hx2 ▸ hedge0 ▸ hx)
  have hQ₀'_conv : Q₀'.IsStrictlyPosConvex o :=
    isStrictlyPosConvex_of_strictMono_boundaryCoord hC' hm3 hQ₀'_bd hsm_Q₀'
      fun e a b c hab hbc hac ⟨ha, hb, hc⟩ ↦ by
        by_cases ha0 : a = 0
        · subst ha0; rw [updateVertex_apply_self] at ha
          rw [updateVertex_apply_of_ne Q₀ x hab.symm] at hb
          rw [updateVertex_apply_of_ne Q₀ x hac.symm] at hc
          exact htwo_not e b c hab.symm hac.symm hbc ha hb hc
        · by_cases hb0 : b = 0
          · subst hb0; rw [updateVertex_apply_self] at hb
            rw [updateVertex_apply_of_ne Q₀ x ha0] at ha
            rw [updateVertex_apply_of_ne Q₀ x hbc.symm] at hc
            exact htwo_not e a c ha0 hbc.symm hac hb ha hc
          · by_cases hc0 : c = 0
            · subst hc0; rw [updateVertex_apply_self] at hc
              rw [updateVertex_apply_of_ne Q₀ x ha0] at ha
              rw [updateVertex_apply_of_ne Q₀ x hb0] at hb
              exact htwo_not e a b ha0 hb0 hab hc ha hb
            · rw [updateVertex_apply_of_ne Q₀ x ha0] at ha
              rw [updateVertex_apply_of_ne Q₀ x hb0] at hb
              rw [updateVertex_apply_of_ne Q₀ x hc0] at hc
              exact not_three_mem_edgeSet_of_isStrictlyPosConvex hQ₀ hab hbc hac ha hb hc
  rw [← isStrictlyPosConvex_iterate_rotate_iff_aux j.val, iterate_rotate_updateVertex_zero]
  exact hQ₀'_conv

/-- Sliding a vertex `Q j ∈ openEdgeSet C i` of an irredundant inscribed polygon `Q` to any point
`x ∈ C.edgeSet ℝ i` preserves `IsInscribedIn o · C`. -/
theorem isInscribedIn_updateVertex_of_irredundant {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hQ : IsInscribedIn o Q C)
    (hirr : ∀ j' : Fin m, ¬∀ k : Fin n, ∃ r : Fin m, r ≠ j' ∧ Q r ∈ C.edgeSet ℝ k)
    {i : Fin n} {j : Fin m} (hj : Q j ∈ openEdgeSet C i) {x : E} (hx : x ∈ C.edgeSet ℝ i) :
    IsInscribedIn o (updateVertex Q j x) C := by
  have hbd : Q.vertexSet ⊆ C.boundary ℝ := by
    rintro _ ⟨j', rfl⟩; by_contra hnot; exact hirr j' fun k ↦ by
      obtain ⟨r, hr⟩ := hQ.side_contains_vertex k
      exact ⟨r, fun h ↦ hnot (mem_iUnion.mpr ⟨k, h ▸ hr⟩), hr⟩
  have huniq : ∀ (e : Fin n) (a b : Fin m),
      Q a ∈ openEdgeSet C e → Q b ∈ C.edgeSet ℝ e → b = a := fun e a b ha hb ↦ by
    by_contra hne; refine hirr a fun k ↦ ?_
    by_cases hke : k = e
    · exact ⟨b, hne, hke ▸ hb⟩
    · obtain ⟨r, hr⟩ := hQ.side_contains_vertex k
      exact ⟨r, fun h ↦ hke
        (IsStrictlyPosConvex.eq_of_mem_openEdgeSet_of_mem_edgeSet hC ha (h ▸ hr)).symm, hr⟩
  refine ⟨isStrictlyPosConvex_updateVertex_on_edge hC hQ.isStrictlyPosConvex hbd
      (openEdgeSet_subset_edgeSet C i hj) (fun k hk hmem ↦ hk (huniq i j k hj hmem)) huniq hx,
    hull_updateVertex_subset hQ.hull_subset j (C.edgeSet_subset_hull ℝ i hx), fun k ↦ ?_⟩
  by_cases hki : k = i
  · exact ⟨j, by rw [updateVertex_apply_self, hki]; exact hx⟩
  · obtain ⟨r, hr⟩ := hQ.side_contains_vertex k
    have hrj : r ≠ j := fun h ↦
      hki (IsStrictlyPosConvex.eq_of_mem_openEdgeSet_of_mem_edgeSet hC hj (h ▸ hr)).symm
    exact ⟨r, by rw [updateVertex_apply_of_ne Q x hrj]; exact hr⟩

private lemma isMinAreaInscribed_updateVertex_of_parallel {n m : ℕ} {C : Polygon E n}
    {P : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hP : IsMinAreaInscribed o C P) {i : Fin n} {j : Fin m}
    (hprev : P ((finRotate m).symm j) = C ((finRotate n).symm i))
    (hnext : P (finRotate m j) = C (finRotate n (finRotate n i)))
    (hj : P j ∈ C.edgeSet ℝ i)
    (hpar : o.areaForm (C (finRotate n (finRotate n i)) -ᵥ C ((finRotate n).symm i))
      (C.edgeVec i) = 0)
    {x : E} (hx : x ∈ C.edgeSet ℝ i) :
    IsMinAreaInscribed o C (updateVertex P j x) := by
  have hm3 : 3 ≤ m := hP.isInscribedIn.three_le
  have : NeZero m := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  have hbd : P.vertexSet ⊆ C.boundary ℝ := hP.vertexSet_subset_boundary hC hn
  have hno_i : ∀ k : Fin m, k ≠ j → P k ∉ C.edgeSet ℝ i := by
    let C' := Polygon.rotate^[i.val] C
    have hC' : C'.IsStrictlyPosConvex o :=
      (isStrictlyPosConvex_iterate_rotate_iff_aux i.val C).mpr hC
    have hbd' : P.vertexSet ⊆ C'.boundary ℝ := by rw [boundary_iterate_rotate_aux]; exact hbd
    have hr0 : (finRotate n)^[i.val] 0 = i := Fin.ext (by
      rw [val_iterate_finRotate_aux, Fin.val_zero, zero_add, Nat.mod_eq_of_lt i.isLt])
    have hr2 : (finRotate n)^[i.val] ⟨2, by omega⟩ = finRotate n (finRotate n i) := Fin.ext (by
      rw [val_iterate_finRotate_aux, finRotate_val_eq_aux, finRotate_val_eq_aux, Nat.mod_add_mod]
      exact congrArg (· % n) (show 2 + i.val = (i.val + 1) + 1 by omega))
    have hr_last : (finRotate n)^[i.val] ⟨n - 1, by omega⟩ = (finRotate n).symm i :=
      (finRotate n).eq_symm_apply.mpr (Fin.ext (by
        rw [finRotate_val_eq_aux, val_iterate_finRotate_aux, Nat.mod_add_mod,
          show n - 1 + i.val + 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]))
    have hedge0 : C'.edgeSet ℝ 0 = C.edgeSet ℝ i := by rw [edgeSet_iterate_rotate_aux, hr0]
    have hcoord0 : boundaryCoord C' (P j) ∈ Icc (0 : ℝ) 1 := by
      simpa using (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC' (i := 0)
        (by simp; omega) (hbd' (P.apply_mem_vertexSet j))).mp (hedge0 ▸ hj)
    have hcoord_next : boundaryCoord C' (P (finRotate m j)) = 2 := by
      rw [hnext, ← hr2, ← iterate_rotate_apply_aux, IsStrictlyPosConvex.boundaryCoord_apply hC']
      norm_num
    have hcoord_prev : boundaryCoord C' (P ((finRotate m).symm j)) = (n : ℝ) - 1 := by
      rw [hprev, ← hr_last, ← iterate_rotate_apply_aux,
        IsStrictlyPosConvex.boundaryCoord_apply hC']
      simp [Nat.cast_sub (by omega : 1 ≤ n)]
    have hsh := IsStrictlyPosConvex.strictMono_shifted_boundaryCoord_of_mem_boundary hC'
      hP.isInscribedIn.isStrictlyPosConvex hbd' j
    have hrot_last : (finRotate m)^[m - 1] j = (finRotate m).symm j :=
      (finRotate m).eq_symm_apply.mpr (Fin.ext (by
        rw [finRotate_val_eq_aux, val_iterate_finRotate_aux, Nat.mod_add_mod,
          show j.val + (m - 1) + 1 = j.val + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]))
    intro k hkj hmem
    let l : Fin m := ⟨(k.val + (m - j.val)) % m, Nat.mod_lt _ (NeZero.pos m)⟩
    have hl_rot : (finRotate m)^[l.val] j = k := Fin.ext (by
      rw [val_iterate_finRotate_aux]; dsimp [l]
      rw [Nat.add_mod_mod, show j.val + (k.val + (m - j.val)) = k.val + m by have := j.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])
    have hl_ne0 : l ≠ 0 := fun h0 ↦ hkj (by rw [← hl_rot, h0]; rfl)
    have hlo := hsh.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt
      (Nat.pos_of_ne_zero fun h ↦ hl_ne0 (Fin.ext h))) : (⟨1, by omega⟩ : Fin m) ≤ l)
    have hhi := hsh.monotone
      (Fin.le_def.mpr (by change l.val ≤ m - 1; have := l.isLt; omega) : l ≤ ⟨m - 1, by omega⟩)
    dsimp only at hlo hhi
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Function.iterate_one, hcoord_next, hl_rot,
      ite_eq_left (by linarith [hcoord0.2] : boundaryCoord C' (P j) ≤ 2)] at hlo
    rw [hrot_last, hcoord_prev, hl_rot,
      ite_eq_left (by linarith [hcoord0.2] : boundaryCoord C' (P j) ≤ (n : ℝ) - 1)] at hhi
    have hk_coord : boundaryCoord C' (P k) ∈ Icc (0 : ℝ) 1 := by
      simpa using (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC' (i := 0)
        (by simp; omega) (hbd' (P.apply_mem_vertexSet k))).mp (hedge0 ▸ hmem)
    by_cases hle : boundaryCoord C' (P j) ≤ boundaryCoord C' (P k)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim] at hlo; linarith [hk_coord.2]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim] at hhi; linarith [hk_coord.1]
  have hconv : (updateVertex P j x).IsStrictlyPosConvex o :=
    isStrictlyPosConvex_updateVertex_on_edge hC hP.isInscribedIn.isStrictlyPosConvex hbd hj hno_i
      (fun _ _ _ ha hb ↦ hP.unique_on_side_of_mem_openEdgeSet hC hn ha hb) hx
  have hside : ∀ k : Fin n, ∃ r : Fin m, updateVertex P j x r ∈ C.edgeSet ℝ k := fun k ↦ by
    by_cases hki : k = i
    · exact ⟨j, by rw [updateVertex_apply_self, hki]; exact hx⟩
    · by_cases hkprev : k = (finRotate n).symm i
      · exact ⟨(finRotate m).symm j, by
          rw [updateVertex_apply_of_ne P x (finRotate_symm_ne_self_of_two_le (by omega) j),
            hprev, hkprev]
          exact C.apply_mem_edgeSet_self ℝ _⟩
      · by_cases hknext : k = finRotate n i
        · exact ⟨finRotate m j, by
            rw [updateVertex_apply_of_ne P x (finRotate_ne_self_of_two_le (by omega) j),
              hnext, hknext]
            exact C.apply_finRotate_mem_edgeSet ℝ _⟩
        · obtain ⟨r, hr⟩ := hP.isInscribedIn.side_contains_vertex k
          have hrj : r ≠ j := fun h ↦ by
            subst h
            rcases hC.isSimple.eq_vertex_of_mem_edgeSet (Ne.symm hki) hj hr with
              ⟨heq, _⟩ | ⟨heq, _⟩
            exacts [hknext heq, hkprev ((finRotate n).eq_symm_apply.mpr heq.symm)]
          exact ⟨r, by rw [updateVertex_apply_of_ne P x hrj]; exact hr⟩
  have harea : (updateVertex P j x).signedArea o = P.signedArea o := by
    have hdiff := signedArea_updateVertex_sub o P j x
    obtain ⟨sx, -, hsx⟩ := hx; obtain ⟨sj, -, hsj⟩ := hj
    have hv : x -ᵥ P j = (sx - sj) • C.edgeVec i := by
      rw [← hsx, ← hsj, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
        vadd_vsub_vadd_cancel_right, ← sub_smul, edgeVec_def]
    rw [hv, hnext, hprev, map_smul, LinearMap.smul_apply, smul_eq_mul, o.areaForm_swap, hpar]
      at hdiff
    linarith
  exact isMinAreaInscribed_iff.mpr
    ⟨⟨hconv, hull_updateVertex_subset hP.isInscribedIn.hull_subset j (C.edgeSet_subset_hull ℝ i hx),
      hside⟩, harea.trans (isMinAreaInscribed_iff.mp hP).2⟩

private lemma isMinAreaInscribed_updateSet_parallel {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinAreaInscribed o C Q) (S : Finset (Fin m))
    (hnc : ∀ j ∈ S, finRotate m j ∉ S) (edgeOf : Fin m → Fin n) (q' : Fin m → E)
    (hprev : ∀ j ∈ S, Q ((finRotate m).symm j) = C ((finRotate n).symm (edgeOf j)))
    (hnext : ∀ j ∈ S, Q (finRotate m j) = C (finRotate n (finRotate n (edgeOf j))))
    (hmem : ∀ j ∈ S, Q j ∈ C.edgeSet ℝ (edgeOf j))
    (hpar : ∀ j ∈ S, o.areaForm
      (C (finRotate n (finRotate n (edgeOf j))) -ᵥ C ((finRotate n).symm (edgeOf j)))
      (C.edgeVec (edgeOf j)) = 0)
    (hq' : ∀ j ∈ S, q' j ∈ C.edgeSet ℝ (edgeOf j)) :
    IsMinAreaInscribed o C ⟨fun j ↦ by classical exact if j ∈ S then q' j else Q j⟩ := by
  classical
  induction S using Finset.induction with
  | empty => simpa using hQ
  | @insert j S' hjS' ih =>
    have hsub : S' ⊆ insert j S' := Finset.subset_insert j S'
    have hP := ih (fun k hk hrot ↦ hnc k (hsub hk) (hsub hrot))
      (fun k hk ↦ hprev k (hsub hk)) (fun k hk ↦ hnext k (hsub hk))
      (fun k hk ↦ hmem k (hsub hk)) (fun k hk ↦ hpar k (hsub hk)) (fun k hk ↦ hq' k (hsub hk))
    let P : Polygon E m := ⟨fun k ↦ if k ∈ S' then q' k else Q k⟩
    have hj_mem : j ∈ insert j S' := Finset.mem_insert_self j S'
    have hprev_not : (finRotate m).symm j ∉ S' := fun h ↦
      hnc ((finRotate m).symm j) (hsub h) (by rwa [(finRotate m).apply_symm_apply])
    have hnext_not : finRotate m j ∉ S' := fun h ↦ hnc j hj_mem (hsub h)
    have hstep := isMinAreaInscribed_updateVertex_of_parallel hC hn hP (i := edgeOf j) (j := j)
      (by change (if (finRotate m).symm j ∈ S' then q' _ else Q _) = _
          rw [ite_eq_right_iff.mpr fun h ↦ (hprev_not h).elim]; exact hprev j hj_mem)
      (by change (if finRotate m j ∈ S' then q' _ else Q _) = _
          rw [ite_eq_right_iff.mpr fun h ↦ (hnext_not h).elim]; exact hnext j hj_mem)
      (by change (if j ∈ S' then q' j else Q j) ∈ _
          rw [ite_eq_right_iff.mpr fun h ↦ (hjS' h).elim]; exact hmem j hj_mem)
      (hpar j hj_mem) (hq' j hj_mem)
    have heq : updateVertex P j (q' j) =
        ⟨fun k ↦ if k ∈ insert j S' then q' k else Q k⟩ := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [P]
      · simp [P, hkj]
    rwa [heq] at hstep

end BoundarySliding

/-! ### Section 3: Theorem 1 and Remark 1 (Geometric Characterization of Area Minimizers) -/

section Theorem1AndRemark1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

private lemma isMinAreaInscribed_irredundant {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinAreaInscribed o C Q) :
    ∀ j' : Fin m, ¬∀ k : Fin n, ∃ r : Fin m, r ≠ j' ∧ Q r ∈ C.edgeSet ℝ k := fun j' hj' ↦ by
  obtain ⟨_, _, hQ', ha, -⟩ :=
    hQ.isInscribedIn.exists_lt_area_and_lt_perimeter_of_redundant hC hn j' hj'
  linarith [minInscribedArea_le hQ', (isMinAreaInscribed_iff.mp hQ).2]

private lemma isInscribedIn_updateVertex_of_isMinAreaInscribed {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinAreaInscribed o C Q) {i : Fin n} {j : Fin m} (hj : Q j ∈ openEdgeSet C i)
    {x : E} (hx : x ∈ C.edgeSet ℝ i) : IsInscribedIn o (updateVertex Q j x) C :=
  isInscribedIn_updateVertex_of_irredundant hC hQ.isInscribedIn
    (isMinAreaInscribed_irredundant hC hn hQ) hj hx

private lemma areaForm_chord_edgeVec_eq_zero_of_minArea {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinAreaInscribed o C Q) {i : Fin n} {j : Fin m} (hj : Q j ∈ openEdgeSet C i) :
    o.areaForm (Q (finRotate m j) -ᵥ Q ((finRotate m).symm j)) (C.edgeVec i) = 0 := by
  obtain ⟨s, hs, hsq⟩ := (mem_openEdgeSet_iff_mem_edgePath C i).mp hj
  have hle : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ (t - s) * o.areaForm (C.edgeVec i)
        (Q (finRotate m j) -ᵥ Q ((finRotate m).symm j)) := fun t ht ↦ by
    have hins := isInscribedIn_updateVertex_of_isMinAreaInscribed hC hn hQ hj
      (C.edgePath_mem_edgeSet i ht)
    have hdiff := signedArea_updateVertex_sub o Q j (C.edgePath ℝ i t)
    have hv : C.edgePath ℝ i t -ᵥ Q j = (t - s) • C.edgeVec i := by
      rw [← hsq, edgePath, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
        vadd_vsub_vadd_cancel_right, ← sub_smul, edgeVec_def]
    rw [hv, map_smul, LinearMap.smul_apply, smul_eq_mul] at hdiff
    linarith [minInscribedArea_le hins, (isMinAreaInscribed_iff.mp hQ).2]
  have h0 := hle 0 ⟨le_rfl, zero_le_one⟩; have h1 := hle 1 ⟨zero_le_one, le_rfl⟩
  have hzero : o.areaForm (C.edgeVec i)
      (Q (finRotate m j) -ᵥ Q ((finRotate m).symm j)) = 0 := by nlinarith [hs.1, hs.2]
  rw [o.areaForm_swap, hzero, neg_zero]

/-- **Theorem 1 (i)** (``): a minimum-area convex polygon `Q` inscribed in a
strictly positively convex `n`-gon `C` (`5 ≤ n`) has no two consecutive vertices that are relative
interior points of sides of `C`. -/
theorem IsMinAreaInscribed.no_two_consec_openEdgeSet {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinAreaInscribed o C Q) :
    ∀ j : Fin m, ∀ i₁ i₂ : Fin n,
      ¬(Q j ∈ openEdgeSet C i₁ ∧ Q (finRotate m j) ∈ openEdgeSet C i₂) := by
  intro j i₁ i₂ ⟨hj₁, hj₂⟩
  have hadj := hQ.isInscribedIn.adjacent_edges_of_unique_mem_openEdgeSet hC hn
    (hQ.vertexSet_subset_boundary hC hn) hj₁
    (fun _ hj' ↦ hQ.unique_on_side_of_mem_openEdgeSet hC hn hj₁ hj')
  have hi₂_eq : i₂ = finRotate n i₁ :=
    IsStrictlyPosConvex.eq_of_mem_openEdgeSet_of_mem_edgeSet hC hj₂ hadj.2
  subst hi₂_eq
  have hpar₁ := areaForm_chord_edgeVec_eq_zero_of_minArea hC hn hQ hj₁
  have hpar₂ := areaForm_chord_edgeVec_eq_zero_of_minArea hC hn hQ hj₂
  have hm3 : 3 ≤ m := hQ.isInscribedIn.three_le
  obtain ⟨s, hs, hsq⟩ := (mem_openEdgeSet_iff_mem_edgePath C i₁).mp hj₁
  let s' : ℝ := s / 2; let x : E := C.edgePath ℝ i₁ s'
  have hs' : s' ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hs.1, by dsimp [s']; linarith [hs.2]⟩
  have hx_open : x ∈ openEdgeSet C i₁ := (mem_openEdgeSet_iff_mem_edgePath C i₁).mpr ⟨s', hs', rfl⟩
  let Q' := updateVertex Q j x
  have hQ'_ins : IsInscribedIn o Q' C :=
    isInscribedIn_updateVertex_of_isMinAreaInscribed hC hn hQ hj₁
      (openEdgeSet_subset_edgeSet C i₁ hx_open)
  have hv : x -ᵥ Q j = (s' - s) • C.edgeVec i₁ := by
    rw [← hsq]; dsimp only [x]
    rw [edgePath, AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_vadd_cancel_right,
      ← sub_smul, edgeVec_def]
  have hQ'_area : Q'.signedArea o = Q.signedArea o := by
    have hdiff := signedArea_updateVertex_sub o Q j x
    rw [hv, map_smul, LinearMap.smul_apply, smul_eq_mul, o.areaForm_swap, hpar₁] at hdiff; linarith
  have hQ'_min : IsMinAreaInscribed o C Q' :=
    isMinAreaInscribed_iff.mpr ⟨hQ'_ins, hQ'_area.trans (isMinAreaInscribed_iff.mp hQ).2⟩
  have hQ'_j1 : Q' (finRotate m j) ∈ openEdgeSet C (finRotate n i₁) := by
    rwa [updateVertex_apply_of_ne Q x (finRotate_ne_self_of_two_le (by omega) j)]
  have hpar₂' := areaForm_chord_edgeVec_eq_zero_of_minArea hC hn hQ'_min hQ'_j1
  have hne_rot2 : finRotate m (finRotate m j) ≠ j := by
    have : NeZero m := ⟨by omega⟩
    simpa only [finRotate_apply] using TauCeti.add_one_add_one_ne_self hm3 j
  rw [(finRotate m).symm_apply_apply j, updateVertex_apply_self,
    updateVertex_apply_of_ne Q x hne_rot2] at hpar₂'
  rw [(finRotate m).symm_apply_apply j] at hpar₂
  have hvsub : (Q (finRotate m (finRotate m j)) -ᵥ Q j) -
      (Q (finRotate m (finRotate m j)) -ᵥ x) = x -ᵥ Q j := by
    change (Q _ - Q j) - (Q _ - x) = x - Q j; abel
  have hdiff0 : o.areaForm (x -ᵥ Q j) (C.edgeVec (finRotate n i₁)) = 0 := by
    rw [← hvsub, map_sub, LinearMap.sub_apply, hpar₂, hpar₂', sub_self]
  rw [hv, map_smul, LinearMap.smul_apply, smul_eq_mul] at hdiff0
  exact absurd (mul_eq_zero.mp hdiff0)
    (by push Not; exact ⟨by dsimp [s']; linarith [hs.1], (hC.areaForm_edgeVec_pos i₁).ne'⟩)

/-- **Theorem 1 (ii)** (``): if a vertex `Q j` of a minimum-area inscribed polygon
`Q` (`5 ≤ n`) lies in the relative interior `openEdgeSet C i` of edge `i`, then its adjacent
vertices are `C ((finRotate n).symm i)` and `C (finRotate n (finRotate n i))`, and the chord
connecting them is parallel to `C.edgeVec i`. -/
theorem IsMinAreaInscribed.adjacent_and_parallel_of_mem_openEdgeSet {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinAreaInscribed o C Q) {i : Fin n} {j : Fin m} (hj : Q j ∈ openEdgeSet C i) :
    Q ((finRotate m).symm j) = C ((finRotate n).symm i) ∧
      Q (finRotate m j) = C (finRotate n (finRotate n i)) ∧
      o.areaForm (C (finRotate n (finRotate n i)) -ᵥ C ((finRotate n).symm i))
        (C.edgeVec i) = 0 := by
  have hm3 : 3 ≤ m := hQ.isInscribedIn.three_le
  have huniq : ∀ j' : Fin m, Q j' ∈ C.edgeSet ℝ i → j' = j :=
    fun _ hj' ↦ hQ.unique_on_side_of_mem_openEdgeSet hC hn hj hj'
  have hadj := hQ.isInscribedIn.adjacent_edges_of_unique_mem_openEdgeSet hC hn
    (hQ.vertexSet_subset_boundary hC hn) hj huniq
  have hno_consec := hQ.no_two_consec_openEdgeSet hC hn
  have hprev : Q ((finRotate m).symm j) = C ((finRotate n).symm i) := by
    have hmem := hadj.1; rw [edgeSet_eq_openEdgeSet_union] at hmem
    rcases hmem with hopen | (heq | heq)
    · exact (hno_consec ((finRotate m).symm j) ((finRotate n).symm i) i
        ⟨hopen, by rwa [(finRotate m).apply_symm_apply]⟩).elim
    · exact heq
    · rw [(finRotate n).apply_symm_apply] at heq
      exact (finRotate_symm_ne_self_of_two_le (by omega) j
        (huniq ((finRotate m).symm j) (heq ▸ C.apply_mem_edgeSet_self ℝ i))).elim
  have hnext : Q (finRotate m j) = C (finRotate n (finRotate n i)) := by
    have hmem := hadj.2; rw [edgeSet_eq_openEdgeSet_union] at hmem
    rcases hmem with hopen | (heq | heq)
    · exact (hno_consec j i (finRotate n i) ⟨hj, hopen⟩).elim
    · exact (finRotate_ne_self_of_two_le (by omega) j
        (huniq (finRotate m j) (heq ▸ C.apply_finRotate_mem_edgeSet ℝ i))).elim
    · exact heq
  have hpar := areaForm_chord_edgeVec_eq_zero_of_minArea hC hn hQ hj
  rw [hprev, hnext] at hpar; exact ⟨hprev, hnext, hpar⟩

/-- **Independent endpoint-snapping refinement of Theorem 1 (iii)**: given a minimum-area inscribed
polygon `Q` (`5 ≤ n`) and an arbitrary boolean choice `chooseRight : Fin m → Bool`, snapping every
interior vertex `Q j ∈ openEdgeSet C i` independently to `C (finRotate n i)` (if `chooseRight j`)
or `C i` (otherwise) yields a vertex-only minimum-area inscribed polygon `Q₀`. -/
theorem IsMinAreaInscribed.exists_vertexOnly_minArea_snap_choose {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinAreaInscribed o C Q) (chooseRight : Fin m → Bool) :
    ∃ Q₀ : Polygon E m, IsMinAreaInscribed o C Q₀ ∧ Q₀.vertexSet ⊆ C.vertexSet ∧
      (∀ j : Fin m, Q j ∈ C.vertexSet ↔ Q j = Q₀ j) ∧
      (∀ j : Fin m, ∀ i : Fin n, Q j ∈ openEdgeSet C i →
        Q₀ j = if chooseRight j then C (finRotate n i) else C i) := by
  classical
  have hbd := hQ.vertexSet_subset_boundary hC hn
  have hex_edge : ∀ j : Fin m, Q j ∉ C.vertexSet → ∃ i : Fin n, Q j ∈ openEdgeSet C i :=
    fun j hjv ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hbd (Q.apply_mem_vertexSet j))
      rw [edgeSet_eq_openEdgeSet_union] at hi; rcases hi with hopen | (heq | heq)
      exacts [⟨i, hopen⟩, (hjv (heq ▸ C.apply_mem_vertexSet i)).elim,
        (hjv (heq ▸ C.apply_mem_vertexSet (finRotate n i))).elim]
  let S : Finset (Fin m) := Finset.univ.filter (fun j ↦ Q j ∉ C.vertexSet)
  let edgeOf : Fin m → Fin n := fun j ↦
    if h : Q j ∉ C.vertexSet then (hex_edge j h).choose else ⟨0, by omega⟩
  have hedge_spec : ∀ j ∈ S, Q j ∈ openEdgeSet C (edgeOf j) := fun j hj ↦ by
    have hnv : Q j ∉ C.vertexSet := (Finset.mem_filter.mp hj).2
    dsimp only [edgeOf]; rw [dite_eq_left hnv]; exact (hex_edge j hnv).choose_spec
  let q' : Fin m → E := fun j ↦
    if chooseRight j then C (finRotate n (edgeOf j)) else C (edgeOf j)
  let Q₀ : Polygon E m := ⟨fun j ↦ if j ∈ S then q' j else Q j⟩
  have hQ₀_min : IsMinAreaInscribed o C Q₀ :=
    isMinAreaInscribed_updateSet_parallel hC hn hQ S
      (fun j hj hrot ↦ hQ.no_two_consec_openEdgeSet hC hn j (edgeOf j) (edgeOf (finRotate m j))
        ⟨hedge_spec j hj, hedge_spec (finRotate m j) hrot⟩)
      edgeOf q'
      (fun j hj ↦ (hQ.adjacent_and_parallel_of_mem_openEdgeSet hC hn (hedge_spec j hj)).1)
      (fun j hj ↦ (hQ.adjacent_and_parallel_of_mem_openEdgeSet hC hn (hedge_spec j hj)).2.1)
      (fun j hj ↦ openEdgeSet_subset_edgeSet C _ (hedge_spec j hj))
      (fun j hj ↦ (hQ.adjacent_and_parallel_of_mem_openEdgeSet hC hn (hedge_spec j hj)).2.2)
      (fun j _ ↦ by
        dsimp only [q']; split_ifs
        exacts [C.apply_finRotate_mem_edgeSet ℝ _, C.apply_mem_edgeSet_self ℝ _])
  have hQ₀_sub : Q₀.vertexSet ⊆ C.vertexSet := by
    rintro _ ⟨j, rfl⟩; change (if j ∈ S then q' j else Q j) ∈ C.vertexSet
    split_ifs with hj
    · dsimp only [q']; split_ifs <;> exact C.apply_mem_vertexSet _
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; exact hj
  refine ⟨Q₀, hQ₀_min, hQ₀_sub, fun j ↦ ?_, fun j i hji ↦ ?_⟩
  · refine ⟨fun hjv ↦ ?_, fun heq ↦ heq ▸ hQ₀_sub (Q₀.apply_mem_vertexSet j)⟩
    have hnot : j ∉ S := fun h ↦ (Finset.mem_filter.mp h).2 hjv
    change Q j = if j ∈ S then q' j else Q j; rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  · have hjS : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC hji⟩
    have hei : edgeOf j = i := IsStrictlyPosConvex.eq_of_mem_openEdgeSet_of_mem_edgeSet hC
      (hedge_spec j hjS) (openEdgeSet_subset_edgeSet C i hji)
    change (if j ∈ S then q' j else Q j) = _
    rw [ite_eq_left_iff.mpr fun h ↦ (h hjS).elim]; dsimp only [q']; rw [hei]

/-- **Theorem 1 (iii)** (``): for every minimum-area inscribed polygon `Q`
(`5 ≤ n`), there exists a vertex-only minimum-area inscribed polygon `Q₀` with the same vertex
count such that `Q j ∈ C.vertexSet ↔ Q j = Q₀ j` and every interior vertex `Q j ∈ openEdgeSet C i`
snaps to `C i` or `C (finRotate n i)`. -/
theorem IsMinAreaInscribed.exists_vertexOnly_minArea_snap {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinAreaInscribed o C Q) :
    ∃ Q₀ : Polygon E m, IsMinAreaInscribed o C Q₀ ∧ Q₀.vertexSet ⊆ C.vertexSet ∧
      (∀ j : Fin m, Q j ∈ C.vertexSet ↔ Q j = Q₀ j) ∧
      (∀ j : Fin m, ∀ i : Fin n, Q j ∈ openEdgeSet C i →
        Q₀ j = C i ∨ Q₀ j = C (finRotate n i)) := by
  obtain ⟨Q₀, hmin, hsub, hiff, hsnap⟩ :=
    hQ.exists_vertexOnly_minArea_snap_choose hC hn (fun _ ↦ false)
  exact ⟨Q₀, hmin, hsub, hiff, fun j i hji ↦ Or.inl (by simpa using hsnap j i hji)⟩

/-- **Remark 1** (``): starting from a vertex-only minimum-area inscribed polygon
`Q` (`5 ≤ n`), simultaneously replacing a set `S` of non-consecutive vertices `Q j ∈ {C i_j,
C (i_j + 1)}` whose neighbors are `C (i_j - 1)` and `C (i_j + 2)` with `C (i_j - 1) C (i_j + 2)`
parallel to `C i_j C (i_j + 1)` by arbitrary points `q' j ∈ C.edgeSet ℝ i_j` produces another
minimum-area inscribed polygon. -/
theorem IsMinAreaInscribed.modify_parallel_sides {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinAreaInscribed o C Q)
    (S : Finset (Fin m)) (hnc : ∀ j ∈ S, finRotate m j ∉ S) (edgeOf : Fin m → Fin n)
    (q' : Fin m → E)
    (hprev : ∀ j ∈ S, Q ((finRotate m).symm j) = C ((finRotate n).symm (edgeOf j)))
    (hnext : ∀ j ∈ S, Q (finRotate m j) = C (finRotate n (finRotate n (edgeOf j))))
    (hvert : ∀ j ∈ S, Q j = C (edgeOf j) ∨ Q j = C (finRotate n (edgeOf j)))
    (hpar : ∀ j ∈ S, o.areaForm
      (C (finRotate n (finRotate n (edgeOf j))) -ᵥ C ((finRotate n).symm (edgeOf j)))
      (C.edgeVec (edgeOf j)) = 0)
    (hq' : ∀ j ∈ S, q' j ∈ C.edgeSet ℝ (edgeOf j)) :
    IsMinAreaInscribed o C ⟨fun j ↦ by classical exact if j ∈ S then q' j else Q j⟩ :=
  isMinAreaInscribed_updateSet_parallel hC hn hQ S hnc edgeOf q' hprev hnext
    (fun j hj ↦ (hvert j hj).elim (fun h ↦ h ▸ C.apply_mem_edgeSet_self ℝ _)
      (fun h ↦ h ▸ C.apply_finRotate_mem_edgeSet ℝ _))
    hpar hq'

end Theorem1AndRemark1

end Papers.arxiv_2101_03061
