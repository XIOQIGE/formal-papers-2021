module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.Inscribed

import PaperLib.Geometry.Polygon.Convex.FanDissection

/-!
# Boundary Ordering, Vertex-Only Subpolygons, and Low-Vertex Degeneracy

Boundary coordinate monotonicity, cyclic vertex ordering, order-preserving subpolygons,
dropped-corner area decomposition, and the `n ≤ 4` zero-infimum degeneracy for inscribed
convex polygons in `Papers.arxiv_2101_03061`.

## Main declarations

* `boundaryCoord`, `boundaryCoord_mem_Ico`, `boundaryParam_boundaryCoord`,
  `IsStrictlyPosConvex.boundaryCoord_boundaryParam`,
  `IsStrictlyPosConvex.boundaryCoord_edgePath`,
  `IsStrictlyPosConvex.boundaryCoord_apply`,
  `IsStrictlyPosConvex.mem_openEdgeSet_iff_boundaryCoord`,
  `IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt`.
* `IsStrictlyPosConvex.areaForm_boundaryParam_sub_nonneg`,
  `IsStrictlyPosConvex.exists_strictMono_boundaryCoord_rotate`,
  `IsStrictlyPosConvex.strictMono_shifted_boundaryCoord_of_mem_boundary`,
  `IsInscribedIn.adjacent_edges_of_unique_mem_openEdgeSet`.
* `subpolygon`, `hull_subpolygon_subset`, `IsStrictlyPosConvex.subpolygon_isStrictlyPosConvex`,
  `IsStrictlyPosConvex.isInscribedIn_subpolygon_iff`,
  `IsStrictlyPosConvex.exists_rotate_eq_subpolygon_of_vertexSet_subset`,
  `signedArea_subpolygon_add_sum_dropped`.
* `isStrictlyPosConvex_three_iff_signedArea_pos`,
  `IsStrictlyPosConvex.minInscribedArea_eq_zero_of_le_four`.

## Source correspondence

* `arxiv_re_revised.tex` (``, lines 115–126,
  and ``, lines 166–170): boundary ordering of inscribed polygon
  vertices, subpolygon area decomposition, and degeneracy for `n ≤ 4`.

## Formalization notes

None.
-/

public section

open Module Set Polygon
open scoped RealInnerProductSpace

namespace Papers.arxiv_2101_03061

/-! ### Helper Lemmas on Iterated Rotation and Cyclic Order -/

section Helpers
private lemma iterate_rotate_apply {P : Type*} {n : ℕ} (poly : Polygon P n) (t : ℕ) (i : Fin n) :
    (Polygon.rotate^[t] poly) i = poly ((finRotate n)^[t] i) := by
  induction t generalizing poly with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih, rotate_apply, Function.iterate_succ_apply']
private lemma finRotate_val_eq {n : ℕ} [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [show x = Fin.last m from Fin.ext (by have := x.isLt; simp; omega), finRotate_last]; simp
private lemma val_iterate_finRotate {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih => rw [Function.iterate_succ_apply', finRotate_val_eq, ih, Nat.mod_add_mod, add_assoc]
private lemma mod_sub_add_cancel {m : ℕ} (hm : 0 < m) (j r : ℕ) (hj : j < m) :
    ((j + (m - r % m)) % m + r) % m = j := by
  have h1 : (m - r % m + r) % m = 0 := by
    rw [← Nat.add_mod_mod, Nat.sub_add_cancel (Nat.mod_lt r hm).le, Nat.mod_self]
  rw [Nat.mod_add_mod, add_assoc, ← Nat.add_mod_mod, h1, add_zero, Nat.mod_eq_of_lt hj]
private lemma mod_eq_sub_of_le_of_lt_two_mul {m x : ℕ} (h1 : m ≤ x) (h2 : x < m + m) :
    x % m = x - m := by rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
private lemma iterate_finRotate_cast {n : ℕ} [NeZero n] (a b : Fin n) :
    (finRotate n)^[a.val] ⟨(b.val + (n - a.val)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ = b :=
  Fin.ext (by rw [val_iterate_finRotate, Nat.mod_add_mod, add_assoc,
    Nat.sub_add_cancel a.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt])
private lemma isStrictlyPosConvex_iterate_rotate_iff {E P : Type*} {n : ℕ} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [AddTorsor E P] {o : Orientation ℝ E (Fin 2)}
    (k : ℕ) (poly : Polygon P n) :
    (Polygon.rotate^[k] poly).IsStrictlyPosConvex o ↔ poly.IsStrictlyPosConvex o := by
  induction k generalizing poly <;> simp [Function.iterate_succ_apply, *]
private lemma edgeSet_iterate_rotate {R V P : Type*} {n : ℕ} [Ring R] [PartialOrder R]
    [AddCommGroup V] [Module R V] [AddTorsor V P] (k : ℕ) (poly : Polygon P n) (i : Fin n) :
    (Polygon.rotate^[k] poly).edgeSet R i = poly.edgeSet R ((finRotate n)^[k] i) := by
  induction k generalizing poly with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, edgeSet_rotate, Function.iterate_succ_apply']
private lemma boundary_iterate_rotate {R V P : Type*} {n : ℕ} [Ring R] [PartialOrder R]
    [AddCommGroup V] [Module R V] [AddTorsor V P] (k : ℕ) (poly : Polygon P n) :
    (Polygon.rotate^[k] poly).boundary R = poly.boundary R := by
  induction k generalizing poly <;> simp [Function.iterate_succ_apply, *]
private lemma boundaryParam_iterate_rotate {V P : Type*} {n : ℕ} [NeZero n] [AddCommGroup V]
    [Module ℝ V] [AddTorsor V P] (k : ℕ) (poly : Polygon P n) (t : ℝ) :
    (Polygon.rotate^[k] poly).boundaryParam t = poly.boundaryParam (t + k) := by
  induction k generalizing poly with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, boundaryParam_rotate, Nat.cast_add,
      Nat.cast_one]; ring_nf
private lemma finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  have : NeZero n := ⟨by omega⟩; simpa only [finRotate_apply] using TauCeti.add_one_ne_self hn i
private lemma finRotate_symm_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (finRotate n).symm i ≠ i := fun h ↦ finRotate_ne_self hn i
  ((by have h1 := congrArg (finRotate n) h; rwa [(finRotate n).apply_symm_apply] at h1 :
    i = finRotate n i).symm)
private lemma areaForm_vsub_pos_of_cyclic_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) {a b c : Fin n}
    (hcyc : (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) :
    0 < o.areaForm (C b -ᵥ C a) (C c -ᵥ C a) := by
  have : NeZero n := ⟨by have := hC.three_le; omega⟩
  let C' := Polygon.rotate^[a.val] C
  have hC' : C'.IsStrictlyPosConvex o := (isStrictlyPosConvex_iterate_rotate_iff a.val C).mpr hC
  have h0 : C' 0 = C a := (iterate_rotate_apply C a.val 0).trans (congrArg C (Fin.ext (by
    rw [val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt a.isLt])))
  let b' : Fin n := ⟨(b.val + (n - a.val)) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  let c' : Fin n := ⟨(c.val + (n - a.val)) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  have hb' := (iterate_rotate_apply C a.val b').trans (congrArg C (iterate_finRotate_cast a b))
  have hc' := (iterate_rotate_apply C a.val c').trans (congrArg C (iterate_finRotate_cast a c))
  have hle_sub : ∀ x y : ℕ, y ≤ x → x < n → (x + (n - y)) % n = x - y := fun x y hy hx ↦ by
    rw [show x + (n - y) = (x - y) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hlt_sub : ∀ x y : ℕ, x < y → y < n → (x + (n - y)) % n = n + x - y := fun x y hx hy ↦ by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hord : 0 < b'.val ∧ b' < c' := by
    rw [Fin.lt_def]; dsimp [b', c']
    rcases hcyc with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
    · rw [Fin.lt_def] at hab hbc
      rw [hle_sub _ _ hab.le hb, hle_sub _ _ (hab.trans hbc).le hc]; omega
    · rw [Fin.lt_def] at hbc hca; rw [hlt_sub _ _ (hbc.trans hca) ha, hlt_sub _ _ hca ha]; omega
    · rw [Fin.lt_def] at hca hab; rw [hle_sub _ _ hab.le hb, hlt_sub _ _ hca ha]; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel hC.three_le).symm⟩
  have hpos := hC'.areaForm_vsub_zero_pos hord.1 hord.2; rwa [h0, hb', hc'] at hpos

end Helpers

/-! ### Section 5: Boundary Coordinate, Cyclic Ordering, and Subpolygons -/
section BoundaryOrdering
section BoundaryCoord
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Canonical boundary coordinate in `[0, n)` of `x ∈ C.boundary ℝ` along `C.boundaryParam`. -/
noncomputable def boundaryCoord {n : ℕ} (C : Polygon E n) (x : E) : ℝ := by
  classical
  exact if hn : 0 < n then let _ : NeZero n := ⟨hn.ne'⟩
    if hx : x ∈ C.boundary ℝ then (C.exists_mem_Ico_boundaryParam_eq hx).choose else 0 else 0
/-- Definitional unfolding of `boundaryCoord`. -/
theorem boundaryCoord_def {n : ℕ} (C : Polygon E n) (x : E) : boundaryCoord C x = by
    classical
    exact if hn : 0 < n then let _ : NeZero n := ⟨hn.ne'⟩
      if hx : x ∈ C.boundary ℝ then (C.exists_mem_Ico_boundaryParam_eq hx).choose else 0 else 0 :=
  by rfl
/-- For `x ∈ C.boundary ℝ` and `[NeZero n]`, `boundaryCoord C x ∈ Ico (0 : ℝ) n`. -/
theorem boundaryCoord_mem_Ico {n : ℕ} [NeZero n] (C : Polygon E n) {x : E}
    (hx : x ∈ C.boundary ℝ) : boundaryCoord C x ∈ Ico (0 : ℝ) n := by
  classical
  simp only [boundaryCoord_def, NeZero.pos n, hx, ↓reduceDIte]
  exact (C.exists_mem_Ico_boundaryParam_eq hx).choose_spec.1
/-- For `x ∈ C.boundary ℝ` and `[NeZero n]`, `C.boundaryParam (boundaryCoord C x) = x`. -/
theorem boundaryParam_boundaryCoord {n : ℕ} [NeZero n] (C : Polygon E n) {x : E}
    (hx : x ∈ C.boundary ℝ) : C.boundaryParam (boundaryCoord C x) = x := by
  classical
  simp only [boundaryCoord_def, NeZero.pos n, hx, ↓reduceDIte]
  exact (C.exists_mem_Ico_boundaryParam_eq hx).choose_spec.2
end BoundaryCoord
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

/-- Left-inverse property of `boundaryCoord` on `Ico (0 : ℝ) n`. -/
theorem IsStrictlyPosConvex.boundaryCoord_boundaryParam {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) n) :
    boundaryCoord C (C.boundaryParam t) = t :=
  hC.isSimple.injOn_boundaryParam (boundaryCoord_mem_Ico C (C.boundaryParam_mem_boundary t)) ht
    (boundaryParam_boundaryCoord C (C.boundaryParam_mem_boundary t))
/-- `boundaryCoord` of `C.edgePath ℝ i s` for `s ∈ Ico (0 : ℝ) 1` equals `i + s`. -/
theorem IsStrictlyPosConvex.boundaryCoord_edgePath {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (i : Fin n) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    boundaryCoord C (C.edgePath ℝ i s) = (i : ℝ) + s := by
  have : NeZero n := ⟨by have := hC.three_le; omega⟩
  have hn_le : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  rw [← C.boundaryParam_natCast_add i (Ico_subset_Icc_self hs)]
  exact IsStrictlyPosConvex.boundaryCoord_boundaryParam hC ⟨add_nonneg (Nat.cast_nonneg i.val)
      hs.1, by linarith [hs.2]⟩
/-- `boundaryCoord` of vertex `C i` equals `(i : ℝ)`. -/
theorem IsStrictlyPosConvex.boundaryCoord_apply {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (i : Fin n) : boundaryCoord C (C i) = (i : ℝ) := by
  simpa [edgePath, AffineMap.lineMap_apply_zero] using
    IsStrictlyPosConvex.boundaryCoord_edgePath hC i ⟨le_rfl, zero_lt_one⟩
/-- For `x ∈ C.boundary ℝ`, `x ∈ openEdgeSet C i ↔ boundaryCoord C x ∈ Ioo i (i + 1)`. -/
theorem IsStrictlyPosConvex.mem_openEdgeSet_iff_boundaryCoord {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (i : Fin n) {x : E} (hx : x ∈ C.boundary ℝ) :
    x ∈ openEdgeSet C i ↔ boundaryCoord C x ∈ Ioo (i : ℝ) ((i : ℝ) + 1) := by
  have : NeZero n := ⟨by have := hC.three_le; omega⟩
  refine ⟨fun hopen ↦ ?_, fun hIoo ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := (mem_openEdgeSet_iff_mem_edgePath C i).mp hopen
    rw [IsStrictlyPosConvex.boundaryCoord_edgePath hC i (Ioo_subset_Ico_self hs)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · refine (mem_openEdgeSet_iff_mem_edgePath C i).mpr ⟨boundaryCoord C x - (i : ℝ),
      ⟨sub_pos.mpr hIoo.1, sub_lt_iff_lt_add'.mpr hIoo.2⟩, ?_⟩
    rw [← C.boundaryParam_natCast_add i
      ⟨sub_nonneg.mpr hIoo.1.le, (sub_lt_iff_lt_add'.mpr hIoo.2).le⟩, add_sub_cancel]
    exact boundaryParam_boundaryCoord C hx
/-- For `i.val + 1 < n`, `x ∈ C.edgeSet ℝ i ↔ boundaryCoord C x ∈ Icc i (i + 1)`. -/
theorem IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i : Fin n} (hi : i.val + 1 < n) {x : E}
    (hx : x ∈ C.boundary ℝ) :
    x ∈ C.edgeSet ℝ i ↔ boundaryCoord C x ∈ Icc (i : ℝ) ((i : ℝ) + 1) := by
  have : NeZero n := ⟨by have := hC.three_le; omega⟩
  refine ⟨fun hedge ↦ ?_, fun hIcc ↦ ?_⟩
  · rw [edgeSet_eq_image_edgePath] at hedge; obtain ⟨s, hs, rfl⟩ := hedge
    have hin : (i : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hi
    rw [← C.boundaryParam_natCast_add i hs, IsStrictlyPosConvex.boundaryCoord_boundaryParam hC
      ⟨add_nonneg (Nat.cast_nonneg i.val) hs.1, by linarith [hs.2]⟩]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · have hm : boundaryCoord C x - (i : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hIcc.1, sub_le_iff_le_add'.mpr hIcc.2⟩
    rw [edgeSet_eq_image_edgePath]; exact ⟨boundaryCoord C x - (i : ℝ), hm, by
      rw [← C.boundaryParam_natCast_add i hm, add_sub_cancel]
      exact boundaryParam_boundaryCoord C hx⟩
private lemma areaForm_vsub_zero_nonneg {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {a b : Fin n} (hab : a ≤ b) :
    0 ≤ o.areaForm (C a -ᵥ C 0) (C b -ᵥ C 0) := by
  by_cases ha0 : a.val = 0
  · rw [show a = 0 from Fin.ext (by simpa using ha0), vsub_self, map_zero, LinearMap.zero_apply]
  · by_cases heq : a = b
    · rw [heq, o.areaForm_apply_self]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel hC.three_le).symm⟩
      exact (hC.areaForm_vsub_zero_pos (Nat.pos_of_ne_zero ha0) (lt_of_le_of_ne hab heq)).le
private lemma areaForm_vsub_edgePath_nonneg_of_le {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i j : Fin n} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hij : i ≤ j) (hst : i = j → s ≤ t) :
    0 ≤ o.areaForm (C.edgePath ℝ i s -ᵥ C 0) (C.edgePath ℝ j t -ᵥ C 0) := by
  have hdecomp : ∀ (k : Fin n) (r : ℝ),
      C.edgePath ℝ k r -ᵥ C 0 = (1 - r) • (C k -ᵥ C 0) + r • (C (finRotate n k) -ᵥ C 0) :=
    fun k r ↦ by
      change AffineMap.lineMap (C k) (C (finRotate n k)) r - C 0 =
        (1 - r) • (C k - C 0) + r • (C (finRotate n k) - C 0)
      rw [AffineMap.lineMap_apply_module]; module
  rw [hdecomp i s, hdecomp j t]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hs0 := hs.1; have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have ht0 := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h1 := areaForm_vsub_zero_nonneg hC hij
  have h2_or_last : j.val + 1 = n ∨ finRotate n j > j := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt j.isLt) with hlast | hlt
    · exact Or.inl hlast
    · exact Or.inr (Fin.lt_def.mpr (by rw [Fin.coe_finRotate_of_add_one_lt hlt]; omega))
  have hrot_last : ∀ hlast : j.val + 1 = n, finRotate n j = 0 := fun hlast ↦ Fin.ext (by
    rw [finRotate_val_eq, hlast, Nat.mod_self, Fin.val_zero])
  have h2 : 0 ≤ o.areaForm (C i -ᵥ C 0) (C (finRotate n j) -ᵥ C 0) := by
    rcases h2_or_last with hlast | hgt
    · rw [hrot_last hlast, vsub_self, map_zero]
    · exact areaForm_vsub_zero_nonneg hC (hij.trans hgt.le)
  have h4 : 0 ≤ o.areaForm (C (finRotate n i) -ᵥ C 0) (C (finRotate n j) -ᵥ C 0) := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [o.areaForm_apply_self]
    · rcases h2_or_last with hlast | hgt
      · rw [hrot_last hlast, vsub_self, map_zero]
      · exact areaForm_vsub_zero_nonneg hC ((Fin.le_def.mpr (by
          rw [Fin.coe_finRotate_of_add_one_lt (by rw [Fin.lt_def] at hlt; omega)]
          exact Nat.succ_le_of_lt hlt) : finRotate n i ≤ j).trans hgt.le)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [o.areaForm_apply_self, o.areaForm_apply_self,
      o.areaForm_swap (C (finRotate n i) -ᵥ C 0) (C i -ᵥ C 0)]
    have hfac : (1 - t) * (s * -o.areaForm (C i -ᵥ C 0) (C (finRotate n i) -ᵥ C 0)) +
        t * ((1 - s) * o.areaForm (C i -ᵥ C 0) (C (finRotate n i) -ᵥ C 0)) =
        (t - s) * o.areaForm (C i -ᵥ C 0) (C (finRotate n i) -ᵥ C 0) := by ring
    simp only [mul_zero, zero_add, add_zero]; rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr (hst rfl)) h2
  · have hile : finRotate n i ≤ j := Fin.le_def.mpr (by
      rw [Fin.coe_finRotate_of_add_one_lt (by rw [Fin.lt_def] at hlt; omega)]
      exact Nat.succ_le_of_lt hlt)
    have h3 := areaForm_vsub_zero_nonneg hC hile; positivity
private lemma areaForm_boundaryParam_zero_nonneg {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ n) :
    0 ≤ o.areaForm (C.boundaryParam v -ᵥ C 0) (C.boundaryParam u -ᵥ C 0) := by
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · have hp := C.periodic_boundaryParam 0; rw [zero_add] at hp
    rw [hp.trans (by simpa using C.boundaryParam_natCast 0), vsub_self, map_zero]
  · have hv_lt : v < n := lt_of_le_of_lt hvu hu_lt
    let mkIdx : ∀ t : ℝ, 0 ≤ t → t < n → Fin n := fun t ht0 htn ↦ ⟨Int.toNat ⌊t⌋, by
      have := Int.floor_nonneg.mpr ht0; have := Int.floor_lt.mpr (by exact_mod_cast htn); omega⟩
    have hbp : ∀ (t : ℝ) (ht0 : 0 ≤ t) (htn : t < n),
        C.boundaryParam t = C.edgePath ℝ (mkIdx t ht0 htn) (Int.fract t) := fun t ht0 htn ↦ by
      have heq : ((mkIdx t ht0 htn : ℕ) : ℝ) + Int.fract t = t := by
        have : ((mkIdx t ht0 htn).val : ℝ) = (⌊t⌋ : ℝ) := by
          dsimp [mkIdx]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht0)
        rw [this, Int.floor_add_fract]
      nth_rw 1 [← heq]
      exact C.boundaryParam_natCast_add _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [hbp v hv hv_lt, hbp u (hv.trans hvu) hu_lt]
    refine areaForm_vsub_edgePath_nonneg_of_le hC
      ⟨Int.fract_nonneg v, (Int.fract_lt_one v).le⟩ ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
      (Fin.le_def.mpr (by have := Int.floor_le_floor hvu; dsimp [mkIdx]; omega)) fun heq ↦ ?_
    have hfl : ⌊v⌋ = ⌊u⌋ := by
      have := Int.floor_nonneg.mpr hv; have := Int.floor_nonneg.mpr (hv.trans hvu)
      have hval := congrArg Fin.val heq; dsimp [mkIdx] at hval; omega
    rw [Int.fract, Int.fract, hfl]; linarith
private lemma areaForm_boundaryParam_base_Ico_nonneg {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {a v u : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hav : a ≤ v)
    (hvu : v ≤ u) (hua : u ≤ a + n) :
    0 ≤ o.areaForm (C.boundaryParam v -ᵥ C.boundaryParam a)
      (C.boundaryParam u -ᵥ C.boundaryParam a) := by
  have hn3 := hC.three_le
  have hrot0 : finRotate n 0 = 1 := Fin.ext (by
    rw [Fin.coe_finRotate_of_add_one_lt (by simp; omega), Fin.val_zero, zero_add,
      Fin.val_one_of_two_le (by omega)])
  have hedge_hull : ∀ t : ℝ, 0 ≤ o.areaForm (C.edgeVec 0) (C.boundaryParam t -ᵥ C 0) := fun t ↦
    mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane
      hC.isWeaklyPosConvex (C.boundary_subset_hull ℝ (C.boundaryParam_mem_boundary t))) 0)
  have hshift : ∀ t : ℝ, C.boundaryParam t -ᵥ C.boundaryParam a =
      (C.boundaryParam t -ᵥ C 0) - a • C.edgeVec 0 := fun t ↦ by
    rw [← show C.boundaryParam a -ᵥ C 0 = a • C.edgeVec 0 by
        rw [show C.boundaryParam a = C.edgePath ℝ 0 a by
          simpa using C.boundaryParam_natCast_add 0 ⟨ha0, ha1.le⟩,
          edgePath, AffineMap.lineMap_apply, vadd_vsub, edgeVec_def],
      vsub_sub_vsub_cancel_right]
  have h_edge0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      C.boundaryParam t -ᵥ C.boundaryParam a = (t - a) • C.edgeVec 0 := fun t ht0 ht1 ↦ by
    rw [hshift t, show C.boundaryParam t = C.edgePath ℝ 0 t by
        simpa using C.boundaryParam_natCast_add 0 ⟨ht0, ht1⟩,
      edgePath, AffineMap.lineMap_apply, vadd_vsub, edgeVec_def, sub_smul]
  have hper : ∀ t : ℝ, C.boundaryParam t = C.boundaryParam (t - n) :=
    fun t ↦ by simpa [sub_add_cancel] using C.periodic_boundaryParam (t - n)
  have hz : ∀ x y : ℝ, o.areaForm (x • C.edgeVec 0) (y • C.edgeVec 0) = 0 := fun x y ↦ by simp
  rcases le_or_gt v 1 with hv1 | hv1
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [h_edge0 v (ha0.trans hav) hv1, h_edge0 u (ha0.trans (hav.trans hvu)) hu1, hz]
    · rcases le_or_gt u n with hun | hun
      · rw [h_edge0 v (ha0.trans hav) hv1, hshift u, map_smul, LinearMap.smul_apply, map_sub,
          map_smul, o.areaForm_apply_self, smul_zero, sub_zero, smul_eq_mul]
        exact mul_nonneg (sub_nonneg.mpr hav) (hedge_hull u)
      · rw [h_edge0 v (ha0.trans hav) hv1, hper u, h_edge0 (u - n) (by linarith) (by linarith), hz]
  · rcases le_or_gt (n : ℝ) v with hnv | hnv
    · rw [hper v, hper u, h_edge0 (v - n) (by linarith) (by linarith),
        h_edge0 (u - n) (by linarith) (by linarith), hz]
    · rcases le_or_gt u n with hun | hun
      · have hlin : o.areaForm (C.boundaryParam v -ᵥ C.boundaryParam a)
            (C.boundaryParam u -ᵥ C.boundaryParam a) =
            (1 - a) * o.areaForm (C.boundaryParam v -ᵥ C 0) (C.boundaryParam u -ᵥ C 0) +
              a * o.areaForm (C.boundaryParam v -ᵥ C 1) (C.boundaryParam u -ᵥ C 1) := by
          have h1 : ∀ t : ℝ, C.boundaryParam t -ᵥ C 1 = (C.boundaryParam t -ᵥ C 0) - C.edgeVec 0 :=
            fun t ↦ by rw [← show C 1 -ᵥ C 0 = C.edgeVec 0 by rw [edgeVec_def, hrot0],
              vsub_sub_vsub_cancel_right]
          rw [hshift v, hshift u, h1 v, h1 u]
          simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
            o.areaForm_apply_self, sub_zero, smul_eq_mul]
          rw [o.areaForm_swap (C.edgeVec 0) (C.boundaryParam u -ᵥ C 0)]; ring
        have ht1 : 0 ≤ o.areaForm (C.boundaryParam v -ᵥ C 1) (C.boundaryParam u -ᵥ C 1) := by
          rw [show C 1 = C.rotate 0 by rw [rotate_apply, hrot0],
            show C.boundaryParam v = C.rotate.boundaryParam (v - 1) by
              rw [boundaryParam_rotate, sub_add_cancel],
            show C.boundaryParam u = C.rotate.boundaryParam (u - 1) by
              rw [boundaryParam_rotate, sub_add_cancel]]
          exact areaForm_boundaryParam_zero_nonneg
            ((isStrictlyPosConvex_rotate_iff o C).mpr hC) (by linarith) (by linarith) (by linarith)
        rw [hlin]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le)
          (areaForm_boundaryParam_zero_nonneg hC (by linarith) hvu hun)) (mul_nonneg ha0 ht1)
      · rw [hper u, h_edge0 (u - n) (by linarith) (by linarith), hshift v, map_sub,
          LinearMap.sub_apply, hz, sub_zero, map_smul,
          o.areaForm_swap (C.boundaryParam v -ᵥ C 0) (C.edgeVec 0), smul_eq_mul]
        linarith [mul_nonneg (neg_nonneg.mpr (by linarith : u - n - a ≤ 0)) (hedge_hull v)]
/-- For any strictly positively convex `C` and any boundary parameters `a ≤ v ≤ u ≤ a + n`,
`0 ≤ o.areaForm (C.boundaryParam v -ᵥ C.boundaryParam a) (C.boundaryParam u -ᵥ C.boundaryParam a)`.
-/
theorem IsStrictlyPosConvex.areaForm_boundaryParam_sub_nonneg {n : ℕ} [NeZero n]
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) {a v u : ℝ} (hav : a ≤ v) (hvu : v ≤ u)
    (hua : u ≤ a + n) : 0 ≤ o.areaForm (C.boundaryParam v -ᵥ C.boundaryParam a)
      (C.boundaryParam u -ᵥ C.boundaryParam a) := by
  let k : ℤ := ⌊a⌋; let r : ℕ := Int.natAbs (k % n); let m : ℤ := k / n
  have hk_eq : k = n * m + (k % n) := (Int.mul_ediv_add_emod k n).symm
  have hr_eq : (r : ℤ) = k % n := Int.natAbs_of_nonneg
    (Int.emod_nonneg k (by exact_mod_cast (NeZero.pos n).ne'))
  have hCrot : ∀ t : ℝ, (Polygon.rotate^[r] C).boundaryParam (t - k) = C.boundaryParam t :=
    fun t ↦ by
      rw [boundaryParam_iterate_rotate, show t - k + r = t - (n : ℝ) * m by
        have : (k : ℝ) = (n : ℝ) * m + r := by
          exact_mod_cast (by linarith [hk_eq, hr_eq] : k = n * m + r)
        linarith]
      simpa [sub_eq_add_neg, zsmul_eq_mul, mul_comm, mul_neg] using
        (C.periodic_boundaryParam.zsmul (-m)) t
  rw [← hCrot a, ← hCrot v, ← hCrot u]
  exact areaForm_boundaryParam_base_Ico_nonneg ((isStrictlyPosConvex_iterate_rotate_iff r C).mpr hC)
    (sub_nonneg.mpr (Int.floor_le a)) (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a))
    (by linarith) (by linarith) (by linarith)
/-- **Boundary cyclic ordering theorem**: if `C` and `Q` are strictly positively convex and
`Q.vertexSet ⊆ C.boundary ℝ`, then some cyclic rotation of `Q` has strictly increasing
`C.boundaryCoord` in `Ico 0 n`. -/
theorem IsStrictlyPosConvex.exists_strictMono_boundaryCoord_rotate {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hQ : Q.IsStrictlyPosConvex o)
    (hsub : Q.vertexSet ⊆ C.boundary ℝ) :
    ∃ r : ℕ, StrictMono (fun k : Fin m ↦ boundaryCoord C ((Polygon.rotate^[r] Q) k)) := by
  have : NeZero n := ⟨by have := hC.three_le; omega⟩
  have hm3 := hQ.three_le; have : NeZero m := ⟨by omega⟩
  obtain ⟨j₀, -, hj₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m ↦ boundaryCoord C (Q j)) ⟨0, Finset.mem_univ _⟩
  refine ⟨j₀.val, fun a b hab ↦ ?_⟩
  let Q₀ := Polygon.rotate^[j₀.val] Q
  have hQ₀ : Q₀.IsStrictlyPosConvex o := (isStrictlyPosConvex_iterate_rotate_iff j₀.val Q).mpr hQ
  have hQ₀_mem : ∀ k : Fin m, Q₀ k ∈ C.boundary ℝ := fun k ↦ by
    rw [iterate_rotate_apply]; exact hsub (Q.apply_mem_vertexSet _)
  have ht_min : ∀ k : Fin m, boundaryCoord C (Q₀ 0) ≤ boundaryCoord C (Q₀ k) := fun k ↦ by
    rw [iterate_rotate_apply, iterate_rotate_apply, show (finRotate m)^[j₀.val] 0 = j₀ from
      Fin.ext (by rw [val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt j₀.isLt])]
    exact hj₀_min _ (Finset.mem_univ _)
  have ht_inj : Function.Injective (fun k : Fin m ↦ boundaryCoord C (Q₀ k)) := fun k₁ k₂ heq ↦ by
    have hp := congrArg C.boundaryParam heq
    rw [boundaryParam_boundaryCoord C (hQ₀_mem k₁),
      boundaryParam_boundaryCoord C (hQ₀_mem k₂)] at hp
    exact hQ₀.injective hp
  rcases eq_or_lt_of_le (Nat.zero_le a.val) with ha0 | ha_pos
  · have ha_eq : a = 0 := Fin.ext (by simpa using ha0.symm)
    rw [ha_eq]; exact lt_of_le_of_ne (ht_min b) (fun h ↦ hab.ne (ht_inj (ha_eq ▸ h)))
  · by_contra hle; push Not at hle
    have hlt := lt_of_le_of_ne hle (fun h ↦ hab.ne' (ht_inj h))
    have ha0_lt := lt_of_le_of_ne (ht_min b)
      (fun h ↦ (by omega : 0 ≠ b.val) (congrArg Fin.val (ht_inj h)))
    have hnonneg := IsStrictlyPosConvex.areaForm_boundaryParam_sub_nonneg hC ha0_lt.le hlt.le (by
      linarith [(boundaryCoord_mem_Ico C (hQ₀_mem a)).2, (boundaryCoord_mem_Ico C (hQ₀_mem 0)).1])
    rw [boundaryParam_boundaryCoord C (hQ₀_mem 0), boundaryParam_boundaryCoord C (hQ₀_mem b),
      boundaryParam_boundaryCoord C (hQ₀_mem a), o.areaForm_swap] at hnonneg
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 3 := ⟨m - 3, (Nat.sub_add_cancel hm3).symm⟩
    subst hm'; linarith [hQ₀.areaForm_vsub_zero_pos ha_pos hab]
/-- Starting from any vertex `j₀` of a strictly positively convex `Q` with vertices on
`C.boundary ℝ`, the shifted boundary coordinates modulo `n` are strictly increasing. -/
theorem IsStrictlyPosConvex.strictMono_shifted_boundaryCoord_of_mem_boundary {n m : ℕ}
    {C : Polygon E n} {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o)
    (hQ : Q.IsStrictlyPosConvex o) (hsub : Q.vertexSet ⊆ C.boundary ℝ) (j₀ : Fin m) :
    StrictMono (fun l : Fin m ↦
      let t0 := boundaryCoord C (Q j₀)
      let t := boundaryCoord C (Q ((finRotate m)^[l.val] j₀))
      if t0 ≤ t then t else t + n) := by
  have hm_pos : 0 < m := by have := hQ.three_le; omega
  have : NeZero m := ⟨hm_pos.ne'⟩; have : NeZero n := ⟨by have := hC.three_le; omega⟩
  obtain ⟨r, hr⟩ := IsStrictlyPosConvex.exists_strictMono_boundaryCoord_rotate hC hQ hsub
  let t' : Fin m → ℝ := fun k ↦ boundaryCoord C (Q ((finRotate m)^[r] k))
  have ht'_sm : StrictMono t' := fun a b hab ↦ by simpa only [t', iterate_rotate_apply] using hr hab
  let p₀ : Fin m := ⟨(j₀.val + (m - r % m)) % m, Nat.mod_lt _ hm_pos⟩
  have hj₀_eq : (finRotate m)^[r] p₀ = j₀ :=
    Fin.ext (by rw [val_iterate_finRotate]; exact mod_sub_add_cancel hm_pos j₀.val r j₀.isLt)
  have hp₀_rot : ∀ l : Fin m,
      (finRotate m)^[l.val] j₀ = (finRotate m)^[r] ((finRotate m)^[l.val] p₀) := fun l ↦ by
    rw [← hj₀_eq]; ext; simp only [val_iterate_finRotate, Nat.mod_add_mod, add_comm l.val r,
      add_assoc]
  have hval_p₀ : ∀ l : Fin m, ((finRotate m)^[l.val] p₀).val = (p₀.val + l.val) % m :=
    fun l ↦ val_iterate_finRotate l.val p₀
  intro a b hab; dsimp only; rw [hp₀_rot a, hp₀_rot b, ← hj₀_eq]
  change (if t' p₀ ≤ t' ((finRotate m)^[a.val] p₀) then t' ((finRotate m)^[a.val] p₀)
      else t' ((finRotate m)^[a.val] p₀) + n) <
    (if t' p₀ ≤ t' ((finRotate m)^[b.val] p₀) then t' ((finRotate m)^[b.val] p₀)
      else t' ((finRotate m)^[b.val] p₀) + n)
  have hmem : ∀ j : Fin m, t' j ∈ Ico (0 : ℝ) n := fun j ↦
    boundaryCoord_mem_Ico C (hsub (Q.apply_mem_vertexSet _))
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hp_lt := p₀.isLt; rw [Fin.lt_def] at hab
  have hnw : ∀ x : Fin m, p₀.val + x.val < m → p₀ ≤ (finRotate m)^[x.val] p₀ := fun x hx ↦
    Fin.le_def.mpr (by rw [hval_p₀, Nat.mod_eq_of_lt hx]; omega)
  have hwr : ∀ x : Fin m, ¬p₀.val + x.val < m → (finRotate m)^[x.val] p₀ < p₀ := fun x hx ↦
    Fin.lt_def.mpr (by
      have := x.isLt; rw [hval_p₀, mod_eq_sub_of_le_of_lt_two_mul (by omega) (by omega)]; omega)
  by_cases ha_w : p₀.val + a.val < m <;> by_cases hb_w : p₀.val + b.val < m
  · have hab' : (finRotate m)^[a.val] p₀ < (finRotate m)^[b.val] p₀ := Fin.lt_def.mpr (by
      rw [hval_p₀, hval_p₀, Nat.mod_eq_of_lt ha_w, Nat.mod_eq_of_lt hb_w]; omega)
    simp only [ht'_sm.monotone (hnw a ha_w), ht'_sm.monotone (hnw b hb_w), ↓reduceIte]
    exact ht'_sm hab'
  · simp only [ht'_sm.monotone (hnw a ha_w), not_le_of_gt (ht'_sm (hwr b hb_w)), ↓reduceIte]
    linarith [(hmem ((finRotate m)^[a.val] p₀)).2, (hmem ((finRotate m)^[b.val] p₀)).1]
  · exfalso; omega
  · have hab' : (finRotate m)^[a.val] p₀ < (finRotate m)^[b.val] p₀ := Fin.lt_def.mpr (by
      rw [hval_p₀, hval_p₀, mod_eq_sub_of_le_of_lt_two_mul (by omega) (by omega),
        mod_eq_sub_of_le_of_lt_two_mul (by omega) (by omega)]; omega)
    simp only [not_le_of_gt (ht'_sm (hwr a ha_w)), not_le_of_gt (ht'_sm (hwr b hb_w)), ↓reduceIte]
    linarith [ht'_sm hab']
/-- **Adjacent-edge theorem**: if `hC : C.IsStrictlyPosConvex o`, `5 ≤ n`,
`hQ : IsInscribedIn o Q C`, `Q.vertexSet ⊆ C.boundary ℝ`, and `Q j ∈ openEdgeSet C i` is the
unique vertex of `Q` on `C.edgeSet ℝ i`, then `Q ((finRotate m).symm j)` lies on
`C.edgeSet ℝ ((finRotate n).symm i)` and `Q (finRotate m j)` lies on `C.edgeSet ℝ (finRotate n i)`.
-/
theorem IsInscribedIn.adjacent_edges_of_unique_mem_openEdgeSet {o : Orientation ℝ E (Fin 2)}
    {n m : ℕ} {C : Polygon E n} {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsInscribedIn o Q C) (hbd : Q.vertexSet ⊆ C.boundary ℝ) {i : Fin n} {j : Fin m}
    (hj : Q j ∈ openEdgeSet C i) (huniq : ∀ j' : Fin m, Q j' ∈ C.edgeSet ℝ i → j' = j) :
    Q ((finRotate m).symm j) ∈ C.edgeSet ℝ ((finRotate n).symm i) ∧
      Q (finRotate m j) ∈ C.edgeSet ℝ (finRotate n i) := by
  have hm3 := hQ.three_le; have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨hm_pos.ne'⟩; have : NeZero n := ⟨by omega⟩
  let r := ((finRotate n).symm i).val; let C' := Polygon.rotate^[r] C
  have hC' : C'.IsStrictlyPosConvex o := (isStrictlyPosConvex_iterate_rotate_iff r C).mpr hC
  have hbd' : Q.vertexSet ⊆ C'.boundary ℝ := by rw [boundary_iterate_rotate]; exact hbd
  have hstep : ∀ a : Fin n, ∀ ha : a.val + 1 < n, (finRotate n)^[r] ⟨a.val + 1, ha⟩ =
      finRotate n ((finRotate n)^[r] a) := fun a ha ↦ by
    rw [← show finRotate n a = ⟨a.val + 1, ha⟩ from Fin.ext (Fin.coe_finRotate_of_add_one_lt ha),
      ← Function.iterate_succ_apply (finRotate n) r a, Function.iterate_succ_apply']
  have hr0 : (finRotate n)^[r] ⟨0, by omega⟩ = (finRotate n).symm i := Fin.ext (by
    rw [val_iterate_finRotate, Fin.val_mk, zero_add, Nat.mod_eq_of_lt ((finRotate n).symm i).isLt])
  have hr1 : (finRotate n)^[r] ⟨1, by omega⟩ = i := by
    rw [hstep ⟨0, by omega⟩ (by simp; omega), hr0, (finRotate n).apply_symm_apply]
  have hr2 : (finRotate n)^[r] ⟨2, by omega⟩ = finRotate n i := by
    rw [hstep ⟨1, by omega⟩ (by simp; omega), hr1]
  have hedge0 : C'.edgeSet ℝ ⟨0, by omega⟩ = C.edgeSet ℝ ((finRotate n).symm i) := by
    rw [edgeSet_iterate_rotate, hr0]
  have hedge1 : C'.edgeSet ℝ ⟨1, by omega⟩ = C.edgeSet ℝ i := by rw [edgeSet_iterate_rotate, hr1]
  have hedge2 : C'.edgeSet ℝ ⟨2, by omega⟩ = C.edgeSet ℝ (finRotate n i) := by
    rw [edgeSet_iterate_rotate, hr2]
  have hopen1 : openEdgeSet C' ⟨1, by omega⟩ = openEdgeSet C i := by
    have haux : ∀ (k : ℕ) (P0 : Polygon E n) (a : Fin n),
        openEdgeSet (Polygon.rotate^[k] P0) a = openEdgeSet P0 ((finRotate n)^[k] a) := by
      intro k P0 a; induction k generalizing P0 with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, ih, openEdgeSet_rotate, Function.iterate_succ_apply']
    rw [haux, hr1]
  obtain ⟨j₀, hj₀⟩ := hQ.side_contains_vertex ((finRotate n).symm i)
  obtain ⟨j₂, hj₂⟩ := hQ.side_contains_vertex (finRotate n i)
  let u : Fin m → ℝ := fun k ↦ boundaryCoord C' (Q k)
  have hu_mem : ∀ k : Fin m, Q k ∈ C'.boundary ℝ := fun k ↦ hbd' (Q.apply_mem_vertexSet k)
  have hw_sm := IsStrictlyPosConvex.strictMono_shifted_boundaryCoord_of_mem_boundary hC'
      hQ.isStrictlyPosConvex hbd' j₀
  let w : Fin m → ℝ := fun l ↦
    let t0 := u j₀; let t := u ((finRotate m)^[l.val] j₀); if t0 ≤ t then t else t + n
  let l_of : Fin m → Fin m := fun x ↦ ⟨(x.val + (m - j₀.val)) % m, Nat.mod_lt _ hm_pos⟩
  have hl_rot : ∀ x : Fin m, (finRotate m)^[(l_of x).val] j₀ = x := fun x ↦ Fin.ext (by
    rw [val_iterate_finRotate]; dsimp [l_of]
    rw [Nat.add_mod_mod, show j₀.val + (x.val + (m - j₀.val)) = x.val + m by have := j₀.isLt; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])
  have hu_j : u j ∈ Ioo (1 : ℝ) 2 := by
    have h := (IsStrictlyPosConvex.mem_openEdgeSet_iff_boundaryCoord hC' ⟨1, by omega⟩ (hu_mem
        j)).mp (hopen1 ▸ hj)
    norm_num at h; exact h
  have hu_j₀ : u j₀ ∈ Icc (0 : ℝ) 1 := by
    have h := (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC' (i := ⟨0, by omega⟩)
        (by simp; omega)
      (hu_mem j₀)).mp (hedge0 ▸ hj₀); norm_num at h; exact h
  have hu_j₂ : u j₂ ∈ Icc (2 : ℝ) 3 := by
    have h := (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC' (i := ⟨2, by omega⟩)
        (by simp; omega)
      (hu_mem j₂)).mp (hedge2 ▸ hj₂); norm_num at h; exact h
  let lj := l_of j; let lj₂ := l_of j₂
  have hw0 : w 0 = u j₀ := by simp [w, u]
  have hw_eq : ∀ x : Fin m, u j₀ ≤ u x → w (l_of x) = u x := fun x hx ↦ by
    dsimp only [w, u]; rw [hl_rot x, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
  have hwj := hw_eq j (by linarith [hu_j₀.2, hu_j.1])
  have hwj₂ := hw_eq j₂ (by linarith [hu_j₀.2, hu_j₂.1])
  have h0_lt_lj : (0 : Fin m) < lj := hw_sm.lt_iff_lt.mp (by linarith [hw0, hwj, hu_j₀.2, hu_j.1])
  have hlj_lt_lj₂ : lj < lj₂ := hw_sm.lt_iff_lt.mp (by linarith [hwj, hwj₂, hu_j.2, hu_j₂.1])
  have hlj_pos : 0 < lj.val := Fin.lt_def.mp h0_lt_lj
  have hlj_lt_last : lj.val + 1 < m := by rw [Fin.lt_def] at hlj_lt_lj₂; have := lj₂.isLt; omega
  let lj_prev : Fin m := ⟨lj.val - 1, by omega⟩; let lj_next : Fin m := ⟨lj.val + 1, hlj_lt_last⟩
  have hrot_prev : (finRotate m)^[lj_prev.val] j₀ = (finRotate m).symm j :=
    (finRotate m).eq_symm_apply.mpr (by
      have hsucc : lj_prev.val.succ = lj.val := by dsimp [lj_prev]; omega
      rw [← Function.iterate_succ_apply' (finRotate m) lj_prev.val j₀, hsucc, hl_rot j])
  have hrot_next : (finRotate m)^[lj_next.val] j₀ = finRotate m j := by
    rw [show lj_next.val = lj.val + 1 from rfl, Function.iterate_succ_apply', hl_rot j]
  have h_nowrap : ∀ (l y : Fin m), (finRotate m)^[l.val] j₀ = y → w l ≤ 3 → w l = u y :=
    fun l y hrot hle ↦ by
      have hle_j0 : u j₀ ≤ u y := by
        by_contra hlt; dsimp only [w] at hle
        rw [hrot, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim] at hle
        have := (boundaryCoord_mem_Ico C' (hu_mem y)).1
        have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      dsimp only [w]; rw [hrot, ite_eq_left_iff.mpr fun h ↦ (h hle_j0).elim]
  have hw_prev_lt : w lj_prev < u j := hwj ▸ hw_sm (Fin.lt_def.mpr (by dsimp [lj_prev]; omega))
  have hw_next_gt : u j < w lj_next := hwj ▸ hw_sm (Fin.lt_def.mpr (by dsimp [lj_next]; omega))
  have hw_next_le : w lj_next ≤ u j₂ :=
    hwj₂ ▸ hw_sm.monotone (Fin.le_def.mpr (by dsimp [lj_next]; omega))
  have hu_prev_eq := h_nowrap lj_prev ((finRotate m).symm j) hrot_prev
    (by linarith [hw_prev_lt, hu_j.2])
  have hu_next_eq := h_nowrap lj_next (finRotate m j) hrot_next (by linarith [hw_next_le, hu_j₂.2])
  have h_not12 : ∀ y : Fin m, y ≠ j → u y ∉ Icc (1 : ℝ) 2 := fun y hne hmem ↦ hne (huniq y
    (hedge1 ▸ (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC' (i := ⟨1, by omega⟩)
        (by simp; omega)
      (hu_mem y)).mpr ⟨by simpa [u] using hmem.1, by
        have h2 : boundaryCoord C' (Q y) ≤ 2 := hmem.2
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h2⟩))
  refine ⟨?_, ?_⟩
  · rw [← hedge0, IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC' (i := ⟨0, by
      omega⟩) (by simp; omega)
      (hu_mem ((finRotate m).symm j))]; simp only [Nat.cast_zero, zero_add]
    exact ⟨(boundaryCoord_mem_Ico C' (hu_mem ((finRotate m).symm j))).1, by
      by_contra hgt; push Not at hgt; exact h_not12 _ (finRotate_symm_ne_self (by omega) j)
        ⟨hgt.le, by linarith [hu_prev_eq, hw_prev_lt, hu_j.2]⟩⟩
  · rw [← hedge2, IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC' (i := ⟨2, by
      omega⟩) (by simp; omega)
      (hu_mem (finRotate m j))]; simp only [Nat.cast_ofNat]
    refine ⟨?_, by linarith [hu_next_eq, hw_next_le, hu_j₂.2]⟩
    by_contra hlt; push Not at hlt; exact h_not12 _ (finRotate_ne_self (by omega) j)
      ⟨by linarith [hu_next_eq, hw_next_gt, hu_j.1], hlt.le⟩

/-! #### Subpolygons from Vertex Subsets -/
section Subpolygon
/-- The subpolygon of `C` spanned by vertices indexed by `S : Finset (Fin n)`. -/
def subpolygon {P : Type*} {n : ℕ} (C : Polygon P n) (S : Finset (Fin n)) : Polygon P S.card :=
  ⟨fun k ↦ C (S.orderEmbOfFin rfl k)⟩
/-- Definitional unfolding of `subpolygon`. -/
theorem subpolygon_def {P : Type*} {n : ℕ} (C : Polygon P n) (S : Finset (Fin n)) :
    subpolygon C S = ⟨fun k ↦ C (S.orderEmbOfFin rfl k)⟩ := by rfl
@[simp, grind =] theorem subpolygon_apply {P : Type*} {n : ℕ} (C : Polygon P n)
    (S : Finset (Fin n)) (k : Fin S.card) : subpolygon C S k = C (S.orderEmbOfFin rfl k) := by rfl
@[simp] theorem vertexSet_subpolygon {P : Type*} {n : ℕ} (C : Polygon P n) (S : Finset (Fin n)) :
    (subpolygon C S).vertexSet = C '' (S : Set (Fin n)) := by
  ext x; simp only [mem_vertexSet_iff, subpolygon_apply, mem_image, Finset.mem_coe]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨S.orderEmbOfFin rfl k, Finset.orderEmbOfFin_mem S rfl k, hk⟩, ?_⟩
  rintro ⟨i, hi, rfl⟩; rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl] at hi
  obtain ⟨k, hk⟩ := hi; exact ⟨k, congrArg C hk⟩
/-- The convex hull of `subpolygon C S` is contained in `C.hull ℝ`. -/
theorem hull_subpolygon_subset {E' : Type*} [AddCommGroup E'] [Module ℝ E'] {n : ℕ}
    (C : Polygon E' n) (S : Finset (Fin n)) : (subpolygon C S).hull ℝ ⊆ C.hull ℝ := by
  rw [hull_def, hull_def, vertexSet_subpolygon]; exact convexHull_mono (image_subset_range C S)
end Subpolygon
/-- Any subpolygon of a strictly positively convex polygon (`3 ≤ S.card`) is strictly convex. -/
theorem IsStrictlyPosConvex.subpolygon_isStrictlyPosConvex {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {S : Finset (Fin n)} (hS : 3 ≤ S.card) :
    (subpolygon C S).IsStrictlyPosConvex o := by
  refine ⟨hS, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, subpolygon_apply, subpolygon_apply, subpolygon_apply]
  let e := S.orderEmbOfFin rfl; have : NeZero S.card := ⟨by omega⟩
  refine areaForm_vsub_pos_of_cyclic_lt hC ?_
  by_cases hil : i.val + 1 < S.card
  · have h1 : i < finRotate S.card i :=
      Fin.lt_def.mpr (by rw [Fin.coe_finRotate_of_add_one_lt hil]; omega)
    rcases lt_or_gt_of_ne hki with hlt | hlt
    · exact Or.inr (Or.inr ⟨e.strictMono hlt, e.strictMono h1⟩)
    · exact Or.inl ⟨e.strictMono h1, e.strictMono (Fin.lt_def.mpr (by
        rw [Fin.coe_finRotate_of_add_one_lt hil]; rw [Fin.lt_def] at hlt
        have : i.val + 1 ≠ k.val := fun h ↦ hkr (Fin.ext (by
          rw [Fin.coe_finRotate_of_add_one_lt hil]; exact h.symm))
        omega))⟩
  · have hrot : finRotate S.card i = 0 := Fin.ext (by rw [finRotate_val_eq,
      show i.val + 1 = S.card by have := i.isLt; omega, Nat.mod_self, Fin.val_zero])
    exact Or.inr (Or.inl ⟨e.strictMono (hrot ▸ Fin.lt_def.mpr (by
      rw [Fin.val_zero]; exact Nat.pos_of_ne_zero fun h ↦ hkr (hrot ▸ Fin.ext h))),
      e.strictMono (Fin.lt_def.mpr (by have := k.isLt; have := Fin.val_ne_of_ne hki; omega))⟩)
/-- `subpolygon C S` (`3 ≤ S.card`) is inscribed iff no two consecutive vertices are omitted. -/
theorem IsStrictlyPosConvex.isInscribedIn_subpolygon_iff {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {S : Finset (Fin n)} (hS : 3 ≤ S.card) :
    IsInscribedIn o (subpolygon C S) C ↔ ∀ i : Fin n, i ∈ S ∨ finRotate n i ∈ S := by
  refine ⟨fun h i ↦ ?_, fun h ↦
    ⟨IsStrictlyPosConvex.subpolygon_isStrictlyPosConvex hC hS, hull_subpolygon_subset C S,
      fun i ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := h.side_contains_vertex i
    rw [subpolygon_apply, IsStrictlyPosConvex.mem_edgeSet_iff_of_eq_vertex hC] at hk
    have hm := Finset.orderEmbOfFin_mem S rfl k; rcases hk with rfl | heq
    · exact Or.inl hm
    · rw [← (finRotate n).apply_symm_apply (S.orderEmbOfFin rfl k), ← heq] at hm; exact Or.inr hm
  · have hmem : ∀ {a : Fin n}, a ∈ S → ∃ k : Fin S.card, S.orderEmbOfFin rfl k = a :=
      fun ha ↦ by rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl] at ha; exact ha
    rcases h i with hi | hi
    · obtain ⟨k, hk⟩ := hmem hi
      exact ⟨k, by rw [subpolygon_apply, hk]; exact C.apply_mem_edgeSet_self ℝ i⟩
    · obtain ⟨k, hk⟩ := hmem hi
      exact ⟨k, by rw [subpolygon_apply, hk]; exact C.apply_finRotate_mem_edgeSet ℝ i⟩
/-- Rotating a vertex-subset polygon `Q` brings it to the order-embedded polygon on `S`. -/
theorem IsStrictlyPosConvex.exists_rotate_eq_subpolygon_of_vertexSet_subset {n m : ℕ}
    {C : Polygon E n} {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o)
    (hQ : Q.IsStrictlyPosConvex o) (hsub : Q.vertexSet ⊆ C.vertexSet)
    {S : Finset (Fin n)} (hS : ∀ k : Fin n, k ∈ S ↔ C k ∈ Q.vertexSet) :
    ∃ (hcard : S.card = m) (r : ℕ),
      ∀ k : Fin m, (Polygon.rotate^[r] Q) k = C (S.orderEmbOfFin hcard k) := by
  classical
  have hm_pos : 0 < m := by have := hQ.three_le; omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  let ch : Fin m → Fin n := fun j ↦ Classical.choose (hsub (Q.apply_mem_vertexSet j))
  have hch : ∀ j : Fin m, C (ch j) = Q j := fun j ↦
    Classical.choose_spec (hsub (Q.apply_mem_vertexSet j))
  have himg : S = Finset.univ.image ch := by
    ext k; simp only [hS, Finset.mem_image, Finset.mem_univ, true_and, mem_vertexSet_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hC.injective ((hch j).trans hj)⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, (hch j).symm.trans (congrArg C hj)⟩⟩
  have hcard : S.card = m := by
    rw [himg, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
      hQ.injective ((hch j₁).symm.trans ((congrArg C h).trans (hch j₂)))), Finset.card_fin]
  obtain ⟨r, hr⟩ := IsStrictlyPosConvex.exists_strictMono_boundaryCoord_rotate hC hQ
    (hsub.trans (C.vertexSet_subset_boundary ℝ))
  let idx : Fin m → Fin n := fun k ↦ ch ((finRotate m)^[r] k)
  have hidx : ∀ k : Fin m, C (idx k) = (Polygon.rotate^[r] Q) k :=
    fun k ↦ by rw [iterate_rotate_apply]; exact hch _
  have hsm : StrictMono idx := fun a b hab ↦ by
    have hlt := hr hab; dsimp only at hlt
    rw [← hidx a, ← hidx b, IsStrictlyPosConvex.boundaryCoord_apply hC,
        IsStrictlyPosConvex.boundaryCoord_apply hC] at hlt
    exact Fin.lt_def.mpr (Nat.cast_lt.mp hlt)
  have hrng : Set.range idx = (S : Set (Fin n)) := by
    ext i; simp only [Set.mem_range, Finset.mem_coe, hS, mem_vertexSet_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨(finRotate m)^[r] k,
        (iterate_rotate_apply Q r k).symm.trans ((hidx k).symm.trans (congrArg C hk))⟩,
      fun ⟨j, hj⟩ ↦ ⟨⟨(j.val + (m - r % m)) % m, Nat.mod_lt _ hm_pos⟩, hC.injective (by
        have hk : (finRotate m)^[r] ⟨(j.val + (m - r % m)) % m, Nat.mod_lt _ hm_pos⟩ = j :=
          Fin.ext (by rw [val_iterate_finRotate]; exact mod_sub_add_cancel hm_pos j.val r j.isLt)
        rw [hidx, iterate_rotate_apply, hk, hj])⟩⟩
  have hfeq : OrderEmbedding.ofStrictMono idx hsm = S.orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique'
    intro a; rw [← Finset.mem_coe, ← hrng]; exact Set.mem_range_self a
  exact ⟨hcard, r, fun k ↦ by rw [← hidx k]; exact congrArg C (congrArg (· k) hfeq)⟩
private lemma nextIn_eq_orderEmb_finRotate {n : ℕ} [NeZero n] (S : Finset (Fin n))
    (hno : ∀ i ∉ S, finRotate n i ∈ S) (k : Fin S.card) :
    (let i := S.orderEmbOfFin rfl k
     if finRotate n i ∈ S then finRotate n i else finRotate n (finRotate n i)) =
      S.orderEmbOfFin rfl (finRotate S.card k) := by
  dsimp only; let e := S.orderEmbOfFin rfl
  have mem_rng : ∀ z ∈ S, ∃ w : Fin S.card, e w = z := fun z hz ↦ by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl] at hz; exact hz
  have hne_n := NeZero.pos n
  by_cases hklast : k.val + 1 < S.card
  · let k' : Fin S.card := ⟨k.val + 1, hklast⟩
    have hlt_ek := e.strictMono (by simp [Fin.lt_def, k'] : k < k')
    have hi_lt_n : (e k).val + 1 < n := by rw [Fin.lt_def] at hlt_ek; have := (e k').isLt; omega
    have hrot_i : finRotate n (e k) = ⟨(e k).val + 1, hi_lt_n⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt hi_lt_n)
    have pick : ∀ z ∈ S, e k < z → z ≤ e k' → z = e k' := fun z hz hiz hzk ↦ by
      obtain ⟨w, rfl⟩ := mem_rng z hz; have := Fin.lt_def.mp (e.strictMono.lt_iff_lt.mp hiz)
      have := Fin.le_def.mp (e.strictMono.le_iff_le.mp hzk)
      have hk'v : k'.val = k.val + 1 := rfl; exact congrArg e (Fin.ext (by rw [hk'v]; omega))
    rw [show finRotate S.card k = k' from Fin.ext (Fin.coe_finRotate_of_add_one_lt hklast)]
    split_ifs with hmem
    · exact pick _ hmem (Fin.lt_def.mpr (by rw [hrot_i]; dsimp only; omega))
        (Fin.le_def.mpr (by rw [hrot_i]; rw [Fin.lt_def] at hlt_ek; dsimp only; omega))
    · have hi1 : (e k).val + 1 < (e k').val := by
        rw [Fin.lt_def] at hlt_ek
        have hne : (e k).val + 1 ≠ (e k').val := fun heq ↦ hmem (by
          rw [hrot_i, show (⟨(e k).val + 1, hi_lt_n⟩ : Fin n) = e k' from Fin.ext heq]
          exact Finset.orderEmbOfFin_mem S rfl k')
        omega
      have hi2 : (e k).val + 2 < n := by have := (e k').isLt; omega
      have hrot2 : finRotate n (finRotate n (e k)) = ⟨(e k).val + 2, hi2⟩ :=
        Fin.ext (by rw [hrot_i, finRotate_val_eq]; simp [Nat.mod_eq_of_lt hi2])
      exact pick _ (hno _ hmem) (Fin.lt_def.mpr (by rw [hrot2]; dsimp only; omega))
        (Fin.le_def.mpr (by rw [hrot2]; dsimp only; omega))
  · have : NeZero S.card := ⟨(Fin.pos k).ne'⟩
    have hS_max : ∀ z ∈ S, z ≤ e k := fun z hz ↦ by
      obtain ⟨x, rfl⟩ := mem_rng z hz
      exact e.strictMono.monotone (Fin.le_def.mpr (by have := x.isLt; have := k.isLt; omega))
    have hS_min : ∀ z ∈ S, e 0 ≤ z := fun z hz ↦ by
      obtain ⟨x, rfl⟩ := mem_rng z hz; exact e.strictMono.monotone (Fin.zero_le x)
    rw [show finRotate S.card k = 0 from Fin.ext (by rw [finRotate_val_eq,
      show k.val + 1 = S.card by have := k.isLt; omega, Nat.mod_self, Fin.val_zero])]
    by_cases hi_last : (e k).val + 1 < n
    · have hrot_i : finRotate n (e k) = ⟨(e k).val + 1, hi_last⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt hi_last)
      have hnot : finRotate n (e k) ∉ S := fun hm' ↦ by
        have := hS_max _ hm'; rw [hrot_i, Fin.le_def] at this; dsimp only at this; omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
      have hi_eq : (e k).val + 1 = n - 1 := by
        by_contra hlt2; have hlt2' : (e k).val + 2 < n := by omega
        have hrot2 : finRotate n (finRotate n (e k)) = ⟨(e k).val + 2, hlt2'⟩ :=
          Fin.ext (by rw [hrot_i, finRotate_val_eq]; simp [Nat.mod_eq_of_lt hlt2'])
        have := hS_max _ (hno _ hnot); rw [hrot2, Fin.le_def] at this; dsimp only at this; omega
      have h0S := hno _ hnot
      rw [show finRotate n (finRotate n (e k)) = 0 from Fin.ext (by
        rw [hrot_i, finRotate_val_eq]; simp [hi_eq, Nat.sub_add_cancel hne_n])] at h0S ⊢
      exact le_antisymm (Fin.zero_le (e 0)) (hS_min 0 h0S)
    · rw [show finRotate n (e k) = 0 from Fin.ext (by rw [finRotate_val_eq,
        show (e k).val + 1 = n by have := (e k).isLt; omega, Nat.mod_self, Fin.val_zero])]
      split_ifs with h0S
      · exact le_antisymm (Fin.zero_le (e 0)) (hS_min 0 h0S)
      · have hn2 : 2 ≤ n := by
          by_contra hn1; exact h0S ((Fin.ext (by have := (e k).isLt; simp; omega) :
            e k = 0) ▸ Finset.orderEmbOfFin_mem S rfl k)
        have hrot0 : finRotate n 0 = ⟨1, by omega⟩ :=
          Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
        have h0_ne : e 0 ≠ 0 := fun h ↦ h0S (h ▸ Finset.orderEmbOfFin_mem S rfl 0)
        have h1_le : (⟨1, by omega⟩ : Fin n) ≤ e 0 := Fin.le_def.mpr (by
          have : (e 0).val ≠ 0 := fun h ↦ h0_ne (Fin.ext h); change 1 ≤ (e 0).val; omega)
        rw [hrot0]; exact (le_antisymm (by rw [← hrot0]; exact hS_min _ (hno 0 h0S)) h1_le).symm
/-- **Subpolygon area decomposition**: if no two consecutive vertices of `C` are omitted from `S`,
then `(subpolygon C S).signedArea o + ∑ i ∈ Sᶜ, cornerTriangleArea o C i = C.signedArea o`. -/
theorem signedArea_subpolygon_add_sum_dropped (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) (S : Finset (Fin n)) (hno : ∀ i ∉ S, finRotate n i ∈ S) :
    (subpolygon C S).signedArea o + ∑ i ∈ Sᶜ, cornerTriangleArea o C i = C.signedArea o := by
  classical
  cases n with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ x.elim0
    subst hS; have h0 : ∑ i ∈ (∅ : Finset (Fin 0))ᶜ, cornerTriangleArea o C i = 0 := by simp
    rw [h0, add_zero, signedArea_of_le_two o (by simp : (∅ : Finset (Fin 0)).card ≤ 2),
      signedArea_zero_vertices]
  | succ m =>
    let f : Fin (m + 1) → Fin (m + 1) → ℝ := fun a b ↦ o.areaForm (C a) (C b)
    let g : Fin (m + 1) → ℝ := fun i ↦ f i (if finRotate (m + 1) i ∈ S then finRotate (m + 1) i
      else finRotate (m + 1) (finRotate (m + 1) i))
    have hC_sa : C.signedArea o = 2⁻¹ * ∑ i : Fin (m + 1), f i (finRotate (m + 1) i) := by
      rw [signedArea_eq_shoelaceAt o 0 C, shoelaceAt_def]; simp [f]
    have hS_sa : (subpolygon C S).signedArea o = 2⁻¹ * ∑ k : Fin S.card,
        f (S.orderEmbOfFin rfl k) (S.orderEmbOfFin rfl (finRotate S.card k)) := by
      rw [signedArea_eq_shoelaceAt o 0 (subpolygon C S), shoelaceAt_def]; simp [f]
    have hS_sum : ∑ k : Fin S.card, f (S.orderEmbOfFin rfl k)
          (S.orderEmbOfFin rfl (finRotate S.card k)) = ∑ i ∈ S, g i :=
      calc _ = ∑ k : Fin S.card, g (S.orderEmbOfFin rfl k) := Finset.sum_congr rfl fun k _ ↦ by
                dsimp [g]; rw [nextIn_eq_orderEmb_finRotate S hno k]
        _ = ∑ i ∈ Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding, g i :=
              (Finset.sum_map _ (S.orderEmbOfFin rfl).toEmbedding g).symm
        _ = ∑ i ∈ S, g i := congrArg (fun T ↦ ∑ i ∈ T, g i) (by ext x; simp)
    let A := S.filter (fun i ↦ finRotate (m + 1) i ∈ S)
    let B := S.filter (fun i ↦ finRotate (m + 1) i ∉ S)
    have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hAB_union : A ∪ B = S := Finset.filter_union_filter_not_eq _ S
    have hB_eq : B = Sᶜ.image (finRotate (m + 1)).symm := by
      ext i; simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_compl]
      refine ⟨fun ⟨_, hni⟩ ↦ ⟨finRotate (m + 1) i, hni, (finRotate (m + 1)).symm_apply_apply i⟩,
        fun ⟨j, hj, heq⟩ ↦ ?_⟩
      subst heq; exact ⟨by by_contra hn; exact hj ((finRotate (m + 1)).apply_symm_apply j ▸
        hno _ hn), by rwa [(finRotate (m + 1)).apply_symm_apply]⟩
    have hS_split : ∑ i ∈ S, g i = (∑ i ∈ A, f i (finRotate (m + 1) i)) +
        ∑ j ∈ Sᶜ, f ((finRotate (m + 1)).symm j) (finRotate (m + 1) j) := by
      nth_rw 1 [← hAB_union]; rw [Finset.sum_union hAB_disj]; congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ by
          simp only [g, (Finset.mem_filter.mp hi).2, ↓reduceIte]
      · rw [hB_eq, Finset.sum_image (fun _ _ _ _ h ↦ (finRotate (m + 1)).symm.injective h)]
        exact Finset.sum_congr rfl fun j hj ↦ by
          simp only [g, (finRotate (m + 1)).apply_symm_apply, Finset.mem_compl.mp hj, ↓reduceIte]
    have hC_split : ∑ i : Fin (m + 1), f i (finRotate (m + 1) i) =
        (∑ i ∈ A, f i (finRotate (m + 1) i)) +
          ∑ j ∈ Sᶜ, (f ((finRotate (m + 1)).symm j) j + f j (finRotate (m + 1) j)) := by
      rw [← Finset.sum_add_sum_compl S (fun i ↦ f i (finRotate (m + 1) i))]
      nth_rw 1 [← hAB_union]; rw [Finset.sum_union hAB_disj, add_assoc]; congr 1
      rw [hB_eq, Finset.sum_image (fun _ _ _ _ h ↦ (finRotate (m + 1)).symm.injective h),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(finRotate (m + 1)).apply_symm_apply]
    have htri : ∀ j : Fin (m + 1), f ((finRotate (m + 1)).symm j) (finRotate (m + 1) j) +
        2 * cornerTriangleArea o C j =
        f ((finRotate (m + 1)).symm j) j + f j (finRotate (m + 1) j) := fun j ↦ by
      rw [cornerTriangleArea_def]; dsimp only [f]
      rw [show 2 * ((1 / 2 : ℝ) * o.areaForm (C j -ᵥ C ((finRotate (m + 1)).symm j))
          (C (finRotate (m + 1) j) -ᵥ C j)) =
          o.areaForm (C j - C ((finRotate (m + 1)).symm j)) (C (finRotate (m + 1) j) - C j) by
          simp only [vsub_eq_sub]; ring]
      simp only [map_sub, LinearMap.sub_apply, o.areaForm_apply_self]; ring
    rw [hS_sa, hS_sum, hS_split, hC_sa, hC_split]
    have hsum_tri : (∑ j ∈ Sᶜ, f ((finRotate (m + 1)).symm j) (finRotate (m + 1) j)) +
        2 * ∑ j ∈ Sᶜ, cornerTriangleArea o C j =
        ∑ j ∈ Sᶜ, (f ((finRotate (m + 1)).symm j) j + f j (finRotate (m + 1) j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ htri j
    linarith

end BoundaryOrdering
/-! ### Section 6: Degeneracy for `n ≤ 4` -/
section Degeneracy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
/-- A `3`-gon is strictly positively convex iff its signed area is strictly positive. -/
theorem isStrictlyPosConvex_three_iff_signedArea_pos {o : Orientation ℝ E (Fin 2)}
    {Q : Polygon E 3} : Q.IsStrictlyPosConvex o ↔ 0 < Q.signedArea o := by
  refine ⟨fun h ↦ h.signedArea_pos, fun hpos ↦ ?_⟩
  have hnd := (Q.signedArea_three_ne_zero_iff_hasNondegenerateVertices o).mp hpos.ne'
  rw [← Q.toTriangle_toPolygon hnd] at hpos ⊢
  exact ((Q.toTriangle ℝ hnd).toPolygon_isStrictlyPosConvex_iff o).mpr hpos
private lemma min_half_div_mul_lt {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    let t := min (1 / 2) (ε / (2 * A)); 0 < t ∧ t < 1 ∧ t * A < ε := by
  intro t; exact ⟨lt_min (by norm_num) (div_pos hε (by positivity)),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num),
    calc t * A ≤ (ε / (2 * A)) * A := mul_le_mul_of_nonneg_right (min_le_right _ _) hA.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε⟩
/-- For any strictly positively convex `n`-gon `C` with `n ≤ 4`, `minInscribedArea o C = 0`. -/
theorem IsStrictlyPosConvex.minInscribedArea_eq_zero_of_le_four {o : Orientation ℝ E (Fin 2)}
    {n : ℕ} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : n ≤ 4) :
    minInscribedArea o C = 0 := by
  have hn3 := hC.three_le
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (minInscribedArea_nonneg o C)
  rw [zero_add]; interval_cases n
  · let A := C.signedArea o; obtain ⟨ht0, ht1, hlt⟩ := min_half_div_mul_lt hC.signedArea_pos hε
    let t := min (1 / 2) (ε / (2 * A)); let Q : Polygon E 3 := ⟨![C 0, C 1, C.edgePath ℝ 1 t]⟩
    have hQ_sa : Q.signedArea o = t * A := by
      have hq2 : C.edgePath ℝ 1 t -ᵥ C 0 = (C 1 -ᵥ C 0) + t • (C 2 -ᵥ C 1) := by
        change AffineMap.lineMap (C 1) (C 2) t - C 0 = (C 1 - C 0) + t • (C 2 - C 1)
        rw [AffineMap.lineMap_apply_module]; module
      rw [signedArea_three, show Q 0 = C 0 from rfl, show Q 1 = C 1 from rfl,
        show Q 2 = C.edgePath ℝ 1 t from rfl, hq2, map_add, o.areaForm_apply_self, zero_add,
        map_smul, smul_eq_mul, show C 2 -ᵥ C 1 = (C 2 -ᵥ C 0) - (C 1 -ᵥ C 0) from
          (vsub_sub_vsub_cancel_right _ _ _).symm, map_sub, o.areaForm_apply_self, sub_zero,
        show A = 2⁻¹ * o.areaForm (C 1 -ᵥ C 0) (C 2 -ᵥ C 0) from signedArea_three o C]; ring
    refine lt_of_le_of_lt (minInscribedArea_le ⟨isStrictlyPosConvex_three_iff_signedArea_pos.mpr
      (by rw [hQ_sa]; exact mul_pos ht0 hC.signedArea_pos), ?_, ?_⟩) (hQ_sa ▸ hlt)
    · rw [hull_def]; refine convexHull_min ?_ (C.convex_hull ℝ); rintro _ ⟨j, rfl⟩; fin_cases j
      exacts [C.apply_mem_hull ℝ 0, C.apply_mem_hull ℝ 1,
        C.edgeSet_subset_hull ℝ 1 (C.edgePath_mem_edgeSet 1 ⟨ht0.le, ht1.le⟩)]
    · intro i; fin_cases i
      exacts [⟨0, C.apply_mem_edgeSet_self ℝ 0⟩, ⟨1, C.apply_mem_edgeSet_self ℝ 1⟩,
        ⟨0, by change C 0 ∈ C.edgeSet ℝ 2; rw [← show finRotate 3 2 = 0 by decide]
               exact C.apply_finRotate_mem_edgeSet ℝ 2⟩]
  · let A : ℝ := 2⁻¹ * o.areaForm (C 1 -ᵥ C 0) (C 2 -ᵥ C 0)
    have hA_pos : 0 < A := by
      have hm := hC.vertex_mem_openEdgeHalfPlane 0 2 (by decide)
        (by rw [show finRotate 4 0 = 1 by decide]; decide)
      rw [mem_openEdgeHalfPlane_iff, edgeVec_def, show finRotate 4 0 = 1 by decide] at hm
      exact mul_pos (by positivity) hm
    obtain ⟨ht0, ht1, hlt⟩ := min_half_div_mul_lt hA_pos hε
    let t := min (1 / 2) (ε / (2 * A)); let Q : Polygon E 3 := ⟨![C 0, C.edgePath ℝ 0 t, C 2]⟩
    have hQ_sa : Q.signedArea o = t * A := by
      have hq1 : C.edgePath ℝ 0 t -ᵥ C 0 = t • (C 1 -ᵥ C 0) := by
        change AffineMap.lineMap (C 0) (C 1) t - C 0 = t • (C 1 - C 0)
        rw [AffineMap.lineMap_apply_module]; module
      rw [signedArea_three, show Q 0 = C 0 from rfl, show Q 1 = C.edgePath ℝ 0 t from rfl,
        show Q 2 = C 2 from rfl, hq1, map_smul, LinearMap.smul_apply, smul_eq_mul]
      dsimp only [A]; ring
    refine lt_of_le_of_lt (minInscribedArea_le ⟨isStrictlyPosConvex_three_iff_signedArea_pos.mpr
      (by rw [hQ_sa]; exact mul_pos ht0 hA_pos), ?_, ?_⟩) (hQ_sa ▸ hlt)
    · rw [hull_def]; refine convexHull_min ?_ (C.convex_hull ℝ); rintro _ ⟨j, rfl⟩; fin_cases j
      exacts [C.apply_mem_hull ℝ 0,
        C.edgeSet_subset_hull ℝ 0 (C.edgePath_mem_edgeSet 0 ⟨ht0.le, ht1.le⟩),
        C.apply_mem_hull ℝ 2]
    · intro i; fin_cases i
      exacts [⟨0, C.apply_mem_edgeSet_self ℝ 0⟩,
        ⟨2, by change C 2 ∈ C.edgeSet ℝ 1; rw [← show finRotate 4 1 = 2 by decide]
               exact C.apply_finRotate_mem_edgeSet ℝ 1⟩,
        ⟨2, C.apply_mem_edgeSet_self ℝ 2⟩,
        ⟨0, by change C 0 ∈ C.edgeSet ℝ 3; rw [← show finRotate 4 3 = 0 by decide]
               exact C.apply_finRotate_mem_edgeSet ℝ 3⟩]
end Degeneracy
end Papers.arxiv_2101_03061
