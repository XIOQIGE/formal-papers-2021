module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterParity
public import Papers.arxiv_2101_03061.PerimeterRegular

/-!
# Even-`n` Boundary Corollary and Structural Summary of Section 3.1

Formalizes the even-`n` boundary corollary (lines 340–341) showing that whenever an even-`n`
convex `n`-gon (`5 ≤ n`) admits a minimum-perimeter inscribed polygon with `cyclicSeq C Q = NN...N`,
passing to an endpoint of the valid unfolded-orbit interval `Ioo a b` yields a minimum-perimeter
inscribed polygon `Q'` whose cyclic sequence is not `NN...N`.

Transitively re-exports `PerimeterReflection`, `PerimeterUnfolding`, `PerimeterOrbits`,
`PerimeterParity`, and `PerimeterRegular`.

## Main declarations

* `exists_minPerimeter_ne_allUnused_of_even`: if `Even n` (`5 ≤ n`) and there exists a
  minimum-perimeter inscribed polygon with `cyclicSeq C Q = allUnusedSeq n`, then there also
  exists a minimum-perimeter inscribed polygon `Q'` with `cyclicSeq C Q' ≠ allUnusedSeq n`.

## Source correspondence

* `arxiv_re_revised.tex` (``,
  lines 340–341): `exists_minPerimeter_ne_allUnused_of_even`.
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2101_03061

section EvenBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

private lemma finRotate_val_eq_bd {n : ℕ} [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [show x = Fin.last m from Fin.ext (by have := x.isLt; simp; omega), finRotate_last]; simp

private lemma val_iterate_finRotate_bd {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
      rw [Function.iterate_succ_apply', finRotate_val_eq_bd, ih, Nat.mod_add_mod, add_assoc]

private lemma iterate_finRotate_zero_eq_bd {n : ℕ} [NeZero n] (k : Fin n) :
    (finRotate n)^[k.val] (0 : Fin n) = k :=
  Fin.ext (by rw [val_iterate_finRotate_bd, Fin.val_zero, zero_add, Nat.mod_eq_of_lt k.isLt])

private lemma iterate_rotate_apply_bd {P : Type*} {m : ℕ} (Q : Polygon P m) (r : ℕ) (k : Fin m) :
    (Polygon.rotate^[r] Q) k = Q ((finRotate m)^[r] k) := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, rotate_apply, Function.iterate_succ_apply']

private lemma areaForm_edgeVec_openEdge_next_pos_bd {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (e : Fin n) {x : E}
    (hx : x ∈ openEdgeSet C (finRotate n e)) :
    0 < o.areaForm (C.edgeVec e) (x - C e) := by
  obtain ⟨s, ⟨hs0, -⟩, hse⟩ := (mem_openEdgeSet_iff_mem_edgePath C _).mp hx
  have hsub : x - C e = (1 - s) • (C (finRotate n e) - C e) +
      s • (C (finRotate n (finRotate n e)) - C e) := by
    rw [← hse]; change AffineMap.lineMap _ _ s - C e = _
    rw [AffineMap.lineMap_apply_module]; module
  rw [edgeVec_def, vsub_eq_sub, hsub, map_add, map_smul, map_smul, o.areaForm_apply_self,
    smul_zero, zero_add, smul_eq_mul]
  have hpos := hC.areaForm_edgeVec_pos e
  rw [edgeVec_def, edgeVec_def, vsub_eq_sub, vsub_eq_sub] at hpos
  rw [show C (finRotate n (finRotate n e)) - C e =
      (C (finRotate n (finRotate n e)) - C (finRotate n e)) + (C (finRotate n e) - C e) by abel,
    map_add, o.areaForm_apply_self, add_zero]
  exact mul_pos hs0 hpos

private lemma mem_edgeSet_of_mem_boundary_of_areaForm_eq_zero {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (i : Fin n) {x : E} (hx : x ∈ C.boundary ℝ)
    (hzero : o.areaForm (C.edgeVec i) (x - C i) = 0) : x ∈ C.edgeSet ℝ i := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  by_cases hji : j = i
  · exact hji ▸ hj
  · rw [edgeSet_eq_image_edgePath] at hj; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hj
    have hsub : C.edgePath ℝ j t - C i =
        (1 - t) • (C j - C i) + t • (C (finRotate n j) - C i) := by
      change AffineMap.lineMap _ _ t - C i = _; rw [AffineMap.lineMap_apply_module]; module
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hzero
    have h1 : 0 ≤ o.areaForm (C.edgeVec i) (C j - C i) :=
      mem_closedEdgeHalfPlane_iff.mp (hC.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i j)
    have h2 : 0 ≤ o.areaForm (C.edgeVec i) (C (finRotate n j) - C i) :=
      mem_closedEdgeHalfPlane_iff.mp
        (hC.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i (finRotate n j))
    have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hprod1 : (1 - t) * o.areaForm (C.edgeVec i) (C j - C i) = 0 := by nlinarith
    have hprod2 : t * o.areaForm (C.edgeVec i) (C (finRotate n j) - C i) = 0 := by nlinarith
    by_cases ht_eq0 : t = 0
    · subst ht_eq0; simp only [sub_zero, one_mul] at hprod1
      have hmem_pair : j = i ∨ j = finRotate n i := by
        by_contra hnot; push Not at hnot
        have hpos := mem_openEdgeHalfPlane_iff.mp
          (hC.vertex_mem_openEdgeHalfPlane i j hnot.1 hnot.2)
        rw [vsub_eq_sub] at hpos; linarith
      rcases hmem_pair with rfl | rfl
      · exact (hji rfl).elim
      · simpa [edgePath] using C.apply_finRotate_mem_edgeSet ℝ i
    · by_cases ht_eq1 : t = 1
      · subst ht_eq1; simp only [one_mul] at hprod2
        have hmem_pair : finRotate n j = i ∨ finRotate n j = finRotate n i := by
          by_contra hnot; push Not at hnot
          have hpos := mem_openEdgeHalfPlane_iff.mp
            (hC.vertex_mem_openEdgeHalfPlane i (finRotate n j) hnot.1 hnot.2)
          rw [vsub_eq_sub] at hpos; linarith
        rcases hmem_pair with h | h
        · simpa [edgePath, h] using C.apply_mem_edgeSet_self ℝ i
        · exact (hji ((finRotate n).injective h)).elim
      · have h1z : o.areaForm (C.edgeVec i) (C j - C i) = 0 :=
          (mul_eq_zero.mp hprod1).resolve_left (sub_ne_zero.mpr (Ne.symm ht_eq1))
        have h2z : o.areaForm (C.edgeVec i) (C (finRotate n j) - C i) = 0 :=
          (mul_eq_zero.mp hprod2).resolve_left ht_eq0
        have hp1 : j = i ∨ j = finRotate n i := by
          by_contra hnot; push Not at hnot
          have hpos := mem_openEdgeHalfPlane_iff.mp
            (hC.vertex_mem_openEdgeHalfPlane i j hnot.1 hnot.2)
          rw [vsub_eq_sub] at hpos; linarith
        have hp2 : finRotate n j = i ∨ finRotate n j = finRotate n i := by
          by_contra hnot; push Not at hnot
          have hpos := mem_openEdgeHalfPlane_iff.mp
            (hC.vertex_mem_openEdgeHalfPlane i (finRotate n j) hnot.1 hnot.2)
          rw [vsub_eq_sub] at hpos; linarith
        rcases hp1 with rfl | rfl
        · exact (hji rfl).elim
        · rcases hp2 with h | h
          · have : NeZero n := ⟨by have := hC.three_le; omega⟩
            have hv := congrArg Fin.val h
            rw [finRotate_val_eq_bd, finRotate_val_eq_bd, Nat.mod_add_mod] at hv
            have hi := i.isLt; have hn3 := hC.three_le
            have : (i.val + 2) % n = i.val := by simpa [add_assoc] using hv
            by_cases hlt : i.val + 2 < n
            · rw [Nat.mod_eq_of_lt hlt] at this; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
          · exact (hji ((finRotate n).injective h)).elim

private lemma isStrictlyPosConvex_of_strictMono_boundaryCoord_of_no_three_on_edge {n m : ℕ}
    {C : Polygon E n} {P : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hm : 3 ≤ m)
    (hbd : ∀ j : Fin m, P j ∈ C.boundary ℝ)
    (hsm : StrictMono (fun j : Fin m ↦ boundaryCoord C (P j)))
    (hno3 : ∀ i : Fin n, ∀ a b c : Fin m, a ≠ b → b ≠ c → a ≠ c →
      ¬(P a ∈ C.edgeSet ℝ i ∧ P b ∈ C.edgeSet ℝ i ∧ P c ∈ C.edgeSet ℝ i)) :
    P.IsStrictlyPosConvex o := by
  have : NeZero n := ⟨by have := hC.three_le; omega⟩
  have : NeZero m := ⟨by omega⟩
  refine ⟨hm, fun a c hca hcr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  set b := finRotate m a
  have hab : a ≠ b := fun h ↦ by
    have hv := congrArg Fin.val h.symm
    rw [finRotate_val_eq_bd] at hv; have ha := a.isLt
    by_cases hlt : a.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show a.val + 1 = m by omega, Nat.mod_self] at hv; omega
  have hbc : b ≠ c := hcr.symm
  have hnonneg : 0 ≤ o.areaForm (P b - P a) (P c - P a) := by
    let ta := boundaryCoord C (P a)
    let tb := boundaryCoord C (P b)
    let tc := boundaryCoord C (P c)
    let tb' := if ta ≤ tb then tb else tb + n
    let tc' := if ta ≤ tc then tc else tc + n
    have hta_m := boundaryCoord_mem_Ico C (hbd a)
    have htb_m := boundaryCoord_mem_Ico C (hbd b)
    have htc_m := boundaryCoord_mem_Ico C (hbd c)
    have hord : ta ≤ tb' ∧ tb' ≤ tc' ∧ tc' ≤ ta + n := by
      have ha_lt := a.isLt; have hc_lt := c.isLt
      by_cases hal : a.val + 1 < m
      · have hbv : b.val = a.val + 1 := Fin.coe_finRotate_of_add_one_lt hal
        have hab_lt : a < b := Fin.lt_def.mpr (by omega)
        have htb_ge : ta ≤ tb := (hsm hab_lt).le
        have htb'_eq : tb' = tb := by dsimp only [tb']; simp only [htb_ge, ↓reduceIte]
        by_cases hca_lt : a < c
        · have hbc_lt : b < c := Fin.lt_def.mpr (by
            have : c.val ≠ b.val := fun h ↦ hcr (Fin.ext h)
            have := Fin.lt_def.mp hca_lt; omega)
          have htc_ge : ta ≤ tc := (hsm hca_lt).le
          have htc'_eq : tc' = tc := by dsimp only [tc']; simp only [htc_ge, ↓reduceIte]
          exact ⟨by linarith, by rw [htb'_eq, htc'_eq]; exact (hsm hbc_lt).le,
            by rw [htc'_eq]; linarith [htc_m.2, hta_m.1]⟩
        · have hca_lt' : c < a := lt_of_le_of_ne (not_lt.mp hca_lt) hca
          have htc_lt : tc < ta := hsm hca_lt'
          have htc_not : ¬ta ≤ tc := not_le.mpr htc_lt
          have htc'_eq : tc' = tc + n := by dsimp only [tc']; simp only [htc_not, ↓reduceIte]
          exact ⟨by linarith, by rw [htb'_eq, htc'_eq]; linarith [htb_m.2, htc_m.1],
            by rw [htc'_eq]; linarith⟩
      · have hb0 : b = 0 := Fin.ext (by rw [finRotate_val_eq_bd, show a.val + 1 = m by omega,
          Nat.mod_self, Fin.val_zero])
        have hba_lt : b < a := Fin.lt_def.mpr (by rw [hb0, Fin.val_zero]; omega)
        have hca_lt : c < a := Fin.lt_def.mpr (by
          have : c.val ≠ a.val := Fin.val_ne_of_ne hca; omega)
        have hbc_lt : b < c := Fin.lt_def.mpr (by
          have : c.val ≠ 0 := fun h ↦ hcr (hb0 ▸ Fin.ext h); rw [hb0, Fin.val_zero]; omega)
        have htb_not : ¬ta ≤ tb := not_le.mpr (hsm hba_lt)
        have htc_not : ¬ta ≤ tc := not_le.mpr (hsm hca_lt)
        have htb'_eq : tb' = tb + n := by dsimp only [tb']; simp only [htb_not, ↓reduceIte]
        have htc'_eq : tc' = tc + n := by dsimp only [tc']; simp only [htc_not, ↓reduceIte]
        rw [htb'_eq, htc'_eq]
        exact ⟨by linarith [hta_m.2, htb_m.1], by linarith [hsm hbc_lt], by linarith⟩
    have hbp := IsStrictlyPosConvex.areaForm_boundaryParam_sub_nonneg hC hord.1 hord.2.1 hord.2.2
    have hpa : C.boundaryParam ta = P a := boundaryParam_boundaryCoord C (hbd a)
    have hpb : C.boundaryParam tb' = P b := by
      dsimp only [tb']; split_ifs
      · exact boundaryParam_boundaryCoord C (hbd b)
      · rw [C.periodic_boundaryParam]; exact boundaryParam_boundaryCoord C (hbd b)
    have hpc : C.boundaryParam tc' = P c := by
      dsimp only [tc']; split_ifs
      · exact boundaryParam_boundaryCoord C (hbd c)
      · rw [C.periodic_boundaryParam]; exact boundaryParam_boundaryCoord C (hbd c)
    rwa [hpa, hpb, hpc, vsub_eq_sub, vsub_eq_sub] at hbp
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hzero' : o.areaForm (P b - P a) (P c - P a) = 0 := hzero.symm
  have hba_ne : P b - P a ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (hsm.injective (by rw [h])).symm
  have hca_ne : P c - P a ≠ 0 := sub_ne_zero.mpr fun h ↦ hca (hsm.injective (by rw [h]))
  have hcb_ne : P c - P b ≠ 0 := sub_ne_zero.mpr fun h ↦ hbc (hsm.injective (by rw [h])).symm
  set t := ⟪P b - P a, P c - P a⟫ / ‖P b - P a‖ ^ 2
  have hcol : P c - P a = t • (P b - P a) := by
    have hpyth := o.inner_sq_add_areaForm_sq (P b - P a) ((P c - P a) - t • (P b - P a))
    have h2n : ‖P b - P a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hba_ne)
    have hi : ⟪P b - P a, (P c - P a) - t • (P b - P a)⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp only [t]; field_simp [h2n]; ring
    have ha' : o.areaForm (P b - P a) ((P c - P a) - t • (P b - P a)) = 0 := by
      rw [map_sub, map_smul, hzero', o.areaForm_apply_self, smul_zero, sub_zero]
    rw [hi, ha'] at hpyth; simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hpyth
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hpyth.symm).resolve_left h2n)))
  have ht0 : t ≠ 0 := fun h ↦ hca_ne (by rw [hcol, h, zero_smul])
  have ht1 : t ≠ 1 := fun h ↦ hcb_ne (by
    rw [show P c - P b = (P c - P a) - (P b - P a) by abel, hcol, h, one_smul, sub_self])
  have hmid_contra : ∀ {x y z : Fin m}, x ≠ y → y ≠ z → x ≠ z →
      ∀ {s : ℝ}, 0 < s → s < 1 → P y = (1 - s) • P x + s • P z → False := by
    intro x y z hxy hyz hxz s hs0 hs1 hy_eq
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hbd y)
    have hy0 : o.areaForm (C.edgeVec i) (P y - C i) = 0 := by
      rw [edgeSet_eq_image_edgePath] at hi; obtain ⟨r, -, hr⟩ := hi
      rw [← hr, show C.edgePath ℝ i r - C i = r • C.edgeVec i by
        change AffineMap.lineMap _ _ r - C i = _
        rw [AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]; module,
        map_smul, o.areaForm_apply_self, smul_zero]
    have hxs : 0 ≤ o.areaForm (C.edgeVec i) (P x - C i) :=
      mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane
        hC.isWeaklyPosConvex (C.boundary_subset_hull ℝ (hbd x))) i)
    have hzs : 0 ≤ o.areaForm (C.edgeVec i) (P z - C i) :=
      mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane
        hC.isWeaklyPosConvex (C.boundary_subset_hull ℝ (hbd z))) i)
    have hy_sub : P y - C i = (1 - s) • (P x - C i) + s • (P z - C i) := by
      rw [hy_eq]; module
    rw [hy_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hy0
    have hx0 : o.areaForm (C.edgeVec i) (P x - C i) = 0 := by nlinarith
    have hz0 : o.areaForm (C.edgeVec i) (P z - C i) = 0 := by nlinarith
    exact hno3 i x y z hxy hyz hxz
      ⟨mem_edgeSet_of_mem_boundary_of_areaForm_eq_zero hC i (hbd x) hx0, hi,
       mem_edgeSet_of_mem_boundary_of_areaForm_eq_zero hC i (hbd z) hz0⟩
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · refine hmid_contra hab.symm hca.symm hbc (s := 1 / (1 - t))
      (div_pos one_pos (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)) ?_
    have hden : 1 - t ≠ 0 := by linarith
    have hc1 : 1 - 1 / (1 - t) = (-t) / (1 - t) := by field_simp [hden]; ring
    rw [hc1]
    have hlin : (1 - t) • P a = (-t) • P b + P c := by
      have : P c = P a + t • (P b - P a) := by rw [← hcol]; abel
      rw [this]; module
    have hsc := congrArg ((1 - t)⁻¹ • ·) hlin
    rw [smul_smul, inv_mul_cancel₀ hden, one_smul, smul_add, smul_smul] at hsc
    rw [hsc, show (-t) / (1 - t) = (1 - t)⁻¹ * (-t) by field_simp [hden],
      show (1 : ℝ) / (1 - t) = (1 - t)⁻¹ by field_simp [hden]]
  · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
    · refine hmid_contra hca.symm hbc.symm hab ht_pos ht_lt1 ?_
      have : P c = P a + t • (P b - P a) := by rw [← hcol]; abel
      rw [this]; module
    · refine hmid_contra hab hbc hca.symm (s := 1 / t)
        (div_pos one_pos ht_pos) ((div_lt_one ht_pos).mpr ht_gt1) ?_
      have hlin : t • P b = (t - 1) • P a + P c := by
        have : P c = P a + t • (P b - P a) := by rw [← hcol]; abel
        rw [this]; module
      have hsc := congrArg (t⁻¹ • ·) hlin
      rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, smul_add, smul_smul] at hsc
      rw [hsc, show 1 - 1 / t = t⁻¹ * (t - 1) by field_simp [ht_pos.ne'],
        show (1 : ℝ) / t = t⁻¹ by field_simp [ht_pos.ne']]

/-- **Even-`n` boundary corollary** (lines 340–341): if `Even n` and there exists a
minimum-perimeter inscribed polygon with `cyclicSeq C Q = allUnusedSeq n`, then by passing to an
endpoint of the valid interval `Ioo a b`, there also exists a minimum-perimeter inscribed polygon
`Q'` with `cyclicSeq C Q' ≠ allUnusedSeq n`. -/
theorem exists_minPerimeter_ne_allUnused_of_even {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (heven : Even n)
    (hex : ∃ (m : ℕ) (Q : Polygon E m),
      IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n) :
    ∃ (m' : ℕ) (Q' : Polygon E m'),
      IsMinPerimeterInscribed o C Q' ∧ cyclicSeq C Q' ≠ allUnusedSeq n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, b, ha0, hab, hb1, hIoo, hfam⟩ := rem_evenn hC hn heven hex
  set τ₀ := (a + b) / 2
  have hτ₀ : τ₀ ∈ Ioo a b := ⟨by dsimp only [τ₀]; linarith, by dsimp only [τ₀]; linarith⟩
  obtain ⟨Q₀, hOrb₀, hQ₀, -⟩ := hfam τ₀ hτ₀
  have hLu : (fullUnfoldReflect C).linear (C.edgeVec 0) = C.edgeVec 0 :=
    (unfold_parity_dichotomy hC hn hQ₀ hOrb₀).2 heven
  have hv_const : ∀ τ : ℝ, unfoldVec C τ = unfoldVec C τ₀ := fun τ ↦ by
    rw [unfoldVec_eq_affine, unfoldVec_eq_affine, hLu, sub_self, smul_zero, smul_zero]
  obtain ⟨htr₀, -, hmono₀, -⟩ := orbit_params_of_isUnfoldedOrbit hC (by omega) hOrb₀
  have htr : ∀ τ : ℝ, ∀ r : Fin n, o.areaForm (unfoldEdgeVec C r.val) (unfoldVec C τ) ≠ 0 :=
    fun τ r ↦ by rw [hv_const τ]; exact htr₀ r
  have hcont_p0 : Continuous (startPoint C) := by
    have : startPoint C = fun τ ↦ C 0 + τ • C.edgeVec 0 := funext (startPoint_eq_add_smul C)
    rw [this]; exact continuous_const.add (continuous_id.smul continuous_const)
  have hcont_ps : Continuous (unfoldedEndPoint C) := by
    have : unfoldedEndPoint C = fun τ ↦ fullUnfoldReflect C (startPoint C τ) :=
      funext (unfoldedEndPoint_def C)
    rw [this]; exact (fullUnfoldReflect C).continuous.comp hcont_p0
  have hcont_af : ∀ (u : E) (f : ℝ → E), Continuous f → Continuous (fun τ ↦ o.areaForm u (f τ)) :=
    fun u f hf ↦ by
      have : (fun τ ↦ o.areaForm u (f τ)) = fun τ ↦ ⟪o.rightAngleRotation u, f τ⟫ :=
        funext fun τ ↦ (o.inner_rightAngleRotation_left u (f τ)).symm
      rw [this]; exact continuous_const.inner hf
  have hlim_le : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
      (∀ τ ∈ Ioo a b, f τ < g τ) → f b ≤ g b := fun hf hg hlt ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hg hf) b hgt
    set τ := max ((a + b) / 2) (b - δ / 2)
    have hτ_mem : τ ∈ Ioo a b := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      max_lt (by linarith) (by linarith)⟩
    have hτ_ball : τ ∈ Metric.ball b δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right ((a + b) / 2) (b - δ / 2)],
        by linarith [hτ_mem.2]⟩
    have h1 := hlt τ hτ_mem
    have h2 : _ < _ := hball hτ_ball
    linarith
  have hcont_sfun : ∀ r : Fin n, 1 ≤ r.val → Continuous (orbitSfun o C r.val) := fun r _ ↦ by
    have hfun : orbitSfun o C r.val = fun τ ↦
        -(o.areaForm (unfoldVec C τ₀) (unfoldVert C r.val - unfoldedEndPoint C τ) /
          o.areaForm (unfoldVec C τ₀) (unfoldEdgeVec C r.val)) :=
      funext fun τ ↦ by simp only [orbitSfun_def, hv_const]
    rw [hfun]
    exact ((hcont_af _ _ (continuous_const.sub hcont_ps)).div_const _).neg
  have hcont_lam : ∀ r : ℕ, r ≤ n → Continuous (orbitLam o C r) := fun r _ ↦ by
    by_cases hr0 : r = 0
    · subst hr0; have : orbitLam o C 0 = fun _ ↦ 0 := funext fun _ ↦ by simp [orbitLam_def]
      rw [this]; exact continuous_const
    · by_cases hrn : r < n
      · have hfun : orbitLam o C r = fun τ ↦
            o.areaForm (unfoldEdgeVec C r) (unfoldVert C r - unfoldedEndPoint C τ) /
              o.areaForm (unfoldEdgeVec C r) (unfoldVec C τ₀) :=
          funext fun τ ↦ by simp [orbitLam_def, hr0, hrn, hv_const]
        rw [hfun]; exact (hcont_af _ _ (continuous_const.sub hcont_ps)).div_const _
      · have : orbitLam o C r = fun _ ↦ 1 := funext fun _ ↦ by simp [orbitLam_def, hr0, hrn]
        rw [this]; exact continuous_const
  have hs_Icc : ∀ r : Fin n, 1 ≤ r.val → orbitSfun o C r.val b ∈ Icc (0 : ℝ) 1 := fun r hr1 ↦
    ⟨hlim_le continuous_const (hcont_sfun r hr1) fun τ hτ ↦ by
        obtain ⟨Q, hOrb, -, -⟩ := hfam τ hτ
        exact ((orbit_params_of_isUnfoldedOrbit hC (by omega) hOrb).2.1 r hr1).1,
     hlim_le (hcont_sfun r hr1) continuous_const fun τ hτ ↦ by
        obtain ⟨Q, hOrb, -, -⟩ := hfam τ hτ
        exact ((orbit_params_of_isUnfoldedOrbit hC (by omega) hOrb).2.1 r hr1).2⟩
  have hlam_mono : ∀ r : Fin n, orbitLam o C r.val b ≤ orbitLam o C (r.val + 1) b := fun r ↦
    hlim_le (hcont_lam r.val r.isLt.le) (hcont_lam (r.val + 1) r.isLt) fun τ hτ ↦ by
      obtain ⟨Q, hOrb, -, -⟩ := hfam τ hτ
      exact (orbit_params_of_isUnfoldedOrbit hC (by omega) hOrb).2.2.1 r
  let p : Fin n → E := fun k ↦ orbitPoly o C b k
  have hp_edge : ∀ k : Fin n, p k ∈ C.edgeSet ℝ k := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simp only [p, orbitPoly_def, ↓reduceIte, startPoint_def]
      exact C.edgePath_mem_edgeSet 0 ⟨by linarith, hb1⟩
    · simp only [p, orbitPoly_def, hk0, ↓reduceIte]
      have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      exact C.edgePath_mem_edgeSet k (hs_Icc k hk1)
  have hsign_eq : ∀ (τ : ℝ) (r : Fin n),
      (orbitLam o C (r.val + 1) τ - orbitLam o C r.val τ) *
          o.areaForm (unfoldEdgeVec C r.val) (unfoldVec C τ₀) =
        (-1 : ℝ) ^ (n - 1 - r.val) *
          o.areaForm (C.edgeVec r) (orbitPoly o C τ (finRotate n r) - C r) := fun τ r ↦ by
    have hstep := orbitPoly_step_diff (fun k _ ↦ htr τ k) r.isLt
    rw [Function.iterate_succ_apply', iterate_finRotate_zero_eq_bd, hv_const τ] at hstep
    have harea := o.areaForm_comp_linearMap (suffixUnfold C r.val).linear.toLinearMap
      (C.edgeVec r) (orbitPoly o C τ (finRotate n r) - orbitPoly o C τ r)
    have hev : (suffixUnfold C r.val).linear (C.edgeVec r) = unfoldEdgeVec C r.val := by
      rw [unfoldEdgeVec_def, iterate_finRotate_zero_eq_bd]
    have hdet : LinearMap.det (suffixUnfold C r.val).linear.toLinearMap =
        (-1 : ℝ) ^ (n - 1 - r.val) := by
      rw [suffixUnfold_def]; exact det_linear_unfoldReflect o hC _ _
    change o.areaForm ((suffixUnfold C r.val).linear (C.edgeVec r))
      ((suffixUnfold C r.val).linear _) = _ at harea
    rw [hev, hstep, map_smul, smul_eq_mul, hdet] at harea
    have hdiff : orbitPoly o C τ (finRotate n r) - orbitPoly o C τ r =
        (orbitPoly o C τ (finRotate n r) - C r) - (orbitPoly o C τ r - C r) := by abel
    have hcol_r : o.areaForm (C.edgeVec r) (orbitPoly o C τ r - C r) = 0 := by
      have hmem : orbitPoly o C τ r ∈ edgeLine C r := by
        by_cases hr0 : r = 0
        · subst hr0; simp only [orbitPoly_def, ↓reduceIte, startPoint_def]
          exact edgePath_mem_edgeLine C 0 τ
        · simp only [orbitPoly_def, hr0, ↓reduceIte]; exact edgePath_mem_edgeLine C r _
      rw [edgeLine_def, mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
      obtain ⟨s, hs⟩ := hmem
      rw [← hs, show AffineMap.lineMap (C r) (C (finRotate n r)) s - C r = s • C.edgeVec r by
        rw [AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]; module,
        map_smul, o.areaForm_apply_self, smul_zero]
    rw [hdiff, map_sub, hcol_r, sub_zero] at harea; exact harea
  have hratio_pos : ∀ r : Fin n,
      0 < (-1 : ℝ) ^ (n - 1 - r.val) / o.areaForm (unfoldEdgeVec C r.val) (unfoldVec C τ₀) := by
    intro r
    have h0 := hsign_eq τ₀ r
    have hP0 := (orbit_params_of_isUnfoldedOrbit hC (by omega) hOrb₀).2.2.2
    rw [← hP0] at h0
    have hlhs : 0 < orbitLam o C (r.val + 1) τ₀ - orbitLam o C r.val τ₀ := sub_pos.mpr (hmono₀ r)
    have hrhs : 0 < o.areaForm (C.edgeVec r) (Q₀ (finRotate n r) - C r) :=
      areaForm_edgeVec_openEdge_next_pos_bd hC r (hOrb₀.mem_openEdge (finRotate n r))
    have hdiv : (-1 : ℝ) ^ (n - 1 - r.val) / o.areaForm (unfoldEdgeVec C r.val) (unfoldVec C τ₀) =
        (orbitLam o C (r.val + 1) τ₀ - orbitLam o C r.val τ₀) /
          o.areaForm (C.edgeVec r) (Q₀ (finRotate n r) - C r) := by
      have h1 := htr₀ r; field_simp [h1, hrhs.ne']; linarith
    rw [hdiv]; exact div_pos hlhs hrhs
  have hex_vert : ∃ k₀ : Fin n, p k₀ ∈ C.vertexSet := by
    by_contra hnone; push Not at hnone
    have hall_open : ∀ k : Fin n, p k ∈ openEdgeSet C k := fun k ↦ by
      have hm := hp_edge k; rw [edgeSet_eq_openEdgeSet_union] at hm
      rcases hm with h | (h | h)
      exacts [h, (hnone k (h ▸ C.apply_mem_vertexSet k)).elim,
        (hnone k (h ▸ C.apply_mem_vertexSet (finRotate n k))).elim]
    have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 fun hb_eq ↦
      hnone 0 (by
        have : p 0 = C (finRotate n 0) := by
          simp [p, orbitPoly_def, startPoint_def, hb_eq, edgePath]
        exact this ▸ C.apply_mem_vertexSet _)
    have hs_open : ∀ r : Fin n, 1 ≤ r.val → orbitSfun o C r.val b ∈ Ioo (0 : ℝ) 1 := fun r hr1 ↦ by
      have hr0 : r ≠ 0 := fun h ↦ by subst h; rw [Fin.val_zero] at hr1; omega
      have hmem := hs_Icc r hr1
      refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ hnone r ?_,
        lt_of_le_of_ne hmem.2 fun h1 ↦ hnone r ?_⟩
      · have : p r = C r := by simp [p, orbitPoly_def, hr0, ← h0, edgePath]
        exact this ▸ C.apply_mem_vertexSet r
      · have : p r = C (finRotate n r) := by simp [p, orbitPoly_def, hr0, h1, edgePath]
        exact this ▸ C.apply_mem_vertexSet (finRotate n r)
    have hlam_strict : ∀ r : Fin n, orbitLam o C r.val b < orbitLam o C (r.val + 1) b := fun r ↦ by
      have hpos := areaForm_edgeVec_openEdge_next_pos_bd hC r (hall_open (finRotate n r))
      have h1 := hsign_eq b r
      have hdiff : orbitLam o C (r.val + 1) b - orbitLam o C r.val b =
          ((-1 : ℝ) ^ (n - 1 - r.val) / o.areaForm (unfoldEdgeVec C r.val) (unfoldVec C τ₀)) *
            o.areaForm (C.edgeVec r) (p (finRotate n r) - C r) := by
        have htrr := htr₀ r; field_simp [htrr]; linarith
      linarith [mul_pos (hratio_pos r) hpos]
    have hb_in : b ∈ validUnfoldedParams C := by
      rw [validUnfoldedParams_def]
      exact ⟨orbitPoly o C b, isUnfoldedOrbit_orbitPoly (by omega) ⟨by linarith, hb_lt1⟩
        (fun r _ ↦ htr b r) hs_open hlam_strict⟩
    rw [hIoo] at hb_in; exact lt_irrefl b hb_in.2
  have hp0_ne_C0 : p 0 ≠ C 0 := by
    intro h0; simp only [p, orbitPoly_def, ↓reduceIte, startPoint_eq_add_smul] at h0
    have hsm : b • C.edgeVec 0 = 0 := by
      have : C 0 + b • C.edgeVec 0 = C 0 + 0 := by simpa using h0
      exact add_left_cancel this
    have hev : C.edgeVec 0 ≠ 0 :=
      sub_ne_zero.mpr (hC.isWeaklyPosConvex.hasNondegenerateEdges 0).symm
    have hb0 : b = 0 := (smul_eq_zero.mp hsm).resolve_right hev
    linarith
  have hp_merge : ∀ k : Fin n, p (finRotate n k) = C (finRotate n k) → p k = p (finRotate n k) := by
    intro k hk
    have h1 := hsign_eq b k
    rw [show orbitPoly o C b (finRotate n k) = C (finRotate n k) from hk,
      show C (finRotate n k) - C k = C.edgeVec k from rfl, o.areaForm_apply_self, mul_zero] at h1
    have hlam_eq : orbitLam o C (k.val + 1) b - orbitLam o C k.val b = 0 :=
      (mul_eq_zero.mp h1).resolve_right (htr₀ k)
    have hstep := orbitPoly_step_diff (fun r _ ↦ htr b r) k.isLt
    rw [Function.iterate_succ_apply', iterate_finRotate_zero_eq_bd, hlam_eq, zero_smul] at hstep
    exact (sub_eq_zero.mp ((suffixUnfold C k.val).linearIsometryEquiv.injective
      (hstep.trans (map_zero _).symm))).symm
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ p k ≠ p (finRotate n k))
  have hno_two_out : ∀ k : Fin n, k ∉ S → finRotate n k ∈ S := by
    intro k hk; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk ⊢
    intro hk2
    have hmem0 : p k ∈ C.edgeSet ℝ k := hp_edge k
    have hmem1 : p k ∈ C.edgeSet ℝ (finRotate n k) := hk ▸ hp_edge (finRotate n k)
    have hmem2 : p k ∈ C.edgeSet ℝ (finRotate n (finRotate n k)) :=
      (hk.trans hk2) ▸ hp_edge (finRotate n (finRotate n k))
    have hsub : ({k, finRotate n k, finRotate n (finRotate n k)} : Finset (Fin n)) ⊆
        Finset.univ.filter (fun i : Fin n ↦ p k ∈ C.edgeSet ℝ i) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl | rfl <;> assumption
    have hne01 : k ≠ finRotate n k := fun h ↦ by
      have hv := congrArg Fin.val h; rw [finRotate_val_eq_bd] at hv
      by_cases hlt : k.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show k.val + 1 = n by have := k.isLt; omega, Nat.mod_self] at hv; omega
    have hne12 : finRotate n k ≠ finRotate n (finRotate n k) :=
      fun h ↦ hne01 ((finRotate n).injective h)
    have hne02 : k ≠ finRotate n (finRotate n k) := fun h ↦ by
      have hv := congrArg Fin.val h
      rw [finRotate_val_eq_bd, finRotate_val_eq_bd, Nat.mod_add_mod,
        show k.val + 1 + 1 = k.val + 2 by omega] at hv
      by_cases hlt : k.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hv; omega
    have hcard3 : ({k, finRotate n k, finRotate n (finRotate n k)} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne12),
        Finset.card_singleton]
    have hle2 := IsStrictlyPosConvex.card_edges_containing_le_two hC (p k)
    have := Finset.card_le_card hsub; omega
  let P : Polygon E n := ⟨p⟩
  let Q' : Polygon E S.card := subpolygon P S
  have hQ'_vset : Q'.vertexSet = Set.range p := by
    rw [vertexSet_subpolygon]; refine Subset.antisymm (image_subset_range p S) ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ∈ S
    · exact ⟨k, hk, rfl⟩
    · have hk_eq : p k = p (finRotate n k) := by simpa [S] using hk
      exact ⟨finRotate n k, hno_two_out k hk, hk_eq.symm⟩
  have hS3 : 3 ≤ S.card := by
    let cov := S.biUnion fun k ↦ Finset.univ.filter (fun i : Fin n ↦ p k ∈ C.edgeSet ℝ i)
    have hcov : cov = Finset.univ := by
      ext i; simp only [cov, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have hi : p i ∈ Q'.vertexSet := hQ'_vset ▸ Set.mem_range_self i
      rw [vertexSet_subpolygon] at hi; obtain ⟨k, hkS, hkp⟩ := hi
      change p k = p i at hkp
      exact ⟨k, hkS, hkp.symm ▸ hp_edge i⟩
    have hn_le : n ≤ ∑ k ∈ S, (Finset.univ.filter (fun i : Fin n ↦ p k ∈ C.edgeSet ℝ i)).card := by
      calc n = cov.card := by rw [hcov, Finset.card_fin]
        _ ≤ _ := Finset.card_biUnion_le
    have hsum_le : ∑ k ∈ S, (Finset.univ.filter (fun i : Fin n ↦ p k ∈ C.edgeSet ℝ i)).card ≤
        2 * S.card :=
      (Finset.sum_le_sum fun k _ ↦
        IsStrictlyPosConvex.card_edges_containing_le_two hC (p k)).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    omega
  have hp_inj_S : ∀ k₁ ∈ S, ∀ k₂ ∈ S, p k₁ = p k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq; by_contra hne
    rcases hC.isSimple.eq_vertex_of_mem_edgeSet hne (hp_edge k₁) (heq ▸ hp_edge k₂) with
      ⟨rfl, hpk⟩ | ⟨rfl, hpk⟩
    · exact (Finset.mem_filter.mp hk₁).2 (hp_merge k₁ (heq.symm.trans hpk))
    · exact (Finset.mem_filter.mp hk₂).2 (hp_merge k₂ hpk)
  have hQ'_inj : Function.Injective Q' := fun j₁ j₂ h ↦ by
    rw [subpolygon_apply, subpolygon_apply] at h
    exact (S.orderEmbOfFin rfl).injective (hp_inj_S _ (Finset.orderEmbOfFin_mem S rfl j₁) _
      (Finset.orderEmbOfFin_mem S rfl j₂) h)
  have hno3 : ∀ i : Fin n, ∀ j₁ j₂ j₃ : Fin S.card, j₁ ≠ j₂ → j₂ ≠ j₃ → j₁ ≠ j₃ →
      ¬(Q' j₁ ∈ C.edgeSet ℝ i ∧ Q' j₂ ∈ C.edgeSet ℝ i ∧ Q' j₃ ∈ C.edgeSet ℝ i) := by
    intro i j₁ j₂ j₃ h12 h23 h13 ⟨hm1, hm2, hm3⟩
    have hin3 : ∀ j : Fin S.card, Q' j ∈ C.edgeSet ℝ i →
        Q' j = C i ∨ Q' j = p i ∨ Q' j = C (finRotate n i) := fun j hj ↦ by
      rw [subpolygon_apply] at hj ⊢
      by_cases he : S.orderEmbOfFin rfl j = i
      · right; left; exact congrArg p he
      · rcases hC.isSimple.eq_vertex_of_mem_edgeSet he (hp_edge _) hj with
          ⟨-, h⟩ | ⟨hk, h⟩
        · left; exact h
        · right; right; rw [← hk]; exact h
    have hnot_open : p i ∈ C.vertexSet ∨ C (finRotate n i) ∉ Set.range p := by
      by_contra hboth; push Not at hboth
      obtain ⟨hpi_nv, k, hk⟩ := hboth
      have hki : k = i ∨ k = finRotate n i := by
        have hmem : C (finRotate n i) ∈ C.edgeSet ℝ k := hk ▸ hp_edge k
        rw [IsStrictlyPosConvex.mem_edgeSet_iff_of_eq_vertex hC] at hmem
        rcases hmem with rfl | h
        · exact Or.inr rfl
        · left; rw [h, (finRotate n).symm_apply_apply]
      rcases hki with hk_eq | hk_eq
      · subst hk_eq; exact hpi_nv (hk ▸ C.apply_mem_vertexSet (finRotate n k))
      · subst hk_eq
        exact hpi_nv ((hp_merge i hk).trans hk ▸ C.apply_mem_vertexSet (finRotate n i))
    have hpair : ∃ u v : E, ∀ j : Fin S.card, Q' j ∈ C.edgeSet ℝ i → Q' j = u ∨ Q' j = v := by
      rcases hnot_open with hpi_v | hnot_r
      · refine ⟨C i, C (finRotate n i), fun j hj ↦ ?_⟩
        rcases hin3 j hj with h | h | h
        · exact Or.inl h
        · rw [h]; have hmem := hp_edge i; rw [edgeSet_eq_openEdgeSet_union] at hmem
          rcases hmem with ho | (h' | h')
          · exact (IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC ho hpi_v).elim
          · exact Or.inl h'
          · exact Or.inr h'
        · exact Or.inr h
      · refine ⟨C i, p i, fun j hj ↦ ?_⟩
        rcases hin3 j hj with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [subpolygon_apply] at h; exact (hnot_r ⟨S.orderEmbOfFin rfl j, h⟩).elim
    obtain ⟨u, v, huv⟩ := hpair
    rcases huv j₁ hm1 with h1 | h1 <;> rcases huv j₂ hm2 with h2 | h2 <;>
      rcases huv j₃ hm3 with h3 | h3
    · exact h12 (hQ'_inj (h1.trans h2.symm))
    · exact h12 (hQ'_inj (h1.trans h2.symm))
    · exact h13 (hQ'_inj (h1.trans h3.symm))
    · exact h23 (hQ'_inj (h2.trans h3.symm))
    · exact h23 (hQ'_inj (h2.trans h3.symm))
    · exact h13 (hQ'_inj (h1.trans h3.symm))
    · exact h12 (hQ'_inj (h1.trans h2.symm))
    · exact h12 (hQ'_inj (h1.trans h2.symm))
  have hQ'_conv : Q'.IsStrictlyPosConvex o := by
    have : NeZero S.card := ⟨by omega⟩
    have hbd_Q : ∀ j : Fin S.card, Q' j ∈ C.boundary ℝ := fun j ↦ by
      rw [subpolygon_apply]; exact mem_iUnion.mpr ⟨S.orderEmbOfFin rfl j, hp_edge _⟩
    have hcoord_mono : ∀ k : Fin n, k.val + 1 < n →
        boundaryCoord C (p k) ∈ Icc (k.val : ℝ) (k.val + 1) := fun k hk ↦
      (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC hk
        (mem_iUnion.mpr ⟨k, hp_edge k⟩)).mp (hp_edge k)
    have hmono_lt_last : ∀ {a₁ a₂ : Fin n}, a₁ ∈ S → a₂ ∈ S → a₁ < a₂ → a₂.val + 1 < n →
        boundaryCoord C (p a₁) < boundaryCoord C (p a₂) := by
      intro a₁ a₂ ha₁ ha₂ hlt ha₂l
      have hle : boundaryCoord C (p a₁) ≤ boundaryCoord C (p a₂) := by
        have h1 := (hcoord_mono a₁ (by rw [Fin.lt_def] at hlt; omega)).2
        have h2 := (hcoord_mono a₂ ha₂l).1
        have : (a₁.val : ℝ) + 1 ≤ (a₂.val : ℝ) := by exact_mod_cast (Fin.lt_def.mp hlt)
        linarith
      exact lt_of_le_of_ne hle fun heq ↦ hlt.ne (hp_inj_S _ ha₁ _ ha₂ (by
        have h1 := boundaryParam_boundaryCoord C (mem_iUnion.mpr ⟨a₁, hp_edge a₁⟩)
        have h2 := boundaryParam_boundaryCoord C (mem_iUnion.mpr ⟨a₂, hp_edge a₂⟩)
        rw [← h1, ← h2, heq]))
    by_cases hlast0 : p ⟨n - 1, by omega⟩ = C 0
    · have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hlast0]
        have hrot : finRotate n ⟨n - 1, by omega⟩ = 0 := Fin.ext (by
          rw [finRotate_val_eq_bd]; simp [Nat.sub_add_cancel (by omega : 1 ≤ n)])
        rw [hrot]; exact hp0_ne_C0.symm
      have he_last : S.orderEmbOfFin rfl ⟨S.card - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
        have hm : ∃ j : Fin S.card, S.orderEmbOfFin rfl j = ⟨n - 1, by omega⟩ := by
          rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl] at hlast_mem; exact hlast_mem
        obtain ⟨j, hj⟩ := hm
        have hj_le : j ≤ ⟨S.card - 1, by omega⟩ :=
          Fin.le_def.mpr (by dsimp only; have := j.isLt; omega)
        have hle := (S.orderEmbOfFin rfl).strictMono.monotone hj_le
        rw [hj] at hle
        exact le_antisymm (Fin.le_def.mpr (by
          dsimp only; have := (S.orderEmbOfFin rfl ⟨S.card - 1, by omega⟩).isLt; omega)) hle
      let Qrot := Polygon.rotate^[S.card - 1] Q'
      have hrot_inj : Function.Injective ((finRotate S.card)^[S.card - 1]) :=
        (finRotate S.card).injective.iterate (S.card - 1)
      have hQrot_conv : Qrot.IsStrictlyPosConvex o := by
        refine isStrictlyPosConvex_of_strictMono_boundaryCoord_of_no_three_on_edge hC hS3
          (fun j ↦ by rw [iterate_rotate_apply_bd]; exact hbd_Q _)
          (fun j₁ j₂ hlt ↦ ?_)
          (fun i j₁ j₂ j₃ h12 h23 h13 ↦ by
            simp only [Qrot, iterate_rotate_apply_bd]
            exact hno3 i _ _ _ (fun h ↦ h12 (hrot_inj h))
              (fun h ↦ h23 (hrot_inj h)) (fun h ↦ h13 (hrot_inj h)))
        dsimp only [Qrot]
        rw [iterate_rotate_apply_bd, iterate_rotate_apply_bd]
        by_cases hj₁0 : j₁.val = 0
        · have hj1_last : (finRotate S.card)^[S.card - 1] j₁ = ⟨S.card - 1, by omega⟩ :=
            Fin.ext (by rw [val_iterate_finRotate_bd, hj₁0, zero_add, Nat.mod_eq_of_lt (by omega)])
          have hq1 : Q' ((finRotate S.card)^[S.card - 1] j₁) = C 0 := by
            rw [hj1_last, subpolygon_apply, he_last]; exact hlast0
          rw [hq1, IsStrictlyPosConvex.boundaryCoord_apply hC 0, Fin.val_zero, Nat.cast_zero]
          have hne0 : Q' ((finRotate S.card)^[S.card - 1] j₂) ≠ C 0 := by
            rw [← hq1]; intro h; exact hlt.ne (hrot_inj (hQ'_inj h)).symm
          exact lt_of_le_of_ne (boundaryCoord_mem_Ico C (hbd_Q _)).1 fun h0 ↦ hne0 (by
            have h1 := boundaryParam_boundaryCoord C (hbd_Q ((finRotate S.card)^[S.card - 1] j₂))
            rw [← h0, show C.boundaryParam 0 = C 0 by simpa using C.boundaryParam_natCast 0] at h1
            exact h1.symm)
        · have hj1_val : ((finRotate S.card)^[S.card - 1] j₁).val = j₁.val - 1 := by
            rw [val_iterate_finRotate_bd,
              show j₁.val + (S.card - 1) = (j₁.val - 1) + S.card by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j₁.isLt; omega)]
          have hj2_val : ((finRotate S.card)^[S.card - 1] j₂).val = j₂.val - 1 := by
            rw [val_iterate_finRotate_bd,
              show j₂.val + (S.card - 1) = (j₂.val - 1) + S.card by
                have := Fin.lt_def.mp hlt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j₂.isLt; omega)]
          have hlt' : (finRotate S.card)^[S.card - 1] j₁ < (finRotate S.card)^[S.card - 1] j₂ :=
            Fin.lt_def.mpr (by rw [hj1_val, hj2_val]; have := Fin.lt_def.mp hlt; omega)
          have hj2_lt : (finRotate S.card)^[S.card - 1] j₂ < ⟨S.card - 1, by omega⟩ :=
            Fin.lt_def.mpr (by dsimp only; rw [hj2_val]; have := j₂.isLt; omega)
          have ha2_lt : (S.orderEmbOfFin rfl ((finRotate S.card)^[S.card - 1] j₂)).val + 1 < n := by
            have h := (S.orderEmbOfFin rfl).strictMono hj2_lt
            rw [he_last, Fin.lt_def] at h; dsimp only at h; omega
          rw [subpolygon_apply, subpolygon_apply]
          exact hmono_lt_last (Finset.orderEmbOfFin_mem S rfl _)
            (Finset.orderEmbOfFin_mem S rfl _) ((S.orderEmbOfFin rfl).strictMono hlt') ha2_lt
      have hrot_iff : ∀ (t : ℕ) (P0 : Polygon E S.card),
          (Polygon.rotate^[t] P0).IsStrictlyPosConvex o → P0.IsStrictlyPosConvex o := fun t ↦ by
        induction t with
        | zero => exact fun _ h ↦ h
        | succ t ih =>
          intro P0 h; rw [Function.iterate_succ_apply] at h
          exact (isStrictlyPosConvex_rotate_iff o P0).mp (ih P0.rotate h)
      exact hrot_iff (S.card - 1) Q' hQrot_conv
    · refine isStrictlyPosConvex_of_strictMono_boundaryCoord_of_no_three_on_edge hC hS3 hbd_Q
        (fun j₁ j₂ hlt ↦ ?_) hno3
      dsimp only
      have hlt_e := (S.orderEmbOfFin rfl).strictMono hlt
      by_cases ha2l : (S.orderEmbOfFin rfl j₂).val + 1 < n
      · rw [subpolygon_apply, subpolygon_apply]
        exact hmono_lt_last (Finset.orderEmbOfFin_mem S rfl j₁) (Finset.orderEmbOfFin_mem S rfl j₂)
          hlt_e ha2l
      · have ha2_eq : S.orderEmbOfFin rfl j₂ = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp only; have := (S.orderEmbOfFin rfl j₂).isLt; omega)
        have h1 := (hcoord_mono (S.orderEmbOfFin rfl j₁) (by
          have := Fin.lt_def.mp hlt_e; rw [ha2_eq] at this; dsimp only at this; omega)).2
        have hm := hp_edge ⟨n - 1, by omega⟩
        rw [edgeSet_eq_image_edgePath] at hm; obtain ⟨s, ⟨hs0, hs1⟩, hse⟩ := hm
        have hs_lt : s < 1 := lt_of_le_of_ne hs1 fun h1' ↦ hlast0 (by
          rw [← hse, h1', show C.edgePath ℝ ⟨n - 1, by omega⟩ 1 =
            C (finRotate n ⟨n - 1, by omega⟩) by simp [edgePath]]
          have hrot : finRotate n ⟨n - 1, by omega⟩ = 0 := Fin.ext (by
            rw [finRotate_val_eq_bd]; simp [Nat.sub_add_cancel (by omega : 1 ≤ n)])
          rw [hrot])
        have h2 : ((n - 1 : ℕ) : ℝ) ≤ boundaryCoord C (p ⟨n - 1, by omega⟩) := by
          rw [← hse, IsStrictlyPosConvex.boundaryCoord_edgePath hC ⟨n - 1, by omega⟩ ⟨hs0, hs_lt⟩]
          simp; linarith
        have ha1_le : ((S.orderEmbOfFin rfl j₁).val : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by
          have := Fin.lt_def.mp hlt_e; rw [ha2_eq] at this; dsimp only at this
          exact_mod_cast (by omega : (S.orderEmbOfFin rfl j₁).val + 1 ≤ n - 1)
        rw [subpolygon_apply, subpolygon_apply, ha2_eq]
        exact lt_of_le_of_ne (by linarith) fun heq ↦ hlt_e.ne (hp_inj_S _
          (Finset.orderEmbOfFin_mem S rfl j₁) _ (Finset.orderEmbOfFin_mem S rfl j₂) (by
            have h1' := boundaryParam_boundaryCoord C (hbd_Q j₁)
            have h2' := boundaryParam_boundaryCoord C (hbd_Q j₂)
            rw [subpolygon_apply] at h1' h2'; rw [ha2_eq] at h2' ⊢
            exact h1'.symm.trans ((congrArg C.boundaryParam heq).trans h2')))
  have hQ'_ins : IsInscribedIn o Q' C := by
    refine ⟨hQ'_conv, ?_, fun i ↦ ?_⟩
    · rw [hull_def, hQ'_vset]; refine convexHull_min ?_ (C.convex_hull ℝ)
      rintro _ ⟨k, rfl⟩; exact C.edgeSet_subset_hull ℝ k (hp_edge k)
    · have hi : p i ∈ Q'.vertexSet := hQ'_vset ▸ Set.mem_range_self i
      obtain ⟨j, hj⟩ := hi; exact ⟨j, hj.symm ▸ hp_edge i⟩
  have hQ'_perim : Q'.perimeter = unfoldedLength C τ₀ := by
    have : NeZero S.card := ⟨by omega⟩
    have hedge_eq : ∀ j : Fin S.card,
        Q'.edgeLength j =
          dist (p (S.orderEmbOfFin rfl j)) (p (finRotate n (S.orderEmbOfFin rfl j))) := by
      intro j; rw [edgeLength_def, subpolygon_apply, subpolygon_apply]
      congr 1; set k := S.orderEmbOfFin rfl j
      set k' := S.orderEmbOfFin rfl (finRotate S.card j)
      by_cases hnext : finRotate n k ∈ S
      · have heq : k' = finRotate n k := by
          obtain ⟨w, hw⟩ : ∃ w : Fin S.card, S.orderEmbOfFin rfl w = finRotate n k := by
            rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl] at hnext; exact hnext
          have hw_eq : w = finRotate S.card j := by
            by_cases hjl : j.val + 1 < S.card
            · have hlt := (S.orderEmbOfFin rfl).strictMono
                (Fin.lt_def.mpr (Nat.lt_succ_self j.val) : j < ⟨j.val + 1, hjl⟩)
              have hkl : k.val + 1 < n := by
                have := (S.orderEmbOfFin rfl ⟨j.val + 1, hjl⟩).isLt
                rw [Fin.lt_def] at hlt; omega
              have hrot_k : finRotate n k = ⟨k.val + 1, hkl⟩ :=
                Fin.ext (Fin.coe_finRotate_of_add_one_lt hkl)
              have hjw : j < w := (S.orderEmbOfFin rfl).strictMono.lt_iff_lt.mp (by
                rw [hw, hrot_k, Fin.lt_def]; change k.val < k.val + 1; omega)
              have hwk : w ≤ ⟨j.val + 1, hjl⟩ := (S.orderEmbOfFin rfl).strictMono.le_iff_le.mp (by
                rw [hw, hrot_k, Fin.le_def]; rw [Fin.lt_def] at hlt; simp; omega)
              exact Fin.ext (by
                rw [Fin.coe_finRotate_of_add_one_lt hjl]
                have := Fin.lt_def.mp hjw; have := Fin.le_def.mp hwk; dsimp only at this; omega)
            · have hrot_j : finRotate S.card j = 0 := Fin.ext (by
                rw [finRotate_val_eq_bd, show j.val + 1 = S.card by have := j.isLt; omega,
                  Nat.mod_self, Fin.val_zero])
              rw [hrot_j]
              by_cases hkl : k.val + 1 < n
              · exfalso
                have hj_max : ∀ z ∈ S, z ≤ k := fun z hz ↦ by
                  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl] at hz
                  obtain ⟨x, rfl⟩ := hz
                  exact (S.orderEmbOfFin rfl).strictMono.monotone (Fin.le_def.mpr (by
                    have := x.isLt; have := j.isLt; omega))
                have hle := hj_max (finRotate n k) hnext
                rw [Fin.le_def, Fin.coe_finRotate_of_add_one_lt hkl] at hle; omega
              · have hrot_k : finRotate n k = 0 := Fin.ext (by
                  rw [finRotate_val_eq_bd, show k.val + 1 = n by have := k.isLt; omega,
                    Nat.mod_self, Fin.val_zero])
                exact le_antisymm ((S.orderEmbOfFin rfl).strictMono.le_iff_le.mp
                  (by rw [hw, hrot_k]; exact Fin.zero_le _)) (Fin.zero_le w)
          dsimp only [k']; rw [← hw_eq, hw]
        rw [heq]
      · have hp_eq : p (finRotate n k) = p (finRotate n (finRotate n k)) := by
          simpa [S] using hnext
        have hnext2 : finRotate n (finRotate n k) ∈ S := hno_two_out (finRotate n k) hnext
        obtain ⟨w, hw⟩ : ∃ w : Fin S.card, S.orderEmbOfFin rfl w = finRotate n (finRotate n k) := by
          rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl] at hnext2; exact hnext2
        have hw_eq : w = finRotate S.card j := by
          by_cases hjl : j.val + 1 < S.card
          · have hlt := (S.orderEmbOfFin rfl).strictMono
              (Fin.lt_def.mpr (Nat.lt_succ_self j.val) : j < ⟨j.val + 1, hjl⟩)
            have hkl : k.val + 1 < n := by
              have := (S.orderEmbOfFin rfl ⟨j.val + 1, hjl⟩).isLt
              rw [Fin.lt_def] at hlt; omega
            have hrot1 : finRotate n k = ⟨k.val + 1, hkl⟩ :=
              Fin.ext (Fin.coe_finRotate_of_add_one_lt hkl)
            have hne1 : k.val + 1 ≠ (S.orderEmbOfFin rfl ⟨j.val + 1, hjl⟩).val := fun h ↦ hnext (by
              rw [hrot1, show (⟨k.val + 1, hkl⟩ : Fin n) = S.orderEmbOfFin rfl ⟨j.val + 1, hjl⟩ from
                Fin.ext h]
              exact Finset.orderEmbOfFin_mem S rfl _)
            have hkl2 : k.val + 2 < n := by
              have := (S.orderEmbOfFin rfl ⟨j.val + 1, hjl⟩).isLt
              rw [Fin.lt_def] at hlt; omega
            have hrot2 : finRotate n (finRotate n k) = ⟨k.val + 2, hkl2⟩ := Fin.ext (by
              rw [hrot1, finRotate_val_eq_bd, Fin.val_mk, Nat.mod_eq_of_lt hkl2])
            have hjw : j < w := (S.orderEmbOfFin rfl).strictMono.lt_iff_lt.mp (by
              rw [hw, hrot2, Fin.lt_def]; change k.val < k.val + 2; omega)
            have hwk : w ≤ ⟨j.val + 1, hjl⟩ := (S.orderEmbOfFin rfl).strictMono.le_iff_le.mp (by
              rw [hw, hrot2, Fin.le_def]; rw [Fin.lt_def] at hlt; simp; omega)
            exact Fin.ext (by
              rw [Fin.coe_finRotate_of_add_one_lt hjl]
              have := Fin.lt_def.mp hjw; have := Fin.le_def.mp hwk; dsimp only at this; omega)
          · have hrot_j : finRotate S.card j = 0 := Fin.ext (by
              rw [finRotate_val_eq_bd, show j.val + 1 = S.card by have := j.isLt; omega,
                Nat.mod_self, Fin.val_zero])
            rw [hrot_j]
            have hj_max : ∀ z ∈ S, z ≤ k := fun z hz ↦ by
              rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl] at hz
              obtain ⟨x, rfl⟩ := hz
              exact (S.orderEmbOfFin rfl).strictMono.monotone (Fin.le_def.mpr (by
                have := x.isLt; have := j.isLt; omega))
            by_cases hkl : k.val + 1 < n
            · have hkl_eq : k.val + 1 = n - 1 := by
                by_contra hne'
                have hkl2 : k.val + 2 < n := by omega
                have hrot2 : finRotate n (finRotate n k) = ⟨k.val + 2, hkl2⟩ := Fin.ext (by
                  rw [finRotate_val_eq_bd, finRotate_val_eq_bd, Nat.mod_eq_of_lt hkl,
                    Nat.mod_eq_of_lt hkl2])
                have hle := hj_max _ hnext2
                rw [hrot2, Fin.le_def] at hle; simp at hle
              have hrot2 : finRotate n (finRotate n k) = 0 := Fin.ext (by
                rw [finRotate_val_eq_bd, finRotate_val_eq_bd, Nat.mod_eq_of_lt hkl,
                  show k.val + 1 + 1 = n by omega, Nat.mod_self, Fin.val_zero])
              exact le_antisymm ((S.orderEmbOfFin rfl).strictMono.le_iff_le.mp
                (by rw [hw, hrot2]; exact Fin.zero_le _)) (Fin.zero_le w)
            · have hrot1 : finRotate n k = 0 := Fin.ext (by
                rw [finRotate_val_eq_bd, show k.val + 1 = n by have := k.isLt; omega,
                  Nat.mod_self, Fin.val_zero])
              have hrot2 : finRotate n (finRotate n k) = ⟨1, by omega⟩ := Fin.ext (by
                rw [hrot1, finRotate_val_eq_bd, Fin.val_zero, zero_add,
                  Nat.mod_eq_of_lt (by omega)])
              have h0_ne : S.orderEmbOfFin rfl 0 ≠ 0 := fun h ↦ hnext (by
                rw [hrot1, ← h]; exact Finset.orderEmbOfFin_mem S rfl 0)
              have hle1 : (⟨1, by omega⟩ : Fin n) ≤ S.orderEmbOfFin rfl 0 := Fin.le_def.mpr (by
                have : (S.orderEmbOfFin rfl 0).val ≠ 0 := fun h ↦ h0_ne (Fin.ext h)
                change 1 ≤ (S.orderEmbOfFin rfl 0).val; omega)
              exact le_antisymm ((S.orderEmbOfFin rfl).strictMono.le_iff_le.mp
                (by rw [hw, hrot2]; exact hle1)) (Fin.zero_le w)
        change p k' = p (finRotate n k)
        dsimp only [k']; rw [← hw_eq, hw, hp_eq]
    have hsum_S : Q'.perimeter = ∑ k : Fin n, dist (p k) (p (finRotate n k)) := by
      rw [perimeter_def]
      calc ∑ j : Fin S.card, Q'.edgeLength j
          = ∑ j : Fin S.card, dist (p (S.orderEmbOfFin rfl j))
              (p (finRotate n (S.orderEmbOfFin rfl j))) :=
            Finset.sum_congr rfl fun j _ ↦ hedge_eq j
        _ = ∑ k ∈ Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding,
              dist (p k) (p (finRotate n k)) :=
            (Finset.sum_map Finset.univ (S.orderEmbOfFin rfl).toEmbedding
              (fun k ↦ dist (p k) (p (finRotate n k)))).symm
        _ = ∑ k ∈ S, dist (p k) (p (finRotate n k)) :=
            congrArg (fun T ↦ ∑ k ∈ T, dist (p k) (p (finRotate n k))) (by ext x; simp)
        _ = ∑ k : Fin n, dist (p k) (p (finRotate n k)) := by
            refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
            have : p k = p (finRotate n k) := by simpa [S] using hk
            rw [this, dist_self]
    have hdist_r : ∀ r : Fin n, dist (p r) (p (finRotate n r)) =
        (orbitLam o C (r.val + 1) b - orbitLam o C r.val b) * ‖unfoldVec C τ₀‖ := fun r ↦ by
      have hstep := orbitPoly_step_diff (fun k _ ↦ htr b k) r.isLt
      rw [Function.iterate_succ_apply', iterate_finRotate_zero_eq_bd, hv_const b] at hstep
      have h1 : ‖(suffixUnfold C r.val).linear (p (finRotate n r) - p r)‖ =
          ‖p (finRotate n r) - p r‖ := (suffixUnfold C r.val).linearIsometryEquiv.norm_map _
      rw [dist_comm, dist_eq_norm, ← h1, hstep, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hlam_mono r))]
    rw [hsum_S]
    calc ∑ k : Fin n, dist (p k) (p (finRotate n k))
        = ∑ k : Fin n, (orbitLam o C (k.val + 1) b - orbitLam o C k.val b) * ‖unfoldVec C τ₀‖ :=
          Finset.sum_congr rfl fun k _ ↦ hdist_r k
      _ = (∑ r ∈ Finset.range n, (orbitLam o C (r + 1) b - orbitLam o C r b)) *
            ‖unfoldVec C τ₀‖ := by
          rw [← Finset.sum_mul,
            Fin.sum_univ_eq_sum_range (fun r ↦ orbitLam o C (r + 1) b - orbitLam o C r b)]
      _ = (orbitLam o C n b - orbitLam o C 0 b) * ‖unfoldVec C τ₀‖ := by
          rw [Finset.sum_range_sub (fun r ↦ orbitLam o C r b) n]
      _ = ‖unfoldVec C τ₀‖ := by
          simp [orbitLam_def, NeZero.ne n]
      _ = unfoldedLength C τ₀ := by rw [unfoldedLength_def, dist_eq_norm, unfoldVec_def]
  have hQ'_min : IsMinPerimeterInscribed o C Q' := by
    rw [isMinPerimeterInscribed_iff] at hQ₀ ⊢
    refine ⟨hQ'_ins, hQ'_perim.trans ?_⟩
    rw [← hOrb₀.perimeter_eq (by omega)]; exact hQ₀.2
  refine ⟨S.card, Q', hQ'_min, fun hseq ↦ ?_⟩
  obtain ⟨k₀, i₀, hi₀⟩ := hex_vert
  have hmem : C i₀ ∈ Q'.vertexSet := hQ'_vset ▸ ⟨k₀, hi₀.symm⟩
  have hused : cyclicSeq C Q' i₀ = .used := cyclicSeq_apply_eq_used_iff.mpr hmem
  have hun : cyclicSeq C Q' i₀ = .unused := by simpa [allUnusedSeq_apply] using congrFun hseq i₀
  rw [hused] at hun; cases hun

end EvenBoundary

end Papers.arxiv_2101_03061
