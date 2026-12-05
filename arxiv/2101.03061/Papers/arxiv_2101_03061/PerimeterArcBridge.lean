module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterType0

import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Bridge Between Closed Boundary Arcs, Inscribed Polygons, and Unfolded Orbits

Establishes the exact correspondence between closed admissible boundary arcs (`k = n`) and
inscribed convex polygons using at least one vertex of `C`, together with the compactness dichotomy
on `[0, 1]^n` separating all-`N` unfolded billiard minimizers from boundary-arc lower bounds.

## Main declarations

* `exists_inscribed_of_isBoundaryArc`: any closed admissible boundary arc of span `n` (`5 ≤ n`)
  reduces to an inscribed convex polygon `Q` with `Q.perimeter ≤ chainLength pts` and the same
  set of used vertices of `C`.
* `exists_isBoundaryArc_of_inscribed_used`: any inscribed convex polygon `Q` using `C i` (`5 ≤ n`)
  yields a closed admissible boundary arc for `(i, n)` of length `≤ Q.perimeter` (with equality
  and exact vertex-set preservation when `Q.vertexSet ⊆ C.boundary ℝ`).
* `exists_allUnused_minPerimeter_or_minArcLength_le`: compactness dichotomy on `[0, 1]^n` showing
  that either `C` admits a minimum-perimeter unfolded orbit with `cyclicSeq C Q = allUnusedSeq n`,
  or some vertex `i₀` satisfies `minArcLength C i₀ n ≤ Q.perimeter` for every all-`N` inscribed
  polygon `Q`.

## Source correspondence

* `arxiv_re_revised.tex` (``,
  lines 318–320, 336–342): `exists_inscribed_of_isBoundaryArc`,
  `exists_isBoundaryArc_of_inscribed_used`, `exists_allUnused_minPerimeter_or_minArcLength_le`.
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Closed Boundary Arcs and Inscribed Polygons -/

section Helpers

private lemma finRotate_val_eq_ab {n : ℕ} [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [show x = Fin.last m from Fin.ext (by have := x.isLt; simp; omega), finRotate_last]; simp

private lemma val_iterate_finRotate_ab {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
      rw [Function.iterate_succ_apply', finRotate_val_eq_ab, ih, Nat.mod_add_mod, add_assoc]

private lemma iterate_finRotate_n_ab {n : ℕ} [NeZero n] (i : Fin n) :
    (finRotate n)^[n] i = i :=
  Fin.ext (by rw [val_iterate_finRotate_ab, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])

private lemma iterate_rotate_apply_ab {P : Type*} {m : ℕ} (Q : Polygon P m) (r : ℕ) (k : Fin m) :
    (Polygon.rotate^[r] Q) k = Q ((finRotate m)^[r] k) := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, rotate_apply, Function.iterate_succ_apply']

private lemma perimeter_iterate_rotate_ab {E : Type*} [NormedAddCommGroup E] {m : ℕ}
    (Q : Polygon E m) (r : ℕ) : (Polygon.rotate^[r] Q).perimeter = Q.perimeter := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, perimeter_rotate]

private lemma edgeSet_iterate_rotate_ab {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (C : Polygon E n) (r : ℕ) (k : Fin n) :
    (Polygon.rotate^[r] C).edgeSet ℝ k = C.edgeSet ℝ ((finRotate n)^[r] k) := by
  induction r generalizing C with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, edgeSet_rotate, Function.iterate_succ_apply']

private lemma boundaryParam_iterate_rotate_ab {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    [NeZero n] (C : Polygon E n) (r : ℕ) (t : ℝ) :
    (Polygon.rotate^[r] C).boundaryParam t = C.boundaryParam (t + (r : ℝ)) := by
  induction r generalizing C with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply, ih, boundaryParam_rotate, Nat.cast_add, Nat.cast_one]
      ring_nf

private lemma vertexSet_iterate_rotate_ab {P : Type*} {m : ℕ} (Q : Polygon P m) (r : ℕ) :
    (Polygon.rotate^[r] Q).vertexSet = Q.vertexSet := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, vertexSet_rotate]

private lemma isStrictlyPosConvex_iterate_rotate_ab {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    (C : Polygon E n) (r : ℕ) :
    (Polygon.rotate^[r] C).IsStrictlyPosConvex o ↔ C.IsStrictlyPosConvex o := by
  induction r generalizing C with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, isStrictlyPosConvex_rotate_iff]

private lemma isInscribedIn_iterate_rotate_right_ab {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)} {n m : ℕ}
    (Q : Polygon E m) (C : Polygon E n) (r : ℕ) :
    IsInscribedIn o Q (Polygon.rotate^[r] C) ↔ IsInscribedIn o Q C := by
  induction r generalizing C with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, isInscribedIn_rotate_right_iff]

private lemma isInscribedIn_iterate_rotate_left_ab {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)} {n m : ℕ}
    (Q : Polygon E m) (C : Polygon E n) (r : ℕ) :
    IsInscribedIn o (Polygon.rotate^[r] Q) C ↔ IsInscribedIn o Q C := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, isInscribedIn_rotate_left_iff]

private def deleteIdx {m : ℕ} (j : Fin (m + 2)) : Fin (m + 1) → Fin (m + 2) := fun t ↦
  if t.val < j.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩

private lemma deleteIdx_mono {m : ℕ} (j : Fin (m + 2)) : Monotone (deleteIdx j) := by
  intro a b hab
  dsimp only [deleteIdx]; split_ifs <;> simp only [Fin.le_def] <;>
    (have : a.val ≤ b.val := hab; omega)

private lemma delete_interior_vertex_chain {E : Type*} [NormedAddCommGroup E] {m : ℕ}
    (pts : Fin (m + 2) → E) {j : Fin (m + 2)} (hj0 : 0 < j.val) (hjm : j.val < m + 1) :
    deleteIdx j 0 = 0 ∧ deleteIdx j (Fin.last m) = Fin.last (m + 1) ∧
      chainLength (pts ∘ deleteIdx j) ≤ chainLength pts ∧
      ∀ x : E, x ∈ Set.range (pts ∘ deleteIdx j) ↔ ∃ t : Fin (m + 2), t ≠ j ∧ pts t = x := by
  have h0 : deleteIdx j 0 = 0 := by simp [deleteIdx, hj0]
  have hlast : deleteIdx j (Fin.last m) = Fin.last (m + 1) :=
    Fin.ext (by simp [deleteIdx, Fin.last, show ¬ m < j.val by omega])
  refine ⟨h0, hlast, chainLength_subchain_le pts (deleteIdx j) (deleteIdx_mono j) h0 hlast,
    fun x ↦ ?_⟩
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨deleteIdx j t, fun heq ↦ ?_, rfl⟩
    have hv := congrArg Fin.val heq
    dsimp only [deleteIdx] at hv; split_ifs at hv <;> (simp only at hv; omega)
  · rintro ⟨t, hne, rfl⟩
    by_cases hlt : t.val < j.val
    · refine ⟨⟨t.val, by omega⟩, ?_⟩
      simp only [Function.comp_apply, deleteIdx, hlt, ↓reduceIte]
    · have hgt : j.val < t.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm))
      refine ⟨⟨t.val - 1, by omega⟩, ?_⟩
      have hnot : ¬ t.val - 1 < j.val := by omega
      simp only [Function.comp_apply, deleteIdx, hnot, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp; omega)

private lemma dist_iterate_finRotate_le_sum_Ico_ab {E : Type*} [NormedAddCommGroup E] {m : ℕ}
    [NeZero m] (Q : Polygon E m) {a b : ℕ} (hab : a ≤ b) :
    dist (Q ((finRotate m)^[a] 0)) (Q ((finRotate m)^[b] 0)) ≤
      ∑ s ∈ Finset.Ico a b, Q.edgeLength ((finRotate m)^[s] 0) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      have htri := dist_triangle (Q ((finRotate m)^[a] 0)) (Q ((finRotate m)^[k] 0))
        (Q ((finRotate m)^[k + 1] 0))
      have hedge : dist (Q ((finRotate m)^[k] 0)) (Q ((finRotate m)^[k + 1] 0)) =
          Q.edgeLength ((finRotate m)^[k] 0) := by
        rw [edgeLength_def, Function.iterate_succ_apply']
      linarith

private lemma sum_Ico_edgeLength_eq_perimeter_ab {E : Type*} [NormedAddCommGroup E] {m : ℕ}
    [NeZero m] (Q : Polygon E m) (a : ℕ) :
    ∑ s ∈ Finset.Ico a (a + m), Q.edgeLength ((finRotate m)^[s] 0) = Q.perimeter := by
  rw [perimeter_def]
  refine Finset.sum_nbij (fun s ↦ (finRotate m)^[s] (0 : Fin m)) (fun _ _ ↦ Finset.mem_univ _)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun j _ ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_coe, Finset.mem_Ico] at hs₁ hs₂
    have hv := congrArg Fin.val heq
    rw [val_iterate_finRotate_ab, val_iterate_finRotate_ab, Fin.val_zero, zero_add, zero_add] at hv
    have hm := NeZero.pos m
    set r := a % m
    have hmod : (r + (s₁ - a)) % m = (r + (s₂ - a)) % m := by
      dsimp only [r]
      rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_sub_cancel' hs₁.1, Nat.add_sub_cancel' hs₂.1]
      exact hv
    have hr_lt : r < m := Nat.mod_lt a hm
    have h1 : s₁ - a < m := by omega
    have h2 : s₂ - a < m := by omega
    by_cases hc1 : r + (s₁ - a) < m <;> by_cases hc2 : r + (s₂ - a) < m
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hmod; omega
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt hc2, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · let r := (j.val + m - a % m) % m
    have hr : r < m := Nat.mod_lt _ (NeZero.pos m)
    refine ⟨a + r, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), Fin.ext ?_⟩
    rw [val_iterate_finRotate_ab, Fin.val_zero, zero_add]
    have hm := NeZero.pos m
    have h1 : (a + r) % m = (a % m + (j.val + m - a % m)) % m := by
      rw [Nat.add_mod, show r % m = (j.val + m - a % m) % m from Nat.mod_mod _ _, Nat.add_mod_mod]
    rw [h1, show a % m + (j.val + m - a % m) = j.val + m by
      have := Nat.mod_lt a hm; omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

end Helpers

section ArcInscribedBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

private lemma mem_edgeSet_of_mem_boundary_of_areaForm_eq_zero_ab {n : ℕ} {C : Polygon E n}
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
    have hpair : ∀ k : Fin n, o.areaForm (C.edgeVec i) (C k - C i) = 0 →
        k = i ∨ k = finRotate n i := fun k hk ↦ by
      by_contra hnot; push Not at hnot
      have hpos := mem_openEdgeHalfPlane_iff.mp
        (hC.vertex_mem_openEdgeHalfPlane i k hnot.1 hnot.2)
      rw [vsub_eq_sub] at hpos; linarith
    by_cases ht_eq0 : t = 0
    · subst ht_eq0; simp only [sub_zero, one_mul] at hprod1
      rcases hpair j hprod1 with rfl | rfl
      · exact (hji rfl).elim
      · simpa [edgePath] using C.apply_finRotate_mem_edgeSet ℝ i
    · by_cases ht_eq1 : t = 1
      · subst ht_eq1; simp only [one_mul] at hprod2
        rcases hpair (finRotate n j) hprod2 with h | h
        · simpa [edgePath, h] using C.apply_mem_edgeSet_self ℝ i
        · exact (hji ((finRotate n).injective h)).elim
      · have h1z : o.areaForm (C.edgeVec i) (C j - C i) = 0 :=
          (mul_eq_zero.mp hprod1).resolve_left (sub_ne_zero.mpr (Ne.symm ht_eq1))
        have h2z : o.areaForm (C.edgeVec i) (C (finRotate n j) - C i) = 0 :=
          (mul_eq_zero.mp hprod2).resolve_left ht_eq0
        rcases hpair j h1z with rfl | rfl
        · exact (hji rfl).elim
        · rcases hpair (finRotate n (finRotate n i)) h2z with h | h
          · have : NeZero n := ⟨by have := hC.three_le; omega⟩
            have hv := congrArg Fin.val h
            rw [finRotate_val_eq_ab, finRotate_val_eq_ab, Nat.mod_add_mod] at hv
            have hi := i.isLt; have hn3 := hC.three_le
            have : (i.val + 2) % n = i.val := by simpa [add_assoc] using hv
            by_cases hlt : i.val + 2 < n
            · rw [Nat.mod_eq_of_lt hlt] at this; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
          · exact (hji ((finRotate n).injective h)).elim

private lemma isStrictlyPosConvex_of_strictMono_boundaryCoord_ab {n m : ℕ}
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
    rw [finRotate_val_eq_ab] at hv; have ha := a.isLt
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
      · have hb0 : b = 0 := Fin.ext (by rw [finRotate_val_eq_ab, show a.val + 1 = m by omega,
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
  have hcb_ne : P c - P b ≠ 0 := sub_ne_zero.mpr fun h ↦ hbc (hsm.injective (by rw [h]))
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
    have hy_sub : P y - C i = (1 - s) • (P x - C i) + s • (P z - C i) := by rw [hy_eq]; module
    rw [hy_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hy0
    have hx0 : o.areaForm (C.edgeVec i) (P x - C i) = 0 := by nlinarith
    have hz0 : o.areaForm (C.edgeVec i) (P z - C i) = 0 := by nlinarith
    exact hno3 i x y z hxy hyz hxz
      ⟨mem_edgeSet_of_mem_boundary_of_areaForm_eq_zero_ab hC i (hbd x) hx0, hi,
       mem_edgeSet_of_mem_boundary_of_areaForm_eq_zero_ab hC i (hbd z) hz0⟩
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

private lemma exists_inscribed_of_isBoundaryArc_zero {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    ∀ (m : ℕ) (pts : Fin (m + 1) → E), IsBoundaryArc C 0 n pts →
      ∃ (m' : ℕ) (Q : Polygon E m'), IsInscribedIn o Q C ∧ Q.perimeter ≤ chainLength pts ∧
        ∀ v : Fin n, cyclicSeq C Q v = .used ↔ C v ∈ Set.range pts := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro pts hpts
    obtain ⟨τ, hτ0, hτn, hτm, hτpt⟩ := hpts.exists_param
    have hm1 : 1 ≤ m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      subst hm0
      have : (0 : ℝ) = (n : ℝ) := by rw [← hτ0, ← hτn]; rfl
      have : n = 0 := by exact_mod_cast this.symm
      omega
    obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
    by_cases hadj : ∃ t : Fin (m0 + 1), pts t.castSucc = pts t.succ
    · obtain ⟨t, ht⟩ := hadj
      by_cases htl : t.val < m0
      · have hj0 : 0 < t.succ.val := Nat.succ_pos t.val
        have hjm : t.succ.val < m0 + 1 := by simp [Fin.val_succ]; omega
        obtain ⟨h0, hlast, hlen, hrng⟩ := delete_interior_vertex_chain pts hj0 hjm
        have hrange_eq : Set.range (pts ∘ deleteIdx t.succ) = Set.range pts := by
          ext x; rw [hrng]; constructor
          · rintro ⟨s, -, rfl⟩; exact ⟨s, rfl⟩
          · rintro ⟨s, rfl⟩
            by_cases hs : s = t.succ
            · exact ⟨t.castSucc, Fin.ne_of_lt t.castSucc_lt_succ, hs ▸ ht⟩
            · exact ⟨s, hs, rfl⟩
        have harc' : IsBoundaryArc C 0 n (pts ∘ deleteIdx t.succ) := by
          refine ⟨⟨τ ∘ deleteIdx t.succ, by simp [h0, hτ0], by simp [hlast, hτn],
            hτm.comp (deleteIdx_mono t.succ), fun s ↦ hτpt (deleteIdx t.succ s)⟩, fun r hr ↦ ?_⟩
          obtain ⟨s, hs⟩ := hpts.covers_side r hr
          obtain ⟨s', hs'⟩ : pts s ∈ Set.range (pts ∘ deleteIdx t.succ) :=
            hrange_eq.symm ▸ Set.mem_range_self s
          exact ⟨s', hs'.symm ▸ hs⟩
        obtain ⟨m', Q, hQ, hQp, hQv⟩ := ih m0 (Nat.lt_succ_self m0) (pts ∘ deleteIdx t.succ) harc'
        refine ⟨m', Q, hQ, hQp.trans hlen, fun v ↦ (hQv v).trans ?_⟩
        rw [hrange_eq]
      · have hteq : t.val = m0 := by have := t.isLt; omega
        have ht_last : pts t.castSucc = C 0 := ht.trans (by
          rw [show t.succ = Fin.last (m0 + 1) from Fin.ext (by simp [Fin.last, hteq]),
            hpts.end_eq, iterate_finRotate_n_ab])
        have hτ_eq : τ t.castSucc = (n : ℝ) ∨ τ t.castSucc = 0 := by
          have hlo : 0 ≤ τ t.castSucc := hτ0 ▸ hτm (Fin.zero_le _)
          have hhi : τ t.castSucc ≤ (n : ℝ) := hτn ▸ hτm (Fin.le_last _)
          rcases eq_or_lt_of_le hhi with heq | hlt
          · exact Or.inl heq
          · right
            have h1 := hτpt t.castSucc
            rw [Fin.val_zero, Nat.cast_zero, zero_add] at h1
            have h2 := IsStrictlyPosConvex.boundaryCoord_boundaryParam hC ⟨hlo, hlt⟩
            rw [← h1, ht_last, IsStrictlyPosConvex.boundaryCoord_apply hC 0, Fin.val_zero,
              Nat.cast_zero] at h2
            exact h2.symm
        rcases hτ_eq with hτn' | hτ0'
        · let pts' : Fin (m0 + 1) → E := fun s ↦ pts s.castSucc
          have hrange_eq : Set.range pts' = Set.range pts := by
            ext x; constructor
            · rintro ⟨s, rfl⟩; exact ⟨s.castSucc, rfl⟩
            · rintro ⟨s, rfl⟩
              by_cases hs : s = Fin.last (m0 + 1)
              · refine ⟨⟨m0, Nat.lt_succ_self m0⟩, ?_⟩
                dsimp only [pts']
                rw [hs, show (⟨m0, Nat.lt_succ_self m0⟩ : Fin (m0 + 1)).castSucc = t.castSucc from
                    Fin.ext (by simp [hteq]), ht,
                  show t.succ = Fin.last (m0 + 1) from Fin.ext (by simp [Fin.last, hteq])]
              · exact ⟨⟨s.val, by
                  have := s.isLt
                  have : s.val ≠ m0 + 1 := fun h ↦ hs (Fin.ext h)
                  omega⟩, rfl⟩
          have harc' : IsBoundaryArc C 0 n pts' := by
            refine ⟨⟨fun s ↦ τ s.castSucc, by simpa using hτ0,
              by simpa [Fin.last, show (⟨m0, by omega⟩ : Fin (m0 + 2)) = t.castSucc from
                Fin.ext (by simp [hteq])] using hτn',
              fun a b hab ↦ hτm (Fin.le_def.mpr hab), fun s ↦ hτpt s.castSucc⟩, fun r hr ↦ ?_⟩
            obtain ⟨s, hs⟩ := hpts.covers_side r hr
            obtain ⟨s', hs'⟩ : pts s ∈ Set.range pts' := hrange_eq.symm ▸ Set.mem_range_self s
            exact ⟨s', hs'.symm ▸ hs⟩
          have hlen : chainLength pts' ≤ chainLength pts := by
            rw [chainLength_def, chainLength_def, Fin.sum_univ_castSucc]
            have hlast0 : dist (pts (Fin.last m0).castSucc) (pts (Fin.last m0).succ) = 0 := by
              rw [show Fin.last m0 = t from Fin.ext (by simp [Fin.last, hteq]), ht, dist_self]
            rw [hlast0, add_zero]; rfl
          obtain ⟨m', Q, hQ, hQp, hQv⟩ := ih m0 (Nat.lt_succ_self m0) pts' harc'
          exact ⟨m', Q, hQ, hQp.trans hlen, fun v ↦ (hQv v).trans (by rw [hrange_eq])⟩
        · exfalso
          obtain ⟨s, hs⟩ := hpts.covers_side 1 (by omega)
          have hτs := shifted_param_mem_Icc_of_mem_edgeSet hC le_rfl le_rfl (by omega)
            ⟨hτ0 ▸ hτm (Fin.zero_le s), hτn ▸ hτm (Fin.le_last s)⟩ ((hτpt s).symm ▸ hs)
          by_cases hsl : s = Fin.last (m0 + 1)
          · rw [hsl, hpts.end_eq, iterate_finRotate_n_ab] at hs
            have : C 0 ∉ C.edgeSet ℝ (finRotate n 0) := by
              intro hmem; rw [IsStrictlyPosConvex.mem_edgeSet_iff_of_eq_vertex hC] at hmem
              rcases hmem with h | h
              · have := congrArg Fin.val h; rw [finRotate_val_eq_ab] at this; simp at this; omega
              · have := congrArg (fun x ↦ (finRotate n x).val) h
                rw [Equiv.apply_symm_apply, finRotate_val_eq_ab, finRotate_val_eq_ab,
                  Nat.mod_add_mod, Fin.val_zero, zero_add,
                  Nat.mod_eq_of_lt (by omega : 2 < n)] at this
                omega
            exact this (by simpa using hs)
          · have hle : s ≤ t.castSucc := Fin.le_def.mpr (by
              have : s.val ≠ m0 + 1 := fun h ↦ hsl (Fin.ext h)
              have := s.isLt; simp [hteq]; omega)
            have := hτm hle; push_cast at hτs; linarith [hτs.1]
    · push Not at hadj
      have hτ_strict : StrictMono (fun j : Fin (m0 + 1) ↦ τ j.castSucc) := by
        intro a b hab
        refine lt_of_le_of_ne (hτm (Fin.le_def.mpr hab.le)) fun heq ↦ ?_
        have hstep_le : τ a.castSucc ≤ τ a.succ := hτm (Fin.le_def.mpr (Nat.le_succ a.val))
        have hstep_le2 : τ a.succ ≤ τ b.castSucc := hτm (Fin.le_def.mpr (by
          have : a.val < b.val := hab; simp [Fin.val_succ]; omega))
        have hτeq : τ a.castSucc = τ a.succ := by linarith
        exact hadj a (by rw [hτpt a.castSucc, hτpt a.succ, hτeq])
      have hτ_lt_n : ∀ j : Fin (m0 + 1), τ j.castSucc < (n : ℝ) := fun j ↦ by
        refine lt_of_le_of_ne (hτn ▸ hτm (Fin.le_last _)) fun heq ↦ ?_
        have h1 : τ (Fin.last m0).castSucc ≤ τ (Fin.last m0).succ := hτm (Fin.le_last _)
        have h2 : τ j.castSucc ≤ τ (Fin.last m0).castSucc := hτm (Fin.le_def.mpr (by
          simp [Fin.last]; omega))
        have h1' : τ (Fin.last m0).castSucc ≤ (n : ℝ) := by
          rwa [show (Fin.last m0).succ = Fin.last (m0 + 1) from rfl, hτn] at h1
        have hτeq : τ (Fin.last m0).castSucc = τ (Fin.last m0).succ := by
          rw [show (Fin.last m0).succ = Fin.last (m0 + 1) from rfl, hτn]; linarith
        exact hadj (Fin.last m0) (by rw [hτpt _, hτpt _, hτeq])
      let P : Polygon E (m0 + 1) := ⟨fun j ↦ pts j.castSucc⟩
      have hP_bd : ∀ j : Fin (m0 + 1), P j ∈ C.boundary ℝ := fun j ↦ hpts.mem_boundary j.castSucc
      have hP_coord : ∀ j : Fin (m0 + 1), boundaryCoord C (P j) = τ j.castSucc := fun j ↦ by
        dsimp only [P]; rw [hτpt j.castSucc, Fin.val_zero, Nat.cast_zero, zero_add]
        exact IsStrictlyPosConvex.boundaryCoord_boundaryParam hC
          ⟨hτ0 ▸ hτm (Fin.zero_le _), hτ_lt_n j⟩
      have hP_rng : P.vertexSet = Set.range pts := by
        ext x; constructor
        · rintro ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩
        · rintro ⟨t, rfl⟩
          by_cases ht : t = Fin.last (m0 + 1)
          · exact ⟨0, by rw [ht, hpts.end_eq, iterate_finRotate_n_ab]; exact hpts.start_eq⟩
          · exact ⟨⟨t.val, by
              have : t.val ≠ m0 + 1 := fun h ↦ ht (Fin.ext h)
              have := t.isLt; omega⟩, rfl⟩
      by_cases hcol3 : ∃ (e : Fin n) (a b c : Fin (m0 + 1)),
          a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
          P a ∈ C.edgeSet ℝ e ∧ P b ∈ C.edgeSet ℝ e ∧ P c ∈ C.edgeSet ℝ e
      · obtain ⟨e, a, b, c, hab, hbc, hac, ha, hb, hc⟩ := hcol3
        have hopen_ex : ∃ j : Fin (m0 + 1), 0 < j.val ∧ P j ∈ openEdgeSet C e ∧
            ∃ j' : Fin (m0 + 1), j' ≠ j ∧ P j' ∈ C.edgeSet ℝ e := by
          have hin : ∀ x : Fin (m0 + 1), P x ∈ C.edgeSet ℝ e →
              P x = C e ∨ P x = C (finRotate n e) ∨ P x ∈ openEdgeSet C e := fun x hx ↦ by
            rw [edgeSet_eq_openEdgeSet_union] at hx
            rcases hx with ho | (h1 | h2)
            · exact Or.inr (Or.inr ho)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
          have hPinj : Function.Injective P := fun x y hxy ↦
            hτ_strict.injective (by rw [← hP_coord x, ← hP_coord y, hxy])
          have hmem_open : P a ∈ openEdgeSet C e ∨ P b ∈ openEdgeSet C e ∨
              P c ∈ openEdgeSet C e := by
            rcases hin a ha with ha1 | ha2 | hao
            · rcases hin b hb with hb1 | hb2 | hbo
              · exact (hab (hPinj (ha1.trans hb1.symm))).elim
              · rcases hin c hc with hc1 | hc2 | hco
                · exact (hac (hPinj (ha1.trans hc1.symm))).elim
                · exact (hbc (hPinj (hb2.trans hc2.symm))).elim
                · exact Or.inr (Or.inr hco)
              · exact Or.inr (Or.inl hbo)
            · rcases hin b hb with hb1 | hb2 | hbo
              · rcases hin c hc with hc1 | hc2 | hco
                · exact (hbc (hPinj (hb1.trans hc1.symm))).elim
                · exact (hac (hPinj (ha2.trans hc2.symm))).elim
                · exact Or.inr (Or.inr hco)
              · exact (hab (hPinj (ha2.trans hb2.symm))).elim
              · exact Or.inr (Or.inl hbo)
            · exact Or.inl hao
          have hne0_open : ∀ j : Fin (m0 + 1), P j ∈ openEdgeSet C e → 0 < j.val := fun j hj ↦ by
            refine Nat.pos_of_ne_zero fun h0 ↦ ?_
            have hj0 : j = 0 := Fin.ext h0
            rw [hj0] at hj
            have hP0 : P 0 = C 0 := hpts.start_eq
            rw [hP0] at hj
            exact IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC hj
              (C.apply_mem_vertexSet 0)
          rcases hmem_open with hao | hbo | hco
          · exact ⟨a, hne0_open a hao, hao, b, hab.symm, hb⟩
          · exact ⟨b, hne0_open b hbo, hbo, a, hab, ha⟩
          · exact ⟨c, hne0_open c hco, hco, a, hac, ha⟩
        obtain ⟨j, hj0, hj_open, j', hj'ne, hj'e⟩ := hopen_ex
        have hjm : j.castSucc.val < m0 + 1 := j.isLt
        obtain ⟨h0, hlast, hlen, hrng⟩ := delete_interior_vertex_chain pts hj0 hjm
        have harc' : IsBoundaryArc C 0 n (pts ∘ deleteIdx j.castSucc) := by
          refine ⟨⟨τ ∘ deleteIdx j.castSucc, by simp [h0, hτ0], by simp [hlast, hτn],
            hτm.comp (deleteIdx_mono j.castSucc), fun s ↦ hτpt (deleteIdx j.castSucc s)⟩,
            fun r hr ↦ ?_⟩
          have hr_eq : (finRotate n)^[r] (0 : Fin n) = ⟨r, hr⟩ :=
            Fin.ext (by rw [val_iterate_finRotate_ab, Fin.val_zero, zero_add, Nat.mod_eq_of_lt hr])
          rw [hr_eq]
          by_cases hre : (⟨r, hr⟩ : Fin n) = e
          · rw [hre]
            have hmem : P j' ∈ Set.range (pts ∘ deleteIdx j.castSucc) := (hrng _).mpr ⟨j'.castSucc,
              fun h ↦ hj'ne (Fin.castSucc_injective _ h), rfl⟩
            obtain ⟨s, hs⟩ := hmem
            exact ⟨s, hs.symm ▸ hj'e⟩
          · obtain ⟨t, ht⟩ := hpts.covers_side r hr
            rw [hr_eq] at ht
            have ht_ne : t ≠ j.castSucc := fun heq ↦ by
              rw [heq] at ht
              have hnot : P j ∉ C.edgeSet ℝ ⟨r, hr⟩ := fun hmem ↦ by
                rcases hC.isSimple.eq_vertex_of_mem_edgeSet (Ne.symm hre)
                  (openEdgeSet_subset_edgeSet C e hj_open) hmem with ⟨-, hv⟩ | ⟨-, hv⟩
                · exact IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC hj_open
                    (hv ▸ C.apply_mem_vertexSet _)
                · exact IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC hj_open
                    (hv ▸ C.apply_mem_vertexSet _)
              exact hnot ht
            obtain ⟨s, hs⟩ := (hrng (pts t)).mpr ⟨t, ht_ne, rfl⟩
            exact ⟨s, hs.symm ▸ ht⟩
        have hverts : ∀ v : Fin n,
            C v ∈ Set.range (pts ∘ deleteIdx j.castSucc) ↔ C v ∈ Set.range pts := fun v ↦ by
          rw [hrng]; constructor
          · rintro ⟨t, -, ht⟩; exact ⟨t, ht⟩
          · rintro ⟨t, ht⟩
            refine ⟨t, fun heq ↦ ?_, ht⟩
            rw [heq] at ht
            change P j = C v at ht
            exact IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC hj_open
              (ht ▸ C.apply_mem_vertexSet v)
        obtain ⟨m', Q, hQ, hQp, hQv⟩ :=
          ih m0 (Nat.lt_succ_self m0) (pts ∘ deleteIdx j.castSucc) harc'
        exact ⟨m', Q, hQ, hQp.trans hlen, fun v ↦ (hQv v).trans (hverts v)⟩
      · push Not at hcol3
        have hm3 : 3 ≤ m0 + 1 := by
          classical
          let cov := (Finset.univ : Finset (Fin (m0 + 1))).biUnion fun j ↦
            Finset.univ.filter (fun i : Fin n ↦ P j ∈ C.edgeSet ℝ i)
          have hcov : cov = Finset.univ := by
            ext i; simp only [cov, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]
            obtain ⟨t, ht⟩ := hpts.covers_side i.val i.isLt
            have hi : (finRotate n)^[i.val] (0 : Fin n) = i :=
              Fin.ext (by rw [val_iterate_finRotate_ab, Fin.val_zero, zero_add,
                Nat.mod_eq_of_lt i.isLt])
            rw [hi] at ht
            obtain ⟨j, hj⟩ : pts t ∈ P.vertexSet := hP_rng.symm ▸ Set.mem_range_self t
            exact ⟨j, hj.symm ▸ ht⟩
          have hn_le : n ≤ ∑ j : Fin (m0 + 1),
              (Finset.univ.filter (fun i : Fin n ↦ P j ∈ C.edgeSet ℝ i)).card := by
            calc n = cov.card := by rw [hcov, Finset.card_fin]
              _ ≤ _ := Finset.card_biUnion_le
          have hsum_le : ∑ j : Fin (m0 + 1),
              (Finset.univ.filter (fun i : Fin n ↦ P j ∈ C.edgeSet ℝ i)).card ≤ 2 * (m0 + 1) :=
            (Finset.sum_le_sum fun j _ ↦
              IsStrictlyPosConvex.card_edges_containing_le_two hC (P j)).trans_eq
              (by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm])
          omega
        have hP_conv : P.IsStrictlyPosConvex o :=
          isStrictlyPosConvex_of_strictMono_boundaryCoord_ab hC hm3 hP_bd
            (by simpa only [hP_coord] using hτ_strict)
            (fun i a b c hab hbc hac ⟨ha, hb, hc⟩ ↦ hcol3 i a b c hab hbc hac ha hb hc)
        have hP_ins : IsInscribedIn o P C := by
          refine ⟨hP_conv, ?_, fun i ↦ ?_⟩
          · rw [hull_def]; exact convexHull_min (fun x hx ↦ by
              obtain ⟨j, rfl⟩ := hx; exact C.boundary_subset_hull ℝ (hP_bd j)) (C.convex_hull ℝ)
          · obtain ⟨t, ht⟩ := hpts.covers_side i.val i.isLt
            have hi : (finRotate n)^[i.val] (0 : Fin n) = i :=
              Fin.ext (by rw [val_iterate_finRotate_ab, Fin.val_zero, zero_add,
                Nat.mod_eq_of_lt i.isLt])
            rw [hi] at ht
            obtain ⟨j, hj⟩ : pts t ∈ P.vertexSet := hP_rng.symm ▸ Set.mem_range_self t
            exact ⟨j, hj.symm ▸ ht⟩
        have hP_perim : P.perimeter = chainLength pts := by
          rw [perimeter_def, chainLength_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [edgeLength_def]; dsimp only [P]
          congr 1
          by_cases hjl : j.val + 1 < m0 + 1
          · congr 1
            exact Fin.ext (by rw [Fin.val_castSucc, Fin.coe_finRotate_of_add_one_lt hjl]; rfl)
          · have hjeq : j = Fin.last m0 := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
            subst hjeq
            rw [finRotate_last, show (Fin.last m0).succ = Fin.last (m0 + 1) from rfl,
              hpts.end_eq, iterate_finRotate_n_ab]
            exact hpts.start_eq
        refine ⟨m0 + 1, P, hP_ins, hP_perim.le, fun v ↦ ?_⟩
        rw [cyclicSeq_apply_eq_used_iff, hP_rng]

/-- **Boundary arc to inscribed polygon** (`5 ≤ n`): every closed admissible boundary arc `pts`
of span `n` reduces to an inscribed convex polygon `Q` with `Q.perimeter ≤ chainLength pts` and
the exact same set of used vertices of `C`. -/
theorem exists_inscribed_of_isBoundaryArc {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) {i : Fin n} {m : ℕ} {pts : Fin (m + 1) → E}
    (hpts : IsBoundaryArc C i n pts) :
    ∃ (m' : ℕ) (Q : Polygon E m'), IsInscribedIn o Q C ∧ Q.perimeter ≤ chainLength pts ∧
      ∀ v : Fin n, cyclicSeq C Q v = .used ↔ C v ∈ Set.range pts := by
  let Ci := Polygon.rotate^[i.val] C
  have hCi : Ci.IsStrictlyPosConvex o := (isStrictlyPosConvex_iterate_rotate_ab C i.val).mpr hC
  have harc0 : IsBoundaryArc Ci 0 n pts := by
    obtain ⟨τ, h0, hn', hm, hpt⟩ := hpts.exists_param
    refine ⟨⟨τ, h0, hn', hm, fun t ↦ ?_⟩, fun r hr ↦ ?_⟩
    · rw [hpt t, boundaryParam_iterate_rotate_ab, Fin.val_zero, Nat.cast_zero, zero_add, add_comm]
    · obtain ⟨t, ht⟩ := hpts.covers_side r hr
      refine ⟨t, ?_⟩
      rw [edgeSet_iterate_rotate_ab]
      convert ht using 2
      exact Fin.ext (by rw [val_iterate_finRotate_ab, val_iterate_finRotate_ab,
        val_iterate_finRotate_ab, Fin.val_zero, zero_add, Nat.mod_add_mod, add_comm])
  obtain ⟨m', Q, hQ, hQp, hQv⟩ := exists_inscribed_of_isBoundaryArc_zero hCi hn m pts harc0
  have hQ_C : IsInscribedIn o Q C := (isInscribedIn_iterate_rotate_right_ab Q C i.val).mp hQ
  refine ⟨m', Q, hQ_C, hQp, fun v ↦ ?_⟩
  let v' : Fin n := ⟨(v.val + (n - i.val)) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  have hv' : Ci v' = C v := by
    rw [iterate_rotate_apply_ab]; congr 1
    exact Fin.ext (by rw [val_iterate_finRotate_ab, Nat.mod_add_mod, add_assoc,
      Nat.sub_add_cancel i.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt])
  have h1 := hQv v'
  rw [cyclicSeq_apply_eq_used_iff] at h1 ⊢
  rwa [hv'] at h1

private lemma exists_boundary_inscribed_subset {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    ∀ (m : ℕ) (Q : Polygon E m), IsInscribedIn o Q C →
      ∃ (m₁ : ℕ) (Q₁ : Polygon E m₁), IsInscribedIn o Q₁ C ∧ Q₁.vertexSet ⊆ C.boundary ℝ ∧
        Q₁.vertexSet ⊆ Q.vertexSet ∧ Q₁.perimeter ≤ Q.perimeter ∧
        ∀ x ∈ Q.vertexSet, x ∈ C.boundary ℝ → x ∈ Q₁.vertexSet := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro Q hQ
    by_cases hbd : Q.vertexSet ⊆ C.boundary ℝ
    · exact ⟨m, Q, hQ, hbd, Subset.rfl, le_rfl, fun _ hx _ ↦ hx⟩
    · rw [Set.not_subset] at hbd
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hbd
      have hred : ∀ e : Fin n, ∃ j' : Fin m, j' ≠ j ∧ Q j' ∈ C.edgeSet ℝ e := fun e ↦ by
        obtain ⟨j', hj'⟩ := hQ.side_contains_vertex e
        exact ⟨j', fun h ↦ hj (mem_iUnion.mpr ⟨e, h ▸ hj'⟩), hj'⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hQ.three_le; omega⟩
      obtain ⟨-, hQ', -, hp⟩ := hQ.eraseVertex_of_redundant hC hn j hred
      have hsub : (Q.eraseVertex j).vertexSet ⊆ Q.vertexSet := by
        rintro _ ⟨k, rfl⟩; exact ⟨j.succAbove k, rfl⟩
      have hkeep : ∀ x ∈ Q.vertexSet, x ∈ C.boundary ℝ → x ∈ (Q.eraseVertex j).vertexSet := by
        rintro x ⟨j₀, rfl⟩ hxb
        have hne : j₀ ≠ j := fun h ↦ hj (h ▸ hxb)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
        exact ⟨k, by rw [eraseVertex_apply, hk]⟩
      obtain ⟨m₁, Q₁, hQ₁, hbd₁, hsub₁, hp₁, hkeep₁⟩ :=
        ih m' (Nat.lt_succ_self m') (Q.eraseVertex j) hQ'
      exact ⟨m₁, Q₁, hQ₁, hbd₁, hsub₁.trans hsub, hp₁.trans hp.le,
        fun x hx hxb ↦ hkeep₁ x (hkeep x hx hxb) hxb⟩

/-- **Inscribed polygon using `C i` to closed boundary arc** (`5 ≤ n`): any inscribed polygon `Q`
containing vertex `C i` yields an admissible boundary arc `pts` for `(i, n)` with
`chainLength pts ≤ Q.perimeter`. When `Q.vertexSet ⊆ C.boundary ℝ`, equality `chainLength pts =
Q.perimeter` holds and `Set.range pts = Q.vertexSet`. -/
theorem exists_isBoundaryArc_of_inscribed_used {n m : ℕ} [NeZero n] {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsInscribedIn o Q C)
    {i : Fin n} (hi : C i ∈ Q.vertexSet) :
    (∃ (m' : ℕ) (pts : Fin (m' + 1) → E), IsBoundaryArc C i n pts ∧ chainLength pts ≤ Q.perimeter) ∧
    (Q.vertexSet ⊆ C.boundary ℝ →
      ∃ (m' : ℕ) (pts : Fin (m' + 1) → E), IsBoundaryArc C i n pts ∧
        chainLength pts = Q.perimeter ∧ Set.range pts = Q.vertexSet) := by
  have hbd_build : ∀ {m₁ : ℕ} {Q₁ : Polygon E m₁}, IsInscribedIn o Q₁ C →
      Q₁.vertexSet ⊆ C.boundary ℝ → C i ∈ Q₁.vertexSet →
      ∃ (m' : ℕ) (pts : Fin (m' + 1) → E), IsBoundaryArc C i n pts ∧
        chainLength pts = Q₁.perimeter ∧ Set.range pts = Q₁.vertexSet := by
    intro m₁ Q₁ hQ₁ hbd₁ hi₁
    have : NeZero m₁ := ⟨by have := hQ₁.three_le; omega⟩
    obtain ⟨j₀, hj₀⟩ := hi₁
    have hsm := IsStrictlyPosConvex.strictMono_shifted_boundaryCoord_of_mem_boundary hC
      hQ₁.isStrictlyPosConvex hbd₁ j₀
    let pts : Fin (m₁ + 1) → E := fun t ↦
      if h : t.val < m₁ then Q₁ ((finRotate m₁)^[t.val] j₀) else C i
    let τ : Fin (m₁ + 1) → ℝ := fun t ↦
      if h : t.val < m₁ then
        let t0 := boundaryCoord C (Q₁ j₀)
        let s := boundaryCoord C (Q₁ ((finRotate m₁)^[t.val] j₀))
        if t0 ≤ s then s - t0 else s - t0 + (n : ℝ)
      else (n : ℝ)
    have ht0 : boundaryCoord C (Q₁ j₀) = (i.val : ℝ) := by
      rw [hj₀]; exact IsStrictlyPosConvex.boundaryCoord_apply hC i
    have hτ_mono : Monotone τ := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · by_cases hb : b.val < m₁
        · have ha : a.val < m₁ := lt_trans hlt hb
          simp only [τ, ha, hb, ↓reduceDIte]
          have h := (hsm (show (⟨a.val, ha⟩ : Fin m₁) < ⟨b.val, hb⟩ from hlt)).le
          dsimp only at h
          split_ifs at h ⊢ <;> linarith
        · simp only [τ, hb, ↓reduceDIte]
          by_cases ha : a.val < m₁
          · simp only [ha, ↓reduceDIte]
            set s := boundaryCoord C (Q₁ ((finRotate m₁)^[a.val] j₀))
            have hs_m := boundaryCoord_mem_Ico C
              (hbd₁ (Q₁.apply_mem_vertexSet ((finRotate m₁)^[a.val] j₀)))
            have h0_m := boundaryCoord_mem_Ico C (hbd₁ (Q₁.apply_mem_vertexSet j₀))
            split_ifs with hle
            · linarith [hs_m.2, h0_m.1]
            · linarith
          · simp only [ha, ↓reduceDIte]; exact le_rfl
    have hpts_arc : IsBoundaryArc C i n pts := by
      refine ⟨⟨τ, by simp [τ, NeZero.pos m₁],
        by simp only [τ, Fin.val_last, lt_irrefl, ↓reduceDIte], hτ_mono, fun t ↦ ?_⟩,
        fun r hr ↦ ?_⟩
      · dsimp only [pts, τ]
        by_cases ht : t.val < m₁
        · simp only [ht, ↓reduceDIte, ht0]
          set x := Q₁ ((finRotate m₁)^[t.val] j₀)
          have hxb : x ∈ C.boundary ℝ := hbd₁ (Q₁.apply_mem_vertexSet _)
          split_ifs
          · rw [add_sub_cancel]; exact (boundaryParam_boundaryCoord C hxb).symm
          · rw [show (i.val : ℝ) + (boundaryCoord C x - (i.val : ℝ) + (n : ℝ)) =
                boundaryCoord C x + (n : ℝ) by ring, C.periodic_boundaryParam]
            exact (boundaryParam_boundaryCoord C hxb).symm
        · simp only [ht, ↓reduceDIte]
          exact ((boundaryParam_add_nat_eq_apply C i n).trans
            (congrArg C (iterate_finRotate_n_ab i))).symm
      · obtain ⟨j, hj⟩ := hQ₁.side_contains_vertex ((finRotate n)^[r] i)
        let d := (j.val + (m₁ - j₀.val)) % m₁
        have hd : d < m₁ := Nat.mod_lt _ (NeZero.pos m₁)
        have hjd : (finRotate m₁)^[d] j₀ = j := Fin.ext (by
          rw [val_iterate_finRotate_ab, Nat.add_mod_mod, add_comm j₀.val, add_assoc,
            Nat.sub_add_cancel j₀.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
        refine ⟨⟨d, by omega⟩, ?_⟩
        simp only [pts, hd, ↓reduceDIte, hjd]; exact hj
    have hlen : chainLength pts = Q₁.perimeter := by
      let Q₂ := Polygon.rotate^[j₀.val] Q₁
      have hQ₂_p : Q₂.perimeter = Q₁.perimeter := perimeter_iterate_rotate_ab Q₁ j₀.val
      rw [← hQ₂_p, perimeter_def, chainLength_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [edgeLength_def, iterate_rotate_apply_ab, iterate_rotate_apply_ab]
      have h1 : (finRotate m₁)^[j₀.val] t = (finRotate m₁)^[t.val] j₀ := Fin.ext (by
        rw [val_iterate_finRotate_ab, val_iterate_finRotate_ab, add_comm])
      have h2 : pts t.castSucc = Q₁ ((finRotate m₁)^[t.val] j₀) := by simp [pts, t.isLt]
      have h3 : pts t.succ = Q₁ ((finRotate m₁)^[j₀.val] (finRotate m₁ t)) := by
        by_cases htl : t.val + 1 < m₁
        · simp only [pts, Fin.val_succ, htl, ↓reduceDIte]
          congr 1; exact Fin.ext (by
            rw [val_iterate_finRotate_ab, val_iterate_finRotate_ab,
              Fin.coe_finRotate_of_add_one_lt htl, add_comm])
        · have hteq : t.val + 1 = m₁ := by have := t.isLt; omega
          simp only [pts, Fin.val_succ, htl, ↓reduceDIte]
          rw [← hj₀]; congr 1
          exact Fin.ext (by
            rw [val_iterate_finRotate_ab, finRotate_val_eq_ab, hteq, Nat.mod_self, zero_add,
              Nat.mod_eq_of_lt j₀.isLt])
      rw [h1, h2, h3]
    have hrng : Set.range pts = Q₁.vertexSet := by
      ext x; constructor
      · rintro ⟨t, rfl⟩; dsimp only [pts]; split_ifs
        · exact Q₁.apply_mem_vertexSet _
        · exact ⟨j₀, hj₀⟩
      · rintro ⟨j, rfl⟩
        let d := (j.val + (m₁ - j₀.val)) % m₁
        have hd : d < m₁ := Nat.mod_lt _ (NeZero.pos m₁)
        have hjd : (finRotate m₁)^[d] j₀ = j := Fin.ext (by
          rw [val_iterate_finRotate_ab, Nat.add_mod_mod, add_comm j₀.val, add_assoc,
            Nat.sub_add_cancel j₀.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
        exact ⟨⟨d, by omega⟩, by simp [pts, hd, hjd]⟩
    exact ⟨m₁, pts, hpts_arc, hlen, hrng⟩
  refine ⟨?_, fun hbd ↦ hbd_build hQ hbd hi⟩
  obtain ⟨m₁, Q₁, hQ₁, hbd₁, -, hp₁, hkeep⟩ := exists_boundary_inscribed_subset hC hn m Q hQ
  obtain ⟨m', pts, harc, hlen, -⟩ :=
    hbd_build hQ₁ hbd₁ (hkeep (C i) hi (C.apply_mem_boundary ℝ i))
  exact ⟨m', pts, harc, hlen.le.trans hp₁⟩

/-! ### Section 2: Compactness Cycle Dichotomy on `[0, 1]^n` -/

private noncomputable def cycleLen {n : ℕ} (C : Polygon E n) (s : Fin n → ℝ) : ℝ :=
  ∑ r : Fin n, dist (C.edgePath ℝ r (s r)) (C.edgePath ℝ (finRotate n r) (s (finRotate n r)))

omit [Fact (finrank ℝ E = 2)] in
private lemma continuous_cycleLen {n : ℕ} (C : Polygon E n) : Continuous (cycleLen C) := by
  have hpt : ∀ r : Fin n, Continuous (fun s : Fin n → ℝ ↦ C.edgePath ℝ r (s r)) := fun r ↦ by
    have : (fun s : Fin n → ℝ ↦ C.edgePath ℝ r (s r)) =
        fun s ↦ C r + (s r) • C.edgeVec r := funext fun s ↦ by
      change AffineMap.lineMap _ _ _ = _
      rw [AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]; module
    rw [this]
    exact continuous_const.add ((continuous_apply r).smul continuous_const)
  classical
  have hsum : ∀ S : Finset (Fin n), Continuous (fun s : Fin n → ℝ ↦
      ∑ r ∈ S, dist (C.edgePath ℝ r (s r))
        (C.edgePath ℝ (finRotate n r) (s (finRotate n r)))) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a S ha ih =>
        have : (fun s : Fin n → ℝ ↦
            ∑ r ∈ insert a S, dist (C.edgePath ℝ r (s r))
              (C.edgePath ℝ (finRotate n r) (s (finRotate n r)))) =
            fun s ↦ dist (C.edgePath ℝ a (s a))
              (C.edgePath ℝ (finRotate n a) (s (finRotate n a))) +
              ∑ r ∈ S, dist (C.edgePath ℝ r (s r))
                (C.edgePath ℝ (finRotate n r) (s (finRotate n r))) :=
          funext fun s ↦ Finset.sum_insert ha
        rw [this]; exact ((hpt a).dist (hpt (finRotate n a))).add ih
  exact hsum Finset.univ

private lemma areaForm_edgeVec_openEdge_prev_pos_ab {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (e : Fin n) {x : E}
    (hx : x ∈ openEdgeSet C ((finRotate n).symm e)) :
    0 < o.areaForm (C.edgeVec e) (x - C e) := by
  obtain ⟨s, ⟨-, hs1⟩, hse⟩ := (mem_openEdgeSet_iff_mem_edgePath C _).mp hx
  have hsub : x - C e = (1 - s) • (C ((finRotate n).symm e) - C e) := by
    rw [← hse]; change AffineMap.lineMap _ _ s - C e = _
    rw [AffineMap.lineMap_apply_module, Equiv.apply_symm_apply]; module
  rw [hsub, map_smul, smul_eq_mul]
  have hpos : 0 < o.areaForm (C.edgeVec e) (C ((finRotate n).symm e) - C e) := by
    have h1 := hC.areaForm_edgeVec_pos ((finRotate n).symm e)
    rw [edgeVec_def, edgeVec_def, Equiv.apply_symm_apply, vsub_eq_sub, vsub_eq_sub] at h1
    rw [edgeVec_def, vsub_eq_sub, o.areaForm_swap,
      show C ((finRotate n).symm e) - C e = -(C e - C ((finRotate n).symm e)) by abel,
      map_neg, LinearMap.neg_apply, neg_neg]
    exact h1
  exact mul_pos (sub_pos.mpr hs1) hpos

private lemma areaForm_edgeVec_openEdge_next_pos_ab {n : ℕ} {C : Polygon E n}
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

private lemma exists_cycle_le_perimeter_of_allUnused {n m : ℕ} [NeZero n] {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsInscribedIn o Q C)
    (hall : cyclicSeq C Q = allUnusedSeq n) :
    ∃ s : Fin n → ℝ, (∀ r, s r ∈ Icc (0 : ℝ) 1) ∧ cycleLen C s ≤ Q.perimeter := by
  obtain ⟨m₁, Q₁, hQ₁, hbd₁, hsub₁, hp₁, -⟩ := exists_boundary_inscribed_subset hC hn m Q hQ
  have : NeZero m₁ := ⟨by have := hQ₁.three_le; omega⟩
  obtain ⟨r, hr_sm⟩ :=
    IsStrictlyPosConvex.exists_strictMono_boundaryCoord_rotate hC hQ₁.isStrictlyPosConvex hbd₁
  let Q₂ := Polygon.rotate^[r] Q₁
  have hQ₂_ins : IsInscribedIn o Q₂ C := (isInscribedIn_iterate_rotate_left_ab Q₁ C r).mpr hQ₁
  have hQ₂_perim : Q₂.perimeter = Q₁.perimeter := perimeter_iterate_rotate_ab Q₁ r
  have hQ₂_vset : Q₂.vertexSet = Q₁.vertexSet := vertexSet_iterate_rotate_ab Q₁ r
  have hno_vert : ∀ i : Fin n, C i ∉ Q₂.vertexSet := fun i hi ↦ by
    have hmem : C i ∈ Q.vertexSet := hsub₁ (hQ₂_vset ▸ hi)
    have hused : cyclicSeq C Q i = .used := cyclicSeq_apply_eq_used_iff.mpr hmem
    rw [hall, allUnusedSeq_apply] at hused
    exact (by decide : VertexStatus.unused ≠ VertexStatus.used) hused
  have hopen_ex : ∀ i : Fin n, ∃ j : Fin m₁, ∃ t ∈ Ioo (0 : ℝ) 1, Q₂ j = C.edgePath ℝ i t := by
    intro i
    obtain ⟨j, hj⟩ := hQ₂_ins.side_contains_vertex i
    rw [edgeSet_eq_openEdgeSet_union] at hj
    rcases hj with ho | (h0 | h1)
    · obtain ⟨t, ht, hteq⟩ := (mem_openEdgeSet_iff_mem_edgePath C i).mp ho
      exact ⟨j, t, ht, hteq.symm⟩
    · exact (hno_vert i ⟨j, h0⟩).elim
    · exact (hno_vert (finRotate n i) ⟨j, h1⟩).elim
  choose jof sof hsof_open hsof_eq using hopen_ex
  have hj_strict : StrictMono jof := by
    intro a b hab
    have hca : boundaryCoord C (Q₂ (jof a)) = (a.val : ℝ) + sof a := by
      rw [hsof_eq a]
      exact IsStrictlyPosConvex.boundaryCoord_edgePath hC a ⟨(hsof_open a).1.le, (hsof_open a).2⟩
    have hcb : boundaryCoord C (Q₂ (jof b)) = (b.val : ℝ) + sof b := by
      rw [hsof_eq b]
      exact IsStrictlyPosConvex.boundaryCoord_edgePath hC b ⟨(hsof_open b).1.le, (hsof_open b).2⟩
    have hlt_nat : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
      exact_mod_cast (show a.val + 1 ≤ b.val from hab)
    have hlt_c : boundaryCoord C (Q₂ (jof a)) < boundaryCoord C (Q₂ (jof b)) := by
      linarith [(hsof_open a).2, (hsof_open b).1]
    exact hr_sm.lt_iff_lt.mp hlt_c
  let a : ℕ → ℕ := fun t ↦ if h : t < n then (jof ⟨t, h⟩).val else (jof ⟨0, by omega⟩).val + m₁
  have ha_mono : ∀ t < n, a t ≤ a (t + 1) := fun t ht ↦ by
    by_cases htl : t + 1 < n
    · simp only [a, ht, htl, ↓reduceDIte]
      exact (hj_strict (show (⟨t, ht⟩ : Fin n) < ⟨t + 1, htl⟩ from Nat.lt_succ_self t)).le
    · simp only [a, ht, htl, ↓reduceDIte]
      have := (jof ⟨t, ht⟩).isLt; omega
  have hQ₂_at : ∀ t (ht : t < n),
      Q₂ ((finRotate m₁)^[a t] 0) = C.edgePath ℝ ⟨t, ht⟩ (sof ⟨t, ht⟩) :=
    fun t ht ↦ by
      simp only [a, ht, ↓reduceDIte]
      have hrot : (finRotate m₁)^[(jof ⟨t, ht⟩).val] (0 : Fin m₁) = jof ⟨t, ht⟩ := Fin.ext (by
        rw [val_iterate_finRotate_ab, Fin.val_zero, zero_add, Nat.mod_eq_of_lt (jof ⟨t, ht⟩).isLt])
      rw [hrot, hsof_eq ⟨t, ht⟩]
  have hQ₂_an : Q₂ ((finRotate m₁)^[a n] 0) = C.edgePath ℝ 0 (sof 0) := by
    simp only [a, lt_irrefl, ↓reduceDIte]
    rw [add_comm, Function.iterate_add_apply, iterate_finRotate_n_ab]
    have h0eq : (⟨0, by omega⟩ : Fin n) = 0 := rfl
    have hrot : (finRotate m₁)^[(jof ⟨0, by omega⟩).val] (0 : Fin m₁) = jof 0 := Fin.ext (by
      rw [val_iterate_finRotate_ab, Fin.val_zero, zero_add, Nat.mod_eq_of_lt (jof _).isLt, h0eq])
    rw [hrot, hsof_eq 0]
  have htele : ∀ k ≤ n,
      ∑ t ∈ Finset.range k, ∑ u ∈ Finset.Ico (a t) (a (t + 1)),
        Q₂.edgeLength ((finRotate m₁)^[u] 0) =
      ∑ u ∈ Finset.Ico (a 0) (a k), Q₂.edgeLength ((finRotate m₁)^[u] 0) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have ha0k : a 0 ≤ a k := by
        clear ih; induction k with
        | zero => exact le_rfl
        | succ k' ih' => exact (ih' (by omega)).trans (ha_mono k' (by omega))
      rw [Finset.sum_range_succ, ih (by omega),
        Finset.sum_Ico_consecutive _ ha0k (ha_mono k (by omega))]
  have hcyc_eq : cycleLen C sof =
      ∑ t ∈ Finset.range n,
        dist (Q₂ ((finRotate m₁)^[a t] 0)) (Q₂ ((finRotate m₁)^[a (t + 1)] 0)) := by
    rw [cycleLen, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hQ₂_at t.val t.isLt]
    by_cases htl : t.val + 1 < n
    · rw [hQ₂_at (t.val + 1) htl]
      have hfr : finRotate n t = ⟨t.val + 1, htl⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt htl)
      rw [hfr]
    · have hteq : t.val + 1 = n := by have := t.isLt; omega
      rw [hteq, hQ₂_an]
      have hfr : finRotate n t = 0 := Fin.ext (by rw [finRotate_val_eq_ab, hteq, Nat.mod_self]; rfl)
      rw [hfr]
  have hle_Q₂ : cycleLen C sof ≤ Q₂.perimeter := by
    calc cycleLen C sof
        = ∑ t ∈ Finset.range n,
            dist (Q₂ ((finRotate m₁)^[a t] 0)) (Q₂ ((finRotate m₁)^[a (t + 1)] 0)) := hcyc_eq
      _ ≤ ∑ t ∈ Finset.range n, ∑ u ∈ Finset.Ico (a t) (a (t + 1)),
            Q₂.edgeLength ((finRotate m₁)^[u] 0) :=
          Finset.sum_le_sum fun t ht ↦
            dist_iterate_finRotate_le_sum_Ico_ab Q₂ (ha_mono t (Finset.mem_range.mp ht))
      _ = ∑ u ∈ Finset.Ico (a 0) (a n), Q₂.edgeLength ((finRotate m₁)^[u] 0) := htele n le_rfl
      _ = Q₂.perimeter := by
          have han : a n = a 0 + m₁ := by simp [a, NeZero.pos n]
          rw [han]; exact sum_Ico_edgeLength_eq_perimeter_ab Q₂ (a 0)
  exact ⟨sof, fun r ↦ ⟨(hsof_open r).1.le, (hsof_open r).2.le⟩,
    hle_Q₂.trans (hQ₂_perim.le.trans hp₁)⟩

omit [Fact (finrank ℝ E = 2)] in
private lemma exists_boundaryArc_of_cycle_endpoint {n : ℕ} [NeZero n] (C : Polygon E n)
    {s : Fin n → ℝ} (hs : ∀ r, s r ∈ Icc (0 : ℝ) 1) {r : Fin n} (hr : s r = 0 ∨ s r = 1) :
    ∃ (i₀ : Fin n) (pts : Fin (n + 1) → E), IsBoundaryArc C i₀ n pts ∧
      chainLength pts = cycleLen C s := by
  have hn0 : 0 < n := NeZero.pos n
  rcases hr with hr0 | hr1
  · let pts : Fin (n + 1) → E := fun t ↦
      if h : t.val < n then C.edgePath ℝ ((finRotate n)^[t.val] r) (s ((finRotate n)^[t.val] r))
      else C r
    let τ : Fin (n + 1) → ℝ := fun t ↦
      if h : t.val < n then (t.val : ℝ) + s ((finRotate n)^[t.val] r) else (n : ℝ)
    have hτ_mono : Monotone τ := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · by_cases hb : b.val < n
        · have ha : a.val < n := lt_trans hlt hb
          simp only [τ, ha, hb, ↓reduceDIte]
          have h1 : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
            exact_mod_cast (show a.val + 1 ≤ b.val from hlt)
          linarith [(hs ((finRotate n)^[a.val] r)).2, (hs ((finRotate n)^[b.val] r)).1]
        · simp only [τ, hb, ↓reduceDIte]
          by_cases ha : a.val < n
          · simp only [ha, ↓reduceDIte]
            have h1 : (a.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : a.val + 1 ≤ n)
            linarith [(hs ((finRotate n)^[a.val] r)).2]
          · simp only [ha, ↓reduceDIte]; exact le_rfl
    have harc : IsBoundaryArc C r n pts := by
      refine ⟨⟨τ, by simp [τ, hn0, hr0],
        by simp only [τ, Fin.val_last, lt_irrefl, ↓reduceDIte], hτ_mono, fun t ↦ ?_⟩,
        fun k hk ↦ ?_⟩
      · dsimp only [pts, τ]; split_ifs with ht
        · exact (boundaryParam_add_nat_add_eq_edgePath C r t.val (hs _)).symm
        · exact ((boundaryParam_add_nat_eq_apply C r n).trans
            (congrArg C (iterate_finRotate_n_ab r))).symm
      · refine ⟨⟨k, by omega⟩, ?_⟩
        simp only [pts, hk, ↓reduceDIte]
        exact C.edgePath_mem_edgeSet _ (hs _)
    have hlen : chainLength pts = cycleLen C s := by
      rw [chainLength_def, cycleLen]
      refine Finset.sum_nbij (fun t : Fin n ↦ (finRotate n)^[t.val] r) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ heq ↦ Fin.ext (by
          have hv := congrArg Fin.val heq
          rw [val_iterate_finRotate_ab, val_iterate_finRotate_ab] at hv
          have ha := a.isLt; have hb := b.isLt; have hrlt := r.isLt
          have h1 : (r.val + a.val) % n = (r.val + b.val) % n := hv
          by_cases ha1 : r.val + a.val < n <;> by_cases hb1 : r.val + b.val < n
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h1; omega
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega))
        (fun j _ ↦ ⟨⟨(j.val + (n - r.val)) % n, Nat.mod_lt _ hn0⟩, Finset.mem_coe.mpr
          (Finset.mem_univ _), Fin.ext (by
            rw [val_iterate_finRotate_ab, Nat.add_mod_mod, add_comm r.val, add_assoc,
              Nat.sub_add_cancel r.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])⟩)
        (fun t _ ↦ ?_)
      simp only [pts, Fin.val_castSucc, t.isLt, ↓reduceDIte]
      congr 1
      by_cases htl : t.val + 1 < n
      · simp only [Fin.val_succ, htl, ↓reduceDIte, Function.iterate_succ_apply']
      · have hteq : t.val + 1 = n := by have := t.isLt; omega
        simp only [Fin.val_succ, htl, ↓reduceDIte]
        rw [← Function.iterate_succ_apply' (finRotate n), show t.val.succ = n by omega,
          iterate_finRotate_n_ab, hr0]; simp [edgePath]
    exact ⟨r, pts, harc, hlen⟩
  · let i₀ := finRotate n r
    let pts : Fin (n + 1) → E := fun t ↦
      if h : t.val < n then C.edgePath ℝ ((finRotate n)^[t.val] r) (s ((finRotate n)^[t.val] r))
      else C i₀
    let τ : Fin (n + 1) → ℝ := fun t ↦
      if t.val = 0 then 0
      else if h : t.val < n then ((t.val - 1 : ℕ) : ℝ) + s ((finRotate n)^[t.val] r)
      else (n : ℝ)
    have hτ_mono : Monotone τ := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · by_cases ha0 : a.val = 0
        · simp only [τ, ha0, ↓reduceIte]
          by_cases hb0 : b.val = 0
          · omega
          · simp only [hb0, ↓reduceIte]; split_ifs with hb
            · have := (hs ((finRotate n)^[b.val] r)).1
              have : (0 : ℝ) ≤ ((b.val - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
            · exact Nat.cast_nonneg n
        · by_cases ha : a.val < n
          · have hb0 : b.val ≠ 0 := by have : a.val < b.val := hlt; omega
            simp only [τ, ha0, ha, hb0, ↓reduceIte, ↓reduceDIte]
            split_ifs with hb
            · have h1 : ((a.val - 1 : ℕ) : ℝ) + 1 ≤ ((b.val - 1 : ℕ) : ℝ) := by
                have : a.val < b.val := hlt; exact_mod_cast (by omega : (a.val - 1) + 1 ≤ b.val - 1)
              linarith [(hs ((finRotate n)^[a.val] r)).2, (hs ((finRotate n)^[b.val] r)).1]
            · have h1 : ((a.val - 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
                exact_mod_cast (by omega : (a.val - 1) + 1 ≤ n)
              linarith [(hs ((finRotate n)^[a.val] r)).2]
          · have : a.val < b.val := hlt; omega
    have harc : IsBoundaryArc C i₀ n pts := by
      refine ⟨⟨τ, by simp [τ], by simp [τ, Fin.last, show n ≠ 0 by omega], hτ_mono, fun t ↦ ?_⟩,
        fun k hk ↦ ?_⟩
      · dsimp only [pts, τ]
        by_cases ht0 : t.val = 0
        · simp only [ht0, hn0, ↓reduceIte, ↓reduceDIte, Function.iterate_zero_apply, hr1,
            add_zero, C.boundaryParam_natCast i₀, edgePath, AffineMap.lineMap_apply_one, i₀]
        · by_cases ht : t.val < n
          · simp only [ht0, ht, ↓reduceIte, ↓reduceDIte]
            have heq : (finRotate n)^[t.val - 1] i₀ = (finRotate n)^[t.val] r := by
              dsimp only [i₀]; rw [← Function.iterate_succ_apply (finRotate n),
                show (t.val - 1).succ = t.val by omega]
            rw [← heq]
            exact (boundaryParam_add_nat_add_eq_edgePath C i₀ (t.val - 1) (hs _)).symm
          · simp only [ht0, ht, ↓reduceIte, ↓reduceDIte]
            exact ((boundaryParam_add_nat_eq_apply C i₀ n).trans
              (congrArg C (iterate_finRotate_n_ab i₀))).symm
      · by_cases hk1 : k + 1 < n
        · refine ⟨⟨k + 1, by omega⟩, ?_⟩
          simp only [pts, hk1, ↓reduceDIte]
          have heq : (finRotate n)^[k] i₀ = (finRotate n)^[k + 1] r := by
            dsimp only [i₀]; rw [← Function.iterate_succ_apply (finRotate n)]
          rw [heq]; exact C.edgePath_mem_edgeSet _ (hs _)
        · refine ⟨0, ?_⟩
          have hkeq : k = n - 1 := by omega
          have heq : (finRotate n)^[k] i₀ = r := by
            dsimp only [i₀]; rw [hkeq, ← Function.iterate_succ_apply (finRotate n),
              show (n - 1).succ = n by omega, iterate_finRotate_n_ab]
          simp only [pts, Fin.val_zero, hn0, ↓reduceDIte, Function.iterate_zero_apply, heq]
          exact C.edgePath_mem_edgeSet _ (hs r)
    have hlen : chainLength pts = cycleLen C s := by
      rw [chainLength_def, cycleLen]
      refine Finset.sum_nbij (fun t : Fin n ↦ (finRotate n)^[t.val] r) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ heq ↦ Fin.ext (by
          have hv := congrArg Fin.val heq
          rw [val_iterate_finRotate_ab, val_iterate_finRotate_ab] at hv
          have ha := a.isLt; have hb := b.isLt; have hrlt := r.isLt
          have h1 : (r.val + a.val) % n = (r.val + b.val) % n := hv
          by_cases ha1 : r.val + a.val < n <;> by_cases hb1 : r.val + b.val < n
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h1; omega
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega))
        (fun j _ ↦ ⟨⟨(j.val + (n - r.val)) % n, Nat.mod_lt _ hn0⟩, Finset.mem_coe.mpr
          (Finset.mem_univ _), Fin.ext (by
            rw [val_iterate_finRotate_ab, Nat.add_mod_mod, add_comm r.val, add_assoc,
              Nat.sub_add_cancel r.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])⟩)
        (fun t _ ↦ ?_)
      simp only [pts, Fin.val_castSucc, t.isLt, ↓reduceDIte]
      congr 1
      by_cases htl : t.val + 1 < n
      · simp only [Fin.val_succ, htl, ↓reduceDIte, Function.iterate_succ_apply']
      · have hteq : t.val + 1 = n := by have := t.isLt; omega
        simp only [Fin.val_succ, htl, ↓reduceDIte]
        rw [← Function.iterate_succ_apply' (finRotate n), show t.val.succ = n by omega,
          iterate_finRotate_n_ab, hr1]; simp [edgePath, i₀]
    exact ⟨i₀, pts, harc, hlen⟩

/-- **Compactness dichotomy on `[0, 1]^n`** (`5 ≤ n`): minimizing the `n`-cycle length over
`[0, 1]^n` either yields an interior minimizer forming an all-`N` unfolded minimum-perimeter
inscribed polygon `Q`, or hits a polygon vertex `i₀` giving `minArcLength C i₀ n ≤ Q.perimeter`
for every all-`N` inscribed polygon `Q`. -/
theorem exists_allUnused_minPerimeter_or_minArcLength_le {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    (∃ (τ₀ : ℝ) (Q : Polygon E n), IsUnfoldedOrbit C τ₀ Q ∧
      IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n ∧
      ∀ τ ∈ validUnfoldedParams C, unfoldedLength C τ₀ ≤ unfoldedLength C τ) ∨
    (∃ i₀ : Fin n, ∀ (m : ℕ) (Q : Polygon E m), IsInscribedIn o Q C →
      cyclicSeq C Q = allUnusedSeq n → minArcLength C i₀ n ≤ Q.perimeter) := by
  let K : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨s, hsK, hmin⟩ := hK_comp.exists_isMinOn hK_ne (continuous_cycleLen C).continuousOn
  by_cases hall : ∀ r : Fin n, s r ∈ Ioo (0 : ℝ) 1
  · left
    let Q : Polygon E n := ⟨fun r ↦ C.edgePath ℝ r (s r)⟩
    have hopen : ∀ r : Fin n, Q r ∈ openEdgeSet C r := fun r ↦
      (mem_openEdgeSet_iff_mem_edgePath C r).mpr ⟨s r, hall r, rfl⟩
    have hperim : Q.perimeter = cycleLen C s := by
      rw [perimeter_def, cycleLen]; refine Finset.sum_congr rfl fun r _ ↦ rfl
    have hrefl : ∀ r : Fin n,
        Q r ∈ openSegment ℝ (Q ((finRotate n).symm r))
          (edgeReflection C r (Q (finRotate n r))) := by
      intro r
      have hne_prev : (finRotate n).symm r ≠ r := fun h ↦ by
        have h1 : r = finRotate n r := (finRotate n).symm_apply_eq.mp h
        have hv := congrArg Fin.val h1.symm
        rw [finRotate_val_eq_ab] at hv
        by_cases hlt : r.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show r.val + 1 = n by have := r.isLt; omega, Nat.mod_self] at hv; omega
      have hne_next : finRotate n r ≠ r := fun h ↦ by
        have hv := congrArg Fin.val h
        rw [finRotate_val_eq_ab] at hv
        by_cases hlt : r.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show r.val + 1 = n by have := r.isLt; omega, Nat.mod_self] at hv; omega
      have hloc : ∀ t ∈ Icc (0 : ℝ) 1,
          dist (Q ((finRotate n).symm r)) (C.edgePath ℝ r (s r)) +
            dist (C.edgePath ℝ r (s r)) (Q (finRotate n r)) ≤
          dist (Q ((finRotate n).symm r)) (C.edgePath ℝ r t) +
            dist (C.edgePath ℝ r t) (Q (finRotate n r)) := by
        intro t ht
        let s' := Function.update s r t
        have hs' : s' ∈ K := fun j _ ↦ by
          dsimp only [s']; by_cases hjr : j = r
          · rw [hjr, Function.update_self]; exact ht
          · rw [Function.update_of_ne hjr]; exact hsK j (Set.mem_univ j)
        have hle : cycleLen C s ≤ cycleLen C s' := hmin hs'
        have hdiff : cycleLen C s' - cycleLen C s =
            (dist (Q ((finRotate n).symm r)) (C.edgePath ℝ r t) +
              dist (C.edgePath ℝ r t) (Q (finRotate n r))) -
            (dist (Q ((finRotate n).symm r)) (C.edgePath ℝ r (s r)) +
              dist (C.edgePath ℝ r (s r)) (Q (finRotate n r))) := by
          rw [cycleLen, cycleLen, ← Finset.sum_sub_distrib]
          have hsub : ({(finRotate n).symm r, r} : Finset (Fin n)) ⊆ Finset.univ :=
            Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair hne_prev, Equiv.apply_symm_apply]
            have hsr : s' r = t := Function.update_self r t s
            have hsp : s' ((finRotate n).symm r) = s ((finRotate n).symm r) :=
              Function.update_of_ne hne_prev t s
            have hsn : s' (finRotate n r) = s (finRotate n r) :=
              Function.update_of_ne hne_next t s
            rw [hsr, hsp, hsn]; change (_ - _) + (_ - _) = _; ring
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            have hx2 : finRotate n x ≠ r := fun h ↦
              hx.1 ((finRotate n).eq_symm_apply.mpr h)
            dsimp only [s']
            rw [Function.update_of_ne hx.2, Function.update_of_ne hx2, sub_self]
        linarith
      have hglob := global_min_dist_add_of_Icc_min (hall r) hloc
      have hq1_pos : 0 < o.areaForm (C (finRotate n r) - C r) (Q ((finRotate n).symm r) - C r) :=
        areaForm_edgeVec_openEdge_prev_pos_ab hC r (hopen ((finRotate n).symm r))
      have hq2_pos : 0 < o.areaForm (C (finRotate n r) - C r) (Q (finRotate n r) - C r) :=
        areaForm_edgeVec_openEdge_next_pos_ab hC r (hopen (finRotate n r))
      have hmem_seg : Q r ∈ openSegment ℝ (C r) (C (finRotate n r)) := by
        rw [← openEdgeSet_def]; exact hopen r
      rw [edgeReflection_def]
      exact (opticReflection_iff_collinear_reflection hmem_seg hq1_pos hq2_pos).mp
        ((opticReflection_iff_isMin_dist_add hmem_seg hq1_pos hq2_pos).mpr hglob)
    have hOrb : IsUnfoldedOrbit C (s 0) Q :=
      ⟨hall 0, (startPoint_def C (s 0)).symm, hopen, fun r _ ↦ hrefl r⟩
    have hmin_orb : ∀ τ ∈ validUnfoldedParams C, unfoldedLength C (s 0) ≤ unfoldedLength C τ := by
      intro τ hτ
      rw [validUnfoldedParams_def] at hτ
      obtain ⟨Qτ, hQτ⟩ := hτ
      rw [← hOrb.perimeter_eq (by omega), ← hQτ.perimeter_eq (by omega), hperim]
      choose sτ hsτ_open hsτ_eq using fun r : Fin n ↦
        (mem_openEdgeSet_iff_mem_edgePath C r).mp (hQτ.mem_openEdge r)
      have hQτ_perim : Qτ.perimeter = cycleLen C sτ := by
        rw [perimeter_def, cycleLen]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [edgeLength_def, ← hsτ_eq r, ← hsτ_eq (finRotate n r)]
      rw [hQτ_perim]
      exact hmin fun r _ ↦ ⟨(hsτ_open r).1.le, (hsτ_open r).2.le⟩
    obtain ⟨hQ_min, hQ_seq⟩ := rem_alln_converse hC hn hOrb hmin_orb
    exact ⟨s 0, Q, hOrb, hQ_min, hQ_seq, hmin_orb⟩
  · right
    push Not at hall
    obtain ⟨r, hr_not⟩ := hall
    have hrK := hsK r (Set.mem_univ r)
    have hbd : s r = 0 ∨ s r = 1 := by
      rcases eq_or_lt_of_le hrK.1 with h0 | h0
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le hrK.2 with h1 | h1
        · exact Or.inr h1
        · exact (hr_not ⟨h0, h1⟩).elim
    obtain ⟨i₀, pts, harc, hlen⟩ :=
      exists_boundaryArc_of_cycle_endpoint C (fun j ↦ hsK j (Set.mem_univ j)) hbd
    refine ⟨i₀, fun m Q hQ hallQ ↦ ?_⟩
    obtain ⟨s₀, hs₀, hs₀_le⟩ := exists_cycle_le_perimeter_of_allUnused hC hn hQ hallQ
    have h1 : minArcLength C i₀ n ≤ chainLength pts := minArcLength_le harc
    have h2 : cycleLen C s ≤ cycleLen C s₀ := hmin fun j _ ↦ hs₀ j
    linarith

end ArcInscribedBridge

end Papers.arxiv_2101_03061
