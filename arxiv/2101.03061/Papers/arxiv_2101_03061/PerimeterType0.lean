module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterArcs

import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Type (0) Unfolding Chains and Compactness Reduction for Boundary Arcs

Explicit $O(k)$ Type (0) unfolding construction, optic-reflection characterization, and
compactness reduction on `[0, 1]^(k - 2)` for Type (0) shortest boundary curves in Section 3.1
(lines 326–333) of Ködmön and Lángi (`arXiv:2101.03061`).

## Main declarations

* `arcSuffixUnfold`, `arcUnfoldStart`, `arcUnfoldVec`, `arcUnfoldVert`, `arcUnfoldEdgeVec`
* `arcLam`, `arcSfun`, `arcType0Point`, `IsType0Valid`, `type0ArcLength`
* `isBoundaryArc_arcType0Point`: soundness of `IsType0Valid`
* `isType0Valid_of_optic_chain`: optic-reflection completeness of `IsType0Valid`
* `type0_arc_reduction`: compactness dichotomy on `[0, 1]^(k - 2)`
* `type0ArcLength_eq_some_of_optimal_no_inter`: exact Type (0) optimality criterion

## Source correspondence

* `arxiv_re_revised.tex` (``,
  lines 326, 332): `IsType0Valid`, `type0ArcLength`, `isBoundaryArc_arcType0Point`,
  `isType0Valid_of_optic_chain`, `type0_arc_reduction`,
  `type0ArcLength_eq_some_of_optimal_no_inter`.
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Unfolded Coordinates and Explicit $O(k)$ Type (0) Formula -/

section Type0GeomDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Suffix unfolding map reflecting across edges `i + r + 1, …, i + k - 2` (for `3 ≤ k`). -/
noncomputable def arcSuffixUnfold {n : ℕ} (C : Polygon E n) (i : Fin n) (k r : ℕ) : E ≃ᵃⁱ[ℝ] E :=
  unfoldReflect C ((finRotate n)^[r + 1] i) (k - 2 - r)

theorem arcSuffixUnfold_def {n : ℕ} (C : Polygon E n) (i : Fin n) (k r : ℕ) :
    arcSuffixUnfold C i k r = unfoldReflect C ((finRotate n)^[r + 1] i) (k - 2 - r) := by rfl

theorem arcSuffixUnfold_zero {n : ℕ} (C : Polygon E n) (i : Fin n) (k : ℕ) :
    arcSuffixUnfold C i k 0 = unfoldReflect C (finRotate n i) (k - 2) := by
  simp [arcSuffixUnfold_def]

theorem arcSuffixUnfold_last {n : ℕ} (C : Polygon E n) (i : Fin n) (k : ℕ) :
    arcSuffixUnfold C i k (k - 2) = AffineIsometryEquiv.refl ℝ E := by
  simp [arcSuffixUnfold_def]

theorem arcSuffixUnfold_step {n : ℕ} (C : Polygon E n) (i : Fin n) {k r : ℕ} (hr : r + 1 ≤ k - 2) :
    arcSuffixUnfold C i k r =
      (edgeReflection C ((finRotate n)^[r + 1] i)).trans (arcSuffixUnfold C i k (r + 1)) := by
  rw [arcSuffixUnfold_def, arcSuffixUnfold_def, show k - 2 - r = (k - 2 - (r + 1)) + 1 by omega,
    unfoldReflect_succ_left, ← Function.iterate_succ_apply' (finRotate n)]

/-- Unfolded start point `q_i^*` obtained by reflecting `C i` across the `k - 2` intermediate
edges `i + 1, …, i + k - 2`. -/
noncomputable def arcUnfoldStart {n : ℕ} (C : Polygon E n) (i : Fin n) (k : ℕ) : E :=
  arcSuffixUnfold C i k 0 (C i)

theorem arcUnfoldStart_def {n : ℕ} (C : Polygon E n) (i : Fin n) (k : ℕ) :
    arcUnfoldStart C i k = unfoldReflect C (finRotate n i) (k - 2) (C i) := by
  rw [arcUnfoldStart, arcSuffixUnfold_zero]

/-- Unfolded displacement vector `p_{i+k} - q_i^*`. -/
noncomputable def arcUnfoldVec {n : ℕ} (C : Polygon E n) (i : Fin n) (k : ℕ) : E :=
  C ((finRotate n)^[k] i) - arcUnfoldStart C i k

theorem arcUnfoldVec_def {n : ℕ} (C : Polygon E n) (i : Fin n) (k : ℕ) :
    arcUnfoldVec C i k = C ((finRotate n)^[k] i) - arcUnfoldStart C i k := by rfl

/-- Suffix-unfolded base vertex of intermediate edge `i + r`. -/
noncomputable def arcUnfoldVert {n : ℕ} (C : Polygon E n) (i : Fin n) (k r : ℕ) : E :=
  arcSuffixUnfold C i k r (C ((finRotate n)^[r] i))

theorem arcUnfoldVert_def {n : ℕ} (C : Polygon E n) (i : Fin n) (k r : ℕ) :
    arcUnfoldVert C i k r = arcSuffixUnfold C i k r (C ((finRotate n)^[r] i)) := by rfl

/-- Suffix-unfolded direction vector of intermediate edge `i + r`. -/
noncomputable def arcUnfoldEdgeVec {n : ℕ} (C : Polygon E n) (i : Fin n) (k r : ℕ) : E :=
  (arcSuffixUnfold C i k r).linear (C.edgeVec ((finRotate n)^[r] i))

theorem arcUnfoldEdgeVec_def {n : ℕ} (C : Polygon E n) (i : Fin n) (k r : ℕ) :
    arcUnfoldEdgeVec C i k r =
      (arcSuffixUnfold C i k r).linear (C.edgeVec ((finRotate n)^[r] i)) := by rfl

end Type0GeomDefs

section Type0CoordDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Line parameter `λ_r ∈ [0, 1]` along the unfolded segment `q_i^* → p_{i+k}` where it meets the
`r`-th unfolded intermediate edge line (`1 ≤ r ≤ k - 2`). -/
noncomputable def arcLam (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n)
    (k r : ℕ) : ℝ :=
  if r = 0 then 0
  else if r < k - 1 then
    o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVert C i k r - arcUnfoldStart C i k) /
      o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVec C i k)
  else 1

theorem arcLam_def (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n) (k r : ℕ) :
    arcLam o C i k r =
      if r = 0 then 0
      else if r < k - 1 then
        o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVert C i k r - arcUnfoldStart C i k) /
          o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVec C i k)
      else 1 := by rfl

/-- Edge parameter `s_r` along edge `i + r` of the unfolded intersection point (`1 ≤ r ≤ k - 2`). -/
noncomputable def arcSfun (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n)
    (k r : ℕ) : ℝ :=
  -(o.areaForm (arcUnfoldVec C i k) (arcUnfoldVert C i k r - arcUnfoldStart C i k) /
    o.areaForm (arcUnfoldVec C i k) (arcUnfoldEdgeVec C i k r))

theorem arcSfun_def (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n) (k r : ℕ) :
    arcSfun o C i k r =
      -(o.areaForm (arcUnfoldVec C i k) (arcUnfoldVert C i k r - arcUnfoldStart C i k) /
        o.areaForm (arcUnfoldVec C i k) (arcUnfoldEdgeVec C i k r)) := by rfl

/-- Explicit $O(k)$ candidate Type (0) polygonal chain for `(i, k)` (`k ≥ 3`). -/
noncomputable def arcType0Point (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n)
    (i : Fin n) (k : ℕ) (t : Fin k) : E :=
  if t.val = 0 then C i
  else if t.val < k - 1 then C.edgePath ℝ ((finRotate n)^[t.val] i) (arcSfun o C i k t.val)
  else C ((finRotate n)^[k] i)

theorem arcType0Point_def (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n)
    (k : ℕ) (t : Fin k) :
    arcType0Point o C i k t =
      if t.val = 0 then C i
      else if t.val < k - 1 then C.edgePath ℝ ((finRotate n)^[t.val] i) (arcSfun o C i k t.val)
      else C ((finRotate n)^[k] i) := by rfl

/-- Constructive $O(k)$ validity predicate for a Type (0) unfolded shortest chain from `C i` of
span `k`: transversality, interior open-edge coordinates `s_r ∈ (0, 1)`, and strictly increasing
unfolded segment parameters `0 = λ_0 < λ_1 < … < λ_{k-1} = 1`. -/
def IsType0Valid (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n) (k : ℕ) :
    Prop :=
  3 ≤ k ∧
  (∀ r : ℕ, 1 ≤ r → r ≤ k - 2 →
    o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVec C i k) ≠ 0) ∧
  (∀ r : ℕ, 1 ≤ r → r ≤ k - 2 → arcSfun o C i k r ∈ Ioo (0 : ℝ) 1) ∧
  (∀ r : ℕ, r < k - 1 → arcLam o C i k r < arcLam o C i k (r + 1))

theorem isType0Valid_def (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n)
    (k : ℕ) :
    IsType0Valid o C i k ↔
      3 ≤ k ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ k - 2 →
        o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVec C i k) ≠ 0) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ k - 2 → arcSfun o C i k r ∈ Ioo (0 : ℝ) 1) ∧
      (∀ r : ℕ, r < k - 1 → arcLam o C i k r < arcLam o C i k (r + 1)) := by rfl

/-- Explicit $O(k)$ Type (0) arc length: `some |q_i^* p_{i+k}|` when `IsType0Valid o C i k`, and
`none` otherwise (line 332). -/
noncomputable def type0ArcLength (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n)
    (i : Fin n) (k : ℕ) : Option ℝ := by
  classical
  exact if IsType0Valid o C i k then some (dist (arcUnfoldStart C i k) (C ((finRotate n)^[k] i)))
  else none

theorem type0ArcLength_eq_some_iff {o : Orientation ℝ E (Fin 2)} {n : ℕ} {C : Polygon E n}
    {i : Fin n} {k : ℕ} {L : ℝ} :
    type0ArcLength o C i k = some L ↔
      IsType0Valid o C i k ∧ L = dist (arcUnfoldStart C i k) (C ((finRotate n)^[k] i)) := by
  classical
  simp only [type0ArcLength]
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

end Type0CoordDefs

/-! ### Section 2: Soundness, Completeness, and Compactness Reduction -/

section Type0Theory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

private lemma finRotate_val_eq_t0 {n : ℕ} [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [show x = Fin.last m from Fin.ext (by have := x.isLt; simp; omega), finRotate_last]; simp

private lemma areaForm_edgeVec_openEdge_next_pos_t0 {n : ℕ} {C : Polygon E n}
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

private lemma areaForm_edgeVec_prev_vertex_pos_t0 {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (e : Fin n) :
    0 < o.areaForm (C.edgeVec e) (C ((finRotate n).symm e) - C e) := by
  have hn3 := hC.three_le
  have : NeZero n := ⟨by omega⟩
  have hrot : finRotate n ((finRotate n).symm e) = e := (finRotate n).apply_symm_apply e
  have hne1 : (finRotate n).symm e ≠ e := fun h ↦ by
    have hv := congrArg Fin.val (congrArg (finRotate n) h).symm
    rw [hrot, finRotate_val_eq_t0] at hv
    by_cases hlt : e.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show e.val + 1 = n by have := e.isLt; omega, Nat.mod_self] at hv; omega
  have hne2 : (finRotate n).symm e ≠ finRotate n e := fun h ↦ by
    have hv := congrArg Fin.val (congrArg (finRotate n) h).symm
    rw [hrot, finRotate_val_eq_t0, finRotate_val_eq_t0, Nat.mod_add_mod,
      show e.val + 1 + 1 = e.val + 2 by omega] at hv
    by_cases hlt : e.val + 2 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := e.isLt; omega)] at hv; omega
  have hm := mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane e _ hne1 hne2)
  rwa [vsub_eq_sub] at hm

private lemma areaForm_edgeVec_openEdge_prev_pos_t0 {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (e : Fin n) {x : E}
    (hx : x ∈ openEdgeSet C ((finRotate n).symm e)) :
    0 < o.areaForm (C.edgeVec e) (x - C e) := by
  obtain ⟨s, ⟨-, hs1⟩, hse⟩ := (mem_openEdgeSet_iff_mem_edgePath C _).mp hx
  have hsub : x - C e = (1 - s) • (C ((finRotate n).symm e) - C e) := by
    rw [← hse]; change AffineMap.lineMap _ _ s - C e = _
    rw [(finRotate n).apply_symm_apply e, AffineMap.lineMap_apply_module]; module
  rw [hsub, map_smul, smul_eq_mul]
  exact mul_pos (sub_pos.mpr hs1) (areaForm_edgeVec_prev_vertex_pos_t0 hC e)

private lemma areaForm_edgeVec_next2_vertex_pos_t0 {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (e : Fin n) :
    0 < o.areaForm (C.edgeVec e) (C (finRotate n (finRotate n e)) - C e) := by
  have hpos := hC.areaForm_edgeVec_pos e
  rw [edgeVec_def, edgeVec_def, vsub_eq_sub, vsub_eq_sub] at hpos
  rw [edgeVec_def, vsub_eq_sub,
    show C (finRotate n (finRotate n e)) - C e =
      (C (finRotate n (finRotate n e)) - C (finRotate n e)) + (C (finRotate n e) - C e) by abel,
    map_add, o.areaForm_apply_self, add_zero]
  exact hpos

private lemma eq_smul_add_smul_of_areaForm_ne_zero_t0 {v w d : E}
    (hvw : o.areaForm v w ≠ 0) :
    d = (o.areaForm v d / o.areaForm v w) • w + (o.areaForm w d / o.areaForm w v) • v := by
  set a := o.areaForm v d / o.areaForm v w
  set b := o.areaForm w d / o.areaForm w v
  set z := d - (a • w + b • v)
  have hvz : o.areaForm v z = 0 := by
    dsimp only [z]; rw [map_sub, map_add, map_smul, map_smul, o.areaForm_apply_self, smul_zero,
      add_zero, smul_eq_mul, div_mul_cancel₀ _ hvw, sub_self]
  have hwz : o.areaForm w z = 0 := by
    have hwv : o.areaForm w v ≠ 0 := by rw [o.areaForm_swap]; exact neg_ne_zero.mpr hvw
    dsimp only [z]; rw [map_sub, map_add, map_smul, map_smul, o.areaForm_apply_self, smul_zero,
      zero_add, smul_eq_mul, div_mul_cancel₀ _ hwv, sub_self]
  have hw_ne : w ≠ 0 := fun h ↦ hvw (by rw [h, map_zero])
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
  set c := ⟪w, z⟫ / ‖w‖ ^ 2
  have hspan : z = c • w := by
    have hpyth := o.inner_sq_add_areaForm_sq w (z - c • w)
    have hi : ⟪w, z - c • w⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp only [c]; field_simp [hw2]; ring
    have ha' : o.areaForm w (z - c • w) = 0 := by
      rw [map_sub, map_smul, hwz, o.areaForm_apply_self, smul_zero, sub_zero]
    rw [hi, ha'] at hpyth; simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hpyth
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hpyth.symm).resolve_left hw2)))
  rw [hspan, map_smul, smul_eq_mul] at hvz
  have hz0 : z = 0 := by rw [hspan, (mul_eq_zero.mp hvz).resolve_right hvw, zero_smul]
  exact sub_eq_zero.mp hz0

private lemma arcType0Point_unfolded_eq {n : ℕ} {C : Polygon E n} {i : Fin n} {k : ℕ}
    (hk : 3 ≤ k)
    (htr : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 →
      o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVec C i k) ≠ 0)
    {r : ℕ} (hr : r ≤ k - 2) :
    arcSuffixUnfold C i k r (arcType0Point o C i k ⟨r, by omega⟩) =
      AffineMap.lineMap (arcUnfoldStart C i k) (C ((finRotate n)^[k] i)) (arcLam o C i k r) := by
  by_cases hr0 : r = 0
  · subst hr0; simp [arcType0Point_def, arcLam_def, arcUnfoldStart]
  · have hr1 : 1 ≤ r := by omega
    have hlt : r < k - 1 := by omega
    have hmap := (arcSuffixUnfold C i k r).map_vsub
      (arcType0Point o C i k ⟨r, by omega⟩) (C ((finRotate n)^[r] i))
    rw [vsub_eq_sub, vsub_eq_sub] at hmap
    have hqdiff : arcType0Point o C i k ⟨r, by omega⟩ - C ((finRotate n)^[r] i) =
        arcSfun o C i k r • C.edgeVec ((finRotate n)^[r] i) := by
      simp only [arcType0Point_def, hr0, hlt, ↓reduceIte]
      change AffineMap.lineMap _ _ (arcSfun o C i k r) - C _ = _
      rw [AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]; module
    rw [hqdiff, map_smul] at hmap
    have hsum : arcSuffixUnfold C i k r (arcType0Point o C i k ⟨r, by omega⟩) =
        arcUnfoldVert C i k r + arcSfun o C i k r • arcUnfoldEdgeVec C i k r := by
      change arcSfun o C i k r • arcUnfoldEdgeVec C i k r =
        arcSuffixUnfold C i k r (arcType0Point o C i k ⟨r, by omega⟩) -
          arcUnfoldVert C i k r at hmap
      calc arcSuffixUnfold C i k r (arcType0Point o C i k ⟨r, by omega⟩)
          = arcUnfoldVert C i k r +
              (arcSuffixUnfold C i k r (arcType0Point o C i k ⟨r, by omega⟩) -
                arcUnfoldVert C i k r) := by abel
        _ = _ := by rw [← hmap]
    have hcram := eq_smul_add_smul_of_areaForm_ne_zero_t0 (o := o)
      (d := arcUnfoldVert C i k r - arcUnfoldStart C i k) (htr r hr1 hr)
    have hlam : arcLam o C i k r =
        o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVert C i k r - arcUnfoldStart C i k) /
          o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVec C i k) := by
      simp [arcLam_def, hr0, hlt]
    set c := o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVert C i k r - arcUnfoldStart C i k) /
      o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVec C i k)
    rw [hsum, hlam, AffineMap.lineMap_apply_module,
      show (1 - c) • arcUnfoldStart C i k + c • C ((finRotate n)^[k] i) =
        arcUnfoldStart C i k + c • arcUnfoldVec C i k by rw [arcUnfoldVec_def]; module,
      arcSfun_def]
    have hdiff : arcUnfoldVert C i k r + (-(o.areaForm (arcUnfoldVec C i k)
          (arcUnfoldVert C i k r - arcUnfoldStart C i k) /
          o.areaForm (arcUnfoldVec C i k) (arcUnfoldEdgeVec C i k r))) • arcUnfoldEdgeVec C i k r -
        arcUnfoldStart C i k = c • arcUnfoldVec C i k := by
      calc _ = (arcUnfoldVert C i k r - arcUnfoldStart C i k) -
            (o.areaForm (arcUnfoldVec C i k) (arcUnfoldVert C i k r - arcUnfoldStart C i k) /
              o.areaForm (arcUnfoldVec C i k) (arcUnfoldEdgeVec C i k r)) •
                arcUnfoldEdgeVec C i k r := by module
        _ = _ := by nth_rw 1 [hcram]; dsimp only [c]; abel
    rw [← hdiff]; abel

/-- **Type (0) Soundness**: when `IsType0Valid o C i k` holds (`k ≤ n`), the explicit chain
`arcType0Point o C i k` (indexed by `Fin ((k - 1) + 1)`) is an admissible boundary arc of length
`dist (arcUnfoldStart C i k) (C ((finRotate n)^[k] i))` with no intermediate used vertices. -/
theorem isBoundaryArc_arcType0Point {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i : Fin n} {k : ℕ} (hkn : k ≤ n) (hval : IsType0Valid o C i k) :
    let pts : Fin ((k - 1) + 1) → E :=
      fun t ↦ arcType0Point o C i k ⟨t.val, by have := hval.1; omega⟩
    IsBoundaryArc C i k pts ∧
      chainLength pts = dist (arcUnfoldStart C i k) (C ((finRotate n)^[k] i)) ∧
      intermediateUsedVertices C i k pts = ∅ := by
  rcases hval with ⟨hk3, htr, hs, hlam⟩
  dsimp only
  set pts : Fin ((k - 1) + 1) → E := fun t ↦ arcType0Point o C i k ⟨t.val, by omega⟩
  let τ : Fin ((k - 1) + 1) → ℝ := fun t ↦
    if t.val = 0 then 0
    else if t.val < k - 1 then (t.val : ℝ) + arcSfun o C i k t.val
    else (k : ℝ)
  have hτ_mono : Monotone τ := by
    intro a b hab
    have hlt_a : ∀ t : Fin ((k - 1) + 1), t.val ≠ 0 → t.val < k - 1 →
        (t.val : ℝ) < τ t ∧ τ t < (t.val : ℝ) + 1 := fun t h0 h1 ↦ by
      have hmem := hs t.val (by omega) (by omega)
      simp only [τ, h0, h1, ↓reduceIte]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hv : a.val < b.val := hlt
      by_cases ha0 : a.val = 0
      · simp only [τ, ha0, ↓reduceIte]
        by_cases hb0 : b.val = 0
        · omega
        · by_cases hb1 : b.val < k - 1
          · have := (hlt_a b hb0 hb1).1
            have : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
            linarith
          · simp only [hb0, hb1, ↓reduceIte]; exact Nat.cast_nonneg k
      · by_cases ha1 : a.val < k - 1
        · have ha_hi := (hlt_a a ha0 ha1).2
          by_cases hb0 : b.val = 0
          · omega
          · by_cases hb1 : b.val < k - 1
            · have hb_lo := (hlt_a b hb0 hb1).1
              have : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
                exact_mod_cast (by omega : a.val + 1 ≤ b.val)
              linarith
            · simp only [τ, hb0, hb1, ↓reduceIte]
              have : (a.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : a.val + 1 ≤ k)
              linarith
        · omega
  have hpts_arc : IsBoundaryArc C i k pts := by
    refine ⟨⟨τ, by simp [τ], by simp [τ, Fin.last, show k - 1 ≠ 0 by omega], hτ_mono,
      fun t ↦ ?_⟩, fun r hr ↦ ?_⟩
    · dsimp only [pts, τ, arcType0Point]
      split_ifs with h0 h1
      · simp [C.boundaryParam_natCast i]
      · have hmem := hs t.val (by omega) (by omega)
        exact (boundaryParam_add_nat_add_eq_edgePath C i t.val ⟨hmem.1.le, hmem.2.le⟩).symm
      · exact (boundaryParam_add_nat_eq_apply C i k).symm
    · by_cases hr0 : r = 0
      · subst hr0; refine ⟨0, ?_⟩
        simp only [pts, Fin.val_zero, arcType0Point_def, ↓reduceIte]
        exact C.apply_mem_edgeSet_self ℝ i
      · by_cases hr1 : r < k - 1
        · refine ⟨⟨r, by omega⟩, ?_⟩
          simp only [pts, arcType0Point_def, hr0, hr1, ↓reduceIte]
          have hmem := hs r (by omega) (by omega)
          exact C.edgePath_mem_edgeSet _ ⟨hmem.1.le, hmem.2.le⟩
        · refine ⟨Fin.last (k - 1), ?_⟩
          have hne0 : k - 1 ≠ 0 := by omega
          simp only [pts, Fin.val_last, arcType0Point_def, hne0, lt_irrefl, ↓reduceIte]
          rw [show k = r + 1 by omega, Function.iterate_succ_apply']
          exact C.apply_finRotate_mem_edgeSet ℝ _
  have hlen : chainLength pts = dist (arcUnfoldStart C i k) (C ((finRotate n)^[k] i)) := by
    have hstep : ∀ r : Fin (k - 1),
        dist (pts r.castSucc) (pts r.succ) =
          (arcLam o C i k (r.val + 1) - arcLam o C i k r.val) * ‖arcUnfoldVec C i k‖ := by
      intro r
      have hr : r.val ≤ k - 2 := by omega
      have h1 := arcType0Point_unfolded_eq hk3 htr hr
      have h2 : arcSuffixUnfold C i k r.val (pts r.succ) =
          AffineMap.lineMap (arcUnfoldStart C i k) (C ((finRotate n)^[k] i))
            (arcLam o C i k (r.val + 1)) := by
        by_cases hlt : r.val + 1 ≤ k - 2
        · rw [arcSuffixUnfold_step C i hlt]
          change arcSuffixUnfold C i k (r.val + 1)
            (edgeReflection C ((finRotate n)^[r.val + 1] i) (pts r.succ)) = _
          have hfix : edgeReflection C ((finRotate n)^[r.val + 1] i) (pts r.succ) = pts r.succ :=
            edgeReflection_apply_of_mem_edgeLine C _ (by
              simp only [pts, Fin.val_succ, arcType0Point_def, show r.val + 1 ≠ 0 by omega,
                show r.val + 1 < k - 1 by omega, ↓reduceIte]
              exact edgePath_mem_edgeLine C _ _)
          rw [hfix]; exact arcType0Point_unfolded_eq hk3 htr hlt
        · have heq : r.val = k - 2 := by omega
          have hlam1 : arcLam o C i k (r.val + 1) = 1 := by
            simp [arcLam_def, show ¬ r.val + 1 < k - 1 by omega]
          have hend : pts r.succ = C ((finRotate n)^[k] i) := by
            simp [pts, Fin.val_succ, arcType0Point_def, show ¬ r.val + 1 < k - 1 by omega]
          rw [hlam1, AffineMap.lineMap_apply_one, heq, arcSuffixUnfold_last, hend]; rfl
      have hmap := (arcSuffixUnfold C i k r.val).map_vsub (pts r.succ) (pts r.castSucc)
      rw [vsub_eq_sub, vsub_eq_sub, h2, show arcSuffixUnfold C i k r.val (pts r.castSucc) =
          AffineMap.lineMap (arcUnfoldStart C i k) (C ((finRotate n)^[k] i)) (arcLam o C i k r.val)
        from h1] at hmap
      change (arcSuffixUnfold C i k r.val).linear (pts r.succ - pts r.castSucc) = _ at hmap
      have hdiff : (arcSuffixUnfold C i k r.val).linear (pts r.succ - pts r.castSucc) =
          (arcLam o C i k (r.val + 1) - arcLam o C i k r.val) • arcUnfoldVec C i k := by
        rw [hmap, arcUnfoldVec_def]; simp only [AffineMap.lineMap_apply_module]; module
      have hnorm : ‖(arcSuffixUnfold C i k r.val).linear (pts r.succ - pts r.castSucc)‖ =
          ‖pts r.succ - pts r.castSucc‖ :=
        (arcSuffixUnfold C i k r.val).linearIsometryEquiv.norm_map _
      rw [dist_comm, dist_eq_norm, ← hnorm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hlam r.val r.isLt).le)]
    rw [chainLength_def]
    calc ∑ r : Fin (k - 1), dist (pts r.castSucc) (pts r.succ)
        = ∑ r : Fin (k - 1),
            (arcLam o C i k (r.val + 1) - arcLam o C i k r.val) * ‖arcUnfoldVec C i k‖ :=
          Finset.sum_congr rfl fun r _ ↦ hstep r
      _ = (∑ r ∈ Finset.range (k - 1), (arcLam o C i k (r + 1) - arcLam o C i k r)) *
            ‖arcUnfoldVec C i k‖ := by
          rw [← Finset.sum_mul,
            Fin.sum_univ_eq_sum_range (fun r ↦ arcLam o C i k (r + 1) - arcLam o C i k r)]
      _ = (arcLam o C i k (k - 1) - arcLam o C i k 0) * ‖arcUnfoldVec C i k‖ := by
          rw [Finset.sum_range_sub (fun r ↦ arcLam o C i k r) (k - 1)]
      _ = ‖arcUnfoldVec C i k‖ := by simp [arcLam_def, show k - 1 ≠ 0 by omega]
      _ = dist (arcUnfoldStart C i k) (C ((finRotate n)^[k] i)) := by
          rw [dist_comm, dist_eq_norm, arcUnfoldVec_def]
  have hinter : intermediateUsedVertices C i k pts = ∅ := by
    ext v; simp only [mem_intermediateUsedVertices_iff, Finset.notMem_empty, iff_false]
    rintro ⟨⟨u, hu1, huk, rfl⟩, ⟨t, ht⟩⟩
    have hτt : τ t = (u : ℝ) := shifted_param_eq_of_apply_eq hC hkn hu1 huk
      ⟨by rw [show (0 : ℝ) = τ 0 by simp [τ]]; exact hτ_mono (Fin.zero_le t),
       by rw [show (k : ℝ) = τ (Fin.last (k - 1)) by simp [τ, Fin.last, show k - 1 ≠ 0 by omega]]
          exact hτ_mono (Fin.le_last t)⟩
      (by
        have : pts t = C.boundaryParam ((i.val : ℝ) + τ t) := by
          dsimp only [pts, τ, arcType0Point]; split_ifs with h0 h1
          · simp [C.boundaryParam_natCast i]
          · have hmem := hs t.val (by omega) (by omega)
            exact (boundaryParam_add_nat_add_eq_edgePath C i t.val ⟨hmem.1.le, hmem.2.le⟩).symm
          · exact (boundaryParam_add_nat_eq_apply C i k).symm
        exact this.symm.trans ht)
    dsimp only [τ] at hτt; split_ifs at hτt with h0 h1
    · have : u = 0 := by exact_mod_cast hτt.symm
      omega
    · have hmem := hs t.val (by omega) (by omega)
      have h1' : (t.val : ℝ) < (u : ℝ) := by linarith [hmem.1]
      have h2' : (u : ℝ) < (t.val : ℝ) + 1 := by linarith [hmem.2]
      have h1n : t.val < u := by exact_mod_cast h1'
      have h2n : u < t.val + 1 := by exact_mod_cast h2'
      omega
    · have : k = u := by exact_mod_cast hτt
      omega
  exact ⟨hpts_arc, hlen, hinter⟩

omit [Fact (finrank ℝ E = 2)] in
private lemma arc_unfolded_points_param {n : ℕ} {C : Polygon E n} {i : Fin n} {k : ℕ} (hk : 3 ≤ k)
    {q : ℕ → E} (hq0 : q 0 = C i) (hqend : q (k - 1) = C ((finRotate n)^[k] i))
    (hline : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 → q r ∈ edgeLine C ((finRotate n)^[r] i))
    (hrefl : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 →
      q r ∈ openSegment ℝ (q (r - 1)) (edgeReflection C ((finRotate n)^[r] i) (q (r + 1)))) :
    let y : ℕ → E := fun r ↦ if r < k - 1 then arcSuffixUnfold C i k r (q r) else q (k - 1)
    ∃ μ : ℕ → ℝ, μ 0 = 0 ∧ μ (k - 1) = 1 ∧ (∀ r < k - 1, μ r < μ (r + 1)) ∧
      ∀ r ≤ k - 1,
        y r = AffineMap.lineMap (arcUnfoldStart C i k) (C ((finRotate n)^[k] i)) (μ r) := by
  dsimp only
  set y : ℕ → E := fun r ↦ if r < k - 1 then arcSuffixUnfold C i k r (q r) else q (k - 1)
  have hseg_r : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 →
      y r ∈ openSegment ℝ (arcUnfoldStart C i k) (y (r + 1)) := by
    intro r hr1 hr2
    have hchain := (unfoldReflect_chain_collinear_and_dist C (finRotate n i) r q
      (fun t ht ↦ by
        rw [← Function.iterate_succ_apply (finRotate n) t i]
        exact hline (t + 1) (by omega) (by omega))
      (fun t ht ↦ by
        rw [← Function.iterate_succ_apply (finRotate n) t i]
        simpa [Nat.add_sub_cancel] using hrefl (t + 1) (by omega) (by omega))).1 hr1
    rw [hq0] at hchain
    have hmap : arcSuffixUnfold C i k r (q r) ∈ openSegment ℝ
        (arcSuffixUnfold C i k r (unfoldReflect C (finRotate n i) r (C i)))
        (arcSuffixUnfold C i k r (q (r + 1))) := by
      rw [openSegment_eq_image_lineMap] at hchain ⊢
      obtain ⟨t, ht, hqt⟩ := hchain
      exact ⟨t, ht, by
        rw [← hqt]; exact ((arcSuffixUnfold C i k r).toAffineMap.apply_lineMap _ _ t).symm⟩
    have hstart : arcSuffixUnfold C i k r (unfoldReflect C (finRotate n i) r (C i)) =
        arcUnfoldStart C i k := by
      rw [arcSuffixUnfold_def, arcUnfoldStart_def]
      change ((unfoldReflect C (finRotate n i) r).trans
        (unfoldReflect C ((finRotate n)^[r + 1] i) (k - 2 - r))) (C i) = _
      rw [show (finRotate n)^[r + 1] i = (finRotate n)^[r] (finRotate n i) by
        rw [Function.iterate_succ_apply], unfoldReflect_add, Nat.add_sub_cancel' hr2]
    have hnext : arcSuffixUnfold C i k r (q (r + 1)) = y (r + 1) := by
      by_cases hlt : r + 1 < k - 1
      · simp only [y, hlt, ↓reduceIte]
        rw [arcSuffixUnfold_step C i (by omega)]
        change arcSuffixUnfold C i k (r + 1)
          (edgeReflection C ((finRotate n)^[r + 1] i) (q (r + 1))) = _
        rw [edgeReflection_apply_of_mem_edgeLine C _ (hline (r + 1) (by omega) (by omega))]
      · have heq : r = k - 2 := by omega
        simp only [y, heq, show k - 2 + 1 = k - 1 by omega, arcSuffixUnfold_last, lt_irrefl,
          ↓reduceIte]; rfl
    have hyr : y r = arcSuffixUnfold C i k r (q r) := by simp [y, show r < k - 1 by omega]
    rwa [← hyr, hstart, hnext] at hmap
  have hind : ∀ d : ℕ, d ≤ k - 1 →
      ∃ t : ℕ → ℝ, t 0 = 0 ∧ t (k - 1) = 1 ∧
        (∀ r, k - 1 - d ≤ r → r < k - 1 → t r < t (r + 1)) ∧
        (∀ r, k - 1 - d ≤ r → r ≤ k - 1 →
          y r = AffineMap.lineMap (arcUnfoldStart C i k) (C ((finRotate n)^[k] i)) (t r)) ∧
        (∀ r, k - 1 - d ≤ r → r < k - 1 → 0 < t r ∨ r = 0) := by
    intro d hd
    induction d with
    | zero =>
        refine ⟨fun r ↦ if r < k - 1 then 0 else 1, by simp [show 0 < k - 1 by omega],
          by simp, fun r hr1 hr2 ↦ by omega, fun r hr1 hr2 ↦ ?_, fun r hr1 hr2 ↦ by omega⟩
        have hr : r = k - 1 := by omega
        subst hr; simp [y, hqend]
    | succ d ih =>
        obtain ⟨t, ht0, htn, ht_mono, ht_eq, ht_pos⟩ := ih (by omega)
        set r₀ := k - 1 - (d + 1)
        by_cases hr₀0 : r₀ = 0
        · refine ⟨t, ht0, htn, fun r hr1 hr2 ↦ ?_, fun r hr1 hr2 ↦ ?_, fun r hr1 hr2 ↦ ?_⟩
          · by_cases hreq : r = 0
            · subst hreq; rw [ht0]
              have h1 : 0 < t 1 ∨ (1 : ℕ) = 0 := ht_pos 1 (by omega) (by omega)
              exact h1.resolve_right (by omega)
            · exact ht_mono r (by omega) hr2
          · by_cases hreq : r = 0
            · subst hreq; simp [y, show 0 < k - 1 by omega, hq0, ht0, arcUnfoldStart]
            · exact ht_eq r (by omega) hr2
          · by_cases hreq : r = 0
            · exact Or.inr hreq
            · exact ht_pos r (by omega) hr2
        · have hr₀1 : 1 ≤ r₀ := by omega
          have hr₀2 : r₀ ≤ k - 2 := by omega
          have hseg := hseg_r r₀ hr₀1 hr₀2
          rw [openSegment_eq_image_lineMap] at hseg
          obtain ⟨α, ⟨hα0, hα1⟩, hαeq⟩ := hseg
          have hnext_eq := ht_eq (r₀ + 1) (by omega) (by omega)
          have hnext_pos : 0 < t (r₀ + 1) := by
            by_cases hlast : r₀ + 1 = k - 1
            · rw [hlast, htn]; exact zero_lt_one
            · exact (ht_pos (r₀ + 1) (by omega) (by omega)).resolve_right (by omega)
          let t' : ℕ → ℝ := fun r ↦ if r = r₀ then α * t (r₀ + 1) else t r
          refine ⟨t', by simp [t', Ne.symm hr₀0, ht0], by simp [t', show k - 1 ≠ r₀ by omega, htn],
            fun r hr1 hr2 ↦ ?_, fun r hr1 hr2 ↦ ?_, fun r hr1 hr2 ↦ ?_⟩
          · by_cases hreq : r = r₀
            · subst hreq; simp only [t', ↓reduceIte, show r₀ + 1 ≠ r₀ by omega]
              nlinarith
            · have hrgt : k - 1 - d ≤ r := by omega
              simp only [t', hreq, show r + 1 ≠ r₀ by omega, ↓reduceIte]
              exact ht_mono r hrgt hr2
          · by_cases hreq : r = r₀
            · subst hreq; simp only [t', ↓reduceIte]
              rw [← hαeq, hnext_eq, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
                AffineMap.lineMap_apply_module]; module
            · simp only [t', hreq, ↓reduceIte]; exact ht_eq r (by omega) hr2
          · by_cases hreq : r = r₀
            · subst hreq; simp only [t', ↓reduceIte]; exact Or.inl (mul_pos hα0 hnext_pos)
            · simp only [t', hreq, ↓reduceIte]; exact ht_pos r (by omega) hr2
  obtain ⟨μ, hμ0, hμn, hμm, hμeq, -⟩ := hind (k - 1) le_rfl
  exact ⟨μ, hμ0, hμn, fun r hr ↦ hμm r (by omega) hr, fun r hr ↦ hμeq r (by omega) hr⟩

/-- **Type (0) Completeness**: any interior chain `q 0 = C i`, `q r ∈ openEdgeSet C (i + r)`
(`1 ≤ r ≤ k - 2`), `q (k - 1) = C (i + k)` satisfying optic reflection collinearity at every
interior vertex certifies `IsType0Valid o C i k` and has total length equal to the unfolded
distance `dist (arcUnfoldStart C i k) (C ((finRotate n)^[k] i))`. -/
theorem isType0Valid_of_optic_chain {n : ℕ} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    {i : Fin n} {k : ℕ} (hk3 : 3 ≤ k) {q : ℕ → E} (hq0 : q 0 = C i)
    (hqend : q (k - 1) = C ((finRotate n)^[k] i))
    (hopen : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 → q r ∈ openEdgeSet C ((finRotate n)^[r] i))
    (hrefl : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 →
      q r ∈ openSegment ℝ (q (r - 1)) (edgeReflection C ((finRotate n)^[r] i) (q (r + 1)))) :
    IsType0Valid o C i k ∧
      type0ArcLength o C i k = some (∑ r ∈ Finset.range (k - 1), dist (q r) (q (r + 1))) := by
  have hline : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 → q r ∈ edgeLine C ((finRotate n)^[r] i) :=
    fun r h1 h2 ↦ openEdgeSet_subset_edgeLine C _ (hopen r h1 h2)
  obtain ⟨μ, hμ0, hμn, hμm, hμeq⟩ := arc_unfolded_points_param hk3 hq0 hqend hline hrefl
  have hstep : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 →
      (arcSuffixUnfold C i k r).linear (q (r + 1) - q r) =
        (μ (r + 1) - μ r) • arcUnfoldVec C i k := fun r hr1 hr2 ↦ by
    have hyr := hμeq r (by omega); simp only [show r < k - 1 by omega, ↓reduceIte] at hyr
    have hyr1 := hμeq (r + 1) (by omega); dsimp only at hyr1
    have hnext : arcSuffixUnfold C i k r (q (r + 1)) =
        if r + 1 < k - 1 then arcSuffixUnfold C i k (r + 1) (q (r + 1)) else q (k - 1) := by
      by_cases hlt : r + 1 < k - 1
      · simp only [hlt, ↓reduceIte]; rw [arcSuffixUnfold_step C i (by omega)]
        change arcSuffixUnfold C i k (r + 1)
          (edgeReflection C ((finRotate n)^[r + 1] i) (q (r + 1))) = _
        rw [edgeReflection_apply_of_mem_edgeLine C _ (hline (r + 1) (by omega) (by omega))]
      · have heq : r = k - 2 := by omega
        simp only [heq, show k - 2 + 1 = k - 1 by omega, arcSuffixUnfold_last, lt_irrefl,
          ↓reduceIte]; rfl
    have hmap := (arcSuffixUnfold C i k r).map_vsub (q (r + 1)) (q r)
    rw [vsub_eq_sub, vsub_eq_sub, hnext, hyr, hyr1] at hmap
    change (arcSuffixUnfold C i k r).linear _ = _ at hmap
    rw [hmap, arcUnfoldVec_def]; simp only [AffineMap.lineMap_apply_module]; module
  have htr : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 →
      o.areaForm (arcUnfoldEdgeVec C i k r) (arcUnfoldVec C i k) ≠ 0 := by
    intro r hr1 hr2 hzero
    have hdet : LinearMap.det (arcSuffixUnfold C i k r).linear.toLinearMap =
        (-1 : ℝ) ^ (k - 2 - r) := det_linear_unfoldReflect o hC _ _
    have harea := o.areaForm_comp_linearMap (arcSuffixUnfold C i k r).linear.toLinearMap
      (C.edgeVec ((finRotate n)^[r] i)) (q (r + 1) - q r)
    change o.areaForm (arcUnfoldEdgeVec C i k r) ((arcSuffixUnfold C i k r).linear _) = _ at harea
    rw [hstep r hr1 hr2, map_smul, smul_eq_mul, hzero, mul_zero, hdet] at harea
    have hq_zero : o.areaForm (C.edgeVec ((finRotate n)^[r] i)) (q (r + 1) - q r) = 0 :=
      (mul_eq_zero.mp harea.symm).resolve_left (pow_ne_zero _ (by norm_num))
    obtain ⟨s, -, hse⟩ := (mem_openEdgeSet_iff_mem_edgePath C _).mp (hopen r hr1 hr2)
    have hpos : 0 < o.areaForm (C.edgeVec ((finRotate n)^[r] i))
        (q (r + 1) - C ((finRotate n)^[r] i)) := by
      by_cases hlt : r + 1 ≤ k - 2
      · refine areaForm_edgeVec_openEdge_next_pos_t0 hC ((finRotate n)^[r] i) ?_
        rw [← Function.iterate_succ_apply' (finRotate n)]; exact hopen (r + 1) (by omega) hlt
      · have heq : r + 1 = k - 1 := by omega
        rw [heq, hqend, show k = (r + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
        exact areaForm_edgeVec_next2_vertex_pos_t0 hC _
    have hdiff : q (r + 1) - q r =
        (q (r + 1) - C ((finRotate n)^[r] i)) - s • C.edgeVec ((finRotate n)^[r] i) := by
      rw [← hse]; change _ - AffineMap.lineMap _ _ s = _
      rw [AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]; module
    rw [hdiff, map_sub, map_smul, o.areaForm_apply_self, smul_zero, sub_zero] at hq_zero
    linarith
  have hcoord : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 →
      arcLam o C i k r = μ r ∧ arcSfun o C i k r ∈ Ioo (0 : ℝ) 1 := by
    intro r hr1 hr2
    obtain ⟨s₀, hs₀_mem, hs₀⟩ := (mem_openEdgeSet_iff_mem_edgePath C _).mp (hopen r hr1 hr2)
    have hyr := hμeq r (by omega); simp only [show r < k - 1 by omega, ↓reduceIte] at hyr
    have heq : arcUnfoldVert C i k r - arcUnfoldStart C i k =
        μ r • arcUnfoldVec C i k - s₀ • arcUnfoldEdgeVec C i k r := by
      have h1 : arcSuffixUnfold C i k r (q r) - arcUnfoldVert C i k r =
          s₀ • arcUnfoldEdgeVec C i k r := by
        rw [arcUnfoldVert_def, arcUnfoldEdgeVec_def, ← hs₀]
        have hmap := (arcSuffixUnfold C i k r).map_vsub
          (C.edgePath ℝ ((finRotate n)^[r] i) s₀) (C ((finRotate n)^[r] i))
        rw [vsub_eq_sub, vsub_eq_sub,
          show C.edgePath ℝ ((finRotate n)^[r] i) s₀ - C ((finRotate n)^[r] i) =
            s₀ • C.edgeVec ((finRotate n)^[r] i) by
              change AffineMap.lineMap _ _ s₀ - C _ = _
              rw [AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]; module,
          map_smul] at hmap
        exact hmap.symm
      have h2 : arcSuffixUnfold C i k r (q r) - arcUnfoldStart C i k =
          μ r • arcUnfoldVec C i k := by
        rw [hyr, arcUnfoldVec_def, AffineMap.lineMap_apply_module]; module
      calc arcUnfoldVert C i k r - arcUnfoldStart C i k
          = (arcSuffixUnfold C i k r (q r) - arcUnfoldStart C i k) -
              (arcSuffixUnfold C i k r (q r) - arcUnfoldVert C i k r) := by abel
        _ = _ := by rw [h1, h2]
    have hvw_ne : o.areaForm (arcUnfoldVec C i k) (arcUnfoldEdgeVec C i k r) ≠ 0 := by
      rw [o.areaForm_swap]; exact neg_ne_zero.mpr (htr r hr1 hr2)
    refine ⟨?_, ?_⟩
    · simp only [arcLam_def, show r ≠ 0 by omega, show r < k - 1 by omega, ↓reduceIte]
      rw [heq, map_sub, map_smul, map_smul, o.areaForm_apply_self, smul_zero, sub_zero,
        smul_eq_mul, mul_div_cancel_right₀ _ (htr r hr1 hr2)]
    · have hsf : arcSfun o C i k r = s₀ := by
        rw [arcSfun_def, heq, map_sub, map_smul, map_smul, o.areaForm_apply_self, smul_zero,
          zero_sub, smul_eq_mul, neg_div, neg_neg, mul_div_cancel_right₀ _ hvw_ne]
      rwa [hsf]
  have hval : IsType0Valid o C i k := by
    refine ⟨hk3, htr, fun r h1 h2 ↦ (hcoord r h1 h2).2, fun r hr ↦ ?_⟩
    have h1 : arcLam o C i k r = μ r := by
      by_cases hr0 : r = 0
      · simp [arcLam_def, hr0, hμ0]
      · exact (hcoord r (by omega) (by omega)).1
    have h2 : arcLam o C i k (r + 1) = μ (r + 1) := by
      by_cases hlt : r + 1 < k - 1
      · exact (hcoord (r + 1) (by omega) (by omega)).1
      · simp [arcLam_def, show r + 1 = k - 1 by omega, show k - 1 ≠ 0 by omega, hμn]
    rw [h1, h2]; exact hμm r hr
  have hdist := (unfoldReflect_chain_collinear_and_dist C (finRotate n i) (k - 2) q
    (fun t ht ↦ by
      rw [← Function.iterate_succ_apply (finRotate n) t i]
      exact hline (t + 1) (by omega) (by omega))
    (fun t ht ↦ by
      rw [← Function.iterate_succ_apply (finRotate n) t i]
      simpa [Nat.add_sub_cancel] using hrefl (t + 1) (by omega) (by omega))).2
  rw [hq0, show k - 2 + 1 = k - 1 by omega, hqend, ← arcUnfoldStart_def] at hdist
  exact ⟨hval, type0ArcLength_eq_some_iff.mpr ⟨hval, hdist.symm⟩⟩

private noncomputable def edgeChainPts {n : ℕ} (C : Polygon E n) (i : Fin n) (k : ℕ)
    (s : Fin (k - 2) → ℝ) : ℕ → E :=
  fun r ↦ if r = 0 then C i
    else if h : r - 1 < k - 2 then C.edgePath ℝ ((finRotate n)^[r] i) (s ⟨r - 1, h⟩)
    else C ((finRotate n)^[k] i)

private noncomputable def edgeChainLen {n : ℕ} (C : Polygon E n) (i : Fin n) (k : ℕ)
    (s : Fin (k - 2) → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k - 1), dist (edgeChainPts C i k s r) (edgeChainPts C i k s (r + 1))

omit [Fact (finrank ℝ E = 2)] in
private lemma continuous_edgeChainLen {n : ℕ} (C : Polygon E n) (i : Fin n) (k : ℕ) :
    Continuous (edgeChainLen C i k) := by
  have hpt : ∀ r : ℕ, Continuous (fun s : Fin (k - 2) → ℝ ↦ edgeChainPts C i k s r) := fun r ↦ by
    dsimp only [edgeChainPts]
    split_ifs with h0 h1
    · exact continuous_const
    · have : (fun s : Fin (k - 2) → ℝ ↦ C.edgePath ℝ ((finRotate n)^[r] i) (s ⟨r - 1, h1⟩)) =
          fun s ↦ C ((finRotate n)^[r] i) +
            (s ⟨r - 1, h1⟩) • C.edgeVec ((finRotate n)^[r] i) := funext fun s ↦ by
        change AffineMap.lineMap _ _ _ = _
        rw [AffineMap.lineMap_apply_module, edgeVec_def, vsub_eq_sub]; module
      rw [this]
      exact continuous_const.add
        ((continuous_apply (⟨r - 1, h1⟩ : Fin (k - 2))).smul continuous_const)
    · exact continuous_const
  classical
  have hsum : ∀ S : Finset ℕ, Continuous (fun s : Fin (k - 2) → ℝ ↦
      ∑ r ∈ S, dist (edgeChainPts C i k s r) (edgeChainPts C i k s (r + 1))) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a S ha ih =>
        have : (fun s : Fin (k - 2) → ℝ ↦
            ∑ r ∈ insert a S, dist (edgeChainPts C i k s r) (edgeChainPts C i k s (r + 1))) =
            fun s ↦ dist (edgeChainPts C i k s a) (edgeChainPts C i k s (a + 1)) +
              ∑ r ∈ S, dist (edgeChainPts C i k s r) (edgeChainPts C i k s (r + 1)) :=
          funext fun s ↦ Finset.sum_insert ha
        rw [this]; exact ((hpt a).dist (hpt (a + 1))).add ih
  exact hsum (Finset.range (k - 1))

omit [Fact (finrank ℝ E = 2)] in
private lemma isBoundaryArc_edgeChainPts {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n)
    {k : ℕ} (hk3 : 3 ≤ k) {s : Fin (k - 2) → ℝ} (hs : ∀ r, s r ∈ Icc (0 : ℝ) 1) :
    let pts : Fin ((k - 1) + 1) → E := fun t ↦ edgeChainPts C i k s t.val
    IsBoundaryArc C i k pts ∧ chainLength pts = edgeChainLen C i k s := by
  dsimp only
  set pts : Fin ((k - 1) + 1) → E := fun t ↦ edgeChainPts C i k s t.val
  let τ : Fin ((k - 1) + 1) → ℝ := fun t ↦
    if t.val = 0 then 0
    else if h : t.val - 1 < k - 2 then (t.val : ℝ) + s ⟨t.val - 1, h⟩
    else (k : ℝ)
  have hτ_mono : Monotone τ := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hv : a.val < b.val := hlt
      by_cases ha0 : a.val = 0
      · simp only [τ, ha0, ↓reduceIte]
        by_cases hb0 : b.val = 0
        · omega
        · simp only [hb0, ↓reduceIte]; split_ifs with hb1
          · have h1 := (hs ⟨b.val - 1, hb1⟩).1
            have : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _; linarith
          · exact Nat.cast_nonneg k
      · by_cases ha1 : a.val - 1 < k - 2
        · have ha_hi : (a.val : ℝ) + s ⟨a.val - 1, ha1⟩ ≤ (a.val : ℝ) + 1 := by
            linarith [(hs ⟨a.val - 1, ha1⟩).2]
          by_cases hb0 : b.val = 0
          · omega
          · simp only [τ, ha0, ha1, hb0, ↓reduceIte, ↓reduceDIte]; split_ifs with hb1
            · have hb_lo : (b.val : ℝ) ≤ (b.val : ℝ) + s ⟨b.val - 1, hb1⟩ := by
                linarith [(hs ⟨b.val - 1, hb1⟩).1]
              have : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
                exact_mod_cast (by omega : a.val + 1 ≤ b.val)
              linarith
            · have : (a.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : a.val + 1 ≤ k)
              linarith
        · omega
  refine ⟨⟨⟨τ, by simp [τ],
    by simp [τ, Fin.last, show k - 1 ≠ 0 by omega, show ¬ (k - 1) - 1 < k - 2 by omega],
    hτ_mono, fun t ↦ ?_⟩, fun r hr ↦ ?_⟩, ?_⟩
  · dsimp only [pts, τ, edgeChainPts]
    split_ifs with h0 h1
    · simp [C.boundaryParam_natCast i]
    · exact (boundaryParam_add_nat_add_eq_edgePath C i t.val (hs ⟨t.val - 1, h1⟩)).symm
    · exact (boundaryParam_add_nat_eq_apply C i k).symm
  · by_cases hr0 : r = 0
    · subst hr0; exact ⟨0, by simpa [pts, edgeChainPts] using C.apply_mem_edgeSet_self ℝ i⟩
    · by_cases hr1 : r - 1 < k - 2
      · refine ⟨⟨r, by omega⟩, ?_⟩
        simp only [pts, edgeChainPts, hr0, hr1, ↓reduceIte, ↓reduceDIte]
        exact C.edgePath_mem_edgeSet _ (hs ⟨r - 1, hr1⟩)
      · refine ⟨Fin.last (k - 1), ?_⟩
        simp only [pts, Fin.val_last, edgeChainPts, show k - 1 ≠ 0 by omega,
          show ¬ (k - 1) - 1 < k - 2 by omega, ↓reduceIte, ↓reduceDIte]
        rw [show k = r + 1 by omega, Function.iterate_succ_apply']
        exact C.apply_finRotate_mem_edgeSet ℝ _
  · rw [chainLength_def, edgeChainLen, ← Fin.sum_univ_eq_sum_range]; rfl

private lemma edgeChainPts_optic_of_interior_min {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i : Fin n} {k : ℕ} (hk3 : 3 ≤ k)
    {s : Fin (k - 2) → ℝ} (hs_open : ∀ r, s r ∈ Ioo (0 : ℝ) 1)
    (hmin : ∀ s' : Fin (k - 2) → ℝ, (∀ r, s' r ∈ Icc (0 : ℝ) 1) →
      edgeChainLen C i k s ≤ edgeChainLen C i k s') :
    IsType0Valid o C i k ∧ type0ArcLength o C i k = some (edgeChainLen C i k s) := by
  let q := edgeChainPts C i k s
  have hq0 : q 0 = C i := by simp [q, edgeChainPts]
  have hqend : q (k - 1) = C ((finRotate n)^[k] i) := by
    simp [q, edgeChainPts, show k - 1 ≠ 0 by omega, show ¬ (k - 1) - 1 < k - 2 by omega]
  have hopen : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 → q r ∈ openEdgeSet C ((finRotate n)^[r] i) := by
    intro r h1 h2
    simp only [q, edgeChainPts, show r ≠ 0 by omega, show r - 1 < k - 2 by omega, ↓reduceIte,
      ↓reduceDIte]
    exact (mem_openEdgeSet_iff_mem_edgePath C _).mpr ⟨s ⟨r - 1, by omega⟩, hs_open _, rfl⟩
  have hrefl : ∀ r : ℕ, 1 ≤ r → r ≤ k - 2 →
      q r ∈ openSegment ℝ (q (r - 1)) (edgeReflection C ((finRotate n)^[r] i) (q (r + 1))) := by
    intro r hr1 hr2
    set e := (finRotate n)^[r] i
    set idx : Fin (k - 2) := ⟨r - 1, by omega⟩
    have hq1_pos : 0 < o.areaForm (C (finRotate n e) - C e) (q (r - 1) - C e) := by
      change 0 < o.areaForm (C.edgeVec e) (q (r - 1) - C e)
      by_cases hr1' : r = 1
      · subst hr1'; rw [show 1 - 1 = 0 by omega, hq0]
        have hprev : (finRotate n).symm e = i := (finRotate n).symm_apply_apply i
        rw [← hprev]; exact areaForm_edgeVec_prev_vertex_pos_t0 hC e
      · refine areaForm_edgeVec_openEdge_prev_pos_t0 hC e ?_
        have hprev : (finRotate n).symm e = (finRotate n)^[r - 1] i :=
          (finRotate n).symm_apply_eq.mpr (by
            dsimp only [e]; rw [← Function.iterate_succ_apply' (finRotate n)]
            congr 1; exact (Nat.sub_add_cancel hr1).symm)
        rw [hprev]; exact hopen (r - 1) (by omega) (by omega)
    have hq2_pos : 0 < o.areaForm (C (finRotate n e) - C e) (q (r + 1) - C e) := by
      change 0 < o.areaForm (C.edgeVec e) (q (r + 1) - C e)
      by_cases hrl : r + 1 ≤ k - 2
      · refine areaForm_edgeVec_openEdge_next_pos_t0 hC e ?_
        dsimp only [e]; rw [← Function.iterate_succ_apply' (finRotate n)]
        exact hopen (r + 1) (by omega) hrl
      · have heq : r + 1 = k - 1 := by omega
        rw [heq, hqend]
        have : (finRotate n)^[k] i = finRotate n (finRotate n e) := by
          dsimp only [e]; rw [show k = (r + 1) + 1 by omega, Function.iterate_succ_apply',
            Function.iterate_succ_apply']
        rw [this]; exact areaForm_edgeVec_next2_vertex_pos_t0 hC e
    have hloc : ∀ t ∈ Icc (0 : ℝ) 1,
        dist (q (r - 1)) (C.edgePath ℝ e (s idx)) + dist (C.edgePath ℝ e (s idx)) (q (r + 1)) ≤
        dist (q (r - 1)) (C.edgePath ℝ e t) + dist (C.edgePath ℝ e t) (q (r + 1)) := by
      intro t ht
      let s' := Function.update s idx t
      have hs' : ∀ j, s' j ∈ Icc (0 : ℝ) 1 := fun j ↦ by
        dsimp only [s']; by_cases hji : j = idx
        · rw [hji, Function.update_self]; exact ht
        · rw [Function.update_of_ne hji]; exact ⟨(hs_open j).1.le, (hs_open j).2.le⟩
      have hle := hmin s' hs'
      have hpt_ne : ∀ j : ℕ, j ≠ r → edgeChainPts C i k s' j = q j := fun j hj ↦ by
        dsimp only [q, edgeChainPts]; split_ifs with h0 h1
        · rfl
        · congr 1
          exact Function.update_of_ne (show (⟨j - 1, h1⟩ : Fin (k - 2)) ≠ idx from fun heq ↦
            hj (by have := congrArg Fin.val heq; dsimp only [idx] at this; omega)) t s
        · rfl
      have hpt_r : edgeChainPts C i k s' r = C.edgePath ℝ e t := by
        simp only [edgeChainPts, show r ≠ 0 by omega, show r - 1 < k - 2 by omega, ↓reduceIte,
          ↓reduceDIte, s', e, idx, Function.update_self]
      have hqr : q r = C.edgePath ℝ e (s idx) := by
        simp only [q, edgeChainPts, show r ≠ 0 by omega, show r - 1 < k - 2 by omega, ↓reduceIte,
          ↓reduceDIte, e, idx]
      have hdiff_sum : edgeChainLen C i k s' - edgeChainLen C i k s =
          (dist (q (r - 1)) (C.edgePath ℝ e t) + dist (C.edgePath ℝ e t) (q (r + 1))) -
          (dist (q (r - 1)) (C.edgePath ℝ e (s idx)) +
            dist (C.edgePath ℝ e (s idx)) (q (r + 1))) := by
        rw [edgeChainLen, edgeChainLen, ← Finset.sum_sub_distrib]
        have hsub : ({r - 1, r} : Finset ℕ) ⊆ Finset.range (k - 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega : r - 1 ≠ r), hpt_ne (r - 1) (by omega),
            show r - 1 + 1 = r by omega, hpt_r, hpt_ne (r + 1) (by omega)]
          change (dist (q (r - 1)) (C.edgePath ℝ e t) - dist (q (r - 1)) (q r)) +
            (dist (C.edgePath ℝ e t) (q (r + 1)) - dist (q r) (q (r + 1))) = _
          rw [hqr]; ring
        · intro x _ hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          rw [hpt_ne x hx.2, hpt_ne (x + 1) (by omega)]; exact sub_self _
      linarith
    have hglob : ∀ x ∈ affineSpan ℝ ({C e, C (finRotate n e)} : Set E),
        dist (q (r - 1)) (q r) + dist (q r) (q (r + 1)) ≤
          dist (q (r - 1)) x + dist x (q (r + 1)) := by
      have hqr : q r = C.edgePath ℝ e (s idx) := by
        simp only [q, edgeChainPts, show r ≠ 0 by omega, show r - 1 < k - 2 by omega, ↓reduceIte,
          ↓reduceDIte, e, idx]
      rw [hqr]; exact global_min_dist_add_of_Icc_min (hs_open idx) hloc
    have hmem_seg : q r ∈ openSegment ℝ (C e) (C (finRotate n e)) := by
      rw [← openEdgeSet_def]; exact hopen r hr1 hr2
    rw [edgeReflection_def]
    exact (opticReflection_iff_collinear_reflection hmem_seg hq1_pos hq2_pos).mp
      ((opticReflection_iff_isMin_dist_add hmem_seg hq1_pos hq2_pos).mpr hglob)
  exact isType0Valid_of_optic_chain hC hk3 hq0 hqend hopen hrefl

private lemma extract_edgeChain_of_no_inter {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i : Fin n} {k m : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n)
    {pts : Fin (m + 1) → E} (hpts : IsBoundaryArc C i k pts)
    (hno : intermediateUsedVertices C i k pts = ∅) :
    ∃ s₀ : Fin (k - 2) → ℝ, (∀ r, s₀ r ∈ Ioo (0 : ℝ) 1) ∧
      edgeChainLen C i k s₀ ≤ chainLength pts := by
  obtain ⟨τ, hτ0, hτk, hτm, hτpt⟩ := hpts.exists_param
  have hnv : ∀ u : ℕ, 1 ≤ u → u < k → C ((finRotate n)^[u] i) ∉ Set.range pts := fun u h1 h2 h ↦ by
    have : (finRotate n)^[u] i ∈ intermediateUsedVertices C i k pts :=
      mem_intermediateUsedVertices_iff.mpr ⟨⟨u, h1, h2, rfl⟩, h⟩
    rw [hno] at this; exact Finset.notMem_empty _ this
  have hex : ∀ r : Fin (k - 2), ∃ t : Fin (m + 1),
      pts t ∈ openEdgeSet C ((finRotate n)^[r.val + 1] i) := fun r ↦ by
    obtain ⟨t, ht⟩ := hpts.covers_side (r.val + 1) (by omega)
    rw [edgeSet_eq_openEdgeSet_union] at ht
    rcases ht with ho | (h0 | h1)
    · exact ⟨t, ho⟩
    · exact (hnv (r.val + 1) (by omega) (by omega) ⟨t, h0⟩).elim
    · rw [← Function.iterate_succ_apply' (finRotate n)] at h1
      exact (hnv (r.val + 2) (by omega) (by omega) ⟨t, h1⟩).elim
  choose t_of ht_of using hex
  have hτ_open : ∀ r : Fin (k - 2),
      τ (t_of r) ∈ Ioo ((r.val + 1 : ℕ) : ℝ) (((r.val + 1 : ℕ) : ℝ) + 1) := fun r ↦ by
    have hmem := shifted_param_mem_Icc_of_mem_edgeSet (t := τ (t_of r)) hC hkn
      (by omega : 1 ≤ r.val + 1) (by omega : (r.val + 1) + 2 ≤ k)
      ⟨hτ0 ▸ hτm (Fin.zero_le (t_of r)), hτk ▸ hτm (Fin.le_last (t_of r))⟩
      ((hτpt (t_of r)).symm ▸ openEdgeSet_subset_edgeSet C _ (ht_of r))
    refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ hnv (r.val + 1) (by omega) (by omega)
      ⟨t_of r, by rw [hτpt, ← heq, boundaryParam_add_nat_eq_apply]⟩,
      lt_of_le_of_ne hmem.2 fun heq ↦ hnv (r.val + 2) (by omega) (by omega)
      ⟨t_of r, by
        rw [hτpt, heq, show ((r.val + 1 : ℕ) : ℝ) + 1 = ((r.val + 2 : ℕ) : ℝ) by push_cast; ring,
          boundaryParam_add_nat_eq_apply]⟩⟩
  let idx : Fin ((k - 1) + 1) → Fin (m + 1) := fun j ↦
    if j.val = 0 then 0
    else if h : j.val - 1 < k - 2 then t_of ⟨j.val - 1, h⟩
    else Fin.last m
  have hidx_mono : Monotone idx := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hv : a.val < b.val := hlt
      by_cases ha0 : a.val = 0
      · simp only [idx, ha0, ↓reduceIte]; exact Fin.zero_le _
      · by_cases ha1 : a.val - 1 < k - 2
        · by_cases hb0 : b.val = 0
          · omega
          · by_cases hb1 : b.val - 1 < k - 2
            · simp only [idx, ha0, ha1, hb0, hb1, ↓reduceIte, ↓reduceDIte]
              have h1 := (hτ_open ⟨a.val - 1, ha1⟩).2
              have h2 := (hτ_open ⟨b.val - 1, hb1⟩).1
              have h3 : ((a.val - 1 + 1 : ℕ) : ℝ) + 1 ≤ ((b.val - 1 + 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : (a.val - 1 + 1) + 1 ≤ b.val - 1 + 1)
              have hltτ : τ (t_of ⟨a.val - 1, ha1⟩) < τ (t_of ⟨b.val - 1, hb1⟩) := by linarith
              by_contra hnot; push Not at hnot
              exact not_lt_of_ge (hτm hnot.le) hltτ
            · simp only [idx, hb0, hb1, ↓reduceIte, ↓reduceDIte]; exact Fin.le_last _
        · omega
  have hsub := chainLength_subchain_le pts idx hidx_mono (by simp [idx])
    (by simp [idx, Fin.last, show k - 1 ≠ 0 by omega, show ¬ (k - 1) - 1 < k - 2 by omega])
  let s₀ : Fin (k - 2) → ℝ := fun r ↦ τ (t_of r) - ((r.val + 1 : ℕ) : ℝ)
  have hs₀ : ∀ r, s₀ r ∈ Ioo (0 : ℝ) 1 := fun r ↦ by
    have h := hτ_open r; exact ⟨sub_pos.mpr h.1, by linarith [h.2]⟩
  have hpt_eq : ∀ j : Fin ((k - 1) + 1), pts (idx j) = edgeChainPts C i k s₀ j.val := fun j ↦ by
    dsimp only [idx, edgeChainPts]; split_ifs with h0 h1
    · exact hpts.start_eq
    · rw [hτpt (t_of ⟨j.val - 1, h1⟩)]
      have hmem := hs₀ ⟨j.val - 1, h1⟩
      have heq : (i.val : ℝ) + τ (t_of ⟨j.val - 1, h1⟩) =
          (i.val : ℝ) + ((j.val : ℝ) + s₀ ⟨j.val - 1, h1⟩) := by
        dsimp only [s₀]
        have : ((j.val - 1 + 1 : ℕ) : ℝ) = (j.val : ℝ) := by
          exact_mod_cast (by omega : j.val - 1 + 1 = j.val)
        linarith
      rw [heq, boundaryParam_add_nat_add_eq_edgePath C i j.val ⟨hmem.1.le, hmem.2.le⟩]
    · exact hpts.end_eq
  refine ⟨s₀, hs₀, ?_⟩
  have hlen_eq : edgeChainLen C i k s₀ = chainLength (pts ∘ idx) := by
    rw [chainLength_def, edgeChainLen, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Function.comp_apply, hpt_eq r.castSucc, hpt_eq r.succ,
      Fin.val_castSucc, Fin.val_succ]
  linarith

/-- **Compactness reduction for Type (0) boundary arcs**: for `3 ≤ k ≤ n` and any boundary arc `pts`
visiting no intermediate vertex `p_{i+u}` (`1 ≤ u < k`), minimizing the polygonal length over the
compact cube `[0, 1]^(k - 2)` produces either a boundary arc of length `≤ chainLength pts` visiting
some intermediate vertex `p_{i+u}` (`1 ≤ u < k`), or certifies `type0ArcLength o C i k = some L`
with `L ≤ chainLength pts`. -/
theorem type0_arc_reduction {n : ℕ} [NeZero n] {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    {i : Fin n} {k m : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) {pts : Fin (m + 1) → E}
    (hpts : IsBoundaryArc C i k pts) (hno : intermediateUsedVertices C i k pts = ∅) :
    (∃ (u m' : ℕ) (pts' : Fin (m' + 1) → E),
      1 ≤ u ∧ u < k ∧ IsBoundaryArc C i k pts' ∧
      C ((finRotate n)^[u] i) ∈ Set.range pts' ∧ chainLength pts' ≤ chainLength pts) ∨
    (∃ L : ℝ, type0ArcLength o C i k = some L ∧ L ≤ chainLength pts) := by
  obtain ⟨s₀, hs₀, hs₀_le⟩ := extract_edgeChain_of_no_inter hC hk3 hkn hpts hno
  let K : Set (Fin (k - 2) → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hs₀_K : s₀ ∈ K := fun r _ ↦ ⟨(hs₀ r).1.le, (hs₀ r).2.le⟩
  obtain ⟨s, hsK, hmin⟩ := hK_comp.exists_isMinOn ⟨s₀, hs₀_K⟩
    (continuous_edgeChainLen C i k).continuousOn
  have hs_le : edgeChainLen C i k s ≤ chainLength pts :=
    (hmin hs₀_K).trans hs₀_le
  by_cases hall : ∀ r : Fin (k - 2), s r ∈ Ioo (0 : ℝ) 1
  · obtain ⟨-, hsome⟩ := edgeChainPts_optic_of_interior_min hC hk3 hall
      (fun s' hs' ↦ hmin fun r _ ↦ hs' r)
    exact Or.inr ⟨edgeChainLen C i k s, hsome, hs_le⟩
  · push Not at hall
    obtain ⟨r, hr_not⟩ := hall
    have hrK := hsK r (Set.mem_univ r)
    have hbd : s r = 0 ∨ s r = 1 := by
      rcases eq_or_lt_of_le hrK.1 with h0 | h0
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le hrK.2 with h1 | h1
        · exact Or.inr h1
        · exact (hr_not ⟨h0, h1⟩).elim
    obtain ⟨harc, hlen⟩ := isBoundaryArc_edgeChainPts C i hk3 (fun j ↦ hsK j (Set.mem_univ j))
    set pts' : Fin ((k - 1) + 1) → E := fun t ↦ edgeChainPts C i k s t.val
    rcases hbd with h0 | h1
    · refine Or.inl ⟨r.val + 1, k - 1, pts', by omega, by omega, harc, ⟨⟨r.val + 1, by omega⟩, ?_⟩,
        by linarith⟩
      simp [pts', edgeChainPts, r.isLt, h0, edgePath]
    · refine Or.inl ⟨r.val + 2, k - 1, pts', by omega, by omega, harc, ⟨⟨r.val + 1, by omega⟩, ?_⟩,
        by linarith⟩
      simp only [pts', edgeChainPts, show r.val + 1 ≠ 0 by omega, Nat.add_sub_cancel, r.isLt,
        ↓reduceIte, ↓reduceDIte, h1, edgePath, AffineMap.lineMap_apply_one,
        ← Function.iterate_succ_apply' (finRotate n)]

/-- If an admissible boundary arc of span `3 ≤ k ≤ n` achieves `minArcLength C i k` and visits no
intermediate vertices `p_{i+1}, …, p_{i+k-1}`, then
`type0ArcLength o C i k = some (chainLength pts)`. -/
theorem type0ArcLength_eq_some_of_optimal_no_inter {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i : Fin n} {k m : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n)
    {pts : Fin (m + 1) → E} (hpts : IsBoundaryArc C i k pts)
    (hopt : chainLength pts = minArcLength C i k)
    (hno : intermediateUsedVertices C i k pts = ∅) :
    type0ArcLength o C i k = some (chainLength pts) := by
  obtain ⟨s₀, hs₀, hs₀_le⟩ := extract_edgeChain_of_no_inter hC hk3 hkn hpts hno
  have hmin : ∀ s' : Fin (k - 2) → ℝ, (∀ r, s' r ∈ Icc (0 : ℝ) 1) →
      edgeChainLen C i k s₀ ≤ edgeChainLen C i k s' := fun s' hs' ↦ by
    obtain ⟨harc, hlen⟩ := isBoundaryArc_edgeChainPts C i hk3 hs'
    have hle := minArcLength_le harc
    linarith
  have heq : edgeChainLen C i k s₀ = chainLength pts := by
    obtain ⟨harc, hlen⟩ := isBoundaryArc_edgeChainPts C i hk3
      (fun r ↦ ⟨(hs₀ r).1.le, (hs₀ r).2.le⟩)
    have hle := minArcLength_le harc
    linarith
  obtain ⟨-, hsome⟩ := edgeChainPts_optic_of_interior_min hC hk3 hs₀ hmin
  rwa [heq] at hsome

end Type0Theory

end Papers.arxiv_2101_03061
