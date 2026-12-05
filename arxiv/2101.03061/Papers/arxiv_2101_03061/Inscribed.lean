module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Geometry.Polygon.Convex.Basic

import PaperLib.Geometry.Polygon.Convex.FanDissection

/-!
# Inscribed Convex Polygons, Cyclic Status Sequences, and Redundant-Vertex Erasure

Foundational definitions and vertex-erasure geometry for convex polygons inscribed in a strictly
positively convex polygon `C` in an oriented 2D real inner product space `(E, o)`:

* `IsInscribedIn`, `minInscribedArea`, `minInscribedPerimeter`,
  `IsMinAreaInscribed`, `IsMinPerimeterInscribed`.
* `VertexStatus`, `cyclicSeq`, `NoConsecUnused`, `NoThreeConsecUsed`.
* `openEdgeSet`, `IsStrictlyPosConvex.card_edges_containing_le_two`.
* `cornerTriangleArea`, `updateVertex`, `IsStrictlyPosConvex.eraseVertex`,
  non-redundant erasure for `5 ≤ n`, boundary containment, open-side uniqueness, and
  `NoThreeConsecUsed`.

## Main declarations

* `IsInscribedIn`, `minInscribedArea`, `minInscribedPerimeter`,
  `IsMinAreaInscribed`, `IsMinPerimeterInscribed`, `VertexStatus`,
  `cyclicSeq`, `NoConsecUnused`, `NoThreeConsecUsed`, `openEdgeSet`,
  `cornerTriangleArea`, `updateVertex`,
  `IsStrictlyPosConvex.card_edges_containing_le_two`,
  `IsStrictlyPosConvex.eraseVertex`, `IsInscribedIn.four_le_of_redundant`,
  `IsInscribedIn.eraseVertex_of_redundant`,
  `IsMinAreaInscribed.vertexSet_subset_boundary`,
  `IsMinPerimeterInscribed.vertexSet_subset_boundary`,
  `IsMinAreaInscribed.unique_on_side_of_mem_openEdgeSet`,
  `IsMinPerimeterInscribed.unique_on_side_of_mem_openEdgeSet`,
  `IsMinAreaInscribed.noThreeConsecUsed`,
  `IsMinPerimeterInscribed.noThreeConsecUsed`.

## Source correspondence

* `arxiv_re_revised.tex` (``, lines 101–126):
  ``, ``, ``,
  and cyclic sequence `s^C(Q)`.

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

/-! ### Section 1: Inscribed Polygons and Minimum Area / Perimeter -/

section Inscribed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
/-- A polygon `Q` is **inscribed** in `C` (relative to `o`) if `Q` is strictly positively convex,
`Q.hull ℝ ⊆ C.hull ℝ`, and every edge of `C` contains at least one vertex of `Q`. -/
structure IsInscribedIn (o : Orientation ℝ E (Fin 2)) {m n : ℕ}
    (Q : Polygon E m) (C : Polygon E n) : Prop where
  /-- The inscribed polygon `Q` is strictly positively convex. -/
  isStrictlyPosConvex : Q.IsStrictlyPosConvex o
  /-- The convex hull of `Q` is contained in the convex hull of `C`. -/
  hull_subset : Q.hull ℝ ⊆ C.hull ℝ
  /-- Every side of `C` contains at least one vertex of `Q`. -/
  side_contains_vertex : ∀ i : Fin n, ∃ j : Fin m, Q j ∈ C.edgeSet ℝ i
@[grind =] theorem isInscribedIn_iff {Q : Polygon E m} {C : Polygon E n} : IsInscribedIn o Q C ↔
    Q.IsStrictlyPosConvex o ∧ Q.hull ℝ ⊆ C.hull ℝ ∧ ∀ i : Fin n, ∃ j : Fin m, Q j ∈ C.edgeSet ℝ i :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩
/-- Any strictly positively convex polygon is inscribed in itself. -/
theorem IsStrictlyPosConvex.isInscribedIn_self {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) :
    IsInscribedIn o C C := ⟨hC, Subset.rfl, fun i ↦ ⟨i, C.apply_mem_edgeSet_self ℝ i⟩⟩
/-- An inscribed polygon has at least `3` vertices. -/
theorem IsInscribedIn.three_le {Q : Polygon E m} {C : Polygon E n} (hQ : IsInscribedIn o Q C) :
    3 ≤ m := hQ.isStrictlyPosConvex.three_le
/-- Cyclic relabelling of the inner polygon preserves `IsInscribedIn`. -/
theorem IsInscribedIn.rotate_left {Q : Polygon E m} {C : Polygon E n} (hQ : IsInscribedIn o Q C) :
    IsInscribedIn o Q.rotate C := by
  refine ⟨(isStrictlyPosConvex_rotate_iff o Q).mpr hQ.isStrictlyPosConvex,
    by rw [hull_rotate]; exact hQ.hull_subset, fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := hQ.side_contains_vertex i
  exact ⟨(finRotate m).symm j, by rwa [rotate_apply, Equiv.apply_symm_apply]⟩
/-- Cyclic relabelling of the outer polygon preserves `IsInscribedIn`. -/
theorem IsInscribedIn.rotate_right {Q : Polygon E m} {C : Polygon E n} (hQ : IsInscribedIn o Q C) :
    IsInscribedIn o Q C.rotate :=
  ⟨hQ.isStrictlyPosConvex, by rw [hull_rotate]; exact hQ.hull_subset,
    fun i ↦ by rw [edgeSet_rotate]; exact hQ.side_contains_vertex (finRotate n i)⟩
@[simp] theorem isInscribedIn_rotate_left_iff (o : Orientation ℝ E (Fin 2)) (Q : Polygon E m)
    (C : Polygon E n) : IsInscribedIn o Q.rotate C ↔ IsInscribedIn o Q C := by
  refine ⟨fun h ↦ ⟨(isStrictlyPosConvex_rotate_iff o Q).mp h.isStrictlyPosConvex,
    by have := h.hull_subset; rwa [hull_rotate] at this, fun i ↦ ?_⟩, IsInscribedIn.rotate_left⟩
  obtain ⟨j, hj⟩ := h.side_contains_vertex i; rw [rotate_apply] at hj; exact ⟨finRotate m j, hj⟩
@[simp] theorem isInscribedIn_rotate_right_iff (o : Orientation ℝ E (Fin 2)) (Q : Polygon E m)
    (C : Polygon E n) : IsInscribedIn o Q C.rotate ↔ IsInscribedIn o Q C := by
  refine ⟨fun h ↦ ⟨h.isStrictlyPosConvex, by have := h.hull_subset; rwa [hull_rotate] at this,
    fun i ↦ ?_⟩, IsInscribedIn.rotate_right⟩
  obtain ⟨j, hj⟩ := h.side_contains_vertex ((finRotate n).symm i)
  rw [edgeSet_rotate, Equiv.apply_symm_apply] at hj; exact ⟨j, hj⟩
/-- Infimum `a(C)` of areas of strictly positively convex polygons inscribed in `C`. -/
noncomputable def minInscribedArea (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) : ℝ :=
  sInf {a : ℝ | ∃ (m : ℕ) (Q : Polygon E m), IsInscribedIn o Q C ∧ Q.signedArea o = a}
/-- Definitional unfolding of `minInscribedArea`. -/
theorem minInscribedArea_def (o : Orientation ℝ E (Fin 2)) (C : Polygon E n) :
    minInscribedArea o C =
      sInf {a : ℝ | ∃ (m : ℕ) (Q : Polygon E m), IsInscribedIn o Q C ∧ Q.signedArea o = a} := by rfl
/-- Infimum `p(C)` of perimeters of strictly positively convex polygons inscribed in `C`. -/
noncomputable def minInscribedPerimeter (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) :
    ℝ := sInf {p : ℝ | ∃ (m : ℕ) (Q : Polygon E m), IsInscribedIn o Q C ∧ Q.perimeter = p}
/-- Definitional unfolding of `minInscribedPerimeter`. -/
theorem minInscribedPerimeter_def (o : Orientation ℝ E (Fin 2)) (C : Polygon E n) :
    minInscribedPerimeter o C =
      sInf {p : ℝ | ∃ (m : ℕ) (Q : Polygon E m), IsInscribedIn o Q C ∧ Q.perimeter = p} := by rfl
/-- The infimum inscribed area `minInscribedArea o C` is nonnegative. -/
theorem minInscribedArea_nonneg (o : Orientation ℝ E (Fin 2)) (C : Polygon E n) :
    0 ≤ minInscribedArea o C :=
  Real.sInf_nonneg fun _ ⟨_, _, hQ, ha⟩ ↦ ha ▸ hQ.isStrictlyPosConvex.signedArea_pos.le
/-- The infimum inscribed perimeter `minInscribedPerimeter o C` is nonnegative. -/
theorem minInscribedPerimeter_nonneg (o : Orientation ℝ E (Fin 2)) (C : Polygon E n) :
    0 ≤ minInscribedPerimeter o C :=
  Real.sInf_nonneg fun _ ⟨_, Q, _, hp⟩ ↦ hp ▸ Q.perimeter_nonneg
/-- Any polygon inscribed in `C` has area at least `minInscribedArea o C`. -/
theorem minInscribedArea_le {Q : Polygon E m} {C : Polygon E n} (hQ : IsInscribedIn o Q C) :
    minInscribedArea o C ≤ Q.signedArea o :=
  csInf_le ⟨0, fun _ ⟨_, _, hQ', ha⟩ ↦ ha ▸ hQ'.isStrictlyPosConvex.signedArea_pos.le⟩
    ⟨m, Q, hQ, rfl⟩
/-- Any polygon inscribed in `C` has perimeter at least `minInscribedPerimeter o C`. -/
theorem minInscribedPerimeter_le {Q : Polygon E m} {C : Polygon E n} (hQ : IsInscribedIn o Q C) :
    minInscribedPerimeter o C ≤ Q.perimeter :=
  csInf_le ⟨0, fun _ ⟨_, Q', _, hp⟩ ↦ hp ▸ Q'.perimeter_nonneg⟩ ⟨m, Q, hQ, rfl⟩
@[simp] theorem minInscribedArea_rotate (o : Orientation ℝ E (Fin 2)) (C : Polygon E n) :
    minInscribedArea o C.rotate = minInscribedArea o C := by
  simp only [minInscribedArea_def, isInscribedIn_rotate_right_iff]
@[simp] theorem minInscribedPerimeter_rotate (o : Orientation ℝ E (Fin 2)) (C : Polygon E n) :
    minInscribedPerimeter o C.rotate = minInscribedPerimeter o C := by
  simp only [minInscribedPerimeter_def, isInscribedIn_rotate_right_iff]
/-- `Q` is a minimum-area polygon inscribed in `C` if it attains `minInscribedArea o C`. -/
def IsMinAreaInscribed (o : Orientation ℝ E (Fin 2)) {n m : ℕ} (C : Polygon E n)
    (Q : Polygon E m) : Prop := IsInscribedIn o Q C ∧ Q.signedArea o = minInscribedArea o C
/-- Definitional unfolding of `IsMinAreaInscribed`. -/
theorem isMinAreaInscribed_def (o : Orientation ℝ E (Fin 2)) (C : Polygon E n) (Q : Polygon E m) :
    IsMinAreaInscribed o C Q ↔ IsInscribedIn o Q C ∧ Q.signedArea o = minInscribedArea o C :=
  by exact Iff.rfl
@[grind =] theorem isMinAreaInscribed_iff {C : Polygon E n} {Q : Polygon E m} :
    IsMinAreaInscribed o C Q ↔ IsInscribedIn o Q C ∧ Q.signedArea o = minInscribedArea o C :=
  by exact Iff.rfl
/-- `Q` is minimum-area inscribed iff inscribed with area ≤ every other inscribed polygon's area. -/
theorem isMinAreaInscribed_iff_forall_le {C : Polygon E n} {Q : Polygon E m} :
    IsMinAreaInscribed o C Q ↔ IsInscribedIn o Q C ∧
      ∀ (k : ℕ) (Q' : Polygon E k), IsInscribedIn o Q' C → Q.signedArea o ≤ Q'.signedArea o :=
  ⟨fun ⟨hQ, ha⟩ ↦ ⟨hQ, fun _ _ hQ' ↦ ha ▸ minInscribedArea_le hQ'⟩, fun ⟨hQ, hle⟩ ↦ ⟨hQ,
    le_antisymm (le_csInf ⟨Q.signedArea o, m, Q, hQ, rfl⟩ fun _ ⟨k, Q', hQ', ha⟩ ↦
      ha ▸ hle k Q' hQ') (minInscribedArea_le hQ)⟩⟩
/-- A minimum-area inscribed polygon is inscribed. -/
theorem IsMinAreaInscribed.isInscribedIn {C : Polygon E n} {Q : Polygon E m}
    (h : IsMinAreaInscribed o C Q) : IsInscribedIn o Q C := h.1
/-- `Q` is a minimum-perimeter inscribed polygon in `C` if it attains `minInscribedPerimeter`. -/
def IsMinPerimeterInscribed (o : Orientation ℝ E (Fin 2)) {n m : ℕ} (C : Polygon E n)
    (Q : Polygon E m) : Prop := IsInscribedIn o Q C ∧ Q.perimeter = minInscribedPerimeter o C
/-- Definitional unfolding of `IsMinPerimeterInscribed`. -/
theorem isMinPerimeterInscribed_def (o : Orientation ℝ E (Fin 2)) (C : Polygon E n)
    (Q : Polygon E m) : IsMinPerimeterInscribed o C Q ↔
      IsInscribedIn o Q C ∧ Q.perimeter = minInscribedPerimeter o C := by exact Iff.rfl
@[grind =] theorem isMinPerimeterInscribed_iff {C : Polygon E n} {Q : Polygon E m} :
    IsMinPerimeterInscribed o C Q ↔ IsInscribedIn o Q C ∧ Q.perimeter = minInscribedPerimeter o C :=
  by exact Iff.rfl
/-- `Q` is minimum-perimeter inscribed iff inscribed with perimeter ≤ every inscribed polygon. -/
theorem isMinPerimeterInscribed_iff_forall_le {C : Polygon E n} {Q : Polygon E m} :
    IsMinPerimeterInscribed o C Q ↔ IsInscribedIn o Q C ∧
      ∀ (k : ℕ) (Q' : Polygon E k), IsInscribedIn o Q' C → Q.perimeter ≤ Q'.perimeter :=
  ⟨fun ⟨hQ, hp⟩ ↦ ⟨hQ, fun _ _ hQ' ↦ hp ▸ minInscribedPerimeter_le hQ'⟩, fun ⟨hQ, hle⟩ ↦ ⟨hQ,
    le_antisymm (le_csInf ⟨Q.perimeter, m, Q, hQ, rfl⟩ fun _ ⟨k, Q', hQ', hp⟩ ↦
      hp ▸ hle k Q' hQ') (minInscribedPerimeter_le hQ)⟩⟩
/-- A minimum-perimeter inscribed polygon is inscribed. -/
theorem IsMinPerimeterInscribed.isInscribedIn {C : Polygon E n} {Q : Polygon E m}
    (h : IsMinPerimeterInscribed o C Q) : IsInscribedIn o Q C := h.1

end Inscribed

/-! ### Section 2: Cyclic Status Sequence -/

section CyclicSeq

/-- Status of a vertex of `C` relative to `Q`: `used` if it lies in `Q.vertexSet`, else `unused`. -/
inductive VertexStatus where | used : VertexStatus | unused : VertexStatus
  deriving DecidableEq, Repr
instance : Fintype VertexStatus where elems := {.used, .unused}; complete x := by cases x <;> simp
@[simp] theorem VertexStatus.ne_used_iff {v : VertexStatus} : v ≠ .used ↔ v = .unused := by
  cases v <;> simp
@[simp] theorem VertexStatus.ne_unused_iff {v : VertexStatus} : v ≠ .unused ↔ v = .used := by
  cases v <;> simp

variable {P : Type*} {n m : ℕ}

/-- The cyclic sequence `s^C(Q) ∈ {used, unused}^n` recording whether `C k ∈ Q.vertexSet`. -/
noncomputable def cyclicSeq (C : Polygon P n) (Q : Polygon P m) : Fin n → VertexStatus :=
  fun k ↦ by classical exact if C k ∈ Q.vertexSet then .used else .unused
/-- Definitional unfolding of `cyclicSeq`. -/
theorem cyclicSeq_def (C : Polygon P n) (Q : Polygon P m) :
    cyclicSeq C Q = fun k ↦ by classical exact if C k ∈ Q.vertexSet then .used else .unused :=
  by rfl
@[simp, grind =] theorem cyclicSeq_apply_eq_used_iff {C : Polygon P n} {Q : Polygon P m}
    {k : Fin n} : cyclicSeq C Q k = .used ↔ C k ∈ Q.vertexSet := by
  classical
  change (if C k ∈ Q.vertexSet then VertexStatus.used else .unused) = .used ↔ _
  split_ifs with h <;> simp [h]
@[simp, grind =] theorem cyclicSeq_apply_eq_unused_iff {C : Polygon P n} {Q : Polygon P m}
    {k : Fin n} : cyclicSeq C Q k = .unused ↔ C k ∉ Q.vertexSet := by
  classical
  change (if C k ∈ Q.vertexSet then VertexStatus.used else .unused) = .unused ↔ _
  split_ifs with h <;> simp [h]
@[simp] theorem cyclicSeq_rotate_left (C : Polygon P n) (Q : Polygon P m) :
    cyclicSeq C Q.rotate = cyclicSeq C Q := by
  classical
  ext k; simp [cyclicSeq_def, vertexSet_rotate]
@[simp, grind =] theorem cyclicSeq_rotate_right (C : Polygon P n) (Q : Polygon P m) (k : Fin n) :
    cyclicSeq C.rotate Q k = cyclicSeq C Q (finRotate n k) := by
  classical
  simp [cyclicSeq_def, rotate_apply]
/-- A cyclic sequence `s : Fin n → VertexStatus` has no two consecutive `.unused` entries. -/
def NoConsecUnused (s : Fin n → VertexStatus) : Prop :=
  ∀ i : Fin n, ¬(s i = .unused ∧ s (finRotate n i) = .unused)
/-- Definitional unfolding of `NoConsecUnused`. -/
theorem noConsecUnused_def (s : Fin n → VertexStatus) :
    NoConsecUnused s ↔ ∀ i : Fin n, ¬(s i = .unused ∧ s (finRotate n i) = .unused) :=
  by exact Iff.rfl
@[grind =] theorem noConsecUnused_iff {s : Fin n → VertexStatus} :
    NoConsecUnused s ↔ ∀ i : Fin n, ¬(s i = .unused ∧ s (finRotate n i) = .unused) :=
  by exact Iff.rfl
/-- A cyclic sequence `s : Fin n → VertexStatus` has no three consecutive `.used` entries. -/
def NoThreeConsecUsed (s : Fin n → VertexStatus) : Prop :=
  ∀ i : Fin n, ¬(s i = .used ∧ s (finRotate n i) = .used ∧ s (finRotate n (finRotate n i)) = .used)
/-- Definitional unfolding of `NoThreeConsecUsed`. -/
theorem noThreeConsecUsed_def (s : Fin n → VertexStatus) : NoThreeConsecUsed s ↔ ∀ i : Fin n,
    ¬(s i = .used ∧ s (finRotate n i) = .used ∧ s (finRotate n (finRotate n i)) = .used) :=
  by exact Iff.rfl
@[grind =] theorem noThreeConsecUsed_iff {s : Fin n → VertexStatus} : NoThreeConsecUsed s ↔
    ∀ i : Fin n, ¬(s i = .used ∧ s (finRotate n i) = .used ∧
      s (finRotate n (finRotate n i)) = .used) := by exact Iff.rfl
end CyclicSeq
/-! ### Section 3: Open Edge Sets and Boundary Incidence Structure -/
section OpenEdgeSet
section VectorSpace
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
/-- The relative interior `openSegment ℝ (C i) (C (finRotate n i))` of edge `i` of `C`. -/
def openEdgeSet (C : Polygon E n) (i : Fin n) : Set E := openSegment ℝ (C i) (C (finRotate n i))
/-- Definitional unfolding of `openEdgeSet`. -/
theorem openEdgeSet_def (C : Polygon E n) (i : Fin n) :
    openEdgeSet C i = openSegment ℝ (C i) (C (finRotate n i)) := by rfl
/-- Every open edge set is contained in the corresponding closed edge set. -/
theorem openEdgeSet_subset_edgeSet (C : Polygon E n) (i : Fin n) :
    openEdgeSet C i ⊆ C.edgeSet ℝ i := by
  rw [openEdgeSet_def, edgeSet, affineSegment_eq_segment]; exact openSegment_subset_segment ℝ _ _
/-- Every closed edge decomposes as the open edge together with its two endpoints. -/
theorem edgeSet_eq_openEdgeSet_union (C : Polygon E n) (i : Fin n) :
    C.edgeSet ℝ i = openEdgeSet C i ∪ {C i, C (finRotate n i)} := by
  rw [edgeSet, affineSegment_eq_segment, openEdgeSet_def, ← insert_endpoints_openSegment ℝ]
  ext x; simp only [mem_insert_iff, mem_union, mem_singleton_iff]; tauto
/-- A point lies in `openEdgeSet C i` iff it equals `C.edgePath ℝ i s` for some `s ∈ Ioo 0 1`. -/
theorem mem_openEdgeSet_iff_mem_edgePath (C : Polygon E n) (i : Fin n) {x : E} :
    x ∈ openEdgeSet C i ↔ ∃ s ∈ Ioo (0 : ℝ) 1, C.edgePath ℝ i s = x := by
  rw [openEdgeSet_def, openSegment_eq_image_lineMap]; rfl
@[simp] theorem openEdgeSet_rotate (C : Polygon E n) (i : Fin n) :
    openEdgeSet C.rotate i = openEdgeSet C (finRotate n i) := by
  rw [openEdgeSet_def, openEdgeSet_def, rotate_apply, rotate_apply]

end VectorSpace

section StrictlyConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)} {n : ℕ}
/-- Vertex `C i` of a strictly positively convex polygon does not lie on `openEdgeSet C i`. -/
theorem IsStrictlyPosConvex.apply_notMem_openEdgeSet {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (i : Fin n) : C i ∉ openEdgeSet C i := by
  rw [openEdgeSet_def, left_mem_openSegment_iff]; exact hC.isWeaklyPosConvex.hasNondegenerateEdges i
/-- Vertex `C (finRotate n i)` does not lie on `openEdgeSet C i`. -/
theorem IsStrictlyPosConvex.apply_finRotate_notMem_openEdgeSet {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (i : Fin n) : C (finRotate n i) ∉ openEdgeSet C i := by
  rw [openEdgeSet_def, right_mem_openSegment_iff]
  exact hC.isWeaklyPosConvex.hasNondegenerateEdges i
/-- No point of an open edge of a strictly positively convex polygon is a vertex of `C`. -/
theorem IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i : Fin n} {x : E} (hx : x ∈ openEdgeSet C i) :
    x ∉ C.vertexSet := by
  rintro ⟨k, rfl⟩; by_cases hki : k = i
  · exact IsStrictlyPosConvex.apply_notMem_openEdgeSet hC i (hki ▸ hx)
  · by_cases hkr : k = finRotate n i
    · exact IsStrictlyPosConvex.apply_finRotate_notMem_openEdgeSet hC i (hkr ▸ hx)
    · exact hC.isSimple.apply_notMem_edgeSet hki hkr (openEdgeSet_subset_edgeSet C i hx)
/-- For `i ≠ j`, `openEdgeSet C i` is disjoint from `C.edgeSet ℝ j`. -/
theorem IsStrictlyPosConvex.disjoint_openEdgeSet_edgeSet_of_ne {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (openEdgeSet C i) (C.edgeSet ℝ j) := by
  rw [Set.disjoint_left]; intro x hxi hxj
  rcases hC.isSimple.eq_vertex_of_mem_edgeSet hij (openEdgeSet_subset_edgeSet C i hxi) hxj with
    ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC hxi (C.apply_mem_vertexSet j),
    IsStrictlyPosConvex.not_mem_vertexSet_of_mem_openEdgeSet hC hxi (C.apply_mem_vertexSet i)]
/-- A point in `openEdgeSet C i` and `C.edgeSet ℝ j` satisfies `i = j`. -/
theorem IsStrictlyPosConvex.eq_of_mem_openEdgeSet_of_mem_edgeSet {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i j : Fin n} {x : E} (hxi : x ∈ openEdgeSet C i)
    (hxj : x ∈ C.edgeSet ℝ j) : i = j := by
  by_contra hij; exact (IsStrictlyPosConvex.disjoint_openEdgeSet_edgeSet_of_ne hC hij).le_bot
      ⟨hxi, hxj⟩
/-- Vertex `C k` lies on edge `i` iff `i = k` or `i = (finRotate n).symm k`. -/
theorem IsStrictlyPosConvex.mem_edgeSet_iff_of_eq_vertex {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (k i : Fin n) :
    C k ∈ C.edgeSet ℝ i ↔ i = k ∨ i = (finRotate n).symm k := by
  refine ⟨fun hm ↦ ?_, ?_⟩
  · by_contra hn; push Not at hn; exact hC.isSimple.apply_notMem_edgeSet hn.1.symm
      (fun h ↦ hn.2 ((finRotate n).symm_apply_eq.mpr h).symm) hm
  · rintro (rfl | rfl)
    · exact C.apply_mem_edgeSet_self ℝ i
    · simpa only [(finRotate n).apply_symm_apply] using
        C.apply_finRotate_mem_edgeSet ℝ ((finRotate n).symm k)
/-- If `x ∈ openEdgeSet C i`, then `{i}` is the finset of edges containing `x`. -/
theorem IsStrictlyPosConvex.filter_mem_edgeSet_eq_singleton_of_mem_openEdgeSet {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i : Fin n} {x : E}
    [DecidablePred (fun j : Fin n ↦ x ∈ C.edgeSet ℝ j)] (hx : x ∈ openEdgeSet C i) :
    Finset.univ.filter (fun j : Fin n ↦ x ∈ C.edgeSet ℝ j) = {i} := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hxj ↦ (IsStrictlyPosConvex.eq_of_mem_openEdgeSet_of_mem_edgeSet hC hx hxj).symm,
    fun hji ↦ hji ▸ openEdgeSet_subset_edgeSet C i hx⟩
/-- For vertex `C k`, the finset of edges containing `C k` is `{k, (finRotate n).symm k}`. -/
theorem IsStrictlyPosConvex.filter_mem_edgeSet_eq_pair_of_eq_vertex {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (k : Fin n)
    [DecidablePred (fun i : Fin n ↦ C k ∈ C.edgeSet ℝ i)] :
    Finset.univ.filter (fun i : Fin n ↦ C k ∈ C.edgeSet ℝ i) = {k, (finRotate n).symm k} := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]; exact IsStrictlyPosConvex.mem_edgeSet_iff_of_eq_vertex hC k i
/-- Every point `x : E` lies on at most `2` edges of a strictly positively convex polygon `C`. -/
theorem IsStrictlyPosConvex.card_edges_containing_le_two {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (x : E) [DecidablePred (fun i : Fin n ↦ x ∈ C.edgeSet ℝ i)] :
    (Finset.univ.filter (fun i : Fin n ↦ x ∈ C.edgeSet ℝ i)).card ≤ 2 := by
  by_cases hbd : x ∈ C.boundary ℝ
  · by_cases hv : x ∈ C.vertexSet
    · obtain ⟨k, rfl⟩ := hv; rw [IsStrictlyPosConvex.filter_mem_edgeSet_eq_pair_of_eq_vertex hC k]
      exact Finset.card_le_two
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hbd
      have hopen : x ∈ openEdgeSet C i := by
        rw [edgeSet_eq_openEdgeSet_union] at hi; rcases hi with h | (rfl | rfl)
        exacts [h, (hv (C.apply_mem_vertexSet i)).elim,
          (hv (C.apply_mem_vertexSet (finRotate n i))).elim]
      rw [IsStrictlyPosConvex.filter_mem_edgeSet_eq_singleton_of_mem_openEdgeSet hC hopen,
          Finset.card_singleton]
      norm_num
  · rw [Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ hbd (mem_iUnion.mpr ⟨i, hi⟩), Finset.card_empty]
    exact Nat.zero_le 2
end StrictlyConvex
end OpenEdgeSet
/-! ### Section 4: Vertex Deletion and Minimizer Structural Lemmas -/
section EraseVertex
/-- Deleting a vertex produces a polygon whose convex hull is contained in the original hull. -/
theorem hull_eraseVertex_subset {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (Q : Polygon E (m + 1)) (j : Fin (m + 1)) : (Q.eraseVertex j).hull ℝ ⊆ Q.hull ℝ := by
  rw [hull_def, hull_def]; exact convexHull_mono (Q.vertexSet_eraseVertex_subset j)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}
/-- Area `T_i` of the corner triangle `(C (i - 1), C i, C (i + 1))` at vertex `i` of `C`. -/
noncomputable def cornerTriangleArea (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n)
    (i : Fin n) : ℝ :=
  (1 / 2 : ℝ) * o.areaForm (C i -ᵥ C ((finRotate n).symm i)) (C (finRotate n i) -ᵥ C i)
/-- Definitional unfolding of `cornerTriangleArea`. -/
theorem cornerTriangleArea_def (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n)
    (i : Fin n) : cornerTriangleArea o C i =
      (1 / 2 : ℝ) * o.areaForm (C i -ᵥ C ((finRotate n).symm i)) (C (finRotate n i) -ᵥ C i) :=
  by rfl
@[simp, grind =] theorem cornerTriangleArea_rotate (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) (i : Fin n) :
    cornerTriangleArea o C.rotate i = cornerTriangleArea o C (finRotate n i) := by
  rw [cornerTriangleArea_def, cornerTriangleArea_def, rotate_apply, rotate_apply, rotate_apply,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply]
/-- Every corner triangle of a strictly positively convex polygon has strictly positive area. -/
theorem IsStrictlyPosConvex.cornerTriangleArea_pos {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (i : Fin n) : 0 < cornerTriangleArea o C i := by
  rw [cornerTriangleArea_def]; have hpos := hC.areaForm_edgeVec_pos ((finRotate n).symm i)
  rw [edgeVec_def, edgeVec_def, (finRotate n).apply_symm_apply] at hpos; positivity
private lemma eraseVertex_zero_eq_rotate_eraseVertex_last {P : Type*} {m : ℕ}
    (Q : Polygon P (m + 1)) : Q.eraseVertex 0 = Q.rotate.eraseVertex (Fin.last m) := by
  ext k; rw [eraseVertex_apply, eraseVertex_apply, rotate_apply, Fin.succAbove_zero,
    Fin.succAbove_last, Fin.finRotate_castSucc]
private lemma eraseVertex_succ_isStrictlyPosConvex {m : ℕ} {Q : Polygon E (m + 2)}
    (hQ : Q.IsStrictlyPosConvex o) (hm : 2 ≤ m) (j' : Fin (m + 1)) :
    (Q.eraseVertex j'.succ).IsStrictlyPosConvex o := by
  refine ⟨by omega, fun i k hki hkr ↦ ?_⟩; rw [mem_openEdgeHalfPlane_iff]
  by_cases hi : i = j'
  · subst hi
    rw [edgeVec_eraseVertex_succ_self, eraseVertex_apply, eraseVertex_apply,
      Fin.succAbove_succ_self,
      show Q.edgeVec i.castSucc + Q.edgeVec i.succ = Q (finRotate (m + 2) i.succ) -ᵥ Q i.castSucc
        by rw [edgeVec_def, edgeVec_def, Fin.finRotate_castSucc, add_comm, vsub_add_vsub_cancel]]
    refine areaForm_vsub_pos_of_cyclic_lt hQ ?_
    have hk_ne := Fin.val_ne_of_ne hki; have hca := Fin.val_succAbove i.succ k
    have hi_lt := i.isLt; have hk_lt := k.isLt
    by_cases him : i.val < m
    · have hrot_Q : finRotate (m + 2) i.succ = ⟨i.val + 2, by omega⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
      have hk_ne_rot : k.val ≠ i.val + 1 :=
        fun h ↦ hkr (Fin.ext (by rw [Fin.coe_finRotate_of_add_one_lt (by omega)]; exact h))
      by_cases hki' : k.val < i.val
      · refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> simp only [Fin.lt_def, hca, hrot_Q,
          Fin.val_castSucc, Fin.val_succ] <;> first | (split_ifs <;> omega) | omega
      · refine Or.inl ⟨?_, ?_⟩ <;> simp only [Fin.lt_def, hca, hrot_Q,
          Fin.val_castSucc, Fin.val_succ] <;> first | (split_ifs <;> omega) | omega
    · have him_eq : i.val = m := by omega
      have hrot_Q : finRotate (m + 2) i.succ = 0 := by
        rw [show i.succ = Fin.last (m + 1) from Fin.ext (by simp [him_eq]), finRotate_last]
      have hk0 : k.val ≠ 0 := fun h ↦ hkr (Fin.ext (by
        rw [show i = Fin.last m from Fin.ext him_eq, finRotate_last]; exact h))
      refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> simp only [Fin.lt_def, hca, hrot_Q, Fin.val_zero,
        Fin.val_castSucc, Fin.val_succ] <;> split_ifs <;> omega
  · rw [edgeVec_eraseVertex_succ_of_ne Q j' hi, eraseVertex_apply, eraseVertex_apply]
    exact mem_openEdgeHalfPlane_iff.mp (hQ.vertex_mem_openEdgeHalfPlane (j'.succ.succAbove i)
      (j'.succ.succAbove k) (fun h ↦ hki (Fin.succAbove_right_injective h))
      (by rw [Fin.finRotate_succ_succAbove_of_ne hi]
          exact fun h ↦ hkr (Fin.succAbove_right_injective h)))
/-- Deleting any vertex from a strictly positively convex `(m + 1)`-gon (`3 ≤ m`) is convex. -/
theorem IsStrictlyPosConvex.eraseVertex {m : ℕ} {Q : Polygon E (m + 1)}
    (hQ : Q.IsStrictlyPosConvex o) (hm : 3 ≤ m) (j : Fin (m + 1)) :
    (Q.eraseVertex j).IsStrictlyPosConvex o := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  cases j using Fin.cases with
  | zero => rw [eraseVertex_zero_eq_rotate_eraseVertex_last, ← Fin.succ_last]
            exact eraseVertex_succ_isStrictlyPosConvex
              ((isStrictlyPosConvex_rotate_iff o Q).mpr hQ) (by omega) (Fin.last m')
  | succ j' => exact eraseVertex_succ_isStrictlyPosConvex hQ (by omega) j'
private lemma signedArea_sub_signedArea_eraseVertex_succ {m : ℕ} (o : Orientation ℝ E (Fin 2))
    (Q : Polygon E (m + 2)) (j' : Fin (m + 1)) :
    Q.signedArea o - (Q.eraseVertex j'.succ).signedArea o = (1 / 2 : ℝ) *
      o.areaForm (Q j'.succ -ᵥ Q ((finRotate (m + 2)).symm j'.succ))
        (Q (finRotate (m + 2) j'.succ) -ᵥ Q j'.succ) := by
  have hins := signedArea_insertVertex o (Q.eraseVertex j'.succ) j' (Q j'.succ)
  rw [insertVertex_eraseVertex_succ, show (Q.eraseVertex j'.succ) j' =
      Q ((finRotate (m + 2)).symm j'.succ) by
      rw [eraseVertex_apply, Fin.succAbove_succ_self, Fin.finRotate_symm_succ],
    show (Q.eraseVertex j'.succ) (finRotate (m + 1) j') = Q (finRotate (m + 2) j'.succ) by
      rw [eraseVertex_apply, ← Fin.finRotate_succ_eq_succ_succAbove],
    ← vsub_add_vsub_cancel (Q (finRotate (m + 2) j'.succ)) (Q j'.succ) _,
    map_add, o.areaForm_apply_self, add_zero] at hins; linarith
/-- Deleting vertex `j` subtracts `cornerTriangleArea o Q j` from `Q.signedArea o`. -/
theorem signedArea_sub_signedArea_eraseVertex (o : Orientation ℝ E (Fin 2)) {m : ℕ}
    (Q : Polygon E (m + 1)) (j : Fin (m + 1)) : Q.signedArea o - (Q.eraseVertex j).signedArea o =
      (1 / 2 : ℝ) * o.areaForm (Q j -ᵥ Q ((finRotate (m + 1)).symm j))
        (Q (finRotate (m + 1) j) -ᵥ Q j) := by
  cases m with
  | zero => have hj : j = 0 := Fin.ext (by omega); subst hj; simp [signedArea_one_vertex]
  | succ m' => cases j using Fin.cases with
    | zero =>
      rw [eraseVertex_zero_eq_rotate_eraseVertex_last, ← Fin.succ_last]
      have hsub := signedArea_sub_signedArea_eraseVertex_succ o Q.rotate (Fin.last m')
      rw [signedArea_rotate o Q] at hsub
      rw [hsub, show Q.rotate (Fin.last m').succ = Q 0 by
          rw [Fin.succ_last, rotate_apply, finRotate_last],
        show Q.rotate ((finRotate (m' + 2)).symm (Fin.last m').succ) =
          Q ((finRotate (m' + 2)).symm 0) by rw [Fin.succ_last, rotate_apply,
            (finRotate (m' + 2)).apply_symm_apply, Fin.finRotate_symm_zero],
        show Q.rotate (finRotate (m' + 2) (Fin.last m').succ) = Q (finRotate (m' + 2) 0) by
          rw [Fin.succ_last, rotate_apply, finRotate_last]]
    | succ j' => exact signedArea_sub_signedArea_eraseVertex_succ o Q j'
/-- Corner-triangle form of `signedArea_sub_signedArea_eraseVertex`. -/
theorem signedArea_sub_signedArea_eraseVertex_eq_cornerTriangleArea (o : Orientation ℝ E (Fin 2))
    {m : ℕ} (Q : Polygon E (m + 1)) (j : Fin (m + 1)) :
    Q.signedArea o - (Q.eraseVertex j).signedArea o = cornerTriangleArea o Q j :=
  signedArea_sub_signedArea_eraseVertex o Q j
/-- Deleting any vertex from a strictly positively convex `(m + 1)`-gon reduces its area. -/
theorem IsStrictlyPosConvex.signedArea_eraseVertex_lt {m : ℕ} {Q : Polygon E (m + 1)}
    (hQ : Q.IsStrictlyPosConvex o) (j : Fin (m + 1)) :
    (Q.eraseVertex j).signedArea o < Q.signedArea o := by
  linarith [signedArea_sub_signedArea_eraseVertex_eq_cornerTriangleArea o Q j,
    IsStrictlyPosConvex.cornerTriangleArea_pos hQ j]
private lemma strict_triangle_of_areaForm_pos {a b c : E}
    (h : 0 < o.areaForm (b -ᵥ a) (c -ᵥ b)) : dist a c < dist a b + dist b c := by
  let u := b -ᵥ a; let v := c -ᵥ b
  have huv : c -ᵥ a = u + v := by dsimp [u, v]; change c - a = (b - a) + (c - b); abel
  rw [dist_comm a c, dist_eq_norm_vsub E c a, huv, dist_comm a b, dist_eq_norm_vsub E b a,
    dist_comm b c, dist_eq_norm_vsub E c b]; change ‖u + v‖ < ‖u‖ + ‖v‖
  have hpyth := o.inner_sq_add_areaForm_sq u v
  have hsq_u : ⟪u, u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have hsq_v : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have hlt_inner : ⟪u, v⟫ < ‖u‖ * ‖v‖ := by
    by_contra hle; push Not at hle
    have := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ ‖u‖ * ‖v‖) hle
    nlinarith [sq_pos_of_pos h]
  have := norm_add_sq_real u v; nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]
private lemma perimeter_eraseVertex_succ_lt {m : ℕ} {Q : Polygon E (m + 2)}
    (hQ : Q.IsStrictlyPosConvex o) (j' : Fin (m + 1)) :
    (Q.eraseVertex j'.succ).perimeter < Q.perimeter := by
  have hins := perimeter_insertVertex (Q.eraseVertex j'.succ) j' (Q j'.succ)
  rw [insertVertex_eraseVertex_succ, edgeLength_def,
    show (Q.eraseVertex j'.succ) j' = Q j'.castSucc by
      rw [eraseVertex_apply, Fin.succAbove_succ_self],
    show (Q.eraseVertex j'.succ) (finRotate (m + 1) j') = Q (finRotate (m + 2) j'.succ) by
      rw [eraseVertex_apply, ← Fin.finRotate_succ_eq_succ_succAbove]] at hins
  have hpos := hQ.areaForm_edgeVec_pos j'.castSucc
  rw [edgeVec_def, edgeVec_def, Fin.finRotate_castSucc] at hpos
  linarith [strict_triangle_of_areaForm_pos hpos]
/-- Deleting any vertex from a strictly positively convex `(m + 1)`-gon reduces its perimeter. -/
theorem IsStrictlyPosConvex.perimeter_eraseVertex_lt {m : ℕ} {Q : Polygon E (m + 1)}
    (hQ : Q.IsStrictlyPosConvex o) (j : Fin (m + 1)) :
    (Q.eraseVertex j).perimeter < Q.perimeter := by
  have hm3 := hQ.three_le; obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  cases j using Fin.cases with
  | zero => rw [eraseVertex_zero_eq_rotate_eraseVertex_last, ← Fin.succ_last, ← perimeter_rotate Q]
            exact perimeter_eraseVertex_succ_lt ((isStrictlyPosConvex_rotate_iff o Q).mpr hQ)
              (Fin.last m')
  | succ j' => exact perimeter_eraseVertex_succ_lt hQ j'
/-- If `C` is strictly positively convex (`5 ≤ n`), `Q` is inscribed in `C`, and vertex `j` of
`Q` is redundant, then `4 ≤ m`. -/
theorem IsInscribedIn.four_le_of_redundant {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsInscribedIn o Q C) (j : Fin m)
    (hj : ∀ i : Fin n, ∃ j' : Fin m, j' ≠ j ∧ Q j' ∈ C.edgeSet ℝ i) : 4 ≤ m := by
  classical
  have h3 := hQ.three_le
  let cover : Finset (Fin n) :=
    (Finset.univ.erase j).biUnion fun j' ↦ Finset.univ.filter (fun i : Fin n ↦ Q j' ∈ C.edgeSet ℝ i)
  have hcov : cover = Finset.univ := by
    ext i; simp only [cover, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    obtain ⟨j', hj', hm⟩ := hj i; exact ⟨j', ⟨hj', trivial⟩, hm⟩
  have hn_le : n ≤ ∑ j' ∈ Finset.univ.erase j,
      (Finset.univ.filter (fun i : Fin n ↦ Q j' ∈ C.edgeSet ℝ i)).card := by
    calc n = cover.card := by rw [hcov, Finset.card_fin]
      _ ≤ _ := Finset.card_biUnion_le
  have hsum_le : ∑ j' ∈ Finset.univ.erase j,
      (Finset.univ.filter (fun i : Fin n ↦ Q j' ∈ C.edgeSet ℝ i)).card ≤ 2 * (m - 1) :=
    (Finset.sum_le_sum fun j' _ ↦ IsStrictlyPosConvex.card_edges_containing_le_two hC (Q
        j')).trans_eq (by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_fin, mul_comm])
  omega
/-- **Non-redundant erasure theorem (`5 ≤ n`)**: if a vertex `j` of an inscribed polygon
`Q : Polygon E (m' + 1)` is redundant, then `3 ≤ m'` and `Q.eraseVertex j` is inscribed in `C` with
strictly smaller area and strictly smaller perimeter. -/
theorem IsInscribedIn.eraseVertex_of_redundant {n m' : ℕ} {C : Polygon E n}
    {Q : Polygon E (m' + 1)} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsInscribedIn o Q C) (j : Fin (m' + 1))
    (hj : ∀ i : Fin n, ∃ j' : Fin (m' + 1), j' ≠ j ∧ Q j' ∈ C.edgeSet ℝ i) :
    3 ≤ m' ∧ IsInscribedIn o (Q.eraseVertex j) C ∧
      (Q.eraseVertex j).signedArea o < Q.signedArea o ∧
      (Q.eraseVertex j).perimeter < Q.perimeter := by
  have hm3 : 3 ≤ m' := by have := hQ.four_le_of_redundant hC hn j hj; omega
  refine ⟨hm3, ⟨IsStrictlyPosConvex.eraseVertex hQ.isStrictlyPosConvex hm3 j,
    (hull_eraseVertex_subset Q j).trans hQ.hull_subset, fun i ↦ ?_⟩,
    IsStrictlyPosConvex.signedArea_eraseVertex_lt hQ.isStrictlyPosConvex j,
    IsStrictlyPosConvex.perimeter_eraseVertex_lt hQ.isStrictlyPosConvex j⟩
  obtain ⟨j', hj', hm⟩ := hj i; obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove j j'
  exacts [(hj' rfl).elim, ⟨k, by rwa [eraseVertex_apply]⟩]
/-- Existential form of `IsInscribedIn.eraseVertex_of_redundant` for arbitrary `m`. -/
theorem IsInscribedIn.exists_lt_area_and_lt_perimeter_of_redundant {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsInscribedIn o Q C)
    (j : Fin m) (hj : ∀ i : Fin n, ∃ j' : Fin m, j' ≠ j ∧ Q j' ∈ C.edgeSet ℝ i) :
    ∃ (m' : ℕ) (Q' : Polygon E m'),
      IsInscribedIn o Q' C ∧ Q'.signedArea o < Q.signedArea o ∧ Q'.perimeter < Q.perimeter := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hQ.three_le; omega⟩
  obtain ⟨-, hQ', ha, hp⟩ := hQ.eraseVertex_of_redundant hC hn j hj
  exact ⟨m', Q.eraseVertex j, hQ', ha, hp⟩
private lemma not_minArea_of_red {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinAreaInscribed o C Q) (j : Fin m)
    (hj : ∀ i : Fin n, ∃ j' : Fin m, j' ≠ j ∧ Q j' ∈ C.edgeSet ℝ i) : False := by
  obtain ⟨_, _, hQ', ha, -⟩ := hQ.1.exists_lt_area_and_lt_perimeter_of_redundant hC hn j hj
  linarith [minInscribedArea_le hQ', hQ.2]
private lemma not_minPerim_of_red {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q) (j : Fin m)
    (hj : ∀ i : Fin n, ∃ j' : Fin m, j' ≠ j ∧ Q j' ∈ C.edgeSet ℝ i) : False := by
  obtain ⟨_, _, hQ', -, hp⟩ := hQ.1.exists_lt_area_and_lt_perimeter_of_redundant hC hn j hj
  linarith [minInscribedPerimeter_le hQ', hQ.2]
private lemma red_of_not_bd {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hQ : IsInscribedIn o Q C) {j : Fin m} (hj : Q j ∉ C.boundary ℝ) :
    ∀ i : Fin n, ∃ j' : Fin m, j' ≠ j ∧ Q j' ∈ C.edgeSet ℝ i := fun i ↦ by
  obtain ⟨j', hj'⟩ := hQ.side_contains_vertex i
  exact ⟨j', fun h ↦ hj (mem_iUnion.mpr ⟨i, h ▸ hj'⟩), hj'⟩
private lemma red_of_nonuniq {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hQ : IsInscribedIn o Q C) {i : Fin n} {j j' : Fin m}
    (hj : Q j ∈ openEdgeSet C i) (hj' : Q j' ∈ C.edgeSet ℝ i) (hne : j' ≠ j) :
    ∀ k : Fin n, ∃ r : Fin m, r ≠ j ∧ Q r ∈ C.edgeSet ℝ k := fun k ↦ by
  by_cases hki : k = i
  · exact ⟨j', hne, hki ▸ hj'⟩
  · obtain ⟨r, hr⟩ := hQ.side_contains_vertex k
    exact ⟨r, fun h ↦ hki (IsStrictlyPosConvex.eq_of_mem_openEdgeSet_of_mem_edgeSet hC hj (h ▸
        hr)).symm, hr⟩
private lemma red_of_three_used {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsInscribedIn o Q C) {i : Fin n}
    (h0 : cyclicSeq C Q i = .used) (h1 : cyclicSeq C Q (finRotate n i) = .used)
    (h2 : cyclicSeq C Q (finRotate n (finRotate n i)) = .used) :
    ∃ j : Fin m, ∀ k : Fin n, ∃ j' : Fin m, j' ≠ j ∧ Q j' ∈ C.edgeSet ℝ k := by
  obtain ⟨j₀, hj₀⟩ := cyclicSeq_apply_eq_used_iff.mp h0
  obtain ⟨j₁, hj₁⟩ := cyclicSeq_apply_eq_used_iff.mp h1
  obtain ⟨j₂, hj₂⟩ := cyclicSeq_apply_eq_used_iff.mp h2
  refine ⟨j₁, fun k ↦ ?_⟩; by_cases hk0 : k = i
  · exact ⟨j₀, fun h ↦ finRotate_ne_self (by omega) i
      (hC.injective (hj₀.symm.trans ((congrArg Q h).trans hj₁))).symm,
      hk0 ▸ hj₀.symm ▸ C.apply_mem_edgeSet_self ℝ i⟩
  · by_cases hk1 : k = finRotate n i
    · exact ⟨j₂, fun h ↦ finRotate_ne_self (by omega) (finRotate n i)
        (hC.injective (hj₂.symm.trans ((congrArg Q h).trans hj₁))),
        hk1 ▸ hj₂.symm ▸ C.apply_finRotate_mem_edgeSet ℝ (finRotate n i)⟩
    · obtain ⟨r, hr⟩ := hQ.side_contains_vertex k; refine ⟨r, fun h ↦ ?_, hr⟩
      rw [h, hj₁, IsStrictlyPosConvex.mem_edgeSet_iff_of_eq_vertex hC] at hr
      rcases hr with rfl | hs; exacts [hk1 rfl, hk0 (hs.trans ((finRotate n).symm_apply_apply i))]
/-- Every vertex of a minimum-area polygon inscribed in `C` (`5 ≤ n`) lies on `C.boundary ℝ`. -/
theorem IsMinAreaInscribed.vertexSet_subset_boundary {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinAreaInscribed o C Q) :
    Q.vertexSet ⊆ C.boundary ℝ := by
  rintro _ ⟨j, rfl⟩; by_contra hj; exact not_minArea_of_red hC hn hQ j (red_of_not_bd hQ.1 hj)
/-- Every vertex of a minimum-perimeter inscribed polygon (`5 ≤ n`) lies on `C.boundary ℝ`. -/
theorem IsMinPerimeterInscribed.vertexSet_subset_boundary {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinPerimeterInscribed o C Q) : Q.vertexSet ⊆ C.boundary ℝ := by
  rintro _ ⟨j, rfl⟩; by_contra hj; exact not_minPerim_of_red hC hn hQ j (red_of_not_bd hQ.1 hj)
/-- If a vertex `Q j` of a minimum-area inscribed polygon (`5 ≤ n`) lies in `openEdgeSet C i`,
then no other vertex of `Q` lies on `C.edgeSet ℝ i`. -/
theorem IsMinAreaInscribed.unique_on_side_of_mem_openEdgeSet {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinAreaInscribed o C Q)
    {i : Fin n} {j j' : Fin m} (hj : Q j ∈ openEdgeSet C i) (hj' : Q j' ∈ C.edgeSet ℝ i) :
    j' = j := by
  by_contra hne; exact not_minArea_of_red hC hn hQ j (red_of_nonuniq hC hQ.1 hj hj' hne)
/-- If a vertex `Q j` of a minimum-perimeter inscribed polygon (`5 ≤ n`) lies in `openEdgeSet C i`,
then no other vertex of `Q` lies on `C.edgeSet ℝ i`. -/
theorem IsMinPerimeterInscribed.unique_on_side_of_mem_openEdgeSet {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinPerimeterInscribed o C Q) {i : Fin n} {j j' : Fin m}
    (hj : Q j ∈ openEdgeSet C i) (hj' : Q j' ∈ C.edgeSet ℝ i) : j' = j := by
  by_contra hne; exact not_minPerim_of_red hC hn hQ j (red_of_nonuniq hC hQ.1 hj hj' hne)
/-- The cyclic sequence of any minimum-area inscribed polygon (`5 ≤ n`) has `NoThreeConsecUsed`. -/
theorem IsMinAreaInscribed.noThreeConsecUsed {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinAreaInscribed o C Q) :
    NoThreeConsecUsed (cyclicSeq C Q) := fun i ⟨h0, h1, h2⟩ ↦ by
  obtain ⟨j, hj⟩ := red_of_three_used hC hn hQ.1 h0 h1 h2; exact not_minArea_of_red hC hn hQ j hj
/-- The cyclic sequence of a minimum-perimeter inscribed polygon (`5 ≤ n`) satisfies
`NoThreeConsecUsed`. -/
theorem IsMinPerimeterInscribed.noThreeConsecUsed {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsMinPerimeterInscribed o C Q) :
    NoThreeConsecUsed (cyclicSeq C Q) := fun i ⟨h0, h1, h2⟩ ↦ by
  obtain ⟨j, hj⟩ := red_of_three_used hC hn hQ.1 h0 h1 h2; exact not_minPerim_of_red hC hn hQ j hj

end EraseVertex

/-! ### Section 5: Single-Vertex Replacement -/

section UpdateVertex

variable {P : Type*} {m : ℕ}

/-- The polygon obtained from `Q` by replacing vertex `j` with `x`. -/
def updateVertex (Q : Polygon P m) (j : Fin m) (x : P) : Polygon P m :=
  ⟨Function.update Q.vertices j x⟩

/-- Definitional unfolding of `updateVertex`. -/
theorem updateVertex_def (Q : Polygon P m) (j : Fin m) (x : P) :
    updateVertex Q j x = ⟨Function.update Q.vertices j x⟩ := by rfl

@[simp, grind =] theorem updateVertex_apply_self (Q : Polygon P m) (j : Fin m) (x : P) :
    updateVertex Q j x j = x := by
  change Function.update Q.vertices j x j = x
  exact Function.update_self j x Q.vertices

@[simp, grind =] theorem updateVertex_apply_of_ne (Q : Polygon P m) {j k : Fin m} (x : P)
    (hk : k ≠ j) : updateVertex Q j x k = Q k := by
  change Function.update Q.vertices j x k = Q.vertices k
  exact Function.update_of_ne hk x Q.vertices

@[simp] theorem updateVertex_self (Q : Polygon P m) (j : Fin m) :
    updateVertex Q j (Q j) = Q := by
  ext k; by_cases hk : k = j
  · subst hk; exact updateVertex_apply_self Q k (Q k)
  · exact updateVertex_apply_of_ne Q (Q j) hk

/-- Erasing the updated vertex `j` recovers `Q.eraseVertex j`. -/
@[simp] theorem eraseVertex_updateVertex (Q : Polygon P (m + 1)) (j : Fin (m + 1)) (x : P) :
    (updateVertex Q j x).eraseVertex j = Q.eraseVertex j := by
  ext k; rw [eraseVertex_apply, eraseVertex_apply]
  exact updateVertex_apply_of_ne Q x (Fin.succAbove_ne j k)

end UpdateVertex

end Papers.arxiv_2101_03061
