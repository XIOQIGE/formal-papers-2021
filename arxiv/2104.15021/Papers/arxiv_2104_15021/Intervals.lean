module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Allamigeon, Ricardo D. Katz,
   Pierre-Yves Strub, "Formalizing the Face Lattice of Polyhedra", arXiv:2104.15021,
   https://arxiv.org/abs/2104.15021, DOI: https://doi.org/10.46298/lmcs-18(2:10)2022. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_15021.Dimension
public import Papers.arxiv_2104_15021.Vertices

/-!
# Vertex Figures, Closedness Under Intervals, and the Diamond Property

This module formalizes Section 4.3 of Allamigeon, Katz, and Strub, *Formalizing the Face Lattice
of Polyhedra* (`arXiv:2104.15021`, `journalR.tex` lines 768–863), together with the ray-slicing
and vertex-figure primitives used for `adj_argmin` in Section 5, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2104_15021.slice`, `hasBase_slice`, `pbSlice`: hyperplane slicing and ambient
  inequality base lifting from `base` to `insert e base`
- `Papers.arxiv_2104_15021.exists_vertexFigure_hyperplane`, `exists_ray_mem_slice_of_mem`,
  `vertexFigureOrderIso`, `pdim_slice_vertexFigure`: vertex-figure hyperplane separation, ray
  intersection on `slice e P`, upper-interval order isomorphism, and dimension drop by `1`
- `Papers.arxiv_2104_15021.closed_by_interval_r`, `closed_by_interval`: closedness of the face
  lattice of a compact polyhedron under taking arbitrary interval sublattices
- `Papers.arxiv_2104_15021.card_faceSet_segm`, `diamond_card`, `diamond`: the diamond property
  for height-`2` intervals of the face lattice of a polytope

## Source correspondence

- `journalR.tex` lines 768–791 (`closed_by_interval`, `closed_by_interval_r`, `diamond`)
- `journalR.tex` lines 792–863 (vertex figure construction, `slice`, ambient base lifting)
- `journalR.tex` line 895 (ray intersection on the vertex figure hyperplane)

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_15021

open Matrix

/-! ### Section 4.3: Hyperplane Slicing `slice` and Ambient Base Lifting -/

section Slice

section SliceBasic

variable {R : Type*} [Ring R] [LE R] {n : ℕ}

/-- Slicing `slice e F` of a polyhedron `F` by a hyperplane `hp e`. -/
def slice (e : LRel R n) (F : Polyhedron R n) : Polyhedron R n :=
  F ⊓ hp e

/-- Defining formula for `slice`. -/
theorem slice_def (e : LRel R n) (F : Polyhedron R n) : slice e F = F ⊓ hp e := by rfl

/-- The sliced polyhedron `slice e F` is contained in `F`. -/
theorem slice_le (e : LRel R n) (F : Polyhedron R n) : slice e F ≤ F := by
  rw [slice_def e F]
  exact inf_le_left

/-- The sliced polyhedron `slice e F` is contained in `hp e`. -/
theorem slice_le_hp (e : LRel R n) (F : Polyhedron R n) : slice e F ≤ hp e := by
  rw [slice_def e F]
  exact inf_le_right

/-- Monotonicity of `slice e` with respect to polyhedron inclusion. -/
theorem slice_mono (e : LRel R n) {F₁ F₂ : Polyhedron R n} (h : F₁ ≤ F₂) :
    slice e F₁ ≤ slice e F₂ := by
  rw [slice_def, slice_def]
  exact inf_le_inf_right (hp e) h

end SliceBasic

section SliceOrdered

variable {R : Type*} [Ring R] [PartialOrder R] [IsOrderedAddMonoid R] {n : ℕ}

/-- Underlying point set of `slice e F`. -/
@[simp]
theorem coe_slice (e : LRel R n) (F : Polyhedron R n) :
    (slice e F : Set (Fin n → R)) = (F : Set (Fin n → R)) ∩ {x | e.1 ⬝ᵥ x = e.2} := by
  rw [slice_def e F, coe_inf_polyhedron, coe_hp]

/-- Membership characterization for `slice e F`. -/
@[simp, grind =]
theorem mem_slice_iff {e : LRel R n} {F : Polyhedron R n} {x : Fin n → R} :
    x ∈ slice e F ↔ x ∈ F ∧ e.1 ⬝ᵥ x = e.2 := by
  rw [slice_def, mem_inf_polyhedron, in_hp]

end SliceOrdered

section SliceBoundedAndBase

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Slicing the empty polyhedron yields the empty polyhedron. -/
@[simp]
theorem slice_bot (e : LRel R n) : slice e (⊥ : Polyhedron R n) = ⊥ := by
  rw [slice_def, bot_inf_eq]

omit [IsStrictOrderedRing R] in
/-- Slicing preserves boundedness of polyhedra. -/
theorem IsBoundedPoly.slice (e : LRel R n) {F : Polyhedron R n} (hF : IsBoundedPoly F) :
    IsBoundedPoly (slice e F) :=
  hF.mono (slice_le e F)

/-- Ambient base lifting for `slice`: if `F` admits base `base`, then `slice e F` admits base
`insert e base` (`journalR.tex` lines 794–796). -/
theorem hasBase_slice {base : Finset (LRel R n)} (e : LRel R n) {F : Polyhedron R n}
    (hF : HasBase base F) : HasBase (insert e base) (slice e F) := by
  rw [hasBase_iff]
  intro hne
  have hFne : F ≠ ⊥ := fun hbot ↦ hne (by rw [hbot, slice_bot])
  obtain ⟨I, hI, rfl⟩ := hasBase_iff.mp hF hFne
  refine ⟨insert e I, Finset.insert_subset_insert e hI, ?_⟩
  ext x
  rw [mem_slice_iff, mem_polyOfBaseEq_iff, mem_polyOfBaseEq_iff]
  simp only [Finset.mem_insert, forall_eq_or_imp]
  exact ⟨fun ⟨⟨hb, hI'⟩, he⟩ ↦ ⟨⟨he.symm.le, hb⟩, he, hI'⟩,
    fun ⟨⟨_, hb⟩, he, hI'⟩ ↦ ⟨⟨hb, hI'⟩, he⟩⟩

/-- Canonical lifting of `F : PolyBase base` to `PolyBase (insert e base)` under slicing by `e`
(`journalR.tex` line 795). -/
def pbSlice {base : Finset (LRel R n)} (e : LRel R n) (F : PolyBase base) :
    PolyBase (insert e base) :=
  ⟨slice e F.1, hasBase_slice e F.2⟩

/-- Defining formula for `pbSlice`. -/
theorem pbSlice_def {base : Finset (LRel R n)} (e : LRel R n) (F : PolyBase base) :
    pbSlice e F = ⟨slice e F.1, hasBase_slice e F.2⟩ := by rfl

/-- Underlying polyhedron of `pbSlice e F`. -/
@[simp]
theorem coe_pbSlice {base : Finset (LRel R n)} (e : LRel R n) (F : PolyBase base) :
    (pbSlice e F).1 = slice e F.1 := by rfl

end SliceBoundedAndBase

section SliceFace

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Slicing every face of `P` by `e` produces a face of `slice e P`. -/
theorem slice_mem_faceSet_slice {P F : Polyhedron R n} (e : LRel R n) (hF : F ∈ faceSet P) :
    slice e F ∈ faceSet (slice e P) := by
  refine polybW (Pt := fun P ↦ ∀ F, F ∈ faceSet P → slice e F ∈ faceSet (slice e P))
    (fun base P F hF ↦ ?_) P F hF
  obtain ⟨F', rfl, hFP⟩ := mem_faceSet_polyBase_iff.mp hF
  have hP_eq : slice e P.1 = (pbSlice e P).1 := rfl
  rw [hP_eq, mem_faceSet_polyBase_iff]
  exact ⟨pbSlice e F', rfl, slice_mono e hFP⟩

end SliceFace

end Slice

/-! ### Section 4.3: Vertex Figure Construction -/

section VertexFigure

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Existence of a hyperplane `hp e` strictly separating a vertex `v ∈ vertexSet P` of a bounded
polyhedron `P` from all other vertices of `P` (`journalR.tex` lines 792–794). -/
theorem exists_vertexFigure_hyperplane {P : Polyhedron R n} (hP : IsBoundedPoly P)
    {v : Fin n → R} (hv : v ∈ vertexSet P) :
    ∃ e : LRel R n, e.1 ⬝ᵥ v < e.2 ∧ ∀ u ∈ vertexSet P, u ≠ v → e.2 < e.1 ⬝ᵥ u := by
  let V := (vertexSet P).erase v
  have hv_not : v ∉ conv V := by
    intro hvV
    have hPV : P ≤ conv V := by
      rw [conv_vertex_set hP, conv_le_iff]
      intro u hu
      by_cases huv : u = v
      · exact huv ▸ hvV
      · exact mem_conv_of_mem (Finset.mem_erase.mpr ⟨huv, hu⟩)
    have hVP : conv V ≤ P := conv_le_iff.mpr fun u hu ↦
      mem_of_mem_vertexSet (Finset.mem_of_mem_erase hu)
    have hVsub : vertexSet P ⊆ V := by
      rw [le_antisymm hPV hVP]
      exact vertexSet_conv_subset V
    exact Finset.notMem_erase v (vertexSet P) (hVsub hv)
  obtain ⟨e₀, hv_not_hs, hV_le_hs⟩ := separation V v hv_not
  rw [in_hs, not_le] at hv_not_hs
  refine ⟨(e₀.1, (e₀.1 ⬝ᵥ v + e₀.2) / 2), by dsimp only; linarith, fun u hu huv ↦ ?_⟩
  have hu_le : e₀.2 ≤ e₀.1 ⬝ᵥ u :=
    (in_hs e₀ u).mp (hV_le_hs (mem_conv_of_mem (Finset.mem_erase.mpr ⟨huv, hu⟩)))
  dsimp only
  linarith

/-- Ray intersection on the vertex figure: for any point `z ∈ P` distinct from `v`, the half-line
from `v` through `z` intersects `slice e P` at `v + t • (z - v)` for some `t > 0`
(`journalR.tex` line 895). -/
theorem exists_ray_mem_slice_of_mem {P : Polyhedron R n} (hP : IsBoundedPoly P)
    {v : Fin n → R} (hv : v ∈ vertexSet P) {e : LRel R n}
    (hve : e.1 ⬝ᵥ v < e.2) (hue : ∀ u ∈ vertexSet P, u ≠ v → e.2 < e.1 ⬝ᵥ u)
    {z : Fin n → R} (hz : z ∈ P) (hzv : z ≠ v) :
    ∃ t : R, 0 < t ∧ v + t • (z - v) ∈ slice e P := by
  have hz_conv : z ∈ conv (vertexSet P) := (conv_vertex_set hP) ▸ hz
  obtain ⟨w, hw₀, hw₁, rfl⟩ := (in_convP (vertexSet P) z).mp hz_conv
  let V := (vertexSet P).erase v
  have hzv_eq : (∑ u ∈ vertexSet P, w u • u) - v = ∑ u ∈ V, w u • (u - v) := by
    have hv_sum : (∑ u ∈ vertexSet P, w u) • v = v := by rw [hw₁, one_smul]
    calc
      (∑ u ∈ vertexSet P, w u • u) - v =
          (∑ u ∈ vertexSet P, w u • u) - ∑ u ∈ vertexSet P, w u • v := by
        rw [← Finset.sum_smul, hv_sum]
      _ = ∑ u ∈ vertexSet P, w u • (u - v) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ (smul_sub (w u) u v).symm
      _ = w v • (v - v) + ∑ u ∈ V, w u • (u - v) :=
        (Finset.add_sum_erase (vertexSet P) (fun u ↦ w u • (u - v)) hv).symm
      _ = ∑ u ∈ V, w u • (u - v) := by simp
  have hex_pos : ∃ u₀ ∈ V, 0 < w u₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∑ u ∈ V, w u • (u - v) = 0 := Finset.sum_eq_zero fun u hu ↦ by
      have hw_eq : w u = 0 := le_antisymm (hno u hu) (hw₀ u (Finset.mem_of_mem_erase hu))
      rw [hw_eq, zero_smul]
    exact hzv (sub_eq_zero.mp (hzv_eq.trans hzero))
  obtain ⟨u₀, hu₀, hwu₀⟩ := hex_pos
  let δ₀ : R := e.2 - e.1 ⬝ᵥ v
  have hδ₀ : 0 < δ₀ := sub_pos.mpr hve
  let δ : (Fin n → R) → R := fun u ↦ e.1 ⬝ᵥ (u - v)
  have hδ_gt : ∀ u ∈ V, δ₀ < δ u := fun u hu ↦ by
    obtain ⟨huv, huP⟩ := Finset.mem_erase.mp hu
    change e.2 - e.1 ⬝ᵥ v < e.1 ⬝ᵥ (u - v)
    rw [dotProduct_sub]
    linarith [hue u huP huv]
  have hδ_pos : ∀ u ∈ V, 0 < δ u := fun u hu ↦ hδ₀.trans (hδ_gt u hu)
  let D : R := ∑ u ∈ V, w u * δ u
  have hD_pos : 0 < D := Finset.sum_pos'
    (fun u hu ↦ mul_nonneg (hw₀ u (Finset.mem_of_mem_erase hu)) (hδ_pos u hu).le)
    ⟨u₀, hu₀, mul_pos hwu₀ (hδ_pos u₀ hu₀)⟩
  let y_pt : (Fin n → R) → (Fin n → R) := fun u ↦ v + (δ₀ / δ u) • (u - v)
  have hy_slice : ∀ u ∈ V, y_pt u ∈ slice e P := fun u hu ↦ by
    have hratio_pos : 0 < δ₀ / δ u := div_pos hδ₀ (hδ_pos u hu)
    have hratio_le : δ₀ / δ u ≤ 1 := (div_le_one (hδ_pos u hu)).mpr (hδ_gt u hu).le
    have hy_seg : y_pt u ∈ segment R v u := by
      rw [segment_eq_image']
      exact ⟨δ₀ / δ u, ⟨hratio_pos.le, hratio_le⟩, rfl⟩
    have hyP : y_pt u ∈ P :=
      P.convex.segment_subset (mem_of_mem_vertexSet hv)
        (mem_of_mem_vertexSet (Finset.mem_of_mem_erase hu)) hy_seg
    have hy_hp : e.1 ⬝ᵥ y_pt u = e.2 := by
      dsimp only [y_pt]
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      change e.1 ⬝ᵥ v + δ₀ / δ u * δ u = e.2
      rw [div_mul_cancel₀ _ (hδ_pos u hu).ne']
      dsimp only [δ₀]
      ring
    exact mem_slice_iff.mpr ⟨hyP, hy_hp⟩
  let μ : (Fin n → R) → R := fun u ↦ (w u * δ u) / D
  have hμ_nonneg : ∀ u ∈ V, 0 ≤ μ u := fun u hu ↦
    div_nonneg (mul_nonneg (hw₀ u (Finset.mem_of_mem_erase hu)) (hδ_pos u hu).le) hD_pos.le
  have hμ_sum : ∑ u ∈ V, μ u = 1 := by
    simp only [μ, div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ hD_pos.ne']
  let t : R := δ₀ / D
  have ht_pos : 0 < t := div_pos hδ₀ hD_pos
  have hcomb : ∑ u ∈ V, μ u • y_pt u = v + t • ((∑ u ∈ vertexSet P, w u • u) - v) := by
    have hterm : ∀ u ∈ V, μ u • y_pt u = μ u • v + (t * w u) • (u - v) := fun u hu ↦ by
      dsimp only [y_pt]
      rw [smul_add, smul_smul]
      congr 1
      have hcoef : μ u * (δ₀ / δ u) = t * w u := by
        dsimp only [μ, t]
        field_simp [(hδ_pos u hu).ne', hD_pos.ne']
      rw [hcoef]
    calc
      ∑ u ∈ V, μ u • y_pt u = ∑ u ∈ V, (μ u • v + (t * w u) • (u - v)) :=
        Finset.sum_congr rfl hterm
      _ = (∑ u ∈ V, μ u • v) + ∑ u ∈ V, (t * w u) • (u - v) := Finset.sum_add_distrib
      _ = (∑ u ∈ V, μ u) • v + t • ∑ u ∈ V, w u • (u - v) := by
        rw [← Finset.sum_smul, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun u _ ↦ (smul_smul t (w u) (u - v)).symm
      _ = v + t • ((∑ u ∈ vertexSet P, w u • u) - v) := by
        rw [hμ_sum, one_smul, hzv_eq]
  refine ⟨t, ht_pos, ?_⟩
  rw [← hcomb]
  exact (slice e P).convex.sum_mem hμ_nonneg hμ_sum hy_slice

private lemma pos_weight_vertex_of_mem_slice {P : Polyhedron R n} {v : Fin n → R}
    (hv : v ∈ vertexSet P) {e : LRel R n}
    (hue : ∀ u ∈ vertexSet P, u ≠ v → e.2 < e.1 ⬝ᵥ u)
    {w : (Fin n → R) → R} (hw₀ : ∀ u ∈ vertexSet P, 0 ≤ w u) (hw₁ : ∑ u ∈ vertexSet P, w u = 1)
    {y : Fin n → R} (hy_comb : y = ∑ u ∈ vertexSet P, w u • u) (hye : e.1 ⬝ᵥ y = e.2) :
    0 < w v := by
  by_contra! hwv_le
  have hwv : w v = 0 := le_antisymm hwv_le (hw₀ v hv)
  let V := (vertexSet P).erase v
  have hsumV : ∑ u ∈ V, w u = 1 := by
    have hsplit := Finset.add_sum_erase (vertexSet P) w hv
    rw [hwv, zero_add] at hsplit
    exact hsplit.trans hw₁
  have hex_pos : ∃ u₀ ∈ V, 0 < w u₀ := by
    by_contra hno
    push Not at hno
    have h0 : ∑ u ∈ V, w u = 0 := Finset.sum_eq_zero fun u hu ↦
      le_antisymm (hno u hu) (hw₀ u (Finset.mem_of_mem_erase hu))
    linarith
  obtain ⟨u₀, hu₀, hwu₀⟩ := hex_pos
  have hdiff : ∑ u ∈ V, w u * (e.1 ⬝ᵥ u - e.2) = 0 := by
    have hfull : ∑ u ∈ vertexSet P, w u * (e.1 ⬝ᵥ u - e.2) = 0 := by
      calc
        ∑ u ∈ vertexSet P, w u * (e.1 ⬝ᵥ u - e.2) =
            (∑ u ∈ vertexSet P, w u * (e.1 ⬝ᵥ u)) - (∑ u ∈ vertexSet P, w u) * e.2 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = e.1 ⬝ᵥ y - e.2 := by
          rw [hw₁, one_mul, hy_comb, dotProduct_sum]
          congr 1
          exact Finset.sum_congr rfl fun u _ ↦ by rw [dotProduct_smul, smul_eq_mul]
        _ = 0 := sub_eq_zero.mpr hye
    have hsplit := Finset.add_sum_erase (vertexSet P) (fun u ↦ w u * (e.1 ⬝ᵥ u - e.2)) hv
    rw [hwv, zero_mul, zero_add] at hsplit
    exact hsplit.trans hfull
  have hpos_sum : 0 < ∑ u ∈ V, w u * (e.1 ⬝ᵥ u - e.2) := Finset.sum_pos'
    (fun u hu ↦ mul_nonneg (hw₀ u (Finset.mem_of_mem_erase hu))
      (sub_pos.mpr (hue u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu))).le)
    ⟨u₀, hu₀, mul_pos hwu₀
      (sub_pos.mpr (hue u₀ (Finset.mem_of_mem_erase hu₀) (Finset.ne_of_mem_erase hu₀)))⟩
  linarith

/-- Order isomorphism between the upper interval `Set.Icc ⟨pt v, _⟩ ⊤` of faces of `P`
containing the vertex `v` and the face lattice `FaceLattice (slice e P)` of the vertex figure
(`journalR.tex` lines 792–862). -/
noncomputable def vertexFigureOrderIso {P : Polyhedron R n} (hP : IsBoundedPoly P)
    {v : Fin n → R} (hv : v ∈ vertexSet P) {e : LRel R n}
    (hve : e.1 ⬝ᵥ v < e.2) (hue : ∀ u ∈ vertexSet P, u ≠ v → e.2 < e.1 ⬝ᵥ u) :
    Set.Icc (⟨pt v, (in_vertex_setP P v).mp hv⟩ : FaceLattice P) ⊤ ≃o FaceLattice (slice e P) :=
  let toFun :
      Set.Icc (⟨pt v, (in_vertex_setP P v).mp hv⟩ : FaceLattice P) ⊤ →
        FaceLattice (slice e P) :=
    fun F ↦ ⟨slice e F.1.1, slice_mem_faceSet_slice e F.1.2⟩
  have hrel : ∀ F₁ F₂, toFun F₁ ≤ toFun F₂ ↔ F₁ ≤ F₂ := by
    intro F₁ F₂
    refine ⟨fun hle z hzF₁ ↦ ?_, fun hle ↦ slice_mono e hle⟩
    have hvF₁ : v ∈ F₁.1.1 := F₁.2.1 (mem_pt_iff.mpr rfl)
    have hvF₂ : v ∈ F₂.1.1 := F₂.2.1 (mem_pt_iff.mpr rfl)
    by_cases hzv : z = v
    · exact hzv ▸ hvF₂
    · have hF₁_bd : IsBoundedPoly F₁.1.1 := isBoundedPoly_of_mem_faceSet hP F₁.1.2
      have hv_F₁ : v ∈ vertexSet F₁.1.1 := (in_vertex_setP F₁.1.1 v).mpr
        (face_set_of_face F₁.1.2 ((in_vertex_setP P v).mp hv) F₁.2.1)
      have hue_F₁ : ∀ u ∈ vertexSet F₁.1.1, u ≠ v → e.2 < e.1 ⬝ᵥ u := fun u hu hne ↦
        hue u (vertexSet_subset_of_mem_faceSet F₁.1.2 hu) hne
      obtain ⟨t, ht_pos, hy_slice₁⟩ :=
        exists_ray_mem_slice_of_mem hF₁_bd hv_F₁ hve hue_F₁ hzF₁ hzv
      have hyF₂ : v + t • (z - v) ∈ F₂.1.1 := (slice_le e F₂.1.1) (hle hy_slice₁)
      have hzP : z ∈ P := (le_of_mem_faceSet F₁.1.2) hzF₁
      have hz_hull : z ∈ affineToPoly (hull F₂.1.1) := by
        rw [mem_affineToPoly_iff]
        have hy_hull : v + t • (z - v) ∈ hull F₂.1.1 :=
          mem_affineToPoly_iff.mp (le_affineToPoly_hull F₂.1.1 hyF₂)
        have hv_hull : v ∈ hull F₂.1.1 :=
          mem_affineToPoly_iff.mp (le_affineToPoly_hull F₂.1.1 hvF₂)
        have hz_eq : t⁻¹ • ((v + t • (z - v)) -ᵥ v) +ᵥ v = z := by
          simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
            inv_mul_cancel₀ ht_pos.ne', one_smul]
          abel
        rw [← hz_eq]
        exact (hull F₂.1.1).smul_vsub_vadd_mem t⁻¹ hy_hull hv_hull hv_hull
      rw [face_hullI F₂.1.2]
      exact ⟨hzP, hz_hull⟩
  have hinj : Function.Injective toFun := fun F₁ F₂ heq ↦
    le_antisymm ((hrel F₁ F₂).mp heq.le) ((hrel F₂ F₁).mp heq.ge)
  have hsurj : Function.Surjective toFun := by
    intro G
    by_cases hG_bot : G.1 = ⊥
    · refine ⟨⟨⟨pt v, (in_vertex_setP P v).mp hv⟩, le_rfl, le_top⟩, Subtype.ext ?_⟩
      rw [hG_bot, Polyhedron.eq_bot_iff, Set.eq_empty_iff_forall_notMem]
      intro x hx
      rw [SetLike.mem_coe, mem_slice_iff, mem_pt_iff] at hx
      exact hve.ne (hx.1 ▸ hx.2)
    · let base := reprBase P
      have hP_base : P = polyOfBase base := (polyOfBase_reprBase P).symm
      let P_pb : PolyBase base := ⟨polyOfBase base, hasBase_polyOfBase base⟩
      have hG_mem : G.1 ∈ faceSet (pbSlice e P_pb).1 := by
        simp [P_pb, ← hP_base]
      obtain ⟨G', hG'_eq, _⟩ := mem_faceSet_polyBase_iff.mp hG_mem
      obtain ⟨J, hJ_sub, hG'_J⟩ := hasBase_iff.mp G'.2 (hG'_eq ▸ hG_bot)
      have hG_J : G.1 = polyOfBaseEq (insert e base) J := hG'_eq.symm.trans hG'_J
      let I := J.erase e
      have hI_sub : I ⊆ base := fun d hd ↦ by
        obtain ⟨hne, hdJ⟩ := Finset.mem_erase.mp hd
        exact (Finset.mem_insert.mp (hJ_sub hdJ)).resolve_left hne
      let F₀ := polyOfBaseEq base I
      have hF₀_face : F₀ ∈ faceSet P := by
        have hF₀_pb : F₀ ∈ faceSet P_pb.1 :=
          mem_faceSet_polyBase_iff.mpr
            ⟨⟨F₀, hasBase_polyOfBaseEq hI_sub⟩, rfl, polyOfBaseEq_le_polyOfBase base I⟩
        simpa [P_pb, ← hP_base] using hF₀_pb
      have hslice_eq : slice e F₀ = G.1 := by
        ext x
        rw [mem_slice_iff, hG_J, mem_polyOfBaseEq_iff, mem_polyOfBaseEq_iff]
        constructor
        · rintro ⟨⟨hx_base, hx_I⟩, hx_e⟩
          refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
          · rcases Finset.mem_insert.mp hd with rfl | hd_base
            · exact hx_e.symm.le
            · exact hx_base d hd_base
          · by_cases hde : d = e
            · exact hde ▸ hx_e
            · exact hx_I d (Finset.mem_erase.mpr ⟨hde, hd⟩)
        · rintro ⟨hx_ins, hx_J⟩
          have hxe : e.1 ⬝ᵥ x = e.2 := by
            have hxG : x ∈ G.1 := by rw [hG_J, mem_polyOfBaseEq_iff]; exact ⟨hx_ins, hx_J⟩
            exact (mem_slice_iff.mp ((le_of_mem_faceSet G.2) hxG)).2
          exact ⟨⟨fun d hd ↦ hx_ins d (Finset.mem_insert_of_mem hd),
            fun d hd ↦ hx_J d (Finset.mem_erase.mp hd).2⟩, hxe⟩
      obtain ⟨y, hyG⟩ := Polyhedron.ne_bot_iff_nonempty.mp hG_bot
      have hy_slice : y ∈ slice e P := (le_of_mem_faceSet G.2) hyG
      have hy_conv : y ∈ conv (vertexSet P) := (conv_vertex_set hP) ▸ (slice_le e P hy_slice)
      obtain ⟨w, hw₀, hw₁, hy_comb⟩ := (in_convP (vertexSet P) y).mp hy_conv
      have hwv_pos : 0 < w v :=
        pos_weight_vertex_of_mem_slice hv hue hw₀ hw₁ hy_comb (mem_slice_iff.mp hy_slice).2
      have hv_F₀ : v ∈ F₀ := by
        rw [mem_polyOfBaseEq_iff]
        refine ⟨mem_polyOfBase_iff.mp (hP_base ▸ mem_of_mem_vertexSet hv), fun d hdI ↦ ?_⟩
        have hyF₀ : y ∈ F₀ := slice_le e F₀ (hslice_eq ▸ hyG)
        have hyd : d.1 ⬝ᵥ y = d.2 := (mem_polyOfBaseEq_iff.mp hyF₀).2 d hdI
        have hsum0 : ∑ u ∈ vertexSet P, w u * (d.1 ⬝ᵥ u - d.2) = 0 := by
          calc
            ∑ u ∈ vertexSet P, w u * (d.1 ⬝ᵥ u - d.2) =
                (∑ u ∈ vertexSet P, w u * (d.1 ⬝ᵥ u)) - (∑ u ∈ vertexSet P, w u) * d.2 := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            _ = d.1 ⬝ᵥ y - d.2 := by
              rw [hw₁, one_mul, hy_comb, dotProduct_sum]
              congr 1
              exact Finset.sum_congr rfl fun u _ ↦ by rw [dotProduct_smul, smul_eq_mul]
            _ = 0 := sub_eq_zero.mpr hyd
        have hnonneg : ∀ u ∈ vertexSet P, 0 ≤ w u * (d.1 ⬝ᵥ u - d.2) := fun u hu ↦
          mul_nonneg (hw₀ u hu) (sub_nonneg.mpr
            (mem_polyOfBase_iff.mp (hP_base ▸ mem_of_mem_vertexSet hu) d (hI_sub hdI)))
        have hv0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 v hv
        exact sub_eq_zero.mp ((mul_eq_zero.mp hv0).resolve_left hwv_pos.ne')
      have hle_F₀ : (⟨pt v, (in_vertex_setP P v).mp hv⟩ : FaceLattice P) ≤ ⟨F₀, hF₀_face⟩ :=
        fun z hz ↦ (mem_pt_iff.mp hz).symm ▸ hv_F₀
      exact ⟨⟨⟨F₀, hF₀_face⟩, hle_F₀, le_top⟩, Subtype.ext hslice_eq⟩
  { toEquiv := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
    map_rel_iff' := fun {F₁ F₂} ↦ hrel F₁ F₂ }

/-- Underlying polyhedron value of `vertexFigureOrderIso`. -/
@[simp]
theorem vertexFigureOrderIso_apply_val {P : Polyhedron R n} (hP : IsBoundedPoly P)
    {v : Fin n → R} (hv : v ∈ vertexSet P) {e : LRel R n}
    (hve : e.1 ⬝ᵥ v < e.2) (hue : ∀ u ∈ vertexSet P, u ≠ v → e.2 < e.1 ⬝ᵥ u)
    (F : Set.Icc (⟨pt v, (in_vertex_setP P v).mp hv⟩ : FaceLattice P) ⊤) :
    ((vertexFigureOrderIso hP hv hve hue F : FaceLattice (slice e P)) : Polyhedron R n) =
      slice e F.1.1 := by rfl

/-- Slicing the preimage under `vertexFigureOrderIso.symm` recovers the target face. -/
@[simp]
theorem slice_vertexFigureOrderIso_symm {P : Polyhedron R n} (hP : IsBoundedPoly P)
    {v : Fin n → R} (hv : v ∈ vertexSet P) {e : LRel R n}
    (hve : e.1 ⬝ᵥ v < e.2) (hue : ∀ u ∈ vertexSet P, u ≠ v → e.2 < e.1 ⬝ᵥ u)
    (G : FaceLattice (slice e P)) :
    slice e ((vertexFigureOrderIso hP hv hve hue).symm G).1.1 = G.1 := by
  have h := (vertexFigureOrderIso hP hv hve hue).apply_symm_apply G
  exact (vertexFigureOrderIso_apply_val hP hv hve hue _).symm.trans (congrArg Subtype.val h)

/-- Dimension drop by `1` under vertex-figure slicing (`journalR.tex` line 793). -/
theorem pdim_slice_vertexFigure {P : Polyhedron R n} (hP : IsBoundedPoly P)
    {v : Fin n → R} (hv : v ∈ vertexSet P) {e : LRel R n}
    (hve : e.1 ⬝ᵥ v < e.2) (hue : ∀ u ∈ vertexSet P, u ≠ v → e.2 < e.1 ⬝ᵥ u) :
    pdim P = pdim (slice e P) + 1 := by
  by_cases hbot : slice e P = ⊥
  · have hP_pt : P = pt v := by
      apply SetLike.coe_injective
      rw [coe_pt, Set.eq_singleton_iff_unique_mem]
      refine ⟨mem_of_mem_vertexSet hv, fun z hz ↦ ?_⟩
      by_contra hzv
      obtain ⟨t, _, hy⟩ := exists_ray_mem_slice_of_mem hP hv hve hue hz hzv
      rw [hbot] at hy
      exact notMem_bot_polyhedron _ hy
    rw [hbot, hP_pt, pdim_bot, dim_pt]
  · obtain ⟨y₀, hy₀⟩ := Polyhedron.ne_bot_iff_nonempty.mp hbot
    have hP_ne : P ≠ ⊥ := Polyhedron.ne_bot_iff_nonempty.mpr ⟨v, mem_of_mem_vertexSet hv⟩
    let d₀ : Fin n → R := v - y₀
    let W := (hull (slice e P)).direction
    let U := (hull P).direction
    have hd₀U : d₀ ∈ U := by
      simpa [d₀, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (mem_affineToPoly_iff.mp (le_affineToPoly_hull P (mem_of_mem_vertexSet hv)))
        (mem_affineToPoly_iff.mp (le_affineToPoly_hull P (slice_le e P hy₀)))
    have hWU : W ≤ U := AffineSubspace.direction_le (hull_mono (slice_le e P))
    let f : (Fin n → R) →ₗ[R] R :=
      { toFun := fun x ↦ e.1 ⬝ᵥ x
        map_add' := dotProduct_add e.1
        map_smul' := fun c x ↦ by simp [dotProduct_smul] }
    have hd₀_not_W : d₀ ∉ W := by
      have hle_ker : slice e P ≤ affineToPoly (AffineSubspace.mk' y₀ (LinearMap.ker f)) := by
        intro x hx
        rw [mem_affineToPoly_iff, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub]
        change e.1 ⬝ᵥ (x - y₀) = 0
        rw [dotProduct_sub, (mem_slice_iff.mp hx).2, (mem_slice_iff.mp hy₀).2, sub_self]
      have hW_ker : W ≤ LinearMap.ker f := by
        simpa [W] using AffineSubspace.direction_le ((hullP (slice e P) _).mp hle_ker)
      intro hd₀W
      have hf0 : e.1 ⬝ᵥ (v - y₀) = 0 := hW_ker hd₀W
      rw [dotProduct_sub, (mem_slice_iff.mp hy₀).2, sub_eq_zero] at hf0
      exact hve.ne hf0
    have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ hd₀_not_W (h0 ▸ W.zero_mem)
    have hU_eq : U = W ⊔ Submodule.span R {d₀} := by
      refine le_antisymm ?_
        (sup_le hWU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd₀U)))
      let V : AffineSubspace R (Fin n → R) := AffineSubspace.mk' y₀ (W ⊔ Submodule.span R {d₀})
      have hPV : P ≤ affineToPoly V := by
        intro z hz
        rw [mem_affineToPoly_iff, AffineSubspace.mem_mk', vsub_eq_sub]
        by_cases hzv : z = v
        · rw [hzv]
          exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton d₀))
        · obtain ⟨t, ht_pos, hy_slice⟩ := exists_ray_mem_slice_of_mem hP hv hve hue hz hzv
          have hyW : (v + t • (z - v)) - y₀ ∈ W := by
            simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
              (mem_affineToPoly_iff.mp (le_affineToPoly_hull (slice e P) hy_slice))
              (mem_affineToPoly_iff.mp (le_affineToPoly_hull (slice e P) hy₀))
          have hdecomp : z - y₀ = t⁻¹ • ((v + t • (z - v)) - y₀) + (1 - t⁻¹) • d₀ := by
            dsimp only [d₀]
            simp only [smul_add, smul_sub, sub_smul, one_smul, smul_smul,
              inv_mul_cancel₀ ht_pos.ne']
            abel
          rw [hdecomp]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (W.smul_mem t⁻¹ hyW))
            (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      simpa [U, V] using AffineSubspace.direction_le ((hullP P V).mp hPV)
    have hdisj : W ⊓ Submodule.span R {d₀} = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hxW, hxd⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxd
      by_cases hc : c = 0
      · simp [hc]
      · exact False.elim (hd₀_not_W (by simpa [smul_smul, hc] using W.smul_mem c⁻¹ hxW))
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span R {d₀})
    rw [← hU_eq, hdisj, finrank_bot, add_zero, finrank_span_singleton hd₀_ne] at hfin
    rw [pdim_def, pdim_def, adim_of_ne_bot (hull_eq_bot_iff.not.mpr hP_ne),
      adim_of_ne_bot (hull_eq_bot_iff.not.mpr hbot), hfin]

end VertexFigure

/-! ### Section 4.3: Closedness Under Intervals and the Diamond Property -/

section IntervalClosedness

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

private lemma closed_by_interval_r_aux :
    ∀ k : ℕ, ∀ (P : CompactPoly R n) (Q : FaceLattice P.1), pdim Q.1 = k →
      ∃ (P' : CompactPoly R n) (_ : Set.Icc Q ⊤ ≃o FaceLattice P'.1),
        pdim P.1 = pdim P'.1 + k
  | 0, P, Q, hk => by
    have hQbot : Q = ⊥ := Subtype.ext (pdim_eq_zero_iff.mp hk)
    subst hQbot
    refine ⟨P,
      { toFun := fun F ↦ F.1
        invFun := fun F ↦ ⟨F, bot_le, le_top⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }, by simp⟩
  | m + 1, P, Q, hk => by
    have hQ_ne : Q.1 ≠ ⊥ := pdim_pos_iff.mp (by omega)
    have hQ_bd : IsBoundedPoly Q.1 := isBoundedPoly_of_mem_faceSet P.2 Q.2
    obtain ⟨v, hvQ⟩ := vertexSet_nonempty_of_isBounded hQ_bd hQ_ne
    have hvP : v ∈ vertexSet P.1 := vertexSet_subset_of_mem_faceSet Q.2 hvQ
    let V₀ : FaceLattice P.1 := ⟨pt v, (in_vertex_setP P.1 v).mp hvP⟩
    have hV₀Q : V₀ ≤ Q := fun z hz ↦ (mem_pt_iff.mp hz).symm ▸ mem_of_mem_vertexSet hvQ
    obtain ⟨e, hve, hue⟩ := exists_vertexFigure_hyperplane P.2 hvP
    let P₁ : CompactPoly R n := ⟨slice e P.1, P.2.slice e⟩
    have hdimP₁ : pdim P.1 = pdim P₁.1 + 1 := pdim_slice_vertexFigure P.2 hvP hve hue
    have hdimQ₁ : pdim (slice e Q.1) = m := by
      have h := pdim_slice_vertexFigure hQ_bd hvQ hve
        (fun u hu hne ↦ hue u (vertexSet_subset_of_mem_faceSet Q.2 hu) hne)
      omega
    let f₁ := vertexFigureOrderIso P.2 hvP hve hue
    let Q₁ : FaceLattice P₁.1 := f₁ ⟨Q, hV₀Q, le_top⟩
    have hQ₁_dim : pdim Q₁.1 = m := hdimQ₁
    obtain ⟨P', f₂, hdimP'⟩ := closed_by_interval_r_aux m P₁ Q₁ hQ₁_dim
    let g : Set.Icc Q ⊤ ≃o Set.Icc Q₁ ⊤ :=
      { toFun := fun F ↦ ⟨f₁ ⟨F.1, hV₀Q.trans F.2.1, le_top⟩,
          f₁.monotone (Subtype.mk_le_mk.mpr F.2.1), le_top⟩
        invFun := fun G ↦ ⟨(f₁.symm G.1).1, by
          have hle := f₁.symm.monotone G.2.1
          rw [f₁.symm_apply_apply] at hle
          exact hle, le_top⟩
        left_inv := fun F ↦ Subtype.ext (by
          dsimp only
          exact congrArg Subtype.val (f₁.symm_apply_apply ⟨F.1, hV₀Q.trans F.2.1, le_top⟩))
        right_inv := fun G ↦ Subtype.ext (f₁.apply_symm_apply G.1)
        map_rel_iff' := fun {F₁ F₂} ↦ f₁.map_rel_iff }
    refine ⟨P', g.trans f₂, by omega⟩

/-- **Closedness under upper intervals** (`closed_by_interval_r`, `journalR.tex` line 787): for
every face `Q` of a polytope `P`, the interval `Set.Icc Q ⊤` in `FaceLattice P.1` is
order-isomorphic to `FaceLattice P'.1` for a polytope `P'` satisfying
`pdim P.1 = pdim P'.1 + pdim Q.1`. -/
theorem closed_by_interval_r (P : CompactPoly R n) (Q : FaceLattice P.1) :
    ∃ (P' : CompactPoly R n) (_ : Set.Icc Q ⊤ ≃o FaceLattice P'.1),
      pdim P.1 = pdim P'.1 + pdim Q.1 :=
  closed_by_interval_r_aux (pdim Q.1) P Q rfl

/-- **Closedness under taking interval sublattices** (`closed_by_interval`, `journalR.tex` line
770): for any faces `Q ≤ Q'` of a polytope `P`, the interval `Set.Icc Q Q'` in `FaceLattice P.1`
is order-isomorphic to `FaceLattice P'.1` for a polytope `P'` satisfying
`pdim Q'.1 = pdim P'.1 + pdim Q.1`. -/
theorem closed_by_interval (P : CompactPoly R n) {Q Q' : FaceLattice P.1} (hQQ' : Q ≤ Q') :
    ∃ (P' : CompactPoly R n) (_ : Set.Icc Q Q' ≃o FaceLattice P'.1),
      pdim Q'.1 = pdim P'.1 + pdim Q.1 := by
  let Q_sub : FaceLattice Q'.1 := ⟨Q.1, face_set_of_face Q'.2 Q.2 hQQ'⟩
  let Q'_compact : CompactPoly R n := ⟨Q'.1, isBoundedPoly_of_mem_faceSet P.2 Q'.2⟩
  obtain ⟨P', f', hdim⟩ := closed_by_interval_r Q'_compact Q_sub
  let g : Set.Icc Q Q' ≃o Set.Icc Q_sub (⊤ : FaceLattice Q'.1) :=
    { toFun := fun F ↦ ⟨⟨F.1.1, face_set_of_face Q'.2 F.1.2 F.2.2⟩, F.2.1, F.2.2⟩
      invFun := fun G ↦ ⟨⟨G.1.1, faceSet_trans Q'.2 G.1.2⟩, G.2.1, G.2.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  exact ⟨P', g.trans f', hdim⟩

/-- A non-degenerate segment `segm x y` (`x ≠ y`) has exactly `4` distinct faces:
`⊥`, `pt x`, `pt y`, and `segm x y`. -/
theorem card_faceSet_segm {x y : Fin n → R} (hxy : x ≠ y) :
    (faceSet (segm x y)).card = 4 := by
  rw [face_set_segm]
  have h1 : (⊥ : Polyhedron R n) ∉ ({pt x, pt y, segm x y} : Finset (Polyhedron R n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(pt_ne_bot x).symm, (pt_ne_bot y).symm, fun h ↦ ?_⟩
    exact notMem_bot_polyhedron x (h ▸ left_mem_segm x y)
  have h2 : pt x ∉ ({pt y, segm x y} : Finset (Polyhedron R n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ hxy (mem_pt_iff.mp (h ▸ mem_pt_iff.mpr rfl)), fun h ↦ ?_⟩
    exact hxy (mem_pt_iff.mp (h ▸ right_mem_segm x y)).symm
  have h3 : pt y ∉ ({segm x y} : Finset (Polyhedron R n)) := by
    simp only [Finset.mem_singleton]
    intro h
    exact hxy (mem_pt_iff.mp (h ▸ left_mem_segm x y))
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- Cardinality of `FaceLattice (segm x y)` for `x ≠ y` is `4`. -/
theorem card_faceLattice_segm {x y : Fin n → R} (hxy : x ≠ y) :
    Fintype.card (FaceLattice (segm x y)) = 4 := by
  rw [Fintype.card_of_subtype (faceSet (segm x y)) fun _ ↦ Iff.rfl]
  exact card_faceSet_segm hxy

/-- Any height-`2` interval `Set.Icc Q Q'` in a polytope's face lattice has cardinality `4`. -/
theorem diamond_card (P : CompactPoly R n) {Q Q' : FaceLattice P.1} (hQQ' : Q ≤ Q')
    (hd : pdim Q'.1 = pdim Q.1 + 2) : Fintype.card (Set.Icc Q Q') = 4 := by
  obtain ⟨P', f, hdim⟩ := closed_by_interval P hQQ'
  have hdimP' : pdim P'.1 = 2 := by omega
  obtain ⟨x, y, hP', hxy⟩ := dim2P P'.2 hdimP'
  rw [Fintype.card_congr f.toEquiv, Fintype.card_of_subtype (faceSet P'.1) fun _ ↦ Iff.rfl, hP']
  exact card_faceSet_segm hxy

/-- **Diamond property** (`Lemma diamond`, `journalR.tex` line 779): every interval of height `2`
in the face lattice of a polytope contains precisely two distinct intermediate faces. -/
theorem diamond (P : CompactPoly R n) {Q Q' : FaceLattice P.1} (hQQ' : Q ≤ Q')
    (hd : pdim Q'.1 = pdim Q.1 + 2) :
    ∃ F₁ F₂ : FaceLattice P.1, F₁ ≠ F₂ ∧
      (∀ F : FaceLattice P.1, (Q < F ∧ F < Q') ↔ F = F₁ ∨ F = F₂) := by
  obtain ⟨P', f, hdim⟩ := closed_by_interval P hQQ'
  have hdimP' : pdim P'.1 = 2 := by omega
  obtain ⟨x, y, hP', hxy⟩ := dim2P P'.2 hdimP'
  have hfaces : faceSet P'.1 = {⊥, pt x, pt y, segm x y} := hP' ▸ face_set_segm x y
  have hx_mem : pt x ∈ faceSet P'.1 := by rw [hfaces]; simp
  have hy_mem : pt y ∈ faceSet P'.1 := by rw [hfaces]; simp
  let X : FaceLattice P'.1 := ⟨pt x, hx_mem⟩
  let Y : FaceLattice P'.1 := ⟨pt y, hy_mem⟩
  have hf_bot : f ⟨Q, le_rfl, hQQ'⟩ = ⊥ :=
    le_bot_iff.mp ((f.monotone (f.symm ⊥).2.1).trans_eq (f.apply_symm_apply ⊥))
  have hf_top : f ⟨Q', hQQ', le_rfl⟩ = ⊤ :=
    top_le_iff.mp ((f.apply_symm_apply ⊤).symm.trans_le (f.monotone (f.symm ⊤).2.2))
  have hbetween : ∀ Z : FaceLattice P'.1,
      (Z = X ∨ Z = Y) → Q < (f.symm Z).1 ∧ (f.symm Z).1 < Q' := by
    intro Z hZ
    refine ⟨lt_of_le_of_ne (f.symm Z).2.1 fun heq ↦ ?_,
      lt_of_le_of_ne (f.symm Z).2.2 fun heq ↦ ?_⟩
    · have hsub : f.symm Z = ⟨Q, le_rfl, hQQ'⟩ := Subtype.ext heq.symm
      have hZbot : Z = ⊥ := by
        calc
          Z = f (f.symm Z) := (f.apply_symm_apply Z).symm
          _ = f ⟨Q, le_rfl, hQQ'⟩ := by rw [hsub]
          _ = ⊥ := hf_bot
      rcases hZ with rfl | rfl
      · exact pt_ne_bot x (congrArg Subtype.val hZbot)
      · exact pt_ne_bot y (congrArg Subtype.val hZbot)
    · have hsub : f.symm Z = ⟨Q', hQQ', le_rfl⟩ := Subtype.ext heq
      have hZtop : Z = ⊤ := by
        calc
          Z = f (f.symm Z) := (f.apply_symm_apply Z).symm
          _ = f ⟨Q', hQQ', le_rfl⟩ := by rw [hsub]
          _ = ⊤ := hf_top
      rcases hZ with rfl | rfl
      · have hpt : pt x = segm x y := (congrArg Subtype.val hZtop).trans hP'
        exact hxy (mem_pt_iff.mp (hpt ▸ right_mem_segm x y)).symm
      · have hpt : pt y = segm x y := (congrArg Subtype.val hZtop).trans hP'
        exact hxy (mem_pt_iff.mp (hpt ▸ left_mem_segm x y))
  refine ⟨(f.symm X).1, (f.symm Y).1, fun heq ↦ ?_, fun F ↦ ⟨fun ⟨hQF, hFQ'⟩ ↦ ?_, ?_⟩⟩
  · have hXY : X = Y := f.symm.injective (Subtype.ext heq)
    have hpt : pt x = pt y := congrArg Subtype.val hXY
    exact hxy (mem_pt_iff.mp (hpt ▸ mem_pt_iff.mpr rfl))
  · let G : Set.Icc Q Q' := ⟨F, hQF.le, hFQ'.le⟩
    have hbot_lt : (⊥ : FaceLattice P'.1) < f G := by
      rw [← hf_bot]
      exact f.strictMono (Subtype.mk_lt_mk.mpr hQF)
    have hlt_top : f G < ⊤ := by
      rw [← hf_top]
      exact f.strictMono (Subtype.mk_lt_mk.mpr hFQ')
    have hmem : (f G).1 ∈ ({⊥, pt x, pt y, segm x y} : Finset (Polyhedron R n)) := by
      rw [← hfaces]
      exact (f G).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hGbot | hGx | hGy | hGtop
    · exact False.elim (hbot_lt.ne' (Subtype.ext hGbot))
    · left
      have hfGX : f G = X := Subtype.ext hGx
      exact congrArg Subtype.val ((congrArg f.symm hfGX).symm.trans (f.symm_apply_apply G)).symm
    · right
      have hfGY : f G = Y := Subtype.ext hGy
      exact congrArg Subtype.val ((congrArg f.symm hfGY).symm.trans (f.symm_apply_apply G)).symm
    · exact False.elim (hlt_top.ne (Subtype.ext (hGtop.trans hP'.symm)))
  · rintro (rfl | rfl)
    · exact hbetween X (Or.inl rfl)
    · exact hbetween Y (Or.inr rfl)

end IntervalClosedness

end Papers.arxiv_2104_15021
