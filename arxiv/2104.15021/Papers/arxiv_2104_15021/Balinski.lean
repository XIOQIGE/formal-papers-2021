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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2104_15021.Dimension
public import Papers.arxiv_2104_15021.Vertices
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Data.List.Chain
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Vertex Graph Connectivity, Balinski's Theorem, and Hypercube Instantiation

This module formalizes Section 5 of Allamigeon, Katz, and Strub, *Formalizing the Face Lattice of
Polyhedra* (`arXiv:2104.15021`, `journalR.tex` lines 864–1019), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_15021.adj`, `vertexGraph`: vertex adjacency relation and canonical
  `SimpleGraph (vertexSet P)` on the finite vertex set of a polyhedron
- `Papers.arxiv_2104_15021.improve`, `adj_argmin`, `improve_path`: abstract simplex pivoting
  step, local optimality at vertices (`adj_argmin`), and strictly improving vertex paths to
  `argmin P c`
- `Papers.arxiv_2104_15021.connected_graph`, `connected_vertexGraph`: connectedness of the
  vertex-edge graph of any nonempty bounded polyhedron
- `Papers.arxiv_2104_15021.subset_hp`, `balinski_of_card_lt`, `balinski`,
  `isVertexConnected_vertexGraph`: proper hyperplanes through `≤ n` points, Balinski's theorem
  for `(n - 1)`-vertex cuts (`balinski`), and `SimpleGraph.IsVertexConnected` in `TauCeti`
- `Papers.arxiv_2104_15021.unitCube`, `isBoundedPoly_unitCube`, `pdim_unitCube`,
  `isVertexConnected_unitCube`: `n`-dimensional unit hypercube `[0, 1]^n` jointly satisfying all
  hypotheses of Balinski's theorem for every `n : ℕ`

## Source correspondence

- `journalR.tex` lines 872–882, 1009 (`Definition adj`, `adj_vtxl`, `adj_vtxr`, `sub_adj`)
- `journalR.tex` lines 883–912 (`Definition improve`, `adj_argmin`, `improve_path`,
  `Theorem connected_graph`)
- `journalR.tex` lines 913–1019 (`Theorem balinski`, `Lemma subset_hp`)

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_15021

open Matrix

/-! ### Section 5.1: Vertex Adjacency and Canonical `SimpleGraph (vertexSet P)` -/

section Adjacency

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Two points `v, w : Fin n → R` are adjacent (`adj P v w`) in a polyhedron `P` when they are
distinct and the closed line segment `segm v w` is a face of `P`. -/
def adj (P : Polyhedron R n) (v w : Fin n → R) : Prop :=
  v ≠ w ∧ segm v w ∈ faceSet P

/-- Defining formula for `adj`. -/
theorem adj_def (P : Polyhedron R n) (v w : Fin n → R) :
    adj P v w = (v ≠ w ∧ segm v w ∈ faceSet P) := by rfl

/-- Characterization of vertex adjacency `adj P v w`. -/
@[simp, grind =]
theorem adj_iff {P : Polyhedron R n} {v w : Fin n → R} :
    adj P v w ↔ v ≠ w ∧ segm v w ∈ faceSet P := by rfl

/-- Vertex adjacency is symmetric (`segm_comm`). -/
theorem adj_symm {P : Polyhedron R n} {v w : Fin n → R} (h : adj P v w) : adj P w v :=
  ⟨h.1.symm, segm_comm v w ▸ h.2⟩

/-- Vertex adjacency is irreflexive. -/
theorem adj_loopless (P : Polyhedron R n) (v : Fin n → R) : ¬ adj P v v :=
  fun (h : adj P v v) ↦ h.1 rfl

/-- Left endpoint of an adjacent pair is a vertex (`Lemma adj_vtxl`). -/
theorem adj_vtxl {P : Polyhedron R n} {v w : Fin n → R} (h : adj P v w) : v ∈ vertexSet P := by
  have hpt : pt v ∈ faceSet (segm v w) := by
    rw [face_set_segm]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  exact (in_vertex_setP P v).mpr (faceSet_trans h.2 hpt)

/-- Right endpoint of an adjacent pair is a vertex (`Lemma adj_vtxr`). -/
theorem adj_vtxr {P : Polyhedron R n} {v w : Fin n → R} (h : adj P v w) : w ∈ vertexSet P :=
  adj_vtxl (adj_symm h)

/-- Adjacency in any face `F ∈ faceSet P` lifts to adjacency in `P` (`Lemma sub_adj`). -/
theorem sub_adj {P F : Polyhedron R n} (hF : F ∈ faceSet P) {v w : Fin n → R}
    (h : adj F v w) : adj P v w :=
  ⟨h.1, faceSet_trans hF h.2⟩

/-- Adjacency in `P` between two points of a face `F ∈ faceSet P` restricts to adjacency in
`F`. -/
theorem adj_of_mem_faceSet {P F : Polyhedron R n} (hF : F ∈ faceSet P) {v w : Fin n → R}
    (hv : v ∈ F) (hw : w ∈ F) (h : adj P v w) : adj F v w :=
  ⟨h.1, face_set_of_face hF h.2 (segm_le_iff.mpr ⟨hv, hw⟩)⟩

/-- Canonical Mathlib `SimpleGraph` on the finite vertex set `vertexSet P` of `P`. -/
def vertexGraph (P : Polyhedron R n) : SimpleGraph (vertexSet P) where
  Adj u w := adj P u.1 w.1
  symm := ⟨fun _ _ h ↦ adj_symm h⟩
  loopless := ⟨fun u h ↦ adj_loopless P u.1 h⟩

/-- Adjacency in `vertexGraph P` agrees with `adj P` on underlying coordinates. -/
@[simp]
theorem vertexGraph_adj {P : Polyhedron R n} {u w : vertexSet P} :
    (vertexGraph P).Adj u w ↔ adj P u.1 w.1 := by rfl

end Adjacency

/-! ### Section 5.2: Abstract Simplex Pivot, `adj_argmin`, and Graph Connectedness -/

section Connectedness

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Improving simplex pivot step (`improve P c v w`): `w` is adjacent to `v` and strictly lowers
the objective `c ⬝ᵥ ·`. -/
def improve (P : Polyhedron R n) (c : Fin n → R) (v w : Fin n → R) : Prop :=
  adj P v w ∧ c ⬝ᵥ w < c ⬝ᵥ v

/-- Defining formula for `improve`. -/
theorem improve_def (P : Polyhedron R n) (c v w : Fin n → R) :
    improve P c v w = (adj P v w ∧ c ⬝ᵥ w < c ⬝ᵥ v) := by rfl

/-- Characterization of an improving simplex pivot step `improve P c v w`. -/
@[simp, grind =]
theorem improve_iff {P : Polyhedron R n} {c v w : Fin n → R} :
    improve P c v w ↔ adj P v w ∧ c ⬝ᵥ w < c ⬝ᵥ v := by rfl

private lemma exists_strict_sep_vertex {P : Polyhedron R n} {v z : Fin n → R}
    (hv : v ∈ vertexSet P) (hz : z ∈ vertexSet P) (hzv : z ≠ v) :
    ∃ e : LRel R n, e.1 ⬝ᵥ v < e.2 ∧ ∀ u ∈ vertexSet P, u ≠ v → e.2 < e.1 ⬝ᵥ u := by
  classical
  obtain ⟨d, hd⟩ := face_argmin ((in_vertex_setP P v).mp hv) (pt_ne_bot v)
  have hdv : v ∈ argmin P d := hd ▸ mem_pt_iff.mpr rfl
  have hlt : ∀ u ∈ (vertexSet P).erase v, d ⬝ᵥ v < d ⬝ᵥ u := fun u hu ↦ by
    obtain ⟨huv, hu_vtx⟩ := Finset.mem_erase.mp hu
    refine lt_of_le_of_ne ((mem_argmin_iff.mp hdv).2 u (mem_of_mem_vertexSet hu_vtx)) fun heq ↦ ?_
    have hu_arg : u ∈ argmin P d := mem_argmin_iff.mpr ⟨mem_of_mem_vertexSet hu_vtx, fun y hy ↦
      heq.symm.le.trans ((mem_argmin_iff.mp hdv).2 y hy)⟩
    rw [← hd, mem_pt_iff] at hu_arg
    exact huv hu_arg
  let V' : Finset (Fin n → R) := (vertexSet P).erase v
  have hV' : V'.Nonempty := ⟨z, Finset.mem_erase.mpr ⟨hzv, hz⟩⟩
  let β₀ : R := V'.inf' hV' fun u ↦ d ⬝ᵥ u
  have hv_lt_β : d ⬝ᵥ v < β₀ := (Finset.lt_inf'_iff hV').mpr hlt
  refine ⟨(d, (d ⬝ᵥ v + β₀) / 2), by linarith, fun u hu huv ↦ ?_⟩
  have hβ_le : β₀ ≤ d ⬝ᵥ u := Finset.inf'_le _ (Finset.mem_erase.mpr ⟨huv, hu⟩)
  linarith

private lemma vertexSet_slice_of_vertex {P : Polyhedron R n} (hP : IsBoundedPoly P)
    {v : Fin n → R} (hv : v ∈ vertexSet P) {e : LRel R n} (hev : e.1 ⬝ᵥ v < e.2)
    (he_other : ∀ u ∈ vertexSet P, u ≠ v → e.2 < e.1 ⬝ᵥ u)
    {y : Fin n → R} (hy : y ∈ vertexSet (P ⊓ hp e)) :
    ∃ w : Fin n → R, adj P v w ∧ y ∈ segm v w := by
  classical
  obtain ⟨hyP, hye_hp⟩ := mem_inf_polyhedron.mp (mem_of_mem_vertexSet hy)
  have hye : e.1 ⬝ᵥ y = e.2 := (in_hp e y).mp hye_hp
  have hyv : y ≠ v := fun h ↦ hev.ne (h ▸ hye)
  let base := reprBase P
  have hbase : polyOfBase base = P := polyOfBase_reprBase P
  let base' := insert e base
  have hP'_eq : P ⊓ hp e = polyOfBaseEq base' {e} := by
    ext x
    rw [mem_inf_polyhedron, in_hp, mem_polyOfBaseEq_iff, ← hbase, mem_polyOfBase_iff]
    refine ⟨fun ⟨hx, hxe⟩ ↦ ⟨fun d hd ↦ ?_, fun d hd ↦ (Finset.mem_singleton.mp hd) ▸ hxe⟩,
      fun ⟨hx, hxe⟩ ↦ ⟨fun d hd ↦ hx d (Finset.mem_insert_of_mem hd),
        hxe e (Finset.mem_singleton_self e)⟩⟩
    rcases Finset.mem_insert.mp hd with rfl | hd_base
    · exact hxe.symm.le
    · exact hx d hd_base
  let P'pb : PolyBase base' := ⟨P ⊓ hp e, hP'_eq ▸
    hasBase_polyOfBaseEq (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self e base))⟩
  obtain ⟨Q, hQ_eq, _⟩ := mem_faceSet_polyBase_iff.mp ((in_vertex_setP P'pb.1 y).mp hy)
  obtain ⟨J, hJ_sub, hQJ⟩ := hasBase_iff.mp Q.2 (hQ_eq ▸ pt_ne_bot y)
  have hpt_eq : pt y = polyOfBaseEq base' J := hQ_eq.symm.trans hQJ
  let I := J.erase e
  have hI_sub : I ⊆ base := fun d hd ↦ by
    obtain ⟨hne, hdJ⟩ := Finset.mem_erase.mp hd
    exact (Finset.mem_insert.mp (hJ_sub hdJ)).resolve_left hne
  let F₀ := polyOfBaseEq base I
  have hF₀_face : F₀ ∈ faceSet P := by
    rw [← hbase]
    exact (mem_faceSet_polyBase_iff (P := ⟨polyOfBase base, hasBase_polyOfBase base⟩)).mpr
      ⟨⟨F₀, hasBase_polyOfBaseEq hI_sub⟩, rfl, polyOfBaseEq_le_polyOfBase base I⟩
  have hF₀_slice : F₀ ⊓ hp e = pt y := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨hxF₀, hx_hp⟩ := mem_inf_polyhedron.mp hx
      obtain ⟨hx_base, hxI⟩ := mem_polyOfBaseEq_iff.mp hxF₀
      have hxe := (in_hp e x).mp hx_hp
      rw [hpt_eq, mem_polyOfBaseEq_iff]
      refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
      · rcases Finset.mem_insert.mp hd with rfl | hd_base
        · exact hxe.symm.le
        · exact hx_base d hd_base
      · by_cases hde : d = e
        · exact hde ▸ hxe
        · exact hxI d (Finset.mem_erase.mpr ⟨hde, hd⟩)
    · rw [mem_pt_iff.mp hx]
      have hyJ := mem_polyOfBaseEq_iff.mp (hpt_eq ▸ mem_pt_iff.mpr rfl)
      exact mem_inf_polyhedron.mpr ⟨mem_polyOfBaseEq_iff.mpr ⟨fun d hd ↦
        hyJ.1 d (Finset.mem_insert_of_mem hd), fun d hd ↦
          hyJ.2 d (Finset.mem_erase.mp hd).2⟩, hye_hp⟩
  have hyF₀ : y ∈ F₀ := (mem_inf_polyhedron.mp (hF₀_slice ▸ mem_pt_iff.mpr rfl)).1
  obtain ⟨μ, hμ₀, hμ₁, hy_sum⟩ := (in_convP (vertexSet P) y).mp (conv_vertex_set hP ▸ hyP)
  have hμ_dot : ∀ a : Fin n → R, a ⬝ᵥ y = ∑ u ∈ vertexSet P, μ u * (a ⬝ᵥ u) := fun a ↦ by
    rw [hy_sum, dotProduct_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [dotProduct_smul, smul_eq_mul]
  have hμv_pos : 0 < μ v := by
    refine lt_of_le_of_ne (hμ₀ v hv) fun h0 ↦ ?_
    have hsum0 : ∑ u ∈ (vertexSet P).erase v, μ u * (e.1 ⬝ᵥ u - e.2) = 0 := by
      have htot : ∑ u ∈ vertexSet P, μ u * (e.1 ⬝ᵥ u - e.2) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ₁, one_mul,
          ← hμ_dot e.1, hye, sub_self]
      have hsplit := Finset.add_sum_erase (vertexSet P) (fun u ↦ μ u * (e.1 ⬝ᵥ u - e.2)) hv
      rw [← h0, zero_mul, zero_add] at hsplit; linarith
    have hnonneg : ∀ u ∈ (vertexSet P).erase v, 0 ≤ μ u * (e.1 ⬝ᵥ u - e.2) := fun u hu ↦
      mul_nonneg (hμ₀ u (Finset.erase_subset v _ hu))
        (sub_nonneg.mpr (he_other u (Finset.erase_subset v _ hu) (Finset.mem_erase.mp hu).1).le)
    have hzero : ∀ u ∈ (vertexSet P).erase v, μ u = 0 := fun u hu ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 u hu)).resolve_right
        (sub_pos.mpr (he_other u (Finset.erase_subset v _ hu) (Finset.mem_erase.mp hu).1)).ne'
    have hsplit1 := Finset.add_sum_erase (vertexSet P) μ hv
    rw [← h0, zero_add, Finset.sum_eq_zero hzero] at hsplit1
    exact zero_ne_one (hsplit1.trans hμ₁)
  have hvF₀ : v ∈ F₀ := by
    rw [mem_polyOfBaseEq_iff]
    refine ⟨mem_polyOfBase_iff.mp (hbase.symm ▸ mem_of_mem_vertexSet hv), fun d hdI ↦ ?_⟩
    have hdy : d.1 ⬝ᵥ y = d.2 := (mem_polyOfBaseEq_iff.mp hyF₀).2 d hdI
    have htot : ∑ u ∈ vertexSet P, μ u * (d.1 ⬝ᵥ u - d.2) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ₁, one_mul,
        ← hμ_dot d.1, hdy, sub_self]
    have hnonneg : ∀ u ∈ vertexSet P, 0 ≤ μ u * (d.1 ⬝ᵥ u - d.2) := fun u hu ↦
      mul_nonneg (hμ₀ u hu) (sub_nonneg.mpr
        (mem_polyOfBase_iff.mp (hbase.symm ▸ mem_of_mem_vertexSet hu) d (hI_sub hdI)))
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htot v hv)).resolve_left hμv_pos.ne')
  have hF₀_bd : IsBoundedPoly F₀ := isBoundedPoly_of_mem_faceSet hP hF₀_face
  let L : AffineSubspace R (Fin n → R) := AffineSubspace.mk' v (Submodule.span R {y - v})
  have hsub_L : ∀ u ∈ vertexSet F₀, u ∈ L := by
    intro u hu
    rcases eq_or_ne u v with huv_eq | huv
    · rw [huv_eq]; exact AffineSubspace.self_mem_mk' v _
    · have heu : e.2 < e.1 ⬝ᵥ u := he_other u (vertexSet_subset_of_mem_faceSet hF₀_face hu) huv
      let t : R := (e.2 - e.1 ⬝ᵥ v) / (e.1 ⬝ᵥ u - e.1 ⬝ᵥ v)
      have hden : 0 < e.1 ⬝ᵥ u - e.1 ⬝ᵥ v := sub_pos.mpr (hev.trans heu)
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hev) hden
      have ht_lt : t < 1 := (div_lt_one hden).mpr (by linarith)
      let y' : Fin n → R := (1 - t) • v + t • u
      have hy'F₀ : y' ∈ F₀ := F₀.convex hvF₀ (mem_of_mem_vertexSet hu)
        (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
      have hy'e : e.1 ⬝ᵥ y' = e.2 := by
        dsimp only [y']; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]
        have hcalc : t * (e.1 ⬝ᵥ u - e.1 ⬝ᵥ v) = e.2 - e.1 ⬝ᵥ v := div_mul_cancel₀ _ hden.ne'
        linarith
      have hy'_eq : y' = y := mem_pt_iff.mp
        (hF₀_slice ▸ mem_inf_polyhedron.mpr ⟨hy'F₀, (in_hp e y').mpr hy'e⟩)
      have hcomb : t • (u - v) = y - v := by rw [← hy'_eq]; dsimp only [y']; module
      have huv_eq : u - v = t⁻¹ • (y - v) := by
        rw [← hcomb, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
      rw [AffineSubspace.mem_mk', vsub_eq_sub, huv_eq]
      exact Submodule.smul_mem _ t⁻¹ (Submodule.subset_span (Set.mem_singleton _))
  have hF₀_le_L : hull F₀ ≤ L := (hullP F₀ L).mp
    ((conv_vertex_set hF₀_bd ▸ conv_le_iff).mpr fun u hu ↦ mem_affineToPoly_iff.mpr (hsub_L u hu))
  have hpdim_F₀ : pdim F₀ = 2 := by
    have hL_ne : L ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot L).mp
      ⟨v, AffineSubspace.self_mem_mk' v _⟩
    have h_ub : pdim F₀ ≤ 2 := by
      rw [pdim_def]; refine (adim_mono hF₀_le_L).trans_eq ?_
      rw [adim_of_ne_bot hL_ne, AffineSubspace.direction_mk',
        finrank_span_singleton (sub_ne_zero.mpr hyv)]
    have h_lb : 2 ≤ pdim F₀ := by
      have hd_seg : pdim (segm v y) = 2 := by
        rw [dim_segm, ite_eq_left_iff.mpr fun h ↦ False.elim (h hyv.symm)]
      exact hd_seg ▸ dimS (segm_le_iff.mpr ⟨hvF₀, hyF₀⟩)
    omega
  obtain ⟨x₁, x₂, hF₀_segm, hx₁₂⟩ := dim2P hF₀_bd hpdim_F₀
  have hpt_segm : pt v ∈ faceSet (segm x₁ x₂) := by
    rw [← in_vertex_setP, ← hF₀_segm, vertexSet_of_mem_faceSet hF₀_face, Finset.mem_filter]
    exact ⟨hv, hvF₀⟩
  rw [face_set_segm] at hpt_segm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpt_segm
  rcases hpt_segm with hbot | hx1 | hx2 | hfull
  · exact False.elim (pt_ne_bot v hbot)
  · have hvx1 : v = x₁ := mem_pt_iff.mp (hx1 ▸ mem_pt_iff.mpr rfl)
    refine ⟨x₂, ⟨hvx1 ▸ hx₁₂, ?_⟩, ?_⟩
    · rwa [hvx1, ← hF₀_segm]
    · rwa [hvx1, ← hF₀_segm]
  · have hvx2 : v = x₂ := mem_pt_iff.mp (hx2 ▸ mem_pt_iff.mpr rfl)
    refine ⟨x₁, ⟨(hvx2 ▸ hx₁₂).symm, ?_⟩, ?_⟩
    · rwa [segm_comm, hvx2, ← hF₀_segm]
    · rwa [segm_comm, hvx2, ← hF₀_segm]
  · have hdim1 : pdim (pt v) = pdim (segm x₁ x₂) := congrArg pdim hfull
    rw [dim_pt, dim_segm, ite_eq_left_iff.mpr fun h ↦ False.elim (h hx₁₂)] at hdim1
    omega

/-- Local optimality at a vertex implies global optimality (`Lemma adj_argmin`, `journalR.tex`
lines 891–893). -/
theorem adj_argmin {P : Polyhedron R n} (hP : IsBoundedPoly P) {c v : Fin n → R}
    (hv : v ∈ vertexSet P) (hloc : ∀ w : Fin n → R, adj P v w → c ⬝ᵥ v ≤ c ⬝ᵥ w) :
    v ∈ argmin P c := by
  have hvert : ∀ z ∈ vertexSet P, c ⬝ᵥ v ≤ c ⬝ᵥ z := by
    intro z hz
    rcases eq_or_ne z v with rfl | hzv
    · exact le_rfl
    · obtain ⟨e, hev, he_other⟩ := exists_strict_sep_vertex hv hz hzv
      let P' := P ⊓ hp e
      have hP' : IsBoundedPoly P' := hP.mono inf_le_left
      have hP'_le : P' ≤ hs (c, c ⬝ᵥ v) := by
        rw [conv_vertex_set hP', conv_le_iff]
        intro y hy
        obtain ⟨w, hadj, hy_segm⟩ := vertexSet_slice_of_vertex hP hv hev he_other hy
        exact segm_le_iff.mpr ⟨(in_hs _ v).mpr le_rfl, (in_hs _ w).mpr (hloc w hadj)⟩ hy_segm
      have hez : e.2 < e.1 ⬝ᵥ z := he_other z hz hzv
      have hden : 0 < e.1 ⬝ᵥ z - e.1 ⬝ᵥ v := sub_pos.mpr (hev.trans hez)
      let t : R := (e.2 - e.1 ⬝ᵥ v) / (e.1 ⬝ᵥ z - e.1 ⬝ᵥ v)
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hev) hden
      have ht_lt : t < 1 := (div_lt_one hden).mpr (by linarith)
      let yz : Fin n → R := (1 - t) • v + t • z
      have hyzP : yz ∈ P := P.convex (mem_of_mem_vertexSet hv) (mem_of_mem_vertexSet hz)
        (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
      have hyze : e.1 ⬝ᵥ yz = e.2 := by
        dsimp only [yz]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]
        have hcalc : t * (e.1 ⬝ᵥ z - e.1 ⬝ᵥ v) = e.2 - e.1 ⬝ᵥ v := div_mul_cancel₀ _ hden.ne'
        linarith
      have hyz_hs : c ⬝ᵥ v ≤ c ⬝ᵥ yz :=
        (in_hs _ yz).mp (hP'_le (mem_inf_polyhedron.mpr ⟨hyzP, (in_hp e yz).mpr hyze⟩))
      have hyzc : c ⬝ᵥ yz = c ⬝ᵥ v + t * (c ⬝ᵥ z - c ⬝ᵥ v) := by
        dsimp only [yz]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]; ring
      have hdiff : 0 ≤ c ⬝ᵥ z - c ⬝ᵥ v := nonneg_of_mul_nonneg_right (by linarith) ht_pos
      linarith
  have hP_le : P ≤ hs (c, c ⬝ᵥ v) := by
    rw [conv_vertex_set hP, conv_le_iff]; exact fun z hz ↦ (in_hs _ z).mpr (hvert z hz)
  exact mem_argmin_iff.mpr ⟨mem_of_mem_vertexSet hv, fun z hz ↦ (in_hs _ z).mp (hP_le hz)⟩

private lemma improve_path_aux {P : Polyhedron R n} (hP : IsBoundedPoly P) (c : Fin n → R) :
    ∀ k : ℕ, ∀ v ∈ vertexSet P,
      ((vertexSet P).filter fun u ↦ c ⬝ᵥ u < c ⬝ᵥ v).card ≤ k →
      ∃ p : List (Fin n → R),
        (v :: p).IsChain (improve P c) ∧
          (v :: p).getLast (List.cons_ne_nil v p) ∈ vertexSet (argmin P c) := by
  intro k
  induction k with
  | zero =>
    intro v hv hk
    have hloc : ∀ w, adj P v w → c ⬝ᵥ v ≤ c ⬝ᵥ w := fun w hadj ↦ by
      by_contra! hlt
      have hpos : 0 < ((vertexSet P).filter fun u ↦ c ⬝ᵥ u < c ⬝ᵥ v).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨adj_vtxr hadj, hlt⟩⟩
      omega
    have hv_arg : v ∈ vertexSet (argmin P c) := by
      rw [vertexSet_of_mem_faceSet (argmin_mem_faceSet P c), Finset.mem_filter]
      exact ⟨hv, adj_argmin hP hv hloc⟩
    exact ⟨[], List.isChain_singleton v, hv_arg⟩
  | succ k ih =>
    intro v hv hk
    by_cases hloc : ∀ w, adj P v w → c ⬝ᵥ v ≤ c ⬝ᵥ w
    · have hv_arg : v ∈ vertexSet (argmin P c) := by
        rw [vertexSet_of_mem_faceSet (argmin_mem_faceSet P c), Finset.mem_filter]
        exact ⟨hv, adj_argmin hP hv hloc⟩
      exact ⟨[], List.isChain_singleton v, hv_arg⟩
    · push Not at hloc
      obtain ⟨w, hadj, hlt⟩ := hloc
      have hw : w ∈ vertexSet P := adj_vtxr hadj
      have hsub : ((vertexSet P).filter fun u ↦ c ⬝ᵥ u < c ⬝ᵥ w) ⊂
          ((vertexSet P).filter fun u ↦ c ⬝ᵥ u < c ⬝ᵥ v) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨w, Finset.mem_filter.mpr ⟨hw, hlt⟩, fun hw' ↦
            lt_irrefl _ (Finset.mem_filter.mp hw').2⟩
        · intro u hu; obtain ⟨hu_vtx, hu_lt⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨hu_vtx, hu_lt.trans hlt⟩
      have hcard_lt : ((vertexSet P).filter fun u ↦ c ⬝ᵥ u < c ⬝ᵥ w).card ≤ k := by
        have := Finset.card_lt_card hsub; omega
      obtain ⟨p, hp_chain, hp_last⟩ := ih w hw hcard_lt
      refine ⟨w :: p, hp_chain.cons_cons ⟨hadj, hlt⟩, ?_⟩
      rwa [List.getLast_cons_cons]

/-- Abstract simplex method: from any vertex `v` of a bounded polyhedron `P`, there is an
`improve P c`-chain ending at a vertex of `argmin P c` (`Lemma improve_path`). -/
theorem improve_path {P : Polyhedron R n} (hP : IsBoundedPoly P) (c : Fin n → R)
    {v : Fin n → R} (hv : v ∈ vertexSet P) :
    ∃ p : List (Fin n → R),
      (v :: p).IsChain (improve P c) ∧
        (v :: p).getLast (List.cons_ne_nil v p) ∈ vertexSet (argmin P c) :=
  improve_path_aux hP c _ v hv le_rfl

/-- Connectedness of the vertex-edge graph of a bounded polyhedron (`Theorem connected_graph`). -/
theorem connected_graph {P : Polyhedron R n} (hP : IsBoundedPoly P) {v w : Fin n → R}
    (hv : v ∈ vertexSet P) (hw : w ∈ vertexSet P) :
    ∃ p : List (Fin n → R),
      (v :: p).IsChain (adj P) ∧ w = (v :: p).getLast (List.cons_ne_nil v p) := by
  obtain ⟨c, hc⟩ := face_argmin ((in_vertex_setP P w).mp hw) (pt_ne_bot w)
  obtain ⟨p, hp_chain, hp_last⟩ := improve_path hP c hv
  have hlast_eq : w = (v :: p).getLast (List.cons_ne_nil v p) := by
    rw [← hc, vertexSet_pt, Finset.mem_singleton] at hp_last; exact hp_last.symm
  exact ⟨p, hp_chain.imp fun _ _ h ↦ h.1, hlast_eq⟩

private lemma walk_of_isChain {P : Polyhedron R n} {u w : vertexSet P} {p : List (Fin n → R)}
    (hc : (u.1 :: p).IsChain (adj P))
    (hlast : w.1 = (u.1 :: p).getLast (List.cons_ne_nil u.1 p)) :
    Nonempty ((vertexGraph P).Walk u w) := by
  induction p generalizing u with
  | nil =>
    have huw : u = w := Subtype.ext hlast.symm
    subst huw; exact ⟨SimpleGraph.Walk.nil⟩
  | cons y p' ih =>
    have hcons := List.isChain_cons_cons.mp hc
    let y' : vertexSet P := ⟨y, adj_vtxr hcons.1⟩
    obtain ⟨q'⟩ := ih (u := y') hcons.2 (by simpa [y'] using hlast)
    exact ⟨SimpleGraph.Walk.cons (u := u) (v := y') (w := w) hcons.1 q'⟩

/-- For every nonempty bounded polyhedron `P`, `vertexGraph P` is connected in Mathlib's
`SimpleGraph.Connected` sense. -/
theorem connected_vertexGraph {P : Polyhedron R n} (hP : IsBoundedPoly P) (hne : P ≠ ⊥) :
    (vertexGraph P).Connected := by
  obtain ⟨v₀, hv₀⟩ := vertexSet_nonempty_of_isBounded hP hne
  refine (SimpleGraph.connected_iff (vertexGraph P)).mpr ⟨fun u w ↦ ?_, ⟨⟨v₀, hv₀⟩⟩⟩
  obtain ⟨p, hp_chain, hp_last⟩ := connected_graph hP u.2 w.2
  exact walk_of_isChain hp_chain hp_last

end Connectedness

/-! ### Section 5.3: Hyperplane Through `≤ n` Points and Balinski's Theorem -/

section Balinski

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Any nonempty finite set of at most `n` points in `Fin n → R` is contained in a proper
hyperplane (`Lemma subset_hp`, `journalR.tex` lines 1015–1016). -/
theorem subset_hp {W : Finset (Fin n → R)} (hpos : 0 < W.card) (hle : W.card ≤ n) :
    ∃ e : LRel R n, e.1 ≠ 0 ∧ ∀ x ∈ W, x ∈ hp e := by
  classical
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos
  let T : Finset (Fin n → R) := (W.erase x₀).image (· - x₀)
  have hT_card : T.card < Module.finrank R (Fin n → R) := by
    rw [Module.finrank_fin_fun]
    have h1 : T.card ≤ (W.erase x₀).card := Finset.card_image_le
    have h2 : (W.erase x₀).card = W.card - 1 := Finset.card_erase_of_mem hx₀
    omega
  have hlt : Submodule.span R (T : Set (Fin n → R)) < ⊤ :=
    span_lt_top_of_card_lt_finrank (by simpa using hT_card)
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let c : Fin n → R := (dotProductEquiv R (Fin n)).symm φ
  have hc_ne : c ≠ 0 := fun h0 ↦
    hφ_ne (by simpa [c] using congrArg (dotProductEquiv R (Fin n)) h0)
  refine ⟨(c, c ⬝ᵥ x₀), hc_ne, fun x hx ↦ ?_⟩
  rw [in_hp]
  rcases eq_or_ne x x₀ with rfl | hne
  · rfl
  · have hxT : x - x₀ ∈ (T : Set (Fin n → R)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hx⟩))
    have hker : φ (x - x₀) = 0 := hφ_ker (Submodule.subset_span hxT)
    have hdot : c ⬝ᵥ (x - x₀) = 0 := by
      change (dotProductEquiv R (Fin n)) c (x - x₀) = 0
      dsimp only [c]
      rw [(dotProductEquiv R (Fin n)).apply_symm_apply, hker]
    rwa [dotProduct_sub, sub_eq_zero] at hdot

private lemma mem_tail_lt_of_isChain_improve {P : Polyhedron R n} {c v : Fin n → R}
    {p : List (Fin n → R)} (hc : (v :: p).IsChain (improve P c)) {u : Fin n → R} (hu : u ∈ p) :
    c ⬝ᵥ u < c ⬝ᵥ v := by
  induction p generalizing v with
  | nil => simp at hu
  | cons a p' ih =>
    have hcons := List.isChain_cons_cons.mp hc
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hcons.1.2
    · exact (ih hcons.2 hu').trans hcons.1.2

private lemma mem_vertexSet_of_isChain_adj {F : Polyhedron R n} {x : Fin n → R}
    {p : List (Fin n → R)} (hc : (x :: p).IsChain (adj F)) {u : Fin n → R} (hu : u ∈ p) :
    u ∈ vertexSet F := by
  induction p generalizing x with
  | nil => simp at hu
  | cons a p' ih =>
    have hcons := List.isChain_cons_cons.mp hc
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact adj_vtxr hcons.1
    · exact ih hcons.2 hu'

private lemma isChain_cons_append {α : Type*} {r : α → α → Prop} {a b c : α}
    {l₁ l₂ : List α}
    (h₁ : (a :: l₁).IsChain r) (hl₁ : (a :: l₁).getLast (List.cons_ne_nil a l₁) = b)
    (h₂ : (b :: l₂).IsChain r) (hl₂ : (b :: l₂).getLast (List.cons_ne_nil b l₂) = c) :
    (a :: (l₁ ++ l₂)).IsChain r ∧
      (a :: (l₁ ++ l₂)).getLast (List.cons_ne_nil a (l₁ ++ l₂)) = c := by
  constructor
  · have h_app : ((a :: l₁) ++ l₂).IsChain r := by
      refine h₁.append h₂.tail fun x hx y hy ↦ ?_
      have hxb : x = b := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a l₁), hl₁, Option.mem_def,
          Option.some.injEq] at hx
        exact hx.symm
      subst hxb
      exact h₂.rel_head? hy
    simpa [List.cons_append] using h_app
  · cases l₂ with
    | nil => simpa using hl₁.trans (by simpa using hl₂)
    | cons d t =>
      exact (List.getLast_append_of_ne_nil (l := a :: l₁) (l' := d :: t)
        (List.cons_ne_nil a (l₁ ++ d :: t)) (List.cons_ne_nil d t)).trans
        (by simpa using hl₂)

private lemma isChain_reverse_cons {P : Polyhedron R n} {w y : Fin n → R} {p : List (Fin n → R)}
    (hc : (w :: p).IsChain (adj P))
    (hlast : y = (w :: p).getLast (List.cons_ne_nil w p)) :
    ∃ q : List (Fin n → R),
      (y :: q).IsChain (adj P) ∧
        (y :: q).getLast (List.cons_ne_nil y q) = w ∧
        ∀ u ∈ q, u = w ∨ u ∈ p := by
  have hr_ne : (w :: p).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil w p)
  have hr_head? : (w :: p).reverse.head? = some y := by
    rw [List.head?_reverse, List.getLast?_eq_some_getLast (List.cons_ne_nil w p), ← hlast]
  have hr_last? : (w :: p).reverse.getLast? = some w := by
    rw [List.getLast?_reverse]; rfl
  have hr_chain : (w :: p).reverse.IsChain (adj P) := by
    rw [List.isChain_reverse]; exact hc.imp fun _ _ h ↦ adj_symm h
  rcases hr_eq : (w :: p).reverse with _ | ⟨a, q⟩
  · exact False.elim (hr_ne hr_eq)
  · rw [hr_eq, List.head?_cons, Option.some.injEq] at hr_head?
    subst hr_head?
    rw [hr_eq, List.getLast?_eq_some_getLast (List.cons_ne_nil a q),
      Option.some.injEq] at hr_last?
    refine ⟨q, hr_eq ▸ hr_chain, hr_last?, fun u hu ↦ ?_⟩
    have hu_r : u ∈ (w :: p).reverse := hr_eq ▸ List.mem_cons_of_mem a hu
    exact List.mem_cons.mp (List.mem_reverse.mp hu_r)

/-- Balinski's theorem for cuts `V` of cardinality strictly less than `n` (`V.card < n`). -/
theorem balinski_of_card_lt {P : Polyhedron R n} (hP : IsBoundedPoly P)
    (hd : pdim P = n + 1) {V : Finset (Fin n → R)} {v w : Fin n → R}
    (hcard : V.card < n) (hv : v ∈ vertexSet P \ V) (hw : w ∈ vertexSet P \ V) :
    ∃ p : List (Fin n → R),
      (v :: p).IsChain (adj P) ∧
        w = (v :: p).getLast (List.cons_ne_nil v p) ∧
        ∀ u ∈ p, u ∉ V := by
  classical
  have hv_vtx : v ∈ vertexSet P := (Finset.mem_sdiff.mp hv).1
  have hw_vtx : w ∈ vertexSet P := (Finset.mem_sdiff.mp hw).1
  have hw_notV : w ∉ V := (Finset.mem_sdiff.mp hw).2
  let W := insert v V
  have hW_pos : 0 < W.card := Finset.card_pos.mpr ⟨v, Finset.mem_insert_self v V⟩
  have hW_le : W.card ≤ n := (Finset.card_insert_le v V).trans (Nat.succ_le_of_lt hcard)
  obtain ⟨e₀, he₀_ne, he₀_mem⟩ := subset_hp hW_pos hW_le
  have hex_hp : ∃ e : LRel R n, (∀ u ∈ W, e.1 ⬝ᵥ u = e.2) ∧
      e.1 ⬝ᵥ w ≤ e.2 ∧ ∃ z ∈ P, e.1 ⬝ᵥ z < e.2 := by
    by_cases hw_hp : e₀.1 ⬝ᵥ w = e₀.2
    · have hnot_le : ¬ (P ≤ hp e₀) := fun hle ↦ by
        have := dimS hle; rw [hd, dim_hp he₀_ne] at this; omega
      rw [Polyhedron.le_iff_subset, Set.not_subset] at hnot_le
      obtain ⟨z, hzP, hz_not⟩ := hnot_le
      rw [SetLike.mem_coe, in_hp] at hz_not
      rcases lt_or_gt_of_ne hz_not with hlt | hgt
      · exact ⟨e₀, fun u hu ↦ (in_hp e₀ u).mp (he₀_mem u hu), hw_hp.le, z, hzP, hlt⟩
      · refine ⟨-e₀, fun u hu ↦ (in_hp (-e₀) u).mp (by rw [hp_neg]; exact he₀_mem u hu),
          ?_, z, hzP, ?_⟩ <;> simp [neg_dotProduct, hw_hp, hgt]
    · rcases lt_or_gt_of_ne hw_hp with hlt | hgt
      · exact ⟨e₀, fun u hu ↦ (in_hp e₀ u).mp (he₀_mem u hu), hlt.le,
          w, mem_of_mem_vertexSet hw_vtx, hlt⟩
      · refine ⟨-e₀, fun u hu ↦ (in_hp (-e₀) u).mp (by rw [hp_neg]; exact he₀_mem u hu),
          ?_, w, mem_of_mem_vertexSet hw_vtx, ?_⟩
        · simp only [Prod.fst_neg, Prod.snd_neg, neg_dotProduct, neg_le_neg_iff]; exact hgt.le
        · simp only [Prod.fst_neg, Prod.snd_neg, neg_dotProduct, neg_lt_neg_iff]; exact hgt
  obtain ⟨e, heW, hew, z, hzP, hez⟩ := hex_hp
  let c := e.1
  let α := e.2
  let F := argmin P c
  have hF_face : F ∈ faceSet P := argmin_mem_faceSet P c
  have hF_bd : IsBoundedPoly F := isBoundedPoly_of_mem_faceSet hP hF_face
  have hF_lt : ∀ u ∈ F, c ⬝ᵥ u < α := fun u hu ↦
    ((mem_argmin_iff.mp hu).2 z hzP).trans_lt hez
  have heV : ∀ u ∈ V, c ⬝ᵥ u = α := fun u hu ↦ heW u (Finset.mem_insert_of_mem hu)
  have hev : c ⬝ᵥ v = α := heW v (Finset.mem_insert_self v V)
  obtain ⟨p₁, hp₁_chain, hp₁_last⟩ := improve_path hP c hv_vtx
  obtain ⟨p₂, hp₂_chain, hp₂_last⟩ := improve_path hP c hw_vtx
  let x := (v :: p₁).getLast (List.cons_ne_nil v p₁)
  obtain ⟨p₃, hp₃_chain, hp₃_last⟩ := connected_graph hF_bd hp₁_last hp₂_last
  obtain ⟨q₂, hq₂_chain, hq₂_last, hq₂_mem⟩ :=
    isChain_reverse_cons (hp₂_chain.imp fun _ _ h ↦ h.1) rfl
  have hp₁_adj : (v :: p₁).IsChain (adj P) := hp₁_chain.imp fun _ _ h ↦ h.1
  have hp₃_adj : (x :: p₃).IsChain (adj P) := hp₃_chain.imp fun _ _ h ↦ sub_adj hF_face h
  obtain ⟨h13_chain, h13_last⟩ := isChain_cons_append hp₁_adj rfl hp₃_adj hp₃_last.symm
  obtain ⟨h132_chain, h132_last⟩ := isChain_cons_append h13_chain h13_last hq₂_chain hq₂_last
  refine ⟨(p₁ ++ p₃) ++ q₂, h132_chain, h132_last.symm, fun u hu huV ↦ ?_⟩
  have hu_eq : c ⬝ᵥ u = α := heV u huV
  simp only [List.mem_append] at hu
  rcases hu with (hu₁ | hu₃) | hu₂
  · have hlt := mem_tail_lt_of_isChain_improve hp₁_chain hu₁; linarith
  · exact (hF_lt u (mem_of_mem_vertexSet (mem_vertexSet_of_isChain_adj hp₃_chain hu₃))).ne hu_eq
  · rcases hq₂_mem u hu₂ with rfl | hu_p₂
    · exact hw_notV huV
    · have hlt := mem_tail_lt_of_isChain_improve hp₂_chain hu_p₂; linarith

private lemma walk_induce_of_isChain {P : Polyhedron R n} {s : Set (vertexSet P)}
    {u w : (sᶜ : Set (vertexSet P))} {p : List (Fin n → R)}
    (hc : (u.1.1 :: p).IsChain (adj P))
    (hlast : w.1.1 = (u.1.1 :: p).getLast (List.cons_ne_nil u.1.1 p))
    (havoid : ∀ x ∈ p, ∀ hx : x ∈ vertexSet P, (⟨x, hx⟩ : vertexSet P) ∉ s) :
    Nonempty (((vertexGraph P).induce sᶜ).Walk u w) := by
  induction p generalizing u with
  | nil =>
    have huw : u = w := Subtype.ext (Subtype.ext hlast.symm)
    subst huw; exact ⟨SimpleGraph.Walk.nil⟩
  | cons y p' ih =>
    have hcons := List.isChain_cons_cons.mp hc
    have hy_vtx : y ∈ vertexSet P := adj_vtxr hcons.1
    have hy_notS : (⟨y, hy_vtx⟩ : vertexSet P) ∉ s := havoid y List.mem_cons_self hy_vtx
    let y' : (sᶜ : Set (vertexSet P)) := ⟨⟨y, hy_vtx⟩, hy_notS⟩
    have havoid' : ∀ x ∈ p', ∀ hx : x ∈ vertexSet P, (⟨x, hx⟩ : vertexSet P) ∉ s :=
      fun x hx ↦ havoid x (List.mem_cons_of_mem y hx)
    obtain ⟨q⟩ := ih (u := y') hcons.2 (by simpa [y'] using hlast) havoid'
    exact ⟨SimpleGraph.Walk.cons (u := u) (v := y') (w := w) hcons.1 q⟩

/-- **Balinski's Theorem in `TauCeti`**: for any `n`-dimensional polytope `P` (`pdim P = n + 1`),
its vertex graph `vertexGraph P` is `n`-vertex-connected (`SimpleGraph.IsVertexConnected`). -/
theorem isVertexConnected_vertexGraph {P : Polyhedron R n} (hP : IsBoundedPoly P)
    (hd : pdim P = n + 1) :
    (vertexGraph P).IsVertexConnected n := by
  classical
  rw [SimpleGraph.isVertexConnected_iff]
  constructor
  · have hP_ne : P ≠ ⊥ := pdim_eq_zero_iff.not.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := vertexSet_nonempty_of_isBounded hP hP_ne
    let T : Finset (Fin n → R) := ((vertexSet P).erase v₀).image (· - v₀)
    let A : AffineSubspace R (Fin n → R) := AffineSubspace.mk' v₀ (Submodule.span R (T : Set _))
    have hA_ne : A ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot A).mp
      ⟨v₀, AffineSubspace.self_mem_mk' v₀ _⟩
    have hP_le_A : P ≤ affineToPoly A := by
      rw [conv_vertex_set hP, conv_le_iff]
      intro u hu
      rcases eq_or_ne u v₀ with huv_eq | huv
      · rw [huv_eq, mem_affineToPoly_iff]; exact AffineSubspace.self_mem_mk' v₀ _
      · rw [mem_affineToPoly_iff, AffineSubspace.mem_mk', vsub_eq_sub]
        exact Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨huv, hu⟩)))
    have h_card : n + 1 ≤ (vertexSet P).card := by
      have h1 : pdim P ≤ adim A := by rw [pdim_def]; exact adim_mono ((hullP P A).mp hP_le_A)
      have h2 : adim A ≤ T.card + 1 := by
        rw [adim_of_ne_bot hA_ne, AffineSubspace.direction_mk']
        exact Nat.succ_le_succ (finrank_span_finset_le_card T)
      have h3 : T.card ≤ ((vertexSet P).erase v₀).card := Finset.card_image_le
      have h4 : ((vertexSet P).erase v₀).card + 1 = (vertexSet P).card :=
        Finset.card_erase_add_one hv₀
      omega
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe]
    exact_mod_cast h_card
  · intro s hs u w
    let S : Finset (vertexSet P) := Finset.univ.filter (· ∈ s)
    have hS_coe : (S : Set (vertexSet P)) = s := by ext x; simp [S]
    have hS_lt : S.card < n := by
      have h1 : (S.card : ℕ∞) < n := by rwa [← Set.encard_coe_eq_coe_finsetCard, hS_coe]
      exact_mod_cast h1
    let V : Finset (Fin n → R) := S.image Subtype.val
    have hV_lt : V.card < n := (Finset.card_image_le).trans_lt hS_lt
    have hu_mem : u.1.1 ∈ vertexSet P \ V := by
      refine Finset.mem_sdiff.mpr ⟨u.1.2, fun huV ↦ ?_⟩
      obtain ⟨y, hyS, hy_eq⟩ := Finset.mem_image.mp huV
      exact u.2 (Subtype.ext hy_eq ▸ (Finset.mem_filter.mp hyS).2)
    have hw_mem : w.1.1 ∈ vertexSet P \ V := by
      refine Finset.mem_sdiff.mpr ⟨w.1.2, fun hwV ↦ ?_⟩
      obtain ⟨y, hyS, hy_eq⟩ := Finset.mem_image.mp hwV
      exact w.2 (Subtype.ext hy_eq ▸ (Finset.mem_filter.mp hyS).2)
    obtain ⟨p, hp_chain, hp_last, hp_avoid⟩ :=
      balinski_of_card_lt hP hd hV_lt hu_mem hw_mem
    have havoid : ∀ x ∈ p, ∀ hx : x ∈ vertexSet P, (⟨x, hx⟩ : vertexSet P) ∉ s :=
      fun x hx hx_vtx hxs ↦ hp_avoid x hx
        (Finset.mem_image.mpr ⟨⟨x, hx_vtx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs⟩, rfl⟩)
    exact walk_induce_of_isChain hp_chain hp_last havoid

private lemma isChain_of_walk_induce {P : Polyhedron R n} {s : Set (vertexSet P)}
    {u₀ w₀ : (sᶜ : Set (vertexSet P))} (q : ((vertexGraph P).induce sᶜ).Walk u₀ w₀) :
    ∃ p : List (Fin n → R),
      (u₀.1.1 :: p).IsChain (adj P) ∧
        w₀.1.1 = (u₀.1.1 :: p).getLast (List.cons_ne_nil u₀.1.1 p) ∧
        ∀ u ∈ p, ∀ hu : u ∈ vertexSet P, (⟨u, hu⟩ : vertexSet P) ∉ s := by
  induction q with
  | nil =>
    exact ⟨[], List.isChain_singleton _, rfl, fun _ hu ↦ False.elim (List.not_mem_nil hu)⟩
  | @cons _ x _ hadj q' ih =>
    obtain ⟨p, hp_chain, hp_last, hp_mem⟩ := ih
    refine ⟨x.1.1 :: p, hp_chain.cons_cons hadj, ?_, fun y hy ↦ ?_⟩
    · rw [List.getLast_cons_cons]; exact hp_last
    · rcases List.mem_cons.mp hy with rfl | hy'
      · intro _; exact x.2
      · exact hp_mem y hy'

/-- **Balinski's Theorem** (`Theorem balinski`, `journalR.tex` lines 917–920): the vertex graph of
every `n`-dimensional polytope (`pdim P = n + 1`) remains connected after removing any `n - 1`
vertices. -/
theorem balinski {P : Polyhedron R n} (hP : IsBoundedPoly P) (hd : pdim P = n + 1)
    {V : Finset (Fin n → R)} {v w : Fin n → R} (hV : V ⊆ vertexSet P)
    (hcard : V.card = n - 1) (hv : v ∈ vertexSet P \ V) (hw : w ∈ vertexSet P \ V) :
    ∃ p : List (Fin n → R),
      (v :: p).IsChain (adj P) ∧
        w = (v :: p).getLast (List.cons_ne_nil v p) ∧
        ∀ u ∈ p, u ∉ V := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨[], List.isChain_singleton v, Subsingleton.elim w v,
      fun u hu ↦ False.elim (List.not_mem_nil hu)⟩
  · obtain ⟨hv_vtx, hv_notV⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hw_vtx, hw_notV⟩ := Finset.mem_sdiff.mp hw
    let S : Finset (vertexSet P) :=
      V.attach.map ⟨fun x ↦ ⟨x.1, hV x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hS_encard : (S : Set (vertexSet P)).encard < n := by
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt, Finset.card_map, Finset.card_attach]
      omega
    have hv_notS : (⟨v, hv_vtx⟩ : vertexSet P) ∉ (S : Set (vertexSet P)) := by
      intro hmem
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hmem)
      have hxv : x.1 = v := congrArg Subtype.val hx
      exact hv_notV (hxv ▸ x.2)
    have hw_notS : (⟨w, hw_vtx⟩ : vertexSet P) ∉ (S : Set (vertexSet P)) := by
      intro hmem
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hmem)
      have hxw : x.1 = w := congrArg Subtype.val hx
      exact hw_notV (hxw ▸ x.2)
    let u₀ : ((S : Set (vertexSet P))ᶜ : Set (vertexSet P)) := ⟨⟨v, hv_vtx⟩, hv_notS⟩
    let w₀ : ((S : Set (vertexSet P))ᶜ : Set (vertexSet P)) := ⟨⟨w, hw_vtx⟩, hw_notS⟩
    obtain ⟨q⟩ := (SimpleGraph.isVertexConnected_iff.mp
      (isVertexConnected_vertexGraph hP hd)).2 hS_encard u₀ w₀
    obtain ⟨p, hp_chain, hp_last, hp_mem⟩ := isChain_of_walk_induce q
    refine ⟨p, hp_chain, hp_last, fun u hu huV ↦ ?_⟩
    exact hp_mem u hu (hV huV) (Finset.mem_coe.mpr (Finset.mem_map.mpr
      ⟨⟨u, huV⟩, Finset.mem_attach V ⟨u, huV⟩, rfl⟩))

end Balinski

/-! ### Section 5.4: Unit Hypercube Non-Vacuity Instantiation -/

section UnitCube

/-- The `n`-dimensional unit hypercube `[0, 1]^n` in `Fin n → R`. -/
def unitCube (R : Type*) [Ring R] [LE R] (n : ℕ) : Polyhedron R n :=
  ((Finset.univ : Finset (Fin n)).inf fun i ↦ hs (Pi.single i 1, 0)) ⊓
    ((Finset.univ : Finset (Fin n)).inf fun i ↦ hs (-Pi.single i 1, -1))

/-- Defining formula for `unitCube`. -/
theorem unitCube_def (R : Type*) [Ring R] [LE R] (n : ℕ) :
    unitCube R n =
      ((Finset.univ : Finset (Fin n)).inf fun i ↦ hs (Pi.single i 1, 0)) ⊓
        ((Finset.univ : Finset (Fin n)).inf fun i ↦ hs (-Pi.single i 1, -1)) := by
  rfl

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Membership characterization for the unit hypercube `unitCube R n`. -/
@[simp, grind =]
theorem mem_unitCube_iff {n : ℕ} {x : Fin n → R} :
    x ∈ unitCube R n ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 := by
  have hdot : ∀ (i : Fin n) (y : Fin n → R), (Pi.single i (1 : R) : Fin n → R) ⬝ᵥ y = y i :=
    fun i y ↦ by simp [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul]
  rw [unitCube_def, mem_inf_polyhedron, mem_finset_inf_polyhedron, mem_finset_inf_polyhedron]
  refine ⟨fun ⟨h0, h1⟩ i ↦ ⟨?_, ?_⟩, fun h ↦ ⟨fun i _ ↦ ?_, fun i _ ↦ ?_⟩⟩
  · have hi := (in_hs _ x).mp (h0 i (Finset.mem_univ i)); rwa [hdot] at hi
  · have hi := (in_hs _ x).mp (h1 i (Finset.mem_univ i))
    dsimp only at hi
    rw [neg_dotProduct, hdot] at hi; linarith
  · rw [in_hs]; dsimp only; rw [hdot]; exact (h i).1
  · rw [in_hs]; dsimp only; rw [neg_dotProduct, hdot]; linarith [(h i).2]

/-- The `n`-dimensional unit hypercube `unitCube R n` is a bounded polyhedron. -/
theorem isBoundedPoly_unitCube (n : ℕ) : IsBoundedPoly (unitCube R n) := by
  rw [isBoundedPoly_iff]
  refine ⟨1, fun x hx i ↦ ?_⟩
  obtain ⟨h0, h1⟩ := (mem_unitCube_iff.mp hx) i
  rwa [abs_of_nonneg h0]

/-- The `n`-dimensional unit hypercube `unitCube R n` has polyhedral dimension `n + 1`. -/
theorem pdim_unitCube (n : ℕ) : pdim (unitCube R n) = n + 1 := by
  have h0 : (0 : Fin n → R) ∈ unitCube R n :=
    mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hsingle : ∀ i : Fin n, Pi.single i (1 : R) ∈ unitCube R n := fun i ↦
    mem_unitCube_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [zero_le_one]
      · simp [Pi.single_eq_of_ne hji, zero_le_one]
  have htop_dir : (hull (unitCube R n)).direction = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_sum : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by
      ext j; simp [Pi.single_apply]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) ?_
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (mem_affineToPoly_iff.mp (le_affineToPoly_hull _ (hsingle i)))
      (mem_affineToPoly_iff.mp (le_affineToPoly_hull _ h0))
  have hne : hull (unitCube R n) ≠ ⊥ :=
    hull_eq_bot_iff.not.mpr (Polyhedron.ne_bot_iff_nonempty.mpr ⟨0, h0⟩)
  rw [pdim_def, adim_of_ne_bot hne, htop_dir, finrank_top, Module.finrank_fin_fun]

/-- The vertex graph of the `n`-dimensional unit hypercube `unitCube R n` is
`n`-vertex-connected for every `n : ℕ`. -/
theorem isVertexConnected_unitCube (n : ℕ) :
    (vertexGraph (unitCube R n)).IsVertexConnected n :=
  isVertexConnected_vertexGraph (isBoundedPoly_unitCube n) (pdim_unitCube n)

end UnitCube

end Papers.arxiv_2104_15021
