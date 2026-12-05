module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCycle
public import Papers.arxiv_2108_07441.PlanarTriangleGeo

import Mathlib.Order.Prod.Lex.Basic

/-!
# Simple Polygon Triangulation and Acyclic Dual Tree

This module establishes the classical polygon triangulation theorem for any simple Euclidean polygon
`P : Fin m → ℂ` (`3 ≤ m`): it decomposes `filledHull (polyCurve P)` into `m - 2` pairwise
interior-disjoint triangles whose dual graph across internal diagonals is acyclic, and where every
boundary edge belongs to a unique triangle while every internal diagonal is shared by two dual-
adjacent triangles. Used in Theorem 5 (`GridGraphs.lean`).

## Main definitions and results

- `polyCycleGraph m`: the `m`-cycle simple graph on `Fin m`.
- `polyCurve P`: the closed polygonal boundary curve of `P : Fin m → ℂ`.
- `PolygonTriangulation P`: a triangulation of `P` into `m - 2` triangles with an acyclic dual
  graph and boundary/diagonal side dichotomy.
- `exists_interior_diagonal`: every simple `m`-gon (`m ≥ 4`) admits an interior diagonal.
- `exists_polygonTriangulation`: every simple `m`-gon (`m ≥ 3`) admits a `PolygonTriangulation`.
-/

open Metric Set
open scoped Real

namespace Papers.arxiv_2108_07441

public section

noncomputable section

/-! ### 1. Simple Polygon Model and Jordan Curve Property -/

/-- The `m`-cycle simple graph on `Fin m` (`m ≥ 3`). -/
def polyCycleGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `polyCycleGraph`. -/
theorem polyCycleGraph_adj {m : ℕ} {i j : Fin m} :
    (polyCycleGraph m).Adj i j ↔
      i ≠ j ∧ ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) := Iff.rfl

/-- The polygonal boundary curve of `P : Fin m → ℂ` (for `m ≥ 3`). -/
def polyCurve {m : ℕ} (hm : 3 ≤ m) (P : Fin m → ℂ) : Set ℂ :=
  ⋃ i : Fin m, segment ℝ (P i) (P ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)

/-- Membership characterization for `polyCurve`. -/
theorem mem_polyCurve_iff {m : ℕ} (hm : 3 ≤ m) {P : Fin m → ℂ} {z : ℂ} :
    z ∈ polyCurve hm P ↔
      ∃ i : Fin m, z ∈ segment ℝ (P i) (P ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  simp [polyCurve]

/-- `List.finRange m` is a `ChenYuPlanar.IsSimpleCycle` of `polyCycleGraph m` for `3 ≤ m`. -/
theorem isSimpleCycle_finRange {m : ℕ} (hm : 3 ≤ m) :
    ChenYuPlanar.IsSimpleCycle (polyCycleGraph m) (List.finRange m) := by
  refine ⟨List.nodup_finRange m, by simp; omega, fun i hi ↦ ?_⟩
  simp only [List.length_finRange] at hi
  simp only [List.getElem_finRange, List.length_finRange, polyCycleGraph_adj]
  refine ⟨?_, Or.inl rfl⟩
  intro h; have hv := congrArg Fin.val h; dsimp at hv
  by_cases h1 : i + 1 < m
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have hi_eq : i + 1 = m := by omega
    rw [hi_eq, Nat.mod_self] at hv; omega

/-- The `polyCurve` of `P` equals `ChenYuPlanar.cycleCurve` of `List.finRange m`. -/
theorem polyCurve_eq_cycleCurve {m : ℕ} (hm : 3 ≤ m) (P : Fin m → ℂ) :
    polyCurve hm P =
      ChenYuPlanar.cycleCurve (G := polyCycleGraph m) P
        (fun u v _ ↦ _root_.Path.segment (P u) (P v)) (List.finRange m) := by
  ext z
  rw [mem_polyCurve_iff, ChenYuPlanar.mem_cycleCurve_iff]
  constructor
  · rintro ⟨i, hi⟩
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hij : (polyCycleGraph m).Adj i j := by
      rw [polyCycleGraph_adj]
      refine ⟨?_, Or.inl rfl⟩
      intro h; have hv := congrArg Fin.val h; dsimp [j] at hv
      by_cases h1 : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have heq : i.val + 1 = m := by omega
        rw [heq, Nat.mod_self] at hv; omega
    refine ⟨i, j, hij, ?_, by rw [_root_.Path.range_segment]; exact hi⟩
    exact ⟨i.val, by simp [i.isLt], by simp [j]⟩
  · rintro ⟨u, v, huv, ⟨k, hk, hsym⟩, hz⟩
    simp only [List.length_finRange, List.getElem_finRange] at hk hsym
    rw [_root_.Path.range_segment] at hz
    refine ⟨⟨k, hk⟩, ?_⟩
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hz
    · rwa [segment_symm]

/-- Any straight-line planar drawing of `polyCycleGraph m` (`3 ≤ m`) traces a Jordan curve. -/
theorem isJordanCurve_polyCurve {m : ℕ} (hm : 3 ≤ m) {P : Fin m → ℂ}
    (hP : (polyCycleGraph m).IsPlanarDrawing P (fun u v _ ↦ _root_.Path.segment (P u) (P v))) :
    TauCeti.IsJordanCurve (polyCurve hm P) := by
  rw [polyCurve_eq_cycleCurve hm P]
  exact ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hP (isSimpleCycle_finRange hm)

/-- Every vertex `P i` lies on `polyCurve hm P`. -/
theorem vertex_mem_polyCurve {m : ℕ} (hm : 3 ≤ m) (P : Fin m → ℂ) (i : Fin m) :
    P i ∈ polyCurve hm P :=
  (mem_polyCurve_iff hm).mpr ⟨i, left_mem_segment ℝ _ _⟩

/-- Every edge segment of `polyCycleGraph m` lies in `polyCurve hm P`. -/
theorem segment_subset_polyCurve {m : ℕ} (hm : 3 ≤ m) {P : Fin m → ℂ} {u v : Fin m}
    (huv : (polyCycleGraph m).Adj u v) : segment ℝ (P u) (P v) ⊆ polyCurve hm P := by
  intro z hz
  rw [mem_polyCurve_iff]
  rcases (polyCycleGraph_adj.mp huv).2 with h1 | h2
  · refine ⟨u, ?_⟩
    have hv : (⟨(u.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = v := Fin.ext h1
    rwa [hv]
  · refine ⟨v, ?_⟩
    have hu : (⟨(v.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = u := Fin.ext h2
    rw [hu, segment_symm]; exact hz

/-! ### 2. Affine Barycentric Coordinates and Interior Diagonal Existence -/

/-- Exact 2D affine decomposition in a non-collinear basis `(A - O, B - O)`:
every `z : ℂ` decomposes uniquely as `O + s • (A - O) + t • (B - O)`. -/
private lemma complex_basis_decomp {O A B : ℂ}
    (hcr : SimpleGraph.cross2D (A - O) (B - O) ≠ 0) (z : ℂ) :
    let D := SimpleGraph.cross2D (A - O) (B - O)
    let s := SimpleGraph.cross2D (z - O) (B - O) / D
    let t := SimpleGraph.cross2D (A - O) (z - O) / D
    z = O + s • (A - O) + t • (B - O) := by
  intro D s t
  apply Complex.ext
  · apply mul_right_cancel₀ hcr
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    dsimp only [s, t]
    rw [add_mul, add_mul, mul_right_comm, div_mul_cancel₀ _ hcr,
      mul_right_comm, div_mul_cancel₀ _ hcr]
    simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
  · apply mul_right_cancel₀ hcr
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    dsimp only [s, t]
    rw [add_mul, add_mul, mul_right_comm, div_mul_cancel₀ _ hcr,
      mul_right_comm, div_mul_cancel₀ _ hcr]
    simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring

/-- Uniqueness of coordinates in a non-collinear basis `(A - O, B - O)`. -/
private lemma complex_basis_coords_unique {O A B z : ℂ}
    (hcr : SimpleGraph.cross2D (A - O) (B - O) ≠ 0) {s t : ℝ}
    (hz : z = O + s • (A - O) + t • (B - O)) :
    s = SimpleGraph.cross2D (z - O) (B - O) / SimpleGraph.cross2D (A - O) (B - O) ∧
    t = SimpleGraph.cross2D (A - O) (z - O) / SimpleGraph.cross2D (A - O) (B - O) := by
  have hsub : z - O = s • (A - O) + t • (B - O) := by rw [hz]; abel
  have h1 : SimpleGraph.cross2D (z - O) (B - O) = s * SimpleGraph.cross2D (A - O) (B - O) := by
    rw [hsub]; simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]; ring
  have h2 : SimpleGraph.cross2D (A - O) (z - O) = t * SimpleGraph.cross2D (A - O) (B - O) := by
    rw [hsub]; simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]; ring
  exact ⟨by rw [h1, mul_div_cancel_right₀ _ hcr], by rw [h2, mul_div_cancel_right₀ _ hcr]⟩

private def sCoordOf (O A B z : ℂ) : ℝ :=
  SimpleGraph.cross2D (z - O) (B - O) / SimpleGraph.cross2D (A - O) (B - O)

private def tCoordOf (O A B z : ℂ) : ℝ :=
  SimpleGraph.cross2D (A - O) (z - O) / SimpleGraph.cross2D (A - O) (B - O)

private lemma sCoordOf_affine (O A B : ℂ) (a b : ℝ) (z₁ z₂ : ℂ) (hab : a + b = 1) :
    sCoordOf O A B (a • z₁ + b • z₂) = a * sCoordOf O A B z₁ + b * sCoordOf O A B z₂ := by
  have hsub : a • z₁ + b • z₂ - O = a • (z₁ - O) + b • (z₂ - O) := by
    calc a • z₁ + b • z₂ - O = a • z₁ + b • z₂ - (a + b) • O := by rw [hab, one_smul]
      _ = a • (z₁ - O) + b • (z₂ - O) := by module
  dsimp only [sCoordOf]; rw [hsub]
  simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]; ring

private lemma tCoordOf_affine (O A B : ℂ) (a b : ℝ) (z₁ z₂ : ℂ) (hab : a + b = 1) :
    tCoordOf O A B (a • z₁ + b • z₂) = a * tCoordOf O A B z₁ + b * tCoordOf O A B z₂ := by
  have hsub : a • z₁ + b • z₂ - O = a • (z₁ - O) + b • (z₂ - O) := by
    calc a • z₁ + b • z₂ - O = a • z₁ + b • z₂ - (a + b) • O := by rw [hab, one_smul]
      _ = a • (z₁ - O) + b • (z₂ - O) := by module
  dsimp only [tCoordOf]; rw [hsub]
  simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]; ring

private lemma mem_openSegment_of_mem_segment_of_ne {a b z : ℂ}
    (hz : z ∈ segment ℝ a b) (ha : z ≠ a) (hb : z ≠ b) : z ∈ openSegment ℝ a b := by
  rcases hz with ⟨r, u, hr, hu, hru, heq⟩
  refine ⟨r, u, lt_of_le_of_ne hr fun h0 ↦ hb ?_, lt_of_le_of_ne hu fun h0 ↦ ha ?_, hru, heq⟩
  · rw [← heq, ← h0, zero_smul, zero_add, show u = 1 by linarith, one_smul]
  · rw [← heq, ← h0, zero_smul, add_zero, show r = 1 by linarith, one_smul]

/-- Rotation of a polygon `P : Fin m → ℂ` by `r : Fin m` preserves `IsPlanarDrawing`, `polyCurve`,
and `polyCycleGraph` adjacency. -/
def rotFin {m : ℕ} (hm : 0 < m) (r : Fin m) : Fin m ≃ Fin m where
  toFun i := ⟨(r.val + i.val) % m, Nat.mod_lt _ hm⟩
  invFun j := ⟨(j.val + m - r.val) % m, Nat.mod_lt _ hm⟩
  left_inv i := by
    ext; dsimp only
    have hi := i.isLt; have hr := r.isLt
    by_cases h : r.val + i.val < m
    · rw [Nat.mod_eq_of_lt h, show r.val + i.val + m - r.val = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h2 : (r.val + i.val) % m = r.val + i.val - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h2, show r.val + i.val - m + m - r.val = i.val by omega, Nat.mod_eq_of_lt hi]
  right_inv j := by
    ext; dsimp only
    have hj := j.isLt; have hr := r.isLt
    by_cases h : r.val ≤ j.val
    · have h1 : (j.val + m - r.val) % m = j.val - r.val := by
        rw [show j.val + m - r.val = (j.val - r.val) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show r.val + (j.val - r.val) = j.val by omega, Nat.mod_eq_of_lt hj]
    · have h1 : (j.val + m - r.val) % m = j.val + m - r.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, show r.val + (j.val + m - r.val) = j.val + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]

/-- Graph automorphism of `polyCycleGraph m` given by cyclic shift by `r`. -/
def rotFin_iso {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    (polyCycleGraph m) ≃g (polyCycleGraph m) where
  toEquiv := rotFin (by omega) r
  map_rel_iff' := fun {i j} ↦ by
    simp only [polyCycleGraph_adj, Equiv.coe_fn_mk, rotFin, ne_eq, Fin.ext_iff]
    have hstep : ∀ a b : Fin m,
        ((r.val + a.val) % m + 1) % m = (r.val + b.val) % m ↔ (a.val + 1) % m = b.val := by
      intro a b
      have ha := a.isLt; have hb := b.isLt; have hr := r.isLt
      rw [Nat.mod_add_mod, show r.val + a.val + 1 = r.val + (a.val + 1) by omega]
      constructor
      · intro h
        have h1 : (r.val + (a.val + 1) % m) % m = (r.val + b.val) % m := by
          rw [Nat.add_mod_mod]; exact h
        have hlt1 : (a.val + 1) % m < m := Nat.mod_lt _ (by omega)
        have hinv := congrArg (rotFin (by omega) r).symm
          (Fin.ext h1 : rotFin (by omega) r ⟨(a.val + 1) % m, hlt1⟩ = rotFin (by omega) r b)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hinv
        exact congrArg Fin.val hinv
      · intro h; rw [← Nat.add_mod_mod, h]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨fun heq ↦ hne (by rw [heq]), Or.inl ((hstep i j).mp h)⟩
      · exact ⟨fun heq ↦ hne (by rw [heq]), Or.inr ((hstep j i).mp h)⟩
    · rintro ⟨hne, h | h⟩
      · refine ⟨fun heq ↦ hne ?_, Or.inl ((hstep i j).mpr h)⟩
        have hfin : rotFin (by omega) r i = rotFin (by omega) r j := Fin.ext heq
        exact congrArg Fin.val ((rotFin (by omega) r).injective hfin)
      · refine ⟨fun heq ↦ hne ?_, Or.inr ((hstep j i).mpr h)⟩
        have hfin : rotFin (by omega) r i = rotFin (by omega) r j := Fin.ext heq
        exact congrArg Fin.val ((rotFin (by omega) r).injective hfin)

/-- Helper 1 for interior-diagonal existence: no polygon edge enters the open simplex slice
`{0 < sCoord, 0 < tCoord, sCoord + tCoord < lam}` when no non-neighbor polygon vertex does. -/
private lemma lexMin_no_edge_hits_slice {m : ℕ} (hm : 4 ≤ m) {P : Fin m → ℂ}
    (hP : (polyCycleGraph m).IsPlanarDrawing P (fun u v _ ↦ _root_.Path.segment (P u) (P v)))
    (hcr : SimpleGraph.cross2D (P ⟨m - 1, by omega⟩ - P ⟨0, by omega⟩)
      (P ⟨1, by omega⟩ - P ⟨0, by omega⟩) ≠ 0)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hmin_slice : ∀ j : Fin m, j ≠ ⟨0, by omega⟩ → j ≠ ⟨1, by omega⟩ → j ≠ ⟨m - 1, by omega⟩ →
      0 ≤ sCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) (P j) →
      0 ≤ tCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) (P j) →
      lam ≤ sCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) (P j) +
        tCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) (P j))
    {w : ℂ}
    (hws : 0 < sCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) w)
    (hwt : 0 < tCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) w)
    (hwsum : sCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) w +
      tCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) w < lam) :
    w ∉ polyCurve (by omega : 3 ≤ m) P := by
  have hm3 : 3 ≤ m := by omega
  have hiff := SimpleGraph.isPlanarDrawing_iff.mp hP
  let v0 : Fin m := ⟨0, by omega⟩
  let v1 : Fin m := ⟨1, by omega⟩
  let vm : Fin m := ⟨m - 1, by omega⟩
  set O : ℂ := P v0; set A : ℂ := P vm; set B : ℂ := P v1
  let sCoord := sCoordOf O A B
  let tCoord := tCoordOf O A B
  have hsCoord_affine : ∀ (a b : ℝ) (z₁ z₂ : ℂ), a + b = 1 →
      sCoord (a • z₁ + b • z₂) = a * sCoord z₁ + b * sCoord z₂ := sCoordOf_affine O A B
  have htCoord_affine : ∀ (a b : ℝ) (z₁ z₂ : ℂ), a + b = 1 →
      tCoord (a • z₁ + b • z₂) = a * tCoord z₁ + b * tCoord z₂ := tCoordOf_affine O A B
  have hdecomp : ∀ z : ℂ, z = O + (sCoord z) • (A - O) + (tCoord z) • (B - O) :=
    fun z ↦ complex_basis_decomp hcr z
  have hcoords : ∀ {z : ℂ} {s t : ℝ}, z = O + s • (A - O) + t • (B - O) →
      sCoord z = s ∧ tCoord z = t := fun h ↦ by
    have ⟨h1, h2⟩ := complex_basis_coords_unique hcr h; exact ⟨h1.symm, h2.symm⟩
  have hadj01 : (polyCycleGraph m).Adj v0 v1 := by
    rw [polyCycleGraph_adj]
    exact ⟨by intro h; have := congrArg Fin.val h; simp [v0, v1] at this,
      Or.inl (by dsimp [v0, v1]; rw [Nat.mod_eq_of_lt (by omega)])⟩
  have hadj0m : (polyCycleGraph m).Adj v0 vm := by
    rw [polyCycleGraph_adj]
    refine ⟨by intro h; have := congrArg Fin.val h; simp [v0, vm] at this; omega, Or.inr ?_⟩
    dsimp [v0, vm]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  intro hw_p
  rcases (mem_polyCurve_iff hm3).mp hw_p with ⟨i, hi_seg⟩
  let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  change w ∈ segment ℝ (P i) (P j) at hi_seg
  have hij : (polyCycleGraph m).Adj i j := by
    rw [polyCycleGraph_adj]; refine ⟨?_, Or.inl rfl⟩
    intro h; have hv := congrArg Fin.val h; dsimp [j] at hv
    by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have heq : i.val + 1 = m := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hnot_inc0 : i ≠ v0 ∧ j ≠ v0 := by
    constructor
    · rintro rfl
      have hj1 : j = v1 := by ext; dsimp [j, v0, v1]; rw [Nat.mod_eq_of_lt (by omega)]
      rw [hj1] at hi_seg
      rcases hi_seg with ⟨r, u, _, _, hru, rfl⟩
      have hcomb : r • O + u • B = O + (0 : ℝ) • (A - O) + u • (B - O) := by
        have : r = 1 - u := by linarith
        rw [this]; module
      linarith [(hcoords hcomb).1]
    · intro hj0
      have him : i = vm := by
        have hv := congrArg Fin.val hj0; dsimp [j, v0] at hv
        by_cases h1 : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · ext; dsimp [vm]; omega
      rw [him, hj0] at hi_seg
      rcases hi_seg with ⟨r, u, _, _, hru, rfl⟩
      have hcomb : r • A + u • O = O + r • (A - O) + (0 : ℝ) • (B - O) := by
        have : u = 1 - r := by linarith
        rw [this]; module
      linarith [(hcoords hcomb).2]
  have hex_end : ∃ u v : Fin m, (polyCycleGraph m).Adj u v ∧ u ≠ v0 ∧ v ≠ v0 ∧
      w ∈ segment ℝ (P u) (P v) ∧ sCoord (P u) + tCoord (P u) < lam := by
    rcases hi_seg with ⟨r, u, hr, hu, hru, hcomb⟩
    have hsum_w : sCoord w + tCoord w =
        r * (sCoord (P i) + tCoord (P i)) + u * (sCoord (P j) + tCoord (P j)) := by
      rw [← hcomb, hsCoord_affine r u (P i) (P j) hru,
        htCoord_affine r u (P i) (P j) hru]; ring
    by_cases hle_i : sCoord (P i) + tCoord (P i) < lam
    · exact ⟨i, j, hij, hnot_inc0.1, hnot_inc0.2, ⟨r, u, hr, hu, hru, hcomb⟩, hle_i⟩
    · push Not at hle_i
      have hlt_j : sCoord (P j) + tCoord (P j) < lam := by nlinarith
      exact ⟨j, i, hij.symm, hnot_inc0.2, hnot_inc0.1,
        segment_symm ℝ (P i) (P j) ▸ ⟨r, u, hr, hu, hru, hcomb⟩, hlt_j⟩
  obtain ⟨u, v, huv, hu0, hv0, hw_uv, hu_lt⟩ := hex_end
  have hu_neg : sCoord (P u) < 0 ∨ tCoord (P u) < 0 := by
    by_contra hnn; push Not at hnn
    by_cases hu1 : u = v1
    · subst hu1
      have h1 : B = O + (0 : ℝ) • (A - O) + (1 : ℝ) • (B - O) := by simp
      obtain ⟨hs, ht⟩ := hcoords h1; linarith
    · by_cases hum : u = vm
      · subst hum
        have h1 : A = O + (1 : ℝ) • (A - O) + (0 : ℝ) • (B - O) := by simp
        obtain ⟨hs, ht⟩ := hcoords h1; linarith
      · linarith [hmin_slice u hu0 hu1 hum hnn.1 hnn.2]
  let τs : ℝ := if sCoord (P u) < 0 then sCoord w / (sCoord w - sCoord (P u)) else 2
  let τt : ℝ := if tCoord (P u) < 0 then tCoord w / (tCoord w - tCoord (P u)) else 2
  set τ : ℝ := min τs τt
  have hτ_pos : 0 < τ := by
    refine lt_min ?_ ?_
    · dsimp only [τs]; split_ifs with h
      · exact div_pos hws (by linarith)
      · norm_num
    · dsimp only [τt]; split_ifs with h
      · exact div_pos hwt (by linarith)
      · norm_num
  have hτ_lt1 : τ < 1 := by
    rcases hu_neg with h | h
    · refine lt_of_le_of_lt (min_le_left _ _) ?_
      dsimp only [τs]; simp only [h, ↓reduceIte]; rw [div_lt_one (by linarith)]; linarith
    · refine lt_of_le_of_lt (min_le_right _ _) ?_
      dsimp only [τt]; simp only [h, ↓reduceIte]; rw [div_lt_one (by linarith)]; linarith
  set q : ℂ := (1 - τ) • w + τ • P u
  have hq_s_nn : 0 ≤ sCoord q := by
    rw [hsCoord_affine (1 - τ) τ w (P u) (by ring)]
    by_cases h : sCoord (P u) < 0
    · have hle : τ ≤ sCoord w / (sCoord w - sCoord (P u)) := by
        have hle' : τ ≤ τs := min_le_left τs τt
        dsimp only [τs] at hle'; simpa only [h, ↓reduceIte] using hle'
      have hmul := (le_div_iff₀ (show 0 < sCoord w - sCoord (P u) by linarith)).mp hle
      linarith
    · push Not at h; nlinarith
  have hq_t_nn : 0 ≤ tCoord q := by
    rw [htCoord_affine (1 - τ) τ w (P u) (by ring)]
    by_cases h : tCoord (P u) < 0
    · have hle : τ ≤ tCoord w / (tCoord w - tCoord (P u)) := by
        have hle' : τ ≤ τt := min_le_right τs τt
        dsimp only [τt] at hle'; simpa only [h, ↓reduceIte] using hle'
      have hmul := (le_div_iff₀ (show 0 < tCoord w - tCoord (P u) by linarith)).mp hle
      linarith
    · push Not at h; nlinarith
  have hq_sum_lt : sCoord q + tCoord q < 1 := by
    rw [hsCoord_affine (1 - τ) τ w (P u) (by ring),
      htCoord_affine (1 - τ) τ w (P u) (by ring)]
    nlinarith
  have hq_zero : sCoord q = 0 ∨ tCoord q = 0 := by
    rcases le_total τs τt with hle | hge
    · left
      have hτ_eq : τ = τs := min_eq_left hle
      have hs_neg : sCoord (P u) < 0 := by
        by_contra hnn; dsimp only [τs] at hτ_eq; simp only [hnn, ↓reduceIte] at hτ_eq; linarith
      dsimp only [τs] at hτ_eq; simp only [hs_neg, ↓reduceIte] at hτ_eq
      rw [hsCoord_affine (1 - τ) τ w (P u) (by ring), hτ_eq]
      field_simp [show sCoord w - sCoord (P u) ≠ 0 by linarith]; ring
    · right
      have hτ_eq : τ = τt := min_eq_right hge
      have ht_neg : tCoord (P u) < 0 := by
        by_contra hnn; dsimp only [τt] at hτ_eq; simp only [hnn, ↓reduceIte] at hτ_eq; linarith
      dsimp only [τt] at hτ_eq; simp only [ht_neg, ↓reduceIte] at hτ_eq
      rw [htCoord_affine (1 - τ) τ w (P u) (by ring), hτ_eq]
      field_simp [show tCoord w - tCoord (P u) ≠ 0 by linarith]; ring
  have hq_uv : q ∈ segment ℝ (P u) (P v) :=
    (convex_segment (P u) (P v)) hw_uv (left_mem_segment ℝ _ _) (by linarith) hτ_pos.le (by ring)
  have hq_ne_u : q ≠ P u := fun h ↦ by
    rw [h] at hq_s_nn hq_t_nn; rcases hu_neg with h1 | h1 <;> linarith
  have hno_hit_side : ∀ {eEnd : Fin m}, (polyCycleGraph m).Adj v0 eEnd →
      q ∈ segment ℝ O (P eEnd) → q ≠ P eEnd → False := by
    intro eEnd h0e hq_0e hq_ne_e
    have hne_s : s(u, v) ≠ s(v0, eEnd) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hu0 rfl
      · exact hv0 rfl
    have hq_ne_0 : q ≠ O := fun h ↦ by
      rw [h] at hq_uv
      have hopen := mem_openSegment_of_mem_segment_of_ne hq_uv
        (hiff.1.ne hu0.symm) (hiff.1.ne hv0.symm)
      rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hopen
      exact hiff.2.2.2.1 huv v0 hopen
    have hq_open_0e := mem_openSegment_of_mem_segment_of_ne hq_0e hq_ne_0 hq_ne_e
    by_cases hqv : q = P v
    · rw [hqv, ← SimpleGraph.segment_image_Ioo_eq_openSegment] at hq_open_0e
      exact hiff.2.2.2.1 h0e v hq_open_0e
    · have hq_open_uv := mem_openSegment_of_mem_segment_of_ne hq_uv hq_ne_u hqv
      rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hq_open_0e hq_open_uv
      exact Set.disjoint_left.mp (hiff.2.2.2.2 huv h0e hne_s) hq_open_uv hq_open_0e
  rcases hq_zero with hs0 | ht0
  · have hq_eq : q = O + (tCoord q) • (B - O) := by
      have := hdecomp q; rw [hs0, zero_smul, add_zero] at this; exact this
    have hq_0B : q ∈ segment ℝ O B :=
      ⟨1 - tCoord q, tCoord q, by linarith, hq_t_nn, by ring,
        by calc (1 - tCoord q) • O + (tCoord q) • B = O + (tCoord q) • (B - O) := by module
          _ = q := hq_eq.symm⟩
    have hq_ne_B : q ≠ B := fun h ↦ by
      have h1 : B = O + (0 : ℝ) • (A - O) + (1 : ℝ) • (B - O) := by simp
      obtain ⟨hB1, hB2⟩ := hcoords h1; rw [h] at hq_sum_lt; linarith
    exact hno_hit_side hadj01 hq_0B hq_ne_B
  · have hq_eq : q = O + (sCoord q) • (A - O) := by
      have := hdecomp q; rw [ht0, zero_smul, add_zero] at this; exact this
    have hq_0A : q ∈ segment ℝ O A :=
      ⟨1 - sCoord q, sCoord q, by linarith, hq_s_nn, by ring,
        by calc (1 - sCoord q) • O + (sCoord q) • A = O + (sCoord q) • (A - O) := by module
          _ = q := hq_eq.symm⟩
    have hq_ne_A : q ≠ A := fun h ↦ by
      have h1 : A = O + (1 : ℝ) • (A - O) + (0 : ℝ) • (B - O) := by simp
      obtain ⟨hA1, hA2⟩ := hcoords h1; rw [h] at hq_sum_lt; linarith
    exact hno_hit_side hadj0m hq_0A hq_ne_A

/-- Helper 2 for interior-diagonal existence: when no non-neighbor vertex lies in the closed
triangle `△(O, A, B)`, the open segment `openSegment ℝ A B` is disjoint from `polyCurve`. -/
private lemma lexMin_disjoint_openSegment_AB {m : ℕ} (hm : 4 ≤ m) {P : Fin m → ℂ}
    (hP : (polyCycleGraph m).IsPlanarDrawing P (fun u v _ ↦ _root_.Path.segment (P u) (P v)))
    (hcr : SimpleGraph.cross2D (P ⟨m - 1, by omega⟩ - P ⟨0, by omega⟩)
      (P ⟨1, by omega⟩ - P ⟨0, by omega⟩) ≠ 0)
    (hno_in : ∀ j : Fin m, j ≠ ⟨0, by omega⟩ → j ≠ ⟨1, by omega⟩ → j ≠ ⟨m - 1, by omega⟩ →
      0 ≤ sCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) (P j) →
      0 ≤ tCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) (P j) →
      1 < sCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) (P j) +
        tCoordOf (P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩) (P j)) :
    Disjoint (openSegment ℝ (P ⟨m - 1, by omega⟩) (P ⟨1, by omega⟩))
      (polyCurve (by omega : 3 ≤ m) P) := by
  have hm3 : 3 ≤ m := by omega
  have hiff := SimpleGraph.isPlanarDrawing_iff.mp hP
  let v0 : Fin m := ⟨0, by omega⟩
  let v1 : Fin m := ⟨1, by omega⟩
  let vm : Fin m := ⟨m - 1, by omega⟩
  set O : ℂ := P v0; set A : ℂ := P vm; set B : ℂ := P v1
  let sCoord := sCoordOf O A B
  let tCoord := tCoordOf O A B
  have hsCoord_affine : ∀ (a b : ℝ) (z₁ z₂ : ℂ), a + b = 1 →
      sCoord (a • z₁ + b • z₂) = a * sCoord z₁ + b * sCoord z₂ := sCoordOf_affine O A B
  have htCoord_affine : ∀ (a b : ℝ) (z₁ z₂ : ℂ), a + b = 1 →
      tCoord (a • z₁ + b • z₂) = a * tCoord z₁ + b * tCoord z₂ := tCoordOf_affine O A B
  have hdecomp : ∀ z : ℂ, z = O + (sCoord z) • (A - O) + (tCoord z) • (B - O) :=
    fun z ↦ complex_basis_decomp hcr z
  have hcoords : ∀ {z : ℂ} {s t : ℝ}, z = O + s • (A - O) + t • (B - O) →
      sCoord z = s ∧ tCoord z = t := fun h ↦ by
    have ⟨h1, h2⟩ := complex_basis_coords_unique hcr h; exact ⟨h1.symm, h2.symm⟩
  have hne_1m : v1 ≠ vm := by intro h; have := congrArg Fin.val h; simp [v1, vm] at this; omega
  have hmin_slice : ∀ j : Fin m, j ≠ v0 → j ≠ v1 → j ≠ vm →
      0 ≤ sCoord (P j) → 0 ≤ tCoord (P j) → 1 ≤ sCoord (P j) + tCoord (P j) :=
    fun j h0 h1 hm' hs ht ↦ (hno_in j h0 h1 hm' hs ht).le
  rw [Set.disjoint_left]
  rintro w ⟨r, u, hr, hu, hru, rfl⟩ hw_p
  have hA1 : sCoord A = 1 ∧ tCoord A = 0 := hcoords (by simp)
  have hB1 : sCoord B = 0 ∧ tCoord B = 1 := hcoords (by simp)
  have hws : sCoord (r • A + u • B) = r := by
    rw [hsCoord_affine r u A B hru, hA1.1, hB1.1]; ring
  have hwt : tCoord (r • A + u • B) = u := by
    rw [htCoord_affine r u A B hru, hA1.2, hB1.2]; ring
  rcases (mem_polyCurve_iff hm3).mp hw_p with ⟨i, hi_seg⟩
  let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  change r • A + u • B ∈ segment ℝ (P i) (P j) at hi_seg
  have hij : (polyCycleGraph m).Adj i j := by
    rw [polyCycleGraph_adj]; refine ⟨?_, Or.inl rfl⟩
    intro h; have hv := congrArg Fin.val h; dsimp [j] at hv
    by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have heq : i.val + 1 = m := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hne_end : ∀ k : Fin m, P k ≠ r • A + u • B := fun k hk ↦ by
    have hk0 : k ≠ v0 := fun h ↦ by
      rw [h] at hk; have hO0 : sCoord O = 0 ∧ tCoord O = 0 := hcoords (by simp)
      rw [← hk] at hws; linarith
    have hk1 : k ≠ v1 := fun h ↦ by rw [h] at hk; rw [← hk] at hws; linarith
    have hkm : k ≠ vm := fun h ↦ by rw [h] at hk; rw [← hk] at hwt; linarith
    have hno_in' : ∀ q : Fin m, q ≠ v0 → q ≠ v1 → q ≠ vm →
        0 ≤ sCoord (P q) → 0 ≤ tCoord (P q) → 1 < sCoord (P q) + tCoord (P q) := hno_in
    have hlt := hno_in' k hk0 hk1 hkm (by rw [hk, hws]; linarith) (by rw [hk, hwt]; linarith)
    rw [hk, hws, hwt] at hlt; linarith
  have hopen_ij := mem_openSegment_of_mem_segment_of_ne hi_seg (hne_end i).symm (hne_end j).symm
  rcases hopen_ij with ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩
  have hsum_ij : a * (sCoord (P i) + tCoord (P i)) + b * (sCoord (P j) + tCoord (P j)) = 1 := by
    have := congrArg (fun z ↦ sCoord z + tCoord z) hcomb
    rw [hsCoord_affine a b (P i) (P j) hab, htCoord_affine a b (P i) (P j) hab,
      hws, hwt, hru] at this
    linarith
  have hstep_pt : ∀ (q : ℂ), q ∈ segment ℝ (P i) (P j) → sCoord q + tCoord q < 1 → False := by
    intro q hq_seg hq_lt
    set ε : ℝ := min (1 / 2) (min (r / (2 * (|sCoord q - r| + 1)))
      (u / (2 * (|tCoord q - u| + 1))))
    have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hε_le : ε ≤ 1 / 2 := min_le_left _ _
    set w' : ℂ := (1 - ε) • (r • A + u • B) + ε • q
    have hw'_seg : w' ∈ polyCurve hm3 P :=
      segment_subset_polyCurve hm3 hij
        ((convex_segment (P i) (P j)) hi_seg hq_seg (by linarith) hε_pos.le (by ring))
    have hw'_s : 0 < sCoord w' := by
      rw [hsCoord_affine (1 - ε) ε _ q (by ring), hws]
      have h1 : ε ≤ r / (2 * (|sCoord q - r| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have hmul : ε * (|sCoord q - r| + 1) ≤ r / 2 := by
        have := (le_div_iff₀ (show 0 < 2 * (|sCoord q - r| + 1) by positivity)).mp h1; linarith
      have habs : -(sCoord q - r) ≤ |sCoord q - r| := neg_le_abs _
      nlinarith [hmul, habs, hε_pos, hr]
    have hw'_t : 0 < tCoord w' := by
      rw [htCoord_affine (1 - ε) ε _ q (by ring), hwt]
      have h1 : ε ≤ u / (2 * (|tCoord q - u| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hmul : ε * (|tCoord q - u| + 1) ≤ u / 2 := by
        have := (le_div_iff₀ (show 0 < 2 * (|tCoord q - u| + 1) by positivity)).mp h1; linarith
      have habs : -(tCoord q - u) ≤ |tCoord q - u| := neg_le_abs _
      nlinarith [hmul, habs, hε_pos, hu]
    have hw'_sum : sCoord w' + tCoord w' < 1 := by
      rw [hsCoord_affine (1 - ε) ε _ q (by ring),
        htCoord_affine (1 - ε) ε _ q (by ring), hws, hwt]
      nlinarith [hq_lt, hru, hε_pos]
    exact lexMin_no_edge_hits_slice hm hP hcr one_pos le_rfl hmin_slice hw'_s hw'_t hw'_sum hw'_seg
  by_cases hlt_i : sCoord (P i) + tCoord (P i) < 1
  · exact hstep_pt (P i) (left_mem_segment ℝ _ _) hlt_i
  · push Not at hlt_i
    by_cases hlt_j : sCoord (P j) + tCoord (P j) < 1
    · exact hstep_pt (P j) (right_mem_segment ℝ _ _) hlt_j
    · push Not at hlt_j
      have hsi_eq : sCoord (P i) + tCoord (P i) = 1 := by nlinarith [hsum_ij, ha_pos, hb_pos, hab]
      have hsj_eq : sCoord (P j) + tCoord (P j) = 1 := by nlinarith [hsum_ij, ha_pos, hb_pos, hab]
      have hnot_open_s : ∀ k : Fin m, sCoord (P k) + tCoord (P k) = 1 →
          sCoord (P k) ≤ 0 ∨ 1 ≤ sCoord (P k) := fun k hk_sum ↦ by
        by_contra hmid; push Not at hmid
        have hk0 : k ≠ v0 := fun h ↦ by
          rw [h] at hk_sum; have hO0 : sCoord O = 0 ∧ tCoord O = 0 := hcoords (by simp); linarith
        have hk1 : k ≠ v1 := fun h ↦ by rw [h] at hmid; linarith
        have hkm : k ≠ vm := fun h ↦ by rw [h] at hmid; linarith
        linarith [hno_in k hk0 hk1 hkm hmid.1.le (by linarith)]
      have hcol : ∀ k : Fin m, sCoord (P k) + tCoord (P k) = 1 →
          P k = (sCoord (P k)) • A + (1 - sCoord (P k)) • B := fun k hks ↦ by
        have hdec := hdecomp (P k)
        rw [show tCoord (P k) = 1 - sCoord (P k) by linarith] at hdec
        calc P k = O + (sCoord (P k)) • (A - O) + (1 - sCoord (P k)) • (B - O) := hdec
          _ = (sCoord (P k)) • A + (1 - sCoord (P k)) • B := by module
      have hlin_s : a * sCoord (P i) + b * sCoord (P j) = r := by
        have := congrArg sCoord hcomb; rw [hsCoord_affine a b (P i) (P j) hab, hws] at this
        exact this
      have hsplit : (sCoord (P i) ≤ 0 ∧ 1 ≤ sCoord (P j)) ∨
          (1 ≤ sCoord (P i) ∧ sCoord (P j) ≤ 0) := by
        rcases hnot_open_s i hsi_eq with hi0 | hi1 <;> rcases hnot_open_s j hsj_eq with hj0 | hj1
        · nlinarith [hlin_s, ha_pos, hb_pos, hr]
        · exact Or.inl ⟨hi0, hj1⟩
        · exact Or.inr ⟨hi1, hj0⟩
        · nlinarith [hlin_s, ha_pos, hb_pos, hr, hu, hru]
      have hnot_adj_1m : ¬ (polyCycleGraph m).Adj v1 vm := by
        rw [polyCycleGraph_adj]; rintro ⟨_, h1 | h2⟩
        · dsimp [v1, vm] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · dsimp [v1, vm] at h2; rw [show m - 1 + 1 = m by omega, Nat.mod_self] at h2; omega
      have hAB_seg : A ∈ segment ℝ (P i) (P j) ∧ B ∈ segment ℝ (P i) (P j) := by
        have hPi := hcol i hsi_eq; have hPj := hcol j hsj_eq
        have hseg_val : ∀ {x₁ x₂ c : ℝ} (p₁ p₂ : ℂ), p₁ = x₁ • A + (1 - x₁) • B →
            p₂ = x₂ • A + (1 - x₂) • B → x₁ ≤ c → c ≤ x₂ → x₁ < x₂ →
            c • A + (1 - c) • B ∈ segment ℝ p₁ p₂ := by
          intro x₁ x₂ c p₁ p₂ hp₁ hp₂ h1 h2 hlt
          have hden : 0 < x₂ - x₁ := by linarith
          refine ⟨(x₂ - c) / (x₂ - x₁), (c - x₁) / (x₂ - x₁), by positivity, by positivity,
            by field_simp [hden.ne']; ring, ?_⟩
          rw [hp₁, hp₂]
          have hA_eq : (x₂ - c) / (x₂ - x₁) * x₁ + (c - x₁) / (x₂ - x₁) * x₂ = c := by
            field_simp [hden.ne']; ring
          have hB_eq : (x₂ - c) / (x₂ - x₁) * (1 - x₁) + (c - x₁) / (x₂ - x₁) * (1 - x₂) = 1 - c :=
            by field_simp [hden.ne']; ring
          calc _ = ((x₂ - c) / (x₂ - x₁) * x₁ + (c - x₁) / (x₂ - x₁) * x₂) • A +
                ((x₂ - c) / (x₂ - x₁) * (1 - x₁) + (c - x₁) / (x₂ - x₁) * (1 - x₂)) • B := by module
            _ = c • A + (1 - c) • B := by rw [hA_eq, hB_eq]
        rcases hsplit with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
        · exact ⟨by simpa using hseg_val (P i) (P j) hPi hPj (by linarith) hj1 (by linarith),
            by simpa using hseg_val (P i) (P j) hPi hPj hi0 (by linarith) (by linarith)⟩
        · rw [segment_symm ℝ (P i) (P j)]
          exact ⟨by simpa using hseg_val (P j) (P i) hPj hPi (by linarith) hi1 (by linarith),
            by simpa using hseg_val (P j) (P i) hPj hPi hj0 (by linarith) (by linarith)⟩
      have hcheck : ∀ wv : Fin m, P wv ∈ segment ℝ (P i) (P j) → wv = i ∨ wv = j := fun wv hwv ↦ by
        by_cases hwi : wv = i
        · exact Or.inl hwi
        · by_cases hwj : wv = j
          · exact Or.inr hwj
          · exfalso
            have hopen := mem_openSegment_of_mem_segment_of_ne hwv (hiff.1.ne hwi) (hiff.1.ne hwj)
            rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hopen
            exact hiff.2.2.2.1 hij wv hopen
      rcases hcheck vm hAB_seg.1 with hvm | hvm <;> rcases hcheck v1 hAB_seg.2 with hv1 | hv1
      · exact hne_1m (hv1.trans hvm.symm)
      · exact hnot_adj_1m (hv1 ▸ hvm ▸ hij.symm)
      · exact hnot_adj_1m (hv1 ▸ hvm ▸ hij)
      · exact hne_1m (hv1.trans hvm.symm)

/-- Helper: every simple `m`-gon (`m ≥ 4`) whose vertex `0` is lexicographically minimal
`(Re, Im)` admits an interior diagonal. -/
private lemma exists_interior_diagonal_of_lexMin {m : ℕ} (hm : 4 ≤ m) {P : Fin m → ℂ}
    (hP : (polyCycleGraph m).IsPlanarDrawing P (fun u v _ ↦ _root_.Path.segment (P u) (P v)))
    (hmin : ∀ i : Fin m, i ≠ ⟨0, by omega⟩ →
      (P ⟨0, by omega⟩).re < (P i).re ∨
      ((P ⟨0, by omega⟩).re = (P i).re ∧ (P ⟨0, by omega⟩).im < (P i).im)) :
    ∃ a b : Fin m, a ≠ b ∧ ¬ (polyCycleGraph m).Adj a b ∧
      openSegment ℝ (P a) (P b) ⊆ TauCeti.jordanInside (polyCurve (by omega) P) := by
  have hm3 : 3 ≤ m := by omega
  have hiff := SimpleGraph.isPlanarDrawing_iff.mp hP
  have hJ := isJordanCurve_polyCurve hm3 hP
  let v0 : Fin m := ⟨0, by omega⟩
  let v1 : Fin m := ⟨1, by omega⟩
  let vm : Fin m := ⟨m - 1, by omega⟩
  set O : ℂ := P v0
  set A : ℂ := P vm
  set B : ℂ := P v1
  have hadj01 : (polyCycleGraph m).Adj v0 v1 := by
    rw [polyCycleGraph_adj]
    exact ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega,
      Or.inl (by dsimp [v0, v1]; rw [Nat.mod_eq_of_lt (by omega)])⟩
  have hadj0m : (polyCycleGraph m).Adj v0 vm := by
    rw [polyCycleGraph_adj]
    refine ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, vm] at this; omega, Or.inr ?_⟩
    dsimp [v0, vm]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  have hne_01 : v1 ≠ v0 := hadj01.ne.symm
  have hne_0m : vm ≠ v0 := hadj0m.ne.symm
  have hne_1m : v1 ≠ vm := by intro h; have := congrArg Fin.val h; dsimp [v1, vm] at this; omega
  -- 1. `cross2D (A - O) (B - O) ≠ 0` because both `A - O` and `B - O` lie in the strict lex-right
  -- half-plane and neither lies on the open segment to the other.
  have hcr : SimpleGraph.cross2D (A - O) (B - O) ≠ 0 := by
    intro h0
    have hAO_ne : A - O ≠ 0 := sub_ne_zero.mpr (hiff.1.ne hne_0m)
    obtain ⟨t, ht⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul hAO_ne).mp h0
    have ht_pos : 0 < t := by
      have hmin' : ∀ i : Fin m, i ≠ v0 →
          O.re < (P i).re ∨ (O.re = (P i).re ∧ O.im < (P i).im) := hmin
      rcases hmin' vm hne_0m with hA_re | ⟨hA_re, hA_im⟩ <;>
      rcases hmin' v1 hne_01 with hB_re | ⟨hB_re, hB_im⟩
      · have hre := congrArg Complex.re ht
        simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul] at hre
        nlinarith
      · have hre := congrArg Complex.re ht
        simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul] at hre
        have ht0 : t = 0 := by nlinarith
        rw [ht0, zero_smul] at ht; exact absurd (sub_eq_zero.mp ht) (hiff.1.ne hne_01)
      · have hre := congrArg Complex.re ht
        simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul] at hre
        have : A.re = O.re := hA_re.symm
        have : O.re < B.re := hB_re
        nlinarith
      · have him := congrArg Complex.im ht
        simp only [Complex.sub_im, Complex.smul_im, smul_eq_mul] at him
        nlinarith
    rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hmem : B ∈ openSegment ℝ O A := ⟨1 - t, t, by linarith, ht_pos, by ring, by
        calc (1 - t) • O + t • A = O + t • (A - O) := by module
          _ = O + (B - O) := by rw [← ht]
          _ = B := by abel⟩
      rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hmem
      exact hiff.2.2.2.1 hadj0m v1 hmem
    · simp only [one_smul] at ht
      exact hne_1m (hiff.1 (sub_left_inj.mp ht))
    · have hmem : A ∈ openSegment ℝ O B := ⟨1 - 1 / t, 1 / t,
        sub_pos.mpr ((div_lt_one ht_pos).mpr ht1), by positivity, by ring, by
        have ht_ne : t ≠ 0 := ht_pos.ne'
        calc (1 - 1 / t) • O + (1 / t) • B = O + (1 / t) • (B - O) := by module
          _ = O + (1 / t) • (t • (A - O)) := by rw [ht]
          _ = O + ((1 / t) * t) • (A - O) := by rw [smul_smul]
          _ = O + (A - O) := by rw [one_div_mul_cancel ht_ne, one_smul]
          _ = A := by abel⟩
      rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hmem
      exact hiff.2.2.2.1 hadj01 vm hmem
  -- Exact affine coordinates `s(z), t(z)` in basis `(A - O, B - O)`:
  let sCoord := sCoordOf O A B
  let tCoord := tCoordOf O A B
  have hdecomp : ∀ z : ℂ, z = O + (sCoord z) • (A - O) + (tCoord z) • (B - O) :=
    fun z ↦ complex_basis_decomp hcr z
  have hcoords : ∀ {z : ℂ} {s t : ℝ}, z = O + s • (A - O) + t • (B - O) →
      sCoord z = s ∧ tCoord z = t := fun h ↦ by
    have ⟨h1, h2⟩ := complex_basis_coords_unique hcr h
    exact ⟨h1.symm, h2.symm⟩
  -- 2. Every point of `polyCurve hm3 P` has `Re ≥ O.re`!
  have hpoly_re : ∀ z ∈ polyCurve hm3 P, O.re ≤ z.re := by
    intro z hz
    rcases (mem_polyCurve_iff hm3).mp hz with ⟨i, a, b, ha, hb, hab, rfl⟩
    have hre_ge : ∀ k : Fin m, O.re ≤ (P k).re := fun k ↦ by
      by_cases hk0 : k = v0
      · rw [hk0]
      · have hmin' : O.re < (P k).re ∨ (O.re = (P k).re ∧ O.im < (P k).im) := hmin k hk0
        rcases hmin' with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hre_ge i) ha
    have h2 := mul_le_mul_of_nonneg_left (hre_ge ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) hb
    calc O.re = (a + b) * O.re := by rw [hab, one_mul]
      _ = a * O.re + b * O.re := by ring
      _ ≤ a * (P i).re + b * (P ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).re := add_le_add h1 h2
  -- 3. Small open cone `U_in = ball O δ ∩ {sCoord > 0, tCoord > 0}` lies in `jordanInside`!
  let Other : Set ℂ := ⋃ i : {i : Fin m // i ≠ v0 ∧ i ≠ vm},
    segment ℝ (P i.1) (P ⟨(i.1.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
  have hOther_closed : IsClosed Other :=
    isClosed_iUnion_of_finite fun _ ↦ by
      rw [← convexHull_pair]; exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).isClosed
  have hO_not_Other : O ∉ Other := by
    intro hmem; rw [Set.mem_iUnion] at hmem
    rcases hmem with ⟨⟨i, hi0, him⟩, hseg⟩
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hij : (polyCycleGraph m).Adj i j := by
      rw [polyCycleGraph_adj]
      refine ⟨?_, Or.inl rfl⟩
      intro h; have hv := congrArg Fin.val h; dsimp [j] at hv
      by_cases h1 : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have heq : i.val + 1 = m := by omega
        rw [heq, Nat.mod_self] at hv; omega
    have hj0 : j ≠ v0 := by
      intro h; have hv := congrArg Fin.val h; dsimp [j, v0] at hv
      by_cases h1 : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · exact him (Fin.ext (by dsimp [vm]; omega))
    have hopen := mem_openSegment_of_mem_segment_of_ne hseg
      (hiff.1.ne hi0.symm) (hiff.1.ne hj0.symm)
    rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hopen
    exact hiff.2.2.2.1 hij v0 hopen
  obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hOther_closed.isOpen_compl O hO_not_Other
  set δ : ℝ := min δ₀ (min ‖A - O‖ ‖B - O‖)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos
    (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr (hiff.1.ne hne_0m)))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hiff.1.ne hne_01))))
  -- Inside `ball O δ`, `polyCurve hm3 P` equals `(segment O A ∪ segment O B) ∩ ball O δ`!
  have hpoly_ball : ∀ z ∈ Metric.ball O δ, z ∈ polyCurve hm3 P ↔
      (0 ≤ sCoord z ∧ tCoord z = 0) ∨ (sCoord z = 0 ∧ 0 ≤ tCoord z) := by
    intro z hz_ball
    have hz_δ₀ : z ∈ Metric.ball O δ₀ := Metric.ball_subset_ball (min_le_left _ _) hz_ball
    have hz_norm : ‖z - O‖ < δ := by simpa [Metric.mem_ball, Complex.dist_eq] using hz_ball
    constructor
    · intro hz_p
      rcases (mem_polyCurve_iff hm3).mp hz_p with ⟨i, hi_seg⟩
      by_cases hi0 : i = v0
      · subst hi0
        have hv1 : (⟨(v0.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = v1 := by
          ext; dsimp [v0, v1]; rw [Nat.mod_eq_of_lt (by omega)]
        rw [hv1] at hi_seg
        rcases hi_seg with ⟨r, u, hr, hu, hru, rfl⟩
        have hcomb : r • O + u • B = O + (0 : ℝ) • (A - O) + u • (B - O) := by
          have : r = 1 - u := by linarith
          rw [this]; module
        obtain ⟨hs, ht⟩ := hcoords hcomb
        exact Or.inr ⟨hs, ht.symm ▸ hu⟩
      · by_cases him : i = vm
        · subst him
          have hv0 : (⟨(vm.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = v0 := by
            ext; dsimp [vm, v0]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
          rw [hv0, segment_symm] at hi_seg
          rcases hi_seg with ⟨r, u, hr, hu, hru, rfl⟩
          have hcomb : r • O + u • A = O + u • (A - O) + (0 : ℝ) • (B - O) := by
            have : r = 1 - u := by linarith
            rw [this]; module
          obtain ⟨hs, ht⟩ := hcoords hcomb
          exact Or.inl ⟨hs.symm ▸ hu, ht⟩
        · exact absurd (Set.mem_iUnion.mpr ⟨⟨i, hi0, him⟩, hi_seg⟩) (hball₀ hz_δ₀)
    · rintro (⟨hs, ht⟩ | ⟨hs, ht⟩)
      · have hz_eq : z = O + (sCoord z) • (A - O) := by
          have := hdecomp z; rw [ht, zero_smul, add_zero] at this; exact this
        have hs1 : sCoord z ≤ 1 := by
          have hnorm : sCoord z * ‖A - O‖ < ‖A - O‖ := by
            have : ‖z - O‖ = sCoord z * ‖A - O‖ := by
              conv_lhs => rw [hz_eq]
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
            have hle : δ ≤ ‖A - O‖ := (min_le_right _ _).trans (min_le_left _ _)
            linarith
          have hAO_pos : 0 < ‖A - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hiff.1.ne hne_0m))
          nlinarith
        apply segment_subset_polyCurve hm3 hadj0m
        exact ⟨1 - sCoord z, sCoord z, by linarith, hs, by ring,
          by calc (1 - sCoord z) • O + (sCoord z) • A = O + (sCoord z) • (A - O) := by module
            _ = z := hz_eq.symm⟩
      · have hz_eq : z = O + (tCoord z) • (B - O) := by
          have := hdecomp z; rw [hs, zero_smul, add_zero] at this; exact this
        have ht1 : tCoord z ≤ 1 := by
          have hnorm : tCoord z * ‖B - O‖ < ‖B - O‖ := by
            have : ‖z - O‖ = tCoord z * ‖B - O‖ := by
              conv_lhs => rw [hz_eq]
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
            have hle : δ ≤ ‖B - O‖ := (min_le_right _ _).trans (min_le_right _ _)
            linarith
          have hBO_pos : 0 < ‖B - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hiff.1.ne hne_01))
          nlinarith
        apply segment_subset_polyCurve hm3 hadj01
        exact ⟨1 - tCoord z, tCoord z, by linarith, ht, by ring,
          by calc (1 - tCoord z) • O + (tCoord z) • B = O + (tCoord z) • (B - O) := by module
            _ = z := hz_eq.symm⟩
  -- Leftward ray `{O - (r : ℂ) | δ / 2 ≤ r}` lies in `jordanOutside`!
  have hleft_out : O - ((δ / 2 : ℝ) : ℂ) ∈ TauCeti.jordanOutside (polyCurve hm3 P) := by
    let ray : Set ℂ := (fun r : ℝ ↦ O - (r : ℂ)) '' Set.Ici (δ / 2)
    have hpre : IsPreconnected ray :=
      isPreconnected_Ici.image _ (continuous_const.sub Complex.continuous_ofReal).continuousOn
    have hdisj : Disjoint ray (polyCurve hm3 P) := by
      rw [Set.disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ hz_p
      have hre := hpoly_re _ hz_p
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      have : δ / 2 ≤ r := hr
      linarith
    rcases hJ.subset_jordanInside_or_jordanOutside hpre hdisj with hin | hout
    · exfalso
      obtain ⟨R, hR⟩ := hJ.isCompact_filledHull.isBounded.subset_closedBall O
      set r0 : ℝ := max (δ / 2) (R + 1)
      have hmem : O - (r0 : ℂ) ∈ TauCeti.filledHull (polyCurve hm3 P) :=
        TauCeti.jordanInside_subset_filledHull _ (hin ⟨r0, le_max_left _ _, rfl⟩)
      have hdist := Metric.mem_closedBall.mp (hR hmem)
      rw [Complex.dist_eq, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le (half_pos hδ_pos) (le_max_left _ _))] at hdist
      linarith [le_max_right (δ / 2) (R + 1)]
    · exact hout ⟨δ / 2, le_rfl, rfl⟩
  -- Convexity helper for `sCoord` and `tCoord` (both are affine maps!):
  have hsCoord_affine : ∀ (a b : ℝ) (z₁ z₂ : ℂ), a + b = 1 →
      sCoord (a • z₁ + b • z₂) = a * sCoord z₁ + b * sCoord z₂ := sCoordOf_affine O A B
  have htCoord_affine : ∀ (a b : ℝ) (z₁ z₂ : ℂ), a + b = 1 →
      tCoord (a • z₁ + b • z₂) = a * tCoord z₁ + b * tCoord z₂ := tCoordOf_affine O A B
  -- `U_out = H₁ ∪ H₂` (`{z ∈ ball O δ | sCoord z < 0} ∪ {z ∈ ball O δ | tCoord z < 0}`) is
  -- connected, disjoint from `polyCurve`, and contains `O - δ/2 ∈ jordanOutside`.
  let H₁ : Set ℂ := {z ∈ Metric.ball O δ | sCoord z < 0}
  let H₂ : Set ℂ := {z ∈ Metric.ball O δ | tCoord z < 0}
  have hH₁_cv : Convex ℝ H₁ := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦
    ⟨(convex_ball O δ) hz₁.1 hz₂.1 ha hb hab, by
      rw [hsCoord_affine a b z₁ z₂ hab]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, zero_add, one_mul]; exact hz₂.2
      · nlinarith [hz₁.2, hz₂.2]⟩
  have hH₂_cv : Convex ℝ H₂ := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦
    ⟨(convex_ball O δ) hz₁.1 hz₂.1 ha hb hab, by
      rw [htCoord_affine a b z₁ z₂ hab]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, zero_add, one_mul]; exact hz₂.2
      · nlinarith [hz₁.2, hz₂.2]⟩
  have hH12_ne : (H₁ ∩ H₂).Nonempty := by
    set ρ : ℝ := δ / (2 * (‖A - O‖ + ‖B - O‖ + 1))
    have hρ_pos : 0 < ρ := by positivity
    refine ⟨O + (-ρ) • (A - O) + (-ρ) • (B - O), ?_, ?_⟩
    · refine ⟨?_, by rw [(hcoords rfl).1]; linarith⟩
      rw [Metric.mem_ball, Complex.dist_eq, add_assoc, add_sub_cancel_left]
      calc ‖(-ρ) • (A - O) + (-ρ) • (B - O)‖
          ≤ ‖(-ρ) • (A - O)‖ + ‖(-ρ) • (B - O)‖ := norm_add_le _ _
        _ = ρ * ‖A - O‖ + ρ * ‖B - O‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hρ_pos]
        _ < δ := by
            have hM : 0 < ‖A - O‖ + ‖B - O‖ + 1 := by positivity
            have hmul : ρ * (‖A - O‖ + ‖B - O‖ + 1) = δ / 2 := by
              dsimp only [ρ]; field_simp [hM.ne']
            nlinarith
    · refine ⟨?_, by rw [(hcoords rfl).2]; linarith⟩
      rw [Metric.mem_ball, Complex.dist_eq, add_assoc, add_sub_cancel_left]
      calc ‖(-ρ) • (A - O) + (-ρ) • (B - O)‖
          ≤ ‖(-ρ) • (A - O)‖ + ‖(-ρ) • (B - O)‖ := norm_add_le _ _
        _ = ρ * ‖A - O‖ + ρ * ‖B - O‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hρ_pos]
        _ < δ := by
            have hM : 0 < ‖A - O‖ + ‖B - O‖ + 1 := by positivity
            have hmul : ρ * (‖A - O‖ + ‖B - O‖ + 1) = δ / 2 := by
              dsimp only [ρ]; field_simp [hM.ne']
            nlinarith
  have hUout_pre : IsPreconnected (H₁ ∪ H₂) :=
    hH₁_cv.isPreconnected.union' hH12_ne hH₂_cv.isPreconnected
  have hUout_disj : Disjoint (H₁ ∪ H₂) (polyCurve hm3 P) := by
    rw [Set.disjoint_left]
    intro z hz hz_p
    rcases hz with ⟨hz_b, hs⟩ | ⟨hz_b, ht⟩
    · rcases (hpoly_ball z hz_b).mp hz_p with ⟨hs', _⟩ | ⟨hs', _⟩ <;> linarith
    · rcases (hpoly_ball z hz_b).mp hz_p with ⟨_, ht'⟩ | ⟨_, ht'⟩ <;> linarith
  have hleft_mem_Uout : O - ((δ / 2 : ℝ) : ℂ) ∈ H₁ ∪ H₂ := by
    have hball : O - ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball O δ := by
      rw [Metric.mem_ball, Complex.dist_eq, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      linarith
    by_contra hnot
    simp only [Set.mem_union, H₁, H₂, Set.mem_ofPred_eq, hball, true_and, not_or, not_lt] at hnot
    have hre := congrArg Complex.re (hdecomp (O - ((δ / 2 : ℝ) : ℂ)))
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.smul_re,
      smul_eq_mul] at hre
    have hA_re : 0 ≤ (A - O).re := by
      simp only [Complex.sub_re]
      have hmin' : O.re < A.re ∨ (O.re = A.re ∧ O.im < A.im) := hmin vm hne_0m
      rcases hmin' with h | ⟨h, _⟩ <;> linarith
    have hB_re : 0 ≤ (B - O).re := by
      simp only [Complex.sub_re]
      have hmin' : O.re < B.re ∨ (O.re = B.re ∧ O.im < B.im) := hmin v1 hne_01
      rcases hmin' with h | ⟨h, _⟩ <;> linarith
    have hA_re' : 0 ≤ A.re - O.re := by simpa [Complex.sub_re] using hA_re
    have hB_re' : 0 ≤ B.re - O.re := by simpa [Complex.sub_re] using hB_re
    nlinarith [hnot.1, hnot.2]
  have hUout_sub : H₁ ∪ H₂ ⊆ TauCeti.jordanOutside (polyCurve hm3 P) := by
    rcases hJ.subset_jordanInside_or_jordanOutside hUout_pre hUout_disj with hin | hout
    · exact absurd (hin hleft_mem_Uout)
        ((TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_right hleft_out)
    · exact hout
  -- Now `U_in = {z ∈ ball O δ | 0 < sCoord z ∧ 0 < tCoord z}` MUST lie in `jordanInside`!
  let U_in : Set ℂ := {z ∈ Metric.ball O δ | 0 < sCoord z ∧ 0 < tCoord z}
  have hUin_cv : Convex ℝ U_in := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦
    ⟨(convex_ball O δ) hz₁.1 hz₂.1 ha hb hab, by
      rw [hsCoord_affine a b z₁ z₂ hab, htCoord_affine a b z₁ z₂ hab]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simp only [hb1, zero_mul, zero_add, one_mul]; exact hz₂.2
      · constructor <;> nlinarith [hz₁.2.1, hz₁.2.2, hz₂.2.1, hz₂.2.2]⟩
  have hUin_disj : Disjoint U_in (polyCurve hm3 P) := by
    rw [Set.disjoint_left]
    intro z ⟨hz_b, hs, ht⟩ hz_p
    rcases (hpoly_ball z hz_b).mp hz_p with ⟨_, ht0⟩ | ⟨hs0, _⟩ <;> linarith
  have hUin_sub : U_in ⊆ TauCeti.jordanInside (polyCurve hm3 P) := by
    rcases hJ.subset_jordanInside_or_jordanOutside hUin_cv.isPreconnected hUin_disj with hin | hout
    · exact hin
    · exfalso
      have hO_fr : O ∈ frontier (TauCeti.jordanInside (polyCurve hm3 P)) := by
        rw [hJ.frontier_jordanInside]; exact vertex_mem_polyCurve hm3 P v0
      obtain ⟨w, hw_ball, hw_in⟩ :=
        (_root_.mem_closure_iff.mp hO_fr.1) (Metric.ball O δ) Metric.isOpen_ball
          (Metric.mem_ball_self hδ_pos)
      have hw_not_p : w ∉ polyCurve hm3 P :=
        (TauCeti.disjoint_jordanInside_self _).notMem_of_mem_left hw_in
      have hw_not_out : w ∉ TauCeti.jordanOutside (polyCurve hm3 P) :=
        (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left hw_in
      have hs0 : 0 ≤ sCoord w := by
        by_contra hlt; push Not at hlt
        exact hw_not_out (hUout_sub (Or.inl ⟨hw_ball, hlt⟩))
      have ht0 : 0 ≤ tCoord w := by
        by_contra hlt; push Not at hlt
        exact hw_not_out (hUout_sub (Or.inr ⟨hw_ball, hlt⟩))
      have hs_pos : 0 < sCoord w := lt_of_le_of_ne hs0 fun heq ↦
        hw_not_p ((hpoly_ball w hw_ball).mpr (Or.inr ⟨heq.symm, ht0⟩))
      have ht_pos : 0 < tCoord w := lt_of_le_of_ne ht0 fun heq ↦
        hw_not_p ((hpoly_ball w hw_ball).mpr (Or.inl ⟨hs0, heq.symm⟩))
      exact hw_not_out (hout ⟨hw_ball, hs_pos, ht_pos⟩)
  -- 4. Split into Case A (`S_in = ∅`) and Case B (`S_in ≠ ∅`) on `convexHull {O, A, B}`.
  let S_in : Finset (Fin m) := Finset.univ.filter fun j ↦
    j ≠ v0 ∧ j ≠ v1 ∧ j ≠ vm ∧ 0 ≤ sCoord (P j) ∧ 0 ≤ tCoord (P j) ∧
      sCoord (P j) + tCoord (P j) ≤ 1
  by_cases hS : S_in.Nonempty
  · -- **Case B (`S_in ≠ ∅`)**: pick `j₀ ∈ S_in` minimizing `sCoord (P j) + tCoord (P j)`!
    obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := S_in.exists_min_image (fun j ↦ sCoord (P j) + tCoord (P j)) hS
    simp only [S_in, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
    obtain ⟨hj0_0, hj0_1, hj0_m, hs0_nn, ht0_nn, hsum_le1⟩ := hj₀_mem
    have hs0_pos : 0 < sCoord (P j₀) := lt_of_le_of_ne hs0_nn fun heq ↦ by
      have hP_eq : P j₀ = O + (tCoord (P j₀)) • (B - O) := by
        have := hdecomp (P j₀); rw [← heq, zero_smul, add_zero] at this; exact this
      have hseg : P j₀ ∈ segment ℝ O B := by
        refine ⟨1 - tCoord (P j₀), tCoord (P j₀), by linarith, ht0_nn, by ring, ?_⟩
        calc (1 - tCoord (P j₀)) • O + (tCoord (P j₀)) • B = O + (tCoord (P j₀)) • (B - O) := by
              module
          _ = P j₀ := hP_eq.symm
      have hopen := mem_openSegment_of_mem_segment_of_ne hseg
        (hiff.1.ne hj0_0) (hiff.1.ne hj0_1)
      rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hopen
      exact hiff.2.2.2.1 hadj01 j₀ hopen
    have ht0_pos : 0 < tCoord (P j₀) := lt_of_le_of_ne ht0_nn fun heq ↦ by
      have hP_eq : P j₀ = O + (sCoord (P j₀)) • (A - O) := by
        have := hdecomp (P j₀); rw [← heq, zero_smul, add_zero] at this; exact this
      have hseg : P j₀ ∈ segment ℝ O A := by
        refine ⟨1 - sCoord (P j₀), sCoord (P j₀), by linarith, hs0_nn, by ring, ?_⟩
        calc (1 - sCoord (P j₀)) • O + (sCoord (P j₀)) • A = O + (sCoord (P j₀)) • (A - O) := by
              module
          _ = P j₀ := hP_eq.symm
      have hopen := mem_openSegment_of_mem_segment_of_ne hseg
        (hiff.1.ne hj0_0) (hiff.1.ne hj0_m)
      rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hopen
      exact hiff.2.2.2.1 hadj0m j₀ hopen
    set lam : ℝ := sCoord (P j₀) + tCoord (P j₀)
    have hlam_pos : 0 < lam := by linarith
    have hmin_slice : ∀ j : Fin m, j ≠ v0 → j ≠ v1 → j ≠ vm →
        0 ≤ sCoord (P j) → 0 ≤ tCoord (P j) → lam ≤ sCoord (P j) + tCoord (P j) := by
      intro j h0 h1 hm' hs ht
      by_cases hle1 : sCoord (P j) + tCoord (P j) ≤ 1
      · exact hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, hm', hs, ht, hle1⟩)
      · linarith
    have hdisj : Disjoint (openSegment ℝ O (P j₀)) (polyCurve hm3 P) := by
      rw [Set.disjoint_left]
      rintro w ⟨r, u, hr, hu, hru, rfl⟩
      have hO0 : sCoord O = 0 ∧ tCoord O = 0 := hcoords (by simp)
      have hws : 0 < sCoord (r • O + u • P j₀) := by
        rw [hsCoord_affine r u O (P j₀) hru, hO0.1]; nlinarith
      have hwt : 0 < tCoord (r • O + u • P j₀) := by
        rw [htCoord_affine r u O (P j₀) hru, hO0.2]; nlinarith
      have hwsum : sCoord (r • O + u • P j₀) + tCoord (r • O + u • P j₀) < lam := by
        rw [hsCoord_affine r u O (P j₀) hru, htCoord_affine r u O (P j₀) hru, hO0.1, hO0.2]
        nlinarith
      exact lexMin_no_edge_hits_slice hm hP hcr hlam_pos hsum_le1 hmin_slice hws hwt hwsum
    have hnonadj : ¬ (polyCycleGraph m).Adj v0 j₀ := by
      rw [polyCycleGraph_adj]; rintro ⟨_, h1 | h2⟩
      · apply hj0_1; ext; dsimp [v0, v1] at h1 ⊢; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      · apply hj0_m; ext; dsimp [v0, vm] at h2 ⊢
        by_cases hlt : j₀.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · omega
    refine ⟨v0, j₀, hj0_0.symm, hnonadj, ?_⟩
    rcases hJ.subset_jordanInside_or_jordanOutside
        (convex_openSegment O (P j₀)).isPreconnected hdisj with hin | hout
    · exact hin
    · exfalso
      set τ : ℝ := min (1 / 2) (δ / (2 * (‖P j₀ - O‖ + 1)))
      have hτ0 : 0 < τ := lt_min (by norm_num) (by positivity)
      have hτ1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      set w : ℂ := (1 - τ) • O + τ • P j₀
      have hw_open : w ∈ openSegment ℝ O (P j₀) := ⟨1 - τ, τ, by linarith, hτ0, by ring, rfl⟩
      have hO0 : sCoord O = 0 ∧ tCoord O = 0 := hcoords (by simp)
      have hw_in : w ∈ U_in := by
        refine ⟨?_, by rw [hsCoord_affine (1 - τ) τ O (P j₀) (by ring), hO0.1]; nlinarith,
          by rw [htCoord_affine (1 - τ) τ O (P j₀) (by ring), hO0.2]; nlinarith⟩
        rw [Metric.mem_ball, Complex.dist_eq]
        have hdiff : w - O = τ • (P j₀ - O) := by
          calc w - O = ((1 - τ) • O + τ • P j₀) - O := rfl
            _ = τ • (P j₀ - O) := by module
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hτ0]
        have hle : τ ≤ δ / (2 * (‖P j₀ - O‖ + 1)) := min_le_right _ _
        have hM : 0 < ‖P j₀ - O‖ + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg (P j₀ - O))
        have hlt : δ / (2 * (‖P j₀ - O‖ + 1)) * ‖P j₀ - O‖ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
        exact hmul.trans_lt hlt
      exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left
        (hUin_sub hw_in) (hout hw_open)
  · -- **Case A (`S_in = ∅`)**: `openSegment A B` is an interior diagonal!
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hno_in : ∀ j : Fin m, j ≠ v0 → j ≠ v1 → j ≠ vm →
        0 ≤ sCoord (P j) → 0 ≤ tCoord (P j) → 1 < sCoord (P j) + tCoord (P j) := by
      intro j h0 h1 hm' hs ht
      by_contra hle; push Not at hle
      have hmem : j ∈ S_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, hm', hs, ht, hle⟩
      rw [hS] at hmem; exact Finset.notMem_empty j hmem
    have hmin_slice : ∀ j : Fin m, j ≠ v0 → j ≠ v1 → j ≠ vm →
        0 ≤ sCoord (P j) → 0 ≤ tCoord (P j) → 1 ≤ sCoord (P j) + tCoord (P j) :=
      fun j h0 h1 hm' hs ht ↦ (hno_in j h0 h1 hm' hs ht).le
    have hdisj_AB : Disjoint (openSegment ℝ A B) (polyCurve hm3 P) :=
      lexMin_disjoint_openSegment_AB hm hP hcr hno_in
    -- Now the convex set `W := {z | 0 < sCoord z ∧ 0 < tCoord z ∧ sCoord z + tCoord z ≤ 1}`
    -- contains `openSegment A B` AND meets `U_in ⊆ jordanInside`, and is disjoint from `polyCurve`!
    let W : Set ℂ := {z | 0 < sCoord z ∧ 0 < tCoord z ∧ sCoord z + tCoord z ≤ 1}
    have hW_cv : Convex ℝ W := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
      refine ⟨?_, ?_, ?_⟩
      · rw [hsCoord_affine a b z₁ z₂ hab]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          rw [hb1, zero_mul, zero_add, one_mul]; exact hz₂.1
        · nlinarith [hz₁.1, hz₂.1]
      · rw [htCoord_affine a b z₁ z₂ hab]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          rw [hb1, zero_mul, zero_add, one_mul]; exact hz₂.2.1
        · nlinarith [hz₁.2.1, hz₂.2.1]
      · rw [hsCoord_affine a b z₁ z₂ hab, htCoord_affine a b z₁ z₂ hab]
        nlinarith [hz₁.2.2, hz₂.2.2]
    have hW_disj : Disjoint W (polyCurve hm3 P) := by
      rw [Set.disjoint_left]
      intro z ⟨hs, ht, hsum⟩ hz_p
      rcases eq_or_lt_of_le hsum with heq | hlt
      · have hAB : z ∈ openSegment ℝ A B := ⟨sCoord z, tCoord z, hs, ht, heq, by
          have hdec := hdecomp z
          calc (sCoord z) • A + (tCoord z) • B
              = (sCoord z + tCoord z) • O + (sCoord z) • (A - O) + (tCoord z) • (B - O) := by module
            _ = O + (sCoord z) • (A - O) + (tCoord z) • (B - O) := by rw [heq, one_smul]
            _ = z := hdec.symm⟩
        exact Set.disjoint_left.mp hdisj_AB hAB hz_p
      · exact lexMin_no_edge_hits_slice hm hP hcr one_pos le_rfl hmin_slice hs ht hlt hz_p
    have hW_sub : W ⊆ TauCeti.jordanInside (polyCurve hm3 P) := by
      rcases hJ.subset_jordanInside_or_jordanOutside hW_cv.isPreconnected hW_disj with hin | hout
      · exact hin
      · exfalso
        set ρ : ℝ := min (1 / 4) (δ / (2 * (‖A - O‖ + ‖B - O‖ + 1)))
        have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
        have hρ1 : ρ ≤ 1 / 4 := min_le_left _ _
        set w : ℂ := O + ρ • (A - O) + ρ • (B - O)
        have hwc := hcoords (z := w) rfl
        have hw_W : w ∈ W := ⟨hwc.1.symm ▸ hρ0, hwc.2.symm ▸ hρ0, by rw [hwc.1, hwc.2]; linarith⟩
        have hw_Uin : w ∈ U_in := by
          refine ⟨?_, hwc.1.symm ▸ hρ0, hwc.2.symm ▸ hρ0⟩
          rw [Metric.mem_ball, Complex.dist_eq]
          dsimp only [w]
          rw [add_assoc, add_sub_cancel_left]
          calc ‖ρ • (A - O) + ρ • (B - O)‖ ≤ ‖ρ • (A - O)‖ + ‖ρ • (B - O)‖ := norm_add_le _ _
            _ = ρ * ‖A - O‖ + ρ * ‖B - O‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
            _ < δ := by
                have hle : ρ ≤ δ / (2 * (‖A - O‖ + ‖B - O‖ + 1)) := min_le_right _ _
                have hM : 0 < ‖A - O‖ + ‖B - O‖ + 1 := by positivity
                have hmul : ρ * (‖A - O‖ + ‖B - O‖ + 1) ≤ δ / 2 :=
                  (le_div_iff₀ (by positivity)).mp hle |> fun h ↦ by linarith
                nlinarith
        exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left
          (hUin_sub hw_Uin) (hout hw_W)
    have hnot_adj_m1 : ¬ (polyCycleGraph m).Adj vm v1 := by
      rw [polyCycleGraph_adj]; rintro ⟨_, h1 | h2⟩
      · dsimp [v1, vm] at h1; rw [show m - 1 + 1 = m by omega, Nat.mod_self] at h1; omega
      · dsimp [v1, vm] at h2; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
    refine ⟨vm, v1, hne_1m.symm, hnot_adj_m1, fun z hz ↦ hW_sub ?_⟩
    rcases hz with ⟨r, u, hr, hu, hru, rfl⟩
    have hA1 : sCoord A = 1 ∧ tCoord A = 0 := hcoords (by simp)
    have hB1 : sCoord B = 0 ∧ tCoord B = 1 := hcoords (by simp)
    refine ⟨by rw [hsCoord_affine r u A B hru, hA1.1, hB1.1]; linarith,
      by rw [htCoord_affine r u A B hru, hA1.2, hB1.2]; linarith, ?_⟩
    rw [hsCoord_affine r u A B hru, htCoord_affine r u A B hru, hA1.1, hA1.2, hB1.1, hB1.2]
    linarith

/-- **Interior diagonal theorem**: every simple Euclidean `m`-gon (`m ≥ 4`) admits an interior
diagonal connecting two non-adjacent vertices whose open segment lies in `jordanInside`. -/
theorem exists_interior_diagonal {m : ℕ} (hm : 4 ≤ m) {P : Fin m → ℂ}
    (hP : (polyCycleGraph m).IsPlanarDrawing P (fun u v _ ↦ _root_.Path.segment (P u) (P v))) :
    ∃ a b : Fin m, a ≠ b ∧ ¬ (polyCycleGraph m).Adj a b ∧
      openSegment ℝ (P a) (P b) ⊆ TauCeti.jordanInside (polyCurve (by omega) P) := by
  have hiff := SimpleGraph.isPlanarDrawing_iff.mp hP
  let key : Fin m → ℝ ×ₗ ℝ := fun i ↦ toLex ((P i).re, (P i).im)
  obtain ⟨r, -, hr_min⟩ := Finset.univ.exists_min_image key
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let e := rotFin_iso (by omega : 3 ≤ m) r
  let Q : Fin m → ℂ := P ∘ e
  have hQ : (polyCycleGraph m).IsPlanarDrawing Q (fun u v _ ↦ _root_.Path.segment (Q u) (Q v)) := by
    have h1 := hP.comap_copy e.toCopy
    simpa [Q] using h1
  have hQ_min : ∀ i : Fin m, i ≠ ⟨0, by omega⟩ →
      (Q ⟨0, by omega⟩).re < (Q i).re ∨
      ((Q ⟨0, by omega⟩).re = (Q i).re ∧ (Q ⟨0, by omega⟩).im < (Q i).im) := by
    intro i hi
    have hne : e ⟨0, by omega⟩ ≠ e i := e.injective.ne hi.symm
    have hPQ_ne : P (e ⟨0, by omega⟩) ≠ P (e i) := hiff.1.ne hne
    have hkey_ne : key (e ⟨0, by omega⟩) ≠ key (e i) := fun h ↦ hPQ_ne (by
      have h1 : (P (e ⟨0, by omega⟩)).re = (P (e i)).re := congrArg (fun x ↦ (ofLex x).1) h
      have h2 : (P (e ⟨0, by omega⟩)).im = (P (e i)).im := congrArg (fun x ↦ (ofLex x).2) h
      exact Complex.ext h1 h2)
    have he0 : e ⟨0, by omega⟩ = r := by
      ext; simp [e, rotFin_iso, rotFin, Nat.mod_eq_of_lt r.isLt]
    have hle : key (e ⟨0, by omega⟩) ≤ key (e i) := he0 ▸ hr_min (e i) (Finset.mem_univ _)
    have hlt : key (e ⟨0, by omega⟩) < key (e i) := lt_of_le_of_ne hle hkey_ne
    exact Prod.Lex.lt_iff.mp hlt
  have hcurve_eq : polyCurve (by omega) Q = polyCurve (by omega) P := by
    ext z
    simp only [mem_polyCurve_iff]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨e i, ?_⟩
      have hnext : e ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ =
          ⟨((e i).val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [e, rotFin_iso, rotFin, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
        rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
      simpa [Q, hnext] using hi
    · rintro ⟨j, hj⟩
      refine ⟨e.symm j, ?_⟩
      have hnext : e ⟨((e.symm j).val + 1) % m, Nat.mod_lt _ (by omega)⟩ =
          ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        have hval := congrArg Fin.val (e.apply_symm_apply j)
        ext; simp only [e, rotFin_iso, rotFin, RelIso.coe_fn_mk, Equiv.coe_fn_mk] at hval ⊢
        rw [Nat.add_mod_mod, ← add_assoc, ← Nat.mod_add_mod, hval]
      simpa [Q, hnext, e.apply_symm_apply] using hj
  obtain ⟨a, b, hab, hnadj, hsub⟩ := exists_interior_diagonal_of_lexMin hm hQ hQ_min
  rw [hcurve_eq] at hsub
  exact ⟨e a, e b, e.injective.ne hab, fun h ↦ hnadj (e.map_rel_iff.mp h), hsub⟩

end

end

end Papers.arxiv_2108_07441
