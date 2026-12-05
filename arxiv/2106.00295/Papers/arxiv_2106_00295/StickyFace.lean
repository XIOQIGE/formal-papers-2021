module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Zhu, "On the Polyhedrality of the
   Chvatal-Gomory Closure", arXiv:2106.00295v1, https://arxiv.org/abs/2106.00295. Original paper
   copyright (c) 2021 Haoran Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2106_00295.Prelim

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Recession.Basic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Generation
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Sticky Face Lemmas, Recession Cone Invariance, and Dey–Morán Necessity

Real Minkowski–Weyl decomposition for general convex polyhedra, Robinson's sticky face lemma for
polyhedra, the Motzkin-decomposable sticky face generalization, recession cone invariance of the
Chvátal–Gomory closure, and Dey–Morán rational recession cone necessity in Lean with standard
axioms for `arXiv:2106.00295v1`.

## Main declarations

- `exists_finset_conv_add_cone_of_isConvexPolyhedron_euc`: real affine Minkowski–Weyl
  decomposition for nonempty convex polyhedra in `EuclideanSpace ℝ (Fin n)`.
- `maximizerSet`, `maximizerSet_eq_piFace`, `sticky_face_maximizerSet`,
  `sticky_face_supportFun`: maximizer faces and sticky face sensitivity for convex polyhedra.
- `faceNeighborhood`, `piFace_motzkin_eq`, `sticky_face_motzkin_generalization`:
  `δ`-neighborhoods of faces, Motzkin decomposition of `π`-faces, and support-function
  sensitivity for Motzkin-decomposable sets with polyhedral recession cones.
- `recessionCone_cgClosure_eq`: equality of recession cones of `cgClosure K` and `K` for closed
  convex `K` with `(cgClosure K).Nonempty`.
- `isRationalPolyhedralCone_recessionCone_of_isConvexPolyhedron_integerHull`: if `K` is closed
  and convex with an interior integer point and polyhedral integer hull, then
  `Set.recessionCone ℝ K` is a rational polyhedral cone.

## Source correspondence

Corresponds to `CGclosure_arxiv.tex` (`arXiv:2106.00295v1`),
Section 4:
- `` (lines 723–726, 841) — `maximizerSet`, `sticky_face_maximizerSet`,
  `sticky_face_supportFun`.
- `` (lines 744–768) — `faceNeighborhood`,
  `piFace_motzkin_eq`, `sticky_face_motzkin_generalization`.
- `` (lines 888–901) — `recessionCone_cgClosure_eq`.
- `` (lines 912–916, Dey & Morán 2013, Theorem 6) —
  `isRationalPolyhedralCone_recessionCone_of_isConvexPolyhedron_integerHull`.

## Formalization Notes

In `arXiv:2106.00295v1` (``, line 890), if `cgClosure K` is empty then
`Set.recessionCone ℝ (cgClosure K) = ⊤` while `Set.recessionCone ℝ K` can be a proper cone
(for example `K = [1/3, 2/3]` in `ℝ¹`, where `K ∩ ℤ = ∅` and `cgClosure K = ∅`);
`recessionCone_cgClosure_eq` makes the standard `(cgClosure K).Nonempty` hypothesis explicit.
See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2106_00295

/-! ### 1. Real Minkowski–Weyl decomposition for general convex polyhedra -/

private lemma mem_recessionCone_halfspaces_euc {n k : ℕ}
    {a : Fin k → EuclideanSpace ℝ (Fin n)} {b : Fin k → ℝ}
    (hne : {x : EuclideanSpace ℝ (Fin n) | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}.Nonempty)
    {d : EuclideanSpace ℝ (Fin n)} :
    d ∈ Set.recessionCone ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} ↔
      ∀ i, ⟪a i, d⟫_ℝ ≤ 0 := by
  rw [Set.mem_recessionCone]
  constructor
  · intro hd i; obtain ⟨x₀, hx₀⟩ := hne
    by_contra hpos; push Not at hpos
    let t : ℝ := (b i - ⟪a i, x₀⟫_ℝ + 1) / ⟪a i, d⟫_ℝ
    have hle := hd x₀ hx₀ t (div_nonneg (by linarith [hx₀ i]) hpos.le) i
    rw [inner_add_right, real_inner_smul_right] at hle
    dsimp only [t] at hle; rw [div_mul_cancel₀ _ hpos.ne'] at hle; linarith
  · intro hd x hx t ht i
    rw [inner_add_right, real_inner_smul_right]
    exact (add_le_add_right (mul_nonpos_of_nonneg_of_nonpos ht (hd i)) _).trans (by linarith [hx i])

/-- Real affine Minkowski–Weyl decomposition for nonempty convex polyhedra in
`EuclideanSpace ℝ (Fin n)`: every nonempty convex polyhedron `P` decomposes as
`convexHull ℝ V + PointedCone.hull ℝ R` for finite sets `V` (`V.Nonempty`) and `R` with
`Set.recessionCone ℝ P = PointedCone.hull ℝ R`. -/
theorem exists_finset_conv_add_cone_of_isConvexPolyhedron_euc {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) :
    ∃ V R : Finset (EuclideanSpace ℝ (Fin n)),
      V.Nonempty ∧
      P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
        (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) ∧
      Set.recessionCone ℝ P =
        PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  obtain ⟨k, a, b, rfl⟩ := isConvexPolyhedron_euc_iff.mp hP
  let φ : Fin k → Module.Dual ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := fun i ↦
    b i • LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ -
      (innerSL ℝ (a i)).toLinearMap.comp (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
  let S_dual : Finset (Module.Dual ℝ (EuclideanSpace ℝ (Fin n) × ℝ)) :=
    insert (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (Finset.univ.image φ)
  let p_id : Module.Dual ℝ (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ]
      Module.Dual ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := LinearMap.id
  let C_hom : PointedCone ℝ (EuclideanSpace ℝ (Fin n) × ℝ) :=
    PointedCone.dual p_id (S_dual : Set _)
  have hC_dfg : C_hom.DualFG p_id := ⟨S_dual, rfl⟩
  obtain ⟨s, hs_eq⟩ := PointedCone.fg_iff_dualFG.mpr hC_dfg
  have hmem_s (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
      (x, t) ∈ PointedCone.hull ℝ (s : Set (EuclideanSpace ℝ (Fin n) × ℝ)) ↔
        (∀ i, ⟪a i, x⟫_ℝ ≤ t * b i) ∧ 0 ≤ t := by
    change (x, t) ∈ Submodule.span (Nonneg ℝ) (s : Set _) ↔ _; rw [hs_eq]
    change (x, t) ∈ PointedCone.dual p_id (S_dual : Set _) ↔ _; rw [PointedCone.mem_dual]
    simp only [p_id, S_dual, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range, LinearMap.id_apply]
    constructor
    · intro h; refine ⟨fun i ↦ ?_, h (Or.inl rfl)⟩; have hi := h (Or.inr ⟨i, rfl⟩)
      simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul,
        LinearMap.comp_apply, LinearMap.fst_apply, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply] at hi; linarith
    · rintro ⟨hax, ht⟩ f (rfl | ⟨i, rfl⟩)
      · exact ht
      · simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul,
          LinearMap.comp_apply, LinearMap.fst_apply, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply]; linarith [hax i]
  have hs_nonneg : ∀ z ∈ s, 0 ≤ z.2 := fun z hz ↦
    ((hmem_s z.1 z.2).mp (PointedCone.subset_hull hz)).2
  let V : Finset (EuclideanSpace ℝ (Fin n)) := s.positiveSliceGenerators
  let R : Finset (EuclideanSpace ℝ (Fin n)) := s.zeroSliceGenerators
  have hP_eq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} =
      convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
        (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) : Set _) := by
    rw [← Finset.setOf_prod_one_mem_hull_eq_convexHull_add s hs_nonneg]
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmem_s]; simp
  have hVne : V.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hV0
    obtain ⟨x₀, hx₀⟩ := hne; rw [hP_eq, hV0] at hx₀; simp at hx₀
  have hrec_eq : Set.recessionCone ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} =
      PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← Finset.comap_inl_hull_eq_hull_zeroSliceGenerators s hs_nonneg]
    ext d; rw [mem_recessionCone_halfspaces_euc hne]
    change (∀ i, ⟪a i, d⟫_ℝ ≤ 0) ↔
      (d, (0 : ℝ)) ∈ PointedCone.hull ℝ (s : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    rw [hmem_s]; simp
  exact ⟨V, R, hVne, hP_eq, hrec_eq⟩

/-! ### 2. Maximizer sets and sticky face sensitivity for polyhedra -/

/-- The set of maximizers `{x ∈ S | ∀ y ∈ S, ⟪c, y⟫_ℝ ≤ ⟪c, x⟫_ℝ}` of `⟪c, ·⟫_ℝ` on `S`. -/
def maximizerSet {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ S | ∀ y ∈ S, ⟪c, y⟫_ℝ ≤ ⟪c, x⟫_ℝ}

/-- Definitional unfolding of `maximizerSet`. -/
lemma maximizerSet_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) :
    maximizerSet S c = {x ∈ S | ∀ y ∈ S, ⟪c, y⟫_ℝ ≤ ⟪c, x⟫_ℝ} := by rfl

/-- Membership characterization for `maximizerSet`. -/
@[simp, grind =] lemma mem_maximizerSet_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {c x : EuclideanSpace ℝ (Fin n)} :
    x ∈ maximizerSet S c ↔ x ∈ S ∧ ∀ y ∈ S, ⟪c, y⟫_ℝ ≤ ⟪c, x⟫_ℝ := by rfl

/-- `maximizerSet S c` is contained in `S`. -/
lemma maximizerSet_subset {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) : maximizerSet S c ⊆ S := fun _ hx ↦ hx.1

/-- The maximizer set of the empty set is empty. -/
@[simp] lemma maximizerSet_empty {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    maximizerSet (∅ : Set (EuclideanSpace ℝ (Fin n))) c = ∅ := by ext x; simp

/-- `maximizerSet S c` coincides with `piFace S c` for every set `S` and direction `c`. -/
theorem maximizerSet_eq_piFace {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) : maximizerSet S c = piFace S c := by
  ext x; simp only [mem_maximizerSet_iff, mem_piFace_iff]
  refine ⟨fun ⟨hxS, hmax⟩ ↦ ⟨hxS, le_antisymm (le_supportFun hxS)
    (supportFun_le_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr (hmax y hy))⟩,
    fun ⟨hxS, heq⟩ ↦ ⟨hxS, fun y hy ↦ EReal.coe_le_coe_iff.mp (heq ▸ le_supportFun hy)⟩⟩

private lemma supportFun_eq_top_of_ray_pos {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {c x₀ r : EuclideanSpace ℝ (Fin n)} (hpos : 0 < ⟪c, r⟫_ℝ)
    (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • r ∈ S) : supportFun S c = ⊤ := by
  rw [eq_top_iff]; refine le_of_forall_lt fun z hz ↦ ?_
  induction z with
  | bot =>
    exact lt_of_lt_of_le (EReal.bot_lt_coe ⟪c, x₀⟫_ℝ)
      (le_supportFun (by simpa using hray 0 le_rfl))
  | coe μ =>
    let t : ℝ := max 0 ((μ - ⟪c, x₀⟫_ℝ + 1) / ⟪c, r⟫_ℝ)
    have hgt : μ < ⟪c, x₀ + t • r⟫_ℝ := by
      have hmul : μ - ⟪c, x₀⟫_ℝ + 1 ≤ t * ⟪c, r⟫_ℝ := (div_le_iff₀ hpos).mp (le_max_right _ _)
      rw [inner_add_right, real_inner_smul_right]; linarith
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hgt) (le_supportFun (hray t (le_max_left _ _)))
  | top => exact False.elim (lt_irrefl ⊤ hz)

private lemma inner_nonpos_of_mem_hull {n : ℕ} {R : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hR : ∀ r ∈ R, ⟪c, r⟫_ℝ ≤ 0)
    {d : EuclideanSpace ℝ (Fin n)} (hd : d ∈ PointedCone.hull ℝ R) : ⟪c, d⟫_ℝ ≤ 0 := by
  induction hd using Submodule.span_induction with
  | mem r hr => exact hR r hr
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right]; linarith
  | smul t x _ hx =>
    rw [← Nonneg.coe_smul, real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos t.2 hx

private lemma mem_hull_filter_of_inner_eq_zero {n : ℕ} {R : Finset (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hR : ∀ r ∈ R, ⟪c, r⟫_ℝ ≤ 0)
    {d : EuclideanSpace ℝ (Fin n)} (hd : d ∈ PointedCone.hull ℝ (R : Set _))
    (hd0 : ⟪c, d⟫_ℝ = 0) :
    d ∈ PointedCone.hull ℝ {r ∈ (R : Set (EuclideanSpace ℝ (Fin n))) | ⟪c, r⟫_ℝ = 0} := by
  classical
  obtain ⟨u, -, hsum⟩ := Submodule.mem_span_finset.mp hd
  have hu_inner : ∑ r ∈ R, (u r : ℝ) * (-⟪c, r⟫_ℝ) = 0 := by
    have h1 := congrArg (⟪c, ·⟫_ℝ) hsum
    simp only [inner_sum, ← Nonneg.coe_smul, real_inner_smul_right, hd0] at h1
    linarith [show ∑ r ∈ R, (u r : ℝ) * (-⟪c, r⟫_ℝ) = -(∑ r ∈ R, (u r : ℝ) * ⟪c, r⟫_ℝ) by
      simp [mul_neg, Finset.sum_neg_distrib]]
  have hterm : ∀ r ∈ R, (u r : ℝ) * (-⟪c, r⟫_ℝ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
      mul_nonneg (u r).2 (neg_nonneg.mpr (hR r hr))).mp hu_inner
  rw [← hsum]; refine Submodule.sum_mem _ fun r hr ↦ ?_
  by_cases hr0 : ⟪c, r⟫_ℝ = 0
  · rw [← Nonneg.coe_smul]
    exact PointedCone.smul_mem _ (u r).2 (PointedCone.subset_hull ⟨hr, hr0⟩)
  · have hu0 : (u r : ℝ) = 0 := (mul_eq_zero.mp (hterm r hr)).resolve_right (neg_ne_zero.mpr hr0)
    rw [← Nonneg.coe_smul, hu0, zero_smul]; exact Submodule.zero_mem _

private lemma inner_le_of_mem_convexHull {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (hV : ∀ v ∈ V, ⟪c, v⟫_ℝ ≤ μ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ convexHull ℝ V) : ⟪c, y⟫_ℝ ≤ μ :=
  convexHull_min (fun v hv ↦ hV v hv)
    (convex_halfSpace_le (innerSL ℝ c).toLinearMap.isLinear μ) hy

private lemma mem_convexHull_filter_of_inner_eq {n : ℕ} {V : Finset (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (hV : ∀ v ∈ V, ⟪c, v⟫_ℝ ≤ μ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ convexHull ℝ (V : Set _)) (hyμ : ⟪c, y⟫_ℝ = μ) :
    y ∈ convexHull ℝ {v ∈ (V : Set (EuclideanSpace ℝ (Fin n))) | ⟪c, v⟫_ℝ = μ} := by
  classical
  obtain ⟨ι, hfin, w, z, hw0, hw1, hzV, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hy
  have hsum_diff : ∑ i : ι, w i * (μ - ⟪c, z i⟫_ℝ) = 0 := by
    have h1 := congrArg (⟪c, ·⟫_ℝ) hsum
    simp only [inner_sum, real_inner_smul_right, hyμ] at h1
    calc ∑ i : ι, w i * (μ - ⟪c, z i⟫_ℝ)
        = (∑ i : ι, w i) * μ - ∑ i : ι, w i * ⟪c, z i⟫_ℝ := by
          simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 1 * μ - μ := by rw [hw1, h1]
      _ = 0 := by ring
  have hterm : ∀ i : ι, w i * (μ - ⟪c, z i⟫_ℝ) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw0 j) (sub_nonneg.mpr (hV (z j) (hzV j)))).mp hsum_diff i (Finset.mem_univ i)
  let s_pos : Finset ι := Finset.univ.filter fun i ↦ w i ≠ 0
  have hs_sum : ∑ i ∈ s_pos, w i = 1 := by
    rw [← hw1]; exact Finset.sum_filter_ne_zero (f := w) Finset.univ
  have hs_eq : ∑ i ∈ s_pos, w i • z i = y := by
    rw [← hsum]; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have hwi : w i = 0 := by simpa [s_pos] using hi
    rw [hwi, zero_smul]
  rw [← hs_eq, ← Finset.centerMass_eq_of_sum_1 _ _ hs_sum]
  refine s_pos.centerMass_mem_convexHull (fun i _ ↦ hw0 i) (hs_sum.symm ▸ zero_lt_one) fun i hi ↦ ?_
  have hz_eq : μ - ⟪c, z i⟫_ℝ = 0 :=
    (mul_eq_zero.mp (hterm i)).resolve_left (Finset.mem_filter.mp hi).2
  exact ⟨hzV i, by linarith⟩

private abbrev convAddCone {n : ℕ} (V R : Finset (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
    (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))

private lemma conv_add_cone_of_ray_pos {n : ℕ}
    {V R : Finset (EuclideanSpace ℝ (Fin n))} (hVne : V.Nonempty)
    {c : EuclideanSpace ℝ (Fin n)} (hpos : ∃ r ∈ R, 0 < ⟪c, r⟫_ℝ) :
    supportFun (convAddCone V R) c = ⊤ ∧ maximizerSet (convAddCone V R) c = ∅ := by
  obtain ⟨r, hr, hcr⟩ := hpos; obtain ⟨v₀, hv₀⟩ := hVne
  have hr_mem : r ∈ (R : Set (EuclideanSpace ℝ (Fin n))) := hr
  have htop : supportFun (convAddCone V R) c = ⊤ :=
    supportFun_eq_top_of_ray_pos hcr fun t ht ↦ by
      have htr : t • r ∈ PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :=
        PointedCone.smul_mem _ ht (PointedCone.subset_hull hr_mem)
      exact Set.mem_add.mpr ⟨v₀, subset_convexHull ℝ _ hv₀, t • r, htr, rfl⟩
  exact ⟨htop, by rw [maximizerSet_eq_piFace]; ext x; simp [mem_piFace_iff, htop]⟩

private lemma conv_add_cone_of_nonpos {n : ℕ}
    {V R : Finset (EuclideanSpace ℝ (Fin n))} (hVne : V.Nonempty)
    {c : EuclideanSpace ℝ (Fin n)} (hR : ∀ r ∈ R, ⟪c, r⟫_ℝ ≤ 0) :
    supportFun (convAddCone V R) c = ((V.sup' hVne (fun v ↦ ⟪c, v⟫_ℝ) : ℝ) : EReal) ∧
    maximizerSet (convAddCone V R) c =
      convexHull ℝ {v ∈ (V : Set (EuclideanSpace ℝ (Fin n))) |
          ⟪c, v⟫_ℝ = V.sup' hVne (fun u ↦ ⟪c, u⟫_ℝ)} +
        (PointedCone.hull ℝ {r ∈ (R : Set (EuclideanSpace ℝ (Fin n))) | ⟪c, r⟫_ℝ = 0} :
          Set (EuclideanSpace ℝ (Fin n))) := by
  let μ : ℝ := V.sup' hVne (fun v ↦ ⟪c, v⟫_ℝ)
  obtain ⟨v_max, hv_max, hv_eq⟩ := V.exists_mem_eq_sup' hVne (fun v ↦ ⟪c, v⟫_ℝ)
  have hV_le : ∀ v ∈ (V : Set (EuclideanSpace ℝ (Fin n))), ⟪c, v⟫_ℝ ≤ μ := fun v hv ↦
    V.le_sup' (fun u ↦ ⟪c, u⟫_ℝ) hv
  have hP_le : ∀ x ∈ convAddCone V R, ⟪c, x⟫_ℝ ≤ μ := by
    rintro _ ⟨y, hy, d, hd, rfl⟩; rw [inner_add_right]
    linarith [inner_le_of_mem_convexHull hV_le hy, inner_nonpos_of_mem_hull hR hd]
  have hv_memP : v_max ∈ convAddCone V R :=
    Set.mem_add.mpr ⟨v_max, subset_convexHull ℝ _ hv_max, 0, Submodule.zero_mem _, add_zero _⟩
  have hsup : supportFun (convAddCone V R) c = (μ : EReal) := le_antisymm
    (supportFun_le_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hP_le x hx))
    (by dsimp only [μ]; rw [hv_eq]; exact le_supportFun hv_memP)
  refine ⟨hsup, ?_⟩
  rw [maximizerSet_eq_piFace]; ext x; constructor
  · intro hx
    obtain ⟨hxP, hx_eq⟩ := mem_piFace_iff.mp hx
    rw [hsup, EReal.coe_eq_coe_iff] at hx_eq
    obtain ⟨y, hy, d, hd, rfl⟩ := Set.mem_add.mp hxP
    rw [inner_add_right] at hx_eq
    have hy_le := inner_le_of_mem_convexHull hV_le hy
    have hd_le := inner_nonpos_of_mem_hull hR hd
    exact Set.mem_add.mpr ⟨y, mem_convexHull_filter_of_inner_eq hV_le hy (by linarith),
      d, mem_hull_filter_of_inner_eq_zero hR hd (by linarith), rfl⟩
  · rintro ⟨y, hy, d, hd, rfl⟩
    have hyP : y ∈ convexHull ℝ (V : Set _) := convexHull_mono (Set.sep_subset _ _) hy
    have hdP : d ∈ PointedCone.hull ℝ (R : Set _) := Submodule.span_mono (Set.sep_subset _ _) hd
    have hy_eq : ⟪c, y⟫_ℝ = μ :=
      le_antisymm (inner_le_of_mem_convexHull (fun v hv ↦ (Set.mem_sep_iff.mp hv).2.le) hy) (by
        have hle := inner_le_of_mem_convexHull (c := -c) (μ := -μ)
          (fun v hv ↦ by rw [inner_neg_left, (Set.mem_sep_iff.mp hv).2]) hy
        rw [inner_neg_left] at hle; linarith)
    have hd_eq : ⟪c, d⟫_ℝ = 0 :=
      le_antisymm (inner_nonpos_of_mem_hull (fun r hr ↦ (Set.mem_sep_iff.mp hr).2.le) hd) (by
        have hle := inner_nonpos_of_mem_hull (c := -c)
          (fun r hr ↦ by rw [inner_neg_left, (Set.mem_sep_iff.mp hr).2, neg_zero]) hd
        rw [inner_neg_left] at hle; linarith)
    exact ⟨Set.mem_add.mpr ⟨y, hyP, d, hdP, rfl⟩, by rw [hsup, inner_add_right, hy_eq, hd_eq]; simp⟩

private lemma sticky_eps_of_finset_conv_add_cone {n : ℕ}
    {V R : Finset (EuclideanSpace ℝ (Fin n))} (hVne : V.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hR_le : ∀ r ∈ R, ⟪x₀, r⟫_ℝ ≤ 0) :
    ∃ ε > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖x - x₀‖ < ε →
      maximizerSet (convAddCone V R) x = maximizerSet (maximizerSet (convAddCone V R) x₀) x ∧
      supportFun (convAddCone V R) x = supportFun (piFace (convAddCone V R) x₀) x := by
  classical
  let P := convAddCone V R
  let μ₀ : ℝ := V.sup' hVne (fun v ↦ ⟪x₀, v⟫_ℝ)
  let V₀ : Finset (EuclideanSpace ℝ (Fin n)) := V.filter (fun v ↦ ⟪x₀, v⟫_ℝ = μ₀)
  let R₀ : Finset (EuclideanSpace ℝ (Fin n)) := R.filter (fun r ↦ ⟪x₀, r⟫_ℝ = 0)
  have ⟨v_max, hv_max, hv_eq⟩ := V.exists_mem_eq_sup' hVne (fun v ↦ ⟪x₀, v⟫_ℝ)
  have hV₀ne : V₀.Nonempty := ⟨v_max, Finset.mem_filter.mpr ⟨hv_max, hv_eq.symm⟩⟩
  have hF₀_eq : maximizerSet P x₀ = convAddCone V₀ R₀ := by
    simpa [P, convAddCone, V₀, R₀, μ₀, Finset.coe_filter] using
      (conv_add_cone_of_nonpos hVne hR_le).2
  let R_neg : Finset (EuclideanSpace ℝ (Fin n)) := R.filter (fun r ↦ ⟪x₀, r⟫_ℝ ≠ 0)
  have hR_neg_lt : ∀ r ∈ R_neg, ⟪x₀, r⟫_ℝ < 0 := fun r hr ↦
    lt_of_le_of_ne (hR_le r (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2
  let ε₁ : ℝ := if hRn : R_neg.Nonempty then R_neg.inf' hRn (fun r ↦ -⟪x₀, r⟫_ℝ / ‖r‖) else 1
  have hε₁_pos : 0 < ε₁ := by
    dsimp only [ε₁]; split_ifs with hRn
    · rw [Finset.lt_inf'_iff]; intro r hr; have hlt := hR_neg_lt r hr
      exact div_pos (neg_pos.mpr hlt) (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hlt)
    · exact zero_lt_one
  let V_sub : Finset (EuclideanSpace ℝ (Fin n)) := V.filter (fun v ↦ ⟪x₀, v⟫_ℝ ≠ μ₀)
  have hV_sub_lt : ∀ v ∈ V_sub, ⟪x₀, v⟫_ℝ < μ₀ := fun v hv ↦
    lt_of_le_of_ne (V.le_sup' (fun u ↦ ⟪x₀, u⟫_ℝ) (Finset.mem_filter.mp hv).1)
      (Finset.mem_filter.mp hv).2
  let diam_V : ℝ := 1 + V.sup' hVne (fun u ↦ 2 * ‖u‖)
  have hdiam_pos : 0 < diam_V := by
    have ⟨u₀, hu₀⟩ := hVne; have hle := V.le_sup' (fun u ↦ 2 * ‖u‖) hu₀
    dsimp only [diam_V]; linarith [norm_nonneg u₀]
  let ε₂ : ℝ :=
    if hVs : V_sub.Nonempty then V_sub.inf' hVs (fun v ↦ (μ₀ - ⟪x₀, v⟫_ℝ) / diam_V) else 1
  have hε₂_pos : 0 < ε₂ := by
    dsimp only [ε₂]; split_ifs with hVs
    · rw [Finset.lt_inf'_iff]; exact fun v hv ↦ div_pos (sub_pos.mpr (hV_sub_lt v hv)) hdiam_pos
    · exact zero_lt_one
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun x hx ↦ ?_⟩
  have hx₁ : ‖x - x₀‖ < ε₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx₂ : ‖x - x₀‖ < ε₂ := lt_of_lt_of_le hx (min_le_right _ _)
  have hR_neg_x : ∀ r ∈ R_neg, ⟪x, r⟫_ℝ < 0 := fun r hr ↦ by
    have hRn : R_neg.Nonempty := ⟨r, hr⟩
    have hle_ε₁ : ε₁ ≤ -⟪x₀, r⟫_ℝ / ‖r‖ := by
      simpa only [ε₁, hRn, ↓reduceDIte] using R_neg.inf'_le (fun u ↦ -⟪x₀, u⟫_ℝ / ‖u‖) hr
    have hlt := hR_neg_lt r hr
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hlt
    have hdiff : ⟪x - x₀, r⟫_ℝ < -⟪x₀, r⟫_ℝ := calc
      ⟪x - x₀, r⟫_ℝ ≤ ‖x - x₀‖ * ‖r‖ := real_inner_le_norm _ _
      _ < (-⟪x₀, r⟫_ℝ / ‖r‖) * ‖r‖ := mul_lt_mul_of_pos_right (lt_of_lt_of_le hx₁ hle_ε₁) hr_pos
      _ = -⟪x₀, r⟫_ℝ := div_mul_cancel₀ _ hr_pos.ne'
    have heq : ⟪x, r⟫_ℝ = ⟪x₀, r⟫_ℝ + ⟪x - x₀, r⟫_ℝ := by rw [inner_sub_left]; ring
    linarith
  have hV_gap_x : ∀ v ∈ V_sub, ∀ v₀ ∈ V₀, ⟪x, v⟫_ℝ < ⟪x, v₀⟫_ℝ := fun v hv v₀ hv₀ ↦ by
    have hVs : V_sub.Nonempty := ⟨v, hv⟩
    have hle_ε₂ : ε₂ ≤ (μ₀ - ⟪x₀, v⟫_ℝ) / diam_V := by
      simpa only [ε₂, hVs, ↓reduceDIte] using V_sub.inf'_le (fun u ↦ (μ₀ - ⟪x₀, u⟫_ℝ) / diam_V) hv
    have hnorm_le : ‖v - v₀‖ ≤ diam_V := by
      have h1 := V.le_sup' (fun u ↦ 2 * ‖u‖) (Finset.mem_filter.mp hv).1
      have h2 := V.le_sup' (fun u ↦ 2 * ‖u‖) (Finset.mem_filter.mp hv₀).1
      dsimp only [diam_V]; linarith [norm_sub_le v v₀]
    have hdiff : ⟪x - x₀, v - v₀⟫_ℝ < μ₀ - ⟪x₀, v⟫_ℝ := calc
      ⟪x - x₀, v - v₀⟫_ℝ ≤ ‖x - x₀‖ * ‖v - v₀‖ := real_inner_le_norm _ _
      _ ≤ ‖x - x₀‖ * diam_V := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
      _ < ((μ₀ - ⟪x₀, v⟫_ℝ) / diam_V) * diam_V :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le hx₂ hle_ε₂) hdiam_pos
      _ = μ₀ - ⟪x₀, v⟫_ℝ := div_mul_cancel₀ _ hdiam_pos.ne'
    have hid : ⟪x, v⟫_ℝ - ⟪x, v₀⟫_ℝ = (⟪x₀, v⟫_ℝ - μ₀) + ⟪x - x₀, v - v₀⟫_ℝ := by
      rw [← (Finset.mem_filter.mp hv₀).2, inner_sub_left, inner_sub_right, inner_sub_right]; ring
    linarith
  change maximizerSet P x = maximizerSet (maximizerSet P x₀) x ∧
    supportFun P x = supportFun (piFace P x₀) x
  rw [← maximizerSet_eq_piFace P x₀, hF₀_eq]
  by_cases hpos_R₀ : ∃ r ∈ R₀, 0 < ⟪x, r⟫_ℝ
  · have ⟨r, hr₀, hpos⟩ := hpos_R₀
    obtain ⟨htop_P, hmax_P⟩ := conv_add_cone_of_ray_pos hVne ⟨r, (Finset.mem_filter.mp hr₀).1, hpos⟩
    obtain ⟨htop_F, hmax_F⟩ := conv_add_cone_of_ray_pos hV₀ne hpos_R₀
    exact ⟨hmax_P.trans hmax_F.symm, htop_P.trans htop_F.symm⟩
  · push Not at hpos_R₀
    have hR_x_le : ∀ r ∈ R, ⟪x, r⟫_ℝ ≤ 0 := fun r hr ↦ by
      by_cases hr0 : ⟪x₀, r⟫_ℝ = 0
      · exact hpos_R₀ r (Finset.mem_filter.mpr ⟨hr, hr0⟩)
      · exact (hR_neg_x r (Finset.mem_filter.mpr ⟨hr, hr0⟩)).le
    obtain ⟨hsup_P, hmax_P⟩ := conv_add_cone_of_nonpos hVne hR_x_le
    obtain ⟨hsup_F, hmax_F⟩ := conv_add_cone_of_nonpos hV₀ne hpos_R₀
    have hμ_eq : V.sup' hVne (fun v ↦ ⟪x, v⟫_ℝ) = V₀.sup' hV₀ne (fun v ↦ ⟪x, v⟫_ℝ) := by
      refine le_antisymm (Finset.sup'_le _ _ fun v hv ↦ ?_)
        (Finset.sup'_le _ _ fun v hv ↦ V.le_sup' (fun u ↦ ⟪x, u⟫_ℝ) (Finset.mem_filter.mp hv).1)
      by_cases hv0 : ⟪x₀, v⟫_ℝ = μ₀
      · exact V₀.le_sup' (fun u ↦ ⟪x, u⟫_ℝ) (Finset.mem_filter.mpr ⟨hv, hv0⟩)
      · have ⟨v₀, hv₀⟩ := hV₀ne
        exact (hV_gap_x v (Finset.mem_filter.mpr ⟨hv, hv0⟩) v₀ hv₀).le.trans
          (V₀.le_sup' (fun u ↦ ⟪x, u⟫_ℝ) hv₀)
    let μ_x := V₀.sup' hV₀ne (fun v ↦ ⟪x, v⟫_ℝ)
    have hV_set_eq : {v ∈ (V : Set _) | ⟪x, v⟫_ℝ = μ_x} = {v ∈ (V₀ : Set _) | ⟪x, v⟫_ℝ = μ_x} := by
      ext v; simp only [Finset.mem_coe]
      refine ⟨fun ⟨hv, hx_eq⟩ ↦ ⟨?_, hx_eq⟩,
        fun ⟨hv₀, hx_eq⟩ ↦ ⟨(Finset.mem_filter.mp hv₀).1, hx_eq⟩⟩
      by_contra hv₀
      have ⟨v₀_max, hv₀_max, hv₀_sup⟩ := V₀.exists_mem_eq_sup' hV₀ne (fun u ↦ ⟪x, u⟫_ℝ)
      have hlt := hV_gap_x v
        (Finset.mem_filter.mpr ⟨hv, fun h ↦ hv₀ (Finset.mem_filter.mpr ⟨hv, h⟩)⟩) v₀_max hv₀_max
      dsimp only [μ_x] at hx_eq; linarith
    have hR_set_eq : {r ∈ (R : Set _) | ⟪x, r⟫_ℝ = 0} = {r ∈ (R₀ : Set _) | ⟪x, r⟫_ℝ = 0} := by
      ext r; simp only [Finset.mem_coe]
      refine ⟨fun ⟨hr, hx_eq⟩ ↦ ⟨?_, hx_eq⟩,
        fun ⟨hr₀, hx_eq⟩ ↦ ⟨(Finset.mem_filter.mp hr₀).1, hx_eq⟩⟩
      by_contra hr₀
      have hr_neg : r ∈ R_neg :=
        Finset.mem_filter.mpr ⟨hr, fun h ↦ hr₀ (Finset.mem_filter.mpr ⟨hr, h⟩)⟩
      linarith [hR_neg_x r hr_neg]
    dsimp only [P] at hsup_P hmax_P ⊢
    rw [hmax_P, hmax_F, hsup_P, hsup_F, hμ_eq]; exact ⟨by rw [hV_set_eq, hR_set_eq], rfl⟩

/-- **Sticky face sensitivity for convex polyhedra (maximizer-set form)**: for any convex
polyhedron `P` and objective `x₀`, all `x` sufficiently close to `x₀` have the same maximizers on
`P` as on `maximizerSet P x₀`. -/
theorem sticky_face_maximizerSet {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : TauCeti.IsConvexPolyhedron P) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ ε > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖x - x₀‖ < ε →
      maximizerSet P x = maximizerSet (maximizerSet P x₀) x := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun x _ ↦ by simp⟩
  obtain ⟨V, R, hVne, hP_eq, _⟩ := exists_finset_conv_add_cone_of_isConvexPolyhedron_euc hP hne
  rw [hP_eq]
  by_cases hpos_R : ∃ r ∈ R, 0 < ⟪x₀, r⟫_ℝ
  · have ⟨r₀, hr₀, hpos₀⟩ := hpos_R
    have hr₀_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos₀
    refine ⟨⟪x₀, r₀⟫_ℝ / ‖r₀‖, div_pos hpos₀ hr₀_pos, fun x hx ↦ ?_⟩
    have hpos_x : 0 < ⟪x, r₀⟫_ℝ := by
      have hdiff : ⟪x₀ - x, r₀⟫_ℝ < ⟪x₀, r₀⟫_ℝ := calc
        ⟪x₀ - x, r₀⟫_ℝ ≤ ‖x₀ - x‖ * ‖r₀‖ := real_inner_le_norm _ _
        _ = ‖x - x₀‖ * ‖r₀‖ := by rw [norm_sub_rev]
        _ < (⟪x₀, r₀⟫_ℝ / ‖r₀‖) * ‖r₀‖ := mul_lt_mul_of_pos_right hx hr₀_pos
        _ = ⟪x₀, r₀⟫_ℝ := div_mul_cancel₀ _ hr₀_pos.ne'
      have hid : ⟪x, r₀⟫_ℝ = ⟪x₀, r₀⟫_ℝ - ⟪x₀ - x, r₀⟫_ℝ := by rw [inner_sub_left]; ring
      linarith
    change maximizerSet (convAddCone V R) x =
      maximizerSet (maximizerSet (convAddCone V R) x₀) x
    rw [(conv_add_cone_of_ray_pos hVne hpos_R).2,
      (conv_add_cone_of_ray_pos hVne ⟨r₀, hr₀, hpos_x⟩).2, maximizerSet_empty]
  · push Not at hpos_R
    obtain ⟨ε, hε, hsticky⟩ := sticky_eps_of_finset_conv_add_cone hVne hpos_R
    exact ⟨ε, hε, fun x hx ↦ (hsticky x hx).1⟩

/-- **Sticky face sensitivity for convex polyhedra (support-function form)**: if `P` is a nonempty
convex polyhedron and `supportFun P x₀ < ⊤`, then `piFace P x₀` is nonempty and `supportFun P x`
equals `supportFun (piFace P x₀) x` for all `x` sufficiently close to `x₀`. -/
theorem sticky_face_supportFun {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbdd : supportFun P x₀ < ⊤) :
    (piFace P x₀).Nonempty ∧
      ∃ ε > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖x - x₀‖ < ε →
        supportFun P x = supportFun (piFace P x₀) x := by
  obtain ⟨V, R, hVne, hP_eq, _⟩ := exists_finset_conv_add_cone_of_isConvexPolyhedron_euc hP hne
  have hP_eq' : P = convAddCone V R := hP_eq
  have hR_le : ∀ r ∈ R, ⟪x₀, r⟫_ℝ ≤ 0 := by
    intro r hr; by_contra hgt; push Not at hgt
    have htop := (conv_add_cone_of_ray_pos hVne ⟨r, hr, hgt⟩).1
    rw [← hP_eq'] at htop; exact lt_irrefl ⊤ (htop ▸ hbdd)
  have ⟨v_max, hv_max, hv_eq⟩ := V.exists_mem_eq_sup' hVne (fun v ↦ ⟪x₀, v⟫_ℝ)
  have hface_ne : (piFace P x₀).Nonempty := by
    have hsup := (conv_add_cone_of_nonpos hVne hR_le).1
    rw [← hP_eq'] at hsup
    refine ⟨v_max, hP_eq ▸ Set.mem_add.mpr ⟨v_max, subset_convexHull ℝ _ hv_max, 0,
      Submodule.zero_mem _, add_zero _⟩, by rw [hsup, ← hv_eq]⟩
  obtain ⟨ε, hε, hsticky⟩ := sticky_eps_of_finset_conv_add_cone hVne hR_le
  exact ⟨hface_ne, ε, hε, fun x hx ↦ by simpa only [← hP_eq'] using (hsticky x hx).2⟩

/-! ### 3. Face neighborhoods and Motzkin sticky face generalization -/

/-- The `δ`-neighborhood `F_δ = {x ∈ K | ∃ x' ∈ F, ‖x - x'‖ ≤ δ}` of `F` inside `K`. -/
def faceNeighborhood {n : ℕ} (K F : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ K | ∃ x' ∈ F, ‖x - x'‖ ≤ δ}

/-- Definitional unfolding of `faceNeighborhood`. -/
lemma faceNeighborhood_def {n : ℕ} (K F : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    faceNeighborhood K F δ = {x ∈ K | ∃ x' ∈ F, ‖x - x'‖ ≤ δ} := by rfl

/-- Membership characterization for `faceNeighborhood`. -/
@[simp, grind =] lemma mem_faceNeighborhood_iff {n : ℕ}
    {K F : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ faceNeighborhood K F δ ↔ x ∈ K ∧ ∃ x' ∈ F, ‖x - x'‖ ≤ δ := by rfl

/-- `faceNeighborhood K F δ` is always contained in `K`. -/
lemma faceNeighborhood_subset {n : ℕ} (K F : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    faceNeighborhood K F δ ⊆ K := fun _ hx ↦ hx.1

/-- When `F ⊆ K` and `0 ≤ δ`, `F` is contained in `faceNeighborhood K F δ`. -/
lemma self_subset_faceNeighborhood {n : ℕ} {K F : Set (EuclideanSpace ℝ (Fin n))}
    (hFK : F ⊆ K) {δ : ℝ} (hδ : 0 ≤ δ) : F ⊆ faceNeighborhood K F δ :=
  fun x hx ↦ ⟨hFK hx, x, hx, by simpa using hδ⟩

/-- **Motzkin decomposition of a nonempty `π`-face**: if `K = C + PointedCone.hull ℝ R` for a
finite ray set `R` and `(piFace K π).Nonempty`, then `piFace K π` decomposes as
`(piFace K π ∩ C) + PointedCone.hull ℝ {r ∈ R | ⟪π, r⟫_ℝ = 0}`. -/
theorem piFace_motzkin_eq {n : ℕ} {K C : Set (EuclideanSpace ℝ (Fin n))}
    {R : Finset (EuclideanSpace ℝ (Fin n))} {π : EuclideanSpace ℝ (Fin n)}
    (hK_eq : K = C + (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))))
    (hne : (piFace K π).Nonempty) :
    piFace K π = (piFace K π ∩ C) +
      (PointedCone.hull ℝ {r ∈ (R : Set (EuclideanSpace ℝ (Fin n))) | ⟪π, r⟫_ℝ = 0} :
        Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨x₀, hx₀K, hx₀_eq⟩ := hne
  let μ₀ : ℝ := ⟪π, x₀⟫_ℝ
  have hsup : supportFun K π = (μ₀ : EReal) := hx₀_eq.symm
  obtain ⟨c₀_base, hc₀_base, _, _, _⟩ := Set.mem_add.mp (hK_eq ▸ hx₀K)
  have hR_le : ∀ r ∈ R, ⟪π, r⟫_ℝ ≤ 0 := fun r hr ↦ by
    by_contra hpos; push Not at hpos
    have htop : supportFun K π = ⊤ := supportFun_eq_top_of_ray_pos hpos fun t ht ↦ by
      rw [hK_eq]
      exact Set.mem_add.mpr ⟨c₀_base, hc₀_base, t • r,
        PointedCone.smul_mem _ ht (PointedCone.subset_hull hr), rfl⟩
    exact EReal.coe_ne_top μ₀ (hsup ▸ htop)
  have hC_le : ∀ c ∈ C, ⟪π, c⟫_ℝ ≤ μ₀ := fun c hc ↦
    EReal.coe_le_coe_iff.mp (hsup ▸ le_supportFun
      (hK_eq ▸ Set.mem_add.mpr ⟨c, hc, 0, Submodule.zero_mem _, add_zero _⟩))
  ext x; constructor
  · intro hx
    obtain ⟨hxK, hx_eq⟩ := mem_piFace_iff.mp hx
    rw [hsup, EReal.coe_eq_coe_iff] at hx_eq
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_add.mp (hK_eq ▸ hxK)
    rw [inner_add_right] at hx_eq
    have hc_le := hC_le c hc; have hd_le := inner_nonpos_of_mem_hull hR_le hd
    have hc_eq : ⟪π, c⟫_ℝ = μ₀ := by linarith
    have hcK : c ∈ K := hK_eq ▸ Set.mem_add.mpr ⟨c, hc, 0, Submodule.zero_mem _, add_zero _⟩
    exact Set.mem_add.mpr ⟨c, ⟨⟨hcK, by rw [hsup, hc_eq]⟩, hc⟩,
      d, mem_hull_filter_of_inner_eq_zero hR_le hd (by linarith), rfl⟩
  · rintro ⟨c, ⟨⟨_, hc_eq⟩, hcC⟩, d, hd, rfl⟩
    have hd_hull : d ∈ PointedCone.hull ℝ (R : Set _) := Submodule.span_mono (Set.sep_subset _ _) hd
    have hd_eq : ⟪π, d⟫_ℝ = 0 :=
      le_antisymm (inner_nonpos_of_mem_hull (fun r hr ↦ (Set.mem_sep_iff.mp hr).2.le) hd) (by
        have hle := inner_nonpos_of_mem_hull (c := -π)
          (fun r hr ↦ by simp [(Set.mem_sep_iff.mp hr).2]) hd
        rw [inner_neg_left] at hle; linarith)
    exact ⟨hK_eq ▸ Set.mem_add.mpr ⟨c, hcC, d, hd_hull, rfl⟩,
      by rw [inner_add_right, hd_eq, add_zero, hc_eq]⟩

private lemma tendsto_inv_nat_add_one : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Motzkin sticky face generalization**: if `K` is Motzkin-decomposable with polyhedral
recession cone, `piFace K π` is a supporting face of `K`, and `0 < δ`, then `supportFun K π'`
agrees with `supportFun (faceNeighborhood K (piFace K π) δ) π'` for all `π'` sufficiently close
to `π`. -/
theorem sticky_face_motzkin_generalization {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsMotzkinDecomposable K) (hrec : IsPolyhedralCone (Set.recessionCone ℝ K))
    {π : EuclideanSpace ℝ (Fin n)} (hface : IsSupportingFace K π) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ π' : EuclideanSpace ℝ (Fin n), ‖π' - π‖ < ε →
      supportFun K π' = supportFun (faceNeighborhood K (piFace K π) δ) π' := by
  classical
  obtain ⟨C, D, hCcomp, _, hDclosed, hK_CD⟩ := hK
  have ⟨_, _, hface_ne⟩ := hface; have ⟨x₀, hx₀_face⟩ := hface_ne
  let μ₀ : ℝ := ⟪π, x₀⟫_ℝ
  have hsup_π : supportFun K π = (μ₀ : EReal) := hx₀_face.2.symm
  have hCne : C.Nonempty := by
    obtain ⟨c, hc, _, _, _⟩ := Set.mem_add.mp (hK_CD ▸ hx₀_face.1); exact ⟨c, hc⟩
  have hD_eq_rec : (D : Set (EuclideanSpace ℝ (Fin n))) = Set.recessionCone ℝ K := by
    rw [hK_CD, recessionCone_compact_add_closedCone hCcomp hCne hDclosed]
  obtain ⟨R, hR_hull⟩ := hrec
  have hK_eq : K = C + (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hK_CD, hD_eq_rec, congrArg SetLike.coe hR_hull.symm]
  have hF_decomp := piFace_motzkin_eq hK_eq hface_ne
  obtain ⟨c₀, hc₀_inter, _, _, _⟩ := Set.mem_add.mp (hF_decomp ▸ hx₀_face)
  have hc₀_face : c₀ ∈ piFace K π := hc₀_inter.1
  have hc₀_eq : ⟪π, c₀⟫_ℝ = μ₀ := EReal.coe_eq_coe_iff.mp (hsup_π ▸ hc₀_face.2)
  have hR_le : ∀ r ∈ R, ⟪π, r⟫_ℝ ≤ 0 := fun r hr ↦ by
    by_contra hpos; push Not at hpos
    have ⟨c_base, hc_base⟩ := hCne
    have hr_mem : r ∈ (R : Set (EuclideanSpace ℝ (Fin n))) := hr
    have htop : supportFun K π = ⊤ := supportFun_eq_top_of_ray_pos hpos fun t ht ↦ by
      rw [hK_eq]
      exact Set.mem_add.mpr ⟨c_base, hc_base, t • r,
        PointedCone.smul_mem _ ht (PointedCone.subset_hull hr_mem), rfl⟩
    exact EReal.coe_ne_top μ₀ (hsup_π ▸ htop)
  let F_δ := faceNeighborhood K (piFace K π) δ
  have hF_sub_Fδ : piFace K π ⊆ F_δ := self_subset_faceNeighborhood (piFace_subset K π) hδ.le
  by_contra hnot; push Not at hnot
  have hex_seq : ∀ k : ℕ, ∃ π_k : EuclideanSpace ℝ (Fin n),
      ‖π_k - π‖ < ((k : ℝ) + 1)⁻¹ ∧ supportFun F_δ π_k < supportFun K π_k := fun k ↦ by
    obtain ⟨π_k, hnorm, hne_sup⟩ := hnot (((k : ℝ) + 1)⁻¹) (by positivity)
    exact ⟨π_k, hnorm, lt_of_le_of_ne (supportFun_mono (faceNeighborhood_subset _ _ _) π_k)
      hne_sup.symm⟩
  choose seq hseq_norm hseq_lt using hex_seq
  have hseq_tend : Tendsto seq atTop (𝓝 π) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hseq_norm k).le) tendsto_inv_nat_add_one
  have hev_R : ∀ᶠ k in atTop, ∀ r ∈ R, ⟪seq k, r⟫_ℝ ≤ 0 := by
    rw [eventually_all_finset]; intro r hr
    rcases (hR_le r hr).eq_or_lt with hr0 | hr_lt
    · refine Eventually.of_forall fun k ↦ ?_
      by_contra hpos; push Not at hpos
      let R₀_set : Set (EuclideanSpace ℝ (Fin n)) := {u ∈ (R : Set _) | ⟪π, u⟫_ℝ = 0}
      have hr_R₀ : r ∈ R₀_set := ⟨hr, hr0⟩
      have htop : supportFun F_δ (seq k) = ⊤ :=
        supportFun_eq_top_of_ray_pos hpos fun t ht ↦ hF_sub_Fδ <| by
          rw [hF_decomp]
          exact Set.mem_add.mpr ⟨c₀, hc₀_inter, t • r,
            PointedCone.smul_mem _ ht (PointedCone.subset_hull hr_R₀), rfl⟩
      exact lt_irrefl ⊤ (lt_of_lt_of_le (htop ▸ hseq_lt k) le_top)
    · exact ((hseq_tend.inner tendsto_const_nhds).eventually (gt_mem_nhds hr_lt)).mono fun _ h ↦
        h.le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_R
  let seq' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ seq (k + N₁)
  have hseq'_tend : Tendsto seq' atTop (𝓝 π) := hseq_tend.comp (tendsto_add_atTop_nat N₁)
  have hex_y : ∀ k : ℕ, ∃ y : EuclideanSpace ℝ (Fin n),
      y ∈ C ∧ y ∉ F_δ ∧ ⟪seq' k, c₀⟫_ℝ < ⟪seq' k, y⟫_ℝ := fun k ↦ by
    obtain ⟨_, ⟨x_k, hx_k, rfl⟩, hx_gt⟩ := lt_sSup_iff.mp (hseq_lt (k + N₁))
    obtain ⟨y_k, hy_k, d_k, hd_k, rfl⟩ := Set.mem_add.mp (hK_eq ▸ hx_k)
    have hd_le := inner_nonpos_of_mem_hull (hN₁ (k + N₁) (Nat.le_add_left N₁ k)) hd_k
    have hy_gt : supportFun F_δ (seq' k) < (⟪seq' k, y_k⟫_ℝ : EReal) :=
      lt_of_lt_of_le hx_gt (EReal.coe_le_coe_iff.mpr (by rw [inner_add_right]; linarith))
    exact ⟨y_k, hy_k, fun hm ↦ not_le_of_gt hy_gt (le_supportFun hm),
      EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt (le_supportFun (hF_sub_Fδ hc₀_face)) hy_gt)⟩
  choose y hy_C hy_not_Fδ hy_gt using hex_y
  obtain ⟨y_star, hy_star_C, φ, hφ_strict, hφ_lim⟩ := hCcomp.isSeqCompact hy_C
  have hge_μ₀ : μ₀ ≤ ⟪π, y_star⟫_ℝ := le_of_tendsto_of_tendsto
    (hc₀_eq ▸ ((hseq'_tend.comp hφ_strict.tendsto_atTop).inner tendsto_const_nhds))
    ((hseq'_tend.comp hφ_strict.tendsto_atTop).inner hφ_lim)
    (Eventually.of_forall fun k ↦ (hy_gt (φ k)).le)
  have hy_star_K : y_star ∈ K :=
    hK_eq ▸ Set.mem_add.mpr ⟨y_star, hy_star_C, 0, Submodule.zero_mem _, add_zero _⟩
  have hle_μ₀ : ⟪π, y_star⟫_ℝ ≤ μ₀ := EReal.coe_le_coe_iff.mp (hsup_π ▸ le_supportFun hy_star_K)
  have hy_star_face : y_star ∈ piFace K π :=
    ⟨hy_star_K, by rw [hsup_π, EReal.coe_eq_coe_iff]; linarith⟩
  obtain ⟨k₀, hk₀⟩ :=
    ((tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim).eventually (gt_mem_nhds hδ)).exists
  exact hy_not_Fδ (φ k₀) ⟨hK_eq ▸ Set.mem_add.mpr ⟨y (φ k₀), hy_C (φ k₀), 0,
    Submodule.zero_mem _, add_zero _⟩, y_star, hy_star_face, hk₀.le⟩

/-! ### 4. Recession cone invariance of the Chvátal–Gomory closure -/

private lemma recessionCone_le_of_nonempty_subset {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hA_ne : A.Nonempty) (hAB : A ⊆ B) : Set.recessionCone ℝ A ≤ Set.recessionCone ℝ B := by
  obtain ⟨x₀, hx₀⟩ := hA_ne; intro r hr; rw [Set.mem_recessionCone] at hr ⊢; intro y hy t ht
  let α : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    (1 - α k) • y + α k • (x₀ + (((k : ℝ) + 1) * t) • r)
  have hw_mem : ∀ k : ℕ, w k ∈ B := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hα_pos : 0 < α k := inv_pos.mpr (by linarith)
    exact hB_conv hy (hAB (hr x₀ hx₀ (((k : ℝ) + 1) * t) (mul_nonneg (by linarith) ht)))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hk1)) hα_pos.le (sub_add_cancel 1 (α k))
  have hw_eq : ∀ k : ℕ, w k = (1 - α k) • y + α k • x₀ + t • r := fun k ↦ by
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [w, α]; rw [smul_add, smul_smul, inv_mul_cancel_left₀ hk_ne, add_assoc]
  have hw_tend : Tendsto w atTop (𝓝 (y + t • r)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_nat_add_one).smul_const y
    have h2 := tendsto_inv_nat_add_one.smul_const x₀
    have hlim : Tendsto (fun k ↦ (1 - α k) • y + α k • x₀ + t • r) atTop (𝓝 (y + t • r)) := by
      simpa using (h1.add h2).add (tendsto_const_nhds (x := t • r))
    exact hlim.congr fun k ↦ (hw_eq k).symm
  exact hB_closed.mem_of_tendsto hw_tend (Eventually.of_forall hw_mem)

/-- **Recession cone invariance of the Chvátal–Gomory closure**: for any closed convex set `K`
whose Chvátal–Gomory closure `cgClosure K` is nonempty, `cgClosure K` and `K` have the exact same
recession cone. -/
theorem recessionCone_cgClosure_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (hne : (cgClosure K).Nonempty) :
    Set.recessionCone ℝ (cgClosure K) = Set.recessionCone ℝ K := by
  refine le_antisymm (recessionCone_le_of_nonempty_subset hclosed hconv hne (cgClosure_subset K)) ?_
  intro r hr; rw [Set.mem_recessionCone] at hr ⊢; intro x hx t ht
  refine ⟨hr x hx.1 t ht, Set.mem_iInter.mpr fun c ↦ ?_⟩
  rw [cgHalfspace_def, Set.mem_ofPred_eq]
  rcases le_or_gt ⟪intVec c, r⟫_ℝ 0 with hle | hpos
  · have hinner_le : ⟪intVec c, x + t • r⟫_ℝ ≤ ⟪intVec c, x⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht hle]
    exact (EReal.coe_le_coe_iff.mpr hinner_le).trans (Set.mem_iInter.mp hx.2 c)
  · rw [supportFun_eq_top_of_ray_pos hpos (hr x hx.1), erealFloor_top]; exact le_top

/-! ### 5. Dey–Morán rational recession cone necessity for polyhedral integer hulls -/

private lemma norm_le_sum_abs_euc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ j : Fin n, |x.ofLp j| := by
  conv_lhs => rw [show x = ∑ i : Fin n, x.ofLp i • EuclideanSpace.single i (1 : ℝ) by
    ext j; simp [Pi.single_apply]]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

private lemma exists_gt_nat_smul_near_intVec {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ (q : ℕ) (w : Fin n → ℤ), M < q ∧ ‖(q : ℝ) • r - intVec w‖ < ε := by
  let N : ℕ := ⌊(n : ℝ) / ε⌋₊ + 1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hn_div_lt : (n : ℝ) / (N : ℝ) < ε := by
    have hlt : (n : ℝ) / ε < (N : ℝ) := by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hNR_pos]; linarith [(div_lt_iff₀ hε).mp hlt]
  let K_pts : ℕ := Fintype.card (Fin n → Fin N) + 1
  let m : Fin K_pts → ℕ := fun a ↦ a.1 * (M + 1)
  let box : Fin K_pts → (Fin n → Fin N) := fun a i ↦
    ⟨⌊(N : ℝ) * Int.fract ((m a : ℝ) * r.ofLp i)⌋₊, by
      have h0 : 0 ≤ (N : ℝ) * Int.fract ((m a : ℝ) * r.ofLp i) :=
        mul_nonneg hNR_pos.le (Int.fract_nonneg _)
      have h1 : (N : ℝ) * Int.fract ((m a : ℝ) * r.ofLp i) < (N : ℝ) := by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hNR_pos
      exact (Nat.floor_lt h0).mpr h1⟩
  obtain ⟨a₁, a₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp [K_pts])
  obtain ⟨b₁, b₂, hlt, hbox_eq⟩ : ∃ b₁ b₂ : Fin K_pts, b₁.1 < b₂.1 ∧ box b₁ = box b₂ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨a₁, a₂, hlt, hbox⟩
    · exact ⟨a₂, a₁, hgt, hbox.symm⟩
  let q : ℕ := (b₂.1 - b₁.1) * (M + 1)
  have hq_gt : M < q := by
    have hmul := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlt)); omega
  let w : Fin n → ℤ := fun i ↦ ⌊(m b₂ : ℝ) * r.ofLp i⌋ - ⌊(m b₁ : ℝ) * r.ofLp i⌋
  refine ⟨q, w, hq_gt, ?_⟩
  have hcoord : ∀ i : Fin n, |((q : ℝ) • r - intVec w).ofLp i| ≤ 1 / (N : ℝ) := fun i ↦ by
    have hm_sub : (q : ℝ) = (m b₂ : ℝ) - (m b₁ : ℝ) := by
      rw [show q = m b₂ - m b₁ from Nat.sub_mul b₂.1 b₁.1 (M + 1),
        Nat.cast_sub (Nat.mul_le_mul_right (M + 1) hlt.le)]
    have hval : ((q : ℝ) • r - intVec w).ofLp i =
        Int.fract ((m b₂ : ℝ) * r.ofLp i) - Int.fract ((m b₁ : ℝ) * r.ofLp i) := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec_ofLp, w, hm_sub,
        Int.cast_sub, Int.fract]; ring
    rw [hval]
    let f₁ := Int.fract ((m b₁ : ℝ) * r.ofLp i)
    let f₂ := Int.fract ((m b₂ : ℝ) * r.ofLp i)
    have hf₁_nn : 0 ≤ (N : ℝ) * f₁ := mul_nonneg hNR_pos.le (Int.fract_nonneg _)
    have hf₂_nn : 0 ≤ (N : ℝ) * f₂ := mul_nonneg hNR_pos.le (Int.fract_nonneg _)
    have hfl_eq : ⌊(N : ℝ) * f₁⌋₊ = ⌊(N : ℝ) * f₂⌋₊ := congrArg Fin.val (congrFun hbox_eq i)
    let k_fl : ℝ := (⌊(N : ℝ) * f₁⌋₊ : ℝ)
    have h₁_lo : k_fl ≤ (N : ℝ) * f₁ := Nat.floor_le hf₁_nn
    have h₁_hi : (N : ℝ) * f₁ < k_fl + 1 := Nat.lt_floor_add_one _
    have h₂_lo : k_fl ≤ (N : ℝ) * f₂ := by dsimp only [k_fl]; rw [hfl_eq]; exact Nat.floor_le hf₂_nn
    have h₂_hi : (N : ℝ) * f₂ < k_fl + 1 := by
      dsimp only [k_fl]; rw [hfl_eq]; exact Nat.lt_floor_add_one _
    have habs_mul : |(N : ℝ) * (f₂ - f₁)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hNR_pos] at habs_mul; exact (le_div_iff₀' hNR_pos).mpr habs_mul
  calc ‖(q : ℝ) • r - intVec w‖ ≤ ∑ i : Fin n, |((q : ℝ) • r - intVec w).ofLp i| :=
        norm_le_sum_abs_euc _
    _ ≤ ∑ _i : Fin n, (1 / (N : ℝ)) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (n : ℝ) / (N : ℝ) := by simp [div_eq_mul_inv]
    _ < ε := hn_div_lt

private lemma recessionCone_integerHullEuc_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (hint : (interior K ∩ intPointsEuc n).Nonempty)
    (hpoly : TauCeti.IsConvexPolyhedron (integerHullEuc K)) :
    Set.recessionCone ℝ (integerHullEuc K) = Set.recessionCone ℝ K := by
  obtain ⟨z₀, hz₀_int, hz₀_Z⟩ := hint
  have hz₀_PI : z₀ ∈ integerHullEuc K := subset_convexHull ℝ _ ⟨interior_subset hz₀_int, hz₀_Z⟩
  refine le_antisymm (recessionCone_le_of_nonempty_subset hclosed hconv ⟨z₀, hz₀_PI⟩
    (convexHull_min Set.inter_subset_left hconv)) ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀_int)
  obtain ⟨u₀, rfl⟩ := hz₀_Z
  intro r hr; rw [Set.mem_recessionCone] at hr ⊢; intro y hy t ht
  choose q w hq_gt hqw_norm using fun k : ℕ ↦ exists_gt_nat_smul_near_intVec r hε (k + 1)
  have hzw_mem : ∀ k : ℕ, intVec u₀ + intVec (w k) ∈ integerHullEuc K := fun k ↦ by
    refine subset_convexHull ℝ _ ⟨?_, ⟨u₀ + w k, intVec_add u₀ (w k)⟩⟩
    have hpert : intVec u₀ + (intVec (w k) - (q k : ℝ) • r) ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_sub_rev]; exact hqw_norm k)
    convert hr _ hpert (q k : ℝ) (Nat.cast_nonneg _) using 1; abel
  let α : ℕ → ℝ := fun k ↦ t / (q k : ℝ)
  let p : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    (1 - α k) • y + α k • (intVec u₀ + intVec (w k))
  have hev_mem : ∀ᶠ k : ℕ in atTop, p k ∈ integerHullEuc K := by
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with k hk
    have hqk_ge : (k + 2 : ℝ) ≤ (q k : ℝ) := by exact_mod_cast (hq_gt k : k + 2 ≤ q k)
    have hqk_pos : 0 < (q k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht_le : t ≤ (q k : ℝ) := (Nat.le_ceil t).trans ((Nat.cast_le.mpr hk).trans (by linarith))
    exact hpoly.convex hy (hzw_mem k) (sub_nonneg.mpr ((div_le_one hqk_pos).mpr ht_le))
      (div_nonneg ht hqk_pos.le) (sub_add_cancel 1 (α k))
  have hp_tend : Tendsto p atTop (𝓝 (y + t • r)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C_bound : ℝ := t * (‖intVec u₀ - y‖ + ε)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun k : ℕ ↦ C_bound * ((k : ℝ) + 1)⁻¹) ?_
      (by simpa using tendsto_const_nhds.mul tendsto_inv_nat_add_one)
    filter_upwards [eventually_ge_atTop 0] with k _
    have hqk_ge : ((k : ℝ) + 1) ≤ (q k : ℝ) := by exact_mod_cast (hq_gt k).le
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hqk_pos : (0 : ℝ) < (q k : ℝ) := lt_of_lt_of_le hk1_pos hqk_ge
    have hα_nn : 0 ≤ α k := div_nonneg ht hqk_pos.le
    have hdiff : p k - (y + t • r) =
        α k • (intVec u₀ - y) + α k • (intVec (w k) - (q k : ℝ) • r) := by
      have hmul : α k * (q k : ℝ) = t := div_mul_cancel₀ t hqk_pos.ne'
      dsimp only [p]; rw [sub_smul, one_smul, smul_add, smul_sub, smul_sub, smul_smul, hmul]; abel
    rw [hdiff]
    calc ‖α k • (intVec u₀ - y) + α k • (intVec (w k) - (q k : ℝ) • r)‖
        ≤ ‖α k • (intVec u₀ - y)‖ + ‖α k • (intVec (w k) - (q k : ℝ) • r)‖ := norm_add_le _ _
      _ = α k * (‖intVec u₀ - y‖ + ‖(q k : ℝ) • r - intVec (w k)‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα_nn,
            norm_sub_rev (intVec (w k)) ((q k : ℝ) • r), mul_add]
      _ ≤ α k * (‖intVec u₀ - y‖ + ε) :=
          mul_le_mul_of_nonneg_left (by linarith [hqw_norm k]) hα_nn
      _ = C_bound / (q k : ℝ) := by dsimp only [α, C_bound]; ring
      _ ≤ C_bound / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_left (mul_nonneg ht (by positivity)) hk1_pos hqk_ge
      _ = C_bound * ((k : ℝ) + 1)⁻¹ := div_eq_mul_inv _ _
  exact hpoly.isClosed.mem_of_tendsto hp_tend hev_mem

private lemma extreme_convex_eq_convexHull_inter {n : ℕ}
    {S F : Set (EuclideanSpace ℝ (Fin n))} (hF_conv : Convex ℝ F)
    (hF_ext : IsExtreme ℝ (convexHull ℝ S) F) : F = convexHull ℝ (S ∩ F) :=
  Set.Subset.antisymm (fun _ hx ↦ hF_ext.convexHull_inter_subset subset_rfl ⟨hF_ext.subset hx, hx⟩)
    (convexHull_min Set.inter_subset_right hF_conv)

private lemma isExtreme_maximizerSet {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) : IsExtreme ℝ S (maximizerSet S c) := by
  refine ⟨maximizerSet_subset S c, fun x₁ hx₁ x₂ hx₂ x hx ⟨a, b, ha, hb, hab, heq⟩ ↦ ⟨hx₁, ?_⟩⟩
  intro y hy
  have h1 : ⟪c, x₁⟫_ℝ ≤ ⟪c, x⟫_ℝ := hx.2 x₁ hx₁
  have h2 : ⟪c, x₂⟫_ℝ ≤ ⟪c, x⟫_ℝ := hx.2 x₂ hx₂
  have hcomb : a * ⟪c, x₁⟫_ℝ + b * ⟪c, x₂⟫_ℝ = ⟪c, x⟫_ℝ := by
    simpa [inner_add_right, real_inner_smul_right] using congrArg (⟪c, ·⟫_ℝ) heq
  have hx1_eq : ⟪c, x₁⟫_ℝ = ⟪c, x⟫_ℝ := by
    have hsum : a * (⟪c, x⟫_ℝ - ⟪c, x₁⟫_ℝ) + b * (⟪c, x⟫_ℝ - ⟪c, x₂⟫_ℝ) = 0 := by
      linarith [show (a + b) * ⟪c, x⟫_ℝ = 1 * ⟪c, x⟫_ℝ by rw [hab]]
    have ha0 : a * (⟪c, x⟫_ℝ - ⟪c, x₁⟫_ℝ) = 0 := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h1), mul_nonneg hb.le (sub_nonneg.mpr h2)]
    linarith [(mul_eq_zero.mp ha0).resolve_left ha.ne']
  exact (hx.2 y hy).trans_eq hx1_eq.symm

private lemma convex_maximizerSet {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Convex ℝ S) (c : EuclideanSpace ℝ (Fin n)) : Convex ℝ (maximizerSet S c) := by
  rw [maximizerSet_eq_piFace]; exact convex_piFace hS c

private lemma exists_fin_linIndep_subset_finset {n : ℕ} (S₀ : Finset (EuclideanSpace ℝ (Fin n))) :
    ∃ (d : ℕ) (u : Fin d → EuclideanSpace ℝ (Fin n)), (∀ i, u i ∈ S₀) ∧ LinearIndependent ℝ u ∧
      Submodule.span ℝ (Set.range u) = Submodule.span ℝ (S₀ : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  induction S₀ using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun i ↦ i.elim0,
      Fintype.linearIndependent_iff.mpr fun _ _ i ↦ i.elim0, by simp⟩
  | @insert x S₀ _ ih =>
    obtain ⟨d, u, hu_mem, hu_lin, hu_span⟩ := ih
    by_cases hx : x ∈ Submodule.span ℝ (Set.range u)
    · refine ⟨d, u, fun i ↦ Finset.mem_insert_of_mem (hu_mem i), hu_lin, ?_⟩
      rw [Finset.coe_insert, Submodule.span_insert_eq_span (hu_span ▸ hx), hu_span]
    · refine ⟨d + 1, Fin.cons x u, fun i ↦ Fin.cases (Finset.mem_insert_self x S₀)
        (fun j ↦ Finset.mem_insert_of_mem (hu_mem j)) i, ?_, ?_⟩
      · refine LinearIndependent.finCons' x u hu_lin fun c y hy hcy ↦ ?_
        by_contra hc
        have hx_eq : x = (-c⁻¹) • y := by
          simpa [inv_smul_smul₀ hc, neg_smul, smul_neg] using
            congrArg (c⁻¹ • ·) (eq_neg_of_add_eq_zero_left hcy)
        exact hx (hx_eq ▸ Submodule.smul_mem _ _ hy)
      · rw [Fin.range_cons, Finset.coe_insert, Submodule.span_insert, Submodule.span_insert,
          hu_span]

private lemma starProjection_orthogonal_mem_ratPointsEuc_of_rat_basis {n d : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {u : Fin d → EuclideanSpace ℝ (Fin n)}
    (hu_lin : LinearIndependent ℝ u) (hu_rat : ∀ i, u i ∈ ratPointsEuc n)
    (hu_span : Submodule.span ℝ (Set.range u) = L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ratPointsEuc n) :
    Lᗮ.starProjection x ∈ ratPointsEuc n := by
  choose q hq using hu_rat; obtain ⟨x_q, rfl⟩ := hx
  let G_Q : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j ↦ ∑ k : Fin n, q i k * q j k
  let rhs_Q : Fin d → ℚ := fun i ↦ ∑ k : Fin n, q i k * x_q k
  have hG_entry : ∀ i j : Fin d, (G_Q i j : ℝ) = ⟪u i, u j⟫_ℝ := fun i j ↦ by
    rw [← hq i, ← hq j, inner_ratVec_left]; simp [G_Q, ratVec_ofLp]
  have hrhs_entry : ∀ i : Fin d, (rhs_Q i : ℝ) = ⟪u i, ratVec x_q⟫_ℝ := fun i ↦ by
    rw [← hq i, inner_ratVec_left]; simp [rhs_Q, ratVec_ofLp]
  let T_Q : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) := Matrix.toLin' G_Q
  have hT_inj : Function.Injective T_Q := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv0 : G_Q *ᵥ v = 0 := hv
    let w : EuclideanSpace ℝ (Fin n) := ∑ j : Fin d, (v j : ℝ) • u j
    have hw_norm : ⟪w, w⟫_ℝ = 0 := by
      dsimp only [w]; rw [sum_inner]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left, inner_sum]
      have hrow : ∑ j : Fin d, ⟪u i, (v j : ℝ) • u j⟫_ℝ = ((G_Q *ᵥ v) i : ℝ) := by
        simp only [real_inner_smul_right, ← hG_entry, Matrix.mulVec, dotProduct, Rat.cast_sum,
          Rat.cast_mul, mul_comm]
      simp [hrow, hv0]
    have hv_real := Fintype.linearIndependent_iff.mp hu_lin _ (inner_self_eq_zero.mp hw_norm)
    exact funext fun j ↦ Rat.cast_eq_zero.mp (hv_real j)
  obtain ⟨c_Q, hc_Q⟩ := (LinearMap.injective_iff_surjective.mp hT_inj) rhs_Q
  let p_rat : Fin n → ℚ := ∑ j : Fin d, c_Q j • q j
  have hp_eq : ratVec p_rat = ∑ j : Fin d, (c_Q j : ℝ) • u j := by
    ext k; simp [p_rat, Finset.sum_apply, ← hq]
  have hp_mem_L : ratVec p_rat ∈ L := by
    rw [← hu_span, hp_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hp_orth : ∀ w ∈ L, ⟪ratVec x_q - ratVec p_rat, w⟫_ℝ = 0 := by
    rw [← hu_span]; intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rw [inner_sub_left, real_inner_comm (u i) (ratVec x_q), ← hrhs_entry i, hp_eq,
        real_inner_comm (u i) _, inner_sum]
      have hsum : ∑ j : Fin d, ⟪u i, (c_Q j : ℝ) • u j⟫_ℝ = ((G_Q *ᵥ c_Q) i : ℝ) := by
        simp only [real_inner_smul_right, ← hG_entry, Matrix.mulVec, dotProduct, Rat.cast_sum,
          Rat.cast_mul, mul_comm]
      have hc_i : (G_Q *ᵥ c_Q) i = rhs_Q i := congrFun hc_Q i
      rw [hsum, hc_i, sub_self]
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [inner_add_right, hy₁, hy₂, add_zero]
    | smul a y _ hy => rw [real_inner_smul_right, hy, mul_zero]
  rw [L.starProjection_orthogonal_val, L.eq_starProjection_of_mem_of_inner_eq_zero hp_mem_L hp_orth,
    ← ratVec_sub]; exact ratVec_mem_ratPointsEuc _

private lemma lineality_rational_basis_of_int_hull {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_int : S ⊆ intPointsEuc n) (hSne : S.Nonempty)
    (hpoly : TauCeti.IsConvexPolyhedron (convexHull ℝ S)) :
    ∃ (U_L : Finset (EuclideanSpace ℝ (Fin n))),
      (U_L : Set (EuclideanSpace ℝ (Fin n))) ⊆ ratPointsEuc n ∧
      PointedCone.hull ℝ (U_L : Set (EuclideanSpace ℝ (Fin n))) =
        PointedCone.ofSubmodule (coneLinealitySubspace (Set.recessionCone ℝ (convexHull ℝ S))) ∧
      ∀ x ∈ ratPointsEuc n,
        (coneLinealitySubspace (Set.recessionCone ℝ (convexHull ℝ S)))ᗮ.starProjection x ∈
          ratPointsEuc n := by
  classical
  have hPne : (convexHull ℝ S).Nonempty := hSne.mono (subset_convexHull ℝ S)
  obtain ⟨m, a, b, hP_eq⟩ := isConvexPolyhedron_euc_iff.mp hpoly
  let L := coneLinealitySubspace (Set.recessionCone ℝ (convexHull ℝ S))
  have hmem_P : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ convexHull ℝ S ↔ ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ b i := fun x ↦ by rw [hP_eq]; rfl
  have hmem_L : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ L ↔ ∀ i : Fin m, ⟪a i, v⟫_ℝ = 0 := fun v ↦ by
    change v ∈ coneLinealitySubspace (Set.recessionCone ℝ (convexHull ℝ S)) ↔ _
    rw [mem_coneLinealitySubspace_iff, hP_eq, mem_recessionCone_halfspaces_euc (hP_eq ▸ hPne),
      mem_recessionCone_halfspaces_euc (hP_eq ▸ hPne)]
    refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ by simp [h i]⟩⟩
    have h2' := h2 i; rw [inner_neg_right] at h2'; linarith [h1 i]
  let faceOf : Finset (Fin m) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun J ↦ {x ∈ convexHull ℝ S | ∀ i ∈ J, ⟪a i, x⟫_ℝ = b i}
  let 𝒜 : Finset (Finset (Fin m)) := Finset.univ.filter fun J ↦ (faceOf J).Nonempty
  have h𝒜_ne : 𝒜.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [faceOf]⟩⟩
  obtain ⟨J₀, hJ₀_mem, hJ₀_max⟩ := 𝒜.exists_max_image Finset.card h𝒜_ne
  let F₀ := faceOf J₀
  obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hJ₀_mem).2
  have hF₀_eq_coset : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ F₀ ↔ x - x₀ ∈ L := fun x ↦ by
    constructor
    · intro hx; rw [hmem_L]; by_contra hnot; push Not at hnot; obtain ⟨j₀, hj₀_ne⟩ := hnot
      let w : EuclideanSpace ℝ (Fin n) := if 0 < ⟪a j₀, x - x₀⟫_ℝ then x - x₀ else -(x - x₀)
      have hw_J₀ : ∀ i ∈ J₀, ⟪a i, w⟫_ℝ = 0 := fun i hi ↦ by
        have hdiff : ⟪a i, x - x₀⟫_ℝ = 0 := by
          rw [inner_sub_right, hx.2 i hi, hx₀.2 i hi, sub_self]
        dsimp only [w]; split_ifs
        · exact hdiff
        · rw [inner_neg_right, hdiff, neg_zero]
      have hw_pos₀ : 0 < ⟪a j₀, w⟫_ℝ := by
        dsimp only [w]; split_ifs with hpos
        · exact hpos
        · rw [inner_neg_right]; linarith [lt_of_le_of_ne (le_of_not_gt hpos) hj₀_ne]
      let J_pos : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < ⟪a i, w⟫_ℝ
      have hJ_pos_ne : J_pos.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_pos₀⟩⟩
      have hslack : ∀ i ∈ J_pos, i ∉ J₀ ∧ 0 < b i - ⟪a i, x₀⟫_ℝ := fun i hi ↦ by
        have hi_pos : 0 < ⟪a i, w⟫_ℝ := (Finset.mem_filter.mp hi).2
        have hi_not : i ∉ J₀ := fun hm ↦ hi_pos.ne' (hw_J₀ i hm)
        refine ⟨hi_not, sub_pos.mpr (lt_of_le_of_ne ((hmem_P x₀).mp hx₀.1 i) fun heq ↦ ?_)⟩
        have hmem_ins : insert i J₀ ∈ 𝒜 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x₀, hx₀.1, fun j hj ↦ ?_⟩⟩
          rcases Finset.mem_insert.mp hj with rfl | hj₀
          · exact heq
          · exact hx₀.2 _ hj₀
        have hcard := hJ₀_max (insert i J₀) hmem_ins
        rw [Finset.card_insert_of_notMem hi_not] at hcard; omega
      let ratio : Fin m → ℝ := fun i ↦ (b i - ⟪a i, x₀⟫_ℝ) / ⟪a i, w⟫_ℝ
      obtain ⟨i_star, hi_star_mem, hi_star_min⟩ := J_pos.exists_min_image ratio hJ_pos_ne
      let t_star := ratio i_star
      have ht_pos : 0 < t_star :=
        div_pos (hslack i_star hi_star_mem).2 (Finset.mem_filter.mp hi_star_mem).2
      have hx_star_P : x₀ + t_star • w ∈ convexHull ℝ S := by
        rw [hmem_P]; intro i; have hx₀P : ⟪a i, x₀⟫_ℝ ≤ b i := (hmem_P x₀).mp hx₀.1 i
        rw [inner_add_right, real_inner_smul_right]
        by_cases hi_pos : 0 < ⟪a i, w⟫_ℝ
        · linarith [(le_div_iff₀ hi_pos).mp
            (hi_star_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos⟩))]
        · linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le (le_of_not_gt hi_pos)]
      have hmem_ins : insert i_star J₀ ∈ 𝒜 := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨x₀ + t_star • w, hx_star_P, fun j hj ↦ ?_⟩⟩
        rw [inner_add_right, real_inner_smul_right]
        rcases Finset.mem_insert.mp hj with hj_eq | hj₀
        · subst hj_eq; have hi_pos : 0 < ⟪a j, w⟫_ℝ := (Finset.mem_filter.mp hi_star_mem).2
          dsimp only [t_star, ratio]; rw [div_mul_cancel₀ _ hi_pos.ne']; ring
        · rw [hw_J₀ j hj₀, mul_zero, add_zero]; exact hx₀.2 j hj₀
      have hcard := hJ₀_max (insert i_star J₀) hmem_ins
      rw [Finset.card_insert_of_notMem (hslack i_star hi_star_mem).1] at hcard; omega
    · intro hsub
      have h_eq : ∀ i : Fin m, ⟪a i, x⟫_ℝ = ⟪a i, x₀⟫_ℝ := fun i ↦ by
        have h0 := (hmem_L (x - x₀)).mp hsub i; rw [inner_sub_right] at h0; linarith
      exact ⟨(hmem_P x).mpr fun i ↦ (h_eq i).le.trans ((hmem_P x₀).mp hx₀.1 i),
        fun i hi ↦ (h_eq i).trans (hx₀.2 i hi)⟩
  have hF₀_conv : Convex ℝ F₀ := by
    intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12; rw [hF₀_eq_coset] at hy₁ hy₂ ⊢
    have hlin : (c₁ • y₁ + c₂ • y₂) - x₀ = c₁ • (y₁ - x₀) + c₂ • (y₂ - x₀) := by
      calc (c₁ • y₁ + c₂ • y₂) - x₀ = (c₁ • y₁ + c₂ • y₂) - (c₁ + c₂) • x₀ := by
            rw [hc12, one_smul]
        _ = c₁ • (y₁ - x₀) + c₂ • (y₂ - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hlin]; exact L.add_mem (L.smul_mem c₁ hy₁) (L.smul_mem c₂ hy₂)
  have hF₀_ext : IsExtreme ℝ (convexHull ℝ S) F₀ := by
    refine ⟨fun _ h ↦ h.1, fun y₁ hy₁ y₂ hy₂ y hy ⟨c₁, c₂, hc₁, hc₂, hc12, heq⟩ ↦ ⟨hy₁, ?_⟩⟩
    intro i hi
    have hy₁P : ⟪a i, y₁⟫_ℝ ≤ b i := (hmem_P y₁).mp hy₁ i
    have hy₂P : ⟪a i, y₂⟫_ℝ ≤ b i := (hmem_P y₂).mp hy₂ i
    have hy_eq : c₁ * ⟪a i, y₁⟫_ℝ + c₂ * ⟪a i, y₂⟫_ℝ = b i := by
      simpa [inner_add_right, real_inner_smul_right, hy.2 i hi] using congrArg (⟪a i, ·⟫_ℝ) heq
    have hsum0 : c₁ * (b i - ⟪a i, y₁⟫_ℝ) + c₂ * (b i - ⟪a i, y₂⟫_ℝ) = 0 := by
      linarith [show (c₁ + c₂) * b i = 1 * b i by rw [hc12]]
    have hc₁0 : c₁ * (b i - ⟪a i, y₁⟫_ℝ) = 0 := by
      nlinarith [mul_nonneg hc₁.le (sub_nonneg.mpr hy₁P), mul_nonneg hc₂.le (sub_nonneg.mpr hy₂P)]
    linarith [(mul_eq_zero.mp hc₁0).resolve_left hc₁.ne']
  have hF₀_hull : F₀ = convexHull ℝ (S ∩ F₀) := extreme_convex_eq_convexHull_inter hF₀_conv hF₀_ext
  have hSF₀_ne : (S ∩ F₀).Nonempty := by
    by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty] at h_emp
    rw [h_emp, convexHull_empty] at hF₀_hull; exact Set.notMem_empty x₀ (hF₀_hull ▸ hx₀)
  obtain ⟨z₀, hz₀_S, hz₀_F₀⟩ := hSF₀_ne
  let T : Set (EuclideanSpace ℝ (Fin n)) := (fun z ↦ z - z₀) '' (S ∩ F₀)
  have hT_int : T ⊆ intPointsEuc n := by
    rintro _ ⟨z, ⟨hzS, _⟩, rfl⟩; obtain ⟨u₁, rfl⟩ := hS_int hzS; obtain ⟨u₂, rfl⟩ := hS_int hz₀_S
    exact ⟨u₁ - u₂, intVec_sub u₁ u₂⟩
  have hT_span : Submodule.span ℝ T = L := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨z, ⟨_, hzF⟩, rfl⟩
      simpa using L.sub_mem ((hF₀_eq_coset z).mp hzF) ((hF₀_eq_coset z₀).mp hz₀_F₀)
    · intro v hv
      have hzv_F₀ : z₀ + v ∈ F₀ := by
        rw [hF₀_eq_coset, show z₀ + v - x₀ = (z₀ - x₀) + v by abel]
        exact L.add_mem ((hF₀_eq_coset z₀).mp hz₀_F₀) hv
      rw [hF₀_hull] at hzv_F₀
      obtain ⟨ι, hfin, w, p, _, hw1, hp_mem, hp_sum⟩ := mem_convexHull_iff_exists_fintype.mp hzv_F₀
      have hv_eq : v = ∑ j : ι, w j • (p j - z₀) := by
        calc v = (z₀ + v) - (1 : ℝ) • z₀ := by simp
          _ = (∑ j : ι, w j • p j) - (∑ j : ι, w j) • z₀ := by rw [hp_sum, hw1]
          _ = ∑ j : ι, w j • (p j - z₀) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ (smul_sub (w j) (p j) z₀).symm
      rw [hv_eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨p j, hp_mem j, rfl⟩)
  obtain ⟨G_L, hG_L⟩ := IsNoetherian.noetherian L
  choose s_g hs_sub hs_mem using fun g : G_L ↦
    Submodule.mem_span_finite_of_mem_span (hT_span ▸ hG_L ▸ Submodule.subset_span g.2)
  let S₀ : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.biUnion s_g
  have hS₀_sub_T : (S₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ T := by
    intro x hx; obtain ⟨g, _, hxg⟩ := Finset.mem_biUnion.mp hx; exact hs_sub g hxg
  have hS₀_span : Submodule.span ℝ (S₀ : Set (EuclideanSpace ℝ (Fin n))) = L := by
    refine le_antisymm (hT_span ▸ Submodule.span_mono hS₀_sub_T) ?_
    rw [← hG_L, Submodule.span_le]; intro g hg
    exact Submodule.span_mono
      (fun y hy ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, hy⟩))
      (hs_mem ⟨g, hg⟩)
  obtain ⟨d, u, hu_S₀, hu_lin, hu_span_S₀⟩ := exists_fin_linIndep_subset_finset S₀
  have hu_span : Submodule.span ℝ (Set.range u) = L := hu_span_S₀.trans hS₀_span
  have hu_rat : ∀ i : Fin d, u i ∈ ratPointsEuc n := fun i ↦
    intPointsEuc_subset_ratPointsEuc n (hT_int (hS₀_sub_T (hu_S₀ i)))
  let U_L : Finset (EuclideanSpace ℝ (Fin n)) :=
    (Finset.univ.image u) ∪ (Finset.univ.image fun i ↦ -u i)
  refine ⟨U_L, ?_, ?_, fun x hx ↦
    starProjection_orthogonal_mem_ratPointsEuc_of_rat_basis hu_lin hu_rat hu_span hx⟩
  · intro x hx; rcases Finset.mem_union.mp hx with hpos | hneg
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpos; exact hu_rat i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hneg
      obtain ⟨q_i, hq_i⟩ := hu_rat i; exact ⟨-q_i, by rw [ratVec_neg, hq_i]⟩
  · apply le_antisymm
    · rw [Submodule.span_le]; intro x hx; change x ∈ L
      rcases Finset.mem_union.mp hx with hpos | hneg
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpos
        exact hu_span ▸ Submodule.subset_span ⟨i, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hneg
        exact L.neg_mem (hu_span ▸ Submodule.subset_span ⟨i, rfl⟩)
    · intro x hx
      have hx_u : x ∈ Submodule.span ℝ (Set.range u) := hu_span.symm ▸ (hx : x ∈ L)
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx_u
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rcases le_or_gt 0 (c i) with hci | hci
      · exact PointedCone.smul_mem _ hci (PointedCone.subset_hull
          (Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i))))
      · rw [show c i • u i = (-c i) • (-u i) by rw [neg_smul, smul_neg, neg_neg]]
        exact PointedCone.smul_mem _ (neg_nonneg.mpr hci.le) (PointedCone.subset_hull
          (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j ↦ -u j) (Finset.mem_univ i))))

private lemma exists_pos_smul_mem_ratPointsEuc_of_extreme_ray {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_int : S ⊆ intPointsEuc n)
    (hpoly : TauCeti.IsConvexPolyhedron (convexHull ℝ S))
    {V_P R_P : Finset (EuclideanSpace ℝ (Fin n))} (hVP_ne : V_P.Nonempty)
    (hP_decomp : convexHull ℝ S = convAddCone V_P R_P)
    (hC_eq_RP : Set.recessionCone ℝ (convexHull ℝ S) = PointedCone.hull ℝ (R_P : Set _))
    (hL_proj_rat : ∀ x ∈ ratPointsEuc n,
      (coneLinealitySubspace (Set.recessionCone ℝ (convexHull ℝ S)))ᗮ.starProjection x ∈
        ratPointsEuc n)
    {r : EuclideanSpace ℝ (Fin n)} (hr_ne : r ≠ 0)
    (hr_C₀ : r ∈ Set.recessionCone ℝ (convexHull ℝ S) ⊓
      PointedCone.ofSubmodule (coneLinealitySubspace (Set.recessionCone ℝ (convexHull ℝ S)))ᗮ)
    (hr_face₀ : (ℝ ∙₊ r).IsFaceOf (Set.recessionCone ℝ (convexHull ℝ S) ⊓
      PointedCone.ofSubmodule (coneLinealitySubspace (Set.recessionCone ℝ (convexHull ℝ S)))ᗮ)) :
    ∃ t : ℝ, 0 < t ∧ t • r ∈ ratPointsEuc n := by
  classical
  let C := Set.recessionCone ℝ (convexHull ℝ S)
  have hC_fg : C.FG := ⟨R_P, hC_eq_RP.symm⟩
  have hRP_mem_C : ∀ u ∈ R_P, u ∈ C := fun u hu ↦ by
    change u ∈ Set.recessionCone ℝ (convexHull ℝ S); rw [hC_eq_RP]; exact PointedCone.subset_hull hu
  let L := coneLinealitySubspace C
  let L_cone : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) := PointedCone.ofSubmodule L
  let C₀ : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) := C ⊓ PointedCone.ofSubmodule Lᗮ
  have hL_le_C : L_cone ≤ C := fun _ hv ↦ hv.1
  have hproj_mem_C₀ : ∀ v ∈ C, Lᗮ.starProjection v ∈ C₀ := fun v hv ↦ by
    have hvL : -(L.starProjection v) ∈ C := (L.neg_mem (L.starProjection_apply_mem v)).1
    have hsub : Lᗮ.starProjection v = v + -(L.starProjection v) := by
      rw [L.starProjection_orthogonal_val, sub_eq_add_neg]
    exact ⟨hsub ▸ C.add_mem hv hvL, Lᗮ.starProjection_apply_mem v⟩
  have hr_C : r ∈ C := hr_C₀.1
  have hr_Lorth : r ∈ Lᗮ := hr_C₀.2
  let F_r : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙₊ r) ⊔ L_cone
  have hFr_le_C : F_r ≤ C :=
    sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hr_C)) hL_le_C
  have hFr_face : F_r.IsFaceOf C := by
    refine .of_mem_of_add_mem_left hFr_le_C fun {x y} hx hy hxy ↦ ?_
    obtain ⟨u, hu_r, l, hl_L, hsum_xy⟩ := Submodule.mem_sup.mp hxy
    obtain ⟨s_r, hs_r, rfl⟩ := PointedCone.mem_hull_singleton.mp hu_r
    have hproj_r : Lᗮ.starProjection (s_r • r + l) = s_r • r := by
      rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr hr_Lorth,
        L.starProjection_orthogonal_val l, Submodule.starProjection_eq_self_iff.mpr hl_L,
        sub_self, add_zero]
    have hproj_sum : (1 : ℝ) • Lᗮ.starProjection x + Lᗮ.starProjection y ∈ (ℝ ∙₊ r) := by
      rw [one_smul, ← map_add, ← hsum_xy, hproj_r]
      exact PointedCone.mem_hull_singleton.mpr ⟨s_r, hs_r, rfl⟩
    refine Submodule.mem_sup.mpr ⟨Lᗮ.starProjection x,
      hr_face₀.2 (hproj_mem_C₀ x hx) (hproj_mem_C₀ y hy) zero_lt_one hproj_sum,
      L.starProjection x, L.starProjection_apply_mem x, ?_⟩
    rw [L.starProjection_orthogonal_val, sub_add_cancel]
  obtain ⟨f_dual, hf_nn, hf_zero⟩ := hFr_face.exists_nonneg_linear_zero_iff hC_fg
  let c : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦ -f_dual (EuclideanSpace.single j 1)
  have hc_eval : ∀ x : EuclideanSpace ℝ (Fin n), ⟪c, x⟫_ℝ = -f_dual x := fun x ↦ by
    have hx_sum : x = ∑ j : Fin n, x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [hx_sum, map_sum]
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; simp [c]
  have hc_C_le : ∀ v ∈ C, ⟪c, v⟫_ℝ ≤ 0 := fun v hv ↦ by
    rw [hc_eval]; exact neg_nonpos.mpr (hf_nn v hv)
  have hc_C_zero : ∀ v ∈ C, ⟪c, v⟫_ℝ = 0 ↔ v ∈ F_r := fun v hv ↦ by
    rw [hc_eval, neg_eq_zero]; exact hf_zero v hv
  have hc_RP_le : ∀ u ∈ R_P, ⟪c, u⟫_ℝ ≤ 0 := fun u hu ↦ hc_C_le u (hRP_mem_C u hu)
  let μ_c : ℝ := V_P.sup' hVP_ne (fun v ↦ ⟪c, v⟫_ℝ)
  let V_c : Finset (EuclideanSpace ℝ (Fin n)) := V_P.filter (fun v ↦ ⟪c, v⟫_ℝ = μ_c)
  let R_c : Finset (EuclideanSpace ℝ (Fin n)) := R_P.filter (fun u ↦ ⟪c, u⟫_ℝ = 0)
  have ⟨v_cmax, hv_cmax, hv_ceq⟩ := V_P.exists_mem_eq_sup' hVP_ne (fun v ↦ ⟪c, v⟫_ℝ)
  have hVc_ne : V_c.Nonempty := ⟨v_cmax, Finset.mem_filter.mpr ⟨hv_cmax, hv_ceq.symm⟩⟩
  let F_c := maximizerSet (convexHull ℝ S) c
  have hFc_decomp : F_c = convAddCone V_c R_c := by
    change maximizerSet (convexHull ℝ S) c = convAddCone V_c R_c; rw [hP_decomp]
    simpa [convAddCone, V_c, R_c, μ_c, Finset.coe_filter] using
      (conv_add_cone_of_nonpos hVP_ne hc_RP_le).2
  have hRc_le_Fr : PointedCone.hull ℝ (R_c : Set _) ≤ F_r := by
    rw [Submodule.span_le]; intro u hu; obtain ⟨hu_RP, hu_zero⟩ := Finset.mem_filter.mp hu
    exact (hc_C_zero u (hRP_mem_C u hu_RP)).mp hu_zero
  have hFr_le_recFc : F_r ≤ Set.recessionCone ℝ F_c := by
    intro v hv; rw [Set.mem_recessionCone]; intro x ⟨hxP, hxmax⟩ s hs
    have hvC : v ∈ C := hFr_le_C hv
    refine ⟨Set.mem_recessionCone.mp hvC x hxP s hs, fun y hy ↦ ?_⟩
    rw [inner_add_right, real_inner_smul_right, (hc_C_zero v hvC).mpr hv, mul_zero, add_zero]
    exact hxmax y hy
  let M : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := L ⊔ (ℝ ∙ r)
  have hFr_sub_M : ∀ v ∈ F_r, v ∈ M := fun v hv ↦ by
    obtain ⟨u, hu_r, l, hl_L, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨s_r, _, rfl⟩ := PointedCone.mem_hull_singleton.mp hu_r
    exact M.add_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨s_r, rfl⟩))
      (Submodule.mem_sup_left hl_L)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Mᗮ
  let U_proj : Finset (EuclideanSpace ℝ (Fin n)) := V_c.image W.starProjection
  obtain ⟨w, hw_mem, hw_max⟩ := U_proj.exists_max_image (fun u ↦ ‖u‖) (hVc_ne.image _)
  obtain ⟨v_w, hv_w_Vc, hv_w_proj⟩ := Finset.mem_image.mp hw_mem
  have hw_W : w ∈ W := hv_w_proj ▸ W.starProjection_apply_mem v_w
  have hw_inner_eq_proj : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪w, x⟫_ℝ = ⟪w, W.starProjection x⟫_ℝ := fun x ↦ by
    have h0 := W.sub_starProjection_mem_orthogonal x w hw_W; rw [inner_sub_right] at h0; linarith
  have hU_le_w : ∀ u ∈ U_proj, ⟪w, u⟫_ℝ ≤ ⟪w, w⟫_ℝ ∧ (⟪w, u⟫_ℝ = ⟪w, w⟫_ℝ → u = w) := fun u hu ↦ by
    have hsq_le : ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg u) (hw_max u hu) 2
    have hsub_sq : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪w, u⟫_ℝ + ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hww : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    refine ⟨by nlinarith [sq_nonneg ‖u - w‖], fun heq ↦ ?_⟩
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u - w‖])))
  have hproj_mem_U : ∀ y ∈ convexHull ℝ (V_c : Set _),
      W.starProjection y ∈ convexHull ℝ (U_proj : Set _) := fun y hy ↦ by
    have hy_img : W.starProjection.toLinearMap y ∈
        W.starProjection.toLinearMap '' convexHull ℝ (V_c : Set _) := ⟨y, hy, rfl⟩
    rw [W.starProjection.toLinearMap.image_convexHull] at hy_img
    simpa [U_proj, Finset.coe_image] using hy_img
  have hFc_le_w : ∀ x ∈ F_c, ⟪w, x⟫_ℝ ≤ ⟪w, w⟫_ℝ := fun x hx ↦ by
    obtain ⟨y, hy, d, hd, rfl⟩ := Set.mem_add.mp (hFc_decomp ▸ hx)
    have hwd : ⟪w, d⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_W d (hFr_sub_M d (hRc_le_Fr hd))
    rw [inner_add_right, hwd, add_zero, hw_inner_eq_proj y]
    exact inner_le_of_mem_convexHull (fun u hu ↦ (hU_le_w u hu).1) (hproj_mem_U y hy)
  let E := maximizerSet F_c w
  have hv_w_Fc : v_w ∈ F_c := hFc_decomp ▸
    Set.mem_add.mpr ⟨v_w, subset_convexHull ℝ _ hv_w_Vc, 0, Submodule.zero_mem _, add_zero _⟩
  have hv_w_E : v_w ∈ E :=
    ⟨hv_w_Fc, fun y hy ↦ by rw [hw_inner_eq_proj v_w, hv_w_proj]; exact hFc_le_w y hy⟩
  have hE_proj_eq_w : ∀ x ∈ E, W.starProjection x = w := fun x hx ↦ by
    have hx_eq : ⟪w, x⟫_ℝ = ⟪w, w⟫_ℝ := le_antisymm (hFc_le_w x hx.1)
      (by have h := hx.2 v_w hv_w_Fc; rwa [hw_inner_eq_proj v_w, hv_w_proj] at h)
    obtain ⟨y, hy, d, hd, rfl⟩ := Set.mem_add.mp (hFc_decomp ▸ hx.1)
    have hd_M : d ∈ M := hFr_sub_M d (hRc_le_Fr hd)
    have hproj_d : W.starProjection d = 0 := by
      rw [Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.mpr hd_M, sub_self]
    have hwy_eq : ⟪w, W.starProjection y⟫_ℝ = ⟪w, w⟫_ℝ := by
      have hwd : ⟪w, d⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_W d hd_M
      rw [← hw_inner_eq_proj y, ← add_zero ⟪w, y⟫_ℝ, ← hwd, ← inner_add_right, hx_eq]
    have hfilt := mem_convexHull_filter_of_inner_eq (fun u hu ↦ (hU_le_w u hu).1)
      (hproj_mem_U y hy) hwy_eq
    have hsub_w : {u ∈ (U_proj : Set _) | ⟪w, u⟫_ℝ = ⟪w, w⟫_ℝ} ⊆ {w} := by
      rintro u ⟨hu, heq⟩; exact Set.mem_singleton_iff.mpr ((hU_le_w u hu).2 heq)
    have hmem_w : W.starProjection y ∈ ({w} : Set _) := by
      have h1 := convexHull_mono hsub_w hfilt; rwa [convexHull_singleton] at h1
    rw [map_add, hproj_d, add_zero, Set.mem_singleton_iff.mp hmem_w]
  have hE_hull : E = convexHull ℝ (S ∩ E) := extreme_convex_eq_convexHull_inter
    (convex_maximizerSet (convex_maximizerSet hpoly.convex c) w)
    ((isExtreme_maximizerSet _ c).trans (isExtreme_maximizerSet F_c w))
  have hSE_ne : (S ∩ E).Nonempty := by
    by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty] at h_emp
    rw [h_emp, convexHull_empty] at hE_hull; exact Set.notMem_empty v_w (hE_hull ▸ hv_w_E)
  obtain ⟨z₁, hz₁_S, hz₁_E⟩ := hSE_ne
  have hz₁_add_r : z₁ + r ∈ E := by
    have hr_Fr : r ∈ F_r := Submodule.mem_sup_left (PointedCone.subset_hull (Set.mem_singleton r))
    have hz₁r_Fc : z₁ + r ∈ F_c := by
      simpa using Set.mem_recessionCone.mp (hFr_le_recFc hr_Fr) z₁ hz₁_E.1 1 zero_le_one
    have hr_M : r ∈ M :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨1, one_smul ℝ r⟩)
    have hwr : ⟪w, r⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_W r hr_M
    exact ⟨hz₁r_Fc, fun y hy ↦ by rw [inner_add_right, hwr, add_zero]; exact hz₁_E.2 y hy⟩
  have hex_z₂ : ∃ z₂ ∈ S ∩ E, ⟪r, z₁⟫_ℝ < ⟪r, z₂⟫_ℝ := by
    by_contra hle_all; push Not at hle_all
    have hle_zr := inner_le_of_mem_convexHull hle_all (hE_hull ▸ hz₁_add_r)
    rw [inner_add_right, real_inner_self_eq_norm_sq] at hle_zr
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hr_ne)]
  obtain ⟨z₂, ⟨hz₂_S, hz₂_E⟩, hz_lt⟩ := hex_z₂
  have hsub_M : z₂ - z₁ ∈ M := by
    have hproj0 : W.starProjection (z₂ - z₁) = 0 := by
      rw [map_sub, hE_proj_eq_w z₂ hz₂_E, hE_proj_eq_w z₁ hz₁_E, sub_self]
    have h := W.sub_starProjection_mem_orthogonal (z₂ - z₁); rw [hproj0, sub_zero] at h
    simpa only [W, Submodule.orthogonal_orthogonal] using h
  obtain ⟨l, hl_L, u_r, hu_r, hdecomp⟩ := Submodule.mem_sup.mp hsub_M
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu_r
  have hrl_zero : ⟪r, l⟫_ℝ = 0 := by rw [real_inner_comm]; exact hr_Lorth l hl_L
  have ht_pos : 0 < t := by
    have hinner_pos : 0 < ⟪r, z₂ - z₁⟫_ℝ := by rw [inner_sub_right]; linarith
    rw [← hdecomp, inner_add_right, hrl_zero, zero_add, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hinner_pos
    exact pos_of_mul_pos_left hinner_pos (sq_nonneg ‖r‖)
  have htr_eq_proj : t • r = Lᗮ.starProjection (z₂ - z₁) := by
    rw [← hdecomp, map_add, map_smul, L.starProjection_orthogonal_val l,
      Submodule.starProjection_eq_self_iff.mpr hl_L, sub_self, zero_add,
      Submodule.starProjection_eq_self_iff.mpr hr_Lorth]
  obtain ⟨u₂, rfl⟩ := hS_int hz₂_S; obtain ⟨u₁, rfl⟩ := hS_int hz₁_S
  exact ⟨t, ht_pos, htr_eq_proj ▸ hL_proj_rat _
    (intPointsEuc_subset_ratPointsEuc n ⟨u₂ - u₁, intVec_sub u₂ u₁⟩)⟩

private lemma hull_image_pos_smul_euc {n : ℕ} {α : Type*} (S : Finset α)
    (f : α → EuclideanSpace ℝ (Fin n)) (c : α → ℝ) (hc : ∀ a ∈ S, 0 < c a) :
    PointedCone.hull ℝ ((fun a ↦ c a • f a) '' (S : Set α)) =
      PointedCone.hull ℝ (f '' (S : Set α)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨a, ha, rfl⟩
    exact PointedCone.smul_mem _ (hc a ha).le (PointedCone.subset_hull ⟨a, ha, rfl⟩)
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨a, ha, rfl⟩
    have hm := PointedCone.smul_mem
      (PointedCone.hull ℝ ((fun b ↦ c b • f b) '' (S : Set α)))
      (inv_nonneg.mpr (hc a ha).le) (PointedCone.subset_hull ⟨a, ha, rfl⟩)
    simpa [inv_smul_smul₀ (hc a ha).ne'] using hm

private lemma isRationalPolyhedralCone_recessionCone_of_int_hull {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_int : S ⊆ intPointsEuc n) (hSne : S.Nonempty)
    (hpoly : TauCeti.IsConvexPolyhedron (convexHull ℝ S)) :
    IsRationalPolyhedralCone (Set.recessionCone ℝ (convexHull ℝ S)) := by
  classical
  have hPne : (convexHull ℝ S).Nonempty := hSne.mono (subset_convexHull ℝ S)
  obtain ⟨V_P, R_P, hVP_ne, hP_decomp, hC_eq_RP⟩ :=
    exists_finset_conv_add_cone_of_isConvexPolyhedron_euc hpoly hPne
  let C := Set.recessionCone ℝ (convexHull ℝ S)
  have hC_fg : C.FG := ⟨R_P, hC_eq_RP.symm⟩
  let L := coneLinealitySubspace C
  obtain ⟨U_L, hUL_rat, hUL_hull, hL_proj_rat⟩ :=
    lineality_rational_basis_of_int_hull hS_int hSne hpoly
  let L_cone : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) := PointedCone.ofSubmodule L
  let C₀ : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) := C ⊓ PointedCone.ofSubmodule Lᗮ
  have hL_le_C : L_cone ≤ C := fun _ hv ↦ hv.1
  have hproj_mem_C₀ : ∀ v ∈ C, Lᗮ.starProjection v ∈ C₀ := fun v hv ↦ by
    have hvL : -(L.starProjection v) ∈ C := (L.neg_mem (L.starProjection_apply_mem v)).1
    have hsub : Lᗮ.starProjection v = v + -(L.starProjection v) := by
      rw [L.starProjection_orthogonal_val, sub_eq_add_neg]
    exact ⟨hsub ▸ C.add_mem hv hvL, Lᗮ.starProjection_apply_mem v⟩
  have hC_decomp : C = C₀ ⊔ L_cone := by
    apply le_antisymm
    · intro v hv; rw [Submodule.mem_sup]
      refine ⟨Lᗮ.starProjection v, hproj_mem_C₀ v hv, L.starProjection v,
        L.starProjection_apply_mem v, ?_⟩
      rw [L.starProjection_orthogonal_val, sub_add_cancel]
    · exact sup_le inf_le_left hL_le_C
  have hC₀_eq_map : C₀ = C.map (Lᗮ.starProjection.toLinearMap) := by
    ext v; rw [PointedCone.mem_map]
    exact ⟨fun hv ↦ ⟨v, hv.1, Submodule.starProjection_eq_self_iff.mpr hv.2⟩,
      fun ⟨u, hu, h⟩ ↦ h ▸ hproj_mem_C₀ u hu⟩
  have hC₀_fg : C₀.FG :=
    hC₀_eq_map ▸ hC_fg.map (Lᗮ.starProjection.toLinearMap.restrictScalars (Nonneg ℝ))
  have hC₀_salient : (C₀ : ConvexCone ℝ (EuclideanSpace ℝ (Fin n))).Salient :=
    fun v hv hv_ne hnv ↦ hv_ne (inner_self_eq_zero.mp (hv.2 v ⟨hv.1, hnv.1⟩))
  obtain ⟨R_ext, hR_ext_hull, hR_ext_face⟩ :=
    PointedCone.FG.exists_finset_hull_eq_isFaceOf hC₀_fg hC₀_salient
  have hex_pos_rat : ∀ r : R_ext, ∃ t : ℝ, 0 < t ∧ t • r.1 ∈ ratPointsEuc n := fun r ↦ by
    have hr_C₀ : r.1 ∈ C₀ := by rw [← hR_ext_hull]; exact PointedCone.subset_hull r.2
    exact exists_pos_smul_mem_ratPointsEuc_of_extreme_ray hS_int hpoly hVP_ne hP_decomp hC_eq_RP
      hL_proj_rat (hR_ext_face r.1 r.2).1 hr_C₀ (hR_ext_face r.1 r.2).2
  choose t_scale ht_pos ht_rat using hex_pos_rat
  let R_scaled : Finset (EuclideanSpace ℝ (Fin n)) :=
    R_ext.attach.image fun r ↦ t_scale r • r.1
  have hR_scaled_hull : PointedCone.hull ℝ (R_scaled : Set _) = C₀ := by
    have himg₁ : (R_scaled : Set (EuclideanSpace ℝ (Fin n))) =
        (fun r : R_ext ↦ t_scale r • r.1) '' ((Finset.univ : Finset R_ext) : Set R_ext) := by
      rw [Finset.coe_image, Finset.coe_attach, Set.image_univ]; ext x; simp
    have himg₂ : (Subtype.val '' ((Finset.univ : Finset R_ext) : Set R_ext)) =
        (R_ext : Set (EuclideanSpace ℝ (Fin n))) := by ext x; simp
    rw [himg₁, hull_image_pos_smul_euc Finset.univ Subtype.val t_scale (fun r _ ↦ ht_pos r),
      himg₂, hR_ext_hull]
  refine ⟨R_scaled ∪ U_L, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hs | hu
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs; exact ht_rat r
    · exact hUL_rat hu
  · change PointedCone.hull ℝ ((R_scaled ∪ U_L : Finset _) : Set _) = C
    apply le_antisymm
    · rw [Submodule.span_le]; intro x hx; rw [hC_decomp]
      rcases Finset.mem_union.mp hx with hs | hu
      · exact Submodule.mem_sup_left (hR_scaled_hull ▸ PointedCone.subset_hull hs)
      · have hxL : x ∈ PointedCone.hull ℝ (U_L : Set _) := PointedCone.subset_hull hu
        rw [hUL_hull] at hxL; exact Submodule.mem_sup_right hxL
    · rw [hC_decomp]
      have h1 : C₀ ≤ PointedCone.hull ℝ ((R_scaled ∪ U_L : Finset _) : Set _) := by
        rw [← hR_scaled_hull]
        exact Submodule.span_mono fun _ hx ↦
          Finset.mem_coe.mpr (Finset.mem_union_left U_L (Finset.mem_coe.mp hx))
      have h2 : L_cone ≤ PointedCone.hull ℝ ((R_scaled ∪ U_L : Finset _) : Set _) := by
        have hsub : PointedCone.hull ℝ (U_L : Set (EuclideanSpace ℝ (Fin n))) ≤
            PointedCone.hull ℝ
              ((R_scaled ∪ U_L : Finset (EuclideanSpace ℝ (Fin n))) :
                Set (EuclideanSpace ℝ (Fin n))) :=
          Submodule.span_mono fun _ hx ↦
            Finset.mem_coe.mpr (Finset.mem_union_right R_scaled (Finset.mem_coe.mp hx))
        rwa [hUL_hull] at hsub
      exact sup_le h1 h2

/-- **Dey–Morán rational recession cone necessity**: if `K` is a closed convex set in
`EuclideanSpace ℝ (Fin n)` containing an integer lattice point in its interior and
`integerHullEuc K` is a convex polyhedron, then `Set.recessionCone ℝ K` is a rational polyhedral
cone. -/
theorem isRationalPolyhedralCone_recessionCone_of_isConvexPolyhedron_integerHull {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (hint : (interior K ∩ intPointsEuc n).Nonempty)
    (hpoly : TauCeti.IsConvexPolyhedron (integerHullEuc K)) :
    IsRationalPolyhedralCone (Set.recessionCone ℝ K) := by
  rw [← recessionCone_integerHullEuc_eq hclosed hconv hint hpoly, integerHullEuc_def]
  refine isRationalPolyhedralCone_recessionCone_of_int_hull Set.inter_subset_right ?_ hpoly
  obtain ⟨z, hz1, hz2⟩ := hint; exact ⟨z, interior_subset hz1, hz2⟩

end Papers.arxiv_2106_00295
