module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryaman Gupta, Simon Rubinstein-Salzedo,
   "Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$", arXiv:2102.03953,
   https://arxiv.org/abs/2102.03953. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2102_03953.Basic
public import Papers.arxiv_2102_03953.TriangleLocus

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.UniformSpace.Compact

/-!
# Canonical Sphere Complement, Continuous `SO(n)` Frame Lifting, and Loop Homotopies

Formalization of Sections 2 and 3 of Aryaman Gupta and Simon Rubinstein-Salzedo,
*Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$* (`arXiv:2102.03953v1`, `CC0 1.0`).

This module establishes:
- the canonical `(n - 2)`-sphere `canonicalSphere`, its complement `canonicalSphereCompl`, and the
  continuous compression map `compressToPunctured` into `ℝ² \ {(1, 0)}`,
- a continuous `SO(n)` frame-lifting construction via pairs of Householder reflections
  `twoReflectionMat` on compact intervals `[a, b]` and on `(0, 1)`,
- the scaled isometries `scaledIsometry` sending `triSphere` onto `canonicalSphere` together with
  the exact cylindrical compression formula `compressMap_scaledIsometry_eq`,
- the transformed loop `transformedLoop`, Lemma 2.1 (`homotopic_transformedLoop`), and Lemma 3.2
  (`exists_transformedLoop_nullhomotopic`).

## Main declarations

* `Papers.arxiv_2102_03953.canonicalSphere`, `Papers.arxiv_2102_03953.canonicalSphereCompl`,
  `Papers.arxiv_2102_03953.compressToPunctured`.
* `Papers.arxiv_2102_03953.twoReflectionMat`,
  `Papers.arxiv_2102_03953.exists_mem_SO_toEuclideanLin_eq_lastBasisVec`,
  `Papers.arxiv_2102_03953.exists_continuousOn_SO_lift_Icc`,
  `Papers.arxiv_2102_03953.exists_continuousOn_SO_lift_Ioo`.
* `Papers.arxiv_2102_03953.scaledIsometry`, `Papers.arxiv_2102_03953.basepointInCompl`,
  `Papers.arxiv_2102_03953.scaledIsometry_image_triSphere`,
  `Papers.arxiv_2102_03953.compressMap_scaledIsometry_eq`,
  `Papers.arxiv_2102_03953.compressMap_scaledIsometry_eq_segment_iff`.
* `Papers.arxiv_2102_03953.transformedLoop`,
  `Papers.arxiv_2102_03953.homotopic_transformedLoop`,
  `Papers.arxiv_2102_03953.exists_transformedLoop_nullhomotopic`.

## Source correspondence

* Section 2.1 (``, `main.tex` lines 158–194): `canonicalSphere`, `canonicalSphereCompl`,
  `twoReflectionMat`, `exists_continuousOn_SO_lift_Ioo`, `scaledIsometry`,
  `scaledIsometry_image_triSphere`, `transformedLoop`.
* Section 2.2, Lemma 2.1 (``, `main.tex` lines 196–206): `homotopic_transformedLoop`.
* Section 3, Lemma 3.2 (``, `main.tex` lines 208–246):
  `transformedLoop_nullhomotopic_of_isMaxOn`, `exists_transformedLoop_nullhomotopic`.

## Formalization Notes

None.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace Matrix unitInterval

namespace Papers.arxiv_2102_03953

/-! ### Canonical `(n - 2)`-sphere `S^{n-2}_can` and its complement `X` -/

section CanonicalSphere

/-- Canonical unit `(n - 2)`-sphere `S^{n-2}_can = {x ∈ ℝ^n | x_n = 0, ‖x‖ = 1}`. -/
def canonicalSphere {n : ℕ} (hn : 2 ≤ n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lastCoord hn x = 0 ∧ ‖x‖ = 1}

/-- Definitional unfolding of `canonicalSphere`. -/
theorem canonicalSphere_def {n : ℕ} (hn : 2 ≤ n) :
    canonicalSphere hn = {x | lastCoord hn x = 0 ∧ ‖x‖ = 1} := by rfl

@[simp, grind =]
theorem mem_canonicalSphere_iff {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ canonicalSphere hn ↔ lastCoord hn x = 0 ∧ ‖x‖ = 1 := by rfl

/-- Complement `X = ℝ^n \ S^{n-2}_can` of the canonical `(n - 2)`-sphere. -/
def canonicalSphereCompl {n : ℕ} (hn : 2 ≤ n) : Set (EuclideanSpace ℝ (Fin n)) :=
  (canonicalSphere hn)ᶜ

/-- Definitional unfolding of `canonicalSphereCompl`. -/
theorem canonicalSphereCompl_def {n : ℕ} (hn : 2 ≤ n) :
    canonicalSphereCompl hn = (canonicalSphere hn)ᶜ := by rfl

@[simp, grind =]
theorem mem_canonicalSphereCompl_iff {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ canonicalSphereCompl hn ↔ ¬ (lastCoord hn x = 0 ∧ ‖x‖ = 1) := by rfl

/-- `compressMap hn x` avoids `(1, 0)` iff `x` lies in `canonicalSphereCompl hn`. -/
theorem compressMap_mem_puncturedPlaneAt_one_zero_iff {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    compressMap hn x ∈ puncturedPlaneAt !₂[1, 0] ↔ x ∈ canonicalSphereCompl hn := by
  rw [mem_puncturedPlaneAt_iff, mem_canonicalSphereCompl_iff, ne_eq, compressMap_eq_one_zero_iff]

/-- Restriction of `compressMap` to a continuous map `X = ℝ^n \ S^{n-2}_can → ℝ² \ {(1, 0)}`. -/
noncomputable def compressToPunctured {n : ℕ} (hn : 2 ≤ n) :
    C(canonicalSphereCompl hn, puncturedPlaneAt !₂[1, 0]) where
  toFun x := ⟨compressMap hn x.1, (compressMap_mem_puncturedPlaneAt_one_zero_iff hn x.1).mpr x.2⟩
  continuous_toFun := ((continuous_compressMap hn).comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_compressToPunctured_apply {n : ℕ} (hn : 2 ≤ n) (x : canonicalSphereCompl hn) :
    (compressToPunctured hn x : EuclideanSpace ℝ (Fin 2)) = compressMap hn x.1 := by rfl

end CanonicalSphere

/-! ### Householder two-reflection rotations and continuous `SO(n)` lifting -/

section FrameLift

private lemma householder_mem_orthogonalGroup {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.householder v ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hT : (Matrix.householder v)ᵀ = Matrix.householder v := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.conjTranspose_householder v
  rw [hT, Matrix.householder_mul_self]

private lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma continuous_matrix_mul {n : ℕ} :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
    ∑ k : Fin n, p.1 i k * p.2 k j
  fun_prop

private lemma continuous_toEuclideanLin_prod {n : ℕ} :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      p.1.toEuclideanLin p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  change Continuous fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
    ∑ j : Fin n, p.1 i j * p.2.ofLp j
  fun_prop

/-- Product of two Householder reflections `H(v + w) * H(v)`, which lies in `SO(n)` whenever
`v ≠ 0` and `v + w ≠ 0`, and sends any unit vector `v` to any unit vector `w`. -/
noncomputable def twoReflectionMat {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.householder (v + w) * Matrix.householder v

/-- Definitional unfolding of `twoReflectionMat`. -/
theorem twoReflectionMat_def {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    twoReflectionMat v w = Matrix.householder (v + w) * Matrix.householder v := by rfl

/-- Whenever `v ≠ 0` and `v + w ≠ 0`, `twoReflectionMat v w` belongs to `SO(n)`. -/
theorem twoReflectionMat_mem_specialOrthogonalGroup {n : ℕ} {v w : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) (hvw : v + w ≠ 0) :
    twoReflectionMat v w ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨Submonoid.mul_mem _ (householder_mem_orthogonalGroup (v + w))
    (householder_mem_orthogonalGroup v), ?_⟩
  rw [twoReflectionMat, Matrix.det_mul, Matrix.det_householder_of_ne_zero hvw,
    Matrix.det_householder_of_ne_zero hv]; norm_num

/-- On unit vectors `v, w`, `twoReflectionMat v w` maps `v` to `w`. -/
theorem twoReflectionMat_toEuclideanLin_apply {n : ℕ} {v w : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (twoReflectionMat v w).toEuclideanLin v = w := by
  rw [twoReflectionMat, toEuclideanLin_mul_apply, Matrix.householder_toEuclideanLin_self]
  have horth : ⟪v + w, v - w⟫_ℝ = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm w v, hv, hw]; ring
  have hdecomp : -v = (-(1 / 2 : ℝ)) • (v + w) + (-(1 / 2 : ℝ)) • (v - w) := by
    ext i; simp; ring
  rw [hdecomp, map_add, map_smul, map_smul, Matrix.householder_toEuclideanLin_self,
    Matrix.householder_toEuclideanLin_of_inner_eq_zero horth]
  ext i; simp; ring

/-- At equal arguments `v = w`, `twoReflectionMat v v` equals the identity matrix. -/
@[simp]
theorem twoReflectionMat_self {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    twoReflectionMat v v = 1 := by
  rw [twoReflectionMat, show v + v = (2 : ℝ) • v by rw [two_smul],
    Matrix.householder_smul (by norm_num : (2 : ℝ) ≠ 0), Matrix.householder_mul_self]

/-- The Householder reflection matrix depends continuously on nonzero vectors. -/
theorem continuousOn_householder_ne_zero {n : ℕ} :
    ContinuousOn (fun v : EuclideanSpace ℝ (Fin n) ↦ Matrix.householder v) {v | v ≠ 0} := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun v ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j - (2 / ‖v‖ ^ 2) * (v.ofLp i * v.ofLp j)
  have hg : ContinuousOn g {v | v ≠ 0} := continuousOn_const.sub
    ((continuousOn_const.div (continuous_norm.pow 2).continuousOn fun v hv ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)).mul
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))).continuousOn)
  refine hg.congr fun v hv ↦ ?_
  have hv' : v ≠ 0 := hv
  change Matrix.householder v i j = g v
  simp [g, Matrix.householder_apply, hv']

/-- `twoReflectionMat` is continuous on the locus `{(v, w) | v ≠ 0 ∧ v + w ≠ 0}`. -/
theorem continuousOn_twoReflectionMat {n : ℕ} :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      twoReflectionMat p.1 p.2) {p | p.1 ≠ 0 ∧ p.1 + p.2 ≠ 0} := by
  have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Matrix.householder (p.1 + p.2)) {p | p.1 ≠ 0 ∧ p.1 + p.2 ≠ 0} :=
    continuousOn_householder_ne_zero.comp (continuous_fst.add continuous_snd).continuousOn
      fun _ hp ↦ hp.2
  have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Matrix.householder p.1) {p | p.1 ≠ 0 ∧ p.1 + p.2 ≠ 0} :=
    continuousOn_householder_ne_zero.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  exact continuous_matrix_mul.comp_continuousOn (h1.prodMk h2)

/-- Matrices in `SO(n)` preserve the Euclidean inner product. -/
theorem inner_toEuclideanLin_of_mem_SO {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪A.toEuclideanLin x, A.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hAtA : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA.1
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := fun u v ↦ by
    rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  rw [hinner, hinner]
  change (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ y.ofLp) = x.ofLp ⬝ᵥ y.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hAtA,
    Matrix.one_mulVec]

/-- Matrices in `SO(n)` preserve the Euclidean norm. -/
theorem norm_toEuclideanLin_of_mem_SO {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_of_mem_SO hA]
  nlinarith [norm_nonneg (A.toEuclideanLin x), norm_nonneg x]

/-- Every matrix in `SO(n)` acts bijectively on `ℝ^n` (with inverse given by its transpose). -/
theorem toEuclideanLin_bijective_of_mem_SO {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Function.Bijective A.toEuclideanLin := by
  refine Function.bijective_iff_has_inverse.mpr ⟨Aᵀ.toEuclideanLin, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← toEuclideanLin_mul_apply, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA.1]
    ext i; simp [Matrix.toEuclideanLin]
  · rw [← toEuclideanLin_mul_apply, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hA.1]
    ext i; simp [Matrix.toEuclideanLin]

/-- Matrices in `SO(n)` preserve unoriented angles between vectors. -/
theorem angle_toEuclideanLin_of_mem_SO {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    InnerProductGeometry.angle (A.toEuclideanLin x) (A.toEuclideanLin y) =
      InnerProductGeometry.angle x y := by
  simp only [InnerProductGeometry.angle, inner_toEuclideanLin_of_mem_SO hA,
    norm_toEuclideanLin_of_mem_SO hA]

/-- For `2 ≤ n`, every unit vector `u ∈ ℝ^n` can be rotated to `lastBasisVec hn` by a matrix
in `SO(n)`. -/
theorem exists_mem_SO_toEuclideanLin_eq_lastBasisVec {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ∃ A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, A.toEuclideanLin u = lastBasisVec hn := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu
  by_cases hsum : u + lastBasisVec hn ≠ 0
  · exact ⟨twoReflectionMat u (lastBasisVec hn),
      twoReflectionMat_mem_specialOrthogonalGroup hu0 hsum,
      twoReflectionMat_toEuclideanLin_apply hu (norm_lastBasisVec hn)⟩
  · push Not at hsum
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he0 : e0 ≠ 0 := fun h ↦ by
      have : ‖e0‖ = 1 := by simp [e0]
      rw [h, norm_zero] at this; norm_num at this
    have hen : lastBasisVec hn ≠ 0 := fun h ↦ by
      have := norm_lastBasisVec hn; rw [h, norm_zero] at this; norm_num at this
    refine ⟨Matrix.householder e0 * Matrix.householder (lastBasisVec hn), ?_, ?_⟩
    · rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨Submonoid.mul_mem _ (householder_mem_orthogonalGroup e0)
        (householder_mem_orthogonalGroup (lastBasisVec hn)), ?_⟩
      rw [Matrix.det_mul, Matrix.det_householder_of_ne_zero he0,
        Matrix.det_householder_of_ne_zero hen]; norm_num
    · have horth : ⟪e0, lastBasisVec hn⟫_ℝ = 0 := by
        rw [inner_lastBasisVec_right, lastCoord_def]
        have hne : lastCoordIdx hn ≠ ⟨0, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; rw [lastCoordIdx_def] at this; simp at this; omega
        simp [e0, hne]
      rw [toEuclideanLin_mul_apply, eq_neg_of_add_eq_zero_left hsum, map_neg,
        Matrix.householder_toEuclideanLin_self, neg_neg,
        Matrix.householder_toEuclideanLin_of_inner_eq_zero horth]

private lemma glue_SO_lift_Icc {n : ℕ} (hn : 2 ≤ n) {a m c : ℝ} (ham : a ≤ m) (hmc : m ≤ c)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {R₁ R₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h1_cont : ContinuousOn R₁ (Set.Icc a m)) (h2_cont : ContinuousOn R₂ (Set.Icc m c))
    (hglue : R₂ m = R₁ m)
    (h1_SO : ∀ t ∈ Set.Icc a m, R₁ t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (h2_SO : ∀ t ∈ Set.Icc m c, R₂ t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (h1_vec : ∀ t ∈ Set.Icc a m, (R₁ t).toEuclideanLin (u t) = lastBasisVec hn)
    (h2_vec : ∀ t ∈ Set.Icc m c, (R₂ t).toEuclideanLin (u t) = lastBasisVec hn) :
    let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ if t ≤ m then R₁ t else R₂ t
    ContinuousOn R (Set.Icc a c) ∧ (∀ t ≤ m, R t = R₁ t) ∧
      (∀ t ∈ Set.Icc a c, R t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      (∀ t ∈ Set.Icc a c, (R t).toEuclideanLin (u t) = lastBasisVec hn) := by
  intro R
  have hleft : ContinuousOn R (Set.Icc a m) := h1_cont.congr fun t ht ↦ by simp [R, ht.2]
  have hright : ContinuousOn R (Set.Icc m c) := h2_cont.congr fun t ht ↦ by
    by_cases hle : t ≤ m
    · have htm : t = m := le_antisymm hle ht.1; simp [R, htm, hglue]
    · simp [R, hle]
  have hunion : Set.Icc a c = Set.Icc a m ∪ Set.Icc m c := (Set.Icc_union_Icc_eq_Icc ham hmc).symm
  refine ⟨hunion ▸ hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc,
    fun t ht ↦ by simp [R, ht], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases hle : t ≤ m
    · simp only [R, hle, ↓reduceIte]; exact h1_SO t ⟨ht.1, hle⟩
    · simp only [R, hle, ↓reduceIte]; exact h2_SO t ⟨le_of_not_ge hle, ht.2⟩
  · by_cases hle : t ≤ m
    · simp only [R, hle, ↓reduceIte]; exact h1_vec t ⟨ht.1, hle⟩
    · simp only [R, hle, ↓reduceIte]; exact h2_vec t ⟨le_of_not_ge hle, ht.2⟩

/-- Continuous `SO(n)` lifting of a unit-vector path on a compact interval `[a, b]` starting from
a prescribed rotation `R₀ ∈ SO(n)` at `a`. -/
theorem exists_continuousOn_SO_lift_Icc {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_norm : ∀ t ∈ Set.Icc a b, ‖u t‖ = 1) {R₀ : Matrix (Fin n) (Fin n) ℝ}
    (hR₀_SO : R₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hR₀_vec : R₀.toEuclideanLin (u a) = lastBasisVec hn) :
    ∃ R : ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContinuousOn R (Set.Icc a b) ∧ R a = R₀ ∧
      (∀ t ∈ Set.Icc a b, R t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      (∀ t ∈ Set.Icc a b, (R t).toEuclideanLin (u t) = lastBasisVec hn) := by
  obtain ⟨δ, hδ, hδ_prop⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hu_cont)
      1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  let M : ℕ := N + 1
  have hMpos : (0 : ℝ) < M := by positivity
  have hstep : (b - a) / M < δ := by
    rw [div_lt_iff₀ hMpos]
    have h1 : (b - a) / δ < M := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N)
    exact ((div_lt_iff₀ hδ).mp h1).trans_eq (mul_comm _ _)
  let pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / M)
  have hpt0 : pt 0 = a := by simp [pt]
  have hptM : pt M = b := by simp only [pt, mul_div_cancel₀ _ hMpos.ne']; ring
  have hpt_mono : Monotone pt := fun i j hij ↦ by
    dsimp [pt]
    have hnn : 0 ≤ (b - a) / M := div_nonneg (sub_nonneg.mpr hab) hMpos.le
    have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hnn; linarith
  have hpt_mem : ∀ k ≤ M, pt k ∈ Set.Icc a b := fun k hk ↦
    ⟨hpt0 ▸ hpt_mono (Nat.zero_le k), hptM ▸ hpt_mono hk⟩
  have hclaim : ∀ k ≤ M, ∃ R : ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContinuousOn R (Set.Icc a (pt k)) ∧ R a = R₀ ∧
      (∀ t ∈ Set.Icc a (pt k), R t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      (∀ t ∈ Set.Icc a (pt k), (R t).toEuclideanLin (u t) = lastBasisVec hn) := by
    intro k hk; induction k with
    | zero =>
      refine ⟨fun _ ↦ R₀, continuousOn_const, rfl, fun _ _ ↦ hR₀_SO, fun t ht ↦ ?_⟩
      rw [le_antisymm (hpt0 ▸ ht.2) ht.1, hR₀_vec]
    | succ k ih =>
      obtain ⟨R, hR_cont, hRa, hR_SO, hR_vec⟩ := ih (Nat.le_of_succ_le hk)
      have hptk_ab : pt k ∈ Set.Icc a b := hpt_mem k (Nat.le_of_succ_le hk)
      have hptk_mem : pt k ∈ Set.Icc a (pt k) := ⟨hptk_ab.1, le_rfl⟩
      have hsub : Set.Icc (pt k) (pt (k + 1)) ⊆ Set.Icc a b := fun t ht ↦
        ⟨hptk_ab.1.trans ht.1, ht.2.trans (hpt_mem (k + 1) hk).2⟩
      have hpair : ∀ t ∈ Set.Icc (pt k) (pt (k + 1)), u t ≠ 0 ∧ u t + u (pt k) ≠ 0 := by
        intro t ht
        have hnt : ‖u t‖ = 1 := hu_norm t (hsub ht)
        refine ⟨fun h0 ↦ by rw [h0, norm_zero] at hnt; norm_num at hnt, fun hsum ↦ ?_⟩
        have hdt : dist t (pt k) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have : pt (k + 1) - pt k = (b - a) / M := by dsimp [pt]; push_cast; ring
          linarith [ht.2]
        have hdu := hδ_prop t (hsub ht) (pt k) hptk_ab hdt
        rw [dist_eq_norm, eq_neg_of_add_eq_zero_right hsum, sub_neg_eq_add,
          show u t + u t = (2 : ℝ) • u t by rw [two_smul], norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hnt] at hdu
        linarith
      let R₂ : ℝ → Matrix (Fin n) (Fin n) ℝ :=
        fun t ↦ R (pt k) * twoReflectionMat (u t) (u (pt k))
      have h2_cont : ContinuousOn R₂ (Set.Icc (pt k) (pt (k + 1))) :=
        continuous_matrix_mul.comp_continuousOn
          (continuousOn_const.prodMk (continuousOn_twoReflectionMat.comp
            ((hu_cont.mono hsub).prodMk continuousOn_const) hpair))
      have hgl := glue_SO_lift_Icc hn hptk_ab.1 (hpt_mono (Nat.le_succ k)) hR_cont h2_cont
        (by simp [R₂]) hR_SO
        (fun t ht ↦ Submonoid.mul_mem _ (hR_SO (pt k) hptk_mem)
          (twoReflectionMat_mem_specialOrthogonalGroup (hpair t ht).1 (hpair t ht).2))
        hR_vec (fun t ht ↦ by
          rw [toEuclideanLin_mul_apply,
            twoReflectionMat_toEuclideanLin_apply (hu_norm t (hsub ht)) (hu_norm (pt k) hptk_ab),
            hR_vec (pt k) hptk_mem])
      exact ⟨_, hgl.1, (hgl.2.1 a hptk_ab.1).trans hRa, hgl.2.2.1, hgl.2.2.2⟩
  simpa [hptM] using hclaim M le_rfl

private lemma exists_continuousOn_SO_lift_Ico {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (hab : a < b)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu_cont : ContinuousOn u (Set.Ico a b))
    (hu_norm : ∀ t ∈ Set.Ico a b, ‖u t‖ = 1) {R₀ : Matrix (Fin n) (Fin n) ℝ}
    (hR₀_SO : R₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hR₀_vec : R₀.toEuclideanLin (u a) = lastBasisVec hn) :
    ∃ R : ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContinuousOn R (Set.Ico a b) ∧ R a = R₀ ∧
      (∀ t ∈ Set.Ico a b, R t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      (∀ t ∈ Set.Ico a b, (R t).toEuclideanLin (u t) = lastBasisVec hn) := by
  classical
  let p : ℕ → ℝ := fun m ↦ b - (b - a) / (2 : ℝ) ^ m
  have hp0 : p 0 = a := by simp [p]
  have hp_lt_b : ∀ m, p m < b := fun m ↦ sub_lt_self b (div_pos (sub_pos.mpr hab) (by positivity))
  have hp_mono : Monotone p := fun i j hij ↦
    sub_le_sub_left (div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hij)) b
  have hp_ge_a : ∀ m, a ≤ p m := fun m ↦ hp0 ▸ hp_mono (Nat.zero_le m)
  let Piece (m : ℕ) :=
    { f : ℝ → Matrix (Fin n) (Fin n) ℝ //
      ContinuousOn f (Set.Icc a (p m)) ∧ f a = R₀ ∧
      (∀ t ∈ Set.Icc a (p m), f t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      (∀ t ∈ Set.Icc a (p m), (f t).toEuclideanLin (u t) = lastBasisVec hn) }
  have hstep : ∀ (m : ℕ) (fm : Piece m),
      ∃ fm1 : Piece (m + 1), ∀ t ≤ p m, fm1.1 t = fm.1 t := by
    intro m ⟨f, hf_cont, hfa, hf_SO, hf_vec⟩
    have hsub : Set.Icc (p m) (p (m + 1)) ⊆ Set.Ico a b := fun t ht ↦
      ⟨(hp_ge_a m).trans ht.1, ht.2.trans_lt (hp_lt_b (m + 1))⟩
    obtain ⟨g, hg_cont, hg0, hg_SO, hg_vec⟩ := exists_continuousOn_SO_lift_Icc hn
      (hp_mono (Nat.le_succ m)) (hu_cont.mono hsub) (fun t ht ↦ hu_norm t (hsub ht))
      (hf_SO (p m) ⟨hp_ge_a m, le_rfl⟩) (hf_vec (p m) ⟨hp_ge_a m, le_rfl⟩)
    have hgl := glue_SO_lift_Icc hn (hp_ge_a m) (hp_mono (Nat.le_succ m)) hf_cont hg_cont hg0
      hf_SO hg_SO hf_vec hg_vec
    exact ⟨⟨_, hgl.1, (hgl.2.1 a (hp_ge_a m)).trans hfa, hgl.2.2.1, hgl.2.2.2⟩, hgl.2.1⟩
  let F0 : Piece 0 := ⟨fun _ ↦ R₀, continuousOn_const, rfl, fun _ _ ↦ hR₀_SO,
    fun t ht ↦ by rw [le_antisymm (hp0 ▸ ht.2) ht.1, hR₀_vec]⟩
  let F : ∀ m, Piece m := Nat.rec F0 fun m fm ↦ Classical.choose (hstep m fm)
  have hF_coh : ∀ {m k : ℕ} {t : ℝ}, m ≤ k → t ≤ p m → (F k).1 t = (F m).1 t := by
    intro m k t hmk ht
    induction hmk with
    | refl => rfl
    | @step k hmk ih =>
      rw [Classical.choose_spec (hstep k (F k)) t (ht.trans (hp_mono hmk)), ih]
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ if h : ∃ m : ℕ, t ≤ p m then (F (Classical.choose h)).1 t else R₀
  have hR_eq : ∀ (m : ℕ) {t : ℝ}, t ≤ p m → R t = (F m).1 t := by
    intro m t ht
    have hex : ∃ k : ℕ, t ≤ p k := ⟨m, ht⟩
    change (if h : ∃ k : ℕ, t ≤ p k then (F (Classical.choose h)).1 t else R₀) = (F m).1 t
    rw [dite_eq_left hex]
    rcases le_total m (Classical.choose hex) with hmk | hkm
    · exact hF_coh hmk ht
    · exact (hF_coh hkm (Classical.choose_spec hex)).symm
  have hex_lt : ∀ t ∈ Set.Ico a b, ∃ m : ℕ, t < p m := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hab))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨m, ?_⟩
    rw [one_div, inv_pow, lt_div_iff₀ (sub_pos.mpr hab), ← div_eq_inv_mul] at hm
    dsimp [p]; linarith
  refine ⟨R, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hex_lt t ht
    have hcm : ContinuousWithinAt R (Set.Icc a (p m)) t :=
      ((F m).2.1.congr fun s hs ↦ hR_eq m hs.2) t ⟨ht.1, hm.le⟩
    exact hcm.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio (p m), isOpen_Iio, hm, fun _ hs ↦ ⟨hs.2.1, hs.1.le⟩⟩)
  · rw [hR_eq 0 (by rw [hp0])]; exact (F 0).2.2.1
  · obtain ⟨m, hm⟩ := hex_lt t ht; rw [hR_eq m hm.le]; exact (F m).2.2.2.1 t ⟨ht.1, hm.le⟩
  · obtain ⟨m, hm⟩ := hex_lt t ht; rw [hR_eq m hm.le]; exact (F m).2.2.2.2 t ⟨ht.1, hm.le⟩

/-- Continuous `SO(n)` lifting of a unit-vector path on the open interval `(0, 1)`. -/
theorem exists_continuousOn_SO_lift_Ioo {n : ℕ} (hn : 2 ≤ n)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu_cont : ContinuousOn u (Set.Ioo 0 1))
    (hu_norm : ∀ t ∈ Set.Ioo 0 1, ‖u t‖ = 1) :
    ∃ R : ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContinuousOn R (Set.Ioo 0 1) ∧
      (∀ t ∈ Set.Ioo 0 1, R t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      (∀ t ∈ Set.Ioo 0 1, (R t).toEuclideanLin (u t) = lastBasisVec hn) := by
  obtain ⟨R₀, hR₀_SO, hR₀_vec⟩ :=
    exists_mem_SO_toEuclideanLin_eq_lastBasisVec hn (hu_norm (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hsub_pos : Set.Ico (1 / 2 : ℝ) 1 ⊆ Set.Ioo 0 1 := fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨Rpos, hRpos_cont, hRpos0, hRpos_SO, hRpos_vec⟩ := exists_continuousOn_SO_lift_Ico hn
    (by norm_num : (1 / 2 : ℝ) < 1) (hu_cont.mono hsub_pos)
    (fun t ht ↦ hu_norm t (hsub_pos ht)) hR₀_SO hR₀_vec
  have hrev_cont : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
  have hrev_maps : Set.MapsTo (fun t : ℝ ↦ 1 - t) (Set.Ico (1 / 2) 1) (Set.Ioo 0 1) :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hhalf_eq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  obtain ⟨Rneg, hRneg_cont, hRneg0, hRneg_SO, hRneg_vec⟩ := exists_continuousOn_SO_lift_Ico hn
    (by norm_num : (1 / 2 : ℝ) < 1) (u := fun t ↦ u (1 - t))
    (hu_cont.comp hrev_cont.continuousOn hrev_maps)
    (fun t ht ↦ hu_norm (1 - t) (hrev_maps ht)) hR₀_SO (by rw [hhalf_eq]; exact hR₀_vec)
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ if 1 / 2 ≤ t then Rpos t else Rneg (1 - t)
  have hR_Ioc : ContinuousOn R (Set.Ioc 0 (1 / 2)) :=
    (hRneg_cont.comp hrev_cont.continuousOn
      fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr fun t ht ↦ by
        by_cases hle : 1 / 2 ≤ t
        · have hteq : t = 1 / 2 := le_antisymm ht.2 hle
          simp only [R, hteq, le_rfl, ↓reduceIte, Function.comp_apply, hhalf_eq, hRpos0, hRneg0]
        · simp only [R, hle, ↓reduceIte, Function.comp_apply]
  have hR_Ico : ContinuousOn R (Set.Ico (1 / 2) 1) :=
    hRpos_cont.congr fun t ht ↦ by simp only [R, ht.1, ↓reduceIte]
  refine ⟨R, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · exact (hR_Ioc t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 hlt) fun _ hs ↦ ⟨hs.1, hs.2.le⟩))
    · have hboth : ContinuousOn R (Set.Icc (1 / 4) (3 / 4)) := by
        rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
        exact (hR_Ioc.mono (t := Set.Icc (1 / 4) (1 / 2)) fun _ hs ↦
          ⟨by linarith [hs.1], hs.2⟩).union_of_isClosed
          (hR_Ico.mono (t := Set.Icc (1 / 2) (3 / 4)) fun _ hs ↦ ⟨hs.1, by linarith [hs.2]⟩)
          isClosed_Icc isClosed_Icc
      exact (hboth (1 / 2) ⟨by norm_num, by norm_num⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)))
    · exact (hR_Ico t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hgt ht.2) fun _ hs ↦ ⟨hs.1.le, hs.2⟩))
  · by_cases hle : 1 / 2 ≤ t
    · simp only [R, hle, ↓reduceIte]; exact hRpos_SO t ⟨hle, ht.2⟩
    · simp only [R, hle, ↓reduceIte]; exact hRneg_SO (1 - t) ⟨by linarith, by linarith [ht.1]⟩
  · by_cases hle : 1 / 2 ≤ t
    · simp only [R, hle, ↓reduceIte]; exact hRpos_vec t ⟨hle, ht.2⟩
    · simp only [R, hle, ↓reduceIte]
      simpa using hRneg_vec (1 - t) ⟨by linarith, by linarith [ht.1]⟩

end FrameLift

/-! ### Scaled isometries `I_t` and cylindrical compression formula -/

section ScaledIsometry

/-- Scaled isometry `I(x) = ρ⁻¹ A (x - o')` translating `triCenter o p r θ` to the origin,
rotating by `A ∈ SO(n)`, and scaling by `(triRadius o p r θ)⁻¹`. -/
noncomputable def scaledIsometry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (triRadius o p r θ)⁻¹ • A.toEuclideanLin (x - triCenter o p r θ)

/-- Definitional unfolding of `scaledIsometry`. -/
theorem scaledIsometry_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (o p : EuclideanSpace ℝ (Fin n)) (r θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    scaledIsometry A o p r θ x =
      (triRadius o p r θ)⁻¹ • A.toEuclideanLin (x - triCenter o p r θ) := by rfl

/-- Canonical image of the basepoint `o` under `scaledIsometry`, lying in `canonicalSphereCompl`. -/
noncomputable def basepointInCompl {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) : canonicalSphereCompl hn :=
  ⟨(-(Real.cos θ / Real.sin θ)) • lastBasisVec hn, by
    rw [mem_canonicalSphereCompl_iff]
    rintro ⟨hlast, hnorm⟩
    rw [← inner_lastBasisVec_right, real_inner_smul_left, inner_lastBasisVec_right,
      lastCoord_lastBasisVec, mul_one] at hlast
    rw [norm_smul, norm_lastBasisVec, mul_one, hlast, norm_zero] at hnorm
    norm_num at hnorm⟩

@[simp, grind =]
theorem coe_basepointInCompl {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    (basepointInCompl hn θ : EuclideanSpace ℝ (Fin n)) =
      (-(Real.cos θ / Real.sin θ)) • lastBasisVec hn := by rfl

/-- Image of the basepoint `o` under `scaledIsometry` is `-(cos θ / sin θ) • e_n`, independent
of `p` and `r`. -/
theorem scaledIsometry_basepoint {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    {o p : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} (hp : p ≠ o) (hr : 0 < r) (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi)
    (hAu : A.toEuclideanLin (‖p - o‖⁻¹ • (p - o)) = lastBasisVec hn) :
    scaledIsometry A o p r θ o = (-(Real.cos θ / Real.sin θ)) • lastBasisVec hn := by
  have hp_pos : 0 < ‖p - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hsub : o - triCenter o p r θ =
      (-(r * Real.cos θ * ‖p - o‖)) • (‖p - o‖⁻¹ • (p - o)) := by
    rw [triCenter_def, smul_smul,
      show -(r * Real.cos θ * ‖p - o‖) * ‖p - o‖⁻¹ = -(r * Real.cos θ) by field_simp [hp_pos.ne'],
      neg_smul]; abel
  rw [scaledIsometry, hsub, map_smul, hAu, smul_smul, triRadius_def]
  congr 1; field_simp [hr.ne', hsin_pos.ne', hp_pos.ne']

/-- `lastCoord hn (scaledIsometry A o p r θ x) = 0` iff `x ∈ triHyperplane o p r θ`. -/
theorem lastCoord_scaledIsometry_eq_zero_iff {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {o p : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} (hp : p ≠ o)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖p - o‖⁻¹ • (p - o)) = lastBasisVec hn)
    (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord hn (scaledIsometry A o p r θ x) = 0 ↔ x ∈ triHyperplane o p r θ := by
  have hp_pos : 0 < ‖p - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hrad_pos : 0 < triRadius o p r θ := triRadius_pos hp hr hθ0 hθpi
  rw [← inner_lastBasisVec_right, scaledIsometry, real_inner_smul_left, ← hAu,
    inner_toEuclideanLin_of_mem_SO hA, real_inner_smul_right, ← mul_assoc, mem_triHyperplane_iff]
  have hcoeff : (triRadius o p r θ)⁻¹ * ‖p - o‖⁻¹ ≠ 0 := by positivity
  simp [hcoeff]

/-- Exact norm formula `‖scaledIsometry A o p r θ x‖ = ‖x - triCenter o p r θ‖ / triRadius`. -/
theorem norm_scaledIsometry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {o p : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} (hp : p ≠ o) (hr : 0 < r) (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖scaledIsometry A o p r θ x‖ = ‖x - triCenter o p r θ‖ / triRadius o p r θ := by
  rw [scaledIsometry, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (triRadius_pos hp hr hθ0 hθpi).le),
    norm_toEuclideanLin_of_mem_SO hA, div_eq_inv_mul]

/-- `scaledIsometry` maps a point `x` into `canonicalSphere hn` iff `x ∈ triSphere o p r θ`. -/
theorem scaledIsometry_mem_canonicalSphere_iff {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {o p : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} (hp : p ≠ o)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖p - o‖⁻¹ • (p - o)) = lastBasisVec hn)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledIsometry A o p r θ x ∈ canonicalSphere hn ↔ x ∈ triSphere o p r θ := by
  rw [mem_canonicalSphere_iff, lastCoord_scaledIsometry_eq_zero_iff hn hp hr hθ0 hθpi hA hAu,
    norm_scaledIsometry hp hr hθ0 hθpi hA,
    div_eq_one_iff_eq (triRadius_pos hp hr hθ0 hθpi).ne',
    mem_triSphere_iff_hyperplane_norm hp hr hθ0 hθpi]

/-- `scaledIsometry` maps `triSphere o p r θ` surjectively onto `canonicalSphere hn`. -/
theorem scaledIsometry_image_triSphere {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    {o p : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} (hp : p ≠ o) (hr : 0 < r) (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖p - o‖⁻¹ • (p - o)) = lastBasisVec hn) :
    scaledIsometry A o p r θ '' triSphere o p r θ = canonicalSphere hn := by
  have hrad_pos : 0 < triRadius o p r θ := triRadius_pos hp hr hθ0 hθpi
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (scaledIsometry_mem_canonicalSphere_iff hn hp hr hθ0 hθpi
    hA hAu x).mpr hx, fun hy ↦ ?_⟩
  let x := triCenter o p r θ + triRadius o p r θ • Aᵀ.toEuclideanLin y
  have hIx : scaledIsometry A o p r θ x = y := by
    rw [scaledIsometry, show x - triCenter o p r θ = triRadius o p r θ • Aᵀ.toEuclideanLin y by
      dsimp [x]; abel, map_smul, ← toEuclideanLin_mul_apply,
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hA.1, smul_smul,
      inv_mul_cancel₀ hrad_pos.ne', one_smul]
    ext i; simp [Matrix.toEuclideanLin]
  exact ⟨x, (scaledIsometry_mem_canonicalSphere_iff hn hp hr hθ0 hθpi hA hAu x).mp (hIx ▸ hy), hIx⟩

/-- `scaledIsometry` maps `x` into `canonicalSphereCompl hn` iff `x ∉ triSphere o p r θ`. -/
theorem scaledIsometry_mem_canonicalSphereCompl_iff {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {o p : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} (hp : p ≠ o)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖p - o‖⁻¹ • (p - o)) = lastBasisVec hn)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledIsometry A o p r θ x ∈ canonicalSphereCompl hn ↔ x ∉ triSphere o p r θ :=
  not_congr (scaledIsometry_mem_canonicalSphere_iff hn hp hr hθ0 hθpi hA hAu x)

/-- Exact cylindrical compression formula for `scaledIsometry A o p r θ x` in terms of `‖x - o‖`
and the vertex angle `∠ p o x`, valid for all `x ∈ ℝ^n` (including `x = o`). -/
theorem compressMap_scaledIsometry_eq {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    {o p : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} (hp : p ≠ o) (hr : 0 < r) (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖p - o‖⁻¹ • (p - o)) = lastBasisVec hn)
    (x : EuclideanSpace ℝ (Fin n)) :
    compressMap hn (scaledIsometry A o p r θ x) =
      !₂[(‖x - o‖ / triRadius o p r θ) * Real.sin (∠ p o x),
         (‖x - o‖ / triRadius o p r θ) * Real.cos (∠ p o x) - Real.cos θ / Real.sin θ] := by
  have hp_pos : 0 < ‖p - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hrad_pos : 0 < triRadius o p r θ := triRadius_pos hp hr hθ0 hθpi
  set z : EuclideanSpace ℝ (Fin n) := (triRadius o p r θ)⁻¹ • A.toEuclideanLin (x - o)
  set c : ℝ := Real.cos θ / Real.sin θ
  have hy : scaledIsometry A o p r θ x = z - c • lastBasisVec hn := by
    have hdiff : x - triCenter o p r θ = (x - o) + (o - triCenter o p r θ) := by abel
    rw [scaledIsometry, hdiff, map_add, smul_add,
      show (triRadius o p r θ)⁻¹ • A.toEuclideanLin (o - triCenter o p r θ) =
        scaledIsometry A o p r θ o from rfl,
      scaledIsometry_basepoint hn hp hr hθ0 hθpi hAu, neg_smul]
    exact (sub_eq_add_neg z (c • lastBasisVec hn)).symm
  have hz_norm : ‖z‖ = ‖x - o‖ / triRadius o p r θ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrad_pos.le),
      norm_toEuclideanLin_of_mem_SO hA, div_eq_inv_mul]
  have hz_last : lastCoord hn z = (‖x - o‖ / triRadius o p r θ) * Real.cos (∠ p o x) := by
    rw [← inner_lastBasisVec_right, real_inner_smul_left, ← hAu,
      inner_toEuclideanLin_of_mem_SO hA, real_inner_smul_right, real_inner_comm]
    have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (p - o) (x - o)
    have hang : InnerProductGeometry.angle (p - o) (x - o) = ∠ p o x := by
      simp [EuclideanGeometry.angle, vsub_eq_sub]
    rw [hang] at hcos; rw [← hcos]; field_simp [hp_pos.ne']
  have hy_last : lastCoord hn (scaledIsometry A o p r θ x) = lastCoord hn z - c := by
    rw [hy, ← inner_lastBasisVec_right, inner_sub_left, inner_lastBasisVec_right,
      real_inner_smul_left, inner_lastBasisVec_right, lastCoord_lastBasisVec, mul_one]
  have hhoriz : ‖scaledIsometry A o p r θ x‖ ^ 2 -
      (lastCoord hn (scaledIsometry A o p r θ x)) ^ 2 =
      ((‖x - o‖ / triRadius o p r θ) * Real.sin (∠ p o x)) ^ 2 := by
    rw [hy_last, hy, norm_sub_sq_real, hz_norm, norm_smul, Real.norm_eq_abs, norm_lastBasisVec,
      mul_one, sq_abs, real_inner_smul_right, inner_lastBasisVec_right, hz_last]
    nlinarith [Real.sin_sq_add_cos_sq (∠ p o x), sq_nonneg (‖x - o‖ / triRadius o p r θ)]
  have hnonneg : 0 ≤ (‖x - o‖ / triRadius o p r θ) * Real.sin (∠ p o x) :=
    mul_nonneg (div_nonneg (norm_nonneg _) hrad_pos.le)
      (Real.sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
        (EuclideanGeometry.angle_le_pi _ _ _))
  ext i; fin_cases i
  · change compressMap hn (scaledIsometry A o p r θ x) 0 = _
    rw [compressMap_apply_zero, hhoriz, Real.sqrt_sq hnonneg]; rfl
  · change compressMap hn (scaledIsometry A o p r θ x) 1 = _
    rw [compressMap_apply_one, hy_last, hz_last]; rfl

/-- `scaledIsometry` sends `x` into the interior of `S^{n-2}_can` inside `{x_n = 0}` iff
`x ∈ triInterior o p r θ`. -/
theorem scaledIsometry_mem_triInterior_iff {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {o p : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} (hp : p ≠ o)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖p - o‖⁻¹ • (p - o)) = lastBasisVec hn)
    (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord hn (scaledIsometry A o p r θ x) = 0 ∧ ‖scaledIsometry A o p r θ x‖ < 1 ↔
      x ∈ triInterior o p r θ := by
  rw [lastCoord_scaledIsometry_eq_zero_iff hn hp hr hθ0 hθpi hA hAu,
    norm_scaledIsometry hp hr hθ0 hθpi hA, div_lt_one (triRadius_pos hp hr hθ0 hθpi),
    mem_triInterior_iff]

/-- Cylindrical-compression characterization of `triInterior o p r θ`: the compressed image lies on
the open segment `[0, 1) × {0}` iff `x ∈ triInterior o p r θ`. -/
theorem compressMap_scaledIsometry_eq_segment_iff {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {o p : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} (hp : p ≠ o)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖p - o‖⁻¹ • (p - o)) = lastBasisVec hn)
    (x : EuclideanSpace ℝ (Fin n)) :
    compressMap hn (scaledIsometry A o p r θ x) 1 = 0 ∧
        compressMap hn (scaledIsometry A o p r θ x) 0 < 1 ↔
      x ∈ triInterior o p r θ := by
  rw [← scaledIsometry_mem_triInterior_iff hn hp hr hθ0 hθpi hA hAu x,
    compressMap_apply_one, compressMap_apply_zero]
  exact ⟨fun ⟨h1, h0⟩ ↦ ⟨h1, by rwa [h1, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_sq (norm_nonneg _)] at h0⟩,
    fun ⟨h1, h0⟩ ↦ ⟨h1, by rwa [h1, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_sq (norm_nonneg _)]⟩⟩

end ScaledIsometry

/-! ### Transformed loop `γ'_t`, Lemma 2.1 (``), and Lemma 3.2 (``) -/

section LoopHomotopy

private lemma continuous_scaledIsometry_family {n : ℕ} {α : Type*} [TopologicalSpace α]
    {o : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    {fA : α → Matrix (Fin n) (Fin n) ℝ} {fp fx : α → EuclideanSpace ℝ (Fin n)}
    (hfA : Continuous fA) (hfp : Continuous fp) (hfx : Continuous fx) (hne : ∀ a, fp a ≠ o) :
    Continuous (fun a ↦ scaledIsometry (fA a) o (fp a) r θ (fx a)) := by
  simp_rw [scaledIsometry_def, triRadius_def, triCenter_def]
  have hrad : Continuous (fun a ↦ (r * Real.sin θ * ‖fp a - o‖)⁻¹) :=
    (continuous_const.mul (hfp.sub continuous_const).norm).inv₀ fun a ↦ by
      have := (triRadius_pos (hne a) hr hθ0 hθpi).ne'; rwa [triRadius_def] at this
  have hctr : Continuous (fun a ↦ o + (r * Real.cos θ) • (fp a - o)) :=
    continuous_const.add ((hfp.sub continuous_const).const_smul (r * Real.cos θ))
  have hlin : Continuous (fun a ↦ (fA a).toEuclideanLin (fx a - (o + (r * Real.cos θ) •
      (fp a - o)))) :=
    continuous_toEuclideanLin_prod.comp (hfA.prodMk (hfx.sub hctr))
  exact hrad.smul hlin

/-- If `γ` is injective on `[0, 1)`, then `γ t ≠ γ 0` for every `t ∈ (0, 1)`. -/
theorem jordanParam_ne_basepoint {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hinj : Set.InjOn γ (Set.Ico 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    γ t ≠ γ 0 :=
  fun h ↦ ht.1.ne' (hinj ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_lt_one⟩ h)

/-- The transformed loop `γ'_t = I_t ∘ γ` in `X = ℝ^n \ S^{n-2}_can`, based at
`basepointInCompl hn θ = -(cos θ / sin θ) • e_n`. -/
noncomputable def transformedLoop {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} {t r θ : ℝ} (ht_ne : γ t ≠ γ 0) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t - γ 0‖⁻¹ • (γ t - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t) r θ) :
    Path (basepointInCompl hn θ) (basepointInCompl hn θ) where
  toFun s :=
    ⟨scaledIsometry A (γ 0) (γ t) r θ (γ s),
      (scaledIsometry_mem_canonicalSphereCompl_iff hn ht_ne hr hθ0 hθpi hA hAu (γ s)).mpr
        (havoid s s.2)⟩
  continuous_toFun :=
    (continuous_scaledIsometry_family hr hθ0 hθpi continuous_const continuous_const
      (hcont.comp_continuous continuous_subtype_val fun s ↦ s.2) fun _ ↦ ht_ne).subtype_mk _
  source' := Subtype.ext (scaledIsometry_basepoint hn ht_ne hr hθ0 hθpi hAu)
  target' := Subtype.ext (by
    change scaledIsometry A (γ 0) (γ t) r θ (γ 1) = _
    rw [← hclosed]; exact scaledIsometry_basepoint hn ht_ne hr hθ0 hθpi hAu)

@[simp, grind =]
theorem coe_transformedLoop_apply {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} {t r θ : ℝ} (ht_ne : γ t ≠ γ 0) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t - γ 0‖⁻¹ • (γ t - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t) r θ) (s : I) :
    (transformedLoop hn hcont hclosed ht_ne hr hθ0 hθpi hA hAu havoid s :
      EuclideanSpace ℝ (Fin n)) = scaledIsometry A (γ 0) (γ t) r θ (γ s) := by rfl

/-- If `γ` avoids `S_t` for every `t ∈ (0, 1)`, then for any `t, t' ∈ (0, 1)` the transformed loops
`γ'_t` and `γ'_{t'}` are path-homotopic in `X = ℝ^n \ S^{n-2}_can`. -/
theorem homotopic_transformedLoop {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hγ_ne : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ≠ γ 0) {r θ : ℝ} (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) {R : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hR_cont : ContinuousOn R (Set.Ioo 0 1))
    (hR_SO : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hR_vec : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (R t).toEuclideanLin (‖γ t - γ 0‖⁻¹ • (γ t - γ 0)) = lastBasisVec hn)
    (havoid : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      γ s ∉ triSphere (γ 0) (γ t) r θ)
    {t t' : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht' : t' ∈ Set.Ioo (0 : ℝ) 1) :
    (transformedLoop hn hcont hclosed (hγ_ne t ht) hr hθ0 hθpi (hR_SO t ht) (hR_vec t ht)
        (havoid t ht)).Homotopic
      (transformedLoop hn hcont hclosed (hγ_ne t' ht') hr hθ0 hθpi (hR_SO t' ht') (hR_vec t' ht')
        (havoid t' ht')) := by
  let φ : I → ℝ := fun τ ↦ (1 - (τ : ℝ)) * t + (τ : ℝ) * t'
  have hφ_mem : ∀ τ : I, φ τ ∈ Set.Ioo (0 : ℝ) 1 := fun τ ↦ by
    have h0 := τ.2.1; have h1 := τ.2.2
    refine ⟨?_, ?_⟩
    · by_cases hτ : (τ : ℝ) = 0
      · simp [φ, hτ, ht.1]
      · have : 0 < (τ : ℝ) := lt_of_le_of_ne h0 (Ne.symm hτ); nlinarith [ht.1, ht'.1]
    · by_cases hτ : (τ : ℝ) = 0
      · simp [φ, hτ, ht.2]
      · have : 0 < (τ : ℝ) := lt_of_le_of_ne h0 (Ne.symm hτ); nlinarith [ht.2, ht'.2]
  have hφ_cont : Continuous φ :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  refine ⟨{
    toFun := fun p ↦
      ⟨scaledIsometry (R (φ p.1)) (γ 0) (γ (φ p.1)) r θ (γ p.2),
        (scaledIsometry_mem_canonicalSphereCompl_iff hn (hγ_ne (φ p.1) (hφ_mem p.1)) hr hθ0 hθpi
          (hR_SO (φ p.1) (hφ_mem p.1)) (hR_vec (φ p.1) (hφ_mem p.1)) (γ p.2)).mpr
          (havoid (φ p.1) (hφ_mem p.1) p.2 p.2.2)⟩
    continuous_toFun :=
      (continuous_scaledIsometry_family hr hθ0 hθpi
        (hR_cont.comp_continuous (hφ_cont.comp continuous_fst) fun p ↦ hφ_mem p.1)
        (hcont.comp_continuous (hφ_cont.comp continuous_fst) fun p ↦
          ⟨(hφ_mem p.1).1.le, (hφ_mem p.1).2.le⟩)
        (hcont.comp_continuous (continuous_subtype_val.comp continuous_snd) fun p ↦ p.2.2)
        fun p ↦ hγ_ne (φ p.1) (hφ_mem p.1)).subtype_mk _
    map_zero_left := fun _ ↦ Subtype.ext (by simp [φ])
    map_one_left := fun _ ↦ Subtype.ext (by simp [φ])
    prop' := fun τ s hs ↦ by
      rcases hs with rfl | rfl
      · refine Subtype.ext ?_
        change scaledIsometry (R (φ τ)) (γ 0) (γ (φ τ)) r θ (γ 0) =
          scaledIsometry (R t) (γ 0) (γ t) r θ (γ 0)
        rw [scaledIsometry_basepoint hn (hγ_ne (φ τ) (hφ_mem τ)) hr hθ0 hθpi
            (hR_vec (φ τ) (hφ_mem τ)),
          scaledIsometry_basepoint hn (hγ_ne t ht) hr hθ0 hθpi (hR_vec t ht)]
      · refine Subtype.ext ?_
        change scaledIsometry (R (φ τ)) (γ 0) (γ (φ τ)) r θ (γ 1) =
          scaledIsometry (R t) (γ 0) (γ t) r θ (γ 1)
        rw [← hclosed, scaledIsometry_basepoint hn (hγ_ne (φ τ) (hφ_mem τ)) hr hθ0 hθpi
            (hR_vec (φ τ) (hφ_mem τ)),
          scaledIsometry_basepoint hn (hγ_ne t ht) hr hθ0 hθpi (hR_vec t ht)]
  }⟩

/-- Straight-line contraction of `γ'_{t₁}` when `t₁` maximizes `‖γ t - γ 0‖` on `[0, 1]` and
`1 ≤ r`. -/
theorem transformedLoop_nullhomotopic_of_isMaxOn {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) {A : Matrix (Fin n) (Fin n) ℝ} {t₁ r θ : ℝ} (ht₁_ne : γ t₁ ≠ γ 0)
    (hr1 : 1 ≤ r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₁ - γ 0‖⁻¹ • (γ t₁ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₁) r θ)
    (hmax : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s - γ 0‖ ≤ ‖γ t₁ - γ 0‖) :
    (transformedLoop hn hcont hclosed ht₁_ne (lt_of_lt_of_le zero_lt_one hr1) hθ0 hθpi hA hAu
        havoid).Homotopic
      (Path.refl (basepointInCompl hn θ)) := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hmax_pos : 0 < ‖γ t₁ - γ 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht₁_ne)
  let L : I × I → EuclideanSpace ℝ (Fin n) := fun p ↦ (1 - (p.1 : ℝ)) • (γ p.2 - γ 0) + γ 0
  have hL_avoid : ∀ p : I × I, L p ∉ triSphere (γ 0) (γ t₁) r θ := fun p ↦ by
    rcases eq_or_lt_of_le p.1.2.1 with hτ0 | hτ_pos
    · rw [show L p = γ p.2 by simp [L, ← hτ0]]; exact havoid p.2 p.2.2
    · intro hmem
      rw [triSphere_def, mem_triLocus_iff] at hmem
      have h1nn : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
      have hL_norm : ‖L p - γ 0‖ = (1 - (p.1 : ℝ)) * ‖γ p.2 - γ 0‖ := by
        rw [show L p - γ 0 = (1 - (p.1 : ℝ)) • (γ p.2 - γ 0) by simp [L], norm_smul,
          Real.norm_of_nonneg h1nn]
      have hlt : ‖L p - γ 0‖ < r * ‖γ t₁ - γ 0‖ := calc
        ‖L p - γ 0‖ = (1 - (p.1 : ℝ)) * ‖γ p.2 - γ 0‖ := hL_norm
        _ ≤ (1 - (p.1 : ℝ)) * ‖γ t₁ - γ 0‖ := mul_le_mul_of_nonneg_left (hmax p.2 p.2.2) h1nn
        _ < 1 * ‖γ t₁ - γ 0‖ := mul_lt_mul_of_pos_right (by linarith) hmax_pos
        _ ≤ r * ‖γ t₁ - γ 0‖ := mul_le_mul_of_nonneg_right hr1 hmax_pos.le
      linarith [hmem.1]
  have hL_cont : Continuous L :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((hcont.comp_continuous (continuous_subtype_val.comp continuous_snd) fun p ↦ p.2.2).sub
        continuous_const)).add continuous_const
  refine ⟨{
    toFun := fun p ↦
      ⟨scaledIsometry A (γ 0) (γ t₁) r θ (L p),
        (scaledIsometry_mem_canonicalSphereCompl_iff hn ht₁_ne hr hθ0 hθpi hA hAu (L p)).mpr
          (hL_avoid p)⟩
    continuous_toFun :=
      (continuous_scaledIsometry_family hr hθ0 hθpi continuous_const continuous_const hL_cont
        fun _ ↦ ht₁_ne).subtype_mk _
    map_zero_left := fun _ ↦ Subtype.ext (by simp [L])
    map_one_left := fun _ ↦ Subtype.ext (by
      simpa [L] using scaledIsometry_basepoint hn ht₁_ne hr hθ0 hθpi hAu)
    prop' := fun τ s hs ↦ by
      rcases hs with rfl | rfl
      · refine Subtype.ext ?_
        change scaledIsometry A (γ 0) (γ t₁) r θ (L (τ, 0)) =
          scaledIsometry A (γ 0) (γ t₁) r θ (γ 0)
        simp [L]
      · refine Subtype.ext ?_
        change scaledIsometry A (γ 0) (γ t₁) r θ (L (τ, 1)) =
          scaledIsometry A (γ 0) (γ t₁) r θ (γ 1)
        simp [L, ← hclosed]
  }⟩

/-- Assuming `1 ≤ r` and that `γ` avoids `S_t` for every `t ∈ (0, 1)`, there exists `t₁ ∈ (0, 1)`
(maximizing `‖γ t - γ 0‖`) such that `γ'_{t₁}` is nullhomotopic in `X = ℝ^n \ S^{n-2}_can`. -/
theorem exists_transformedLoop_nullhomotopic {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hγ_ne : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ≠ γ 0) {r θ : ℝ}
    (hr1 : 1 ≤ r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    {R : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hR_SO : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hR_vec : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (R t).toEuclideanLin (‖γ t - γ 0‖⁻¹ • (γ t - γ 0)) = lastBasisVec hn)
    (havoid : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      γ s ∉ triSphere (γ 0) (γ t) r θ) :
    ∃ (t₁ : ℝ) (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1),
      (transformedLoop hn hcont hclosed (hγ_ne t₁ ht₁) (lt_of_lt_of_le zero_lt_one hr1) hθ0 hθpi
          (hR_SO t₁ ht₁) (hR_vec t₁ ht₁) (havoid t₁ ht₁)).Homotopic
        (Path.refl (basepointInCompl hn θ)) := by
  obtain ⟨t₁, ht₁_Icc, ht₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ (hcont.sub continuousOn_const).norm
  have ht₁_pos : 0 < ‖γ t₁ - γ 0‖ :=
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hγ_ne (1 / 2) ⟨by norm_num, by norm_num⟩))).trans_le
      (ht₁_max ⟨by norm_num, by norm_num⟩)
  have ht₁_Ioo : t₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₁_Icc.1 (by rintro rfl; simp at ht₁_pos),
      lt_of_le_of_ne ht₁_Icc.2 (by rintro rfl; rw [← hclosed] at ht₁_pos; simp at ht₁_pos)⟩
  exact ⟨t₁, ht₁_Ioo, transformedLoop_nullhomotopic_of_isMaxOn hn hcont hclosed
    (hγ_ne t₁ ht₁_Ioo) hr1 hθ0 hθpi (hR_SO t₁ ht₁_Ioo) (hR_vec t₁ ht₁_Ioo)
    (havoid t₁ ht₁_Ioo) fun _ hs ↦ ht₁_max hs⟩

/-- A nullhomotopic loop in `X = ℝ^n \ S^{n-2}_can` maps under `compressToPunctured` to a loop
freely homotopic to a constant loop in `ℝ² \ {(1, 0)}`. -/
theorem freeHomotopic_const_compressToPunctured_of_nullhomotopic {n : ℕ} (hn : 2 ≤ n)
    {a : canonicalSphereCompl hn} {f : Path a a} (h : f.Homotopic (Path.refl a)) :
    ∃ (y : puncturedPlaneAt !₂[1, 0]) (F : C(I × I, puncturedPlaneAt !₂[1, 0])),
      (∀ s : I, F (0, s) = (f.map (compressToPunctured hn).continuous) s) ∧
      (∀ s : I, F (1, s) = y) ∧ (∀ τ : I, F (τ, 0) = F (τ, 1)) := by
  obtain ⟨H⟩ := h
  refine ⟨compressToPunctured hn a, (compressToPunctured hn).comp H.toContinuousMap,
    fun s ↦ congrArg (compressToPunctured hn) (H.map_zero_left s),
    fun s ↦ congrArg (compressToPunctured hn) (H.map_one_left s), fun τ ↦ ?_⟩
  have h0 : H (τ, 0) = a := (H.prop' τ 0 (Or.inl rfl)).trans f.source
  have h1 : H (τ, 1) = a := (H.prop' τ 1 (Or.inr rfl)).trans f.target
  exact congrArg (compressToPunctured hn) (h0.trans h1.symm)

end LoopHomotopy

end Papers.arxiv_2102_03953
