module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Löhne, Fangyuan Zhao, Lizhen Shao,
   "On the approximation error for approximating convex bodies using multiobjective
   optimization", arXiv:2103.06613, https://arxiv.org/abs/2103.06613, DOI:
   https://doi.org/10.23952/asvao.3.2021.3.08. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Convex.Recession.Basic

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Polyhedral Calculus, Hausdorff Shifting, and Coupling Geometry

Geometric, polyhedral, and Hausdorff-distance primitives on `EuclideanSpace ℝ (Fin d)` used
throughout the formalization of Löhne–Zhao–Shao (`arXiv:2103.06613`):

- All-ones vectors (`allOnes`), nonnegative orthants (`nonnegOrthant`), the coordinate projection
  $\pi$ (`dropLast`), zero-sum hyperplane $H$ (`zeroSumHyperplane`), lifting map
  (`liftToZeroSum`), dual weight vector $w(t)$ (`dualWeight`), and bilinear coupling $\varphi$
  (`coupling`).
- Hausdorff distance bound under uniform directional inclusion (`hausdorffDist_le_of_add_subset`).
- Minkowski–Weyl vertex-plus-recession decomposition for pointed H-polyhedra
  (`polyhedron_eq_convexHull_extremePoints_add_recessionCone`).
- Bipolar characterization for finite sets under the coupling $\varphi$
  (`setOf_forall_coupling_nonneg_eq_convexHull_add_nonnegOrthant`).

## Main declarations

- `Papers.arxiv_2103_06613.allOnes`, `Papers.arxiv_2103_06613.nonnegOrthant`
- `Papers.arxiv_2103_06613.dropLast`, `Papers.arxiv_2103_06613.liftToZeroSum`,
  `Papers.arxiv_2103_06613.zeroSumHyperplane`
- `Papers.arxiv_2103_06613.dualWeight`, `Papers.arxiv_2103_06613.coupling`
- `Papers.arxiv_2103_06613.hausdorffDist_le_of_add_subset`
- `Papers.arxiv_2103_06613.polyhedron_eq_convexHull_extremePoints_add_recessionCone`
- `Papers.arxiv_2103_06613.setOf_forall_coupling_nonneg_eq_convexHull_add_nonnegOrthant`

## Source correspondence

- `main.tex` §2 (``):
  notation for $\pi$, $H$, $w(t)$, $\varphi(y, y^*)$, and ``.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_06613

open Set
open scoped BigOperators Pointwise RealInnerProductSpace

/-! ### All-ones vectors and nonnegative orthants -/

section Orthant

/-- The all-ones vector `e = (1, ..., 1)` in `EuclideanSpace ℝ (Fin d)`. -/
def allOnes (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

/-- Definitional equality for `allOnes`. -/
theorem allOnes_def (d : ℕ) :
    allOnes d = WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by rfl

@[simp]
theorem allOnes_apply (d : ℕ) (i : Fin d) : allOnes d i = 1 := by rfl

@[simp]
theorem inner_allOnes_left {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ⟪allOnes d, y⟫ = ∑ i : Fin d, y i := by
  simp [PiLp.inner_apply, RCLike.inner_apply]

@[simp]
theorem inner_allOnes_right {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ⟪y, allOnes d⟫ = ∑ i : Fin d, y i := by
  rw [real_inner_comm, inner_allOnes_left]

/-- The Euclidean norm of the all-ones vector in `ℝ^d` is `√d`. -/
theorem norm_allOnes (d : ℕ) : ‖allOnes d‖ = √(d : ℝ) := by
  rw [PiLp.norm_eq_of_L2]
  simp [allOnes_def]

/-- The nonnegative orthant `ℝ^d_+ = {y | ∀ i, 0 ≤ y i}` in `EuclideanSpace ℝ (Fin d)`. -/
def nonnegOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, 0 ≤ y i}

/-- Definitional equality for `nonnegOrthant`. -/
theorem nonnegOrthant_def (d : ℕ) :
    nonnegOrthant d = {y : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ y i} := by rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ y i := by rfl

theorem zero_mem_nonnegOrthant (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d :=
  fun _ ↦ le_rfl

theorem add_mem_nonnegOrthant {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) (hy : y ∈ nonnegOrthant d) :
    x + y ∈ nonnegOrthant d :=
  fun i ↦ add_nonneg (hx i) (hy i)

theorem smul_mem_nonnegOrthant {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) : c • x ∈ nonnegOrthant d :=
  fun i ↦ mul_nonneg hc (hx i)

theorem convex_nonnegOrthant (d : ℕ) : Convex ℝ (nonnegOrthant d) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem isClosed_nonnegOrthant (d : ℕ) : IsClosed (nonnegOrthant d) := by
  rw [nonnegOrthant_def, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

end Orthant

/-! ### Projection π, lifting map, and zero-sum hyperplane H -/

section ProjectionAndHyperplane

/-- Coordinate projection `π : ℝ^{q+1} → ℝ^q` dropping the last coordinate. -/
noncomputable def dropLast (q : ℕ) :
    EuclideanSpace ℝ (Fin (q + 1)) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin q ↦ y i.castSucc)
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

/-- Definitional equality for `dropLast`. -/
theorem dropLast_def (q : ℕ) (y : EuclideanSpace ℝ (Fin (q + 1))) :
    dropLast q y = WithLp.toLp 2 (fun i : Fin q ↦ y i.castSucc) := by rfl

@[simp]
theorem dropLast_apply (q : ℕ) (y : EuclideanSpace ℝ (Fin (q + 1))) (i : Fin q) :
    dropLast q y i = y i.castSucc := by rfl

/-- Lifting map `v ↦ (v, -e^T v)` from `ℝ^q` to the zero-sum hyperplane `H ⊆ ℝ^{q+1}`. -/
noncomputable def liftToZeroSum (q : ℕ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin (q + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin q ↦ v i) (-∑ i : Fin q, v i))
      map_add' := fun x y ↦ by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp only [PiLp.add_apply, Fin.snoc_last, Finset.sum_add_distrib]
          ring
        · simp [Fin.snoc_castSucc]
      map_smul' := fun c x ↦ by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [Fin.snoc_last, Finset.mul_sum]
        · simp [Fin.snoc_castSucc] }

/-- Definitional equality for `liftToZeroSum`. -/
theorem liftToZeroSum_def (q : ℕ) (v : EuclideanSpace ℝ (Fin q)) :
    liftToZeroSum q v =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin q ↦ v i) (-∑ i : Fin q, v i)) := by
  rfl

@[simp]
theorem liftToZeroSum_apply_castSucc (q : ℕ) (v : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    liftToZeroSum q v i.castSucc = v i := by
  rw [liftToZeroSum_def]
  simp [Fin.snoc_castSucc]

@[simp]
theorem liftToZeroSum_apply_last (q : ℕ) (v : EuclideanSpace ℝ (Fin q)) :
    liftToZeroSum q v (Fin.last q) = -∑ i : Fin q, v i := by
  rw [liftToZeroSum_def]
  simp [Fin.snoc_last]

@[simp]
theorem dropLast_liftToZeroSum (q : ℕ) (v : EuclideanSpace ℝ (Fin q)) :
    dropLast q (liftToZeroSum q v) = v := by
  ext i; simp

@[simp]
theorem sum_liftToZeroSum (q : ℕ) (v : EuclideanSpace ℝ (Fin q)) :
    ∑ k : Fin (q + 1), liftToZeroSum q v k = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- The zero-sum hyperplane `H = {y ∈ ℝ^{q+1} | e^T y = 0}`. -/
def zeroSumHyperplane (q : ℕ) : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  {y | ⟪allOnes (q + 1), y⟫ = 0}

/-- Definitional equality for `zeroSumHyperplane`. -/
theorem zeroSumHyperplane_def (q : ℕ) :
    zeroSumHyperplane q = {y : EuclideanSpace ℝ (Fin (q + 1)) | ⟪allOnes (q + 1), y⟫ = 0} := by
  rfl

@[simp, grind =]
theorem mem_zeroSumHyperplane_iff {q : ℕ} {y : EuclideanSpace ℝ (Fin (q + 1))} :
    y ∈ zeroSumHyperplane q ↔ ∑ i : Fin (q + 1), y i = 0 := by
  simp [zeroSumHyperplane_def]

theorem convex_zeroSumHyperplane (q : ℕ) : Convex ℝ (zeroSumHyperplane q) := by
  intro x hx y hy a b _ _ _
  simp only [mem_zeroSumHyperplane_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, hy, mul_zero, add_zero]

theorem isClosed_zeroSumHyperplane (q : ℕ) : IsClosed (zeroSumHyperplane q) := by
  rw [zeroSumHyperplane_def]
  exact isClosed_eq (innerSL ℝ (allOnes (q + 1))).continuous continuous_const

theorem liftToZeroSum_mem_zeroSumHyperplane (q : ℕ) (v : EuclideanSpace ℝ (Fin q)) :
    liftToZeroSum q v ∈ zeroSumHyperplane q := by
  simp

theorem eq_liftToZeroSum_dropLast_of_mem_zeroSumHyperplane {q : ℕ}
    {y : EuclideanSpace ℝ (Fin (q + 1))} (hy : y ∈ zeroSumHyperplane q) :
    y = liftToZeroSum q (dropLast q y) := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [mem_zeroSumHyperplane_iff, Fin.sum_univ_castSucc] at hy
    simp only [liftToZeroSum_apply_last, dropLast_apply]
    linarith
  · simp

theorem mem_dropLast_inter_zeroSumHyperplane_iff {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} {v : EuclideanSpace ℝ (Fin q)} :
    v ∈ dropLast q '' (S ∩ zeroSumHyperplane q) ↔ liftToZeroSum q v ∈ S := by
  constructor
  · rintro ⟨y, ⟨hyS, hyH⟩, rfl⟩
    rwa [← eq_liftToZeroSum_dropLast_of_mem_zeroSumHyperplane hyH]
  · intro hv
    exact ⟨liftToZeroSum q v, ⟨hv, liftToZeroSum_mem_zeroSumHyperplane q v⟩,
      dropLast_liftToZeroSum q v⟩

end ProjectionAndHyperplane

/-! ### Dual weight map w(t) and coupling φ(y, y*) -/

section Coupling

/-- The weight vector `w(t) = (t₁, ..., t_q, 1 - ∑_{i=1}^q t_i)` in `ℝ^{q+1}`. -/
def dualWeight (q : ℕ) (t : EuclideanSpace ℝ (Fin (q + 1))) : EuclideanSpace ℝ (Fin (q + 1)) :=
  WithLp.toLp 2
    (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin q ↦ t i.castSucc) (1 - ∑ i : Fin q, t i.castSucc))

/-- Definitional equality for `dualWeight`. -/
theorem dualWeight_def (q : ℕ) (t : EuclideanSpace ℝ (Fin (q + 1))) :
    dualWeight q t = WithLp.toLp 2
      (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin q ↦ t i.castSucc) (1 - ∑ i : Fin q, t i.castSucc)) :=
  by rfl

@[simp]
theorem dualWeight_apply_castSucc (q : ℕ) (t : EuclideanSpace ℝ (Fin (q + 1))) (i : Fin q) :
    dualWeight q t i.castSucc = t i.castSucc := by
  rw [dualWeight_def]
  simp [Fin.snoc_castSucc]

@[simp]
theorem dualWeight_apply_last (q : ℕ) (t : EuclideanSpace ℝ (Fin (q + 1))) :
    dualWeight q t (Fin.last q) = 1 - ∑ i : Fin q, t i.castSucc := by
  rw [dualWeight_def]
  simp [Fin.snoc_last]

@[simp]
theorem sum_dualWeight (q : ℕ) (t : EuclideanSpace ℝ (Fin (q + 1))) :
    ∑ i : Fin (q + 1), dualWeight q t i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem inner_dualWeight_allOnes (q : ℕ) (t : EuclideanSpace ℝ (Fin (q + 1))) :
    ⟪dualWeight q t, allOnes (q + 1)⟫ = 1 := by
  simp

theorem dualWeight_eq_self_of_sum_eq_one {q : ℕ} {w : EuclideanSpace ℝ (Fin (q + 1))}
    (hw : ∑ i : Fin (q + 1), w i = 1) : dualWeight q w = w := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [Fin.sum_univ_castSucc] at hw
    simp only [dualWeight_apply_last]
    linarith
  · simp

theorem dualWeight_convexCombo (q : ℕ) (t₁ t₂ : EuclideanSpace ℝ (Fin (q + 1)))
    {a b : ℝ} (hab : a + b = 1) :
    dualWeight q (a • t₁ + b • t₂) = a • dualWeight q t₁ + b • dualWeight q t₂ := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [dualWeight_apply_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination -hab
  · simp

theorem continuous_dualWeight (q : ℕ) : Continuous (dualWeight q) := by
  have hfun : Continuous (fun t : EuclideanSpace ℝ (Fin (q + 1)) ↦
      fun k : Fin (q + 1) ↦ dualWeight q t k) := by
    refine continuous_pi fun k ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp_rw [dualWeight_apply_last]
      refine continuous_const.sub ?_
      have hc : ∀ i : Fin q, Continuous (fun t : EuclideanSpace ℝ (Fin (q + 1)) ↦ t i.castSucc) :=
        fun i ↦ PiLp.continuous_apply 2 _ i.castSucc
      fun_prop
    · simp_rw [dualWeight_apply_castSucc]
      exact PiLp.continuous_apply 2 _ i.castSucc
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (q + 1) ↦ ℝ)).comp hfun

/-- The bilinear coupling function `φ(y, y*) = w(y*)^T y - y*_{q+1}`. -/
noncomputable def coupling (q : ℕ) (y yStar : EuclideanSpace ℝ (Fin (q + 1))) : ℝ :=
  ⟪dualWeight q yStar, y⟫ - yStar (Fin.last q)

/-- Definitional equality for `coupling`. -/
theorem coupling_def (q : ℕ) (y yStar : EuclideanSpace ℝ (Fin (q + 1))) :
    coupling q y yStar = ⟪dualWeight q yStar, y⟫ - yStar (Fin.last q) := by rfl

theorem coupling_eq_sum (q : ℕ) (y yStar : EuclideanSpace ℝ (Fin (q + 1))) :
    coupling q y yStar =
      (∑ i : Fin q, y i.castSucc * yStar i.castSucc) +
        y (Fin.last q) * (1 - ∑ i : Fin q, yStar i.castSucc) - yStar (Fin.last q) := by
  rw [coupling_def, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [dualWeight_apply_castSucc, dualWeight_apply_last, RCLike.inner_apply]

theorem coupling_add_allOnes_left (q : ℕ) (y yStar : EuclideanSpace ℝ (Fin (q + 1))) (r : ℝ) :
    coupling q (y + r • allOnes (q + 1)) yStar = coupling q y yStar + r := by
  simp only [coupling_def, inner_add_right, inner_smul_right, inner_dualWeight_allOnes, mul_one]
  ring

theorem coupling_sub_single_last_right (q : ℕ) (y yStar : EuclideanSpace ℝ (Fin (q + 1))) (r : ℝ) :
    coupling q y (yStar - EuclideanSpace.single (Fin.last q) r) = coupling q y yStar + r := by
  have hdw : dualWeight q (yStar - EuclideanSpace.single (Fin.last q) r) = dualWeight q yStar := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [dualWeight_apply_last, Fin.castSucc_ne_last]
    · simp [dualWeight_apply_castSucc, Fin.castSucc_ne_last]
  simp only [coupling_def, hdw, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte]
  ring

theorem coupling_add_single_last_right (q : ℕ) (y yStar : EuclideanSpace ℝ (Fin (q + 1))) (r : ℝ) :
    coupling q y (yStar + EuclideanSpace.single (Fin.last q) r) = coupling q y yStar - r := by
  have h : yStar + EuclideanSpace.single (Fin.last q) r =
      yStar - EuclideanSpace.single (Fin.last q) (-r) := by
    ext i
    simp [PiLp.single_apply]
    split_ifs <;> ring
  rw [h, coupling_sub_single_last_right]
  ring

theorem coupling_add_vector_left (q : ℕ) (y₁ y₂ yStar : EuclideanSpace ℝ (Fin (q + 1))) :
    coupling q (y₁ + y₂) yStar = coupling q y₁ yStar + ⟪dualWeight q yStar, y₂⟫ := by
  simp only [coupling_def, inner_add_right]
  ring

theorem coupling_convexCombo_left (q : ℕ) (y₁ y₂ yStar : EuclideanSpace ℝ (Fin (q + 1)))
    {a b : ℝ} (hab : a + b = 1) :
    coupling q (a • y₁ + b • y₂) yStar =
      a * coupling q y₁ yStar + b * coupling q y₂ yStar := by
  simp only [coupling_def, inner_add_right, inner_smul_right]
  calc
    a * ⟪dualWeight q yStar, y₁⟫ + b * ⟪dualWeight q yStar, y₂⟫ - yStar (Fin.last q)
      = a * ⟪dualWeight q yStar, y₁⟫ + b * ⟪dualWeight q yStar, y₂⟫ -
          (a + b) * yStar (Fin.last q) := by rw [hab, one_mul]
    _ = a * (⟪dualWeight q yStar, y₁⟫ - yStar (Fin.last q)) +
          b * (⟪dualWeight q yStar, y₂⟫ - yStar (Fin.last q)) := by ring

theorem coupling_convexCombo_right (q : ℕ) (y yStar₁ yStar₂ : EuclideanSpace ℝ (Fin (q + 1)))
    {a b : ℝ} (hab : a + b = 1) :
    coupling q y (a • yStar₁ + b • yStar₂) =
      a * coupling q y yStar₁ + b * coupling q y yStar₂ := by
  rw [coupling_eq_sum, coupling_eq_sum, coupling_eq_sum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hsum1 : ∑ i : Fin q, y i.castSucc * (a * yStar₁ i.castSucc) =
      a * ∑ i : Fin q, y i.castSucc * yStar₁ i.castSucc := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum2 : ∑ i : Fin q, y i.castSucc * (b * yStar₂ i.castSucc) =
      b * ∑ i : Fin q, y i.castSucc * yStar₂ i.castSucc := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum1, hsum2]
  linear_combination -y (Fin.last q) * hab

/-- Dual functional on `yStar` representing `t ↦ y_{q+1} - coupling q y t`. -/
noncomputable def couplingRightDual (q : ℕ) (y : EuclideanSpace ℝ (Fin (q + 1))) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin (q + 1))) :=
  innerSL ℝ (WithLp.toLp 2
    (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin q ↦ y (Fin.last q) - y i.castSucc) (1 : ℝ)))

theorem coupling_eq_sub_couplingRightDual (q : ℕ) (y yStar : EuclideanSpace ℝ (Fin (q + 1))) :
    coupling q y yStar = y (Fin.last q) - couplingRightDual q y yStar := by
  rw [coupling_eq_sum]
  simp only [couplingRightDual, innerSL_apply_apply]
  rw [real_inner_comm, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial, Fin.snoc_castSucc, Fin.snoc_last]
  have hsum_split :
      ∑ x : Fin q, (y (Fin.last q) - y x.castSucc) * yStar x.castSucc =
        y (Fin.last q) * (∑ x : Fin q, yStar x.castSucc) -
          ∑ x : Fin q, y x.castSucc * yStar x.castSucc := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_split]
  ring

theorem continuous_coupling_left (q : ℕ) (yStar : EuclideanSpace ℝ (Fin (q + 1))) :
    Continuous (fun y ↦ coupling q y yStar) := by
  simp_rw [coupling_def]
  exact (innerSL ℝ (dualWeight q yStar)).continuous.sub continuous_const

theorem continuous_coupling_right (q : ℕ) (y : EuclideanSpace ℝ (Fin (q + 1))) :
    Continuous (fun yStar ↦ coupling q y yStar) := by
  simp_rw [coupling_eq_sub_couplingRightDual]
  exact continuous_const.sub (couplingRightDual q y).continuous

end Coupling

/-! ### Hausdorff distance under uniform translation (Lemma `lemma:dis`) -/

section HausdorffShift

/-- If subsets `M` and `N` of a seminormed additive group satisfy `N + {d} ⊆ M ⊆ N`, then their
extended Hausdorff distance is finite and `Metric.hausdorffDist M N ≤ ‖d‖`. (Unconditionally
generalizing Lemma `lemma:dis`, where nonemptiness follows whenever `N` is nonempty.) -/
theorem hausdorffEDist_ne_top_and_hausdorffDist_le_of_add_subset
    {E : Type*} [SeminormedAddCommGroup E] {M N : Set E} (d : E)
    (hadd : (fun x ↦ x + d) '' N ⊆ M) (hMN : M ⊆ N) :
    Metric.hausdorffEDist M N ≠ ⊤ ∧ Metric.hausdorffDist M N ≤ ‖d‖ := by
  have h1 : ∀ a ∈ M, ∃ b ∈ N, dist a b ≤ ‖d‖ := fun a ha ↦ ⟨a, hMN ha, by simp⟩
  have h2 : ∀ b ∈ N, ∃ a ∈ M, dist b a ≤ ‖d‖ := fun b hb ↦
    ⟨b + d, hadd ⟨b, hb, rfl⟩, by simp [dist_eq_norm]⟩
  have hed : Metric.hausdorffEDist M N ≤ ENNReal.ofReal ‖d‖ := by
    apply Metric.hausdorffEDist_le_of_mem_edist
    · intro a ha
      obtain ⟨b, hb, hle⟩ := h1 a ha
      exact ⟨b, hb, by rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (norm_nonneg d)]⟩
    · intro b hb
      obtain ⟨a, ha, hle⟩ := h2 b hb
      exact ⟨a, ha, by rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (norm_nonneg d)]⟩
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hed, ?_⟩
  exact Metric.hausdorffDist_le_of_mem_dist (norm_nonneg d) h1 h2

/-- If `M` and `N` satisfy `N + {d} ⊆ M ⊆ N`, then `Metric.hausdorffDist M N ≤ ‖d‖`. -/
theorem hausdorffDist_le_of_add_subset
    {E : Type*} [SeminormedAddCommGroup E] {M N : Set E} (d : E)
    (hadd : (fun x ↦ x + d) '' N ⊆ M) (hMN : M ⊆ N) :
    Metric.hausdorffDist M N ≤ ‖d‖ :=
  (hausdorffEDist_ne_top_and_hausdorffDist_le_of_add_subset d hadd hMN).2

/-- If `x ∈ M` stays at distance at least `r` from every point of nonempty `N` and
`Metric.hausdorffEDist M N ≠ ⊤`, then `r ≤ Metric.hausdorffDist M N`. -/
theorem le_hausdorffDist_of_mem_forall_le
    {E : Type*} [PseudoMetricSpace E] {M N : Set E} {x : E} (hx : x ∈ M) (hN : N.Nonempty)
    (hfin : Metric.hausdorffEDist M N ≠ ⊤) {r : ℝ} (hr : ∀ y ∈ N, r ≤ dist x y) :
    r ≤ Metric.hausdorffDist M N := by
  have hinf : r ≤ Metric.infDist x N := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨y, hy, hyd⟩ := (Metric.infDist_lt_iff hN).mp hlt
    exact not_le_of_gt hyd (hr y hy)
  exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem hx hfin)

end HausdorffShift

/-! ### Minkowski–Weyl vertex-plus-recession decomposition for pointed H-polyhedra -/

section PolyhedronMinkowskiWeyl

private lemma exists_pos_const_mul_norm_le_of_cone_pos {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_closed : IsClosed C)
    (hC_smul : ∀ (c : ℝ), 0 ≤ c → ∀ v ∈ C, c • v ∈ C)
    {f₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    (hf₀ : ∀ v ∈ C, v ≠ 0 → 0 < f₀ v) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ v ∈ C, c₀ * ‖v‖ ≤ f₀ v := by
  by_cases hS : (C ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty
  · have hcomp : IsCompact (C ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).inter_left hC_closed
    obtain ⟨u, hu, hu_min⟩ := hcomp.exists_isMinOn hS f₀.continuous.continuousOn
    have hu_pos : 0 < f₀ u := hf₀ u hu.1 (by
      intro h0
      have hnorm : ‖u‖ = 1 := by simpa using hu.2
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm)
    refine ⟨f₀ u, hu_pos, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hunit : ‖v‖⁻¹ • v ∈ C ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        refine ⟨hC_smul _ (inv_nonneg.mpr hnorm_pos.le) v hv, ?_⟩
        simp [norm_smul, hnorm_pos.ne']
      have hle : f₀ u ≤ f₀ (‖v‖⁻¹ • v) := hu_min hunit
      rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ hnorm_pos] at hle
      linarith
  · refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · exfalso
      have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      refine hS ⟨‖v‖⁻¹ • v, hC_smul _ (inv_nonneg.mpr hnorm_pos.le) v hv, ?_⟩
      simp [norm_smul, hnorm_pos.ne']

private lemma extremePoints_subset_base_of_add_cone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K₀ C : Set E} (hC0 : (0 : E) ∈ C)
    (hC_smul : ∀ (c : ℝ), 0 ≤ c → ∀ v ∈ C, c • v ∈ C) :
    ((K₀ + C).extremePoints ℝ) ⊆ K₀ := by
  intro p hp
  obtain ⟨k, hk, r, hr, hkr⟩ := Set.mem_add.mp hp.1
  by_cases hr0 : r = 0
  · rwa [← hkr, hr0, add_zero]
  · exfalso
    have hkP : k ∈ K₀ + C := ⟨k, hk, 0, hC0, add_zero k⟩
    have h2rP : k + (2 : ℝ) • r ∈ K₀ + C := ⟨k, hk, (2 : ℝ) • r, hC_smul 2 (by norm_num) r hr, rfl⟩
    have hseg : p ∈ openSegment ℝ k (k + (2 : ℝ) • r) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [← hkr]
      module
    have hkeq := hp.2 hkP h2rP hseg
    have hzero : r = 0 := by
      have : k + r = k := by rw [hkr]; exact hkeq.symm
      exact left_eq_add.mp this.symm
    exact hr0 hzero

/-- Every nonempty pointed H-polyhedron `P = {x | ∀ i, c i ≤ ⟪a i, x⟫}` in finite-dimensional
Euclidean space has finitely many extreme points (at least one) and decomposes as
`convexHull ℝ (P.extremePoints ℝ) + (Set.recessionCone ℝ P : Set _)`. -/
theorem polyhedron_eq_convexHull_extremePoints_add_recessionCone {d : ℕ} {ι : Type*} [Finite ι]
    (a : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    (hPne : ({x : EuclideanSpace ℝ (Fin d) | ∀ i, c i ≤ ⟪a i, x⟫}).Nonempty)
    {f₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    (hf₀ : ∀ v ∈ (Set.recessionCone ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ i, c i ≤ ⟪a i, x⟫} :
      Set (EuclideanSpace ℝ (Fin d))), v ≠ 0 → 0 < f₀ v) :
    let P : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, c i ≤ ⟪a i, x⟫}
    (P.extremePoints ℝ).Finite ∧ (P.extremePoints ℝ).Nonempty ∧
      P = convexHull ℝ (P.extremePoints ℝ) + (Set.recessionCone ℝ P : Set _) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let P : Set E := {x | ∀ i, c i ≤ ⟪a i, x⟫}
  have _ := Fintype.ofFinite ι
  let φ : ι → Module.Dual ℝ (E × ℝ) := fun i ↦
    (innerSL ℝ (a i)).toLinearMap.comp (LinearMap.fst ℝ E ℝ) - c i • LinearMap.snd ℝ E ℝ
  let F : Finset (Module.Dual ℝ (E × ℝ)) := insert (LinearMap.snd ℝ E ℝ) (Finset.univ.image φ)
  let C : PointedCone ℝ (E × ℝ) := PointedCone.dual LinearMap.id (F : Set _)
  have hmemC (p : E × ℝ) : p ∈ C ↔ 0 ≤ p.2 ∧ ∀ i, c i * p.2 ≤ ⟪a i, p.1⟫ := by
    simp only [C, PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, F, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ⟨h (Or.inl rfl), fun i ↦ ?_⟩, fun ⟨hp2, hle⟩ f hf ↦ ?_⟩
    · have hi := h (Or.inr ⟨i, rfl⟩)
      simpa [φ, sub_nonneg] using hi
    · rcases hf with rfl | ⟨i, rfl⟩
      · exact hp2
      · simpa [φ, sub_nonneg] using hle i
  obtain ⟨G, hG⟩ := (PointedCone.fg_iff_dualFG (C := C)).mpr
    (PointedCone.DualFG.dual_of_finset LinearMap.id F)
  have hG_cone : PointedCone.hull ℝ (G : Set (E × ℝ)) = C := hG
  have hG_nn : ∀ z ∈ G, 0 ≤ z.2 := fun z hz ↦ by
    have hzC : z ∈ C := hG_cone ▸ PointedCone.subset_hull (Finset.mem_coe.mpr hz)
    exact ((hmemC z).mp hzC).1
  let V₀ : Finset E := G.positiveSliceGenerators
  let R₀ : Finset E := G.zeroSliceGenerators
  have hP_decomp : P = convexHull ℝ (V₀ : Set E) + (PointedCone.hull ℝ (R₀ : Set E) : Set E) := by
    have hslice := Finset.setOf_prod_one_mem_hull_eq_convexHull_add G hG_nn
    have hP_eq : P = {x : E | (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (G : Set (E × ℝ))} := by
      ext x
      change (∀ i, c i ≤ ⟪a i, x⟫) ↔ (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (G : Set (E × ℝ))
      rw [hG_cone, hmemC]
      simp
    rw [hP_eq, hslice]
  have hrec_eq : (Set.recessionCone ℝ P : Set E) = (PointedCone.hull ℝ (R₀ : Set E) : Set E) := by
    have hrec_slice : {v : E | (v, (0 : ℝ)) ∈ PointedCone.hull ℝ (G : Set (E × ℝ))} =
        (PointedCone.hull ℝ (R₀ : Set E) : Set E) := by
      have hcomap := Finset.comap_inl_hull_eq_hull_zeroSliceGenerators G hG_nn
      ext v
      have hv := SetLike.ext_iff.mp hcomap v
      simpa [PointedCone.mem_comap] using hv
    have hrec_P : (Set.recessionCone ℝ P : Set E) = {v : E | ∀ i, 0 ≤ ⟪a i, v⟫} := by
      let g : ι → (E →ᵃ[ℝ] ℝ) := fun i ↦
        { toFun := fun x ↦ c i - ⟪a i, x⟫
          linear := -(innerSL ℝ (a i)).toLinearMap
          map_vadd' := fun x v ↦ by
            simp only [vadd_eq_add, inner_add_right, LinearMap.neg_apply,
              ContinuousLinearMap.coe_coe, innerSL_apply_apply]
            ring }
      have hPg : P = {x : E | ∀ i, g i x ≤ 0} := by
        ext x; simp [P, g]
      have hne_g : {x : E | ∀ i, g i x ≤ 0}.Nonempty := hPg ▸ hPne
      rw [hPg, Set.recessionCone_setOf_forall_eq g hne_g]
      ext v; simp [g]
    rw [hrec_P, ← hrec_slice]
    ext v
    change (∀ i, 0 ≤ ⟪a i, v⟫) ↔ (v, (0 : ℝ)) ∈ PointedCone.hull ℝ (G : Set (E × ℝ))
    rw [hG_cone, hmemC]
    simp
  rw [← hrec_eq] at hP_decomp
  have hP_closed : IsClosed P := by
    rw [show P = {x : E | ∀ i, c i ≤ ⟪a i, x⟫} from rfl, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (innerSL ℝ (a i)).continuous
  have hCrec_closed : IsClosed (Set.recessionCone ℝ P : Set E) :=
    Set.isClosed_recessionCone hP_closed
  have hCrec_smul : ∀ (r : ℝ), 0 ≤ r → ∀ v ∈ (Set.recessionCone ℝ P : Set E),
      r • v ∈ (Set.recessionCone ℝ P : Set E) :=
    fun r hr v hv ↦ PointedCone.smul_mem (Set.recessionCone ℝ P) hr hv
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ :=
    exists_pos_const_mul_norm_le_of_cone_pos hCrec_closed hCrec_smul hf₀
  let K₀ : Set E := convexHull ℝ (V₀ : Set E)
  have hK₀_ne : K₀.Nonempty := by
    obtain ⟨p, hp⟩ := hPne
    have hpP : p ∈ P := hp
    rw [hP_decomp] at hpP
    obtain ⟨k, hk, _⟩ := Set.mem_add.mp hpP
    exact ⟨k, hk⟩
  have hK₀_comp : IsCompact K₀ := V₀.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hK₀_sub : K₀ ⊆ P := by
    intro k hk
    rw [hP_decomp]
    exact ⟨k, hk, 0, (Set.recessionCone ℝ P).zero_mem, add_zero k⟩
  have hext_sub : P.extremePoints ℝ ⊆ (V₀ : Set E) := by
    have h1 : P.extremePoints ℝ ⊆ K₀ := by
      rw [hP_decomp]
      exact extremePoints_subset_base_of_add_cone (Set.recessionCone ℝ P).zero_mem hCrec_smul
    intro p hp
    have hpK : p ∈ K₀.extremePoints ℝ :=
      ⟨h1 hp, fun x hx y hy hseg ↦ hp.2 (hK₀_sub hx) (hK₀_sub hy) hseg⟩
    exact extremePoints_convexHull_subset hpK
  have hext_fin : (P.extremePoints ℝ).Finite := V₀.finite_toSet.subset hext_sub
  have exists_ext_min (f : StrongDual ℝ E)
      (hf_pos : ∃ cf > 0, ∀ r ∈ (Set.recessionCone ℝ P : Set E), cf * ‖r‖ ≤ f r) :
      ∃ w ∈ P.extremePoints ℝ, ∀ p ∈ P, f w ≤ f p := by
    obtain ⟨cf, hcf_pos, hcf_le⟩ := hf_pos
    obtain ⟨k₀, hk₀K, hk₀_min⟩ := hK₀_comp.exists_isMinOn hK₀_ne f.continuous.continuousOn
    have hmin_P : ∀ p ∈ P, f k₀ ≤ f p := by
      intro p hp
      rw [hP_decomp] at hp
      obtain ⟨k, hk, r, hr, rfl⟩ := Set.mem_add.mp hp
      have hfr : 0 ≤ f r := le_trans (mul_nonneg hcf_pos.le (norm_nonneg r)) (hcf_le r hr)
      have hfk : f k₀ ≤ f k := hk₀_min hk
      rw [map_add]
      linarith
    let Face : Set E := (-f).toExposed P
    have hFace_eq : Face = {p ∈ P | f p ≤ f k₀} := by
      ext p
      simp only [Face, ContinuousLinearMap.toExposed, neg_apply, neg_le_neg_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨hp, hle⟩ ↦ ⟨hp, hle k₀ (hK₀_sub hk₀K)⟩,
        fun ⟨hp, hle⟩ ↦ ⟨hp, fun q hq ↦ le_trans hle (hmin_P q hq)⟩⟩
    have hFace_ne : Face.Nonempty := ⟨k₀, hFace_eq ▸ ⟨hK₀_sub hk₀K, le_rfl⟩⟩
    have hFace_closed : IsClosed Face :=
      (ContinuousLinearMap.toExposed.isExposed : IsExposed ℝ P Face).isClosed hP_closed
    have hFace_bdd : Bornology.IsBounded Face := by
      obtain ⟨R, hR⟩ := hK₀_comp.isBounded.exists_norm_le
      rw [isBounded_iff_forall_norm_le]
      refine ⟨R + (‖f‖ * R + ‖f k₀‖) / cf + 1, fun p hp ↦ ?_⟩
      rw [hFace_eq] at hp
      have hpP := hp.1
      rw [hP_decomp] at hpP
      obtain ⟨k, hk, r, hr, rfl⟩ := Set.mem_add.mp hpP
      have hfk_le : ‖f k‖ ≤ ‖f‖ * R :=
        (f.le_opNorm k).trans (mul_le_mul_of_nonneg_left (hR k hk) (norm_nonneg f))
      have hfr : cf * ‖r‖ ≤ f k₀ - f k := by
        have := hp.2
        rw [map_add] at this
        linarith [hcf_le r hr]
      have hr_norm : ‖r‖ ≤ (f k₀ - f k) / cf := (le_div_iff₀ hcf_pos).2 (by linarith)
      have hfk_abs : -f k ≤ ‖f‖ * R := (neg_le_abs (f k)).trans hfk_le
      have hf0_abs : f k₀ ≤ ‖f k₀‖ := le_abs_self (f k₀)
      have hdiv : (f k₀ - f k) / cf ≤ (‖f‖ * R + ‖f k₀‖) / cf :=
        div_le_div_of_nonneg_right (by linarith) hcf_pos.le
      calc
        ‖k + r‖ ≤ ‖k‖ + ‖r‖ := norm_add_le k r
        _ ≤ R + (f k₀ - f k) / cf := add_le_add (hR k hk) hr_norm
        _ ≤ R + (‖f‖ * R + ‖f k₀‖) / cf + 1 := by linarith
    have hFace_comp : IsCompact Face :=
      Metric.isCompact_of_isClosed_isBounded hFace_closed hFace_bdd
    obtain ⟨w, hw_ext⟩ := hFace_comp.extremePoints_nonempty hFace_ne
    have hw_ext_P : w ∈ P.extremePoints ℝ :=
      (ContinuousLinearMap.toExposed.isExposed :
        IsExposed ℝ P Face).isExtreme.extremePoints_subset_extremePoints hw_ext
    exact ⟨w, hw_ext_P, fun p hp ↦ by
      have hw_mem : w ∈ Face := extremePoints_subset hw_ext
      rw [hFace_eq] at hw_mem
      exact le_trans hw_mem.2 (hmin_P p hp)⟩
  obtain ⟨w₀, hw₀, _⟩ := exists_ext_min f₀ ⟨c₀, hc₀_pos, hc₀_le⟩
  have hext_ne : (P.extremePoints ℝ).Nonempty := ⟨w₀, hw₀⟩
  let Q : Set E := convexHull ℝ (P.extremePoints ℝ) + (Set.recessionCone ℝ P : Set E)
  have hQ_sub : Q ⊆ P := by
    rintro _ ⟨k, hk, r, hr, rfl⟩
    rw [hP_decomp]
    exact ⟨k, convexHull_mono (fun _ h ↦ hext_sub h) hk, r, hr, rfl⟩
  have hP_sub_Q : P ⊆ Q := by
    intro x hx
    by_contra hxQ
    have hconvHull_comp : IsCompact (convexHull ℝ (P.extremePoints ℝ)) :=
      hext_fin.isCompact_convexHull (𝕜 := ℝ)
    have hQ_closed : IsClosed Q := by
      simpa [Q, vadd_eq_add] using hCrec_closed.vadd_left_of_isCompact hconvHull_comp
    have hQ_conv : Convex ℝ Q :=
      (convex_convexHull ℝ (P.extremePoints ℝ)).add (Set.recessionCone ℝ P).convex
    obtain ⟨f, u, hfx, huf⟩ := geometric_hahn_banach_point_closed hQ_conv hQ_closed hxQ
    have hf_rec : ∀ r ∈ (Set.recessionCone ℝ P : Set E), 0 ≤ f r := by
      intro r hr
      by_contra hneg
      have hr_neg : f r < 0 := lt_of_not_ge hneg
      let t : ℝ := (u - f w₀ - 1) / f r
      have hq : w₀ + max t 0 • r ∈ Q :=
        ⟨w₀, subset_convexHull ℝ _ hw₀, max t 0 • r, hCrec_smul _ (le_max_right t 0) r hr, rfl⟩
      have hlt := huf (w₀ + max t 0 • r) hq
      rw [map_add, map_smul, smul_eq_mul] at hlt
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht] at hlt
        have hmul : t * f r = u - f w₀ - 1 := div_mul_cancel₀ _ hr_neg.ne
        linarith
      · exfalso
        exact ht (div_nonneg_of_nonpos (by
          have hw0Q : w₀ ∈ Q := ⟨w₀, subset_convexHull ℝ _ hw₀, 0, (Set.recessionCone ℝ P).zero_mem,
            add_zero w₀⟩
          linarith [huf w₀ hw0Q]) hr_neg.le)
    have hdiff_pos : 0 < u - f x := sub_pos.mpr hfx
    obtain ⟨M₀, hM₀⟩ := hconvHull_comp.isBounded.exists_norm_le
    let B : ℝ := |f₀ x| + ‖f₀‖ * max M₀ 0 + 1
    have hB_pos : 0 < B := by positivity
    let δ' : ℝ := (u - f x) / (2 * B)
    have hδ'_pos : 0 < δ' := div_pos hdiff_pos (by positivity)
    let f' : StrongDual ℝ E := f + δ' • f₀
    have hf'_pos : ∀ r ∈ (Set.recessionCone ℝ P : Set E), (δ' * c₀) * ‖r‖ ≤ f' r := by
      intro r hr
      simp only [f', add_apply, smul_apply, smul_eq_mul]
      have h1 := hf_rec r hr
      have h2 := mul_le_mul_of_nonneg_left (hc₀_le r hr) hδ'_pos.le
      linarith
    obtain ⟨w, hw_ext, hw_min⟩ := exists_ext_min f' ⟨δ' * c₀, mul_pos hδ'_pos hc₀_pos, hf'_pos⟩
    have hwQ : w ∈ Q :=
      ⟨w, subset_convexHull ℝ _ hw_ext, 0, (Set.recessionCone ℝ P).zero_mem, add_zero w⟩
    have hfw : u < f w := huf w hwQ
    have hfw_norm : ‖w‖ ≤ max M₀ 0 :=
      (hM₀ w (subset_convexHull ℝ _ hw_ext)).trans (le_max_left M₀ 0)
    have hf₀w : |f₀ w| ≤ ‖f₀‖ * max M₀ 0 :=
      (f₀.le_opNorm w).trans (mul_le_mul_of_nonneg_left hfw_norm (norm_nonneg f₀))
    have hf₀_diff : f₀ x - f₀ w ≤ B := by
      linarith [le_abs_self (f₀ x), neg_abs_le (f₀ w)]
    have h_step : f' x < f' w := by
      simp only [f', add_apply, smul_apply, smul_eq_mul]
      have hδB : δ' * B = (u - f x) / 2 := by
        dsimp [δ']
        field_simp [hB_pos.ne']
      have hδ_mul : δ' * (f₀ x - f₀ w) ≤ (u - f x) / 2 :=
        (mul_le_mul_of_nonneg_left hf₀_diff hδ'_pos.le).trans hδB.le
      linarith
    exact not_le_of_gt h_step (hw_min x hx)
  exact ⟨hext_fin, hext_ne, Subset.antisymm hP_sub_Q hQ_sub⟩

end PolyhedronMinkowskiWeyl

/-! ### Bipolar characterization for finite sets under coupling φ -/

section CouplingBipolar

/-- For any nonempty finite set `S ⊆ ℝ^{q+1}`, the points `y` satisfying `φ(y, y*) ≥ 0` for all
`y*` with `w(y*) ≥ 0` and `φ(s, y*) ≥ 0` (`s ∈ S`) are precisely `convexHull ℝ S + ℝ^{q+1}_+`. -/
theorem setOf_forall_coupling_nonneg_eq_convexHull_add_nonnegOrthant {q : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) :
    {y : EuclideanSpace ℝ (Fin (q + 1)) |
      ∀ yStar : EuclideanSpace ℝ (Fin (q + 1)),
        (∀ i, 0 ≤ dualWeight q yStar i) → (∀ s ∈ S, 0 ≤ coupling q s yStar) →
          0 ≤ coupling q y yStar} =
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (q + 1)))) + nonnegOrthant (q + 1) := by
  let E := EuclideanSpace ℝ (Fin (q + 1))
  let Q : Set E := convexHull ℝ (S : Set E) + nonnegOrthant (q + 1)
  ext y
  constructor
  · intro hy
    by_contra hyQ
    have hQ_conv : Convex ℝ Q :=
      (convex_convexHull ℝ (S : Set E)).add (convex_nonnegOrthant (q + 1))
    have hS_comp : IsCompact (convexHull ℝ (S : Set E)) :=
      S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hQ_closed : IsClosed Q := by
      simpa [Q, vadd_eq_add] using
        (isClosed_nonnegOrthant (q + 1)).vadd_left_of_isCompact hS_comp
    obtain ⟨f, u, hfy, huf⟩ := geometric_hahn_banach_point_closed hQ_conv hQ_closed hyQ
    obtain ⟨s₀, hs₀⟩ := hSne
    have hs₀_hull : s₀ ∈ convexHull ℝ (S : Set E) := subset_convexHull ℝ _ hs₀
    have hf_coord : ∀ i : Fin (q + 1), 0 ≤ f (EuclideanSpace.single i (1 : ℝ)) := by
      intro i
      by_contra hneg
      have hi_neg : f (EuclideanSpace.single i (1 : ℝ)) < 0 := lt_of_not_ge hneg
      let t : ℝ := (u - f s₀ - 1) / f (EuclideanSpace.single i (1 : ℝ))
      have ht_nn : 0 ≤ max t 0 := le_max_right t 0
      have hmem : s₀ + max t 0 • EuclideanSpace.single i (1 : ℝ) ∈ Q := by
        refine ⟨s₀, hs₀_hull, max t 0 • EuclideanSpace.single i (1 : ℝ), ?_, rfl⟩
        refine smul_mem_nonnegOrthant ht_nn fun j ↦ ?_
        simp [PiLp.single_apply]
        split_ifs <;> norm_num
      have hlt := huf _ hmem
      rw [map_add, map_smul, smul_eq_mul] at hlt
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht] at hlt
        have hmul : t * f (EuclideanSpace.single i (1 : ℝ)) = u - f s₀ - 1 :=
          div_mul_cancel₀ _ hi_neg.ne
        linarith
      · have hs₀Q : s₀ ∈ Q := ⟨s₀, hs₀_hull, 0, zero_mem_nonnegOrthant (q + 1), add_zero s₀⟩
        have ht_nn' : 0 ≤ t := div_nonneg_of_nonpos (by linarith [huf s₀ hs₀Q]) hi_neg.le
        exact ht ht_nn'
    let W : ℝ := ∑ i : Fin (q + 1), f (EuclideanSpace.single i (1 : ℝ))
    have hW_pos : 0 < W := by
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hf_coord i
      refine lt_of_le_of_ne hW_nn fun hW0 ↦ ?_
      have hcoord0 : ∀ i : Fin (q + 1), f (EuclideanSpace.single i (1 : ℝ)) = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hf_coord j)).mp hW0.symm i (Finset.mem_univ i)
      have hf0 : ∀ z : E, f z = 0 := fun z ↦ by
        have hdecomp : z = ∑ i : Fin (q + 1), z i • EuclideanSpace.single i (1 : ℝ) := by
          ext j; simp [Pi.single_apply]
        rw [hdecomp, map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [map_smul, hcoord0 i]
      have hs₀Q : s₀ ∈ Q := ⟨s₀, hs₀_hull, 0, zero_mem_nonnegOrthant (q + 1), add_zero s₀⟩
      have := huf s₀ hs₀Q
      rw [hf0 y] at hfy
      rw [hf0 s₀] at this
      linarith
    let yStar : E := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
      (fun i : Fin q ↦ f (EuclideanSpace.single i.castSucc (1 : ℝ)) / W) (u / W))
    have hdw_cast : ∀ i : Fin q,
        dualWeight q yStar i.castSucc = f (EuclideanSpace.single i.castSucc (1 : ℝ)) / W := by
      intro i
      rw [dualWeight_apply_castSucc]
      simp [yStar, Fin.snoc_castSucc]
    have hdw_last :
        dualWeight q yStar (Fin.last q) = f (EuclideanSpace.single (Fin.last q) (1 : ℝ)) / W := by
      rw [dualWeight_apply_last]
      have hsum_cast : ∑ i : Fin q, yStar i.castSucc =
          (∑ i : Fin q, f (EuclideanSpace.single i.castSucc (1 : ℝ))) / W := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [yStar, Fin.snoc_castSucc]
      have hW_eq : W = (∑ i : Fin q, f (EuclideanSpace.single i.castSucc (1 : ℝ))) +
          f (EuclideanSpace.single (Fin.last q) (1 : ℝ)) := by
        dsimp [W]
        exact Fin.sum_univ_castSucc _
      rw [hsum_cast, one_sub_div hW_pos.ne', hW_eq]
      ring
    have hdw_nn : ∀ i : Fin (q + 1), 0 ≤ dualWeight q yStar i := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [hdw_last]; exact div_nonneg (hf_coord (Fin.last q)) hW_pos.le
      · rw [hdw_cast j]; exact div_nonneg (hf_coord j.castSucc) hW_pos.le
    have hcoupling_eq : ∀ z : E, coupling q z yStar = (f z - u) / W := by
      intro z
      rw [coupling_def]
      have hlast_yStar : yStar (Fin.last q) = u / W := by
        simp [yStar, Fin.snoc_last]
      have hfz : f z = ∑ i : Fin (q + 1), z i * f (EuclideanSpace.single i (1 : ℝ)) := by
        have hdecomp : z = ∑ i : Fin (q + 1), z i • EuclideanSpace.single i (1 : ℝ) := by
          ext j; simp [Pi.single_apply]
        conv_lhs => rw [hdecomp, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smul, smul_eq_mul]
      have hinner : ⟪dualWeight q yStar, z⟫ = f z / W := by
        rw [PiLp.inner_apply, Fin.sum_univ_castSucc, hfz, Fin.sum_univ_castSucc, add_div,
          Finset.sum_div]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial, hdw_cast i]
          ring
        · simp only [RCLike.inner_apply, conj_trivial, hdw_last]
          ring
      rw [hinner, hlast_yStar, sub_div]
    have hS_nn : ∀ s ∈ S, 0 ≤ coupling q s yStar := by
      intro s hs
      rw [hcoupling_eq s]
      have hsQ : s ∈ Q :=
        ⟨s, subset_convexHull ℝ _ hs, 0, zero_mem_nonnegOrthant (q + 1), add_zero s⟩
      exact div_nonneg (sub_nonneg.mpr (huf s hsQ).le) hW_pos.le
    have hy_nn := hy yStar hdw_nn hS_nn
    rw [hcoupling_eq y, le_div_iff₀ hW_pos, zero_mul, sub_nonneg] at hy_nn
    linarith
  · rintro ⟨k, hk, r, hr, rfl⟩ yStar hdw_nn hS_nn
    have hk_nn : 0 ≤ coupling q k yStar := by
      have hconv : Convex ℝ {x : E | 0 ≤ coupling q x yStar} := by
        intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        rw [Set.mem_ofPred_eq, coupling_convexCombo_left q x₁ x₂ yStar hab]
        exact add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)
      exact convexHull_min (fun s hs ↦ hS_nn s hs) hconv hk
    rw [coupling_add_vector_left]
    have hr_inner : 0 ≤ ⟪dualWeight q yStar, r⟫ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_nonneg fun i _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]
        exact mul_nonneg (hr i) (hdw_nn i)
    linarith

end CouplingBipolar

end Papers.arxiv_2103_06613
