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

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory
public import PaperLib.Optimization.IntegerProgramming.IntegerHull.ConeDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Order.Antichain

import PaperLib.Algebra.AffineMonoid.Gordan
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.WellQuasiOrder
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Euclidean Lattice Bridges, Polyhedral Cones, and Cutting-Plane Operators

Foundational Euclidean carriers, polyhedral and rational polyhedral characterizations, and
Chvátal–Gomory / general cutting-plane closure operators in Lean with standard axioms for
`arXiv:2106.00295v1`.

## Main declarations

- `intVec`, `ratVec`, `intPointsEuc`, `ratPointsEuc`, `integerHullEuc`: lattice embeddings and
  integer hull in `EuclideanSpace ℝ (Fin n)`.
- `IsRationalPolyhedron`, `IsPolyhedralCone`, `IsRationalPolyhedralCone`: rational polyhedra and
  polyhedral cones with half-space and Minkowski–Weyl characterizations.
- `supportFun`, `erealFloor`, `cgHalfspace`, `rawCGClosure`, `cgClosure`,
  `ofLp_image_cgClosure`, `toLp_image_elemCGClosure`, `IsCGFinitelyGenerated`, `liftCut`,
  `cutNormal`, `cutBound`, `trivialCut`, `cutClosure`, `IsCutFinitelyGenerated`, `cgCutSet`:
  Chvátal–Gomory and general cutting-plane closure operators.

## Source correspondence

Corresponds to `CGclosure_arxiv.tex` (`arXiv:2106.00295v1`),
Sections 1–3 (``, eq. (1), ``, eq. (2)).

## Formalization Notes

In `arXiv:2106.00295v1` (line 142), `rawCGClosure K = ⋂ c : Fin n → ℤ, cgHalfspace K c` need not
lie in `K` for lower-dimensional irrational affine subspaces (e.g. Example 3 on line 928);
`cgClosure K := K ∩ rawCGClosure K` records the standard closure inside `K`, and
`cgClosure_eq_rawCGClosure_of_subset` equates them when `rawCGClosure K ⊆ K`. See
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2106_00295

/-! ### 1. Euclidean coordinate bridges and lattice embeddings -/

/-- Embeds an integer tuple `z : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
def intVec {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))
/-- Definitional unfolding of `intVec`. -/
lemma intVec_def {n : ℕ} (z : Fin n → ℤ) : intVec z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := rfl
/-- Embeds a rational tuple `q : Fin n → ℚ` into `EuclideanSpace ℝ (Fin n)`. -/
def ratVec {n : ℕ} (q : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (q i : ℝ))
/-- Definitional unfolding of `ratVec`. -/
lemma ratVec_def {n : ℕ} (q : Fin n → ℚ) : ratVec q = WithLp.toLp 2 (fun i ↦ (q i : ℝ)) := rfl
/-- The set of integer lattice points $\mathbb{Z}^n$ embedded in `EuclideanSpace ℝ (Fin n)`. -/
def intPointsEuc (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := Set.range intVec
/-- Definitional unfolding of `intPointsEuc`. -/
lemma intPointsEuc_def (n : ℕ) : intPointsEuc n = Set.range intVec := rfl
/-- The set of rational coordinate points $\mathbb{Q}^n$ embedded in `EuclideanSpace ℝ (Fin n)`. -/
def ratPointsEuc (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := Set.range ratVec
/-- Definitional unfolding of `ratPointsEuc`. -/
lemma ratPointsEuc_def (n : ℕ) : ratPointsEuc n = Set.range ratVec := rfl
/-- The integer hull $\mathrm{conv}(K \cap \mathbb{Z}^n)$ in `EuclideanSpace ℝ (Fin n)`. -/
def integerHullEuc {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (K ∩ intPointsEuc n)
/-- Definitional unfolding of `integerHullEuc`. -/
lemma integerHullEuc_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    integerHullEuc K = convexHull ℝ (K ∩ intPointsEuc n) := rfl

/-- Coordinate evaluation of `intVec z` at `i : Fin n`. -/
@[simp, grind =] lemma intVec_ofLp {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    (intVec z).ofLp i = (z i : ℝ) := rfl
/-- Underlying function of `intVec z`. -/
@[simp] lemma ofLp_intVec {n : ℕ} (z : Fin n → ℤ) :
    (intVec z).ofLp = fun i ↦ (z i : ℝ) := rfl
/-- Coordinate evaluation of `ratVec q` at `i : Fin n`. -/
@[simp, grind =] lemma ratVec_ofLp {n : ℕ} (q : Fin n → ℚ) (i : Fin n) :
    (ratVec q).ofLp i = (q i : ℝ) := rfl
/-- Underlying function of `ratVec q`. -/
@[simp] lemma ofLp_ratVec {n : ℕ} (q : Fin n → ℚ) :
    (ratVec q).ofLp = fun i ↦ (q i : ℝ) := rfl

/-- `intVec` is injective. -/
lemma intVec_injective {n : ℕ} : Function.Injective (intVec (n := n)) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) h)
/-- Injectivity iff for `intVec`. -/
@[simp] lemma intVec_inj {n : ℕ} {z₁ z₂ : Fin n → ℤ} : intVec z₁ = intVec z₂ ↔ z₁ = z₂ :=
  intVec_injective.eq_iff
/-- `ratVec` is injective. -/
lemma ratVec_injective {n : ℕ} : Function.Injective (ratVec (n := n)) := fun _ _ h ↦
  funext fun i ↦ Rat.cast_injective (congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) h)
/-- Injectivity iff for `ratVec`. -/
@[simp] lemma ratVec_inj {n : ℕ} {q₁ q₂ : Fin n → ℚ} : ratVec q₁ = ratVec q₂ ↔ q₁ = q₂ :=
  ratVec_injective.eq_iff
/-- Embedding an integer vector via `ℚ` agrees with `intVec`. -/
@[simp] lemma ratVec_intCast {n : ℕ} (z : Fin n → ℤ) :
    ratVec (fun i ↦ (z i : ℚ)) = intVec z := by ext i; simp
/-- `intVec` maps `0` to `0`. -/
@[simp] lemma intVec_zero {n : ℕ} : intVec (0 : Fin n → ℤ) = 0 := by ext i; simp
/-- `intVec` preserves addition. -/
@[simp] lemma intVec_add {n : ℕ} (z₁ z₂ : Fin n → ℤ) :
    intVec (z₁ + z₂) = intVec z₁ + intVec z₂ := by ext i; simp
/-- `intVec` preserves negation. -/
@[simp] lemma intVec_neg {n : ℕ} (z : Fin n → ℤ) : intVec (-z) = -intVec z := by ext i; simp
/-- `intVec` preserves subtraction. -/
@[simp] lemma intVec_sub {n : ℕ} (z₁ z₂ : Fin n → ℤ) :
    intVec (z₁ - z₂) = intVec z₁ - intVec z₂ := by ext i; simp
/-- `intVec` preserves `ℕ`-scaling. -/
lemma intVec_nsmul {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    intVec (k • z) = (k : ℝ) • intVec z := by ext i; simp
/-- `intVec` preserves `ℤ`-scaling. -/
lemma intVec_zsmul {n : ℕ} (k : ℤ) (z : Fin n → ℤ) :
    intVec (k • z) = (k : ℝ) • intVec z := by ext i; simp
/-- `intVec` commutes with finite sums. -/
lemma intVec_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℤ) :
    intVec (∑ j ∈ s, f j) = ∑ j ∈ s, intVec (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, intVec_add, ih, Finset.sum_insert ha]

/-- `ratVec` maps `0` to `0`. -/
@[simp] lemma ratVec_zero {n : ℕ} : ratVec (0 : Fin n → ℚ) = 0 := by ext i; simp
/-- `ratVec` preserves addition. -/
@[simp] lemma ratVec_add {n : ℕ} (q₁ q₂ : Fin n → ℚ) :
    ratVec (q₁ + q₂) = ratVec q₁ + ratVec q₂ := by ext i; simp
/-- `ratVec` preserves negation. -/
@[simp] lemma ratVec_neg {n : ℕ} (q : Fin n → ℚ) : ratVec (-q) = -ratVec q := by ext i; simp
/-- `ratVec` preserves subtraction. -/
@[simp] lemma ratVec_sub {n : ℕ} (q₁ q₂ : Fin n → ℚ) :
    ratVec (q₁ - q₂) = ratVec q₁ - ratVec q₂ := by ext i; simp
/-- `ratVec` preserves `ℚ`-scaling. -/
@[simp] lemma ratVec_smul {n : ℕ} (c : ℚ) (q : Fin n → ℚ) :
    ratVec (c • q) = (c : ℝ) • ratVec q := by ext i; simp

/-- Euclidean inner product with `intVec z` on the left as a coordinate sum. -/
@[simp, grind =] lemma inner_intVec_left {n : ℕ} (z : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪intVec z, x⟫_ℝ = ∑ i : Fin n, (z i : ℝ) * x.ofLp i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
/-- Euclidean inner product with `intVec z` on the right as a coordinate sum. -/
lemma inner_intVec_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℤ) :
    ⟪x, intVec z⟫_ℝ = ∑ i : Fin n, x.ofLp i * (z i : ℝ) := by
  rw [real_inner_comm, inner_intVec_left]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
/-- Euclidean inner product with `ratVec q` on the left as a coordinate sum. -/
@[simp, grind =] lemma inner_ratVec_left {n : ℕ} (q : Fin n → ℚ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪ratVec q, x⟫_ℝ = ∑ i : Fin n, (q i : ℝ) * x.ofLp i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
/-- Euclidean inner product with `ratVec q` on the right as a coordinate sum. -/
lemma inner_ratVec_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (q : Fin n → ℚ) :
    ⟪x, ratVec q⟫_ℝ = ∑ i : Fin n, x.ofLp i * (q i : ℝ) := by
  rw [real_inner_comm, inner_ratVec_left]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Every `intVec z` lies in `intPointsEuc n`. -/
@[simp] lemma intVec_mem_intPointsEuc {n : ℕ} (z : Fin n → ℤ) :
    intVec z ∈ intPointsEuc n := ⟨z, rfl⟩
/-- Every `ratVec q` lies in `ratPointsEuc n`. -/
@[simp] lemma ratVec_mem_ratPointsEuc {n : ℕ} (q : Fin n → ℚ) :
    ratVec q ∈ ratPointsEuc n := ⟨q, rfl⟩
/-- Every integer point in `EuclideanSpace ℝ (Fin n)` is a rational point. -/
lemma intPointsEuc_subset_ratPointsEuc (n : ℕ) : intPointsEuc n ⊆ ratPointsEuc n := by
  rintro _ ⟨z, rfl⟩; exact ⟨fun i ↦ (z i : ℚ), ratVec_intCast z⟩

/-- Membership in `intPointsEuc n` via `intPoints (Fin n)`. -/
@[grind =] lemma mem_intPointsEuc_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ intPointsEuc n ↔ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) x ∈ intPoints (Fin n) := by
  constructor
  · rintro ⟨z, rfl⟩; exact intCast_mem_intPoints z
  · rintro ⟨z, hz⟩; refine ⟨z, ?_⟩; ext i
    exact (congrFun hz i).trans (by simp [WithLp.linearEquiv])
/-- Image of `intPointsEuc n` under `WithLp.ofLp` equals `intPoints (Fin n)`. -/
@[simp] lemma ofLp_image_intPointsEuc (n : ℕ) :
    WithLp.ofLp '' intPointsEuc n = intPoints (Fin n) := by
  ext y; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ mem_intPointsEuc_iff.mp hx,
    fun hy ↦ ⟨WithLp.toLp 2 y, mem_intPointsEuc_iff.mpr hy, rfl⟩⟩
/-- Image of `intPoints (Fin n)` under `WithLp.toLp 2` equals `intPointsEuc n`. -/
@[simp] lemma toLp_image_intPoints (n : ℕ) :
    WithLp.toLp 2 '' intPoints (Fin n) = intPointsEuc n := by
  ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ mem_intPointsEuc_iff.mpr hy,
    fun hx ↦ ⟨x.ofLp, mem_intPointsEuc_iff.mp hx, rfl⟩⟩
/-- Membership in `ratPointsEuc n` via `ratPoints (Fin n)`. -/
@[grind =] lemma mem_ratPointsEuc_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ratPointsEuc n ↔ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) x ∈ ratPoints (Fin n) := by
  constructor
  · rintro ⟨q, rfl⟩; exact ratCast_mem_ratPoints q
  · intro hx; choose q hq using fun i ↦ mem_ratPoints_iff.mp hx i
    refine ⟨q, ?_⟩; ext i; simpa [ratVec_ofLp] using hq i
/-- Image of `ratPointsEuc n` under `WithLp.ofLp` equals `ratPoints (Fin n)`. -/
@[simp] lemma ofLp_image_ratPointsEuc (n : ℕ) :
    WithLp.ofLp '' ratPointsEuc n = ratPoints (Fin n) := by
  ext y; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ mem_ratPointsEuc_iff.mp hx,
    fun hy ↦ ⟨WithLp.toLp 2 y, mem_ratPointsEuc_iff.mpr hy, rfl⟩⟩
/-- Image of `ratPoints (Fin n)` under `WithLp.toLp 2` equals `ratPointsEuc n`. -/
@[simp] lemma toLp_image_ratPoints (n : ℕ) :
    WithLp.toLp 2 '' ratPoints (Fin n) = ratPointsEuc n := by
  ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ mem_ratPointsEuc_iff.mpr hy,
    fun hx ↦ ⟨x.ofLp, mem_ratPointsEuc_iff.mp hx, rfl⟩⟩

/-- `WithLp.ofLp` maps `integerHullEuc K` onto `integerHull (WithLp.ofLp '' K)`. -/
theorem ofLp_image_integerHullEuc {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    WithLp.ofLp '' integerHullEuc K = integerHull (WithLp.ofLp '' K) := by
  let e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ)).toLinearMap
  have himg : WithLp.ofLp '' integerHullEuc K = e '' convexHull ℝ (K ∩ intPointsEuc n) := rfl
  rw [himg, e.image_convexHull]
  congr 1; exact (Set.image_inter (WithLp.ofLp_injective 2)).trans (by rw [ofLp_image_intPointsEuc])

/-- `WithLp.toLp 2` maps `integerHull P` onto `integerHullEuc (WithLp.toLp 2 '' P)`. -/
theorem toLp_image_integerHull {n : ℕ} (P : Set (Fin n → ℝ)) :
    WithLp.toLp 2 '' integerHull P = integerHullEuc (WithLp.toLp 2 '' P) := by
  apply (WithLp.ofLp_injective 2).image_injective
  rw [ofLp_image_integerHullEuc]; simp [Set.image_image]

/-! ### 2. Polyhedra and polyhedral cones in `EuclideanSpace ℝ (Fin n)` -/

private lemma linear_eq_inner_euc {n : ℕ} (f : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ a : EuclideanSpace ℝ (Fin n), ∀ x : EuclideanSpace ℝ (Fin n), f x = ⟪a, x⟫_ℝ := by
  let a : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦ f (WithLp.toLp 2 (Pi.single j 1))
  refine ⟨a, fun x ↦ ?_⟩
  have hx : x = ∑ j : Fin n, x.ofLp j • WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]; rw [map_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]; simp [a]

/-- A subset `P` of `EuclideanSpace ℝ (Fin n)` is a convex polyhedron iff it is cut out by finitely
many closed Euclidean half-spaces `{x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}`. -/
theorem isConvexPolyhedron_euc_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    TauCeti.IsConvexPolyhedron P ↔
      ∃ (k : ℕ) (a : Fin k → EuclideanSpace ℝ (Fin n)) (b : Fin k → ℝ),
        P = {x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} := by
  rw [TauCeti.isConvexPolyhedron_iff]
  constructor
  · rintro ⟨k, g, rfl⟩
    choose a ha using fun i : Fin k ↦ linear_eq_inner_euc (g i).toAffineMap.linear
    refine ⟨k, a, fun i ↦ -g i 0, ?_⟩
    ext x; simp only [Set.mem_ofPred_eq]; refine forall_congr' fun i ↦ ?_
    have heval : g i x = (g i).toAffineMap.linear x + g i 0 := by
      simpa only [ContinuousAffineMap.coe_toAffineMap, vadd_eq_add, add_zero] using
        (g i).toAffineMap.map_vadd 0 x
    rw [heval, ha i x]; constructor <;> intro h <;> linarith
  · rintro ⟨k, a, b, rfl⟩
    let g : Fin k → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun i ↦
      (innerSL ℝ (a i)).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (b i)
    refine ⟨k, g, ?_⟩; ext x; simp [g]

/-- `TauCeti.IsConvexPolyhedron` is preserved under `WithLp.ofLp`. -/
theorem isConvexPolyhedron_ofLp_image_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    TauCeti.IsConvexPolyhedron (WithLp.ofLp '' P) ↔ TauCeti.IsConvexPolyhedron P := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  constructor
  · intro hP
    have hpre := hP.preimage (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).toContinuousAffineMap
    convert hpre using 1
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hyx' : y.ofLp = x.ofLp := funext fun i ↦ congrFun hyx i
      exact WithLp.ofLp_injective 2 hyx' ▸ hy
  · intro hP
    convert hP.preimage (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousAffineMap
      using 1
    ext y; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hy ↦ ⟨WithLp.toLp 2 y, hy, rfl⟩⟩

/-- A subset `P` of `EuclideanSpace ℝ (Fin n)` is a rational polyhedron if its coordinate image
`WithLp.ofLp '' P` is a rational polyhedron with respect to `Fin n → ℤ`. -/
def IsRationalPolyhedron {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) (WithLp.ofLp '' P)
/-- Definitional unfolding of `IsRationalPolyhedron`. -/
lemma isRationalPolyhedron_def {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) :
    IsRationalPolyhedron P =
      TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) (WithLp.ofLp '' P) := rfl

private lemma ofLp_image_eq_halfspacePolyhedron_iff {n k : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} {R : Type*} (cast : R → ℝ)
    (A : Matrix (Fin k) (Fin n) R) (b : Fin k → R) :
    WithLp.ofLp '' P = Matrix.halfspacePolyhedron (A.map cast) (cast ∘ b) ↔
      P = {x | ∀ i, ∑ j : Fin n, cast (A i j) * x.ofLp j ≤ cast (b i)} := by
  constructor
  · intro hP; ext x
    have hmem : x.ofLp ∈ WithLp.ofLp '' P ↔ x ∈ P :=
      ⟨fun ⟨_, hy, hyx⟩ ↦ WithLp.ofLp_injective 2 hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [← hmem, hP, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]; simp [Matrix.mulVec, dotProduct]
  · intro hP; subst hP; ext y
    simp only [Set.mem_image, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Function.comp_apply, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨WithLp.toLp 2 y, hy, rfl⟩⟩

/-- Characterization of `IsRationalPolyhedron` by finitely many rational half-spaces. -/
theorem isRationalPolyhedron_iff_exists_rat_halfspaces {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsRationalPolyhedron P ↔
      ∃ (k : ℕ) (A : Fin k → Fin n → ℚ) (b : Fin k → ℚ),
        P = {x | ∀ i, ⟪ratVec (A i), x⟫_ℝ ≤ (b i : ℝ)} := by
  rw [IsRationalPolyhedron, isRationalPolyhedron_iff_exists_rat_matrix]
  exact ⟨fun ⟨k, A, b, hP⟩ ↦ ⟨k, fun i j ↦ A i j, b, by
    simpa [inner_ratVec_left] using (ofLp_image_eq_halfspacePolyhedron_iff Rat.cast A b).mp hP⟩,
    fun ⟨k, A, b, hP⟩ ↦ ⟨k, Matrix.of A, b, (ofLp_image_eq_halfspacePolyhedron_iff Rat.cast
      (Matrix.of A) b).mpr (by simpa [inner_ratVec_left] using hP)⟩⟩

/-- Characterization of `IsRationalPolyhedron` by finitely many integer half-spaces. -/
theorem isRationalPolyhedron_iff_exists_int_halfspaces {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsRationalPolyhedron P ↔
      ∃ (k : ℕ) (A : Fin k → Fin n → ℤ) (b : Fin k → ℤ),
        P = {x | ∀ i, ⟪intVec (A i), x⟫_ℝ ≤ (b i : ℝ)} := by
  rw [IsRationalPolyhedron, isRationalPolyhedron_iff_exists_int_matrix]
  exact ⟨fun ⟨k, A, b, hP⟩ ↦ ⟨k, fun i j ↦ A i j, b, by
    simpa [inner_intVec_left] using (ofLp_image_eq_halfspacePolyhedron_iff Int.cast A b).mp hP⟩,
    fun ⟨k, A, b, hP⟩ ↦ ⟨k, Matrix.of A, b, (ofLp_image_eq_halfspacePolyhedron_iff Int.cast
      (Matrix.of A) b).mpr (by simpa [inner_intVec_left] using hP)⟩⟩

/-- The whole space `EuclideanSpace ℝ (Fin n)` is a rational polyhedron. -/
@[simp] theorem IsRationalPolyhedron.univ {n : ℕ} :
    IsRationalPolyhedron (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [IsRationalPolyhedron, Set.image_univ, (WithLp.ofLp_surjective 2).range_eq]
  exact TauCeti.IsRationalPolyhedron.univ (Pi.isIntegralLatticeInt (Fin n))
/-- The empty set in `EuclideanSpace ℝ (Fin n)` is a rational polyhedron. -/
@[simp] theorem IsRationalPolyhedron.empty {n : ℕ} :
    IsRationalPolyhedron (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [IsRationalPolyhedron, Set.image_empty]
  exact TauCeti.IsRationalPolyhedron.empty (Pi.isIntegralLatticeInt (Fin n))
/-- Every rational polyhedron is a convex polyhedron. -/
theorem IsRationalPolyhedron.isConvexPolyhedron {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsRationalPolyhedron P) : TauCeti.IsConvexPolyhedron P :=
  isConvexPolyhedron_ofLp_image_iff.mp hP.isRationalNormalPolyhedron.isConvexPolyhedron
/-- Every rational polyhedron is closed. -/
theorem IsRationalPolyhedron.isClosed {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsRationalPolyhedron P) : IsClosed P := hP.isConvexPolyhedron.isClosed
/-- Every rational polyhedron is convex. -/
theorem IsRationalPolyhedron.convex {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsRationalPolyhedron P) : Convex ℝ P := hP.isConvexPolyhedron.convex

/-- Binary intersection of rational polyhedra is a rational polyhedron. -/
theorem IsRationalPolyhedron.inter {n : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsRationalPolyhedron P) (hQ : IsRationalPolyhedron Q) :
    IsRationalPolyhedron (P ∩ Q) := by
  rw [IsRationalPolyhedron, Set.image_inter (WithLp.ofLp_injective 2)]
  exact TauCeti.IsRationalPolyhedron.inter hP hQ

/-- Finite intersection over a `Finset` of rational polyhedra is a rational polyhedron. -/
theorem IsRationalPolyhedron.biInter {n : ℕ} {ι : Type*} (s : Finset ι)
    {P : ι → Set (EuclideanSpace ℝ (Fin n))} (hP : ∀ i ∈ s, IsRationalPolyhedron (P i)) :
    IsRationalPolyhedron (⋂ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hP a (Finset.mem_insert_self a s)).inter
      (ih fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))

/-- Finite indexed intersection of rational polyhedra is a rational polyhedron. -/
theorem IsRationalPolyhedron.iInter {n : ℕ} {ι : Type*} [Finite ι]
    {P : ι → Set (EuclideanSpace ℝ (Fin n))} (hP : ∀ i, IsRationalPolyhedron (P i)) :
    IsRationalPolyhedron (⋂ i, P i) := by
  classical
  let _ := Fintype.ofFinite ι; simpa using IsRationalPolyhedron.biInter Finset.univ fun i _ ↦ hP i

private lemma ofLp_image_hull_euc {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    WithLp.ofLp '' (PointedCone.hull ℝ S : Set (EuclideanSpace ℝ (Fin n))) =
      (PointedCone.hull ℝ (WithLp.ofLp '' S) : Set (Fin n → ℝ)) := by
  let e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ)).toLinearMap
  have h := congrArg (fun C : Submodule (Nonneg ℝ) (Fin n → ℝ) ↦ (C : Set (Fin n → ℝ)))
    (Submodule.map_span (e.restrictScalars (Nonneg ℝ)) S)
  simpa [PointedCone.hull, e] using h

private lemma ofLp_image_conv_add_cone {n : ℕ} (V R : Finset (EuclideanSpace ℝ (Fin n))) :
    WithLp.ofLp '' (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
      (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n)))) =
      convexHull ℝ ((V.image WithLp.ofLp : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) +
        (PointedCone.hull ℝ ((R.image WithLp.ofLp : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) :
          Set (Fin n → ℝ)) := by
  let e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ)).toLinearMap
  have h0 : WithLp.ofLp '' (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
      (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n)))) =
      e '' convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
        e '' (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) := Set.image_add e
  have hV : e '' convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) =
      convexHull ℝ ((V.image WithLp.ofLp : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    rw [e.image_convexHull]; congr 1; ext y; simp [e]
  have hR : e '' (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) =
      (PointedCone.hull ℝ ((R.image WithLp.ofLp : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) :
        Set (Fin n → ℝ)) := by
    have h1 := ofLp_image_hull_euc (R : Set (EuclideanSpace ℝ (Fin n)))
    simpa [Finset.coe_image, e] using h1
  rw [h0, hV, hR]

/-- Forward rational affine Minkowski–Weyl decomposition on `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_finset_conv_add_cone_of_isRationalPolyhedron_euc {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsRationalPolyhedron P) (hne : P.Nonempty) :
    ∃ V R : Finset (EuclideanSpace ℝ (Fin n)),
      V.Nonempty ∧ (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ ratPointsEuc n ∧
      (R : Set (EuclideanSpace ℝ (Fin n))) ⊆ intPointsEuc n ∧
      P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
        (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) ∧
      (Set.recessionCone ℝ P : Set (EuclideanSpace ℝ (Fin n))) =
        (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  obtain ⟨V₀, R₀, hV₀ne, hV₀_rat, hR₀_int, hP₀_eq, hrec₀_eq⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron hP (hne.image WithLp.ofLp)
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let V : Finset (EuclideanSpace ℝ (Fin n)) := V₀.image e.symm
  let R : Finset (EuclideanSpace ℝ (Fin n)) := R₀.image e.symm
  have hV_img : V.image WithLp.ofLp = V₀ := by ext y; simp [V, e]
  have hR_img : R.image WithLp.ofLp = R₀ := by ext y; simp [R, e]
  have hR_set : (R₀ : Set (Fin n → ℝ)) = WithLp.ofLp '' (R : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y; simp [R, e]
  refine ⟨V, R, hV₀ne.image _, ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact mem_ratPointsEuc_iff.mpr (by simpa [e] using hV₀_rat hv)
  · intro x hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact mem_intPointsEuc_iff.mpr (by simpa [e] using hR₀_int hr)
  · apply (WithLp.ofLp_injective 2).image_injective
    rw [ofLp_image_conv_add_cone, hV_img, hR_img, hP₀_eq]
  · have hcoe_rec : (Set.recessionCone ℝ (WithLp.ofLp '' P) : Set (Fin n → ℝ)) =
        WithLp.ofLp '' (Set.recessionCone ℝ P : Set (EuclideanSpace ℝ (Fin n))) :=
      congrArg (fun C : PointedCone ℝ (Fin n → ℝ) ↦ (C : Set (Fin n → ℝ)))
        (AffineEquiv.recessionCone_image e.toAffineEquiv P)
    apply (WithLp.ofLp_injective 2).image_injective
    rw [← hcoe_rec, hrec₀_eq, hR_set, ← ofLp_image_hull_euc]

/-- Converse rational affine Minkowski–Weyl theorem on `EuclideanSpace ℝ (Fin n)`. -/
theorem isRationalPolyhedron_convexHull_add_cone_euc {n : ℕ}
    {V R : Finset (EuclideanSpace ℝ (Fin n))} (hV : (V : Set _) ⊆ ratPointsEuc n)
    (hR : (R : Set _) ⊆ ratPointsEuc n) :
    IsRationalPolyhedron
      (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
        (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  rw [IsRationalPolyhedron, ofLp_image_conv_add_cone]
  refine isRationalPolyhedron_convexHull_add_cone ?_ ?_
  · intro y hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact mem_ratPointsEuc_iff.mp (hV (Finset.mem_coe.mpr hv))
  · intro y hy; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact mem_ratPointsEuc_iff.mp (hR (Finset.mem_coe.mpr hr))

/-- Recession cone of `convexHull ℝ V + PointedCone.hull ℝ R` in `EuclideanSpace ℝ (Fin n)`. -/
theorem recessionCone_convexHull_add_cone_euc {n : ℕ}
    {V R : Finset (EuclideanSpace ℝ (Fin n))} (hVne : V.Nonempty)
    (hV : (V : Set _) ⊆ ratPointsEuc n) (hR : (R : Set _) ⊆ ratPointsEuc n) :
    (Set.recessionCone ℝ
      (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
        (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n)))) : Set (EuclideanSpace ℝ (Fin n))) =
      (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hrec₀ := recessionCone_convexHull_add_cone (hVne.image WithLp.ofLp)
    (fun y hy ↦ by obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
                   exact mem_ratPointsEuc_iff.mp (hV (Finset.mem_coe.mpr hv)))
    (fun y hy ↦ by obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
                   exact mem_ratPointsEuc_iff.mp (hR (Finset.mem_coe.mpr hr)))
  have h1 := congrArg (fun C : PointedCone ℝ (Fin n → ℝ) ↦ (C : Set (Fin n → ℝ)))
    (AffineEquiv.recessionCone_image e.toAffineEquiv
      (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
        (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n)))))
  have h2 : (Set.recessionCone ℝ (WithLp.ofLp ''
      (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
        (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))))) : Set (Fin n → ℝ)) =
      WithLp.ofLp '' (Set.recessionCone ℝ
        (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
          (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n)))) : Set (EuclideanSpace ℝ (Fin n))) := h1
  rw [ofLp_image_conv_add_cone] at h2
  have hR_img : R.image (fun r ↦ e r) = R.image WithLp.ofLp := rfl
  rw [hR_img] at hrec₀
  apply (WithLp.ofLp_injective 2).image_injective
  rw [← h2, hrec₀, ofLp_image_hull_euc, Finset.coe_image]

/-- A pointed cone `C` in `EuclideanSpace ℝ (Fin n)` is polyhedral if it is finitely generated. -/
def IsPolyhedralCone {n : ℕ} (C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) : Prop := C.FG
/-- Definitional unfolding of `IsPolyhedralCone`. -/
lemma isPolyhedralCone_def {n : ℕ} (C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) :
    IsPolyhedralCone C = C.FG := rfl

/-- A pointed cone `C` is polyhedral iff its carrier is cut out by finitely many homogeneous
half-spaces `{x | ∀ i, ⟪a i, x⟫_ℝ ≤ 0}`. -/
theorem isPolyhedralCone_iff_exists_halfspaces {n : ℕ}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} :
    IsPolyhedralCone C ↔
      ∃ (k : ℕ) (a : Fin k → EuclideanSpace ℝ (Fin n)),
        (C : Set (EuclideanSpace ℝ (Fin n))) = {x | ∀ i, ⟪a i, x⟫_ℝ ≤ 0} := by
  classical
  rw [IsPolyhedralCone, PointedCone.fg_iff_dualFG]
  constructor
  · rintro ⟨s, hs⟩
    let e : Fin s.card ≃ s := s.equivFin.symm
    let a : Fin s.card → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ Classical.choose (linear_eq_inner_euc (-(e i).1))
    have ha (i : Fin s.card) (x : EuclideanSpace ℝ (Fin n)) : -(e i).1 x = ⟪a i, x⟫_ℝ :=
      Classical.choose_spec (linear_eq_inner_euc (-(e i).1)) x
    refine ⟨s.card, a, ?_⟩
    ext x
    have hx : x ∈ C ↔ x ∈ PointedCone.dual LinearMap.id (s : Set (Module.Dual ℝ _)) := by rw [hs]
    rw [SetLike.mem_coe, hx, PointedCone.mem_dual]
    simp only [Finset.mem_coe, LinearMap.id_apply, Set.mem_ofPred_eq]
    refine ⟨fun hx' i ↦ ?_, fun hx' f hf ↦ ?_⟩
    · have h0 := hx' (e i).2; have hlin := ha i x
      change -(e i).1 x = ⟪a i, x⟫_ℝ at hlin; linarith
    · have hle := hx' (e.symm ⟨f, hf⟩); have hlin := ha (e.symm ⟨f, hf⟩) x
      rw [Equiv.apply_symm_apply] at hlin; change -f x = ⟪a _, x⟫_ℝ at hlin; linarith
  · rintro ⟨k, a, hC⟩
    let s : Finset (Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) :=
      Finset.univ.image fun i : Fin k ↦
        -(innerSL ℝ (a i) : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)))
    refine ⟨s, ?_⟩; ext x
    have hxC : x ∈ C ↔ ∀ i : Fin k, ⟪a i, x⟫_ℝ ≤ 0 := by simpa using congrArg (x ∈ ·) hC
    change x ∈ PointedCone.dual LinearMap.id (s : Set (Module.Dual ℝ _)) ↔ x ∈ C
    rw [PointedCone.mem_dual, hxC]; simp [s]

/-- Every polyhedral cone in `EuclideanSpace ℝ (Fin n)` is closed. -/
theorem IsPolyhedralCone.isClosed {n : ℕ}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hC : IsPolyhedralCone C) :
    IsClosed (C : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨k, a, ha⟩ := isPolyhedralCone_iff_exists_halfspaces.mp hC
  rw [ha, show {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin k, ⟪a i, x⟫_ℝ ≤ 0} =
    ⋂ i : Fin k, {x : EuclideanSpace ℝ (Fin n) | ⟪a i, x⟫_ℝ ≤ 0} by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- A pointed cone `C` in `EuclideanSpace ℝ (Fin n)` is a rational polyhedral cone if it is the
conic hull of finitely many rational vectors. -/
def IsRationalPolyhedralCone {n : ℕ} (C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ R : Finset (EuclideanSpace ℝ (Fin n)),
    (R : Set (EuclideanSpace ℝ (Fin n))) ⊆ ratPointsEuc n ∧
      PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) = C
/-- Definitional unfolding of `IsRationalPolyhedralCone`. -/
lemma isRationalPolyhedralCone_def {n : ℕ} (C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) :
    IsRationalPolyhedralCone C =
      (∃ R : Finset (EuclideanSpace ℝ (Fin n)),
        (R : Set (EuclideanSpace ℝ (Fin n))) ⊆ ratPointsEuc n ∧
          PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) = C) := rfl

private lemma clear_ratVec_denoms {n : ℕ} (q : Fin n → ℚ) :
    ∃ (d : ℕ) (z : Fin n → ℤ), 0 < d ∧ intVec z = (d : ℝ) • ratVec q := by
  let d : ℕ := ∏ j : Fin n, (q j).den
  have hd_pos : 0 < d := Finset.prod_pos fun j _ ↦ (q j).den_pos
  let z : Fin n → ℤ := fun j ↦ (q j).num * ((d / (q j).den : ℕ) : ℤ)
  refine ⟨d, z, hd_pos, ?_⟩; ext j
  have hmul : (q j).den * (d / (q j).den) = d :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hqnum : ((q j).num : ℚ) = q j * ((q j).den : ℚ) := by
    rw [← div_mul_cancel₀ ((q j).num : ℚ) (Nat.cast_ne_zero.mpr (q j).den_ne_zero), Rat.num_div_den]
  have hrat : (z j : ℚ) = (d : ℚ) * q j := by
    dsimp only [z]; push_cast
    calc ((q j).num : ℚ) * ((d / (q j).den : ℕ) : ℚ)
        = (q j * ((q j).den : ℚ)) * ((d / (q j).den : ℕ) : ℚ) := by rw [hqnum]
      _ = q j * ((q j).den * (d / (q j).den) : ℕ) := by push_cast; ring
      _ = (d : ℚ) * q j := by rw [hmul, mul_comm]
  simpa using congrArg (Rat.cast : ℚ → ℝ) hrat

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

/-- Every rational polyhedral cone is generated by finitely many integer vectors. -/
theorem isRationalPolyhedralCone_iff_int_generators {n : ℕ}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} :
    IsRationalPolyhedralCone C ↔
      ∃ R : Finset (EuclideanSpace ℝ (Fin n)),
        (R : Set (EuclideanSpace ℝ (Fin n))) ⊆ intPointsEuc n ∧
          PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) = C := by
  classical
  constructor
  · rintro ⟨R, hR, rfl⟩
    choose q hq using fun r : R ↦ hR r.2
    choose d z hd hclear using fun r : R ↦ clear_ratVec_denoms (q r)
    let R' : Finset (EuclideanSpace ℝ (Fin n)) := R.attach.image fun r ↦ intVec (z r)
    refine ⟨R', fun x hx ↦ ?_, ?_⟩
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx; exact intVec_mem_intPointsEuc _
    · have himg₁ : (R' : Set (EuclideanSpace ℝ (Fin n))) =
          (fun r : R ↦ (d r : ℝ) • r.1) '' (Finset.univ : Finset R) := by
        rw [Finset.coe_image, Finset.coe_attach, Set.image_univ]
        ext x; simp [hclear, hq]
      have himg₂ : (Subtype.val '' ((Finset.univ : Finset R) : Set R)) =
          (R : Set (EuclideanSpace ℝ (Fin n))) := by ext x; simp
      rw [himg₁, hull_image_pos_smul_euc Finset.univ Subtype.val (fun r ↦ (d r : ℝ))
        (fun r _ ↦ Nat.cast_pos.mpr (hd r)), himg₂]
  · rintro ⟨R, hR, rfl⟩; exact ⟨R, hR.trans (intPointsEuc_subset_ratPointsEuc n), rfl⟩

/-- Characterization of `IsRationalPolyhedralCone` by finitely many rational homogeneous
half-spaces `{x | ∀ i, ⟪ratVec (A i), x⟫_ℝ ≤ 0}`. -/
theorem isRationalPolyhedralCone_iff_exists_rat_halfspaces {n : ℕ}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} :
    IsRationalPolyhedralCone C ↔
      ∃ (k : ℕ) (A : Fin k → Fin n → ℚ),
        (C : Set (EuclideanSpace ℝ (Fin n))) = {x | ∀ i, ⟪ratVec (A i), x⟫_ℝ ≤ 0} := by
  classical
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hmem (S : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
      e x ∈ WithLp.ofLp '' S ↔ x ∈ S :=
    ⟨fun ⟨_, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  constructor
  · rintro ⟨R, hR, rfl⟩
    choose q hq using fun r : R ↦ hR r.2
    obtain ⟨k, H, _, hH_real⟩ := exists_rat_matrix_pointedCone_hull_eq (Finset.univ.image q)
    refine ⟨k, fun i j ↦ H i j, ?_⟩
    have himg : ((fun g : Fin n → ℚ ↦ fun j ↦ (g j : ℝ)) ''
        ((Finset.univ.image q : Finset (Fin n → ℚ)) : Set (Fin n → ℚ))) =
        WithLp.ofLp '' (R : Set (EuclideanSpace ℝ (Fin n))) := by
      ext y
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range, Set.mem_image]
      refine ⟨fun ⟨_, ⟨r, rfl⟩, h⟩ ↦ ⟨r.1, r.2, by rw [← hq r]; exact h⟩, fun ⟨x, hx, h⟩ ↦ ?_⟩
      refine ⟨q ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, funext fun j ↦ ?_⟩
      simpa [← h] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) (hq ⟨x, hx⟩)
    ext x
    have hm := hmem (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) : Set _) x
    rw [ofLp_image_hull_euc, ← himg, hH_real] at hm
    change x ∈ (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) : Set _) ↔ _
    rw [← hm]; simp [Matrix.mulVec, dotProduct, Pi.le_def, e]
  · rintro ⟨k, A, hC⟩
    obtain ⟨G, _, hG_real⟩ := exists_finset_int_pointedCone_hull_eq (Matrix.of A)
    let R : Finset (EuclideanSpace ℝ (Fin n)) := G.image intVec
    refine ⟨R, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
      exact intPointsEuc_subset_ratPointsEuc n (intVec_mem_intPointsEuc g)
    · have himg : WithLp.ofLp '' (R : Set (EuclideanSpace ℝ (Fin n))) =
          (fun g : Fin n → ℤ ↦ fun j ↦ (g j : ℝ)) '' (G : Set (Fin n → ℤ)) := by
        ext y; simp only [R, Finset.coe_image, Set.mem_image]
        exact ⟨fun ⟨_, ⟨g, hg, rfl⟩, h⟩ ↦ ⟨g, hg, h⟩, fun ⟨g, hg, h⟩ ↦ ⟨intVec g, ⟨g, hg, rfl⟩, h⟩⟩
      ext x
      have hxC : x ∈ C ↔ ∀ i, ⟪ratVec (A i), x⟫_ℝ ≤ 0 := by simpa using congrArg (x ∈ ·) hC
      have hm := hmem (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) : Set _) x
      rw [ofLp_image_hull_euc, himg, ← hG_real] at hm
      change x ∈ (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) : Set _) ↔ x ∈ C
      rw [hxC, ← hm]; simp [Matrix.mulVec, dotProduct, Pi.le_def, e]

/-- Characterization of `IsRationalPolyhedralCone` by finitely many integer homogeneous
half-spaces `{x | ∀ i, ⟪intVec (A i), x⟫_ℝ ≤ 0}`. -/
theorem isRationalPolyhedralCone_iff_exists_int_halfspaces {n : ℕ}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} :
    IsRationalPolyhedralCone C ↔
      ∃ (k : ℕ) (A : Fin k → Fin n → ℤ),
        (C : Set (EuclideanSpace ℝ (Fin n))) = {x | ∀ i, ⟪intVec (A i), x⟫_ℝ ≤ 0} := by
  rw [isRationalPolyhedralCone_iff_exists_rat_halfspaces]
  constructor
  · rintro ⟨k, A, hC⟩; choose d A' hd hA' using fun i ↦ clear_ratVec_denoms (A i)
    refine ⟨k, A', hC.trans ?_⟩; ext x; simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_; rw [hA' i, real_inner_smul_left]
    have hd_pos : (0 : ℝ) < d i := Nat.cast_pos.mpr (hd i)
    exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hd_pos.le h,
      fun h ↦ nonpos_of_mul_nonpos_right h hd_pos⟩
  · rintro ⟨k, A, hC⟩; refine ⟨k, fun i j ↦ (A i j : ℚ), hC.trans ?_⟩; ext x; simp [ratVec_intCast]

/-- Every rational polyhedral cone is a polyhedral cone. -/
theorem IsRationalPolyhedralCone.isPolyhedralCone {n : ℕ}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hC : IsRationalPolyhedralCone C) :
    IsPolyhedralCone C := by obtain ⟨R, _, rfl⟩ := hC; exact Submodule.fg_span R.finite_toSet
/-- Every rational polyhedral cone is closed. -/
theorem IsRationalPolyhedralCone.isClosed {n : ℕ}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hC : IsRationalPolyhedralCone C) :
    IsClosed (C : Set (EuclideanSpace ℝ (Fin n))) := hC.isPolyhedralCone.isClosed

/-! ### 3. Support function, Chvátal–Gomory closure, and lifted cut space -/

/-- Support function $\sigma_K(c) = \sup_{x \in K} \langle c, x \rangle$ valued in `EReal`. -/
def supportFun {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) : EReal := sSup ((fun x ↦ (⟪c, x⟫_ℝ : EReal)) '' K)
/-- Definitional unfolding of `supportFun`. -/
lemma supportFun_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) :
    supportFun K c = sSup ((fun x ↦ (⟪c, x⟫_ℝ : EReal)) '' K) := rfl
/-- The support function of the empty set is `⊥`. -/
@[simp] lemma supportFun_empty {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    supportFun (∅ : Set (EuclideanSpace ℝ (Fin n))) c = ⊥ := by simp [supportFun]
/-- Every point `x ∈ K` gives a lower bound `⟪c, x⟫_ℝ ≤ supportFun K c`. -/
lemma le_supportFun {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {c x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) : (⟪c, x⟫_ℝ : EReal) ≤ supportFun K c :=
  le_sSup ⟨x, hx, rfl⟩
/-- `supportFun K c ≤ β` holds iff every `x ∈ K` satisfies `(⟪c, x⟫_ℝ : EReal) ≤ β`. -/
lemma supportFun_le_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {β : EReal} :
    supportFun K c ≤ β ↔ ∀ x ∈ K, (⟪c, x⟫_ℝ : EReal) ≤ β := by
  rw [supportFun, sSup_le_iff]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hx'⟩ ↦ hx' ▸ h x hx⟩
/-- `supportFun` is monotone in the set `K`. -/
lemma supportFun_mono {n : ℕ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))} (h : K₁ ⊆ K₂)
    (c : EuclideanSpace ℝ (Fin n)) : supportFun K₁ c ≤ supportFun K₂ c :=
  sSup_le_sSup (Set.image_mono h)
/-- `supportFun` of `0` on a nonempty set is `0`. -/
@[simp] lemma supportFun_zero_of_nonempty {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : K.Nonempty) : supportFun K 0 = 0 := by
  apply le_antisymm
  · rw [supportFun_le_iff]; intro x _; simp
  · obtain ⟨x, hx⟩ := hne; simpa using le_supportFun (c := (0 : EuclideanSpace ℝ (Fin n))) hx

private lemma ereal_coe_mul_le_mul_of_pos {t : ℝ} (ht : 0 < t) {a b : EReal} (hab : a ≤ b) :
    (t : EReal) * a ≤ (t : EReal) * b := by
  induction a with
  | bot => simp [EReal.coe_mul_bot_of_pos ht]
  | coe a =>
    induction b with
    | bot => exact absurd hab (EReal.bot_lt_coe a).not_ge
    | coe b =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) ht.le
    | top => simp [EReal.coe_mul_top_of_pos ht]
  | top => have hb : b = ⊤ := top_le_iff.mp hab; subst hb; rfl

/-- Positive homogeneity of `supportFun` for positive real scalars. -/
lemma supportFun_smul_of_pos {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    {t : ℝ} (ht : 0 < t) (c : EuclideanSpace ℝ (Fin n)) :
    supportFun K (t • c) = (t : EReal) * supportFun K c := by
  apply le_antisymm
  · rw [supportFun_le_iff]; intro x hx; rw [real_inner_smul_left, EReal.coe_mul]
    exact ereal_coe_mul_le_mul_of_pos ht (le_supportFun hx)
  · have hm : ∀ {a b : EReal}, (t : EReal) * a ≤ b ↔ a ≤ ((t⁻¹ : ℝ) : EReal) * b := fun {a b} ↦ by
      constructor <;> intro h
      · have h1 := ereal_coe_mul_le_mul_of_pos (inv_pos.mpr ht) h
        rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht.ne', EReal.coe_one, one_mul] at h1
      · have h1 := ereal_coe_mul_le_mul_of_pos ht h
        rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht.ne', EReal.coe_one, one_mul] at h1
    rw [hm, supportFun_le_iff]; intro x hx
    have hm' := ereal_coe_mul_le_mul_of_pos (inv_pos.mpr ht) (le_supportFun (c := t • c) hx)
    rwa [real_inner_smul_left, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hm'

/-- `supportFun K c = (r : EReal)` holds iff `K` is nonempty, `⟪c, ·⟫_ℝ '' K` is bounded above,
and `sSup ((⟪c, ·⟫_ℝ) '' K) = r`. -/
lemma supportFun_eq_coe_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    supportFun K c = (r : EReal) ↔
      K.Nonempty ∧ BddAbove ((fun x ↦ ⟪c, x⟫_ℝ) '' K) ∧
        sSup ((fun x ↦ ⟪c, x⟫_ℝ) '' K) = r := by
  constructor
  · intro hr
    have hne : K.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h; simp at hr
    have hbdd : BddAbove ((fun x ↦ ⟪c, x⟫_ℝ) '' K) :=
      ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mp ((le_supportFun hx).trans_eq hr)⟩
    refine ⟨hne, hbdd, le_antisymm (csSup_le (hne.image _) ?_) ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mp ((le_supportFun hx).trans_eq hr)
    · have hs : supportFun K c ≤ ((sSup ((fun x ↦ ⟪c, x⟫_ℝ) '' K) : ℝ) : EReal) :=
        supportFun_le_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)
      rw [hr] at hs; exact EReal.coe_le_coe_iff.mp hs
  · rintro ⟨hne, ⟨M, hM⟩, hsup⟩
    have htop : supportFun K c ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M)
      (supportFun_le_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr (hM ⟨y, hy, rfl⟩))
    have hbot : supportFun K c ≠ ⊥ := by
      obtain ⟨x₀, hx₀⟩ := hne; exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_supportFun hx₀)
    apply le_antisymm
    · rw [supportFun_le_iff, ← hsup]
      exact fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup ⟨M, hM⟩ ⟨x, hx, rfl⟩)
    · rw [← hsup]
      have hreal : sSup ((fun x ↦ ⟪c, x⟫_ℝ) '' K) ≤ (supportFun K c).toReal :=
        csSup_le (hne.image _) fun _ ⟨x, hx, hx'⟩ ↦
          hx' ▸ EReal.toReal_le_toReal (le_supportFun hx) (EReal.coe_ne_bot _) htop
      simpa [EReal.coe_toReal htop hbot] using EReal.coe_le_coe_iff.mpr hreal

/-- An inequality `⟪c, x⟫_ℝ ≤ β` is valid for `K` if every `x ∈ K` satisfies `⟪c, x⟫_ℝ ≤ β`. -/
def IsValidInequality {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (β : ℝ) : Prop := ∀ x ∈ K, ⟪c, x⟫_ℝ ≤ β
/-- Definitional unfolding of `IsValidInequality`. -/
lemma isValidInequality_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    IsValidInequality K c β = (∀ x ∈ K, ⟪c, x⟫_ℝ ≤ β) := rfl
/-- `IsValidInequality K c β` holds iff `supportFun K c ≤ (β : EReal)`. -/
theorem isValidInequality_iff_supportFun_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {β : ℝ} :
    IsValidInequality K c β ↔ supportFun K c ≤ (β : EReal) := by
  rw [IsValidInequality, supportFun_le_iff]; simp only [EReal.coe_le_coe_iff]

/-- Extended-real floor sending `⊥ ↦ ⊥`, `⊤ ↦ ⊤`, and `(r : ℝ) ↦ (⌊r⌋ : EReal)`. -/
def erealFloor (z : EReal) : EReal := EReal.rec ⊥ (fun r : ℝ ↦ ((⌊r⌋ : ℝ) : EReal)) ⊤ z
/-- `erealFloor ⊥ = ⊥`. -/
@[simp] lemma erealFloor_bot : erealFloor ⊥ = ⊥ := rfl
/-- `erealFloor ⊤ = ⊤`. -/
@[simp] lemma erealFloor_top : erealFloor ⊤ = ⊤ := rfl
/-- `erealFloor (r : EReal) = ((⌊r⌋ : ℝ) : EReal)`. -/
@[simp] lemma erealFloor_coe (r : ℝ) : erealFloor (r : EReal) = ((⌊r⌋ : ℝ) : EReal) := rfl
/-- `erealFloor z ≤ z` for all `z : EReal`. -/
lemma erealFloor_le_self (z : EReal) : erealFloor z ≤ z := by
  induction z with
  | bot => simp
  | coe r => simpa [erealFloor_coe] using Int.floor_le r
  | top => simp
/-- `erealFloor` is monotone on `EReal`. -/
lemma erealFloor_mono : Monotone erealFloor := by
  intro a b hab; induction a <;> induction b <;> simp_all [Int.floor_le_floor]

/-- Chvátal–Gomory half-space associated with an integer normal vector `c : Fin n → ℤ`. -/
def cgHalfspace {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (c : Fin n → ℤ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (⟪intVec c, x⟫_ℝ : EReal) ≤ erealFloor (supportFun K (intVec c))}
/-- Definitional unfolding of `cgHalfspace`. -/
lemma cgHalfspace_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (c : Fin n → ℤ) :
    cgHalfspace K c =
      {x | (⟪intVec c, x⟫_ℝ : EReal) ≤ erealFloor (supportFun K (intVec c))} := rfl

/-- The literal un-intersected intersection of all Chvátal–Gomory half-spaces of `K`. -/
def rawCGClosure {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ c : Fin n → ℤ, cgHalfspace K c
/-- Definitional unfolding of `rawCGClosure`. -/
lemma rawCGClosure_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    rawCGClosure K = ⋂ c : Fin n → ℤ, cgHalfspace K c := rfl

/-- The Chvátal–Gomory closure
`cgClosure K = K ∩ rawCGClosure K`. -/
def cgClosure {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  K ∩ rawCGClosure K
/-- Definitional unfolding of `cgClosure`. -/
lemma cgClosure_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    cgClosure K = K ∩ rawCGClosure K := rfl
/-- Every point of `cgClosure K` belongs to `K`. -/
lemma cgClosure_subset {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : cgClosure K ⊆ K :=
  Set.inter_subset_left

/-- Each Chvátal–Gomory half-space is closed. -/
theorem isClosed_cgHalfspace {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (c : Fin n → ℤ) :
    IsClosed (cgHalfspace K c) := by
  rw [cgHalfspace]
  cases h : erealFloor (supportFun K (intVec c)) with
  | bot =>
    rw [show {x : EuclideanSpace ℝ (Fin n) | (⟪intVec c, x⟫_ℝ : EReal) ≤ ⊥} = ∅ by ext x; simp]
    exact isClosed_empty
  | coe r =>
    rw [show {x : EuclideanSpace ℝ (Fin n) | (⟪intVec c, x⟫_ℝ : EReal) ≤ (r : EReal)} =
      {x | ⟪intVec c, x⟫_ℝ ≤ r} by ext x; simp]
    exact isClosed_le (continuous_const.inner continuous_id) continuous_const
  | top =>
    rw [show {x : EuclideanSpace ℝ (Fin n) | (⟪intVec c, x⟫_ℝ : EReal) ≤ ⊤} = Set.univ by
      ext x; simp]
    exact isClosed_univ

/-- Every Chvátal–Gomory half-space is convex. -/
theorem convex_cgHalfspace {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (c : Fin n → ℤ) :
    Convex ℝ (cgHalfspace K c) := by
  rw [cgHalfspace]
  cases h : erealFloor (supportFun K (intVec c)) with
  | bot =>
    rw [show {x : EuclideanSpace ℝ (Fin n) | (⟪intVec c, x⟫_ℝ : EReal) ≤ ⊥} = ∅ by ext x; simp]
    exact convex_empty
  | coe r =>
    rw [show {x : EuclideanSpace ℝ (Fin n) | (⟪intVec c, x⟫_ℝ : EReal) ≤ (r : EReal)} =
      {x | ⟪intVec c, x⟫_ℝ ≤ r} by ext x; simp]
    exact convex_halfSpace_le (innerSL ℝ (intVec c)).toLinearMap.isLinear r
  | top =>
    rw [show {x : EuclideanSpace ℝ (Fin n) | (⟪intVec c, x⟫_ℝ : EReal) ≤ ⊤} = Set.univ by
      ext x; simp]
    exact convex_univ

/-- `rawCGClosure K` is always closed. -/
theorem isClosed_rawCGClosure {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (rawCGClosure K) := isClosed_iInter fun c ↦ isClosed_cgHalfspace K c
/-- `rawCGClosure K` is always convex. -/
theorem convex_rawCGClosure {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Convex ℝ (rawCGClosure K) := convex_iInter fun c ↦ convex_cgHalfspace K c
/-- When `K` is closed, `cgClosure K` is closed. -/
theorem isClosed_cgClosure {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) :
    IsClosed (cgClosure K) := hK.inter (isClosed_rawCGClosure K)
/-- When `K` is convex, `cgClosure K` is convex. -/
theorem convex_cgClosure {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    Convex ℝ (cgClosure K) := hK.inter (convex_rawCGClosure K)

/-- An integer point `x ∈ K ∩ ℤ^n` belongs to every Chvátal–Gomory half-space of `K`. -/
theorem inter_intPointsEuc_subset_cgHalfspace {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (c : Fin n → ℤ) : K ∩ intPointsEuc n ⊆ cgHalfspace K c := by
  rintro x ⟨hxK, z, rfl⟩; rw [cgHalfspace, Set.mem_ofPred_eq]
  have hint : ⟪intVec c, intVec z⟫_ℝ = ((∑ i : Fin n, c i * z i : ℤ) : ℝ) := by
    rw [inner_intVec_left]; push_cast; exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hfloor : erealFloor (⟪intVec c, intVec z⟫_ℝ : EReal) = (⟪intVec c, intVec z⟫_ℝ : EReal) := by
    rw [hint, erealFloor_coe, Int.floor_intCast]
  rw [← hfloor]; exact erealFloor_mono (le_supportFun hxK)

/-- `cgClosure K` and `K` contain the exact same integer lattice points. -/
theorem cgClosure_inter_intPointsEuc {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    cgClosure K ∩ intPointsEuc n = K ∩ intPointsEuc n := by
  ext x; exact ⟨fun ⟨⟨hxK, _⟩, hxZ⟩ ↦ ⟨hxK, hxZ⟩, fun ⟨hxK, hxZ⟩ ↦
    ⟨⟨hxK, Set.mem_iInter.mpr fun c ↦ inter_intPointsEuc_subset_cgHalfspace K c ⟨hxK, hxZ⟩⟩, hxZ⟩⟩

/-- When `K` is convex, `integerHullEuc K ⊆ cgClosure K`. -/
theorem integerHullEuc_subset_cgClosure {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) : integerHullEuc K ⊆ cgClosure K := by
  rw [integerHullEuc, ← cgClosure_inter_intPointsEuc K]
  exact convexHull_min Set.inter_subset_left (convex_cgClosure hK)

/-- Whenever `rawCGClosure K ⊆ K`, `cgClosure K` equals `rawCGClosure K`. -/
lemma cgClosure_eq_rawCGClosure_of_subset {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : rawCGClosure K ⊆ K) : cgClosure K = rawCGClosure K := Set.inter_eq_right.mpr hsub

/-- `WithLp.ofLp` maps `cgClosure K` onto `elemCGClosure (WithLp.ofLp '' K)`. -/
theorem ofLp_image_cgClosure {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    WithLp.ofLp '' cgClosure K = elemCGClosure (WithLp.ofLp '' K) := by
  ext y
  rw [mem_elemCGClosure_iff]
  have hyK : y ∈ WithLp.ofLp '' K ↔ WithLp.toLp 2 y ∈ K :=
    ⟨fun ⟨z, hz, h⟩ ↦ (congrArg (WithLp.toLp 2) h) ▸ hz, fun hx ↦ ⟨WithLp.toLp 2 y, hx, rfl⟩⟩
  have hyCG : y ∈ WithLp.ofLp '' cgClosure K ↔ WithLp.toLp 2 y ∈ cgClosure K :=
    ⟨fun ⟨z, hz, h⟩ ↦ (congrArg (WithLp.toLp 2) h) ▸ hz, fun hx ↦ ⟨WithLp.toLp 2 y, hx, rfl⟩⟩
  have hdot : ∀ (c : Fin n → ℤ) (z : EuclideanSpace ℝ (Fin n)),
      (fun j ↦ (c j : ℝ)) ⬝ᵥ z.ofLp = ⟪intVec c, z⟫_ℝ :=
    fun c z ↦ (inner_intVec_left c z).symm
  rw [hyCG, hyK, cgClosure_def, Set.mem_inter_iff]
  refine and_congr_right fun hxK ↦
    ⟨fun hraw c β hvalid ↦ ?_, fun hcut ↦ Set.mem_iInter.mpr fun c ↦ ?_⟩
  · have hsup : supportFun K (intVec c) ≤ (β : EReal) :=
      supportFun_le_iff.mpr fun z hz ↦ EReal.coe_le_coe_iff.mpr
        ((hdot c z) ▸ hvalid z.ofLp (Set.mem_image_of_mem _ hz))
    have hle := (Set.mem_iInter.mp hraw c).trans
      ((erealFloor_mono hsup).trans_eq (erealFloor_coe β))
    rw [hdot c (WithLp.toLp 2 y)]
    exact EReal.coe_le_coe_iff.mp hle
  · rw [cgHalfspace, Set.mem_ofPred_eq]
    cases hs : supportFun K (intVec c) with
    | bot =>
      have hle := le_supportFun (c := intVec c) hxK
      rw [hs] at hle
      exact absurd hle (EReal.bot_lt_coe _).not_ge
    | coe r =>
      have hvalid : ∀ z ∈ WithLp.ofLp '' K, (fun j ↦ (c j : ℝ)) ⬝ᵥ z ≤ r := by
        rintro _ ⟨z, hz, rfl⟩
        rw [hdot c z]
        exact EReal.coe_le_coe_iff.mp ((le_supportFun hz).trans_eq hs)
      have hle := hcut c r hvalid
      rw [hdot c (WithLp.toLp 2 y)] at hle
      rw [erealFloor_coe, EReal.coe_le_coe_iff]
      exact hle
    | top => simp

/-- `WithLp.toLp 2` maps `elemCGClosure P` onto `cgClosure (WithLp.toLp 2 '' P)`. -/
theorem toLp_image_elemCGClosure {n : ℕ} (P : Set (Fin n → ℝ)) :
    WithLp.toLp 2 '' elemCGClosure P = cgClosure (WithLp.toLp 2 '' P) := by
  apply (WithLp.ofLp_injective 2).image_injective
  rw [ofLp_image_cgClosure]; simp [Set.image_image]

/-- `cgClosure K` is finitely generated if some finite `F ⊆ ℤ^n` cuts out `cgClosure K`. -/
def IsCGFinitelyGenerated {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ F : Finset (Fin n → ℤ), cgClosure K = ⋂ f ∈ F, cgHalfspace K f
/-- Definitional unfolding of `IsCGFinitelyGenerated`. -/
lemma isCGFinitelyGenerated_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsCGFinitelyGenerated K =
      (∃ F : Finset (Fin n → ℤ), cgClosure K = ⋂ f ∈ F, cgHalfspace K f) := rfl

/-- Each individual Chvátal–Gomory half-space is a rational polyhedron. -/
theorem isRationalPolyhedron_cgHalfspace {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (c : Fin n → ℤ) : IsRationalPolyhedron (cgHalfspace K c) := by
  rw [cgHalfspace]
  cases h : supportFun K (intVec c) with
  | bot =>
    rw [show {x : EuclideanSpace ℝ (Fin n) | (⟪intVec c, x⟫_ℝ : EReal) ≤ erealFloor ⊥} = ∅ by
      ext x; simp]
    exact IsRationalPolyhedron.empty
  | coe r =>
    rw [show {x : EuclideanSpace ℝ (Fin n) | (⟪intVec c, x⟫_ℝ : EReal) ≤ erealFloor (r : EReal)} =
      {x | ∀ _ : Fin 1, ⟪intVec c, x⟫_ℝ ≤ (⌊r⌋ : ℝ)} by ext x; simp [erealFloor_coe]]
    exact isRationalPolyhedron_iff_exists_int_halfspaces.mpr ⟨1, fun _ ↦ c, fun _ ↦ ⌊r⌋, rfl⟩
  | top =>
    rw [show {x : EuclideanSpace ℝ (Fin n) | (⟪intVec c, x⟫_ℝ : EReal) ≤ erealFloor ⊤} =
      Set.univ by ext x; simp]
    exact IsRationalPolyhedron.univ

/-- Any finitely generated Chvátal–Gomory closure is a rational polyhedron. -/
theorem IsCGFinitelyGenerated.isRationalPolyhedron {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsCGFinitelyGenerated K) : IsRationalPolyhedron (cgClosure K) := by
  obtain ⟨F, hF⟩ := h; rw [hF]
  exact IsRationalPolyhedron.biInter F fun f _ ↦ isRationalPolyhedron_cgHalfspace K f

/-- Embeds a normal `α` and bound `β` into `EuclideanSpace ℝ (Fin (n + 1))`. -/
def liftCut {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (β : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc α.ofLp β)
/-- Definitional unfolding of `liftCut`. -/
lemma liftCut_def {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    liftCut α β = WithLp.toLp 2 (Fin.snoc α.ofLp β) := rfl
/-- Extracts the normal vector `α` from a lifted cut `w : EuclideanSpace ℝ (Fin (n + 1))`. -/
def cutNormal {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Fin.init w.ofLp)
/-- Definitional unfolding of `cutNormal`. -/
lemma cutNormal_def {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) :
    cutNormal w = WithLp.toLp 2 (Fin.init w.ofLp) := rfl
/-- Extracts the right-hand side scalar `β` from a lifted cut `w`. -/
def cutBound {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := w.ofLp (Fin.last n)
/-- Definitional unfolding of `cutBound`. -/
lemma cutBound_def {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) :
    cutBound w = w.ofLp (Fin.last n) := rfl
/-- The trivial lifted cut `(0, ..., 0, 1)` corresponding to `0 · x ≤ 1`. -/
def trivialCut (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) := liftCut 0 1
/-- Definitional unfolding of `trivialCut`. -/
lemma trivialCut_def (n : ℕ) : trivialCut n = liftCut 0 1 := rfl

/-- `cutNormal (liftCut α β) = α`. -/
@[simp, grind =] lemma cutNormal_liftCut {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    cutNormal (liftCut α β) = α := by ext i; simp [cutNormal, liftCut, Fin.init_snoc]
/-- `cutBound (liftCut α β) = β`. -/
@[simp, grind =] lemma cutBound_liftCut {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    cutBound (liftCut α β) = β := by simp [cutBound, liftCut]
/-- `liftCut (cutNormal w) (cutBound w) = w`. -/
@[simp, grind =] lemma liftCut_cutNormal_cutBound {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) :
    liftCut (cutNormal w) (cutBound w) = w := by
  ext i; exact congrFun (Fin.snoc_init_self w.ofLp) i
/-- `trivialCut n` is nonzero. -/
lemma trivialCut_ne_zero (n : ℕ) : trivialCut n ≠ 0 := by
  intro h; have h1 := congrArg cutBound h; simp [trivialCut, cutBound, liftCut] at h1

/-- `cutNormal` of `0` is `0`. -/
@[simp] lemma cutNormal_zero {n : ℕ} : cutNormal (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
  ext i; simp [cutNormal, Fin.init]
/-- `cutNormal` preserves addition. -/
@[simp] lemma cutNormal_add {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    cutNormal (w₁ + w₂) = cutNormal w₁ + cutNormal w₂ := by ext i; simp [cutNormal, Fin.init]
/-- `cutNormal` preserves negation. -/
@[simp] lemma cutNormal_neg {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) :
    cutNormal (-w) = -cutNormal w := by ext i; simp [cutNormal, Fin.init]
/-- `cutNormal` preserves subtraction. -/
@[simp] lemma cutNormal_sub {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    cutNormal (w₁ - w₂) = cutNormal w₁ - cutNormal w₂ := by ext i; simp [cutNormal, Fin.init]
/-- `cutNormal` preserves scalar multiplication. -/
@[simp] lemma cutNormal_smul {n : ℕ} (t : ℝ) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    cutNormal (t • w) = t • cutNormal w := by ext i; simp [cutNormal, Fin.init]
/-- `cutNormal` as a continuous linear map. -/
def cutNormalCLM (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := cutNormal, map_add' := cutNormal_add, map_smul' := fun t w ↦ by simp }

/-- `cutBound` of `0` is `0`. -/
@[simp] lemma cutBound_zero {n : ℕ} : cutBound (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := rfl
/-- `cutBound` preserves addition. -/
@[simp] lemma cutBound_add {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    cutBound (w₁ + w₂) = cutBound w₁ + cutBound w₂ := rfl
/-- `cutBound` preserves negation. -/
@[simp] lemma cutBound_neg {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) :
    cutBound (-w) = -cutBound w := rfl
/-- `cutBound` preserves subtraction. -/
@[simp] lemma cutBound_sub {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    cutBound (w₁ - w₂) = cutBound w₁ - cutBound w₂ := rfl
/-- `cutBound` preserves scalar multiplication. -/
@[simp] lemma cutBound_smul {n : ℕ} (t : ℝ) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    cutBound (t • w) = t * cutBound w := rfl
/-- `cutBound` as a continuous linear map. -/
def cutBoundCLM (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := cutBound, map_add' := cutBound_add, map_smul' := fun t w ↦ by simp }

/-- `liftCut` of `(0, 0)` is `0`. -/
@[simp] lemma liftCut_zero {n : ℕ} : liftCut (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext i; induction i using Fin.lastCases <;> simp [liftCut]
/-- `liftCut` preserves addition. -/
@[simp] lemma liftCut_add {n : ℕ} (α₁ α₂ : EuclideanSpace ℝ (Fin n)) (β₁ β₂ : ℝ) :
    liftCut (α₁ + α₂) (β₁ + β₂) = liftCut α₁ β₁ + liftCut α₂ β₂ := by
  ext i; induction i using Fin.lastCases <;> simp [liftCut]
/-- `liftCut` preserves negation. -/
@[simp] lemma liftCut_neg {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    liftCut (-α) (-β) = -liftCut α β := by
  ext i; induction i using Fin.lastCases <;> simp [liftCut]
/-- `liftCut` preserves subtraction. -/
@[simp] lemma liftCut_sub {n : ℕ} (α₁ α₂ : EuclideanSpace ℝ (Fin n)) (β₁ β₂ : ℝ) :
    liftCut (α₁ - α₂) (β₁ - β₂) = liftCut α₁ β₁ - liftCut α₂ β₂ := by
  ext i; induction i using Fin.lastCases <;> simp [liftCut]
/-- `liftCut` preserves scalar multiplication. -/
@[simp] lemma liftCut_smul {n : ℕ} (t : ℝ) (α : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    liftCut (t • α) (t * β) = t • liftCut α β := by
  ext i; induction i using Fin.lastCases <;> simp [liftCut]

/-- Inner product of two lifted cuts splits as `⟪α, x⟫_ℝ + β * y`. -/
@[simp, grind =] lemma inner_liftCut_liftCut {n : ℕ} (α x : EuclideanSpace ℝ (Fin n)) (β y : ℝ) :
    ⟪liftCut α β, liftCut x y⟫_ℝ = ⟪α, x⟫_ℝ + β * y := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [liftCut, mul_comm]
  · simp [liftCut, mul_comm]

/-- Inner product of `w` with `liftCut x (-1)` equals `⟪cutNormal w, x⟫_ℝ - cutBound w`. -/
lemma inner_cut_liftNegOne {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : ⟪w, liftCut x (-1)⟫_ℝ = ⟪cutNormal w, x⟫_ℝ - cutBound w := by
  have hw := congrArg (⟪·, liftCut x (-1)⟫_ℝ) (liftCut_cutNormal_cutBound w).symm
  rw [inner_liftCut_liftCut] at hw; linarith

/-- `‖cutNormal w‖ ≤ ‖w‖`. -/
lemma norm_cutNormal_le {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) : ‖cutNormal w‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- `|cutBound w| ≤ ‖w‖`. -/
lemma abs_cutBound_le {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) : |cutBound w| ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_castSucc, Real.norm_eq_abs, sq_abs]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `‖liftCut α β‖ ≤ ‖α‖ + |β|`. -/
lemma norm_liftCut_le {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    ‖liftCut α β‖ ≤ ‖α‖ + |β| := by
  have h1 : ‖liftCut α 0‖ = ‖α‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    rw [Fin.sum_univ_castSucc]; simp [liftCut]
  have h2 : ‖liftCut (0 : EuclideanSpace ℝ (Fin n)) β‖ = |β| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    have hs : ∑ i : Fin n, ‖(liftCut (0 : EuclideanSpace ℝ (Fin n)) β) i.castSucc‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [liftCut]
    rw [hs, zero_add]; simpa [liftCut, Real.norm_eq_abs, sq_abs] using Real.sqrt_sq_eq_abs β
  calc ‖liftCut α β‖ = ‖liftCut α 0 + liftCut 0 β‖ := by rw [← liftCut_add, add_zero, zero_add]
    _ ≤ ‖liftCut α 0‖ + ‖liftCut 0 β‖ := norm_add_le _ _
    _ = ‖α‖ + |β| := by rw [h1, h2]

/-- The cutting-plane closure $\mathscr{I}(\Omega)$. -/
def cutClosure {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    Set (EuclideanSpace ℝ (Fin n)) := ⋂ w ∈ Ω, {x | ⟪cutNormal w, x⟫_ℝ ≤ cutBound w}
/-- Definitional unfolding of `cutClosure`. -/
lemma cutClosure_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    cutClosure Ω = ⋂ w ∈ Ω, {x | ⟪cutNormal w, x⟫_ℝ ≤ cutBound w} := rfl
/-- Membership characterization for `cutClosure Ω`. -/
@[simp, grind =] lemma mem_cutClosure_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cutClosure Ω ↔ ∀ w ∈ Ω, ⟪cutNormal w, x⟫_ℝ ≤ cutBound w := by simp [cutClosure]
/-- `cutClosure` is antitone in `Ω`. -/
lemma cutClosure_anti {n : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : Ω₁ ⊆ Ω₂) :
    cutClosure Ω₂ ⊆ cutClosure Ω₁ := fun _ hx ↦
  mem_cutClosure_iff.mpr fun w hw ↦ mem_cutClosure_iff.mp hx w (h hw)

/-- Removing `0` from `Ω` does not change `cutClosure Ω`. -/
@[simp] lemma cutClosure_sdiff_zero {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    cutClosure (Ω \ {0}) = cutClosure Ω := by
  ext x; simp only [mem_cutClosure_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ h w hw.1⟩
  by_cases hw0 : w = 0
  · subst hw0; simp
  · exact h w ⟨hw, hw0⟩

/-- Removing `0` from `Ω` does not change `PointedCone.hull ℝ Ω`. -/
lemma hull_sdiff_zero {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    PointedCone.hull ℝ (Ω \ {0}) = PointedCone.hull ℝ Ω := by
  refine le_antisymm (Submodule.span_mono Set.sdiff_subset) (Submodule.span_le.mpr fun w hw ↦ ?_)
  by_cases hw0 : w = 0
  · subst hw0; exact (PointedCone.hull ℝ (Ω \ {0})).zero_mem
  · exact PointedCone.subset_hull ⟨hw, hw0⟩

/-- `cutClosure Ω` is always closed. -/
theorem isClosed_cutClosure {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsClosed (cutClosure Ω) := by
  rw [cutClosure]
  exact isClosed_biInter fun w _ ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const
/-- `cutClosure Ω` is always convex. -/
theorem convex_cutClosure {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    Convex ℝ (cutClosure Ω) := by
  rw [cutClosure]
  exact convex_iInter₂ fun w _ ↦
    convex_halfSpace_le (innerSL ℝ (cutNormal w)).toLinearMap.isLinear _

/-- A cutting-plane closure `cutClosure Ω` is finitely generated if some finite `F ⊆ Ω` satisfies
`cutClosure F = cutClosure Ω`. -/
def IsCutFinitelyGenerated {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ F : Finset (EuclideanSpace ℝ (Fin (n + 1))),
    (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω ∧
      cutClosure (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) = cutClosure Ω
/-- Definitional unfolding of `IsCutFinitelyGenerated`. -/
lemma isCutFinitelyGenerated_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsCutFinitelyGenerated Ω =
      (∃ F : Finset (EuclideanSpace ℝ (Fin (n + 1))),
        (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω ∧
          cutClosure (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) = cutClosure Ω) := rfl

/-- The lifted Chvátal–Gomory cut family $\Omega_{\mathrm{CG}}$ of `K`. -/
def cgCutSet {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {trivialCut n} ∪ {w | ∃ (c : Fin n → ℤ) (r : ℝ),
    supportFun K (intVec c) = (r : EReal) ∧ w = liftCut (intVec c) (⌊r⌋ : ℝ)}
/-- Definitional unfolding of `cgCutSet`. -/
lemma cgCutSet_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    cgCutSet K = {trivialCut n} ∪ {w | ∃ (c : Fin n → ℤ) (r : ℝ),
      supportFun K (intVec c) = (r : EReal) ∧ w = liftCut (intVec c) (⌊r⌋ : ℝ)} := rfl
/-- `trivialCut n` always belongs to `cgCutSet K`. -/
@[simp] lemma trivialCut_mem_cgCutSet {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    trivialCut n ∈ cgCutSet K := Or.inl rfl

/-- For any nonempty set `K`, `cutClosure (cgCutSet K) = rawCGClosure K`. -/
theorem cutClosure_cgCutSet_eq_rawCGClosure {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : K.Nonempty) : cutClosure (cgCutSet K) = rawCGClosure K := by
  ext x
  simp only [mem_cutClosure_iff, cgCutSet, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, rawCGClosure, Set.mem_iInter, cgHalfspace]
  constructor
  · intro hx c
    cases hs : supportFun K (intVec c) with
    | bot =>
      obtain ⟨y, hy⟩ := hne; exfalso
      have hle := le_supportFun (c := intVec c) hy; rw [hs] at hle
      exact (EReal.bot_lt_coe _).not_ge hle
    | coe r =>
      simpa [erealFloor_coe] using hx (liftCut (intVec c) (⌊r⌋ : ℝ)) (Or.inr ⟨c, r, hs, rfl⟩)
    | top => simp
  · rintro hx w (rfl | ⟨c, r, hr, rfl⟩)
    · simp [trivialCut]
    · have hxc := hx c; rw [hr, erealFloor_coe, EReal.coe_le_coe_iff] at hxc; simpa using hxc

/-- When `K` is nonempty and `rawCGClosure K ⊆ K`, `cutClosure (cgCutSet K) = cgClosure K`. -/
theorem cutClosure_cgCutSet_eq_cgClosure {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : K.Nonempty) (hsub : rawCGClosure K ⊆ K) :
    cutClosure (cgCutSet K) = cgClosure K := by
  rw [cutClosure_cgCutSet_eq_rawCGClosure hne, cgClosure_eq_rawCGClosure_of_subset hsub]

/-- When `K` is nonempty and `rawCGClosure K ⊆ K`, finite generation of `cutClosure (cgCutSet K)`
is equivalent to finite generation of `cgClosure K`. -/
theorem isCutFinitelyGenerated_cgCutSet_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : K.Nonempty) (hsub : rawCGClosure K ⊆ K) :
    IsCutFinitelyGenerated (cgCutSet K) ↔ IsCGFinitelyGenerated K := by
  classical
  constructor
  · rintro ⟨F, hFsub, hFeq⟩
    rw [cutClosure_cgCutSet_eq_cgClosure hne hsub] at hFeq
    let pick : EuclideanSpace ℝ (Fin (n + 1)) → Fin n → ℤ := fun w ↦
      if h : ∃ (c : Fin n → ℤ) (r : ℝ),
          supportFun K (intVec c) = (r : EReal) ∧ w = liftCut (intVec c) (⌊r⌋ : ℝ)
      then h.choose else 0
    refine ⟨F.image pick, le_antisymm
      (fun x hx ↦ Set.mem_iInter₂.mpr fun f _ ↦ Set.mem_iInter.mp hx.2 f) ?_⟩
    rw [← hFeq]; intro x hx; rw [mem_cutClosure_iff]; intro w hw
    rcases hFsub hw with rfl | hcr
    · simp [trivialCut]
    · have hcr' : ∃ (c : Fin n → ℤ) (r : ℝ),
          supportFun K (intVec c) = (r : EReal) ∧ w = liftCut (intVec c) (⌊r⌋ : ℝ) := hcr
      have hpick : pick w = hcr'.choose := by dsimp only [pick]; split_ifs; rfl
      obtain ⟨r, hr, hw_eq⟩ := hcr'.choose_spec
      have hxc := Set.mem_iInter₂.mp hx (pick w) (Finset.mem_image_of_mem pick hw)
      rw [hpick, cgHalfspace, Set.mem_ofPred_eq, hr, erealFloor_coe, EReal.coe_le_coe_iff] at hxc
      rw [hw_eq, cutNormal_liftCut, cutBound_liftCut]; exact hxc
  · rintro ⟨F, hF⟩
    let F₀ : Finset (Fin n → ℤ) := F.filter (fun c ↦ supportFun K (intVec c) ≠ ⊤)
    let F_cuts : Finset (EuclideanSpace ℝ (Fin (n + 1))) :=
      insert (trivialCut n) (F₀.image fun c ↦
        liftCut (intVec c) (⌊(supportFun K (intVec c)).toReal⌋ : ℝ))
    have hF_valid : ∀ c ∈ F, supportFun K (intVec c) = ⊤ ∨
        ∃ r : ℝ, supportFun K (intVec c) = (r : EReal) := fun c _ ↦ by
      cases hs : supportFun K (intVec c) with
      | bot =>
        obtain ⟨y, hy⟩ := hne; exfalso
        have hle := le_supportFun (c := intVec c) hy; rw [hs] at hle
        exact (EReal.bot_lt_coe _).not_ge hle
      | coe r => exact Or.inr ⟨r, rfl⟩
      | top => exact Or.inl rfl
    refine ⟨F_cuts, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact trivialCut_mem_cgCutSet K
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw'
        rcases hF_valid c (Finset.mem_filter.mp hc).1 with htop | ⟨r, hr⟩
        · exact False.elim ((Finset.mem_filter.mp hc).2 htop)
        · exact Or.inr ⟨c, r, hr, by rw [hr, EReal.toReal_coe]⟩
    · rw [cutClosure_cgCutSet_eq_cgClosure hne hsub]
      apply le_antisymm
      · intro x hx; rw [hF, Set.mem_iInter₂]; intro c hc
        rw [cgHalfspace, Set.mem_ofPred_eq]
        rcases hF_valid c hc with htop | ⟨r, hr⟩
        · simp [htop]
        · have hc₀ : c ∈ F₀ := Finset.mem_filter.mpr ⟨hc, by rw [hr]; exact EReal.coe_ne_top r⟩
          have hxw := mem_cutClosure_iff.mp hx _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hc₀))
          rw [hr, erealFloor_coe, EReal.coe_le_coe_iff]; simpa [hr] using hxw
      · intro x hx; rw [mem_cutClosure_iff]; intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simp [trivialCut]
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw'
          rcases hF_valid c (Finset.mem_filter.mp hc).1 with htop | ⟨r, hr⟩
          · exact False.elim ((Finset.mem_filter.mp hc).2 htop)
          · have hxc : x ∈ cgHalfspace K c :=
              Set.mem_iInter₂.mp (hF ▸ hx) c (Finset.mem_filter.mp hc).1
            rw [cgHalfspace, Set.mem_ofPred_eq, hr, erealFloor_coe, EReal.coe_le_coe_iff] at hxc
            simpa [hr] using hxc

end Papers.arxiv_2106_00295
