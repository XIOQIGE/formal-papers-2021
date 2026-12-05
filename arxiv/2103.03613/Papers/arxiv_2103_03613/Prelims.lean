module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis, Fulvio Forni,
   "Polyhedral Lyapunov Functions with Fixed Complexity", arXiv:2103.03613 (v1),
   https://arxiv.org/abs/2103.03613. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Geometry.Convex.Polar
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Body
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Preliminaries: V- and H-Polyhedra, Minkowski Gauges, and Subdifferentials

This module formalizes the mathematical preliminaries on polyhedra, Minkowski functionals,
convex subdifferentials, and trajectory integral identities for polyhedral Lyapunov functions on
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), formalized under standard Lean axioms:

1. **V-representation and H-representation polyhedra**: vertex-representation polyhedra
   `vPolyhedron V` (`{x | ∃ p ≥ 0, ∑ j, p j = 1 ∧ x = V p}`), identification with the convex
   hull of the columns of `V` (`vPolyhedron_eq_convexHull_range`), automatic compactness and
   boundedness, hyperplane-representation polyhedra `hPolyhedron H` (`TauCeti.IsConvexPolyhedron`),
   and one-sided polarity `hPolyhedron Vᵀ = InnerProductSpace.oneSidedPolar (vPolyhedron V)`.
2. **Origin-in-interior standing assumption**: `HasZeroMemInterior V` (`0 ∈ interior (vPolyhedron
   V)`), bundled convex-body view `HasZeroMemInterior.to_convexBody`, and algebraic LP equivalence
   with surjectivity of `V` and existence of a strictly positive kernel vector `V p = 0`.
3. **Minkowski functional `polyGauge`**: sublinearity, convexity, positive definiteness,
   membership/interior characterizations, norm equivalence (radial unboundedness), Lipschitz
   continuity, and exact primal and dual LP characterizations (`polyGauge_eq_sInf_primal`,
   `polyGauge_eq_sSup_dual`) via strong LP duality.
4. **Subdifferential characterization and trajectory derivative**: explicit polyhedral formula
   `subdifferential_polyGauge_eq`, compactness and nonemptiness of `∂(polyGauge V)(x)`,
   Moreau–Rockafellar directional-derivative attainment, LP reformulation of the directional
   maximization, and the integral chain rule along absolutely continuous and linear ODE
   trajectories (`polyGauge_sub_eq_integral_sSup_subdifferential`).

## Main declarations

- `colVec`, `inner_eq_dotProduct`, `vPolyhedron`, `vPolyhedron_eq_convexHull_range`,
  `isCompact_vPolyhedron`, `hPolyhedron`, `isConvexPolyhedron_hPolyhedron`,
  `hPolyhedron_transpose_eq_oneSidedPolar`.
- `HasZeroMemInterior`, `HasZeroMemInterior.to_convexBody`, `HasZeroMemInterior.nonempty_cols`,
  `hasZeroMemInterior_iff_surjective_and_exists_pos`.
- `polyGauge`, `convexOn_polyGauge`, `exists_polyGauge_equiv_norm`, `polyGauge_eq_sInf_primal`,
  `polyGauge_eq_sSup_dual`.
- `subdifferential_polyGauge_eq`, `nonempty_subdifferential_polyGauge`,
  `isCompact_subdifferential_polyGauge`, `subdifferential_polyGauge_smul_of_pos`.
- `sSup_inner_subdifferential_polyGauge_eq_lp`, `polyGauge_sub_eq_integral_sSup_subdifferential`.

## Source correspondence

- `paper.tex` (`arXiv:2103.03613v1`), Section ``:
  - ``, ``: `vPolyhedron`, `vPolyhedron_eq_convexHull_range`,
    `hPolyhedron`, `isConvexPolyhedron_hPolyhedron`, `hPolyhedron_transpose_eq_oneSidedPolar`.
  - ``, ``: `isBounded_vPolyhedron`,
    `HasZeroMemInterior`, `hasZeroMemInterior_iff_surjective_and_exists_pos`.
  - ``, ``, ``: `polyGauge`,
    `polyGauge_eq_sInf_primal`, `polyGauge_eq_sSup_dual`, `exists_polyGauge_equiv_norm`.
  - ``, ``, ``,
    ``: `subdifferential_polyGauge_eq`,
    `sSup_inner_subdifferential_polyGauge_eq_lp`, `polyGauge_sub_eq_integral_sSup_subdifferential`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2103_03613

/-! ### Column Vectors and Euclidean–Matrix Bridges -/

section MatrixBridges

/-- The `j`-th column of `V : Matrix (Fin n) (Fin m) ℝ` viewed as a vector in
`EuclideanSpace ℝ (Fin n)`. -/
def colVec {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ V i j)

/-- Definitional unfolding of `colVec`. -/
theorem colVec_def {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    colVec V j = WithLp.toLp 2 (fun i ↦ V i j) :=
  rfl

/-- Coordinate evaluation of `colVec V j`. -/
@[simp, grind =]
theorem colVec_apply {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (i : Fin n) :
    colVec V j i = V i j :=
  rfl

/-- Underlying coordinate tuple of `colVec V j`. -/
@[simp]
theorem colVec_ofLp {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    (colVec V j).ofLp = fun i ↦ V i j :=
  rfl

/-- Linear combination of the columns of `V` equals `V *ᵥ p` on underlying coordinate tuples. -/
theorem sum_smul_colVec_ofLp {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) :
    (∑ j : Fin m, p j • colVec V j).ofLp = V *ᵥ p := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Lifting `V *ᵥ p` to `EuclideanSpace ℝ (Fin n)` gives `∑ j, p j • colVec V j`. -/
theorem toLp_mulVec_eq_sum_smul_colVec {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) :
    WithLp.toLp 2 (V *ᵥ p) = ∑ j : Fin m, p j • colVec V j := by
  apply WithLp.ofLp_injective
  simpa using (sum_smul_colVec_ofLp V p).symm

/-- The real inner product on `EuclideanSpace ℝ (Fin n)` equals the coordinate dot product. -/
theorem inner_eq_dotProduct {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- Real inner product with a lifted left argument `WithLp.toLp 2 a`. -/
private lemma inner_toLp_left {n : ℕ} (a : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 a, x⟫_ℝ = a ⬝ᵥ x.ofLp := by
  rw [inner_eq_dotProduct]

/-- Inner product of `h` with the `j`-th column `colVec V j` equals `(Vᵀ *ᵥ h.ofLp) j`. -/
theorem inner_colVec_eq_transpose_mulVec {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ⟪h, colVec V j⟫_ℝ = (Vᵀ *ᵥ h.ofLp) j := by
  simp [inner_eq_dotProduct, Matrix.mulVec, dotProduct, mul_comm]

end MatrixBridges

/-! ### V-Representation and H-Representation Polyhedra -/

section Polyhedra

/-- The V-representation polyhedron generated by the columns of `V : Matrix (Fin n) (Fin m) ℝ`:
convex combinations of the columns of `V`. -/
def vPolyhedron {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ p : Fin m → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ x.ofLp = V *ᵥ p}

/-- Definitional unfolding of `vPolyhedron`. -/
theorem vPolyhedron_def {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    vPolyhedron V =
      {x | ∃ p : Fin m → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ x.ofLp = V *ᵥ p} :=
  rfl

/-- Membership characterization for `vPolyhedron`. -/
@[simp, grind =]
theorem mem_vPolyhedron_iff {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ vPolyhedron V ↔ ∃ p : Fin m → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ x.ofLp = V *ᵥ p :=
  Iff.rfl

/-- Every column `colVec V j` lies in `vPolyhedron V`. -/
theorem colVec_mem_vPolyhedron {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    colVec V j ∈ vPolyhedron V := by
  refine ⟨Pi.single j 1, fun k ↦ ?_, by simp, ?_⟩
  · by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  · ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `vPolyhedron V` coincides with the convex hull of the columns of `V`. -/
theorem vPolyhedron_eq_convexHull_range {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    vPolyhedron V = convexHull ℝ (Set.range (colVec V)) := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨p, hp0, hp1, hxp⟩
    have hx_sum : x = ∑ j : Fin m, p j • colVec V j := by
      rw [← toLp_mulVec_eq_sum_smul_colVec, ← hxp]
    rw [hx_sum]
    exact (convex_convexHull ℝ (Set.range (colVec V))).sum_mem (fun j _ ↦ hp0 j) hp1
      fun j _ ↦ subset_convexHull ℝ (Set.range (colVec V)) ⟨j, rfl⟩
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact colVec_mem_vPolyhedron V j
    · rintro x₁ ⟨p₁, hp₁0, hp₁1, hx₁⟩ x₂ ⟨p₂, hp₂0, hp₂1, hx₂⟩ a b ha hb hab
      refine ⟨fun j ↦ a * p₁ j + b * p₂ j,
        fun j ↦ add_nonneg (mul_nonneg ha (hp₁0 j)) (mul_nonneg hb (hp₂0 j)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp₁1, hp₂1, mul_one, hab]
      · have hsmul : (a • x₁ + b • x₂).ofLp = a • x₁.ofLp + b • x₂.ofLp := rfl
        rw [hsmul, hx₁, hx₂, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
        rfl

/-- `vPolyhedron V` is convex. -/
theorem convex_vPolyhedron {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    Convex ℝ (vPolyhedron V) := by
  rw [vPolyhedron_eq_convexHull_range]
  exact convex_convexHull ℝ _

/-- `vPolyhedron V` is compact (and hence bounded, establishing the standing boundedness
property). -/
theorem isCompact_vPolyhedron {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    IsCompact (vPolyhedron V) := by
  rw [vPolyhedron_eq_convexHull_range]
  exact (Set.finite_range (colVec V)).isCompact_convexHull ℝ

/-- `vPolyhedron V` is closed. -/
theorem isClosed_vPolyhedron {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    IsClosed (vPolyhedron V) :=
  (isCompact_vPolyhedron V).isClosed

/-- `vPolyhedron V` is bounded. -/
theorem isBounded_vPolyhedron {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    Bornology.IsBounded (vPolyhedron V) :=
  (isCompact_vPolyhedron V).isBounded

/-- The H-representation polyhedron `{x | H *ᵥ x.ofLp ≤ 1}` defined by
`H : Matrix (Fin m) (Fin n) ℝ`. -/
def hPolyhedron {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j, (H *ᵥ x.ofLp) j ≤ 1}

/-- Definitional unfolding of `hPolyhedron`. -/
theorem hPolyhedron_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    hPolyhedron H = {x | ∀ j, (H *ᵥ x.ofLp) j ≤ 1} :=
  rfl

/-- Membership characterization for `hPolyhedron`. -/
@[simp, grind =]
theorem mem_hPolyhedron_iff {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hPolyhedron H ↔ ∀ j, (H *ᵥ x.ofLp) j ≤ 1 :=
  Iff.rfl

/-- Membership characterization for `hPolyhedron Vᵀ` in terms of column inner products. -/
@[grind =]
theorem mem_hPolyhedron_transpose_iff {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n)} :
    h ∈ hPolyhedron Vᵀ ↔ ∀ j, ⟪h, colVec V j⟫_ℝ ≤ 1 := by
  simp only [mem_hPolyhedron_iff, inner_colVec_eq_transpose_mulVec]

/-- The origin belongs to `hPolyhedron H`. -/
theorem zero_mem_hPolyhedron {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ hPolyhedron H := by
  intro j
  simp

/-- Every `hPolyhedron H` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_hPolyhedron {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    TauCeti.IsConvexPolyhedron (hPolyhedron H) := by
  let g : Fin m → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun j ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (H j))).toContinuousAffineMap
      - ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) 1
  have heq : hPolyhedron H = {x | ∀ j, g j x ≤ 0} := by
    ext x
    simp only [mem_hPolyhedron_iff, mem_ofPred_eq]
    refine forall_congr' fun j ↦ ?_
    have hgj : g j x = (H *ᵥ x.ofLp) j - 1 := by
      simp [g, InnerProductSpace.toDual_apply_apply, inner_toLp_left, Matrix.mulVec]
    rw [hgj, sub_nonpos]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- `hPolyhedron H` is convex. -/
theorem convex_hPolyhedron {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    Convex ℝ (hPolyhedron H) :=
  (isConvexPolyhedron_hPolyhedron H).convex

/-- `hPolyhedron H` is closed. -/
theorem isClosed_hPolyhedron {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    IsClosed (hPolyhedron H) :=
  (isConvexPolyhedron_hPolyhedron H).isClosed

/-- Polarity correspondence: the H-polyhedron `hPolyhedron Vᵀ` is the one-sided polar of
`vPolyhedron V`. -/
theorem hPolyhedron_transpose_eq_oneSidedPolar {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    hPolyhedron Vᵀ = InnerProductSpace.oneSidedPolar (vPolyhedron V) := by
  rw [vPolyhedron_eq_convexHull_range, InnerProductSpace.oneSidedPolar_convexHull]
  ext h
  simp only [mem_hPolyhedron_transpose_iff, InnerProductSpace.mem_oneSidedPolar, mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, real_inner_comm]

end Polyhedra

/-! ### Standing Assumption: Origin in the Interior -/

section ZeroMemInterior

/-- Standing assumption that the origin lies in the interior of the V-polyhedron `vPolyhedron V`. -/
def HasZeroMemInterior {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (vPolyhedron V)

/-- Definitional unfolding of `HasZeroMemInterior`. -/
theorem hasZeroMemInterior_def {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    HasZeroMemInterior V = ((0 : EuclideanSpace ℝ (Fin n)) ∈ interior (vPolyhedron V)) :=
  rfl

/-- Characterization of `HasZeroMemInterior`. -/
@[simp, grind =]
theorem hasZeroMemInterior_iff {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ} :
    HasZeroMemInterior V ↔ (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (vPolyhedron V) :=
  Iff.rfl

/-- Projection to `(0 : EuclideanSpace ℝ (Fin n)) ∈ interior (vPolyhedron V)`. -/
theorem HasZeroMemInterior.zero_mem_interior {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (vPolyhedron V) :=
  hV

/-- Under `HasZeroMemInterior V`, the origin belongs to `vPolyhedron V`. -/
theorem HasZeroMemInterior.zero_mem {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ vPolyhedron V :=
  interior_subset hV

/-- Under `HasZeroMemInterior V`, `vPolyhedron V` is a neighborhood of `0`. -/
theorem HasZeroMemInterior.mem_nhds_zero {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    vPolyhedron V ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
  mem_interior_iff_mem_nhds.mp hV

/-- Under `HasZeroMemInterior V`, `vPolyhedron V` is absorbent over `ℝ`. -/
theorem HasZeroMemInterior.absorbent {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    Absorbent ℝ (vPolyhedron V) :=
  absorbent_nhds_zero hV.mem_nhds_zero

/-- Under `HasZeroMemInterior V`, `vPolyhedron V` is nonempty. -/
theorem HasZeroMemInterior.nonempty {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    (vPolyhedron V).Nonempty :=
  ⟨0, hV.zero_mem⟩

/-- Under `HasZeroMemInterior V`, `Fin m` is nonempty (`m > 0`). -/
theorem HasZeroMemInterior.nonempty_cols {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    Nonempty (Fin m) := by
  obtain ⟨p, -, hp1, -⟩ := hV.zero_mem
  rcases isEmpty_or_nonempty (Fin m) with hemp | hne
  · simp [Finset.univ_eq_empty] at hp1
  · exact hne

/-- Convexity of `vPolyhedron V` projected from `HasZeroMemInterior V`. -/
theorem HasZeroMemInterior.convex {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (_hV : HasZeroMemInterior V) :
    Convex ℝ (vPolyhedron V) :=
  convex_vPolyhedron V

/-- Compactness of `vPolyhedron V` projected from `HasZeroMemInterior V`. -/
theorem HasZeroMemInterior.isCompact {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (_hV : HasZeroMemInterior V) :
    IsCompact (vPolyhedron V) :=
  isCompact_vPolyhedron V

/-- Closedness of `vPolyhedron V` projected from `HasZeroMemInterior V`. -/
theorem HasZeroMemInterior.isClosed {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (_hV : HasZeroMemInterior V) :
    IsClosed (vPolyhedron V) :=
  isClosed_vPolyhedron V

/-- Boundedness of `vPolyhedron V` projected from `HasZeroMemInterior V`. -/
theorem HasZeroMemInterior.isBounded {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (_hV : HasZeroMemInterior V) :
    Bornology.IsBounded (vPolyhedron V) :=
  isBounded_vPolyhedron V

/-- Bundle `vPolyhedron V` as a `ConvexBody (EuclideanSpace ℝ (Fin n))` under
`HasZeroMemInterior V`. -/
def HasZeroMemInterior.to_convexBody {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := vPolyhedron V
  convex' := convex_vPolyhedron V
  isCompact' := isCompact_vPolyhedron V
  nonempty' := hV.nonempty

/-- Carrier set of `hV.to_convexBody` is `vPolyhedron V`. -/
@[simp, grind =]
theorem HasZeroMemInterior.coe_to_convexBody {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    (hV.to_convexBody : Set (EuclideanSpace ℝ (Fin n))) = vPolyhedron V :=
  rfl

/-- Under `HasZeroMemInterior V`, the linear map `V.mulVec` is surjective. -/
theorem HasZeroMemInterior.surjective_mulVec {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    Function.Surjective V.mulVec := by
  intro y
  obtain ⟨r, hr_pos, hr⟩ := (hV.absorbent (WithLp.toLp 2 y)).exists_pos
  have hmem : WithLp.toLp 2 y ∈ r • vPolyhedron V := hr r (Real.norm_of_nonneg hr_pos.le).ge rfl
  obtain ⟨x, ⟨q, -, -, hxq⟩, hrx⟩ := Set.mem_smul_set.mp hmem
  refine ⟨r • q, ?_⟩
  rw [Matrix.mulVec_smul, ← hxq]
  exact congrArg WithLp.ofLp hrx

/-- Under `HasZeroMemInterior V`, there exists a strictly positive convex weight vector `p` with
`V *ᵥ p = 0` and `∑ j, p j = 1`. -/
theorem HasZeroMemInterior.exists_pos_sum_eq_one_mulVec_eq_zero {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) :
    ∃ p : Fin m → ℝ, (∀ j, 0 < p j) ∧ ∑ j, p j = 1 ∧ V *ᵥ p = 0 := by
  have hne : Nonempty (Fin m) := hV.nonempty_cols
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    simpa using (Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := Fin m))
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hV.mem_nhds_zero
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (V *ᵥ (fun _ : Fin m ↦ (m : ℝ)⁻¹))
  let δ : ℝ := ε / (2 * (‖x₀‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  have hy_ball : -(δ • x₀) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    calc δ * ‖x₀‖ = (ε / 2) * (‖x₀‖ / (‖x₀‖ + 1)) := by dsimp [δ]; field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith))
        (half_pos hε_pos)
      _ < ε := by linarith
  obtain ⟨q, hq0, -, hq_eq⟩ := hε_ball hy_ball
  let p0 : Fin m → ℝ := fun j ↦ q j + δ * (m : ℝ)⁻¹
  have hp0_pos : ∀ j, 0 < p0 j := fun j ↦ add_pos_of_nonneg_of_pos (hq0 j) (by positivity)
  have hsum_pos : 0 < ∑ j : Fin m, p0 j :=
    Finset.sum_pos (fun j _ ↦ hp0_pos j) Finset.univ_nonempty
  refine ⟨fun j ↦ p0 j / ∑ k, p0 k, fun j ↦ div_pos (hp0_pos j) hsum_pos, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hsum_pos.ne']
  · have hp0_mulVec : V *ᵥ p0 = 0 := by
      have hp0_split : p0 = q + δ • (fun _ : Fin m ↦ (m : ℝ)⁻¹) := by ext j; simp [p0]
      have hy_ofLp : (-(δ • x₀)).ofLp = -(δ • x₀.ofLp) := rfl
      rw [hp0_split, Matrix.mulVec_add, Matrix.mulVec_smul, ← hq_eq, hy_ofLp]
      exact neg_add_cancel _
    have hnorm_eq : (fun j ↦ p0 j / ∑ k, p0 k) = (∑ k, p0 k)⁻¹ • p0 := by
      ext j; simp [div_eq_inv_mul]
    rw [hnorm_eq, Matrix.mulVec_smul, hp0_mulVec, smul_zero]

/-- Under `HasZeroMemInterior V`, there exists a strictly positive vector `p` with `V *ᵥ p = 0`. -/
theorem HasZeroMemInterior.exists_pos_mulVec_eq_zero {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    ∃ p : Fin m → ℝ, (∀ j, 0 < p j) ∧ V *ᵥ p = 0 := by
  obtain ⟨p, hp_pos, -, hp_zero⟩ := hV.exists_pos_sum_eq_one_mulVec_eq_zero
  exact ⟨p, hp_pos, hp_zero⟩

/-- Helper: surjectivity of `V.mulVec` together with a strictly positive kernel vector summing to
`1` implies `HasZeroMemInterior V`. -/
private lemma hasZeroMemInterior_of_surjective_of_exists_pos_sum_eq_one {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hsurj : Function.Surjective V.mulVec)
    (hp : ∃ p : Fin m → ℝ, (∀ j, 0 < p j) ∧ ∑ j, p j = 1 ∧ V *ᵥ p = 0) :
    HasZeroMemInterior V := by
  obtain ⟨q₀, hq₀_pos, hq₀_sum, hq₀_zero⟩ := hp
  have hne : Nonempty (Fin m) := by
    rcases isEmpty_or_nonempty (Fin m) with hemp | hne
    · simp [Finset.univ_eq_empty] at hq₀_sum
    · exact hne
  have hq₀_le_one : ∀ j, q₀ j ≤ 1 := fun j ↦
    hq₀_sum ▸ Finset.single_le_sum (fun k _ ↦ (hq₀_pos k).le) (Finset.mem_univ j)
  let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty q₀
  have hcmin_pos : 0 < cmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hq₀_pos j
  have hcmin_le : ∀ j, cmin ≤ q₀ j := fun j ↦ Finset.inf'_le q₀ (Finset.mem_univ j)
  have hbasis : ∀ i : Fin n, ∃ u : Fin m → ℝ, V *ᵥ u = Pi.single i 1 := fun i ↦
    hsurj (Pi.single i 1)
  choose u hu using hbasis
  let C : ℝ := ∑ j : Fin m, ∑ i : Fin n, |u i j|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  let r : ℝ := cmin / (2 * C + 1)
  have hr_pos : 0 < r := div_pos hcmin_pos (by positivity)
  refine mem_interior.mpr ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ?_, isOpen_ball,
    mem_ball_self hr_pos⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  let ux : Fin m → ℝ := fun j ↦ ∑ i : Fin n, x i * u i j
  have hux_mulVec : V *ᵥ ux = x.ofLp := by
    ext k
    simp only [ux, Matrix.mulVec, dotProduct]
    calc ∑ j : Fin m, V k j * ∑ i : Fin n, x i * u i j
        = ∑ j : Fin m, ∑ i : Fin n, x i * (V k j * u i j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ i : Fin n, x i * ∑ j : Fin m, V k j * u i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i : Fin n, x i * (V *ᵥ u i) k := rfl
      _ = ∑ i : Fin n, x i * (Pi.single i (1 : ℝ) : Fin n → ℝ) k := by simp_rw [hu]
      _ = x k := by simp [Pi.single_apply]
  have hx_coord : ∀ i : Fin n, |x i| ≤ ‖x‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hux_abs : ∀ j : Fin m, |ux j| ≤ ‖x‖ * ∑ i : Fin n, |u i j| := fun j ↦ by
    calc |ux j| ≤ ∑ i : Fin n, |x i * u i j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |x i| * |u i j| := by simp [abs_mul]
      _ ≤ ∑ i : Fin n, ‖x‖ * |u i j| :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx_coord i) (abs_nonneg _)
      _ = ‖x‖ * ∑ i : Fin n, |u i j| := by rw [Finset.mul_sum]
  have hux_le_C : ∀ j : Fin m, |ux j| ≤ ‖x‖ * C := fun j ↦
    (hux_abs j).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun k ↦ ∑ i : Fin n, |u i k|)
        (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _) (Finset.mem_univ j))
      (norm_nonneg x))
  have hsum_abs : |∑ k : Fin m, ux k| ≤ ‖x‖ * C := by
    calc |∑ k : Fin m, ux k| ≤ ∑ k : Fin m, |ux k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, ‖x‖ * ∑ i : Fin n, |u i k| := Finset.sum_le_sum fun k _ ↦ hux_abs k
      _ = ‖x‖ * C := by simp [C, Finset.mul_sum]
  let q : Fin m → ℝ := fun j ↦ (1 - ∑ k : Fin m, ux k) * q₀ j + ux j
  refine ⟨q, fun j ↦ ?_, ?_, ?_⟩
  · have h1 : (∑ k : Fin m, ux k) * q₀ j ≤ ‖x‖ * C := by
      calc (∑ k : Fin m, ux k) * q₀ j ≤ |∑ k : Fin m, ux k| * q₀ j :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hq₀_pos j).le
        _ ≤ (‖x‖ * C) * 1 :=
            mul_le_mul hsum_abs (hq₀_le_one j) (hq₀_pos j).le (mul_nonneg (norm_nonneg x) hC_nonneg)
        _ = ‖x‖ * C := mul_one _
    have h2 : -ux j ≤ ‖x‖ * C := (neg_le_abs (ux j)).trans (hux_le_C j)
    have h3 : 2 * C * ‖x‖ < cmin := by
      have hlt : (2 * C + 1) * ‖x‖ < (2 * C + 1) * r :=
        mul_lt_mul_of_pos_left hx (by positivity)
      have hdiv : (2 * C + 1) * r = cmin := by
        simp [r]
        field_simp [(show (0 : ℝ) < 2 * C + 1 by positivity).ne']
      linarith [norm_nonneg x]
    have h4 : 2 * C * ‖x‖ < q₀ j := h3.trans_le (hcmin_le j)
    dsimp only [q]
    linarith
  · calc ∑ j : Fin m, q j
        = (1 - ∑ k : Fin m, ux k) * (∑ j : Fin m, q₀ j) + ∑ j : Fin m, ux j := by
          simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 1 := by rw [hq₀_sum, mul_one, sub_add_cancel]
  · have hq_split : q = (1 - ∑ k : Fin m, ux k) • q₀ + ux := by ext j; simp [q]
    rw [hq_split, Matrix.mulVec_add, Matrix.mulVec_smul, hq₀_zero, smul_zero, zero_add,
      hux_mulVec]

/-- Algebraic characterization of `HasZeroMemInterior V` with a normalized positive kernel
vector (`∑ j, p j = 1`), holding unconditionally for all `n, m : ℕ`. -/
theorem hasZeroMemInterior_iff_surjective_and_exists_pos_sum_eq_one {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} :
    HasZeroMemInterior V ↔
      Function.Surjective V.mulVec ∧
        ∃ p : Fin m → ℝ, (∀ j, 0 < p j) ∧ ∑ j, p j = 1 ∧ V *ᵥ p = 0 :=
  ⟨fun hV ↦ ⟨hV.surjective_mulVec, hV.exists_pos_sum_eq_one_mulVec_eq_zero⟩,
    fun ⟨hsurj, hp⟩ ↦ hasZeroMemInterior_of_surjective_of_exists_pos_sum_eq_one hsurj hp⟩

/-- Algebraic characterization of `HasZeroMemInterior V` for all `n, m : ℕ` (recording column
nonemptiness explicitly to handle `n = m = 0`). -/
theorem hasZeroMemInterior_iff_nonempty_and_surjective_and_exists_pos {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} :
    HasZeroMemInterior V ↔
      Nonempty (Fin m) ∧ Function.Surjective V.mulVec ∧
        ∃ p : Fin m → ℝ, (∀ j, 0 < p j) ∧ V *ᵥ p = 0 := by
  constructor
  · intro hV
    exact ⟨hV.nonempty_cols, hV.surjective_mulVec, hV.exists_pos_mulVec_eq_zero⟩
  · rintro ⟨hne, hsurj, p, hp_pos, hp_zero⟩
    have hsum_pos : 0 < ∑ j : Fin m, p j :=
      Finset.sum_pos (fun j _ ↦ hp_pos j) Finset.univ_nonempty
    refine hasZeroMemInterior_of_surjective_of_exists_pos_sum_eq_one hsurj
      ⟨fun j ↦ p j / ∑ k, p k, fun j ↦ div_pos (hp_pos j) hsum_pos, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hsum_pos.ne']
    · have hnorm : (fun j ↦ p j / ∑ k, p k) = (∑ k, p k)⁻¹ • p := by
        ext j; simp [div_eq_inv_mul]
      rw [hnorm, Matrix.mulVec_smul, hp_zero, smul_zero]

/-- Algebraic characterization of `HasZeroMemInterior V` when `m ≠ 0`: `0 ∈ int(vPolyhedron V)` iff
`V.mulVec` is surjective and `∃ p > 0, V *ᵥ p = 0`. -/
theorem hasZeroMemInterior_iff_surjective_and_exists_pos {n m : ℕ} [NeZero m]
    {V : Matrix (Fin n) (Fin m) ℝ} :
    HasZeroMemInterior V ↔
      Function.Surjective V.mulVec ∧ ∃ p : Fin m → ℝ, (∀ j, 0 < p j) ∧ V *ᵥ p = 0 := by
  rw [hasZeroMemInterior_iff_nonempty_and_surjective_and_exists_pos]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

end ZeroMemInterior

/-! ### Minkowski Functional `polyGauge` and LP Formulations -/

section MinkowskiGauge

/-- The Minkowski functional (polyhedral gauge) associated with `vPolyhedron V`. -/
noncomputable def polyGauge {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gauge (vPolyhedron V) x

/-- Identification of `polyGauge V` with Mathlib's `gauge (vPolyhedron V)`. -/
theorem polyGauge_eq_gauge {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyGauge V x = gauge (vPolyhedron V) x :=
  rfl

/-- Definitional unfolding of `polyGauge` as an infimum of positive scaling factors. -/
theorem polyGauge_def {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyGauge V x = sInf {r : ℝ | 0 < r ∧ x ∈ r • vPolyhedron V} :=
  rfl

/-- Evaluation of `polyGauge` at a point equals `gauge (vPolyhedron V) x`. -/
@[grind =]
theorem polyGauge_apply {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyGauge V x = gauge (vPolyhedron V) x :=
  rfl

/-- `polyGauge V x` is always nonnegative. -/
theorem polyGauge_nonneg {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ polyGauge V x :=
  gauge_nonneg x

/-- `polyGauge V 0 = 0`. -/
@[simp, grind =]
theorem polyGauge_zero {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    polyGauge V 0 = 0 :=
  gauge_zero

/-- Positive homogeneity of `polyGauge V` for nonnegative scalars. -/
theorem polyGauge_smul_of_nonneg {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyGauge V (c • x) = c * polyGauge V x :=
  gauge_smul_of_nonneg hc x

/-- Every generator column `colVec V j` has `polyGauge V (colVec V j) ≤ 1`. -/
theorem polyGauge_colVec_le_one {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    polyGauge V (colVec V j) ≤ 1 :=
  gauge_le_one_of_mem (colVec_mem_vPolyhedron V j)

/-- Triangle inequality (subadditivity) for `polyGauge V` under `HasZeroMemInterior V`. -/
theorem polyGauge_add_le {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x y : EuclideanSpace ℝ (Fin n)) :
    polyGauge V (x + y) ≤ polyGauge V x + polyGauge V y :=
  gauge_add_le (convex_vPolyhedron V) hV.absorbent x y

/-- Global convexity of `polyGauge V` under `HasZeroMemInterior V`. -/
theorem convexOn_polyGauge {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    ConvexOn ℝ Set.univ (polyGauge V) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc polyGauge V (a • x + b • y)
      ≤ polyGauge V (a • x) + polyGauge V (b • y) := polyGauge_add_le hV _ _
    _ = a * polyGauge V x + b * polyGauge V y := by
        rw [polyGauge_smul_of_nonneg V ha, polyGauge_smul_of_nonneg V hb]

/-- Sublevel set `{x | polyGauge V x ≤ 1}` coincides with `vPolyhedron V` under
`HasZeroMemInterior V`. -/
theorem polyGauge_le_one_iff_mem {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {x : EuclideanSpace ℝ (Fin n)} :
    polyGauge V x ≤ 1 ↔ x ∈ vPolyhedron V := by
  rw [polyGauge_eq_gauge, gauge_le_one_iff_mem_closure (convex_vPolyhedron V) hV.mem_nhds_zero,
    (isClosed_vPolyhedron V).closure_eq]

/-- For `t > 0`, `polyGauge V x ≤ t` holds if and only if `x ∈ t • vPolyhedron V`. -/
theorem polyGauge_le_iff_mem_smul {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} :
    polyGauge V x ≤ t ↔ x ∈ t • vPolyhedron V :=
  hV.to_convexBody.gauge_le_iff_mem_smul hV ht

/-- Interior characterization: `x ∈ interior (vPolyhedron V) ↔ polyGauge V x < 1`. -/
theorem mem_interior_vPolyhedron_iff_polyGauge_lt_one {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (vPolyhedron V) ↔ polyGauge V x < 1 :=
  (gauge_lt_one_iff_mem_interior (convex_vPolyhedron V) hV.mem_nhds_zero).symm

/-- Frontier characterization: `polyGauge V x = 1 ↔ x ∈ frontier (vPolyhedron V)`. -/
theorem polyGauge_eq_one_iff_mem_frontier {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {x : EuclideanSpace ℝ (Fin n)} :
    polyGauge V x = 1 ↔ x ∈ frontier (vPolyhedron V) :=
  gauge_eq_one_iff_mem_frontier (convex_vPolyhedron V) hV.mem_nhds_zero

/-- Positive definiteness: `0 < polyGauge V x ↔ x ≠ 0` under `HasZeroMemInterior V`. -/
theorem polyGauge_pos_iff {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {x : EuclideanSpace ℝ (Fin n)} :
    0 < polyGauge V x ↔ x ≠ 0 :=
  hV.to_convexBody.gauge_pos_iff hV

/-- Strict positivity away from the origin under `HasZeroMemInterior V`. -/
theorem polyGauge_pos_of_ne_zero {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < polyGauge V x :=
  (polyGauge_pos_iff hV).mpr hx

/-- Vanishing characterization: `polyGauge V x = 0 ↔ x = 0` under `HasZeroMemInterior V`. -/
theorem polyGauge_eq_zero_iff {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {x : EuclideanSpace ℝ (Fin n)} :
    polyGauge V x = 0 ↔ x = 0 :=
  gauge_eq_zero hV.absorbent ((NormedSpace.isVonNBounded_iff ℝ).mpr (isBounded_vPolyhedron V))

/-- Norm equivalence (radial unboundedness and linear upper growth) of `polyGauge V` under
`HasZeroMemInterior V`. -/
theorem exists_polyGauge_equiv_norm {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : EuclideanSpace ℝ (Fin n), c * ‖x‖ ≤ polyGauge V x ∧ polyGauge V x ≤ C * ‖x‖ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV.mem_nhds_zero
  obtain ⟨R, hR_sub⟩ := (isBounded_vPolyhedron V).subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hR'_sub : vPolyhedron V ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R' :=
    hR_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  refine ⟨R'⁻¹, r⁻¹, inv_pos.mpr hR'_pos, inv_pos.mpr hr_pos, fun x ↦ ⟨?_, ?_⟩⟩
  · have hlow : ‖x‖ / R' ≤ polyGauge V x :=
      le_gauge_of_subset_closedBall hV.absorbent hR'_pos.le hR'_sub
    simpa [div_eq_inv_mul] using hlow
  · have hhi : r * polyGauge V x ≤ ‖x‖ := mul_gauge_le_norm hr_sub
    calc polyGauge V x = r⁻¹ * (r * polyGauge V x) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
      _ ≤ r⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hr_pos.le)

/-- Global Lipschitz continuity of `polyGauge V` under `HasZeroMemInterior V`. -/
theorem lipschitz_polyGauge {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    ∃ K : ℝ≥0, LipschitzWith K (polyGauge V) :=
  (convex_vPolyhedron V).lipschitz_gauge hV.mem_nhds_zero

/-- Continuity of `polyGauge V` under `HasZeroMemInterior V`. -/
theorem continuous_polyGauge {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    Continuous (polyGauge V) :=
  continuous_gauge (convex_vPolyhedron V) hV.mem_nhds_zero

/-- Local Lipschitz regularity of `polyGauge V` on open balls under `HasZeroMemInterior V`. -/
theorem locallyLipschitz_polyGauge {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (polyGauge V) (Metric.ball x r) := by
  obtain ⟨K, hK⟩ := lipschitz_polyGauge hV
  exact fun _ ↦ ⟨1, zero_lt_one, K, hK.lipschitzOnWith⟩

/-- Identification of `polyGauge V x` with the inner support function of the polar convex body
`hV.to_convexBody.polarBody hV`. -/
theorem polyGauge_eq_innerSupportFun_polarBody {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x : EuclideanSpace ℝ (Fin n)) :
    polyGauge V x = (hV.to_convexBody.polarBody hV).innerSupportFun x :=
  hV.to_convexBody.gauge_eq_innerSupportFun_polarBody hV x

/-- Primal LP lower bound: every nonnegative representation `V *ᵥ p = x.ofLp` satisfies
`polyGauge V x ≤ ∑ j, p j`. -/
theorem polyGauge_le_sum_of_mulVec_eq {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (hpx : V *ᵥ p = x.ofLp) :
    polyGauge V x ≤ ∑ j, p j := by
  have hs0 : 0 ≤ ∑ j, p j := Finset.sum_nonneg fun j _ ↦ hp0 j
  rcases hs0.eq_or_lt with hs | hs_pos
  · have hp_zero : ∀ j, p j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hp0 k).mp hs.symm j (Finset.mem_univ j)
    have hx0 : x = 0 := by
      apply WithLp.ofLp_injective
      rw [← hpx]
      ext i
      simp [Matrix.mulVec, dotProduct, hp_zero]
    rw [hx0, polyGauge_zero, ← hs]
  · refine gauge_le_of_mem hs_pos.le ?_
    refine (Set.mem_smul_set_iff_inv_smul_mem₀ hs_pos.ne' _ _).mpr ?_
    refine ⟨(∑ k, p k)⁻¹ • p, fun j ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hp0 j), ?_, ?_⟩
    · simp [← Finset.mul_sum, inv_mul_cancel₀ hs_pos.ne']
    · rw [Matrix.mulVec_smul, hpx]
      rfl

/-- Primal LP attainment: under `HasZeroMemInterior V`, there exists `p ≥ 0` with `V *ᵥ p = x.ofLp`
and `∑ j, p j = polyGauge V x`. -/
theorem exists_primal_attained_polyGauge {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ p : Fin m → ℝ, (∀ j, 0 ≤ p j) ∧ V *ᵥ p = x.ofLp ∧ ∑ j, p j = polyGauge V x := by
  by_cases hx : x = 0
  · refine ⟨0, fun _ ↦ le_rfl, ?_, by simp [hx]⟩
    simp [hx]
  · have hr_pos : 0 < polyGauge V x := polyGauge_pos_of_ne_zero hV hx
    have hmem : x ∈ polyGauge V x • vPolyhedron V :=
      (polyGauge_le_iff_mem_smul hV hr_pos).mp le_rfl
    obtain ⟨q, hq0, hq1, hqx⟩ := (Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne' _ _).mp hmem
    refine ⟨polyGauge V x • q, fun j ↦ mul_nonneg hr_pos.le (hq0 j), ?_, ?_⟩
    · rw [Matrix.mulVec_smul, ← hqx]
      change polyGauge V x • ((polyGauge V x)⁻¹ • x.ofLp) = x.ofLp
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hq1, mul_one]

/-- `polyGauge V x` is the least objective value of the primal LP. -/
theorem isLeast_primal_polyGauge {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x : EuclideanSpace ℝ (Fin n)) :
    IsLeast ((fun p : Fin m → ℝ ↦ ∑ j, p j) '' {p | (∀ j, 0 ≤ p j) ∧ V *ᵥ p = x.ofLp})
      (polyGauge V x) := by
  obtain ⟨p, hp0, hpx, hpsum⟩ := exists_primal_attained_polyGauge hV x
  refine ⟨⟨p, ⟨hp0, hpx⟩, hpsum⟩, ?_⟩
  rintro _ ⟨q, ⟨hq0, hqx⟩, rfl⟩
  exact polyGauge_le_sum_of_mulVec_eq hq0 hqx

/-- Primal LP representation of `polyGauge V x` under `HasZeroMemInterior V`. -/
theorem polyGauge_eq_sInf_primal {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x : EuclideanSpace ℝ (Fin n)) :
    polyGauge V x =
      sInf ((fun p : Fin m → ℝ ↦ ∑ j, p j) '' {p | (∀ j, 0 ≤ p j) ∧ V *ᵥ p = x.ofLp}) :=
  (isLeast_primal_polyGauge hV x).csInf_eq.symm

/-- Weak duality upper bound: if `⟪h, colVec V j⟫_ℝ ≤ 1` for all `j`, then
`⟪h, x⟫_ℝ ≤ polyGauge V x`. -/
theorem inner_le_polyGauge_of_mem_hPolyhedron {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {h x : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ j, ⟪h, colVec V j⟫_ℝ ≤ 1) :
    ⟪h, x⟫_ℝ ≤ polyGauge V x := by
  obtain ⟨p, hp0, hpx, hpsum⟩ := exists_primal_attained_polyGauge hV x
  have hx_sum : x = ∑ j : Fin m, p j • colVec V j := by
    rw [← toLp_mulVec_eq_sum_smul_colVec, hpx]
  calc ⟪h, x⟫_ℝ = ∑ j : Fin m, p j * ⟪h, colVec V j⟫_ℝ := by
        rw [hx_sum, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right]
    _ ≤ ∑ j : Fin m, p j * 1 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hh j) (hp0 j)
    _ = polyGauge V x := by simp [hpsum]

/-- Dual LP attainment via strong linear programming duality: under `HasZeroMemInterior V`, for
every `x` there exists `h ∈ hPolyhedron Vᵀ` attaining `⟪h, x⟫_ℝ = polyGauge V x`. -/
theorem exists_dual_attained_polyGauge {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ h : EuclideanSpace ℝ (Fin n), (∀ j, ⟪h, colVec V j⟫_ℝ ≤ 1) ∧ ⟪h, x⟫_ℝ = polyGauge V x := by
  obtain ⟨p₀, hp₀0, hp₀x, hp₀sum⟩ := exists_primal_attained_polyGauge hV x
  have hP : ∃ p : Fin m → ℝ, LinearProgramming.IsPrimalFeasible V x.ofLp p :=
    ⟨p₀, hp₀x, hp₀0⟩
  have hD : ∃ y : Fin n → ℝ, LinearProgramming.IsDualFeasible V (fun _ ↦ (1 : ℝ)) y :=
    ⟨0, fun j ↦ by simp⟩
  obtain ⟨pOpt, yOpt, hpOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  have hsum_opt : (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ pOpt = polyGauge V x := by
    have hsum_eq : (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ pOpt = ∑ j, pOpt j := by
      simp [dotProduct]
    have hle1 : polyGauge V x ≤ (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ pOpt := by
      rw [hsum_eq]
      exact polyGauge_le_sum_of_mulVec_eq hpOpt.isPrimalFeasible.nonneg
        hpOpt.isPrimalFeasible.mulVec_eq
    have hle2 : (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ pOpt ≤ polyGauge V x := by
      calc (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ pOpt
          ≤ (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ p₀ := hpOpt.le_dotProduct ⟨hp₀x, hp₀0⟩
        _ = ∑ j, p₀ j := by simp [dotProduct]
        _ = polyGauge V x := hp₀sum
    exact le_antisymm hle2 hle1
  refine ⟨WithLp.toLp 2 yOpt, fun j ↦ ?_, ?_⟩
  · rw [inner_colVec_eq_transpose_mulVec]
    exact hyOpt.isDualFeasible.le j
  · rw [inner_toLp_left, dotProduct_comm, ← hEq, hsum_opt]

/-- `polyGauge V x` is the greatest value of the dual LP objective `⟪h, x⟫_ℝ` over
`hPolyhedron Vᵀ`. -/
theorem isGreatest_dual_polyGauge {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x : EuclideanSpace ℝ (Fin n)) :
    IsGreatest ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, x⟫_ℝ) '' {h | ∀ j, ⟪h, colVec V j⟫_ℝ ≤ 1})
      (polyGauge V x) := by
  obtain ⟨h, hhV, hhx⟩ := exists_dual_attained_polyGauge hV x
  refine ⟨⟨h, hhV, hhx⟩, ?_⟩
  rintro _ ⟨h', hh', rfl⟩
  exact inner_le_polyGauge_of_mem_hPolyhedron hV hh'

/-- Dual LP representation of `polyGauge V x` under `HasZeroMemInterior V`. -/
theorem polyGauge_eq_sSup_dual {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x : EuclideanSpace ℝ (Fin n)) :
    polyGauge V x =
      sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, x⟫_ℝ) '' {h | ∀ j, ⟪h, colVec V j⟫_ℝ ≤ 1}) :=
  (isGreatest_dual_polyGauge hV x).csSup_eq.symm

end MinkowskiGauge

/-! ### Subdifferential of `polyGauge` -/

section Subdifferential

/-- Subgradient characterization for `polyGauge V` with respect to `innerₗ`: `h ∈ ∂(polyGauge V)(x)`
if and only if `⟪h, y - x⟫_ℝ ≤ polyGauge V y - polyGauge V x` for all `y`. -/
theorem mem_subdifferential_polyGauge_iff {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    {x h : EuclideanSpace ℝ (Fin n)} :
    h ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (polyGauge V z : EReal)) x ↔
      ∀ y : EuclideanSpace ℝ (Fin n), ⟪h, y - x⟫_ℝ ≤ polyGauge V y - polyGauge V x := by
  rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin n))) (polyGauge V)]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]
  exact ⟨fun hy ↦ le_sub_iff_add_le'.mpr hy, fun hy ↦ le_sub_iff_add_le'.mp hy⟩

/-- Explicit polyhedral representation of the subdifferential of `polyGauge V` under
`HasZeroMemInterior V`:
`∂(polyGauge V)(x) = {h | ⟪h, x⟫_ℝ = polyGauge V x ∧ ∀ j, ⟪h, colVec V j⟫_ℝ ≤ 1}`. -/
theorem subdifferential_polyGauge_eq {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (polyGauge V z : EReal)) x =
      {h | ⟪h, x⟫_ℝ = polyGauge V x ∧ ∀ j, ⟪h, colVec V j⟫_ℝ ≤ 1} := by
  ext h
  rw [mem_subdifferential_polyGauge_iff, mem_ofPred_eq]
  constructor
  · intro hh
    have hhV : ∀ j : Fin m, ⟪h, colVec V j⟫_ℝ ≤ 1 := by
      intro j
      by_contra hj
      push Not at hj
      set c : ℝ := ⟪h, colVec V j⟫_ℝ
      have hc1 : 0 < c - 1 := sub_pos.mpr hj
      let k : ℝ := max 0 ((⟪h, x⟫_ℝ - polyGauge V x) / (c - 1)) + 1
      have hk_pos : 0 < k := by positivity
      have hk_gt : (⟪h, x⟫_ℝ - polyGauge V x) / (c - 1) < k :=
        lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
      have hk_ineq := hh (k • colVec V j)
      have hgk : polyGauge V (k • colVec V j) ≤ k := by
        rw [polyGauge_smul_of_nonneg V hk_pos.le]
        simpa using mul_le_of_le_one_right hk_pos.le (polyGauge_colVec_le_one V j)
      have hin : ⟪h, k • colVec V j - x⟫_ℝ = k * c - ⟪h, x⟫_ℝ := by
        rw [inner_sub_right, real_inner_smul_right]
      have hbad : k * (c - 1) ≤ ⟪h, x⟫_ℝ - polyGauge V x := by linarith
      have hgood : ⟪h, x⟫_ℝ - polyGauge V x < k * (c - 1) := (div_lt_iff₀ hc1).mp hk_gt
      linarith
    refine ⟨le_antisymm (inner_le_polyGauge_of_mem_hPolyhedron hV hhV) ?_, hhV⟩
    have h0 := hh 0
    rw [polyGauge_zero, zero_sub, zero_sub, inner_neg_right, neg_le_neg_iff] at h0
    exact h0
  · rintro ⟨hhx, hhV⟩ y
    have hy : ⟪h, y⟫_ℝ ≤ polyGauge V y := inner_le_polyGauge_of_mem_hPolyhedron hV hhV
    rw [inner_sub_right, hhx]
    linarith

/-- Nonemptiness of the subdifferential `∂(polyGauge V)(x)` under `HasZeroMemInterior V`. -/
theorem nonempty_subdifferential_polyGauge {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (polyGauge V z : EReal)) x).Nonempty := by
  obtain ⟨h, hhV, hhx⟩ := exists_dual_attained_polyGauge hV x
  exact ⟨h, (subdifferential_polyGauge_eq hV x).symm ▸ ⟨hhx, hhV⟩⟩

/-- Under `HasZeroMemInterior V`, the dual H-polyhedron `hPolyhedron Vᵀ` is compact. -/
theorem isCompact_hPolyhedron_transpose {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    IsCompact (hPolyhedron Vᵀ) := by
  rw [hPolyhedron_transpose_eq_oneSidedPolar]
  exact hV.to_convexBody.isCompact_oneSidedPolar hV

/-- Under `HasZeroMemInterior V`, the origin lies in the interior of the dual H-polyhedron
`hPolyhedron Vᵀ`. -/
theorem zero_mem_interior_hPolyhedron_transpose {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (hPolyhedron Vᵀ) := by
  rw [hPolyhedron_transpose_eq_oneSidedPolar, ← hV.coe_to_convexBody,
    ← hV.to_convexBody.coe_polarBody hV]
  exact hV.to_convexBody.zero_mem_interior_polarBody hV

/-- Under `HasZeroMemInterior V`, the subdifferential `∂(polyGauge V)(x)` is compact. -/
theorem isCompact_subdifferential_polyGauge {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (polyGauge V z : EReal)) x) := by
  rw [subdifferential_polyGauge_eq hV x]
  have heq :
      {h : EuclideanSpace ℝ (Fin n) | ⟪h, x⟫_ℝ = polyGauge V x ∧ ∀ j, ⟪h, colVec V j⟫_ℝ ≤ 1} =
      hPolyhedron Vᵀ ∩ {h : EuclideanSpace ℝ (Fin n) | ⟪h, x⟫_ℝ = polyGauge V x} := by
    ext h
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_hPolyhedron_transpose_iff, and_comm]
  rw [heq]
  exact (isCompact_hPolyhedron_transpose hV).inter_right
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)

/-- Convexity of the subdifferential `∂(polyGauge V)(x)`. -/
theorem convex_subdifferential_polyGauge {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (polyGauge V z : EReal)) x) :=
  TauCeti.convex_subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun z ↦ (polyGauge V z : EReal)) x

/-- Closedness of the subdifferential `∂(polyGauge V)(x)`. -/
theorem isClosed_subdifferential_polyGauge {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (polyGauge V z : EReal)) x) :=
  TauCeti.isClosed_subdifferential (B := innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun z ↦ (continuous_const.inner continuous_id :
      Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪z, y⟫_ℝ))
    (fun z ↦ (polyGauge V z : EReal)) x

/-- Positive scaling invariance of the subdifferential of `polyGauge V`: for `c > 0`,
`∂(polyGauge V)(c • x) = ∂(polyGauge V)(x)`. -/
theorem subdifferential_polyGauge_smul_of_pos {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (polyGauge V z : EReal)) (c • x) =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (polyGauge V z : EReal)) x := by
  rw [subdifferential_polyGauge_eq hV, subdifferential_polyGauge_eq hV]
  ext h
  simp only [mem_ofPred_eq, real_inner_smul_right, polyGauge_smul_of_nonneg V hc.le,
    mul_eq_mul_left_iff, hc.ne', or_false]

end Subdifferential

/-! ### Directional Maximization and Trajectory Integral Formula -/

section TrajectoryDerivative

private lemma mem_subdifferential_toDual_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x h : E) :
    InnerProductSpace.toDual ℝ E h ∈
        TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x ↔
      h ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  simp only [LinearMap.flip_apply, topDualPairing_apply, InnerProductSpace.toDual_apply_apply,
    innerₗ_apply_apply, real_inner_comm]

private lemma image_eval_subdifferential_dual_eq_inner {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    (fun ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ ℓ v) ''
        TauCeti.subdifferential (topDualPairing ℝ (EuclideanSpace ℝ (Fin n))).flip
          (fun z ↦ (polyGauge V z : EReal)) x =
      (fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (polyGauge V z : EReal)) x := by
  ext r
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ, ?_, ?_⟩
    · rw [← mem_subdifferential_toDual_iff]
      simpa using hℓ
    · simp [InnerProductSpace.toDual_symm_apply]
  · rintro ⟨h, hh, rfl⟩
    refine ⟨InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) h,
      (mem_subdifferential_toDual_iff (polyGauge V) x h).mpr hh, ?_⟩
    simp [InnerProductSpace.toDual_apply_apply]

/-- Moreau–Rockafellar max-formula for `polyGauge V`: the right directional derivative
`TauCeti.rightDirDeriv (polyGauge V) x v` is the maximum of `⟪h, v⟫_ℝ` over
`h ∈ ∂(polyGauge V)(x)`. -/
theorem isGreatest_inner_subdifferential_polyGauge {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x v : EuclideanSpace ℝ (Fin n)) :
    IsGreatest
      ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (polyGauge V z : EReal)) x)
      (TauCeti.rightDirDeriv (polyGauge V) x v) := by
  rw [← image_eval_subdifferential_dual_eq_inner]
  exact TauCeti.isGreatest_eval_subdifferential_coe (convexOn_polyGauge hV)
    (continuous_polyGauge hV).continuousAt v

/-- Equality of `sSup_{h ∈ ∂(polyGauge V)(x)} ⟪h, v⟫_ℝ` with
`TauCeti.rightDirDeriv (polyGauge V) x v`. -/
theorem sSup_inner_subdifferential_polyGauge_eq_rightDirDeriv {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    (x v : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (polyGauge V z : EReal)) x) =
      TauCeti.rightDirDeriv (polyGauge V) x v :=
  (isGreatest_inner_subdifferential_polyGauge hV x v).csSup_eq

/-- Attainment of the supremum `sSup_{h ∈ ∂(polyGauge V)(x)} ⟪h, v⟫_ℝ` by a subgradient
`h ∈ ∂(polyGauge V)(x)`. -/
theorem exists_mem_subdifferential_polyGauge_inner_eq_sSup {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ∃ h ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (polyGauge V z : EReal)) x,
      ⟪h, v⟫_ℝ =
        sSup ((fun h' : EuclideanSpace ℝ (Fin n) ↦ ⟪h', v⟫_ℝ) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (polyGauge V z : EReal)) x) := by
  obtain ⟨h, hh, hhv⟩ := (isGreatest_inner_subdifferential_polyGauge hV x v).1
  exact ⟨h, hh, hhv.trans (sSup_inner_subdifferential_polyGauge_eq_rightDirDeriv hV x v).symm⟩

/-- LP equivalence for the directional subdifferential supremum: maximizing `⟪h, v⟫_ℝ` over
`∂(polyGauge V)(x)` equals maximizing `⟪h, v⟫_ℝ` subject to `⟪h, x⟫_ℝ = polyGauge V x` and
`∀ j, ⟪h, colVec V j⟫_ℝ ≤ 1`. -/
theorem sSup_inner_subdifferential_polyGauge_eq_lp {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    (x v : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (polyGauge V z : EReal)) x) =
      sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v⟫_ℝ) ''
        {h | ⟪h, x⟫_ℝ = polyGauge V x ∧ ∀ j, ⟪h, colVec V j⟫_ℝ ≤ 1}) := by
  rw [subdifferential_polyGauge_eq hV x]

/-- Coordinate dot-product LP form of the directional subdifferential supremum. -/
theorem sSup_inner_subdifferential_polyGauge_eq_dotProduct_lp {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    (x v : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (polyGauge V z : EReal)) x) =
      sSup ((fun h : Fin n → ℝ ↦ h ⬝ᵥ v.ofLp) ''
        {h | h ⬝ᵥ x.ofLp = polyGauge V x ∧ ∀ j, (Vᵀ *ᵥ h) j ≤ 1}) := by
  rw [sSup_inner_subdifferential_polyGauge_eq_lp hV x v]
  congr 1
  ext r
  constructor
  · rintro ⟨h, ⟨hhx, hhV⟩, rfl⟩
    refine ⟨h.ofLp, ⟨?_, fun j ↦ ?_⟩, ?_⟩
    · simpa [inner_eq_dotProduct] using hhx
    · simpa [inner_colVec_eq_transpose_mulVec] using hhV j
    · simp [inner_eq_dotProduct]
  · rintro ⟨h, ⟨hhx, hhV⟩, rfl⟩
    refine ⟨WithLp.toLp 2 h, ⟨?_, fun j ↦ ?_⟩, ?_⟩
    · simpa [inner_toLp_left] using hhx
    · rw [inner_colVec_eq_transpose_mulVec]; exact hhV j
    · simp [inner_toLp_left]

/-- Along an absolutely continuous curve `x` with velocity `v` on `[0, t]` (`t ≥ 0`), the
directional supremum integrand is interval-integrable and integrates to
`polyGauge V (x t) - polyGauge V (x 0)`. -/
private lemma intervalIntegrable_and_integral_sSup_subdifferential_of_ac {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) {t : ℝ} (ht : 0 ≤ t)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv_bdd : ∃ M : ℝ, ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), ‖v τ‖ ≤ M)
    (hv_int : IntervalIntegrable v volume 0 t)
    (hx_rep : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ) :
    IntervalIntegrable
        (fun τ ↦ sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v τ⟫_ℝ) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (polyGauge V z : EReal)) (x τ)))
        volume 0 t ∧
      polyGauge V (x t) - polyGauge V (x 0) =
        ∫ τ in (0 : ℝ)..t,
          sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v τ⟫_ℝ) ''
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (fun z ↦ (polyGauge V z : EReal)) (x τ)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine ⟨?_, ?_⟩
    · simp only [IntervalIntegrable, Set.Ioc_self, integrableOn_empty, and_self]
    · simp
  · have hcons := ODE.isConservativeField_subdifferential_of_convex (locallyLipschitz_polyGauge hV)
    obtain ⟨g, hg_int, hg_rep, hg_ae⟩ := hcons t ht_pos x v hv_bdd hv_int hx_rep
    let φ : ℝ → ℝ := fun τ ↦
      sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v τ⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (polyGauge V z : EReal)) (x τ))
    have hae_eq : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), g τ = φ τ := by
      filter_upwards [hg_ae] with τ hτ
      obtain ⟨d₀, hd₀⟩ := nonempty_subdifferential_polyGauge hV (x τ)
      have hset : ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v τ⟫_ℝ) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (polyGauge V z : EReal)) (x τ)) = {g τ} := by
        ext r
        simp only [mem_image, mem_singleton_iff]
        exact ⟨fun ⟨d, hd, hdr⟩ ↦ hdr ▸ (hτ d hd).symm, fun hr ↦ ⟨d₀, hd₀, hr ▸ (hτ d₀ hd₀).symm⟩⟩
      dsimp only [φ]
      rw [hset, csSup_singleton]
    have hae_uIoc : g =ᵐ[volume.restrict (Set.uIoc 0 t)] φ := by
      rw [Set.uIoc_of_le ht_pos.le]
      exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_eq
    refine ⟨hg_int.congr_ae hae_uIoc, ?_⟩
    have hftc := hg_rep t ⟨ht_pos.le, le_rfl⟩
    have hint_eq : ∫ τ in (0 : ℝ)..t, g τ = ∫ τ in (0 : ℝ)..t, φ τ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [← ae_restrict_iff' measurableSet_uIoc]
      exact hae_uIoc
    linarith

/-- Interval integrability of the subdifferential supremum along an absolutely continuous curve `x`
with velocity `v` on `[0, t]` (`t ≥ 0`). -/
theorem intervalIntegrable_sSup_subdifferential_polyGauge_of_ac {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) {t : ℝ} (ht : 0 ≤ t)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv_bdd : ∃ M : ℝ, ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), ‖v τ‖ ≤ M)
    (hv_int : IntervalIntegrable v volume 0 t)
    (hx_rep : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ) :
    IntervalIntegrable
      (fun τ ↦ sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v τ⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (polyGauge V z : EReal)) (x τ)))
      volume 0 t :=
  (intervalIntegrable_and_integral_sSup_subdifferential_of_ac hV ht hv_bdd hv_int hx_rep).1

/-- Integral chain rule for `polyGauge V` along an absolutely continuous curve `x` with velocity `v`
on `[0, t]` (`t ≥ 0`). -/
theorem polyGauge_sub_eq_integral_sSup_subdifferential_of_ac {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) {t : ℝ} (ht : 0 ≤ t)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv_bdd : ∃ M : ℝ, ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), ‖v τ‖ ≤ M)
    (hv_int : IntervalIntegrable v volume 0 t)
    (hx_rep : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ) :
    polyGauge V (x t) - polyGauge V (x 0) =
      ∫ τ in (0 : ℝ)..t,
        sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v τ⟫_ℝ) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (polyGauge V z : EReal)) (x τ)) :=
  (intervalIntegrable_and_integral_sSup_subdifferential_of_ac hV ht hv_bdd hv_int hx_rep).2

private lemma ac_hypotheses_of_hasDerivAt {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ∀ τ ∈ Set.Icc 0 t, HasDerivAt x (v τ) τ)
    (hv_cont : ContinuousOn v (Set.Icc 0 t)) :
    (∃ M : ℝ, ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), ‖v τ‖ ≤ M) ∧
      IntervalIntegrable v volume 0 t ∧
      (∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hv_cont.norm
  have hv_bdd : ∃ M : ℝ, ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), ‖v τ‖ ≤ M := by
    refine ⟨M, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact hM ⟨τ, hτ, rfl⟩
  have hv_int : IntervalIntegrable v volume 0 t := hv_cont.intervalIntegrable_of_Icc ht
  have hx_rep : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 t := by
      rw [Set.uIcc_of_le hs.1]
      exact Set.Icc_subset_Icc_right hs.2
    have hsub_icc : Set.Icc 0 s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hs.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hx τ (hsub hτ)) ((hv_cont.mono hsub_icc).intervalIntegrable_of_Icc hs.1)
    rw [hftc, add_sub_cancel]
  exact ⟨hv_bdd, hv_int, hx_rep⟩

/-- Interval integrability of the subdifferential supremum along a differentiable trajectory `x`
with continuous velocity `v` on `[0, t]` (`t ≥ 0`). -/
theorem intervalIntegrable_sSup_subdifferential_polyGauge_of_hasDerivAt {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) {t : ℝ} (ht : 0 ≤ t)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ∀ τ ∈ Set.Icc 0 t, HasDerivAt x (v τ) τ)
    (hv_cont : ContinuousOn v (Set.Icc 0 t)) :
    IntervalIntegrable
      (fun τ ↦ sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v τ⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (polyGauge V z : EReal)) (x τ)))
      volume 0 t := by
  obtain ⟨hv_bdd, hv_int, hx_rep⟩ := ac_hypotheses_of_hasDerivAt ht hx hv_cont
  exact intervalIntegrable_sSup_subdifferential_polyGauge_of_ac hV ht hv_bdd hv_int hx_rep

/-- Integral chain rule for `polyGauge V` along a differentiable trajectory `x` with continuous
velocity `v` on `[0, t]` (`t ≥ 0`). -/
theorem polyGauge_sub_eq_integral_sSup_subdifferential_of_hasDerivAt {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) {t : ℝ} (ht : 0 ≤ t)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ∀ τ ∈ Set.Icc 0 t, HasDerivAt x (v τ) τ)
    (hv_cont : ContinuousOn v (Set.Icc 0 t)) :
    polyGauge V (x t) - polyGauge V (x 0) =
      ∫ τ in (0 : ℝ)..t,
        sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v τ⟫_ℝ) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (polyGauge V z : EReal)) (x τ)) := by
  obtain ⟨hv_bdd, hv_int, hx_rep⟩ := ac_hypotheses_of_hasDerivAt ht hx hv_cont
  exact polyGauge_sub_eq_integral_sSup_subdifferential_of_ac hV ht hv_bdd hv_int hx_rep

private lemma continuousOn_toLp_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin m)} {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (fun τ ↦ WithLp.toLp 2 (A *ᵥ (x τ).ofLp)) s := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun z ↦ WithLp.toLp 2 (A *ᵥ z.ofLp)
      map_add' := fun z₁ z₂ ↦ by
        apply WithLp.ofLp_injective
        exact Matrix.mulVec_add A z₁.ofLp z₂.ofLp
      map_smul' := fun c z ↦ by
        apply WithLp.ofLp_injective
        exact Matrix.mulVec_smul A c z.ofLp }
  exact L.continuous_of_finiteDimensional.comp_continuousOn hx

/-- Interval integrability of the subdifferential supremum along a trajectory `x` of the autonomous
linear system `dx/dt = A x` on `[0, t]` (`t ≥ 0`). -/
theorem intervalIntegrable_sSup_subdifferential_polyGauge {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) (A : Matrix (Fin n) (Fin n) ℝ)
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ∈ Set.Icc 0 t, HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp)) τ) :
    IntervalIntegrable
      (fun τ ↦ sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦
          ⟪h, WithLp.toLp 2 (A *ᵥ (x τ).ofLp)⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (polyGauge V z : EReal)) (x τ)))
      volume 0 t := by
  have hx_cont : ContinuousOn x (Set.Icc 0 t) := by
    simpa only [Set.uIcc_of_le ht] using HasDerivAt.continuousOn (by
      simpa only [Set.uIcc_of_le ht] using hx)
  exact intervalIntegrable_sSup_subdifferential_polyGauge_of_hasDerivAt hV ht hx
    (continuousOn_toLp_mulVec A hx_cont)

/-- Integral evolution formula for `polyGauge V` along any trajectory `x` of the autonomous linear
system `dx/dt = A x` on `[0, t]` (`t ≥ 0`):
`polyGauge V (x t) - polyGauge V (x 0) = ∫ τ in 0..t, sSup_{h ∈ ∂(polyGauge V)(x τ)} ⟪h, A x τ⟫`. -/
theorem polyGauge_sub_eq_integral_sSup_subdifferential {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) (A : Matrix (Fin n) (Fin n) ℝ)
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ∈ Set.Icc 0 t, HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp)) τ) :
    polyGauge V (x t) - polyGauge V (x 0) =
      ∫ τ in (0 : ℝ)..t,
        sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦
            ⟪h, WithLp.toLp 2 (A *ᵥ (x τ).ofLp)⟫_ℝ) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (polyGauge V z : EReal)) (x τ)) := by
  have hx_cont : ContinuousOn x (Set.Icc 0 t) := by
    simpa only [Set.uIcc_of_le ht] using HasDerivAt.continuousOn (by
      simpa only [Set.uIcc_of_le ht] using hx)
  exact polyGauge_sub_eq_integral_sSup_subdifferential_of_hasDerivAt hV ht hx
    (continuousOn_toLp_mulVec A hx_cont)

end TrajectoryDerivative

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Cross-polytope vertex matrix in `ℝ²` (`(±1, 0), (0, ±1)`). -/
def crossPolytopeMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => -1 | 0, 3 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0  | 1, 3 => -1

/-- The planar cross-polytope satisfies `HasZeroMemInterior`. -/
theorem hasZeroMemInterior_crossPolytopeMatrix : HasZeroMemInterior crossPolytopeMatrix := by
  rw [hasZeroMemInterior_iff_surjective_and_exists_pos]
  refine ⟨fun y ↦ ⟨fun j : Fin 4 ↦ match j with | 0 => y 0 | 1 => y 1 | _ => 0,
      funext fun i ↦ ?_⟩, ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, funext fun i ↦ ?_⟩⟩
  · fin_cases i <;> simp [crossPolytopeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · fin_cases i <;> simp [crossPolytopeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Negative witness: the `2 × 2` identity matrix does not satisfy `HasZeroMemInterior`, since its
V-polyhedron is the segment between `(1, 0)` and `(0, 1)` and excludes `0`. -/
theorem not_hasZeroMemInterior_one_fin_two :
    ¬ HasZeroMemInterior (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro hV
  obtain ⟨p, hp_pos, hp_zero⟩ := hV.exists_pos_mulVec_eq_zero
  have h0 := congrFun hp_zero 0
  simp only [Matrix.one_mulVec, Pi.zero_apply] at h0
  linarith [hp_pos 0]

/-- Explicit benchmark evaluation on the planar cross-polytope:
`polyGauge crossPolytopeMatrix (1, 1) = 2`. -/
theorem polyGauge_crossPolytopeMatrix_one_one :
    polyGauge crossPolytopeMatrix (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := polyGauge_le_sum_of_mulVec_eq (V := crossPolytopeMatrix)
      (x := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
      (p := fun j : Fin 4 ↦ if j.val < 2 then (1 : ℝ) else 0)
      (fun j ↦ by fin_cases j <;> norm_num)
      (funext fun i ↦ by
        fin_cases i <;> simp [crossPolytopeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    have hsum : ∑ j : Fin 4, (if j.val < 2 then (1 : ℝ) else 0) = 2 := by
      rw [Fin.sum_univ_four]
      norm_num
    linarith [hle, hsum]
  · have hge := inner_le_polyGauge_of_mem_hPolyhedron hasZeroMemInterior_crossPolytopeMatrix
      (h := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
      (x := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) fun j ↦ by
        fin_cases j <;>
          norm_num [crossPolytopeMatrix, colVec, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]
    have hval : ⟪WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)),
        WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))⟫_ℝ = 2 := by
      rw [inner_eq_dotProduct]
      norm_num [dotProduct, Fin.sum_univ_two]
    linarith

end Witnesses

end Papers.arxiv_2103_03613

end
