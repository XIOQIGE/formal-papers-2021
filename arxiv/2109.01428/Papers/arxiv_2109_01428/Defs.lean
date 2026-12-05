module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sana Ben Abdallah, Dhafer Saidane, Mihaly
   Petreczky, "Application of robust control for CSR formalization and stakeholders interest",
   arXiv:2109.01428 (arXiv:2109.01428v1), https://arxiv.org/abs/2109.01428. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Shared Definitions for `arXiv:2109.01428`

Core definitions and `@[simp]` APIs for the discrete-time affine saturated stakeholder control
framework of Abdallah, Saidane, and Petreczky (`arXiv:2109.01428`, version `arXiv:2109.01428v1`),
built on `EuclideanSpace ℝ` and conic and control infrastructure:

1. **Box domains and coordinatewise saturation**: `BoxBounds`, `boxDomain`, compactness and
   convexity of boxes, `satCoord`, and `satVec` (`1`-Lipschitz projection onto `boxDomain`).
2. **Closed-loop affine saturated dynamics and sustainability**: `affineSatStep`, `satFeedback`,
   `closedLoopStep`, `perturbedClosedLoopStep`, `openEllipsoid`, and `IsSustainable`.
3. **Piecewise-quadratic utility pieces and congruence definiteness**: `PiecewiseQuadPiece`,
   `stackVec`, and `posDef_of_upperTriangular_congruence_diagDom`.

## Main declarations

- `Papers.arxiv_2109_01428.BoxBounds`, `boxDomain`, `isCompact_boxDomain`, `convex_boxDomain`,
  `satCoord`, `satVec`.
- `Papers.arxiv_2109_01428.affineSatStep`, `satFeedback`, `closedLoopStep`,
  `perturbedClosedLoopStep`, `openEllipsoid`, `IsSustainable`.
- `Papers.arxiv_2109_01428.PiecewiseQuadPiece`, `stackVec`,
  `posDef_of_upperTriangular_congruence_diagDom`.

## Source correspondence

- `ManuscriptArxiv.tex` (`arXiv:2109.01428v1`):
  - `\eqref{state_space}`, `\eqref{input_space}`: `BoxBounds`, `boxDomain`.
  - `\eqref{eq1.2satur}`, `\eqref{eq1.2}`: `satCoord`, `satVec`, `affineSatStep`.
  - `\eqref{eq:sus}`: `IsSustainable`.
  - `\eqref{control_law}`, `\eqref{safety_region}`: `satFeedback`, `openEllipsoid`.
  - `\eqref{util3}`, `\eqref{util2.1}`: `PiecewiseQuadPiece`, `stackVec`.

## Formalization notes

None in these shared definitions.
-/

public section

namespace Papers.arxiv_2109_01428

open Set
open scoped Matrix InnerProductSpace

/-! ### Box domains and coordinatewise saturation -/

/-- Coordinatewise closed box bounds `[lower i, upper i]` in `ℝⁿ` with `lower i ≤ upper i`. -/
@[ext]
structure BoxBounds (n : ℕ) where
  /-- Lower coordinate bounds. -/
  lower : Fin n → ℝ
  /-- Upper coordinate bounds. -/
  upper : Fin n → ℝ
  /-- Consistency condition `lower i ≤ upper i` for every coordinate `i`. -/
  lower_le_upper : ∀ i, lower i ≤ upper i

/-- The closed coordinate box `{x | ∀ i, x i ∈ Set.Icc (B.lower i) (B.upper i)}` in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def boxDomain {n : ℕ} (B : BoxBounds n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Icc (B.lower i) (B.upper i)}

/-- Definitional expansion of `boxDomain`. -/
theorem boxDomain_def {n : ℕ} (B : BoxBounds n) :
    boxDomain B = {x | ∀ i, x i ∈ Icc (B.lower i) (B.upper i)} := by rfl

/-- Membership characterization for `boxDomain`. -/
@[simp, grind =]
theorem mem_boxDomain_iff {n : ℕ} {B : BoxBounds n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxDomain B ↔ ∀ i, B.lower i ≤ x i ∧ x i ≤ B.upper i := by rfl

/-- Every `boxDomain B` is nonempty (containing `WithLp.toLp 2 B.lower`). -/
theorem nonempty_boxDomain {n : ℕ} (B : BoxBounds n) : (boxDomain B).Nonempty := by
  exact ⟨WithLp.toLp 2 B.lower, fun i ↦ ⟨le_rfl, B.lower_le_upper i⟩⟩

/-- Every `boxDomain B` is convex. -/
theorem convex_boxDomain {n : ℕ} (B : BoxBounds n) : Convex ℝ (boxDomain B) := by
  intro x hx y hy a b ha hb hab i
  have h1 : a * B.lower i + b * B.lower i = B.lower i := by rw [← add_mul, hab, one_mul]
  have h2 : a * B.upper i + b * B.upper i = B.upper i := by rw [← add_mul, hab, one_mul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc]
  exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩

/-- Every `boxDomain B` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_boxDomain {n : ℕ} (B : BoxBounds n) : IsClosed (boxDomain B) := by
  have heq : boxDomain B = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) |
      x i ∈ Icc (B.lower i) (B.upper i)} := by
    ext x; simp [mem_boxDomain_iff, mem_iInter]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  exact isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

/-- Every `boxDomain B` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_boxDomain {n : ℕ} (B : BoxBounds n) : IsCompact (boxDomain B) := by
  have hpi : IsCompact (Set.pi univ fun i : Fin n ↦ Icc (B.lower i) (B.upper i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  let e : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  have hcont : Continuous e := LinearMap.continuous_of_finiteDimensional e
  have heq : boxDomain B = e '' (Set.pi univ fun i : Fin n ↦ Icc (B.lower i) (B.upper i)) := by
    ext x
    simp only [mem_boxDomain_iff, mem_image, mem_pi, mem_univ, mem_Icc, true_implies]
    exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy⟩
  rw [heq]
  exact hpi.image hcont

/-- Scalar coordinate saturation onto `[B.lower i, B.upper i]`. -/
noncomputable def satCoord {n : ℕ} (B : BoxBounds n) (i : Fin n) (t : ℝ) : ℝ :=
  (Set.projIcc (B.lower i) (B.upper i) (B.lower_le_upper i) t : ℝ)

/-- Definitional expansion of `satCoord`. -/
theorem satCoord_def {n : ℕ} (B : BoxBounds n) (i : Fin n) :
    satCoord B i = fun t ↦ (Set.projIcc (B.lower i) (B.upper i) (B.lower_le_upper i) t : ℝ) :=
  by rfl

/-- Pointwise evaluation of `satCoord`. -/
@[simp, grind =]
theorem satCoord_apply {n : ℕ} (B : BoxBounds n) (i : Fin n) (t : ℝ) :
    satCoord B i t = (Set.projIcc (B.lower i) (B.upper i) (B.lower_le_upper i) t : ℝ) := by rfl

/-- `satCoord B i t` always lies in `[B.lower i, B.upper i]`. -/
theorem satCoord_mem_Icc {n : ℕ} (B : BoxBounds n) (i : Fin n) (t : ℝ) :
    satCoord B i t ∈ Icc (B.lower i) (B.upper i) := by
  exact (Set.projIcc (B.lower i) (B.upper i) (B.lower_le_upper i) t).property

/-- `satCoord B i t = t` whenever `t ∈ [B.lower i, B.upper i]`. -/
theorem satCoord_eq_self {n : ℕ} (B : BoxBounds n) {i : Fin n} {t : ℝ}
    (ht : t ∈ Icc (B.lower i) (B.upper i)) : satCoord B i t = t := by
  simp only [satCoord_apply, Set.projIcc_of_mem (B.lower_le_upper i) ht]

/-- `satCoord B i t = B.lower i` when `t ≤ B.lower i`. -/
theorem satCoord_eq_lower {n : ℕ} (B : BoxBounds n) {i : Fin n} {t : ℝ} (ht : t ≤ B.lower i) :
    satCoord B i t = B.lower i := by
  simp only [satCoord_apply, Set.projIcc_of_le_left (B.lower_le_upper i) ht]

/-- `satCoord B i t = B.upper i` when `B.upper i ≤ t`. -/
theorem satCoord_eq_upper {n : ℕ} (B : BoxBounds n) {i : Fin n} {t : ℝ} (ht : B.upper i ≤ t) :
    satCoord B i t = B.upper i := by
  simp only [satCoord_apply, Set.projIcc_of_right_le (B.lower_le_upper i) ht]

/-- `satCoord B i` is `1`-Lipschitz on `ℝ`. -/
theorem abs_satCoord_sub_le {n : ℕ} (B : BoxBounds n) (i : Fin n) (s t : ℝ) :
    |satCoord B i s - satCoord B i t| ≤ |s - t| := by
  exact Set.abs_projIcc_sub_projIcc (B.lower_le_upper i)

/-- Coordinatewise vector saturation onto `boxDomain B`. -/
noncomputable def satVec {n : ℕ} (B : BoxBounds n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ satCoord B i (x i))

/-- Definitional expansion of `satVec`. -/
theorem satVec_def {n : ℕ} (B : BoxBounds n) :
    satVec B = fun x ↦ WithLp.toLp 2 (fun i ↦ satCoord B i (x i)) := by rfl

/-- Coordinate evaluation of `satVec`. -/
@[simp, grind =]
theorem satVec_apply {n : ℕ} (B : BoxBounds n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    satVec B x i = satCoord B i (x i) := by rfl

/-- `satVec B x` always belongs to `boxDomain B`. -/
theorem satVec_mem_boxDomain {n : ℕ} (B : BoxBounds n) (x : EuclideanSpace ℝ (Fin n)) :
    satVec B x ∈ boxDomain B := by
  intro i; exact satCoord_mem_Icc B i (x i)

/-- `satVec B x = x` whenever `x ∈ boxDomain B`. -/
theorem satVec_eq_self_of_mem {n : ℕ} (B : BoxBounds n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ boxDomain B) : satVec B x = x := by
  ext i
  exact satCoord_eq_self B (hx i)

/-- `satVec B` is `1`-Lipschitz in the Euclidean norm. -/
theorem dist_satVec_le {n : ℕ} (B : BoxBounds n) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (satVec B x) (satVec B y) ≤ dist x y := by
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hcoord : ‖satVec B x i - satVec B y i‖ ≤ ‖x i - y i‖ := by
    simpa [Real.norm_eq_abs, satVec_apply] using abs_satCoord_sub_le B i (x i) (y i)
  exact pow_le_pow_left₀ (norm_nonneg _) hcoord 2

/-- `satVec B` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_satVec {n : ℕ} (B : BoxBounds n) : Continuous (satVec B) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦
    ⟨ε, hε, fun _ hy ↦ (dist_satVec_le B _ _).trans_lt hy⟩

/-! ### Affine saturated dynamics, feedback law, ellipsoid, and sustainability -/

/-- One-step affine saturated state transition `σ_x(Ax + Bu + h)`. -/
noncomputable def affineSatStep {n m : ℕ} (Bx : BoxBounds n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  satVec Bx (WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + h)

/-- Definitional expansion of `affineSatStep`. -/
theorem affineSatStep_def {n m : ℕ} (Bx : BoxBounds n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    affineSatStep Bx A B h =
      fun x u ↦ satVec Bx (WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + h) := by rfl

/-- Pointwise expansion of `affineSatStep`. -/
@[simp, grind =]
theorem affineSatStep_apply {n m : ℕ} (Bx : BoxBounds n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    affineSatStep Bx A B h x u = satVec Bx (WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + h) :=
  by rfl

/-- `affineSatStep` always lands in `boxDomain Bx`. -/
theorem affineSatStep_mem_boxDomain {n m : ℕ} (Bx : BoxBounds n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    affineSatStep Bx A B h x u ∈ boxDomain Bx := by
  exact satVec_mem_boxDomain Bx _

/-- When the unsaturated affine step `Ax + Bu + h` lies in `boxDomain Bx`, `affineSatStep`
reduces to the exact affine map. -/
theorem affineSatStep_eq_of_mem {n m : ℕ} {Bx : BoxBounds n} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {h x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)}
    (hmem : WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + h ∈ boxDomain Bx) :
    affineSatStep Bx A B h x u = WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + h := by
  exact satVec_eq_self_of_mem Bx hmem

/-- `affineSatStep` is jointly continuous in `(x, u)`. -/
theorem continuous_affineSatStep {n m : ℕ} (Bx : BoxBounds n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      affineSatStep Bx A B h p.1 p.2) := by
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    { toFun := fun p ↦ WithLp.toLp 2 (A *ᵥ p.1.ofLp + B *ᵥ p.2.ofLp)
      map_add' := fun p q ↦ by
        ext i
        simp [Matrix.mulVec_add, add_add_add_comm]
      map_smul' := fun r p ↦ by
        ext i
        simp [Matrix.mulVec_smul, smul_add] }
  have hlin : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      L p + h) :=
    (LinearMap.continuous_of_finiteDimensional L).add continuous_const
  exact (continuous_satVec Bx).comp hlin

/-- Saturated affine state-feedback controller `σ_u(-K(x - x₀) + u₀)`. -/
noncomputable def satFeedback {n m : ℕ} (Bu : BoxBounds m) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  satVec Bu (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀)

/-- Definitional expansion of `satFeedback`. -/
theorem satFeedback_def {n m : ℕ} (Bu : BoxBounds m) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    satFeedback Bu K x₀ u₀ = fun x ↦ satVec Bu (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀) :=
  by rfl

/-- Pointwise evaluation of `satFeedback`. -/
@[simp, grind =]
theorem satFeedback_apply {n m : ℕ} (Bu : BoxBounds m) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    satFeedback Bu K x₀ u₀ x = satVec Bu (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀) := by rfl

/-- `satFeedback` always produces an admissible control in `boxDomain Bu`. -/
theorem satFeedback_mem_boxDomain {n m : ℕ} (Bu : BoxBounds m) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    satFeedback Bu K x₀ u₀ x ∈ boxDomain Bu := by
  exact satVec_mem_boxDomain Bu _

/-- When `-K(x - x₀) + u₀ ∈ boxDomain Bu`, `satFeedback` drops saturation. -/
theorem satFeedback_eq_of_mem {n m : ℕ} {Bu : BoxBounds m} {K : Matrix (Fin m) (Fin n) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hmem : WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∈ boxDomain Bu) :
    satFeedback Bu K x₀ u₀ x = WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ := by
  exact satVec_eq_self_of_mem Bu hmem

/-- At the equilibrium `x₀`, `satFeedback Bu K x₀ u₀ x₀ = u₀` whenever `u₀ ∈ boxDomain Bu`. -/
theorem satFeedback_eq_self_at_eq {n m : ℕ} {Bu : BoxBounds m} (K : Matrix (Fin m) (Fin n) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ boxDomain Bu) :
    satFeedback Bu K x₀ u₀ x₀ = u₀ := by
  have h0 : WithLp.toLp 2 (-(K *ᵥ (x₀ - x₀).ofLp)) + u₀ = u₀ := by
    ext i
    simp [Matrix.mulVec_zero]
  rw [satFeedback_apply, h0]
  exact satVec_eq_self_of_mem Bu hu₀

/-- `satFeedback Bu K x₀ u₀` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_satFeedback {n m : ℕ} (Bu : BoxBounds m) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    Continuous (satFeedback Bu K x₀ u₀) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x ↦ WithLp.toLp 2 (-(K *ᵥ x.ofLp))
      map_add' := fun x y ↦ by
        ext i
        simp [Matrix.mulVec_add, add_comm]
      map_smul' := fun r x ↦ by
        ext i
        simp [Matrix.mulVec_smul] }
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ L (x - x₀) + u₀) :=
    ((LinearMap.continuous_of_finiteDimensional L).comp
      (continuous_id.sub continuous_const)).add continuous_const
  exact (continuous_satVec Bu).comp hcont

/-- Nominal closed-loop step `F(x, ℱ(x))`. -/
noncomputable def closedLoopStep {n m : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  affineSatStep Bx A B h x (satFeedback Bu K x₀ u₀ x)

/-- Definitional expansion of `closedLoopStep`. -/
theorem closedLoopStep_def {n m : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    closedLoopStep Bx Bu A B h K x₀ u₀ =
      fun x ↦ affineSatStep Bx A B h x (satFeedback Bu K x₀ u₀ x) := by rfl

/-- Pointwise evaluation of `closedLoopStep`. -/
@[simp, grind =]
theorem closedLoopStep_apply {n m : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopStep Bx Bu A B h K x₀ u₀ x =
      affineSatStep Bx A B h x (satFeedback Bu K x₀ u₀ x) := by rfl

/-- Perturbed closed-loop step `F(x, ℱ(x)) + d`. -/
noncomputable def perturbedClosedLoopStep {n m : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  closedLoopStep Bx Bu A B h K x₀ u₀ x + d

/-- Definitional expansion of `perturbedClosedLoopStep`. -/
theorem perturbedClosedLoopStep_def {n m : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    perturbedClosedLoopStep Bx Bu A B h K x₀ u₀ =
      fun x d ↦ closedLoopStep Bx Bu A B h K x₀ u₀ x + d := by rfl

/-- Pointwise evaluation of `perturbedClosedLoopStep`. -/
@[simp, grind =]
theorem perturbedClosedLoopStep_apply {n m : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) :
    perturbedClosedLoopStep Bx Bu A B h K x₀ u₀ x d =
      closedLoopStep Bx Bu A B h K x₀ u₀ x + d := by rfl

/-- Open quadratic ellipsoid `{x | (x - c)ᵀ P⁻¹ (x - c) < 1}` in `EuclideanSpace ℝ (Fin n)`. -/
@[irreducible]
def openEllipsoid {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪x - c, P⁻¹.toEuclideanLin (x - c)⟫_ℝ < 1}

/-- Definitional expansion of `openEllipsoid`. -/
theorem openEllipsoid_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    openEllipsoid c P = {x | ⟪x - c, P⁻¹.toEuclideanLin (x - c)⟫_ℝ < 1} := by
  unfold openEllipsoid; rfl

/-- Membership characterization for `openEllipsoid`. -/
@[simp, grind =]
theorem mem_openEllipsoid_iff {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin n) ℝ} :
    x ∈ openEllipsoid c P ↔ ⟪x - c, P⁻¹.toEuclideanLin (x - c)⟫_ℝ < 1 := by
  rw [openEllipsoid_def]; rfl

/-- Dot-product membership characterization for `openEllipsoid`. -/
theorem mem_openEllipsoid_iff_dotProduct {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin n) ℝ} :
    x ∈ openEllipsoid c P ↔ (x - c).ofLp ⬝ᵥ P⁻¹ *ᵥ (x - c).ofLp < 1 := by
  rw [mem_openEllipsoid_iff, Matrix.inner_toEuclideanLin_eq_dotProduct]

/-- The center `c` always lies in `openEllipsoid c P`. -/
theorem center_mem_openEllipsoid {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : c ∈ openEllipsoid c P := by
  simp [mem_openEllipsoid_iff]

/-- `openEllipsoid c P` is contained in the closed `Matrix.quadraticEllipsoid c P`. -/
theorem openEllipsoid_subset_quadraticEllipsoid {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    openEllipsoid c P ⊆ Matrix.quadraticEllipsoid c P := by
  intro _ hx
  exact Matrix.mem_quadraticEllipsoid_iff.mpr (mem_openEllipsoid_iff.mp hx).le

/-- `openEllipsoid c P` is an open subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_openEllipsoid {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : IsOpen (openEllipsoid c P) := by
  rw [openEllipsoid_def]
  have hcont_lin : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      P⁻¹.toEuclideanLin (x - c)) :=
    (LinearMap.continuous_of_finiteDimensional P⁻¹.toEuclideanLin).comp
      (continuous_id.sub continuous_const)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ⟪x - c, P⁻¹.toEuclideanLin (x - c)⟫_ℝ) :=
    (continuous_id.sub continuous_const).inner hcont_lin
  exact isOpen_lt hcont continuous_const

/-- LMI equivalence for `openEllipsoid`: when `P.PosDef`, `x ∈ openEllipsoid c P` iff
`(-Matrix.ellipsoidLMI P (x - c)).PosDef`. -/
theorem mem_openEllipsoid_iff_neg_ellipsoidLMI_posDef {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    x ∈ openEllipsoid c P ↔ (-Matrix.ellipsoidLMI P (x - c)).PosDef := by
  rw [mem_openEllipsoid_iff]
  exact (Matrix.neg_ellipsoidLMI_posDef_iff hP (x - c)).symm

/-- Sustainability predicate for a state-input pair `(x, u)` with respect to utility functions
`f : Fin N → ...` and thresholds `fMin : Fin N → ℝ`. -/
@[expose]
def IsSustainable {n m N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (fMin : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i, fMin i ≤ f i x u

/-- Definitional expansion of `IsSustainable`. -/
theorem isSustainable_def {n m N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (fMin : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    IsSustainable f fMin x u ↔ ∀ i, fMin i ≤ f i x u := by rfl

/-- Characterization of `IsSustainable`. -/
@[simp, grind =]
theorem isSustainable_iff {n m N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fMin : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    IsSustainable f fMin x u ↔ ∀ i, fMin i ≤ f i x u := by rfl

/-! ### Piecewise-quadratic utility pieces and congruence definiteness -/

/-- Stacked `(x, u)` coordinate vector in `Fin n ⊕ Fin m → ℝ`. -/
@[expose]
def stackVec {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    Fin n ⊕ Fin m → ℝ :=
  Sum.elim x.ofLp u.ofLp

/-- Definitional expansion of `stackVec`. -/
theorem stackVec_def {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    stackVec x u = Sum.elim x.ofLp u.ofLp := rfl

/-- Left-block evaluation of `stackVec`. -/
@[simp, grind =]
theorem stackVec_inl {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (i : Fin n) : stackVec x u (Sum.inl i) = x i := rfl

/-- Right-block evaluation of `stackVec`. -/
@[simp, grind =]
theorem stackVec_inr {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (j : Fin m) : stackVec x u (Sum.inr j) = u j := rfl

/-- A single polyhedral-quadratic piece `(Q, H, g, C, c)` defining `zᵀ Q z + H ⬝ z + g` on the
polyhedron `{z | ∀ l, (C *ᵥ z + c) l ≤ 0}`. -/
@[ext]
structure PiecewiseQuadPiece (n m r : ℕ) where
  /-- Quadratic form matrix. -/
  Q : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ
  /-- Linear coefficient vector. -/
  H : Fin n ⊕ Fin m → ℝ
  /-- Constant scalar offset. -/
  g : ℝ
  /-- Polyhedron inequality matrix. -/
  C : Matrix (Fin r) (Fin n ⊕ Fin m) ℝ
  /-- Polyhedron offset vector. -/
  c : Fin r → ℝ

/-- Quadratic evaluation `z ⬝ᵥ Q *ᵥ z + H ⬝ᵥ z + g` of a `PiecewiseQuadPiece`. -/
def PiecewiseQuadPiece.eval {n m r : ℕ} (p : PiecewiseQuadPiece n m r)
    (z : Fin n ⊕ Fin m → ℝ) : ℝ :=
  z ⬝ᵥ (p.Q *ᵥ z) + p.H ⬝ᵥ z + p.g

/-- Definitional expansion of `PiecewiseQuadPiece.eval`. -/
theorem PiecewiseQuadPiece.eval_def {n m r : ℕ} (p : PiecewiseQuadPiece n m r)
    (z : Fin n ⊕ Fin m → ℝ) :
    p.eval z = z ⬝ᵥ (p.Q *ᵥ z) + p.H ⬝ᵥ z + p.g := by rfl

/-- Polyhedral cell `{z | ∀ l, (p.C *ᵥ z + p.c) l ≤ 0}` of a `PiecewiseQuadPiece`. -/
def PiecewiseQuadPiece.polyhedron {n m r : ℕ} (p : PiecewiseQuadPiece n m r) :
    Set (Fin n ⊕ Fin m → ℝ) :=
  {z | ∀ l, (p.C *ᵥ z + p.c) l ≤ 0}

/-- Membership characterization for `PiecewiseQuadPiece.polyhedron`. -/
@[simp, grind =]
theorem PiecewiseQuadPiece.mem_polyhedron_iff {n m r : ℕ} {p : PiecewiseQuadPiece n m r}
    {z : Fin n ⊕ Fin m → ℝ} :
    z ∈ p.polyhedron ↔ ∀ l, (p.C *ᵥ z + p.c) l ≤ 0 := by rfl

/-- Symmetrized quadratic matrix `((1 / 2 : ℝ) • (p.Q + p.Qᵀ))` of a `PiecewiseQuadPiece`. -/
noncomputable def PiecewiseQuadPiece.symQ {n m r : ℕ} (p : PiecewiseQuadPiece n m r) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  (1 / 2 : ℝ) • (p.Q + p.Qᵀ)

/-- Definitional expansion of `PiecewiseQuadPiece.symQ`. -/
theorem PiecewiseQuadPiece.symQ_def {n m r : ℕ} (p : PiecewiseQuadPiece n m r) :
    p.symQ = (1 / 2 : ℝ) • (p.Q + p.Qᵀ) := by rfl

/-- `PiecewiseQuadPiece.symQ` is symmetric. -/
theorem PiecewiseQuadPiece.isSymm_symQ {n m r : ℕ} (p : PiecewiseQuadPiece n m r) :
    p.symQ.IsSymm := by
  ext i j
  simp [symQ]
  ring

/-- Symmetrizing `p.Q` preserves the quadratic form `z ⬝ᵥ Q *ᵥ z`. -/
theorem PiecewiseQuadPiece.dotProduct_symQ_mulVec {n m r : ℕ} (p : PiecewiseQuadPiece n m r)
    (z : Fin n ⊕ Fin m → ℝ) :
    z ⬝ᵥ (p.symQ *ᵥ z) = z ⬝ᵥ (p.Q *ᵥ z) := by
  have hT : z ⬝ᵥ (p.Qᵀ *ᵥ z) = z ⬝ᵥ (p.Q *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  simp only [symQ, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, hT, smul_eq_mul]
  ring

/-- **Upper-triangular congruence diagonal-dominance criterion for positive definiteness**:
if `M` is Hermitian (`IsSymm`), `U` is upper triangular with nonzero diagonal entries, and
`Uᵀ * M * U` has nonnegative diagonal entries and is strictly row diagonally dominant, then `M`
is positive definite. -/
theorem posDef_of_upperTriangular_congruence_diagDom {n : ℕ} {M U : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i ≠ 0)
    (hdiag : ∀ i, 0 ≤ (Uᵀ * M * U) i i)
    (hdom : (Uᵀ * M * U).IsStrictlyRowDiagDominant) :
    M.PosDef := by
  have hdet : U.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hUdiag i
  have hUunit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr hdet.isUnit
  let C : Matrix (Fin n) (Fin n) ℝ := Uᵀ * M * U
  have hC_herm : C.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change Cᵀ = C
    have hM_symm : Mᵀ = M := Matrix.isHermitian_iff_isSymm.mp hM
    rw [show C = Uᵀ * M * U from rfl, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM_symm, Matrix.mul_assoc]
  have hC_pos : C.PosDef :=
    hC_herm.posDef_of_isStrictlyRowDiagDominant (fun i ↦ by simpa using hdiag i) hdom
  let _ : Invertible U := hUunit.invertible
  have hUinv_inj : Function.Injective U⁻¹.mulVec := by
    intro x y hxy
    have hmul := congrArg U.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec] using hmul
  have hEq : M = (U⁻¹)ᴴ * C * U⁻¹ := by
    have hUT : (U⁻¹)ᴴ * Uᵀ = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_mul,
        Matrix.mul_inv_of_invertible, Matrix.transpose_one]
    calc M = 1 * M * 1 := by simp
      _ = ((U⁻¹)ᴴ * Uᵀ) * M * (U * U⁻¹) := by rw [hUT, Matrix.mul_inv_of_invertible]
      _ = (U⁻¹)ᴴ * (Uᵀ * M * U) * U⁻¹ := by simp only [Matrix.mul_assoc]
  rw [hEq]
  exact hC_pos.conjTranspose_mul_mul_same hUinv_inj

end Papers.arxiv_2109_01428
