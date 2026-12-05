module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar J. Faqir, Eric C. Kerrigan,
   "Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
   predictive control", arXiv:2105.13799 (v1), https://arxiv.org/abs/2105.13799. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.OrientedDistance
public import PaperLib.Optimization.Control.PontryaginDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2105_13799.Preliminaries

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Section V: Constraint Tightening and Nodal Mesh Guarantees

Formalization of the continuous-time and nodal mesh constraint-tightening results from Section V
(`sec:constraintTightening`, lines 648–814, plus `Images/ConstraintTighteningPic.tex`) of Omar J.
Faqir and Eric C. Kerrigan, *"Inaccuracy matters: accounting for solution accuracy in
event-triggered nonlinear model predictive control"* (`arXiv:2105.13799v1`), under standard Lean
axioms (iterative tightening, Algorithm 1, witnesses, and counterexamples continue in
`Papers.arxiv_2105_13799.IterativeTightening`):

- **Tightening balls, Assumption 1 (`ass:Nonempty` repaired), and signed distance**:
  `weightedClosedBall`, `weightedZeroBall`, `tightenedConstraintSet`, `tighteningRadius`,
  `tighteningRadiusNoiseless`, `ConstraintAssumption`, `ConstraintAssumptionNoiseless`, and
  `weightedSignedDist`.
- **Continuous-time and nodal mesh constraint tightening**:
  `actualState_mem_of_mem_tightenedConstraintSet`,
  `actualState_mem_of_mem_tightenedConstraintSet_rel`,
  `actualState_mem_of_mem_tightenedConstraintSet_noiseless`,
  `actualState_mem_of_mem_tightenedConstraintSet_stateLipschitz`,
  `exactTighteningIncrement`, `weightedBall_tightenedConstraintSet_step`,
  `meshNode_tightened_implies_segment`, and `meshNodes_tightened_implies_actualState`.

## Source correspondence

Read against `main.tex` (`arXiv:2105.13799v1`, Section V
`\label{sec:constraintTightening}`, lines 648–814):
- `\label{ass:Nonempty}` (eq. (32)): `ConstraintAssumption`, `ConstraintAssumptionNoiseless`,
  `tightenedConstraintSet_nonempty`.
- `\label{lemma:ConstraintTightening}` (`\label{eq:infTightening}`): `tighteningRadius`,
  `tighteningRadiusNoiseless`, `actualState_mem_of_mem_tightenedConstraintSet`,
  `actualState_mem_of_mem_tightenedConstraintSet_noiseless`.
- Signed distance operator (lines 715–724): `weightedSignedDist`,
  `weightedSignedDist_le_zero_iff_of_isClosed`,
  `weightedClosedBall_subset_of_weightedSignedDist_le_neg`,
  `weightedSignedDist_two_ones_eq_euclidean`.
- `\label{th:tight}`: `exactTighteningIncrement`, `meshNode_tightened_implies_segment`,
  `meshNodes_tightened_implies_actualState`.

## Source discrepancies

See `Papers.arxiv_2105_13799.IterativeTightening` and `README.md#formalization-notes` for
verified counterexamples covering: (1) missing weighted norm around `x` in `\label{ass:Nonempty}`
(line 661); (2) trigger cap `Δ` instead of `Δ + diagRootInducedNorm p M * thetaHat` under
measurement noise in `\label{lemma:ConstraintTightening}` (lines 680–681, 695–696) and
`\label{th:tight}` (line 759); (3) constant-`β` omission of active-segment jumps across mesh
nodes in `\label{th:tight}` (lines 757–764); and (4) unweighted `‖ξ̂‖`, omitted
`diagRootInducedNorm p M` on `L_f |T_k|`, and reversed `g` arguments in `\label{th:tight}`
(lines 730, 778, 784, 789, 799).
-/

@[expose] public section

namespace Papers.arxiv_2105_13799

open MeasureTheory Set
open scoped Pointwise

/-! ### 1. Weighted balls, tightening radii, and feasibility assumption -/

section TighteningBallsAndAssumption

/-- Closed weighted $\ell^p$ ball of radius `r` centered at `x₀` in `Fin n → ℝ`. -/
def weightedClosedBall {n : ℕ} (p : ℝ) (M x₀ : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y | weightedNorm p M (y - x₀) ≤ r}

/-- Definitional unfolding of `weightedClosedBall`. -/
lemma weightedClosedBall_def {n : ℕ} (p : ℝ) (M x₀ : Fin n → ℝ) (r : ℝ) :
    weightedClosedBall p M x₀ r = {y | weightedNorm p M (y - x₀) ≤ r} := rfl

/-- Membership characterization for `weightedClosedBall`. -/
@[simp, grind =]
lemma mem_weightedClosedBall {n : ℕ} (p : ℝ) (M x₀ : Fin n → ℝ) (r : ℝ) (y : Fin n → ℝ) :
    y ∈ weightedClosedBall p M x₀ r ↔ weightedNorm p M (y - x₀) ≤ r := Iff.rfl

/-- Monotonicity of `weightedClosedBall` in the radius `r`. -/
@[gcongr]
lemma weightedClosedBall_mono {n : ℕ} (p : ℝ) (M x₀ : Fin n → ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    weightedClosedBall p M x₀ r₁ ⊆ weightedClosedBall p M x₀ r₂ := fun _ hy ↦ hy.trans hr

/-- Closed weighted $\ell^p$ ball of radius `r` centered at the origin in `Fin n → ℝ`. -/
def weightedZeroBall {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y | weightedNorm p M y ≤ r}

/-- Definitional unfolding of `weightedZeroBall`. -/
lemma weightedZeroBall_def {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (r : ℝ) :
    weightedZeroBall p M r = {y | weightedNorm p M y ≤ r} := rfl

/-- Membership characterization for `weightedZeroBall`. -/
@[simp, grind =]
lemma mem_weightedZeroBall {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (r : ℝ) (y : Fin n → ℝ) :
    y ∈ weightedZeroBall p M r ↔ weightedNorm p M y ≤ r := Iff.rfl

/-- Monotonicity of `weightedZeroBall` in the radius `r`. -/
@[gcongr]
lemma weightedZeroBall_mono {n : ℕ} (p : ℝ) (M : Fin n → ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    weightedZeroBall p M r₁ ⊆ weightedZeroBall p M r₂ := fun _ hy ↦ hy.trans hr

/-- The origin belongs to `weightedZeroBall p M r` whenever `0 < p` and `0 ≤ r`. -/
lemma zero_mem_weightedZeroBall {n : ℕ} {p : ℝ} (hp : 0 < p) (M : Fin n → ℝ) {r : ℝ}
    (hr : 0 ≤ r) : (0 : Fin n → ℝ) ∈ weightedZeroBall p M r := by simp [hp, hr]

private lemma continuous_weightedNorm_of_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (M : Fin n → ℝ) :
    Continuous (weightedNorm p M) := by
  refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp))
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp [continuous_const])
    fun i s his hs ↦ ?_
  simp_rw [Finset.sum_insert his]
  exact (continuous_const.mul ((continuous_abs.comp (continuous_apply i)).rpow_const
    (fun _ ↦ Or.inr hp))).add hs

/-- Every `weightedClosedBall p M x₀ r` is closed in `Fin n → ℝ` for `0 ≤ p`. -/
theorem isClosed_weightedClosedBall {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (M x₀ : Fin n → ℝ) (r : ℝ) :
    IsClosed (weightedClosedBall p M x₀ r) :=
  isClosed_le ((continuous_weightedNorm_of_nonneg hp M).comp (continuous_id.sub continuous_const))
    continuous_const

/-- Every `weightedZeroBall p M r` is closed in `Fin n → ℝ` for `0 ≤ p`. -/
theorem isClosed_weightedZeroBall {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (M : Fin n → ℝ) (r : ℝ) :
    IsClosed (weightedZeroBall p M r) :=
  isClosed_le (continuous_weightedNorm_of_nonneg hp M) continuous_const

/-- Every `weightedClosedBall p M x₀ r` is convex for `1 ≤ p` and nonnegative weights `M`. -/
theorem convex_weightedClosedBall {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) (x₀ : Fin n → ℝ) (r : ℝ) : Convex ℝ (weightedClosedBall p M x₀ r) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [convex_iff_add_mem]; intro x hx y hy a b ha hb hab; rw [mem_weightedClosedBall] at hx hy ⊢
  rw [show (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) from by
    calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel]
  calc weightedNorm p M (a • (x - x₀) + b • (y - x₀))
      ≤ weightedNorm p M (a • (x - x₀)) + weightedNorm p M (b • (y - x₀)) :=
        weightedNorm_add_le hp hM _ _
    _ = a * weightedNorm p M (x - x₀) + b * weightedNorm p M (y - x₀) := by
        rw [weightedNorm_smul hp_pos hM, weightedNorm_smul hp_pos hM,
          abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := by gcongr
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Every `weightedZeroBall p M r` is convex for `1 ≤ p` and nonnegative weights `M`. -/
theorem convex_weightedZeroBall {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) (r : ℝ) : Convex ℝ (weightedZeroBall p M r) := by
  rw [show weightedZeroBall p M r = weightedClosedBall p M 0 r from by ext; simp]
  exact convex_weightedClosedBall hp hM 0 r

/-- Minkowski sum of two origin-centered weighted balls lies inside the ball of summed radii. -/
theorem weightedZeroBall_add_subset {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) (r₁ r₂ : ℝ) :
    weightedZeroBall p M r₁ + weightedZeroBall p M r₂ ⊆ weightedZeroBall p M (r₁ + r₂) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩; rw [mem_weightedZeroBall] at ha hb ⊢
  exact (weightedNorm_add_le hp hM a b).trans (add_le_add ha hb)

/-- Elementwise Minkowski addition for origin-centered weighted balls. -/
lemma add_mem_weightedZeroBall {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {r₁ r₂ : ℝ} {a b : Fin n → ℝ}
    (ha : a ∈ weightedZeroBall p M r₁) (hb : b ∈ weightedZeroBall p M r₂) :
    a + b ∈ weightedZeroBall p M (r₁ + r₂) :=
  weightedZeroBall_add_subset hp hM r₁ r₂ ⟨a, ha, b, hb, rfl⟩

/-- Continuous-time constraint-tightening radius at elapsed prediction time `s ≥ 0` on `mesh`. -/
noncomputable def tighteningRadius {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (p : ℝ) (M xiHat : Fin n → ℝ) (Lx thetaHat vHat Δ s : ℝ) : ℝ :=
  min ((weightedNorm p M (fun i ↦ ((mesh.activeSegs (t₀ + s)).card : ℝ) * xiHat i) +
    diagRootInducedNorm p M * (2 * thetaHat + s * vHat)) * Real.exp (Lx * s))
    (Δ + diagRootInducedNorm p M * thetaHat)

/-- Definitional unfolding of `tighteningRadius`. -/
lemma tighteningRadius_def {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) (p : ℝ)
    (M xiHat : Fin n → ℝ) (Lx thetaHat vHat Δ s : ℝ) :
    tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ s =
      min ((weightedNorm p M (fun i ↦ ((mesh.activeSegs (t₀ + s)).card : ℝ) * xiHat i) +
        diagRootInducedNorm p M * (2 * thetaHat + s * vHat)) * Real.exp (Lx * s))
        (Δ + diagRootInducedNorm p M * thetaHat) := rfl

/-- Pointwise evaluation of `tighteningRadius`. -/
@[simp, grind =]
lemma tighteningRadius_apply {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) (p : ℝ)
    (M xiHat : Fin n → ℝ) (Lx thetaHat vHat Δ s : ℝ) :
    tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ s =
      min ((weightedNorm p M (fun i ↦ ((mesh.activeSegs (t₀ + s)).card : ℝ) * xiHat i) +
        diagRootInducedNorm p M * (2 * thetaHat + s * vHat)) * Real.exp (Lx * s))
        (Δ + diagRootInducedNorm p M * thetaHat) := rfl

/-- Noiseless (`thetaHat = 0`) continuous-time constraint-tightening radius with trigger cap `Δ`. -/
noncomputable def tighteningRadiusNoiseless {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (p : ℝ) (M xiHat : Fin n → ℝ) (Lx vHat Δ s : ℝ) : ℝ :=
  min ((weightedNorm p M (fun i ↦ ((mesh.activeSegs (t₀ + s)).card : ℝ) * xiHat i) +
    diagRootInducedNorm p M * (s * vHat)) * Real.exp (Lx * s)) Δ

/-- Definitional unfolding of `tighteningRadiusNoiseless`. -/
lemma tighteningRadiusNoiseless_def {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (p : ℝ) (M xiHat : Fin n → ℝ) (Lx vHat Δ s : ℝ) :
    tighteningRadiusNoiseless mesh p M xiHat Lx vHat Δ s =
      min ((weightedNorm p M (fun i ↦ ((mesh.activeSegs (t₀ + s)).card : ℝ) * xiHat i) +
        diagRootInducedNorm p M * (s * vHat)) * Real.exp (Lx * s)) Δ := rfl

/-- Pointwise evaluation of `tighteningRadiusNoiseless`. -/
@[simp, grind =]
lemma tighteningRadiusNoiseless_apply {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (p : ℝ) (M xiHat : Fin n → ℝ) (Lx vHat Δ s : ℝ) :
    tighteningRadiusNoiseless mesh p M xiHat Lx vHat Δ s =
      min ((weightedNorm p M (fun i ↦ ((mesh.activeSegs (t₀ + s)).card : ℝ) * xiHat i) +
        diagRootInducedNorm p M * (s * vHat)) * Real.exp (Lx * s)) Δ := rfl

/-- When `thetaHat = 0`, `tighteningRadius` reduces identically to `tighteningRadiusNoiseless`. -/
lemma tighteningRadius_thetaHat_zero {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (p : ℝ) (M xiHat : Fin n → ℝ) (Lx vHat Δ s : ℝ) :
    tighteningRadius mesh p M xiHat Lx 0 vHat Δ s =
      tighteningRadiusNoiseless mesh p M xiHat Lx vHat Δ s := by
  simp only [tighteningRadius_apply, tighteningRadiusNoiseless_apply, mul_zero, zero_add, add_zero]

/-- Upper cap on `tighteningRadius`. -/
lemma tighteningRadius_le_cap {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) (p : ℝ)
    (M xiHat : Fin n → ℝ) (Lx thetaHat vHat Δ s : ℝ) :
    tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ s ≤
      Δ + diagRootInducedNorm p M * thetaHat := min_le_right _ _

/-- Upper cap on `tighteningRadiusNoiseless`. -/
lemma tighteningRadiusNoiseless_le_cap {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (p : ℝ) (M xiHat : Fin n → ℝ) (Lx vHat Δ s : ℝ) :
    tighteningRadiusNoiseless mesh p M xiHat Lx vHat Δ s ≤ Δ := min_le_right _ _

/-- Nonnegativity of `tighteningRadius` under nonnegative weights, bounds, and elapsed time. -/
lemma tighteningRadius_nonneg {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) (p : ℝ)
    {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) (xiHat : Fin n → ℝ) {Lx thetaHat vHat Δ s : ℝ}
    (htheta : 0 ≤ thetaHat) (hv : 0 ≤ vHat) (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) :
    0 ≤ tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ s := by
  have hroot : 0 ≤ diagRootInducedNorm p M := diagRootInducedNorm_nonneg p hM
  refine le_min ?_ (add_nonneg hΔ (mul_nonneg hroot htheta))
  exact mul_nonneg (add_nonneg (weightedNorm_nonneg p hM _)
    (mul_nonneg hroot (add_nonneg (mul_nonneg (by norm_num) htheta) (mul_nonneg hs hv))))
    (Real.exp_pos _).le

/-- Nonnegativity of `tighteningRadiusNoiseless`. -/
lemma tighteningRadiusNoiseless_nonneg {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (p : ℝ) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) (xiHat : Fin n → ℝ) {Lx vHat Δ s : ℝ}
    (hv : 0 ≤ vHat) (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) :
    0 ≤ tighteningRadiusNoiseless mesh p M xiHat Lx vHat Δ s := by
  simpa only [tighteningRadius_thetaHat_zero] using
    tighteningRadius_nonneg mesh p hM xiHat le_rfl hv hΔ hs

/-- Monotonicity of `tighteningRadius` with respect to elapsed time `s ≥ 0`. -/
theorem tighteningRadius_mono {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 0 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) (xiHat : Fin n → ℝ)
    {Lx thetaHat vHat : ℝ} (Δ : ℝ) (hLx : 0 ≤ Lx) (htheta : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ s₁ ≤
      tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ s₂ := by
  have hroot : 0 ≤ diagRootInducedNorm p M := diagRootInducedNorm_nonneg p hM
  have hnorm_le :
      weightedNorm p M (fun i ↦ ((mesh.activeSegs (t₀ + s₁)).card : ℝ) * xiHat i) ≤
        weightedNorm p M (fun i ↦ ((mesh.activeSegs (t₀ + s₂)).card : ℝ) * xiHat i) := by
    refine weightedNorm_mono_abs hp hM fun i ↦ ?_
    have h1 : (0 : ℝ) ≤ ((mesh.activeSegs (t₀ + s₁)).card : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((mesh.activeSegs (t₀ + s₂)).card : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (mesh.activeSegs_mono (add_le_add_right hs t₀))))
      (abs_nonneg _)
  have hpre₁ : 0 ≤ weightedNorm p M (fun i ↦ ((mesh.activeSegs (t₀ + s₁)).card : ℝ) * xiHat i) +
      diagRootInducedNorm p M * (2 * thetaHat + s₁ * vHat) :=
    add_nonneg (weightedNorm_nonneg p hM _)
      (mul_nonneg hroot (add_nonneg (mul_nonneg (by norm_num) htheta) (mul_nonneg hs₁ hv)))
  have hpre_le :
      weightedNorm p M (fun i ↦ ((mesh.activeSegs (t₀ + s₁)).card : ℝ) * xiHat i) +
        diagRootInducedNorm p M * (2 * thetaHat + s₁ * vHat) ≤
      weightedNorm p M (fun i ↦ ((mesh.activeSegs (t₀ + s₂)).card : ℝ) * xiHat i) +
        diagRootInducedNorm p M * (2 * thetaHat + s₂ * vHat) := by gcongr
  exact min_le_min_right _ (mul_le_mul hpre_le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hLx)) (Real.exp_pos _).le
    (hpre₁.trans hpre_le))

/-- Monotonicity of `tighteningRadiusNoiseless` with respect to elapsed time `s ≥ 0`. -/
theorem tighteningRadiusNoiseless_mono {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 0 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) (xiHat : Fin n → ℝ)
    {Lx vHat : ℝ} (Δ : ℝ) (hLx : 0 ≤ Lx) (hv : 0 ≤ vHat) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs : s₁ ≤ s₂) :
    tighteningRadiusNoiseless mesh p M xiHat Lx vHat Δ s₁ ≤
      tighteningRadiusNoiseless mesh p M xiHat Lx vHat Δ s₂ := by
  simp only [← tighteningRadius_thetaHat_zero]
  exact tighteningRadius_mono mesh hp hM xiHat Δ hLx le_rfl hv hs₁ hs

/-- Pontryagin-tightened state constraint set `X ⊖ weightedZeroBall p M r`. -/
def tightenedConstraintSet {n : ℕ} (X : Set (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ) (r : ℝ) :
    Set (Fin n → ℝ) := X.pontryaginDiff (weightedZeroBall p M r)

/-- Definitional unfolding of `tightenedConstraintSet`. -/
lemma tightenedConstraintSet_def {n : ℕ} (X : Set (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ) (r : ℝ) :
    tightenedConstraintSet X p M r = X.pontryaginDiff (weightedZeroBall p M r) := rfl

/-- Membership characterization for `tightenedConstraintSet`. -/
@[simp, grind =]
lemma mem_tightenedConstraintSet {n : ℕ} (X : Set (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ) (r : ℝ)
    (x : Fin n → ℝ) :
    x ∈ tightenedConstraintSet X p M r ↔ ∀ b ∈ weightedZeroBall p M r, x + b ∈ X :=
  Set.mem_pontryaginDiff_iff

/-- Antitonicity of `tightenedConstraintSet` in the tightening radius `r`. -/
@[gcongr]
lemma tightenedConstraintSet_anti {n : ℕ} (X : Set (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    tightenedConstraintSet X p M r₂ ⊆ tightenedConstraintSet X p M r₁ :=
  Set.pontryaginDiff_anti_right (weightedZeroBall_mono p M hr)

/-- Whenever `0 < p` and `0 ≤ r`, `tightenedConstraintSet X p M r ⊆ X`. -/
lemma tightenedConstraintSet_subset {n : ℕ} (X : Set (Fin n → ℝ)) {p : ℝ} (hp : 0 < p)
    (M : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) : tightenedConstraintSet X p M r ⊆ X :=
  Set.pontryaginDiff_subset_self_of_zero_mem (zero_mem_weightedZeroBall hp M hr)

/-- Repaired feasibility assumption on `X`: `X` is closed and convex, and the maximally tightened
set `tightenedConstraintSet X p M (Δ + diagRootInducedNorm p M * thetaHat)` is nonempty. -/
def ConstraintAssumption {n : ℕ} [NeZero n] (X : Set (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ)
    (thetaHat Δ : ℝ) : Prop :=
  IsClosed X ∧ Convex ℝ X ∧
    (tightenedConstraintSet X p M (Δ + diagRootInducedNorm p M * thetaHat)).Nonempty

/-- Definitional unfolding of `ConstraintAssumption`. -/
lemma constraintAssumption_def {n : ℕ} [NeZero n] (X : Set (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ)
    (thetaHat Δ : ℝ) :
    ConstraintAssumption X p M thetaHat Δ = (IsClosed X ∧ Convex ℝ X ∧
      (tightenedConstraintSet X p M (Δ + diagRootInducedNorm p M * thetaHat)).Nonempty) := rfl

/-- Characterization of `ConstraintAssumption`. -/
@[simp, grind =]
lemma constraintAssumption_iff {n : ℕ} [NeZero n] (X : Set (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ)
    (thetaHat Δ : ℝ) :
    ConstraintAssumption X p M thetaHat Δ ↔ IsClosed X ∧ Convex ℝ X ∧
      (tightenedConstraintSet X p M (Δ + diagRootInducedNorm p M * thetaHat)).Nonempty := Iff.rfl

/-- Noiseless (`thetaHat = 0`) repaired feasibility assumption on `X`: `X` is closed and convex,
and `tightenedConstraintSet X p M Δ` is nonempty. -/
def ConstraintAssumptionNoiseless {n : ℕ} (X : Set (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Δ : ℝ) :
    Prop := IsClosed X ∧ Convex ℝ X ∧ (tightenedConstraintSet X p M Δ).Nonempty

/-- Definitional unfolding of `ConstraintAssumptionNoiseless`. -/
lemma constraintAssumptionNoiseless_def {n : ℕ} (X : Set (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ)
    (Δ : ℝ) :
    ConstraintAssumptionNoiseless X p M Δ =
      (IsClosed X ∧ Convex ℝ X ∧ (tightenedConstraintSet X p M Δ).Nonempty) := rfl

/-- Characterization of `ConstraintAssumptionNoiseless`. -/
@[simp, grind =]
lemma constraintAssumptionNoiseless_iff {n : ℕ} (X : Set (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ)
    (Δ : ℝ) :
    ConstraintAssumptionNoiseless X p M Δ ↔
      IsClosed X ∧ Convex ℝ X ∧ (tightenedConstraintSet X p M Δ).Nonempty := Iff.rfl

/-- When `thetaHat = 0`, `ConstraintAssumption` reduces to `ConstraintAssumptionNoiseless`. -/
lemma constraintAssumption_thetaHat_zero {n : ℕ} [NeZero n] (X : Set (Fin n → ℝ)) (p : ℝ)
    (M : Fin n → ℝ) (Δ : ℝ) :
    ConstraintAssumption X p M 0 Δ ↔ ConstraintAssumptionNoiseless X p M Δ := by simp

/-- Under `ConstraintAssumption`, `tightenedConstraintSet X p M r` is nonempty for all
`r ≤ Δ + diagRootInducedNorm p M * thetaHat`. -/
theorem tightenedConstraintSet_nonempty {n : ℕ} [NeZero n] {X : Set (Fin n → ℝ)} {p : ℝ}
    {M : Fin n → ℝ} {thetaHat Δ r : ℝ} (hX : ConstraintAssumption X p M thetaHat Δ)
    (hr : r ≤ Δ + diagRootInducedNorm p M * thetaHat) : (tightenedConstraintSet X p M r).Nonempty :=
  hX.2.2.mono (tightenedConstraintSet_anti X p M hr)

/-- Under `ConstraintAssumptionNoiseless`, `tightenedConstraintSet X p M r` is nonempty for `r ≤ Δ`.
-/
theorem tightenedConstraintSetNoiseless_nonempty {n : ℕ} {X : Set (Fin n → ℝ)} {p : ℝ}
    {M : Fin n → ℝ} {Δ r : ℝ} (hX : ConstraintAssumptionNoiseless X p M Δ) (hr : r ≤ Δ) :
    (tightenedConstraintSet X p M r).Nonempty :=
  hX.2.2.mono (tightenedConstraintSet_anti X p M hr)

/-- If `X` is closed, then `tightenedConstraintSet X p M r` is closed for every radius `r`. -/
theorem tightenedConstraintSet_closed {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsClosed X)
    (p : ℝ) (M : Fin n → ℝ) (r : ℝ) : IsClosed (tightenedConstraintSet X p M r) :=
  Set.isClosed_pontryaginDiff _ hX

/-- If `X` is convex, then `tightenedConstraintSet X p M r` is convex for every radius `r`. -/
theorem tightenedConstraintSet_convex {n : ℕ} {X : Set (Fin n → ℝ)} (hX : Convex ℝ X)
    (p : ℝ) (M : Fin n → ℝ) (r : ℝ) : Convex ℝ (tightenedConstraintSet X p M r) :=
  Set.convex_pontryaginDiff _ hX

end TighteningBallsAndAssumption

/-! ### 2. Weighted signed distance and Euclidean equivalence -/

section WeightedSignedDistance

/-- Weighted $\ell^p$ signed distance from `x` to `A ⊆ Fin n → ℝ`. -/
noncomputable def weightedSignedDist {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (A : Set (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  sInf ((fun y ↦ weightedNorm p M (x - y)) '' A) -
    sInf ((fun z ↦ weightedNorm p M (x - z)) '' Aᶜ)

/-- Definitional unfolding of `weightedSignedDist`. -/
lemma weightedSignedDist_def {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (A : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    weightedSignedDist p M A x = sInf ((fun y ↦ weightedNorm p M (x - y)) '' A) -
      sInf ((fun z ↦ weightedNorm p M (x - z)) '' Aᶜ) := rfl

/-- Pointwise evaluation of `weightedSignedDist`. -/
@[simp, grind =]
lemma weightedSignedDist_apply {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (A : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    weightedSignedDist p M A x = sInf ((fun y ↦ weightedNorm p M (x - y)) '' A) -
      sInf ((fun z ↦ weightedNorm p M (x - z)) '' Aᶜ) := rfl

private lemma weightedInfDist_nonneg {n : ℕ} (p : ℝ) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    (S : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    0 ≤ sInf ((fun y ↦ weightedNorm p M (x - y)) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · refine le_csInf (hS.image _) ?_; rintro r ⟨y, _, rfl⟩; exact weightedNorm_nonneg p hM _

private lemma weightedInfDist_le_of_mem {n : ℕ} (p : ℝ) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {S : Set (Fin n → ℝ)} {x y : Fin n → ℝ} (hy : y ∈ S) :
    sInf ((fun z ↦ weightedNorm p M (x - z)) '' S) ≤ weightedNorm p M (x - y) :=
  csInf_le ⟨0, by rintro r ⟨z, _, rfl⟩; exact weightedNorm_nonneg p hM _⟩ ⟨y, hy, rfl⟩

private lemma weightedInfDist_zero_of_mem {n : ℕ} {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {S : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ S) :
    sInf ((fun y ↦ weightedNorm p M (x - y)) '' S) = 0 :=
  le_antisymm ((weightedInfDist_le_of_mem p hM hx).trans_eq (by simp [hp]))
    (weightedInfDist_nonneg p hM S x)

/-- For any `x ∈ A`, `weightedSignedDist p M A x ≤ 0`. -/
theorem weightedSignedDist_nonpos_of_mem {n : ℕ} {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {A : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ A) :
    weightedSignedDist p M A x ≤ 0 := by
  rw [weightedSignedDist_def, weightedInfDist_zero_of_mem hp hM hx, zero_sub, neg_nonpos]
  exact weightedInfDist_nonneg p hM Aᶜ x

/-- For any `x ∉ A`, `0 ≤ weightedSignedDist p M A x`. -/
theorem weightedSignedDist_nonneg_of_notMem {n : ℕ} {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {A : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∉ A) :
    0 ≤ weightedSignedDist p M A x := by
  rw [weightedSignedDist_def, weightedInfDist_zero_of_mem hp hM (mem_compl hx), sub_zero]
  exact weightedInfDist_nonneg p hM A x

private lemma weightedInfDist_pos_of_notMem_of_isClosed {n : ℕ} {p : ℝ} (hp : 0 < p)
    {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {A : Set (Fin n → ℝ)} (hA : IsClosed A)
    (hAne : A.Nonempty) {x : Fin n → ℝ} (hx : x ∉ A) :
    0 < sInf ((fun y ↦ weightedNorm p M (x - y)) '' A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨a, ha⟩ := hAne; exact False.elim (hx (Subsingleton.elim x a ▸ ha))
  · let instNZ : NeZero n := ⟨hn.ne'⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hA.isOpen_compl x hx
    refine (mul_pos (@minRootWeight_pos n instNZ p M hM) (half_pos hε_pos)).trans_le
      (le_csInf (hAne.image _) ?_)
    rintro r ⟨y, hy, rfl⟩
    have hex_j : ∃ j : Fin n, ε / 2 < |(x - y) j| := by
      by_contra hnot; push Not at hnot
      have hnorm_le : ‖x - y‖ ≤ ε / 2 := (pi_norm_le_iff_of_nonneg (half_pos hε_pos).le).mpr
        fun j ↦ by simpa only [Real.norm_eq_abs] using hnot j
      have hε_le : ε ≤ ‖x - y‖ := by
        rw [← dist_eq_norm, dist_comm]; by_contra hlt; push Not at hlt; exact hball hlt hy
      linarith
    obtain ⟨j, hj⟩ := hex_j
    calc @minRootWeight n instNZ p M * (ε / 2)
        ≤ (M j) ^ (1 / p) * |(x - y) j| := mul_le_mul
          (Finset.inf'_le (fun i : Fin n ↦ (M i) ^ (1 / p)) (Finset.mem_univ j))
          hj.le (half_pos hε_pos).le (Real.rpow_nonneg (hM j).le _)
      _ = (M j * |(x - y) j| ^ p) ^ (1 / p) := by
          rw [Real.mul_rpow (hM j).le (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ weightedNorm p M (x - y) := by
          rw [weightedNorm_def, weightedLpNorm_def]
          exact Real.rpow_le_rpow (mul_nonneg (hM j).le (Real.rpow_nonneg (abs_nonneg _) _))
            (Finset.single_le_sum (f := fun i : Fin n ↦ M i * |(x - y) i| ^ p)
              (fun i _ ↦ mul_nonneg (hM i).le (Real.rpow_nonneg (abs_nonneg _) _))
              (Finset.mem_univ j))
            (one_div_nonneg.mpr hp.le)

/-- For a closed nonempty set `A`, `weightedSignedDist p M A x ≤ 0` if and only if `x ∈ A`. -/
theorem weightedSignedDist_le_zero_iff_of_isClosed {n : ℕ} {p : ℝ} (hp : 0 < p)
    {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {A : Set (Fin n → ℝ)} (hA : IsClosed A)
    (hAne : A.Nonempty) {x : Fin n → ℝ} :
    weightedSignedDist p M A x ≤ 0 ↔ x ∈ A := by
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  refine ⟨fun h ↦ ?_, weightedSignedDist_nonpos_of_mem hp hM_nonneg⟩; by_contra hx
  have hpos := weightedInfDist_pos_of_notMem_of_isClosed hp hM hA hAne hx
  rw [weightedSignedDist_def, weightedInfDist_zero_of_mem hp hM_nonneg (mem_compl hx), sub_zero]
    at h
  exact hpos.not_ge h

/-- If `A` is closed and nonempty, `0 ≤ α`, and `weightedSignedDist p M A x₀ ≤ -α`, then the
closed weighted ball `weightedClosedBall p M x₀ α` is contained in `A`. -/
theorem weightedClosedBall_subset_of_weightedSignedDist_le_neg {n : ℕ} {p : ℝ} (hp : 0 < p)
    {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {A : Set (Fin n → ℝ)} (hA : IsClosed A)
    (hAne : A.Nonempty) {x₀ : Fin n → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hsd : weightedSignedDist p M A x₀ ≤ -α) : weightedClosedBall p M x₀ α ⊆ A := by
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  by_cases hAc : Aᶜ.Nonempty
  · rcases hα.eq_or_lt with rfl | hα_pos
    · rw [neg_zero] at hsd
      have hx₀ := (weightedSignedDist_le_zero_iff_of_isClosed hp hM hA hAne).mp hsd
      intro y hy; rw [mem_weightedClosedBall] at hy
      rwa [sub_eq_zero.mp ((weightedLpNorm_eq_zero_iff hp hM (y - x₀)).mp
        (le_antisymm hy (weightedNorm_nonneg p hM_nonneg _)))]
    · have hx₀ : x₀ ∈ A := by
        by_contra hnot; linarith [weightedSignedDist_nonneg_of_notMem hp hM_nonneg hnot]
      rw [weightedSignedDist_def, weightedInfDist_zero_of_mem hp hM_nonneg hx₀, zero_sub,
        neg_le_neg_iff] at hsd
      intro y hy; rw [mem_weightedClosedBall] at hy
      let γ : ℝ → (Fin n → ℝ) := fun t ↦ x₀ + t • (y - x₀)
      have hγ_mem : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ A := by
        intro t ht; by_contra ht_not
        have hlt : weightedNorm p M (x₀ - γ t) < α := by
          rw [weightedNorm_sub_comm, show γ t - x₀ = t • (y - x₀) from by simp [γ],
            weightedNorm_smul hp hM_nonneg, abs_of_nonneg ht.1]
          calc t * weightedNorm p M (y - x₀) ≤ t * α := mul_le_mul_of_nonneg_left hy ht.1
            _ < 1 * α := mul_lt_mul_of_pos_right ht.2 hα_pos
            _ = α := one_mul α
        linarith [weightedInfDist_le_of_mem p hM_nonneg (x := x₀) (mem_compl ht_not)]
      have hne_bot : Filter.NeBot (nhdsWithin (1 : ℝ) (Ico 0 1)) :=
        mem_closure_iff_nhdsWithin_neBot.mp (by
          rw [closure_Ico (a := (0 : ℝ)) (b := 1) zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
      exact hA.mem_of_tendsto (by
        rw [← (by simp [γ] : γ 1 = y)]
        exact (continuous_const.add
          (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall hγ_mem)
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hAc; subst hAc; exact subset_univ _

/-- When `p = 2` and `M = fun _ ↦ 1`, `weightedSignedDist` coincides with `Metric.orientedDist`
on `EuclideanSpace ℝ (Fin n)`. -/
theorem weightedSignedDist_two_ones_eq_euclidean {n : ℕ} (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    weightedSignedDist 2 (fun _ ↦ 1) A x =
      Metric.orientedDist
        ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' A) (WithLp.toLp 2 x) := by
  let e : (Fin n → ℝ) ≃ EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm
  have hdist_eq : ∀ u v : Fin n → ℝ, weightedNorm 2 (fun _ ↦ 1) (u - v) = dist (e u) (e v) := by
    intro u v
    rw [EuclideanSpace.dist_eq, Real.sqrt_eq_rpow, weightedNorm_def, weightedLpNorm_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_mul, Real.dist_eq, Pi.sub_apply]; simp [e]
  have hinf_eq : ∀ S : Set (Fin n → ℝ),
      sInf ((fun y ↦ weightedNorm 2 (fun _ ↦ 1) (x - y)) '' S) =
        Metric.infDist (e x) (e '' S) := by
    intro S; rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · have hglb := Metric.isGLB_infDist (x := e x) (hS.image e)
      rw [show ((dist (e x) ·) '' (e '' S)) =
          (fun y ↦ weightedNorm 2 (fun _ ↦ 1) (x - y)) '' S from by
            ext r; simp only [Set.mem_image, exists_exists_and_eq_and]
            exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, hdist_eq x y ▸ h⟩,
              fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (hdist_eq x y).symm ▸ h⟩⟩] at hglb
      exact hglb.csInf_eq (hS.image _)
  have hcompl : (WithLp.toLp 2 '' A)ᶜ = e '' Aᶜ := by
    simpa [e] using (Set.image_compl_eq e.bijective (s := A)).symm
  rw [weightedSignedDist_def, Metric.orientedDist_def, hinf_eq A, hcompl, hinf_eq Aᶜ]; rfl

end WeightedSignedDistance

/-! ### 3. Continuous-time constraint tightening -/

section ContinuousTimeConstraintTightening

private lemma weightedNorm_prefix_absLocalError_le {K n m : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 0 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) {deg : ℕ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {xTilde : ℝ → (Fin n → ℝ)}
    {u : ℝ → (Fin m → ℝ)} {xiHat : Fin n → ℝ}
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (habs : AbsErrorBounded mesh f xTilde u xiHat)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    weightedNorm p M (fun i ↦ ∫ τ in t₀..t, |absLocalError f xTilde u τ i|) ≤
      weightedNorm p M (fun i ↦ ((mesh.activeSegs t).card : ℝ) * xiHat i) := by
  refine weightedNorm_mono_abs hp hM fun i ↦ ?_
  have hpref := mesh.integral_prefix_le_sum_activeSegs ht (fun _ _ ↦ abs_nonneg _)
    (((hxT.intervalIntegrable_deriv i).sub (hfxT_int i)).congr_ae
      (Filter.Eventually.of_forall fun τ ↦ (absLocalError_apply f xTilde u τ i).symm) |>.abs)
  have hsum_le :
      (∑ k ∈ mesh.activeSegs t,
        ∫ τ in mesh.leftNode k..mesh.rightNode k, |absLocalError f xTilde u τ i|) ≤
      ((mesh.activeSegs t).card : ℝ) * xiHat i :=
    calc _ = ∑ k ∈ mesh.activeSegs t, quadratureError mesh f xTilde u k i :=
          Finset.sum_congr rfl fun k _ ↦ (quadratureError_apply mesh f xTilde u k i).symm
      _ ≤ ∑ _k ∈ mesh.activeSegs t, xiHat i := Finset.sum_le_sum fun k _ ↦ habs k i
      _ = ((mesh.activeSegs t).card : ℝ) * xiHat i := by simp [nsmul_eq_mul]
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _)]
  exact (hpref.trans hsum_le).trans (le_abs_self _)

/-- Continuous-time constraint tightening guarantee: if `xTilde (t₀ + s)` belongs to
`tightenedConstraintSet X p M (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ s)` and
the measured prediction error satisfies `≤ Δ`, then `x (t₀ + s) ∈ X`. -/
theorem actualState_mem_of_mem_tightenedConstraintSet {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) {deg : ℕ}
    {nodes : Finset ℝ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {xiHat : Fin n → ℝ} {Lx thetaHat vHat Δ s : ℝ} (hLx : 0 ≤ Lx)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f) (habs : AbsErrorBounded mesh f xTilde u xiHat)
    (hf_lip : ∀ τ ∈ Icc t₀ t_f, ∀ x₁ x₂,
      weightedNorm p M (f τ x₁ (u τ) - f τ x₂ (u τ)) ≤ Lx * weightedNorm p M (x₁ - x₂))
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hs : t₀ + s ∈ Icc t₀ t_f) {X : Set (Fin n → ℝ)} (hxT_mem : xTilde (t₀ + s) ∈
      tightenedConstraintSet X p M (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ s))
    (hΔ : weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + s)) ≤ Δ) :
    x (t₀ + s) ∈ X := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hroot : 0 ≤ diagRootInducedNorm p M := diagRootInducedNorm_nonneg p hM
  have htheta_nonneg : 0 ≤ thetaHat :=
    (lpVecNorm_nonneg p (θ t₀)).trans (hθ t₀ (left_mem_Icc.mpr mesh.left_le_right))
  have hgronwall := predictionError_weightedNorm_le_gronwall
    mesh hp hM hLx hx hxT hx₀ hθ hv hf_lip hfxT_int hfx_int (t₀ + s) hs
  have hpref := weightedNorm_prefix_absLocalError_le mesh hp_pos.le hM hxT habs hfxT_int hs
  rw [show x (t₀ + s) = xTilde (t₀ + s) + (x (t₀ + s) - xTilde (t₀ + s)) by abel]
  refine (Set.mem_pontryaginDiff_iff.mp hxT_mem) _ ((mem_weightedZeroBall p M _ _).mpr ?_)
  rw [weightedNorm_sub_comm, tighteningRadius_apply]
  refine le_min (by
    rw [show (t₀ + s) - t₀ = s by ring] at hgronwall
    exact hgronwall.trans (mul_le_mul_of_nonneg_right
      (add_le_add hpref (mul_le_mul_of_nonneg_left (by linarith) hroot)) (Real.exp_pos _).le))
    (by
      rw [show xTilde (t₀ + s) - x (t₀ + s) =
        measuredPredictionError xTilde x θ (t₀ + s) + θ (t₀ + s) by
          rw [measuredPredictionError_eq_predictionError_sub, predictionError_apply]; abel]
      exact (weightedNorm_add_le hp hM _ _).trans (add_le_add hΔ
        ((weightedNorm_le_diagRootInducedNorm_mul hp_pos hM (θ (t₀ + s))).trans
          (mul_le_mul_of_nonneg_left (hθ (t₀ + s) hs) hroot))))

/-- Relative-error version of `actualState_mem_of_mem_tightenedConstraintSet`. -/
theorem actualState_mem_of_mem_tightenedConstraintSet_rel {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) {deg : ℕ}
    {nodes : Finset ℝ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {epsHat wHat : Fin n → ℝ} {Lx thetaHat vHat Δ s : ℝ} (hLx : 0 ≤ Lx)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f) (hrel : RelErrorBounded mesh f xTilde u epsHat)
    (hw : ∀ i : Fin n, relErrorScale mesh xTilde i ≤ wHat i)
    (hf_lip : ∀ τ ∈ Icc t₀ t_f, ∀ x₁ x₂,
      weightedNorm p M (f τ x₁ (u τ) - f τ x₂ (u τ)) ≤ Lx * weightedNorm p M (x₁ - x₂))
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hs : t₀ + s ∈ Icc t₀ t_f) {X : Set (Fin n → ℝ)} (hxT_mem : xTilde (t₀ + s) ∈
      tightenedConstraintSet X p M
        (tighteningRadius mesh p M (fun i ↦ (wHat i + 1) * epsHat i) Lx thetaHat vHat Δ s))
    (hΔ : weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + s)) ≤ Δ) :
    x (t₀ + s) ∈ X :=
  actualState_mem_of_mem_tightenedConstraintSet mesh hp hM hLx hx hxT hx₀ hθ hv
    (hrel.absErrorBounded hw) hf_lip hfxT_int hfx_int hs hxT_mem hΔ

/-- Noiseless (`thetaHat = 0`) corollary of `actualState_mem_of_mem_tightenedConstraintSet` using
`tighteningRadiusNoiseless` with trigger cap `Δ` directly. -/
theorem actualState_mem_of_mem_tightenedConstraintSet_noiseless {K n m : ℕ} [NeZero n]
    {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x xTilde θ : ℝ → (Fin n → ℝ)}
    {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)} {xiHat : Fin n → ℝ} {Lx vHat Δ s : ℝ}
    (hLx : 0 ≤ Lx) (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p 0 θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (habs : AbsErrorBounded mesh f xTilde u xiHat)
    (hf_lip : ∀ τ ∈ Icc t₀ t_f, ∀ x₁ x₂,
      weightedNorm p M (f τ x₁ (u τ) - f τ x₂ (u τ)) ≤ Lx * weightedNorm p M (x₁ - x₂))
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hs : t₀ + s ∈ Icc t₀ t_f) {X : Set (Fin n → ℝ)} (hxT_mem : xTilde (t₀ + s) ∈
      tightenedConstraintSet X p M (tighteningRadiusNoiseless mesh p M xiHat Lx vHat Δ s))
    (hΔ : weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + s)) ≤ Δ) :
    x (t₀ + s) ∈ X :=
  actualState_mem_of_mem_tightenedConstraintSet mesh hp hM hLx hx hxT hx₀ hθ hv habs hf_lip
    hfxT_int hfx_int hs (by rwa [tighteningRadius_thetaHat_zero]) hΔ

/-- Variant of `actualState_mem_of_mem_tightenedConstraintSet` under unweighted state Lipschitz
continuity `IsStateLipschitz p Lx f t₀ t_f` and weights `∀ i, 1 ≤ M i`. -/
theorem actualState_mem_of_mem_tightenedConstraintSet_stateLipschitz {K n m : ℕ} [NeZero n]
    {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 1 ≤ M i) {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x xTilde θ : ℝ → (Fin n → ℝ)}
    {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)} {xiHat : Fin n → ℝ} {Lx thetaHat vHat Δ s : ℝ}
    (hLx : 0 ≤ Lx) (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (habs : AbsErrorBounded mesh f xTilde u xiHat) (hf_lip : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hs : t₀ + s ∈ Icc t₀ t_f) {X : Set (Fin n → ℝ)} (hxT_mem : xTilde (t₀ + s) ∈
      tightenedConstraintSet X p M
        (tighteningRadius mesh p M xiHat (diagRootInducedNorm p M * Lx) thetaHat vHat Δ s))
    (hΔ : weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + s)) ≤ Δ) :
    x (t₀ + s) ∈ X :=
  actualState_mem_of_mem_tightenedConstraintSet mesh hp (fun i ↦ zero_le_one.trans (hM i))
    (mul_nonneg (diagRootInducedNorm_nonneg p fun i ↦ zero_le_one.trans (hM i)) hLx)
    hx hxT hx₀ hθ hv habs
    (fun τ hτ x₁ x₂ ↦
      weightedNorm_diff_lipschitz_of_one_le (zero_lt_one.trans_le hp) hLx hM hf_lip hτ x₁ x₂ (u τ))
    hfxT_int hfx_int hs hxT_mem hΔ

end ContinuousTimeConstraintTightening

/-! ### 4. Nodal constraint tightening across mesh segments -/

section NodalMeshConstraintTightening

/-- Exact increment of `tighteningRadius` across mesh segment `k`. -/
noncomputable def exactTighteningIncrement {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (p : ℝ) (M xiHat : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) (k : Fin K) : ℝ :=
  tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.rightNode k - t₀) -
    tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)

/-- Definitional unfolding of `exactTighteningIncrement`. -/
lemma exactTighteningIncrement_def {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (p : ℝ) (M xiHat : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) (k : Fin K) :
    exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k =
      tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.rightNode k - t₀) -
        tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀) := rfl

/-- Pointwise evaluation of `exactTighteningIncrement`. -/
@[simp, grind =]
lemma exactTighteningIncrement_apply {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (p : ℝ) (M xiHat : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) (k : Fin K) :
    exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k =
      tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.rightNode k - t₀) -
        tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀) := rfl

/-- Nonnegativity of `exactTighteningIncrement`. -/
lemma exactTighteningIncrement_nonneg {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 0 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) (xiHat : Fin n → ℝ)
    {Lx thetaHat vHat : ℝ} (Δ : ℝ) (hLx : 0 ≤ Lx) (htheta : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    (k : Fin K) : 0 ≤ exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k := by
  rw [exactTighteningIncrement_def, sub_nonneg]
  exact tighteningRadius_mono mesh hp hM xiHat Δ hLx htheta hv
    (sub_nonneg.mpr (mesh.left_le_leftNode k))
    (sub_le_sub_right (mesh.leftNode_le_rightNode k) t₀)

private lemma exists_seg_of_mem_Icc {K : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (hK : 0 < K) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    ∃ k : Fin K, t ∈ Icc (mesh.leftNode k) (mesh.rightNode k) := by
  rcases ht.1.eq_or_lt with rfl | ht_gt
  · have h0 : mesh.leftNode ⟨0, hK⟩ = t₀ := mesh.left_eq
    have hle := mesh.leftNode_le_rightNode ⟨0, hK⟩; rw [h0] at hle; exact ⟨⟨0, hK⟩, h0.le, hle⟩
  · have hA : (mesh.activeSegs t).Nonempty := ⟨⟨0, hK⟩, mesh.mem_activeSegs_iff.mpr
      (by simpa [Mesh.leftNode_apply] using ht_gt)⟩
    set kmax : Fin K := (mesh.activeSegs t).max' hA
    refine ⟨kmax, (mesh.mem_activeSegs_iff.mp (Finset.max'_mem _ hA)).le, ?_⟩
    by_cases hk1 : (kmax : ℕ) + 1 < K
    · have hnot : (⟨(kmax : ℕ) + 1, hk1⟩ : Fin K) ∉ mesh.activeSegs t :=
        fun hmem ↦ (Nat.lt_succ_self _).not_ge (Finset.le_max' _ _ hmem)
      rwa [mesh.mem_activeSegs_iff, not_lt] at hnot
    · rw [Mesh.rightNode_apply,
        (Fin.ext (by simp only [Fin.val_succ]; omega) : kmax.succ = ⟨K, Nat.lt_succ_self K⟩),
        mesh.right_eq]; exact ht.2

/-- Weighted-ball step preservation for `tightenedConstraintSet`. -/
lemma weightedBall_tightenedConstraintSet_step {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) {X : Set (Fin n → ℝ)} {r₁ r₂ α : ℝ}
    (hr₁ : 0 ≤ r₁) (hα : 0 ≤ α) {x₀ x₁ : Fin n → ℝ}
    (hball : weightedClosedBall p M x₀ α ⊆ tightenedConstraintSet X p M r₁)
    (hstep : weightedNorm p M (x₁ - x₀) + (r₂ - r₁) ≤ α) :
    x₁ ∈ tightenedConstraintSet X p M r₂ ∧
      weightedSignedDist p M (tightenedConstraintSet X p M r₂) x₁ ≤ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hx₁ : x₁ ∈ tightenedConstraintSet X p M r₂ := by
    rw [mem_tightenedConstraintSet]
    intro y hy
    rw [mem_weightedZeroBall] at hy
    set v : Fin n → ℝ := (x₁ - x₀) + y
    have hv_le : weightedNorm p M v ≤ α + r₁ :=
      (weightedNorm_add_le hp hM (x₁ - x₀) y).trans (by linarith)
    rcases (add_nonneg hα hr₁).eq_or_lt with hsum | hsum
    · have hv_zero : weightedNorm p M v = 0 :=
        le_antisymm (by linarith) (weightedNorm_nonneg p hM v)
      have hz : x₀ + v ∈ tightenedConstraintSet X p M r₁ := hball (by
        rw [mem_weightedClosedBall, add_sub_cancel_left, hv_zero]; exact hα)
      rw [mem_tightenedConstraintSet] at hz
      have hzero := hz 0 (zero_mem_weightedZeroBall hp_pos M hr₁)
      rwa [show x₀ + v + 0 = x₁ + y from by dsimp only [v]; abel] at hzero
    · let t : ℝ := α / (α + r₁)
      have ht : 0 ≤ t := div_nonneg hα hsum.le
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hsum.le)
      have hz : x₀ + t • v ∈ tightenedConstraintSet X p M r₁ := hball (by
        rw [mem_weightedClosedBall, add_sub_cancel_left, weightedNorm_smul hp_pos hM,
          abs_of_nonneg ht]
        exact (mul_le_mul_of_nonneg_left hv_le ht).trans_eq (div_mul_cancel₀ α hsum.ne'))
      have hw : (1 - t) • v ∈ weightedZeroBall p M r₁ := by
        rw [mem_weightedZeroBall, weightedNorm_smul hp_pos hM, abs_of_nonneg h1t,
          show 1 - t = r₁ / (α + r₁) from by dsimp only [t]; field_simp [hsum.ne']; ring]
        exact (mul_le_mul_of_nonneg_left hv_le (div_nonneg hr₁ hsum.le)).trans_eq
          (div_mul_cancel₀ r₁ hsum.ne')
      rw [mem_tightenedConstraintSet] at hz
      have hzw : (x₀ + t • v) + (1 - t) • v = x₁ + y := by
        calc (x₀ + t • v) + (1 - t) • v = x₀ + (t • v + (1 - t) • v) := by abel
          _ = x₀ + (t + (1 - t)) • v := by rw [add_smul]
          _ = x₀ + v := by norm_num
          _ = x₁ + y := by dsimp only [v]; abel
      simpa only [hzw] using hz ((1 - t) • v) hw
  exact ⟨hx₁, weightedSignedDist_nonpos_of_mem hp_pos hM hx₁⟩

private lemma weightedNorm_integral_abs_le_const {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) {a b C : ℝ} (hab : a ≤ b)
    {g : ℝ → Fin n → ℝ} (hg : ∀ i, IntervalIntegrable (fun τ ↦ g τ i) volume a b)
    (hle : ∀ τ ∈ Icc a b, weightedNorm p M (g τ) ≤ C) :
    weightedNorm p M (fun i ↦ ∫ τ in a..b, |g τ i|) ≤ (b - a) * C := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hmink := weightedNorm_integral_le hp hM hab fun i ↦ (hg i).abs
  rw [show (∫ τ in a..b, weightedNorm p M (fun i ↦ |g τ i|)) =
      ∫ τ in a..b, weightedNorm p M (g τ) from intervalIntegral.integral_congr fun τ _ ↦ by
        simp only [weightedNorm_def, weightedLpNorm_def, abs_abs]] at hmink
  have hg_int : IntervalIntegrable (fun τ ↦ weightedNorm p M (g τ)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hsum : IntervalIntegrable
        (∑ i ∈ Finset.univ, fun τ ↦ g τ i • Pi.single i (1 : ℝ)) volume a b :=
      IntervalIntegrable.sum Finset.univ fun i _ ↦ (hg i).smul_continuousOn continuousOn_const
    refine (intervalIntegrable_const (c := C)).1.mono'
      ((continuous_weightedNorm_of_nonneg hp_pos.le M).comp_aestronglyMeasurable
        (hsum.congr fun τ _ ↦ by
          ext j; rw [Finset.sum_apply, Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]).1.aestronglyMeasurable) ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]; filter_upwards with τ hτ
    rw [Real.norm_of_nonneg (weightedNorm_nonneg p hM _)]; exact hle τ (Ioc_subset_Icc_self hτ)
  have hint_le := intervalIntegral.integral_mono_on hab hg_int intervalIntegrable_const hle
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le; exact hmink.trans hint_le

private lemma weightedNorm_sub_le_of_seg {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) {deg : ℕ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {xTilde : ℝ → (Fin n → ℝ)}
    {u : ℝ → (Fin m → ℝ)} {xiHat : Fin n → ℝ} {Lf : ℝ}
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (habs : AbsErrorBounded mesh f xTilde u xiHat)
    (hf_bound : IsDynamicsBounded p Lf f t₀ t_f)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (k : Fin K) {t : ℝ} (ht : t ∈ Icc (mesh.leftNode k) (mesh.rightNode k)) :
    weightedNorm p M (xTilde t - xTilde (mesh.leftNode k)) ≤
      weightedNorm p M xiHat + diagRootInducedNorm p M * Lf * mesh.segLen k := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hroot : 0 ≤ diagRootInducedNorm p M := diagRootInducedNorm_nonneg p hM
  have hLf_nonneg : 0 ≤ Lf :=
    (lpVecNorm_nonneg p (f t₀ 0 0)).trans (hf_bound t₀ (left_mem_Icc.mpr mesh.left_le_right) 0 0)
  set a : ℝ := mesh.leftNode k
  have hsub_Icc : Icc a t ⊆ Icc t₀ t_f :=
    (Icc_subset_Icc_right ht.2).trans (mesh.Icc_seg_subset_Icc k)
  have hsub_uIcc : uIcc a t ⊆ uIcc t₀ t_f := by
    rw [uIcc_of_le ht.1, uIcc_of_le mesh.left_le_right]; exact hsub_Icc
  let e1 : Fin n → ℝ := fun i ↦ ∫ τ in a..t, |absLocalError f xTilde u τ i|
  let e2 : Fin n → ℝ := fun i ↦ ∫ τ in a..t, |f τ (xTilde τ) (u τ) i|
  have hcoord : ∀ i : Fin n, |(xTilde t - xTilde a) i| ≤ |(e1 + e2) i| := by
    intro i; obtain ⟨P, _, hP⟩ := hxT k i
    have hint_deriv : IntervalIntegrable (fun τ ↦ deriv (fun s ↦ xTilde s i) τ) volume a t :=
      (hxT.intervalIntegrable_deriv i).mono_set hsub_uIcc
    have hint_f : IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume a t :=
      (hfxT_int i).mono_set hsub_uIcc
    have hint_res : IntervalIntegrable (fun τ ↦ absLocalError f xTilde u τ i) volume a t :=
      (hint_deriv.sub hint_f).congr_ae
        (Filter.Eventually.of_forall fun τ ↦ (absLocalError_apply f xTilde u τ i).symm)
    have hftc : xTilde t i - xTilde a i = ∫ τ in a..t, deriv (fun s ↦ xTilde s i) τ := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := (∅ : Finset ℝ))
        (((continuous_apply i).comp_continuousOn hxT.continuousOn).mono
          (by rw [uIcc_of_le ht.1]; exact hsub_Icc))
        (fun τ hτ ↦ ?_) hint_deriv).symm
      rw [Finset.coe_empty, Set.sdiff_empty, min_eq_left ht.1, max_eq_right ht.1] at hτ
      have hd := (P.hasDerivAt τ).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (isOpen_Ioo.mem_nhds ⟨hτ.1, hτ.2.trans_le ht.2⟩) fun s hs ↦ hP s (Ioo_subset_Icc_self hs))
      rwa [← hd.deriv] at hd
    rw [Pi.sub_apply, hftc, show (fun τ ↦ deriv (fun s ↦ xTilde s i) τ) =
        fun τ ↦ absLocalError f xTilde u τ i + f τ (xTilde τ) (u τ) i from by
          ext τ; rw [absLocalError_apply]; ring,
      intervalIntegral.integral_add hint_res hint_f]
    exact (abs_add_le _ _).trans ((add_le_add (intervalIntegral.abs_integral_le_integral_abs ht.1)
      (intervalIntegral.abs_integral_le_integral_abs ht.1)).trans (le_abs_self _))
  have he1_le : weightedNorm p M e1 ≤ weightedNorm p M xiHat := by
    refine weightedNorm_mono_abs hp_pos.le hM fun i ↦ ?_
    have hint_seg : IntervalIntegrable (fun τ ↦ |absLocalError f xTilde u τ i|) volume
        a (mesh.rightNode k) :=
      (((hxT.intervalIntegrable_deriv i).sub (hfxT_int i)).congr_ae
        (Filter.Eventually.of_forall fun τ ↦
          (absLocalError_apply f xTilde u τ i).symm)).abs.mono_set
        (by rw [uIcc_of_le (mesh.leftNode_le_rightNode k), uIcc_of_le mesh.left_le_right]
            exact mesh.Icc_seg_subset_Icc k)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_seg.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le (mesh.leftNode_le_rightNode k)]
        exact Icc_subset_Icc le_rfl ht.2))
      (hint_seg.mono_set (by
        rw [uIcc_of_le ht.2, uIcc_of_le (mesh.leftNode_le_rightNode k)]
        exact Icc_subset_Icc ht.1 le_rfl))
    have hr_nonneg : 0 ≤ ∫ τ in t..mesh.rightNode k, |absLocalError f xTilde u τ i| :=
      intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ abs_nonneg _
    dsimp only [e1]
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _)]
    exact ((by linarith : (∫ τ in a..t, |absLocalError f xTilde u τ i|) ≤
      ∫ τ in a..mesh.rightNode k, |absLocalError f xTilde u τ i|).trans
        ((quadratureError_apply mesh f xTilde u k i) ▸ habs k i)).trans (le_abs_self _)
  have he2_le : weightedNorm p M e2 ≤ diagRootInducedNorm p M * Lf * mesh.segLen k := by
    have hbound := weightedNorm_integral_abs_le_const hp hM ht.1
      (fun i ↦ (hfxT_int i).mono_set hsub_uIcc) (C := diagRootInducedNorm p M * Lf) fun τ hτ ↦
        (weightedNorm_le_diagRootInducedNorm_mul hp_pos hM (f τ (xTilde τ) (u τ))).trans
          (mul_le_mul_of_nonneg_left (hf_bound τ (hsub_Icc hτ) (xTilde τ) (u τ)) hroot)
    have hlen : t - a ≤ mesh.segLen k := by rw [mesh.segLen_apply]; exact sub_le_sub_right ht.2 a
    calc weightedNorm p M e2 ≤ (t - a) * (diagRootInducedNorm p M * Lf) := hbound
      _ ≤ mesh.segLen k * (diagRootInducedNorm p M * Lf) :=
          mul_le_mul_of_nonneg_right hlen (mul_nonneg hroot hLf_nonneg)
      _ = diagRootInducedNorm p M * Lf * mesh.segLen k := by ring
  have hnorm_add :=
    (weightedNorm_mono_abs hp_pos.le hM hcoord).trans (weightedNorm_add_le hp hM e1 e2)
  linarith

/-- Nodal constraint tightening propagation across a single mesh segment `k`. -/
theorem meshNode_tightened_implies_segment {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {deg : ℕ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {xTilde : ℝ → (Fin n → ℝ)}
    {u : ℝ → (Fin m → ℝ)} {xiHat : Fin n → ℝ} {Lx Lf thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx)
    (htheta : 0 ≤ thetaHat) (hv : 0 ≤ vHat) (hΔ : 0 ≤ Δ)
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (habs : AbsErrorBounded mesh f xTilde u xiHat)
    (hf_bound : IsDynamicsBounded p Lf f t₀ t_f)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    {X : Set (Fin n → ℝ)} (hX : ConstraintAssumption X p M thetaHat Δ) (k : Fin K) {α_k : ℝ}
    (hα : weightedNorm p M xiHat + diagRootInducedNorm p M * Lf * mesh.segLen k +
      exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k ≤ α_k)
    (hsd : weightedSignedDist p M (tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)))
      (xTilde (mesh.leftNode k)) ≤ -α_k) :
    ∀ s ∈ Icc (mesh.leftNode k - t₀) (mesh.rightNode k - t₀),
      xTilde (t₀ + s) ∈ tightenedConstraintSet X p M
        (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ s) ∧
      weightedSignedDist p M (tightenedConstraintSet X p M
        (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ s)) (xTilde (t₀ + s)) ≤ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  have hLf_nonneg : 0 ≤ Lf :=
    (lpVecNorm_nonneg p (f t₀ 0 0)).trans (hf_bound t₀ (left_mem_Icc.mpr mesh.left_le_right) 0 0)
  let r := tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ
  have hs₁_nonneg : 0 ≤ mesh.leftNode k - t₀ := sub_nonneg.mpr (mesh.left_le_leftNode k)
  have hα_nonneg : 0 ≤ α_k :=
    (add_nonneg (add_nonneg (weightedNorm_nonneg p hM_nonneg _)
      (mul_nonneg (mul_nonneg (diagRootInducedNorm_nonneg p hM_nonneg) hLf_nonneg)
        (mesh.segLen_nonneg k)))
      (exactTighteningIncrement_nonneg mesh hp_pos.le hM_nonneg xiHat Δ hLx htheta hv k)).trans hα
  have hball : weightedClosedBall p M (xTilde (mesh.leftNode k)) α_k ⊆
      tightenedConstraintSet X p M (r (mesh.leftNode k - t₀)) :=
    weightedClosedBall_subset_of_weightedSignedDist_le_neg hp_pos hM
      (tightenedConstraintSet_closed hX.1 p M _)
      (tightenedConstraintSet_nonempty hX
        (tighteningRadius_le_cap mesh p M xiHat Lx thetaHat vHat Δ _)) hα_nonneg hsd
  intro s hs
  exact weightedBall_tightenedConstraintSet_step hp hM_nonneg
    (tighteningRadius_nonneg mesh p hM_nonneg xiHat htheta hv hΔ hs₁_nonneg)
    hα_nonneg hball ((add_le_add
      (weightedNorm_sub_le_of_seg mesh hp hM_nonneg hxT habs hf_bound hfxT_int k
        (t := t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (by rw [exactTighteningIncrement_def]
          exact sub_le_sub_right
            (tighteningRadius_mono mesh hp_pos.le hM_nonneg xiHat Δ hLx htheta hv
              (hs₁_nonneg.trans hs.1) hs.2) _)).trans hα)

/-- Global constraint satisfaction across `[t₀, t_f]` from nodal signed-distance margins and the
event-triggering bound `≤ Δ`. -/
theorem meshNodes_tightened_implies_actualState {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (hK : 0 < K) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 < M i) {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x xTilde θ : ℝ → (Fin n → ℝ)}
    {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)} {xiHat : Fin n → ℝ}
    {Lx Lf thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (hv : 0 ≤ vHat)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv_sig : IsBoundedSignal p vHat v t₀ t_f) (habs : AbsErrorBounded mesh f xTilde u xiHat)
    (hf_lip : ∀ τ ∈ Icc t₀ t_f, ∀ x₁ x₂,
      weightedNorm p M (f τ x₁ (u τ) - f τ x₂ (u τ)) ≤ Lx * weightedNorm p M (x₁ - x₂))
    (hf_bound : IsDynamicsBounded p Lf f t₀ t_f)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    {X : Set (Fin n → ℝ)} (hX : ConstraintAssumption X p M thetaHat Δ) {α : Fin K → ℝ}
    (hα : ∀ k : Fin K, weightedNorm p M xiHat + diagRootInducedNorm p M * Lf * mesh.segLen k +
      exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k ≤ α k)
    (hsd : ∀ k : Fin K, weightedSignedDist p M (tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)))
      (xTilde (mesh.leftNode k)) ≤ -α k)
    (hΔ : ∀ t ∈ Icc t₀ t_f, weightedNorm p M (measuredPredictionError xTilde x θ t) ≤ Δ) :
    ∀ t ∈ Icc t₀ t_f, x t ∈ X := by
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  intro t ht; obtain ⟨k, hk⟩ := exists_seg_of_mem_Icc mesh hK ht
  have hseg := meshNode_tightened_implies_segment mesh hp hM hLx
    ((lpVecNorm_nonneg p (θ t₀)).trans (hθ t₀ (left_mem_Icc.mpr mesh.left_le_right))) hv
    ((weightedNorm_nonneg p hM_nonneg _).trans (hΔ t₀ (left_mem_Icc.mpr mesh.left_le_right)))
    hxT habs hf_bound hfxT_int hX k (hα k) (hsd k) (t - t₀)
    ⟨sub_le_sub_right hk.1 t₀, sub_le_sub_right hk.2 t₀⟩
  have hts : t₀ + (t - t₀) = t := by ring
  simpa only [hts] using actualState_mem_of_mem_tightenedConstraintSet (X := X) (Δ := Δ)
    (s := t - t₀) mesh hp hM_nonneg hLx hx hxT hx₀ hθ hv_sig habs hf_lip hfxT_int hfx_int
    (by rw [hts]; exact ht) hseg.1 (by rw [hts]; exact hΔ t ht)

end NodalMeshConstraintTightening

end Papers.arxiv_2105_13799
