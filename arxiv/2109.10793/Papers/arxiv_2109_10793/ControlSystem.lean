module

/- Source paper attribution (adapted work):
   Adapted from: Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger,
   "Physics-informed Neural Networks-based Model Predictive Control for Multi-link
   Manipulators", arXiv:2109.10793 (v1), https://arxiv.org/abs/2109.10793.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Weighted Seminorms, Nonlinear Control Systems, and Carathéodory Flows

Continuous-time control problem formulation of Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and
Benjamin Unger, *Physics-informed Neural Networks-based Model Predictive Control for Multi-link
Manipulators* (`arXiv:2109.10793v1`), Sections 1–2:

1. **Positive-semidefinite weighted Euclidean seminorms**: `weightedQuadForm Q x = xᵀ Q x`,
   `weightedSeminorm Q x = √(xᵀ Q x)`, Cauchy–Schwarz and Minkowski inequalities, bundled
   `weightedMatrixSeminorm Q hQ : Seminorm ℝ (EuclideanSpace ℝ (Fin n))`, and kernel criteria.
2. **Nonlinear control systems, Carathéodory solutions, blow-up, and canonical flows**:
   $L^\infty(\mathbb{T}, \mathcal{U})$ admissibility (`IsAdmissibleControlOn`), Carathéodory
   integral solutions (`IsCaratheodorySolutionOn`), local-in-time existence and uniqueness under
   local state Lipschitz continuity (`exists_local_caratheodory_Icc`,
   `eqOn_of_isCaratheodorySolutionOn_locallyLipschitz`), scalar Riccati finite-time blow-up
   (`riccatiControlField`, `not_exists_isCaratheodorySolutionOn_riccati`), global existence and
   uniqueness under uniform state Lipschitz continuity (`existsUnique_caratheodory_Icc`), solution
   operators `controlFlow` and `elapsedFlow` (agreeing with `TauCeti.flowOfLipschitz` on constant
   controls), and the implicit differential-algebraic residual `daeResidual`.

## Main declarations

- **Weighted seminorms**: `Papers.arxiv_2109_10793.weightedQuadForm`,
  `Papers.arxiv_2109_10793.weightedSeminorm`,
  `Papers.arxiv_2109_10793.weightedMatrixSeminorm`,
  `Papers.arxiv_2109_10793.sq_dotProduct_mulVec_le_weightedQuadForm`,
  `Papers.arxiv_2109_10793.weightedSeminorm_triangle`,
  `Papers.arxiv_2109_10793.weightedSeminorm_eq_zero_iff_mulVec_eq_zero`,
  `Papers.arxiv_2109_10793.weightedSeminorm_eq_zero_iff`.
- **Control systems and Carathéodory flows**: `Papers.arxiv_2109_10793.IsAdmissibleControlOn`,
  `Papers.arxiv_2109_10793.IsCaratheodorySolutionOn`,
  `Papers.arxiv_2109_10793.locallyLipschitz_of_contDiff`,
  `Papers.arxiv_2109_10793.eqOn_of_isCaratheodorySolutionOn_locallyLipschitz`,
  `Papers.arxiv_2109_10793.exists_local_caratheodory_Icc`,
  `Papers.arxiv_2109_10793.riccatiControlField`,
  `Papers.arxiv_2109_10793.not_exists_isCaratheodorySolutionOn_riccati`,
  `Papers.arxiv_2109_10793.existsUnique_caratheodory_Icc`,
  `Papers.arxiv_2109_10793.controlFlow`, `Papers.arxiv_2109_10793.elapsedFlow`,
  `Papers.arxiv_2109_10793.controlFlow_eq_of_isCaratheodorySolutionOn`,
  `Papers.arxiv_2109_10793.isCaratheodorySolutionOn_controlFlow`,
  `Papers.arxiv_2109_10793.elapsedFlow_const_eq_flowOfLipschitz`,
  `Papers.arxiv_2109_10793.daeResidual`.

## Source correspondence

In `NicKFU21.tex` (`arXiv:2109.10793v1`):
- Section 1, Notation (lines 201–205): `weightedQuadForm`, `weightedSeminorm`,
  `weightedMatrixSeminorm`, `weightedSeminorm_triangle`,
  `weightedSeminorm_eq_zero_iff_mulVec_eq_zero`, `weightedSeminorm_eq_zero_iff`.
- Section 2 (*Problem formulation*, Equations (1), (2), (3), lines 207–230):
  `IsAdmissibleControlOn`, `IsCaratheodorySolutionOn`, `exists_local_caratheodory_Icc`,
  `eqOn_of_isCaratheodorySolutionOn_locallyLipschitz`, `existsUnique_caratheodory_Icc`,
  `controlFlow`, `elapsedFlow`, `elapsedFlow_const_eq_flowOfLipschitz`, `daeResidual`.

## Formalization Notes

- **Finite-time blow-up under local state Lipschitz continuity** (`arXiv:2109.10793v1`, Section 2,
  line 220): continuity of $f$ plus local state Lipschitz continuity yields local existence
  (`exists_local_caratheodory_Icc`) and uniqueness
  (`eqOn_of_isCaratheodorySolutionOn_locallyLipschitz`, cf. Sonntag 1989, Theorem 54), whereas
  global existence on $[t_0, T]$ requires a uniform Lipschitz or energy bound: `riccatiControlField`
  ($\dot{x} = x^2$, $x(0) = 1$, $u \equiv 0$) blows up before $T = 2$
  (`not_exists_isCaratheodorySolutionOn_riccati`). Global existence holds under uniform state
  Lipschitz continuity (`existsUnique_caratheodory_Icc`).
-/

public section

open Filter Function MeasureTheory Set intervalIntegral
open scoped Matrix NNReal Nat Topology

namespace Papers.arxiv_2109_10793

/-! ### Section 1: Positive-semidefinite weighted Euclidean seminorms -/

section WeightedSeminorm

variable {n : ℕ}

/-- Quadratic form `xᵀ Q x` associated with `Q : Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] def weightedQuadForm (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct x.ofLp (Q.mulVec x.ofLp)

theorem weightedQuadForm_def (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm Q x = dotProduct x.ofLp (Q.mulVec x.ofLp) := rfl

@[simp, grind =] theorem weightedQuadForm_zero (Q : Matrix (Fin n) (Fin n) ℝ) :
    weightedQuadForm Q (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [weightedQuadForm]

@[simp, grind =] theorem weightedQuadForm_neg (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : weightedQuadForm Q (-x) = weightedQuadForm Q x := by
  simp [weightedQuadForm, Matrix.mulVec_neg]

/-- Homogeneous quadratic scaling `weightedQuadForm Q (c • x) = c ^ 2 * weightedQuadForm Q x`. -/
theorem weightedQuadForm_smul (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : weightedQuadForm Q (c • x) = c ^ 2 * weightedQuadForm Q x := by
  simp only [weightedQuadForm, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]; ring

/-- For the identity matrix `1`, `weightedQuadForm 1 x = ‖x‖ ^ 2`. -/
theorem weightedQuadForm_one (x : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ ^ 2 := by
  rw [weightedQuadForm, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]; simp [dotProduct, pow_two]

/-- A positive-semidefinite matrix `Q` defines a nonnegative quadratic form `0 ≤ xᵀ Q x`. -/
theorem weightedQuadForm_nonneg {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ weightedQuadForm Q x := by
  simpa [weightedQuadForm] using hQ.dotProduct_mulVec_nonneg x.ofLp

/-- A positive-definite matrix `Q` is strictly positive on every nonzero Euclidean vector. -/
theorem weightedQuadForm_pos_of_ne_zero {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < weightedQuadForm Q x := by
  simpa [weightedQuadForm] using hQ.dotProduct_mulVec_pos fun h ↦ hx (WithLp.ofLp_injective 2 h)

/-- Weighted Euclidean seminorm `‖x‖_Q = √(xᵀ Q x)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def weightedSeminorm (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := Real.sqrt (weightedQuadForm Q x)

theorem weightedSeminorm_def (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedSeminorm Q x = Real.sqrt (weightedQuadForm Q x) := rfl

/-- Nonnegativity of `weightedSeminorm Q x`. -/
theorem weightedSeminorm_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedSeminorm Q x := Real.sqrt_nonneg _

@[simp, grind =] theorem weightedSeminorm_zero (Q : Matrix (Fin n) (Fin n) ℝ) :
    weightedSeminorm Q (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [weightedSeminorm]

@[simp, grind =] theorem weightedSeminorm_neg (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : weightedSeminorm Q (-x) = weightedSeminorm Q x := by
  simp [weightedSeminorm]

/-- For positive-semidefinite `Q`, `weightedSeminorm Q x ^ 2 = weightedQuadForm Q x`. -/
theorem sq_weightedSeminorm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) : weightedSeminorm Q x ^ 2 = weightedQuadForm Q x :=
  Real.sq_sqrt (weightedQuadForm_nonneg hQ x)

/-- Absolute homogeneity `‖c • x‖_Q = |c| * ‖x‖_Q` for positive-semidefinite `Q`. -/
theorem weightedSeminorm_smul {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : weightedSeminorm Q (c • x) = |c| * weightedSeminorm Q x := by
  rw [weightedSeminorm, weightedQuadForm_smul,
    Real.sqrt_mul' (c ^ 2) (weightedQuadForm_nonneg hQ x), Real.sqrt_sq_eq_abs, ← weightedSeminorm]

@[simp, grind =] theorem weightedSeminorm_one (x : EuclideanSpace ℝ (Fin n)) :
    weightedSeminorm (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ := by
  rw [weightedSeminorm, weightedQuadForm_one, Real.sqrt_sq (norm_nonneg x)]

private lemma weightedQuadForm_add_symm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) : weightedQuadForm Q (x + y) =
      weightedQuadForm Q x + 2 * dotProduct x.ofLp (Q.mulVec y.ofLp) + weightedQuadForm Q y := by
  have hcomm : dotProduct y.ofLp (Q.mulVec x.ofLp) = dotProduct x.ofLp (Q.mulVec y.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]
  simp only [weightedQuadForm, WithLp.ofLp_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    hcomm]; ring

/-- **Cauchy–Schwarz inequality** for positive-semidefinite `Q`: `(xᵀ Q y)² ≤ (xᵀ Q x) (yᵀ Q y)`. -/
theorem sq_dotProduct_mulVec_le_weightedQuadForm {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    dotProduct x.ofLp (Q.mulVec y.ofLp) ^ 2 ≤ weightedQuadForm Q x * weightedQuadForm Q y := by
  have hsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  set b := dotProduct x.ofLp (Q.mulVec y.ofLp)
  set a := weightedQuadForm Q x; set c := weightedQuadForm Q y
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := fun t ↦ by
    have h0 := weightedQuadForm_nonneg hQ (x + t • y)
    rw [weightedQuadForm_add_symm hsymm, weightedQuadForm_smul] at h0
    have hsmul : dotProduct x.ofLp (Q.mulVec (t • y).ofLp) = t * b := by
      simp [b, Matrix.mulVec_smul, dotProduct_smul]
    linarith
  by_cases hc : c = 0
  · rw [hc, mul_zero]; by_contra hb_pos
    have hb_ne : b ≠ 0 := fun hb0 ↦ hb_pos (by simp [hb0])
    have hval := hquad (-(a + 1) / (2 * b)); rw [hc, mul_zero, add_zero] at hval
    linarith [show 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) by field_simp [hb_ne]]
  · have hc_pos : 0 < c := lt_of_le_of_ne (weightedQuadForm_nonneg hQ y) (Ne.symm hc)
    have hmul := mul_nonneg hc_pos.le (hquad (-b / c))
    linarith [show c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 by
      field_simp [hc]; ring]

/-- **Triangle inequality** for `weightedSeminorm Q` when `Q` is positive semidefinite. -/
theorem weightedSeminorm_triangle {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    weightedSeminorm Q (x + y) ≤ weightedSeminorm Q x + weightedSeminorm Q y := by
  have hsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have habs : dotProduct x.ofLp (Q.mulVec y.ofLp) ≤
      weightedSeminorm Q x * weightedSeminorm Q y := by
    have h1 := Real.sqrt_le_sqrt (sq_dotProduct_mulVec_le_weightedQuadForm hQ x y)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (weightedQuadForm_nonneg hQ x)] at h1
    exact (le_abs_self _).trans h1
  have hsq : weightedQuadForm Q (x + y) ≤ (weightedSeminorm Q x + weightedSeminorm Q y) ^ 2 := by
    rw [weightedQuadForm_add_symm hsymm, add_sq, sq_weightedSeminorm hQ x, sq_weightedSeminorm hQ y]
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (weightedSeminorm_nonneg Q x) (weightedSeminorm_nonneg Q y)))

/-- Bundled `Seminorm ℝ (EuclideanSpace ℝ (Fin n))` induced by a PSD matrix `Q`. -/
@[expose]
noncomputable def weightedMatrixSeminorm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  Seminorm.of (weightedSeminorm Q) (weightedSeminorm_triangle hQ) fun c x ↦ by
    simpa [Real.norm_eq_abs] using weightedSeminorm_smul hQ c x

@[simp, grind =] theorem weightedMatrixSeminorm_apply (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    weightedMatrixSeminorm Q hQ x = weightedSeminorm Q x := rfl

/-- For positive-semidefinite `Q`, `weightedSeminorm Q x = 0` iff `Q.mulVec x.ofLp = 0`. -/
theorem weightedSeminorm_eq_zero_iff_mulVec_eq_zero {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    weightedSeminorm Q x = 0 ↔ Q.mulVec x.ofLp = 0 := by
  rw [weightedSeminorm, Real.sqrt_eq_zero (weightedQuadForm_nonneg hQ x), weightedQuadForm]
  simpa using hQ.dotProduct_mulVec_zero_iff (x := x.ofLp)

/-- For positive-definite `Q`, `weightedSeminorm Q` is anisotropic norm (`‖x‖_Q = 0 ↔ x = 0`). -/
theorem weightedSeminorm_eq_zero_iff {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) : weightedSeminorm Q x = 0 ↔ x = 0 := by
  rw [weightedSeminorm_eq_zero_iff_mulVec_eq_zero hQ.posSemidef]
  exact ⟨fun hx ↦ WithLp.ofLp_injective 2 (hQ.mulVec_injective (by simpa using hx)),
    fun hx ↦ by simp [hx]⟩
end WeightedSeminorm

/-! ### Section 2: Nonlinear control systems, Carathéodory flows, and DAE formulation -/

section AdmissibleControl
variable {m : ℕ}

/-- Admissibility of a measurable control input `u` in $L^\infty(T, U)$. -/
@[expose] def IsAdmissibleControlOn (T : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  MemLp u ⊤ (volume.restrict T) ∧ ∀ᵐ t ∂(volume.restrict T), u t ∈ U

theorem isAdmissibleControlOn_def (T : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : IsAdmissibleControlOn T U u =
      (MemLp u ⊤ (volume.restrict T) ∧ ∀ᵐ t ∂(volume.restrict T), u t ∈ U) := rfl

@[grind =] theorem isAdmissibleControlOn_iff (T : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : IsAdmissibleControlOn T U u ↔
      MemLp u ⊤ (volume.restrict T) ∧ ∀ᵐ t ∂(volume.restrict T), u t ∈ U := Iff.rfl

/-- Every constant control taking a value `u₀ ∈ U` is admissible on any time set `T`. -/
theorem isAdmissibleControlOn_const (T : Set ℝ) {U : Set (EuclideanSpace ℝ (Fin m))}
    {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ U) : IsAdmissibleControlOn T U (fun _ ↦ u₀) :=
  ⟨memLp_top_const u₀, Eventually.of_forall fun _ ↦ hu₀⟩

/-- Restricting the time domain preserves $L^\infty$ control admissibility. -/
theorem IsAdmissibleControlOn.mono_time {T₁ T₂ : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (h : IsAdmissibleControlOn T₂ U u) (hT : T₁ ⊆ T₂) :
    IsAdmissibleControlOn T₁ U u :=
  ⟨h.1.mono_measure (Measure.restrict_mono hT le_rfl),
    ae_mono (Measure.restrict_mono hT le_rfl) h.2⟩
end AdmissibleControl

section CaratheodoryControl
variable {n m : ℕ}

/-- Carathéodory (integral/weak) solution of `x'(t) = f(x(t), u(t))`, `x(t₀) = x₀` on `[t₀, T]`. -/
@[expose] def IsCaratheodorySolutionOn
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Icc t₀ T) ∧ IntegrableOn (fun s ↦ f (x s) (u s)) (Icc t₀ T) ∧
    ∀ t ∈ Icc t₀ T, x t = x₀ + ∫ s in t₀..t, f (x s) (u s)

theorem isCaratheodorySolutionOn_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : IsCaratheodorySolutionOn f u t₀ T x₀ x =
      (ContinuousOn x (Icc t₀ T) ∧ IntegrableOn (fun s ↦ f (x s) (u s)) (Icc t₀ T) ∧
        ∀ t ∈ Icc t₀ T, x t = x₀ + ∫ s in t₀..t, f (x s) (u s)) := rfl

@[grind =] theorem isCaratheodorySolutionOn_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : IsCaratheodorySolutionOn f u t₀ T x₀ x ↔
      ContinuousOn x (Icc t₀ T) ∧ IntegrableOn (fun s ↦ f (x s) (u s)) (Icc t₀ T) ∧
        ∀ t ∈ Icc t₀ T, x t = x₀ + ∫ s in t₀..t, f (x s) (u s) := Iff.rfl

/-- Every Carathéodory solution on `[t₀, T]` with `t₀ ≤ T` satisfies `x t₀ = x₀`. -/
theorem IsCaratheodorySolutionOn.init
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (h : IsCaratheodorySolutionOn f u t₀ T x₀ x) (ht : t₀ ≤ T) :
    x t₀ = x₀ := by simpa using h.2.2 t₀ ⟨le_rfl, ht⟩

/-- Restricting the right endpoint from `T₂` to `T₁ ≤ T₂` preserves `IsCaratheodorySolutionOn`. -/
theorem IsCaratheodorySolutionOn.mono_right
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T₁ T₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (h : IsCaratheodorySolutionOn f u t₀ T₂ x₀ x)
    (hT : T₁ ≤ T₂) : IsCaratheodorySolutionOn f u t₀ T₁ x₀ x :=
  ⟨h.1.mono (Icc_subset_Icc_right hT), h.2.1.mono_set (Icc_subset_Icc_right hT),
    fun t ht ↦ h.2.2 t (Icc_subset_Icc_right hT ht)⟩

/-- Every classical trajectory on `[t₀, T]` with integrable right-hand side is a Carathéodory
solution. -/
theorem isCaratheodorySolutionOn_of_hasDerivWithinAt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn x (Icc t₀ T))
    (hderiv : ∀ t ∈ Icc t₀ T, HasDerivWithinAt x (f (x t) (u t)) (Icc t₀ T) t)
    (hint : IntegrableOn (fun s ↦ f (x s) (u s)) (Icc t₀ T)) (hinit : x t₀ = x₀) :
    IsCaratheodorySolutionOn f u t₀ T x₀ x := by
  refine ⟨hcont, hint, fun t ht ↦ ?_⟩
  have hsub : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc_right ht.2
  have hint_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hint.mono_set hsub)
  have hright : ∀ s ∈ Ioo t₀ t, HasDerivWithinAt x (f (x s) (u s)) (Ioi s) s := fun s hs ↦
    ((hderiv s (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans_le ht.2⟩)).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt
  rw [integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hcont.mono hsub) hright hint_t, hinit,
    add_sub_cancel]

/-- Every jointly `C¹` control vector field `f` is uniformly Lipschitz in the state on bounded
balls uniformly over bounded control inputs. -/
theorem locallyLipschitz_of_contDiff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 (uncurry f)) :
    ∀ R ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 R) := by
  intro R _
  have hcdiff : Differentiable ℝ (uncurry f) := hf.differentiable one_ne_zero
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨(max C 0).toNNReal, fun v hv ↦ ?_⟩
  have hdiff_v : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      DifferentiableAt ℝ (fun x ↦ f x v) x := fun x _ ↦ by
    change DifferentiableAt ℝ ((uncurry f) ∘ fun y ↦ (y, v)) x
    exact (hcdiff (x, v)).comp x (differentiableAt_id.prodMk (differentiableAt_const v))
  refine (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le hdiff_v fun x hx ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
  have hchain : fderiv ℝ (fun y ↦ f y v) x =
      (fderiv ℝ (uncurry f) (x, v)).comp (ContinuousLinearMap.inl ℝ _ _) := by
    change fderiv ℝ ((uncurry f) ∘ fun y ↦ (y, v)) x = _
    exact ((hcdiff (x, v)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))).fderiv
  have hinl : ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp [Prod.norm_def]
  rw [hchain]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left hinl (norm_nonneg _)).trans
      ((mul_one _).le.trans ((hC (x, v) ⟨hx, hv⟩).trans (le_max_left _ _))))

private lemma integral_const_mul_sub_pow (L A t₀ t : ℝ) (k : ℕ) :
    (∫ s in t₀..t, L * ((L * (s - t₀)) ^ k / k ! * A)) =
      (L * (t - t₀)) ^ (k + 1) / (k + 1)! * A := by
  have hpull : (∫ s in t₀..t, L * ((L * (s - t₀)) ^ k / k ! * A)) =
      L ^ (k + 1) * A / k ! * ∫ s in t₀..t, (s - t₀) ^ k := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; rw [mul_pow, pow_succ]; ring
  rw [hpull, intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ k), integral_pow,
    sub_self, zero_pow k.succ_ne_zero, sub_zero, Nat.factorial_succ, mul_pow]
  push_cast; field_simp

private lemma norm_sub_le_pow_div_factorial_of_caratheodory
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} {R M : ℝ} {K : ℝ≥0}
    (h₁ : IsCaratheodorySolutionOn f u t₀ T x₀ x₁) (h₂ : IsCaratheodorySolutionOn f u t₀ T x₀ x₂)
    (hx₁R : ∀ s ∈ Icc t₀ T, x₁ s ∈ Metric.closedBall 0 R)
    (hx₂R : ∀ s ∈ Icc t₀ T, x₂ s ∈ Metric.closedBall 0 R)
    (huR : ∀ᵐ s ∂(volume.restrict (Icc t₀ T)), u s ∈ Metric.closedBall 0 R)
    (hLip : ∀ v ∈ Metric.closedBall 0 R, LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 R))
    (hM : ∀ s ∈ Icc t₀ T, ‖x₁ s - x₂ s‖ ≤ M) :
    ∀ (k : ℕ), ∀ t ∈ Icc t₀ T, ‖x₁ t - x₂ t‖ ≤ ((K : ℝ) * (t - t₀)) ^ k / k ! * M := by
  have hu_ae : ∀ᵐ s, s ∈ Ioc t₀ T → u s ∈ Metric.closedBall 0 R :=
    (ae_restrict_iff' measurableSet_Ioc).mp
      (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) huR)
  intro k; induction k with
  | zero => intro t ht; simpa using hM t ht
  | succ k ih =>
    intro t ht; have hsub : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc_right ht.2
    have hint₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (h₁.2.1.mono_set hsub)
    have hint₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (h₂.2.1.mono_set hsub)
    rw [h₁.2.2 t ht, h₂.2.2 t ht, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hint₁ hint₂, ← integral_const_mul_sub_pow (K : ℝ) M t₀ t k]
    refine norm_integral_le_of_norm_le ht.1 ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
    filter_upwards [hu_ae] with s hs hst
    have hsIcc : s ∈ Icc t₀ T := ⟨hst.1.le, hst.2.trans ht.2⟩
    have hdist : ‖f (x₁ s) (u s) - f (x₂ s) (u s)‖ ≤ (K : ℝ) * ‖x₁ s - x₂ s‖ := by
      simpa [dist_eq_norm] using (hLip (u s) (hs ⟨hst.1, hst.2.trans ht.2⟩)).dist_le_mul
        (x₁ s) (hx₁R s hsIcc) (x₂ s) (hx₂R s hsIcc)
    exact hdist.trans (mul_le_mul_of_nonneg_left (ih s hsIcc) K.coe_nonneg)

/-- **Carathéodory uniqueness under local state Lipschitz continuity** on `[t₀, T]`. -/
theorem eqOn_of_isCaratheodorySolutionOn_locallyLipschitz
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hu : MemLp u ⊤ (volume.restrict (Icc t₀ T)))
    (hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 R))
    (h₁ : IsCaratheodorySolutionOn f u t₀ T x₀ x₁) (h₂ : IsCaratheodorySolutionOn f u t₀ T x₀ x₂) :
    EqOn x₁ x₂ (Icc t₀ T) := by
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁.1
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂.1
  let R : ℝ := max (max B₁ B₂) (max (lpNorm u ⊤ (volume.restrict (Icc t₀ T))) 0)
  obtain ⟨K, hKR⟩ := hLip R (le_trans (le_max_right _ _) (le_max_right _ _))
  have hx₁R : ∀ s ∈ Icc t₀ T, x₁ s ∈ Metric.closedBall 0 R := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hB₁ s hs).trans ((le_max_left B₁ B₂).trans (le_max_left _ _))
  have hx₂R : ∀ s ∈ Icc t₀ T, x₂ s ∈ Metric.closedBall 0 R := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hB₂ s hs).trans ((le_max_right B₁ B₂).trans (le_max_left _ _))
  have huR : ∀ᵐ s ∂(volume.restrict (Icc t₀ T)), u s ∈ Metric.closedBall 0 R := by
    filter_upwards [ae_le_lpNorm_exponent_top hu] with s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hs.trans ((le_max_left _ 0).trans (le_max_right _ _))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (h₁.1.sub h₂.1)
  have hiter := norm_sub_le_pow_div_factorial_of_caratheodory h₁ h₂ hx₁R hx₂R huR hKR
    (M := max M₀ 0) fun s hs ↦ (hM₀ s hs).trans (le_max_left _ _)
  intro t ht
  have htend : Tendsto (fun k : ℕ ↦ ((K : ℝ) * (t - t₀)) ^ k / k ! * max M₀ 0) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ) * (t - t₀))).mul_const _
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k t ht)))

private lemma hasDerivAt_of_isCaratheodorySolutionOn_const
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (ht₀ : t₀ ≤ T) (hf_cont : Continuous (fun z ↦ f z u₀))
    (hy : IsCaratheodorySolutionOn f (fun _ ↦ u₀) t₀ T x₀ y) :
    ∀ t ∈ Ioo t₀ T, HasDerivAt y (f (y t) u₀) t := fun t ht ↦ by
  let yMap : C(Icc t₀ T, EuclideanSpace ℝ (Fin n)) := ⟨(Icc t₀ T).domRestrict y, hy.1.domRestrict⟩
  let yExt : ℝ → EuclideanSpace ℝ (Fin n) := IccExtend ht₀ yMap
  have hfExt : Continuous (fun s ↦ f (yExt s) u₀) := hf_cont.comp yMap.continuous.Icc_extend'
  have hprim : HasDerivAt (fun s ↦ x₀ + ∫ ξ in t₀..s, f (yExt ξ) u₀) (f (yExt t) u₀) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hfExt.intervalIntegrable t₀ t)
      hfExt.aestronglyMeasurable.stronglyMeasurableAtFilter hfExt.continuousAt).const_add x₀
  rw [show yExt t = y t from IccExtend_of_mem ht₀ _ (Ioo_subset_Icc_self ht)] at hprim
  refine hprim.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ ?_)
  rw [hy.2.2 s hs]; congr 1; refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [uIcc_of_le hs.1] at hξ
  rw [show yExt ξ = y ξ from IccExtend_of_mem ht₀ _ ⟨hξ.1, hξ.2.trans hs.2⟩]

/-! #### Riccati finite-time blow-up counterexample -/

/-- Scalar quadratic Riccati control field `f(x, u) = x₀²` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def riccatiControlField :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun x _ ↦ WithLp.toLp 2 (fun _ ↦ (x.ofLp 0) ^ 2)

theorem riccatiControlField_def (x u : EuclideanSpace ℝ (Fin 1)) :
    riccatiControlField x u = WithLp.toLp 2 (fun _ ↦ (x.ofLp 0) ^ 2) := rfl

@[simp, grind =] theorem riccatiControlField_apply (x u : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    (riccatiControlField x u).ofLp i = (x.ofLp 0) ^ 2 := rfl

/-- The scalar Riccati control vector field `riccatiControlField` is jointly `ContDiff ℝ k` for
every regularity order `k : WithTop ℕ∞` (including `C^∞` and `C^ω`). -/
theorem contDiff_riccatiControlField {k : WithTop ℕ∞} :
    ContDiff ℝ k (uncurry riccatiControlField) :=
  contDiff_piLp' 2 fun _ ↦ (((contDiff_piLp_apply (p := 2) (i := 0)).comp contDiff_fst).pow 2)

/-- The identically zero control is admissible in $L^\infty([0, 2], \overline{B}(0, 1/2))$. -/
theorem isAdmissibleControlOn_zero_riccati :
    IsAdmissibleControlOn (Icc 0 2) (Metric.closedBall 0 (1 / 2))
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) :=
  isAdmissibleControlOn_const (Icc 0 2) (by norm_num)

private def euclidCoordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap

/-- **Finite-time blow-up of the Riccati control system**: despite `riccatiControlField` being
smooth (hence locally Lipschitz in `x`) and `u ≡ 0` being admissible on `[0, 2]`, the initial value
problem `x' = x²`, `x(0) = 1` admits no Carathéodory solution on `[0, 2]`. -/
theorem not_exists_isCaratheodorySolutionOn_riccati :
    ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
      IsCaratheodorySolutionOn riccatiControlField (fun _ ↦ 0) 0 2
        (WithLp.toLp 2 (fun _ ↦ 1)) x := by
  rintro ⟨x, hx⟩
  let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := euclidCoordCLM 0
  let y : ℝ → ℝ := fun t ↦ e0 (x t)
  have hy_cont : ContinuousOn y (Icc 0 2) := e0.continuous.comp_continuousOn hx.1
  have hy_pos : ∀ t ∈ Icc (0 : ℝ) 2, 1 ≤ y t := fun t ht ↦ by
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      (hx.2.1.mono_set (Icc_subset_Icc_right ht.2))
    have hp : e0 (x t) = e0 (WithLp.toLp 2 (fun _ ↦ 1)) +
        e0 (∫ s in (0 : ℝ)..t, riccatiControlField (x s) 0) := by
      simpa using congrArg e0 (hx.2.2 t ht)
    rw [← e0.intervalIntegral_comp_comm hint] at hp
    have hproj : y t = 1 + ∫ s in (0 : ℝ)..t, (y s) ^ 2 := by
      simpa [y, e0, euclidCoordCLM] using hp
    rw [hproj]
    linarith [intervalIntegral.integral_nonneg (μ := volume) ht.1 fun s _ ↦ sq_nonneg (y s)]
  have hrc : Continuous (fun z ↦ riccatiControlField z 0) :=
    (contDiff_riccatiControlField (k := 0)).continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin 1)))))
  have hx_deriv := hasDerivAt_of_isCaratheodorySolutionOn_const (by norm_num) hrc hx
  have hy_deriv : ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt y ((y t) ^ 2) t := fun t ht ↦
    e0.hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht)
  let g : ℝ → ℝ := fun t ↦ (y t)⁻¹ + t
  have hg_cont : ContinuousOn g (Icc 0 2) :=
    (hy_cont.inv₀ fun t ht ↦ by linarith [hy_pos t ht]).add continuousOn_id
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt g 0 t := fun t ht ↦ by
    have hy0 : y t ≠ 0 := by linarith [hy_pos t (Ioo_subset_Icc_self ht)]
    have hd := ((hy_deriv t ht).inv hy0).add (hasDerivAt_id t)
    rwa [show -((y t) ^ 2) / (y t) ^ 2 + 1 = 0 by field_simp [hy0]; ring] at hd
  have hg_ftc := integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    (hg_cont.mono (Icc_subset_Icc_right (by norm_num)))
    (fun t ht ↦ hg_deriv t ⟨ht.1, ht.2.trans_le (by norm_num)⟩) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hg_ftc
  have hg0 : g 0 = 1 := by
    simp [g, show y 0 = 1 by
      simpa [y, e0, euclidCoordCLM] using congrArg e0 (hx.init (by norm_num))]
  have hrecip : (y 1)⁻¹ = 0 := by dsimp [g] at hg_ftc hg0; linarith
  exact (inv_pos.mpr (by linarith [hy_pos 1 ⟨by norm_num, by norm_num⟩])).ne' hrecip

/-! #### Global Carathéodory existence, uniqueness, and canonical control flow -/

private lemma integrableOn_comp_control_of_lipschitz
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} {K : ℝ≥0}
    (hf_cont : Continuous (uncurry f)) (hu : MemLp u ⊤ (volume.restrict (Icc t₀ T)))
    (hLip : ∀ v, LipschitzWith K (fun x ↦ f x v))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x (Icc t₀ T)) :
    IntegrableOn (fun s ↦ f (x s) (u s)) (Icc t₀ T) := by
  have hmeas_f : AEStronglyMeasurable (fun s ↦ f (x s) (u s)) (volume.restrict (Icc t₀ T)) :=
    hf_cont.comp_aestronglyMeasurable
      ((hx.aestronglyMeasurable measurableSet_Icc).prodMk hu.aestronglyMeasurable)
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  let Ru : ℝ := max (lpNorm u ⊤ (volume.restrict (Icc t₀ T))) 0
  have hf0_cont : Continuous (fun v ↦ f 0 v) :=
    hf_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨Cf0, hCf0⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) Ru)
    |>.exists_bound_of_continuousOn hf0_cont.continuousOn
  refine Integrable.mono'
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (hC := eNorm_ne_top)
      (C := max Cf0 0 + (K : ℝ) * max Cx 0)) hmeas_f ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_le_lpNorm_exponent_top hu] with s hs hus
  have hu_ball : u s ∈ Metric.closedBall 0 Ru := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hus.trans (le_max_left _ 0)
  have h1 : ‖f (x s) (u s) - f 0 (u s)‖ ≤ (K : ℝ) * ‖x s‖ := by
    simpa [dist_eq_norm] using (hLip (u s)).dist_le_mul (x s) 0
  exact (norm_le_insert' _ _).trans
    (add_le_add ((hCf0 (u s) hu_ball).trans (le_max_left _ 0))
      (h1.trans (mul_le_mul_of_nonneg_left ((hCx s hs).trans (le_max_left _ 0)) K.coe_nonneg)))

private noncomputable def picardControlMap
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} {K : ℝ≥0}
    (ht₀ : t₀ ≤ T) (hf_cont : Continuous (uncurry f))
    (hu : MemLp u ⊤ (volume.restrict (Icc t₀ T))) (hLip : ∀ v, LipschitzWith K (fun x ↦ f x v))
    (x₀ : EuclideanSpace ℝ (Fin n)) (y : C(Icc t₀ T, EuclideanSpace ℝ (Fin n))) :
    C(Icc t₀ T, EuclideanSpace ℝ (Fin n)) where
  toFun t := x₀ + ∫ s in t₀..t, f (IccExtend ht₀ y s) (u s)
  continuous_toFun := by
    have hI : IntegrableOn (fun s ↦ f (IccExtend ht₀ y s) (u s)) (uIcc t₀ T) := by
      rw [uIcc_of_le ht₀]; exact integrableOn_comp_control_of_lipschitz hf_cont hu hLip
        y.continuous.Icc_extend'.continuousOn
    have hprim := continuousOn_primitive_interval hI; rw [uIcc_of_le ht₀] at hprim
    exact (continuousOn_const.add hprim).comp_continuous continuous_subtype_val Subtype.prop

private lemma dist_iterate_picardControlMap_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} {K : ℝ≥0}
    (ht₀ : t₀ ≤ T) (hf_cont : Continuous (uncurry f))
    (hu : MemLp u ⊤ (volume.restrict (Icc t₀ T))) (hLip : ∀ v, LipschitzWith K (fun x ↦ f x v))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (y z : C(Icc t₀ T, EuclideanSpace ℝ (Fin n))) (t : Icc t₀ T) :
    dist ((picardControlMap ht₀ hf_cont hu hLip x₀)^[k] y t)
         ((picardControlMap ht₀ hf_cont hu hLip x₀)^[k] z t) ≤
      ((K : ℝ) * (t - t₀)) ^ k / k ! * dist y z := by
  induction k generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := y) (g := z) t
  | succ k ih =>
    set Y := (picardControlMap ht₀ hf_cont hu hLip x₀)^[k] y
    set Z := (picardControlMap ht₀ hf_cont hu hLip x₀)^[k] z
    have hint : ∀ W : C(Icc t₀ T, EuclideanSpace ℝ (Fin n)),
        IntervalIntegrable (fun s ↦ f (IccExtend ht₀ W s) (u s)) volume t₀ t := fun W ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).2
        ((integrableOn_comp_control_of_lipschitz hf_cont hu hLip
          W.continuous.Icc_extend'.continuousOn).mono_set (Icc_subset_Icc_right t.2.2))
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
    change ‖(x₀ + ∫ s in t₀..(t : ℝ), f (IccExtend ht₀ Y s) (u s)) -
            (x₀ + ∫ s in t₀..(t : ℝ), f (IccExtend ht₀ Z s) (u s))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint Y) (hint Z),
      ← integral_const_mul_sub_pow (K : ℝ) (dist y z) t₀ t k]
    refine norm_integral_le_of_norm_le t.2.1 ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine Eventually.of_forall fun s hst ↦ ?_
    have hsIcc : s ∈ Icc t₀ T := ⟨hst.1.le, hst.2.trans t.2.2⟩
    rw [IccExtend_of_mem ht₀ Y hsIcc, IccExtend_of_mem ht₀ Z hsIcc]
    have hL : ‖f (Y ⟨s, hsIcc⟩) (u s) - f (Z ⟨s, hsIcc⟩) (u s)‖ ≤
        (K : ℝ) * dist (Y ⟨s, hsIcc⟩) (Z ⟨s, hsIcc⟩) := by
      simpa [dist_eq_norm] using (hLip (u s)).dist_le_mul (Y ⟨s, hsIcc⟩) (Z ⟨s, hsIcc⟩)
    exact hL.trans (mul_le_mul_of_nonneg_left (ih ⟨s, hsIcc⟩) K.coe_nonneg)

/-- **Global Carathéodory existence and uniqueness** on `[t₀, T]` for jointly continuous control
fields that are uniformly Lipschitz in the state and driven by $L^\infty([t₀, T])$ controls. -/
theorem existsUnique_caratheodory_Icc
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} {K : ℝ≥0}
    (ht₀ : t₀ ≤ T) (hf_cont : Continuous (uncurry f))
    (hu : MemLp u ⊤ (volume.restrict (Icc t₀ T))) (hLip : ∀ v, LipschitzWith K (fun x ↦ f x v))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! x : C(Icc t₀ T, EuclideanSpace ℝ (Fin n)),
      IsCaratheodorySolutionOn f u t₀ T x₀ (IccExtend ht₀ x) := by
  let P := picardControlMap ht₀ hf_cont hu hLip x₀
  obtain ⟨k, hk⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ) * (T - t₀))).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have h0 : 0 ≤ ((K : ℝ) * (T - t₀)) ^ k / k ! := by
    have hsub : 0 ≤ T - t₀ := sub_nonneg.2 ht₀; positivity
  have hContract : ContractingWith (((K : ℝ) * (T - t₀)) ^ k / k !).toNNReal (P^[k]) := by
    refine ⟨Real.toNNReal_lt_one.2 hk, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
    rw [Real.coe_toNNReal _ h0, ContinuousMap.dist_le (by positivity)]; intro t
    refine (dist_iterate_picardControlMap_le ht₀ hf_cont hu hLip x₀ k y z t).trans ?_
    have h1 : 0 ≤ (K : ℝ) * (t - t₀) := mul_nonneg K.coe_nonneg (sub_nonneg.2 t.2.1)
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 t₀) K.coe_nonneg
    gcongr
  let xStar : C(Icc t₀ T, EuclideanSpace ℝ (Fin n)) := ContractingWith.fixedPoint (P^[k]) hContract
  have hxFixed : IsFixedPt P xStar := hContract.isFixedPt_fixedPoint_iterate
  have hsol : IsCaratheodorySolutionOn f u t₀ T x₀ (IccExtend ht₀ xStar) := by
    refine ⟨xStar.continuous.Icc_extend'.continuousOn,
      integrableOn_comp_control_of_lipschitz hf_cont hu hLip
        xStar.continuous.Icc_extend'.continuousOn, fun t ht ↦ ?_⟩
    rw [IccExtend_of_mem ht₀ xStar ht]; conv_lhs => rw [← hxFixed]
    rfl
  refine ⟨xStar, hsol, fun y hy ↦ ContinuousMap.ext fun t ↦ by
    simpa [IccExtend_of_mem ht₀ _ t.2] using eqOn_of_isCaratheodorySolutionOn_locallyLipschitz hu
      (fun _ _ ↦ ⟨K, fun v _ ↦ (hLip v).lipschitzOnWith⟩) hy hsol t.2⟩

/-- Canonical Carathéodory solution operator (control flow) `φ(t; t₀, u, x₀)` mapping `(t₀, t, u,
x₀)` to `x(t)` when a Carathéodory solution exists on `[t₀, t]`, and returning `x₀` otherwise. -/
@[expose] noncomputable def controlFlow
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (t₀ t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : t₀ ≤ t ∧ ∃ x, IsCaratheodorySolutionOn f u t₀ t x₀ x
    then Classical.choose h.2 t else x₀

/-- Elapsed-time solution operator `φ(τ, u, x₀) = controlFlow f 0 τ u x₀`. -/
@[expose] noncomputable def elapsedFlow
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := controlFlow f 0 τ u x₀

/-- Definitional unfolding of `elapsedFlow`. -/
theorem elapsedFlow_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    elapsedFlow f τ u x₀ = controlFlow f 0 τ u x₀ := rfl

@[simp, grind =] theorem controlFlow_self
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    controlFlow f t₀ t₀ u x₀ = x₀ := by
  classical
  have hex : ∃ x, IsCaratheodorySolutionOn f u t₀ t₀ x₀ x := ⟨fun _ ↦ x₀, continuousOn_const, by
    rw [Icc_self]; exact integrableOn_singleton eNorm_ne_top (by simp),
    fun t ht ↦ by have hteq : t = t₀ := le_antisymm ht.2 ht.1; subst hteq; simp⟩
  have hcond : t₀ ≤ t₀ ∧ ∃ x, IsCaratheodorySolutionOn f u t₀ t₀ x₀ x := ⟨le_rfl, hex⟩
  rw [controlFlow, dite_eq_left hcond]; exact (Classical.choose_spec hcond.2).init le_rfl

@[simp, grind =] theorem elapsedFlow_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    elapsedFlow f 0 u x₀ = x₀ := controlFlow_self f 0 u x₀

/-- Under local state Lipschitz continuity and $L^\infty$ control boundedness, `controlFlow`
evaluates every Carathéodory solution on `[t₀, T]` at every time `t ∈ [t₀, T]`. -/
theorem controlFlow_eq_of_isCaratheodorySolutionOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (ht : t ∈ Icc t₀ T)
    (hu : MemLp u ⊤ (volume.restrict (Icc t₀ T)))
    (hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 R))
    (hx : IsCaratheodorySolutionOn f u t₀ T x₀ x) : controlFlow f t₀ t u x₀ = x t := by
  classical
  have hx_t : IsCaratheodorySolutionOn f u t₀ t x₀ x := hx.mono_right ht.2
  have hcond : t₀ ≤ t ∧ ∃ y, IsCaratheodorySolutionOn f u t₀ t x₀ y := ⟨ht.1, x, hx_t⟩
  rw [controlFlow, dite_eq_left hcond]; exact eqOn_of_isCaratheodorySolutionOn_locallyLipschitz
    (hu.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))
    hLip (Classical.choose_spec hcond.2) hx_t ⟨ht.1, le_rfl⟩

private lemma IsCaratheodorySolutionOn.congr_eqOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : IsCaratheodorySolutionOn f u t₀ T x₀ y)
    (heq : EqOn x y (Icc t₀ T)) : IsCaratheodorySolutionOn f u t₀ T x₀ x := by
  refine ⟨hy.1.congr heq, hy.2.1.congr_fun (fun s hs ↦ by rw [heq hs]) measurableSet_Icc,
    fun t ht ↦ ?_⟩
  rw [heq ht, hy.2.2 t ht]; refine congrArg (x₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  rw [uIcc_of_le ht.1] at hs; rw [heq ⟨hs.1, hs.2.trans ht.2⟩]

/-- Under joint continuity, uniform state Lipschitz continuity, and $L^\infty([t₀, T])$ control
boundedness, `t ↦ controlFlow f t₀ t u x₀` is the unique Carathéodory solution on `[t₀, T]`. -/
theorem isCaratheodorySolutionOn_controlFlow
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} {K : ℝ≥0}
    (ht₀ : t₀ ≤ T) (hf_cont : Continuous (uncurry f))
    (hu : MemLp u ⊤ (volume.restrict (Icc t₀ T))) (hLip : ∀ v, LipschitzWith K (fun x ↦ f x v))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsCaratheodorySolutionOn f u t₀ T x₀ (fun t ↦ controlFlow f t₀ t u x₀) := by
  obtain ⟨y, hy, _⟩ := existsUnique_caratheodory_Icc ht₀ hf_cont hu hLip x₀
  exact hy.congr_eqOn fun t ht ↦ controlFlow_eq_of_isCaratheodorySolutionOn ht hu
    (fun _ _ ↦ ⟨K, fun v _ ↦ (hLip v).lipschitzOnWith⟩) hy

private def clampCoord (B s : ℝ) : ℝ := max (-B) (min B s)
private lemma clampCoord_eq_of_abs_le {B s : ℝ} (h : |s| ≤ B) : clampCoord B s = s := by
  rcases abs_le.mp h with ⟨h1, h2⟩; simp [clampCoord, min_eq_right h2, max_eq_right h1]
private lemma abs_clampCoord_le {B : ℝ} (hB : 0 ≤ B) (s : ℝ) : |clampCoord B s| ≤ B := by
  rw [clampCoord, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
private lemma abs_clampCoord_sub_le (B a b : ℝ) : |clampCoord B a - clampCoord B b| ≤ |a - b| := by
  have hmin : |min B a - min B b| ≤ |a - b| := by
    cases le_total B a <;> cases le_total B b <;> simp only [min_eq_left, min_eq_right, *] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmax (x y : ℝ) : |max (-B) x - max (-B) y| ≤ |x - y| := by
    cases le_total (-B) x <;> cases le_total (-B) y <;> simp only [max_eq_left, max_eq_right, *] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  exact (hmax _ _).trans hmin

private noncomputable def clampEuclid {d : ℕ} (B : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ clampCoord B (x.ofLp i))
private lemma continuous_clampEuclid {d : ℕ} (B : ℝ) : Continuous (clampEuclid (d := d) B) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_const.max
    (continuous_const.min ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))))
private lemma lipschitzWith_clampEuclid {d : ℕ} (B : ℝ) :
    LipschitzWith 1 (clampEuclid (d := d) B) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [clampEuclid, sq_abs] using sq_le_sq.mpr (abs_clampCoord_sub_le B (x.ofLp i) (y.ofLp i))
private lemma clampEuclid_eq_of_norm_le {d : ℕ} {B : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ B) : clampEuclid B x = x := by
  ext i; exact clampCoord_eq_of_abs_le ((Real.norm_eq_abs _).symm.trans_le
    ((PiLp.norm_apply_le x i).trans hx))
private lemma norm_clampEuclid_le {d : ℕ} {B : ℝ} (hB : 0 ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    ‖clampEuclid B x‖ ≤ ((d : ℝ) + 1) * B := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin d, (clampEuclid B x).ofLp i ^ 2
      ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        simpa [clampEuclid, sq_abs] using sq_le_sq.mpr
          (by rw [abs_of_nonneg hB]; exact abs_clampCoord_le hB (x.ofLp i))
    _ = (d : ℝ) * B ^ 2 := by simp
    _ ≤ (((d : ℝ) + 1) * B) ^ 2 := by nlinarith [sq_nonneg B, Nat.cast_nonneg (α := ℝ) d]

private lemma exists_clamped_caratheodory_Icc
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T : ℝ} (ht₀ : t₀ ≤ T) (Bx Bu : ℝ)
    (hBx : 0 ≤ Bx) (hBu : 0 ≤ Bu) (hf_cont : Continuous (uncurry f))
    (hu : MemLp u ⊤ (volume.restrict (Icc t₀ T)))
    (hLip : ∀ B ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall 0 B,
      LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 B))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ (xc : C(Icc t₀ T, EuclideanSpace ℝ (Fin n))) (M : ℝ), 0 ≤ M ∧
      IsCaratheodorySolutionOn (fun x v ↦ f (clampEuclid Bx x) (clampEuclid Bu v))
        u t₀ T x₀ (IccExtend ht₀ xc) ∧
      (∀ x v, ‖f (clampEuclid Bx x) (clampEuclid Bu v)‖ ≤ M) ∧
      (∀ r ∈ Icc t₀ T, (∀ s ∈ Icc t₀ r, ‖IccExtend ht₀ xc s‖ ≤ Bx) →
        (∀ᵐ s ∂(volume.restrict (Icc t₀ r)), ‖u s‖ ≤ Bu) →
        IsCaratheodorySolutionOn f u t₀ r x₀ (IccExtend ht₀ xc)) := by
  let Ball : ℝ := max (((n : ℝ) + 1) * Bx) (((m : ℝ) + 1) * Bu)
  obtain ⟨K, hK⟩ := hLip Ball (le_trans (by positivity) (le_max_left _ _))
  let fc := fun x v ↦ f (clampEuclid Bx x) (clampEuclid Bu v)
  have hfc_cont : Continuous (uncurry fc) := hf_cont.comp
    (((continuous_clampEuclid Bx).comp continuous_fst).prodMk
      ((continuous_clampEuclid Bu).comp continuous_snd))
  have hx_mem : ∀ x, clampEuclid Bx x ∈ Metric.closedBall 0 Ball := fun x ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_clampEuclid_le hBx x).trans (le_max_left _ _)
  have hv_mem : ∀ v, clampEuclid Bu v ∈ Metric.closedBall 0 Ball := fun v ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_clampEuclid_le hBu v).trans (le_max_right _ _)
  have hfc_lip : ∀ v, LipschitzWith K (fun x ↦ fc x v) := fun v ↦
    LipschitzWith.of_dist_le_mul fun x y ↦
      ((hK _ (hv_mem v)).dist_le_mul _ (hx_mem x) _ (hx_mem y)).trans
        (mul_le_mul_of_nonneg_left (by
          have h := (lipschitzWith_clampEuclid Bx).dist_le_mul x y
          rwa [NNReal.coe_one, one_mul] at h) K.coe_nonneg)
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) Ball).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) Ball)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  obtain ⟨xc, hxc, _⟩ := existsUnique_caratheodory_Icc ht₀ hfc_cont hu hfc_lip x₀
  refine ⟨xc, max M₀ 0, le_max_right _ _, hxc,
    fun x v ↦ (hM₀ (clampEuclid Bx x, clampEuclid Bu v) ⟨hx_mem x, hv_mem v⟩).trans
      (le_max_left _ _),
    fun r hr hsub hu_ae ↦ ?_⟩
  have hfeq_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ r)),
      fc (IccExtend ht₀ xc s) (u s) = f (IccExtend ht₀ xc s) (u s) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_ae] with s hs hus
    change f (clampEuclid Bx _) (clampEuclid Bu _) = _
    rw [clampEuclid_eq_of_norm_le (hsub s hs), clampEuclid_eq_of_norm_le hus]
  refine ⟨hxc.1.mono (Icc_subset_Icc_right hr.2),
    (hxc.2.1.mono_set (Icc_subset_Icc_right hr.2)).congr hfeq_ae, fun t ht ↦ ?_⟩
  rw [hxc.2.2 t ⟨ht.1, ht.2.trans hr.2⟩]; refine congrArg (x₀ + ·) ?_
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hfeq_ae] with s hs hst
  exact hs ⟨hst.1.le, hst.2.trans ht.2⟩

/-- **Local-in-time Carathéodory existence and uniqueness** (Sontag 1998, Theorem 54): if `f` is
jointly continuous and locally Lipschitz in the state on bounded balls and `u ∈ L^\infty([t₀, T])`
with `t₀ < T` and `0 < R`, there exists `δ > 0` (`t₀ + δ ≤ T`) such that `t ↦ controlFlow f t₀ t u
x₀` stays inside `Metric.closedBall x₀ R` and is the unique Carathéodory solution on `[t₀, t₀ +
δ]`. -/
theorem exists_local_caratheodory_Icc
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T R : ℝ}
    (ht₀ : t₀ < T) (hR : 0 < R) (hf_cont : Continuous (uncurry f))
    (hu : MemLp u ⊤ (volume.restrict (Icc t₀ T)))
    (hLip : ∀ B ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall 0 B,
      LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 B))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ δ > 0, t₀ + δ ≤ T ∧
      (∀ t ∈ Icc t₀ (t₀ + δ), controlFlow f t₀ t u x₀ ∈ Metric.closedBall x₀ R) ∧
      IsCaratheodorySolutionOn f u t₀ (t₀ + δ) x₀ (fun t ↦ controlFlow f t₀ t u x₀) ∧
      ∀ y, IsCaratheodorySolutionOn f u t₀ (t₀ + δ) x₀ y →
        EqOn y (fun t ↦ controlFlow f t₀ t u x₀) (Icc t₀ (t₀ + δ)) := by
  let Bx : ℝ := ‖x₀‖ + R; let Bu : ℝ := max (lpNorm u ⊤ (volume.restrict (Icc t₀ T))) 0
  obtain ⟨xc, M, hM_nn, hxc, hfc_bd, hunclamp⟩ := exists_clamped_caratheodory_Icc ht₀.le Bx Bu
    (by positivity) (le_max_right _ _) hf_cont hu hLip x₀
  let δ : ℝ := min (T - t₀) (R / (M + 1))
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ht₀) (div_pos hR (by positivity))
  have htδ : t₀ + δ ≤ T := by linarith [min_le_left (T - t₀) (R / (M + 1))]
  have hxc_ball : ∀ t ∈ Icc t₀ (t₀ + δ), IccExtend ht₀.le xc t ∈ Metric.closedBall x₀ R :=
      fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, hxc.2.2 t ⟨ht.1, ht.2.trans htδ⟩, add_sub_cancel_left]
    have hnorm_int := norm_integral_le_of_norm_le (μ := volume) ht.1
      (Eventually.of_forall fun s _ ↦ hfc_bd (IccExtend ht₀.le xc s) (u s))
      intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul] at hnorm_int
    have hdt : t - t₀ ≤ R / (M + 1) := (sub_le_iff_le_add'.mpr ht.2).trans (min_le_right _ _)
    exact hnorm_int.trans ((mul_le_mul_of_nonneg_right hdt hM_nn).trans
      ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
        (div_mul_cancel₀ R (by positivity))))
  have hu_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ (t₀ + δ))), ‖u s‖ ≤ Bu :=
    ae_mono (Measure.restrict_mono (Icc_subset_Icc_right htδ) le_rfl)
      ((ae_le_lpNorm_exponent_top hu).mono fun _ hs ↦ hs.trans (le_max_left _ _))
  have hsol_f := hunclamp (t₀ + δ) ⟨by linarith, htδ⟩ (fun s hs ↦ by
    have hd : ‖IccExtend ht₀.le xc s - x₀‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hxc_ball s hs
    calc ‖IccExtend ht₀.le xc s‖ = ‖(IccExtend ht₀.le xc s - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖IccExtend ht₀.le xc s - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ Bx := by change _ ≤ ‖x₀‖ + R; linarith) hu_ae
  have hu_sub : MemLp u ⊤ (volume.restrict (Icc t₀ (t₀ + δ))) :=
    hu.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right htδ) le_rfl)
  have hflow_eq : EqOn (fun t ↦ controlFlow f t₀ t u x₀) (IccExtend ht₀.le xc)
      (Icc t₀ (t₀ + δ)) := fun t ht ↦
    controlFlow_eq_of_isCaratheodorySolutionOn ht hu_sub hLip hsol_f
  have hsol_flow := hsol_f.congr_eqOn hflow_eq
  refine ⟨δ, hδ_pos, htδ, fun t ht ↦ ?_, hsol_flow,
    fun y hy ↦ eqOn_of_isCaratheodorySolutionOn_locallyLipschitz hu_sub hLip hy hsol_flow⟩
  change (fun s ↦ controlFlow f t₀ s u x₀) t ∈ _; rw [hflow_eq ht]; exact hxc_ball t ht

/-- **Global Carathéodory existence from an a priori tube bound**: if `f` is jointly continuous
and locally Lipschitz in the state on bounded balls, `u ∈ L^\infty([t₀, T])`, `‖x₀‖ ≤ R`, and every
Carathéodory solution `y` on a subinterval `[t₀, r]` (`r ≤ T`) remaining inside
`Metric.closedBall 0 (R + 1)` obeys the tighter bound `∀ s ∈ Icc t₀ r, ‖y s‖ ≤ R`, then
`t ↦ controlFlow f t₀ t u x₀` is a Carathéodory solution on `[t₀, T]` and stays inside
`Metric.closedBall 0 R`. -/
theorem exists_caratheodory_Icc_of_apriori_bound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ T R : ℝ}
    (ht₀ : t₀ ≤ T) (hR : 0 ≤ R) (hf_cont : Continuous (uncurry f))
    (hu : MemLp u ⊤ (volume.restrict (Icc t₀ T)))
    (hLip : ∀ B ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall 0 B,
      LipschitzOnWith K (fun x ↦ f x v) (Metric.closedBall 0 B))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ ≤ R)
    (hapriori : ∀ r ∈ Icc t₀ T, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
      IsCaratheodorySolutionOn f u t₀ r x₀ y → (∀ s ∈ Icc t₀ r, ‖y s‖ ≤ R + 1) →
      ∀ s ∈ Icc t₀ r, ‖y s‖ ≤ R) :
    IsCaratheodorySolutionOn f u t₀ T x₀ (fun t ↦ controlFlow f t₀ t u x₀) ∧
      ∀ t ∈ Icc t₀ T, controlFlow f t₀ t u x₀ ∈ Metric.closedBall 0 R := by
  let Bx : ℝ := R + 1
  let Bu : ℝ := max (lpNorm u ⊤ (volume.restrict (Icc t₀ T))) 0
  obtain ⟨xc, _, _, hxc, _, hunclamp⟩ := exists_clamped_caratheodory_Icc ht₀ Bx Bu
    (by positivity) (le_max_right _ _) hf_cont hu hLip x₀
  let y : ℝ → EuclideanSpace ℝ (Fin n) := IccExtend ht₀ xc
  have hy_norm_cont : Continuous (fun s ↦ ‖y s‖) := continuous_norm.comp xc.continuous.Icc_extend'
  have hy_t0 : y t₀ = x₀ := hxc.init ht₀
  have hu_ae : ∀ r ∈ Icc t₀ T, ∀ᵐ s ∂(volume.restrict (Icc t₀ r)), ‖u s‖ ≤ Bu := fun r hr ↦
    ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hr.2) le_rfl)
      ((ae_le_lpNorm_exponent_top hu).mono fun _ hs ↦ hs.trans (le_max_left _ _))
  have hy_sol_sub : ∀ r ∈ Icc t₀ T, (∀ s ∈ Icc t₀ r, ‖y s‖ ≤ Bx) →
      IsCaratheodorySolutionOn f u t₀ r x₀ y :=
    fun r hr hsub ↦ hunclamp r hr hsub (hu_ae r hr)
  have hy_bound_half : ∀ t ∈ Icc t₀ T, ‖y t‖ ≤ R + 1 / 2 := by
    by_contra! hbad; obtain ⟨t₁, ht₁, ht₁_gt⟩ := hbad
    have hB_comp : IsCompact (Icc t₀ t₁ ∩ {s | ‖y s‖ = R + 1 / 2}) :=
      isCompact_Icc.inter_right (isClosed_eq hy_norm_cont continuous_const)
    have h0_norm : ‖y t₀‖ ≤ R := by rw [hy_t0]; exact hx₀
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := intermediate_value_Icc ht₁.1 hy_norm_cont.continuousOn
      ⟨by linarith, ht₁_gt.le⟩
    obtain ⟨tStar, htStarB, htStarMin⟩ := hB_comp.exists_isMinOn ⟨s₀, hs₀, hs₀_eq⟩
      continuous_id.continuousOn
    have htStar_sub (s : ℝ) (hs : s ∈ Icc t₀ tStar) : ‖y s‖ ≤ R + 1 / 2 := by
      by_contra! hs_gt
      obtain ⟨s', hs', hs'_eq⟩ := intermediate_value_Icc hs.1 hy_norm_cont.continuousOn
        ⟨by linarith, hs_gt.le⟩
      have hs'_ge : tStar ≤ s' := htStarMin ⟨⟨hs'.1, hs'.2.trans (hs.2.trans htStarB.1.2)⟩, hs'_eq⟩
      have hs_lt : s < tStar := lt_of_le_of_ne hs.2 fun h_eq ↦ by
        rw [h_eq, htStarB.2] at hs_gt; linarith
      linarith [hs'.2]
    have hsol_star := hy_sol_sub tStar ⟨htStarB.1.1, htStarB.1.2.trans ht₁.2⟩
      fun s hs ↦ (htStar_sub s hs).trans (by change _ ≤ R + 1; linarith)
    have hap := hapriori tStar ⟨htStarB.1.1, htStarB.1.2.trans ht₁.2⟩ y hsol_star
      (fun s hs ↦ (htStar_sub s hs).trans (by change _ ≤ R + 1; linarith))
      tStar ⟨htStarB.1.1, le_rfl⟩
    rw [htStarB.2] at hap; linarith
  have hy_sol := hy_sol_sub T ⟨ht₀, le_rfl⟩
    fun s hs ↦ (hy_bound_half s hs).trans (by change _ ≤ R + 1; linarith)
  have hy_ap := hapriori T ⟨ht₀, le_rfl⟩ y hy_sol
    fun s hs ↦ (hy_bound_half s hs).trans (by change _ ≤ R + 1; linarith)
  have hflow_eq : EqOn (fun t ↦ controlFlow f t₀ t u x₀) y (Icc t₀ T) :=
    fun t ht ↦ controlFlow_eq_of_isCaratheodorySolutionOn ht hu hLip hy_sol
  refine ⟨hy_sol.congr_eqOn hflow_eq, fun t ht ↦ ?_⟩
  have heq_t : controlFlow f t₀ t u x₀ = y t := hflow_eq ht
  rw [Metric.mem_closedBall, dist_zero_right, heq_t]; exact hy_ap t ht

/-- Under a constant control `u ≡ u₀` (zero-order hold) and `0 ≤ τ`, `elapsedFlow` coincides with
the autonomous Lipschitz flow `TauCeti.flowOfLipschitz (fun x ↦ f x u₀) hf τ x₀`. -/
theorem elapsedFlow_const_eq_flowOfLipschitz
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin m)} {K : ℝ≥0} {τ : ℝ} (hτ : 0 ≤ τ)
    (hLip : ∀ R ≥ 0, ∃ L : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith L (fun x ↦ f x v) (Metric.closedBall 0 R))
    (hf : LipschitzWith K (fun x ↦ f x u₀)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    elapsedFlow f τ (fun _ ↦ u₀) x₀ = TauCeti.flowOfLipschitz (fun x ↦ f x u₀) hf τ x₀ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ TauCeti.flowOfLipschitz (fun x ↦ f x u₀) hf s x₀
  have hγ_cont : Continuous γ :=
    (TauCeti.flowOfLipschitz (fun x ↦ f x u₀) hf).continuous continuous_id continuous_const
  exact controlFlow_eq_of_isCaratheodorySolutionOn ⟨hτ, le_rfl⟩ (memLp_top_const u₀) hLip
    (isCaratheodorySolutionOn_of_hasDerivWithinAt hγ_cont.continuousOn
      (fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hf x₀ s).hasDerivWithinAt)
      (hf.continuous.comp hγ_cont).continuousOn.integrableOn_Icc
      ((TauCeti.flowOfLipschitz (fun x ↦ f x u₀) hf).map_zero_apply x₀))

end CaratheodoryControl

section DaeFormulation
variable {n m : ℕ}

section DaeDefs
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (x dx : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))

/-- Implicit differential-algebraic equation (DAE) residual `F(x, dx, u) = dx - f(x, u)`. -/
@[expose] def daeResidual : EuclideanSpace ℝ (Fin n) := dx - f x u

theorem daeResidual_def : daeResidual f x dx u = dx - f x u := rfl

@[simp, grind =] theorem daeResidual_apply (i : Fin n) :
    (daeResidual f x dx u).ofLp i = dx.ofLp i - (f x u).ofLp i := rfl

/-- Vanishing of `daeResidual f x dx u` is equivalent to `dx = f x u`. -/
@[simp, grind =] theorem daeResidual_eq_zero_iff : daeResidual f x dx u = 0 ↔ dx = f x u :=
  sub_eq_zero

end DaeDefs

/-- If `x` has derivative `dx` at `t`, then `HasDerivAt x (f (x t) u) t` iff
`daeResidual f (x t) dx u = 0`. -/
theorem hasDerivAt_iff_daeResidual_eq_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {dx : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} {t : ℝ} (hdx : HasDerivAt x dx t) :
    HasDerivAt x (f (x t) u) t ↔ daeResidual f (x t) dx u = 0 :=
  ⟨fun h ↦ sub_eq_zero.mpr (hdx.unique h), fun h ↦ (sub_eq_zero.mp h) ▸ hdx⟩

end DaeFormulation

end Papers.arxiv_2109_10793
