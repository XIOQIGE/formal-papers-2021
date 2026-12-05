module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulla Azamov, Gafurjan Ibragimov,
   Khudoyor Mamayusupov, Marks Ruziboev, "On the stability and null-controllability of an
   infinite system of linear differential equations", arXiv:2111.13045,
   https://arxiv.org/abs/2111.13045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.SemilinearControl.MildSolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

import PaperLib.Analysis.SequenceSpace.UnilateralShift.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Infinite Shift System, Operator Exponential, and Mild Solutions in `ℓ²`

Foundational objects for the linear infinite system $\dot{y}_n = \lambda y_n + y_{n+1}$
($n \in \mathbb{N}$, $\lambda \in \mathbb{R}$) in $\ell^2(\mathbb{N}, \mathbb{R})$ and
$\ell^\infty(\mathbb{N}, \mathbb{R})$ (`arXiv:2111.13045v1`, Section 1–2):

* `SeqL2` and `SeqLInfty`: the sequence spaces $\ell^2(\mathbb{N}, \mathbb{R})$ and
  $\ell^\infty(\mathbb{N}, \mathbb{R})$.
* `leftShiftLp`, `leftShiftL2`, `leftShiftLInfty`: the unilateral backward shift $E$ with
  $\|E\| \le 1$, coordinate iterates $E^k$, adjoint $E^*$, and $E E^* = I$ on $\ell^2$.
* `systemOpLp`, `systemOp`, `systemOpLInfty`: the bounded generator $A = \lambda I + E$ with
  $\|A\| \le 1 + |\lambda|$.
* `expOp`: the operator exponential group $e^{tB}$, norm estimates, splitting
  $e^{tA} = e^{\lambda t} e^{tE}$, adjoint $(e^{tB})^* = e^{tB^*}$, and differentiability of the
  homogeneous flow $\dot{\mathbf{y}} = A\mathbf{y}$.
* `mildSolution`, `mildSolution_eq_linearMildSolution`, `mildSolution_coord`, and
  `continuousOn_mildSolution`: the Duhamel mild solution for non-homogeneous forcing
  $\mathbf{f} \in L^2([0, T], \ell^2)$ and its continuity on $[0, T]$.

## Main declarations

* `Papers.arxiv_2111_13045.SeqL2`, `Papers.arxiv_2111_13045.SeqLInfty`
* `Papers.arxiv_2111_13045.leftShiftLp`, `Papers.arxiv_2111_13045.leftShiftL2`,
  `Papers.arxiv_2111_13045.leftShiftLInfty`, `Papers.arxiv_2111_13045.leftShiftL2_comp_adjoint`
* `Papers.arxiv_2111_13045.systemOpLp`, `Papers.arxiv_2111_13045.systemOp`,
  `Papers.arxiv_2111_13045.systemOpLInfty`
* `Papers.arxiv_2111_13045.expOp`, `Papers.arxiv_2111_13045.expOp_systemOpLp`,
  `Papers.arxiv_2111_13045.adjoint_expOp`, `Papers.arxiv_2111_13045.hasDerivAt_expOp_apply`,
  `Papers.arxiv_2111_13045.hasDerivAt_expOp_systemOp_coord`
* `Papers.arxiv_2111_13045.mildSolution`,
  `Papers.arxiv_2111_13045.mildSolution_eq_linearMildSolution`,
  `Papers.arxiv_2111_13045.mildSolution_coord`,
  `Papers.arxiv_2111_13045.continuousOn_mildSolution`

## Source correspondence

* `main.tex` (`arXiv:2111.13045v1`), Sections 1–2:
  - ``, `` — `systemOp`, `expOp`, `hasDerivAt_expOp_apply`,
    `hasDerivAt_expOp_systemOp_coord`, `norm_systemOp_le`
  - `` — `mildSolution`, `mildSolution_coord`,
    `mildSolution_eq_linearMildSolution`
  - `` — `continuousOn_mildSolution`
  - `` ($E^*$ and $E E^* = I$) — `adjoint_leftShiftL2_apply_zero`,
    `adjoint_leftShiftL2_apply_succ`, `leftShiftL2_comp_adjoint`

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set PaperLib
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2111_13045

/-! ### Section 1: Sequence Spaces `ℓ²` and `ℓ∞` -/

/-- The real Hilbert sequence space `ℓ²(ℕ, ℝ)`. -/
abbrev SeqL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The real Banach sequence space `ℓ∞(ℕ, ℝ)`. -/
abbrev SeqLInfty : Type := lp (fun _ : ℕ ↦ ℝ) ⊤

/-! ### Section 2: Unilateral Backward Shift `E` and its Adjoint `E*` -/

/-- The unilateral backward shift `(E x) n = x (n + 1)` on `ℓ^p(ℕ, ℝ)` for `1 ≤ p ≤ ∞`. -/
def leftShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p :=
  SequenceSpace.lpUniBackwardShiftCLM p (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- The unilateral backward shift `E : ℓ² →L[ℝ] ℓ²`. -/
abbrev leftShiftL2 : SeqL2 →L[ℝ] SeqL2 := leftShiftLp 2

/-- The unilateral backward shift `E : ℓ∞ →L[ℝ] ℓ∞`. -/
abbrev leftShiftLInfty : SeqLInfty →L[ℝ] SeqLInfty := leftShiftLp ⊤

/-- Pointwise evaluation of `leftShiftLp`: `(leftShiftLp p x) n = x (n + 1)`. -/
@[simp, grind =]
theorem leftShiftLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    leftShiftLp p x n = x (n + 1) :=
  (SequenceSpace.lpUniBackwardShiftCLM_apply p (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ x n).trans (one_mul _)

/-- Iterates of `leftShiftLp`: `((leftShiftLp p ^ k) x) n = x (n + k)`. -/
theorem leftShiftLp_pow_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)
    (x : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    ((leftShiftLp p ^ k) x) n = x (n + k) := by
  have h := SequenceSpace.lpUniBackwardShiftCLM_pow_apply (𝕜 := ℝ) p (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ k x n
  simp only [SequenceSpace.blockProd_def, Finset.prod_const_one] at h
  change ((leftShiftLp p ^ k) x) n = (1 : ℝ) * x (n + k) at h
  exact h.trans (one_mul _)

/-- Operator norm bound `‖leftShiftLp p‖ ≤ 1`. -/
theorem norm_leftShiftLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖leftShiftLp p‖ ≤ 1 :=
  SequenceSpace.norm_lpUniBackwardShiftCLM_le_of_le p (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)

private lemma lp_single_two_inner (i : ℕ) (x : SeqL2) :
    @inner ℝ SeqL2 _ (lp.single 2 i (1 : ℝ)) x = x i := by
  rw [lp.inner_single_left, RCLike.inner_apply]; simp

/-- The adjoint of `leftShiftL2` maps every sequence to `0` in coordinate `0`. -/
theorem adjoint_leftShiftL2_apply_zero (x : SeqL2) :
    (ContinuousLinearMap.adjoint leftShiftL2 x) 0 = 0 := by
  rw [← lp_single_two_inner 0, ContinuousLinearMap.adjoint_inner_right]
  have hzero : leftShiftL2 (lp.single 2 0 (1 : ℝ)) = 0 := lp.ext <| funext fun n ↦ by
    rw [leftShiftLp_apply, lp.single_apply, Pi.single_apply]
    simp
  rw [hzero, inner_zero_left]

/-- The adjoint of `leftShiftL2` shifts coordinates forward: `(E* x) (n + 1) = x n`. -/
theorem adjoint_leftShiftL2_apply_succ (x : SeqL2) (n : ℕ) :
    (ContinuousLinearMap.adjoint leftShiftL2 x) (n + 1) = x n := by
  rw [← lp_single_two_inner (n + 1), ContinuousLinearMap.adjoint_inner_right]
  have hshift : leftShiftL2 (lp.single 2 (n + 1) (1 : ℝ)) = lp.single 2 n (1 : ℝ) :=
    lp.ext <| funext fun m ↦ by
      rw [leftShiftLp_apply, lp.single_apply, Pi.single_apply, lp.single_apply, Pi.single_apply]
      by_cases hm : m = n
      · subst hm; simp
      · simp [hm]
  rw [hshift, lp_single_two_inner]

/-- Right-invertibility of the backward shift on `ℓ²`: `E ∘ E* = I`. -/
theorem leftShiftL2_comp_adjoint :
    leftShiftL2.comp (ContinuousLinearMap.adjoint leftShiftL2) =
      ContinuousLinearMap.id ℝ SeqL2 :=
  ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
    rw [ContinuousLinearMap.comp_apply, leftShiftLp_apply, adjoint_leftShiftL2_apply_succ,
      ContinuousLinearMap.id_apply]

/-! ### Section 3: System Operator `A = λI + E` -/

/-- The bounded linear system operator `A = λI + E` on `ℓ^p(ℕ, ℝ)`. -/
@[expose] def systemOpLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) :
    lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p :=
  lam • ContinuousLinearMap.id ℝ _ + leftShiftLp p

/-- The system operator `A = λI + E` on `ℓ²(ℕ, ℝ)`. -/
abbrev systemOp (lam : ℝ) : SeqL2 →L[ℝ] SeqL2 := systemOpLp 2 lam

/-- The system operator `A = λI + E` on `ℓ∞(ℕ, ℝ)`. -/
abbrev systemOpLInfty (lam : ℝ) : SeqLInfty →L[ℝ] SeqLInfty := systemOpLp ⊤ lam

/-- Unfolding of `systemOpLp`. -/
theorem systemOpLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) :
    systemOpLp p lam = lam • ContinuousLinearMap.id ℝ _ + leftShiftLp p := rfl

/-- Coordinate formula for `systemOpLp`: `(systemOpLp p lam x) n = lam * x n + x (n + 1)`. -/
@[simp, grind =]
theorem systemOpLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    systemOpLp p lam x n = lam * x n + x (n + 1) := by
  rw [systemOpLp, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_add,
    Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, leftShiftLp_apply]

/-- Operator norm bound `‖systemOpLp p lam‖ ≤ 1 + |lam|`. -/
theorem norm_systemOpLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) :
    ‖systemOpLp p lam‖ ≤ 1 + |lam| := by
  rw [systemOpLp]
  calc ‖lam • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) p) + leftShiftLp p‖
      ≤ ‖lam • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) p)‖ + ‖leftShiftLp p‖ :=
        norm_add_le _ _
    _ ≤ |lam| * ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) p)‖ + 1 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add_right (norm_leftShiftLp_le p) _ |>.trans' le_rfl
    _ ≤ |lam| * 1 + 1 := by
        gcongr
        exact ContinuousLinearMap.norm_id_le
    _ = 1 + |lam| := by ring

/-- Operator norm bound `‖systemOp lam‖ ≤ 1 + |lam|` on `ℓ²`. -/
theorem norm_systemOp_le (lam : ℝ) : ‖systemOp lam‖ ≤ 1 + |lam| :=
  norm_systemOpLp_le 2 lam

/-! ### Section 4: Operator Exponential Group `e^{tB}` and Homogeneous Flow -/

/-- The operator exponential `exp (t • B)` of a bounded real linear operator `B : X →L[ℝ] X` on a
real normed space `X`. -/
@[expose] def expOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  NormedSpace.exp (t • B)

/-- Unfolding of `expOp`. -/
theorem expOp_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] X) (t : ℝ) : expOp B t = NormedSpace.exp (t • B) := rfl

/-- At `t = 0`, `expOp B 0 = id`. -/
@[simp, grind =]
theorem expOp_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] X) : expOp B 0 = ContinuousLinearMap.id ℝ X := by
  rw [expOp, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def]

/-- Group composition law `expOp B (s + t) = (expOp B s).comp (expOp B t)`. -/
theorem expOp_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X) (s t : ℝ) :
    expOp B (s + t) = (expOp B s).comp (expOp B t) := by
  rw [expOp, expOp, expOp, ContinuousLinearMap.exp_add_smul]

/-- Pointwise group composition law `expOp B (s + t) x = expOp B s (expOp B t x)`. -/
theorem expOp_add_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X) (s t : ℝ) (x : X) :
    expOp B (s + t) x = expOp B s (expOp B t x) := by
  rw [expOp_add, ContinuousLinearMap.comp_apply]

/-- Right inverse property `expOp B t ∘ expOp B (-t) = id`. -/
theorem expOp_comp_neg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X) (t : ℝ) :
    (expOp B t).comp (expOp B (-t)) = ContinuousLinearMap.id ℝ X := by
  rw [← expOp_add, add_neg_cancel, expOp_zero]

/-- Left inverse property `expOp B (-t) ∘ expOp B t = id`. -/
theorem expOp_neg_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X) (t : ℝ) :
    (expOp B (-t)).comp (expOp B t) = ContinuousLinearMap.id ℝ X := by
  rw [← expOp_add, neg_add_cancel, expOp_zero]

/-- Pointwise right-inverse identity `expOp B t (expOp B (-t) x) = x`. -/
@[simp, grind =]
theorem expOp_apply_neg_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X) (t : ℝ) (x : X) :
    expOp B t (expOp B (-t) x) = x := by
  rw [← ContinuousLinearMap.comp_apply, expOp_comp_neg, ContinuousLinearMap.id_apply]

/-- Pointwise left-inverse identity `expOp B (-t) (expOp B t x) = x`. -/
@[simp, grind =]
theorem expOp_neg_apply_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X) (t : ℝ) (x : X) :
    expOp B (-t) (expOp B t x) = x := by
  rw [← ContinuousLinearMap.comp_apply, expOp_neg_comp, ContinuousLinearMap.id_apply]

/-- General exponential norm bound `‖expOp B t‖ ≤ exp (|t| * ‖B‖)`. -/
theorem norm_expOp_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] X) (t : ℝ) : ‖expOp B t‖ ≤ Real.exp (|t| * ‖B‖) := by
  rw [expOp]
  simpa only [Real.norm_eq_abs, mul_comm] using
    TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le B t

/-- Factoring the scalar diagonal shift:
`expOp (systemOpLp p lam) t = Real.exp (lam * t) • expOp (leftShiftLp p) t`. -/
theorem expOp_systemOpLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam t : ℝ) :
    expOp (systemOpLp p lam) t = Real.exp (lam * t) • expOp (leftShiftLp p) t := by
  let +nondep : NormedAlgebra ℚ (lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p) :=
    .restrictScalars ℚ ℝ _
  rw [expOp, expOp, systemOpLp, smul_add, smul_smul, ← ContinuousLinearMap.one_def]
  have hcomm : Commute ((t * lam) • (1 : lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p))
      (t • leftShiftLp p) :=
    ((Commute.one_left _).smul_left _).smul_right _
  rw [NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one, smul_mul_assoc,
    one_mul, mul_comm t lam]

/-- Operator norm estimate `‖expOp (systemOpLp p lam) t‖ ≤ exp (lam * t + |t|)` for all `t : ℝ`. -/
theorem norm_expOp_systemOpLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam t : ℝ) :
    ‖expOp (systemOpLp p lam) t‖ ≤ Real.exp (lam * t + |t|) := by
  rw [expOp_systemOpLp, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  exact (norm_expOp_le (leftShiftLp p) t).trans
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right (abs_nonneg t) (norm_leftShiftLp_le p)))

/-- Operator norm estimate `‖expOp (systemOpLp p lam) t‖ ≤ exp ((1 + lam) * t)` for `t ≥ 0`. -/
theorem norm_expOp_systemOpLp_le_of_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖expOp (systemOpLp p lam) t‖ ≤ Real.exp ((1 + lam) * t) := by
  simpa only [abs_of_nonneg ht, show lam * t + t = (1 + lam) * t by ring] using
    norm_expOp_systemOpLp_le p lam t

/-- The adjoint commutes with the operator exponential on a real Hilbert space:
`(expOp B t)† = expOp (B†) t`. -/
theorem adjoint_expOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] H) (t : ℝ) :
    ContinuousLinearMap.adjoint (expOp B t) = expOp (ContinuousLinearMap.adjoint B) t := by
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ _
  have hpow (n : ℕ) : ContinuousLinearMap.adjoint ((t • B) ^ n) =
      (t • ContinuousLinearMap.adjoint B) ^ n := by
    induction n with
    | zero => simp [ContinuousLinearMap.adjoint_one]
    | succ n ih =>
      rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
        ih, map_smul, ← ContinuousLinearMap.mul_def, ← pow_succ]
  rw [expOp, expOp, NormedSpace.exp_eq_tsum ℝ]
  have hsum : Summable fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (t • B) ^ n := by
    rw [← NormedSpace.expSeries_apply_eq']
    exact NormedSpace.expSeries_summable_of_mem_ball (t • B)
      ((NormedSpace.expSeries_radius_eq_top ℝ (H →L[ℝ] H)).symm ▸ edist_lt_top _ _)
  have hadj : ContinuousLinearMap.adjoint (∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) • (t • B) ^ n) =
      ∑' n : ℕ, ContinuousLinearMap.adjoint (((Nat.factorial n : ℝ)⁻¹) • (t • B) ^ n) :=
    (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap).map_tsum hsum
  rw [hadj]
  refine tsum_congr fun n ↦ ?_
  rw [map_smul, hpow n]

/-- Time derivative of the homogeneous flow `s ↦ expOp B s y₀` in a Banach space `X`. -/
theorem hasDerivAt_expOp_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (B : X →L[ℝ] X) (y₀ : X) (t : ℝ) :
    HasDerivAt (fun s ↦ expOp B s y₀) (B (expOp B t y₀)) t := by
  have h := (hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t y₀)
  simpa only [expOp, _root_.mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.map_zero, add_zero] using h

/-- Coordinatewise ODE satisfied by `s ↦ expOp (systemOp lam) s y₀`:
`(d/ds) (e^{sA} y₀)_n = λ (e^{tA} y₀)_n + (e^{tA} y₀)_{n+1}` at `s = t`. -/
theorem hasDerivAt_expOp_systemOp_coord (lam : ℝ) (y₀ : SeqL2) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s ↦ expOp (systemOp lam) s y₀ n)
      (lam * expOp (systemOp lam) t y₀ n + expOp (systemOp lam) t y₀ (n + 1)) t := by
  have h := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_expOp_apply (systemOp lam) y₀ t)
  simpa only [Function.comp_def, lp.evalCLM_apply, systemOpLp_apply] using h

/-! ### Section 5: Non-Homogeneous Mild Solution and Continuity (Proposition `prop:exst`) -/

/-- The Duhamel mild solution formula
`y(t) = expOp (systemOp lam) t y₀ +`
`expOp (systemOp lam) t (∫ s in 0..t, expOp (systemOp lam) (-s) (f s))`
for the non-homogeneous system `y'(t) = A y(t) + f(t)` with initial state `y₀ ∈ ℓ²`. -/
@[expose] def mildSolution (lam : ℝ) (y₀ : SeqL2) (f : ℝ → SeqL2) (t : ℝ) : SeqL2 :=
  expOp (systemOp lam) t y₀ +
    expOp (systemOp lam) t (∫ s in (0 : ℝ)..t, expOp (systemOp lam) (-s) (f s))

/-- Unfolding of `mildSolution`. -/
theorem mildSolution_def (lam : ℝ) (y₀ : SeqL2) (f : ℝ → SeqL2) (t : ℝ) :
    mildSolution lam y₀ f t = expOp (systemOp lam) t y₀ +
      expOp (systemOp lam) t (∫ s in (0 : ℝ)..t, expOp (systemOp lam) (-s) (f s)) := rfl

/-- At `t = 0`, `mildSolution lam y₀ f 0 = y₀`. -/
@[simp, grind =]
theorem mildSolution_zero (lam : ℝ) (y₀ : SeqL2) (f : ℝ → SeqL2) :
    mildSolution lam y₀ f 0 = y₀ := by
  simp [mildSolution]

private lemma intervalIntegrable_expOp_neg {B : SeqL2 →L[ℝ] SeqL2} {f : ℝ → SeqL2} {t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    IntervalIntegrable (fun s ↦ expOp B (-s) (f s)) volume 0 t := by
  have hcont : Continuous fun s : ℝ ↦ expOp B (-s) :=
    (differentiable_exp_smul_const ℝ B).continuous.comp continuous_neg
  have hmeas : AEStronglyMeasurable (fun s ↦ expOp B (-s) (f s)) (volume.restrict (uIoc 0 t)) :=
    (hf.aestronglyMeasurable_restrict_uIoc).apply_of_forall_of_continuousAt
      (g := fun s z ↦ expOp B (-s) z)
      (fun z ↦ (hcont.clm_apply continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ (expOp B (-s)).continuous.continuousAt)
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont.continuousOn
  have hbdd : ∀ s ∈ uIoc 0 t, ‖expOp B (-s) (f s)‖ ≤ C * ‖f s‖ := fun s hs ↦
    ((expOp B (-s)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC s (Set.uIoc_subset_uIcc hs)) (norm_nonneg _))
  exact IntervalIntegrable.mono_fun' (hf.norm.const_mul C) hmeas
    (ae_restrict_of_forall_mem measurableSet_uIoc hbdd)

/-- Agreement of `mildSolution` with `SemilinearControl.linearMildSolution` for the
bounded-generator semigroup `StronglyContinuousSemigroup.ofBounded (systemOp lam)` whenever `0 ≤ t`
and `f` is interval-integrable on `[0, t]`. -/
theorem mildSolution_eq_linearMildSolution (lam : ℝ) (y₀ : SeqL2) {f : ℝ → SeqL2} {t : ℝ}
    (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t) :
    mildSolution lam y₀ f t =
      SemilinearControl.linearMildSolution
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (systemOp lam))
        (ContinuousLinearMap.id ℝ SeqL2) y₀ f t := by
  have hint := intervalIntegrable_expOp_neg (B := systemOp lam) hf
  rw [mildSolution, SemilinearControl.linearMildSolution_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ ht,
    ← expOp, ← (expOp (systemOp lam) t).intervalIntegral_comp_comm hint]
  congr 1
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [ContinuousLinearMap.id_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _
      (sub_nonneg.mpr hs.2),
    ← expOp, ← ContinuousLinearMap.comp_apply, ← expOp_add, sub_eq_add_neg]

/-- Componentwise integration formula for `mildSolution` via `lp.evalCLM`. -/
theorem mildSolution_coord (lam : ℝ) (y₀ : SeqL2) {f : ℝ → SeqL2} {t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) (n : ℕ) :
    mildSolution lam y₀ f t n = expOp (systemOp lam) t y₀ n +
      ∫ s in (0 : ℝ)..t, expOp (systemOp lam) (t - s) (f s) n := by
  have hint := intervalIntegrable_expOp_neg (B := systemOp lam) hf
  have hcomp : expOp (systemOp lam) t (∫ s in (0 : ℝ)..t, expOp (systemOp lam) (-s) (f s)) =
      ∫ s in (0 : ℝ)..t, expOp (systemOp lam) (t - s) (f s) := by
    rw [← (expOp (systemOp lam) t).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← ContinuousLinearMap.comp_apply, ← expOp_add, sub_eq_add_neg]
  have hint2 : IntervalIntegrable (fun s ↦ expOp (systemOp lam) (t - s) (f s)) volume 0 t := by
    have hfun : (fun s ↦ expOp (systemOp lam) (t - s) (f s)) =
        fun s ↦ expOp (systemOp lam) t (expOp (systemOp lam) (-s) (f s)) := by
      ext s; rw [← ContinuousLinearMap.comp_apply, ← expOp_add, sub_eq_add_neg]
    rw [hfun]
    have hint1 : IntegrableOn (fun s ↦ expOp (systemOp lam) t (expOp (systemOp lam) (-s) (f s)))
        (Ioc 0 t) volume := (expOp (systemOp lam) t).integrable_comp hint.1
    have hint2' : IntegrableOn (fun s ↦ expOp (systemOp lam) t (expOp (systemOp lam) (-s) (f s)))
        (Ioc t 0) volume := (expOp (systemOp lam) t).integrable_comp hint.2
    exact ⟨hint1, hint2'⟩
  have heval := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).intervalIntegral_comp_comm hint2
  have hcoord : mildSolution lam y₀ f t n =
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n) (expOp (systemOp lam) t y₀ +
        ∫ s in (0 : ℝ)..t, expOp (systemOp lam) (t - s) (f s)) := by
    rw [mildSolution, hcomp, lp.evalCLM_apply]
  rw [hcoord, map_add, ← heval]
  simp only [lp.evalCLM_apply]

/-- Continuity of the mild solution `t ↦ mildSolution lam y₀ f t` on `[0, T]` for every
`f ∈ L²([0, T], ℓ²)`. -/
theorem continuousOn_mildSolution (lam T : ℝ) (y₀ : SeqL2) {f : ℝ → SeqL2}
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    ContinuousOn (mildSolution lam y₀ f) (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · have hf_ioc : MemLp f 2 (volume.restrict (Ioc 0 T)) := by
      rwa [MeasureTheory.restrict_Ioc_eq_restrict_Icc]
    have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
    have hf_int : IntegrableOn f (Ioc 0 T) volume := hf_ioc.integrable one_le_two
    have hcont := SemilinearControl.continuousOn_linearMildSolution
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (systemOp lam))
      (ContinuousLinearMap.id ℝ SeqL2) y₀ hf_ioc
    refine hcont.congr fun t ht ↦ ?_
    have hf_t : IntervalIntegrable f volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hf_int.mono_set (Ioc_subset_Ioc_right ht.2))
    exact mildSolution_eq_linearMildSolution lam y₀ ht.1 hf_t
  · rw [Icc_eq_empty (not_le.mp hT).not_ge]
    exact continuousOn_empty _

end Papers.arxiv_2111_13045

end
