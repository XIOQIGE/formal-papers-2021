module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Numerical solution
   of the heat conduction problem with memory", arXiv:2111.14090 (v1),
   https://arxiv.org/abs/2111.14090. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.SemiHilbert
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Local Evolution System and A Priori Energy Stability for Heat Conduction with Memory

Formalization under standard Lean axioms of the sum-of-exponentials memory kernels and the entire
continuous-time theory of Section 3 of Petr N. Vabishchevich, *"Numerical solution of the heat
conduction problem with memory"* (`arXiv:2111.14090v1`), over an arbitrary real inner product /
Hilbert space `H`.

## Main declarations

* `Papers.arxiv_2111_14090.OperatorHilbertSpace`,
  `Papers.arxiv_2111_14090.isPositive_of_isStrictlyPositive`,
  `Papers.arxiv_2111_14090.isStrictlyPositive_iff_pos_inner`: operator-weighted Hilbert space
  `H_D` equipped with inner product `(u, v)_D = (D u, v)` and norm `‖u‖_D = (D u, u)^{1/2}`, its
  completeness under strict positivity of `D`, and the finite-dimensional equivalence with
  symmetry plus strict positivity on nonzero vectors.
* `Papers.arxiv_2111_14090.expSumKernel`: sum-of-exponentials relaxation kernel
  `∑ i, α i * exp (-μ i * t)` together with evaluation at `0`, positivity, strict decrease,
  continuity, and derivative formulas.
* `Papers.arxiv_2111_14090.expHistoryIntegral`,
  `Papers.arxiv_2111_14090.hasDerivAt_expHistoryIntegral`,
  `Papers.arxiv_2111_14090.eq_expHistoryIntegral_of_hasDerivAt`: exponential-history convolution
  `∫ s in 0..t, exp (-μ (t - s)) • u s` and its first-order linear ODE characterization.
* `Papers.arxiv_2111_14090.IsVolterraCauchySolution`,
  `Papers.arxiv_2111_14090.IsLocalCauchySolution`,
  `Papers.arxiv_2111_14090.isVolterraCauchySolution_expSumKernel_iff`,
  `Papers.arxiv_2111_14090.IsLocalCauchySolution.isVolterraCauchySolution`: nonlocal Volterra
  Cauchy problem, local auxiliary evolution system, and two-way nonlocal-to-local equivalence.
* `Papers.arxiv_2111_14090.memoryEnergyNormSq`, `Papers.arxiv_2111_14090.memoryEnergyNorm`,
  `Papers.arxiv_2111_14090.hasDerivAt_half_memoryEnergyNormSq`,
  `Papers.arxiv_2111_14090.local_cauchy_stability`,
  `Papers.arxiv_2111_14090.norm_solution_le_initial_add_integral`: composite memory energy norm
  `‖y‖_*`, exact differential energy identity, main a priori stability estimate, and component
  bound for `‖u(t)‖` including the memoryless specialization.
* `Papers.arxiv_2111_14090.local_cauchy_solution_unique`,
  `Papers.arxiv_2111_14090.existsUnique_global_local_system`,
  `Papers.arxiv_2111_14090.exists_isLocalCauchySolution`,
  `Papers.arxiv_2111_14090.exists_infiniteDimensional_local_cauchy_witness`: uniqueness of
  solutions on `[0, T]`, global existence and uniqueness on complete Hilbert spaces for continuous
  forcing, and joint infinite-dimensional non-vacuity witness.

## Source correspondence

* Equation `\label{2.16}` (`arxiv.tex` lines 169--173): `expSumKernel`, `expSumKernel_nonneg`,
  `expSumKernel_pos`, `strictAnti_expSumKernel`, `hasDerivAt_expSumKernel`.
* Section 3 `\label{s:3}` (`arxiv.tex` lines 177--180, 190): `OperatorHilbertSpace`,
  `isPositive_of_isStrictlyPositive`, `isStrictlyPositive_iff_pos_inner`.
* Equations `\label{3.1}`--`\label{3.6}` (`arxiv.tex` lines 182--233): `expHistoryIntegral`,
  `hasDerivAt_expHistoryIntegral`, `eq_expHistoryIntegral_of_hasDerivAt`,
  `IsVolterraCauchySolution`, `IsLocalCauchySolution`, `IsLocalCauchySolution.of_hasDerivAt`,
  `isVolterraCauchySolution_expSumKernel_iff`, `IsLocalCauchySolution.isVolterraCauchySolution`,
  `isVolterraCauchySolution_expSumKernel_iff_exists`, `existsUnique_global_local_system`,
  `exists_isLocalCauchySolution`.
* Equation `\label{3.7}`, Theorem 1 `\label{t-1}`, Equation `\label{3.8}`, Equation `\label{3.9}`,
  and post-proof estimate (`arxiv.tex` lines 234--277): `memoryEnergyNormSq`, `memoryEnergyNorm`,
  `hasDerivAt_half_memoryEnergyNormSq`, `local_cauchy_stability`,
  `local_cauchy_stability_of_continuous`, `norm_solution_le_initial_add_integral`,
  `isVolterraCauchySolution_zero_modes_iff`, `norm_solution_le_initial_add_integral_zero_modes`,
  `local_cauchy_solution_unique`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2111_14090

/-! ### 1. Operator-Weighted Hilbert Space `H_D` -/

section OperatorHilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every strictly positive continuous linear operator on a real inner product space is positive. -/
theorem isPositive_of_isStrictlyPositive {D : H →L[ℝ] H} (hD : IsStrictlyPositive D) :
    D.IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp hD.nonneg

/-- On a finite-dimensional real Hilbert space, `D` is strictly positive if and only if `D` is
symmetric and `0 < ⟪D u, u⟫_ℝ` for every nonzero `u`. -/
theorem isStrictlyPositive_iff_pos_inner [FiniteDimensional ℝ H] {D : H →L[ℝ] H} :
    IsStrictlyPositive D ↔ D.IsSymmetric ∧ ∀ u : H, u ≠ 0 → 0 < ⟪D u, u⟫_ℝ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  constructor
  · intro hD
    obtain ⟨_, c, hc, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hD
    have hpos := isPositive_of_isStrictlyPositive hD
    refine ⟨hpos.isSymmetric, fun u hu ↦ ?_⟩
    have hcu : 0 < c * ‖u‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.mpr hu) 2)
    have hle : c * ‖u‖ ^ 2 ≤ ⟪u, D u⟫_ℝ := by simpa using hcoer u
    exact hpos.inner_left_eq_inner_right u u ▸ hcu.trans_le hle
  · rintro ⟨hsymm, hpos⟩
    have hDpos : D.IsPositive := (ContinuousLinearMap.isPositive_iff D).mpr ⟨hsymm, fun u ↦ by
      rcases eq_or_ne u 0 with rfl | hu; · simp
      · exact (hpos u hu).le⟩
    have hinj : Function.Injective D := (injective_iff_map_eq_zero D).mpr fun u hu ↦ by
      by_contra hne
      exact lt_irrefl 0 (by simpa [hu] using hpos u hne)
    have hbij : Function.Bijective D :=
      ⟨hinj, (LinearMap.injective_iff_surjective (f := (D : H →ₗ[ℝ] H))).mp hinj⟩
    exact IsStrictlyPositive.iff_of_unital.mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr hDpos,
        ContinuousLinearMap.isUnit_iff_bijective.mpr hbij⟩

/-- Type wrapper representing the operator-weighted space `H_D` associated with `D : H →L[ℝ] H`. -/
structure OperatorHilbertSpace (D : H →L[ℝ] H) where
  /-- Wrap a vector of `H` into `OperatorHilbertSpace D`. -/
  ofVec ::
  /-- Underlying vector in `H`. -/
  toVec : H

namespace OperatorHilbertSpace

@[ext]
theorem ext {D : H →L[ℝ] H} {x y : OperatorHilbertSpace D} (h : x.toVec = y.toVec) : x = y := by
  cases x; cases y; congr

@[simp] theorem toVec_ofVec (D : H →L[ℝ] H) (x : H) : (ofVec (D := D) x).toVec = x := rfl
@[simp] theorem ofVec_toVec {D : H →L[ℝ] H} (x : OperatorHilbertSpace D) :
    ofVec x.toVec = x := rfl

instance instAddCommGroup (D : H →L[ℝ] H) : AddCommGroup (OperatorHilbertSpace D) where
  zero := ofVec 0
  add x y := ofVec (x.toVec + y.toVec)
  neg x := ofVec (-x.toVec)
  sub x y := ofVec (x.toVec - y.toVec)
  nsmul n x := ofVec (n • x.toVec)
  zsmul n x := ofVec (n • x.toVec)
  add_assoc x y z := ext <| add_assoc x.toVec y.toVec z.toVec
  zero_add x := ext <| zero_add x.toVec
  add_zero x := ext <| add_zero x.toVec
  nsmul_zero x := ext <| zero_smul ℕ x.toVec
  nsmul_succ n x := ext <| succ_nsmul x.toVec n
  sub_eq_add_neg x y := ext <| sub_eq_add_neg x.toVec y.toVec
  zsmul_zero' x := ext <| zero_smul ℤ x.toVec
  zsmul_succ' n x := ext <| SubNegMonoid.zsmul_succ' n x.toVec
  zsmul_neg' n x := ext <| SubNegMonoid.zsmul_neg' n x.toVec
  neg_add_cancel x := ext <| neg_add_cancel x.toVec
  add_comm x y := ext <| add_comm x.toVec y.toVec

@[simp, grind =] theorem toVec_zero (D : H →L[ℝ] H) : (0 : OperatorHilbertSpace D).toVec = 0 := rfl
@[simp, grind =] theorem ofVec_zero (D : H →L[ℝ] H) : ofVec (D := D) 0 = 0 := rfl
@[simp, grind =] theorem toVec_add {D : H →L[ℝ] H} (x y : OperatorHilbertSpace D) :
    (x + y).toVec = x.toVec + y.toVec := rfl
@[simp, grind =] theorem ofVec_add (D : H →L[ℝ] H) (x y : H) :
    ofVec (D := D) (x + y) = ofVec x + ofVec y := rfl
@[simp, grind =] theorem toVec_neg {D : H →L[ℝ] H} (x : OperatorHilbertSpace D) :
    (-x).toVec = -x.toVec := rfl
@[simp, grind =] theorem ofVec_neg (D : H →L[ℝ] H) (x : H) :
    ofVec (D := D) (-x) = -ofVec x := rfl
@[simp, grind =] theorem toVec_sub {D : H →L[ℝ] H} (x y : OperatorHilbertSpace D) :
    (x - y).toVec = x.toVec - y.toVec := rfl
@[simp, grind =] theorem ofVec_sub (D : H →L[ℝ] H) (x y : H) :
    ofVec (D := D) (x - y) = ofVec x - ofVec y := rfl

instance instModule (D : H →L[ℝ] H) : Module ℝ (OperatorHilbertSpace D) where
  smul r x := ofVec (r • x.toVec)
  one_smul x := ext <| one_smul ℝ x.toVec
  mul_smul r s x := ext <| mul_smul r s x.toVec
  smul_zero r := ext <| smul_zero r
  smul_add r x y := ext <| smul_add r x.toVec y.toVec
  add_smul r s x := ext <| add_smul r s x.toVec
  zero_smul x := ext <| zero_smul ℝ x.toVec

@[simp, grind =] theorem toVec_smul {D : H →L[ℝ] H} (r : ℝ) (x : OperatorHilbertSpace D) :
    (r • x).toVec = r • x.toVec := rfl
@[simp, grind =] theorem ofVec_smul (D : H →L[ℝ] H) (r : ℝ) (x : H) :
    ofVec (D := D) (r • x) = r • ofVec x := rfl

/-- Canonical linear equivalence between `OperatorHilbertSpace D` and the underlying space `H`. -/
def linearEquiv (D : H →L[ℝ] H) : OperatorHilbertSpace D ≃ₗ[ℝ] H where
  toFun := toVec
  invFun := ofVec
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem linearEquiv_apply {D : H →L[ℝ] H} (x : OperatorHilbertSpace D) :
    linearEquiv D x = x.toVec := rfl
@[simp, grind =] theorem linearEquiv_symm_apply (D : H →L[ℝ] H) (x : H) :
    (linearEquiv D).symm x = ofVec (D := D) x := rfl

instance instNormedAddCommGroup (D : H →L[ℝ] H) [Fact (IsStrictlyPositive D)] :
    NormedAddCommGroup (OperatorHilbertSpace D) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ D.deformedNorm x.toVec
      map_zero' := D.deformedNorm_zero
      neg' := fun x ↦ D.deformedNorm_neg x.toVec
      add_le' := fun x y ↦
        D.deformedNorm_add_le (Fact.out : IsStrictlyPositive D).nonneg x.toVec y.toVec
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have hD : IsStrictlyPositive D := Fact.out
        have hDx : D x.toVec = 0 := (D.deformedNorm_eq_zero_iff hD.nonneg x.toVec).mp hx
        obtain ⟨u, rfl⟩ := hD.isUnit
        have hinv : (↑u⁻¹ : H →L[ℝ] H) ((u : H →L[ℝ] H) x.toVec) = x.toVec :=
          DFunLike.congr_fun u.inv_mul x.toVec
        rw [hDx, map_zero] at hinv
        exact ext hinv.symm }

@[simp, grind =] theorem norm_def {D : H →L[ℝ] H} [Fact (IsStrictlyPositive D)]
    (x : OperatorHilbertSpace D) : ‖x‖ = D.deformedNorm x.toVec := rfl

/-- The norm on `OperatorHilbertSpace D` equals `√⟪D x.toVec, x.toVec⟫_ℝ`. -/
theorem norm_eq_sqrt_inner {D : H →L[ℝ] H} [Fact (IsStrictlyPositive D)]
    (x : OperatorHilbertSpace D) : ‖x‖ = Real.sqrt ⟪D x.toVec, x.toVec⟫_ℝ := by
  have hpos := isPositive_of_isStrictlyPositive (Fact.out : IsStrictlyPositive D)
  rw [norm_def, D.deformedNorm_def, D.deformedInner_apply, RCLike.re_to_real,
    hpos.inner_left_eq_inner_right]

instance instInnerProductSpace (D : H →L[ℝ] H) [Fact (IsStrictlyPositive D)] :
    InnerProductSpace ℝ (OperatorHilbertSpace D) where
  inner x y := ⟪D x.toVec, y.toVec⟫_ℝ
  norm_smul_le r x := by rw [norm_def, toVec_smul, D.deformedNorm_smul, ← norm_def]
  norm_sq_eq_re_inner x := by
    have hD : IsStrictlyPositive D := Fact.out
    have hpos := isPositive_of_isStrictlyPositive hD
    rw [norm_def, D.sq_deformedNorm hD.nonneg, RCLike.re_to_real, RCLike.re_to_real,
      hpos.inner_left_eq_inner_right]
  conj_inner_symm x y := by
    have hpos := isPositive_of_isStrictlyPositive (Fact.out : IsStrictlyPositive D)
    simp only [RCLike.conj_to_real]
    rw [real_inner_comm, ← hpos.inner_left_eq_inner_right]
  add_left x y z := by
    change ⟪D (x.toVec + y.toVec), z.toVec⟫_ℝ = ⟪D x.toVec, z.toVec⟫_ℝ + ⟪D y.toVec, z.toVec⟫_ℝ
    rw [map_add, inner_add_left]
  smul_left x y r := by
    change ⟪D (r • x.toVec), y.toVec⟫_ℝ = starRingEnd ℝ r * ⟪D x.toVec, y.toVec⟫_ℝ
    rw [map_smul, inner_smul_left]

@[simp, grind =] theorem inner_def {D : H →L[ℝ] H} [Fact (IsStrictlyPositive D)]
    (x y : OperatorHilbertSpace D) : ⟪x, y⟫_ℝ = ⟪D x.toVec, y.toVec⟫_ℝ := rfl

/-- The inner product on `OperatorHilbertSpace D` coincides with `D.deformedInner`. -/
theorem inner_eq_deformedInner {D : H →L[ℝ] H} [Fact (IsStrictlyPositive D)]
    (x y : OperatorHilbertSpace D) : ⟪x, y⟫_ℝ = D.deformedInner x.toVec y.toVec := by
  have hpos := isPositive_of_isStrictlyPositive (Fact.out : IsStrictlyPositive D)
  rw [inner_def, D.deformedInner_apply, hpos.inner_left_eq_inner_right]

/-- When `H` is complete and `D` is strictly positive, `OperatorHilbertSpace D` is topologically
isomorphic to `H` as a normed space. -/
def continuousLinearEquiv [CompleteSpace H] (D : H →L[ℝ] H) [Fact (IsStrictlyPositive D)] :
    OperatorHilbertSpace D ≃L[ℝ] H where
  toLinearEquiv := linearEquiv D
  continuous_toFun := by
    have hD : IsStrictlyPositive D := Fact.out
    obtain ⟨_, c, hc, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hD
    refine AddMonoidHomClass.continuous_of_bound (linearEquiv D) (Real.sqrt c)⁻¹ fun x ↦ ?_
    have hsq : c * ‖x.toVec‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_def, D.sq_deformedNorm hD.nonneg]; exact hcoer x.toVec
    have hle : Real.sqrt c * ‖x.toVec‖ ≤ ‖x‖ := by
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc)).mpr (by simpa [mul_comm] using hle)
  continuous_invFun :=
    AddMonoidHomClass.continuous_of_bound (linearEquiv D).symm (Real.sqrt ‖D‖) fun y ↦
      D.deformedNorm_le y

@[simp, grind =] theorem continuousLinearEquiv_apply [CompleteSpace H] {D : H →L[ℝ] H}
    [Fact (IsStrictlyPositive D)] (x : OperatorHilbertSpace D) :
    continuousLinearEquiv D x = x.toVec := rfl
@[simp, grind =] theorem continuousLinearEquiv_symm_apply [CompleteSpace H] (D : H →L[ℝ] H)
    [Fact (IsStrictlyPositive D)] (y : H) :
    (continuousLinearEquiv D).symm y = ofVec (D := D) y := rfl

instance instCompleteSpace [CompleteSpace H] (D : H →L[ℝ] H) [Fact (IsStrictlyPositive D)] :
    CompleteSpace (OperatorHilbertSpace D) :=
  (UniformEquiv.completeSpace_iff
    ⟨(continuousLinearEquiv D).toEquiv,
      (continuousLinearEquiv D).toContinuousLinearMap.uniformContinuous,
      (continuousLinearEquiv D).symm.toContinuousLinearMap.uniformContinuous⟩).mpr ‹_›

end OperatorHilbertSpace

end OperatorHilbertSpace

/-! ### 2. Sum-of-Exponentials Memory Kernels -/

section ExpSumKernel

/-- Sum-of-exponentials memory relaxation kernel `∑ i, α i * exp (-μ i * t)`. -/
def expSumKernel {m : ℕ} (α μ : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i, α i * Real.exp (-μ i * t)

theorem expSumKernel_def {m : ℕ} (α μ : Fin m → ℝ) (t : ℝ) :
    expSumKernel α μ t = ∑ i, α i * Real.exp (-μ i * t) := rfl

/-- With zero exponential modes, `expSumKernel` vanishes identically. -/
@[simp, grind =] theorem expSumKernel_zero_modes (α μ : Fin 0 → ℝ) (t : ℝ) :
    expSumKernel α μ t = 0 := by simp [expSumKernel_def]

/-- At `t = 0`, `expSumKernel α μ 0` equals the sum of weights `∑ i, α i`. -/
@[simp, grind =] theorem expSumKernel_at_zero {m : ℕ} (α μ : Fin m → ℝ) :
    expSumKernel α μ 0 = ∑ i, α i := by simp [expSumKernel_def]

/-- Nonnegativity of `expSumKernel` when all weights `α i` are nonnegative. -/
theorem expSumKernel_nonneg {m : ℕ} {α μ : Fin m → ℝ} (hα : ∀ i, 0 ≤ α i) (t : ℝ) :
    0 ≤ expSumKernel α μ t :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (Real.exp_nonneg _)

/-- Strict positivity of `expSumKernel` when `0 < m` and all weights `α i` are strictly positive. -/
theorem expSumKernel_pos {m : ℕ} (hm : 0 < m) {α μ : Fin m → ℝ} (hα : ∀ i, 0 < α i) (t : ℝ) :
    0 < expSumKernel α μ t :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hα i) (Real.exp_pos _)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- Strict monotone decrease of `expSumKernel` when `0 < m` and all weights `α i` and rates `μ i`
are strictly positive. -/
theorem strictAnti_expSumKernel {m : ℕ} (hm : 0 < m) {α μ : Fin m → ℝ}
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) : StrictAnti (expSumKernel α μ) := fun _ _ ht ↦
  Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ ↦
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hμ i])) (hα i)

/-- Continuity of `expSumKernel α μ` on `ℝ`. -/
theorem continuous_expSumKernel {m : ℕ} (α μ : Fin m → ℝ) : Continuous (expSumKernel α μ) :=
  continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- Exact derivative formula for `expSumKernel α μ`. -/
theorem hasDerivAt_expSumKernel {m : ℕ} (α μ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (expSumKernel α μ) (-∑ i, α i * μ i * Real.exp (-μ i * t)) t := by
  have hsum : HasDerivAt (expSumKernel α μ) (∑ i, -(α i * μ i * Real.exp (-μ i * t))) t :=
    HasDerivAt.fun_sum fun i _ ↦
      ((((hasDerivAt_id' t).const_mul (-μ i)).exp).const_mul (α i)).congr_deriv (by ring)
  simpa only [Finset.sum_neg_distrib] using hsum

end ExpSumKernel

/-! ### 3. Auxiliary Exponential-History Integrals and Nonlocal-to-Local Equivalence -/

section NonlocalToLocal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Auxiliary exponential-history convolution integral `∫ s in 0..t, exp (-μ (t - s)) • u s`. -/
def expHistoryIntegral (μ : ℝ) (u : ℝ → H) (t : ℝ) : H :=
  ∫ s in (0 : ℝ)..t, Real.exp (-μ * (t - s)) • u s

theorem expHistoryIntegral_def (μ : ℝ) (u : ℝ → H) (t : ℝ) :
    expHistoryIntegral μ u t = ∫ s in (0 : ℝ)..t, Real.exp (-μ * (t - s)) • u s := rfl

/-- At `t = 0`, the exponential-history integral vanishes. -/
@[simp, grind =] theorem expHistoryIntegral_zero (μ : ℝ) (u : ℝ → H) :
    expHistoryIntegral μ u 0 = 0 := intervalIntegral.integral_same

/-- Integrating-factor factorization
`expHistoryIntegral μ u t = exp (-μ t) • ∫₀ᵗ exp (μ s) • u s`. -/
theorem expHistoryIntegral_eq_smul_integral (μ : ℝ) (u : ℝ → H) (t : ℝ) :
    expHistoryIntegral μ u t =
      Real.exp (-μ * t) • ∫ s in (0 : ℝ)..t, Real.exp (μ * s) • u s := by
  rw [expHistoryIntegral_def, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [smul_smul, ← Real.exp_add]; congr 2; ring

/-- Global derivative of `expHistoryIntegral μ u` when `H` is complete and `u` is continuous. -/
theorem hasDerivAt_expHistoryIntegral_of_continuous [CompleteSpace H] (μ : ℝ) {u : ℝ → H}
    (hu : Continuous u) (t : ℝ) :
    HasDerivAt (expHistoryIntegral μ u) (u t - μ • expHistoryIntegral μ u t) t := by
  let g : ℝ → H := fun s ↦ Real.exp (μ * s) • u s
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hu
  let G : ℝ → H := fun τ ↦ ∫ s in (0 : ℝ)..τ, g s
  have hG : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-μ * τ)) (Real.exp (-μ * t) * (-μ)) t :=
    (((hasDerivAt_id' t).const_mul (-μ)).exp).congr_deriv (by ring)
  have hprod : HasDerivAt (fun τ ↦ Real.exp (-μ * τ) • G τ)
      (Real.exp (-μ * t) • g t + (Real.exp (-μ * t) * (-μ)) • G t) t := hexp.smul hG
  have hfun : (fun τ ↦ Real.exp (-μ * τ) • G τ) = expHistoryIntegral μ u :=
    funext fun τ ↦ (expHistoryIntegral_eq_smul_integral μ u τ).symm
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  have h1 : (Real.exp (-μ * t) * (-μ)) • G t = -(μ • expHistoryIntegral μ u t) := by
    rw [expHistoryIntegral_eq_smul_integral, mul_neg, neg_smul, mul_comm, mul_smul]
  have h2 : Real.exp (-μ * t) • g t = u t := by
    dsimp [g]; rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]
  rw [h1, h2, sub_eq_add_neg]

/-- Global continuity of `expHistoryIntegral μ u` when `H` is complete and `u` is continuous. -/
theorem continuous_expHistoryIntegral_of_continuous [CompleteSpace H] (μ : ℝ) {u : ℝ → H}
    (hu : Continuous u) : Continuous (expHistoryIntegral μ u) :=
  Differentiable.continuous fun t ↦
    (hasDerivAt_expHistoryIntegral_of_continuous μ hu t).differentiableAt

private theorem expHistoryIntegral_eq_max_zero (μ : ℝ) (u : ℝ → H) {t : ℝ} (ht : 0 ≤ t) :
    expHistoryIntegral μ u t = expHistoryIntegral μ (fun s ↦ u (max s 0)) t := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs; dsimp only; rw [max_eq_left hs.1]

/-- Continuity of `expHistoryIntegral μ u` on `[0, ∞)` when `H` is complete and `u` is continuous
on `[0, ∞)`. -/
theorem continuousOn_expHistoryIntegral [CompleteSpace H] (μ : ℝ) {u : ℝ → H}
    (hu : ContinuousOn u (Set.Ici 0)) : ContinuousOn (expHistoryIntegral μ u) (Set.Ici 0) := by
  have huExt : Continuous (fun s ↦ u (max s 0)) :=
    hu.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  exact (continuous_expHistoryIntegral_of_continuous μ huExt).continuousOn.congr
    fun _ ht ↦ expHistoryIntegral_eq_max_zero μ u ht

/-- Derivative of `expHistoryIntegral μ u` at `t > 0` when `H` is complete and `u` is continuous on
`[0, ∞)`. -/
theorem hasDerivAt_expHistoryIntegral [CompleteSpace H] (μ : ℝ) {u : ℝ → H}
    (hu : ContinuousOn u (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (expHistoryIntegral μ u) (u t - μ • expHistoryIntegral μ u t) t := by
  let uExt : ℝ → H := fun s ↦ u (max s 0)
  have huExt : Continuous uExt :=
    hu.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hderiv := hasDerivAt_expHistoryIntegral_of_continuous μ huExt t
  have hev : expHistoryIntegral μ uExt =ᶠ[nhds t] expHistoryIntegral μ u := by
    filter_upwards [Ici_mem_nhds ht] with τ hτ using (expHistoryIntegral_eq_max_zero μ u hτ).symm
  have hut : uExt t = u t := congrArg u (max_eq_left ht.le)
  have hvt : expHistoryIntegral μ uExt t = expHistoryIntegral μ u t :=
    (expHistoryIntegral_eq_max_zero μ u ht.le).symm
  rw [hut, hvt] at hderiv
  exact hderiv.congr_of_eventuallyEq hev.symm

/-- Uniqueness / integrating-factor recovery of `expHistoryIntegral` on `[0, ∞)`. -/
theorem eq_expHistoryIntegral_of_hasDerivAt [CompleteSpace H] {μ : ℝ} {u v : ℝ → H}
    (hu : ContinuousOn u (Set.Ici 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv0 : v 0 = 0) (hv_deriv : ∀ s > 0, HasDerivAt v (u s - μ • v s) s)
    {t : ℝ} (ht : 0 ≤ t) : v t = expHistoryIntegral μ u t := by
  let φ : ℝ → H := fun s ↦ Real.exp (μ * s) • v s
  have hsub : Set.Icc 0 t ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).smul
      (hv_cont.mono hsub)
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt φ (Real.exp (μ * s) • u s) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (μ * τ)) (Real.exp (μ * s) * μ) s :=
      (((hasDerivAt_id' s).const_mul μ).exp).congr_deriv (by ring)
    refine (hexp.smul (hv_deriv s hs.1)).congr_deriv ?_
    rw [smul_sub, mul_smul, sub_add_cancel]
  have hint : IntervalIntegrable (fun s ↦ Real.exp (μ * s) • u s) MeasureTheory.volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht <|
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).smul
        (hu.mono hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hφ_cont hφ_deriv hint
  dsimp [φ] at hftc
  rw [hv0, smul_zero, sub_zero] at hftc
  rw [expHistoryIntegral_eq_smul_integral, hftc, smul_smul, ← Real.exp_add,
    neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

/-- Complete ODE characterization of `expHistoryIntegral` on `[0, ∞)`. -/
theorem eq_expHistoryIntegral_iff [CompleteSpace H] {μ : ℝ} {u v : ℝ → H}
    (hu : ContinuousOn u (Set.Ici 0)) (hv_cont : ContinuousOn v (Set.Ici 0)) :
    (∀ t ≥ 0, v t = expHistoryIntegral μ u t) ↔
      v 0 = 0 ∧ ∀ t > 0, HasDerivAt v (u t - μ • v t) t := by
  refine ⟨fun hv ↦ ⟨(hv 0 le_rfl).trans (expHistoryIntegral_zero μ u), fun t ht ↦ ?_⟩,
    fun ⟨hv0, hv_deriv⟩ _ ht ↦ eq_expHistoryIntegral_of_hasDerivAt hu hv_cont hv0 hv_deriv ht⟩
  have hderiv := hasDerivAt_expHistoryIntegral μ hu ht
  have hev : v =ᶠ[nhds t] expHistoryIntegral μ u := by
    filter_upwards [Ici_mem_nhds ht] with s hs using hv s hs
  rw [← hv t ht.le] at hderiv
  exact hderiv.congr_of_eventuallyEq hev

/-- Classical solution on `[0, ∞)` of the nonlocal Volterra integrodifferential Cauchy problem with
heat-flux memory kernel `αTilde` and heat-capacity memory kernel `βTilde`. -/
def IsVolterraCauchySolution (A : H →L[ℝ] H) (αTilde βTilde : ℝ → ℝ)
    (u₀ : H) (f u : ℝ → H) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧ (∀ t > 0, DifferentiableAt ℝ u t) ∧
    (∀ t > 0, DifferentiableAt ℝ (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) • u s) t) ∧
    ∀ t > 0, deriv u t + deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) • u s) t + A (u t) +
      (∫ s in (0 : ℝ)..t, αTilde (t - s) • A (u s)) = f t

theorem isVolterraCauchySolution_def (A : H →L[ℝ] H) (αTilde βTilde : ℝ → ℝ)
    (u₀ : H) (f u : ℝ → H) :
    IsVolterraCauchySolution A αTilde βTilde u₀ f u =
      (ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧ (∀ t > 0, DifferentiableAt ℝ u t) ∧
        (∀ t > 0, DifferentiableAt ℝ (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) • u s) t) ∧
        ∀ t > 0, deriv u t + deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) • u s) t + A (u t) +
          (∫ s in (0 : ℝ)..t, αTilde (t - s) • A (u s)) = f t) := rfl

theorem isVolterraCauchySolution_iff {A : H →L[ℝ] H} {αTilde βTilde : ℝ → ℝ}
    {u₀ : H} {f u : ℝ → H} :
    IsVolterraCauchySolution A αTilde βTilde u₀ f u ↔
      ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧ (∀ t > 0, DifferentiableAt ℝ u t) ∧
        (∀ t > 0, DifferentiableAt ℝ (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) • u s) t) ∧
        ∀ t > 0, deriv u t + deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) • u s) t + A (u t) +
          (∫ s in (0 : ℝ)..t, αTilde (t - s) • A (u s)) = f t := Iff.rfl

/-- Classical solution on `[0, ∞)` of the local Cauchy system associated with operator `A`,
heat-flux memory parameters `(α, μ)`, heat-capacity memory parameters `(β, ν)`, initial datum `u₀`,
and forcing `f`. -/
def IsLocalCauchySolution {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (u₀ : H) (f u : ℝ → H) (v : Fin m → ℝ → H) (w : Fin l → ℝ → H) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ (∀ i, ContinuousOn (v i) (Set.Ici 0)) ∧
    (∀ j, ContinuousOn (w j) (Set.Ici 0)) ∧ (∀ t > 0, DifferentiableAt ℝ u t) ∧
    (∀ i, ∀ t > 0, DifferentiableAt ℝ (v i) t) ∧ (∀ j, ∀ t > 0, DifferentiableAt ℝ (w j) t) ∧
    (∀ i, ∀ t > 0, deriv (v i) t + μ i • v i t - u t = 0) ∧
    (∀ j, ∀ t > 0, deriv (w j) t + ν j • w j t - u t = 0) ∧
    (∀ t > 0, deriv u t + (∑ j, β j) • u t + A (u t) - ∑ j, (β j * ν j) • w j t +
      ∑ i, α i • A (v i t) = f t) ∧
    u 0 = u₀ ∧ (∀ i, v i 0 = 0) ∧ ∀ j, w j 0 = 0

theorem isLocalCauchySolution_def {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (u₀ : H) (f u : ℝ → H) (v : Fin m → ℝ → H) (w : Fin l → ℝ → H) :
    IsLocalCauchySolution A α μ β ν u₀ f u v w =
      (ContinuousOn u (Set.Ici 0) ∧ (∀ i, ContinuousOn (v i) (Set.Ici 0)) ∧
        (∀ j, ContinuousOn (w j) (Set.Ici 0)) ∧ (∀ t > 0, DifferentiableAt ℝ u t) ∧
        (∀ i, ∀ t > 0, DifferentiableAt ℝ (v i) t) ∧ (∀ j, ∀ t > 0, DifferentiableAt ℝ (w j) t) ∧
        (∀ i, ∀ t > 0, deriv (v i) t + μ i • v i t - u t = 0) ∧
        (∀ j, ∀ t > 0, deriv (w j) t + ν j • w j t - u t = 0) ∧
        (∀ t > 0, deriv u t + (∑ j, β j) • u t + A (u t) - ∑ j, (β j * ν j) • w j t +
          ∑ i, α i • A (v i t) = f t) ∧
        u 0 = u₀ ∧ (∀ i, v i 0 = 0) ∧ ∀ j, w j 0 = 0) := rfl

theorem isLocalCauchySolution_iff {m l : ℕ} {A : H →L[ℝ] H} {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
    {u₀ : H} {f u : ℝ → H} {v : Fin m → ℝ → H} {w : Fin l → ℝ → H} :
    IsLocalCauchySolution A α μ β ν u₀ f u v w ↔
      ContinuousOn u (Set.Ici 0) ∧ (∀ i, ContinuousOn (v i) (Set.Ici 0)) ∧
        (∀ j, ContinuousOn (w j) (Set.Ici 0)) ∧ (∀ t > 0, DifferentiableAt ℝ u t) ∧
        (∀ i, ∀ t > 0, DifferentiableAt ℝ (v i) t) ∧ (∀ j, ∀ t > 0, DifferentiableAt ℝ (w j) t) ∧
        (∀ i, ∀ t > 0, deriv (v i) t + μ i • v i t - u t = 0) ∧
        (∀ j, ∀ t > 0, deriv (w j) t + ν j • w j t - u t = 0) ∧
        (∀ t > 0, deriv u t + (∑ j, β j) • u t + A (u t) - ∑ j, (β j * ν j) • w j t +
          ∑ i, α i • A (v i t) = f t) ∧
        u 0 = u₀ ∧ (∀ i, v i 0 = 0) ∧ ∀ j, w j 0 = 0 := Iff.rfl

namespace IsLocalCauchySolution

section Projections

variable {m l : ℕ} {A : H →L[ℝ] H} {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
  {u₀ : H} {f u : ℝ → H} {v : Fin m → ℝ → H} {w : Fin l → ℝ → H}

/-- Continuity of `u` on `[0, ∞)`. -/
theorem continuousOn_u (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) :
    ContinuousOn u (Set.Ici 0) := h.1
/-- Continuity of `v i` on `[0, ∞)`. -/
theorem continuousOn_v (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (i : Fin m) :
    ContinuousOn (v i) (Set.Ici 0) := h.2.1 i
/-- Continuity of `w j` on `[0, ∞)`. -/
theorem continuousOn_w (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (j : Fin l) :
    ContinuousOn (w j) (Set.Ici 0) := h.2.2.1 j
/-- Differentiability of `u` at `t > 0`. -/
theorem differentiableAt_u (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ u t := h.2.2.2.1 t ht
/-- Differentiability of `v i` at `t > 0`. -/
theorem differentiableAt_v (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (i : Fin m)
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ (v i) t := h.2.2.2.2.1 i t ht
/-- Differentiability of `w j` at `t > 0`. -/
theorem differentiableAt_w (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (j : Fin l)
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ (w j) t := h.2.2.2.2.2.1 j t ht
/-- Auxiliary ODE `deriv (v i) t + μ i • v i t - u t = 0` for `t > 0`. -/
theorem eq_v (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (i : Fin m) {t : ℝ} (ht : 0 < t) :
    deriv (v i) t + μ i • v i t - u t = 0 := h.2.2.2.2.2.2.1 i t ht
/-- Auxiliary ODE `deriv (w j) t + ν j • w j t - u t = 0` for `t > 0`. -/
theorem eq_w (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (j : Fin l) {t : ℝ} (ht : 0 < t) :
    deriv (w j) t + ν j • w j t - u t = 0 := h.2.2.2.2.2.2.2.1 j t ht
/-- Primary evolution equation for `u` at `t > 0`. -/
theorem eq_u (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 < t) :
    deriv u t + (∑ j, β j) • u t + A (u t) - ∑ j, (β j * ν j) • w j t +
      ∑ i, α i • A (v i t) = f t := h.2.2.2.2.2.2.2.2.1 t ht
/-- Initial condition `u 0 = u₀`. -/
theorem init_u (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) : u 0 = u₀ :=
  h.2.2.2.2.2.2.2.2.2.1
/-- Homogeneous initial condition `v i 0 = 0`. -/
theorem init_v (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (i : Fin m) : v i 0 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.1 i
/-- Homogeneous initial condition `w j 0 = 0`. -/
theorem init_w (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (j : Fin l) : w j 0 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2 j

/-- Explicit `HasDerivAt` form of the `v i` equation at `t > 0`. -/
theorem hasDerivAt_v (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (i : Fin m)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (v i) (u t - μ i • v i t) t := by
  have hd := (h.differentiableAt_v i ht).hasDerivAt
  have heq : deriv (v i) t = u t - μ i • v i t := eq_of_sub_eq_zero <| by
    calc deriv (v i) t - (u t - μ i • v i t) = deriv (v i) t + μ i • v i t - u t := by abel
      _ = 0 := h.eq_v i ht
  rwa [heq] at hd

/-- Explicit `HasDerivAt` form of the `w j` equation at `t > 0`. -/
theorem hasDerivAt_w (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (j : Fin l)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (w j) (u t - ν j • w j t) t := by
  have hd := (h.differentiableAt_w j ht).hasDerivAt
  have heq : deriv (w j) t = u t - ν j • w j t := eq_of_sub_eq_zero <| by
    calc deriv (w j) t - (u t - ν j • w j t) = deriv (w j) t + ν j • w j t - u t := by abel
      _ = 0 := h.eq_w j ht
  rwa [heq] at hd

/-- Explicit `HasDerivAt` form of the primary `u` equation at `t > 0`. -/
theorem hasDerivAt_u (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 < t) :
    HasDerivAt u
      (f t - (∑ j, β j) • u t - A (u t) + (∑ j, (β j * ν j) • w j t) -
        ∑ i, α i • A (v i t)) t := by
  have hd := (h.differentiableAt_u ht).hasDerivAt
  have heq : deriv u t = f t - (∑ j, β j) • u t - A (u t) + (∑ j, (β j * ν j) • w j t) -
      ∑ i, α i • A (v i t) := eq_of_sub_eq_zero <| by
    calc deriv u t - (f t - (∑ j, β j) • u t - A (u t) +
            (∑ j, (β j * ν j) • w j t) - ∑ i, α i • A (v i t))
        = (deriv u t + (∑ j, β j) • u t + A (u t) - ∑ j, (β j * ν j) • w j t +
            ∑ i, α i • A (v i t)) - f t := by abel
      _ = 0 := sub_eq_zero.mpr (h.eq_u ht)
  rwa [heq] at hd

/-- Constructor for `IsLocalCauchySolution` from global `HasDerivAt` hypotheses on `ℝ`. -/
theorem of_hasDerivAt
    (hu : ∀ t, HasDerivAt u
      (f t - (∑ j, β j) • u t - A (u t) + (∑ j, (β j * ν j) • w j t) - ∑ i, α i • A (v i t)) t)
    (hv : ∀ i t, HasDerivAt (v i) (u t - μ i • v i t) t)
    (hw : ∀ j t, HasDerivAt (w j) (u t - ν j • w j t) t)
    (hu₀ : u 0 = u₀) (hv₀ : ∀ i, v i 0 = 0) (hw₀ : ∀ j, w j 0 = 0) :
    IsLocalCauchySolution A α μ β ν u₀ f u v w := by
  have hu_diff : Differentiable ℝ u := fun t ↦ (hu t).differentiableAt
  have hv_diff : ∀ i, Differentiable ℝ (v i) := fun i t ↦ (hv i t).differentiableAt
  have hw_diff : ∀ j, Differentiable ℝ (w j) := fun j t ↦ (hw j t).differentiableAt
  exact ⟨hu_diff.continuous.continuousOn, fun i ↦ (hv_diff i).continuous.continuousOn,
    fun j ↦ (hw_diff j).continuous.continuousOn, fun t _ ↦ hu_diff t,
    fun i t _ ↦ hv_diff i t, fun j t _ ↦ hw_diff j t,
    fun i t _ ↦ by rw [(hv i t).deriv]; abel,
    fun j t _ ↦ by rw [(hw j t).deriv]; abel,
    fun t _ ↦ by rw [(hu t).deriv]; abel, hu₀, hv₀, hw₀⟩

/-- Linearity of the local Cauchy system under subtraction of two solutions. -/
theorem sub {u₁₀ u₂₀ : H} {f₁ f₂ u₁ u₂ : ℝ → H} {v₁ v₂ : Fin m → ℝ → H} {w₁ w₂ : Fin l → ℝ → H}
    (h₁ : IsLocalCauchySolution A α μ β ν u₁₀ f₁ u₁ v₁ w₁)
    (h₂ : IsLocalCauchySolution A α μ β ν u₂₀ f₂ u₂ v₂ w₂) :
    IsLocalCauchySolution A α μ β ν (u₁₀ - u₂₀) (f₁ - f₂) (u₁ - u₂)
      (fun i ↦ v₁ i - v₂ i) (fun j ↦ w₁ j - w₂ j) := by
  refine ⟨h₁.continuousOn_u.sub h₂.continuousOn_u,
    fun i ↦ (h₁.continuousOn_v i).sub (h₂.continuousOn_v i),
    fun j ↦ (h₁.continuousOn_w j).sub (h₂.continuousOn_w j),
    fun _ ht ↦ (h₁.differentiableAt_u ht).sub (h₂.differentiableAt_u ht),
    fun i _ ht ↦ (h₁.differentiableAt_v i ht).sub (h₂.differentiableAt_v i ht),
    fun j _ ht ↦ (h₁.differentiableAt_w j ht).sub (h₂.differentiableAt_w j ht),
    fun i t ht ↦ ?_, fun j t ht ↦ ?_, fun t ht ↦ ?_,
    by simp [h₁.init_u, h₂.init_u], fun i ↦ by simp [h₁.init_v i, h₂.init_v i],
    fun j ↦ by simp [h₁.init_w j, h₂.init_w j]⟩
  · have hd := ((h₁.hasDerivAt_v i ht).sub (h₂.hasDerivAt_v i ht)).deriv
    change deriv (v₁ i - v₂ i) t + μ i • (v₁ i t - v₂ i t) - (u₁ t - u₂ t) = 0
    rw [hd, smul_sub]; abel
  · have hd := ((h₁.hasDerivAt_w j ht).sub (h₂.hasDerivAt_w j ht)).deriv
    change deriv (w₁ j - w₂ j) t + ν j • (w₁ j t - w₂ j t) - (u₁ t - u₂ t) = 0
    rw [hd, smul_sub]; abel
  · have hd := ((h₁.hasDerivAt_u ht).sub (h₂.hasDerivAt_u ht)).deriv
    change deriv (u₁ - u₂) t + (∑ j, β j) • (u₁ t - u₂ t) + A (u₁ t - u₂ t) -
      (∑ j, (β j * ν j) • (w₁ j t - w₂ j t)) + (∑ i, α i • A (v₁ i t - v₂ i t)) = f₁ t - f₂ t
    rw [hd]; simp only [smul_sub, map_sub, Finset.sum_sub_distrib]; abel

end Projections

end IsLocalCauchySolution

private theorem integral_expSumKernel_smul_eq {m : ℕ} (α μ : Fin m → ℝ)
    {g : ℝ → H} (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, expSumKernel α μ (t - s) • g s) =
      ∑ i, α i • expHistoryIntegral (μ i) g t := by
  have hsub : Set.uIcc 0 t ⊆ Set.Ici 0 := Set.uIcc_of_le ht ▸ fun _ hs ↦ hs.1
  have hint (i : Fin m) :
      IntervalIntegrable (fun s ↦ Real.exp (-μ i * (t - s)) • g s) MeasureTheory.volume 0 t :=
    ContinuousOn.intervalIntegrable <|
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).smul
        (hg.mono hsub)
  have hcongr : (∫ s in (0 : ℝ)..t, expSumKernel α μ (t - s) • g s) =
      ∫ s in (0 : ℝ)..t, ∑ i, α i • (Real.exp (-μ i * (t - s)) • g s) :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp only [expSumKernel_def, Finset.sum_smul,
      mul_smul]
  have hint_smul (i : Fin m) :
      IntervalIntegrable (fun s ↦ α i • (Real.exp (-μ i * (t - s)) • g s))
        MeasureTheory.volume 0 t :=
    (hint i).smul (α i)
  rw [hcongr, intervalIntegral.integral_finsetSum (fun i _ ↦ hint_smul i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_smul, expHistoryIntegral_def]

private theorem integral_expSumKernel_apply_eq [CompleteSpace H] (A : H →L[ℝ] H) {m : ℕ}
    (α μ : Fin m → ℝ) {u : ℝ → H} (hu : ContinuousOn u (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, expSumKernel α μ (t - s) • A (u s)) =
      ∑ i, α i • A (expHistoryIntegral (μ i) u t) := by
  have hAu : ContinuousOn (fun s ↦ A (u s)) (Set.Ici 0) := A.continuous.comp_continuousOn hu
  rw [integral_expSumKernel_smul_eq α μ hAu ht]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (α i • ·) ?_
  have hsub : Set.uIcc 0 t ⊆ Set.Ici 0 := Set.uIcc_of_le ht ▸ fun _ hs ↦ hs.1
  have hint :
      IntervalIntegrable (fun s ↦ Real.exp (-μ i * (t - s)) • u s) MeasureTheory.volume 0 t :=
    ContinuousOn.intervalIntegrable <|
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).smul
        (hu.mono hsub)
  simpa only [expHistoryIntegral_def, Function.comp_def, map_smul] using
    A.intervalIntegral_comp_comm hint

private theorem hasDerivAt_integral_expSumKernel_smul [CompleteSpace H] {l : ℕ} (β ν : Fin l → ℝ)
    {u : ℝ → H} (hu : ContinuousOn u (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, expSumKernel β ν (τ - s) • u s)
      ((∑ j, β j) • u t - ∑ j, (β j * ν j) • expHistoryIntegral (ν j) u t) t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ j, β j • expHistoryIntegral (ν j) u τ)
      (∑ j, β j • (u t - ν j • expHistoryIntegral (ν j) u t)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_expHistoryIntegral (ν j) hu ht).const_smul (β j)
  have hev : (fun τ ↦ ∑ j, β j • expHistoryIntegral (ν j) u τ) =ᶠ[nhds t]
      fun τ ↦ ∫ s in (0 : ℝ)..τ, expSumKernel β ν (τ - s) • u s := by
    filter_upwards [Ici_mem_nhds ht] with τ hτ using (integral_expSumKernel_smul_eq β ν hu hτ).symm
  refine (hsum.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, Finset.sum_smul]

/-- **Nonlocal-to-Local Equivalence**: on a complete Hilbert space, `u` solves the nonlocal Volterra
Cauchy problem with sum-of-exponentials kernels `expSumKernel α μ` and `expSumKernel β ν` if and
only if `(u, expHistoryIntegral μ u, expHistoryIntegral ν u)` solves the local Cauchy system. -/
theorem isVolterraCauchySolution_expSumKernel_iff [CompleteSpace H] {m l : ℕ}
    (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (u₀ : H) (f u : ℝ → H) :
    IsVolterraCauchySolution A (expSumKernel α μ) (expSumKernel β ν) u₀ f u ↔
      IsLocalCauchySolution A α μ β ν u₀ f u
        (fun i ↦ expHistoryIntegral (μ i) u) (fun j ↦ expHistoryIntegral (ν j) u) := by
  constructor
  · rintro ⟨hu_cont, hu0, hu_diff, _, hu_eq⟩
    refine ⟨hu_cont, fun i ↦ continuousOn_expHistoryIntegral (μ i) hu_cont,
      fun j ↦ continuousOn_expHistoryIntegral (ν j) hu_cont, hu_diff,
      fun i _ ht ↦ (hasDerivAt_expHistoryIntegral (μ i) hu_cont ht).differentiableAt,
      fun j _ ht ↦ (hasDerivAt_expHistoryIntegral (ν j) hu_cont ht).differentiableAt,
      fun i _ ht ↦ by rw [(hasDerivAt_expHistoryIntegral (μ i) hu_cont ht).deriv]; abel,
      fun j _ ht ↦ by rw [(hasDerivAt_expHistoryIntegral (ν j) hu_cont ht).deriv]; abel,
      fun t ht ↦ ?_, hu0, fun i ↦ expHistoryIntegral_zero (μ i) u,
      fun j ↦ expHistoryIntegral_zero (ν j) u⟩
    have hvol := hu_eq t ht
    rw [(hasDerivAt_integral_expSumKernel_smul β ν hu_cont ht).deriv,
      integral_expSumKernel_apply_eq A α μ hu_cont ht.le] at hvol
    calc deriv u t + (∑ j, β j) • u t + A (u t) -
            (∑ j, (β j * ν j) • expHistoryIntegral (ν j) u t) +
            ∑ i, α i • A (expHistoryIntegral (μ i) u t)
        = deriv u t + ((∑ j, β j) • u t - ∑ j, (β j * ν j) • expHistoryIntegral (ν j) u t) +
            A (u t) + ∑ i, α i • A (expHistoryIntegral (μ i) u t) := by abel
      _ = f t := hvol
  · intro hloc
    have hu_cont := hloc.continuousOn_u
    refine ⟨hu_cont, hloc.init_u, fun _ ht ↦ hloc.differentiableAt_u ht,
      fun _ ht ↦ (hasDerivAt_integral_expSumKernel_smul β ν hu_cont ht).differentiableAt,
      fun t ht ↦ ?_⟩
    rw [(hasDerivAt_integral_expSumKernel_smul β ν hu_cont ht).deriv,
      integral_expSumKernel_apply_eq A α μ hu_cont ht.le]
    calc deriv u t + ((∑ j, β j) • u t - ∑ j, (β j * ν j) • expHistoryIntegral (ν j) u t) +
            A (u t) + ∑ i, α i • A (expHistoryIntegral (μ i) u t)
        = deriv u t + (∑ j, β j) • u t + A (u t) -
            (∑ j, (β j * ν j) • expHistoryIntegral (ν j) u t) +
            ∑ i, α i • A (expHistoryIntegral (μ i) u t) := by abel
      _ = f t := hloc.eq_u ht

namespace IsLocalCauchySolution

/-- Every solution `(u, v, w)` of the local Cauchy system on a complete Hilbert space recovers
`v i t = expHistoryIntegral (μ i) u t` for all `t ≥ 0`. -/
theorem eq_expHistoryIntegral_v [CompleteSpace H] {m l : ℕ} {A : H →L[ℝ] H}
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {u₀ : H} {f u : ℝ → H}
    {v : Fin m → ℝ → H} {w : Fin l → ℝ → H}
    (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (i : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    v i t = expHistoryIntegral (μ i) u t :=
  eq_expHistoryIntegral_of_hasDerivAt h.continuousOn_u (h.continuousOn_v i)
    (h.init_v i) (fun _ hs ↦ h.hasDerivAt_v i hs) ht

/-- Every solution `(u, v, w)` of the local Cauchy system on a complete Hilbert space recovers
`w j t = expHistoryIntegral (ν j) u t` for all `t ≥ 0`. -/
theorem eq_expHistoryIntegral_w [CompleteSpace H] {m l : ℕ} {A : H →L[ℝ] H}
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {u₀ : H} {f u : ℝ → H}
    {v : Fin m → ℝ → H} {w : Fin l → ℝ → H}
    (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) (j : Fin l) {t : ℝ} (ht : 0 ≤ t) :
    w j t = expHistoryIntegral (ν j) u t :=
  eq_expHistoryIntegral_of_hasDerivAt h.continuousOn_u (h.continuousOn_w j)
    (h.init_w j) (fun _ hs ↦ h.hasDerivAt_w j hs) ht

/-- Every solution `(u, v, w)` of the local Cauchy system on a complete Hilbert space yields a
solution `u` of the nonlocal Volterra Cauchy problem with sum-of-exponentials kernels. -/
theorem isVolterraCauchySolution [CompleteSpace H] {m l : ℕ} {A : H →L[ℝ] H}
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {u₀ : H} {f u : ℝ → H}
    {v : Fin m → ℝ → H} {w : Fin l → ℝ → H}
    (h : IsLocalCauchySolution A α μ β ν u₀ f u v w) :
    IsVolterraCauchySolution A (expSumKernel α μ) (expSumKernel β ν) u₀ f u := by
  rw [isVolterraCauchySolution_expSumKernel_iff]
  have hu_cont := h.continuousOn_u
  refine ⟨hu_cont, fun i ↦ continuousOn_expHistoryIntegral (μ i) hu_cont,
    fun j ↦ continuousOn_expHistoryIntegral (ν j) hu_cont, fun _ ht ↦ h.differentiableAt_u ht,
    fun i _ ht ↦ (hasDerivAt_expHistoryIntegral (μ i) hu_cont ht).differentiableAt,
    fun j _ ht ↦ (hasDerivAt_expHistoryIntegral (ν j) hu_cont ht).differentiableAt,
    fun i _ ht ↦ by rw [(hasDerivAt_expHistoryIntegral (μ i) hu_cont ht).deriv]; abel,
    fun j _ ht ↦ by rw [(hasDerivAt_expHistoryIntegral (ν j) hu_cont ht).deriv]; abel,
    fun t ht ↦ ?_, h.init_u, fun i ↦ expHistoryIntegral_zero (μ i) u,
    fun j ↦ expHistoryIntegral_zero (ν j) u⟩
  have hv_eq : ∀ i, expHistoryIntegral (μ i) u t = v i t :=
    fun i ↦ (h.eq_expHistoryIntegral_v i ht.le).symm
  have hw_eq : ∀ j, expHistoryIntegral (ν j) u t = w j t :=
    fun j ↦ (h.eq_expHistoryIntegral_w j ht.le).symm
  simpa only [hv_eq, hw_eq] using h.eq_u ht

end IsLocalCauchySolution

/-- Existential two-way equivalence between the nonlocal Volterra Cauchy problem with
sum-of-exponentials kernels and the local Cauchy system. -/
theorem isVolterraCauchySolution_expSumKernel_iff_exists [CompleteSpace H] {m l : ℕ}
    (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (u₀ : H) (f u : ℝ → H) :
    IsVolterraCauchySolution A (expSumKernel α μ) (expSumKernel β ν) u₀ f u ↔
      ∃ (v : Fin m → ℝ → H) (w : Fin l → ℝ → H), IsLocalCauchySolution A α μ β ν u₀ f u v w :=
  ⟨fun h ↦ ⟨_, _, (isVolterraCauchySolution_expSumKernel_iff A α μ β ν u₀ f u).mp h⟩,
    fun ⟨_, _, h⟩ ↦ h.isVolterraCauchySolution⟩

/-- Without memory effects (`αTilde = 0` and `βTilde = 0`), the nonlocal Volterra Cauchy problem
reduces to the standard memoryless evolution problem `deriv u t + A (u t) = f t`. -/
theorem isVolterraCauchySolution_zero_kernels_iff (A : H →L[ℝ] H) (u₀ : H) (f u : ℝ → H) :
    IsVolterraCauchySolution A 0 0 u₀ f u ↔
      ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧ (∀ t > 0, DifferentiableAt ℝ u t) ∧
        ∀ t > 0, deriv u t + A (u t) = f t := by
  have hzero_int : (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, (0 : ℝ → ℝ) (τ - s) • u s) = 0 := by ext; simp
  rw [isVolterraCauchySolution_iff, hzero_int]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hdiff0 : ∀ t > 0, DifferentiableAt ℝ (0 : ℝ → H) t := fun _ _ ↦ differentiableAt_const 0
  rw [and_iff_right hdiff0]
  exact forall₂_congr fun _ _ ↦ by simp

/-- Memoryless specialization (`m = 0, l = 0`) of `IsVolterraCauchySolution` with `expSumKernel`. -/
theorem isVolterraCauchySolution_zero_modes_iff (A : H →L[ℝ] H)
    (α μ : Fin 0 → ℝ) (β ν : Fin 0 → ℝ) (u₀ : H) (f u : ℝ → H) :
    IsVolterraCauchySolution A (expSumKernel α μ) (expSumKernel β ν) u₀ f u ↔
      ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧ (∀ t > 0, DifferentiableAt ℝ u t) ∧
        ∀ t > 0, deriv u t + A (u t) = f t := by
  have hα : expSumKernel α μ = 0 := by ext; simp
  have hβ : expSumKernel β ν = 0 := by ext; simp
  rw [hα, hβ, isVolterraCauchySolution_zero_kernels_iff]

end NonlocalToLocal

/-! ### 4. Composite Energy Norm, Differential Energy Identity, Stability, and Global Solvability -/

section EnergyAndStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared composite memory energy norm
`‖u‖^2 + ∑ i, α i * ‖v i‖_A^2 + ∑ j, β j * ν j * ‖w j‖^2`. -/
def memoryEnergyNormSq (A : H →L[ℝ] H) {m l : ℕ} (α : Fin m → ℝ) (β ν : Fin l → ℝ)
    (u : H) (v : Fin m → H) (w : Fin l → H) : ℝ :=
  ‖u‖ ^ 2 + (∑ i, α i * A.deformedNorm (v i) ^ 2) + ∑ j, β j * ν j * ‖w j‖ ^ 2

/-- Composite memory energy norm `‖y‖_* = √(memoryEnergyNormSq A α β ν u v w)`. -/
def memoryEnergyNorm (A : H →L[ℝ] H) {m l : ℕ} (α : Fin m → ℝ) (β ν : Fin l → ℝ)
    (u : H) (v : Fin m → H) (w : Fin l → H) : ℝ :=
  Real.sqrt (memoryEnergyNormSq A α β ν u v w)

theorem memoryEnergyNormSq_def (A : H →L[ℝ] H) {m l : ℕ} (α : Fin m → ℝ) (β ν : Fin l → ℝ)
    (u : H) (v : Fin m → H) (w : Fin l → H) :
    memoryEnergyNormSq A α β ν u v w =
      ‖u‖ ^ 2 + (∑ i, α i * A.deformedNorm (v i) ^ 2) + ∑ j, β j * ν j * ‖w j‖ ^ 2 := rfl

theorem memoryEnergyNorm_def (A : H →L[ℝ] H) {m l : ℕ} (α : Fin m → ℝ) (β ν : Fin l → ℝ)
    (u : H) (v : Fin m → H) (w : Fin l → H) :
    memoryEnergyNorm A α β ν u v w = Real.sqrt (memoryEnergyNormSq A α β ν u v w) := rfl

/-- When `v = 0` and `w = 0`, `memoryEnergyNormSq` reduces to `‖u₀‖ ^ 2`. -/
@[simp, grind =] theorem memoryEnergyNormSq_initial (A : H →L[ℝ] H) {m l : ℕ}
    (α : Fin m → ℝ) (β ν : Fin l → ℝ) (u₀ : H) :
    memoryEnergyNormSq A α β ν u₀ 0 0 = ‖u₀‖ ^ 2 := by simp [memoryEnergyNormSq_def]

/-- When `v = 0` and `w = 0`, `memoryEnergyNorm` reduces to `‖u₀‖`. -/
@[simp, grind =] theorem memoryEnergyNorm_initial (A : H →L[ℝ] H) {m l : ℕ}
    (α : Fin m → ℝ) (β ν : Fin l → ℝ) (u₀ : H) :
    memoryEnergyNorm A α β ν u₀ 0 0 = ‖u₀‖ := by
  rw [memoryEnergyNorm_def, memoryEnergyNormSq_initial, Real.sqrt_sq (norm_nonneg u₀)]

/-- At the zero state `(0, 0, 0)`, `memoryEnergyNormSq` vanishes. -/
theorem memoryEnergyNormSq_zero (A : H →L[ℝ] H) {m l : ℕ} (α : Fin m → ℝ) (β ν : Fin l → ℝ) :
    memoryEnergyNormSq A α β ν 0 0 0 = 0 := by simp

/-- At the zero state `(0, 0, 0)`, `memoryEnergyNorm` vanishes. -/
theorem memoryEnergyNorm_zero (A : H →L[ℝ] H) {m l : ℕ} (α : Fin m → ℝ) (β ν : Fin l → ℝ) :
    memoryEnergyNorm A α β ν 0 0 0 = 0 := by simp

/-- In the memoryless case (`m = 0, l = 0`), `memoryEnergyNormSq` equals `‖u‖ ^ 2`. -/
theorem memoryEnergyNormSq_zero_modes (A : H →L[ℝ] H) (α : Fin 0 → ℝ) (β ν : Fin 0 → ℝ)
    (u : H) (v : Fin 0 → H) (w : Fin 0 → H) :
    memoryEnergyNormSq A α β ν u v w = ‖u‖ ^ 2 := by simp [memoryEnergyNormSq_def]

/-- In the memoryless case (`m = 0, l = 0`), `memoryEnergyNorm` equals `‖u‖`. -/
theorem memoryEnergyNorm_zero_modes (A : H →L[ℝ] H) (α : Fin 0 → ℝ) (β ν : Fin 0 → ℝ)
    (u : H) (v : Fin 0 → H) (w : Fin 0 → H) :
    memoryEnergyNorm A α β ν u v w = ‖u‖ := by
  rw [memoryEnergyNorm_def, memoryEnergyNormSq_zero_modes, Real.sqrt_sq (norm_nonneg u)]

/-- Unconditional nonnegativity of `memoryEnergyNorm`. -/
theorem memoryEnergyNorm_nonneg (A : H →L[ℝ] H) {m l : ℕ} (α : Fin m → ℝ) (β ν : Fin l → ℝ)
    (u : H) (v : Fin m → H) (w : Fin l → H) : 0 ≤ memoryEnergyNorm A α β ν u v w :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `memoryEnergyNormSq` when the weights `α i`, `β j`, `ν j` are nonnegative. -/
theorem memoryEnergyNormSq_nonneg (A : H →L[ℝ] H) {m l : ℕ} {α : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j)
    (u : H) (v : Fin m → H) (w : Fin l → H) : 0 ≤ memoryEnergyNormSq A α β ν u v w :=
  add_nonneg (add_nonneg (sq_nonneg ‖u‖)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (sq_nonneg _)))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hβ j) (hν j)) (sq_nonneg _))

/-- Squaring `memoryEnergyNorm` recovers `memoryEnergyNormSq` under nonnegative weights. -/
theorem sq_memoryEnergyNorm (A : H →L[ℝ] H) {m l : ℕ} {α : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j)
    (u : H) (v : Fin m → H) (w : Fin l → H) :
    memoryEnergyNorm A α β ν u v w ^ 2 = memoryEnergyNormSq A α β ν u v w :=
  Real.sq_sqrt (memoryEnergyNormSq_nonneg A hα hβ hν u v w)

/-- The primary component norm `‖u‖` is bounded above by `memoryEnergyNorm` under nonnegative
weights. -/
theorem norm_le_memoryEnergyNorm (A : H →L[ℝ] H) {m l : ℕ} {α : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j)
    (u : H) (v : Fin m → H) (w : Fin l → H) : ‖u‖ ≤ memoryEnergyNorm A α β ν u v w := by
  rw [memoryEnergyNorm_def, ← Real.sqrt_sq (norm_nonneg u)]
  refine Real.sqrt_le_sqrt ?_
  rw [memoryEnergyNormSq_def]
  have hv : 0 ≤ ∑ i, α i * A.deformedNorm (v i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (sq_nonneg _)
  have hw : 0 ≤ ∑ j, β j * ν j * ‖w j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hβ j) (hν j)) (sq_nonneg _)
  linarith

/-- Positive definiteness of `memoryEnergyNorm` when `0 < ⟪A x, x⟫_ℝ` for `x ≠ 0` and all
parameters `α i`, `β j`, `ν j` are strictly positive. -/
theorem memoryEnergyNorm_eq_zero_iff {A : H →L[ℝ] H} {m l : ℕ} {α : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hA_pos : ∀ x : H, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    (u : H) (v : Fin m → H) (w : Fin l → H) :
    memoryEnergyNorm A α β ν u v w = 0 ↔ u = 0 ∧ v = 0 ∧ w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hu, hv, hw⟩ ↦ by subst hu hv hw; exact memoryEnergyNorm_zero A α β ν⟩
  have hnonneg := memoryEnergyNormSq_nonneg A (fun i ↦ (hα i).le) (fun j ↦ (hβ j).le)
    (fun j ↦ (hν j).le) u v w
  have hsq0 : memoryEnergyNormSq A α β ν u v w = 0 := (Real.sqrt_eq_zero hnonneg).mp h0
  rw [memoryEnergyNormSq_def] at hsq0
  have hv_nonneg : 0 ≤ ∑ i, α i * A.deformedNorm (v i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i).le (sq_nonneg _)
  have hw_nonneg : 0 ≤ ∑ j, β j * ν j * ‖w j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hβ j).le (hν j).le) (sq_nonneg _)
  have hu_sq : ‖u‖ ^ 2 = 0 := by linarith [sq_nonneg ‖u‖]
  have hu : u = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hu_sq)
  have hv_sum : ∑ i, α i * A.deformedNorm (v i) ^ 2 = 0 := by linarith [sq_nonneg ‖u‖]
  have hw_sum : ∑ j, β j * ν j * ‖w j‖ ^ 2 = 0 := by linarith [sq_nonneg ‖u‖]
  refine ⟨hu, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_nonneg (hα k).le (sq_nonneg _))).mp hv_sum i (Finset.mem_univ i)
    have hdef0 : A.deformedNorm (v i) = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hi).resolve_left (hα i).ne')
    by_contra hvi
    have hsqrt_pos : 0 < A.deformedNorm (v i) := by
      rw [A.deformedNorm_def, A.deformedInner_apply, RCLike.re_to_real, real_inner_comm]
      exact Real.sqrt_pos.mpr (hA_pos (v i) hvi)
    exact hsqrt_pos.ne' hdef0
  · have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_nonneg (mul_nonneg (hβ k).le (hν k).le) (sq_nonneg _))).mp
      hw_sum j (Finset.mem_univ j)
    exact norm_eq_zero.mp
      (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hj).resolve_left (mul_pos (hβ j) (hν j)).ne'))

/-- Positive definiteness of `memoryEnergyNorm` when `H` is complete and `A` is strictly
positive. -/
theorem memoryEnergyNorm_eq_zero_iff_of_isStrictlyPositive [CompleteSpace H] {A : H →L[ℝ] H}
    {m l : ℕ} {α : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hA : IsStrictlyPositive A) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    (u : H) (v : Fin m → H) (w : Fin l → H) :
    memoryEnergyNorm A α β ν u v w = 0 ↔ u = 0 ∧ v = 0 ∧ w = 0 := by
  obtain ⟨_, c, hc, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hA
  refine memoryEnergyNorm_eq_zero_iff (fun x hx ↦ ?_) hα hβ hν u v w
  rw [real_inner_comm]
  exact (mul_pos hc (pow_pos (norm_pos_iff.mpr hx) 2)).trans_le (by simpa using hcoer x)

private theorem hasDerivAt_half_norm_sq {g : ℝ → H} {g' : H} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖g s‖ ^ 2) ⟪g', g t⟫_ℝ t := by
  have hinner : HasDerivAt (fun s ↦ ⟪g s, g s⟫_ℝ) (⟪g t, g'⟫_ℝ + ⟪g', g t⟫_ℝ) t := hg.inner ℝ hg
  have hfun : (fun s ↦ ⟪g s, g s⟫_ℝ) = fun s ↦ ‖g s‖ ^ 2 :=
    funext fun _ ↦ real_inner_self_eq_norm_sq _
  rw [hfun] at hinner
  exact (hinner.const_mul (1 / 2 : ℝ)).congr_deriv (by rw [real_inner_comm (g t) g']; ring)

private theorem hasDerivAt_half_sq_deformedNorm {A : H →L[ℝ] H} (hA : A.IsPositive)
    {g : ℝ → H} {g' : H} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * A.deformedNorm (g s) ^ 2) ⟪g', A (g t)⟫_ℝ t := by
  have h0 : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr hA
  have hinner : HasDerivAt (fun s ↦ ⟪g s, A (g s)⟫_ℝ) (⟪g t, A g'⟫_ℝ + ⟪g', A (g t)⟫_ℝ) t :=
    hg.inner ℝ (A.hasFDerivAt.comp_hasDerivAt t hg)
  have hfun : (fun s ↦ ⟪g s, A (g s)⟫_ℝ) = fun s ↦ A.deformedNorm (g s) ^ 2 := by
    ext s; rw [A.sq_deformedNorm h0 (g s), RCLike.re_to_real]
  rw [hfun] at hinner
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [← hA.inner_left_eq_inner_right, real_inner_comm (A (g t)) g']; ring

/-- **Exact differential energy identity**: for a positive operator `A` and any solution `(u, v, w)`
of the local Cauchy system, the derivative of `(1 / 2) * ‖y(s)‖_*^2` at `t > 0` equals
`⟪f t, u t⟫_ℝ - ‖u t‖_A^2 - ∑ i, α i * μ i * ‖v i t‖_A^2 - ∑ j, β j * ‖u t - ν j • w j t‖^2`. -/
theorem hasDerivAt_half_memoryEnergyNormSq {A : H →L[ℝ] H} (hA : A.IsPositive) {m l : ℕ}
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {u₀ : H} {f u : ℝ → H}
    {v : Fin m → ℝ → H} {w : Fin l → ℝ → H}
    (hsol : IsLocalCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) *
        memoryEnergyNormSq A α β ν (u s) (fun i ↦ v i s) (fun j ↦ w j s))
      (⟪f t, u t⟫_ℝ - A.deformedNorm (u t) ^ 2 -
        (∑ i, α i * μ i * A.deformedNorm (v i t) ^ 2) -
        ∑ j, β j * ‖u t - ν j • w j t‖ ^ 2) t := by
  have h0 : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr hA
  have hu_d := hasDerivAt_half_norm_sq (hsol.hasDerivAt_u ht)
  have hv_d : HasDerivAt (fun s ↦ ∑ i, α i * ((1 / 2 : ℝ) * A.deformedNorm (v i s) ^ 2))
      (∑ i, α i * ⟪u t - μ i • v i t, A (v i t)⟫_ℝ) t :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_half_sq_deformedNorm hA (hsol.hasDerivAt_v i ht)).const_mul (α i)
  have hw_d : HasDerivAt (fun s ↦ ∑ j, (β j * ν j) * ((1 / 2 : ℝ) * ‖w j s‖ ^ 2))
      (∑ j, (β j * ν j) * ⟪u t - ν j • w j t, w j t⟫_ℝ) t :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_half_norm_sq (hsol.hasDerivAt_w j ht)).const_mul (β j * ν j)
  have hsum : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖u s‖ ^ 2 +
      (∑ i, α i * ((1 / 2 : ℝ) * A.deformedNorm (v i s) ^ 2)) +
      ∑ j, (β j * ν j) * ((1 / 2 : ℝ) * ‖w j s‖ ^ 2)) _ t := (hu_d.add hv_d).add hw_d
  have hfun : (fun s ↦ (1 / 2 : ℝ) * ‖u s‖ ^ 2 +
      (∑ i, α i * ((1 / 2 : ℝ) * A.deformedNorm (v i s) ^ 2)) +
      ∑ j, (β j * ν j) * ((1 / 2 : ℝ) * ‖w j s‖ ^ 2)) =
      fun s ↦ (1 / 2 : ℝ) *
        memoryEnergyNormSq A α β ν (u s) (fun i ↦ v i s) (fun j ↦ w j s) := by
    ext s; simp only [memoryEnergyNormSq_def, mul_add, Finset.mul_sum]
    exact congrArg₂ _ (congrArg₂ _ rfl (Finset.sum_congr rfl fun _ _ ↦ by ring))
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  have hu_expand :
      ⟪f t - (∑ j, β j) • u t - A (u t) + (∑ j, (β j * ν j) • w j t) -
          ∑ i, α i • A (v i t), u t⟫_ℝ =
        ⟪f t, u t⟫_ℝ - (∑ j, β j * ‖u t‖ ^ 2) - A.deformedNorm (u t) ^ 2 +
          (∑ j, β j * ν j * ⟪w j t, u t⟫_ℝ) - ∑ i, α i * ⟪A (v i t), u t⟫_ℝ := by
    simp only [inner_sub_left, inner_add_left, inner_smul_left, sum_inner, RCLike.conj_to_real]
    rw [real_inner_self_eq_norm_sq, Finset.sum_mul, hA.inner_left_eq_inner_right (u t) (u t),
      ← RCLike.re_to_real (x := ⟪u t, A (u t)⟫_ℝ), ← A.sq_deformedNorm h0 (u t)]
  have hv_expand : (∑ i, α i * ⟪u t - μ i • v i t, A (v i t)⟫_ℝ) =
      (∑ i, α i * ⟪A (v i t), u t⟫_ℝ) - ∑ i, α i * μ i * A.deformedNorm (v i t) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm (u t) (A (v i t)),
      ← RCLike.re_to_real (x := ⟪v i t, A (v i t)⟫_ℝ), ← A.sq_deformedNorm h0 (v i t)]; ring
  have hw_combine : -(∑ j, β j * ‖u t‖ ^ 2) + (∑ j, β j * ν j * ⟪w j t, u t⟫_ℝ) +
      (∑ j, (β j * ν j) * ⟪u t - ν j • w j t, w j t⟫_ℝ) =
      -∑ j, β j * ‖u t - ν j • w j t‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_sq_real, inner_sub_left, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm (w j t) (u t)]; ring
  rw [hu_expand, hv_expand]; linarith [hw_combine]

private theorem continuous_deformedNorm (A : H →L[ℝ] H) : Continuous A.deformedNorm := by
  have heq : A.deformedNorm = fun x : H ↦ Real.sqrt ⟪x, A x⟫_ℝ :=
    funext fun x ↦ by rw [A.deformedNorm_def, A.deformedInner_apply, RCLike.re_to_real]
  exact heq ▸ Real.continuous_sqrt.comp (continuous_id.inner A.continuous)

/-- **A priori energy stability of the local Cauchy system**: when `A` is positive and all memory
weights and relaxation rates `α i, μ i, β j, ν j` are strictly positive, every solution of the local
Cauchy system satisfies `‖y(t)‖_* ≤ ‖u₀‖ + ∫ s in 0..t, ‖f s‖` for all `t ≥ 0`. -/
theorem local_cauchy_stability {A : H →L[ℝ] H} (hA : A.IsPositive) {m l : ℕ}
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₀ : H} {f u : ℝ → H} {v : Fin m → ℝ → H} {w : Fin l → ℝ → H}
    (hsol : IsLocalCauchySolution A α μ β ν u₀ f u v w)
    {t : ℝ} (ht : 0 ≤ t) (hf : MeasureTheory.IntegrableOn (fun s ↦ ‖f s‖) (Set.Icc 0 t)) :
    memoryEnergyNorm A α β ν (u t) (fun i ↦ v i t) (fun j ↦ w j t) ≤
      ‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖ := by
  let E : ℝ → ℝ := fun s ↦ memoryEnergyNormSq A α β ν (u s) (fun i ↦ v i s) (fun j ↦ w j s)
  have hsub : Set.Icc 0 t ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
  have hE_cont : ContinuousOn E (Set.Icc 0 t) :=
    (((hsol.continuousOn_u.mono hsub).norm.pow 2).add
      (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul
        (((continuous_deformedNorm A).comp_continuousOn ((hsol.continuousOn_v i).mono hsub)).pow
          2))).add
      (continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul (((hsol.continuousOn_w j).mono hsub).norm.pow 2))
  have hE_nonneg (s : ℝ) : 0 ≤ E s :=
    memoryEnergyNormSq_nonneg A (fun i ↦ (hα i).le) (fun j ↦ (hβ j).le) (fun j ↦ (hν j).le)
      (u s) (fun i ↦ v i s) (fun j ↦ w j s)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let Φ : ℝ → ℝ := fun s ↦ Real.sqrt (E s + ε ^ 2)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) :=
    Real.continuous_sqrt.comp_continuousOn (hE_cont.add continuousOn_const)
  let R : ℝ → ℝ := fun s ↦ ⟪f s, u s⟫_ℝ - A.deformedNorm (u s) ^ 2 -
    (∑ i, α i * μ i * A.deformedNorm (v i s) ^ 2) - ∑ j, β j * ‖u s - ν j • w j s‖ ^ 2
  have hΦ_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt Φ (R s / Φ s) (Set.Ioi s) s := by
    intro s hs
    have hEd : HasDerivAt E (2 * R s) s := by
      have hhalf := (hasDerivAt_half_memoryEnergyNormSq hA hsol hs.1).const_mul 2
      have h2 : (fun τ ↦ 2 * ((1 / 2 : ℝ) * E τ)) = E := by ext; ring
      rwa [h2] at hhalf
    have hpos : 0 < E s + ε ^ 2 := add_pos_of_nonneg_of_pos (hE_nonneg s) (pow_pos hε 2)
    exact (((hEd.add_const (ε ^ 2)).sqrt hpos.ne').congr_deriv
      (mul_div_mul_left (R s) (Φ s) two_ne_zero)).hasDerivWithinAt
  have hΦ_bound : ∀ s ∈ Set.Ioo 0 t, R s / Φ s ≤ ‖f s‖ := by
    intro s _
    have hpos : 0 < Φ s := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hE_nonneg s) (pow_pos hε 2))
    rw [div_le_iff₀ hpos]
    have hdiss_v : 0 ≤ ∑ i, α i * μ i * A.deformedNorm (v i s) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hα i).le (hμ i).le) (sq_nonneg _)
    have hdiss_w : 0 ≤ ∑ j, β j * ‖u s - ν j • w j s‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hβ j).le (sq_nonneg _)
    have hR_le : R s ≤ ⟪f s, u s⟫_ℝ := by dsimp [R]; linarith [sq_nonneg (A.deformedNorm (u s))]
    have hu_le : ‖u s‖ ≤ Φ s :=
      (norm_le_memoryEnergyNorm A (fun i ↦ (hα i).le) (fun j ↦ (hβ j).le) (fun j ↦ (hν j).le)
        (u s) _ _).trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))
    exact hR_le.trans ((real_inner_le_norm (f s) (u s)).trans
      (mul_le_mul_of_nonneg_left hu_le (norm_nonneg (f s))))
  have hint_le :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht hΦ_cont hΦ_deriv hf hΦ_bound
  have hE0 : E 0 = ‖u₀‖ ^ 2 := by
    dsimp [E]
    rw [hsol.init_u, funext hsol.init_v, funext hsol.init_w]
    exact memoryEnergyNormSq_initial A α β ν u₀
  have hΦ0 : Φ 0 ≤ ‖u₀‖ + ε := by
    dsimp [Φ]; rw [hE0, ← Real.sqrt_sq (add_nonneg (norm_nonneg u₀) hε.le)]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg u₀, hε])
  have hEt : memoryEnergyNorm A α β ν (u t) (fun i ↦ v i t) (fun j ↦ w j t) ≤ Φ t :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  linarith

/-- Specialization of `local_cauchy_stability` when `f` is continuous on `[0, t]`. -/
theorem local_cauchy_stability_of_continuous {A : H →L[ℝ] H} (hA : A.IsPositive) {m l : ℕ}
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₀ : H} {f u : ℝ → H} {v : Fin m → ℝ → H} {w : Fin l → ℝ → H}
    (hsol : IsLocalCauchySolution A α μ β ν u₀ f u v w)
    {t : ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (Set.Icc 0 t)) :
    memoryEnergyNorm A α β ν (u t) (fun i ↦ v i t) (fun j ↦ w j t) ≤
      ‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖ :=
  local_cauchy_stability hA hα hμ hβ hν hsol ht hf.norm.integrableOn_Icc

/-- Primary component a priori bound `‖u(t)‖ ≤ ‖u₀‖ + ∫ s in 0..t, ‖f s‖` deduced from the
composite energy stability estimate. -/
theorem norm_solution_le_initial_add_integral {A : H →L[ℝ] H} (hA : A.IsPositive) {m l : ℕ}
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₀ : H} {f u : ℝ → H} {v : Fin m → ℝ → H} {w : Fin l → ℝ → H}
    (hsol : IsLocalCauchySolution A α μ β ν u₀ f u v w)
    {t : ℝ} (ht : 0 ≤ t) (hf : MeasureTheory.IntegrableOn (fun s ↦ ‖f s‖) (Set.Icc 0 t)) :
    ‖u t‖ ≤ ‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖ :=
  (norm_le_memoryEnergyNorm A (fun i ↦ (hα i).le) (fun j ↦ (hβ j).le) (fun j ↦ (hν j).le)
    (u t) (fun i ↦ v i t) (fun j ↦ w j t)).trans
    (local_cauchy_stability hA hα hμ hβ hν hsol ht hf)

/-- Memoryless (`m = l = 0`) specialization of the primary component a priori estimate. -/
theorem norm_solution_le_initial_add_integral_zero_modes {A : H →L[ℝ] H} (hA : A.IsPositive)
    {u₀ : H} {f u : ℝ → H} (hu_cont : ContinuousOn u (Set.Ici 0)) (hu0 : u 0 = u₀)
    (hu_diff : ∀ s > 0, DifferentiableAt ℝ u s) (hu_eq : ∀ s > 0, deriv u s + A (u s) = f s)
    {t : ℝ} (ht : 0 ≤ t) (hf : MeasureTheory.IntegrableOn (fun s ↦ ‖f s‖) (Set.Icc 0 t)) :
    ‖u t‖ ≤ ‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖ := by
  have hsol : IsLocalCauchySolution A (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 Fin.elim0 Fin.elim0
      u₀ f u Fin.elim0 Fin.elim0 :=
    ⟨hu_cont, fun i ↦ i.elim0, fun j ↦ j.elim0, hu_diff, fun i ↦ i.elim0, fun j ↦ j.elim0,
      fun i ↦ i.elim0, fun j ↦ j.elim0, fun s hs ↦ by simpa using hu_eq s hs,
      hu0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  exact norm_solution_le_initial_add_integral hA
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) hsol ht hf

/-- **Uniqueness of solutions of the local Cauchy system on `[0, T]`** deduced from linearity and
the composite energy stability estimate when `A` is positive and `0 < ⟪A x, x⟫_ℝ` for `x ≠ 0`. -/
theorem local_cauchy_solution_unique {A : H →L[ℝ] H} (hA : A.IsPositive)
    (hA_pos : ∀ x : H, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) {m l : ℕ}
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₀ : H} {f u₁ u₂ : ℝ → H} {v₁ v₂ : Fin m → ℝ → H} {w₁ w₂ : Fin l → ℝ → H}
    (hsol₁ : IsLocalCauchySolution A α μ β ν u₀ f u₁ v₁ w₁)
    (hsol₂ : IsLocalCauchySolution A α μ β ν u₀ f u₂ v₂ w₂) {t : ℝ} (ht : 0 ≤ t) :
    u₁ t = u₂ t ∧ (∀ i, v₁ i t = v₂ i t) ∧ ∀ j, w₁ j t = w₂ j t := by
  have hdiff : IsLocalCauchySolution A α μ β ν 0 0 (u₁ - u₂)
      (fun i ↦ v₁ i - v₂ i) (fun j ↦ w₁ j - w₂ j) := by simpa only [sub_self] using hsol₁.sub hsol₂
  have hf0 : MeasureTheory.IntegrableOn (fun s ↦ ‖(0 : ℝ → H) s‖) (Set.Icc 0 t) := by
    simpa only [Pi.zero_apply, norm_zero] using MeasureTheory.integrableOn_zero
  have hstab := local_cauchy_stability hA hα hμ hβ hν hdiff ht hf0
  simp only [Pi.zero_apply, norm_zero, intervalIntegral.integral_zero, add_zero] at hstab
  obtain ⟨hu, hv, hw⟩ := (memoryEnergyNorm_eq_zero_iff hA_pos hα hβ hν _ _ _).mp
    (le_antisymm hstab (memoryEnergyNorm_nonneg _ _ _ _ _ _ _))
  exact ⟨sub_eq_zero.mp hu, fun i ↦ sub_eq_zero.mp (congrFun hv i),
    fun j ↦ sub_eq_zero.mp (congrFun hw j)⟩

/-- Uniqueness of solutions of the local Cauchy system when `H` is complete and `A` is strictly
positive. -/
theorem local_cauchy_solution_unique_of_isStrictlyPositive [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : IsStrictlyPositive A) {m l : ℕ} {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₀ : H} {f u₁ u₂ : ℝ → H} {v₁ v₂ : Fin m → ℝ → H} {w₁ w₂ : Fin l → ℝ → H}
    (hsol₁ : IsLocalCauchySolution A α μ β ν u₀ f u₁ v₁ w₁)
    (hsol₂ : IsLocalCauchySolution A α μ β ν u₀ f u₂ v₂ w₂) {t : ℝ} (ht : 0 ≤ t) :
    u₁ t = u₂ t ∧ (∀ i, v₁ i t = v₂ i t) ∧ ∀ j, w₁ j t = w₂ j t := by
  obtain ⟨_, c, hc, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hA
  refine local_cauchy_solution_unique (isPositive_of_isStrictlyPositive hA) (fun x hx ↦ ?_)
    hα hμ hβ hν hsol₁ hsol₂ ht
  rw [real_inner_comm]
  exact (mul_pos hc (pow_pos (norm_pos_iff.mpr hx) 2)).trans_le (by simpa using hcoer x)

/-- Uniqueness on `[0, ∞)` for the nonlocal Volterra Cauchy problem with sum-of-exponentials
kernels on a complete Hilbert space. -/
theorem volterra_cauchy_solution_expSumKernel_unique [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : A.IsPositive) (hA_pos : ∀ x : H, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) {m l : ℕ}
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₀ : H} {f u₁ u₂ : ℝ → H}
    (h₁ : IsVolterraCauchySolution A (expSumKernel α μ) (expSumKernel β ν) u₀ f u₁)
    (h₂ : IsVolterraCauchySolution A (expSumKernel α μ) (expSumKernel β ν) u₀ f u₂)
    {t : ℝ} (ht : 0 ≤ t) : u₁ t = u₂ t :=
  (local_cauchy_solution_unique hA hA_pos hα hμ hβ hν
    ((isVolterraCauchySolution_expSumKernel_iff A α μ β ν u₀ f u₁).mp h₁)
    ((isVolterraCauchySolution_expSumKernel_iff A α μ β ν u₀ f u₂).mp h₂) ht).1

private def localSystemGenerator (A : H →L[ℝ] H) {m l : ℕ}
    (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) :
    (H × (Fin m → H) × (Fin l → H)) →L[ℝ] (H × (Fin m → H) × (Fin l → H)) :=
  let pu := ContinuousLinearMap.fst ℝ H ((Fin m → H) × (Fin l → H))
  let pvw := ContinuousLinearMap.snd ℝ H ((Fin m → H) × (Fin l → H))
  let pv : Fin m → (H × (Fin m → H) × (Fin l → H)) →L[ℝ] H := fun i ↦
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Fin m → H) (Fin l → H)).comp pvw)
  let pw : Fin l → (H × (Fin m → H) × (Fin l → H)) →L[ℝ] H := fun j ↦
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℝ (Fin m → H) (Fin l → H)).comp pvw)
  let Lu := -((∑ j, β j) • pu) - A.comp pu + (∑ j, (β j * ν j) • pw j) -
    ∑ i, α i • (A.comp (pv i))
  Lu.prod ((ContinuousLinearMap.pi fun i ↦ pu - μ i • pv i).prod
    (ContinuousLinearMap.pi fun j ↦ pu - ν j • pw j))

private theorem localSystemGenerator_apply (A : H →L[ℝ] H) {m l : ℕ}
    (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (z : H × (Fin m → H) × (Fin l → H)) :
    localSystemGenerator A α μ β ν z =
      (-((∑ j, β j) • z.1) - A z.1 + (∑ j, (β j * ν j) • z.2.2 j) - ∑ i, α i • A (z.2.1 i),
        (fun i ↦ z.1 - μ i • z.2.1 i, fun j ↦ z.1 - ν j • z.2.2 j)) := by
  ext <;> simp [localSystemGenerator]

/-- **Global existence and uniqueness of trajectories of the local evolution system**: on a complete
Hilbert space `H` with continuous forcing `f : ℝ → H`, there exists a unique global trajectory
`z : ℝ → H × (Fin m → H) × (Fin l → H)` satisfying `z 0 = (u₀, 0, 0)` and the local evolution ODEs
at every `t : ℝ`. -/
theorem existsUnique_global_local_system [CompleteSpace H] (A : H →L[ℝ] H) {m l : ℕ}
    (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (u₀ : H) {f : ℝ → H} (hf : Continuous f) :
    ∃! z : ℝ → H × (Fin m → H) × (Fin l → H),
      z 0 = (u₀, (0, 0)) ∧
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ (z s).1)
          (f t - (∑ j, β j) • (z t).1 - A (z t).1 + (∑ j, (β j * ν j) • (z t).2.2 j) -
            ∑ i, α i • A ((z t).2.1 i)) t ∧
        (∀ i, HasDerivAt (fun s ↦ (z s).2.1 i) ((z t).1 - μ i • (z t).2.1 i) t) ∧
        ∀ j, HasDerivAt (fun s ↦ (z s).2.2 j) ((z t).1 - ν j • (z t).2.2 j) t := by
  let F : ℝ → H × (Fin m → H) × (Fin l → H) := fun t ↦ (f t, (0, 0))
  have hF : Continuous F := hf.prodMk (continuous_const.prodMk continuous_const)
  obtain ⟨z, ⟨hz0, hz_deriv⟩, huniq⟩ :=
    (localSystemGenerator A α μ β ν).existsUnique_hasDerivAt_add hF (u₀, (0, 0)) 0
  have hiff (y : ℝ → H × (Fin m → H) × (Fin l → H)) (t : ℝ) :
      HasDerivAt y (localSystemGenerator A α μ β ν (y t) + F t) t ↔
        HasDerivAt (fun s ↦ (y s).1)
          (f t - (∑ j, β j) • (y t).1 - A (y t).1 + (∑ j, (β j * ν j) • (y t).2.2 j) -
            ∑ i, α i • A ((y t).2.1 i)) t ∧
        (∀ i, HasDerivAt (fun s ↦ (y s).2.1 i) ((y t).1 - μ i • (y t).2.1 i) t) ∧
        ∀ j, HasDerivAt (fun s ↦ (y s).2.2 j) ((y t).1 - ν j • (y t).2.2 j) t := by
    have hrhs : localSystemGenerator A α μ β ν (y t) + F t =
        (f t - (∑ j, β j) • (y t).1 - A (y t).1 + (∑ j, (β j * ν j) • (y t).2.2 j) -
          ∑ i, α i • A ((y t).2.1 i),
          (fun i ↦ (y t).1 - μ i • (y t).2.1 i, fun j ↦ (y t).1 - ν j • (y t).2.2 j)) := by
      rw [localSystemGenerator_apply]; ext <;> [ (dsimp [F]; abel); simp [F]; simp [F] ]
    rw [hrhs]
    exact ⟨fun hy ↦ ⟨hy.fst, hasDerivAt_pi.mp hy.snd.fst, hasDerivAt_pi.mp hy.snd.snd⟩,
      fun ⟨hy1, hy2, hy3⟩ ↦ hy1.prodMk ((hasDerivAt_pi.mpr hy2).prodMk (hasDerivAt_pi.mpr hy3))⟩
  exact ⟨z, ⟨hz0, fun t ↦ (hiff z t).mp (hz_deriv t)⟩,
    fun y ⟨hy0, hy_deriv⟩ ↦ huniq y ⟨hy0, fun t ↦ (hiff y t).mpr (hy_deriv t)⟩⟩

/-- **Global existence of a classical solution of the local Cauchy system** on any complete Hilbert
space `H` with continuous forcing `f : ℝ → H`. -/
theorem exists_isLocalCauchySolution [CompleteSpace H] (A : H →L[ℝ] H) {m l : ℕ}
    (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (u₀ : H) {f : ℝ → H} (hf : Continuous f) :
    ∃ (u : ℝ → H) (v : Fin m → ℝ → H) (w : Fin l → ℝ → H),
      IsLocalCauchySolution A α μ β ν u₀ f u v w := by
  obtain ⟨z, ⟨hz0, hz_deriv⟩, _⟩ := existsUnique_global_local_system A α μ β ν u₀ hf
  exact ⟨fun t ↦ (z t).1, fun i t ↦ (z t).2.1 i, fun j t ↦ (z t).2.2 j,
    IsLocalCauchySolution.of_hasDerivAt (fun t ↦ (hz_deriv t).1) (fun i t ↦ (hz_deriv t).2.1 i)
      (fun j t ↦ (hz_deriv t).2.2 j) (congrArg Prod.fst hz0)
      (fun i ↦ congrFun (congrArg (Prod.fst ∘ Prod.snd) hz0) i)
      (fun j ↦ congrFun (congrArg (Prod.snd ∘ Prod.snd) hz0) j)⟩

/-- **Global existence of a classical solution of the nonlocal Volterra Cauchy problem** with
sum-of-exponentials kernels on any complete Hilbert space `H` with continuous forcing `f`. -/
theorem exists_isVolterraCauchySolution_expSumKernel [CompleteSpace H] (A : H →L[ℝ] H) {m l : ℕ}
    (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (u₀ : H) {f : ℝ → H} (hf : Continuous f) :
    ∃ u : ℝ → H, IsVolterraCauchySolution A (expSumKernel α μ) (expSumKernel β ν) u₀ f u := by
  obtain ⟨u, _, _, hsol⟩ := exists_isLocalCauchySolution A α μ β ν u₀ hf
  exact ⟨u, hsol.isVolterraCauchySolution⟩

/-- Concrete infinite-dimensional witness inhabiting `OperatorHilbertSpace A`,
`IsLocalCauchySolution`, `IsVolterraCauchySolution`, and `local_cauchy_stability` simultaneously on
a complete real Hilbert space with an infinite orthonormal family and a non-scalar strictly positive
operator `A`. -/
theorem exists_infiniteDimensional_local_cauchy_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (e : ℕ → E) (A : E →L[ℝ] E) (_ : Fact (IsStrictlyPositive A))
      (α μ : Fin 1 → ℝ) (β ν : Fin 1 → ℝ)
      (u₀ : E) (f u : ℝ → E) (v w : Fin 1 → ℝ → E),
      Orthonormal ℝ e ∧ (∀ c : ℝ, A ≠ c • 1) ∧ u₀ ≠ 0 ∧
      ‖OperatorHilbertSpace.ofVec (D := A) u₀‖ = Real.sqrt 7 ∧
      (∀ i, 0 < α i) ∧ (∀ i, 0 < μ i) ∧ (∀ j, 0 < β j) ∧ (∀ j, 0 < ν j) ∧
      IsLocalCauchySolution A α μ β ν u₀ f u v w ∧
      IsVolterraCauchySolution A (expSumKernel α μ) (expSumKernel β ν) u₀ f u ∧
      ∀ t ≥ 0, memoryEnergyNorm A α β ν (u t) (fun i ↦ v i t) (fun j ↦ w j t) ≤
        ‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖ := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let b : HilbertBasis ℕ ℝ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  let P : E →L[ℝ] E := InnerProductSpace.rankOne ℝ (b 0) (b 0)
  let A : E →L[ℝ] E := (2 : ℝ) • 1 + (5 : ℝ) • P
  have hP_pos : P.IsPositive := InnerProductSpace.isPositive_rankOne_self (b 0)
  have hA_pos : A.IsPositive :=
    (ContinuousLinearMap.isPositive_one.smul_of_nonneg (by norm_num)).add
      (hP_pos.smul_of_nonneg (by norm_num))
  have hA_sp : IsStrictlyPositive A := by
    refine ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
      ⟨hA_pos.isSelfAdjoint, 2, by norm_num, fun x ↦ ?_⟩
    have hPx : 0 ≤ ⟪x, P x⟫_ℝ := hP_pos.inner_nonneg_right x
    have hexp : ⟪x, A x⟫_ℝ = 2 * ‖x‖ ^ 2 + 5 * ⟪x, P x⟫_ℝ := by
      change ⟪x, (2 : ℝ) • x + (5 : ℝ) • P x⟫_ℝ = _
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [RCLike.re_to_real, hexp]
    linarith
  let hA_fact : Fact (IsStrictlyPositive A) := ⟨hA_sp⟩
  have hb00 : ⟪b 0, b 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  have hb01 : ⟪b 0, b 1⟫_ℝ = 0 := by
    simpa using orthonormal_iff_ite.mp b.orthonormal 0 1
  have hb11 : ⟪b 1, b 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
  have hAb0 : ⟪A (b 0), b 0⟫_ℝ = 7 := by
    change ⟪(2 : ℝ) • b 0 + (5 : ℝ) • P (b 0), b 0⟫_ℝ = 7
    simp only [P, InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hb00]
    norm_num
  have hnonscalar : ∀ c : ℝ, A ≠ c • 1 := by
    intro c hc
    have hc0 : ⟪A (b 0), b 0⟫_ℝ = c := by
      rw [hc]
      change ⟪c • b 0, b 0⟫_ℝ = c
      rw [inner_smul_left, RCLike.conj_to_real, hb00, mul_one]
    have hc1 : ⟪A (b 1), b 1⟫_ℝ = c := by
      rw [hc]
      change ⟪c • b 1, b 1⟫_ℝ = c
      rw [inner_smul_left, RCLike.conj_to_real, hb11, mul_one]
    have hAb1 : ⟪A (b 1), b 1⟫_ℝ = 2 := by
      change ⟪(2 : ℝ) • b 1 + (5 : ℝ) • P (b 1), b 1⟫_ℝ = 2
      simp only [P, InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, hb11, hb01]
      norm_num
    linarith
  have hu₀_ne : b 0 ≠ 0 := b.orthonormal.ne_zero 0
  have hnorm_u₀ : ‖OperatorHilbertSpace.ofVec (D := A) (b 0)‖ = Real.sqrt 7 := by
    rw [OperatorHilbertSpace.norm_eq_sqrt_inner, OperatorHilbertSpace.toVec_ofVec, hAb0]
  let α : Fin 1 → ℝ := fun _ ↦ 3
  let μ : Fin 1 → ℝ := fun _ ↦ 1
  let β : Fin 1 → ℝ := fun _ ↦ 2
  let ν : Fin 1 → ℝ := fun _ ↦ 4
  let f : ℝ → E := fun t ↦ Real.exp (-t) • b 0
  have hf_cont : Continuous f := (Real.continuous_exp.comp continuous_neg).smul continuous_const
  obtain ⟨u, v, w, hsol⟩ := exists_isLocalCauchySolution A α μ β ν (b 0) hf_cont
  refine ⟨E, inferInstance, inferInstance, inferInstance, b, A, hA_fact, α, μ, β, ν,
    b 0, f, u, v, w, b.orthonormal, hnonscalar, hu₀_ne, hnorm_u₀,
    fun _ ↦ by norm_num [α], fun _ ↦ by norm_num [μ],
    fun _ ↦ by norm_num [β], fun _ ↦ by norm_num [ν],
    hsol, hsol.isVolterraCauchySolution, fun t ht ↦ ?_⟩
  exact local_cauchy_stability_of_continuous hA_pos
    (fun _ ↦ by norm_num [α]) (fun _ ↦ by norm_num [μ])
    (fun _ ↦ by norm_num [β]) (fun _ ↦ by norm_num [ν]) hsol ht hf_cont.continuousOn

end EnergyAndStability

end Papers.arxiv_2111_14090
