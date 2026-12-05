module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Wu, Changbo Chen, "A Companion
   Curve Tracing Method for Rank-deficient Polynomial Systems", arXiv:2101.12453v1,
   https://arxiv.org/abs/2101.12453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Shared Core Definitions for Companion Curve Tracing

Canonical definitions and basic calculus/algebraic APIs for the formalization of
Wenyuan Wu and Changbo Chen, *"A Companion Curve Tracing Method for Rank-deficient Polynomial
Systems"* (`arXiv:2101.12453v1`):

- Real and complex affine varieties `realVariety`, `complexVariety` over `TauCeti.affineZeroLocus`
  and `EuclideanSpace ℝ (Fin n)`.
- Rank-deficiency predicates (`IsFullRowRankAt`, `HasNullityGeTwo`).
- The distance minimization program `distProgram`, unconstrained penalty objective `penaltyMu`,
  Tikhonov objective `tikhonovObj`, and critical-point map `criticalMap` (Eq. (2.3)).
-/

public section

noncomputable section

open MvPolynomial Set
open scoped BigOperators ContDiff InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2101_12453

section Varieties

variable {n k : ℕ}

/-- Evaluation of a real multivariate polynomial at a point of `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def evalPoly (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval x.ofLp p

theorem evalPoly_def (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly p x = MvPolynomial.eval x.ofLp p :=
  rfl

@[simp]
theorem evalPoly_toLp (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    evalPoly p (WithLp.toLp 2 v) = MvPolynomial.eval v p :=
  rfl

/-- Evaluation of a polynomial system `f : Fin k → MvPolynomial (Fin n) ℝ` in Euclidean space. -/
@[expose] def evalSys (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => evalPoly (f i) x

theorem evalSys_def (f : Fin k → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalSys f x = WithLp.toLp 2 fun i => evalPoly (f i) x :=
  rfl

@[simp]
theorem evalSys_apply (f : Fin k → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin k) :
    evalSys f x i = evalPoly (f i) x :=
  rfl

theorem norm_sq_evalSys (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖evalSys f x‖ ^ 2 = ∑ i : Fin k, evalPoly (f i) x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

theorem contDiff_evalPoly (p : MvPolynomial (Fin n) ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (evalPoly p) := by
  have h : evalPoly p = ((fun g : Unit → ℝ => g ()) ∘
      (fun y : Fin n → ℝ => fun _ : Unit => MvPolynomial.eval y p)) ∘
      (EuclideanSpace.equiv (Fin n) ℝ) := rfl
  rw [h]
  have h1 : ContDiff ℝ r (fun y : Fin n → ℝ => fun _ : Unit => MvPolynomial.eval y p) :=
    (TauCeti.analyticOnNhd_eval_family (fun _ : Unit => p)).contDiff.of_le le_top
  have hproj : ContDiff ℝ r (fun g : Unit → ℝ => g ()) :=
    ((ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).contDiff).of_le le_top
  exact (hproj.comp h1).comp ((EuclideanSpace.equiv (Fin n) ℝ).contDiff.of_le le_top)

theorem differentiable_evalPoly (p : MvPolynomial (Fin n) ℝ) :
    Differentiable ℝ (evalPoly p) :=
  (contDiff_evalPoly p 1).differentiable one_ne_zero

theorem continuous_evalPoly (p : MvPolynomial (Fin n) ℝ) :
    Continuous (evalPoly p) :=
  (contDiff_evalPoly p 0).continuous

theorem hasFDerivAt_evalPoly (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (evalPoly p)
      (∑ j : Fin n, evalPoly (pderiv j p) x •
        ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).comp
          (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)) x := by
  have h := (MvPolynomial.hasFDerivAt_eval p x.ofLp).comp x
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.hasFDerivAt
  have hcomp : ((fun y : Fin n → ℝ => MvPolynomial.eval y p) ∘ WithLp.ofLp) = evalPoly p := rfl
  rw [hcomp] at h
  have hd : ((∑ j : Fin n, MvPolynomial.eval x.ofLp (pderiv j p) •
      (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap) =
      ∑ j : Fin n, evalPoly (pderiv j p) x •
        ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).comp
          (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap) := by
    ext v
    simp [evalPoly_def]
  exact hd ▸ h

theorem fderiv_evalPoly_apply (p : MvPolynomial (Fin n) ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (evalPoly p) x v = ∑ j : Fin n, evalPoly (pderiv j p) x * v j := by
  rw [(hasFDerivAt_evalPoly p x).fderiv]
  simp

theorem hasGradientAt_evalPoly (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (evalPoly p)
      (WithLp.toLp 2 fun j => evalPoly (pderiv j p) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : (∑ j : Fin n, evalPoly (pderiv j p) x •
      ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (WithLp.toLp 2 fun j => evalPoly (pderiv j p) x) := by
    ext v
    simp only [FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl
  exact hd ▸ hasFDerivAt_evalPoly p x

theorem gradient_evalPoly_apply (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∇ (evalPoly p) x) j = evalPoly (pderiv j p) x := by
  have h := (hasGradientAt_evalPoly p x).gradient
  exact congrFun (congrArg WithLp.ofLp h) j

theorem contDiff_evalSys (f : Fin k → MvPolynomial (Fin n) ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (evalSys f) := by
  have h : evalSys f = (EuclideanSpace.equiv (Fin k) ℝ).symm ∘
      (fun x i => evalPoly (f i) x) := rfl
  rw [h]
  exact (EuclideanSpace.equiv (Fin k) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i => contDiff_evalPoly (f i) r)

theorem continuous_evalSys (f : Fin k → MvPolynomial (Fin n) ℝ) :
    Continuous (evalSys f) :=
  (contDiff_evalSys f 0).continuous

/-- The real affine algebraic variety `V_ℝ(f)` inside `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def realVariety (f : Fin k → MvPolynomial (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x.ofLp ∈ TauCeti.affineZeroLocus f}

theorem realVariety_def (f : Fin k → MvPolynomial (Fin n) ℝ) :
    realVariety f = {x | x.ofLp ∈ TauCeti.affineZeroLocus f} :=
  rfl

@[simp]
theorem mem_realVariety_iff (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ realVariety f ↔ ∀ i : Fin k, evalPoly (f i) x = 0 := by
  simp [realVariety, TauCeti.mem_affineZeroLocus, evalPoly]

theorem mem_realVariety_iff_evalSys (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ realVariety f ↔ evalSys f x = 0 := by
  rw [mem_realVariety_iff]
  constructor
  · intro h
    ext i
    simp [h i]
  · intro h i
    have hi := congrFun (congrArg WithLp.ofLp h) i
    simpa using hi

theorem isClosed_realVariety (f : Fin k → MvPolynomial (Fin n) ℝ) :
    IsClosed (realVariety f) := by
  have hpre : realVariety f =
      (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' TauCeti.affineZeroLocus f := rfl
  rw [hpre]
  exact (TauCeti.isClosed_affineZeroLocus f).preimage
    (EuclideanSpace.equiv (Fin n) ℝ).continuous

/-- Complexification of a real polynomial family. -/
@[expose] def complexSys (f : Fin k → MvPolynomial (Fin n) ℝ) :
    Fin k → MvPolynomial (Fin n) ℂ :=
  fun i => MvPolynomial.map (algebraMap ℝ ℂ) (f i)

theorem complexSys_def (f : Fin k → MvPolynomial (Fin n) ℝ) :
    complexSys f = fun i => MvPolynomial.map (algebraMap ℝ ℂ) (f i) :=
  rfl

@[simp]
theorem complexSys_apply (f : Fin k → MvPolynomial (Fin n) ℝ) (i : Fin k) :
    complexSys f i = MvPolynomial.map (algebraMap ℝ ℂ) (f i) :=
  rfl

/-- The complex affine variety `V_ℂ(f)` in `Fin n → ℂ`. -/
@[expose] def complexVariety (f : Fin k → MvPolynomial (Fin n) ℝ) : Set (Fin n → ℂ) :=
  TauCeti.affineZeroLocus (complexSys f)

theorem complexVariety_def (f : Fin k → MvPolynomial (Fin n) ℝ) :
    complexVariety f = TauCeti.affineZeroLocus (complexSys f) :=
  rfl

@[simp]
theorem mem_complexVariety_iff (f : Fin k → MvPolynomial (Fin n) ℝ) (z : Fin n → ℂ) :
    z ∈ complexVariety f ↔ ∀ i : Fin k, MvPolynomial.eval z (complexSys f i) = 0 :=
  TauCeti.mem_affineZeroLocus

theorem ofReal_mem_complexVariety_iff (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (fun j => (x j : ℂ)) ∈ complexVariety f ↔ x ∈ realVariety f := by
  simp only [mem_complexVariety_iff, mem_realVariety_iff, complexSys_apply, evalPoly_def]
  refine forall_congr' fun i => ?_
  have heq : MvPolynomial.eval (fun j => (x.ofLp j : ℂ))
      (MvPolynomial.map (algebraMap ℝ ℂ) (f i)) =
      (MvPolynomial.eval x.ofLp (f i) : ℂ) := by
    rw [MvPolynomial.eval_map]
    induction (f i) using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
        rw [MvPolynomial.eval₂_add, MvPolynomial.eval_add, Complex.ofReal_add, hp, hq]
    | mul_X p j hp =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval_mul,
          MvPolynomial.eval_X, Complex.ofReal_mul, hp]
  change MvPolynomial.eval (fun j => (x.ofLp j : ℂ))
    (MvPolynomial.map (algebraMap ℝ ℂ) (f i)) = 0 ↔ MvPolynomial.eval x.ofLp (f i) = 0
  rw [heq]
  exact Complex.ofReal_eq_zero

end Varieties

section RankDeficiency

variable {n k : ℕ}

/-- Full row rank of `Jac_f(x)` (`Surjective (jacobiMatrixAt f x).mulVec`). -/
@[expose] def IsFullRowRankAt (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Function.Surjective (TauCeti.jacobiMatrixAt f x.ofLp).mulVec

theorem isFullRowRankAt_def (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsFullRowRankAt f x =
      Function.Surjective (TauCeti.jacobiMatrixAt f x.ofLp).mulVec :=
  rfl

/-- Rank-deficiency for curves (`nullity(Jac_f(x)) ≥ 2`, cf. Sections 1 and 7). -/
@[expose] def HasNullityGeTwo (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  2 ≤ Module.finrank ℝ (LinearMap.ker (TauCeti.jacobiMatrixAt f x.ofLp).mulVecLin)

theorem hasNullityGeTwo_def (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasNullityGeTwo f x =
      (2 ≤ Module.finrank ℝ (LinearMap.ker (TauCeti.jacobiMatrixAt f x.ofLp).mulVecLin)) :=
  rfl

/-- Any system with `k + 2 ≤ n` has Jacobian nullity at least `2` everywhere. -/
theorem hasNullityGeTwo_of_add_two_le (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hnk : k + 2 ≤ n) :
    HasNullityGeTwo f x := by
  rw [hasNullityGeTwo_def]
  set T := (TauCeti.jacobiMatrixAt f x.ofLp).mulVecLin
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hdom : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have hcod : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
  have hrle : Module.finrank ℝ (LinearMap.range T) ≤ k := by
    simpa [hcod] using Submodule.finrank_le (LinearMap.range T)
  omega

/-- A `1`-equation system (`k = 1`) in `n ≥ 2` variables has nullity `≥ 2` at critical points. -/
theorem hasNullityGeTwo_of_not_isFullRowRankAt_one (f : Fin 1 → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n) (hnot : ¬ IsFullRowRankAt f x) :
    HasNullityGeTwo f x := by
  rw [hasNullityGeTwo_def]
  set T := (TauCeti.jacobiMatrixAt f x.ofLp).mulVecLin
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hdom : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have hlt : LinearMap.range T < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => hnot ?_
    intro y
    have hy : y ∈ LinearMap.range T := htop ▸ Submodule.mem_top
    exact hy
  have hrank : Module.finrank ℝ (LinearMap.range T) = 0 := by
    have hlt' : Module.finrank ℝ (LinearMap.range T) < 1 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_lt_finrank_of_lt hlt
    omega
  omega

end RankDeficiency

section PenaltyAndCriticalMap

variable {n k : ℕ}

/-- Squared Euclidean distance `‖x - a‖²` in `EuclideanSpace ℝ (Fin n)` (Eq. (2.1)). -/
@[expose] def distSq (a x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - a‖ ^ 2

theorem distSq_def (a x : EuclideanSpace ℝ (Fin n)) :
    distSq a x = ‖x - a‖ ^ 2 :=
  rfl

theorem distSq_eq_sum (a x : EuclideanSpace ℝ (Fin n)) :
    distSq a x = ∑ i : Fin n, (x i - a i) ^ 2 := by
  rw [distSq, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

theorem contDiff_distSq (a : EuclideanSpace ℝ (Fin n)) (r : WithTop ℕ∞) :
    ContDiff ℝ r (distSq a) := by
  have h : distSq a = fun x => ‖x - a‖ ^ 2 := rfl
  rw [h]
  exact ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const)

theorem hasFDerivAt_distSq (a x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (distSq a) (2 • ((InnerProductSpace.toDual ℝ _) (x - a))) x := by
  have h := ((hasFDerivAt_id x).sub_const a).norm_sq
  have hf : (fun y => ‖id y - a‖ ^ 2) = distSq a := rfl
  have hd : (2 • (innerSL ℝ (id x - a)).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) =
      2 • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (x - a)) := by
    ext v
    simp [two_smul]
  rw [hf] at h
  exact hd ▸ h

theorem hasGradientAt_distSq (a x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (distSq a) ((2 : ℝ) • (x - a)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa [two_smul] using hasFDerivAt_distSq a x

/-- Distance minimization program Eq. (2.1) on `V_ℝ(f)`. -/
@[expose] def distProgram (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin k) Empty where
  obj := distSq a
  eqCon i x := evalPoly (f i) x
  ineqCon := isEmptyElim

@[simp]
theorem distProgram_feasibleSet (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    (distProgram f a).feasibleSet = realVariety f := by
  ext x
  rw [Optimization.NonlinearProgram.feasibleSet_def]
  simp [distProgram, mem_realVariety_iff]

@[simp]
theorem distProgram_obj (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a x : EuclideanSpace ℝ (Fin n)) :
    (distProgram f a).obj x = distSq a x :=
  rfl

/-- Penalty function `μ(x) = (β ∑ f_i(x)² + ‖x - a‖²) / 2` (Eq. (2.2)). -/
@[expose] def penaltyMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (β * ‖evalSys f x‖ ^ 2 + ‖x - a‖ ^ 2) / 2

theorem penaltyMu_def (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    penaltyMu f a β x = (β * ‖evalSys f x‖ ^ 2 + ‖x - a‖ ^ 2) / 2 :=
  rfl

theorem penaltyMu_eq (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    penaltyMu f a β x = (β * ∑ i : Fin k, evalPoly (f i) x ^ 2 + distSq a x) / 2 := by
  rw [penaltyMu_def, norm_sq_evalSys, distSq_def]

theorem contDiff_penaltyMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (penaltyMu f a β) := by
  have h : penaltyMu f a β = fun x =>
      (β * ‖evalSys f x‖ ^ 2 + ‖x - a‖ ^ 2) / 2 := rfl
  rw [h]
  exact (((contDiff_const (c := β)).mul (ContDiff.norm_sq ℝ (contDiff_evalSys f r))).add
    (ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const))).div_const 2

theorem continuous_penaltyMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    Continuous (penaltyMu f a β) :=
  (contDiff_penaltyMu f a β 0).continuous

theorem differentiable_penaltyMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    Differentiable ℝ (penaltyMu f a β) :=
  (contDiff_penaltyMu f a β 1).differentiable one_ne_zero

/-- Tikhonov regularization objective `((∑ f_i(x)²) + t ‖x - a‖²) / 2` (Eq. (2.6)). -/
@[expose] def tikhonovObj (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖evalSys f x‖ ^ 2 + t * ‖x - a‖ ^ 2) / 2

theorem tikhonovObj_def (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovObj f a t x = (‖evalSys f x‖ ^ 2 + t * ‖x - a‖ ^ 2) / 2 :=
  rfl

theorem penaltyMu_eq_mul_tikhonovObj (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : β ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    penaltyMu f a β x = β * tikhonovObj f a β⁻¹ x := by
  rw [penaltyMu_def, tikhonovObj_def]
  field_simp [hβ]

/-- Polynomial expression for `Jac_f^T · f` as an `n`-tuple of polynomials. -/
@[expose] def jacTransposeMulPoly (f : Fin k → MvPolynomial (Fin n) ℝ) :
    Fin n → MvPolynomial (Fin n) ℝ :=
  fun j => ∑ i : Fin k, MvPolynomial.pderiv j (f i) * f i

theorem jacTransposeMulPoly_def (f : Fin k → MvPolynomial (Fin n) ℝ) (j : Fin n) :
    jacTransposeMulPoly f j = ∑ i : Fin k, MvPolynomial.pderiv j (f i) * f i :=
  rfl

/-- Evaluation of `Jac_f^T · f(x)` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def jacTransposeMul (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((TauCeti.jacobiMatrixAt f x.ofLp)ᵀ *ᵥ fun i => evalPoly (f i) x)

theorem jacTransposeMul_def (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    jacTransposeMul f x =
      WithLp.toLp 2 ((TauCeti.jacobiMatrixAt f x.ofLp)ᵀ *ᵥ fun i => evalPoly (f i) x) :=
  rfl

@[simp]
theorem jacTransposeMul_apply (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    jacTransposeMul f x j = ∑ i : Fin k, evalPoly (pderiv j (f i)) x * evalPoly (f i) x := by
  simp [jacTransposeMul, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, evalPoly_def]

theorem jacTransposeMul_eq_eval_poly (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    jacTransposeMul f x j = evalPoly (jacTransposeMulPoly f j) x := by
  simp [jacTransposeMul_apply, jacTransposeMulPoly_def, evalPoly_def]

theorem hasGradientAt_penaltyMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (penaltyMu f a β) (x - a + β • jacTransposeMul f x) x := by
  have hterm : ∀ i : Fin k, HasFDerivAt (fun y => evalPoly (f i) y ^ 2)
      ((2 * evalPoly (f i) x) • fderiv ℝ (evalPoly (f i)) x) x := fun i => by
    have hfi : HasFDerivAt (evalPoly (f i)) (fderiv ℝ (evalPoly (f i)) x) x :=
      (differentiable_evalPoly (f i) x).hasFDerivAt
    simpa [pow_one, mul_comm] using hfi.pow 2
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) => hterm i
  have htot := ((hsum.const_mul β).add (hasFDerivAt_distSq a x)).const_mul (2 : ℝ)⁻¹
  have hf : (fun y => (2 : ℝ)⁻¹ * ((fun y => β * (∑ i : Fin k, fun y =>
      evalPoly (f i) y ^ 2) y) y + distSq a y)) = penaltyMu f a β := by
    ext y
    simp [penaltyMu_eq, div_eq_inv_mul]
  have hd : ((2 : ℝ)⁻¹ • (β • ∑ i : Fin k, (2 * evalPoly (f i) x) •
      fderiv ℝ (evalPoly (f i)) x +
      2 • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (x - a))) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (x - a + β • jacTransposeMul f x) := by
    ext v
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      jacTransposeMul_apply, fderiv_evalPoly_apply, Finset.mul_sum, two_smul, mul_add]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsum_j : (∑ i : Fin k, (2 : ℝ)⁻¹ * (β * (2 * evalPoly (f i) x *
        (evalPoly (pderiv j (f i)) x * v.ofLp j)))) =
        ∑ i : Fin k, v.ofLp j * (β * (evalPoly (pderiv j (f i)) x * evalPoly (f i) x)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_j]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (fun y => (2 : ℝ)⁻¹ * ((fun y => β * (∑ i : Fin k, fun y =>
      evalPoly (f i) y ^ 2) y) y + distSq a y)) _ x at htot
  rw [hf] at htot
  exact hd ▸ htot

theorem gradient_penaltyMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (penaltyMu f a β) x = x - a + β • jacTransposeMul f x :=
  (hasGradientAt_penaltyMu f a β x).gradient

/-- Smooth critical-point map `M(x) = x + β · Jac_f(x)^T · f(x)` (Eq. (2.3)). -/
@[expose] def criticalMap (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + β • jacTransposeMul f x

theorem criticalMap_def (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    criticalMap f β x = x + β • jacTransposeMul f x :=
  rfl

/-- Polynomial system for `x - a + β · Jac_f^T · f = 0` (Eq. (2.3)). -/
@[expose] def criticalSys (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ) (a : Fin n → ℝ) :
    Fin n → MvPolynomial (Fin n) ℝ :=
  fun j => MvPolynomial.X j - MvPolynomial.C (a j) +
    MvPolynomial.C β * jacTransposeMulPoly f j

theorem criticalSys_def (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ) (a : Fin n → ℝ)
    (j : Fin n) :
    criticalSys f β a j = MvPolynomial.X j - MvPolynomial.C (a j) +
      MvPolynomial.C β * jacTransposeMulPoly f j :=
  rfl

theorem criticalMap_eq_iff (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ)
    (a x : EuclideanSpace ℝ (Fin n)) :
    criticalMap f β x = a ↔ x.ofLp ∈ TauCeti.affineZeroLocus (criticalSys f β a.ofLp) := by
  rw [TauCeti.mem_affineZeroLocus]
  constructor
  · intro h j
    have hj := congrFun (congrArg WithLp.ofLp h) j
    simp only [criticalMap_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      jacTransposeMul_eq_eval_poly, evalPoly_def] at hj
    simp only [criticalSys_def, map_add, map_sub, map_mul, eval_X, eval_C]
    linarith
  · intro h
    ext j
    have hj := h j
    simp only [criticalSys_def, map_add, map_sub, map_mul, eval_X, eval_C] at hj
    simp only [criticalMap_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      jacTransposeMul_eq_eval_poly, evalPoly_def]
    linarith

theorem contDiff_criticalMap (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ)
    (r : WithTop ℕ∞) :
    ContDiff ℝ r (criticalMap f β) := by
  have hjac : jacTransposeMul f = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
      (fun x j => evalPoly (jacTransposeMulPoly f j) x) := by
    ext x j
    exact jacTransposeMul_eq_eval_poly f x j
  have h : criticalMap f β = fun x => x + β • jacTransposeMul f x := rfl
  rw [h, hjac]
  exact contDiff_id.add ((contDiff_const (c := β)).smul
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun j => contDiff_evalPoly (jacTransposeMulPoly f j) r)))

theorem criticalMap_eq_of_isLocalMin (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin (penaltyMu f a β) x) :
    criticalMap f β x = a := by
  have hf : fderiv ℝ (penaltyMu f a β) x = 0 := hmin.fderiv_eq_zero
  have hg : ∇ (penaltyMu f a β) x = 0 := by
    simp [gradient, hf]
  rw [gradient_penaltyMu] at hg
  rw [criticalMap_def]
  exact eq_of_sub_eq_zero (by simpa [sub_add_eq_add_sub] using hg)

end PenaltyAndCriticalMap

end Papers.arxiv_2101_12453
