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

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2101_12453.Defs
public import Papers.arxiv_2101_12453.Embeddings
public import TauCeti.Geometry.Manifold.RegularValue

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Geometry.Manifold.Sard.EqualDimension
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components

/-!
# Preliminaries on Penalty Functions, Slack Embeddings, and Regularity

Section 2 of Wenyuan Wu and Changbo Chen, *"A Companion Curve Tracing
Method for Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`): coercivity and global
minima of `penaltyMu`; equivalences with `embedProgramG`, `embedProgramH`, and `tikhonovObj`;
statement-discrepancy counterexamples and repairs for Proposition 2.1 and
Theorem 2.3; and Lemma 2.4 via Sard's theorem and semialgebraic
component finiteness.

## Main declarations

- Coercivity & critical fibers: `exists_isMin_penaltyMu`, `exists_isLocalMin_penaltyMu`,
  `criticalMap_preimage_nonempty`.
- Equivalences (Eqs. (2.2)–(2.6)): `embedProgramG_isMinOn_iff`,
  `embedProgramG_isLocalMinOn_iff`, `embedProgramH_isMinOn_iff`,
  `embedProgramH_isLocalMinOn_iff`, `tikhonovObj_isMin_iff`, `tikhonovObj_isMinOn_iff`.
- Statement discrepancies & repairs (Proposition 2.1, Theorem 2.3):
  `lemInf_counterexample_nonStrict`, `lemInf_repaired_strictLocalMin`,
  `thmEst2_counterexample_degreeIndex`, `thmEst2_repaired_lojasiewicz`,
  `lojasiewicz_variety_rate_of_penaltyMu_le`, `thmEst2_repaired_strictLocalMin_lojasiewicz`,
  `thmEst2_repaired_curve_witness`.
- Regularity (Lemma 2.4): `isRegularValue_ae_criticalMap`, `lem_regular`.

## Formalization notes

1. Proposition 2.1 fails for non-strict local minima: on
   `(X 0 ^ 2 + X 1 ^ 2 - 1) * (1 + X 0 ^ 2)`, `a = 0`, `p = (1, 0)` minimizes `distSq 0` on
   `realVariety`, yet `penaltyMu` has no local minimum in `ball p (1 / 2)` for `β > 0`.
   Repaired under `IsStrictLocalMinOn` (`lemInf_repaired_strictLocalMin`).
2. Theorem 2.3 uses the degree-index exponent `2 * I - 1`: on
   `(X 0 - X 1 ^ 2) ^ 2 + X 1 ^ 10` with `p = 0`, `sysDegreeIndex = 4`, yet for every
   `a ∈ thmEst2OpenSet` and every `criticalMap` root `p'` (`β ≥ 1`),
   `‖p' - p‖ ≥ (1 / 10) * β ^ (-1 / 19)`. Repaired via a local variety-distance Łojasiewicz
   inequality with exponent `α ≥ 1` (`thmEst2_repaired_lojasiewicz`,
   `lojasiewicz_variety_rate_of_penaltyMu_le`) and strict-minimizer growth exponent `γ ≥ 1 / 2`
   (`thmEst2_repaired_strictLocalMin_lojasiewicz`, instantiated on a rank-deficient curve via
   `thmEst2_repaired_curve_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12453

open Filter MeasureTheory MvPolynomial Set
open scoped BigOperators Manifold Topology

section Coercivity

variable {n k : ℕ}

/-- Lower bound `‖x - a‖ ^ 2 / 2 ≤ penaltyMu f a β x` when `β ≥ 0`. -/
theorem distSq_div_two_le_penaltyMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - a‖ ^ 2 / 2 ≤ penaltyMu f a β x := by
  rw [penaltyMu_def]; linarith [mul_nonneg hβ (sq_nonneg ‖evalSys f x‖)]

/-- For any polynomial system `f`, target `a`, and `β ≥ 0`, `penaltyMu f a β` attains a global
minimum on `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_isMin_penaltyMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ x : EuclideanSpace ℝ (Fin n), IsMinOn (penaltyMu f a β) Set.univ x := by
  set M : ℝ := penaltyMu f a β a
  have hM : 0 ≤ M := by simpa [M] using distSq_div_two_le_penaltyMu f a hβ a
  let R : ℝ := Real.sqrt (2 * M) + 1
  have hR_pos : 0 < R := by positivity
  have hR_sq : 2 * M < R ^ 2 := by
    nlinarith [Real.sqrt_nonneg (2 * M), Real.sq_sqrt (by linarith : 0 ≤ 2 * M),
      show Real.sqrt (2 * M) < R by simp [R]]
  obtain ⟨x, _, hxmin⟩ := (isCompact_closedBall a R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR_pos.le) (continuous_penaltyMu f a β).continuousOn
  refine ⟨x, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall a R
  · exact hxmin hy
  · have hxa : penaltyMu f a β x ≤ M := hxmin (Metric.mem_closedBall_self hR_pos.le)
    have hyR : R < ‖y - a‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hR2 : R ^ 2 < ‖y - a‖ ^ 2 := by nlinarith
    change penaltyMu f a β x ≤ penaltyMu f a β y
    linarith [distSq_div_two_le_penaltyMu f a hβ y]

/-- For any polynomial system `f`, target `a`, and `β ≥ 0`, `penaltyMu f a β` has at least one
local minimum. -/
theorem exists_isLocalMin_penaltyMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ x : EuclideanSpace ℝ (Fin n), IsLocalMin (penaltyMu f a β) x :=
  let ⟨x, hx⟩ := exists_isMin_penaltyMu f a hβ; ⟨x, hx.isLocalMin Filter.univ_mem⟩

/-- For any polynomial system `f`, target `a`, and `β ≥ 0`, the critical-map fiber
`criticalMap f β ⁻¹' {a}` is nonempty. -/
theorem criticalMap_preimage_nonempty (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    (criticalMap f β ⁻¹' {a}).Nonempty :=
  let ⟨x, hx⟩ := exists_isLocalMin_penaltyMu f a hβ
  ⟨x, criticalMap_eq_of_isLocalMin f a β hx⟩

end Coercivity

section EquivalentFormulations

open Optimization.NonlinearProgram

variable {n k : ℕ}

private def projLeft (p : EuclideanSpace ℝ (Fin n ⊕ Fin k)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ p (Sum.inl i)

private lemma projLeft_joinEuclid (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin k)) :
    projLeft (joinEuclid x w) = x := by ext i; rfl

private lemma continuous_projLeft : Continuous (projLeft (n := n) (k := k)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)).continuous)

private lemma continuous_joinEuclid {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hg : Continuous g) : Continuous (fun y ↦ joinEuclid y (g y)) := by
  rw [show (fun y ↦ joinEuclid y (g y)) = (EuclideanSpace.equiv (Fin n ⊕ Fin k) ℝ).symm ∘
      fun y z ↦ Sum.elim y.ofLp (g y).ofLp z from by funext y; ext z; rcases z with i | j <;> rfl]
  refine (EuclideanSpace.equiv (Fin n ⊕ Fin k) ℝ).symm.continuous.comp (continuous_pi ?_)
  rintro (i | j)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hg

private lemma isMinOn_iff_of_lift {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {obj : EuclideanSpace ℝ (Fin n ⊕ Fin k) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n ⊕ Fin k))}
    (lift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin k))
    (hmem : ∀ y, lift y ∈ S) (hsec : ∀ p ∈ S, p = lift (projLeft p))
    (hobj : ∀ y, obj (lift y) = F y) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn F Set.univ x ↔ IsMinOn obj S (lift x) := by
  refine ⟨fun h p hp ↦ ?_, fun h y _ ↦ ?_⟩
  · change obj (lift x) ≤ obj p; rw [hsec p hp, hobj, hobj]; exact h (Set.mem_univ _)
  · change F x ≤ F y; rw [← hobj x, ← hobj y]; exact h (hmem y)

private lemma isLocalMin_iff_of_lift {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {obj : EuclideanSpace ℝ (Fin n ⊕ Fin k) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n ⊕ Fin k))}
    (lift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin k))
    (hlift : Continuous lift) (hleft : ∀ y, projLeft (lift y) = y)
    (hmem : ∀ y, lift y ∈ S) (hsec : ∀ p ∈ S, p = lift (projLeft p))
    (hobj : ∀ y, obj (lift y) = F y) (x : EuclideanSpace ℝ (Fin n)) :
    IsLocalMin F x ↔ IsLocalMinOn obj S (lift x) := by
  refine ⟨fun hmin ↦ ?_, fun hmin ↦ ?_⟩
  · have htend : Tendsto (projLeft (n := n) (k := k)) (𝓝 (lift x)) (𝓝 x) := by
      simpa [hleft x] using (continuous_projLeft.continuousAt (x := lift x)).tendsto
    exact (((htend.eventually hmin).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin).mono fun q ⟨hle, hq⟩ ↦ by rw [hobj x, hsec q hq, hobj]; exact hle
  · have htend : Tendsto lift (𝓝 x) (𝓝[S] (lift x)) := tendsto_nhdsWithin_iff.mpr
      ⟨(hlift.continuousAt (x := x)).tendsto, Eventually.of_forall hmem⟩
    exact (htend.eventually hmin).mono fun y hy ↦ by simpa [hobj] using hy

private lemma sum_elim_projLeft (q : EuclideanSpace ℝ (Fin n ⊕ Fin k)) :
    q.ofLp = Sum.elim (projLeft q).ofLp fun l ↦ q (Sum.inr l) := by
  funext z; rcases z with i | l <;> rfl

private lemma mem_feasibleSet_scaled (f : Fin k → MvPolynomial (Fin n) ℝ)
    (P : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n ⊕ Fin k)) (Fin k) Empty)
    {c d : ℝ} (hcd : c * d = 1) (hineq : P.ineqCon = isEmptyElim)
    (heqCon : ∀ j p, P.eqCon j p = evalPoly (f j) (projLeft p) + c * p (Sum.inr j))
    (p : EuclideanSpace ℝ (Fin n ⊕ Fin k)) :
    p ∈ P.feasibleSet ↔ p = joinEuclid (projLeft p) ((-d) • evalSys f (projLeft p)) := by
  rw [mem_feasibleSet_iff, isFeasible_iff]
  refine ⟨fun hp ↦ ?_, fun h ↦ ⟨fun j ↦ ?_, by rw [hineq]; exact isEmptyElim⟩⟩
  · ext z; rcases z with i | j; · rfl
    have hj := hp.1 j; rw [heqCon] at hj
    have h1 : c * p (Sum.inr j) = -evalPoly (f j) (projLeft p) := by linarith
    have hmul : p (Sum.inr j) = -d * evalPoly (f j) (projLeft p) := by
      rw [← one_mul (p (Sum.inr j)), ← hcd, mul_comm c d, mul_assoc, h1]; ring
    simpa [joinEuclid_inr] using hmul
  · have hval := congrFun (congrArg WithLp.ofLp h) (Sum.inr j)
    simp only [joinEuclid_inr, PiLp.smul_apply, smul_eq_mul, evalSys_apply] at hval
    rw [heqCon, hval, neg_mul, mul_neg, ← mul_assoc, hcd, one_mul, add_neg_cancel]

private lemma mem_feasibleSet_G_iff (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) (p : EuclideanSpace ℝ (Fin n ⊕ Fin k)) :
    p ∈ (embedProgramG f a β).feasibleSet ↔
      p = joinEuclid (projLeft p) (-evalSys f (projLeft p)) := by
  simpa [neg_one_smul] using mem_feasibleSet_scaled f (embedProgramG f a β) (one_mul 1) rfl
    (fun j q ↦ by
      change MvPolynomial.eval q.ofLp (embedPolyG f j) = _
      conv_lhs => rw [sum_elim_projLeft q, eval_embedPolyG]
      rw [evalPoly_def, one_mul]) p

private lemma embedProgramG_obj_joinEuclid (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (embedProgramG f a β).obj (joinEuclid x (-evalSys f x)) = penaltyMu f a β x := by
  change (β * ∑ j : Fin k, (joinEuclid x (-evalSys f x)) (Sum.inr j) ^ 2 +
    ∑ i : Fin n, ((joinEuclid x (-evalSys f x)) (Sum.inl i) - a i) ^ 2) / 2 = penaltyMu f a β x
  simp only [joinEuclid_inl, joinEuclid_inr, PiLp.neg_apply, evalSys_apply, neg_sq,
    penaltyMu_eq, distSq_eq_sum]

/-- Equivalence of global minimizers between `penaltyMu` and `embedProgramG`. -/
theorem embedProgramG_isMinOn_iff (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (penaltyMu f a β) Set.univ x ↔
      IsMinOn (embedProgramG f a β).obj (embedProgramG f a β).feasibleSet
        (joinEuclid x (-evalSys f x)) :=
  isMinOn_iff_of_lift (fun y ↦ joinEuclid y (-evalSys f y))
    (fun y ↦ (mem_feasibleSet_G_iff f a β _).mpr (by simp [projLeft_joinEuclid]))
    (fun _ hp ↦ (mem_feasibleSet_G_iff f a β _).mp hp) (embedProgramG_obj_joinEuclid f a β) x

/-- Equivalence of local minimizers between `penaltyMu` and `embedProgramG`. -/
theorem embedProgramG_isLocalMinOn_iff (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsLocalMin (penaltyMu f a β) x ↔
      IsLocalMinOn (embedProgramG f a β).obj (embedProgramG f a β).feasibleSet
        (joinEuclid x (-evalSys f x)) :=
  isLocalMin_iff_of_lift (fun y ↦ joinEuclid y (-evalSys f y))
    (continuous_joinEuclid (continuous_evalSys f).neg) (fun y ↦ projLeft_joinEuclid y _)
    (fun y ↦ (mem_feasibleSet_G_iff f a β _).mpr (by simp [projLeft_joinEuclid]))
    (fun _ hp ↦ (mem_feasibleSet_G_iff f a β _).mp hp) (embedProgramG_obj_joinEuclid f a β) x

private lemma mem_feasibleSet_H_iff (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β)
    (p : EuclideanSpace ℝ (Fin n ⊕ Fin k)) :
    p ∈ (embedProgramH f a 0 β).feasibleSet ↔
      p = joinEuclid (projLeft p) ((-Real.sqrt β) • evalSys f (projLeft p)) :=
  mem_feasibleSet_scaled f (embedProgramH f a 0 β)
    (inv_mul_cancel₀ (Real.sqrt_pos.mpr hβ).ne') rfl
    (fun j q ↦ by
      change MvPolynomial.eval q.ofLp (embedPolyH f β j) = _
      conv_lhs => rw [sum_elim_projLeft q, eval_embedPolyH]
      rw [evalPoly_def]) p

private lemma embedProgramH_obj_joinEuclid (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin n)) :
    (embedProgramH f a 0 β).obj (joinEuclid x ((-Real.sqrt β) • evalSys f x)) =
      penaltyMu f a β x := by
  change ‖joinEuclid x ((-Real.sqrt β) • evalSys f x) - joinEuclid a 0‖ ^ 2 / 2 =
    penaltyMu f a β x
  simp only [norm_sq_joinEuclid_sub, sub_zero, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg β), mul_pow, Real.sq_sqrt hβ, penaltyMu_def]
  ring

/-- Equivalence of global minimizers between `penaltyMu` and `embedProgramH` (`β > 0`). -/
theorem embedProgramH_isMinOn_iff (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (penaltyMu f a β) Set.univ x ↔
      IsMinOn (embedProgramH f a 0 β).obj (embedProgramH f a 0 β).feasibleSet
        (joinEuclid x ((-Real.sqrt β) • evalSys f x)) :=
  isMinOn_iff_of_lift (fun y ↦ joinEuclid y ((-Real.sqrt β) • evalSys f y))
    (fun y ↦ (mem_feasibleSet_H_iff f a hβ _).mpr (by simp [projLeft_joinEuclid]))
    (fun _ hp ↦ (mem_feasibleSet_H_iff f a hβ _).mp hp) (embedProgramH_obj_joinEuclid f a hβ.le) x

/-- Equivalence of local minimizers between `penaltyMu` and `embedProgramH` (`β > 0`). -/
theorem embedProgramH_isLocalMinOn_iff (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin n)) :
    IsLocalMin (penaltyMu f a β) x ↔
      IsLocalMinOn (embedProgramH f a 0 β).obj (embedProgramH f a 0 β).feasibleSet
        (joinEuclid x ((-Real.sqrt β) • evalSys f x)) :=
  isLocalMin_iff_of_lift (fun y ↦ joinEuclid y ((-Real.sqrt β) • evalSys f y))
    (continuous_joinEuclid ((continuous_evalSys f).const_smul (-Real.sqrt β)))
    (fun y ↦ projLeft_joinEuclid y _)
    (fun y ↦ (mem_feasibleSet_H_iff f a hβ _).mpr (by simp [projLeft_joinEuclid]))
    (fun _ hp ↦ (mem_feasibleSet_H_iff f a hβ _).mp hp) (embedProgramH_obj_joinEuclid f a hβ.le) x

/-- Equivalence of local minimizers between `penaltyMu` and Tikhonov regularization (`β > 0`). -/
theorem tikhonovObj_isMin_iff (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin n)) :
    IsLocalMin (penaltyMu f a β) x ↔ IsLocalMin (tikhonovObj f a β⁻¹) x := by
  rw [show penaltyMu f a β = fun y ↦ β * tikhonovObj f a β⁻¹ y from
    funext fun y ↦ penaltyMu_eq_mul_tikhonovObj f a hβ.ne' y]
  exact ⟨fun h ↦ h.mono fun _ hy ↦ (mul_le_mul_iff_right₀ hβ).mp hy,
    fun h ↦ h.mono fun _ hy ↦ (mul_le_mul_iff_right₀ hβ).mpr hy⟩

/-- Equivalence of global minimizers between `penaltyMu` and Tikhonov regularization (`β > 0`). -/
theorem tikhonovObj_isMinOn_iff (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (penaltyMu f a β) Set.univ x ↔ IsMinOn (tikhonovObj f a β⁻¹) Set.univ x := by
  rw [show penaltyMu f a β = fun y ↦ β * tikhonovObj f a β⁻¹ y from
    funext fun y ↦ penaltyMu_eq_mul_tikhonovObj f a hβ.ne' y]
  exact ⟨fun h y hy ↦ (mul_le_mul_iff_right₀ hβ).mp (h hy),
    fun h y hy ↦ (mul_le_mul_iff_right₀ hβ).mpr (h hy)⟩

end EquivalentFormulations

section PenaltyConvergence

variable {n k : ℕ}

/-- Counterexample showing that non-strict local minima of the constrained distance problem
need not admit nearby unconstrained local minima of `penaltyMu`: on
`V_ℝ((x₀² + x₁² - 1)(1 + x₀²))` with `a = 0`, `p = (1, 0)` minimizes `distSq 0`, yet
`penaltyMu` has no local minimum inside `ball p (1 / 2)` for any `β > 0`. -/
theorem lemInf_counterexample_nonStrict :
    let f₀ : MvPolynomial (Fin 2) ℝ :=
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) * (1 + MvPolynomial.X 0 ^ 2)
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ realVariety ![f₀] ∧ p ∈ realVariety ![f₀] ∧
      IsMinOn (distSq 0) (realVariety ![f₀]) p ∧
      IsLocalMinOn (distSq 0) (realVariety ![f₀]) p ∧
      ∀ β : ℝ, 0 < β → ∀ p' : EuclideanSpace ℝ (Fin 2),
        ‖p' - p‖ < 1 / 2 → ¬ IsLocalMin (penaltyMu ![f₀] 0 β) p' := by
  classical
  intro f₀ p
  have hf₀_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      evalPoly f₀ x = (x 0 ^ 2 + x 1 ^ 2 - 1) * (1 + x 0 ^ 2) := fun x ↦ by
    simp [f₀, evalPoly_def]
  have hp_mem : p ∈ realVariety ![f₀] := (mem_realVariety_iff _ _).mpr fun i ↦ by
    fin_cases i; simp [hf₀_eval, p]
  have hmin : IsMinOn (distSq 0) (realVariety ![f₀]) p := fun x hx ↦ by
    change distSq 0 p ≤ distSq 0 x
    have hx0 := (mem_realVariety_iff _ _).mp hx 0
    simp only [Matrix.cons_val_zero, hf₀_eval] at hx0
    have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 :=
      (mul_eq_zero.mp hx0).elim (fun h ↦ by linarith) (fun h ↦ absurd h (by positivity))
    rw [distSq_eq_sum, distSq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]; simp [p, hxsq]
  refine ⟨fun h0 ↦ ?_, hp_mem, hmin, hmin.isLocalMinOn, fun β hβ p' hdist hloc ↦ ?_⟩
  · have hval := (mem_realVariety_iff _ _).mp h0 0; simp [hf₀_eval] at hval
  · have hx0_gt : 1 / 2 < p' 0 := by
      have hle : |p' 0 - p 0| ≤ ‖p' - p‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (p' - p) 0
      linarith [(abs_lt.mp (hle.trans_lt hdist)).1, show p 0 = 1 from rfl]
    have hx0_pos : 0 < p' 0 := by linarith
    by_cases hcirc : p' 0 ^ 2 + p' 1 ^ 2 = 1
    · have h0 : criticalMap ![f₀] β p' 0 = 0 := by
        rw [criticalMap_eq_of_isLocalMin ![f₀] 0 β hloc]; rfl
      have hval : evalPoly f₀ p' = 0 := by rw [hf₀_eval, hcirc]; ring
      simp only [criticalMap_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        jacTransposeMul_apply, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
        hval, mul_zero, add_zero] at h0; linarith
    · let sgn : ℝ := if 0 ≤ p' 1 then 1 else -1
      let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun ε ↦
        WithLp.toLp 2 ![Real.sqrt (p' 0 ^ 2 - ε), sgn * Real.sqrt (p' 1 ^ 2 + ε)]
      have hqtend : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 p') := by
        rw [show p' = WithLp.toLp 2 ![p' 0, p' 1] from by ext i; fin_cases i <;> rfl]
        refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.tendsto.comp
          (tendsto_pi_nhds.mpr fun i ↦ ?_)).mono_left nhdsWithin_le_nhds
        fin_cases i
        · have ht0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (p' 0 ^ 2 - ε)) (𝓝 0)
              (𝓝 (Real.sqrt (p' 0 ^ 2 - 0))) :=
            (continuous_const.sub continuous_id).sqrt.continuousAt.tendsto
          have h0 : Real.sqrt (p' 0 ^ 2 - 0) = p' 0 := by simp [Real.sqrt_sq hx0_pos.le]
          dsimp; rwa [h0] at ht0
        · have h1 : sgn * Real.sqrt (p' 1 ^ 2 + 0) = p' 1 := by
            rw [add_zero, Real.sqrt_sq_eq_abs]; dsimp [sgn]
            split_ifs with hs <;> [simp [abs_of_nonneg hs]; simp [abs_of_neg (not_le.mp hs)]]
          have ht1 : Tendsto (fun ε : ℝ ↦ sgn * Real.sqrt (p' 1 ^ 2 + ε)) (𝓝 0)
              (𝓝 (sgn * Real.sqrt (p' 1 ^ 2 + 0))) :=
            (continuous_const.mul (continuous_const.add continuous_id).sqrt).continuousAt.tendsto
          dsimp; rwa [h1] at ht1
      have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), penaltyMu ![f₀] 0 β (q ε) < penaltyMu ![f₀] 0 β p' := by
        filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos hx0_pos)] with ε hε
        have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        have hq0 : q ε 0 ^ 2 = p' 0 ^ 2 - ε := Real.sq_sqrt (by linarith [hε.2])
        have hq1 : q ε 1 ^ 2 = p' 1 ^ 2 + ε := by
          change (sgn * Real.sqrt (p' 1 ^ 2 + ε)) ^ 2 = p' 1 ^ 2 + ε
          rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt (by linarith [sq_nonneg (p' 1), hε.1])]
        have hmu : ∀ z : EuclideanSpace ℝ (Fin 2), penaltyMu ![f₀] 0 β z =
            (β * ((z 0 ^ 2 + z 1 ^ 2 - 1) * (1 + z 0 ^ 2)) ^ 2 + (z 0 ^ 2 + z 1 ^ 2)) / 2 :=
          fun z ↦ by
            rw [penaltyMu_eq, distSq_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two]; simp [hf₀_eval]
        rw [hmu (q ε), hmu p', show q ε 0 ^ 2 + q ε 1 ^ 2 = p' 0 ^ 2 + p' 1 ^ 2 by linarith]
        have hfac : (1 + q ε 0 ^ 2) ^ 2 < (1 + p' 0 ^ 2) ^ 2 := by rw [hq0]; nlinarith [hε.1]
        have hmul := mul_lt_mul_of_pos_left hfac (sq_pos_of_ne_zero (sub_ne_zero.mpr hcirc))
        rw [← mul_pow, ← mul_pow] at hmul; linarith [mul_lt_mul_of_pos_left hmul hβ]
      obtain ⟨ε, hle, hltε⟩ := ((hqtend.eventually hloc).and hlt).exists
      exact hltε.not_ge hle

/-- If `p ∈ realVariety f` is a strict local minimizer of `distSq a` on `realVariety f`, then for
every `ε > 0` and all sufficiently large `β`, `penaltyMu f a β` attains a local minimum `p'`
within distance `ε` of `p` with `penaltyMu f a β p' ≤ penaltyMu f a β p`. -/
theorem lemInf_repaired_strictLocalMin (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a p : EuclideanSpace ℝ (Fin n))
    (hstrict : Optimization.IsStrictLocalMinOn (distSq a) (realVariety f) p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ > 0, ∀ β ≥ β₀, ∃ p' : EuclideanSpace ℝ (Fin n),
      IsLocalMin (penaltyMu f a β) p' ∧ ‖p' - p‖ < ε ∧
        penaltyMu f a β p' ≤ penaltyMu f a β p := by
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hstrict.2
  let r : ℝ := min (ε / 2) (δ₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hδ₁)
  let U : Set (EuclideanSpace ℝ (Fin n)) := {y | distSq a p < distSq a y}
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere p r \ U
  have hp_val : ∀ β : ℝ, penaltyMu f a β p = distSq a p / 2 := fun β ↦ by
    rw [penaltyMu_def, (mem_realVariety_iff_evalSys f p).mp hstrict.1, norm_zero, sq,
      mul_zero, mul_zero, zero_add, distSq_def]
  have h_sphere : ∃ β₀ > 0, ∀ β ≥ β₀, ∀ y ∈ Metric.sphere p r,
      penaltyMu f a β p < penaltyMu f a β y := by
    by_cases hK : K.Nonempty
    · obtain ⟨y₀, hy₀, hy₀min⟩ := ((isCompact_sphere p r).diff
        (isOpen_lt continuous_const (contDiff_distSq a 0).continuous)).exists_isMinOn hK
          ((continuous_evalSys f).norm.pow 2).continuousOn
      have hnotinV : y₀ ∉ realVariety f := fun hV ↦ hy₀.2 <|
        hball (hy₀.1.symm ▸ (min_le_right _ _).trans_lt (half_lt_self hδ₁)) hV
          fun heq ↦ hr_pos.ne' (by simpa [heq] using hy₀.1.symm)
      have hy₀_pos : 0 < ‖evalSys f y₀‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr ((mem_realVariety_iff_evalSys f y₀).not.mp hnotinV))
      let β₀ : ℝ := (distSq a p + 1) / ‖evalSys f y₀‖ ^ 2
      have hβ₀_pos : 0 < β₀ := div_pos (by rw [distSq_def]; positivity) hy₀_pos
      refine ⟨β₀, hβ₀_pos, fun β hβ y hy ↦ ?_⟩
      rw [hp_val, penaltyMu_def, ← distSq_def]
      by_cases hyU : y ∈ U
      · linarith [show distSq a p < distSq a y from hyU,
          mul_nonneg (hβ₀_pos.le.trans hβ) (sq_nonneg ‖evalSys f y‖)]
      · have hβm : distSq a p + 1 ≤ β * ‖evalSys f y‖ ^ 2 :=
          (div_mul_cancel₀ _ hy₀_pos.ne').symm.le.trans ((mul_le_mul_of_nonneg_right hβ
            hy₀_pos.le).trans (mul_le_mul_of_nonneg_left (hy₀min ⟨hy, hyU⟩)
              (hβ₀_pos.le.trans hβ)))
        linarith [show 0 ≤ distSq a y by rw [distSq_def]; positivity]
    · rw [Set.not_nonempty_iff_eq_empty] at hK
      refine ⟨1, zero_lt_one, fun β hβ y hy ↦ ?_⟩
      have hyU : y ∈ U := by_contra fun h ↦ by have hm : y ∈ K := ⟨hy, h⟩; rwa [hK] at hm
      rw [hp_val, penaltyMu_def, ← distSq_def]
      linarith [show distSq a p < distSq a y from hyU,
        mul_nonneg (by linarith : 0 ≤ β) (sq_nonneg ‖evalSys f y‖)]
  obtain ⟨β₀, hβ₀, hgt⟩ := h_sphere; refine ⟨β₀, hβ₀, fun β hβ ↦ ?_⟩
  obtain ⟨p', hp'_ball, hp'_min⟩ := (isCompact_closedBall p r).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hr_pos.le) (continuous_penaltyMu f a β).continuousOn
  have hp'_le := hp'_min (Metric.mem_closedBall_self hr_pos.le)
  have hp'_lt : dist p' p < r := lt_of_le_of_ne hp'_ball fun hs ↦ (hgt β hβ p' hs).not_ge hp'_le
  exact ⟨p', hp'_min.isLocalMin (Metric.closedBall_mem_nhds_of_mem hp'_lt),
    by simpa [dist_eq_norm] using hp'_lt.trans ((min_le_left _ _).trans_lt (half_lt_self hε)),
    hp'_le⟩

end PenaltyConvergence

section RateEstimates

variable {n k : ℕ}

private lemma eval_lineRestrictPoly_ex (v : EuclideanSpace ℝ (Fin 2)) :
    let f₀ : MvPolynomial (Fin 2) ℝ :=
      (MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2) ^ 2 + MvPolynomial.X 1 ^ 10
    lineRestrictPoly f₀ v.ofLp =
      Polynomial.C (v 0 ^ 2) * Polynomial.X ^ 2 + Polynomial.C (-2 * v 0 * v 1 ^ 2) *
        Polynomial.X ^ 3 + Polynomial.C (v 1 ^ 4) * Polynomial.X ^ 4 +
        Polynomial.C (v 1 ^ 10) * Polynomial.X ^ 10 := by
  intro f₀; rw [lineRestrictPoly_def]
  simp only [f₀, map_add, map_pow, map_sub, map_mul, map_neg, map_ofNat, aeval_X]; ring

/-- Nonempty open parameter box `(1 / 2, 1)²` in `ℝ²` refuting Theorem 2.3 on a
positive-measure open set of points `a`. -/
def thmEst2OpenSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {a | a 0 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ a 1 ∈ Set.Ioo (1 / 2 : ℝ) 1}

theorem isOpen_thmEst2OpenSet : IsOpen thmEst2OpenSet := by
  have heq : thmEst2OpenSet =
      ((fun a : EuclideanSpace ℝ (Fin 2) ↦ a 0) ⁻¹' Set.Ioo (1 / 2 : ℝ) 1) ∩
      ((fun a : EuclideanSpace ℝ (Fin 2) ↦ a 1) ⁻¹' Set.Ioo (1 / 2 : ℝ) 1) := rfl
  rw [heq]
  exact (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

theorem nonempty_thmEst2OpenSet : thmEst2OpenSet.Nonempty := by
  refine ⟨WithLp.toLp 2 ![3 / 4, 3 / 4], ?_⟩
  change ((3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1) ∧ ((3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1)
  constructor <;> norm_num

/-- Counterexample showing that the degree-index rate `O(β ^ (-1 / (2 * I - 1)))` fails on a
nonempty open set of parameter points `a`: on `f₀ = (x₀ - x₁²)² + x₁¹⁰` with `p = 0`, one has
`sysDegreeIndex ![f₀] p = 4` (`2 * I - 1 = 7`), whereas for EVERY `a ∈ thmEst2OpenSet` (`a ∉ V_ℝ`),
every `β ≥ 1`, and every critical point `p'` of `criticalMap ![f₀] β p' = a`, one has
`‖p' - p‖ ≥ (1 / 10) * β ^ (-1 / 19)` (directly refuting `O(β ^ (-1 / 7))`). -/
theorem thmEst2_counterexample_degreeIndex :
    let f₀ : MvPolynomial (Fin 2) ℝ :=
      (MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2) ^ 2 + MvPolynomial.X 1 ^ 10
    let p : EuclideanSpace ℝ (Fin 2) := 0
    IsOpen thmEst2OpenSet ∧ thmEst2OpenSet.Nonempty ∧
      p ∈ realVariety ![f₀] ∧ sysDegreeIndex ![f₀] p = 4 ∧
      ∀ a ∈ thmEst2OpenSet,
        a ∉ realVariety ![f₀] ∧ IsMinOn (distSq a) (realVariety ![f₀]) p ∧
        (∀ β : ℝ, 1 ≤ β → ∀ p' : EuclideanSpace ℝ (Fin 2), criticalMap ![f₀] β p' = a →
          (1 / 10 : ℝ) * β ^ (-(1 : ℝ) / 19) ≤ ‖p' - p‖ ∧
            1 ≤ 10 ^ 19 * β * ‖p' - p‖ ^ 19) ∧
        ¬ ∃ C ≥ 0, ∃ β₀ ≥ (1 : ℝ), ∀ β ≥ β₀, ∃ p' : EuclideanSpace ℝ (Fin 2),
          criticalMap ![f₀] β p' = a ∧
          ‖p' - p‖ ≤ C * β ^ (-(1 : ℝ) / (2 * (sysDegreeIndex ![f₀] p : ℝ) - 1)) := by
  classical
  intro f₀ p
  have hf₀_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      evalPoly f₀ x = (x 0 - x 1 ^ 2) ^ 2 + x 1 ^ 10 := fun x ↦ by simp [f₀, evalPoly_def]
  have hp_mem : p ∈ realVariety ![f₀] := (mem_realVariety_iff _ _).mpr fun i ↦ by
    fin_cases i; simp [hf₀_eval, p]
  have hdi : sysDegreeIndex ![f₀] p = 4 := by
    have hshift : shiftPoly f₀ p.ofLp = f₀ := by rw [shiftPoly_def]; simp [p]
    rw [sysDegreeIndex_def, show ((Finset.univ : Finset (Fin 1)).sup fun i ↦
        degreeIndex (shiftPoly (![f₀] i) p.ofLp)) = degreeIndex f₀ by simp [hshift]]
    refine le_antisymm (csSup_le' ?_) ?_
    · rintro d ⟨v, hv0, _, rfl⟩; rw [eval_lineRestrictPoly_ex v]
      by_cases hv : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv0 (by ext i; fin_cases i <;> simp [hv, h1])
        refine Polynomial.natTrailingDegree_le_of_ne_zero (n := 4) ?_
        simp [hv, -map_pow, -map_mul, -map_neg, pow_ne_zero 4 hv1]
      · refine (Polynomial.natTrailingDegree_le_of_ne_zero (n := 2) ?_).trans (by omega)
        simp [-map_pow, -map_mul, -map_neg, pow_ne_zero 2 hv]
    · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have hv0 : v ≠ 0 := by intro h; simpa [v] using congr_fun (congr_arg WithLp.ofLp h) 1
      have hq : lineRestrictPoly f₀ v.ofLp = Polynomial.X ^ 4 + Polynomial.X ^ 10 := by
        rw [eval_lineRestrictPoly_ex v]; simp [v]
      have hne : lineRestrictPoly f₀ v.ofLp ≠ 0 := by
        rw [hq]; intro h; simpa using congr_arg (fun q : Polynomial ℝ ↦ q.coeff 4) h
      exact (Polynomial.le_natTrailingDegree hne fun m hm ↦ by
        rw [hq]; interval_cases m <;> simp).trans (natTrailingDegree_le_degreeIndex hv0 hne)
  refine ⟨isOpen_thmEst2OpenSet, nonempty_thmEst2OpenSet, hp_mem, hdi, fun a ha ↦ ?_⟩
  obtain ⟨⟨ha0_gt, ha0_lt⟩, ⟨ha1_gt, ha1_lt⟩⟩ := ha
  have hmin : IsMinOn (distSq a) (realVariety ![f₀]) p := fun x hx ↦ by
    change distSq a p ≤ distSq a x
    have hx0 := (mem_realVariety_iff _ _).mp hx 0
    simp only [Matrix.cons_val_zero, hf₀_eval] at hx0
    have hx10 : x 1 ^ 10 = 0 := by
      have : 0 ≤ x 1 ^ 10 := by rw [show x 1 ^ 10 = (x 1 ^ 5) ^ 2 by ring]; positivity
      linarith [sq_nonneg (x 0 - x 1 ^ 2)]
    have hx1 : x 1 = 0 := eq_zero_of_pow_eq_zero hx10
    have hx0' : x 0 = 0 := by rw [hx1] at hx0; simpa using hx0
    rw [show x = p by ext i; fin_cases i <;> simp [p, hx0', hx1]]
  have hrate : ∀ β : ℝ, 1 ≤ β → ∀ p' : EuclideanSpace ℝ (Fin 2),
      criticalMap ![f₀] β p' = a →
      (1 / 10 : ℝ) * β ^ (-(1 : ℝ) / 19) ≤ ‖p' - p‖ ∧
        1 ≤ 10 ^ 19 * β * ‖p' - p‖ ^ 19 := by
    intro β hβ p' hcrit
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    have hbound : 1 ≤ 10 ^ 19 * β * ‖p' - p‖ ^ 19 := by
      rw [show ‖p' - p‖ = ‖p'‖ by simp [p]]
      by_cases hnorm : 1 / 10 ≤ ‖p'‖
      · have hpow : 1 ≤ (10 * ‖p'‖) ^ 19 := one_le_pow₀ (by linarith)
        nlinarith [mul_le_mul hβ hpow zero_le_one hβ_pos.le,
          show β * (10 * ‖p'‖) ^ 19 = 10 ^ 19 * β * ‖p'‖ ^ 19 by ring]
      · push Not at hnorm
        have hx0_abs : |p' 0| < 1 / 10 := (PiLp.norm_apply_le p' 0).trans_lt hnorm
        have hx1_abs : |p' 1| < 1 / 10 := (PiLp.norm_apply_le p' 1).trans_lt hnorm
        have hpd0 : MvPolynomial.pderiv 0 f₀ = 2 * (MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2) := by
          simp only [f₀, map_add, map_sub, pderiv_pow, pderiv_X, Pi.single_apply]; norm_num
        have hpd1 : MvPolynomial.pderiv 1 f₀ = -4 * MvPolynomial.X 1 *
            (MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2) + 10 * MvPolynomial.X 1 ^ 9 := by
          simp only [f₀, map_add, map_sub, pderiv_pow, pderiv_X, Pi.single_apply]; norm_num; ring
        have heq0 : p' 0 + β * (2 * (p' 0 - p' 1 ^ 2) *
            ((p' 0 - p' 1 ^ 2) ^ 2 + p' 1 ^ 10)) = a 0 := by
          have h0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hcrit
          simp only [criticalMap_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            jacTransposeMul_apply, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
            hpd0, evalPoly_def, f₀, map_add, map_mul, map_sub, map_pow, map_ofNat, eval_X] at h0
          simpa using h0
        have heq1 : p' 1 + β * ((-4 * p' 1 * (p' 0 - p' 1 ^ 2) + 10 * p' 1 ^ 9) *
            ((p' 0 - p' 1 ^ 2) ^ 2 + p' 1 ^ 10)) = a 1 := by
          have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hcrit
          simp only [criticalMap_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            jacTransposeMul_apply, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
            hpd1, evalPoly_def, f₀, map_add, map_mul, map_sub, map_pow, map_neg,
            map_ofNat, eval_X] at h1
          simpa using h1
        set u : ℝ := p' 0 - p' 1 ^ 2
        set F : ℝ := u ^ 2 + p' 1 ^ 10
        have hF_nonneg : 0 ≤ F := by
          rw [show F = u ^ 2 + (p' 1 ^ 5) ^ 2 by dsimp [F]; ring]; positivity
        have heq0' : p' 0 - a 0 + 2 * β * u * F = 0 := by dsimp [u, F]; linarith
        have hcancel : p' 1 * (1 + 2 * (p' 0 - a 0)) + 10 * β * p' 1 ^ 9 * F = a 1 := by
          have hmul := congr_arg (fun z : ℝ ↦ 2 * p' 1 * z) heq0'
          dsimp [u, F] at hmul ⊢; linarith
        have hx0_lt : |p' 0| < 1 / 10 := hx0_abs
        have hcoef_abs : |1 + 2 * (p' 0 - a 0)| < 2 := by
          rw [abs_lt]
          have := (abs_lt.mp hx0_lt).1
          have := (abs_lt.mp hx0_lt).2
          constructor <;> linarith
        have hlin : |p' 1 * (1 + 2 * (p' 0 - a 0))| < 1 / 5 := by
          rw [abs_mul]
          calc |p' 1| * |1 + 2 * (p' 0 - a 0)|
              < (1 / 10) * 2 := mul_lt_mul' hx1_abs.le hcoef_abs (abs_nonneg _) (by norm_num)
            _ = 1 / 5 := by norm_num
        have h10_gt : 1 / 4 < 10 * β * p' 1 ^ 9 * F := by linarith [(abs_lt.mp hlin).2]
        have hx1_pos : 0 < p' 1 := by
          by_contra hle; push Not at hle
          have hnp : 10 * β * p' 1 ^ 9 * F ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity)
              (Odd.pow_nonpos (n := 9) (by decide) hle)) hF_nonneg
          linarith only [h10_gt, hnp]
        have hu_eq : u * (1 + 2 * β * F) = a 0 - p' 1 ^ 2 := by
          rw [show p' 0 = u + p' 1 ^ 2 by dsimp [u]; ring] at heq0'; linarith
        have hx1_sq_lt : p' 1 ^ 2 < 1 / 100 := by
          nlinarith [hx1_pos, (abs_lt.mp hx1_abs).2]
        have hu_pos : 0 < u :=
          pos_of_mul_pos_left (by rw [hu_eq]; linarith)
            (by linarith [mul_nonneg hβ_pos.le hF_nonneg])
        have hu_mul : u * (2 * β * F) < 1 := by
          have h1 : u * (2 * β * F) ≤ u * (1 + 2 * β * F) :=
            mul_le_mul_of_nonneg_left (by linarith) hu_pos.le
          rw [hu_eq] at h1
          linarith [ha0_lt, sq_nonneg (p' 1)]
        have hu_bound : u < 20 * p' 1 ^ 9 := by
          have hdiv : 1 / (20 * p' 1 ^ 9) < 2 * β * F := by
            rw [div_lt_iff₀ (by positivity)]; linarith
          have hlt2 := (mul_lt_mul_of_pos_left hdiv hu_pos).trans hu_mul
          rw [mul_one_div, div_lt_iff₀ (by positivity)] at hlt2; linarith
        have hu2_lt : u ^ 2 < p' 1 ^ 10 := by
          have h12 : p' 1 ^ 8 ≤ (1 / 10 : ℝ) ^ 8 :=
            pow_le_pow_left₀ hx1_pos.le ((le_abs_self _).trans_lt hx1_abs).le 8
          have hu2_le : u ^ 2 ≤ (20 * p' 1 ^ 9) ^ 2 :=
            pow_le_pow_left₀ hu_pos.le hu_bound.le 2
          nlinarith [pow_pos hx1_pos 10,
            show (20 * p' 1 ^ 9) ^ 2 = (400 * p' 1 ^ 8) * p' 1 ^ 10 by ring]
        have hx1_19 : 1 < 80 * β * p' 1 ^ 19 := by
          rw [show 80 * β * p' 1 ^ 19 = 40 * β * p' 1 ^ 9 * (2 * p' 1 ^ 10) by ring]
          linarith [mul_lt_mul_of_pos_left (show F < 2 * p' 1 ^ 10 by dsimp [F]; linarith)
            (show 0 < 40 * β * p' 1 ^ 9 by positivity)]
        have hpow_le : p' 1 ^ 19 ≤ ‖p'‖ ^ 19 :=
          pow_le_pow_left₀ hx1_pos.le ((le_abs_self _).trans (PiLp.norm_apply_le p' 1)) 19
        exact hx1_19.le.trans ((mul_le_mul_of_nonneg_right (by nlinarith [pow_pos hx1_pos 19])
          (pow_nonneg hx1_pos.le 19)).trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
    refine ⟨?_, hbound⟩
    have hinv : β⁻¹ ≤ (10 * ‖p' - p‖) ^ (19 : ℕ) := by
      rw [mul_pow, inv_le_iff_one_le_mul₀ hβ_pos]; linarith
    have hrpow := Real.rpow_le_rpow (inv_nonneg.mpr hβ_pos.le) hinv
      (by norm_num : (0 : ℝ) ≤ 1 / 19)
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hβ_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)] at hrpow
    norm_num at hrpow; rw [show (-(1 / 19 : ℝ)) = -(1 : ℝ) / 19 by ring] at hrpow; linarith
  refine ⟨fun hmem ↦ ?_, hmin, hrate, ?_⟩
  · have h0 := (mem_realVariety_iff _ _).mp hmem 0
    simp only [Matrix.cons_val_zero, hf₀_eval] at h0
    have h10 : a 1 ^ 10 = 0 := by
      have : 0 ≤ a 1 ^ 10 := by rw [show a 1 ^ 10 = (a 1 ^ 5) ^ 2 by ring]; positivity
      linarith [sq_nonneg (a 0 - a 1 ^ 2)]
    have ha1_eq := eq_zero_of_pow_eq_zero h10
    linarith
  · rintro ⟨C, hC, β₀, hβ₀1, hO⟩
    let β : ℝ := max β₀ ((10 * C + 1) ^ (12 : ℕ))
    have hC1 : 1 ≤ 10 * C + 1 := by linarith
    have hpow12 : 1 ≤ (10 * C + 1) ^ (12 : ℕ) := one_le_pow₀ hC1
    have hβ_ge_β₀ : β₀ ≤ β := le_max_left _ _
    have hβ_ge_pow : (10 * C + 1) ^ (12 : ℕ) ≤ β := le_max_right _ _
    have hβ_ge1 : 1 ≤ β := hβ₀1.trans hβ_ge_β₀
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge1
    obtain ⟨p', hcrit, hle⟩ := hO β hβ_ge_β₀
    have hlo := (hrate β hβ_ge1 p' hcrit).1
    rw [hdi] at hle
    have h7 : (-(1 : ℝ) / (2 * ((4 : ℕ) : ℝ) - 1)) = -(1 : ℝ) / 7 := by norm_num
    rw [h7] at hle
    have hcmp : (1 / 10 : ℝ) * β ^ (-(1 : ℝ) / 19) ≤ C * β ^ (-(1 : ℝ) / 7) := hlo.trans hle
    have hmul : β ^ ((12 : ℝ) / 133) ≤ 10 * C := by
      have hpos7 : 0 < (10 : ℝ) * β ^ ((1 : ℝ) / 7) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hcmp hpos7.le
      have hlhs : 10 * β ^ ((1 : ℝ) / 7) * ((1 / 10 : ℝ) * β ^ (-(1 : ℝ) / 19)) =
          β ^ ((12 : ℝ) / 133) := by
        calc 10 * β ^ ((1 : ℝ) / 7) * ((1 / 10 : ℝ) * β ^ (-(1 : ℝ) / 19))
            = β ^ ((1 : ℝ) / 7) * β ^ (-(1 : ℝ) / 19) := by ring
          _ = β ^ ((1 : ℝ) / 7 + -(1 : ℝ) / 19) := (Real.rpow_add hβ_pos _ _).symm
          _ = β ^ ((12 : ℝ) / 133) := by norm_num
      have hrhs : 10 * β ^ ((1 : ℝ) / 7) * (C * β ^ (-(1 : ℝ) / 7)) = 10 * C := by
        have hinv : β ^ ((1 : ℝ) / 7) * β ^ (-(1 : ℝ) / 7) = 1 := by
          rw [← Real.rpow_add hβ_pos]; norm_num
        calc 10 * β ^ ((1 : ℝ) / 7) * (C * β ^ (-(1 : ℝ) / 7))
            = 10 * C * (β ^ ((1 : ℝ) / 7) * β ^ (-(1 : ℝ) / 7)) := by ring
          _ = 10 * C := by rw [hinv, mul_one]
      linarith
    have hgrow : 10 * C + 1 ≤ β ^ ((12 : ℝ) / 133) := by
      have hpow_le : ((10 * C + 1) ^ (12 : ℕ)) ^ ((12 : ℝ) / 133) ≤ β ^ ((12 : ℝ) / 133) :=
        Real.rpow_le_rpow (by positivity) hβ_ge_pow (by norm_num)
      have hexp : ((10 * C + 1) ^ (12 : ℕ)) ^ ((12 : ℝ) / 133) =
          (10 * C + 1) ^ ((144 : ℝ) / 133) := by
        rw [← Real.rpow_natCast (10 * C + 1) 12, ← Real.rpow_mul (by positivity)]
        norm_num
      have hmon : 10 * C + 1 ≤ (10 * C + 1) ^ ((144 : ℝ) / 133) := by
        conv_lhs => rw [← Real.rpow_one (10 * C + 1)]
        exact Real.rpow_le_rpow_of_exponent_le hC1 (by norm_num)
      exact hmon.trans (hexp ▸ hpow_le)
    linarith

/-- Repaired distance-to-variety estimate under a local Łojasiewicz inequality with exponent
`2 * α`: any `p'` with `penaltyMu f a β p' ≤ penaltyMu f a β p` (`p ∈ realVariety f`, `β > 0`)
satisfies `‖p' - p‖ ^ (2 * α - 1) ≤ (2 * ‖p - a‖ / c) / β` and
`‖p' - p‖ ≤ (2 * ‖p - a‖ / c) ^ (1 / (2 * α - 1)) * β ^ (-1 / (2 * α - 1))`. -/
theorem thmEst2_repaired_lojasiewicz (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a p p' : EuclideanSpace ℝ (Fin n)) (hp : p ∈ realVariety f)
    {c α β : ℝ} (hc : 0 < c) (hα : 1 ≤ α) (hβ : 0 < β)
    (hloj : c * ‖p' - p‖ ^ (2 * α) ≤ ∑ i : Fin k, evalPoly (f i) p' ^ 2)
    (hmu : penaltyMu f a β p' ≤ penaltyMu f a β p) :
    ‖p' - p‖ ^ (2 * α - 1) ≤ (2 * ‖p - a‖ / c) / β ∧
      ‖p' - p‖ ≤ (2 * ‖p - a‖ / c) ^ ((1 : ℝ) / (2 * α - 1)) *
        β ^ (-(1 : ℝ) / (2 * α - 1)) := by
  have hp_zero : ∑ i : Fin k, evalPoly (f i) p ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [(mem_realVariety_iff f p).mp hp i, sq, mul_zero]
  have h2mu : β * ∑ i : Fin k, evalPoly (f i) p' ^ 2 + ‖p' - a‖ ^ 2 ≤ ‖p - a‖ ^ 2 := by
    rw [penaltyMu_eq, penaltyMu_eq, hp_zero, distSq_def, distSq_def] at hmu; linarith
  have hnorm_le : ‖p' - a‖ ≤ ‖p - a‖ := by
    have hnn : 0 ≤ ∑ i : Fin k, evalPoly (f i) p' ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [mul_nonneg hβ.le hnn, norm_nonneg (p' - a), norm_nonneg (p - a)]
  have hdiff_le : ‖p - a‖ ^ 2 - ‖p' - a‖ ^ 2 ≤ 2 * ‖p - a‖ * ‖p' - p‖ := by
    have htri : ‖p - a‖ - ‖p' - a‖ ≤ ‖p' - p‖ := by
      simpa [sub_sub_sub_cancel_right, norm_sub_rev] using norm_sub_norm_le (p - a) (p' - a)
    rw [show ‖p - a‖ ^ 2 - ‖p' - a‖ ^ 2 = (‖p - a‖ - ‖p' - a‖) * (‖p - a‖ + ‖p' - a‖) by ring]
    exact (mul_le_mul htri (by linarith) (by positivity) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hkey : β * (c * ‖p' - p‖ ^ (2 * α)) ≤ 2 * ‖p - a‖ * ‖p' - p‖ :=
    (mul_le_mul_of_nonneg_left hloj hβ.le).trans (by linarith)
  have hpow_pos : 0 < 2 * α - 1 := by linarith
  have hr_bound : ‖p' - p‖ ^ (2 * α - 1) ≤ (2 * ‖p - a‖ / c) / β := by
    by_cases hr : ‖p' - p‖ = 0
    · rw [hr, Real.zero_rpow hpow_pos.ne']; positivity
    · have hr_pos : 0 < ‖p' - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
      have hsplit : ‖p' - p‖ ^ (2 * α) = ‖p' - p‖ ^ (2 * α - 1) * ‖p' - p‖ := by
        conv_lhs => rw [show 2 * α = (2 * α - 1) + 1 by ring, Real.rpow_add hr_pos, Real.rpow_one]
      rw [hsplit] at hkey
      have hle_cancel := le_of_mul_le_mul_right (by linarith : β * c * ‖p' - p‖ ^ (2 * α - 1) *
        ‖p' - p‖ ≤ 2 * ‖p - a‖ * ‖p' - p‖) hr_pos
      rw [le_div_iff₀ hβ, le_div_iff₀ hc]; linarith
  refine ⟨hr_bound, ?_⟩
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hr_bound
    (div_nonneg zero_le_one hpow_pos.le)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpow_pos.ne', Real.rpow_one,
    div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hβ.le), ← Real.rpow_neg_one,
    ← Real.rpow_mul hβ.le] at hrpow
  simpa [div_eq_mul_inv] using hrpow

/-- Variety-distance Łojasiewicz rate bound: if `p ∈ realVariety f`, `p'` lies in `ball p (δ / 2)`
with `penaltyMu f a β p' ≤ penaltyMu f a β p` (`β ≥ 1`), `f` satisfies a local Łojasiewicz
inequality `c₁ * infDist y (realVariety f) ^ (2 * α) ≤ ∑ i, evalPoly (f i) y ^ 2` on `ball p δ`
(`α ≥ 1`), and `distSq a` satisfies growth `c₂ * ‖q - p‖ ^ (2 * γ) ≤ distSq a q - distSq a p` on
`realVariety f ∩ ball p δ` (`γ ≥ 1 / 2`), then `infDist p' (realVariety f)` decays at rate
`O(β ^ (-1 / (2 * α - 1)))` and `‖p' - p‖` decays at rate
`O(β ^ (-1 / (2 * γ * (2 * α - 1))))`. -/
theorem lojasiewicz_variety_rate_of_penaltyMu_le (f : Fin k → MvPolynomial (Fin n) ℝ)
    {a p p' : EuclideanSpace ℝ (Fin n)} (hp : p ∈ realVariety f)
    {δ β c₁ α c₂ γ : ℝ} (hδ : 0 < δ) (hβ : 1 ≤ β) (hc₁ : 0 < c₁) (hα : 1 ≤ α)
    (hc₂ : 0 < c₂) (hγ : 1 / 2 ≤ γ) (hp'_dist : ‖p' - p‖ < δ / 2)
    (hloj : ∀ y ∈ Metric.ball p δ,
      c₁ * Metric.infDist y (realVariety f) ^ (2 * α) ≤ ∑ i : Fin k, evalPoly (f i) y ^ 2)
    (hgrow : ∀ q ∈ realVariety f ∩ Metric.ball p δ,
      c₂ * ‖q - p‖ ^ (2 * γ) ≤ distSq a q - distSq a p)
    (hmu : penaltyMu f a β p' ≤ penaltyMu f a β p) :
    let R : ℝ := 2 * (‖p - a‖ + δ)
    let C₁ : ℝ := (R / c₁) ^ ((1 : ℝ) / (2 * α - 1))
    let C₂ : ℝ := C₁ + ((R / c₂) * C₁) ^ ((1 : ℝ) / (2 * γ))
    0 < C₁ ∧ 0 < C₂ ∧
      Metric.infDist p' (realVariety f) ≤ C₁ * β ^ (-(1 : ℝ) / (2 * α - 1)) ∧
      ‖p' - p‖ ≤ C₂ * β ^ (-(1 : ℝ) / (2 * γ * (2 * α - 1))) := by
  intro R C₁ C₂
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have h2α1_pos : 0 < 2 * α - 1 := by linarith
  have h2γ_ge1 : 1 ≤ 2 * γ := by linarith
  have h2γ_pos : 0 < 2 * γ := by linarith
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (div_pos hR_pos hc₁) _
  have hC₂_pos : 0 < C₂ :=
    add_pos hC₁_pos (Real.rpow_pos_of_pos (mul_pos (div_pos hR_pos hc₂) hC₁_pos) _)
  let K : Set (EuclideanSpace ℝ (Fin n)) := realVariety f ∩ Metric.closedBall p' ‖p' - p‖
  have hK_compact : IsCompact K :=
    (isCompact_closedBall p' ‖p' - p‖).of_isClosed_subset
      ((isClosed_realVariety f).inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hp_mem_K : p ∈ K := ⟨hp, by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]⟩
  obtain ⟨q, hqK, hq_min⟩ := hK_compact.exists_isMinOn ⟨p, hp_mem_K⟩
    (continuous_const.dist continuous_id).continuousOn
  have hqV : q ∈ realVariety f := hqK.1
  have hq_le_p : ‖p' - q‖ ≤ ‖p' - p‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hqK.2
  set d : ℝ := Metric.infDist p' (realVariety f)
  have hd_eq : d = ‖p' - q‖ := by
    refine le_antisymm ?_ ?_
    · simpa [d, dist_eq_norm] using Metric.infDist_le_dist_of_mem hqV
    · rw [← dist_eq_norm]
      refine (Metric.le_infDist ⟨p, hp⟩).mpr fun x hxV ↦ ?_
      by_cases hxK : x ∈ Metric.closedBall p' ‖p' - p‖
      · exact hq_min ⟨hxV, hxK⟩
      · have hlt : ‖p' - p‖ < dist p' x := by
          simpa [Metric.mem_closedBall, dist_comm] using hxK
        have hqle : dist p' q ≤ ‖p' - p‖ := by simpa [dist_eq_norm] using hq_le_p
        exact hqle.trans hlt.le
  have hqp_lt : ‖q - p‖ < δ := by
    have htri : ‖q - p‖ ≤ ‖p' - q‖ + ‖p' - p‖ := by
      calc ‖q - p‖ = ‖(q - p') + (p' - p)‖ := by abel_nf
        _ ≤ ‖q - p'‖ + ‖p' - p‖ := norm_add_le _ _
        _ = ‖p' - q‖ + ‖p' - p‖ := by rw [norm_sub_rev]
    linarith
  have hq_ball : q ∈ realVariety f ∩ Metric.ball p δ :=
    ⟨hqV, by simpa [Metric.mem_ball, dist_eq_norm] using hqp_lt⟩
  have hp'_ball : p' ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hqa_lt : ‖q - a‖ < ‖p - a‖ + δ := by
    have htri : ‖q - a‖ ≤ ‖q - p‖ + ‖p - a‖ := by
      calc ‖q - a‖ = ‖(q - p) + (p - a)‖ := by abel_nf
        _ ≤ ‖q - p‖ + ‖p - a‖ := norm_add_le _ _
    linarith
  have hp_zero : ∑ i : Fin k, evalPoly (f i) p ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [(mem_realVariety_iff f p).mp hp i, sq, mul_zero]
  have h2mu : β * ∑ i : Fin k, evalPoly (f i) p' ^ 2 + distSq a p' ≤ distSq a p := by
    rw [penaltyMu_eq, penaltyMu_eq, hp_zero, mul_zero, zero_add] at hmu; linarith
  have hd_nn : 0 ≤ d := hd_eq ▸ norm_nonneg _
  have hdiff_le : distSq a q - distSq a p' ≤ R * d := by
    rw [distSq_def, distSq_def]
    have h1 : p' - a = (p' - q) + (q - a) := by abel
    have hsq : ‖p' - a‖ ^ 2 = ‖p' - q‖ ^ 2 + 2 * inner ℝ (p' - q) (q - a) + ‖q - a‖ ^ 2 := by
      rw [h1, norm_add_sq_real]
    have hcs : -inner ℝ (p' - q) (q - a) ≤ ‖p' - q‖ * ‖q - a‖ :=
      (neg_le_abs _).trans (by simpa [abs_neg] using abs_real_inner_le_norm (p' - q) (q - a))
    have h2qa : 2 * ‖q - a‖ ≤ R := by dsimp [R]; linarith
    have hmul_le : 2 * ‖q - a‖ * d ≤ R * d := mul_le_mul_of_nonneg_right h2qa hd_nn
    have hsq_nn : 0 ≤ ‖p' - q‖ ^ 2 := sq_nonneg _
    rw [hd_eq] at hmul_le ⊢
    linarith [mul_comm ‖p' - q‖ ‖q - a‖]
  have hcomb : β * (c₁ * d ^ (2 * α)) + c₂ * ‖q - p‖ ^ (2 * γ) ≤ R * d := by
    have h1 := mul_le_mul_of_nonneg_left (hloj p' hp'_ball) hβ_pos.le
    have h2 := hgrow q hq_ball
    linarith
  have hd_rate : d ≤ C₁ * β ^ (-(1 : ℝ) / (2 * α - 1)) := by
    have hc₂_nn : 0 ≤ c₂ * ‖q - p‖ ^ (2 * γ) :=
      mul_nonneg hc₂.le (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hd0 : d = 0
    · rw [hd0]; positivity
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
      have hsplit : d ^ (2 * α) = d ^ (2 * α - 1) * d := by
        conv_lhs => rw [show 2 * α = (2 * α - 1) + 1 by ring, Real.rpow_add hd_pos, Real.rpow_one]
      have hkey : β * (c₁ * d ^ (2 * α)) ≤ R * d := by linarith
      rw [hsplit] at hkey
      have hle_cancel := le_of_mul_le_mul_right
        (by linarith : β * c₁ * d ^ (2 * α - 1) * d ≤ R * d) hd_pos
      have hbound : d ^ (2 * α - 1) ≤ (R / c₁) * β⁻¹ := by
        calc d ^ (2 * α - 1)
            ≤ R / (β * c₁) := (le_div_iff₀' (mul_pos hβ_pos hc₁)).mpr hle_cancel
          _ = (R / c₁) * β⁻¹ := by ring
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hd_nn _) hbound
        (one_div_nonneg.mpr h2α1_pos.le)
      rw [← Real.rpow_mul hd_nn, mul_one_div_cancel h2α1_pos.ne', Real.rpow_one,
        Real.mul_rpow (div_pos hR_pos hc₁).le (inv_nonneg.mpr hβ_pos.le),
        ← Real.rpow_neg_one β, ← Real.rpow_mul hβ_pos.le] at hrpow
      simpa [C₁, neg_one_mul, neg_div] using hrpow
  have hqp_rate : ‖q - p‖ ≤ ((R / c₂) * C₁) ^ ((1 : ℝ) / (2 * γ)) *
      β ^ (-(1 : ℝ) / (2 * γ * (2 * α - 1))) := by
    have hβ_nn : 0 ≤ β * (c₁ * d ^ (2 * α)) :=
      mul_nonneg hβ_pos.le (mul_nonneg hc₁.le (Real.rpow_nonneg hd_nn _))
    have hqp_pow : ‖q - p‖ ^ (2 * γ) ≤ ((R / c₂) * C₁) * β ^ (-(1 : ℝ) / (2 * α - 1)) := by
      have hc2_le : c₂ * ‖q - p‖ ^ (2 * γ) ≤ R * (C₁ * β ^ (-(1 : ℝ) / (2 * α - 1))) :=
        (by linarith : c₂ * ‖q - p‖ ^ (2 * γ) ≤ R * d).trans
          (mul_le_mul_of_nonneg_left hd_rate hR_pos.le)
      calc ‖q - p‖ ^ (2 * γ)
          ≤ (R * (C₁ * β ^ (-(1 : ℝ) / (2 * α - 1)))) / c₂ := (le_div_iff₀' hc₂).mpr hc2_le
        _ = ((R / c₂) * C₁) * β ^ (-(1 : ℝ) / (2 * α - 1)) := by ring
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hqp_pow
      (one_div_nonneg.mpr h2γ_pos.le)
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h2γ_pos.ne', Real.rpow_one,
      Real.mul_rpow (mul_pos (div_pos hR_pos hc₂) hC₁_pos).le (Real.rpow_nonneg hβ_pos.le _),
      ← Real.rpow_mul hβ_pos.le] at hrpow
    have hexp : (-(1 : ℝ) / (2 * α - 1)) * ((1 : ℝ) / (2 * γ)) =
        -(1 : ℝ) / (2 * γ * (2 * α - 1)) := by
      field_simp [h2α1_pos.ne', h2γ_pos.ne']
    rwa [hexp] at hrpow
  have hexp_le : β ^ (-(1 : ℝ) / (2 * α - 1)) ≤ β ^ (-(1 : ℝ) / (2 * γ * (2 * α - 1))) := by
    refine Real.rpow_le_rpow_of_exponent_le hβ ?_
    have hprod_le : 2 * α - 1 ≤ 2 * γ * (2 * α - 1) :=
      le_mul_of_one_le_left h2α1_pos.le h2γ_ge1
    have hdiv_le : (1 : ℝ) / (2 * γ * (2 * α - 1)) ≤ (1 : ℝ) / (2 * α - 1) :=
      one_div_le_one_div_of_le h2α1_pos hprod_le
    linarith [show -(1 : ℝ) / (2 * α - 1) = -((1 : ℝ) / (2 * α - 1)) by ring,
      show -(1 : ℝ) / (2 * γ * (2 * α - 1)) = -((1 : ℝ) / (2 * γ * (2 * α - 1))) by ring]
  have hp'_rate : ‖p' - p‖ ≤ C₂ * β ^ (-(1 : ℝ) / (2 * γ * (2 * α - 1))) := by
    have htri : ‖p' - p‖ ≤ d + ‖q - p‖ := by
      calc ‖p' - p‖ = ‖(p' - q) + (q - p)‖ := by abel_nf
        _ ≤ ‖p' - q‖ + ‖q - p‖ := norm_add_le _ _
        _ = d + ‖q - p‖ := by rw [hd_eq]
    have hd_rate' : d ≤ C₁ * β ^ (-(1 : ℝ) / (2 * γ * (2 * α - 1))) :=
      hd_rate.trans (mul_le_mul_of_nonneg_left hexp_le hC₁_pos.le)
    dsimp [C₂]
    linarith
  exact ⟨hC₁_pos, hC₂_pos, hd_rate, hp'_rate⟩

/-- Combined repair of the local convergence and rate statements: if `p` is a strict local
minimizer of `distSq a` on `realVariety f` satisfying a local variety-distance Łojasiewicz
inequality (`α ≥ 1`) and strict-minimizer growth (`γ ≥ 1 / 2`) on `ball p δ`, then for all
sufficiently large `β` there is a local minimum `p'` of `penaltyMu f a β` inside `ball p δ`
satisfying the variety-distance and parameter-distance rate bounds (without requiring `p` to be an
isolated zero of `f`). -/
theorem thmEst2_repaired_strictLocalMin_lojasiewicz (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a p : EuclideanSpace ℝ (Fin n))
    (hstrict : Optimization.IsStrictLocalMinOn (distSq a) (realVariety f) p)
    {c₁ α c₂ γ δ : ℝ} (hc₁ : 0 < c₁) (hα : 1 ≤ α) (hc₂ : 0 < c₂) (hγ : 1 / 2 ≤ γ)
    (hδ : 0 < δ)
    (hloj : ∀ y ∈ Metric.ball p δ,
      c₁ * Metric.infDist y (realVariety f) ^ (2 * α) ≤ ∑ i : Fin k, evalPoly (f i) y ^ 2)
    (hgrow : ∀ q ∈ realVariety f ∩ Metric.ball p δ,
      c₂ * ‖q - p‖ ^ (2 * γ) ≤ distSq a q - distSq a p) :
    ∃ C₁ C₂ β₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < β₀ ∧ ∀ β ≥ β₀, ∃ p' : EuclideanSpace ℝ (Fin n),
      IsLocalMin (penaltyMu f a β) p' ∧ ‖p' - p‖ < δ ∧
        Metric.infDist p' (realVariety f) ≤ C₁ * β ^ (-(1 : ℝ) / (2 * α - 1)) ∧
        ‖p' - p‖ ≤ C₂ * β ^ (-(1 : ℝ) / (2 * γ * (2 * α - 1))) := by
  obtain ⟨β₁, _, hconv⟩ := lemInf_repaired_strictLocalMin f a p hstrict (half_pos hδ)
  let R : ℝ := 2 * (‖p - a‖ + δ)
  let C₁ : ℝ := (R / c₁) ^ ((1 : ℝ) / (2 * α - 1))
  let C₂ : ℝ := C₁ + ((R / c₂) * C₁) ^ ((1 : ℝ) / (2 * γ))
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (div_pos hR_pos hc₁) _
  have hC₂_pos : 0 < C₂ :=
    add_pos hC₁_pos (Real.rpow_pos_of_pos (mul_pos (div_pos hR_pos hc₂) hC₁_pos) _)
  refine ⟨C₁, C₂, max β₁ 1, hC₁_pos, hC₂_pos, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun β hβ ↦ ?_⟩
  obtain ⟨p', hloc, hdist_half, hmu⟩ := hconv β ((le_max_left _ _).trans hβ)
  have hrate := lojasiewicz_variety_rate_of_penaltyMu_le f hstrict.1 hδ
    ((le_max_right _ _).trans hβ) hc₁ hα hc₂ hγ hdist_half hloj hgrow hmu
  exact ⟨p', hloc, by linarith, hrate.2.2.1, hrate.2.2.2⟩

/-- Witness showing `thmEst2_repaired_strictLocalMin_lojasiewicz` applies to the
positive-dimensional rank-deficient 1D curve `f = ![X 0 ^ 2]` in `ℝ²` (`p = 0`, `a = (1, 0)`,
`δ = 1`, `c₁ = 1`, `α = 2`, `c₂ = 1`, `γ = 1`). -/
theorem thmEst2_repaired_curve_witness :
    let f : Fin 1 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0 ^ 2]
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    p ∈ realVariety f ∧
      (Set.range fun t : ℝ ↦ WithLp.toLp 2 ![0, t]) = realVariety f ∧
      (∀ x ∈ realVariety f, ¬ IsFullRowRankAt f x ∧ HasNullityGeTwo f x) ∧
      a ∉ realVariety f ∧
      Optimization.IsStrictLocalMinOn (distSq a) (realVariety f) p ∧
      (∀ y ∈ Metric.ball p 1,
        (1 : ℝ) * Metric.infDist y (realVariety f) ^ (2 * (2 : ℝ)) ≤
          ∑ i : Fin 1, evalPoly (f i) y ^ 2) ∧
      (∀ q ∈ realVariety f ∩ Metric.ball p 1,
        (1 : ℝ) * ‖q - p‖ ^ (2 * (1 : ℝ)) ≤ distSq a q - distSq a p) ∧
      ∃ C₁ C₂ β₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < β₀ ∧ ∀ β ≥ β₀, ∃ p' : EuclideanSpace ℝ (Fin 2),
        IsLocalMin (penaltyMu f a β) p' ∧ ‖p' - p‖ < 1 ∧
          Metric.infDist p' (realVariety f) ≤ C₁ * β ^ (-(1 : ℝ) / (2 * (2 : ℝ) - 1)) ∧
          ‖p' - p‖ ≤ C₂ * β ^ (-(1 : ℝ) / (2 * (1 : ℝ) * (2 * (2 : ℝ) - 1))) := by
  intro f p a
  have hf0 : f 0 = MvPolynomial.X 0 ^ 2 := rfl
  have heval : ∀ x : EuclideanSpace ℝ (Fin 2), evalPoly (f 0) x = x 0 ^ 2 := fun x ↦ by
    simp [hf0, evalPoly_def]
  have hx0_of_mem : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ realVariety f → x 0 = 0 :=
    fun {x} hx ↦ sq_eq_zero_iff.mp (by simpa [heval] using (mem_realVariety_iff f x).mp hx 0)
  have hp_mem : p ∈ realVariety f :=
    (mem_realVariety_iff f p).mpr fun i ↦ by fin_cases i; simp [heval, p]
  have hrange : (Set.range fun t : ℝ ↦ WithLp.toLp 2 ![0, t]) = realVariety f := by
    refine Set.ext fun x ↦ ⟨?_, fun hx ↦ ⟨x 1, ?_⟩⟩
    · rintro ⟨t, rfl⟩
      exact (mem_realVariety_iff f _).mpr fun i ↦ by fin_cases i; simp [heval]
    · ext i; fin_cases i
      · exact (hx0_of_mem hx).symm
      · rfl
  have hrank : ∀ x ∈ realVariety f, ¬ IsFullRowRankAt f x ∧ HasNullityGeTwo f x := by
    intro x hx
    have hx0 := hx0_of_mem hx
    have hnot : ¬ IsFullRowRankAt f x := by
      intro hsurj
      obtain ⟨v, hv⟩ := hsurj (fun _ ↦ 1)
      have h0 := congrFun hv 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply,
        hf0, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X] at h0
      have hx0' : x.ofLp 0 = 0 := hx0
      simp [hx0'] at h0
    exact ⟨hnot, hasNullityGeTwo_of_not_isFullRowRankAt_one f x (le_refl 2) hnot⟩
  have ha_not : a ∉ realVariety f := fun hmem ↦ by
    have h0 := (mem_realVariety_iff f a).mp hmem 0
    simp [heval, a] at h0
  have hdist_eq : ∀ q ∈ realVariety f, distSq a q - distSq a p = ‖q - p‖ ^ 2 := fun q hq ↦ by
    have hq0 := hx0_of_mem hq
    rw [distSq_eq_sum, distSq_eq_sum, sub_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [p, a, hq0, Real.norm_eq_abs]
  have hstrict : Optimization.IsStrictLocalMinOn (distSq a) (realVariety f) p := by
    refine ⟨hp_mem, Filter.Eventually.of_forall fun q hq hne ↦ ?_⟩
    have hpos : 0 < ‖q - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    linarith [hdist_eq q hq]
  have hloj : ∀ y ∈ Metric.ball p 1,
      (1 : ℝ) * Metric.infDist y (realVariety f) ^ (2 * (2 : ℝ)) ≤
        ∑ i : Fin 1, evalPoly (f i) y ^ 2 := by
    intro y _
    let qy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y 1]
    have hqy_mem : qy ∈ realVariety f :=
      (mem_realVariety_iff f qy).mpr fun i ↦ by fin_cases i; simp [heval, qy]
    have hinf_le : Metric.infDist y (realVariety f) ≤ ‖y - qy‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hqy_mem
    have hpow4 : Metric.infDist y (realVariety f) ^ 4 ≤ ‖y - qy‖ ^ 4 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hinf_le 4
    have hnorm_sq : ‖y - qy‖ ^ 2 = y 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [qy, Real.norm_eq_abs]
    have hrhs : ∑ i : Fin 1, evalPoly (f i) y ^ 2 = (‖y - qy‖ ^ 2) ^ 2 := by
      rw [Fin.sum_univ_one, heval, hnorm_sq]
    rw [hrhs, one_mul, show (2 : ℝ) * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith [show ‖y - qy‖ ^ 4 = (‖y - qy‖ ^ 2) ^ 2 by ring]
  have hgrow : ∀ q ∈ realVariety f ∩ Metric.ball p 1,
      (1 : ℝ) * ‖q - p‖ ^ (2 * (1 : ℝ)) ≤ distSq a q - distSq a p := by
    intro q hq
    rw [one_mul, show (2 : ℝ) * (1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      hdist_eq q hq.1]
  exact ⟨hp_mem, hrange, hrank, ha_not, hstrict, hloj, hgrow,
    thmEst2_repaired_strictLocalMin_lojasiewicz f a p hstrict (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hloj hgrow⟩

end RateEstimates

section Regularity

variable {n k : ℕ}

private lemma finite_criticalMap_preimage_of_isRegularValue
    (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ) {a : EuclideanSpace ℝ (Fin n)}
    (ha : TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (criticalMap f β) a) :
    (criticalMap f β ⁻¹' {a}).Finite := by
  let E := EuclideanSpace ℝ (Fin n)
  let G := criticalSys f β a.ofLp
  let s : Set (Fin n → ℝ) := TauCeti.affineZeroLocus G
  have hs_semi : TauCeti.IsSemialgebraic s := by
    rw [show s = ⋂ i : Fin n, {v : Fin n → ℝ | MvPolynomial.eval v (G i) = 0} from
      Set.ext fun v ↦ by simp [s, TauCeti.mem_affineZeroLocus]]
    exact TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_eq_zero (G i)
  have hinjOn : Set.InjOn (_root_.connectedComponentIn s) s := by
    intro v₁ hv₁ v₂ hv₂ heq
    let x : E := WithLp.toLp 2 v₁
    have hx : criticalMap f β x = a := (criticalMap_eq_iff f β a x).mpr hv₁
    have hsurj := TauCeti.isRegularPoint_iff_surjective_fderiv.mp (ha.isRegularPoint hx)
    let e : E ≃L[ℝ] E :=
      (LinearEquiv.ofBijective (fderiv ℝ (criticalMap f β) x : E →ₗ[ℝ] E)
        ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩).toContinuousLinearEquiv
    have hstr : HasStrictFDerivAt (criticalMap f β) (e : E →L[ℝ] E) x := by
      have he : (e : E →L[ℝ] E) = fderiv ℝ (criticalMap f β) x := by ext w; rfl
      simpa [he] using (contDiff_criticalMap f β 1).hasStrictFDerivAt one_ne_zero (x := x)
    let Φ := hstr.toOpenPartialHomeomorph (criticalMap f β)
    let U : Set (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).symm ⁻¹' Φ.source
    have hUo : IsOpen U := Φ.open_source.preimage (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
    have hv₁U : v₁ ∈ U := hstr.mem_toOpenPartialHomeomorph_source
    have hUs : U ∩ s ⊆ {v₁} := fun w ⟨hwU, hws⟩ ↦ congr_arg WithLp.ofLp <|
      Φ.injOn hwU hstr.mem_toOpenPartialHomeomorph_source <| by
        simpa [Φ, hstr.toOpenPartialHomeomorph_coe] using
          ((criticalMap_eq_iff f β a (WithLp.toLp 2 w)).mpr hws).trans hx.symm
    have hcomp1 : _root_.connectedComponentIn s v₁ = {v₁} := by
      refine Set.Subset.antisymm (fun y hy ↦ by_contra fun hne ↦ ?_)
        (Set.singleton_subset_iff.mpr (mem_connectedComponentIn hv₁))
      obtain ⟨z, hzs, hzU, hzv⟩ := isPreconnected_connectedComponentIn U {v₁}ᶜ hUo
        isOpen_compl_singleton
        (fun z _ ↦ by by_cases hz : z = v₁ <;> [exact Or.inl (hz ▸ hv₁U); exact Or.inr hz])
        ⟨v₁, mem_connectedComponentIn hv₁, hv₁U⟩ ⟨y, hy, hne⟩
      exact hzv (hUs ⟨hzU, connectedComponentIn_subset s v₁ hzs⟩)
    exact (hcomp1 ▸ (heq ▸ mem_connectedComponentIn hv₂ :
      v₂ ∈ _root_.connectedComponentIn s v₁)).symm
  rw [show criticalMap f β ⁻¹' {a} = WithLp.ofLp ⁻¹' s from
    Set.ext fun x ↦ criticalMap_eq_iff f β a x]
  exact (Set.Finite.of_finite_image hs_semi.finite_image_connectedComponentIn
    hinjOn).preimage (EuclideanSpace.equiv (Fin n) ℝ).injective.injOn

/-- For `volume`-almost all `a : EuclideanSpace ℝ (Fin n)`, `a` is a regular value of
`criticalMap f β`. -/
theorem isRegularValue_ae_criticalMap (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ) :
    ∀ᵐ a : EuclideanSpace ℝ (Fin n) ∂volume,
      TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (criticalMap f β) a := by
  let E := EuclideanSpace ℝ (Fin n)
  let I := 𝓘(ℝ, E)
  have hnull := TauCeti.isNullSet_image_criticalPoints (I := I) (J := I) rfl
    ((contDiff_criticalMap f β 1).differentiable one_ne_zero).mdifferentiable
  have hchart := hnull.chartwise (0 : E) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.addHaar
  dsimp only [E, I] at hchart
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_source, Set.inter_univ,
    PartialEquiv.refl_coe, Set.image_id,
    (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume] at hchart
  rw [ae_iff]; convert hchart using 2; ext a; simp [TauCeti.isRegularValue_iff_notMem_image]

/-- For `volume`-almost all `a : EuclideanSpace ℝ (Fin n)` and any `β ≥ 0`, the fiber
`criticalMap f β ⁻¹' {a}` is nonempty, finite, and consists entirely of regular points of
`criticalMap f β`. -/
theorem lem_regular (f : Fin k → MvPolynomial (Fin n) ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ᵐ a : EuclideanSpace ℝ (Fin n) ∂volume,
      (criticalMap f β ⁻¹' {a}).Nonempty ∧
        (criticalMap f β ⁻¹' {a}).Finite ∧
        ∀ x ∈ criticalMap f β ⁻¹' {a},
          TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (criticalMap f β) x := by
  filter_upwards [isRegularValue_ae_criticalMap f β] with a ha
  exact ⟨criticalMap_preimage_nonempty f a hβ,
    finite_criticalMap_preimage_of_isRegularValue f β ha, fun x hx ↦ ha.isRegularPoint hx⟩

end Regularity

end Papers.arxiv_2101_12453
