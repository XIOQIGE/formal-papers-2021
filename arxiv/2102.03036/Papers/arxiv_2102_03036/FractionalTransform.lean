module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zezu Liang, Yuan Liu, Tat-Ming Lok, Kaibin
   Huang, "Multi-Cell Mobile Edge Computing: Joint Service Migration and Resource Allocation",
   arXiv:2102.03036 (v1), https://arxiv.org/abs/2102.03036. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2102_03036.SystemModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Fractional Programming Transformation and Sum-of-Ratios Newton Updates

Parameterized subtractive-form problem `(P2)`, Theorem 1 (equivalence with `(P1')` at KKT
multipliers), and the Section 3.3 outer Newton-Armijo parameter updates from `arXiv:2102.03036v1`
under standard Lean axioms.

## Main declarations
- `(P2)` and optimality conditions: `p2Obj`, `p2ReducedObj`, `p2Obj_eq_p2ReducedObj_sub`,
  `isMaxOn_p2Obj_iff_isMaxOn_p2ReducedObj`, `concaveOn_p2ReducedObj`, `concaveOn_p2Obj`,
  `IsSumOfRatiosCond`, `p2Obj_eq_zero_of_isSumOfRatiosCond`, `optAlpha`, `optBeta`, `optGamma`,
  `isSumOfRatiosCond_optParams`.
- Theorem 1 & attainment: `theorem1_fractionalTransform`,
  `isMaxOn_p2ReducedObj_of_isMaxOn_p1RelaxedObj`, `exists_isMaxOn_p2ReducedObj`,
  `hasDerivAt_p1RelaxedObj_nonpos_of_isMaxOn_p2Obj`.
- Sum-of-ratios Newton-Armijo updates & counterexample: `sorDenom`, `sorPsi1`, `sorPsi2`, `sorPsi3`,
  `sorResidualSq`, `newtonAlpha`, `newtonBeta`, `newtonGamma`, `sorResidualSq_newtonUpdate`,
  `armijoCond`, `armijoMinExp`, `sorResidualSq_newtonStep_lt`,
  `sec31_sec33_global_opt_and_uniqueness_counterexample`.
- Non-vacuity witness: `sampleTwoCell_fractionalTransform_nonvacuity`.

## Source correspondence & errata
`multicell_MEC.tex` (`arXiv:2102.03036v1`): Sec 3.1
(`\label{theorem1}`, `\eqref{eqn:ob3}`, `\eqref{eqn:condi1}`–`\eqref{eqn:condi3}`), Sec 3.2
(`\eqref{eqn:ob4}`), Sec 3.3 (`\label{sec:stage3}`, `\eqref{eqn:parameterupdate1}`–
`\eqref{eqn:mk}`), and Appendix A (`\label{eqn:A}`–`\label{eqn:4}`).

- **Sec 3.1 / Sec 3.3 converse, multiplier uniqueness, and outer global optimality**
  (`multicell_MEC.tex:228, 355, 370, 438`; cf. `476, 661`): Because `(P1')` is nonconvex,
  satisfying `IsSumOfRatiosCond` (`(12)–(14)`) together with `(P2)` global optimality yields KKT
  directional stationarity (`hasDerivAt_p1RelaxedObj_nonpos_of_isMaxOn_p2Obj`), not global `(P1')`
  optimality, uniqueness of `(α*, β*, γ*)`, or global convergence of the outer Algorithm 2 loop
  (`sec31_sec33_global_opt_and_uniqueness_counterexample`).
- **Armijo exponent `armijoMinExp`** (`\eqref{eqn:mk}`, `multicell_MEC.tex:361–368`): Because
  `q_{k,n}` and `x_{k,n}` are held fixed across the line-search inequality `(29)`, `m = 0` (`ζ = 1`)
  reduces the updated residual to `0` and already satisfies `armijoCond` whenever `ε < 1`.
-/

public section

namespace Papers.arxiv_2102_03036

open Finset

/-! ### 1. Problem `(P2)` and Sum-of-Ratios Optimality Conditions -/

/-- Objective function of the parameterized subtractive-form problem `(P2)`. -/
noncomputable def p2Obj {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N,
      α k n * (x k n * ω k - β k n * (1 / r k n + (1 + d n) ^ (y n - 1) / f k n)) +
    ∑ k : Fin K, ∑ n : Fin N, (x k n * z k n - γ k n)
theorem p2Obj_def {K N : ℕ} : p2Obj (K := K) (N := N) = fun ω r f d z α β γ x y ↦
    ∑ k, ∑ n, α k n * (x k n * ω k - β k n * (1 / r k n + (1 + d n) ^ (y n - 1) / f k n)) +
      ∑ k, ∑ n, (x k n * z k n - γ k n) := by rfl
@[simp, grind =] theorem p2Obj_apply {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) :
    p2Obj ω r f d z α β γ x y = ∑ k, ∑ n,
        α k n * (x k n * ω k - β k n * ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n)) +
      ∑ k, ∑ n, (x k n * z k n - γ k n) := by simp [p2Obj]

/-- Reduced objective of `(P2)` after omitting constant terms in `(α, β, γ, r)`. -/
noncomputable def p2ReducedObj {K N : ℕ} (ω : Fin K → ℝ) (_r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z α β x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N, x k n * (α k n * ω k + z k n) -
    ∑ n : Fin N, (∑ k : Fin K, α k n * β k n / f k n) * (1 + d n) ^ (y n - 1)
theorem p2ReducedObj_def {K N : ℕ} : p2ReducedObj (K := K) (N := N) =
    fun ω _r f d z α β x y ↦ ∑ k, ∑ n, x k n * (α k n * ω k + z k n) -
      ∑ n, (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (y n - 1) := by rfl
@[simp, grind =] theorem p2ReducedObj_apply {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z α β x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) :
    p2ReducedObj ω r f d z α β x y = ∑ k, ∑ n, x k n * (α k n * ω k + z k n) -
      ∑ n, (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (y n - 1) := by rfl

/-- Exact algebraic identity relating `p2Obj` and `p2ReducedObj` modulo additive constants. -/
theorem p2Obj_eq_p2ReducedObj_sub {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) :
    p2Obj ω r f d z α β γ x y = p2ReducedObj ω r f d z α β x y -
      (∑ k, ∑ n, α k n * β k n / r k n + ∑ k, ∑ n, γ k n) := by
  rw [p2Obj_apply, p2ReducedObj_apply]
  have hswap : ∑ n, (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (y n - 1) =
      ∑ k, ∑ n, α k n * (β k n * ((1 + d n) ^ (y n - 1) / f k n)) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcomm : ∑ k, ∑ n, x k n * (α k n * ω k) = ∑ k, ∑ n, α k n * (x k n * ω k) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    div_eq_mul_inv, mul_assoc] at hcomm hswap ⊢
  rw [hcomm, hswap]; ring

/-- Equivalence of maximizers for `p2Obj` and `p2ReducedObj` over any constraint set `S`. -/
theorem isMaxOn_p2Obj_iff_isMaxOn_p2ReducedObj {K N : ℕ} (ω : Fin K → ℝ)
    (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ) (z α β γ : Fin K → Fin N → ℝ)
    (S : Set ((Fin K → Fin N → ℝ) × (Fin N → ℝ))) (pStar : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) :
    IsMaxOn (fun p ↦ p2Obj ω r f d z α β γ p.1 p.2) S pStar ↔
      IsMaxOn (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2) S pStar := by
  simp only [isMaxOn_iff, p2Obj_eq_p2ReducedObj_sub, sub_le_sub_iff_right]

/-- Global concavity of `p2ReducedObj` in `(x, y)` for `α, β ≥ 0`, `f > 0`, `d > 0`. -/
theorem concaveOn_p2ReducedObj {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z α β : Fin K → Fin N → ℝ) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n)
    (hα : ∀ k n, 0 ≤ α k n) (hβ : ∀ k n, 0 ≤ β k n) :
    ConcaveOn ℝ Set.univ
      (fun p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ↦ p2ReducedObj ω r f d z α β p.1 p.2) := by
  let L : ((Fin K → Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ∑ k, ∑ n, p.1 k n * (α k n * ω k + z k n)
      map_add' := fun p q ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c p ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  let term : Fin N → ((Fin K → Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun n p ↦
    -((∑ k, α k n * β k n / f k n) * (1 + d n) ^ (p.2 n - 1))
  have hterm : ∀ n, ConcaveOn ℝ Set.univ (term n) := fun n ↦ by
    have hpow := convexOn_rpow_left (by linarith [hd n] : 0 < 1 + d n)
    have hc : 0 ≤ ∑ k, α k n * β k n / f k n :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg (hα k n) (hβ k n)) (hf k n).le
    refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    have hlin : (a • p + b • q).2 n - 1 = a * (p.2 n - 1) + b * (q.2 n - 1) := by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nth_rw 1 [← hab]; ring
    have hconv : (1 + d n) ^ ((a • p + b • q).2 n - 1) ≤
        a * (1 + d n) ^ (p.2 n - 1) + b * (1 + d n) ^ (q.2 n - 1) := by
      rw [hlin]; simpa only [smul_eq_mul] using hpow.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hmul := mul_le_mul_of_nonneg_left hconv hc
    simp only [term, smul_eq_mul]; linarith
  have hsum : ConcaveOn ℝ Set.univ (∑ n : Fin N, term n) :=
    Finset.sum_induction term (fun g ↦ ConcaveOn ℝ Set.univ g) (fun _ _ ha hb ↦ ha.add hb)
      (concaveOn_const 0 convex_univ) fun n _ ↦ hterm n
  have heq : (fun p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ↦ p2ReducedObj ω r f d z α β p.1 p.2) =
      (fun p ↦ L p) + ∑ n : Fin N, term n := by
    ext p; simp [L, term, p2ReducedObj_apply, sub_eq_add_neg, Finset.sum_neg_distrib]
  rw [heq]; exact (L.concaveOn convex_univ).add hsum

/-- Global concavity of `p2Obj` in `(x, y)` for `α, β ≥ 0`, `f > 0`, `d > 0`. -/
theorem concaveOn_p2Obj {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (z α β γ : Fin K → Fin N → ℝ) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n)
    (hα : ∀ k n, 0 ≤ α k n) (hβ : ∀ k n, 0 ≤ β k n) :
    ConcaveOn ℝ Set.univ
      (fun p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ↦ p2Obj ω r f d z α β γ p.1 p.2) := by
  have heq : (fun p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ↦ p2Obj ω r f d z α β γ p.1 p.2) =
      (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2) + fun _ ↦
        -(∑ k, ∑ n, α k n * β k n / r k n + ∑ k, ∑ n, γ k n) := by
    ext p; rw [Pi.add_apply, p2Obj_eq_p2ReducedObj_sub, sub_eq_add_neg]
  rw [heq]; exact (concaveOn_p2ReducedObj ω r f d z α β hf hd hα hβ).add_const _

/-- Continuity of `p2ReducedObj` in `(x, y)` under `d > 0`. -/
theorem continuous_p2ReducedObj {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    {d : Fin N → ℝ} (z α β : Fin K → Fin N → ℝ) (hd : ∀ n, 0 < d n) :
    Continuous
      (fun p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ↦ p2ReducedObj ω r f d z α β p.1 p.2) := by
  simp only [p2ReducedObj_apply]
  have hterm : ∀ n, Continuous fun p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ↦
      (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (p.2 n - 1) := fun n ↦
    Continuous.mul continuous_const
      (Continuous.rpow continuous_const (by fun_prop) fun _ ↦ Or.inl (by linarith [hd n]))
  fun_prop

/-- Global attainment of `(P2)` in reduced form on `relaxedFeasSet M` whenever `K ≤ ∑ n, M n`. -/
theorem exists_isMaxOn_p2ReducedObj {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    {d : Fin N → ℝ} (z α β : Fin K → Fin N → ℝ) {M : Fin N → ℕ} (hd : ∀ n, 0 < d n)
    (hKM : K ≤ ∑ n, M n) :
    ∃ p ∈ relaxedFeasSet (K := K) M,
      IsMaxOn (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2) (relaxedFeasSet M) p :=
  (isCompact_relaxedFeasSet K M).exists_isMaxOn (nonempty_relaxedFeasSet_of_le K hKM)
    (continuous_p2ReducedObj ω r f z α β hd).continuousOn

/-- Sum-of-ratios optimality conditions `(12)–(14)` linking `(α, β, γ)` and `(x, y)`. -/
def IsSumOfRatiosCond {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) : Prop :=
  (∀ k n, α k n * (1 / r k n + (1 + d n) ^ (y n - 1) / f k n) - 1 = 0) ∧
  (∀ k n, β k n * (1 / r k n + (1 + d n) ^ (y n - 1) / f k n) - x k n * ω k = 0) ∧
  (∀ k n, γ k n - x k n * z k n = 0)
theorem isSumOfRatiosCond_def {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) :
    IsSumOfRatiosCond ω r f d z α β γ x y =
      ((∀ k n, α k n * (1 / r k n + (1 + d n) ^ (y n - 1) / f k n) - 1 = 0) ∧
      (∀ k n, β k n * (1 / r k n + (1 + d n) ^ (y n - 1) / f k n) - x k n * ω k = 0) ∧
      (∀ k n, γ k n - x k n * z k n = 0)) := by rfl
@[simp, grind =] theorem isSumOfRatiosCond_iff {K N : ℕ} {ω : Fin K → ℝ}
    {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ} {z α β γ x : Fin K → Fin N → ℝ} {y : Fin N → ℝ} :
    IsSumOfRatiosCond ω r f d z α β γ x y ↔
      (∀ k n, α k n * ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n) - 1 = 0) ∧
      (∀ k n, β k n * ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n) - x k n * ω k = 0) ∧
      (∀ k n, γ k n - x k n * z k n = 0) := by simp [IsSumOfRatiosCond]

/-- Vanishing of `p2Obj` whenever `(α, β, γ, x, y)` satisfies `IsSumOfRatiosCond`. -/
theorem p2Obj_eq_zero_of_isSumOfRatiosCond {K N : ℕ} {ω : Fin K → ℝ} {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} {z α β γ x : Fin K → Fin N → ℝ} {y : Fin N → ℝ}
    (h : IsSumOfRatiosCond ω r f d z α β γ x y) : p2Obj ω r f d z α β γ x y = 0 := by
  rcases isSumOfRatiosCond_iff.mp h with ⟨_, h2, h3⟩; rw [p2Obj_apply]
  have hz1 : ∀ k n, x k n * ω k - β k n * ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n) = 0 :=
    fun k n ↦ by linarith [h2 k n]
  simp [hz1, fun k n ↦ sub_eq_zero.mpr (sub_eq_zero.mp (h3 k n)).symm]

/-- Optimal multiplier `α*_{k,n}` solving `(12)` at `y`. -/
noncomputable def optAlpha {K N : ℕ} (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (y : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  1 / (1 / r k n + (1 + d n) ^ (y n - 1) / f k n)
theorem optAlpha_def {K N : ℕ} : optAlpha (K := K) (N := N) =
    fun r f d y k n ↦ 1 / (1 / r k n + (1 + d n) ^ (y n - 1) / f k n) := by rfl
@[simp, grind =] theorem optAlpha_apply {K N : ℕ} (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (y : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    optAlpha r f d y k n = ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n)⁻¹ := by simp [optAlpha]

/-- Optimal multiplier `β*_{k,n}` solving `(13)` at `(x, y)`. -/
noncomputable def optBeta {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  x k n * ω k / (1 / r k n + (1 + d n) ^ (y n - 1) / f k n)
theorem optBeta_def {K N : ℕ} : optBeta (K := K) (N := N) =
    fun ω r f d x y k n ↦ x k n * ω k / (1 / r k n + (1 + d n) ^ (y n - 1) / f k n) := by rfl
@[simp, grind =] theorem optBeta_apply {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    optBeta ω r f d x y k n =
      x k n * ω k / ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n) := by simp [optBeta]

/-- Optimal multiplier `γ*_{k,n}` solving `(14)` at `x`. -/
def optGamma {K N : ℕ} (z x : Fin K → Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ := x k n * z k n
theorem optGamma_def {K N : ℕ} :
    optGamma (K := K) (N := N) = fun z x k n ↦ x k n * z k n := by rfl
@[simp, grind =] theorem optGamma_apply {K N : ℕ} (z x : Fin K → Fin N → ℝ) (k : Fin K)
    (n : Fin N) : optGamma z x k n = x k n * z k n := by rfl

/-- Strict positivity of `optAlpha` under `r > 0`, `f > 0`, `d > 0`. -/
theorem optAlpha_pos {K N : ℕ} {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ} {y : Fin N → ℝ}
    {k : Fin K} {n : Fin N} (hr : 0 < r k n) (hf : 0 < f k n) (hd : 0 < d n) :
    0 < optAlpha r f d y k n := by
  rw [optAlpha_apply, inv_pos]
  exact add_pos (inv_pos.mpr hr) (div_pos (Real.rpow_pos_of_pos (by linarith) _) hf)

/-- Nonnegativity of `optBeta` under `ω ≥ 0`, `x ≥ 0`, `r > 0`, `f > 0`, `d > 0`. -/
theorem optBeta_nonneg {K N : ℕ} {ω : Fin K → ℝ} {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ}
    {x : Fin K → Fin N → ℝ} {y : Fin N → ℝ} {k : Fin K} {n : Fin N}
    (hω : 0 ≤ ω k) (hr : 0 < r k n) (hf : 0 < f k n) (hd : 0 < d n) (hx : 0 ≤ x k n) :
    0 ≤ optBeta ω r f d x y k n := by
  rw [optBeta_apply]
  exact div_nonneg (mul_nonneg hx hω)
    (add_pos (inv_pos.mpr hr) (div_pos (Real.rpow_pos_of_pos (by linarith) _) hf)).le

/-- Nonnegativity of `optGamma` under `z ≥ 0` and `x ≥ 0`. -/
theorem optGamma_nonneg {K N : ℕ} {z x : Fin K → Fin N → ℝ} {k : Fin K} {n : Fin N}
    (hz : 0 ≤ z k n) (hx : 0 ≤ x k n) : 0 ≤ optGamma z x k n := mul_nonneg hx hz

/-- The explicit multipliers `(optAlpha, optBeta, optGamma)` satisfy `IsSumOfRatiosCond`. -/
theorem isSumOfRatiosCond_optParams {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (z x : Fin K → Fin N → ℝ) (y : Fin N → ℝ)
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) :
    IsSumOfRatiosCond ω r f d z (optAlpha r f d y) (optBeta ω r f d x y) (optGamma z x) x y := by
  have hq : ∀ k n, (r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n ≠ 0 := fun k n ↦
    (add_pos (inv_pos.mpr (hr k n))
      (div_pos (Real.rpow_pos_of_pos (by linarith [hd n]) _) (hf k n))).ne'
  rw [isSumOfRatiosCond_iff]
  refine ⟨fun k n ↦ ?_, fun k n ↦ ?_, fun k n ↦ ?_⟩
  · simp only [optAlpha_apply]; rw [inv_mul_cancel₀ (hq k n), sub_self]
  · simp only [optBeta_apply]; rw [div_mul_cancel₀ _ (hq k n), sub_self]
  · simp [optGamma_apply]

/-! ### 2. Theorem 1: Fractional Transform Equivalence and Directional Converse -/

private noncomputable def segTerm {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z xStar : Fin K → Fin N → ℝ) (yStar : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  ((x k n - xStar k n) * ω k * ((r k n)⁻¹ + (1 + d n) ^ (yStar n - 1) / f k n) -
    xStar k n * ω k *
      (Real.log (1 + d n) * (y n - yStar n) * (1 + d n) ^ (yStar n - 1) / f k n)) /
      ((r k n)⁻¹ + (1 + d n) ^ (yStar n - 1) / f k n) ^ 2 +
    (x k n - xStar k n) * z k n

private noncomputable def segDeriv {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z xStar : Fin K → Fin N → ℝ) (yStar : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N, segTerm ω r f d z xStar yStar x y k n

private theorem hasDerivAt_segCoord {ι : Type*} (a b : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ ((1 - t) • a + t • b) i) (b i - a i) 0 := by
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, add_comm] using
    (((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (a i)).fun_add
      ((hasDerivAt_id 0).mul_const (b i))

private theorem hasDerivAt_segMatrix {ι κ : Type*} (a b : ι → κ → ℝ) (i : ι) (j : κ) :
    HasDerivAt (fun t : ℝ ↦ ((1 - t) • a + t • b) i j) (b i j - a i j) 0 :=
  hasDerivAt_segCoord (a i) (b i) j

private theorem hasDerivAt_segDenom {K N : ℕ} (r f : Fin K → Fin N → ℝ) {d : Fin N → ℝ}
    (yStar y : Fin N → ℝ) (hd : ∀ n, 0 < d n) (k : Fin K) (n : Fin N) :
    HasDerivAt (fun t : ℝ ↦ (r k n)⁻¹ + (1 + d n) ^ (((1 - t) • yStar + t • y) n - 1) / f k n)
      (Real.log (1 + d n) * (y n - yStar n) * (1 + d n) ^ (yStar n - 1) / f k n) 0 := by
  have hexp : HasDerivAt (fun t : ℝ ↦ ((1 - t) • yStar + t • y) n - 1) (y n - yStar n) 0 := by
    simpa using (hasDerivAt_segCoord yStar y n).sub_const 1
  have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + d n) ^ (((1 - t) • yStar + t • y) n - 1))
      (Real.log (1 + d n) * (y n - yStar n) * (1 + d n) ^ (yStar n - 1)) 0 := by
    simpa using hexp.const_rpow (by linarith [hd n])
  simpa using (hrpow.div_const (f k n)).const_add (r k n)⁻¹

private theorem hasDerivAt_p1RelaxedObj_segment {K N : ℕ} (ω : Fin K → ℝ)
    {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ} (z xStar : Fin K → Fin N → ℝ) (yStar : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ)
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) :
    HasDerivAt
      (fun t : ℝ ↦ p1RelaxedObj ω r f d z ((1 - t) • xStar + t • x) ((1 - t) • yStar + t • y))
      (segDeriv ω r f d z xStar yStar x y) 0 := by
  have hterm : ∀ k n, HasDerivAt
      (fun t : ℝ ↦ ((1 - t) • xStar + t • x) k n * ω k /
        ((r k n)⁻¹ + (1 + d n) ^ (((1 - t) • yStar + t • y) n - 1) / f k n) +
        ((1 - t) • xStar + t • x) k n * z k n)
      (segTerm ω r f d z xStar yStar x y k n) 0 := fun k n ↦ by
    have hq0 : (r k n)⁻¹ + (1 + d n) ^ (yStar n - 1) / f k n ≠ 0 := (add_pos
      (inv_pos.mpr (hr k n)) (div_pos (Real.rpow_pos_of_pos (by linarith [hd n]) _) (hf k n))).ne'
    have hdiv := ((hasDerivAt_segMatrix xStar x k n).mul_const (ω k)).fun_div
      (hasDerivAt_segDenom r f yStar y hd k n) (by simpa using hq0)
    simp only [sub_zero, one_smul, zero_smul, add_zero] at hdiv
    simpa only [segTerm] using hdiv.fun_add ((hasDerivAt_segMatrix xStar x k n).mul_const (z k n))
  refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun n _ ↦
    hterm k n).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [p1RelaxedObj_apply, Finset.sum_add_distrib]

private theorem hasDerivAt_p2Obj_segment {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (z α β γ xStar : Fin K → Fin N → ℝ) (yStar : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ)
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n)
    (hcond : IsSumOfRatiosCond ω r f d z α β γ xStar yStar) :
    HasDerivAt
      (fun t : ℝ ↦ p2Obj ω r f d z α β γ ((1 - t) • xStar + t • x) ((1 - t) • yStar + t • y))
      (segDeriv ω r f d z xStar yStar x y) 0 := by
  rcases isSumOfRatiosCond_iff.mp hcond with ⟨h1, h2, _⟩
  have hterm : ∀ k n, HasDerivAt (fun t : ℝ ↦ α k n * (((1 - t) • xStar + t • x) k n * ω k -
      β k n * ((r k n)⁻¹ + (1 + d n) ^ (((1 - t) • yStar + t • y) n - 1) / f k n)) +
      (((1 - t) • xStar + t • x) k n * z k n - γ k n))
      (segTerm ω r f d z xStar yStar x y k n) 0 := fun k n ↦ by
    have h12 := ((((hasDerivAt_segMatrix xStar x k n).mul_const (ω k)).sub
      ((hasDerivAt_segDenom r f yStar y hd k n).const_mul (β k n))).const_mul (α k n)).add
      (((hasDerivAt_segMatrix xStar x k n).mul_const (z k n)).sub_const (γ k n))
    have hq0 : (r k n)⁻¹ + (1 + d n) ^ (yStar n - 1) / f k n ≠ 0 := (add_pos
      (inv_pos.mpr (hr k n)) (div_pos (Real.rpow_pos_of_pos (by linarith [hd n]) _) (hf k n))).ne'
    have hder : α k n * ((x k n - xStar k n) * ω k - β k n *
          (Real.log (1 + d n) * (y n - yStar n) * (1 + d n) ^ (yStar n - 1) / f k n)) +
          (x k n - xStar k n) * z k n = segTerm ω r f d z xStar yStar x y k n := by
      rw [segTerm, eq_div_of_mul_eq hq0 (sub_eq_zero.mp (h1 k n)),
        eq_div_of_mul_eq hq0 (sub_eq_zero.mp (h2 k n))]
      field_simp [hq0]
    exact hder ▸ h12
  refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun n _ ↦
    hterm k n).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [p2Obj_apply, Finset.sum_add_distrib]

private theorem seg_mem_relaxedFeasSet {K N : ℕ} {M : Fin N → ℕ}
    {xStar x : Fin K → Fin N → ℝ} {yStar y : Fin N → ℝ}
    (h1 : (xStar, yStar) ∈ relaxedFeasSet M) (h2 : (x, y) ∈ relaxedFeasSet M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • xStar + t • x, (1 - t) • yStar + t • y) ∈ relaxedFeasSet M := by
  simpa [Prod.smul_mk, Prod.mk_add_mk] using
    (convex_relaxedFeasSet K M) h1 h2 (sub_nonneg.mpr ht1) ht0 (by ring)

private theorem deriv_nonpos_of_Icc_max {φ : ℝ → ℝ} {D : ℝ} (hD : HasDerivAt φ D 0)
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ φ 0) : D ≤ 0 := by
  refine le_of_tendsto hD.tendsto_slope_zero_right ?_
  filter_upwards [Filter.inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one))] with t ht
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr (by simpa using hmax t ⟨ht.1.le, ht.2.le⟩))

/-- Optimal `(P1')` solution `(xStar, yStar)` maximizes `p2Obj` at the explicit KKT multipliers
`(optAlpha, optBeta, optGamma)`. -/
theorem isMaxOn_p2Obj_optParams_of_isMaxOn_p1RelaxedObj {K N : ℕ} {ω : Fin K → ℝ}
    {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ} {z : Fin K → Fin N → ℝ} {M : Fin N → ℕ}
    {xStar : Fin K → Fin N → ℝ} {yStar : Fin N → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n)
    (hd : ∀ n, 0 < d n) (hmem : (xStar, yStar) ∈ relaxedFeasSet M)
    (hmax : IsMaxOn (fun p ↦ p1RelaxedObj ω r f d z p.1 p.2) (relaxedFeasSet M) (xStar, yStar)) :
    IsMaxOn (fun p ↦ p2Obj ω r f d z (optAlpha r f d yStar) (optBeta ω r f d xStar yStar)
      (optGamma z xStar) p.1 p.2) (relaxedFeasSet M) (xStar, yStar) := by
  rintro ⟨x, y⟩ hxy
  have hcond := isSumOfRatiosCond_optParams ω z xStar yStar hr hf hd
  let φ₂ : ℝ → ℝ := fun t ↦ p2Obj ω r f d z (optAlpha r f d yStar)
    (optBeta ω r f d xStar yStar) (optGamma z xStar) ((1 - t) • xStar + t • x)
    ((1 - t) • yStar + t • y)
  have hD₂ : HasDerivAt φ₂ (segDeriv ω r f d z xStar yStar x y) 0 :=
    hasDerivAt_p2Obj_segment ω z (optAlpha r f d yStar) (optBeta ω r f d xStar yStar)
      (optGamma z xStar) xStar yStar x y hr hf hd hcond
  have hDnonpos : segDeriv ω r f d z xStar yStar x y ≤ 0 :=
    deriv_nonpos_of_Icc_max (hasDerivAt_p1RelaxedObj_segment ω z xStar yStar x y hr hf hd)
      fun t ht ↦ by
        simpa only [sub_zero, one_smul, zero_smul, add_zero] using
          isMaxOn_iff.mp hmax _ (seg_mem_relaxedFeasSet hmem hxy ht.1 ht.2)
  have hconcObj := concaveOn_p2Obj ω r f d z (optAlpha r f d yStar)
    (optBeta ω r f d xStar yStar) (optGamma z xStar) hf hd
    (fun k n ↦ (optAlpha_pos (hr k n) (hf k n) (hd n)).le) fun k n ↦ optBeta_nonneg (hω k)
      (hr k n) (hf k n) (hd n)
      ((isP1RelaxedFeasible_iff.mp (mem_relaxedFeasSet_iff.mp hmem)).2.2.1 k n).1
  have hconc : ConcaveOn ℝ Set.univ φ₂ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have h1ab : 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t) := by nth_rw 1 [← hab]; ring
    have hpt : ((1 - (a * s + b * t)) • xStar + (a * s + b * t) • x,
        (1 - (a * s + b * t)) • yStar + (a * s + b * t) • y) =
        a • ((1 - s) • xStar + s • x, (1 - s) • yStar + s • y) +
        b • ((1 - t) • xStar + t • x, (1 - t) • yStar + t • y) := by
      ext k n <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1ab] <;> ring
    simpa only [smul_eq_mul, ← hpt] using hconcObj.2
      (Set.mem_univ ((1 - s) • xStar + s • x, (1 - s) • yStar + s • y))
      (Set.mem_univ ((1 - t) • xStar + t • x, (1 - t) • yStar + t • y)) ha hb hab
  have hslope := hconc.slope_le_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hD₂
  rw [slope_def_module, sub_zero, inv_one, one_smul] at hslope
  simpa [φ₂] using sub_nonpos.mp (hslope.trans hDnonpos)

/-- Theorem 1 (`arXiv:2102.03036v1`, Appendix A): any global maximizer `(xStar, yStar)` of
`(P1')` is also a global maximizer of `(P2)` at positive multipliers `(α*, β*, γ*)` satisfying
the sum-of-ratios conditions `(12)–(14)`. -/
theorem theorem1_fractionalTransform {K N : ℕ} {ω : Fin K → ℝ} {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} {z : Fin K → Fin N → ℝ} {M : Fin N → ℕ}
    {xStar : Fin K → Fin N → ℝ} {yStar : Fin N → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n)
    (hd : ∀ n, 0 < d n) (hz : ∀ k n, 0 ≤ z k n)
    (hmem : (xStar, yStar) ∈ relaxedFeasSet M)
    (hmax : IsMaxOn (fun p ↦ p1RelaxedObj ω r f d z p.1 p.2) (relaxedFeasSet M) (xStar, yStar)) :
    ∃ αStar βStar γStar, (∀ k n, 0 < αStar k n ∧ 0 ≤ βStar k n ∧ 0 ≤ γStar k n) ∧
      IsSumOfRatiosCond ω r f d z αStar βStar γStar xStar yStar ∧
      IsMaxOn (fun p ↦ p2Obj ω r f d z αStar βStar γStar p.1 p.2)
        (relaxedFeasSet M) (xStar, yStar) := by
  have hxStar0 : ∀ k n, 0 ≤ xStar k n := fun k n ↦
    ((isP1RelaxedFeasible_iff.mp (mem_relaxedFeasSet_iff.mp hmem)).2.2.1 k n).1
  exact ⟨optAlpha r f d yStar, optBeta ω r f d xStar yStar, optGamma z xStar,
    fun k n ↦ ⟨optAlpha_pos (hr k n) (hf k n) (hd n),
      optBeta_nonneg (hω k) (hr k n) (hf k n) (hd n) (hxStar0 k n),
      optGamma_nonneg (hz k n) (hxStar0 k n)⟩,
    isSumOfRatiosCond_optParams ω z xStar yStar hr hf hd,
    isMaxOn_p2Obj_optParams_of_isMaxOn_p1RelaxedObj hω hr hf hd hmem hmax⟩

/-- Optimal `(P1')` solution `(xStar, yStar)` maximizes the reduced `(P2)` objective at
`(optAlpha, optBeta)`. -/
theorem isMaxOn_p2ReducedObj_of_isMaxOn_p1RelaxedObj {K N : ℕ} {ω : Fin K → ℝ}
    {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ} {z : Fin K → Fin N → ℝ} {M : Fin N → ℕ}
    {xStar : Fin K → Fin N → ℝ} {yStar : Fin N → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n)
    (hd : ∀ n, 0 < d n) (hmem : (xStar, yStar) ∈ relaxedFeasSet M)
    (hmax : IsMaxOn (fun p ↦ p1RelaxedObj ω r f d z p.1 p.2) (relaxedFeasSet M) (xStar, yStar)) :
    IsMaxOn (fun p ↦ p2ReducedObj ω r f d z (optAlpha r f d yStar)
      (optBeta ω r f d xStar yStar) p.1 p.2) (relaxedFeasSet M) (xStar, yStar) :=
  (isMaxOn_p2Obj_iff_isMaxOn_p2ReducedObj ω r f d z (optAlpha r f d yStar)
    (optBeta ω r f d xStar yStar) (optGamma z xStar) (relaxedFeasSet M) (xStar, yStar)).mp
    (isMaxOn_p2Obj_optParams_of_isMaxOn_p1RelaxedObj hω hr hf hd hmem hmax)

/-- Directional stationarity converse: if `(xStar, yStar)` satisfies `IsSumOfRatiosCond` and
maximizes `p2Obj` on `relaxedFeasSet M`, then the directional derivative of `p1RelaxedObj`
along any feasible segment starting at `(xStar, yStar)` is `≤ 0`. -/
theorem hasDerivAt_p1RelaxedObj_nonpos_of_isMaxOn_p2Obj {K N : ℕ} {ω : Fin K → ℝ}
    {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ} {z α β γ : Fin K → Fin N → ℝ}
    {M : Fin N → ℕ} {xStar : Fin K → Fin N → ℝ} {yStar : Fin N → ℝ}
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n)
    (hmem : (xStar, yStar) ∈ relaxedFeasSet M)
    (hcond : IsSumOfRatiosCond ω r f d z α β γ xStar yStar)
    (hmax : IsMaxOn (fun p ↦ p2Obj ω r f d z α β γ p.1 p.2) (relaxedFeasSet M) (xStar, yStar))
    {x : Fin K → Fin N → ℝ} {y : Fin N → ℝ} (hxy : (x, y) ∈ relaxedFeasSet M) :
    ∃ D ≤ (0 : ℝ), HasDerivAt
      (fun t : ℝ ↦ p1RelaxedObj ω r f d z ((1 - t) • xStar + t • x) ((1 - t) • yStar + t • y))
      D 0 := by
  have hDnonpos : segDeriv ω r f d z xStar yStar x y ≤ 0 :=
    deriv_nonpos_of_Icc_max (hasDerivAt_p2Obj_segment ω z α β γ xStar yStar x y hr hf hd hcond)
      fun t ht ↦ by
        simpa only [sub_zero, one_smul, zero_smul, add_zero] using
          isMaxOn_iff.mp hmax ((1 - t) • xStar + t • x, (1 - t) • yStar + t • y)
            (seg_mem_relaxedFeasSet hmem hxy ht.1 ht.2)
  exact ⟨segDeriv ω r f d z xStar yStar x y, hDnonpos,
    hasDerivAt_p1RelaxedObj_segment ω z xStar yStar x y hr hf hd⟩

/-! ### 3. Section 3.3 Sum-of-Ratios Outer Newton and Armijo Updates -/

/-- Offloading denominator `q_{k,n}(y_n) = 1 / r_{k,n} + (1 + d_n)^{y_n - 1} / f_{k,n}`. -/
noncomputable def sorDenom {K N : ℕ} (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (y : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  1 / r k n + (1 + d n) ^ (y n - 1) / f k n
theorem sorDenom_def {K N : ℕ} : sorDenom (K := K) (N := N) =
    fun r f d y k n ↦ 1 / r k n + (1 + d n) ^ (y n - 1) / f k n := by rfl
@[simp, grind =] theorem sorDenom_apply {K N : ℕ} (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (y : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    sorDenom r f d y k n = (r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n := by simp [sorDenom]

/-- Strict positivity of `sorDenom` under `r > 0`, `f > 0`, `d > 0`. -/
theorem sorDenom_pos {K N : ℕ} {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ} {y : Fin N → ℝ}
    {k : Fin K} {n : Fin N} (hr : 0 < r k n) (hf : 0 < f k n) (hd : 0 < d n) :
    0 < sorDenom r f d y k n := by
  rw [sorDenom_apply]; exact add_pos (inv_pos.mpr hr)
    (div_pos (Real.rpow_pos_of_pos (by linarith) _) hf)

/-- First residual function `ψ¹_{k,n}(α_{k,n}) = α_{k,n} q_{k,n} - 1`. -/
noncomputable def sorPsi1 {K N : ℕ} (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (y : Fin N → ℝ) (α : Fin K → Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  α k n * sorDenom r f d y k n - 1
theorem sorPsi1_def {K N : ℕ} : sorPsi1 (K := K) (N := N) =
    fun r f d y α k n ↦ α k n * sorDenom r f d y k n - 1 := by rfl
@[simp, grind =] theorem sorPsi1_apply {K N : ℕ} (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (y : Fin N → ℝ) (α : Fin K → Fin N → ℝ) (k : Fin K) (n : Fin N) :
    sorPsi1 r f d y α k n =
      α k n * ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n) - 1 := by simp [sorPsi1]

/-- Second residual function `ψ²_{k,n}(β_{k,n}) = β_{k,n} q_{k,n} - x_{k,n} ω_k`. -/
noncomputable def sorPsi2 {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (β : Fin K → Fin N → ℝ) (k : Fin K) (n : Fin N) :
    ℝ := β k n * sorDenom r f d y k n - x k n * ω k
theorem sorPsi2_def {K N : ℕ} : sorPsi2 (K := K) (N := N) =
    fun ω r f d x y β k n ↦ β k n * sorDenom r f d y k n - x k n * ω k := by rfl
@[simp, grind =] theorem sorPsi2_apply {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (β : Fin K → Fin N → ℝ)
    (k : Fin K) (n : Fin N) : sorPsi2 ω r f d x y β k n =
    β k n * ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n) - x k n * ω k := by simp [sorPsi2]

/-- Third residual function `ψ³_{k,n}(γ_{k,n}) = γ_{k,n} - x_{k,n} z_{k,n}`. -/
def sorPsi3 {K N : ℕ} (z x γ : Fin K → Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  γ k n - x k n * z k n
theorem sorPsi3_def {K N : ℕ} :
    sorPsi3 (K := K) (N := N) = fun z x γ k n ↦ γ k n - x k n * z k n := by rfl
@[simp, grind =] theorem sorPsi3_apply {K N : ℕ} (z x γ : Fin K → Fin N → ℝ) (k : Fin K)
    (n : Fin N) : sorPsi3 z x γ k n = γ k n - x k n * z k n := by rfl

/-- Equivalence between `IsSumOfRatiosCond` and vanishing of all `sorPsi1/2/3` residuals. -/
theorem isSumOfRatiosCond_iff_sorPsi_zero {K N : ℕ} (ω : Fin K → ℝ)
    (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ) (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) :
    IsSumOfRatiosCond ω r f d z α β γ x y ↔ (∀ k n, sorPsi1 r f d y α k n = 0) ∧
      (∀ k n, sorPsi2 ω r f d x y β k n = 0) ∧ (∀ k n, sorPsi3 z x γ k n = 0) := by
  simp [isSumOfRatiosCond_iff]

/-- Squared Euclidean norm of the sum-of-ratios residual vector `(ψ¹, ψ², ψ³)`. -/
noncomputable def sorResidualSq {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N,
    ((sorPsi1 r f d y α k n) ^ 2 + (sorPsi2 ω r f d x y β k n) ^ 2 + (sorPsi3 z x γ k n) ^ 2)
theorem sorResidualSq_def {K N : ℕ} : sorResidualSq (K := K) (N := N) =
    fun ω r f d z α β γ x y ↦ ∑ k, ∑ n, ((sorPsi1 r f d y α k n) ^ 2 +
      (sorPsi2 ω r f d x y β k n) ^ 2 + (sorPsi3 z x γ k n) ^ 2) := by rfl
@[simp, grind =] theorem sorResidualSq_apply {K N : ℕ} (ω : Fin K → ℝ)
    (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ) (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) :
    sorResidualSq ω r f d z α β γ x y = ∑ k, ∑ n,
      ((α k n * ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n) - 1) ^ 2 +
        (β k n * ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n) - x k n * ω k) ^ 2 +
        (γ k n - x k n * z k n) ^ 2) := by simp [sorResidualSq]

/-- Nonnegativity of `sorResidualSq`. -/
theorem sorResidualSq_nonneg {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) :
    0 ≤ sorResidualSq ω r f d z α β γ x y := by rw [sorResidualSq_apply]; positivity

/-- Vanishing of `sorResidualSq` is equivalent to `IsSumOfRatiosCond`. -/
theorem sorResidualSq_eq_zero_iff {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) :
    sorResidualSq ω r f d z α β γ x y = 0 ↔ IsSumOfRatiosCond ω r f d z α β γ x y := by
  rw [sorResidualSq_def, isSumOfRatiosCond_iff_sorPsi_zero]; dsimp only
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity]
  simp only [Finset.mem_univ, forall_true_left]
  refine ⟨fun h ↦ ⟨fun k n ↦ ?_, fun k n ↦ ?_, fun k n ↦ ?_⟩, fun ⟨h1, h2, h3⟩ k ↦
      Finset.sum_eq_zero fun n _ ↦ by rw [h1 k n, h2 k n, h3 k n]; norm_num⟩ <;>
    have hkn := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp (h k) n
      (Finset.mem_univ n) <;>
    nlinarith [sq_nonneg (sorPsi1 r f d y α k n), sq_nonneg (sorPsi2 ω r f d x y β k n),
      sq_nonneg (sorPsi3 z x γ k n)]

/-- Damped Newton update for `α_{k,n}` with step size `ζ`. -/
noncomputable def newtonAlpha {K N : ℕ} (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (y : Fin N → ℝ) (α : Fin K → Fin N → ℝ) (ζ : ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  (1 - ζ) * α k n + ζ * (1 / sorDenom r f d y k n)
theorem newtonAlpha_def {K N : ℕ} : newtonAlpha (K := K) (N := N) =
    fun r f d y α ζ k n ↦ (1 - ζ) * α k n + ζ * (1 / sorDenom r f d y k n) := by rfl
@[simp, grind =] theorem newtonAlpha_apply {K N : ℕ} (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (y : Fin N → ℝ) (α : Fin K → Fin N → ℝ) (ζ : ℝ) (k : Fin K) (n : Fin N) :
    newtonAlpha r f d y α ζ k n =
      (1 - ζ) * α k n + ζ * ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n)⁻¹ := by
  simp [newtonAlpha]

/-- Damped Newton update for `β_{k,n}` with step size `ζ`. -/
noncomputable def newtonBeta {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (β : Fin K → Fin N → ℝ)
    (ζ : ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  (1 - ζ) * β k n + ζ * (x k n * ω k / sorDenom r f d y k n)
theorem newtonBeta_def {K N : ℕ} : newtonBeta (K := K) (N := N) = fun ω r f d x y β ζ k n ↦
    (1 - ζ) * β k n + ζ * (x k n * ω k / sorDenom r f d y k n) := by rfl
@[simp, grind =] theorem newtonBeta_apply {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (β : Fin K → Fin N → ℝ)
    (ζ : ℝ) (k : Fin K) (n : Fin N) : newtonBeta ω r f d x y β ζ k n =
    (1 - ζ) * β k n + ζ * (x k n * ω k / ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n)) := by
  simp [newtonBeta]

/-- Damped Newton update for `γ_{k,n}` with step size `ζ`. -/
def newtonGamma {K N : ℕ} (z x γ : Fin K → Fin N → ℝ) (ζ : ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  (1 - ζ) * γ k n + ζ * (x k n * z k n)
theorem newtonGamma_def {K N : ℕ} : newtonGamma (K := K) (N := N) =
    fun z x γ ζ k n ↦ (1 - ζ) * γ k n + ζ * (x k n * z k n) := by rfl
@[simp, grind =] theorem newtonGamma_apply {K N : ℕ} (z x γ : Fin K → Fin N → ℝ) (ζ : ℝ)
    (k : Fin K) (n : Fin N) :
    newtonGamma z x γ ζ k n = (1 - ζ) * γ k n + ζ * (x k n * z k n) := by rfl

/-- Exact scaling of `sorResidualSq` under one damped Newton step with step size `ζ`. -/
theorem sorResidualSq_newtonUpdate {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (ζ : ℝ)
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) :
    sorResidualSq ω r f d z (newtonAlpha r f d y α ζ)
      (newtonBeta ω r f d x y β ζ) (newtonGamma z x γ ζ) x y =
      (1 - ζ) ^ 2 * sorResidualSq ω r f d z α β γ x y := by
  simp only [sorResidualSq_def, sorPsi1_def, sorPsi2_def, sorPsi3_def, newtonAlpha_def,
    newtonBeta_def, newtonGamma_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hq : sorDenom r f d y k n ≠ 0 := (sorDenom_pos (hr k n) (hf k n) (hd n)).ne'
  field_simp [hq]; ring

/-- Armijo line-search condition `(29)` for step-size exponent `m : ℕ`. -/
def armijoCond {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (ε ρ : ℝ) (m : ℕ) : Prop :=
  sorResidualSq ω r f d z (newtonAlpha r f d y α (ρ ^ m))
    (newtonBeta ω r f d x y β (ρ ^ m)) (newtonGamma z x γ (ρ ^ m)) x y ≤
    (1 - ε * ρ ^ m) * sorResidualSq ω r f d z α β γ x y
theorem armijoCond_def {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (ε ρ : ℝ) (m : ℕ) :
    armijoCond ω r f d z α β γ x y ε ρ m =
      (sorResidualSq ω r f d z (newtonAlpha r f d y α (ρ ^ m))
        (newtonBeta ω r f d x y β (ρ ^ m)) (newtonGamma z x γ (ρ ^ m)) x y ≤
        (1 - ε * ρ ^ m) * sorResidualSq ω r f d z α β γ x y) := by rfl

/-- Exact algebraic characterization of `armijoCond` via `sorResidualSq_newtonUpdate`. -/
theorem armijoCond_iff {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ}
    (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (ε ρ : ℝ) (m : ℕ)
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) :
    armijoCond ω r f d z α β γ x y ε ρ m ↔
      (1 - ρ ^ m) ^ 2 * sorResidualSq ω r f d z α β γ x y ≤
        (1 - ε * ρ ^ m) * sorResidualSq ω r f d z α β γ x y := by
  rw [armijoCond_def, sorResidualSq_newtonUpdate ω z α β γ x y (ρ ^ m) hr hf hd]

/-- Existence of an exponent `m : ℕ` satisfying `armijoCond` when `ε < 1` (`m = 0` suffices). -/
theorem exists_armijoCond {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ}
    (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (ε ρ : ℝ) (hr : ∀ k n, 0 < r k n)
    (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) (hε1 : ε < 1) :
    ∃ m : ℕ, armijoCond ω r f d z α β γ x y ε ρ m := by
  refine ⟨0, (armijoCond_iff ω z α β γ x y ε ρ 0 hr hf hd).mpr ?_⟩
  simpa using mul_nonneg (sub_nonneg.mpr hε1.le) (sorResidualSq_nonneg ω r f d z α β γ x y)

/-- Smallest nonnegative integer exponent `m_l` satisfying the Armijo condition `armijoCond`
(note `m_l = 0` already satisfies `\eqref{eqn:mk}` whenever `ε < 1` because `(q, x)` are held
fixed across `(29)`). -/
noncomputable def armijoMinExp {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (ε ρ : ℝ)
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) (hε1 : ε < 1) : ℕ := by
  classical
  exact Nat.find (exists_armijoCond ω z α β γ x y ε ρ hr hf hd hε1)

/-- Specification of `armijoMinExp`: it satisfies `armijoCond`. -/
theorem armijoMinExp_spec {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (ε ρ : ℝ)
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) (hε1 : ε < 1) :
    armijoCond ω r f d z α β γ x y ε ρ (armijoMinExp ω z α β γ x y ε ρ hr hf hd hε1) := by
  classical
  exact Nat.find_spec (exists_armijoCond ω z α β γ x y ε ρ hr hf hd hε1)

/-- Minimality of `armijoMinExp` among exponents satisfying `armijoCond`. -/
theorem armijoMinExp_le {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (ε ρ : ℝ)
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) (hε1 : ε < 1)
    {m : ℕ} (hm : armijoCond ω r f d z α β γ x y ε ρ m) :
    armijoMinExp ω z α β γ x y ε ρ hr hf hd hε1 ≤ m := by
  classical
  exact Nat.find_le hm

/-- Strict decrease of the residual `sorResidualSq` under one Armijo Newton step whenever
`0 < sorResidualSq`, `0 < ε < 1`, and `0 < ρ`. -/
theorem sorResidualSq_newtonStep_lt {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (z α β γ x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) {ε ρ : ℝ}
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hρ0 : 0 < ρ) (hpos : 0 < sorResidualSq ω r f d z α β γ x y) :
    let m := armijoMinExp ω z α β γ x y ε ρ hr hf hd hε1
    sorResidualSq ω r f d z (newtonAlpha r f d y α (ρ ^ m))
      (newtonBeta ω r f d x y β (ρ ^ m)) (newtonGamma z x γ (ρ ^ m)) x y <
      sorResidualSq ω r f d z α β γ x y := by
  intro m
  have hlt1 : 1 - ε * ρ ^ m < 1 := sub_lt_self 1 (mul_pos hε0 (pow_pos hρ0 m))
  exact (armijoMinExp_spec ω z α β γ x y ε ρ hr hf hd hε1).trans_lt (by nlinarith)

/-- Concrete `K = 1, N = 2` counterexample refuting the Sec 3.1 / Sec 3.3 claims
(`multicell_MEC.tex:228, 355, 370, 438`) that satisfying `(12)–(14)` (`IsSumOfRatiosCond`)
together with `(P2)` global optimality implies `(P1')` global optimality, uniqueness of
`(α*, β*, γ*)`, or global optimality of outer Algorithm 2 fixed points. -/
theorem sec31_sec33_global_opt_and_uniqueness_counterexample :
    let B : ℝ := 1024; let p : Fin 1 → ℝ := fun _ ↦ 1
    let g : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1; let σsq : Fin 2 → ℝ := fun _ ↦ 1
    let ω : Fin 1 → ℝ := fun _ ↦ 1; let r : Fin 1 → Fin 2 → ℝ := uplinkRate B p g σsq
    let f : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1; let d : Fin 2 → ℝ := fun _ ↦ 4095
    let z : Fin 1 → Fin 2 → ℝ := modCostCoeff 0 (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) 1
    let M : Fin 2 → ℕ := fun _ ↦ 1
    let xStar : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let yStar : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let αStar := optAlpha r f d yStar
    let βStar := optBeta ω r f d xStar yStar
    let γStar := optGamma z xStar
    let xAlt : Fin 1 → Fin 2 → ℝ := fun _ n ↦ if n = 0 then 3 / 4 else 1 / 4
    let yAlt : Fin 2 → ℝ := fun n ↦ if n = 0 then 3 / 4 else 1 / 4
    (∀ k, 0 < ω k) ∧ (∀ k n, 0 < r k n) ∧ (∀ k n, 0 < f k n) ∧ (∀ n, 0 < d n) ∧
      (∀ k n, 0 ≤ z k n) ∧ (1 : ℕ) ≤ ∑ n, M n ∧
      (∀ k n, 0 < αStar k n ∧ 0 ≤ βStar k n ∧ 0 ≤ γStar k n) ∧
      (xStar, yStar) ∈ relaxedFeasSet M ∧
      IsSumOfRatiosCond ω r f d z αStar βStar γStar xStar yStar ∧
      sorResidualSq ω r f d z αStar βStar γStar xStar yStar = 0 ∧
      (∀ ζ : ℝ, newtonAlpha r f d yStar αStar ζ = αStar ∧
        newtonBeta ω r f d xStar yStar βStar ζ = βStar ∧
        newtonGamma z xStar γStar ζ = γStar) ∧
      IsMaxOn (fun q ↦ p2Obj ω r f d z αStar βStar γStar q.1 q.2)
        (relaxedFeasSet M) (xStar, yStar) ∧
      (xAlt, yAlt) ∈ relaxedFeasSet M ∧
      p1RelaxedObj ω r f d z xStar yStar < p1RelaxedObj ω r f d z xAlt yAlt ∧
      ∃ αOpt βOpt γOpt xOpt yOpt,
        (∀ k n, 0 < αOpt k n ∧ 0 ≤ βOpt k n ∧ 0 ≤ γOpt k n) ∧
        (xOpt, yOpt) ∈ relaxedFeasSet M ∧
        IsMaxOn (fun q ↦ p1RelaxedObj ω r f d z q.1 q.2) (relaxedFeasSet M) (xOpt, yOpt) ∧
        IsSumOfRatiosCond ω r f d z αOpt βOpt γOpt xOpt yOpt ∧
        IsMaxOn (fun q ↦ p2Obj ω r f d z αOpt βOpt γOpt q.1 q.2)
          (relaxedFeasSet M) (xOpt, yOpt) ∧
        (αOpt, βOpt, γOpt) ≠ (αStar, βStar, γStar) := by
  intro B p g σsq ω r f d z M xStar yStar αStar βStar γStar xAlt yAlt
  have hr_eq : r = fun _ _ ↦ (1024 : ℝ) := by
    ext k n; simp only [r, uplinkRate_apply, B, p, g, σsq]
    have hsum0 : ∑ j ∈ Finset.univ.erase k, (1 : ℝ) * 1 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ absurd (Subsingleton.elim j k) (Finset.ne_of_mem_erase hj)
    rw [hsum0, add_zero, mul_one, div_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.logb,
      div_self (Real.log_pos (by norm_num)).ne', mul_one]
  have hz_eq : z = fun _ _ ↦ (1 : ℝ) := by ext k n; simp [z, modCostCoeff_apply]
  have hω : ∀ k, 0 < ω k := fun _ ↦ by norm_num [ω]
  have hr : ∀ k n, 0 < r k n := fun k n ↦ by rw [hr_eq]; norm_num
  have hf : ∀ k n, 0 < f k n := fun _ _ ↦ by norm_num [f]
  have hd : ∀ n, 0 < d n := fun _ ↦ by norm_num [d]
  have hz : ∀ k n, 0 ≤ z k n := fun k n ↦ by rw [hz_eq]; norm_num
  have hKM : (1 : ℕ) ≤ ∑ n, M n := by simp [M]
  have hmemStar : (xStar, yStar) ∈ relaxedFeasSet M := by
    rw [mem_relaxedFeasSet_iff, isP1RelaxedFeasible_iff]
    refine ⟨fun _ ↦ by norm_num [xStar, Fin.sum_univ_two], fun n ↦ by simp [xStar, yStar],
      fun _ _ ↦ ⟨by norm_num [xStar], by norm_num [xStar]⟩,
      fun _ ↦ ⟨by norm_num [yStar], by norm_num [yStar, M]⟩⟩
  have hposStar : ∀ k n, 0 < αStar k n ∧ 0 ≤ βStar k n ∧ 0 ≤ γStar k n := fun k n ↦
    ⟨optAlpha_pos (hr k n) (hf k n) (hd n),
      optBeta_nonneg (hω k).le (hr k n) (hf k n) (hd n) (by norm_num [xStar]),
      optGamma_nonneg (hz k n) (by norm_num [xStar])⟩
  have hcondStar := isSumOfRatiosCond_optParams ω z xStar yStar hr hf hd
  have hres0 := (sorResidualSq_eq_zero_iff ω r f d z αStar βStar γStar xStar yStar).mpr hcondStar
  have hfixed : ∀ ζ : ℝ, newtonAlpha r f d yStar αStar ζ = αStar ∧
      newtonBeta ω r f d xStar yStar βStar ζ = βStar ∧
      newtonGamma z xStar γStar ζ = γStar := fun ζ ↦ by
    refine ⟨funext fun k ↦ funext fun n ↦ ?_, funext fun k ↦ funext fun n ↦ ?_,
      funext fun k ↦ funext fun n ↦ ?_⟩
    · simp only [newtonAlpha_apply, αStar, optAlpha_apply]; ring
    · simp only [newtonBeta_apply, βStar, optBeta_apply]; ring
    · simp only [newtonGamma_apply, γStar, optGamma_apply]; ring
  have hp_half : (4096 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 64 := by
    let u : ℝ := (4096 : ℝ) ^ (-(1 / 2 : ℝ))
    have hu : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
    have hu2 : u ^ 2 = (1 / 64 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast u 2]; dsimp only [u]
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith
  have hp_quarter : (4096 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 8 := by
    let v : ℝ := (4096 : ℝ) ^ (-(1 / 4 : ℝ))
    have hv : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
    have hv4 : v ^ 4 = (1 / 8 : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast v 4]; dsimp only [v]
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hv2 : v ^ 2 = 1 / 64 := by nlinarith
    nlinarith
  have hp_three_quarter : (4096 : ℝ) ^ (-(3 / 4 : ℝ)) = 1 / 512 := by
    rw [show -(3 / 4 : ℝ) = -(1 / 4 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul (by norm_num),
      Real.rpow_natCast, hp_quarter]
    norm_num
  have hα_val : ∀ k n, αStar k n = 1024 / 17 := fun k n ↦ by
    dsimp only [αStar, optAlpha]; rw [hr_eq]
    simp only [f, d, yStar, show (1 : ℝ) + 4095 = 4096 by norm_num,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, hp_half]
    norm_num
  have hβ_val : ∀ k n, βStar k n = 512 / 17 := fun k n ↦ by
    dsimp only [βStar, optBeta]; rw [hr_eq]
    simp only [xStar, ω, f, d, yStar, show (1 : ℝ) + 4095 = 4096 by norm_num,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, hp_half]
    norm_num
  have hγ_val : ∀ k n, γStar k n = 1 / 2 := fun k n ↦ by
    dsimp only [γStar, optGamma]; rw [hz_eq]; norm_num [xStar]
  have hred_eq : ∀ p ∈ relaxedFeasSet (K := 1) M, p2ReducedObj ω r f d z αStar βStar p.1 p.2 =
      1041 / 17 - ((1024 / 17) * (512 / 17)) *
        ((4096 : ℝ) ^ (p.2 0 - 1) + (4096 : ℝ) ^ (p.2 1 - 1)) := fun ⟨x, y⟩ hxy ↦ by
    have hxy' := isP1RelaxedFeasible_iff.mp (mem_relaxedFeasSet_iff.mp hxy)
    rw [p2ReducedObj_apply, Fin.sum_univ_one]
    have hrow : x 0 0 + x 0 1 = 1 := by simpa [Fin.sum_univ_two] using hxy'.1 0
    have hs1 : ∑ n : Fin 2, x 0 n * (αStar 0 n * ω 0 + z 0 n) = 1041 / 17 := by
      rw [Fin.sum_univ_two, hα_val, hα_val, hz_eq]
      simp only [ω]; linear_combination (1041 / 17 : ℝ) * hrow
    have hs2 : ∑ n : Fin 2, (∑ k : Fin 1, αStar k n * βStar k n / f k n) *
          (1 + d n) ^ (y n - 1) =
        ((1024 / 17) * (512 / 17)) * ((4096 : ℝ) ^ (y 0 - 1) + (4096 : ℝ) ^ (y 1 - 1)) := by
      rw [Fin.sum_univ_two]; simp only [Fin.sum_univ_one, hα_val, hβ_val, f, d]
      rw [show (1 : ℝ) + 4095 = 4096 by norm_num]; ring
    rw [hs1, hs2]
  have hmax2Star : IsMaxOn (fun q ↦ p2Obj ω r f d z αStar βStar γStar q.1 q.2)
      (relaxedFeasSet M) (xStar, yStar) := by
    rw [isMaxOn_p2Obj_iff_isMaxOn_p2ReducedObj, isMaxOn_iff]
    rintro ⟨x, y⟩ hxy
    have hxy' := isP1RelaxedFeasible_iff.mp (mem_relaxedFeasSet_iff.mp hxy)
    change p2ReducedObj ω r f d z αStar βStar x y ≤
      p2ReducedObj ω r f d z αStar βStar xStar yStar
    rw [hred_eq ⟨x, y⟩ hxy, hred_eq (xStar, yStar) hmemStar]
    have hy01 : 1 ≤ y 0 + y 1 := by
      have hrow : x 0 0 + x 0 1 = 1 := by simpa [Fin.sum_univ_two] using hxy'.1 0
      have hc0 : x 0 0 ≤ y 0 := by simpa [Fin.sum_univ_one] using hxy'.2.1 0
      have hc1 : x 0 1 ≤ y 1 := by simpa [Fin.sum_univ_one] using hxy'.2.1 1
      linarith
    let u : ℝ := (4096 : ℝ) ^ (y 0 - 1); let v : ℝ := (4096 : ℝ) ^ (y 1 - 1)
    have hu : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
    have hv : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
    have huv : 1 / 4096 ≤ u * v := by
      have hpow : (4096 : ℝ) ^ (-1 : ℝ) ≤ (4096 : ℝ) ^ ((y 0 - 1) + (y 1 - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_neg_one, Real.rpow_add (by norm_num)] at hpow
      simpa [one_div] using hpow
    have huv_sum : 1 / 32 ≤ u + v := by
      have hsq : (1 / 32 : ℝ) ^ 2 ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
      nlinarith
    have hstar_sum : (4096 : ℝ) ^ (yStar 0 - 1) + (4096 : ℝ) ^ (yStar 1 - 1) = 1 / 32 := by
      simp only [yStar, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, hp_half]; norm_num
    change 1041 / 17 - ((1024 / 17) * (512 / 17)) * (u + v) ≤
      1041 / 17 - ((1024 / 17) * (512 / 17)) *
        ((4096 : ℝ) ^ (yStar 0 - 1) + (4096 : ℝ) ^ (yStar 1 - 1))
    rw [hstar_sum]; nlinarith
  have hmemAlt : (xAlt, yAlt) ∈ relaxedFeasSet M := by
    rw [mem_relaxedFeasSet_iff, isP1RelaxedFeasible_iff]
    refine ⟨fun _ ↦ by simp [Fin.sum_univ_two, xAlt]; norm_num, fun n ↦ ?_, fun _ n ↦ ?_,
      fun n ↦ ?_⟩ <;> fin_cases n <;> simp [xAlt, yAlt, M] <;> norm_num
  have hvalStar : p1RelaxedObj ω r f d z xStar yStar = 1041 / 17 := by
    rw [p1RelaxedObj_apply, Fin.sum_univ_one, Fin.sum_univ_two, hr_eq, hz_eq]
    simp only [xStar, ω, f, d, yStar, show (1 : ℝ) + 4095 = 4096 by norm_num,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, hp_half]
    norm_num
  have hvalAlt : p1RelaxedObj ω r f d z xAlt yAlt = 11905 / 129 := by
    rw [p1RelaxedObj_apply, Fin.sum_univ_one, Fin.sum_univ_two, hr_eq, hz_eq]
    simp only [xAlt, ω, f, d, yAlt, Fin.isValue]
    norm_num [show (1 : ℝ) + 4095 = 4096 by norm_num,
      show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num,
      show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num, hp_quarter, hp_three_quarter]
  have hltP1 : p1RelaxedObj ω r f d z xStar yStar < p1RelaxedObj ω r f d z xAlt yAlt := by
    rw [hvalStar, hvalAlt]; norm_num
  obtain ⟨⟨xOpt, yOpt⟩, hmemOpt, hmaxOpt⟩ :=
    exists_isMaxOn_p1RelaxedObj ω z (M := M) hr hf hd hKM
  obtain ⟨αOpt, βOpt, γOpt, hposOpt, hcondOpt, hmax2Opt⟩ :=
    theorem1_fractionalTransform (fun k ↦ (hω k).le) hr hf hd hz hmemOpt hmaxOpt
  have hne : (αOpt, βOpt, γOpt) ≠ (αStar, βStar, γStar) := by
    intro heq
    have hα_eq : αOpt = αStar := congrArg Prod.fst heq
    have hγ_eq : γOpt = γStar := congrArg (Prod.snd ∘ Prod.snd) heq
    have hx_eq : xOpt = xStar := by
      ext k n; obtain rfl : k = 0 := Subsingleton.elim k 0
      have h1 : (1 / 2 : ℝ) - xOpt 0 n * 1 = 0 := by
        simpa [hγ_eq, hγ_val, hz_eq] using hcondOpt.2.2 0 n
      norm_num [xStar]; linarith
    have hy_eq : yOpt = yStar := by
      ext n
      have h1 : (1024 / 17 : ℝ) * (1 / 1024 + (1 + d n) ^ (yOpt n - 1) / f 0 n) - 1 = 0 := by
        have h1' := hcondOpt.1 0 n
        rw [hα_eq, hα_val, hr_eq] at h1'; exact h1'
      have h2 : (1024 / 17 : ℝ) * (1 / 1024 + (1 + d n) ^ (yStar n - 1) / f 0 n) - 1 = 0 := by
        have h2' : αStar 0 n * (1 / r 0 n + (1 + d n) ^ (yStar n - 1) / f 0 n) - 1 = 0 :=
          hcondStar.1 0 n
        rw [hα_val, hr_eq] at h2'; exact h2'
      have hpow_eq : (4096 : ℝ) ^ (yOpt n - 1) = (4096 : ℝ) ^ (yStar n - 1) := by
        have hf0 : f 0 n = 1 := rfl
        have hd0 : (1 : ℝ) + d n = 4096 := by dsimp only [d]; norm_num
        rw [hf0, hd0, div_one] at h1 h2
        linear_combination (17 / 1024 : ℝ) * (h1 - h2)
      have hmono := Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 4096)
      linarith [hmono.injective hpow_eq]
    have hle := hmaxOpt hmemAlt
    change p1RelaxedObj ω r f d z xAlt yAlt ≤ p1RelaxedObj ω r f d z xOpt yOpt at hle
    rw [hx_eq, hy_eq] at hle; linarith
  exact ⟨hω, hr, hf, hd, hz, hKM, hposStar, hmemStar, hcondStar, hres0, hfixed, hmax2Star,
    hmemAlt, hltP1, αOpt, βOpt, γOpt, xOpt, yOpt, hposOpt, hmemOpt, hmaxOpt, hcondOpt, hmax2Opt,
    hne⟩

/-! ### 4. Concrete `K = 2, N = 2` Non-Vacuity Witness -/

/-- Concrete `K = 2, N = 2` witness confirming joint satisfiability of
`exists_isMaxOn_p1RelaxedObj`, `theorem1_fractionalTransform`,
`p2Obj_eq_zero_of_isSumOfRatiosCond`, `sorResidualSq_eq_zero_iff`, and strict descent via
`sorResidualSq_newtonStep_lt`. -/
theorem sampleTwoCell_fractionalTransform_nonvacuity :
    let p : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 2
    let g : Fin 2 → Fin 2 → ℝ := fun k n ↦ if k = n then 2 else 1
    let σsq : Fin 2 → ℝ := fun _ ↦ 1
    let ω : Fin 2 → ℝ := fun _ ↦ 1
    let f : Fin 2 → Fin 2 → ℝ := fun k n ↦ if k = n then 4 else 2
    let d : Fin 2 → ℝ := fun n ↦ if n = 0 then (1 / 2 : ℝ) else 1
    let z : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let M : Fin 2 → ℕ := fun _ ↦ 1
    let r := uplinkRate 10 p g σsq
    ∃ xStar yStar, (xStar, yStar) ∈ relaxedFeasSet M ∧
      IsMaxOn (fun p ↦ p1RelaxedObj ω r f d z p.1 p.2) (relaxedFeasSet M) (xStar, yStar) ∧
      (∃ αStar βStar γStar,
        (∀ k n, 0 < αStar k n ∧ 0 ≤ βStar k n ∧ 0 ≤ γStar k n) ∧
        IsSumOfRatiosCond ω r f d z αStar βStar γStar xStar yStar ∧
        IsMaxOn (fun p ↦ p2Obj ω r f d z αStar βStar γStar p.1 p.2)
          (relaxedFeasSet M) (xStar, yStar) ∧
        p2Obj ω r f d z αStar βStar γStar xStar yStar = 0 ∧
        sorResidualSq ω r f d z αStar βStar γStar xStar yStar = 0) ∧
      ∃ α0 β0 γ0 : Fin 2 → Fin 2 → ℝ,
        0 < sorResidualSq ω r f d z α0 β0 γ0 xStar yStar ∧
        ∀ (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n),
          let m := armijoMinExp ω z α0 β0 γ0 xStar yStar (1 / 2) (1 / 2) hr hf hd (by norm_num)
          sorResidualSq ω r f d z (newtonAlpha r f d yStar α0 ((1 / 2) ^ m))
            (newtonBeta ω r f d xStar yStar β0 ((1 / 2) ^ m))
            (newtonGamma z xStar γ0 ((1 / 2) ^ m)) xStar yStar <
            sorResidualSq ω r f d z α0 β0 γ0 xStar yStar := by
  intro p g σsq ω f d z M r
  have hr : ∀ k n, 0 < r k n := fun k n ↦ uplinkRate_pos (by norm_num)
    (by fin_cases k <;> norm_num [p]) (by fin_cases k <;> fin_cases n <;> norm_num [g])
    (by norm_num [σsq]) (fun j ↦ by fin_cases j <;> norm_num [p])
    (fun j ↦ by fin_cases j <;> fin_cases n <;> norm_num [g])
  have hf : ∀ k n, 0 < f k n := fun k n ↦ by fin_cases k <;> fin_cases n <;> norm_num [f]
  have hd : ∀ n, 0 < d n := fun n ↦ by fin_cases n <;> norm_num [d]
  obtain ⟨⟨xStar, yStar⟩, hmem, hmax⟩ :=
    exists_isMaxOn_p1RelaxedObj ω z (M := M) hr hf hd (by norm_num [M, Fin.sum_univ_two])
  obtain ⟨αStar, βStar, γStar, hpos, hcond, hmax2⟩ :=
    theorem1_fractionalTransform (fun _ ↦ by norm_num [ω]) hr hf hd
      (fun _ _ ↦ by norm_num [z]) hmem hmax
  have hpos0 : 0 < sorResidualSq ω r f d z 0 0 0 xStar yStar := by
    by_contra hle
    have h00 := (isSumOfRatiosCond_iff.mp ((sorResidualSq_eq_zero_iff ω r f d z 0 0 0 xStar
      yStar).mp (le_antisymm (not_lt.mp hle) (sorResidualSq_nonneg ω r f d z 0 0 0 _ _)))).1 0 0
    norm_num at h00
  exact ⟨xStar, yStar, hmem, hmax,
    ⟨αStar, βStar, γStar, hpos, hcond, hmax2, p2Obj_eq_zero_of_isSumOfRatiosCond hcond,
      (sorResidualSq_eq_zero_iff ω r f d z αStar βStar γStar xStar yStar).mpr hcond⟩,
    0, 0, 0, hpos0, fun hr' hf' hd' ↦
      sorResidualSq_newtonStep_lt ω z 0 0 0 xStar yStar hr' hf' hd'
        (by norm_num) (by norm_num) (by norm_num) hpos0⟩

end Papers.arxiv_2102_03036
