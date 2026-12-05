module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cheng, Jiantang Zhang, Min Zhong,
   "Extract the information from the big data with randomly distributed noise",
   arXiv:2102.09128 (v1), https://arxiv.org/abs/2102.09128v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09128.SplineSpace

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Existence, Uniqueness, and Spline Characterization of the Tikhonov Minimizer

This module formalizes under standard Lean axioms Theorem 3.1 and Remark 3.2 of
Cheng, Zhang, and Zhong (`arXiv:2102.09128v1`): the existence, uniqueness, and piecewise
degree-`2k` polynomial spline characterization of the minimizer `f_* ∈ H^k(0, 1)` of the
regularized cell-average Tikhonov functional `tikhonovFunctional M k α yTilde` on the
boundary-constrained admissible set `admissibleSet k hk y₀ y₁`.

## Main declarations

* `Papers.«arxiv-2102.09128».SplineSystemRHS`, `Papers.«arxiv-2102.09128».splineSystemMap`,
  `Papers.«arxiv-2102.09128».tikhonovRHS`,
  `Papers.«arxiv-2102.09128».splineSystemMap_bijective`,
  `Papers.«arxiv-2102.09128».solveSplineSystem`: the `(2k + 1) M × (2k + 1) M` linear system
  determining the spline coefficients, proved uniquely solvable via energy-identity injectivity.
* `Papers.«arxiv-2102.09128».tikhonovFunctional_sub_minimizer`,
  `Papers.«arxiv-2102.09128».tikhonovMinimizer`,
  `Papers.«arxiv-2102.09128».tikhonovMinimizer_mem_admissibleSet`,
  `Papers.«arxiv-2102.09128».existsUnique_tikhonovMinimizer`,
  `Papers.«arxiv-2102.09128».tikhonovMinimizer_le`,
  `Papers.«arxiv-2102.09128».tikhonovMinimizer_unique`,
  `Papers.«arxiv-2102.09128».tikhonovMinimizer_eq_spline`: quadratic excess identity, unique
  solvability of the minimization problem for `1 ≤ k < M` and `0 < α`, and characterization of the
  minimizer as the unique `C^{2k-1}` degree-`2k` polynomial spline solving `\eqref{formula}`.

## Source correspondence

* `stochastic_submit.tex` (`arXiv:2102.09128v1`):
  * Section 3, Theorem 3.1 (`\label{th1}`), equations `\eqref{stable}`–`\eqref{formula}`, and
    Remark 3.2 (lines 245–360): `SplineSystemRHS`, `splineSystemMap`,
    `splineSystemMap_bijective`, `tikhonovFunctional_sub_minimizer`, `tikhonovMinimizer`,
    `existsUnique_tikhonovMinimizer`, `tikhonovMinimizer_le`, `tikhonovMinimizer_unique`,
    `tikhonovMinimizer_eq_spline`.

## Formalization notes

None in the statement of Theorem 3.1 (`\label{th1}`); the homogeneous endpoint conditions
`y(0) = y(1) = 0` implicit in choosing `Ỹ_i = 0` in Step 1 (`line 328`) are included explicitly
in the zero right-hand side of `splineSystemMap`.
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Polynomial Topology

namespace Papers.arxiv_2102_09128

/-! ### 1. Polynomial Vanishing Criterion and the `(2k + 1) M × (2k + 1) M` Linear System -/

/-- Target product space of the `(2k + 1) M` linear equations for the spline minimizer:
interior knot `C^{2k-1}` matching, cell `2k`-th derivative equations, left and right natural
boundary conditions, and endpoint Dirichlet data. -/
abbrev SplineSystemRHS (M k : ℕ) : Type :=
  (Fin (M - 1) → Fin (2 * k) → ℝ) × (Fin M → ℝ) × (Fin (k - 1) → ℝ) × (Fin (k - 1) → ℝ) ×
    (ℝ × ℝ)

theorem finrank_splineCoeffs (M k : ℕ) :
    Module.finrank ℝ (SplineCoeffs M k) = M * (2 * k + 1) := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Module.finrank_self, mul_one]

theorem finrank_splineSystemRHS {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    Module.finrank ℝ (SplineSystemRHS M k) = M * (2 * k + 1) := by
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  ring

/-- Linear operator `SplineCoeffs M k →ₗ[ℝ] SplineSystemRHS M k` encoding the `(2k + 1) M`
spline collocation and boundary equations for `1 ≤ M`, `1 ≤ k`, and `α ≠ 0`. -/
def splineSystemMap (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (α : ℝ) :
    SplineCoeffs M k →ₗ[ℝ] SplineSystemRHS M k where
  toFun c :=
    (fun i j ↦
        splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) -
          splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1)),
      fun i ↦ c i ⟨2 * k, Nat.lt_succ_self _⟩ + ((-1 : ℝ) ^ k / α) * splineCellAvg M k c i,
      fun j ↦ c ⟨0, hM⟩ ⟨k + j.val, by omega⟩,
      fun j ↦ splineCellDerivPoly M k c ⟨M - 1, by omega⟩ (k + j.val) 1,
      (c ⟨0, hM⟩ ⟨0, by omega⟩, splineCellPoly M k c ⟨M - 1, by omega⟩ 1))
  map_add' c₁ c₂ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, splineCellDerivPoly_add,
      splineCellAvg_add, ← splineCellDerivPoly_zero] <;> ring
  map_smul' a c := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, splineCellDerivPoly_smul, splineCellAvg_smul,
      ← splineCellDerivPoly_zero] <;> ring

theorem splineSystemMap_apply (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (α : ℝ)
    (c : SplineCoeffs M k) :
    splineSystemMap M k hM hk α c =
      (fun i j ↦
          splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) -
            splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1)),
        fun i ↦ c i ⟨2 * k, Nat.lt_succ_self _⟩ + ((-1 : ℝ) ^ k / α) * splineCellAvg M k c i,
        fun j ↦ c ⟨0, hM⟩ ⟨k + j.val, by omega⟩,
        fun j ↦ splineCellDerivPoly M k c ⟨M - 1, by omega⟩ (k + j.val) 1,
        (c ⟨0, hM⟩ ⟨0, by omega⟩, splineCellPoly M k c ⟨M - 1, by omega⟩ 1)) := by
  unfold splineSystemMap; rfl

/-- Right-hand side of the spline linear system for endpoint data `(y₀, y₁)` and grouped
observations `yTilde : Fin M → ℝ`. -/
@[expose] def tikhonovRHS (M k : ℕ) (α y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    SplineSystemRHS M k :=
  (0, fun i ↦ ((-1 : ℝ) ^ k / α) * yTilde i, 0, 0, (y₀, y₁))

theorem tikhonovRHS_def (M k : ℕ) (α y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    tikhonovRHS M k α y₀ y₁ yTilde =
      (0, fun i ↦ ((-1 : ℝ) ^ k / α) * yTilde i, 0, 0, (y₀, y₁)) := rfl

private lemma exists_root_of_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hint : ∫ x in a..b, f x = 0) :
    ∃ ξ ∈ Set.Ioo a b, f ξ = 0 := by
  by_contra hno
  push Not at hno
  have hpos_or_neg : (∀ x ∈ Set.Ioo a b, 0 < f x) ∨ (∀ x ∈ Set.Ioo a b, f x < 0) := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨x₁, hx₁, hfx₁⟩, ⟨x₂, hx₂, hfx₂⟩⟩
    have hmem : (0 : ℝ) ∈ Set.Icc (f x₁) (f x₂) := ⟨hfx₁, hfx₂⟩
    obtain ⟨ξ, hξ, hfξ⟩ :=
      (isPreconnected_Ioo.image f (hf.mono Set.Ioo_subset_Icc_self)).Icc_subset
        (Set.mem_image_of_mem f hx₁) (Set.mem_image_of_mem f hx₂) hmem
    exact hno ξ hξ hfξ
  have hintIoo : ∫ x in Set.Ioo a b, f x = 0 := by
    rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hf_int : IntegrableOn f (Set.Ioo a b) volume :=
    (hf.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rcases hpos_or_neg with hpos | hneg
  · have hgt : 0 < ∫ x in Set.Ioo a b, f x :=
      (setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦ (hpos x hx).le))
        hf_int).2 (by
          have hsub : Set.Ioo a b ⊆ Function.support f ∩ Set.Ioo a b :=
            fun x hx ↦ ⟨(hpos x hx).ne', hx⟩
          exact lt_of_lt_of_le (by simp [Real.volume_Ioo, sub_pos.mpr hab]) (measure_mono hsub))
    linarith
  · have hneg_int : 0 < ∫ x in Set.Ioo a b, -f x :=
      (setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).2
          (Eventually.of_forall fun x hx ↦ neg_nonneg.mpr (hneg x hx).le))
        hf_int.neg).2 (by
          have hsub : Set.Ioo a b ⊆ Function.support (fun x ↦ -f x) ∩ Set.Ioo a b :=
            fun x hx ↦ ⟨neg_ne_zero.mpr (hneg x hx).ne, hx⟩
          exact lt_of_lt_of_le (by simp [Real.volume_Ioo, sub_pos.mpr hab]) (measure_mono hsub))
    rw [MeasureTheory.integral_neg] at hneg_int
    linarith

private lemma contRep1DL_eq_polynomial_of_weakDeriv_eq_zero :
    ∀ (m : ℕ) (hm : 1 ≤ m) (u : TauCeti.Wkp volume unitIntervalOpen 2 m),
      weakDerivLpL m m le_rfl u = 0 →
      ∃ P : ℝ[X], P.natDegree < m ∧
        ∀ t : Set.Icc (0 : ℝ) 1, contRep1DL 0 m hm u t = P.eval t.val
  | 0, hm, _, _ => absurd hm (lt_irrefl 0)
  | 1, _, u, hz => by
    refine ⟨Polynomial.C (contRep1DL 0 1 zero_lt_one u ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩),
      by simp, fun t ↦ ?_⟩
    have hint := integral_weakDerivLpL_succ_eq_contRep1DL_sub 0 1 zero_lt_one u
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ t
    have hzero : ∫ r in (0 : ℝ)..t.val, weakDerivLpL 1 1 le_rfl u r = 0 := by
      have hae : (weakDerivLpL 1 1 le_rfl u : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
        rw [hz]; exact Lp.coeFn_zero ℝ 2 _
      have hae_ioc : (weakDerivLpL 1 1 le_rfl u : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioc (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
        rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hsub : Set.uIoc 0 t.val ⊆ Set.Ioc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le t.property.1]
        exact Set.Ioc_subset_Ioc_right t.property.2
      have hae_u := ae_restrict_of_ae_restrict_of_subset hsub hae_ioc
      have hcongr : ∫ r in (0 : ℝ)..t.val, weakDerivLpL 1 1 le_rfl u r =
          ∫ _ in (0 : ℝ)..t.val, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_u)
      simpa using hcongr
    rw [hzero] at hint
    simp only [Polynomial.eval_C]
    linarith
  | n + 2, _, u, hz => by
    have hz' : weakDerivLpL (n + 1) (n + 1) le_rfl (lineDerivStepL (n + 1) u) = 0 := by
      rwa [← weakDerivLpL_succ_succ (n + 1) (n + 1) le_rfl u]
    obtain ⟨Q, hQdeg, hQ⟩ :=
      contRep1DL_eq_polynomial_of_weakDeriv_eq_zero (n + 1) (Nat.succ_pos n)
        (lineDerivStepL (n + 1) u) hz'
    let P : ℝ[X] :=
      Polynomial.C (contRep1DL 0 (n + 2) (Nat.succ_pos _) u
        ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) +
      ∑ r ∈ Finset.range (n + 1),
        Polynomial.C (Q.coeff r / ((r + 1 : ℕ) : ℝ)) * Polynomial.X ^ (r + 1)
    have hPdeg : P.natDegree < n + 2 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt (by simp) ?_)
      have hsum_le : (∑ r ∈ Finset.range (n + 1),
          Polynomial.C (Q.coeff r / ((r + 1 : ℕ) : ℝ)) * Polynomial.X ^ (r + 1)).natDegree ≤
          n + 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp; omega)
      omega
    refine ⟨P, hPdeg, fun t ↦ ?_⟩
    have hPeval : ∀ s : ℝ, P.eval s =
        contRep1DL 0 (n + 2) (Nat.succ_pos _) u ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ +
          ∑ r ∈ Finset.range (n + 1), (Q.coeff r / ((r + 1 : ℕ) : ℝ)) * s ^ (r + 1) := by
      intro s
      change Polynomial.evalRingHom s P = _
      simp only [P, map_add, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    have hderiv : ∀ x : ℝ, HasDerivAt (fun s ↦ P.eval s) (Q.eval x) x := fun x ↦ by
      have hd_sum : HasDerivAt (fun s : ℝ ↦ ∑ r ∈ Finset.range (n + 1),
          (Q.coeff r / ((r + 1 : ℕ) : ℝ)) * s ^ (r + 1))
          (∑ r ∈ Finset.range (n + 1), Q.coeff r * x ^ r) x := by
        refine HasDerivAt.fun_sum fun r _ ↦ ?_
        have hpow := (hasDerivAt_pow (r + 1) x).const_mul (Q.coeff r / ((r + 1 : ℕ) : ℝ))
        convert hpow using 1
        have hr0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        field_simp [hr0]; simp
      have hQeval : ∑ r ∈ Finset.range (n + 1), Q.coeff r * x ^ r = Q.eval x :=
        (Polynomial.eval_eq_sum_range' hQdeg x).symm
      rw [funext hPeval, ← hQeval]
      simpa only [Pi.add_def, zero_add] using (hasDerivAt_const x _).add hd_sum
    have hQc : Continuous fun r ↦ Q.eval r := by
      have hfun : (fun r ↦ Q.eval r) = fun r ↦ ∑ i ∈ Finset.range (n + 1), Q.coeff i * r ^ i :=
        funext fun r ↦ Polynomial.eval_eq_sum_range' hQdeg r
      rw [hfun]; fun_prop
    have hint_P : ∫ r in (0 : ℝ)..t.val, Q.eval r = P.eval t.val - P.eval 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
        (hQc.intervalIntegrable 0 t.val)
    have hP0 : P.eval 0 = contRep1DL 0 (n + 2) (Nat.succ_pos _) u
        ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := by
      rw [hPeval 0]
      simp
    have hftc_u := integral_weakDerivLpL_succ_eq_contRep1DL_sub 0 (n + 2) (Nat.succ_pos _) u
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ t
    have hae_w1 : (weakDerivLpL 1 (n + 2) (by omega : 1 ≤ n + 2) u : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] fun r ↦ Q.eval r := by
      filter_upwards [weakDerivLpL_ae_eq_contRep1DL 1 (n + 2) (by omega) u,
        ae_restrict_mem measurableSet_Ioo] with r hr hrI
      rw [hr, contRep1DL_succ_succ, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hrI)]
      exact hQ _
    have hint_eq : ∫ r in (0 : ℝ)..t.val, weakDerivLpL 1 (n + 2) (by omega) u r =
        ∫ r in (0 : ℝ)..t.val, Q.eval r := by
      have hae_ioc : (weakDerivLpL 1 (n + 2) (by omega : 1 ≤ n + 2) u : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioc (0 : ℝ) 1)] fun r ↦ Q.eval r := by
        rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hsub : Set.uIoc 0 t.val ⊆ Set.Ioc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le t.property.1]
        exact Set.Ioc_subset_Ioc_right t.property.2
      exact intervalIntegral.integral_congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mp
          (ae_restrict_of_ae_restrict_of_subset hsub hae_ioc))
    linarith [hftc_u, hint_eq, hint_P, hP0]

private lemma wkp_eq_zero_of_weakDeriv_eq_zero_of_cellAvg_eq_zero {M k : ℕ} (hk : 1 ≤ k)
    (hMk : k < M) (u : TauCeti.Wkp volume unitIntervalOpen 2 k)
    (hder : weakDerivLpL k k le_rfl u = 0)
    (havg : ∀ i : Fin M, cellAvgWkp M k i u = 0) : u = 0 := by
  have hM : 1 ≤ M := by omega
  obtain ⟨P, hPdeg, hP⟩ := contRep1DL_eq_polynomial_of_weakDeriv_eq_zero k hk u hder
  have hroot_exists : ∀ i : Fin M,
      ∃ ξ ∈ Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)), P.eval ξ = 0 := fun i ↦ by
    have hi_sub : Set.Icc (coarseGrid M i.val) (coarseGrid M (i.val + 1)) ⊆ Set.Icc (0 : ℝ) 1 :=
      fun _ hx ↦ ⟨(coarseGrid_mem_Icc i.isLt.le).1.trans hx.1,
        hx.2.trans (coarseGrid_mem_Icc (Nat.succ_le_of_lt i.isLt)).2⟩
    have hint0 : ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), P.eval x = 0 := by
      have hc := havg i
      rw [cellAvgWkp_eq_integral_contRep1DL M k hk i u] at hc
      have h1M : (1 / coarseMesh M) ≠ 0 := by
        have := coarseMesh_pos hM; positivity
      have hint_rep : ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
          contRep1DL 0 k hk u (Set.projIcc (0 : ℝ) 1 zero_le_one x) = 0 :=
        (mul_eq_zero.mp hc).resolve_left h1M
      rw [← hint_rep]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (coarseGrid_lt_succ hM i.val).le] at hx
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := hi_sub hx
      rw [Set.projIcc_of_mem zero_le_one hx01, hP ⟨x, hx01⟩]
    have hPc : ContinuousOn (fun x ↦ P.eval x)
        (Set.Icc (coarseGrid M i.val) (coarseGrid M (i.val + 1))) := by
      have hfun : (fun x ↦ P.eval x) = fun x ↦ ∑ j ∈ Finset.range k, P.coeff j * x ^ j :=
        funext fun x ↦ Polynomial.eval_eq_sum_range' hPdeg x
      rw [hfun]; exact Continuous.continuousOn (by fun_prop)
    exact exists_root_of_integral_eq_zero (coarseGrid_lt_succ hM i.val) hPc hint0
  choose ξ hξI hξ0 using hroot_exists
  have hξ_inj : Function.Injective ξ := by
    intro i j hij
    by_contra hne
    have hdisj := pairwiseDisjoint_Ioo_coarseGrid M (Finset.mem_univ i) (Finset.mem_univ j) hne
    exact Set.disjoint_left.mp hdisj (hξI i) (hij ▸ hξI j)
  let Z : Finset ℝ := Finset.univ.image ξ
  have hZcard : Z.card = M := by
    rw [Finset.card_image_of_injective _ hξ_inj, Finset.card_fin]
  have hP0 : P = 0 := by
    by_contra hne
    have hsub : Z.val ⊆ P.roots := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ Z from hx)
      exact (Polynomial.mem_roots hne).mpr (hξ0 i)
    have hle' : Z.val ≤ P.roots := (Multiset.le_iff_subset Z.nodup).mpr hsub
    have hcard : Z.card ≤ P.natDegree :=
      (Multiset.card_le_card hle').trans (Polynomial.card_roots' P)
    omega
  have hae0 : (TauCeti.Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun _ ↦ (0 : ℝ) := by
    have h := weakDerivLpL_ae_eq_contRep1DL 0 k hk u
    rw [weakDerivLpL_zero] at h
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with x hx _
    rw [hx, hP _, hP0, Polynomial.eval_zero]
  have hval0 : TauCeti.Wkp.value k u = 0 :=
    Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 _).symm)
  refine TauCeti.Wkp.ext k (hval0.trans ?_)
  rw [← TauCeti.Wkp.valueL_apply, map_zero]

private lemma splineCoeffs_eq_zero_of_splineToWkp_eq_zero {M k : ℕ} (hM : 1 ≤ M)
    (c : SplineCoeffs M k)
    (hknot : ∀ (i : Fin (M - 1)) (j : Fin (2 * k)),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1)))
    (hu : splineToWkp M k hM c hknot = 0) : c = 0 := by
  have hae0 : splineEval M k hM c =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
    have h := (value_splineToWkp_ae hM c hknot).symm
    rw [hu, ← TauCeti.Wkp.valueL_apply, map_zero] at h
    exact h.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
  funext i r
  have hcell_ae : splineCellDerivPoly M k c i 0 =ᵐ[
      volume.restrict (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)))]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_coarseGrid_subset M i) hae0,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [← hx, splineEval_def, splineEvalDeriv_eq_on_Ioo hM c 0 i hxI, splineCellDerivPoly_zero]
  have hcell_zero : ∀ j : ℕ, ∀ x ∈ Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
      splineCellDerivPoly M k c i j x = 0 := by
    intro j
    induction j with
    | zero =>
      intro x hx
      have heq := Measure.eqOn_open_of_ae_eq hcell_ae isOpen_Ioo
        (continuous_splineCellDerivPoly M k c i 0).continuousOn continuousOn_const
      exact heq hx
    | succ j ih =>
      intro x hx
      have hev : splineCellDerivPoly M k c i j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) ih
      rw [← deriv_splineCellDerivPoly M k c i j x, hev.deriv_eq, deriv_const]
  have hcont := continuous_splineCellDerivPoly M k c i r.val
  have hleft_mem : coarseGrid M i.val ∈
      closure (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))) := by
    rw [closure_Ioo (coarseGrid_lt_succ hM i.val).ne]
    exact Set.left_mem_Icc.mpr (coarseGrid_lt_succ hM i.val).le
  have hzero_left : splineCellDerivPoly M k c i r.val (coarseGrid M i.val) = 0 :=
    (isClosed_eq hcont continuous_const).closure_subset_iff.mpr
      (fun x hx ↦ hcell_zero r.val x hx) hleft_mem
  rw [splineCellDerivPoly_left] at hzero_left
  split_ifs at hzero_left with hlt
  · exact hzero_left
  · exact absurd r.isLt hlt

/-! ### 2. Integration by Parts and Bijectivity of `\eqref{formula}` -/

private lemma integral_Ioo_eq_sum_intervalIntegral {M : ℕ} (hM : 1 ≤ M) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Set.Ioo (0 : ℝ) 1) volume) :
    ∫ x in (0 : ℝ)..1, F x =
      ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), F x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_Ioo_eq_sum_coarseGrid hM hF]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_of_le (coarseGrid_lt_succ hM i.val).le,
    integral_Ioc_eq_integral_Ioo]

private lemma spline_homog_energy_eq_zero {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) {α : ℝ}
    (hα : 0 < α) (c : SplineCoeffs M k) (hc : splineSystemMap M k hM hk α c = 0) :
    α * (∑ i : Fin M,
      ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
        (splineCellDerivPoly M k c i k x) ^ 2) +
      (1 / (M : ℝ)) * ∑ i : Fin M, (splineCellAvg M k c i) ^ 2 = 0 := by
  have hknot : ∀ (i : Fin (M - 1)) (j : Fin (2 * k)),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1)) :=
    fun i j ↦ sub_eq_zero.mp (congrFun (congrFun (congrArg Prod.fst hc) i) j)
  have hcell : ∀ i : Fin M,
      c i ⟨2 * k, Nat.lt_succ_self _⟩ = -(((-1 : ℝ) ^ k / α) * splineCellAvg M k c i) :=
    fun i ↦ eq_neg_of_add_eq_zero_left
      (congrFun (congrArg (fun x ↦ x.2.1) hc) i)
  have hLBC : ∀ j : Fin (k - 1), c ⟨0, hM⟩ ⟨k + j.val, by omega⟩ = 0 :=
    fun j ↦ congrFun (congrArg (fun x ↦ x.2.2.1) hc) j
  have hRBC : ∀ j : Fin (k - 1), splineCellDerivPoly M k c ⟨M - 1, by omega⟩ (k + j.val) 1 = 0 :=
    fun j ↦ congrFun (congrArg (fun x ↦ x.2.2.2.1) hc) j
  have hD0 : c ⟨0, hM⟩ ⟨0, by omega⟩ = 0 := congrArg (fun x ↦ x.2.2.2.2.1) hc
  have hD1 : splineCellPoly M k c ⟨M - 1, by omega⟩ 1 = 0 := congrArg (fun x ↦ x.2.2.2.2.2) hc
  have hstep : ∀ (j : ℕ) (hj : j < k),
      (∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
        splineCellDerivPoly M k c i (k + j) x * splineCellDerivPoly M k c i (k - j) x) =
      -(∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
        splineCellDerivPoly M k c i (k + j + 1) x * splineCellDerivPoly M k c i (k - 1 - j) x) := by
    intro j hj
    have hcell_ibp : ∀ i : Fin M,
        ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
          splineCellDerivPoly M k c i (k + j) x * splineCellDerivPoly M k c i (k - j) x =
        (splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
            splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M (i.val + 1)) -
          splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) *
            splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M i.val)) -
        ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
          splineCellDerivPoly M k c i (k + j + 1) x *
            splineCellDerivPoly M k c i (k - 1 - j) x := by
      intro i
      have hprod : ∀ x ∈ Set.uIcc (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
          HasDerivAt (fun t ↦ splineCellDerivPoly M k c i (k + j) t *
              splineCellDerivPoly M k c i (k - 1 - j) t)
            (splineCellDerivPoly M k c i (k + j + 1) x *
                splineCellDerivPoly M k c i (k - 1 - j) x +
              splineCellDerivPoly M k c i (k + j) x *
                splineCellDerivPoly M k c i (k - j) x) x := fun x _ ↦ by
        have h1 := hasDerivAt_splineCellDerivPoly M k c i (k + j) x
        have h2 := hasDerivAt_splineCellDerivPoly M k c i (k - 1 - j) x
        have hsub : k - 1 - j + 1 = k - j := by omega
        rw [hsub] at h2
        exact h1.mul h2
      have hint1 : IntervalIntegrable (fun x ↦ splineCellDerivPoly M k c i (k + j + 1) x *
          splineCellDerivPoly M k c i (k - 1 - j) x) volume
          (coarseGrid M i.val) (coarseGrid M (i.val + 1)) :=
        ((continuous_splineCellDerivPoly M k c i (k + j + 1)).mul
          (continuous_splineCellDerivPoly M k c i (k - 1 - j))).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun x ↦ splineCellDerivPoly M k c i (k + j) x *
          splineCellDerivPoly M k c i (k - j) x) volume
          (coarseGrid M i.val) (coarseGrid M (i.val + 1)) :=
        ((continuous_splineCellDerivPoly M k c i (k + j)).mul
          (continuous_splineCellDerivPoly M k c i (k - j))).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
      rw [intervalIntegral.integral_add hint1 hint2] at hftc
      linarith
    have hbdry : (∑ i : Fin M,
        (splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
            splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M (i.val + 1)) -
          splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) *
            splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M i.val))) = 0 := by
      have hknot1 : ∀ l : Fin (M - 1),
          splineCellDerivPoly M k c ⟨l.val + 1, by omega⟩ (k + j) (coarseGrid M (l.val + 1)) =
            splineCellDerivPoly M k c ⟨l.val, by omega⟩ (k + j) (coarseGrid M (l.val + 1)) :=
        fun l ↦ hknot l ⟨k + j, by omega⟩
      have hknot2 : ∀ l : Fin (M - 1),
          splineCellDerivPoly M k c ⟨l.val + 1, by omega⟩ (k - 1 - j) (coarseGrid M (l.val + 1)) =
            splineCellDerivPoly M k c ⟨l.val, by omega⟩ (k - 1 - j) (coarseGrid M (l.val + 1)) :=
        fun l ↦ hknot l ⟨k - 1 - j, by omega⟩
      have hswap : ∀ i : Fin M,
          splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
              splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M (i.val + 1)) -
            splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) *
              splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M i.val) =
          splineEvalDeriv M k hM c (k + j) (coarseGrid M (i.val + 1)) *
              splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M (i.val + 1)) -
            splineEvalDeriv M k hM c (k + j) (coarseGrid M i.val) *
              splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M i.val) := fun i ↦ by
        rw [splineEvalDeriv_eq_on_Icc_of_knot hM c (k + j) hknot1 i
            ⟨(coarseGrid_lt_succ hM i.val).le, le_rfl⟩,
          splineEvalDeriv_eq_on_Icc_of_knot hM c (k - 1 - j) hknot2 i
            ⟨(coarseGrid_lt_succ hM i.val).le, le_rfl⟩,
          splineEvalDeriv_eq_on_Ico hM c (k + j) i ⟨le_rfl, coarseGrid_lt_succ hM i.val⟩,
          splineEvalDeriv_eq_on_Ico hM c (k - 1 - j) i ⟨le_rfl, coarseGrid_lt_succ hM i.val⟩]
      have htele : (∑ i : Fin M,
          (splineEvalDeriv M k hM c (k + j) (coarseGrid M (i.val + 1)) *
              splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M (i.val + 1)) -
            splineEvalDeriv M k hM c (k + j) (coarseGrid M i.val) *
              splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M i.val))) =
          splineEvalDeriv M k hM c (k + j) (coarseGrid M M) *
              splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M M) -
            splineEvalDeriv M k hM c (k + j) (coarseGrid M 0) *
              splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M 0) := by
        calc ∑ i : Fin M,
            (splineEvalDeriv M k hM c (k + j) (coarseGrid M (i.val + 1)) *
                splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M (i.val + 1)) -
              splineEvalDeriv M k hM c (k + j) (coarseGrid M i.val) *
                splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M i.val))
            = ∑ i ∈ Finset.range M,
              (splineEvalDeriv M k hM c (k + j) (coarseGrid M (i + 1)) *
                  splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M (i + 1)) -
                splineEvalDeriv M k hM c (k + j) (coarseGrid M i) *
                  splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M i)) :=
              Fin.sum_univ_eq_sum_range (fun i ↦
                splineEvalDeriv M k hM c (k + j) (coarseGrid M (i + 1)) *
                    splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M (i + 1)) -
                  splineEvalDeriv M k hM c (k + j) (coarseGrid M i) *
                    splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M i)) M
          _ = _ := Finset.sum_range_sub (fun i ↦
              splineEvalDeriv M k hM c (k + j) (coarseGrid M i) *
                splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M i)) M
      calc ∑ i : Fin M,
          (splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
              splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M (i.val + 1)) -
            splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) *
              splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M i.val))
          = ∑ i : Fin M,
            (splineEvalDeriv M k hM c (k + j) (coarseGrid M (i.val + 1)) *
                splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M (i.val + 1)) -
              splineEvalDeriv M k hM c (k + j) (coarseGrid M i.val) *
                splineEvalDeriv M k hM c (k - 1 - j) (coarseGrid M i.val)) :=
            Finset.sum_congr rfl fun i _ ↦ hswap i
        _ = splineEvalDeriv M k hM c (k + j) 1 * splineEvalDeriv M k hM c (k - 1 - j) 1 -
              splineEvalDeriv M k hM c (k + j) 0 * splineEvalDeriv M k hM c (k - 1 - j) 0 := by
            rw [htele, coarseGrid_zero, coarseGrid_self hM]
        _ = 0 := by
            rw [splineEvalDeriv_zero, splineEvalDeriv_one, splineEvalDeriv_zero,
              splineEvalDeriv_one]
            have hterm1 : splineCellDerivPoly M k c ⟨M - 1, by omega⟩ (k + j) 1 *
                splineCellDerivPoly M k c ⟨M - 1, by omega⟩ (k - 1 - j) 1 = 0 := by
              by_cases hj1 : j < k - 1
              · rw [hRBC ⟨j, hj1⟩, zero_mul]
              · have h0 : k - 1 - j = 0 := by omega
                rw [h0, splineCellDerivPoly_zero, hD1, mul_zero]
            have hterm0 : splineCellDerivPoly M k c ⟨0, hM⟩ (k + j) 0 *
                splineCellDerivPoly M k c ⟨0, hM⟩ (k - 1 - j) 0 = 0 := by
              by_cases hj1 : j < k - 1
              · rw [show splineCellDerivPoly M k c ⟨0, hM⟩ (k + j) 0 =
                    splineCellDerivPoly M k c ⟨0, hM⟩ (k + j)
                      (coarseGrid M (⟨0, hM⟩ : Fin M).val) by simp,
                  splineCellDerivPoly_left]
                split_ifs with hlt
                · rw [hLBC ⟨j, hj1⟩, zero_mul]
                · omega
              · have h0 : k - 1 - j = 0 := by omega
                rw [h0, show splineCellDerivPoly M k c ⟨0, hM⟩ 0 0 =
                    splineCellDerivPoly M k c ⟨0, hM⟩ 0
                      (coarseGrid M (⟨0, hM⟩ : Fin M).val) by simp,
                  splineCellDerivPoly_left]
                split_ifs with hlt
                · rw [hD0, mul_zero]
                · omega
            rw [hterm1, hterm0, sub_zero]
    calc ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
          splineCellDerivPoly M k c i (k + j) x * splineCellDerivPoly M k c i (k - j) x
        = ∑ i : Fin M,
          ((splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
              splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M (i.val + 1)) -
            splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) *
              splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M i.val)) -
            ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
              splineCellDerivPoly M k c i (k + j + 1) x *
                splineCellDerivPoly M k c i (k - 1 - j) x) :=
          Finset.sum_congr rfl fun i _ ↦ hcell_ibp i
      _ = (∑ i : Fin M,
            (splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
                splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M (i.val + 1)) -
              splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) *
                splineCellDerivPoly M k c i (k - 1 - j) (coarseGrid M i.val))) -
          ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
            splineCellDerivPoly M k c i (k + j + 1) x *
              splineCellDerivPoly M k c i (k - 1 - j) x := by rw [Finset.sum_sub_distrib]
      _ = -(∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
            splineCellDerivPoly M k c i (k + j + 1) x *
              splineCellDerivPoly M k c i (k - 1 - j) x) := by rw [hbdry, zero_sub]
  have hiter : ∀ (m : ℕ) (hm : m ≤ k),
      (∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
        (splineCellDerivPoly M k c i k x) ^ 2) =
      (-1 : ℝ) ^ m * ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
        splineCellDerivPoly M k c i (k + m) x * splineCellDerivPoly M k c i (k - m) x := by
    intro m
    induction m with
    | zero => intro _; simp [sq]
    | succ m ih =>
      intro hm
      rw [ih (Nat.le_of_succ_le hm), hstep m hm, pow_succ]
      have hsub : k - 1 - m = k - (m + 1) := by omega
      rw [hsub]; simp only [mul_neg, neg_mul, mul_one, Nat.add_assoc]
  have hfinal := hiter k le_rfl
  rw [show k + k = 2 * k by omega, Nat.sub_self] at hfinal
  have hrhs_eval : ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
      splineCellDerivPoly M k c i (2 * k) x * splineCellDerivPoly M k c i 0 x =
      -(((-1 : ℝ) ^ k / α) * (1 / (M : ℝ)) * ∑ i : Fin M, (splineCellAvg M k c i) ^ 2) := by
    have hterm : ∀ i : Fin M,
        ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
          splineCellDerivPoly M k c i (2 * k) x * splineCellDerivPoly M k c i 0 x =
        -(((-1 : ℝ) ^ k / α) * (1 / (M : ℝ)) * (splineCellAvg M k c i) ^ 2) := fun i ↦ by
      simp_rw [splineCellDerivPoly_two_mul, splineCellDerivPoly_zero, hcell i,
        intervalIntegral.integral_const_mul]
      have havg : ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), splineCellPoly M k c i x =
          coarseMesh M * splineCellAvg M k c i := by
        rw [splineCellAvg_eq_integral hM k c i]
        have hh := coarseMesh_pos hM
        field_simp [hh.ne']
      rw [havg, coarseMesh_def]; ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hrhs_eval] at hfinal
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow]
  have hsimp : ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
      (splineCellDerivPoly M k c i k x) ^ 2 =
      -(1 / (α * (M : ℝ))) * ∑ i : Fin M, (splineCellAvg M k c i) ^ 2 := by
    rw [hfinal]
    calc (-1 : ℝ) ^ k * -((-1 : ℝ) ^ k / α * (1 / ↑M) * ∑ i : Fin M, splineCellAvg M k c i ^ 2)
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
            (-(1 / (α * ↑M)) * ∑ i : Fin M, splineCellAvg M k c i ^ 2) := by ring
      _ = -(1 / (α * ↑M)) * ∑ i : Fin M, splineCellAvg M k c i ^ 2 := by rw [hsign, one_mul]
  rw [hsimp]
  have hα0 : α ≠ 0 := hα.ne'
  field_simp [hα0]; ring

/-- Unique solvability of the `(2k + 1) M × (2k + 1) M` spline linear system.
For `1 ≤ k < M` and `0 < α`, `splineSystemMap M k hM hk α` is bijective. -/
theorem splineSystemMap_bijective {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M) {α : ℝ}
    (hα : 0 < α) : Function.Bijective (splineSystemMap M k hM hk α) := by
  have heq : Module.finrank ℝ (SplineCoeffs M k) = Module.finrank ℝ (SplineSystemRHS M k) := by
    rw [finrank_splineCoeffs, finrank_splineSystemRHS hM hk]
  suffices hinj : Function.Injective (splineSystemMap M k hM hk α) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  have hknot : ∀ (i : Fin (M - 1)) (j : Fin (2 * k)),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1)) :=
    fun i j ↦ sub_eq_zero.mp (congrFun (congrFun (congrArg Prod.fst hc) i) j)
  have henergy := spline_homog_energy_eq_zero hM hk hα c hc
  have hsum1_nn : 0 ≤ ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
      (splineCellDerivPoly M k c i k x) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ intervalIntegral.integral_nonneg
      (coarseGrid_lt_succ hM i.val).le fun _ _ ↦ sq_nonneg _
  have hsum2_nn : 0 ≤ ∑ i : Fin M, (splineCellAvg M k c i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hα_nn : 0 ≤ α * ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
      (splineCellDerivPoly M k c i k x) ^ 2 := mul_nonneg hα.le hsum1_nn
  have hM_nn : 0 ≤ (1 / (M : ℝ)) * ∑ i : Fin M, (splineCellAvg M k c i) ^ 2 :=
    mul_nonneg (by positivity) hsum2_nn
  have hterm1 : α * ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
      (splineCellDerivPoly M k c i k x) ^ 2 = 0 := by linarith
  have hterm2 : (1 / (M : ℝ)) * ∑ i : Fin M, (splineCellAvg M k c i) ^ 2 = 0 := by linarith
  have hnorm_k : ‖weakDerivLpL k k le_rfl (splineToWkp M k hM c hknot)‖ ^ 2 = 0 := by
    rw [l2_norm_sq_eq_setIntegral]
    have hae : (fun x ↦ (weakDerivLpL k k le_rfl (splineToWkp M k hM c hknot) x) ^ 2) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] fun x ↦ (splineEvalDeriv M k hM c k x) ^ 2 :=
      (weakDerivLpL_splineToWkp_ae hM c hknot k le_rfl).mono fun _ hx ↦ congrArg (· ^ 2) hx
    have hint_sq : IntegrableOn (fun x ↦ (splineEvalDeriv M k hM c k x) ^ 2)
        (Set.Ioo (0 : ℝ) 1) volume := by
      have hsq : IntegrableOn (fun x ↦ ((memLp_splineEvalDeriv M k hM c k).toLp _ x) ^ 2)
          (Set.Ioo (0 : ℝ) 1) volume := by
        simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using
          (Lp.memLp ((memLp_splineEvalDeriv M k hM c k).toLp _)).norm.integrable_sq
      exact hsq.congr
        (((memLp_splineEvalDeriv M k hM c k).coeFn_toLp).mono fun _ hx ↦ congrArg (· ^ 2) hx)
    rw [MeasureTheory.integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_Ioo_eq_sum_intervalIntegral hM hint_sq]
    have heq_cells : ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
        (splineEvalDeriv M k hM c k x) ^ 2 =
        ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
          (splineCellDerivPoly M k c i k x) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne (coarseGrid M (i.val + 1))] with x hxb hxI
      rw [Set.uIoc_of_le (coarseGrid_lt_succ hM i.val).le] at hxI
      rw [splineEvalDeriv_eq_on_Ico hM c k i ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hxb⟩]
    rw [heq_cells]
    exact (mul_eq_zero.mp hterm1).resolve_left hα.ne'
  have hder0 : weakDerivLpL k k le_rfl (splineToWkp M k hM c hknot) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_k)
  have havg0 : ∀ i : Fin M, cellAvgWkp M k i (splineToWkp M k hM c hknot) = 0 := by
    intro i
    rw [cellAvgWkp_splineToWkp]
    have hsum0 : ∑ j : Fin M, (splineCellAvg M k c j) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm2).resolve_left (by positivity)
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i))
  have hu0 : splineToWkp M k hM c hknot = 0 :=
    wkp_eq_zero_of_weakDeriv_eq_zero_of_cellAvg_eq_zero hk hMk _ hder0 havg0
  exact splineCoeffs_eq_zero_of_splineToWkp_eq_zero hM c hknot hu0

/-- Unique spline coefficient vector solving the spline system for `(y₀, y₁, yTilde)`. -/
def solveSplineSystem (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M) (α : ℝ) (hα : 0 < α)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) : SplineCoeffs M k :=
  (LinearEquiv.ofBijective (splineSystemMap M k hM hk α)
    (splineSystemMap_bijective hM hk hMk hα)).symm (tikhonovRHS M k α y₀ y₁ yTilde)

theorem splineSystemMap_solveSplineSystem {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M)
    {α : ℝ} (hα : 0 < α) (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    splineSystemMap M k hM hk α (solveSplineSystem M k hM hk hMk α hα y₀ y₁ yTilde) =
      tikhonovRHS M k α y₀ y₁ yTilde :=
  (LinearEquiv.ofBijective (splineSystemMap M k hM hk α)
    (splineSystemMap_bijective hM hk hMk hα)).apply_symm_apply _

/-! ### 3. Euler–Lagrange Identity, Quadratic Excess, and Theorem 3.1 -/

private lemma norm_add_sq_l2 (u v : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (∫ x in (0 : ℝ)..1, u x * v x) + ‖v‖ ^ 2 := by
  have hae : (fun x ↦ ((u + v) x) ^ 2) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ (u x + v x) ^ 2 :=
    (Lp.coeFn_add u v).mono fun _ hx ↦ congrArg (· ^ 2) hx
  rw [l2_norm_sq_eq_setIntegral (u + v), MeasureTheory.integral_congr_ae hae]
  have hu2 : IntegrableOn (fun x ↦ (u x) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using (Lp.memLp u).norm.integrable_sq
  have hv2 : IntegrableOn (fun x ↦ (v x) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using (Lp.memLp v).norm.integrable_sq
  have huv := integrableOn_mul_of_lp2 u v
  have hexp : ∫ x in Set.Ioo (0 : ℝ) 1, (u x + v x) ^ 2 =
      ∫ x in Set.Ioo (0 : ℝ) 1, ((u x ^ 2 + 2 * (u x * v x)) + v x ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hsplit1 : ∫ x in Set.Ioo (0 : ℝ) 1, ((u x ^ 2 + 2 * (u x * v x)) + v x ^ 2) =
      (∫ x in Set.Ioo (0 : ℝ) 1, (u x ^ 2 + 2 * (u x * v x))) +
        ∫ x in Set.Ioo (0 : ℝ) 1, v x ^ 2 :=
    MeasureTheory.integral_add (hu2.add (huv.const_mul 2)) hv2
  have hsplit2 : ∫ x in Set.Ioo (0 : ℝ) 1, (u x ^ 2 + 2 * (u x * v x)) =
      (∫ x in Set.Ioo (0 : ℝ) 1, u x ^ 2) + ∫ x in Set.Ioo (0 : ℝ) 1, 2 * (u x * v x) :=
    MeasureTheory.integral_add hu2 (huv.const_mul 2)
  rw [hexp, hsplit1, hsplit2, MeasureTheory.integral_const_mul,
    ← l2_norm_sq_eq_setIntegral u, ← l2_norm_sq_eq_setIntegral v]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma spline_euler_lagrange {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) {α : ℝ} (hα : α ≠ 0)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) (c : SplineCoeffs M k)
    (hc : splineSystemMap M k hM hk α c = tikhonovRHS M k α y₀ y₁ yTilde)
    (hknot : ∀ (i : Fin (M - 1)) (j : Fin (2 * k)),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1)))
    (g : TauCeti.Wkp volume unitIntervalOpen 2 k) (hg : g ∈ admissibleSet k hk 0 0) :
    α * ∫ x in (0 : ℝ)..1,
        weakDerivLpL k k le_rfl g x * weakDerivLpL k k le_rfl (splineToWkp M k hM c hknot) x =
      (1 / (M : ℝ)) * ∑ i : Fin M,
        (yTilde i - cellAvgWkp M k i (splineToWkp M k hM c hknot)) * cellAvgWkp M k i g := by
  have hcell : ∀ i : Fin M,
      c i ⟨2 * k, Nat.lt_succ_self _⟩ =
        ((-1 : ℝ) ^ k / α) * (yTilde i - splineCellAvg M k c i) := fun i ↦ by
    have he := congrFun (congrArg (fun x ↦ x.2.1) hc) i
    change c i ⟨2 * k, Nat.lt_succ_self _⟩ + ((-1 : ℝ) ^ k / α) * splineCellAvg M k c i =
      ((-1 : ℝ) ^ k / α) * yTilde i at he
    linarith
  have hLBC : ∀ j : Fin (k - 1), c ⟨0, hM⟩ ⟨k + j.val, by omega⟩ = 0 :=
    fun j ↦ congrFun (congrArg (fun x ↦ x.2.2.1) hc) j
  have hRBC : ∀ j : Fin (k - 1), splineCellDerivPoly M k c ⟨M - 1, by omega⟩ (k + j.val) 1 = 0 :=
    fun j ↦ congrFun (congrArg (fun x ↦ x.2.2.2.1) hc) j
  let hcast_wd (a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) (hab : a = b) :
      weakDerivLpL a k ha g = weakDerivLpL b k hb g := by
    subst hab; rfl
  have hstep : ∀ (j : ℕ) (hj : j < k),
      (∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
        splineCellDerivPoly M k c i (k + j) x * weakDerivLpL (k - j) k (by omega) g x) =
      -(∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
        splineCellDerivPoly M k c i (k + j + 1) x * weakDerivLpL (k - 1 - j) k (by omega) g x) := by
    intro j hj
    let v : ℝ → ℝ := fun x ↦
      contRep1DL (k - 1 - j) k (by omega) g (Set.projIcc (0 : ℝ) 1 zero_le_one x)
    have hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) 1) :=
      ((contRep1DL (k - 1 - j) k (by omega) g).continuous.comp continuous_projIcc).continuousOn
    have hv_ae : (weakDerivLpL (k - 1 - j) k (by omega) g : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] v :=
      weakDerivLpL_ae_eq_contRep1DL (k - 1 - j) k (by omega) g
    have hweak_full : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen
        v (weakDerivLpL (k - j) k (by omega) g) 1 := by
      have hw := hasWeakLineDerivOn_weakDerivLpL (k - 1 - j) k (by omega) g
      rw [hcast_wd (k - 1 - j + 1) (k - j) (by omega) (by omega) (by omega)] at hw
      exact hw.congr_ae hv_ae
    have hcell_ibp : ∀ i : Fin M,
        ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
          splineCellDerivPoly M k c i (k + j) x * weakDerivLpL (k - j) k (by omega) g x =
        (splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
            v (coarseGrid M (i.val + 1)) -
          splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) *
            v (coarseGrid M i.val)) -
        ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
          splineCellDerivPoly M k c i (k + j + 1) x *
            weakDerivLpL (k - 1 - j) k (by omega) g x := by
      intro i
      let a := coarseGrid M i.val
      let b := coarseGrid M (i.val + 1)
      have hab : a < b := coarseGrid_lt_succ hM i.val
      have hi_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦
        ⟨(coarseGrid_mem_Icc i.isLt.le).1.trans hx.1,
          hx.2.trans (coarseGrid_mem_Icc (Nat.succ_le_of_lt i.isLt)).2⟩
      have hweak_i := hweak_full.mono (Ω' := ⟨Set.Ioo a b, isOpen_Ioo⟩) (Ioo_coarseGrid_subset M i)
      have hint_i : IntegrableOn (weakDerivLpL (k - j) k (by omega) g : ℝ → ℝ) (Set.Ioo a b)
          volume := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
          Real.isFiniteMeasure_restrict_Ioo 0 1
        exact ((Lp.memLp _).integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_coarseGrid_subset M i) le_rfl)
      have hv_ae_i := ae_restrict_of_ae_restrict_of_subset (Ioo_coarseGrid_subset M i)
        (EventuallyEq.rfl : v =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] v)
      have hibp := hweak_i.integral_deriv_smul_eq_sub hint_i (hv_cont.mono hi_sub) hv_ae_i hab.le
        (contDiff_splineCellDerivPoly M k c i (k + j) 1)
      simp only [smul_eq_mul, deriv_splineCellDerivPoly] at hibp
      have hint_ae : ∫ x in a..b, splineCellDerivPoly M k c i (k + j + 1) x * v x =
          ∫ x in a..b, splineCellDerivPoly M k c i (k + j + 1) x *
            weakDerivLpL (k - 1 - j) k (by omega) g x := by
        rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_coarseGrid_subset M i)
          hv_ae] with x hx
        rw [hx]
      linarith [hibp, hint_ae]
    have hbdry : (∑ i : Fin M,
        (splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
            v (coarseGrid M (i.val + 1)) -
          splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) *
            v (coarseGrid M i.val))) = 0 := by
      have hknot1 : ∀ l : Fin (M - 1),
          splineCellDerivPoly M k c ⟨l.val + 1, by omega⟩ (k + j) (coarseGrid M (l.val + 1)) =
            splineCellDerivPoly M k c ⟨l.val, by omega⟩ (k + j) (coarseGrid M (l.val + 1)) :=
        fun l ↦ hknot l ⟨k + j, by omega⟩
      have hswap : ∀ i : Fin M,
          splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
              v (coarseGrid M (i.val + 1)) -
            splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) * v (coarseGrid M i.val) =
          splineEvalDeriv M k hM c (k + j) (coarseGrid M (i.val + 1)) *
              v (coarseGrid M (i.val + 1)) -
            splineEvalDeriv M k hM c (k + j) (coarseGrid M i.val) * v (coarseGrid M i.val) :=
        fun i ↦ by
          rw [splineEvalDeriv_eq_on_Icc_of_knot hM c (k + j) hknot1 i
              ⟨(coarseGrid_lt_succ hM i.val).le, le_rfl⟩,
            splineEvalDeriv_eq_on_Ico hM c (k + j) i ⟨le_rfl, coarseGrid_lt_succ hM i.val⟩]
      have htele : (∑ i : Fin M,
          (splineEvalDeriv M k hM c (k + j) (coarseGrid M (i.val + 1)) *
              v (coarseGrid M (i.val + 1)) -
            splineEvalDeriv M k hM c (k + j) (coarseGrid M i.val) *
              v (coarseGrid M i.val))) =
          splineEvalDeriv M k hM c (k + j) (coarseGrid M M) * v (coarseGrid M M) -
            splineEvalDeriv M k hM c (k + j) (coarseGrid M 0) * v (coarseGrid M 0) := by
        calc ∑ i : Fin M,
            (splineEvalDeriv M k hM c (k + j) (coarseGrid M (i.val + 1)) *
                v (coarseGrid M (i.val + 1)) -
              splineEvalDeriv M k hM c (k + j) (coarseGrid M i.val) *
                v (coarseGrid M i.val))
            = ∑ i ∈ Finset.range M,
              (splineEvalDeriv M k hM c (k + j) (coarseGrid M (i + 1)) *
                  v (coarseGrid M (i + 1)) -
                splineEvalDeriv M k hM c (k + j) (coarseGrid M i) *
                  v (coarseGrid M i)) :=
              Fin.sum_univ_eq_sum_range (fun i ↦
                splineEvalDeriv M k hM c (k + j) (coarseGrid M (i + 1)) *
                    v (coarseGrid M (i + 1)) -
                  splineEvalDeriv M k hM c (k + j) (coarseGrid M i) *
                    v (coarseGrid M i)) M
          _ = _ := Finset.sum_range_sub (fun i ↦
              splineEvalDeriv M k hM c (k + j) (coarseGrid M i) * v (coarseGrid M i)) M
      calc ∑ i : Fin M,
          (splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
              v (coarseGrid M (i.val + 1)) -
            splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) *
              v (coarseGrid M i.val))
          = ∑ i : Fin M,
            (splineEvalDeriv M k hM c (k + j) (coarseGrid M (i.val + 1)) *
                v (coarseGrid M (i.val + 1)) -
              splineEvalDeriv M k hM c (k + j) (coarseGrid M i.val) *
                v (coarseGrid M i.val)) := Finset.sum_congr rfl fun i _ ↦ hswap i
        _ = splineEvalDeriv M k hM c (k + j) 1 * v 1 -
              splineEvalDeriv M k hM c (k + j) 0 * v 0 := by
            rw [htele, coarseGrid_zero, coarseGrid_self hM]
        _ = 0 := by
            rw [splineEvalDeriv_zero, splineEvalDeriv_one]
            have hv0 : v 0 = contRep1DL (k - 1 - j) k (by omega) g
                ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := by
              simp [v]
            have hv1 : v 1 = contRep1DL (k - 1 - j) k (by omega) g
                ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := by
              simp [v]
            have hterm1 : splineCellDerivPoly M k c ⟨M - 1, by omega⟩ (k + j) 1 * v 1 = 0 := by
              by_cases hj1 : j < k - 1
              · rw [hRBC ⟨j, hj1⟩, zero_mul]
              · have h0 : k - 1 - j = 0 := by omega
                have hg1' : endpointVal1 k hk g = 0 := hg.2
                rw [hv1]; simp only [h0]; rw [← endpointVal1_def, hg1', mul_zero]
            have hterm0 : splineCellDerivPoly M k c ⟨0, hM⟩ (k + j) 0 * v 0 = 0 := by
              by_cases hj1 : j < k - 1
              · rw [show splineCellDerivPoly M k c ⟨0, hM⟩ (k + j) 0 =
                    splineCellDerivPoly M k c ⟨0, hM⟩ (k + j)
                      (coarseGrid M (⟨0, hM⟩ : Fin M).val) by simp,
                  splineCellDerivPoly_left]
                split_ifs with hlt
                · rw [hLBC ⟨j, hj1⟩, zero_mul]
                · omega
              · have h0 : k - 1 - j = 0 := by omega
                have hg0' : endpointVal0 k hk g = 0 := hg.1
                rw [hv0]; simp only [h0]; rw [← endpointVal0_def, hg0', mul_zero]
            rw [hterm1, hterm0, sub_zero]
    calc ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
          splineCellDerivPoly M k c i (k + j) x * weakDerivLpL (k - j) k (by omega) g x
        = ∑ i : Fin M,
          ((splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
              v (coarseGrid M (i.val + 1)) -
            splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) *
              v (coarseGrid M i.val)) -
            ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
              splineCellDerivPoly M k c i (k + j + 1) x *
                weakDerivLpL (k - 1 - j) k (by omega) g x) :=
          Finset.sum_congr rfl fun i _ ↦ hcell_ibp i
      _ = (∑ i : Fin M,
            (splineCellDerivPoly M k c i (k + j) (coarseGrid M (i.val + 1)) *
                v (coarseGrid M (i.val + 1)) -
              splineCellDerivPoly M k c i (k + j) (coarseGrid M i.val) *
                v (coarseGrid M i.val))) -
          ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
            splineCellDerivPoly M k c i (k + j + 1) x *
              weakDerivLpL (k - 1 - j) k (by omega) g x := by rw [Finset.sum_sub_distrib]
      _ = -(∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
            splineCellDerivPoly M k c i (k + j + 1) x *
              weakDerivLpL (k - 1 - j) k (by omega) g x) := by rw [hbdry, zero_sub]
  have hiter : ∀ (m : ℕ) (hm : m ≤ k),
      (∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
        splineCellDerivPoly M k c i k x * weakDerivLpL k k le_rfl g x) =
      (-1 : ℝ) ^ m * ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
        splineCellDerivPoly M k c i (k + m) x * weakDerivLpL (k - m) k (by omega) g x := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [ih (Nat.le_of_succ_le hm), hstep m hm, pow_succ]
      rw [hcast_wd (k - 1 - m) (k - (m + 1)) (by omega) (by omega) (by omega)]
      simp only [mul_neg, neg_mul, mul_one, Nat.add_assoc]
  have hfinal := hiter k le_rfl
  rw [show k + k = 2 * k by omega] at hfinal
  have hcast0 : weakDerivLpL (k - k) k (by omega) g = TauCeti.Wkp.value k g := by
    rw [hcast_wd (k - k) 0 (by omega) (Nat.zero_le k) (Nat.sub_self k), weakDerivLpL_zero]
  have hlhs_eq : ∫ x in (0 : ℝ)..1,
      weakDerivLpL k k le_rfl g x * weakDerivLpL k k le_rfl (splineToWkp M k hM c hknot) x =
      ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
        splineCellDerivPoly M k c i k x * weakDerivLpL k k le_rfl g x := by
    have hae_prod : (fun x ↦ weakDerivLpL k k le_rfl g x *
        weakDerivLpL k k le_rfl (splineToWkp M k hM c hknot) x) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] fun x ↦
        splineEvalDeriv M k hM c k x * weakDerivLpL k k le_rfl g x := by
      filter_upwards [weakDerivLpL_splineToWkp_ae hM c hknot k le_rfl] with x hx
      rw [hx, mul_comm]
    have hint_prod : IntegrableOn (fun x ↦ splineEvalDeriv M k hM c k x *
        weakDerivLpL k k le_rfl g x) (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_mul_of_lp2 ((memLp_splineEvalDeriv M k hM c k).toLp _)
        (weakDerivLpL k k le_rfl g)).congr
        (((memLp_splineEvalDeriv M k hM c k).coeFn_toLp).mono fun x hx ↦ by simp [hx])
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_congr_ae hae_prod, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_Ioo_eq_sum_intervalIntegral hM hint_prod]
    refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (coarseGrid M (i.val + 1))] with x hxb hxI
    rw [Set.uIoc_of_le (coarseGrid_lt_succ hM i.val).le] at hxI
    rw [splineEvalDeriv_eq_on_Ico hM c k i ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hxb⟩]
  have hrhs_eq : ∑ i : Fin M, ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
      splineCellDerivPoly M k c i (2 * k) x * weakDerivLpL (k - k) k (by omega) g x =
      ((-1 : ℝ) ^ k / α) * (1 / (M : ℝ)) *
        ∑ i : Fin M, (yTilde i - cellAvgWkp M k i (splineToWkp M k hM c hknot)) *
          cellAvgWkp M k i g := by
    have hterm : ∀ i : Fin M,
        ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
          splineCellDerivPoly M k c i (2 * k) x * weakDerivLpL (k - k) k (by omega) g x =
        ((-1 : ℝ) ^ k / α) * (1 / (M : ℝ)) *
          ((yTilde i - cellAvgWkp M k i (splineToWkp M k hM c hknot)) * cellAvgWkp M k i g) := by
      intro i
      simp_rw [splineCellDerivPoly_two_mul, hcast0, intervalIntegral.integral_const_mul, hcell i,
        cellAvgWkp_splineToWkp]
      have havg : ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), TauCeti.Wkp.value k g x =
          coarseMesh M * cellAvgWkp M k i g := by
        rw [cellAvgWkp_def, cellAvgLp_def]
        have hh := coarseMesh_pos hM
        field_simp [hh.ne']
      rw [havg, coarseMesh_def]; ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hlhs_eq, hfinal, hrhs_eq]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow]
  calc α * ((-1 : ℝ) ^ k * (((-1 : ℝ) ^ k / α) * (1 / ↑M) *
        ∑ i : Fin M, (yTilde i - cellAvgWkp M k i (splineToWkp M k hM c hknot)) *
          cellAvgWkp M k i g))
      = (α * (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) / α)) * (1 / ↑M) *
        ∑ i : Fin M, (yTilde i - cellAvgWkp M k i (splineToWkp M k hM c hknot)) *
          cellAvgWkp M k i g := by ring
    _ = (1 / (M : ℝ)) * ∑ i : Fin M,
        (yTilde i - cellAvgWkp M k i (splineToWkp M k hM c hknot)) * cellAvgWkp M k i g := by
      rw [hsign]; field_simp [hα]

private lemma solveSplineSystem_knot {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M) {α : ℝ}
    (hα : 0 < α) (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    ∀ (i : Fin (M - 1)) (j : Fin (2 * k)),
      splineCellDerivPoly M k (solveSplineSystem M k hM hk hMk α hα y₀ y₁ yTilde)
          ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k (solveSplineSystem M k hM hk hMk α hα y₀ y₁ yTilde)
          ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1)) := by
  have hc := splineSystemMap_solveSplineSystem hM hk hMk hα y₀ y₁ yTilde
  exact fun i j ↦ sub_eq_zero.mp (congrFun (congrFun (congrArg Prod.fst hc) i) j)

/-- Canonical minimizer `f_* ∈ H^k(0, 1)` of `tikhonovFunctional M k α yTilde` on
`admissibleSet k hk y₀ y₁`, constructed via the uniquely solvable spline linear system
`solveSplineSystem`. -/
def tikhonovMinimizer {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M) {α : ℝ} (hα : 0 < α)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) : TauCeti.Wkp volume unitIntervalOpen 2 k :=
  splineToWkp M k hM (solveSplineSystem M k hM hk hMk α hα y₀ y₁ yTilde)
    (solveSplineSystem_knot hM hk hMk hα y₀ y₁ yTilde)

theorem tikhonovMinimizer_mem_admissibleSet {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M)
    {α : ℝ} (hα : 0 < α) (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde ∈ admissibleSet k hk y₀ y₁ := by
  let c := solveSplineSystem M k hM hk hMk α hα y₀ y₁ yTilde
  have hc := splineSystemMap_solveSplineSystem hM hk hMk hα y₀ y₁ yTilde
  have hD0 : c ⟨0, hM⟩ ⟨0, by omega⟩ = y₀ := congrArg (fun x ↦ x.2.2.2.2.1) hc
  have hD1 : splineCellPoly M k c ⟨M - 1, by omega⟩ 1 = y₁ := congrArg (fun x ↦ x.2.2.2.2.2) hc
  change endpointVal0 k hk (splineToWkp M k hM c
      (solveSplineSystem_knot hM hk hMk hα y₀ y₁ yTilde)) = y₀ ∧
    endpointVal1 k hk (splineToWkp M k hM c
      (solveSplineSystem_knot hM hk hMk hα y₀ y₁ yTilde)) = y₁
  rw [endpointVal0_def, endpointVal1_def, contRep1DL_splineToWkp, contRep1DL_splineToWkp]
  refine ⟨?_, ?_⟩
  · rw [splineEvalDeriv_zero]
    have hcg0 : coarseGrid M (⟨0, hM⟩ : Fin M).val = 0 := by simp
    rw [← hcg0, splineCellDerivPoly_left]
    split_ifs with hlt
    · exact hD0
    · omega
  · rw [splineEvalDeriv_one, splineCellDerivPoly_zero]
    exact hD1

/-- Quadratic excess identity: for any `f ∈ admissibleSet k hk y₀ y₁` and
`f_* = tikhonovMinimizer ...`,
`Φ(f) - Φ(f_*) = (1 / M) ∑ i, M_i(f - f_*) ^ 2 + α ‖(f - f_*)^{(k)}‖ ^ 2`. -/
theorem tikhonovFunctional_sub_minimizer {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M)
    {α : ℝ} (hα : 0 < α) (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ)
    {f : TauCeti.Wkp volume unitIntervalOpen 2 k} (hf : f ∈ admissibleSet k hk y₀ y₁) :
    tikhonovFunctional M k α yTilde f -
        tikhonovFunctional M k α yTilde (tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde) =
      (1 / (M : ℝ)) *
          ∑ i : Fin M,
            (cellAvgWkp M k i (f - tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde)) ^ 2 +
        α * ‖weakDerivLpL k k le_rfl (f - tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde)‖ ^ 2 := by
  let fStar := tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde
  let g := f - fStar
  have hfStar_mem := tikhonovMinimizer_mem_admissibleSet hM hk hMk hα y₀ y₁ yTilde
  have hg_mem : g ∈ admissibleSet k hk 0 0 := by
    refine ⟨?_, ?_⟩
    · rw [endpointVal0_sub]; linarith [hf.1, hfStar_mem.1]
    · rw [endpointVal1_sub]; linarith [hf.2, hfStar_mem.2]
  have hel := spline_euler_lagrange hM hk hα.ne' y₀ y₁ yTilde
    (solveSplineSystem M k hM hk hMk α hα y₀ y₁ yTilde)
    (splineSystemMap_solveSplineSystem hM hk hMk hα y₀ y₁ yTilde)
    (solveSplineSystem_knot hM hk hMk hα y₀ y₁ yTilde) g hg_mem
  have hf_eq : f = g + fStar := (sub_add_cancel f fStar).symm
  have hpen : ‖weakDerivLpL k k le_rfl f‖ ^ 2 - ‖weakDerivLpL k k le_rfl fStar‖ ^ 2 =
      ‖weakDerivLpL k k le_rfl g‖ ^ 2 +
        2 * ∫ x in (0 : ℝ)..1,
          weakDerivLpL k k le_rfl g x * weakDerivLpL k k le_rfl fStar x := by
    have hadd : weakDerivLpL k k le_rfl f =
        weakDerivLpL k k le_rfl g + weakDerivLpL k k le_rfl fStar := by
      rw [hf_eq, map_add]
    rw [hadd, norm_add_sq_l2]
    ring
  have hdata : ∀ i : Fin M,
      (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k f)) ^ 2 -
        (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k fStar)) ^ 2 =
      (cellAvgWkp M k i g) ^ 2 - 2 * (yTilde i - cellAvgWkp M k i fStar) * cellAvgWkp M k i g := by
    intro i
    have hsum_avg : cellAvgLp M i (TauCeti.Wkp.value k f) =
        cellAvgWkp M k i fStar + cellAvgWkp M k i g := by
      rw [← cellAvgWkp_def, hf_eq, cellAvgWkp_add]; ring
    rw [hsum_avg, ← cellAvgWkp_def]
    ring
  rw [tikhonovFunctional_def, tikhonovFunctional_def]
  have hdiff_sum : (1 / (M : ℝ)) *
      (∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k f)) ^ 2 -
        ∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k fStar)) ^ 2) =
      (1 / (M : ℝ)) * ∑ i : Fin M, (cellAvgWkp M k i g) ^ 2 -
        2 * ((1 / (M : ℝ)) * ∑ i : Fin M,
          (yTilde i - cellAvgWkp M k i fStar) * cellAvgWkp M k i g) := by
    rw [← Finset.sum_sub_distrib]
    have hsum_d : (∑ i : Fin M,
        ((yTilde i - cellAvgLp M i (TauCeti.Wkp.value k f)) ^ 2 -
          (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k fStar)) ^ 2)) =
        (∑ i : Fin M, (cellAvgWkp M k i g) ^ 2) -
          ∑ i : Fin M, 2 * (yTilde i - cellAvgWkp M k i fStar) * cellAvgWkp M k i g := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hdata i
    rw [hsum_d]
    have hmul2 : ∑ i : Fin M, 2 * (yTilde i - cellAvgWkp M k i fStar) * cellAvgWkp M k i g =
        2 * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i fStar) * cellAvgWkp M k i g := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul2]; ring
  change (1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k f)) ^ 2 +
      α * ‖weakDerivLpL k k le_rfl f‖ ^ 2 -
      ((1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k fStar)) ^ 2 +
        α * ‖weakDerivLpL k k le_rfl fStar‖ ^ 2) =
    (1 / (M : ℝ)) * ∑ i : Fin M, (cellAvgWkp M k i g) ^ 2 + α * ‖weakDerivLpL k k le_rfl g‖ ^ 2
  have hdiff_fun : (1 / (M : ℝ)) *
        ∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k f)) ^ 2 -
      (1 / (M : ℝ)) *
        ∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k fStar)) ^ 2 =
      (1 / (M : ℝ)) *
        (∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k f)) ^ 2 -
          ∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k fStar)) ^ 2) := by ring
  have hel' : α * ∫ x in (0 : ℝ)..1,
      weakDerivLpL k k le_rfl g x * weakDerivLpL k k le_rfl fStar x =
      (1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i fStar) * cellAvgWkp M k i g := hel
  have hpen_alpha : α * ‖weakDerivLpL k k le_rfl f‖ ^ 2 -
      α * ‖weakDerivLpL k k le_rfl fStar‖ ^ 2 =
      α * ‖weakDerivLpL k k le_rfl g‖ ^ 2 +
        2 * (α * ∫ x in (0 : ℝ)..1,
          weakDerivLpL k k le_rfl g x * weakDerivLpL k k le_rfl fStar x) := by
    calc α * ‖weakDerivLpL k k le_rfl f‖ ^ 2 - α * ‖weakDerivLpL k k le_rfl fStar‖ ^ 2
        = α * (‖weakDerivLpL k k le_rfl f‖ ^ 2 - ‖weakDerivLpL k k le_rfl fStar‖ ^ 2) := by ring
      _ = α * (‖weakDerivLpL k k le_rfl g‖ ^ 2 + 2 * ∫ x in (0 : ℝ)..1,
            weakDerivLpL k k le_rfl g x * weakDerivLpL k k le_rfl fStar x) := by rw [hpen]
      _ = _ := by ring
  linarith [hdiff_fun, hdiff_sum, hpen_alpha, hel']

/-- Minimality of `tikhonovMinimizer` on `admissibleSet k hk y₀ y₁`. -/
theorem tikhonovMinimizer_le {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M) {α : ℝ}
    (hα : 0 < α) (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ)
    {f : TauCeti.Wkp volume unitIntervalOpen 2 k} (hf : f ∈ admissibleSet k hk y₀ y₁) :
    tikhonovFunctional M k α yTilde (tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde) ≤
      tikhonovFunctional M k α yTilde f := by
  have hex := tikhonovFunctional_sub_minimizer hM hk hMk hα y₀ y₁ yTilde hf
  let d := f - tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde
  have hnn : 0 ≤ (1 / (M : ℝ)) * ∑ i : Fin M, (cellAvgWkp M k i d) ^ 2 +
      α * ‖weakDerivLpL k k le_rfl d‖ ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg hα.le (sq_nonneg _))
  linarith

/-- Uniqueness of the minimizer of `tikhonovFunctional M k α yTilde` on
`admissibleSet k hk y₀ y₁`. -/
theorem tikhonovMinimizer_unique {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M) {α : ℝ}
    (hα : 0 < α) (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ)
    {f : TauCeti.Wkp volume unitIntervalOpen 2 k} (hf : f ∈ admissibleSet k hk y₀ y₁)
    (hmin : ∀ g ∈ admissibleSet k hk y₀ y₁,
      tikhonovFunctional M k α yTilde f ≤ tikhonovFunctional M k α yTilde g) :
    f = tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde := by
  let fStar := tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde
  have hle1 := tikhonovMinimizer_le hM hk hMk hα y₀ y₁ yTilde hf
  have hle2 := hmin fStar (tikhonovMinimizer_mem_admissibleSet hM hk hMk hα y₀ y₁ yTilde)
  have hex := tikhonovFunctional_sub_minimizer hM hk hMk hα y₀ y₁ yTilde hf
  have hsum_nn : 0 ≤ (1 / (M : ℝ)) * ∑ i : Fin M, (cellAvgWkp M k i (f - fStar)) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpen_nn : 0 ≤ α * ‖weakDerivLpL k k le_rfl (f - fStar)‖ ^ 2 :=
    mul_nonneg hα.le (sq_nonneg _)
  have hpen0 : α * ‖weakDerivLpL k k le_rfl (f - fStar)‖ ^ 2 = 0 := by linarith
  have hsum0 : (1 / (M : ℝ)) * ∑ i : Fin M, (cellAvgWkp M k i (f - fStar)) ^ 2 = 0 := by linarith
  have hder0 : weakDerivLpL k k le_rfl (f - fStar) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hpen0).resolve_left hα.ne'))
  have havg0 : ∀ i : Fin M, cellAvgWkp M k i (f - fStar) = 0 := fun i ↦ by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hs : ∑ j : Fin M, (cellAvgWkp M k j (f - fStar)) ^ 2 = 0 :=
      (mul_eq_zero.mp hsum0).resolve_left (by positivity)
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hs i (Finset.mem_univ i))
  exact sub_eq_zero.mp
    (wkp_eq_zero_of_weakDeriv_eq_zero_of_cellAvg_eq_zero hk hMk (f - fStar) hder0 havg0)

/-- For `1 ≤ k < M` and `α > 0`, there exists a unique minimizer `f_* ∈ H^k(0, 1)` of
`tikhonovFunctional M k α yTilde` on the boundary-constrained admissible space
`admissibleSet k hk y₀ y₁`. -/
theorem existsUnique_tikhonovMinimizer {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M) {α : ℝ}
    (hα : 0 < α) (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    ∃! fStar : TauCeti.Wkp volume unitIntervalOpen 2 k,
      fStar ∈ admissibleSet k hk y₀ y₁ ∧
        ∀ f ∈ admissibleSet k hk y₀ y₁,
          tikhonovFunctional M k α yTilde fStar ≤ tikhonovFunctional M k α yTilde f :=
  ⟨tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde,
    ⟨tikhonovMinimizer_mem_admissibleSet hM hk hMk hα y₀ y₁ yTilde,
      fun _ hf ↦ tikhonovMinimizer_le hM hk hMk hα y₀ y₁ yTilde hf⟩,
    fun _ ⟨hf, hmin⟩ ↦ tikhonovMinimizer_unique hM hk hMk hα y₀ y₁ yTilde hf hmin⟩

/-- Every minimizer is represented almost everywhere on `(0, 1)` and pointwise on `[0, 1]` by the
unique `C^{2k-1}` piecewise polynomial of degree `≤ 2k` solving the `(2k + 1) M` linear spline
equations. -/
theorem tikhonovMinimizer_eq_spline {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M) {α : ℝ}
    (hα : 0 < α) (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    let c := solveSplineSystem M k hM hk hMk α hα y₀ y₁ yTilde
    ((TauCeti.Wkp.value k (tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] splineEval M k hM c) ∧
      ∀ (j : ℕ) (hjk : j < k) (t : Set.Icc (0 : ℝ) 1),
        contRep1DL j k hjk (tikhonovMinimizer hM hk hMk hα y₀ y₁ yTilde) t =
          splineEvalDeriv M k hM c j t.val := by
  intro c
  exact ⟨value_splineToWkp_ae hM c (solveSplineSystem_knot hM hk hMk hα y₀ y₁ yTilde),
    fun j hjk t ↦ contRep1DL_splineToWkp hM c
      (solveSplineSystem_knot hM hk hMk hα y₀ y₁ yTilde) j hjk t⟩

end Papers.arxiv_2102_09128

end
