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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2101_12453.Defs
public import Papers.arxiv_2101_12453.Embeddings

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2101_12453.Preliminaries

/-!
# Łojasiewicz Rates and Step-Halving Error Estimates (Section 5)

Core Łojasiewicz convergence lemmas, positive-definite injectivity of `criticalMap`, and the
counterexample and repair for Corollary 5.4 (Section 5)
of Wenyuan Wu and Changbo Chen, *"A Companion Curve Tracing Method for
Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`).

## Main declarations

- `lojasiewicz_rate_of_penaltyMu_le`, `fderiv_criticalMap_apply`,
  `injOn_criticalMap_of_symmTracingMatrix_posDef`.
- `corL780Sys`, `corL780OpenSet`, `isOpen_corL780OpenSet`, `nonempty_corL780OpenSet`,
  `corL780_max_totalDegree`, `corL780_variety_eq`, `corL780_counterexample_degree`,
  `corL780_repaired_lojasiewicz`.
-/

public section

noncomputable section

open MvPolynomial Set Filter
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2101_12453

variable {n k : ℕ}

section LojasiewiczCore

/-- Łojasiewicz convergence rate from `penaltyMu f a β p' ≤ penaltyMu f a β p` when
`c * ‖p' - p‖ ^ (2 * α) ≤ ∑ i, evalPoly (f i) p' ^ 2` (`c > 0`, `1 ≤ α`, `β > 0`). -/
theorem lojasiewicz_rate_of_penaltyMu_le (f : Fin k → MvPolynomial (Fin n) ℝ)
    {a p p' : EuclideanSpace ℝ (Fin n)} (hp : p ∈ realVariety f) {β c α : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hα : 1 ≤ α)
    (hloj : c * ‖p' - p‖ ^ (2 * α) ≤ ∑ i : Fin k, evalPoly (f i) p' ^ 2)
    (hmu : penaltyMu f a β p' ≤ penaltyMu f a β p) :
    ‖p' - p‖ ≤ (2 * ‖p - a‖ / c) ^ ((1 : ℝ) / (2 * α - 1)) *
      β ^ (-(1 : ℝ) / (2 * α - 1)) :=
  (thmEst2_repaired_lojasiewicz f a p p' hp hc hα hβ hloj hmu).2

/-- Exact Fréchet derivative of `criticalMap f β` in terms of `symmTracingMatrix f β x`. -/
theorem fderiv_criticalMap_apply (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (criticalMap f β) x v =
      WithLp.toLp 2 ((symmTracingMatrix f β x).mulVec v.ofLp) := by
  have hjac : jacTransposeMul f = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
      fun y j ↦ evalPoly (jacTransposeMulPoly f j) y := by
    ext y j
    exact jacTransposeMul_eq_eval_poly f y j
  let Lpi : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ fderiv ℝ (evalPoly (jacTransposeMulPoly f j)) x
  have hpi : HasFDerivAt
      (fun (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) ↦ evalPoly (jacTransposeMulPoly f j) y)
      Lpi x :=
    hasFDerivAt_pi.mpr fun j ↦ (differentiable_evalPoly (jacTransposeMulPoly f j) x).hasFDerivAt
  have hjacF : HasFDerivAt (jacTransposeMul f)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp Lpi) x := by
    rw [hjac]
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  have hcrit : HasFDerivAt (criticalMap f β)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        β • ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp Lpi)) x := by
    have hmap : criticalMap f β = id + β • jacTransposeMul f := by
      ext y j
      rw [Pi.add_apply, Pi.smul_apply, id_eq, criticalMap_def]
    rw [hmap]
    exact (hasFDerivAt_id x).add (hjacF.const_smul β)
  rw [hcrit.fderiv]
  ext j
  have hL : ((EuclideanSpace.equiv (Fin n) ℝ).symm (Lpi v)).ofLp j =
      ∑ l : Fin n, evalPoly (MvPolynomial.pderiv l (jacTransposeMulPoly f j)) x *
        v.ofLp l := by
    change fderiv ℝ (evalPoly (jacTransposeMulPoly f j)) x v = _
    exact fderiv_evalPoly_apply _ _ _
  change v.ofLp j + β * ((EuclideanSpace.equiv (Fin n) ℝ).symm (Lpi v)).ofLp j =
    ((symmTracingMatrix f β x).mulVec v.ofLp) j
  rw [hL, symmTracingMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  simp [TauCeti.jacobiMatrixAt_apply, evalPoly_def, add_comm]

/-- Positive definiteness of `symmTracingMatrix f β` on a convex set `U` implies injectivity of
`criticalMap f β` on `U`. -/
theorem injOn_criticalMap_of_symmTracingMatrix_posDef (f : Fin k → MvPolynomial (Fin n) ℝ)
    (β : ℝ) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    (hpos : ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < ⟪v, WithLp.toLp 2 ((symmTracingMatrix f β x).mulVec v.ofLp)⟫_ℝ) :
    Set.InjOn (criticalMap f β) U := by
  intro x hx y hy hxy
  by_contra hne
  have hv : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  let φ : ℝ → ℝ := fun t ↦ ⟪criticalMap f β (γ t), y - x⟫_ℝ
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      ⟪WithLp.toLp 2 ((symmTracingMatrix f β (γ t)).mulVec (y - x).ofLp), y - x⟫_ℝ t := by
    intro t
    have hγ : HasDerivAt γ (y - x) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • (y - x)) (y - x) t := by
        simpa using (hasDerivAt_id t).smul_const (y - x)
      exact (hasDerivAt_const_add_iff x).mpr h1
    have hcrit : HasFDerivAt (criticalMap f β) (fderiv ℝ (criticalMap f β) (γ t)) (γ t) :=
      ((contDiff_criticalMap f β 1).differentiable one_ne_zero (γ t)).hasFDerivAt
    have hcomp := hcrit.comp_hasDerivAt t hγ
    rw [fderiv_criticalMap_apply] at hcomp
    have hinner := HasDerivAt.inner ℝ hcomp (hasDerivAt_const t (y - x))
    simpa [inner_zero_right, zero_add] using hinner
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  have hpos_on : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv φ t := by
    intro t ht
    rw [(hderiv t).deriv, real_inner_comm]
    have hγU : γ t ∈ U :=
      hU.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2.le⟩
    exact hpos (γ t) hγU (y - x) hv
  have hmono : StrictMonoOn φ (Set.Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont (by simpa [interior_Icc] using hpos_on)
  have hlt : φ 0 < φ 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have h0 : γ 0 = x := by simp [γ]
  have h1 : γ 1 = y := by simp [γ]
  simp only [φ, h0, h1, hxy] at hlt
  exact lt_irrefl _ hlt

end LojasiewiczCore

section Discrepancy4CorL780

/-- Degree-2 system `![x₀ - x₁², x₁ - x₂², x₀²]` refuting the `2d - 1` rate in Corollary 5.4. -/
def corL780Sys : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2,
    MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2,
    MvPolynomial.X 0 ^ 2]

/-- Nonempty open parameter box `(1 / 2, 1)³` in `ℝ³` refuting the raw-degree step-halving
exponent (Corollary 5.4) on a positive-measure open set of parameter points `a`. -/
def corL780OpenSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {a | ∀ i : Fin 3, a i ∈ Set.Ioo (1 / 2 : ℝ) 1}

theorem isOpen_corL780OpenSet : IsOpen corL780OpenSet := by
  have heq : corL780OpenSet =
      ⋂ i : Fin 3, (fun a : EuclideanSpace ℝ (Fin 3) ↦ a i) ⁻¹' Set.Ioo (1 / 2 : ℝ) 1 := by
    ext a
    simp [corL780OpenSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

theorem nonempty_corL780OpenSet : corL780OpenSet.Nonempty := by
  refine ⟨WithLp.toLp 2 ![3 / 4, 3 / 4, 3 / 4], fun i ↦ ?_⟩
  fin_cases i <;> simp <;> norm_num

theorem corL780_max_totalDegree :
    (Finset.univ.sup fun i : Fin 3 ↦ (corL780Sys i).totalDegree) = 2 := by
  have hd0 : (corL780Sys 0).totalDegree ≤ 2 := by
    rw [corL780Sys, Matrix.cons_val_zero, sub_eq_add_neg, ← neg_one_smul ℝ]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_smul_le (-1 : ℝ) _).trans (by simp)
  have hd1 : (corL780Sys 1).totalDegree ≤ 2 := by
    rw [corL780Sys, Matrix.cons_val_one, sub_eq_add_neg, ← neg_one_smul ℝ]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_smul_le (-1 : ℝ) _).trans (by simp)
  have hd2 : (corL780Sys 2).totalDegree = 2 := by simp [corL780Sys]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
  · fin_cases i <;> first | exact hd0 | exact hd1 | exact hd2.le
  · simpa [hd2] using Finset.le_sup (f := fun i : Fin 3 ↦ (corL780Sys i).totalDegree)
      (Finset.mem_univ (2 : Fin 3))

theorem corL780_variety_eq : realVariety corL780Sys = {0} := by
  ext x
  rw [mem_realVariety_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have hs0 : corL780Sys 0 = MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2 := rfl
    have hs1 : corL780Sys 1 = MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2 := rfl
    have hs2 : corL780Sys 2 = MvPolynomial.X 0 ^ 2 := rfl
    rw [hs0] at h0; rw [hs1] at h1; rw [hs2] at h2
    simp only [evalPoly_def, map_sub, map_pow, eval_X] at h0 h1 h2
    have hx0 : x.ofLp 0 = 0 := eq_zero_of_pow_eq_zero h2
    have hx1 : x.ofLp 1 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linarith)
    have hx2 : x.ofLp 2 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linarith)
    ext i
    fin_cases i <;> assumption
  · rintro rfl i
    fin_cases i <;> simp [corL780Sys, evalPoly_def]

/-- **Discrepancy 4 counterexample (Corollary 5.4).** The system `corL780Sys` has maximum
polynomial degree `2` (`2d - 1 = 3`, `τ = 2 ^ (-1 / 3)`). For EVERY `a` in the nonempty open set
`corL780OpenSet`, `a ∉ realVariety corL780Sys` and `0 ∈ realVariety corL780Sys` uniquely
minimizes `distSq a` on `realVariety corL780Sys`, yet for all `β ≥ 10 ^ 15`, every solution `p'`
of `criticalMap corL780Sys β p' = a` satisfies `(1 / 10 : ℝ) * β ^ (-1 / 15) ≤ ‖p' - 0‖`, so
along `t_s = t₀ / 2 ^ s` (`t₀ > 0`) the `O((2 ^ (-1 / 3)) ^ s)` contraction fails. -/
theorem corL780_counterexample_degree :
    IsOpen corL780OpenSet ∧ corL780OpenSet.Nonempty ∧
      (Finset.univ.sup fun i : Fin 3 ↦ (corL780Sys i).totalDegree) = 2 ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ realVariety corL780Sys ∧
      ∀ a ∈ corL780OpenSet,
        a ∉ realVariety corL780Sys ∧ IsMinOn (distSq a) (realVariety corL780Sys) 0 ∧
        (∀ {β : ℝ}, (10 : ℝ) ^ 15 ≤ β → ∀ {p' : EuclideanSpace ℝ (Fin 3)},
          criticalMap corL780Sys β p' = a → (1 / 10 : ℝ) * β ^ (-(1 : ℝ) / 15) ≤ ‖p' - 0‖) ∧
        ∀ t₀ > (0 : ℝ), ∀ C ≥ (0 : ℝ), ∃ S : ℕ, ∀ s ≥ S,
          (∃ p' : EuclideanSpace ℝ (Fin 3),
            criticalMap corL780Sys ((t₀ / (2 : ℝ) ^ s)⁻¹) p' = a) ∧
          ∀ p' : EuclideanSpace ℝ (Fin 3),
            criticalMap corL780Sys ((t₀ / (2 : ℝ) ^ s)⁻¹) p' = a →
            C * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ s < ‖p' - 0‖ := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ realVariety corL780Sys := by
    rw [corL780_variety_eq, Set.mem_singleton_iff]
  have hbound : ∀ a ∈ corL780OpenSet, ∀ {β : ℝ}, (10 : ℝ) ^ 15 ≤ β →
      ∀ {p' : EuclideanSpace ℝ (Fin 3)},
      criticalMap corL780Sys β p' = a → (1 / 10 : ℝ) * β ^ (-(1 : ℝ) / 15) ≤ ‖p' - 0‖ := by
    intro a ha β hβ p' hcrit
    have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2
    simp only [Set.mem_Ioo] at ha0 ha1 ha2
    have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
    have hloc := (criticalMap_eq_iff corL780Sys β a p').mp hcrit
    rw [TauCeti.mem_affineZeroLocus] at hloc
    have heq0 := hloc 0; have heq1 := hloc 1; have heq2 := hloc 2
    have hs0 : corL780Sys 0 = MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2 := rfl
    have hs1 : corL780Sys 1 = MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2 := rfl
    have hs2 : corL780Sys 2 = MvPolynomial.X 0 ^ 2 := rfl
    rw [criticalSys_def, jacTransposeMulPoly_def, Fin.sum_univ_three, hs0, hs1, hs2]
      at heq0 heq1 heq2
    set x0 : ℝ := p'.ofLp 0; set x1 : ℝ := p'.ofLp 1; set x2 : ℝ := p'.ofLp 2
    have heq0 : x0 - a.ofLp 0 + β * (x0 - x1 ^ 2 + 2 * x0 * x0 ^ 2) = 0 := by
      rw [← heq0]; simp [MvPolynomial.pderiv_X, x0, x1]
    have heq1 : x1 - a.ofLp 1 + β * (-2 * x1 * (x0 - x1 ^ 2) + (x1 - x2 ^ 2)) = 0 := by
      rw [← heq1]; simp [MvPolynomial.pderiv_X, x0, x1, x2]
    have heq2 : x2 - a.ofLp 2 + β * (-2 * x2 * (x1 - x2 ^ 2)) = 0 := by
      rw [← heq2]; simp [MvPolynomial.pderiv_X, x1, x2]
    set r : ℝ := β ^ (-(1 : ℝ) / 15)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hβ_pos _
    have hr15 : β * r ^ 15 = 1 := by
      rw [← Real.rpow_natCast r 15, ← Real.rpow_mul hβ_pos.le,
        show (-(1 : ℝ) / 15) * (15 : ℕ) = -1 by norm_num,
        Real.rpow_neg_one, mul_inv_cancel₀ hβ_pos.ne']
    have hr_le_tenth : r ≤ 1 / 10 := by
      have hr15_le : r ^ 15 ≤ (1 / 10 : ℝ) ^ 15 := by
        have hinv : β⁻¹ ≤ (1 / 10 : ℝ) ^ 15 := by
          rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) hβ
        exact (eq_inv_of_mul_eq_one_right hr15).symm ▸ hinv
      exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hr15_le
    by_contra hlt; push Not at hlt; rw [sub_zero] at hlt
    have hx0_lt : |x0| < r / 10 := by
      have h0 := (PiLp.norm_apply_le p' 0).trans_lt hlt; rw [Real.norm_eq_abs] at h0
      dsimp [x0]; linarith only [h0]
    have hx1_lt : |x1| < r / 10 := by
      have h1 := (PiLp.norm_apply_le p' 1).trans_lt hlt; rw [Real.norm_eq_abs] at h1
      dsimp [x1]; linarith only [h1]
    have hx2_lt : |x2| < r / 10 := by
      have h2 := (PiLp.norm_apply_le p' 2).trans_lt hlt; rw [Real.norm_eq_abs] at h2
      dsimp [x2]; linarith only [h2]
    have hx0_100 : |x0| < 1 / 100 := lt_of_lt_of_le hx0_lt (by linarith only [hr_le_tenth])
    have hx2_100 : |x2| < 1 / 100 := lt_of_lt_of_le hx2_lt (by linarith only [hr_le_tenth])
    have hE0 : x0 * (1 + β + 2 * β * x0 ^ 2) = a.ofLp 0 + β * x1 ^ 2 := by linarith only [heq0]
    have hden0 : β ≤ 1 + β + 2 * β * x0 ^ 2 := by
      have hx0_nn : 0 ≤ 2 * β * x0 ^ 2 := by positivity
      linarith only [hx0_nn]
    have hx0_pos : 0 < x0 := by
      have hrhs : 0 < a.ofLp 0 + β * x1 ^ 2 := by
        linarith only [ha0.1, mul_nonneg hβ_pos.le (sq_nonneg x1)]
      exact pos_of_mul_pos_left (hE0 ▸ hrhs) (by linarith only [hβ_pos, hden0])
    have hsub0 : β * (x0 - x1 ^ 2) = a.ofLp 0 - x0 - 2 * β * x0 ^ 3 := by linarith only [heq0]
    have hE1 : x1 * (1 + β - 2 * a.ofLp 0 + 2 * x0 + 4 * β * x0 ^ 3) =
        a.ofLp 1 + β * x2 ^ 2 := by
      have h1 : x1 - a.ofLp 1 - 2 * x1 * (β * (x0 - x1 ^ 2)) + β * x1 - β * x2 ^ 2 = 0 := by
        linarith only [heq1]
      rw [hsub0] at h1; linarith only [h1]
    have hden1 : β / 2 ≤ 1 + β - 2 * a.ofLp 0 + 2 * x0 + 4 * β * x0 ^ 3 := by
      have h4 : 0 ≤ 4 * β * x0 ^ 3 := by positivity
      linarith only [h4, hx0_pos, ha0.2, hβ]
    have hx1_pos : 0 < x1 := by
      have hrhs : 0 < a.ofLp 1 + β * x2 ^ 2 := by
        linarith only [ha1.1, mul_nonneg hβ_pos.le (sq_nonneg x2)]
      exact pos_of_mul_pos_left (hE1 ▸ hrhs) (by linarith only [hβ_pos, hden1])
    have hr_13 : 1 / β ≤ (1 / 10 : ℝ) ^ 13 * r ^ 2 := by
      have h1 : r ^ 15 = r ^ 13 * r ^ 2 := by ring
      have h2 : r ^ 13 ≤ (1 / 10 : ℝ) ^ 13 := pow_le_pow_left₀ hr_pos.le hr_le_tenth 13
      have h3 : 1 / β = r ^ 15 := (eq_div_of_mul_eq hβ_pos.ne' (by linarith only [hr15])).symm
      rw [h3, h1]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg r)
    have hr_11 : 1 / β ≤ (1 / 10 : ℝ) ^ 11 * r ^ 4 := by
      have h1 : r ^ 15 = r ^ 11 * r ^ 4 := by ring
      have h2 : r ^ 11 ≤ (1 / 10 : ℝ) ^ 11 := pow_le_pow_left₀ hr_pos.le hr_le_tenth 11
      have h3 : 1 / β = r ^ 15 := (eq_div_of_mul_eq hβ_pos.ne' (by linarith only [hr15])).symm
      rw [h3, h1]; exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hr_pos.le 4)
    have hx1_bd : x1 ≤ r ^ 2 / 40 := by
      have hx2_sq : x2 ^ 2 ≤ (r / 10) ^ 2 :=
        sq_abs x2 ▸ pow_le_pow_left₀ (abs_nonneg x2) hx2_lt.le 2
      have hmul1 : (β / 2) * x1 ≤ a.ofLp 1 + β * x2 ^ 2 := by
        rw [← hE1, mul_comm x1]; exact mul_le_mul_of_nonneg_right hden1 hx1_pos.le
      have hdiv : x1 ≤ 2 / β + 2 * (r / 10) ^ 2 := by
        rw [← mul_le_mul_iff_right₀ (show 0 < β / 2 by positivity)]
        have hrhs : (β / 2) * (2 / β + 2 * (r / 10) ^ 2) = 1 + β * (r / 10) ^ 2 := by
          field_simp [hβ_pos.ne']
        have hle : (β / 2) * x1 ≤ 1 + β * (r / 10) ^ 2 :=
          hmul1.trans (add_le_add ha1.2.le (mul_le_mul_of_nonneg_left hx2_sq hβ_pos.le))
        linarith only [hrhs, hle]
      have h2b : 2 / β = 2 * (1 / β) := by ring
      have hr2 : (r / 10) ^ 2 = r ^ 2 / 100 := by ring
      linarith only [hr_13, hdiv, h2b, hr2, sq_nonneg r]
    have hx0_bd : x0 ≤ r ^ 4 / 1000 := by
      have hx1_sq : x1 ^ 2 ≤ (r ^ 2 / 40) ^ 2 := pow_le_pow_left₀ hx1_pos.le hx1_bd 2
      have hmul0 : β * x0 ≤ a.ofLp 0 + β * x1 ^ 2 := by
        rw [← hE0, mul_comm x0]; exact mul_le_mul_of_nonneg_right hden0 hx0_pos.le
      have hdiv : x0 ≤ 1 / β + (r ^ 2 / 40) ^ 2 := by
        rw [← mul_le_mul_iff_right₀ hβ_pos]
        have hrhs : β * (1 / β + (r ^ 2 / 40) ^ 2) = 1 + β * (r ^ 2 / 40) ^ 2 := by
          field_simp [hβ_pos.ne']
        have hle : β * x0 ≤ 1 + β * (r ^ 2 / 40) ^ 2 :=
          hmul0.trans (add_le_add ha0.2.le (mul_le_mul_of_nonneg_left hx1_sq hβ_pos.le))
        linarith only [hrhs, hle]
      have hr4 : (r ^ 2 / 40) ^ 2 = r ^ 4 / 1600 := by ring
      linarith only [hr_11, hdiv, hr4, pow_nonneg hr_pos.le 4]
    have hsub1 : β * (x2 ^ 2 - x1) = x1 * (1 - 2 * a.ofLp 0 + 2 * x0 + 4 * β * x0 ^ 3) -
        a.ofLp 1 := by linarith only [hE1]
    have hE2 : a.ofLp 2 - x2 =
        2 * x2 * (x1 * (1 - 2 * a.ofLp 0 + 2 * x0 + 4 * β * x0 ^ 3) - a.ofLp 1) := by
      have h2 : x2 - a.ofLp 2 + 2 * x2 * (β * (x2 ^ 2 - x1)) = 0 := by linarith only [heq2]
      rw [hsub1] at h2; linarith only [h2]
    have hE2_abs : |a.ofLp 2 - x2| ≤
        2 * |x2| * (x1 * (|1 - 2 * a.ofLp 0 + 2 * x0| + 4 * β * x0 ^ 3) + a.ofLp 1) := by
      rw [hE2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |x1 * (1 - 2 * a.ofLp 0 + 2 * x0 + 4 * β * x0 ^ 3) - a.ofLp 1|
          ≤ |x1 * (1 - 2 * a.ofLp 0 + 2 * x0 + 4 * β * x0 ^ 3)| + |a.ofLp 1| := abs_sub _ _
        _ = x1 * |1 - 2 * a.ofLp 0 + 2 * x0 + 4 * β * x0 ^ 3| + a.ofLp 1 := by
            rw [abs_mul, abs_of_pos hx1_pos,
              abs_of_pos (show 0 < a.ofLp 1 by linarith only [ha1.1])]
        _ ≤ x1 * (|1 - 2 * a.ofLp 0 + 2 * x0| + |4 * β * x0 ^ 3|) + a.ofLp 1 := by
            exact add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) hx1_pos.le) _
        _ = x1 * (|1 - 2 * a.ofLp 0 + 2 * x0| + 4 * β * x0 ^ 3) + a.ofLp 1 := by
            rw [abs_of_nonneg (show 0 ≤ 4 * β * x0 ^ 3 by positivity)]
    have hcoef_bd : |1 - 2 * a.ofLp 0 + 2 * x0| ≤ 2 := by
      rw [abs_le]
      have hx0_l := (abs_lt.mp hx0_100).1; have hx0_u := (abs_lt.mp hx0_100).2
      constructor <;> linarith only [ha0.1, ha0.2, hx0_l, hx0_u]
    have hx1_r100 : x1 ≤ 1 / 4000 := by
      have hr2 : r ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le_tenth 2
      linarith only [hx1_bd, hr2]
    have hcubic : 2 * |x2| * x1 * (4 * β * x0 ^ 3) ≤ 1 / 100 := by
      have h2x1 : 2 * |x2| * x1 ≤ 2 * (r / 10) * (r ^ 2 / 40) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx2_lt.le (by norm_num)) hx1_bd
          hx1_pos.le (by positivity)
      have h4x0 : 4 * β * x0 ^ 3 ≤ 4 * β * (r ^ 4 / 1000) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0_pos.le hx0_bd 3) (by positivity)
      calc 2 * |x2| * x1 * (4 * β * x0 ^ 3)
          ≤ 2 * (r / 10) * (r ^ 2 / 40) * (4 * β * (r ^ 4 / 1000) ^ 3) :=
            mul_le_mul h2x1 h4x0 (by positivity) (by positivity)
        _ = (β * r ^ 15) / 50000000000 := by ring
        _ ≤ 1 / 100 := by rw [hr15]; norm_num
    have hlin_bd : 2 * |x2| * (x1 * |1 - 2 * a.ofLp 0 + 2 * x0| + a.ofLp 1) ≤ 1 / 25 := by
      have h1 : x1 * |1 - 2 * a.ofLp 0 + 2 * x0| + a.ofLp 1 ≤ (1 / 4000) * 2 + 1 :=
        add_le_add (mul_le_mul hx1_r100 hcoef_bd (abs_nonneg _) (by norm_num)) ha1.2.le
      have h2 : 2 * |x2| ≤ 2 * (1 / 100) := mul_le_mul_of_nonneg_left hx2_100.le (by norm_num)
      have hnn : 0 ≤ x1 * |1 - 2 * a.ofLp 0 + 2 * x0| + a.ofLp 1 :=
        add_nonneg (mul_nonneg hx1_pos.le (abs_nonneg _)) (by linarith only [ha1.1])
      calc 2 * |x2| * (x1 * |1 - 2 * a.ofLp 0 + 2 * x0| + a.ofLp 1)
          ≤ 2 * (1 / 100) * ((1 / 4000) * 2 + 1) := mul_le_mul h2 h1 hnn (by norm_num)
        _ ≤ 1 / 25 := by norm_num
    have hdiff_gt : 49 / 100 < |a.ofLp 2 - x2| := by
      have hx2_u := (abs_lt.mp hx2_100).2
      exact lt_of_lt_of_le (by linarith only [ha2.1, hx2_u]) (le_abs_self _)
    have hexp : 2 * |x2| * (x1 * (|1 - 2 * a.ofLp 0 + 2 * x0| + 4 * β * x0 ^ 3) + a.ofLp 1) =
        2 * |x2| * (x1 * |1 - 2 * a.ofLp 0 + 2 * x0| + a.ofLp 1) +
        2 * |x2| * x1 * (4 * β * x0 ^ 3) := by ring
    linarith only [hE2_abs, hexp, hcubic, hlin_bd, hdiff_gt]
  refine ⟨isOpen_corL780OpenSet, nonempty_corL780OpenSet, corL780_max_totalDegree, h0_mem,
    fun a ha ↦ ⟨?_, ?_, hbound a ha, ?_⟩⟩
  · intro ha_mem
    rw [corL780_variety_eq, Set.mem_singleton_iff] at ha_mem
    have ha0 := (ha 0).1
    rw [ha_mem] at ha0
    norm_num at ha0
  · intro x hx
    rw [corL780_variety_eq, Set.mem_singleton_iff] at hx
    subst hx
    exact le_rfl
  · intro t₀ ht₀ C hC
    have h415 : 1 < (2 : ℝ) ^ ((4 : ℝ) / 15) := Real.one_lt_rpow (by norm_num) (by norm_num)
    obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
        (t₀ * (10 : ℝ) ^ 15))
    obtain ⟨S₂, hS₂⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt h415).eventually_gt_atTop
        ((10 * C) / t₀ ^ ((1 : ℝ) / 15)))
    refine ⟨max S₁ S₂, fun s hs ↦ ?_⟩
    have hβs_ge : (10 : ℝ) ^ 15 ≤ (t₀ / (2 : ℝ) ^ s)⁻¹ := by
      have h2s : t₀ * (10 : ℝ) ^ 15 ≤ (2 : ℝ) ^ s := hS₁ s ((le_max_left _ _).trans hs)
      rw [inv_div, le_div_iff₀ ht₀]
      linarith
    refine ⟨criticalMap_preimage_nonempty corL780Sys a (by positivity), fun p' hcrit ↦ ?_⟩
    have hlo := hbound a ha hβs_ge hcrit
    have hpow_s : (10 * C) / t₀ ^ ((1 : ℝ) / 15) < ((2 : ℝ) ^ ((4 : ℝ) / 15)) ^ s :=
      hS₂ s ((le_max_right _ _).trans hs)
    have hlt_C : C * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ s <
        (1 / 10 : ℝ) * ((t₀ / (2 : ℝ) ^ s)⁻¹) ^ (-(1 : ℝ) / 15) := by
      have hpow_m15 : (2 : ℝ) ^ (-(s : ℝ) * (1 / 15)) = ((2 : ℝ) ^ (-(1 : ℝ) / 15)) ^ s := by
        rw [← Real.rpow_natCast _ s, ← Real.rpow_mul two_pos.le]; congr 1; ring
      have hrew_rhs : ((t₀ / (2 : ℝ) ^ s)⁻¹) ^ (-(1 : ℝ) / 15) =
          t₀ ^ ((1 : ℝ) / 15) * ((2 : ℝ) ^ (-(1 : ℝ) / 15)) ^ s := by
        have hpos : 0 < t₀ / (2 : ℝ) ^ s := by positivity
        calc ((t₀ / (2 : ℝ) ^ s)⁻¹) ^ (-(1 : ℝ) / 15)
            = ((t₀ / (2 : ℝ) ^ s)⁻¹) ^ (-(1 / 15 : ℝ)) := by congr 1; ring
          _ = (t₀ / (2 : ℝ) ^ s) ^ ((1 : ℝ) / 15) := by
              rw [Real.rpow_neg (inv_nonneg.mpr hpos.le), Real.inv_rpow hpos.le, inv_inv]
          _ = t₀ ^ ((1 : ℝ) / 15) * ((2 : ℝ) ^ (-(1 : ℝ) / 15)) ^ s := by
              rw [div_eq_mul_inv, Real.mul_rpow ht₀.le (by positivity),
                ← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_neg two_pos.le,
                ← Real.rpow_mul two_pos.le, hpow_m15]
      rw [hrew_rhs]
      rw [div_lt_iff₀ (by positivity)] at hpow_s
      have h2_id : ((2 : ℝ) ^ ((4 : ℝ) / 15)) ^ s * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ s =
          ((2 : ℝ) ^ (-(1 : ℝ) / 15)) ^ s := by
        rw [← mul_pow, ← Real.rpow_add two_pos]; congr 2; norm_num
      have h10 : 10 * (C * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ s) <
          t₀ ^ ((1 : ℝ) / 15) * ((2 : ℝ) ^ (-(1 : ℝ) / 15)) ^ s := by
        calc 10 * (C * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ s)
            = (10 * C) * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ s := by ring
          _ < (((2 : ℝ) ^ ((4 : ℝ) / 15)) ^ s * t₀ ^ ((1 : ℝ) / 15)) *
                ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ s := mul_lt_mul_of_pos_right hpow_s (by positivity)
          _ = t₀ ^ ((1 : ℝ) / 15) *
                (((2 : ℝ) ^ ((4 : ℝ) / 15)) ^ s * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ s) := by ring
          _ = t₀ ^ ((1 : ℝ) / 15) * ((2 : ℝ) ^ (-(1 : ℝ) / 15)) ^ s := by rw [h2_id]
      linarith
    exact hlt_C.trans_le hlo

/-- **Repaired Corollary 5.4.** Halving `t_s = t₀ / 2^s` (`β_s = t_s⁻¹`) reduces the
Łojasiewicz bound geometrically by `τ ^ s`, where `τ = (2 : ℝ) ^ (-(1 : ℝ) / (2 * α - 1))`. -/
theorem corL780_repaired_lojasiewicz (f : Fin k → MvPolynomial (Fin n) ℝ)
    {a p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ realVariety f) {t₀ c α : ℝ}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hα : 1 ≤ α) (s : ℕ)
    {ps : EuclideanSpace ℝ (Fin n)}
    (hloj : c * ‖ps - p‖ ^ (2 * α) ≤ ∑ i : Fin k, evalPoly (f i) ps ^ 2)
    (hmu : penaltyMu f a ((t₀ / (2 : ℝ) ^ s)⁻¹) ps ≤ penaltyMu f a ((t₀ / (2 : ℝ) ^ s)⁻¹) p) :
    let τ : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (2 * α - 1))
    0 < τ ∧ τ < 1 ∧
      ‖ps - p‖ ≤ τ ^ s * ((2 * ‖p - a‖ / c * t₀) ^ ((1 : ℝ) / (2 * α - 1))) := by
  intro τ
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos two_pos _
  have hτ_lt : τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by
    rw [neg_div, neg_lt_zero]
    exact one_div_pos.mpr h2α1)
  have hβ_pos : 0 < (t₀ / (2 : ℝ) ^ s)⁻¹ := by positivity
  have hrate := lojasiewicz_rate_of_penaltyMu_le f hp hβ_pos hc hα hloj hmu
  have hpow_eq : (2 * ‖p - a‖ / c) ^ ((1 : ℝ) / (2 * α - 1)) *
      ((t₀ / (2 : ℝ) ^ s)⁻¹) ^ (-(1 : ℝ) / (2 * α - 1)) =
      τ ^ s * ((2 * ‖p - a‖ / c * t₀) ^ ((1 : ℝ) / (2 * α - 1))) := by
    have hinv_eq : ((t₀ / (2 : ℝ) ^ s)⁻¹) ^ (-(1 : ℝ) / (2 * α - 1)) =
        (t₀ / (2 : ℝ) ^ s) ^ ((1 : ℝ) / (2 * α - 1)) := by
      rw [neg_div, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv]
    have hdiv : (t₀ / (2 : ℝ) ^ s) ^ ((1 : ℝ) / (2 * α - 1)) =
        t₀ ^ ((1 : ℝ) / (2 * α - 1)) * τ ^ s := by
      rw [div_eq_mul_inv, Real.mul_rpow ht₀.le (by positivity)]
      congr 1
      have h2s : ((2 : ℝ) ^ s)⁻¹ = ((2 : ℝ) ^ (s : ℝ))⁻¹ := by simp
      rw [h2s, ← Real.rpow_neg two_pos.le, ← Real.rpow_mul two_pos.le]
      dsimp [τ]
      rw [← Real.rpow_natCast _ s, ← Real.rpow_mul two_pos.le]
      congr 1
      ring
    have hmul : (2 * ‖p - a‖ / c * t₀) ^ ((1 : ℝ) / (2 * α - 1)) =
        (2 * ‖p - a‖ / c) ^ ((1 : ℝ) / (2 * α - 1)) * t₀ ^ ((1 : ℝ) / (2 * α - 1)) :=
      Real.mul_rpow (by positivity) ht₀.le
    rw [hinv_eq, hdiv, hmul]
    ring
  exact ⟨hτ_pos, hτ_lt, hpow_eq ▸ hrate⟩

end Discrepancy4CorL780

end Papers.arxiv_2101_12453
