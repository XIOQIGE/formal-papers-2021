/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "Smoothing Proximal Gradient
   Methods for Nonsmooth Sparsity Constrained Optimization: Optimality Conditions and Global
   Convergence", arXiv:2104.13782 (v5), https://arxiv.org/abs/2104.13782. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13782.Defs
public import Papers.arxiv_2104_13782.SmoothAnalysis
public import Papers.arxiv_2104_13782.TrajectoryBounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.Convex.Differentiability

/-!
# Convergence Analysis of SPGM-IHT for `arxiv-2104.13782` (v5)

Formalizes Section 4.1 (`sect:spgm:iht`, `main.tex:887-982`) of Ganzhao Yuan
(`arXiv:2104.13782v5`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
`proxYArgmin`, `ihtSubprobArgmin`, `IsApproxLipschitzStationary`, `Theorem 4.4`
(`theorem_convergence_iht_*`), `Lemma 4.5` (`lemma_iht_bound_*`), `Theorem 4.6`
(`theorem_iht_stepsize_constant_*` + Case-1 refutation), `Theorem 4.7`
(`theorem_iht_stepsize_diminishing_*`), and `spgm_iht_joint_witness`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2104_13782

section ApproximateStationarity

variable {m n s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
  {L_h V_s M_s A_s θ μ ε : ℝ}

/-- Argmin set of the `y`-subproblem (`main.tex:896`). -/
@[expose] def proxYArgmin (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y' | ∀ z : EuclideanSpace ℝ (Fin m),
    h y' + (1 / (2 * μ)) * ‖A x - b - y'‖ ^ 2 ≤ h z + (1 / (2 * μ)) * ‖A x - b - z‖ ^ 2}

/-- Definitional unfolding of `proxYArgmin`. -/
theorem proxYArgmin_def (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : proxYArgmin h A b μ x = {y' | ∀ z,
      h y' + (1 / (2 * μ)) * ‖A x - b - y'‖ ^ 2 ≤ h z + (1 / (2 * μ)) * ‖A x - b - z‖ ^ 2} := rfl

/-- Membership characterization for `proxYArgmin`. -/
@[simp] theorem mem_proxYArgmin_iff {x : EuclideanSpace ℝ (Fin n)}
    {y' : EuclideanSpace ℝ (Fin m)} : y' ∈ proxYArgmin h A b μ x ↔
      ∀ z : EuclideanSpace ℝ (Fin m), h y' + (1 / (2 * μ)) * ‖A x - b - y'‖ ^ 2 ≤
        h z + (1 / (2 * μ)) * ‖A x - b - z‖ ^ 2 := Iff.rfl

/-- Argmin set of the `s`-sparse IHT majorizer subproblem (`main.tex:896`). -/
@[expose] def ihtSubprobArgmin (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (s : ℕ) (A_s M_s θ μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | l0Norm z ≤ s ∧ ∀ w : EuclideanSpace ℝ (Fin n), l0Norm w ≤ s →
    ihtMajorizer f gradF A b A_s M_s θ μ x y z ≤ ihtMajorizer f gradF A b A_s M_s θ μ x y w}

/-- Definitional unfolding of `ihtSubprobArgmin`. -/
theorem ihtSubprobArgmin_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (s : ℕ) (A_s M_s θ μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ihtSubprobArgmin f gradF A b s A_s M_s θ μ x y =
      {z | l0Norm z ≤ s ∧ ∀ w : EuclideanSpace ℝ (Fin n), l0Norm w ≤ s →
        ihtMajorizer f gradF A b A_s M_s θ μ x y z ≤
          ihtMajorizer f gradF A b A_s M_s θ μ x y w} := rfl

/-- Membership characterization for `ihtSubprobArgmin`. -/
@[simp] theorem mem_ihtSubprobArgmin_iff {x z : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} : z ∈ ihtSubprobArgmin f gradF A b s A_s M_s θ μ x y ↔
      l0Norm z ≤ s ∧ ∀ w : EuclideanSpace ℝ (Fin n), l0Norm w ≤ s →
        ihtMajorizer f gradF A b A_s M_s θ μ x y z ≤
          ihtMajorizer f gradF A b A_s M_s θ μ x y w := Iff.rfl

/-- `ε`-approximate Lipschitz stationary point (`Definition 4.2`, `main.tex:895-898`). -/
@[expose] def IsApproxLipschitzStationary (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (s : ℕ) (A_s M_s θ μ ε : ℝ) (xDot : EuclideanSpace ℝ (Fin n))
    (yDot : EuclideanSpace ℝ (Fin m)) : Prop :=
  l0Norm xDot ≤ s ∧ Metric.infDist yDot (proxYArgmin h A b μ xDot) ^ 2 +
    Metric.infDist xDot (ihtSubprobArgmin f gradF A b s A_s M_s θ μ xDot yDot) ^ 2 ≤ ε

/-- Characterization of `IsApproxLipschitzStationary`. -/
theorem isApproxLipschitzStationary_iff {xDot : EuclideanSpace ℝ (Fin n)}
    {yDot : EuclideanSpace ℝ (Fin m)} :
    IsApproxLipschitzStationary f gradF h A b s A_s M_s θ μ ε xDot yDot ↔ l0Norm xDot ≤ s ∧
      Metric.infDist yDot (proxYArgmin h A b μ xDot) ^ 2 +
        Metric.infDist xDot (ihtSubprobArgmin f gradF A b s A_s M_s θ μ xDot yDot) ^ 2 ≤ ε :=
  Iff.rfl

private lemma prox_decrease_ineq (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) :
    h (moreauProx h μ (A x - b)) + (1 / (2 * μ)) * ‖A x - b - moreauProx h μ (A x - b)‖ ^ 2 +
        (1 / (2 * μ)) * ‖z - moreauProx h μ (A x - b)‖ ^ 2 ≤
      h z + (1 / (2 * μ)) * ‖A x - b - z‖ ^ 2 := by
  have hle := TauCeti.apply_proximalMap_add_add_le_apply_add
    (TauCeti.isProper_coe _) hA.convex_epigraph_h
    hA.lsc_h (Real.toNNReal_pos.2 hμ) (A x - b) z
  rw [← moreauProx_def, Real.coe_toNNReal μ hμ.le] at hle; set p := moreauProx h μ (A x - b)
  change ((h p + ‖A x - b - p‖ ^ 2 / (2 * μ) + ‖z - p‖ ^ 2 / (2 * μ) : ℝ) : EReal) ≤
    ((h z + ‖A x - b - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) at hle
  rw [EReal.coe_le_coe_iff] at hle; simpa only [one_div_mul_eq_div] using hle

/-- `moreauProx h μ (A x - b)` belongs to `proxYArgmin h A b μ x`. -/
theorem moreauProx_mem_proxYArgmin (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) :
    moreauProx h μ (A x - b) ∈ proxYArgmin h A b μ x := fun z ↦ by
  linarith [prox_decrease_ineq hA b hμ x z,
    show 0 ≤ (1 / (2 * μ)) * ‖z - moreauProx h μ (A x - b)‖ ^ 2 by positivity]

/-- Any `IsSPGMIHTStep` iterate `xNext` belongs to `ihtSubprobArgmin`. -/
theorem isSPGMIHTStep_mem_ihtSubprobArgmin
    {x xNext : EuclideanSpace ℝ (Fin n)} {y yNext : EuclideanSpace ℝ (Fin m)}
    (hstep : IsSPGMIHTStep gradF h A b s A_s M_s θ μ x y xNext yNext) :
    xNext ∈ ihtSubprobArgmin f gradF A b s A_s M_s θ μ x y :=
  ⟨hstep.1, fun w hw ↦ by simp only [ihtMajorizer_def]; linarith [hstep.2.1 w hw]⟩

end ApproximateStationarity

section Trajectories

variable {m n s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
  {L_h V_s M_s A_s θ : ℝ} {μ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
  {y : ℕ → EuclideanSpace ℝ (Fin m)}

/-- **Theorem 4.4(a)** (`theorem:convergence:iht`, `main.tex:907, 1580`). -/
theorem theorem_convergence_iht_a (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) {t : ℕ} (ht : 1 ≤ t) :
    (θ / 2) * ‖x (t + 1) - x t‖ ^ 2 + (1 / (2 * μ 1)) * ‖y (t + 1) - y t‖ ^ 2 ≤
      psiTerm L_h μ t + penalizedObjReal f h A b (x t) (y t) (μ (t - 1)) -
        penalizedObjReal f h A b (x (t + 1)) (y (t + 1)) (μ t) := by
  have hx : (θ / 2) * ‖x (t + 1) - x t‖ ^ 2 ≤ penalizedObjReal f h A b (x t) (y t) (μ t) -
      penalizedObjReal f h A b (x (t + 1)) (y t) (μ t) := by
    have hstep := htraj.step t ht; have hx_sp := htraj.x_sparse t ht
    have hopt := hstep.2.1 (x t) hx_sp
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_left,
      add_zero] at hopt
    have hmaj := penalizedSmoothTerm_le_ihtMajorizer (θ := θ) hA b (y t) (htraj.mu_pos t)
      hx_sp hstep.1
    simp only [ihtMajorizer_def, penalizedObjReal_apply] at hmaj ⊢; linarith
  have hy : (1 / (2 * μ t)) * ‖y (t + 1) - y t‖ ^ 2 ≤
      penalizedObjReal f h A b (x (t + 1)) (y t) (μ t) -
        penalizedObjReal f h A b (x (t + 1)) (y (t + 1)) (μ t) := by
    have hdec := prox_decrease_ineq hA b (htraj.mu_pos t) (x (t + 1)) (y t)
    rw [← (htraj.step t ht).2.2, norm_sub_rev (y t) (y (t + 1))] at hdec
    simp only [penalizedObjReal_apply, penalizedSmoothTerm_apply]; linarith
  have hle := one_div_le_one_div_of_le (by positivity [htraj.mu_pos t])
    (mul_le_mul_of_nonneg_left (htraj.toIsProxYSeq.mu_anti ht) zero_le_two)
  linarith [lemma_first_bound_e hA htraj.toIsProxYSeq t ht,
    mul_le_mul_of_nonneg_right hle (sq_nonneg ‖y (t + 1) - y t‖)]

/-- **Theorem 4.4(a)** (`main.tex:907` literal `μ^0` coefficient). -/
theorem theorem_convergence_iht_a_mu0
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) {t : ℕ} (ht : 1 ≤ t) :
    (θ / 2) * ‖x (t + 1) - x t‖ ^ 2 + (1 / (2 * μ 0)) * ‖y (t + 1) - y t‖ ^ 2 ≤
      psiTerm L_h μ t + penalizedObjReal f h A b (x t) (y t) (μ (t - 1)) -
        penalizedObjReal f h A b (x (t + 1)) (y (t + 1)) (μ t) := by
  have hle := one_div_le_one_div_of_le (by positivity [htraj.mu_pos 1])
    (mul_le_mul_of_nonneg_left (htraj.mu_antitone 0) zero_le_two)
  linarith [theorem_convergence_iht_a hA htraj ht,
    mul_le_mul_of_nonneg_right hle (sq_nonneg ‖y (t + 1) - y t‖)]

private lemma sum_Icc_sub_succ (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (g t - g (t + 1)) = g 1 - g (T + 1) := by
  induction T with | zero => simp | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

private lemma iht_energy_sum_le (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ((θ / 2) * ‖x (t + 1) - x t‖ ^ 2 +
        (1 / (2 * μ 0)) * ‖y (t + 1) - y t‖ ^ 2) ≤ ∑ t ∈ Finset.Icc 1 T, psiTerm L_h μ t +
      (penalizedObjReal f h A b (x 1) (y 1) (μ 0) -
        penalizedObjReal f h A b (x (T + 1)) (y (T + 1)) (μ T)) := by
  let J : ℕ → ℝ := fun t ↦ penalizedObjReal f h A b (x t) (y t) (μ (t - 1))
  have hsum : ∑ t ∈ Finset.Icc 1 T, ((θ / 2) * ‖x (t + 1) - x t‖ ^ 2 +
      (1 / (2 * μ 0)) * ‖y (t + 1) - y t‖ ^ 2) ≤
      ∑ t ∈ Finset.Icc 1 T, psiTerm L_h μ t + ∑ t ∈ Finset.Icc 1 T, (J t - J (t + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht ↦ by
      simpa only [J, Nat.add_sub_cancel, add_sub_assoc] using
        theorem_convergence_iht_a_mu0 hA htraj (Finset.mem_Icc.1 ht).1
  rw [sum_Icc_sub_succ J T] at hsum; simpa only [J, Nat.sub_self, Nat.add_sub_cancel] using hsum

/-- **Theorem 4.4(b)** constant stepsize (`theorem:convergence:iht`, `main.tex:909`). -/
theorem theorem_convergence_iht_b_const
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y)
    {μBar : ℝ} (hμBar : 0 < μBar) (hμ : ∀ t, μ t = μBar) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
        ((θ / 2) * ‖x (t + 1) - x t‖ ^ 2 + (1 / (2 * μ 0)) * ‖y (t + 1) - y t‖ ^ 2) ≤
      penalizedObjReal f h A b (x 1) (y 1) (μ 0) -
        penalizedObjReal f h A b (x (T + 1)) (y (T + 1)) (μ T) := by
  have hsum := iht_energy_sum_le hA htraj T
  rwa [(lemma_first_bound_f_const L_h hμBar hμ).1 T, zero_add] at hsum

/-- **Theorem 4.4(b)** diminishing stepsize (`theorem:convergence:iht`, `main.tex:909`). -/
theorem theorem_convergence_iht_b_diminishing
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 1 ≤ t₀) (hμ : ∀ t : ℕ, μ t = η / ((t : ℝ) + t₀)) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
        ((θ / 2) * ‖x (t + 1) - x t‖ ^ 2 + (1 / (2 * μ 0)) * ‖y (t + 1) - y t‖ ^ 2) ≤
      penalizedObjReal f h A b (x 1) (y 1) (μ 0) -
        penalizedObjReal f h A b (x (T + 1)) (y (T + 1)) (μ T) + η * L_h ^ 2 := by
  linarith [iht_energy_sum_le hA htraj T, (lemma_first_bound_f_diminishing L_h hη ht₀ hμ).2.2 T]

private lemma infDist_exists_of_sum_le (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y)
    {ε C : ℝ} (hθ : 0 < θ) (hε : 0 < ε) {T : ℕ} (hT : 1 ≤ T)
    (hT_bd : (2 * C) / (ε * min θ (μ 0)⁻¹) ≤ T)
    (hsum : ∑ t ∈ Finset.Icc 1 T, (min θ (μ 0)⁻¹ / 2) *
        (Metric.infDist (y t) (proxYArgmin h A b (μ t) (x t)) ^ 2 +
          Metric.infDist (x t)
            (ihtSubprobArgmin f gradF A b s A_s M_s θ (μ t) (x t) (y t)) ^ 2) ≤ C) :
    ∃ tBar ∈ Finset.Icc 1 T,
      IsApproxLipschitzStationary f gradF h A b s A_s M_s θ (μ tBar) ε (x tBar) (y tBar) := by
  have hm_pos : 0 < min θ (μ 0)⁻¹ := lt_min hθ (inv_pos.2 (htraj.mu_pos 0))
  have hC_bd : C ≤ (T : ℝ) * ((min θ (μ 0)⁻¹ / 2) * ε) := by
    linarith [(div_le_iff₀ (mul_pos hε hm_pos)).1 hT_bd]
  by_contra hnone; push Not at hnone
  have hgt : ∀ t ∈ Finset.Icc 1 T, (min θ (μ 0)⁻¹ / 2) * ε < (min θ (μ 0)⁻¹ / 2) *
      (Metric.infDist (y t) (proxYArgmin h A b (μ t) (x t)) ^ 2 + Metric.infDist (x t)
        (ihtSubprobArgmin f gradF A b s A_s M_s θ (μ t) (x t) (y t)) ^ 2) := fun t ht ↦
    mul_lt_mul_of_pos_left (by
      by_contra hle
      exact hnone t ht ⟨htraj.x_sparse t (Finset.mem_Icc.1 ht).1, not_lt.1 hle⟩)
      (div_pos hm_pos zero_lt_two)
  have hstrict := Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩ hgt
  rw [Finset.sum_const, nsmul_eq_mul,
    show ((Finset.Icc 1 T).card : ℝ) = (T : ℝ) by rw [Nat.card_Icc]; simp] at hstrict; linarith

private lemma iht_x_infDist_sq_le (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y)
    {t : ℕ} (ht : 1 ≤ t) :
    Metric.infDist (x t) (ihtSubprobArgmin f gradF A b s A_s M_s θ (μ t) (x t) (y t)) ^ 2 ≤
      ‖x (t + 1) - x t‖ ^ 2 := by
  refine pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2; rw [← dist_eq_norm, dist_comm]
  exact Metric.infDist_le_dist_of_mem
    (isSPGMIHTStep_mem_ihtSubprobArgmin (f := f) (htraj.step t ht))

/-- **Theorem 4.4(c)** constant stepsize (`theorem:convergence:iht`, `main.tex:911`). -/
theorem theorem_convergence_iht_c_const
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y)
    {μBar ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hμBar : 0 < μBar) (hμ : ∀ t, μ t = μBar)
    {T : ℕ} (hT : 1 ≤ T)
    (hT_bd : (2 * (penalizedObjReal f h A b (x 1) (y 1) (μ 0) -
        penalizedObjReal f h A b (x (T + 1)) (y (T + 1)) (μ T))) / (ε * min θ (μ 0)⁻¹) ≤ T) :
    ∃ tBar ∈ Finset.Icc 1 T,
      IsApproxLipschitzStationary f gradF h A b s A_s M_s θ (μ tBar) ε (x tBar) (y tBar) := by
  refine infDist_exists_of_sum_le htraj hθ hε hT hT_bd ((Finset.sum_le_sum fun t ht ↦ ?_).trans
    (theorem_convergence_iht_b_const hA htraj hμBar hμ T))
  have ht1 := (Finset.mem_Icc.1 ht).1
  have hy_mem : y t ∈ proxYArgmin h A b (μ t) (x t) := by
    rw [htraj.toIsProxYSeq.y_eq t ht1, hμ (t - 1), ← hμ t]
    exact moreauProx_mem_proxYArgmin hA b (htraj.mu_pos t) (x t)
  have hy_zero : Metric.infDist (y t) (proxYArgmin h A b (μ t) (x t)) = 0 := le_antisymm
    ((Metric.infDist_le_dist_of_mem hy_mem).trans_eq (dist_self _)) Metric.infDist_nonneg
  have h1 := mul_le_mul (div_le_div_of_nonneg_right (min_le_left θ (μ 0)⁻¹) zero_le_two)
    (iht_x_infDist_sq_le (f := f) htraj ht1) (sq_nonneg _) (div_nonneg hθ.le zero_le_two)
  have h2 : 0 ≤ (1 / (2 * μ 0)) * ‖y (t + 1) - y t‖ ^ 2 := by positivity [htraj.mu_pos 0]
  rw [hy_zero, zero_pow two_ne_zero, zero_add]; linarith

/-- **Theorem 4.4(c)** diminishing stepsize (`theorem:convergence:iht`, `main.tex:911`). -/
theorem theorem_convergence_iht_c_diminishing
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y)
    {η t₀ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hη : 0 < η) (ht₀ : 1 ≤ t₀)
    (hμ : ∀ t : ℕ, μ t = η / ((t : ℝ) + t₀)) {T : ℕ} (hT : 1 ≤ T)
    (hT_bd : (2 * (penalizedObjReal f h A b (x 1) (y 1) (μ 0) -
        penalizedObjReal f h A b (x (T + 1)) (y (T + 1)) (μ T) + η * L_h ^ 2)) /
        (ε * min θ (μ 0)⁻¹) ≤ T) :
    ∃ tBar ∈ Finset.Icc 1 T,
      IsApproxLipschitzStationary f gradF h A b s A_s M_s θ (μ tBar) ε (x tBar) (y tBar) := by
  let J : ℕ → ℝ := fun t ↦ penalizedObjReal f h A b (x t) (y t) (μ (t - 1))
  have hdrift := sum_psi_add_prox_drift_diminishing L_h hη ht₀ hμ T; have hmu0 := htraj.mu_pos 0
  have hstep_le : ∀ t ∈ Finset.Icc 1 T, (min θ (μ 0)⁻¹ / 2) *
        (Metric.infDist (y t) (proxYArgmin h A b (μ t) (x t)) ^ 2 +
          Metric.infDist (x t)
            (ihtSubprobArgmin f gradF A b s A_s M_s θ (μ t) (x t) (y t)) ^ 2) ≤
      (psiTerm L_h μ t + (L_h ^ 2 / (2 * μ 0)) * (μ (t - 1) - μ t) ^ 2) + (J t - J (t + 1)) := by
    intro t ht; have ht1 := (Finset.mem_Icc.1 ht).1
    have hyn : 0 ≤ (1 / (2 * μ 1)) * ‖y (t + 1) - y t‖ ^ 2 := by positivity [htraj.mu_pos 1]
    have hx_dec : (θ / 2) * ‖x (t + 1) - x t‖ ^ 2 ≤ psiTerm L_h μ t + J t - J (t + 1) := by
      simpa only [J, Nat.add_sub_cancel] using le_trans (by linarith)
        (theorem_convergence_iht_a hA htraj ht1)
    have hlip := prox_mu_lip hA (htraj.mu_pos (t - 1)) (htraj.mu_pos t) (A (x t) - b)
    rw [← htraj.toIsProxYSeq.y_eq t ht1,
      abs_of_nonneg (sub_nonneg.2 (htraj.toIsProxYSeq.mu_le_prev t))] at hlip
    have hy_dist : Metric.infDist (y t) (proxYArgmin h A b (μ t) (x t)) ≤
        L_h * (μ (t - 1) - μ t) := ((Metric.infDist_le_dist_of_mem
      (moreauProx_mem_proxYArgmin hA b (htraj.mu_pos t) (x t))).trans_eq
      (dist_eq_norm _ _)).trans hlip
    have hy_sq : (1 / (2 * μ 0)) * Metric.infDist (y t) (proxYArgmin h A b (μ t) (x t)) ^ 2 ≤
        (L_h ^ 2 / (2 * μ 0)) * (μ (t - 1) - μ t) ^ 2 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ Metric.infDist_nonneg hy_dist 2) (by positivity)).trans_eq (by ring)
    have hm_y : min θ (μ 0)⁻¹ / 2 ≤ 1 / (2 * μ 0) := by
      rw [one_div, mul_inv, mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    have hbd1 := mul_le_mul_of_nonneg_right hm_y
      (sq_nonneg (Metric.infDist (y t) (proxYArgmin h A b (μ t) (x t))))
    have hbd2 := mul_le_mul (div_le_div_of_nonneg_right (min_le_left θ (μ 0)⁻¹) zero_le_two)
      (iht_x_infDist_sq_le (f := f) htraj ht1) (sq_nonneg _) (div_nonneg hθ.le zero_le_two)
    linarith
  have hsum := (Finset.sum_le_sum hstep_le).trans_eq Finset.sum_add_distrib
  rw [sum_Icc_sub_succ J T] at hsum; simp only [J, Nat.sub_self, Nat.add_sub_cancel] at hsum
  exact infDist_exists_of_sum_le htraj hθ hε hT hT_bd (by linarith)

private lemma ihtStep_sq_le {μVal : ℝ} {xCur xNext : EuclideanSpace ℝ (Fin n)}
    {yCur yNext : EuclideanSpace ℝ (Fin m)}
    (hstep : IsSPGMIHTStep gradF h A b s A_s M_s θ μVal xCur yCur xNext yNext)
    (hH : 0 < ihtStepSize A_s M_s θ μVal) {z : EuclideanSpace ℝ (Fin n)} (hz : l0Norm z ≤ s) :
    ‖xNext - (xCur - (ihtStepSize A_s M_s θ μVal)⁻¹ •
        penalizedSmoothGrad gradF A b yCur μVal xCur)‖ ^ 2 ≤ ‖z - (xCur -
      (ihtStepSize A_s M_s θ μVal)⁻¹ • penalizedSmoothGrad gradF A b yCur μVal xCur)‖ ^ 2 := by
  linarith [((isSPGMIHTStep_iff_sq hH).1 hstep).2.1 z hz]

private lemma ihtStepSize_pos (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) (hθ : 0 < θ) (t : ℕ) :
    0 < ihtStepSize A_s M_s θ (μ t) := by
  rw [ihtStepSize_apply]; linarith [div_pos (sq_pos_of_ne_zero hA.As_pos.ne') (htraj.mu_pos t),
    hA.Ms_nonneg]

/-- **Lemma 4.5(a)** (`lemma:iht:bound`, `main.tex:930`):
`‖x^{t+1} - x^t‖ ≤ (2 / H^t) ‖r^t‖`. -/
theorem lemma_iht_bound_a (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y)
    {t : ℕ} (ht : 1 ≤ t) (hH : 0 < ihtStepSize A_s M_s θ (μ t)) :
    ‖x (t + 1) - x t‖ ≤
      (2 / ihtStepSize A_s M_s θ (μ t)) * ‖penalizedSmoothGrad gradF A b (y t) (μ t) (x t)‖ := by
  set H := ihtStepSize A_s M_s θ (μ t); set r := penalizedSmoothGrad gradF A b (y t) (μ t) (x t)
  set xPlus := x t - H⁻¹ • r
  have hle := le_of_sq_le_sq (ihtStep_sq_le (htraj.step t ht) hH (htraj.x_sparse t ht))
    (norm_nonneg _)
  have hx : ‖x t - xPlus‖ = H⁻¹ * ‖r‖ := by
    rw [show x t - xPlus = H⁻¹ • r by simp [xPlus], norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hH.le)]
  have htri : ‖x (t + 1) - x t‖ ≤ ‖x (t + 1) - xPlus‖ + ‖x t - xPlus‖ := by
    simpa [sub_sub_sub_cancel_right] using norm_sub_le (x (t + 1) - xPlus) (x t - xPlus)
  linarith [show (2 / H) * ‖r‖ = H⁻¹ * ‖r‖ + H⁻¹ * ‖r‖ by ring]

/-- **Lemma 4.5(b)** (`lemma:iht:bound`, `main.tex:932`): `⟪x^t_+, x^{t+1}⟫ ≤ ⟪x^t_+, x^t_+⟫`. -/
theorem lemma_iht_bound_b (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y)
    {t : ℕ} (ht : 1 ≤ t) (hH : 0 < ihtStepSize A_s M_s θ (μ t)) :
    let xPlus := x t - (ihtStepSize A_s M_s θ (μ t))⁻¹ •
      penalizedSmoothGrad gradF A b (y t) (μ t) (x t)
    ⟪xPlus, x (t + 1)⟫ ≤ ⟪xPlus, xPlus⟫ := by
  classical
  intro xPlus; have hstep := htraj.step t ht
  have hcoord : ∀ i : Fin n, (xPlus i - x (t + 1) i) * x (t + 1) i = 0 := fun i ↦ by
    by_cases hxi : x (t + 1) i = 0
    · simp [hxi]
    · let z : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (Function.update (WithLp.ofLp (x (t + 1))) i (xPlus i))
      have hz_sp : l0Norm z ≤ s := by
        rw [l0Norm_def]
        refine (Finset.card_le_card fun j hj ↦ ?_).trans (by rw [← l0Norm_def]; exact hstep.1)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact if hji : j = i then hji ▸ hxi else by simpa [z, hji] using hj
      have hsq := ihtStep_sq_le hstep hH hz_sp
      have hdiff : ‖x (t + 1) - xPlus‖ ^ 2 - ‖z - xPlus‖ ^ 2 = (x (t + 1) i - xPlus i) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          ← Finset.sum_sub_distrib, Fintype.sum_eq_single i fun j hji ↦ by simp [z, hji]]
        simp [z]
      have h0 : x (t + 1) i - xPlus i = 0 :=
        sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
      rw [show xPlus i - x (t + 1) i = 0 by linarith, zero_mul]
  have horth : ⟪xPlus - x (t + 1), x (t + 1)⟫ = 0 := by
    rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
      simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hcoord i
  have hdiff_id : ⟪xPlus, xPlus⟫ - ⟪xPlus, x (t + 1)⟫ =
      ‖xPlus - x (t + 1)‖ ^ 2 + ⟪xPlus - x (t + 1), x (t + 1)⟫ := by
    rw [← inner_sub_right, ← real_inner_self_eq_norm_sq, ← inner_add_right, sub_add_cancel]
    exact real_inner_comm _ _
  linarith [sq_nonneg ‖xPlus - x (t + 1)‖]

/-- **Lemma 4.5(c)** (`lemma:iht:bound`, `main.tex:934`): one-step squared-distance inequality. -/
theorem lemma_iht_bound_c (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {xBar : EuclideanSpace ℝ (Fin n)} (hBar : IsGlobalSparseMin f h A b s xBar)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) (hθ : 0 < θ)
    {L_f : ℝ} {t : ℕ} (ht : 1 ≤ t) (hgrad : ‖gradF (x t)‖ ≤ L_f) :
    let H := ihtStepSize A_s M_s θ (μ t)
    let r := penalizedSmoothGrad gradF A b (y t) (μ t) (x t)
    (1 / 2) * H * ‖x (t + 1) - xBar‖ ^ 2 ≤
      (1 / 2) * (H - V_s) * ‖x t - xBar‖ ^ 2 + 3 * ‖r‖ ^ 2 / H +
        upsilonTerm f h A b L_f L_h V_s μ xBar x t + ‖r‖ * ‖xBar‖ := by
  intro H r; have hH : 0 < H := ihtStepSize_pos hA htraj hθ t; set xPlus := x t - H⁻¹ • r
  have hpyth : (1 / 2) * H * ‖x (t + 1) - xBar‖ ^ 2 - (1 / 2) * H * ‖x t - xBar‖ ^ 2 -
      (1 / 2) * H * ‖x (t + 1) - x t‖ ^ 2 = H * ⟪x t - x (t + 1), xBar - x t⟫ := by
    rw [show x (t + 1) - xBar = (x t - xBar) - (x t - x (t + 1)) by abel, norm_sub_sq_real,
      norm_sub_rev (x (t + 1)) (x t), show ⟪x t - xBar, x t - x (t + 1)⟫ =
        -⟪x t - x (t + 1), xBar - x t⟫ by rw [real_inner_comm, ← inner_neg_right, neg_sub]]; ring
  have hsplit : H * ⟪x t - x (t + 1), xBar - x t⟫ =
      H * ⟪xPlus - x (t + 1), xBar - x t⟫ + ⟪r, xBar - x t⟫ := by
    rw [show x t - x (t + 1) = (xPlus - x (t + 1)) + H⁻¹ • r by simp [xPlus]; abel,
      inner_add_left, real_inner_smul_left]; field_simp [hH.ne']
  have htx : ‖xPlus - x t‖ = ‖r‖ / H := by
    rw [show xPlus - x t = -(H⁻¹ • r) by simp [xPlus], norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hH.le), div_eq_inv_mul]
  have hx_dist : ‖xPlus - x (t + 1)‖ ≤ ‖r‖ / H := by
    have h1 := le_of_sq_le_sq (ihtStep_sq_le (htraj.step t ht) hH (htraj.x_sparse t ht))
      (norm_nonneg _)
    rw [norm_sub_rev] at h1; exact h1.trans_eq (by rw [norm_sub_rev]; exact htx)
  have hcs_bd : H * ⟪xPlus - x (t + 1), xBar - x t⟫ ≤ ‖r‖ * ‖xBar‖ + ‖r‖ ^ 2 / H := by
    have hre : ⟪xPlus - x (t + 1), xBar - x t⟫ =
        ⟪xPlus - x (t + 1), xBar + (xPlus - x t)⟫ - ⟪xPlus - x (t + 1), xPlus⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    have hb_ge : 0 ≤ ⟪xPlus - x (t + 1), xPlus⟫ := by
      have hb : ⟪xPlus, x (t + 1)⟫ ≤ ⟪xPlus, xPlus⟫ := lemma_iht_bound_b htraj ht hH
      rw [real_inner_comm] at hb; rw [inner_sub_left]; linarith
    have hcs : ⟪xPlus - x (t + 1), xBar + (xPlus - x t)⟫ ≤ (‖r‖ / H) * (‖xBar‖ + ‖r‖ / H) :=
      (real_inner_le_norm _ _).trans (mul_le_mul hx_dist
        (by rw [← htx]; exact norm_add_le _ _) (norm_nonneg _) (by positivity))
    have hm : H * ⟪xPlus - x (t + 1), xBar - x t⟫ ≤ H * ((‖r‖ / H) * (‖xBar‖ + ‖r‖ / H)) :=
      mul_le_mul_of_nonneg_left (by linarith) hH.le
    exact hm.trans_eq (by field_simp [hH.ne'])
  have hstep_sq : (1 / 2) * H * ‖x (t + 1) - x t‖ ^ 2 ≤ 2 * ‖r‖ ^ 2 / H := by
    have ha : ‖x (t + 1) - x t‖ ≤ (2 / H) * ‖r‖ := lemma_iht_bound_a htraj ht hH
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      (by positivity : 0 ≤ (1 / 2) * H)).trans_eq (by field_simp [hH.ne'])
  have hneg := lemma_bound_negative_l2_a hA htraj.toIsProxYSeq hBar ht (htraj.x_sparse t ht) hgrad
  have h3 : ‖r‖ ^ 2 / H + 2 * ‖r‖ ^ 2 / H = 3 * ‖r‖ ^ 2 / H := by ring
  have hHs : (1 / 2) * H * ‖x t - xBar‖ ^ 2 - (V_s / 2) * ‖x t - xBar‖ ^ 2 =
      (1 / 2) * (H - V_s) * ‖x t - xBar‖ ^ 2 := by ring
  linarith

/-- **Theorem 4.6 recursion** (`theorem:IHT:stepsize:constant`, `main.tex:951`). -/
theorem theorem_iht_stepsize_constant_rec
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {xBar : EuclideanSpace ℝ (Fin n)} (hBar : IsGlobalSparseMin f h A b s xBar)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) (hθ : 0 < θ) {μBar L_f : ℝ}
    (hμBar : 0 < μBar) (hμ : ∀ i, μ i = μBar) {t : ℕ} (ht : 1 ≤ t)
    (hgrad : ‖gradF (x t)‖ ≤ L_f) :
    let H := ihtStepSize A_s M_s θ μBar; let γ := 1 - V_s / H
    let L_F := compositeLipConst L_f L_h A
    let Δ_F := (Finset.Icc 1 t).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ht⟩⟩
      (fun i ↦ reducedObj f h A b (x i)) - reducedObj f h A b xBar
    (1 / 2) * ‖x (t + 1) - xBar‖ ^ 2 ≤
      (γ / 2) * ‖x t - xBar‖ ^ 2 + (L_F / H) * ‖xBar‖ + 3 * L_F ^ 2 / H ^ 2 +
        ((1 / 2) * μBar * L_h ^ 2 - Δ_F) / H := by
  intro H γ L_F Δ_F
  have hH : 0 < H := by simpa only [H, hμ t] using ihtStepSize_pos hA htraj hθ t
  have hc := lemma_iht_bound_c hA hBar htraj hθ ht hgrad; rw [hμ t] at hc
  have hr : ‖penalizedSmoothGrad gradF A b (y t) μBar (x t)‖ ≤ L_F := by
    simpa only [hμ t] using lemma_first_bound_c_const hA htraj.toIsProxYSeq hμBar hμ ht hgrad
  have hup := lemma_bound_negative_l2_b (f := f) (h := h) (A := A) (b := b)
    (L_f := L_f) (L_h := L_h) (V_s := V_s) (xBar := xBar) (x := x) hμBar hμ ht
  have hr_sq : 3 * ‖penalizedSmoothGrad gradF A b (y t) μBar (x t)‖ ^ 2 / H ≤ 3 * L_F ^ 2 / H :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) (by norm_num)) hH.le
  have hrx := mul_le_mul_of_nonneg_right hr (norm_nonneg xBar)
  have hdiv := div_le_div_of_nonneg_right (by dsimp only [H, L_F, Δ_F] at *; linarith :
    (1 / 2) * H * ‖x (t + 1) - xBar‖ ^ 2 ≤ (1 / 2) * (H - V_s) * ‖x t - xBar‖ ^ 2 +
      3 * L_F ^ 2 / H + ((1 / 2) * μBar * L_h ^ 2 - Δ_F) + L_F * ‖xBar‖) hH.le
  exact (hdiv.trans_eq' (by field_simp [hH.ne'])).trans_eq
    (by dsimp only [γ]; field_simp [hH.ne']; ring)

private lemma const_unroll_bound (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {xBar : EuclideanSpace ℝ (Fin n)} (hBar : IsGlobalSparseMin f h A b s xBar)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) (hθ : 0 < θ) {μBar L_f : ℝ}
    (hμBar : 0 < μBar) (hμ : ∀ i, μ i = μBar) (hgrad : ∀ i, 1 ≤ i → ‖gradF (x i)‖ ≤ L_f)
    {t : ℕ} (ht : 1 ≤ t) :
    let H := ihtStepSize A_s M_s θ μBar; let γ := 1 - V_s / H
    let L_F := compositeLipConst L_f L_h A; let K_1 := (V_s / 2) * ‖x 1 - xBar‖ ^ 2
    let D_1 := 3 * L_F ^ 2 / A_s ^ 2 + (1 / 2) * L_h ^ 2
    let Δ_F := (Finset.Icc 1 t).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ht⟩⟩
      (fun i ↦ reducedObj f h A b (x i)) - reducedObj f h A b xBar
    0 ≤ γ ∧ γ < 1 ∧ 0 < H ∧ 0 ≤ L_F ∧ 3 * L_F ^ 2 / H + (1 / 2) * μBar * L_h ^ 2 ≤ D_1 * μBar ∧
      (V_s / 2) * ‖x (t + 1) - xBar‖ ^ 2 ≤ K_1 * γ ^ t +
        (1 - γ ^ t) * (3 * L_F ^ 2 / H + (1 / 2) * μBar * L_h ^ 2 + L_F * ‖xBar‖ - Δ_F) := by
  intro H γ L_F K_1 D_1 Δ_F
  have hH : 0 < H := by simpa only [H, hμ 1] using ihtStepSize_pos hA htraj hθ 1
  have hVs := hA.Vs_pos; have hAs := hA.As_pos
  have hH_eq : H = A_s ^ 2 / μBar + M_s + θ := ihtStepSize_apply _ _ _ _
  have hγ0 : 0 ≤ γ := sub_nonneg.2 ((div_le_one hH).2 (by
    rw [hH_eq]; linarith [div_pos (sq_pos_of_ne_zero hAs.ne') hμBar, hA.Vs_le_Ms, hθ]))
  have hγ1 : γ < 1 := sub_lt_self 1 (div_pos hVs hH)
  have hLf : 0 ≤ L_f := (norm_nonneg _).trans (hgrad 1 le_rfl)
  have hLF : 0 ≤ L_F := by dsimp only [L_F]; rw [compositeLipConst_def]; positivity [hA.Lh_nonneg]
  have h3_le : 3 * L_F ^ 2 / H ≤ (3 * L_F ^ 2 / A_s ^ 2) * μBar :=
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * L_F ^ 2)
      (div_pos (sq_pos_of_ne_zero hAs.ne') hμBar)
      (by rw [hH_eq]; linarith [hA.Ms_nonneg, hθ])).trans_eq (by field_simp [hAs.ne', hμBar.ne'])
  let Δ (k : ℕ) (hk : 1 ≤ k) : ℝ := (Finset.Icc 1 k).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hk⟩⟩
    (fun i ↦ reducedObj f h A b (x i)) - reducedObj f h A b xBar
  let Φ : ℕ → ℝ := fun k ↦ ‖x k - xBar‖ ^ 2
  let Λ : ℕ → ℝ := fun k ↦ if hk : 1 ≤ k then 2 * ((L_F / H) * ‖xBar‖ + 3 * L_F ^ 2 / H ^ 2 +
    ((1 / 2) * μBar * L_h ^ 2 - Δ k hk) / H) else 0
  let M : ℝ := 2 * ((L_F / H) * ‖xBar‖ + 3 * L_F ^ 2 / H ^ 2 +
    ((1 / 2) * μBar * L_h ^ 2 - Δ_F) / H)
  have hrec : ∀ k, 1 ≤ k → k ≤ t → Φ (k + 1) ≤ γ * Φ k + Λ k := fun k hk _ ↦ by
    have hrec_k := theorem_iht_stepsize_constant_rec hA hBar htraj hθ hμBar hμ hk (hgrad k hk)
    dsimp only [Φ, Λ, Δ]; simp only [hk, ↓reduceDIte]
    dsimp only [H, γ, L_F] at hrec_k ⊢; linarith
  have hM : ∀ k, 1 ≤ k → k ≤ t → Λ k ≤ M := fun k hk hkt ↦ by
    dsimp only [Λ, M]; simp only [hk, ↓reduceDIte]
    have hsub : Δ_F ≤ Δ k hk := sub_le_sub_right (Finset.le_inf' _ _ fun j hj ↦ Finset.inf'_le _
      (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2.trans hkt⟩)) _
    linarith [div_le_div_of_nonneg_right (by linarith :
      (1 / 2) * μBar * L_h ^ 2 - Δ k hk ≤ (1 / 2) * μBar * L_h ^ 2 - Δ_F) hH.le]
  have halg : (V_s / 2) * (γ ^ t * Φ 1 + ((1 - γ ^ t) / (1 - γ)) * M) = K_1 * γ ^ t +
      (1 - γ ^ t) * (3 * L_F ^ 2 / H + (1 / 2) * μBar * L_h ^ 2 + L_F * ‖xBar‖ - Δ_F) := by
    rw [show 1 - γ = V_s / H by dsimp only [γ]; ring]
    dsimp only [K_1, Φ, M]; field_simp [hVs.ne', hH.ne']; ring
  exact ⟨hγ0, hγ1, hH, hLF, by dsimp only [D_1]; linarith,
    (mul_le_mul_of_nonneg_left (seq_geom_bound_exact hγ0 hγ1 hrec hM) (by positivity)).trans_eq
      halg⟩

/-- **Theorem 4.6 iterate bound** (`eq:IHT:constant:x`, `main.tex:956`). -/
theorem theorem_iht_stepsize_constant_x
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {xBar : EuclideanSpace ℝ (Fin n)} (hBar : IsGlobalSparseMin f h A b s xBar)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) (hθ : 0 < θ) {μBar L_f : ℝ}
    (hμBar : 0 < μBar) (hμ : ∀ i, μ i = μBar) (hgrad : ∀ i, 1 ≤ i → ‖gradF (x i)‖ ≤ L_f)
    {t : ℕ} (ht : 1 ≤ t) :
    let H := ihtStepSize A_s M_s θ μBar; let γ := 1 - V_s / H
    let L_F := compositeLipConst L_f L_h A; let K_1 := (V_s / 2) * ‖x 1 - xBar‖ ^ 2
    let D_1 := 3 * L_F ^ 2 / A_s ^ 2 + (1 / 2) * L_h ^ 2
    ‖x (t + 1) - xBar‖ ^ 2 ≤ (K_1 * γ ^ t + D_1 * μBar + L_F * ‖xBar‖) * (2 / V_s) := by
  intro H γ L_F K_1 D_1
  obtain ⟨hγ0, hγ1, hH, hLF, hD1, hunroll⟩ :=
    const_unroll_bound hA hBar htraj hθ hμBar hμ hgrad ht
  have hΔF_nn : 0 ≤ (Finset.Icc 1 t).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ht⟩⟩
      (fun i ↦ reducedObj f h A b (x i)) - reducedObj f h A b xBar := sub_nonneg.2
    (Finset.le_inf' _ _ fun i hi ↦ hBar.2 (x i) (htraj.x_sparse i (Finset.mem_Icc.1 hi).1))
  have hpos_rhs : 0 ≤ 3 * L_F ^ 2 / H + (1 / 2) * μBar * L_h ^ 2 + L_F * ‖xBar‖ := by
    positivity [hLF, hH.le, hμBar.le]
  have hstep1 := (mul_le_mul_of_nonneg_left (by linarith :
      3 * L_F ^ 2 / H + (1 / 2) * μBar * L_h ^ 2 + L_F * ‖xBar‖ -
        ((Finset.Icc 1 t).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ht⟩⟩
          (fun i ↦ reducedObj f h A b (x i)) - reducedObj f h A b xBar) ≤
        3 * L_F ^ 2 / H + (1 / 2) * μBar * L_h ^ 2 + L_F * ‖xBar‖)
      (sub_nonneg.2 (pow_le_one₀ hγ0 hγ1.le))).trans
    (mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 t)) hpos_rhs)
  have hVs := hA.Vs_pos
  have hVs_bd : (V_s / 2) * ‖x (t + 1) - xBar‖ ^ 2 ≤ K_1 * γ ^ t + D_1 * μBar + L_F * ‖xBar‖ := by
    dsimp only [H, γ, L_F, K_1, D_1] at hunroll hD1 hstep1 ⊢; linarith
  exact ((mul_le_mul_of_nonneg_left hVs_bd (div_nonneg zero_le_two hVs.le)).trans_eq'
    (by field_simp [hVs.ne'])).trans_eq (mul_comm _ _)

/-- **Theorem 4.6 repaired objective bound** (`eq:IHT:constant:F`, `main.tex:953`). -/
theorem theorem_iht_stepsize_constant_F_repaired
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {xBar : EuclideanSpace ℝ (Fin n)} (hBar : IsGlobalSparseMin f h A b s xBar)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) (hθ : 0 < θ) {μBar L_f : ℝ}
    (hμBar : 0 < μBar) (hμ : ∀ i, μ i = μBar) (hgrad : ∀ i, 1 ≤ i → ‖gradF (x i)‖ ≤ L_f)
    {t : ℕ} (ht : 1 ≤ t) :
    let H := ihtStepSize A_s M_s θ μBar; let γ := 1 - V_s / H
    let L_F := compositeLipConst L_f L_h A; let K_1 := (V_s / 2) * ‖x 1 - xBar‖ ^ 2
    let D_1 := 3 * L_F ^ 2 / A_s ^ 2 + (1 / 2) * L_h ^ 2
    let Δ_F := (Finset.Icc 1 t).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ht⟩⟩
      (fun i ↦ reducedObj f h A b (x i)) - reducedObj f h A b xBar
    Δ_F ≤ K_1 * γ ^ t / (1 - γ ^ t) + D_1 * μBar + L_F * ‖xBar‖ ∧
      (Δ_F ≤ 3 * L_F ^ 2 / H + (1 / 2) * μBar * L_h ^ 2 + L_F * ‖xBar‖ →
        Δ_F ≤ K_1 * γ ^ t + D_1 * μBar + L_F * ‖xBar‖) := by
  intro H γ L_F K_1 D_1 Δ_F
  obtain ⟨hγ0, hγ1, _, _, hD1, hunroll⟩ := const_unroll_bound hA hBar htraj hθ hμBar hμ hgrad ht
  have h1γt_pos : 0 < 1 - γ ^ t := sub_pos.2 (pow_lt_one₀ hγ0 hγ1 (by omega))
  have hlhs_nn : 0 ≤ (V_s / 2) * ‖x (t + 1) - xBar‖ ^ 2 := by positivity [hA.Vs_pos.le]
  have hprod : (1 - γ ^ t) * Δ_F ≤ K_1 * γ ^ t +
      (1 - γ ^ t) * (3 * L_F ^ 2 / H + (1 / 2) * μBar * L_h ^ 2 + L_F * ‖xBar‖) := by
    dsimp only [H, γ, L_F, K_1, Δ_F] at *; linarith
  have hdiv : Δ_F ≤ K_1 * γ ^ t / (1 - γ ^ t) +
      (3 * L_F ^ 2 / H + (1 / 2) * μBar * L_h ^ 2 + L_F * ‖xBar‖) :=
    ((le_div_iff₀' h1γt_pos).2 hprod).trans_eq (by field_simp [h1γt_pos.ne'])
  refine ⟨by dsimp only [H, γ, L_F, K_1, D_1, Δ_F] at hD1 hdiv ⊢; linarith, fun hsmall ↦ ?_⟩
  have hle1 := mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 t))
    (by linarith : 0 ≤ 3 * L_F ^ 2 / H + (1 / 2) * μBar * L_h ^ 2 + L_F * ‖xBar‖ - Δ_F)
  dsimp only [H, γ, L_F, K_1, D_1, Δ_F] at *; linarith

private lemma fin2_quad_props (c : EuclideanSpace ℝ (Fin 2)) {α V : ℝ} (hα : 0 ≤ α)
    (hVα : V ≤ α) :
    TauCeti.HasLipschitzGrad α (fun z ↦ α * (‖z - c‖ ^ 2 / 2)) (fun z ↦ α • (z - c)) ∧
      StrongConvexOn Set.univ V (fun z ↦ α * (‖z - c‖ ^ 2 / 2)) := by
  have hfd (z : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun w ↦ α * (‖w - c‖ ^ 2 / 2)) (innerSL ℝ (α • (z - c))) z := by
    have h1 := ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (z - c)).comp z
      ((hasFDerivAt_id z).sub_const c)).const_mul α
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp only [Function.comp_apply, id_eq])).congr_fderiv (by ext w; simp)
  refine ⟨⟨hα, hfd, fun u v ↦ by
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hα]⟩,
    strongConvexOn_iff_convex.2 ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩⟩
  have hsq (p q : ℝ) : (a * p + b * q) ^ 2 ≤ a * p ^ 2 + b * q ^ 2 := by
    have hid : a * p ^ 2 + b * q ^ 2 - (a * p + b * q) ^ 2 = a * b * (p - q) ^ 2 := by
      linear_combination -(a * p ^ 2 + b * q ^ 2) * hab
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p - q))]
  have hid (w : EuclideanSpace ℝ (Fin 2)) : α * (‖w - c‖ ^ 2 / 2) - (V / 2) * ‖w‖ ^ 2 =
      ((α - V) / 2) * (w 0 ^ 2 + w 1 ^ 2) - α * ⟪w, c⟫ + α * ‖c‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
  simp only [smul_eq_mul, hid, PiLp.add_apply, PiLp.smul_apply, inner_add_left,
    real_inner_smul_left]
  have hquad := mul_le_mul_of_nonneg_left (add_le_add (hsq (u 0) (v 0)) (hsq (u 1) (v 1)))
    (div_nonneg (sub_nonneg.2 hVα) zero_le_two)
  have hlin : a * (((α - V) / 2) * (u 0 ^ 2 + u 1 ^ 2) - α * ⟪u, c⟫ + α * ‖c‖ ^ 2 / 2) +
      b * (((α - V) / 2) * (v 0 ^ 2 + v 1 ^ 2) - α * ⟪v, c⟫ + α * ‖c‖ ^ 2 / 2) =
      ((α - V) / 2) * ((a * u 0 ^ 2 + b * v 0 ^ 2) + (a * u 1 ^ 2 + b * v 1 ^ 2)) -
        α * (a * ⟪u, c⟫ + b * ⟪v, c⟫) + α * ‖c‖ ^ 2 / 2 := by
    linear_combination (α * ‖c‖ ^ 2 / 2) * hab
  linarith

/-- **Case-1 Refutation of literal `eq:IHT:constant:F`** (`main.tex:953`). -/
theorem theorem_iht_stepsize_constant_F_literal_refuted :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b xBar : EuclideanSpace ℝ (Fin 2)) (L_f L_h V_s M_s A_s θ μBar : ℝ)
      (μ : ℕ → ℝ) (x y : ℕ → EuclideanSpace ℝ (Fin 2)),
      HasGlobalObjAssumptions f gradF h A L_h V_s M_s A_s ∧
        HasStandingObjAssumptions f gradF h A 2 L_h V_s M_s A_s ∧
        IsGlobalSparseMin f h A b 2 xBar ∧ IsSPGMIHTTraj gradF h A b 2 A_s M_s θ μ x y ∧
        0 < θ ∧ 0 < μBar ∧ (∀ i, μ i = μBar) ∧
        0 ≤ L_f ∧ (∀ i, 1 ≤ i → ‖gradF (x i)‖ ≤ L_f) ∧
        ¬ (reducedObj f h A b (x 1) - reducedObj f h A b xBar ≤
            (V_s / 2) * ‖x 1 - xBar‖ ^ 2 * (1 - V_s / ihtStepSize A_s M_s θ μBar) ^ 1 +
              (3 * compositeLipConst L_f L_h A ^ 2 / A_s ^ 2 + (1 / 2) * L_h ^ 2) * μBar +
              compositeLipConst L_f L_h A * ‖xBar‖) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 100 * (‖z - 0‖ ^ 2 / 2)
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (100 : ℝ) • (z - 0)
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1000 : ℝ) • .id ℝ _
  obtain ⟨hf_lip, hf_sc⟩ :=
    fin2_quad_props 0 (by norm_num : (0 : ℝ) ≤ 100) (by norm_num : (1 : ℝ) ≤ 100)
  have hGlob : HasGlobalObjAssumptions f gradF h A 0 1 100 1000 :=
    ⟨fun z ↦ hasGradientAt_iff_hasFDerivAt.2 (hf_lip.hasFDerivAt z), hf_sc, hf_lip,
      ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [h]⟩, le_rfl, fun _ _ ↦ by simp [h],
      zero_lt_one, by norm_num, by norm_num, fun z ↦ by
        rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000)]⟩
  have hStand := hGlob.toStanding 2
  have hBar : IsGlobalSparseMin f h A 0 2 0 := ⟨by simp, fun z _ ↦ by
    simp only [reducedObj_apply, f, h, sub_zero, norm_zero, zero_pow two_ne_zero, zero_div,
      mul_zero, add_zero]; positivity⟩
  let r₂ : ℝ := 1000001 / 1000101; let μ : ℕ → ℝ := fun _ ↦ 1
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ EuclideanSpace.single 1 (r₂ ^ (t - 1))
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1000 : ℝ) • x t
  have hprox (z : EuclideanSpace ℝ (Fin 2)) : moreauProx h 1 (A z - 0) = (1000 : ℝ) • z := by
    symm; rw [moreauProx_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
        (TauCeti.isProper_coe _) hStand.convex_epigraph_h hStand.lsc_h (Real.toNNReal_pos.2
          zero_lt_one),
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (TauCeti.isProper_coe _)
        hStand.convex_epigraph_h (Real.toNNReal_pos.2 zero_lt_one),
      TauCeti.mem_subdifferential_coe_iff]; intro w; simp [A, h]
  have hH_val : ihtStepSize 1000 100 1 1 = 1000101 := by norm_num [ihtStepSize_apply]
  have hx_step (t : ℕ) (ht : 1 ≤ t) : x (t + 1) = x t - (ihtStepSize 1000 100 1 1)⁻¹ •
      penalizedSmoothGrad gradF A 0 (y t) 1 (x t) := by
    have hres : A (x t) - 0 - y t = 0 := by
      simp only [A, y, smul_apply, ContinuousLinearMap.id_apply, sub_zero, sub_self]
    rw [penalizedSmoothGrad_apply, hres, map_zero, smul_zero, add_zero, hH_val]
    ext i; by_cases hi : i = 1
    · subst hi; simp only [x, gradF, sub_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_eq_same, Nat.add_sub_cancel]
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
      dsimp only [r₂]; ring
    · simp [x, gradF, hi]
  have htraj : IsSPGMIHTTraj gradF h A 0 2 1000 100 1 μ x y :=
    ⟨fun _ ↦ zero_lt_one, fun _ ↦ le_rfl, (l0Norm_le_card _).trans (by simp),
      by simpa [μ] using (hprox (x 1)).symm, fun t ht ↦
      (isSPGMIHTStep_iff_sq (by norm_num [μ, hH_val])).2 ⟨(l0Norm_le_card _).trans (by simp),
        fun z _ ↦ by simp only [μ]; rw [← hx_step t ht, sub_self, norm_zero,
          zero_pow two_ne_zero, mul_zero]; positivity,
        by simpa [μ] using (hprox (x (t + 1))).symm⟩⟩
  have hgrad : ∀ i, 1 ≤ i → ‖gradF (x i)‖ ≤ 100 := fun i _ ↦ by
    have hr_nn : 0 ≤ r₂ := by norm_num [r₂]
    simp only [gradF, sub_zero, x, norm_smul, PiLp.norm_single, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 100), Real.norm_of_nonneg (pow_nonneg hr_nn (i - 1))]
    linarith [pow_le_one₀ hr_nn (by norm_num [r₂] : r₂ ≤ 1) (n := i - 1)]
  refine ⟨f, gradF, h, A, 0, 0, 100, 0, 1, 100, 1000, 1, 1, μ, x, y,
    hGlob, hStand, hBar, htraj, zero_lt_one, zero_lt_one, fun _ ↦ rfl, by norm_num, hgrad, ?_⟩
  have hx1_val : reducedObj f h A 0 (x 1) = 50 := by
    simp only [reducedObj_apply, f, h, x, Nat.sub_self, pow_zero, sub_zero, PiLp.norm_single,
      norm_one, one_pow, add_zero]; norm_num
  have h0_val : reducedObj f h A 0 0 = 0 := by simp [reducedObj_apply, f, h]
  have hx1_norm : ‖x 1 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [sub_zero, show x 1 = EuclideanSpace.single 1 (1 : ℝ) by simp [x], PiLp.norm_single,
      norm_one, one_pow]
  rw [hx1_val, h0_val, hx1_norm, compositeLipConst_def, hH_val]; norm_num

private lemma ihtStepSize_diminishing_eq
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {t₀ : ℝ} (ht₀ : 1 ≤ t₀) (hμ : ∀ k : ℕ, μ k = (A_s ^ 2 / V_s) / ((k : ℝ) + t₀)) (k : ℕ) :
    ihtStepSize A_s M_s θ (μ k) = V_s * ((k : ℝ) + t₀) + M_s + θ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + t₀ :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (zero_lt_one.trans_le ht₀)
  rw [ihtStepSize_apply, hμ k]; field_simp [hA.As_pos.ne', hA.Vs_pos.ne', hk_pos.ne']

/-- **Theorem 4.7 recursion** (`theorem:IHT:stepsize:diminishing`, `main.tex:967-968`). -/
theorem theorem_iht_stepsize_diminishing_rec
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {xBar : EuclideanSpace ℝ (Fin n)} (hBar : IsGlobalSparseMin f h A b s xBar)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) (hθ : 0 < θ) {t₀ L_f : ℝ} (ht₀ : 1 ≤ t₀)
    (hμ : ∀ k : ℕ, μ k = (A_s ^ 2 / V_s) / ((k : ℝ) + t₀)) {t : ℕ} (ht : 1 ≤ t)
    (hgrad : ‖gradF (x t)‖ ≤ L_f) :
    let L'_F := dimCompositeLipConst L_f L_h t₀ A; let H := fun k ↦ ihtStepSize A_s M_s θ (μ k)
    (1 / 2) * (H (t + 1) - V_s) * ‖x (t + 1) - xBar‖ ^ 2 ≤
      (1 / 2) * (H t - V_s) * ‖x t - xBar‖ ^ 2 + 3 * L'_F ^ 2 / (V_s * (t : ℝ)) +
        upsilonTerm f h A b L_f L_h V_s μ xBar x t + L'_F * ‖xBar‖ := by
  intro L'_F H
  have hη : 0 < A_s ^ 2 / V_s := div_pos (sq_pos_of_ne_zero hA.As_pos.ne') hA.Vs_pos
  have hHt1 : H (t + 1) - V_s = H t := by
    dsimp only [H]; rw [ihtStepSize_diminishing_eq hA ht₀ hμ (t + 1),
      ihtStepSize_diminishing_eq hA ht₀ hμ t]; push_cast; ring
  have hc := lemma_iht_bound_c hA hBar htraj hθ ht hgrad
  have hr := lemma_first_bound_c_diminishing hA htraj.toIsProxYSeq hη ht₀ hμ ht hgrad
  have hHt_ge : V_s * (t : ℝ) ≤ H t := by
    dsimp only [H]; rw [ihtStepSize_diminishing_eq hA ht₀ hμ t]
    nlinarith [hA.Vs_pos, ht₀, hA.Ms_nonneg, hθ]
  have hr_sq := div_le_div₀ (by positivity : 0 ≤ 3 * L'_F ^ 2) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hr 2) (by norm_num))
    (mul_pos hA.Vs_pos (Nat.cast_pos.2 ht)) hHt_ge
  have hrx := mul_le_mul_of_nonneg_right hr (norm_nonneg xBar)
  rw [hHt1]; dsimp only [H, L'_F] at hc hr_sq hrx ⊢; linarith

private lemma dim_sum_master (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {xBar : EuclideanSpace ℝ (Fin n)} (hBar : IsGlobalSparseMin f h A b s xBar)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) (hθ : 0 < θ) {t₀ L_f : ℝ} (ht₀ : 1 ≤ t₀)
    (hμ : ∀ k : ℕ, μ k = (A_s ^ 2 / V_s) / ((k : ℝ) + t₀))
    (hgrad : ∀ i, 1 ≤ i → ‖gradF (x i)‖ ≤ L_f) {t : ℕ} (ht : 1 ≤ t) :
    let L'_F := dimCompositeLipConst L_f L_h t₀ A
    let K_2 := (ihtStepSize A_s M_s θ (μ 1) / 2) * ‖x 1 - xBar‖ ^ 2
    let D_2 := 3 * L'_F ^ 2 / V_s + upsilonConst A L_f L_h V_s (A_s ^ 2 / V_s)
    let Δ_F := (Finset.Icc 1 t).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ht⟩⟩
      (fun i ↦ reducedObj f h A b (x i)) - reducedObj f h A b xBar
    (V_s / 2) * ((t : ℝ) + 1) * ‖x (t + 1) - xBar‖ ^ 2 + (t : ℝ) * Δ_F ≤
      K_2 + D_2 * (Real.log t + 1) + (t : ℝ) * L'_F * ‖xBar‖ := by
  intro L'_F K_2 D_2 Δ_F
  have hη : 0 < A_s ^ 2 / V_s := div_pos (sq_pos_of_ne_zero hA.As_pos.ne') hA.Vs_pos
  let Φ : ℕ → ℝ := fun k ↦ (1 / 2) * (ihtStepSize A_s M_s θ (μ k) - V_s) * ‖x k - xBar‖ ^ 2
  have hterm : ∑ k ∈ Finset.Icc 1 t, (Φ (k + 1) - Φ k) ≤ ∑ k ∈ Finset.Icc 1 t,
      ((3 * L'_F ^ 2 / V_s) * (k : ℝ)⁻¹ + upsilonTerm f h A b L_f L_h V_s μ xBar x k +
        L'_F * ‖xBar‖) := Finset.sum_le_sum fun k hk ↦ by
    have hk1 := (Finset.mem_Icc.1 hk).1
    have hrec := theorem_iht_stepsize_diminishing_rec hA hBar htraj hθ ht₀ hμ hk1 (hgrad k hk1)
    have hdiv_eq : 3 * L'_F ^ 2 / (V_s * (k : ℝ)) = (3 * L'_F ^ 2 / V_s) * (k : ℝ)⁻¹ := by ring
    dsimp only [Φ, L'_F] at hrec ⊢; linarith
  have hsum : Φ (t + 1) - Φ 1 ≤ (3 * L'_F ^ 2 / V_s) * ∑ k ∈ Finset.Icc 1 t, (k : ℝ)⁻¹ +
      ∑ k ∈ Finset.Icc 1 t, upsilonTerm f h A b L_f L_h V_s μ xBar x k +
        (t : ℝ) * L'_F * ‖xBar‖ := by
    rw [← neg_sub (Φ 1) (Φ (t + 1)), ← sum_Icc_sub_succ Φ t, ← Finset.sum_neg_distrib]
    refine (Finset.sum_congr rfl fun k _ ↦ by ring).trans_le (hterm.trans_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      show ((Finset.Icc 1 t).card : ℝ) = (t : ℝ) by rw [Nat.card_Icc]; simp]; ring
  have hharm : ∑ k ∈ Finset.Icc 1 t, (k : ℝ)⁻¹ ≤ Real.log t + 1 := by
    have hbd := harmonic_le_one_add_log t
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hbd; linarith
  have hups := lemma_bound_negative_l2_c (f := f) (h := h) (A := A) (b := b) (L_f := L_f)
    (L_h := L_h) (V_s := V_s) (xBar := xBar) (x := x) hη ht₀ hμ
    ((norm_nonneg _).trans (hgrad 1 le_rfl)) hA.Lh_nonneg hA.Vs_pos ht
  have hΦ1 : Φ 1 ≤ K_2 := by
    dsimp only [Φ, K_2]; linarith [show 0 ≤ (1 / 2) * V_s * ‖x 1 - xBar‖ ^ 2 by
      positivity [hA.Vs_pos.le]]
  have hΦT : (V_s / 2) * ((t : ℝ) + 1) * ‖x (t + 1) - xBar‖ ^ 2 ≤ Φ (t + 1) := by
    dsimp only [Φ]; rw [ihtStepSize_diminishing_eq hA ht₀ hμ (t + 1)]
    have hHge : V_s * ((t : ℝ) + 1) ≤ V_s * (((t + 1 : ℕ) : ℝ) + t₀) + M_s + θ - V_s := by
      push_cast; nlinarith [hA.Vs_pos, ht₀, hA.Ms_nonneg, hθ]
    linarith [mul_le_mul_of_nonneg_right hHge
      (by positivity : 0 ≤ (1 / 2) * ‖x (t + 1) - xBar‖ ^ 2)]
  have hharm_mul :=
    mul_le_mul_of_nonneg_left hharm (by positivity [hA.Vs_pos.le] : 0 ≤ 3 * L'_F ^ 2 / V_s)
  dsimp only [D_2, Δ_F] at hups ⊢; linarith

/-- **Theorem 4.7 objective bound** (`eq:IHT:diminishing:F`, `main.tex:970`). -/
theorem theorem_iht_stepsize_diminishing_F
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {xBar : EuclideanSpace ℝ (Fin n)} (hBar : IsGlobalSparseMin f h A b s xBar)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) (hθ : 0 < θ) {t₀ L_f : ℝ} (ht₀ : 1 ≤ t₀)
    (hμ : ∀ k : ℕ, μ k = (A_s ^ 2 / V_s) / ((k : ℝ) + t₀))
    (hgrad : ∀ i, 1 ≤ i → ‖gradF (x i)‖ ≤ L_f) {t : ℕ} (ht : 1 ≤ t) :
    let L'_F := dimCompositeLipConst L_f L_h t₀ A
    let K_2 := (ihtStepSize A_s M_s θ (μ 1) / 2) * ‖x 1 - xBar‖ ^ 2
    let D_2 := 3 * L'_F ^ 2 / V_s + upsilonConst A L_f L_h V_s (A_s ^ 2 / V_s)
    let Δ_F := (Finset.Icc 1 t).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ht⟩⟩
      (fun i ↦ reducedObj f h A b (x i)) - reducedObj f h A b xBar
    Δ_F ≤ K_2 / (t : ℝ) + D_2 * (Real.log t + 1) / (t : ℝ) + L'_F * ‖xBar‖ := by
  intro L'_F K_2 D_2 Δ_F
  have hmaster := dim_sum_master hA hBar htraj hθ ht₀ hμ hgrad ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht
  have hx_nn : 0 ≤ (V_s / 2) * ((t : ℝ) + 1) * ‖x (t + 1) - xBar‖ ^ 2 := by
    positivity [hA.Vs_pos.le]
  have hprod : (t : ℝ) * Δ_F ≤ K_2 + D_2 * (Real.log t + 1) + (t : ℝ) * L'_F * ‖xBar‖ := by
    dsimp only [L'_F, K_2, D_2, Δ_F] at hmaster ⊢; linarith
  exact ((le_div_iff₀' ht_pos).2 hprod).trans_eq (by field_simp [ht_pos.ne'])

/-- **Theorem 4.7 iterate bound** (`eq:IHT:diminishing:x`, `main.tex:973`). -/
theorem theorem_iht_stepsize_diminishing_x
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {xBar : EuclideanSpace ℝ (Fin n)} (hBar : IsGlobalSparseMin f h A b s xBar)
    (htraj : IsSPGMIHTTraj gradF h A b s A_s M_s θ μ x y) (hθ : 0 < θ) {t₀ L_f : ℝ} (ht₀ : 1 ≤ t₀)
    (hμ : ∀ k : ℕ, μ k = (A_s ^ 2 / V_s) / ((k : ℝ) + t₀))
    (hgrad : ∀ i, 1 ≤ i → ‖gradF (x i)‖ ≤ L_f) {t : ℕ} (ht : 1 ≤ t) :
    let L'_F := dimCompositeLipConst L_f L_h t₀ A
    let K_2 := (ihtStepSize A_s M_s θ (μ 1) / 2) * ‖x 1 - xBar‖ ^ 2
    let D_2 := 3 * L'_F ^ 2 / V_s + upsilonConst A L_f L_h V_s (A_s ^ 2 / V_s)
    ‖x (t + 1) - xBar‖ ^ 2 ≤ (K_2 / ((t : ℝ) + 1) + D_2 * (Real.log t + 1) / ((t : ℝ) + 1) +
      L'_F * ‖xBar‖) * (2 / V_s) := by
  intro L'_F K_2 D_2
  have hmaster := dim_sum_master hA hBar htraj hθ ht₀ hμ hgrad ht
  have hLf : 0 ≤ L_f := (norm_nonneg _).trans (hgrad 1 le_rfl)
  have hLF' : 0 ≤ L'_F := by
    dsimp only [L'_F]; rw [dimCompositeLipConst_def]; positivity [hA.Lh_nonneg]
  have hmul : 0 ≤ (t : ℝ) * ((Finset.Icc 1 t).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ht⟩⟩
      (fun i ↦ reducedObj f h A b (x i)) - reducedObj f h A b xBar) := mul_nonneg
    (Nat.cast_nonneg t) (sub_nonneg.2 (Finset.le_inf' _ _ fun i hi ↦
      hBar.2 (x i) (htraj.x_sparse i (Finset.mem_Icc.1 hi).1)))
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hadd : (t : ℝ) * L'_F * ‖xBar‖ ≤ ((t : ℝ) + 1) * L'_F * ‖xBar‖ := by
    nlinarith [mul_nonneg hLF' (norm_nonneg xBar)]
  have hprod : (V_s / 2) * ((t : ℝ) + 1) * ‖x (t + 1) - xBar‖ ^ 2 ≤
      K_2 + D_2 * (Real.log t + 1) + ((t : ℝ) + 1) * L'_F * ‖xBar‖ := by
    dsimp only [L'_F, K_2, D_2] at hmaster ⊢; linarith
  exact ((le_div_iff₀' (by positivity [hA.Vs_pos])).2 hprod).trans_eq
    (by field_simp [hA.Vs_pos.ne', ht1_pos.ne'])

end Trajectories

private lemma fin2_l1_prox_single {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : h = l1Norm)
    (hA : HasStandingObjAssumptions (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ‖z - EuclideanSpace.single 0 (2 : ℝ)‖ ^ 2 / 2)
      (fun z ↦ z - EuclideanSpace.single 0 (2 : ℝ)) h (ContinuousLinearMap.id ℝ _) 1
      (Real.sqrt 2) 1 1 1) {u μVal : ℝ} (hu : 0 ≤ u) (hμ : 0 < μVal) :
    EuclideanSpace.single (0 : Fin 2) (max (u - μVal) 0) =
      moreauProx h μVal (ContinuousLinearMap.id ℝ _ (EuclideanSpace.single 0 u) - 0) := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (max (u - μVal) 0); change v = _
  rw [moreauProx_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe _)
      hA.convex_epigraph_h hA.lsc_h (Real.toNNReal_pos.2 hμ),
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (TauCeti.isProper_coe _)
      hA.convex_epigraph_h (Real.toNNReal_pos.2 hμ), TauCeti.mem_subdifferential_coe_iff]
  intro z; rw [Real.coe_toNNReal μVal hμ.le, ContinuousLinearMap.id_apply, sub_zero,
    innerₗ_apply_apply, PiLp.inner_apply, hh, l1Norm_def, l1Norm_def, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, sub_self, mul_zero, zero_mul, add_zero, abs_zero,
    abs_of_nonneg (le_max_right (u - μVal) 0), RCLike.inner_apply, conj_trivial]
  rcases le_or_gt u μVal with hle | hgt
  · rw [max_eq_right (sub_nonpos.2 hle), sub_zero]
    have hmul : z 0 * (μVal⁻¹ * u) ≤ |z 0| := (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hμ.le) hu)]
      exact mul_le_of_le_one_right (abs_nonneg _) ((inv_mul_le_iff₀ hμ).2 (by simpa using hle))
    linarith [abs_nonneg (z 1)]
  · rw [max_eq_left (sub_nonneg.2 hgt.le), sub_sub_cancel, inv_mul_cancel₀ hμ.ne', one_mul]
    linarith [le_abs_self (z 0), abs_nonneg (z 1)]

private lemma fin2_spgm_iht_traj_witness {μ : ℕ → ℝ} (hμ_pos : ∀ t, 0 < μ t)
    (hμ_anti : ∀ t, μ (t + 1) ≤ μ t) (hratio : ∀ t, μ (t - 1) / μ t ≤ 2) :
    let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z - c‖ ^ 2 / 2
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z - c
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := l1Norm
    let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let xBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ∃ (x y : ℕ → EuclideanSpace ℝ (Fin 2)),
      HasGlobalObjAssumptions f gradF h A (Real.sqrt 2) 1 1 1 ∧
        HasStandingObjAssumptions f gradF h A 1 (Real.sqrt 2) 1 1 1 ∧
        IsGlobalSparseMin f h A 0 1 xBar ∧ xBar ≠ 0 ∧
        IsSPGMIHTTraj gradF h A 0 1 1 1 1 μ x y ∧ (∀ i, 1 ≤ i → ‖gradF (x i)‖ ≤ 2) := by
  intro c f gradF h A xBar
  have hf_quad := fin2_quad_props c zero_le_one le_rfl
  simp only [one_mul, one_smul] at hf_quad; obtain ⟨hf_lip, hf_sc⟩ := hf_quad
  have hh_conv : ConvexOn ℝ Set.univ h := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simp only [h, l1Norm_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    exact (Finset.sum_le_sum fun i _ ↦ abs_add_le _ _).trans_eq (by
      simp only [Finset.sum_add_distrib, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb,
        ← Finset.mul_sum])⟩
  have hh_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin 2), |h y₁ - h y₂| ≤ Real.sqrt 2 * ‖y₁ - y₂‖ := by
    intro y₁ y₂; have h1 := l1Norm_add_le (y₁ - y₂) y₂; have h2 := l1Norm_add_le (y₂ - y₁) y₁
    rw [sub_add_cancel] at h1 h2; rw [← neg_sub y₁ y₂, l1Norm_neg] at h2
    simpa [Fintype.card_fin] using (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩).trans
      (l1Norm_le_sqrt_card_mul_norm (y₁ - y₂))
  have hGlob : HasGlobalObjAssumptions f gradF h A (Real.sqrt 2) 1 1 1 :=
    ⟨fun z ↦ hasGradientAt_iff_hasFDerivAt.2 (hf_lip.hasFDerivAt z), hf_sc, hf_lip, hh_conv,
      Real.sqrt_nonneg 2, hh_lip, zero_lt_one, le_rfl, zero_lt_one, fun z ↦ by simp [A]⟩
  have hStand := hGlob.toStanding 1
  have hxBar_ne : xBar ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0; simp [xBar] at this
  have hmin : IsGlobalSparseMin f h A 0 1 xBar := ⟨(l0Norm_single_of_ne_zero 0 one_ne_zero).le,
    fun z _ ↦ by
      rw [show reducedObj f h A 0 xBar = 3 / 2 by simp [reducedObj_apply, f, h, A, xBar, c,
        EuclideanSpace.real_norm_sq_eq, l1Norm_def, Fin.sum_univ_two]; norm_num]
      simp only [reducedObj_apply, f, h, A, ContinuousLinearMap.id_apply, sub_zero, c,
        EuclideanSpace.real_norm_sq_eq, l1Norm_def, Fin.sum_univ_two, PiLp.sub_apply,
        PiLp.single_apply, ↓reduceIte, Fin.one_eq_zero_iff]
      nlinarith [le_abs_self (z 0), abs_nonneg (z 1), sq_nonneg (z 0 - 1), sq_nonneg (z 1)]⟩
  let u : ℕ → ℝ := Nat.rec 0 fun t ut ↦
    ut - (1 / μ t + 2)⁻¹ * ((ut - 2) + (μ t)⁻¹ * (ut - max (ut - μ (t - 1)) 0))
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ EuclideanSpace.single 0 (u t)
  let y : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ EuclideanSpace.single 0 (max (u t - μ (t - 1)) 0)
  have hu_bd (t : ℕ) : 0 ≤ u t ∧ u t ≤ 2 := by
    induction t with
    | zero => exact ⟨le_rfl, by norm_num [u]⟩
    | succ k ih =>
      have hι : 0 < (1 / μ k + 2)⁻¹ ∧ (1 / μ k + 2)⁻¹ ≤ 1 :=
        ⟨inv_pos.2 (by linarith [div_pos zero_lt_one (hμ_pos k)]),
          inv_le_one_of_one_le₀ (by linarith [div_pos zero_lt_one (hμ_pos k)])⟩
      have hpen0 : 0 ≤ (μ k)⁻¹ * (u k - max (u k - μ (k - 1)) 0) := mul_nonneg
        (inv_nonneg.2 (hμ_pos k).le)
        (sub_nonneg.2 (max_le (sub_le_self _ (hμ_pos (k - 1)).le) ih.1))
      have hpen2 : (μ k)⁻¹ * (u k - max (u k - μ (k - 1)) 0) ≤ 2 :=
        (mul_le_mul_of_nonneg_left (by linarith [le_max_left (u k - μ (k - 1)) 0])
          (inv_nonneg.2 (hμ_pos k).le)).trans
          ((by ring : (μ k)⁻¹ * μ (k - 1) = μ (k - 1) / μ k).le.trans (hratio k))
      dsimp only [u]; constructor <;> nlinarith [ih.1, ih.2, hι.1, hι.2, hpen0, hpen2]
  have hy_eq (t : ℕ) : y t = moreauProx h (μ (t - 1)) (A (x t) - 0) :=
    fin2_l1_prox_single rfl hStand (hu_bd t).1 (hμ_pos (t - 1))
  have hx_step (t : ℕ) : x (t + 1) = x t - (ihtStepSize 1 1 1 (μ t))⁻¹ •
      penalizedSmoothGrad gradF A 0 (y t) (μ t) (x t) := by
    ext i; fin_cases i
    · have hu1 : u (t + 1) = u t - (1 / μ t + 2)⁻¹ *
          ((u t - 2) + (μ t)⁻¹ * (u t - max (u t - μ (t - 1)) 0)) := rfl
      simp only [x, y, ihtStepSize_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        penalizedSmoothGrad_apply, gradF, A, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.adjoint_id, PiLp.add_apply, sub_zero, c, PiLp.single_apply,
        Fin.reduceFinMk, Fin.isValue, ↓reduceIte, one_div, one_pow]; rw [hu1]; ring
    · simp [x, y, penalizedSmoothGrad_apply, gradF, A, c, ContinuousLinearMap.adjoint_id]
  have hl0_single (a : ℝ) : l0Norm (EuclideanSpace.single (0 : Fin 2) a) ≤ 1 := by
    by_cases ha : a = 0
    · rw [ha, show (EuclideanSpace.single (0 : Fin 2) (0 : ℝ)) = 0 by ext i; simp]; simp
    · exact (l0Norm_single_of_ne_zero 0 ha).le
  refine ⟨x, y, hGlob, hStand, hmin, hxBar_ne, ⟨hμ_pos, hμ_anti, hl0_single (u 1),
    by simpa using hy_eq 1, fun t _ ↦ (isSPGMIHTStep_iff_sq (by
      rw [ihtStepSize_apply]; linarith [div_pos one_pos (hμ_pos t)])).2
      ⟨hl0_single (u (t + 1)), fun z _ ↦ by
        rw [← hx_step t, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity,
        by simpa using hy_eq (t + 1)⟩⟩, fun k _ ↦ ?_⟩
  rw [show gradF (x k) = EuclideanSpace.single (0 : Fin 2) (u k - 2) by
    ext i; fin_cases i <;> simp [gradF, x, c], PiLp.norm_single, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hu_bd k).1], by linarith [(hu_bd k).2]⟩

/-- Unconditional joint-hypothesis witness on `n = m = 2, s = 1` with `xBar ≠ 0`. -/
theorem spgm_iht_joint_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b xBar : EuclideanSpace ℝ (Fin 2)) (L_f L_h V_s M_s A_s θ μBar t₀ : ℝ),
      HasGlobalObjAssumptions f gradF h A L_h V_s M_s A_s ∧
        HasStandingObjAssumptions f gradF h A 1 L_h V_s M_s A_s ∧
        IsGlobalSparseMin f h A b 1 xBar ∧ xBar ≠ 0 ∧
        0 < θ ∧ 0 < μBar ∧ 1 ≤ t₀ ∧ 0 ≤ L_f ∧
        (∃ (x y : ℕ → EuclideanSpace ℝ (Fin 2)),
          IsSPGMIHTTraj gradF h A b 1 A_s M_s θ (fun _ ↦ μBar) x y ∧
            (∀ i, 1 ≤ i → ‖gradF (x i)‖ ≤ L_f)) ∧
        (∃ (μ : ℕ → ℝ) (x y : ℕ → EuclideanSpace ℝ (Fin 2)),
          (∀ t : ℕ, μ t = (A_s ^ 2 / V_s) / ((t : ℝ) + t₀)) ∧
            IsSPGMIHTTraj gradF h A b 1 A_s M_s θ μ x y ∧
            (∀ i, 1 ≤ i → ‖gradF (x i)‖ ≤ L_f)) := by
  let μ₁ : ℕ → ℝ := fun _ ↦ 1; let μ₂ : ℕ → ℝ := fun t ↦ (1 : ℝ) / ((t : ℝ) + 1)
  obtain ⟨x₁, y₁, hGlob, hStand, hmin, hxBar_ne, htraj₁, hgrad₁⟩ := fin2_spgm_iht_traj_witness
    (μ := μ₁) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num [μ₁])
  obtain ⟨x₂, y₂, _, _, _, _, htraj₂, hgrad₂⟩ := fin2_spgm_iht_traj_witness
    (μ := μ₂) (fun t ↦ div_pos one_pos (by positivity))
    (fun t ↦ one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
    (fun t ↦ by
      cases t with
      | zero => norm_num [μ₂]
      | succ k =>
        simp only [μ₂, Nat.add_sub_cancel]; push_cast
        rw [div_le_iff₀ (div_pos one_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 + 1))]
        field_simp; linarith)
  refine ⟨_, _, _, _, 0, _, 2, Real.sqrt 2, 1, 1, 1, 1, 1, 1, hGlob, hStand, hmin, hxBar_ne,
    zero_lt_one, zero_lt_one, le_rfl, by norm_num, ⟨x₁, y₁, htraj₁, hgrad₁⟩,
    ⟨μ₂, x₂, y₂, fun t ↦ by norm_num [μ₂], htraj₂, hgrad₂⟩⟩

end Papers.arxiv_2104_13782
