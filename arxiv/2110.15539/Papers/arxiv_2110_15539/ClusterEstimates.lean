module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.Distances
public import «Papers».arxiv_2110_15539.EpidemicRelaxation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# Cluster Diameter Functional, Lemma 2.1, and Finite-Time Collision Impossibility

Formalizes the cluster-diameter collision analysis of Section 2.3 (`\label{sec:2.3}`,
`\eqref{B-8-0-0}`–`\eqref{B-12}`, Lemma `\ref{L2.1}`, and the finite-time collision contradiction)
of Ha, Park, and Yang (`arXiv:2110.15539v1`), together with sharpness counterexamples for the
omitted coupling constants `κ₂, κ₃` in Lemma 2.1(i) and for `0 < κ₃` in Theorem 2.2.

## Main declarations

- `Papers.arxiv_2110_15539.clusterDiamSq`, `Papers.arxiv_2110_15539.clusterDiam`
- `Papers.arxiv_2110_15539.termI11`, `Papers.arxiv_2110_15539.termI12`,
  `Papers.arxiv_2110_15539.termI13`, `Papers.arxiv_2110_15539.termI14`
- `Papers.arxiv_2110_15539.hasDerivAt_clusterDiamSq`,
  `Papers.arxiv_2110_15539.termI11_eq`, `Papers.arxiv_2110_15539.termI13_eq`
- `Papers.arxiv_2110_15539.lemma_2_1`,
  `Papers.arxiv_2110_15539.counterexample_lemma_2_1_missing_kappa`
- `Papers.arxiv_2110_15539.no_finite_time_collision`,
  `Papers.arxiv_2110_15539.not_isSIRFlockSolution_of_kappa3_zero_kappa2_pos`,
  `Papers.arxiv_2110_15539.counterexample_theorem_2_2_zero_kappa3`
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

/-! ### Cluster Diameter Functional (`\eqref{B-8-0-0}`) -/

/-- Squared cluster diameter functional `χ_C^2 = ∑_{i, j ∈ C} ‖x_i - x_j‖^2` (`\eqref{B-8-0-0}`). -/
noncomputable def clusterDiamSq {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (C : Finset (Fin N)) : ℝ := ∑ i ∈ C, ∑ j ∈ C, ‖x i - x j‖ ^ 2

/-- Definitional unfolding of `clusterDiamSq`. -/
lemma clusterDiamSq_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) :
    clusterDiamSq x C = ∑ i ∈ C, ∑ j ∈ C, ‖x i - x j‖ ^ 2 := by rfl

/-- Cluster diameter functional `χ_C = √(∑_{i, j ∈ C} ‖x_i - x_j‖^2)` (`\eqref{B-8-0-0}`). -/
noncomputable def clusterDiam {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (C : Finset (Fin N)) : ℝ := Real.sqrt (clusterDiamSq x C)

/-- Definitional unfolding of `clusterDiam`. -/
lemma clusterDiam_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) :
    clusterDiam x C = Real.sqrt (clusterDiamSq x C) := by rfl

lemma clusterDiamSq_nonneg {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) :
    0 ≤ clusterDiamSq x C := by
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma clusterDiam_nonneg {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) :
    0 ≤ clusterDiam x C := by exact Real.sqrt_nonneg _

lemma sq_clusterDiam {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) :
    clusterDiam x C ^ 2 = clusterDiamSq x C := by exact Real.sq_sqrt (clusterDiamSq_nonneg x C)

lemma norm_sub_sq_le_clusterDiamSq {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {C : Finset (Fin N)} {i j : Fin N} (hi : i ∈ C) (hj : j ∈ C) :
    ‖x i - x j‖ ^ 2 ≤ clusterDiamSq x C := by
  refine (Finset.single_le_sum (f := fun k ↦ ‖x i - x k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hj).trans ?_
  exact Finset.single_le_sum (f := fun m ↦ ∑ k ∈ C, ‖x m - x k‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hi

lemma norm_sub_le_clusterDiam {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {C : Finset (Fin N)} {i j : Fin N} (hi : i ∈ C) (hj : j ∈ C) :
    ‖x i - x j‖ ≤ clusterDiam x C := by
  exact Real.le_sqrt_of_sq_le (norm_sub_sq_le_clusterDiamSq x hi hj)

lemma clusterDiamSq_eq_zero_iff {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {C : Finset (Fin N)} : clusterDiamSq x C = 0 ↔ ∀ i ∈ C, ∀ j ∈ C, x i = x j := by
  refine ⟨fun h0 i hi j hj ↦ ?_, fun heq ↦ Finset.sum_eq_zero fun i hi ↦
    Finset.sum_eq_zero fun j hj ↦ by rw [heq i hi j hj, sub_self, norm_zero, zero_pow two_ne_zero]⟩
  have hsq0 := le_antisymm ((norm_sub_sq_le_clusterDiamSq x hi hj).trans_eq h0) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

lemma clusterDiamSq_pos_of_ne {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {C : Finset (Fin N)} {p q : Fin N} (hp : p ∈ C) (hq : q ∈ C) (hne : x p ≠ x q) :
    0 < clusterDiamSq x C := by
  exact (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).trans_le
    (norm_sub_sq_le_clusterDiamSq x hp hq)

private lemma continuousOn_clusterDiamSq {N d : ℕ} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {s : Set ℝ} (hx : ContinuousOn x s) (C : Finset (Fin N)) :
    ContinuousOn (fun t ↦ clusterDiamSq (x t) C) s := by
  have hc : ∀ u : Finset (Fin N × Fin N),
      ContinuousOn (fun t ↦ ∑ e ∈ u, ‖x t e.1 - x t e.2‖ ^ 2) s :=
    fun u ↦ Finset.induction_on u (by simp [continuousOn_const]) fun a u ha ih ↦ by
      simp_rw [Finset.sum_insert ha]
      exact ((((continuous_apply a.1).comp_continuousOn hx).sub
        ((continuous_apply a.2).comp_continuousOn hx)).norm.pow 2).add ih
  simpa only [clusterDiamSq_def, Finset.sum_product] using hc (C ×ˢ C)

/-- Discrete Cauchy–Schwarz inequality `∑_{i, j ∈ C} ‖x_i - x_j‖ ≤ |C| χ_C` (`SIR.tex` line 440). -/
lemma sum_norm_sub_le_card_mul_clusterDiam {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (C : Finset (Fin N)) : (∑ i ∈ C, ∑ j ∈ C, ‖x i - x j‖) ≤ (C.card : ℝ) * clusterDiam x C := by
  let S := C ×ˢ C
  let f : Fin N × Fin N → ℝ := fun e ↦ ‖x e.1 - x e.2‖
  have hdiff_nn : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2) =
      2 * (S.card : ℝ) * (∑ a ∈ S, f a ^ 2) - 2 * (∑ a ∈ S, f a) ^ 2 := by
    have h1 : ∀ a : Fin N × Fin N, (∑ b ∈ S, (f a - f b) ^ 2) =
        (S.card : ℝ) * f a ^ 2 - 2 * f a * (∑ b ∈ S, f b) + ∑ b ∈ S, f b ^ 2 := fun a ↦ by
      rw [Finset.sum_congr rfl fun b _ ↦ show (f a - f b) ^ 2 = (f a ^ 2 - 2 * f a * f b) + f b ^ 2
        by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]; ring
  have hcs_S : (∑ a ∈ S, f a) ^ 2 ≤ (S.card : ℝ) * ∑ a ∈ S, f a ^ 2 := by linarith
  rw [Finset.sum_product, Finset.sum_product,
    show (S.card : ℝ) = (C.card : ℝ) ^ 2 by rw [Finset.card_product, Nat.cast_mul, sq]] at hcs_S
  change (∑ i ∈ C, ∑ j ∈ C, ‖x i - x j‖) ^ 2 ≤ (C.card : ℝ) ^ 2 * clusterDiamSq x C at hcs_S
  rw [← sq_clusterDiam, ← mul_pow] at hcs_S
  nlinarith [Finset.sum_nonneg fun i (_ : i ∈ C) ↦
    Finset.sum_nonneg fun j (_ : j ∈ C) ↦ norm_nonneg (x i - x j),
    mul_nonneg (Nat.cast_nonneg C.card) (clusterDiam_nonneg x C)]

/-! ### Decomposition of `(d/dt) χ_C^2` (`\eqref{B-8-0}`) -/

/-- Intra-cluster attractive term `ℐ_{11}` in `\eqref{B-8-0}` (`SIR.tex` lines 377–379). -/
noncomputable def termI11 {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) : ℝ :=
  2 * ∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j,
    (P.κ₂ / N) • ∑ k ∈ C.erase i,
      (attrWeight P.ε_a (W i) (W k) * ‖x k - x i‖ ^ (-P.α)) • (x k - x i) -
    (P.κ₂ / N) • ∑ k ∈ C.erase j,
      (attrWeight P.ε_a (W j) (W k) * ‖x k - x j‖ ^ (-P.α)) • (x k - x j)⟫

lemma termI11_def {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) :
    termI11 P W x C = 2 * ∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j,
      (P.κ₂ / N) • ∑ k ∈ C.erase i,
        (attrWeight P.ε_a (W i) (W k) * ‖x k - x i‖ ^ (-P.α)) • (x k - x i) -
      (P.κ₂ / N) • ∑ k ∈ C.erase j,
        (attrWeight P.ε_a (W j) (W k) * ‖x k - x j‖ ^ (-P.α)) • (x k - x j)⟫ := by rfl

/-- Cluster–remainder attractive term `ℐ_{12}` in `\eqref{B-8-0}` (`SIR.tex` lines 380–381). -/
noncomputable def termI12 {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) : ℝ :=
  2 * ∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j,
    (P.κ₂ / N) • ∑ k ∈ Finset.univ \ C,
      (attrWeight P.ε_a (W i) (W k) * ‖x k - x i‖ ^ (-P.α)) • (x k - x i) -
    (P.κ₂ / N) • ∑ k ∈ Finset.univ \ C,
      (attrWeight P.ε_a (W j) (W k) * ‖x k - x j‖ ^ (-P.α)) • (x k - x j)⟫

lemma termI12_def {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) :
    termI12 P W x C = 2 * ∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j,
      (P.κ₂ / N) • ∑ k ∈ Finset.univ \ C,
        (attrWeight P.ε_a (W i) (W k) * ‖x k - x i‖ ^ (-P.α)) • (x k - x i) -
      (P.κ₂ / N) • ∑ k ∈ Finset.univ \ C,
        (attrWeight P.ε_a (W j) (W k) * ‖x k - x j‖ ^ (-P.α)) • (x k - x j)⟫ := by rfl

/-- Intra-cluster repulsive term `ℐ_{13}` in `\eqref{B-8-0}` (`SIR.tex` lines 382–383). -/
noncomputable def termI13 {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) : ℝ :=
  -(2 * ∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j,
    (P.κ₃ / N) • ∑ k ∈ C.erase i,
      (repWeight P.ε_r (W i) (W k) * ‖x k - x i‖ ^ (-P.β)) • (x k - x i) -
    (P.κ₃ / N) • ∑ k ∈ C.erase j,
      (repWeight P.ε_r (W j) (W k) * ‖x k - x j‖ ^ (-P.β)) • (x k - x j)⟫)

lemma termI13_def {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) :
    termI13 P W x C = -(2 * ∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j,
      (P.κ₃ / N) • ∑ k ∈ C.erase i,
        (repWeight P.ε_r (W i) (W k) * ‖x k - x i‖ ^ (-P.β)) • (x k - x i) -
      (P.κ₃ / N) • ∑ k ∈ C.erase j,
        (repWeight P.ε_r (W j) (W k) * ‖x k - x j‖ ^ (-P.β)) • (x k - x j)⟫) := by rfl

/-- Cluster–remainder repulsive term `ℐ_{14}` in `\eqref{B-8-0}` (`SIR.tex` lines 384–385). -/
noncomputable def termI14 {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) : ℝ :=
  -(2 * ∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j,
    (P.κ₃ / N) • ∑ k ∈ Finset.univ \ C,
      (repWeight P.ε_r (W i) (W k) * ‖x k - x i‖ ^ (-P.β)) • (x k - x i) -
    (P.κ₃ / N) • ∑ k ∈ Finset.univ \ C,
      (repWeight P.ε_r (W j) (W k) * ‖x k - x j‖ ^ (-P.β)) • (x k - x j)⟫)

lemma termI14_def {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) :
    termI14 P W x C = -(2 * ∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j,
      (P.κ₃ / N) • ∑ k ∈ Finset.univ \ C,
        (repWeight P.ε_r (W i) (W k) * ‖x k - x i‖ ^ (-P.β)) • (x k - x i) -
      (P.κ₃ / N) • ∑ k ∈ Finset.univ \ C,
        (repWeight P.ε_r (W j) (W k) * ‖x k - x j‖ ^ (-P.β)) • (x k - x j)⟫) := by rfl

private lemma sum_univ_erase_eq_add_sdiff {N : ℕ} {E : Type*} [AddCommMonoid E]
    {C : Finset (Fin N)} {i : Fin N} (hi : i ∈ C) (g : Fin N → E) :
    (∑ k ∈ Finset.univ.erase i, g k) = (∑ k ∈ C.erase i, g k) + ∑ k ∈ Finset.univ \ C, g k := by
  have hunion : Finset.univ.erase i = C.erase i ∪ (Finset.univ \ C) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff,
      true_and]
    exact ⟨fun hne ↦ if hk : k ∈ C then Or.inl ⟨hne, hk⟩ else Or.inr hk,
      fun h ↦ h.elim And.left fun hkC hki ↦ hkC (hki ▸ hi)⟩
  rw [hunion, Finset.sum_union <| Finset.disjoint_left.mpr fun _ hk1 hk2 ↦
    (Finset.mem_sdiff.mp hk2).2 (Finset.mem_of_mem_erase hk1)]

/-- Algebraic four-part decomposition `\eqref{B-8-0}` of
`2 ∑_{i, j ∈ C} ⟪x_i - x_j, posDeriv_i - posDeriv_j⟫`. -/
lemma two_mul_sum_inner_posDeriv_eq {N d : ℕ} (P : FlockInteraction N)
    (W : Fin N → SIRCompartment) (x : Fin N → EuclideanSpace ℝ (Fin d)) (C : Finset (Fin N)) :
    (∑ i ∈ C, ∑ j ∈ C, 2 * ⟪x i - x j, posDeriv P W x i - posDeriv P W x j⟫) =
      termI11 P W x C + termI12 P W x C + termI13 P W x C + termI14 P W x C := by
  let aC : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ (P.κ₂ / N) • ∑ k ∈ C.erase i,
    (attrWeight P.ε_a (W i) (W k) * ‖x k - x i‖ ^ (-P.α)) • (x k - x i)
  let aR : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ (P.κ₂ / N) • ∑ k ∈ Finset.univ \ C,
    (attrWeight P.ε_a (W i) (W k) * ‖x k - x i‖ ^ (-P.α)) • (x k - x i)
  let bC : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ (P.κ₃ / N) • ∑ k ∈ C.erase i,
    (repWeight P.ε_r (W i) (W k) * ‖x k - x i‖ ^ (-P.β)) • (x k - x i)
  let cR : Fin N → EuclideanSpace ℝ (Fin d) := fun m ↦ (P.κ₃ / N) • ∑ k ∈ Finset.univ \ C,
    (repWeight P.ε_r (W m) (W k) * ‖x k - x m‖ ^ (-P.β)) • (x k - x m)
  have hpos : ∀ m ∈ C, posDeriv P W x m = (aC m + aR m) - (bC m + cR m) := fun m hm ↦ by
    rw [posDeriv_eq_sub, sum_univ_erase_eq_add_sdiff hm, sum_univ_erase_eq_add_sdiff hm,
      smul_add, smul_add]
  have hterm : ∀ i ∈ C, ∀ j ∈ C, 2 * ⟪x i - x j, posDeriv P W x i - posDeriv P W x j⟫ =
      ((2 * ⟪x i - x j, aC i - aC j⟫ + 2 * ⟪x i - x j, aR i - aR j⟫) -
        2 * ⟪x i - x j, bC i - bC j⟫) - 2 * ⟪x i - x j, cR i - cR j⟫ := fun i hi j hj ↦ by
    rw [hpos i hi, hpos j hj, show ((aC i + aR i) - (bC i + cR i)) -
        ((aC j + aR j) - (bC j + cR j)) = (((aC i - aC j) + (aR i - aR j)) -
          (bC i - bC j)) - (cR i - cR j) by abel,
      inner_sub_right, inner_sub_right, inner_add_right]; ring
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    termI11_def, termI12_def, termI13_def, termI14_def, aC, aR, bC, cR]; ring

/-- **Cluster diameter derivative decomposition (`\eqref{B-8-0}`)**: along any differentiable
spatial trajectory satisfying `x_i'(t) = posDeriv P (W t) (x t) i`, `s ↦ clusterDiamSq (x s) C`
has derivative `ℐ_{11} + ℐ_{12} + ℐ_{13} + ℐ_{14}` at `t`. -/
theorem hasDerivAt_clusterDiamSq {N d : ℕ} (P : FlockInteraction N)
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (C : Finset (Fin N)) {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) t) :
    HasDerivAt (fun s ↦ clusterDiamSq (x s) C)
      (termI11 P (W t) (x t) C + termI12 P (W t) (x t) C +
        termI13 P (W t) (x t) C + termI14 P (W t) (x t) C) t := by
  exact (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    ((hx i).sub (hx j)).norm_sq).congr_deriv (two_mul_sum_inner_posDeriv_eq P (W t) (x t) C)

/-! ### Identities `\eqref{B-9}`, `\eqref{B-10}`, Lemma 2.1, and Missing-`κ` Counterexample -/

private lemma two_mul_sum_inner_cluster_eq {N d : ℕ} (K : Fin N → Fin N → ℝ)
    (hsym : ∀ i k, K i k = K k i) (c γ : ℝ) {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {C : Finset (Fin N)} (hx : ∀ i ∈ C, ∀ k ∈ C, i ≠ k → x i ≠ x k) :
    let F : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
      c • ∑ k ∈ C.erase i, (K i k * ‖x k - x i‖ ^ (-γ)) • (x k - x i)
    (2 * ∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j, F i - F j⟫) =
      -(2 * c * (C.card : ℝ)) * ∑ i ∈ C, ∑ k ∈ C.erase i, K i k * ‖x k - x i‖ ^ (2 - γ) := by
  intro F
  have hflip : (∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j, F j⟫) = -(∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j, F i⟫) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      show ⟪x i - x j, F j⟫ = -⟪x j - x i, F j⟫ by rw [← inner_neg_left, neg_sub]]
    simp only [Finset.sum_neg_distrib]
  have hfour : (2 * ∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j, F i - F j⟫) =
      2 * ∑ j ∈ C, (2 * ∑ i ∈ C, ⟪x i - x j, F i⟫) := by
    simp_rw [inner_sub_right, Finset.sum_sub_distrib, hflip, ← Finset.mul_sum]
    rw [Finset.sum_comm]; ring
  have hj_eq : ∀ j ∈ C, 2 * (∑ i ∈ C, ⟪x i - x j, F i⟫) =
      -(c * ∑ i ∈ C, ∑ k ∈ C.erase i, K i k * ‖x k - x i‖ ^ (2 - γ)) := fun j _ ↦ by
    let g : Fin N → Fin N → ℝ := fun i k ↦
      if k = i then 0 else K i k * ‖x k - x i‖ ^ (-γ) * ⟪x i - x j, x k - x i⟫
    have hFi : ∀ i ∈ C, ⟪x i - x j, F i⟫ = c * ∑ k ∈ C, g i k := fun i hi ↦ by
      dsimp only [F, g]
      rw [inner_smul_right, inner_sum, ← Finset.add_sum_erase C _ hi]
      simp only [↓reduceIte, zero_add]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [inner_smul_right]; simp only [Finset.ne_of_mem_erase hk, ↓reduceIte, mul_assoc]
    rw [Finset.sum_congr rfl hFi, ← Finset.mul_sum]
    have hpair : 2 * (∑ i ∈ C, ∑ k ∈ C, g i k) = ∑ i ∈ C, ∑ k ∈ C, (g i k + g k i) := by
      rw [show 2 * (∑ i ∈ C, ∑ k ∈ C, g i k) =
        (∑ i ∈ C, ∑ k ∈ C, g i k) + ∑ k ∈ C, ∑ i ∈ C, g i k by rw [Finset.sum_comm]; ring]
      simp_rw [← Finset.sum_add_distrib]
    have hsym_sum : ∀ i ∈ C, ∀ k ∈ C,
        g i k + g k i = if k = i then 0 else -(K i k * ‖x k - x i‖ ^ (2 - γ)) := fun i hi k hk ↦ by
      by_cases hki : k = i
      · simp only [g, hki, ↓reduceIte, add_zero]
      · simp only [g, hki, Ne.symm hki, ↓reduceIte]
        rw [hsym k i, norm_sub_rev (x i) (x k)]
        have hinn : ⟪x i - x j, x k - x i⟫ + ⟪x k - x j, x i - x k⟫ = -‖x k - x i‖ ^ 2 := by
          rw [show x i - x k = -(x k - x i) by abel, inner_neg_right, ← sub_eq_add_neg,
            ← inner_sub_left, show (x i - x j) - (x k - x j) = -(x k - x i) by abel,
            inner_neg_left, real_inner_self_eq_norm_sq]
        have hpos : 0 < ‖x k - x i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx k hk i hi hki))
        have hrpow : ‖x k - x i‖ ^ (-γ) * ‖x k - x i‖ ^ 2 = ‖x k - x i‖ ^ (2 - γ) := by
          rw [← Real.rpow_two, ← Real.rpow_add hpos, show -γ + 2 = 2 - γ by ring]
        rw [← mul_add, hinn, show K i k * ‖x k - x i‖ ^ (-γ) * -‖x k - x i‖ ^ 2 =
          -(K i k * (‖x k - x i‖ ^ (-γ) * ‖x k - x i‖ ^ 2)) by ring, hrpow]
    have hsum_eval : (∑ i ∈ C, ∑ k ∈ C, (g i k + g k i)) =
        -(∑ i ∈ C, ∑ k ∈ C.erase i, K i k * ‖x k - x i‖ ^ (2 - γ)) := by
      rw [show (∑ i ∈ C, ∑ k ∈ C, (g i k + g k i)) =
          ∑ i ∈ C, ∑ k ∈ C.erase i, -(K i k * ‖x k - x i‖ ^ (2 - γ)) from
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.sum_congr rfl fun k hk ↦ hsym_sum i hi k hk, ← Finset.add_sum_erase C _ hi]
          simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun k hk ↦ by
            simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]]
      simp only [Finset.sum_neg_distrib]
    rw [← mul_assoc, mul_comm 2 c, mul_assoc, hpair, hsum_eval]; ring
  rw [hfour, Finset.sum_congr rfl hj_eq, Finset.sum_const, nsmul_eq_mul]; ring

/-- **Identity `\eqref{B-9}`**: exact pairwise-power form of `ℐ_{11}` on a non-collisional
configuration. -/
theorem termI11_eq {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (C : Finset (Fin N)) (hx : IsNoncollisional x) :
    termI11 P W x C = -(2 * P.κ₂ * C.card / N) *
      ∑ i ∈ C, ∑ k ∈ C.erase i, attrWeight P.ε_a (W i) (W k) * ‖x k - x i‖ ^ (2 - P.α) := by
  have h := two_mul_sum_inner_cluster_eq (fun i k ↦ attrWeight P.ε_a (W i) (W k))
    (fun i k ↦ attrWeight_comm P.ε_a (W i) (W k)) (P.κ₂ / N) P.α (C := C)
    (fun i _ k _ hik ↦ isNoncollisional_iff.mp hx i k hik)
  dsimp only at h; rw [termI11_def, h]; ring

/-- **Identity `\eqref{B-10}`**: exact pairwise-power form of `ℐ_{13}` on a non-collisional
configuration. -/
theorem termI13_eq {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (C : Finset (Fin N)) (hx : IsNoncollisional x) :
    termI13 P W x C = (2 * P.κ₃ * C.card / N) *
      ∑ i ∈ C, ∑ k ∈ C.erase i, repWeight P.ε_r (W i) (W k) * ‖x k - x i‖ ^ (2 - P.β) := by
  have h := two_mul_sum_inner_cluster_eq (fun i k ↦ repWeight P.ε_r (W i) (W k))
    (fun i k ↦ repWeight_comm P.ε_r (W i) (W k)) (P.κ₃ / N) P.β (C := C)
    (fun i _ k _ hik ↦ isNoncollisional_iff.mp hx i k hik)
  dsimp only at h; rw [termI13_def, h]; ring

private lemma abs_two_mul_sum_inner_sdiff_le {N d : ℕ} (K : Fin N → Fin N → ℝ)
    {M c γ δ : ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)} {C : Finset (Fin N)}
    (hK : ∀ i ∈ C, ∀ k ∈ Finset.univ \ C, 0 ≤ K i k ∧ K i k ≤ M)
    (hc : 0 ≤ c) (hγ : 1 ≤ γ) (hδ_pos : 0 < δ)
    (hδ : ∀ i ∈ C, ∀ k ∈ Finset.univ \ C, δ ≤ ‖x i - x k‖) :
    let G : Fin N → EuclideanSpace ℝ (Fin d) := fun m ↦
      c • ∑ k ∈ Finset.univ \ C, (K m k * ‖x k - x m‖ ^ (-γ)) • (x k - x m)
    |2 * ∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j, G i - G j⟫| ≤
      4 * c * ((Finset.univ \ C).card : ℝ) * (M / δ ^ (γ - 1)) *
        ((C.card : ℝ) * clusterDiam x C) := by
  intro G
  let R := Finset.univ \ C
  have hδ_pow_pos : 0 < δ ^ (γ - 1) := Real.rpow_pos_of_pos hδ_pos (γ - 1)
  have hG_le : ∀ m ∈ C, ‖G m‖ ≤ c * (R.card : ℝ) * (M / δ ^ (γ - 1)) := fun m hm ↦ by
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le R _) hc).trans ?_
    have hterm : ∀ k ∈ R,
        ‖(K m k * ‖x k - x m‖ ^ (-γ)) • (x k - x m)‖ ≤ M / δ ^ (γ - 1) := fun k hk ↦ by
      have hdist : δ ≤ ‖x k - x m‖ := by rw [norm_sub_rev]; exact hδ m hm k hk
      have hd_pos : 0 < ‖x k - x m‖ := hδ_pos.trans_le hdist
      have hKmk := hK m hm k hk
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hKmk.1 (Real.rpow_nonneg hd_pos.le _)), mul_assoc]
      have hrpow_eq : ‖x k - x m‖ ^ (-γ) * ‖x k - x m‖ = (‖x k - x m‖ ^ (γ - 1))⁻¹ := by
        calc ‖x k - x m‖ ^ (-γ) * ‖x k - x m‖
            = ‖x k - x m‖ ^ (-γ) * ‖x k - x m‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (‖x k - x m‖ ^ (γ - 1))⁻¹ := by
              rw [← Real.rpow_add hd_pos, show -γ + 1 = -(γ - 1) by ring, Real.rpow_neg hd_pos.le]
      rw [hrpow_eq, div_eq_mul_inv]
      exact mul_le_mul hKmk.2
        (inv_anti₀ hδ_pow_pos (Real.rpow_le_rpow hδ_pos.le hdist (sub_nonneg.mpr hγ)))
        (inv_nonneg.mpr (Real.rpow_nonneg hd_pos.le _)) (hKmk.1.trans hKmk.2)
    have hsum_le := (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum_le hc).trans_eq (mul_assoc _ _ _).symm
  by_cases hC : C.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hC
    have hB_nn : 0 ≤ 4 * c * (R.card : ℝ) * (M / δ ^ (γ - 1)) := by
      linarith [(norm_nonneg (G m₀)).trans (hG_le m₀ hm₀)]
    have hij : ∀ i ∈ C, ∀ j ∈ C, |⟪x i - x j, G i - G j⟫| ≤
        (2 * c * (R.card : ℝ) * (M / δ ^ (γ - 1))) * ‖x i - x j‖ := fun i hi j hj ↦ by
      have hsub : ‖G i - G j‖ ≤ 2 * c * (R.card : ℝ) * (M / δ ^ (γ - 1)) := by
        linarith [norm_sub_le (G i) (G j), hG_le i hi, hG_le j hj]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hsub (norm_nonneg _)).trans_eq (mul_comm _ _))
    have habs_sum : |∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j, G i - G j⟫| ≤
        (2 * c * (R.card : ℝ) * (M / δ ^ (γ - 1))) * ∑ i ∈ C, ∑ j ∈ C, ‖x i - x j‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i hi ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ hij i hi j hj)).trans_eq
          (by simp_rw [← Finset.mul_sum])
    rw [abs_mul, abs_of_pos two_pos]
    exact (by linarith [mul_le_mul_of_nonneg_left habs_sum zero_le_two] :
      2 * |∑ i ∈ C, ∑ j ∈ C, ⟪x i - x j, G i - G j⟫| ≤
        (4 * c * (R.card : ℝ) * (M / δ ^ (γ - 1))) * ∑ i ∈ C, ∑ j ∈ C, ‖x i - x j‖).trans
      (mul_le_mul_of_nonneg_left (sum_norm_sub_le_card_mul_clusterDiam x C) hB_nn)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC]; simp

/-- **Lemma 2.1**: lower bounds on `ℐ_{11} + ℐ_{13}` (with `P.κ₂, P.κ₃` restored
per `\eqref{B-9}`–`\eqref{B-10}`) and on `ℐ_{12} + ℐ_{14}` whenever `C` and `Finset.univ \ C` are
separated by `δ > 0`. -/
theorem lemma_2_1 {N d : ℕ} (P : FlockInteraction N) {W : Fin N → SIRCompartment}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (C : Finset (Fin N))
    (hW : ∀ i, W i ∈ epidemicSimplex) (hx : IsNoncollisional x) :
    (-(2 * P.κ₂ * P.Ma * C.card / N) *
          (∑ i ∈ C, ∑ k ∈ C.erase i, ‖x k - x i‖ ^ (2 - P.α)) +
        (2 * P.κ₃ * P.ε_r * C.card / N) *
          (∑ i ∈ C, ∑ k ∈ C.erase i, ‖x k - x i‖ ^ (2 - P.β)) ≤
      termI11 P W x C + termI13 P W x C) ∧
    (∀ δ : ℝ, 0 < δ → (∀ i ∈ C, ∀ k ∈ Finset.univ \ C, δ ≤ ‖x i - x k‖) →
      -(4 * ((Finset.univ \ C).card : ℝ) * C.card / N) *
          (P.κ₂ * P.Ma / δ ^ (P.α - 1) + P.κ₃ * P.Mr / δ ^ (P.β - 1)) * clusterDiam x C ≤
        termI12 P W x C + termI14 P W x C) := by
  have ha_ub : ∀ i k : Fin N, attrWeight P.ε_a (W i) (W k) ≤ P.Ma := fun i k ↦ by
    rw [FlockInteraction.Ma_def]; exact (attrWeight_mem_Icc (hW i) (hW k)).2
  have hr_ub : ∀ i k : Fin N, repWeight P.ε_r (W i) (W k) ≤ P.Mr := fun i k ↦ by
    rw [FlockInteraction.Mr_def]; exact (repWeight_mem_Icc (hW i) (hW k)).2
  refine ⟨?_, fun δ hδ_pos hδ ↦ ?_⟩
  · rw [termI11_eq P W C hx, termI13_eq P W C hx]
    let Sa := ∑ i ∈ C, ∑ k ∈ C.erase i, ‖x k - x i‖ ^ (2 - P.α)
    let Sr := ∑ i ∈ C, ∑ k ∈ C.erase i, ‖x k - x i‖ ^ (2 - P.β)
    have ha_le : (∑ i ∈ C, ∑ k ∈ C.erase i,
        attrWeight P.ε_a (W i) (W k) * ‖x k - x i‖ ^ (2 - P.α)) ≤ P.Ma * Sa := by
      simp_rw [Sa, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (ha_ub i k) (Real.rpow_nonneg (norm_nonneg _) _)
    have hr_ge : P.ε_r * Sr ≤
        ∑ i ∈ C, ∑ k ∈ C.erase i, repWeight P.ε_r (W i) (W k) * ‖x k - x i‖ ^ (2 - P.β) := by
      simp_rw [Sr, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (repWeight_mem_Icc (hW i) (hW k)).1
          (Real.rpow_nonneg (norm_nonneg _) _)
    have hc2 : 0 ≤ 2 * P.κ₂ * (C.card : ℝ) / (N : ℝ) := by have := P.hκ₂; positivity
    have hc3 : 0 ≤ 2 * P.κ₃ * (C.card : ℝ) / (N : ℝ) := by have := P.hκ₃; positivity
    linarith [mul_le_mul_of_nonneg_left ha_le hc2, mul_le_mul_of_nonneg_left hr_ge hc3,
      show (2 * P.κ₂ * (C.card : ℝ) / (N : ℝ)) * (P.Ma * Sa) =
        (2 * P.κ₂ * P.Ma * (C.card : ℝ) / (N : ℝ)) * Sa by ring,
      show (2 * P.κ₃ * (C.card : ℝ) / (N : ℝ)) * (P.ε_r * Sr) =
        (2 * P.κ₃ * P.ε_r * (C.card : ℝ) / (N : ℝ)) * Sr by ring]
  · have h12_abs := abs_two_mul_sum_inner_sdiff_le
      (fun i k ↦ attrWeight P.ε_a (W i) (W k)) (M := P.Ma) (c := P.κ₂ / N) (γ := P.α) (C := C)
      (fun i _ k _ ↦ ⟨P.hε_a.le.trans (attrWeight_mem_Icc (hW i) (hW k)).1, ha_ub i k⟩)
      (div_nonneg P.hκ₂ (Nat.cast_nonneg _)) P.hα hδ_pos hδ
    have h14_abs := abs_two_mul_sum_inner_sdiff_le
      (fun i k ↦ repWeight P.ε_r (W i) (W k)) (M := P.Mr) (c := P.κ₃ / N) (γ := P.β) (C := C)
      (fun i _ k _ ↦ ⟨P.hε_r.le.trans (repWeight_mem_Icc (hW i) (hW k)).1, hr_ub i k⟩)
      (div_nonneg P.hκ₃ (Nat.cast_nonneg _)) P.one_lt_β.le hδ_pos hδ
    dsimp only at h12_abs h14_abs; rw [← termI12_def] at h12_abs
    have h12 := (neg_le_neg h12_abs).trans (neg_abs_le _)
    have h14 : -(4 * (P.κ₃ / (N : ℝ)) * ((Finset.univ \ C).card : ℝ) * (P.Mr / δ ^ (P.β - 1)) *
        ((C.card : ℝ) * clusterDiam x C)) ≤ termI14 P W x C := by
      rw [termI14_def]; exact (neg_le_neg h14_abs).trans (neg_le_neg (le_abs_self _))
    linarith [show -(4 * ((Finset.univ \ C).card : ℝ) * (C.card : ℝ) / (N : ℝ)) *
        (P.κ₂ * P.Ma / δ ^ (P.α - 1) + P.κ₃ * P.Mr / δ ^ (P.β - 1)) * clusterDiam x C =
        -(4 * (P.κ₂ / (N : ℝ)) * ((Finset.univ \ C).card : ℝ) * (P.Ma / δ ^ (P.α - 1)) *
          ((C.card : ℝ) * clusterDiam x C)) +
        -(4 * (P.κ₃ / (N : ℝ)) * ((Finset.univ \ C).card : ℝ) * (P.Mr / δ ^ (P.β - 1)) *
          ((C.card : ℝ) * clusterDiam x C)) by ring]

private noncomputable def twoPointPos : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ if i = 0 then 0 else EuclideanSpace.single 0 1

private def allSusceptible : Fin 2 → SIRCompartment := fun _ ↦ (1, 0, 0)

private lemma allSusceptible_mem (i : Fin 2) : allSusceptible i ∈ epidemicSimplex := by
  rw [mem_epidemicSimplex_iff]; norm_num [allSusceptible]

private lemma sum_fin2_erase (g : Fin 2 → Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ k ∈ Finset.univ.erase i, g i k) = g 0 1 + g 1 0 := by
  rw [Fin.sum_univ_two, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
    Finset.sum_singleton, Finset.sum_singleton]

private lemma twoPointPos_props :
    IsNoncollisional twoPointPos ∧ ‖twoPointPos 1 - twoPointPos 0‖ = 1 ∧
      ‖twoPointPos 0 - twoPointPos 1‖ = 1 := by
  have hn01 : ‖twoPointPos 1 - twoPointPos 0‖ = 1 := by
    change ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - 0‖ = 1
    rw [sub_zero]; exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hn10 : ‖twoPointPos 0 - twoPointPos 1‖ = 1 := by rw [norm_sub_rev, hn01]
  refine ⟨isNoncollisional_iff.mpr fun i j hij heq ↦ ?_, hn01, hn10⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (dsimp at heq; rw [heq, sub_self, norm_zero] at hn01 hn10; linarith)

/-- **Counterexample to the literal `\label{L2.1}(i)` display omitting `κ₂, κ₃`**: for `N = 2`,
`d = 1`, `C = Finset.univ`, `P.κ₂ = 2`, `P.κ₃ = 1`, `P.α = 1`, `P.β = 2`, `W_i = (1, 0, 0) ∈
epidemicSimplex`, and unit-separated particles, `ℐ_{11} + ℐ_{13} = -12` whereas the display
omitting `κ₂, κ₃` evaluates to `-4`. -/
theorem counterexample_lemma_2_1_missing_kappa :
    ∃ (P : FlockInteraction 2) (W : Fin 2 → SIRCompartment)
      (x : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      let C : Finset (Fin 2) := Finset.univ
      P.κ₂ = 2 ∧ P.κ₃ = 1 ∧ P.α = 1 ∧ P.β = 2 ∧
      (∀ i, W i ∈ epidemicSimplex) ∧ IsNoncollisional x ∧
      termI11 P W x C + termI13 P W x C <
        -(2 * P.Ma * C.card / (2 : ℝ)) *
            (∑ i ∈ C, ∑ k ∈ C.erase i, ‖x k - x i‖ ^ (2 - P.α)) +
          (2 * P.ε_r * C.card / (2 : ℝ)) *
            (∑ i ∈ C, ∑ k ∈ C.erase i, ‖x k - x i‖ ^ (2 - P.β)) := by
  let P : FlockInteraction 2 :=
    { hN := le_rfl, α := 1, β := 2, hα := le_rfl, hαβ := one_lt_two, L := 1, hL := one_pos,
      γ := 1, hγ := zero_le_one, ε_a := 1, hε_a := one_pos, ε_r := 1, hε_r := one_pos,
      κ₁ := 1, hκ₁ := zero_le_one, κ₂ := 2, hκ₂ := zero_le_two, κ₃ := 1, hκ₃ := zero_le_one,
      b := fun _ ↦ 1, hb := fun _ ↦ one_pos }
  obtain ⟨hx_nc, hn01, hn10⟩ := twoPointPos_props
  refine ⟨P, allSusceptible, twoPointPos, rfl, rfl, rfl, rfl, allSusceptible_mem, hx_nc, ?_⟩
  rw [termI11_eq P allSusceptible Finset.univ hx_nc, termI13_eq P allSusceptible Finset.univ hx_nc,
    FlockInteraction.Ma_def]
  simp_rw [sum_fin2_erase, attrWeight_def, similarityKernel_def, repWeight_def, hn01, hn10,
    Real.one_rpow]
  dsimp only [P, allSusceptible]; norm_num [Finset.card_univ]

/-! ### Section 2.3: Finite-Time Collision Impossibility and Zero-`κ₃` Counterexample -/

/-- **No finite-time collision (`\label{sec:2.3}`, `SIR.tex` lines 447–481)**: if `0 < P.κ₃` and a
continuous spatial trajectory `x` on `[0, t₀]` (`0 < t₀`) is non-collisional on `[0, t₀)` and
satisfies `x_i'(t) = posDeriv P (W t) (x t) i` on `(0, t₀)` with `W t i ∈ epidemicSimplex` on
`[0, t₀)`, then `x t₀` is also non-collisional. -/
theorem no_finite_time_collision {N d : ℕ} (P : FlockInteraction N)
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hκ₃ : 0 < P.κ₃) (ht₀ : 0 < t₀) (hx_cont : ContinuousOn x (Icc 0 t₀))
    (hW_simp : ∀ t ∈ Ico 0 t₀, ∀ i, W t i ∈ epidemicSimplex)
    (hx_nc : ∀ t ∈ Ico 0 t₀, IsNoncollisional (x t))
    (hx_deriv : ∀ t ∈ Ioo 0 t₀, ∀ i, HasDerivAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) t) :
    IsNoncollisional (x t₀) := by
  by_contra hcoll
  rw [isNoncollisional_iff] at hcoll; push Not at hcoll
  obtain ⟨p, q, hpq, hpq_eq⟩ := hcoll
  let C : Finset (Fin N) := Finset.univ.filter fun i ↦ x t₀ i = x t₀ p
  let R : Finset (Fin N) := Finset.univ \ C
  have hpC : p ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩
  have hqC : q ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq_eq.symm⟩
  have hC_pos : 0 < (C.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, hpC⟩)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two P.hN)
  have hχ_t₀ : clusterDiamSq (x t₀) C = 0 := clusterDiamSq_eq_zero_iff.mpr fun i hi j hj ↦
    (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  have hχ_pos : ∀ t ∈ Ico 0 t₀, 0 < clusterDiamSq (x t) C := fun t ht ↦
    clusterDiamSq_pos_of_ne hpC hqC (isNoncollisional_iff.mp (hx_nc t ht) p q hpq)
  have hχSq_cont : ContinuousOn (fun s ↦ clusterDiamSq (x s) C) (Icc 0 t₀) :=
    continuousOn_clusterDiamSq hx_cont C
  have ht₀_mem : t₀ ∈ Icc 0 t₀ := ⟨ht₀.le, le_rfl⟩
  have hχ_lim : Tendsto (fun s ↦ clusterDiam (x s) C) (𝓝[Icc 0 t₀] t₀) (𝓝 0) := by
    have hc := Real.continuous_sqrt.continuousAt.tendsto.comp (hχSq_cont t₀ ht₀_mem).tendsto
    rwa [hχ_t₀, Real.sqrt_zero] at hc
  have hex_δ : ∃ δ > 0, ∀ᶠ s in 𝓝[Icc 0 t₀] t₀, ∀ i ∈ C, ∀ k ∈ R, δ ≤ ‖x s i - x s k‖ := by
    by_cases hR : R.Nonempty
    · let d₀ : ℝ := R.inf' hR fun k ↦ ‖x t₀ p - x t₀ k‖
      have hd₀ : 0 < d₀ := (Finset.lt_inf'_iff hR).mpr fun k hk ↦ norm_pos_iff.mpr <|
        sub_ne_zero.mpr fun h ↦ (Finset.mem_sdiff.mp hk).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h.symm⟩)
      refine ⟨d₀ / 2, half_pos hd₀, ((hx_cont t₀ ht₀_mem).tendsto.eventually
        (Metric.ball_mem_nhds (x t₀) (by linarith : 0 < d₀ / 4))).mono fun s hs i hi k hk ↦ ?_⟩
      have hdi : ‖x s i - x t₀ i‖ < d₀ / 4 := by
        simpa only [dist_eq_norm] using (dist_le_pi_dist (x s) (x t₀) i).trans_lt hs
      have hdk : ‖x s k - x t₀ k‖ < d₀ / 4 := by
        simpa only [dist_eq_norm] using (dist_le_pi_dist (x s) (x t₀) k).trans_lt hs
      have hd₀_le : d₀ ≤ ‖x t₀ i - x t₀ k‖ := by
        rw [(Finset.mem_filter.mp hi).2]; exact Finset.inf'_le (fun m ↦ ‖x t₀ p - x t₀ m‖) hk
      have h1 := norm_add_le (x t₀ i - x s i) (x s i - x s k)
      have h2 := norm_add_le ((x t₀ i - x s i) + (x s i - x s k)) (x s k - x t₀ k)
      rw [show (x t₀ i - x s i) + (x s i - x s k) + (x s k - x t₀ k) = x t₀ i - x t₀ k by abel]
        at h2
      rw [norm_sub_rev (x t₀ i) (x s i)] at h1; linarith
    · refine ⟨1, one_pos, Eventually.of_forall fun _ _ _ k hk ↦ ?_⟩
      exact False.elim (Finset.notMem_empty k (Finset.not_nonempty_iff_eq_empty.mp hR ▸ hk))
  obtain ⟨δ, hδ_pos, hev_δ⟩ := hex_δ
  let c₁ : ℝ := 2 * P.κ₂ * P.Ma * C.card / N
  let c₂ : ℝ := 2 * P.κ₃ * P.ε_r * C.card / N
  let c₃ : ℝ := (4 * (R.card : ℝ) * C.card / N) *
    (P.κ₂ * P.Ma / δ ^ (P.α - 1) + P.κ₃ * P.Mr / δ ^ (P.β - 1))
  have hc₁_nn : 0 ≤ c₁ := by have := P.hκ₂; have := P.Ma_pos; positivity
  have hc₂_pos : 0 < c₂ := by have := P.hε_r; positivity
  have hc₃_nn : 0 ≤ c₃ := by
    have := P.hκ₂; have := P.hκ₃; have := P.Ma_pos; have := P.Mr_pos; positivity
  have hrpow_lim : ∀ (a e : ℝ), 0 < e →
      Tendsto (fun s ↦ a * clusterDiam (x s) C ^ e) (𝓝[Icc 0 t₀] t₀) (𝓝 0) := fun a e he ↦ by
    have hr : Tendsto (fun s ↦ clusterDiam (x s) C ^ e) (𝓝[Icc 0 t₀] t₀) (𝓝 (0 ^ e)) :=
      (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp hχ_lim
    rw [Real.zero_rpow he.ne'] at hr
    have hm : Tendsto (fun s ↦ a * clusterDiam (x s) C ^ e) (𝓝[Icc 0 t₀] t₀) (𝓝 (a * 0)) :=
      hr.const_mul a
    rwa [mul_zero] at hm
  have hev_all := hev_δ.and <|
    ((hrpow_lim c₁ (P.β - P.α) P.β_sub_α_pos).eventually
      (Iio_mem_nhds (by linarith : 0 < c₂ / 4))).and <|
    ((hrpow_lim c₃ (P.β - 1) (sub_pos.mpr P.one_lt_β)).eventually
      (Iio_mem_nhds (by linarith : 0 < c₂ / 4))).and <|
      hχ_lim.eventually (Iio_mem_nhds one_pos)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_all
  obtain ⟨r, hr_pos, hr_sub⟩ := hev_all
  let εs : ℝ := min (r / 2) (t₀ / 2)
  have hεs_pos : 0 < εs := lt_min (half_pos hr_pos) (half_pos ht₀)
  let t₁ : ℝ := t₀ - εs
  have ht₁_pos : 0 < t₁ := by linarith [show εs ≤ t₀ / 2 from min_le_right _ _]
  have ht₁_lt : t₁ < t₀ := sub_lt_self t₀ hεs_pos
  have hderiv_gt : ∀ s ∈ Ioo t₁ t₀, ∃ d_s : ℝ,
      HasDerivAt (fun u ↦ clusterDiamSq (x u) C) d_s s ∧
        (c₂ / 2) * clusterDiamSq (x s) C < d_s := fun s hs ↦ by
    have hs_oo : s ∈ Ioo 0 t₀ := ⟨ht₁_pos.trans hs.1, hs.2⟩
    have hs_co : s ∈ Ico 0 t₀ := ⟨hs_oo.1.le, hs_oo.2⟩
    have hs_ball : s ∈ Metric.ball t₀ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
      have h1 : t₀ - s < εs := by dsimp only [t₁] at hs; linarith [hs.1]
      exact h1.trans_le ((min_le_left _ _).trans_lt (half_lt_self hr_pos)).le
    obtain ⟨hs_δ, hs_b1, hs_b2, hs_lt1⟩ := hr_sub ⟨hs_ball, hs_oo.1.le, hs_oo.2.le⟩
    have hs_ne := isNoncollisional_iff.mp (hx_nc s hs_co)
    have hL21 := lemma_2_1 P C (hW_simp s hs_co) (hx_nc s hs_co)
    let χ := clusterDiam (x s) C
    let Sβ : ℝ := ∑ i ∈ C, ∑ k ∈ C.erase i, ‖x s k - x s i‖ ^ (2 - P.β)
    have hd : ∀ i ∈ C, ∀ k ∈ C.erase i, 0 < ‖x s k - x s i‖ ∧ ‖x s k - x s i‖ ≤ χ :=
      fun i hi k hk ↦ ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (hs_ne k i (Finset.ne_of_mem_erase hk))),
        norm_sub_le_clusterDiam (x s) (Finset.mem_of_mem_erase hk) hi⟩
    have hSβ_pos : 0 < Sβ :=
      (Real.rpow_pos_of_pos (hd p hpC q (Finset.mem_erase.mpr ⟨hpq.symm, hqC⟩)).1 _).trans_le <|
        (Finset.single_le_sum (f := fun k ↦ ‖x s k - x s p‖ ^ (2 - P.β))
          (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_erase.mpr ⟨hpq.symm, hqC⟩)).trans
          (Finset.single_le_sum (f := fun i ↦ ∑ k ∈ C.erase i, ‖x s k - x s i‖ ^ (2 - P.β))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hpC)
    have hχSq_er : clusterDiamSq (x s) C = ∑ i ∈ C, ∑ k ∈ C.erase i, ‖x s k - x s i‖ ^ 2 := by
      rw [clusterDiamSq_def]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.add_sum_erase C _ hi, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_sub_rev]
    have hB12_1 : c₁ * (∑ i ∈ C, ∑ k ∈ C.erase i, ‖x s k - x s i‖ ^ (2 - P.α)) <
        (c₂ / 4) * Sβ := by
      refine (?_ : _ ≤ (c₁ * χ ^ (P.β - P.α)) * Sβ).trans_lt (mul_lt_mul_of_pos_right hs_b1 hSβ_pos)
      simp_rw [Sβ, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun k hk ↦ ?_
      rw [show 2 - P.α = (P.β - P.α) + (2 - P.β) by ring, Real.rpow_add (hd i hi k hk).1,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hd i hi k hk).1.le (hd i hi k hk).2 P.β_sub_α_pos.le) hc₁_nn)
        (Real.rpow_pos_of_pos (hd i hi k hk).1 _).le
    have hB12_2 : c₃ * χ < (c₂ / 4) * Sβ := by
      have hχ_s_pos : 0 < χ := Real.sqrt_pos.mpr (hχ_pos s hs_co)
      have hsq_le : χ ^ 2 ≤ χ ^ P.β * Sβ := by
        rw [sq_clusterDiam, hχSq_er]; simp_rw [Sβ, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun k hk ↦ ?_
        conv_lhs =>
          rw [← Real.rpow_two, show (2 : ℝ) = P.β + (2 - P.β) by ring,
            Real.rpow_add (hd i hi k hk).1]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hd i hi k hk).1.le (hd i hi k hk).2 P.β_pos.le)
          (Real.rpow_pos_of_pos (hd i hi k hk).1 _).le
      have hpow_split : χ ^ P.β = χ * χ ^ (P.β - 1) := by
        conv_lhs => rw [show P.β = 1 + (P.β - 1) by ring, Real.rpow_add hχ_s_pos, Real.rpow_one]
      have hχ_le : χ ≤ χ ^ (P.β - 1) * Sβ :=
        le_of_mul_le_mul_left (by rw [← sq]; linarith [hsq_le, show χ ^ P.β * Sβ =
          χ * (χ ^ (P.β - 1) * Sβ) by rw [hpow_split, mul_assoc]]) hχ_s_pos
      exact (by linarith [mul_le_mul_of_nonneg_left hχ_le hc₃_nn] :
        c₃ * χ ≤ (c₃ * χ ^ (P.β - 1)) * Sβ).trans_lt (mul_lt_mul_of_pos_right hs_b2 hSβ_pos)
    have hχSq_le_Sβ : clusterDiamSq (x s) C ≤ Sβ := by
      rw [hχSq_er]; refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun k hk ↦ ?_
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge (hd i hi k hk).1 ((hd i hi k hk).2.trans hs_lt1.le)
        (by linarith [P.β_pos])
    refine ⟨_, hasDerivAt_clusterDiamSq P C (hx_deriv s hs_oo), ?_⟩
    have hp1 := hL21.1; have hp2 := hL21.2 δ hδ_pos hs_δ
    have hmul := mul_le_mul_of_nonneg_left hχSq_le_Sβ (show 0 ≤ c₂ / 2 by linarith)
    dsimp only [c₁, c₂, c₃, R, Sβ, χ] at hp1 hp2 hB12_1 hB12_2 hmul ⊢; linarith
  let g : ℝ → ℝ := fun s ↦ Real.exp (-(c₂ / 2) * s) * clusterDiamSq (x s) C
  have hg_cont : ContinuousOn g (Icc t₁ t₀) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hχSq_cont.mono fun s hs ↦ ⟨ht₁_pos.le.trans hs.1, hs.2⟩)
  have hg_d : ∀ s ∈ Ioo t₁ t₀, ∃ g' : ℝ, HasDerivAt g g' s ∧ 0 ≤ g' := fun s hs ↦ by
    obtain ⟨d_s, hhd, hgt⟩ := hderiv_gt s hs
    have hexp_d : HasDerivAt (fun u ↦ Real.exp (-(c₂ / 2) * u))
        (-(c₂ / 2) * Real.exp (-(c₂ / 2) * s)) s :=
      (((hasDerivAt_id s).const_mul (-(c₂ / 2))).exp).congr_deriv (by dsimp only [id]; ring)
    exact ⟨_, (hexp_d.mul hhd).congr_deriv (by ring),
      mul_nonneg (Real.exp_pos _).le (sub_pos.mpr hgt).le⟩
  have hg_mono : MonotoneOn g (Icc t₁ t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₀) hg_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hg_d s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Icc] at hs; obtain ⟨g', hg', hnn⟩ := hg_d s hs; rwa [hg'.deriv])
  have hg_le : g t₁ ≤ g t₀ := hg_mono ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
  have hg_t₁_pos : 0 < g t₁ := mul_pos (Real.exp_pos _) (hχ_pos t₁ ⟨ht₁_pos.le, ht₁_lt⟩)
  have hg_t₀_zero : g t₀ = 0 := by simp only [g, hχ_t₀, mul_zero]
  linarith

/-- **Collision collapse under pure attraction (`P.κ₃ = 0 < P.κ₂`)**: when `P.κ₃ = 0` and
`0 < P.κ₂`, the full-system quadratic diameter `clusterDiamSq (x t) Finset.univ` collapses to `0`
in finite time, so no global non-collisional classical solution `(W, x)` exists on `[0, ∞)`. -/
theorem not_isSIRFlockSolution_of_kappa3_zero_kappa2_pos {N d : ℕ} {P : FlockInteraction N}
    (hκ₃ : P.κ₃ = 0) (hκ₂ : 0 < P.κ₂) {W₀ : Fin N → SIRCompartment}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {W : ℝ → Fin N → SIRCompartment}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} :
    ¬ IsSIRFlockSolution P W₀ x₀ W x := by
  intro hSol
  let C : Finset (Fin N) := Finset.univ
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two P.hN)
  let p : Fin N := ⟨0, lt_of_lt_of_le zero_lt_two P.hN⟩
  let q : Fin N := ⟨1, lt_of_lt_of_le one_lt_two P.hN⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  have hχ_pos : ∀ t ≥ (0 : ℝ), 0 < clusterDiamSq (x t) C := fun t ht ↦
    clusterDiamSq_pos_of_ne (Finset.mem_univ p) (Finset.mem_univ q)
      (isNoncollisional_iff.mp (hSol.noncollisional ht) p q hpq)
  have hχSq_cont : ∀ T ≥ (0 : ℝ), ContinuousOn (fun s ↦ clusterDiamSq (x s) C) (Icc 0 T) :=
    fun _ _ ↦ continuousOn_clusterDiamSq (hSol.continuousOn_x.mono Icc_subset_Ici_self) C
  have hderiv : ∀ t > (0 : ℝ), ∃ d_t : ℝ, HasDerivAt (fun s ↦ clusterDiamSq (x s) C) d_t t ∧
      d_t ≤ -(2 * P.κ₂ * P.ε_a) *
        ∑ i ∈ C, ∑ k ∈ C.erase i, ‖x t k - x t i‖ ^ (2 - P.α) := fun t ht ↦ by
    have hd := hasDerivAt_clusterDiamSq P C (fun i ↦ hSol.hasDerivAt_x ht i)
    have h12 : termI12 P (W t) (x t) C = 0 := by simp [termI12_def, C]
    have h14 : termI14 P (W t) (x t) C = 0 := by simp [termI14_def, C]
    have h13 : termI13 P (W t) (x t) C = 0 := by simp [termI13_def, hκ₃]
    rw [h12, h13, h14, add_zero, add_zero, add_zero] at hd
    refine ⟨_, hd, ?_⟩
    rw [termI11_eq P (W t) C (hSol.noncollisional ht.le)]
    have hcoef : 2 * P.κ₂ * (C.card : ℝ) / (N : ℝ) = 2 * P.κ₂ := by
      simp only [C, Finset.card_univ, Fintype.card_fin]; field_simp [hN_pos.ne']
    have hsum_lb : P.ε_a * (∑ i ∈ C, ∑ k ∈ C.erase i, ‖x t k - x t i‖ ^ (2 - P.α)) ≤
        ∑ i ∈ C, ∑ k ∈ C.erase i,
          attrWeight P.ε_a (W t i) (W t k) * ‖x t k - x t i‖ ^ (2 - P.α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
        (attrWeight_mem_Icc (hSol.mem_simplex ht.le i) (hSol.mem_simplex ht.le k)).1
        (Real.rpow_nonneg (norm_nonneg _) _)
    rw [hcoef]
    nlinarith [hsum_lb]
  by_cases hα : 2 ≤ P.α
  · have hχ_anti : ∀ t ≥ (0 : ℝ), clusterDiamSq (x t) C ≤ clusterDiamSq (x 0) C := fun t ht ↦ by
      have ha : AntitoneOn (fun s ↦ clusterDiamSq (x s) C) (Icc 0 t) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hχSq_cont t ht)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hderiv s hs.1).choose_spec.1.differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            obtain ⟨d_s, hd_s, hle⟩ := hderiv s hs.1
            rw [hd_s.deriv]
            have hsn : 0 ≤ ∑ i ∈ C, ∑ k ∈ C.erase i, ‖x s k - x s i‖ ^ (2 - P.α) :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Real.rpow_nonneg (norm_nonneg _) _
            exact hle.trans (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (by have := P.hε_a; positivity)) hsn))
      exact ha ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    let D₀ : ℝ := clusterDiamSq (x 0) C
    have hD₀_pos : 0 < D₀ := hχ_pos 0 le_rfl
    let c : ℝ := 2 * P.κ₂ * P.ε_a * Real.sqrt D₀ ^ (2 - P.α)
    have hc_pos : 0 < c := by
      have hε := P.hε_a; have hsq := Real.sqrt_pos.mpr hD₀_pos; positivity
    let T : ℝ := D₀ / c + 1
    have hT_pos : 0 < T := by positivity
    let f : ℝ → ℝ := fun s ↦ clusterDiamSq (x s) C + c * s
    have hf_anti : AntitoneOn f (Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        ((hχSq_cont T hT_pos.le).add (continuousOn_const.mul continuousOn_id))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hc_d : HasDerivAt (fun u : ℝ ↦ c * u) c s := by
            simpa using (hasDerivAt_id s).const_mul c
          exact ((hderiv s hs.1).choose_spec.1.fun_add
            hc_d).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          obtain ⟨d_s, hd_s, hle⟩ := hderiv s hs.1
          have hc_d : HasDerivAt (fun u : ℝ ↦ c * u) c s := by
            simpa using (hasDerivAt_id s).const_mul c
          rw [(hd_s.fun_add hc_d).deriv]
          have hqp_pos : 0 < ‖x s q - x s p‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (isNoncollisional_iff.mp (hSol.noncollisional hs.1.le)
              q p hpq.symm))
          have hqp_le : ‖x s q - x s p‖ ≤ Real.sqrt D₀ :=
            Real.le_sqrt_of_sq_le ((norm_sub_sq_le_clusterDiamSq (x s) (Finset.mem_univ q)
              (Finset.mem_univ p)).trans (hχ_anti s hs.1.le))
          have hrpow_lb : Real.sqrt D₀ ^ (2 - P.α) ≤ ‖x s q - x s p‖ ^ (2 - P.α) :=
            Real.rpow_le_rpow_of_nonpos hqp_pos hqp_le (by linarith)
          have hterm_le : ‖x s q - x s p‖ ^ (2 - P.α) ≤
              ∑ i ∈ C, ∑ k ∈ C.erase i, ‖x s k - x s i‖ ^ (2 - P.α) :=
            (Finset.single_le_sum (f := fun k ↦ ‖x s k - x s p‖ ^ (2 - P.α))
              (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)).trans
              (Finset.single_le_sum (f := fun i ↦ ∑ k ∈ C.erase i, ‖x s k - x s i‖ ^ (2 - P.α))
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (Finset.mem_univ p))
          have hpow_le : Real.sqrt D₀ ^ (2 - P.α) ≤
              ∑ i ∈ C, ∑ k ∈ C.erase i, ‖x s k - x s i‖ ^ (2 - P.α) := hrpow_lb.trans hterm_le
          have hlin := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ 2 * P.κ₂ * P.ε_a by
            have := P.hε_a; positivity)
          dsimp only [c] at hlin ⊢; linarith)
    have hT_le := hf_anti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    have hcT : c * T = D₀ + c := by dsimp only [T]; field_simp [hc_pos.ne']
    have hXT_pos : 0 < clusterDiamSq (x T) C := hχ_pos T hT_pos.le
    dsimp only [f, D₀] at hT_le; linarith
  · have hα_lt : P.α < 2 := lt_of_not_ge hα
    have hα_pos : 0 < P.α := lt_of_lt_of_le zero_lt_one P.hα
    let c' : ℝ := P.α * P.κ₂ * P.ε_a / (N : ℝ) ^ (2 - P.α)
    have hc'_pos : 0 < c' := by have := P.hε_a; positivity
    let g : ℝ → ℝ := fun s ↦ clusterDiamSq (x s) C ^ (P.α / 2)
    have hg_pos : ∀ s ≥ (0 : ℝ), 0 < g s := fun s hs ↦
      Real.rpow_pos_of_pos (hχ_pos s hs) _
    let T : ℝ := g 0 / c' + 1
    have hT_pos : 0 < T := by have := hg_pos 0 le_rfl; positivity
    let f : ℝ → ℝ := fun s ↦ g s + c' * s
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      (hχSq_cont T hT_pos.le).rpow_const fun s hs ↦ Or.inl (hχ_pos s hs.1).ne'
    have hf_anti : AntitoneOn f (Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (hg_cont.add (continuousOn_const.mul continuousOn_id))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          obtain ⟨d_s, hd_s, _⟩ := hderiv s hs.1
          have hc_d : HasDerivAt (fun u : ℝ ↦ c' * u) c' s := by
            simpa using (hasDerivAt_id s).const_mul c'
          exact ((hd_s.rpow_const (p := P.α / 2)
            (Or.inl (hχ_pos s hs.1.le).ne')).fun_add
            hc_d).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          obtain ⟨d_s, hd_s, hle⟩ := hderiv s hs.1
          have hg_d := hd_s.rpow_const (p := P.α / 2) (Or.inl (hχ_pos s hs.1.le).ne')
          have hc_d : HasDerivAt (fun u : ℝ ↦ c' * u) c' s := by
            simpa using (hasDerivAt_id s).const_mul c'
          rw [(hg_d.fun_add hc_d).deriv]
          obtain ⟨a, b, hab, hmax_eq⟩ := exists_pair_eq_maxDist P.hN (x s)
          have hχ_le_max : clusterDiamSq (x s) C ≤ (N : ℝ) ^ 2 * maxDist (x s) ^ 2 := by
            have hterm : ∀ i j : Fin N, ‖x s i - x s j‖ ^ 2 ≤ maxDist (x s) ^ 2 := fun i j ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_le_maxDist (x s) i j) 2
            refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              hterm i j).trans_eq ?_
            simp only [C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          have hdiv_le : clusterDiamSq (x s) C / (N : ℝ) ^ 2 ≤ maxDist (x s) ^ 2 :=
            (div_le_iff₀ (pow_pos hN_pos 2)).mpr (by linarith)
          have hsqrt_le : Real.sqrt (clusterDiamSq (x s) C) / (N : ℝ) ≤ ‖x s b - x s a‖ := by
            rw [norm_sub_rev, hmax_eq, ← Real.sqrt_sq hN_pos.le, ← Real.sqrt_div
              (clusterDiamSq_nonneg (x s) C)]
            exact (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq (maxDist_nonneg (x s)))
          have hpow_le : (Real.sqrt (clusterDiamSq (x s) C) / (N : ℝ)) ^ (2 - P.α) ≤
              ‖x s b - x s a‖ ^ (2 - P.α) :=
            Real.rpow_le_rpow (div_nonneg (Real.sqrt_nonneg _) hN_pos.le) hsqrt_le (by linarith)
          have hsum_ge : ‖x s b - x s a‖ ^ (2 - P.α) ≤
              ∑ i ∈ C, ∑ k ∈ C.erase i, ‖x s k - x s i‖ ^ (2 - P.α) :=
            (Finset.single_le_sum (f := fun k ↦ ‖x s k - x s a‖ ^ (2 - P.α))
              (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)).trans
              (Finset.single_le_sum (f := fun i ↦ ∑ k ∈ C.erase i, ‖x s k - x s i‖ ^ (2 - P.α))
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (Finset.mem_univ a))
          have hbase_pos : 0 < clusterDiamSq (x s) C := hχ_pos s hs.1.le
          have hrpow_id : (Real.sqrt (clusterDiamSq (x s) C) / (N : ℝ)) ^ (2 - P.α) =
              clusterDiamSq (x s) C ^ ((2 - P.α) / 2) / (N : ℝ) ^ (2 - P.α) := by
            rw [Real.div_rpow (Real.sqrt_nonneg _) hN_pos.le, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hbase_pos.le, show (1 / 2 : ℝ) * (2 - P.α) = (2 - P.α) / 2 by ring]
          have hds_bound : d_s ≤
              -(2 * P.κ₂ * P.ε_a) *
                (clusterDiamSq (x s) C ^ ((2 - P.α) / 2) / (N : ℝ) ^ (2 - P.α)) := by
            refine hle.trans ?_
            rw [← hrpow_id]
            exact mul_le_mul_of_nonpos_left (hpow_le.trans hsum_ge)
              (neg_nonpos.mpr (by have := P.hε_a; positivity))
          have hfac_pos : 0 < (P.α / 2) * clusterDiamSq (x s) C ^ (P.α / 2 - 1) :=
            mul_pos (half_pos hα_pos) (Real.rpow_pos_of_pos hbase_pos _)
          have hmul := mul_le_mul_of_nonneg_left hds_bound hfac_pos.le
          have hexp_one : clusterDiamSq (x s) C ^ (P.α / 2 - 1) *
              clusterDiamSq (x s) C ^ ((2 - P.α) / 2) = 1 := by
            rw [← Real.rpow_add hbase_pos, show P.α / 2 - 1 + (2 - P.α) / 2 = 0 by ring,
              Real.rpow_zero]
          have hrhs_eq : (P.α / 2) * clusterDiamSq (x s) C ^ (P.α / 2 - 1) *
              (-(2 * P.κ₂ * P.ε_a) *
                (clusterDiamSq (x s) C ^ ((2 - P.α) / 2) / (N : ℝ) ^ (2 - P.α))) = -c' := by
            dsimp only [c']
            calc (P.α / 2) * clusterDiamSq (x s) C ^ (P.α / 2 - 1) *
                  (-(2 * P.κ₂ * P.ε_a) *
                    (clusterDiamSq (x s) C ^ ((2 - P.α) / 2) / (N : ℝ) ^ (2 - P.α)))
                = -(P.α * P.κ₂ * P.ε_a / (N : ℝ) ^ (2 - P.α)) *
                    (clusterDiamSq (x s) C ^ (P.α / 2 - 1) *
                      clusterDiamSq (x s) C ^ ((2 - P.α) / 2)) := by ring
              _ = -(P.α * P.κ₂ * P.ε_a / (N : ℝ) ^ (2 - P.α)) * 1 := by rw [hexp_one]
              _ = -(P.α * P.κ₂ * P.ε_a / (N : ℝ) ^ (2 - P.α)) := mul_one _
          have hlhs_eq : (P.α / 2) * clusterDiamSq (x s) C ^ (P.α / 2 - 1) * d_s =
              d_s * ((P.α / 2) * clusterDiamSq (x s) C ^ (P.α / 2 - 1)) := mul_comm _ _
          linarith)
    have hT_le := hf_anti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    have hcT : c' * T = g 0 + c' := by dsimp only [T]; field_simp [hc'_pos.ne']
    have hgT_pos : 0 < g T := hg_pos T hT_pos.le
    dsimp only [f] at hT_le; linarith

/-- **Necessity of `0 < P.κ₃` in Theorem 2.2**: for `N = 2`, `d = 1`, `P.κ₃ = 0`, `P.κ₂ = 2`,
`P.α = 2`, `P.β = 3`, `W₀ = ((1, 0, 0), (1, 0, 0))`, and unit-separated `x₀`, no global
non-collisional classical solution `(W, x)` exists on `[0, ∞)`. -/
theorem counterexample_theorem_2_2_zero_kappa3 :
    ∃ (P : FlockInteraction 2) (W₀ : Fin 2 → SIRCompartment)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      P.κ₃ = 0 ∧ P.κ₂ = 2 ∧ P.α = 2 ∧ P.β = 3 ∧ (∀ i, W₀ i ∈ epidemicSimplex) ∧
      IsNoncollisional x₀ ∧ 0 < minDist x₀ ∧ ¬ ∃ W x, IsSIRFlockSolution P W₀ x₀ W x := by
  let P : FlockInteraction 2 :=
    { hN := le_rfl, α := 2, β := 3, hα := one_le_two, hαβ := by norm_num,
      L := 1, hL := one_pos, γ := 1, hγ := zero_le_one,
      ε_a := 1, hε_a := one_pos, ε_r := 1, hε_r := one_pos,
      κ₁ := 1, hκ₁ := zero_le_one, κ₂ := 2, hκ₂ := zero_le_two, κ₃ := 0, hκ₃ := le_rfl,
      b := fun _ ↦ 1, hb := fun _ ↦ one_pos }
  obtain ⟨hx₀_nc, hn01, hn10⟩ := twoPointPos_props
  have hmin : 0 < minDist twoPointPos := (minDist_pos_iff (le_rfl : 2 ≤ 2)).mpr hx₀_nc
  refine ⟨P, allSusceptible, twoPointPos, rfl, rfl, rfl, rfl, allSusceptible_mem, hx₀_nc, hmin, ?_⟩
  rintro ⟨W, x, hSol⟩
  let C : Finset (Fin 2) := Finset.univ
  let f : ℝ → ℝ := fun s ↦ clusterDiamSq (x s) C + 8 * s
  have hf_d : ∀ s > 0, ∃ d_s : ℝ, HasDerivAt f (d_s + 8) s ∧ d_s ≤ -8 := fun s hs ↦ by
    have hhd := hasDerivAt_clusterDiamSq P C (fun i ↦ hSol.hasDerivAt_x hs i)
    have h12 : termI12 P (W s) (x s) C = 0 := by simp [termI12_def, C]
    have h13 : termI13 P (W s) (x s) C = 0 := by dsimp only [P]; simp [termI13_def]
    have h14 : termI14 P (W s) (x s) C = 0 := by simp [termI14_def, C]
    have h11 : termI11 P (W s) (x s) C ≤ -8 := by
      rw [termI11_eq P (W s) C (hSol.noncollisional hs.le)]
      have h01 := (attrWeight_mem_Icc (ε_a := P.ε_a)
        (hSol.mem_simplex hs.le 0) (hSol.mem_simplex hs.le 1)).1
      have h10 := (attrWeight_mem_Icc (ε_a := P.ε_a)
        (hSol.mem_simplex hs.le 1) (hSol.mem_simplex hs.le 0)).1
      have hα2 : P.α = 2 := rfl; have hε1 : P.ε_a = 1 := rfl
      have hge : (2 : ℝ) ≤ ∑ i ∈ C, ∑ k ∈ C.erase i,
          attrWeight P.ε_a (W s i) (W s k) * ‖x s k - x s i‖ ^ (2 - P.α) := by
        dsimp only [C]; rw [sum_fin2_erase, hα2, sub_self, Real.rpow_zero, Real.rpow_zero]
        linarith
      have hcoef : -(2 * P.κ₂ * (C.card : ℝ) / (2 : ℝ)) = -4 := by
        dsimp only [P, C]; norm_num [Finset.card_univ]
      change -(2 * P.κ₂ * (C.card : ℝ) / (2 : ℝ)) * _ ≤ -8; rw [hcoef]; linarith
    have h8 : HasDerivAt (fun u : ℝ ↦ 8 * u) 8 s :=
      ((hasDerivAt_id s).const_mul (8 : ℝ)).congr_deriv (mul_one 8)
    exact ⟨_, (hhd.add h8).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl), by linarith⟩
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (continuousOn_clusterDiamSq (hSol.continuousOn_x.mono Icc_subset_Ici_self) C).add
      (continuousOn_const.mul continuousOn_id)
  have hf_anti : AntitoneOn f (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hf_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hf_d s hs.1).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; obtain ⟨_, hfd, hle⟩ := hf_d s hs.1; rw [hfd.deriv]; linarith)
  have hf_10 : f 1 ≤ f 0 := hf_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hf0 : f 0 = 2 := by
    simp only [f, hSol.x_zero, mul_zero, add_zero, clusterDiamSq_def, C, Fin.sum_univ_two,
      sub_self, norm_zero, zero_pow two_ne_zero, hn01, hn10]; norm_num
  have hf1 : 8 ≤ f 1 := by linarith [clusterDiamSq_nonneg (x 1) C]
  linarith

end Papers.arxiv_2110_15539
