module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan Stipanović, "DN-ADMM: Distributed
Newton ADMM for Multi-agent Optimization", arXiv:2109.14243v1, https://arxiv.org/abs/2109.14243.
Original paper copyright (c) 2021 Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan
Stipanović, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_14243.StackedObjective

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Consensus Formulation Equivalence, ADMM Subproblem Optimality, and KKT Theory for DN-ADMM

This module establishes the equivalence between centralized, neighbor-consensus, and compact matrix
optimization formulations, the smooth primal and dual optimality characterizations of the standard
ADMM subproblems, and the Karush–Kuhn–Tucker (KKT) existence and uniqueness theory for Distributed
Newton ADMM (`DNADMM`).

## Main declarations

* **Formulation equivalence**: `DNADMM.consensusObjective`,
  `DNADMM.consensusObjective_constAgentBlocks`, `DNADMM.consensus_minimizer_iff_compact_minimizer`,
  `DNADMM.compact_minimizer_iff_global_minimizer`,
  `DNADMM.consensus_minimizer_iff_global_minimizer`.
* **Standard ADMM characterizations**: `DNADMM.differentiable_augLagSmoothPart_dual`,
  `DNADMM.gradient_augLagSmoothPart_dual`, `DNADMM.differentiable_augLagSmoothPart`,
  `DNADMM.strongConvexOn_augLagSmoothPart`, `DNADMM.augLagGradX_eq_zero_iff_forall_le`,
  `DNADMM.existsUnique_augLagSmoothPart_minimizer`,
  `DNADMM.augLagGradX_eq_zero_iff_forall_augLagrangian_le_of_ne_top`,
  `DNADMM.eq_iff_forall_augLagrangian_le_of_ne_top`.
* **KKT conditions**: `DNADMM.IsKKTSolution`, `DNADMM.sum_agentBlock_toEuclideanLin_constraintB`,
  `DNADMM.IsKKTSolution.eq_constAgentBlocks`, `DNADMM.IsKKTSolution.anchorBlock_eq_neg_gradient`,
  `DNADMM.IsKKTSolution.neg_gradient_mem_subdifferential`,
  `DNADMM.IsKKTSolution.globalObjective_le`, `DNADMM.IsKKTSolution.primal_unique`.
* **Global & range-projected optima**: `DNADMM.existsUnique_globalObjective_minimizer`,
  `DNADMM.forall_globalObjective_le_iff_neg_gradient_mem_subdifferential`,
  `DNADMM.existsUnique_dual_mem_range_of_isKKTSolution`,
  `DNADMM.existsUnique_kktSolution_mem_range`, `DNADMM.optimalAnchorZHat`,
  `DNADMM.optimalAnchorZHat_spec`, `DNADMM.optimalAnchorZHat_eq`, `DNADMM.optimalPrimalX`,
  `DNADMM.optimalPrimalX_eq`, `DNADMM.optimalPrimalZ`, `DNADMM.optimalPrimalZ_eq`,
  `DNADMM.optimalDualY`, `DNADMM.optimalDualY_mem_range`, `DNADMM.isKKTSolution_optimal`,
  `DNADMM.optimalDualY_spec`, `DNADMM.optimalDualY_eq`, `DNADMM.pathGraph_three_kkt_witness`.

## Source correspondence

Read against `work.tex` (`arXiv:2109.14243v1`):
* Section I `\label{1}` & Section II-A `\label{2}`, `\label{3}` (lines 90–120):
  `DNADMM.consensusObjective`, `DNADMM.consensus_minimizer_iff_compact_minimizer`,
  `DNADMM.compact_minimizer_iff_global_minimizer`,
  `DNADMM.consensus_minimizer_iff_global_minimizer`.
* Section II-C `\label{8a}`–`\label{8c}` (lines 152–159): `DNADMM.gradient_augLagSmoothPart_dual`,
  `DNADMM.strongConvexOn_augLagSmoothPart`, `DNADMM.existsUnique_augLagSmoothPart_minimizer`,
  `DNADMM.eq_iff_forall_augLagrangian_le_of_ne_top`.
* Section IV `\label{KKTa}`–`\label{KKTc}` (lines 294–299): `DNADMM.IsKKTSolution`,
  `DNADMM.sum_agentBlock_toEuclideanLin_constraintB`, `DNADMM.IsKKTSolution.eq_constAgentBlocks`,
  `DNADMM.IsKKTSolution.anchorBlock_eq_neg_gradient`,
  `DNADMM.IsKKTSolution.neg_gradient_mem_subdifferential`,
  `DNADMM.IsKKTSolution.globalObjective_le`, `DNADMM.IsKKTSolution.primal_unique`.
* Section IV Lemma 2 (line 305) & Appendix A (lines 581–598):
  `DNADMM.existsUnique_globalObjective_minimizer`,
  `DNADMM.existsUnique_dual_mem_range_of_isKKTSolution`,
  `DNADMM.existsUnique_kktSolution_mem_range`, `DNADMM.optimalAnchorZHat`, `DNADMM.optimalPrimalX`,
  `DNADMM.optimalPrimalZ`, `DNADMM.optimalDualY`, `DNADMM.optimalDualY_mem_range`,
  `DNADMM.isKKTSolution_optimal`, `DNADMM.optimalDualY_spec`, `DNADMM.optimalDualY_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Gradient InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2109_14243

/-! ### 1. Minimization equivalence between global, consensus, and compact formulations -/

section FormulationEquivalence

variable {n m d : ℕ} {G : SimpleGraph (Fin n)} {src tgt : Fin m → Fin n}

/-- Extended-real consensus objective $\sum_{i=1}^n f^i(x^i) + g(\hat{z})$ on
$\mathbb{R}^{nd} \times \mathbb{R}^d$. -/
noncomputable def consensusObjective (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) : EReal := (stackedSmoothCost f x : EReal) + g zHat

/-- Definitional formula for `DNADMM.consensusObjective`. -/
lemma consensusObjective_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) :
    consensusObjective f g x zHat = (stackedSmoothCost f x : EReal) + g zHat := rfl

@[simp, grind =]
lemma consensusObjective_apply (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) :
    consensusObjective f g x zHat = (stackedSmoothCost f x : EReal) + g zHat := rfl

/-- Evaluating `consensusObjective f g` at $[\hat{z}^\top, \dots, \hat{z}^\top]^\top$ and anchor
$\hat{z}$ recovers `globalObjective f g zHat`. -/
theorem consensusObjective_constAgentBlocks (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (zHat : EuclideanSpace ℝ (Fin d)) :
    consensusObjective f g (constAgentBlocks n zHat) zHat = globalObjective f g zHat := by
  rw [consensusObjective_apply, stackedSmoothCost_constAgentBlocks, globalObjective_apply]

/-- **Equivalence between neighbor-consensus and compact matrix minimization** on any oriented
graph $G$ with anchor $l$. -/
theorem consensus_minimizer_iff_compact_minimizer (h : G.IsGraphOrientation src tgt) (l : Fin n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (zHat : EuclideanSpace ℝ (Fin d)) :
    (((∀ i j : Fin n, G.Adj i j → agentBlock x i = agentBlock x j) ∧ agentBlock x l = zHat) ∧
        ∀ x' zHat', ((∀ i j : Fin n, G.Adj i j → agentBlock x' i = agentBlock x' j) ∧
          agentBlock x' l = zHat') → consensusObjective f g x zHat ≤ consensusObjective f g x'
          zHat') ↔
      (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x = embedAnchor m zHat ∧
        ∀ x' zHat', Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x' = embedAnchor m zHat' →
          (stackedSmoothCost f x : EReal) + stackedReg g (embedAnchor m zHat) ≤
            (stackedSmoothCost f x' : EReal) + stackedReg g (embedAnchor m zHat')) := by
  rw [← toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff h l x zHat]
  refine and_congr_right' (forall₂_congr fun x' zHat' ↦ ?_)
  rw [← toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff h l x' zHat',
    stackedReg_embedAnchor, stackedReg_embedAnchor, consensusObjective_apply,
    consensusObjective_apply]

/-- **Equivalence between compact matrix minimization and centralized global minimization** on a
connected oriented graph $G$. -/
theorem compact_minimizer_iff_global_minimizer (h : G.IsGraphOrientation src tgt)
    (hconn : G.Connected) (l : Fin n) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x = embedAnchor m zHat ∧
        ∀ x' zHat', Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x' = embedAnchor m zHat' →
          (stackedSmoothCost f x : EReal) + stackedReg g (embedAnchor m zHat) ≤
            (stackedSmoothCost f x' : EReal) + stackedReg g (embedAnchor m zHat')) ↔
      (x = constAgentBlocks n zHat ∧
        ∀ w : EuclideanSpace ℝ (Fin d), globalObjective f g zHat ≤ globalObjective f g w) := by
  rw [toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff_eq_constAgentBlocks h hconn l x zHat]
  refine and_congr_right fun hx ↦ ?_; subst hx
  rw [stackedSmoothCost_constAgentBlocks, stackedReg_embedAnchor, ← globalObjective_apply]
  refine ⟨fun hmin w ↦ ?_, fun hmin x' zHat' hfeas ↦ ?_⟩
  · have hw := hmin (constAgentBlocks n w) w
      (toEuclideanLin_constraintB_transpose_constAgentBlocks src tgt l w)
    rwa [stackedSmoothCost_constAgentBlocks, stackedReg_embedAnchor, ← globalObjective_apply] at hw
  · rw [(toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff_eq_constAgentBlocks h hconn l x'
      zHat').mp hfeas, stackedSmoothCost_constAgentBlocks, stackedReg_embedAnchor,
      ← globalObjective_apply]
    exact hmin zHat'

/-- **Equivalence between neighbor-consensus minimization and centralized global minimization** on
a connected graph $G$ with anchor $l$. -/
theorem consensus_minimizer_iff_global_minimizer (hconn : G.Connected) (l : Fin n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (zHat : EuclideanSpace ℝ (Fin d)) :
    (((∀ i j : Fin n, G.Adj i j → agentBlock x i = agentBlock x j) ∧ agentBlock x l = zHat) ∧
        ∀ x' zHat', ((∀ i j : Fin n, G.Adj i j → agentBlock x' i = agentBlock x' j) ∧
          agentBlock x' l = zHat') → consensusObjective f g x zHat ≤ consensusObjective f g x'
          zHat') ↔
      (x = constAgentBlocks n zHat ∧
        ∀ w : EuclideanSpace ℝ (Fin d), globalObjective f g zHat ≤ globalObjective f g w) := by
  classical
  exact (consensus_minimizer_iff_compact_minimizer (isGraphOrientation_canonical G) l f g x
    zHat).trans
    (compact_minimizer_iff_global_minimizer (isGraphOrientation_canonical G) hconn l f g x zHat)

end FormulationEquivalence

/-! ### 2. Standard ADMM primal $x$-update and dual $y$-ascent characterizations -/

section StandardADMMSubproblems

variable {n m d : ℕ} {μ m_f M_f : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
  {g : EuclideanSpace ℝ (Fin d) → EReal}

private lemma hasGradientAt_augLagSmoothPart_dual (src tgt : Fin m → Fin n) (l : Fin n) (μ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    HasGradientAt (fun y' ↦ augLagSmoothPart src tgt l μ f x z y')
      (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z) y := by
  set r := Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1) × Fin d)) r
  have hfun : (fun y' ↦ augLagSmoothPart src tgt l μ f x z y') =
      fun y' ↦ L y' + (stackedSmoothCost f x + ‖r‖ ^ 2 / (2 * μ)) := by
    ext y'; rw [augLagSmoothPart_def]
    change stackedSmoothCost f x + ⟪y', r⟫_ℝ + ‖r‖ ^ 2 / (2 * μ) =
      ⟪r, y'⟫_ℝ + (stackedSmoothCost f x + ‖r‖ ^ 2 / (2 * μ))
    rw [real_inner_comm]; ring
  rw [hasGradientAt_iff_hasFDerivAt, hfun]
  exact L.hasFDerivAt.add_const (stackedSmoothCost f x + ‖r‖ ^ 2 / (2 * μ))

/-- Smoothness of $y \mapsto \mathcal{L}_\mu^{\mathrm{smooth}}(x, z; y)$. -/
theorem differentiable_augLagSmoothPart_dual (src tgt : Fin m → Fin n) (l : Fin n) (μ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (z : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    Differentiable ℝ (fun y ↦ augLagSmoothPart src tgt l μ f x z y) :=
  fun y ↦ (hasGradientAt_augLagSmoothPart_dual src tgt l μ f x z y).differentiableAt

/-- **Dual gradient of the augmented Lagrangian**: $B^\top x - z$. -/
theorem gradient_augLagSmoothPart_dual (src tgt : Fin m → Fin n) (l : Fin n) (μ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    ∇ (fun y' ↦ augLagSmoothPart src tgt l μ f x z y') y =
      Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z :=
  (hasGradientAt_augLagSmoothPart_dual src tgt l μ f x z y).gradient

private lemma inner_toEuclideanLin_transpose_right_aux {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] (B : Matrix N M ℝ) (w : EuclideanSpace ℝ M)
    (u : EuclideanSpace ℝ N) :
    ⟪w, Matrix.toEuclideanLin Bᵀ u⟫_ℝ = ⟪Matrix.toEuclideanLin B w, u⟫_ℝ := by
  rw [real_inner_comm, real_inner_comm u (Matrix.toEuclideanLin B w)]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Smoothness of $x \mapsto \mathcal{L}_\mu^{\mathrm{smooth}}(x, z; y)$ on $\mathbb{R}^{nd}$. -/
theorem differentiable_augLagSmoothPart (src tgt : Fin m → Fin n) (l : Fin n) (μ : ℝ)
    (hf : ∀ i : Fin n, Differentiable ℝ (f i)) (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    Differentiable ℝ (fun x ↦ augLagSmoothPart src tgt l μ f x z y) := by
  let T := (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ).toContinuousLinearMap
  let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1) × Fin d)) y).comp T
  have hlin : Differentiable ℝ (fun x ↦ ⟪y, T x - z⟫_ℝ) := by
    rw [show (fun x ↦ ⟪y, T x - z⟫_ℝ) = fun x ↦ L x - ⟪y, z⟫_ℝ by ext x; simp [L, inner_sub_right]]
    exact L.differentiable.sub_const ⟪y, z⟫_ℝ
  have hpen : Differentiable ℝ (fun x ↦ ‖T x - z‖ ^ 2 / (2 * μ)) := by
    have hsq : Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin (m + 1) × Fin d) ↦ ‖w - z‖ ^ 2) :=
      fun w ↦ (TauCeti.hasGradientAt_norm_sq_sub z w).differentiableAt
    rw [show (fun x ↦ ‖T x - z‖ ^ 2 / (2 * μ)) = fun x ↦ (2 * μ)⁻¹ * ‖T x - z‖ ^ 2 from
      funext fun _ ↦ div_eq_inv_mul _ _]
    exact (hsq.comp T.differentiable).const_mul (2 * μ)⁻¹
  exact fun x ↦ ((differentiable_stackedSmoothCost hf x).add (hlin x)).add (hpen x)

private lemma augLagSmoothPart_quadratic_lower_bound (src tgt : Fin m → Fin n) (l : Fin n)
    (hμ : 0 < μ) (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x x' : EuclideanSpace ℝ (Fin n × Fin d)) (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    augLagSmoothPart src tgt l μ f x z y + ⟪augLagGradX src tgt l μ f x z y, x' - x⟫_ℝ +
        (m_f / 2) * ‖x' - x‖ ^ 2 ≤ augLagSmoothPart src tgt l μ f x' z y := by
  set B := constraintB src tgt l d; set r := Matrix.toEuclideanLin Bᵀ x - z; set δ := x' - x
  have hF := hf.hasBoundedHessianSingle_stacked.quadratic_lower_bound x x'
  have hr' : Matrix.toEuclideanLin Bᵀ x' - z = r + Matrix.toEuclideanLin Bᵀ δ := by
    simp only [r, δ, map_sub]; abel
  have hlin : ⟪y, Matrix.toEuclideanLin Bᵀ x' - z⟫_ℝ - ⟪y, r⟫_ℝ =
      ⟪Matrix.toEuclideanLin B y, δ⟫_ℝ := by
    rw [hr', inner_add_right, add_sub_cancel_left, inner_toEuclideanLin_transpose_right_aux]
  have hpen : ‖Matrix.toEuclideanLin Bᵀ x' - z‖ ^ 2 / (2 * μ) - ‖r‖ ^ 2 / (2 * μ) =
      ⟪μ⁻¹ • Matrix.toEuclideanLin B r, δ⟫_ℝ + ‖Matrix.toEuclideanLin Bᵀ δ‖ ^ 2 / (2 * μ) := by
    rw [hr', norm_add_sq_real, real_inner_smul_left,
      ← inner_toEuclideanLin_transpose_right_aux B r δ]; field_simp [hμ.ne']; ring
  have hgrad : ⟪augLagGradX src tgt l μ f x z y, δ⟫_ℝ = ⟪∇ (stackedSmoothCost f) x, δ⟫_ℝ +
      ⟪μ⁻¹ • Matrix.toEuclideanLin B r, δ⟫_ℝ + ⟪Matrix.toEuclideanLin B y, δ⟫_ℝ := by
    rw [augLagGradX_def, inner_add_left, inner_add_left]
  rw [augLagSmoothPart_def, augLagSmoothPart_def]
  change stackedSmoothCost f x + ⟪y, r⟫_ℝ + ‖r‖ ^ 2 / (2 * μ) +
      ⟪augLagGradX src tgt l μ f x z y, δ⟫_ℝ + (m_f / 2) * ‖δ‖ ^ 2 ≤
    stackedSmoothCost f x' + ⟪y, Matrix.toEuclideanLin Bᵀ x' - z⟫_ℝ +
      ‖Matrix.toEuclideanLin Bᵀ x' - z‖ ^ 2 / (2 * μ)
  linarith [div_nonneg (sq_nonneg ‖Matrix.toEuclideanLin Bᵀ δ‖) (by positivity : 0 ≤ 2 * μ)]

/-- Under `IsTwiceDiffBoundedHessian m_f M_f f` and $0 < \mu$,
$x \mapsto \mathcal{L}_\mu^{\mathrm{smooth}}(x, z; y)$ is $m_f$-strongly convex. -/
theorem strongConvexOn_augLagSmoothPart (src tgt : Fin m → Fin n) (l : Fin n) (hμ : 0 < μ)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    StrongConvexOn Set.univ m_f (fun x ↦ augLagSmoothPart src tgt l μ f x z y) := by
  rw [strongConvexOn_iff_convex]; refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  set x := a • u + b • v; set g₀ := augLagGradX src tgt l μ f x z y - m_f • x
  set θ := fun w ↦ augLagSmoothPart src tgt l μ f w z y - m_f / 2 * ‖w‖ ^ 2
  have htan : ∀ w, θ x + ⟪g₀, w - x⟫_ℝ ≤ θ w := fun w ↦ by
    have hsq : ‖w‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, w - x⟫_ℝ = ‖w - x‖ ^ 2 := by
      rw [show ‖w‖ ^ 2 = ‖x + (w - x)‖ ^ 2 from congrArg (‖·‖ ^ 2) (add_sub_cancel x w).symm,
        norm_add_sq_real]; ring
    simp only [θ, g₀, inner_sub_left, real_inner_smul_left]
    linarith [augLagSmoothPart_quadratic_lower_bound src tgt l hμ hf x w z y,
      congrArg (fun t ↦ m_f / 2 * t) hsq]
  have hinner0 : a * ⟪g₀, u - x⟫_ℝ + b * ⟪g₀, v - x⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (u - x) + b • (v - x) = (a • u + b • v) - (a + b) • x by
        rw [smul_sub, smul_sub, add_smul]; abel, hab, one_smul, sub_self, inner_zero_right]
  have hau := mul_le_mul_of_nonneg_left (htan u) ha
  have hbv := mul_le_mul_of_nonneg_left (htan v) hb
  rw [mul_add] at hau hbv; change θ x ≤ a • θ u + b • θ v; simp only [smul_eq_mul]
  linarith [show a * θ x + b * θ x = θ x by rw [← add_mul, hab, one_mul]]

/-- First-order optimality characterization for the smooth primal $x$-subproblem. -/
theorem augLagGradX_eq_zero_iff_forall_le (src tgt : Fin m → Fin n) (l : Fin n) (hμ : 0 < μ)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) (xNext : EuclideanSpace ℝ (Fin n × Fin d))
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    augLagGradX src tgt l μ f xNext z y = 0 ↔
      ∀ x', augLagSmoothPart src tgt l μ f xNext z y ≤ augLagSmoothPart src tgt l μ f x' z y := by
  refine ⟨fun hgrad x' ↦ ?_, fun hmin ↦ ?_⟩
  · have hq := augLagSmoothPart_quadratic_lower_bound src tgt l hμ hf xNext x' z y
    rw [hgrad, inner_zero_left, add_zero] at hq
    linarith [mul_nonneg (div_nonneg hf.1.le zero_le_two) (sq_nonneg ‖x' - xNext‖)]
  · set Φ := fun u ↦ augLagSmoothPart src tgt l μ f u z y
    have hdiff : ∀ i : Fin n, Differentiable ℝ (f i) := fun i ↦ (hf.2.2 i).1
    have hloc : IsLocalMin Φ xNext := (isMinOn_univ_iff.mpr hmin).isLocalMin Filter.univ_mem
    have hfderiv := hasGradientAt_iff_hasFDerivAt.mp
      (differentiable_augLagSmoothPart src tgt l μ hdiff z y xNext).hasGradientAt
    have hg0 : ∇ Φ xNext = 0 := (InnerProductSpace.toDual ℝ _).injective
      ((hloc.hasFDerivAt_eq_zero hfderiv).trans (map_zero _).symm)
    rwa [gradient_augLagSmoothPart src tgt l hμ hdiff xNext z y] at hg0

/-- **Existence and uniqueness of the ADMM primal $x$-minimizer** on $\mathbb{R}^{nd}$. -/
theorem existsUnique_augLagSmoothPart_minimizer (src tgt : Fin m → Fin n) (l : Fin n)
    (hμ : 0 < μ) (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    ∃! xNext : EuclideanSpace ℝ (Fin n × Fin d),
      ∀ x', augLagSmoothPart src tgt l μ f xNext z y ≤ augLagSmoothPart src tgt l μ f x' z y := by
  set Φ := fun u ↦ augLagSmoothPart src tgt l μ f u z y
  set g₀ := augLagGradX src tgt l μ f 0 z y; set R : ℝ := 2 * ‖g₀‖ / m_f + 1
  have hR_pos : 0 < R := by linarith [div_nonneg (by positivity : 0 ≤ 2 * ‖g₀‖) hf.1.le]
  obtain ⟨xNext, _, hx_min⟩ := (isCompact_closedBall 0 R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR_pos.le)
    (differentiable_augLagSmoothPart src tgt l μ (fun i ↦ (hf.2.2 i).1) z y).continuous.continuousOn
  have hx_all : ∀ x' : EuclideanSpace ℝ (Fin n × Fin d), Φ xNext ≤ Φ x' := fun x' ↦ by
    by_cases hball : x' ∈ Metric.closedBall 0 R
    · exact hx_min hball
    · have hgt : R < ‖x'‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
      have hq0 := augLagSmoothPart_quadratic_lower_bound src tgt l hμ hf 0 x' z y
      rw [sub_zero] at hq0
      have hcs : -‖g₀‖ * ‖x'‖ ≤ ⟪g₀, x'⟫_ℝ := by
        linarith [(abs_le.mp (abs_real_inner_le_norm g₀ x')).1]
      have hmul : 2 * ‖g₀‖ < m_f * ‖x'‖ := by
        have hR_def : 2 * ‖g₀‖ / m_f < ‖x'‖ := by linarith
        rw [div_lt_iff₀ hf.1] at hR_def; linarith
      exact (hx_min (Metric.mem_closedBall_self hR_pos.le)).trans
        (by nlinarith [hR_pos.trans hgt])
  refine ⟨xNext, hx_all, fun x₁ hx₁ ↦ ?_⟩
  have hq := augLagSmoothPart_quadratic_lower_bound src tgt l hμ hf xNext x₁ z y
  rw [(augLagGradX_eq_zero_iff_forall_le src tgt l hμ hf xNext z y).mpr hx_all, inner_zero_left,
    add_zero] at hq
  have hsq0 : ‖x₁ - xNext‖ ^ 2 ≤ 0 := by nlinarith [hx₁ xNext, hf.1]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (x₁ - xNext), sq_nonneg ‖x₁ - xNext‖]) (norm_nonneg _)))

/-- First-order characterization of minimizing $x' \mapsto \mathcal{L}_\mu(x', z; y)$ when
$\mathrm{stackedReg}\, g\, z \ne \top$. -/
theorem augLagGradX_eq_zero_iff_forall_augLagrangian_le_of_ne_top (src tgt : Fin m → Fin n)
    (l : Fin n) (hμ : 0 < μ) (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (hg : IsClosedProperConvex g) {z : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hz : stackedReg g z ≠ ⊤) (xNext : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    augLagGradX src tgt l μ f xNext z y = 0 ↔
      ∀ x', augLagrangian src tgt l μ f g xNext z y ≤ augLagrangian src tgt l μ f g x' z y := by
  have hreg_coe : stackedReg g z = (((stackedReg g z).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hz (hg.1.ne_bot (anchorBlock z))).symm
  rw [augLagGradX_eq_zero_iff_forall_le src tgt l hμ hf xNext z y]
  refine forall_congr' fun x' ↦ ?_
  rw [augLagrangian_eq_smoothPart_add_reg, augLagrangian_eq_smoothPart_add_reg, hreg_coe,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact ⟨fun h ↦ add_le_add_left h _, fun h ↦ le_of_add_le_add_right h⟩

/-- **Unique minimizer characterization of the exact ADMM $x$-update** when
$\mathrm{stackedReg}\, g\, z \ne \top$. -/
theorem eq_iff_forall_augLagrangian_le_of_ne_top (src tgt : Fin m → Fin n) (l : Fin n)
    (hμ : 0 < μ) (hf : IsTwiceDiffBoundedHessian m_f M_f f) (hg : IsClosedProperConvex g)
    {z : EuclideanSpace ℝ (Fin (m + 1) × Fin d)} (hz : stackedReg g z ≠ ⊤)
    {xNext : EuclideanSpace ℝ (Fin n × Fin d)} {y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hxNext : augLagGradX src tgt l μ f xNext z y = 0)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    x = xNext ↔
      ∀ x', augLagrangian src tgt l μ f g x z y ≤ augLagrangian src tgt l μ f g x' z y := by
  rw [← augLagGradX_eq_zero_iff_forall_augLagrangian_le_of_ne_top src tgt l hμ hf hg hz x y]
  exact ⟨by rintro rfl; exact hxNext, fun hx ↦
    (existsUnique_augLagSmoothPart_minimizer src tgt l hμ hf z y).unique
      ((augLagGradX_eq_zero_iff_forall_le src tgt l hμ hf x z y).mp hx)
      ((augLagGradX_eq_zero_iff_forall_le src tgt l hμ hf xNext z y).mp hxNext)⟩

end StandardADMMSubproblems

/-! ### 3. KKT optimality conditions and primal uniqueness -/

section KKTConditions

variable {n m d : ℕ} {G : SimpleGraph (Fin n)} {src tgt : Fin m → Fin n} {l : Fin n}
  {m_f M_f : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EReal}
  {xStar : EuclideanSpace ℝ (Fin n × Fin d)} {zHatStar : EuclideanSpace ℝ (Fin d)}
  {yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}

/-- First-order Karush–Kuhn–Tucker optimality conditions for $\min_{B^\top x = z} F(x) + G(z)$ with
$z = [0, \dots, 0, \hat{z}_\star^\top]^\top$. -/
def IsKKTSolution (src tgt : Fin m → Fin n) (l : Fin n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal)
    (xStar : EuclideanSpace ℝ (Fin n × Fin d)) (zHatStar : EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) : Prop :=
  ∇ (stackedSmoothCost f) xStar + Matrix.toEuclideanLin (constraintB src tgt l d) yStar = 0 ∧
    anchorBlock yStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g zHatStar ∧
    Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ xStar - embedAnchor m zHatStar = 0

/-- Definitional expansion of `DNADMM.IsKKTSolution`. -/
theorem isKKTSolution_def (src tgt : Fin m → Fin n) (l : Fin n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal)
    (xStar : EuclideanSpace ℝ (Fin n × Fin d)) (zHatStar : EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    IsKKTSolution src tgt l f g xStar zHatStar yStar ↔
      ∇ (stackedSmoothCost f) xStar + Matrix.toEuclideanLin (constraintB src tgt l d) yStar = 0 ∧
        anchorBlock yStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g zHatStar ∧
        Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ xStar - embedAnchor m zHatStar = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isKKTSolution_iff :
    IsKKTSolution src tgt l f g xStar zHatStar yStar ↔
      ∇ (stackedSmoothCost f) xStar + Matrix.toEuclideanLin (constraintB src tgt l d) yStar = 0 ∧
        anchorBlock yStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g zHatStar ∧
        Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ xStar - embedAnchor m zHatStar = 0 :=
  Iff.rfl

/-- **Vertex-sum conservation of $B y$**: $\sum_{i=1}^n (B y)^i = y^{m+1}$. -/
theorem sum_agentBlock_toEuclideanLin_constraintB (src tgt : Fin m → Fin n) (l : Fin n)
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    ∑ i : Fin n, agentBlock (Matrix.toEuclideanLin (constraintB src tgt l d) y) i =
      anchorBlock y := by
  have hterm : ∀ i : Fin n, agentBlock (Matrix.toEuclideanLin (constraintB src tgt l d) y) i =
      SimpleGraph.blockIncidence src tgt (agentBlock (edgeConcat y)) i +
        (if i = l then anchorBlock y else 0) := fun i ↦ by
    rw [toEuclideanLin_constraintB_eq_add, agentBlock_add, agentBlock_toEuclideanLin_blockIncA,
      agentBlock_toEuclideanLin_blockAnchorE]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, SimpleGraph.sum_blockIncidence, zero_add, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ l)]

private lemma globalObjective_le_and_unique_of_subgradient (hn : 0 < n)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) {z₁ : EuclideanSpace ℝ (Fin d)}
    (hsub : -∇ (globalSmoothCost f) z₁ ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g z₁) :
    (∀ w, globalObjective f g z₁ ≤ globalObjective f g w) ∧
      ∀ z₂, (∀ w, globalObjective f g z₂ ≤ globalObjective f g w) → z₂ = z₁ := by
  have hS := hf.hasBoundedHessianSingle_globalSmoothCost hn
  have hbot₁ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) hsub
  have htop₁ := TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) hsub
  have hquad_gap : ∀ w, g w ≠ ⊤ → globalSmoothCost f z₁ + (g z₁).toReal +
      ((n : ℝ) * m_f / 2) * ‖w - z₁‖ ^ 2 ≤ globalSmoothCost f w + (g w).toReal := fun w hw_top ↦ by
    have hsg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hsub hw_top
    simp only [innerₗ_apply_apply, inner_neg_right] at hsg; rw [real_inner_comm] at hsg
    linarith [hS.quadratic_lower_bound z₁ w]
  have hmin : ∀ w, globalObjective f g z₁ ≤ globalObjective f g w := fun w ↦ by
    rcases eq_or_ne (g w) ⊤ with hw_top | hw_top
    · simp only [globalObjective_apply, hw_top, EReal.coe_add_top, le_top]
    · rw [globalObjective_apply, globalObjective_apply, ← EReal.coe_toReal htop₁ hbot₁,
        ← EReal.coe_toReal hw_top (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ _) hsub w),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hquad_gap w hw_top,
        mul_nonneg (div_nonneg hS.1.le zero_le_two) (sq_nonneg ‖w - z₁‖)]
  refine ⟨hmin, fun z₂ hz₂ ↦ ?_⟩
  have hle₂₁ : globalObjective f g z₂ ≤ globalObjective f g z₁ := hz₂ z₁
  have hz₁_ne_top : globalObjective f g z₁ ≠ ⊤ := by
    rw [globalObjective_apply, ← EReal.coe_toReal htop₁ hbot₁, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hz₂_top : g z₂ ≠ ⊤ := fun htop₂ ↦ hz₁_ne_top (top_le_iff.mp
    (by simpa [globalObjective_apply, htop₂, EReal.coe_add_top] using hle₂₁))
  rw [globalObjective_apply, globalObjective_apply,
    ← EReal.coe_toReal hz₂_top (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ _) hsub z₂),
    ← EReal.coe_toReal htop₁ hbot₁, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle₂₁
  have hsq_le : ‖z₂ - z₁‖ ^ 2 ≤ 0 := by nlinarith [hquad_gap z₂ hz₂_top, div_pos hS.1 zero_lt_two]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (z₂ - z₁), sq_nonneg ‖z₂ - z₁‖]) (norm_nonneg _)))

/-- On a connected graph $G$, any KKT solution satisfies
$x_\star = [\hat{z}_\star^\top, \dots, \hat{z}_\star^\top]^\top$. -/
theorem IsKKTSolution.eq_constAgentBlocks (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar)
    (h : G.IsGraphOrientation src tgt) (hconn : G.Connected) :
    xStar = constAgentBlocks n zHatStar :=
  (toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff_eq_constAgentBlocks
    h hconn l xStar zHatStar).mp (sub_eq_zero.mp hkkt.2.2)

/-- On a connected graph $G$ with differentiable $f^i$,
$y_\star^{m+1} = -\nabla \left(\sum_{i=1}^n f^i\right)(\hat{z}_\star)$. -/
theorem IsKKTSolution.anchorBlock_eq_neg_gradient
    (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar) (h : G.IsGraphOrientation src tgt)
    (hconn : G.Connected) (hf : ∀ i : Fin n, Differentiable ℝ (f i)) :
    anchorBlock yStar = -∇ (globalSmoothCost f) zHatStar := by
  have hx := hkkt.eq_constAgentBlocks h hconn
  have hsum0 : ∑ i : Fin n, agentBlock (∇ (stackedSmoothCost f) xStar +
      Matrix.toEuclideanLin (constraintB src tgt l d) yStar) i = 0 := by rw [hkkt.1]; simp
  simp_rw [agentBlock_add] at hsum0
  rw [Finset.sum_add_distrib, sum_agentBlock_toEuclideanLin_constraintB, show
      ∑ i : Fin n, agentBlock (∇ (stackedSmoothCost f) xStar) i =
        ∇ (globalSmoothCost f) zHatStar by
    rw [gradient_globalSmoothCost hf zHatStar]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [agentBlock_gradient_stackedSmoothCost hf, hx, agentBlock_constAgentBlocks]] at hsum0
  exact eq_neg_of_add_eq_zero_right hsum0

/-- On a connected graph $G$ with differentiable $f^i$,
$-\nabla \left(\sum_{i=1}^n f^i\right)(\hat{z}_\star) \in \partial g(\hat{z}_\star)$. -/
theorem IsKKTSolution.neg_gradient_mem_subdifferential
    (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar) (h : G.IsGraphOrientation src tgt)
    (hconn : G.Connected) (hf : ∀ i : Fin n, Differentiable ℝ (f i)) :
    -∇ (globalSmoothCost f) zHatStar ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g zHatStar := by
  rw [← hkkt.anchorBlock_eq_neg_gradient h hconn hf]; exact hkkt.2.1

/-- On a connected graph $G$ under `IsTwiceDiffBoundedHessian m_f M_f f`, $\hat{z}_\star$ globally
minimizes `globalObjective f g`. -/
theorem IsKKTSolution.globalObjective_le (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar)
    (h : G.IsGraphOrientation src tgt) (hconn : G.Connected)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) :
    ∀ w : EuclideanSpace ℝ (Fin d), globalObjective f g zHatStar ≤ globalObjective f g w :=
  (globalObjective_le_and_unique_of_subgradient l.pos hf
    (hkkt.neg_gradient_mem_subdifferential h hconn fun i ↦ (hf.2.2 i).1)).1

/-- **Primal uniqueness of KKT solutions** on a connected graph $G$. -/
theorem IsKKTSolution.primal_unique {x₁ x₂ : EuclideanSpace ℝ (Fin n × Fin d)}
    {z₁ z₂ : EuclideanSpace ℝ (Fin d)} {y₁ y₂ : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hkkt₁ : IsKKTSolution src tgt l f g x₁ z₁ y₁) (hkkt₂ : IsKKTSolution src tgt l f g x₂ z₂ y₂)
    (h : G.IsGraphOrientation src tgt) (hconn : G.Connected)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) : x₁ = x₂ ∧ z₁ = z₂ := by
  have hz : z₁ = z₂ := ((globalObjective_le_and_unique_of_subgradient l.pos hf
    (hkkt₁.neg_gradient_mem_subdifferential h hconn fun i ↦ (hf.2.2 i).1)).2 z₂
    (hkkt₂.globalObjective_le h hconn hf)).symm
  exact ⟨by rw [hkkt₁.eq_constAgentBlocks h hconn, hkkt₂.eq_constAgentBlocks h hconn, hz], hz⟩

end KKTConditions

/-! ### 4. Global minimizer existence, unique dual in $\mathrm{range}(B^\top)$, and optima -/

section ExistenceAndDualUniqueness

variable {n m d : ℕ} {G : SimpleGraph (Fin n)} {src tgt : Fin m → Fin n} {l : Fin n}
  {m_f M_f : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EReal}

private lemma exists_neg_gradient_mem_subdifferential_globalSmoothCost (hn : 0 < n)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) (hg : IsClosedProperConvex g) :
    ∃ xHatStar : EuclideanSpace ℝ (Fin d), -∇ (globalSmoothCost f) xHatStar ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g xHatStar := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, ?_⟩; have hmem := inv_mu_smul_sub_mem_subdifferential_proxOp hg zero_lt_one 0
    rwa [Subsingleton.elim ((1 : ℝ)⁻¹ • (0 - proxOp 1 g 0)) (-∇ (globalSmoothCost f) 0),
      Subsingleton.elim (proxOp 1 g 0) 0] at hmem
  · set S := globalSmoothCost f; have hS := hf.hasBoundedHessianSingle_globalSmoothCost hn
    set μ_S : ℝ := (n : ℝ) * m_f; set L_S : ℝ := (n : ℝ) * M_f
    have hsum_pos : 0 < μ_S + L_S := add_pos hS.1 hS.2.1
    have hμL : μ_S ≤ L_S := mul_le_mul_of_nonneg_left (hf.le_of_pos hn hd) (Nat.cast_nonneg n)
    set τ : ℝ := 2 / (μ_S + L_S); have hτ_pos : 0 < τ := div_pos zero_lt_two hsum_pos
    set q : ℝ := (L_S - μ_S) / (μ_S + L_S)
    have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr hμL) hsum_pos.le
    have hq_lt : q < 1 := (div_lt_one hsum_pos).mpr (by linarith [hS.1])
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun u ↦ proxOp τ g (u - τ • ∇ S u)
    have hlip : LipschitzWith (Real.toNNReal q) T := by
      refine LipschitzWith.of_dist_le_mul fun u w ↦ ?_
      rw [Real.coe_toNNReal q hq_nn, dist_eq_norm, dist_eq_norm]
      have hprox : ‖T u - T w‖ ≤ ‖(u - w) - τ • (∇ S u - ∇ S w)‖ := by
        have hstep := norm_proxOp_sub_le hg hτ_pos (u - τ • ∇ S u) (w - τ • ∇ S w)
        rwa [show (u - τ • ∇ S u) - (w - τ • ∇ S w) = (u - w) - τ • (∇ S u - ∇ S w) by
          rw [smul_sub]; abel] at hstep
      have hexp : ‖(u - w) - τ • (∇ S u - ∇ S w)‖ ^ 2 =
          ‖u - w‖ ^ 2 - 2 * τ * ⟪u - w, ∇ S u - ∇ S w⟫_ℝ + τ ^ 2 * ‖∇ S u - ∇ S w‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hτ_pos.le,
          mul_pow]; ring
      have hmul_coco := mul_le_mul_of_nonneg_left (hS.nesterov_cocoercivity u w)
        (by positivity : 0 ≤ 2 * τ)
      have htau_grad : 2 * τ * (1 / (μ_S + L_S) * ‖∇ S u - ∇ S w‖ ^ 2) =
          τ ^ 2 * ‖∇ S u - ∇ S w‖ ^ 2 := by simp only [τ]; field_simp [hsum_pos.ne']
      have htau_norm : 1 - 2 * τ * (μ_S * L_S / (μ_S + L_S)) = q ^ 2 := by
        simp only [τ, q]; field_simp [hsum_pos.ne']; ring
      have hsq_bound : ‖T u - T w‖ ^ 2 ≤ (q * ‖u - w‖) ^ 2 := by
        have h3 : ‖u - w‖ ^ 2 - 2 * τ * (μ_S * L_S / (μ_S + L_S) * ‖u - w‖ ^ 2) =
            q ^ 2 * ‖u - w‖ ^ 2 := by rw [← htau_norm]; ring
        exact (pow_le_pow_left₀ (norm_nonneg _) hprox 2).trans (by rw [mul_pow]; linarith)
      exact (abs_le_of_sq_le_sq' hsq_bound (mul_nonneg hq_nn (norm_nonneg _))).2
    have hcontr : ContractingWith (Real.toNNReal q) T :=
      ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal q hq_nn, NNReal.coe_one]; exact hq_lt, hlip⟩
    let xHatStar := hcontr.fixedPoint T
    have hfix : proxOp τ g (xHatStar - τ • ∇ S xHatStar) = xHatStar := hcontr.fixedPoint_isFixedPt
    have hsub := inv_mu_smul_sub_mem_subdifferential_proxOp hg hτ_pos (xHatStar - τ • ∇ S xHatStar)
    rw [hfix, show τ⁻¹ • ((xHatStar - τ • ∇ S xHatStar) - xHatStar) = -∇ S xHatStar by
      rw [show (xHatStar - τ • ∇ S xHatStar) - xHatStar = -(τ • ∇ S xHatStar) by abel,
        smul_neg, smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]] at hsub
    exact ⟨xHatStar, hsub⟩

/-- **Existence and uniqueness of the centralized global composite minimizer** on $\mathbb{R}^d$. -/
theorem existsUnique_globalObjective_minimizer (hn : 0 < n)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) (hg : IsClosedProperConvex g) :
    ∃! xHatStar, ∀ w, globalObjective f g xHatStar ≤ globalObjective f g w := by
  obtain ⟨xHatStar, hsub⟩ := exists_neg_gradient_mem_subdifferential_globalSmoothCost hn hf hg
  obtain ⟨hmin, huniq⟩ := globalObjective_le_and_unique_of_subgradient hn hf hsub
  exact ⟨xHatStar, hmin, huniq⟩

/-- First-order subdifferential characterization of minimizing `globalObjective f g`. -/
theorem forall_globalObjective_le_iff_neg_gradient_mem_subdifferential (hn : 0 < n)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) (hg : IsClosedProperConvex g)
    (xHatStar : EuclideanSpace ℝ (Fin d)) :
    (∀ w, globalObjective f g xHatStar ≤ globalObjective f g w) ↔
      -∇ (globalSmoothCost f) xHatStar ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g xHatStar := by
  obtain ⟨x₀, hsub₀⟩ := exists_neg_gradient_mem_subdifferential_globalSmoothCost hn hf hg
  obtain ⟨_, huniq₀⟩ := globalObjective_le_and_unique_of_subgradient hn hf hsub₀
  exact ⟨fun hmin ↦ huniq₀ xHatStar hmin ▸ hsub₀,
    fun hsub ↦ (globalObjective_le_and_unique_of_subgradient hn hf hsub).1⟩

private lemma toEuclideanLin_mul_apply {N K M : Type*} [Fintype K] [Fintype M]
    [DecidableEq K] [DecidableEq M] (A : Matrix N K ℝ) (C : Matrix K M ℝ)
    (v : EuclideanSpace ℝ M) :
    Matrix.toEuclideanLin (A * C) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin C v) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {N : Type*} [Fintype N] [DecidableEq N]
    (v : EuclideanSpace ℝ N) : Matrix.toEuclideanLin (1 : Matrix N N ℝ) v = v := by ext i; simp

private lemma toEuclideanLin_constraintB_inv_cancel (h : G.IsGraphOrientation src tgt)
    (hconn : G.Connected) (l : Fin n) (u : EuclideanSpace ℝ (Fin n × Fin d)) :
    Matrix.toEuclideanLin (constraintB src tgt l d) (Matrix.toEuclideanLin (constraintB src tgt l
      d)ᵀ (Matrix.toEuclideanLin (constraintB src tgt l d * (constraintB src tgt l d)ᵀ)⁻¹ u)) =
      u := by
  set B := constraintB src tgt l d; set P := B * Bᵀ
  have hdet : IsUnit P.det :=
    isUnit_iff_ne_zero.mpr (posDef_constraintB_mul_transpose h hconn l d).det_pos.ne'
  rw [← toEuclideanLin_mul_apply B Bᵀ, ← toEuclideanLin_mul_apply P P⁻¹,
    Matrix.mul_nonsing_inv P hdet, toEuclideanLin_one_apply]

/-- **Range-projection existence and uniqueness for optimal dual multipliers** in
$\mathrm{range}(B^\top)$. -/
theorem existsUnique_dual_mem_range_of_isKKTSolution
    {xStar : EuclideanSpace ℝ (Fin n × Fin d)} {zHatStar : EuclideanSpace ℝ (Fin d)}
    {y₀ : EuclideanSpace ℝ (Fin (m + 1) × Fin d)} (h : G.IsGraphOrientation src tgt)
    (hconn : G.Connected) (hkkt₀ : IsKKTSolution src tgt l f g xStar zHatStar y₀) :
    ∃! yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d),
      yStar ∈ LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ) ∧
        IsKKTSolution src tgt l f g xStar zHatStar yStar := by
  set B := constraintB src tgt l d; set P := B * Bᵀ
  have hdet : IsUnit P.det :=
    isUnit_iff_ne_zero.mpr (posDef_constraintB_mul_transpose h hconn l d).det_pos.ne'
  let uStar := Matrix.toEuclideanLin P⁻¹ (Matrix.toEuclideanLin B y₀)
  let yStar := Matrix.toEuclideanLin Bᵀ uStar
  have hByStar : Matrix.toEuclideanLin B yStar = Matrix.toEuclideanLin B y₀ :=
    toEuclideanLin_constraintB_inv_cancel h hconn l (Matrix.toEuclideanLin B y₀)
  have hanc : anchorBlock yStar = anchorBlock y₀ := by
    rw [← sum_agentBlock_toEuclideanLin_constraintB src tgt l yStar, hByStar,
      sum_agentBlock_toEuclideanLin_constraintB src tgt l y₀]
  refine ⟨yStar, ⟨⟨uStar, rfl⟩, hByStar ▸ hkkt₀.1, hanc ▸ hkkt₀.2.1, hkkt₀.2.2⟩, ?_⟩
  rintro y' ⟨⟨u', rfl⟩, hkkt'⟩
  have hPu : Matrix.toEuclideanLin P u' = Matrix.toEuclideanLin B y₀ := by
    rw [toEuclideanLin_mul_apply B Bᵀ u']
    exact (eq_neg_of_add_eq_zero_right hkkt'.1).trans
      (eq_neg_of_add_eq_zero_right hkkt₀.1).symm
  have hu' : u' = uStar := by
    calc
      u' = Matrix.toEuclideanLin 1 u' := (toEuclideanLin_one_apply u').symm
      _ = Matrix.toEuclideanLin (P⁻¹ * P) u' := by rw [Matrix.nonsing_inv_mul P hdet]
      _ = uStar := by rw [toEuclideanLin_mul_apply P⁻¹ P u', hPu]
  rw [hu']

/-- Canonical optimal anchor variable $\hat{z}_\star \in \mathbb{R}^d$ minimizing
`globalObjective f g`. -/
noncomputable def optimalAnchorZHat (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃ xHatStar, ∀ w, globalObjective f g xHatStar ≤ globalObjective f g w)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional formula for `DNADMM.optimalAnchorZHat`. -/
lemma optimalAnchorZHat_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) :
    optimalAnchorZHat f g = @dite _
      (∃ xHatStar, ∀ w, globalObjective f g xHatStar ≤ globalObjective f g w)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Specification of `optimalAnchorZHat`: global optimality and subdifferential inclusion. -/
theorem optimalAnchorZHat_spec (hn : 0 < n) (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (hg : IsClosedProperConvex g) :
    (∀ w, globalObjective f g (optimalAnchorZHat f g) ≤ globalObjective f g w) ∧
      -∇ (globalSmoothCost f) (optimalAnchorZHat f g) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g (optimalAnchorZHat f g) := by
  have hex := (existsUnique_globalObjective_minimizer hn hf hg).exists
  have hmin : ∀ w, globalObjective f g (optimalAnchorZHat f g) ≤ globalObjective f g w := by
    rw [optimalAnchorZHat_def, dite_eq_left hex]; exact Classical.choose_spec hex
  exact ⟨hmin, (forall_globalObjective_le_iff_neg_gradient_mem_subdifferential hn hf hg _).mp hmin⟩

/-- Uniqueness characterization of `optimalAnchorZHat`. -/
theorem optimalAnchorZHat_eq (hn : 0 < n) (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (hg : IsClosedProperConvex g) {zHat : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ w, globalObjective f g zHat ≤ globalObjective f g w) :
    zHat = optimalAnchorZHat f g :=
  (existsUnique_globalObjective_minimizer hn hf hg).unique hmin (optimalAnchorZHat_spec hn hf hg).1

/-- Canonical stacked optimal primal vector $x_\star \in \mathbb{R}^{nd}$. -/
noncomputable def optimalPrimalX (n : ℕ) {d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) : EuclideanSpace ℝ (Fin n × Fin d) :=
  constAgentBlocks n (optimalAnchorZHat f g)

/-- Definitional formula for `DNADMM.optimalPrimalX`. -/
lemma optimalPrimalX_def (n : ℕ) {d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) :
    optimalPrimalX n f g = constAgentBlocks n (optimalAnchorZHat f g) := rfl

@[simp, grind =] lemma agentBlock_optimalPrimalX (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (i : Fin n) :
    agentBlock (optimalPrimalX n f g) i = optimalAnchorZHat f g := by
  rw [optimalPrimalX_def, agentBlock_constAgentBlocks]

/-- Canonical embedded optimal nonsmooth variable $z_\star \in \mathbb{R}^{(m+1)d}$. -/
noncomputable def optimalPrimalZ {n d : ℕ} (m : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) : EuclideanSpace ℝ (Fin (m + 1) × Fin d) :=
  embedAnchor m (optimalAnchorZHat f g)

/-- Definitional formula for `DNADMM.optimalPrimalZ`. -/
lemma optimalPrimalZ_def {n d : ℕ} (m : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) :
    optimalPrimalZ m f g = embedAnchor m (optimalAnchorZHat f g) := rfl

@[simp, grind =] lemma anchorBlock_optimalPrimalZ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) :
    anchorBlock (optimalPrimalZ m f g) = optimalAnchorZHat f g := by
  rw [optimalPrimalZ_def, anchorBlock_embedAnchor]

@[simp, grind =] lemma edgeBlock_optimalPrimalZ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (e : Fin m) :
    edgeBlock (optimalPrimalZ m f g) e = 0 := by rw [optimalPrimalZ_def, edgeBlock_embedAnchor]

@[simp, grind =] lemma edgeConcat_optimalPrimalZ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) :
    edgeConcat (optimalPrimalZ m f g) = 0 := by rw [optimalPrimalZ_def, edgeConcat_embedAnchor]

@[simp] theorem toEuclideanLin_constraintB_transpose_optimalPrimalX (src tgt : Fin m → Fin n)
    (l : Fin n) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal) :
    Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ (optimalPrimalX n f g) =
      optimalPrimalZ m f g := by
  rw [optimalPrimalX_def, optimalPrimalZ_def, toEuclideanLin_constraintB_transpose_constAgentBlocks]

@[simp] theorem toEuclideanLin_blockIncA_transpose_optimalPrimalX (src tgt : Fin m → Fin n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal) :
    Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ (optimalPrimalX n f g) = 0 :=
  ext_agentBlock fun _ ↦ by simp

/-- Canonical optimal dual multiplier $y_\star = -B^\top (B B^\top)^{-1} \nabla F(x_\star)$. -/
noncomputable def optimalDualY (src tgt : Fin m → Fin n) (l : Fin n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal) :
    EuclideanSpace ℝ (Fin (m + 1) × Fin d) :=
  -Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ (Matrix.toEuclideanLin
    (constraintB src tgt l d * (constraintB src tgt l d)ᵀ)⁻¹
    (∇ (stackedSmoothCost f) (optimalPrimalX n f g)))

/-- Definitional formula for `DNADMM.optimalDualY`. -/
lemma optimalDualY_def (src tgt : Fin m → Fin n) (l : Fin n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal) :
    optimalDualY src tgt l f g = -Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ
      (Matrix.toEuclideanLin (constraintB src tgt l d * (constraintB src tgt l d)ᵀ)⁻¹
        (∇ (stackedSmoothCost f) (optimalPrimalX n f g))) := rfl

/-- `optimalDualY src tgt l f g` always lies in $\mathrm{range}(B^\top)$. -/
theorem optimalDualY_mem_range (src tgt : Fin m → Fin n) (l : Fin n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal) :
    optimalDualY src tgt l f g ∈
      LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ) :=
  ⟨-Matrix.toEuclideanLin (constraintB src tgt l d * (constraintB src tgt l d)ᵀ)⁻¹
      (∇ (stackedSmoothCost f) (optimalPrimalX n f g)), by rw [map_neg, ← optimalDualY_def]⟩

/-- `(optimalPrimalX n f g, optimalAnchorZHat f g, optimalDualY src tgt l f g)` satisfies
`IsKKTSolution` on a connected oriented graph. -/
theorem isKKTSolution_optimal (h : G.IsGraphOrientation src tgt) (hconn : G.Connected) (l : Fin n)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) (hg : IsClosedProperConvex g) :
    IsKKTSolution src tgt l f g
      (optimalPrimalX n f g) (optimalAnchorZHat f g) (optimalDualY src tgt l f g) := by
  have hBy : Matrix.toEuclideanLin (constraintB src tgt l d) (optimalDualY src tgt l f g) =
      -∇ (stackedSmoothCost f) (optimalPrimalX n f g) := by
    rw [optimalDualY_def, map_neg, neg_inj]
    exact toEuclideanLin_constraintB_inv_cancel h hconn l _
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f i) := fun i ↦ (hf.2.2 i).1
  have hanc : anchorBlock (optimalDualY src tgt l f g) =
      -∇ (globalSmoothCost f) (optimalAnchorZHat f g) := by
    rw [← sum_agentBlock_toEuclideanLin_constraintB src tgt l _, hBy,
      gradient_globalSmoothCost hdiff]; simp_rw [agentBlock_neg]; rw [Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by
      rw [agentBlock_gradient_stackedSmoothCost hdiff, agentBlock_optimalPrimalX])
  refine ⟨by rw [hBy, add_neg_cancel], hanc ▸ (optimalAnchorZHat_spec l.pos hf hg).2, ?_⟩
  rw [toEuclideanLin_constraintB_transpose_optimalPrimalX, optimalPrimalZ_def, sub_self]

/-- Combined range-membership and KKT optimality specification for `optimalDualY`. -/
theorem optimalDualY_spec (h : G.IsGraphOrientation src tgt) (hconn : G.Connected) (l : Fin n)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) (hg : IsClosedProperConvex g) :
    optimalDualY src tgt l f g ∈
        LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ) ∧
      IsKKTSolution src tgt l f g
        (optimalPrimalX n f g) (optimalAnchorZHat f g) (optimalDualY src tgt l f g) :=
  ⟨optimalDualY_mem_range src tgt l f g, isKKTSolution_optimal h hconn l hf hg⟩

/-- Uniqueness of `optimalPrimalX` among KKT solutions on a connected oriented graph. -/
theorem optimalPrimalX_eq {xStar : EuclideanSpace ℝ (Fin n × Fin d)}
    {zHatStar : EuclideanSpace ℝ (Fin d)} {yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (h : G.IsGraphOrientation src tgt) (hconn : G.Connected)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) (hg : IsClosedProperConvex g)
    (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar) : xStar = optimalPrimalX n f g :=
  (hkkt.primal_unique (isKKTSolution_optimal h hconn l hf hg) h hconn hf).1

/-- Uniqueness of `optimalPrimalZ` among KKT solutions on a connected oriented graph. -/
theorem optimalPrimalZ_eq {xStar : EuclideanSpace ℝ (Fin n × Fin d)}
    {zHatStar : EuclideanSpace ℝ (Fin d)} {yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (h : G.IsGraphOrientation src tgt) (hconn : G.Connected)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) (hg : IsClosedProperConvex g)
    (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar) :
    embedAnchor m zHatStar = optimalPrimalZ m f g := by
  rw [optimalPrimalZ_def, (hkkt.primal_unique (isKKTSolution_optimal h hconn l hf hg) h hconn hf).2]

/-- Uniqueness of `optimalDualY` among KKT dual multipliers in $\mathrm{range}(B^\top)$. -/
theorem optimalDualY_eq {xStar : EuclideanSpace ℝ (Fin n × Fin d)}
    {zHatStar : EuclideanSpace ℝ (Fin d)} {yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (h : G.IsGraphOrientation src tgt) (hconn : G.Connected)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) (hg : IsClosedProperConvex g)
    (hyStar : yStar ∈ LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ))
    (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar) :
    yStar = optimalDualY src tgt l f g := by
  obtain ⟨hx, hz⟩ := hkkt.primal_unique (isKKTSolution_optimal h hconn l hf hg) h hconn hf
  exact (existsUnique_dual_mem_range_of_isKKTSolution h hconn
    (isKKTSolution_optimal h hconn l hf hg)).unique ⟨hyStar, hx ▸ hz ▸ hkkt⟩
    (optimalDualY_spec h hconn l hf hg)

/-- **Existence and uniqueness of the full primal-dual KKT triple in $\mathrm{range}(B^\top)$**. -/
theorem existsUnique_kktSolution_mem_range (h : G.IsGraphOrientation src tgt)
    (hconn : G.Connected) (l : Fin n) (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (hg : IsClosedProperConvex g) :
    ∃! p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin (m + 1) × Fin d),
      p.2.2 ∈ LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ) ∧
        IsKKTSolution src tgt l f g p.1 p.2.1 p.2.2 := by
  refine ⟨(optimalPrimalX n f g, optimalAnchorZHat f g, optimalDualY src tgt l f g),
    optimalDualY_spec h hconn l hf hg, ?_⟩
  rintro ⟨x', zHat', y'⟩ ⟨hy', hkkt'⟩
  obtain ⟨hx, hz⟩ := hkkt'.primal_unique (isKKTSolution_optimal h hconn l hf hg) h hconn hf
  exact Prod.ext hx (Prod.ext hz (optimalDualY_eq h hconn hf hg hy' hkkt'))

/-- Non-degenerate 3-agent, 2-dimensional distributed LASSO witness on $P_3$. -/
theorem pathGraph_three_kkt_witness :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let src := canonicalSrc G; let tgt := canonicalTgt G
    let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ ↦ lassoLocalCost (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
    let g : EuclideanSpace ℝ (Fin 2) → EReal := l1NormEReal 2
    G.IsGraphOrientation src tgt ∧ G.Connected ∧ IsTwiceDiffBoundedHessian 1 1 f ∧
      IsClosedProperConvex g ∧
      optimalDualY src tgt 0 f g ∈
        LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt 0 2)ᵀ) ∧
      IsKKTSolution src tgt 0 f g
        (optimalPrimalX 3 f g) (optimalAnchorZHat f g) (optimalDualY src tgt 0 f g) := by
  dsimp only
  have horient := isGraphOrientation_canonical (SimpleGraph.pathGraph 3)
  have hconn : (SimpleGraph.pathGraph 3).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by decide)
  have hf := isTwiceDiffBoundedHessian_lassoLocalCost (n := 3)
    (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0) zero_lt_one zero_lt_one fun _ ↦ by simp
  obtain ⟨hmem, hkkt⟩ := optimalDualY_spec horient hconn 0 hf (isClosedProperConvex_l1NormEReal 2)
  exact ⟨horient, hconn, hf, isClosedProperConvex_l1NormEReal 2, hmem, hkkt⟩

end ExistenceAndDualUniqueness

end Papers.arxiv_2109_14243
