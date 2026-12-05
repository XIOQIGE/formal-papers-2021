module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Maryam Kamgarpour, Andreas
   Krause, Kfir Yehuda Levy, "Fast Projection Onto Convex Smooth Constraints", arXiv:2109.09835v1,
   https://arxiv.org/abs/2109.09835. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2109_09835.CuttingPlane
public import Papers.arxiv_2109_09835.Defs
public import Papers.arxiv_2109_09835.NesterovAGD

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dual Differentiability, $\varepsilon$-Optimal Dual Balls, and Approximate Primal-Dual Oracles

Exact Fréchet differentiability and Lipschitz smoothness of the projection dual objective
$d(\lambda)$, existence of an $\ell_\infty$-ball of $\varepsilon$-optimal dual solutions, and
approximate primal-dual gradient/value oracle guarantees via Nesterov AGD (together with
self-contained global-$G$-Lipschitz Slater formulations and sharpness counterexamples) for
`arXiv:2109.09835v1`, proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_09835.dualGrad`,
  `Papers.arxiv_2109_09835.norm_primalMinimizer_sub_le_of_lipschitz`,
  `Papers.arxiv_2109_09835.norm_dualGrad_sub_le_of_lipschitz`,
  `Papers.arxiv_2109_09835.continuousOn_primalMinimizer`,
  `Papers.arxiv_2109_09835.hasFDerivWithinAt_dualObj`,
  `Papers.arxiv_2109_09835.hasFDerivAt_dualObj_of_pos`,
  `Papers.arxiv_2109_09835.dualObj_le_add_inner_dualGrad`,
  `Papers.arxiv_2109_09835.dualObj_ge_add_inner_sub_quad_of_lipschitz`,
  `Papers.arxiv_2109_09835.dualObj_sub_le_of_lipschitz`,
  `Papers.arxiv_2109_09835.dualObj_sub_le_linfNorm_of_global_lipschitz`,
  `Papers.arxiv_2109_09835.norm_dualGrad_sub_sq_le_of_isMaxOn`: dual gradient
  $\nabla d(\lambda) = \mathbf{h}(x^*_\lambda)$, Lipschitz stability, Fréchet differentiability on
  `dualCone m` and its interior, quadratic smoothness, $\ell_\infty$ suboptimality bound, and
  constrained gradient-to-gap bound.
* `Papers.arxiv_2109_09835.not_primalMinimizer_lipschitz_of_local_conv_lipschitz`,
  `Papers.arxiv_2109_09835.dualSolRadius`,
  `Papers.arxiv_2109_09835.exists_linfBall_epsOpt_dualBox_of_nonneg`,
  `Papers.arxiv_2109_09835.exists_linfBall_epsOpt_dualBox`,
  `Papers.arxiv_2109_09835.exists_linfBall_epsOpt_dualBox_of_global_lipschitz`,
  `Papers.arxiv_2109_09835.not_exists_linfBall_dualBox_of_gt_R`,
  `Papers.arxiv_2109_09835.not_exists_linfBall_dualBox_witness`: local-vs-global Lipschitz
  counterexample and $\ell_\infty$-ball containment in $\varepsilon$-optimal dual solutions.
* `Papers.arxiv_2109_09835.primalDualOracleNesterov`,
  `Papers.arxiv_2109_09835.internalIterBound`,
  `Papers.arxiv_2109_09835.approx_oracle_bounds_of_lagrangian_sub_le`,
  `Papers.arxiv_2109_09835.norm_sub_primalMinimizer_sq_le_two_mul`,
  `Papers.arxiv_2109_09835.primalDualOracleNesterov_guarantees`,
  `Papers.arxiv_2109_09835.primalDualOracleNesterov_guarantees_of_global_lipschitz`,
  `Papers.arxiv_2109_09835.constraint_scaling_invariance`: approximate primal-dual oracle via
  Nesterov AGD, internal iteration bound $T_{\mathrm{Internal}}$, and scaling invariance.

## Source correspondence

From `main.tex` and `appendix.tex`
(`arXiv:2109.09835v1`):
* `main.tex:553-567`, `main.tex:654-661`, `appendix.tex:660-748`: `dualGrad`,
  `norm_primalMinimizer_sub_le_of_lipschitz`, `norm_dualGrad_sub_le_of_lipschitz`,
  `continuousOn_primalMinimizer`, `hasFDerivWithinAt_dualObj`, `hasFDerivAt_dualObj_of_pos`,
  `dualObj_le_add_inner_dualGrad`, `dualObj_ge_add_inner_sub_quad_of_lipschitz`,
  `dualObj_sub_le_of_lipschitz`, `dualObj_sub_le_linfNorm_of_global_lipschitz`,
  `norm_dualGrad_sub_sq_le_of_isMaxOn`.
* `main.tex:571-573`, `appendix.tex:750-763`: `dualSolRadius`,
  `exists_linfBall_epsOpt_dualBox_of_nonneg`, `exists_linfBall_epsOpt_dualBox`,
  `exists_linfBall_epsOpt_dualBox_of_global_lipschitz`, `not_exists_linfBall_dualBox_of_gt_R`,
  `not_exists_linfBall_dualBox_witness`.
* `main.tex:516-533`, `main.tex:577-598`, `appendix.tex:765-804`:
  `primalDualOracleNesterov`, `internalIterBound`, `approx_oracle_bounds_of_lagrangian_sub_le`,
  `norm_sub_primalMinimizer_sq_le_two_mul`, `primalDualOracleNesterov_guarantees`,
  `primalDualOracleNesterov_guarantees_of_global_lipschitz`, `constraint_scaling_invariance`.

## Formalization Notes

1. **Global vs. local Lipschitzness in `main.tex:284-288` and `main.tex:553-562`
   (`arXiv:2109.09835v1`)**: `main.tex:284-286` assumes $h_i$ is $G$-Lipschitz only on
   $\mathrm{conv}(\mathcal{K} \cup \{x_0\})$, while Lemma 3.2(i) asserts global Lipschitz bounds on
   $\mathbb{R}_+^m$; an inactive nonlinear constraint can push $x^*_\lambda$ outside
   $\mathrm{conv}(\mathcal{K} \cup \{x_0\})$ even on `dualBox 3 R`
   (`not_primalMinimizer_lipschitz_of_local_conv_lipschitz`). Both bounds hold whenever $h_i$ is
   $G$-Lipschitz at $(x^*_{\lambda_1}, x^*_{\lambda_2})$ (and globally when $h_i$ is globally
   $G$-Lipschitz), and `hasFDerivWithinAt_dualObj` holds on `dualCone m` for arbitrary convex
   constraints.
2. **Radius vs. box size in Corollary 3.1 (`main.tex:571-573`, `appendix.tex:762`,
   `arXiv:2109.09835v1`)**: Containing an $\ell_\infty$-box of side length $r(\varepsilon)$ inside
   $[0, R]^m$ requires $r(\varepsilon) \le R$ (`exists_linfBall_epsOpt_dualBox`,
   `not_exists_linfBall_dualBox_of_gt_R`, `not_exists_linfBall_dualBox_witness`).
-/

public section
noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2109_09835

/-! ### 1. Dual Differentiability, Smoothness, and Local-vs-Global Counterexample -/

/-- Closed-form dual gradient map $\nabla d(\lambda) = \mathbf{h}(x^*_\lambda)$. -/
def dualGrad {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := constraintVec h (primalMinimizer x0 h lam)

/-- Definitional unfolding of `dualGrad`. -/
theorem dualGrad_def {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    dualGrad x0 h lam = constraintVec h (primalMinimizer x0 h lam) := by rfl

@[simp, grind =] theorem dualGrad_apply {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    dualGrad x0 h lam i = h i (primalMinimizer x0 h lam) := by rfl

/-- Pairwise localized Lipschitz stability of $x^*_\lambda$: if $\lambda_1, \lambda_2 \in
\mathrm{dualCone}\ m$ and $|h_i(x^*_{\lambda_1}) - h_i(x^*_{\lambda_2})| \le
G \|x^*_{\lambda_1} - x^*_{\lambda_2}\|$ ($0 \le G$), then
$\|x^*_{\lambda_1} - x^*_{\lambda_2}\| \le \sqrt{m}\, G \|\lambda_1 - \lambda_2\|$. -/
theorem norm_primalMinimizer_sub_le_of_lipschitz {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam1 lam2 : EuclideanSpace ℝ (Fin m)} {G : ℝ}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam1 : lam1 ∈ dualCone m) (hlam2 : lam2 ∈ dualCone m) (hG : 0 ≤ G)
    (hlip : ∀ i, |h i (primalMinimizer x0 h lam1) - h i (primalMinimizer x0 h lam2)| ≤
      G * ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖) :
    ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖ ≤ Real.sqrt m * G * ‖lam1 - lam2‖ := by
  set x1 := primalMinimizer x0 h lam1; set x2 := primalMinimizer x0 h lam2
  by_cases hzero : ‖x1 - x2‖ = 0
  · rw [hzero]; positivity
  · have hpos : 0 < ‖x1 - x2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hgrow : ‖x1 - x2‖ ^ 2 ≤ lagrangian x0 h x2 lam1 - lagrangian x0 h x1 lam1 := by
      have hq := norm_sub_primalMinimizer_sq_le x0 hh_cont hh_conv hlam1 x2
      rwa [norm_sub_rev x2 x1, dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv hlam1] at hq
    have hmin2 : lagrangian x0 h x2 lam2 ≤ lagrangian x0 h x1 lam2 :=
      primalMinimizer_isMinOn x0 hh_cont hh_conv hlam2 (mem_univ x1)
    have hdiff : lagrangian x0 h x2 lam1 - lagrangian x0 h x1 lam1 =
        (lagrangian x0 h x2 lam2 - lagrangian x0 h x1 lam2) +
          ⟪lam1 - lam2, constraintVec h x2 - constraintVec h x1⟫_ℝ := by
      simp only [lagrangian_def, inner_sub_left, inner_sub_right]; ring
    have hcs : ⟪lam1 - lam2, constraintVec h x2 - constraintVec h x1⟫_ℝ ≤
        ‖lam1 - lam2‖ * ‖constraintVec h x1 - constraintVec h x2‖ := by
      simpa only [norm_sub_rev (constraintVec h x2) (constraintVec h x1)] using
        real_inner_le_norm (lam1 - lam2) (constraintVec h x2 - constraintVec h x1)
    have hvec := mul_le_mul_of_nonneg_left (norm_constraintVec_sub_le hG hlip)
      (norm_nonneg (lam1 - lam2))
    have hsq : ‖x1 - x2‖ * ‖x1 - x2‖ ≤ (Real.sqrt m * G * ‖lam1 - lam2‖) * ‖x1 - x2‖ := by
      simpa [sq, mul_assoc, mul_left_comm, mul_comm] using
        (by linarith : ‖x1 - x2‖ ^ 2 ≤ ‖lam1 - lam2‖ * (Real.sqrt m * G * ‖x1 - x2‖))
    exact le_of_mul_le_mul_right hsq hpos

/-- Pairwise localized Lipschitz bound on `dualGrad`: under the hypotheses of
`norm_primalMinimizer_sub_le_of_lipschitz`,
$\|\nabla d(\lambda_1) - \nabla d(\lambda_2)\| \le m G^2 \|\lambda_1 - \lambda_2\|$. -/
theorem norm_dualGrad_sub_le_of_lipschitz {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam1 lam2 : EuclideanSpace ℝ (Fin m)} {G : ℝ}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam1 : lam1 ∈ dualCone m) (hlam2 : lam2 ∈ dualCone m) (hG : 0 ≤ G)
    (hlip : ∀ i, |h i (primalMinimizer x0 h lam1) - h i (primalMinimizer x0 h lam2)| ≤
      G * ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖) :
    ‖dualGrad x0 h lam1 - dualGrad x0 h lam2‖ ≤ m * G ^ 2 * ‖lam1 - lam2‖ := by
  rw [dualGrad_def, dualGrad_def]
  have h1 := norm_constraintVec_sub_le hG hlip
  have h2 := norm_primalMinimizer_sub_le_of_lipschitz x0 hh_cont hh_conv hlam1 hlam2 hG hlip
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  rw [show Real.sqrt m * G * (Real.sqrt m * G * ‖lam1 - lam2‖) =
    (Real.sqrt m * Real.sqrt m) * G ^ 2 * ‖lam1 - lam2‖ by ring,
    Real.mul_self_sqrt (Nat.cast_nonneg m)]

/-- Global-Lipschitz specialization of `norm_primalMinimizer_sub_le_of_lipschitz`. -/
theorem norm_primalMinimizer_sub_le_of_global_lipschitz {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam1 lam2 : EuclideanSpace ℝ (Fin m)} {G : ℝ}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam1 : lam1 ∈ dualCone m) (hlam2 : lam2 ∈ dualCone m) (hG : 0 ≤ G)
    (hlip : ∀ i x y, |h i x - h i y| ≤ G * ‖x - y‖) :
    ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖ ≤ Real.sqrt m * G * ‖lam1 - lam2‖ :=
  norm_primalMinimizer_sub_le_of_lipschitz x0 hh_cont hh_conv hlam1 hlam2 hG (fun i ↦ hlip i _ _)

/-- Global-Lipschitz specialization of `norm_dualGrad_sub_le_of_lipschitz`. -/
theorem norm_dualGrad_sub_le_of_global_lipschitz {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam1 lam2 : EuclideanSpace ℝ (Fin m)} {G : ℝ}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam1 : lam1 ∈ dualCone m) (hlam2 : lam2 ∈ dualCone m) (hG : 0 ≤ G)
    (hlip : ∀ i x y, |h i x - h i y| ≤ G * ‖x - y‖) :
    ‖dualGrad x0 h lam1 - dualGrad x0 h lam2‖ ≤ m * G ^ 2 * ‖lam1 - lam2‖ :=
  norm_dualGrad_sub_le_of_lipschitz x0 hh_cont hh_conv hlam1 hlam2 hG (fun i ↦ hlip i _ _)

/-- Region-restricted specialization of `norm_primalMinimizer_sub_le_of_lipschitz`. -/
theorem norm_primalMinimizer_sub_le_of_mapsTo_lipschitz {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {S : Set (EuclideanSpace ℝ (Fin n))} {lam1 lam2 : EuclideanSpace ℝ (Fin m)} {G : ℝ}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hΛ : Λ ⊆ dualCone m) (hmaps : MapsTo (primalMinimizer x0 h) Λ S)
    (hlip : ∀ i, ∀ x ∈ S, ∀ y ∈ S, |h i x - h i y| ≤ G * ‖x - y‖) (hG : 0 ≤ G)
    (hlam1 : lam1 ∈ Λ) (hlam2 : lam2 ∈ Λ) :
    ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖ ≤ Real.sqrt m * G * ‖lam1 - lam2‖ :=
  norm_primalMinimizer_sub_le_of_lipschitz x0 hh_cont hh_conv (hΛ hlam1) (hΛ hlam2) hG
    (fun i ↦ hlip i _ (hmaps hlam1) _ (hmaps hlam2))

/-- Region-restricted specialization of `norm_dualGrad_sub_le_of_lipschitz`. -/
theorem norm_dualGrad_sub_le_of_mapsTo_lipschitz {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {S : Set (EuclideanSpace ℝ (Fin n))} {lam1 lam2 : EuclideanSpace ℝ (Fin m)} {G : ℝ}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hΛ : Λ ⊆ dualCone m) (hmaps : MapsTo (primalMinimizer x0 h) Λ S)
    (hlip : ∀ i, ∀ x ∈ S, ∀ y ∈ S, |h i x - h i y| ≤ G * ‖x - y‖) (hG : 0 ≤ G)
    (hlam1 : lam1 ∈ Λ) (hlam2 : lam2 ∈ Λ) :
    ‖dualGrad x0 h lam1 - dualGrad x0 h lam2‖ ≤ m * G ^ 2 * ‖lam1 - lam2‖ :=
  norm_dualGrad_sub_le_of_lipschitz x0 hh_cont hh_conv (hΛ hlam1) (hΛ hlam2) hG
    (fun i ↦ hlip i _ (hmaps hlam1) _ (hmaps hlam2))

private lemma convex_sub_ge_neg_mul_norm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, -K * ‖x - x0‖ ≤ f x - f x0 := by
  obtain ⟨Knn, U, hU, hlip⟩ := hf.locallyLipschitz x0
  obtain ⟨δ, hδpos, hδU⟩ := Metric.mem_nhds_iff.1 hU
  have hball : LipschitzOnWith Knn f (Metric.ball x0 δ) := hlip.mono hδU
  refine ⟨(Knn : ℝ), Knn.coe_nonneg, fun x ↦ ?_⟩
  by_cases hx : ‖x - x0‖ < δ / 2
  · have hd := hball.dist_le_mul x (by rw [mem_ball, dist_eq_norm]; linarith) x0
      (mem_ball_self hδpos)
    rw [Real.dist_eq, dist_eq_norm] at hd; linarith [(abs_le.1 hd).1]
  · push Not at hx
    have hnorm_pos : 0 < ‖x - x0‖ := (half_pos hδpos).trans_le hx
    set t : ℝ := (δ / 2) / ‖x - x0‖
    have ht_pos : 0 < t := div_pos (half_pos hδpos) hnorm_pos
    have ht_le : t ≤ 1 := (div_le_one hnorm_pos).2 hx
    set z := (1 - t) • x0 + t • x
    have hz_sub : z - x0 = t • (x - x0) := by
      dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
    have hz_mem : z ∈ Metric.ball x0 δ := by
      rw [mem_ball, dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le,
        div_mul_cancel₀ _ hnorm_pos.ne']; linarith
    have hd := hball.dist_le_mul z hz_mem x0 (mem_ball_self hδpos)
    rw [Real.dist_eq, dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le] at hd
    have hcvx := hf.2 (mem_univ x0) (mem_univ x) (sub_nonneg.2 ht_le) ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hcvx
    have htf : f z - f x0 ≤ t * (f x - f x0) := by
      change f z ≤ (1 - t) * f x0 + t * f x at hcvx; linarith
    exact le_of_mul_le_mul_left (by linarith [(abs_le.1 hd).1] :
      t * (-(Knn : ℝ) * ‖x - x0‖) ≤ t * (f x - f x0)) ht_pos

private lemma exists_lipschitzOn_ball {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x0 : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x ∈ closedBall x0 R, ∀ y ∈ closedBall x0 R, |f x - f y| ≤ G * ‖x - y‖ := by
  have hcont : Continuous f := by simpa using hf.continuousOn isOpen_univ
  set r := max R 0 + 2
  have hbdd : Bornology.IsBounded (f '' ball x0 r) :=
    ((isCompact_closedBall x0 r).image hcont).isBounded.subset (image_mono ball_subset_closedBall)
  have hcb := hf.subset (subset_univ _) (convex_ball x0 r)
  obtain ⟨K, hK⟩ := hcb.exists_lipschitzOnWith_of_isBounded
    (r' := max R 0 + 1) (by dsimp only [r]; linarith) hbdd
  refine ⟨(K : ℝ), K.coe_nonneg, fun x hx y hy ↦ ?_⟩
  simpa [Real.dist_eq, dist_eq_norm] using hK.dist_le_mul x
    (mem_ball.2 ((mem_closedBall.1 hx).trans_lt (by linarith [le_max_left R 0]))) y
    (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith [le_max_left R 0])))

/-- Continuity of `primalMinimizer x0 h` on `dualCone m` for arbitrary convex functions
$h_i : \mathbb{R}^n \to \mathbb{R}$ (without requiring global $G$-Lipschitzness). -/
theorem continuousOn_primalMinimizer {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i)) :
    ContinuousOn (primalMinimizer x0 h) (dualCone m) := by
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦
    by simpa using (hh_conv i).continuousOn isOpen_univ
  choose K hK_nn hK_ge using fun i ↦ convex_sub_ge_neg_mul_norm (hh_conv i) x0
  intro lam0 hlam0; rw [ContinuousWithinAt]
  set Mlam : ℝ := ‖lam0‖ + 1
  set Rball : ℝ := Mlam * ∑ i : Fin m, K i
  choose Gi hGi_nn hGi_lip using fun i ↦ exists_lipschitzOn_ball (hh_conv i) x0 Rball
  set Gmax : ℝ := ∑ i : Fin m, Gi i
  have hGmax_nn : 0 ≤ Gmax := Finset.sum_nonneg fun i _ ↦ hGi_nn i
  have hmaps : ∀ lam ∈ dualCone m ∩ ball lam0 1,
      primalMinimizer x0 h lam ∈ closedBall x0 Rball := by
    rintro lam ⟨hlam_cone, hlam_ball⟩
    rw [mem_closedBall, dist_eq_norm]
    set x := primalMinimizer x0 h lam
    have hmin : lagrangian x0 h x lam ≤ lagrangian x0 h x0 lam :=
      primalMinimizer_isMinOn x0 hh_cont hh_conv hlam_cone (mem_univ x0)
    rw [lagrangian_eq_add_sum, lagrangian_eq_add_sum, show ‖x0 - x0‖ ^ 2 = 0 by simp,
      zero_add] at hmin
    have hnorm_lam : ∀ i, lam i ≤ Mlam := fun i ↦ by
      have hd : ‖lam - lam0‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hlam_ball
      have hcoord : |lam i| ≤ ‖lam‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le lam i
      linarith [le_abs_self (lam i), norm_sub_norm_le lam lam0]
    have hsum_bound : ∑ i, lam i * (h i x0 - h i x) ≤ Rball * ‖x - x0‖ := by
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, ← Finset.mul_sum])
      have ha : h i x0 - h i x ≤ K i * ‖x - x0‖ := by linarith [hK_ge i x]
      have hb := mul_le_mul_of_nonneg_left ha (hlam_cone i)
      have hc := mul_le_mul_of_nonneg_right (hnorm_lam i)
        (mul_nonneg (hK_nn i) (norm_nonneg (x - x0)))
      linarith
    have hsq : ‖x - x0‖ ^ 2 ≤ Rball * ‖x - x0‖ := by
      have heq : (∑ i, lam i * h i x0) - (∑ i, lam i * h i x) = ∑ i, lam i * (h i x0 - h i x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (mul_sub (lam i) _ _).symm
      linarith
    by_cases hx0 : ‖x - x0‖ = 0
    · rw [hx0]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hK_nn i)
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0))
  have hlam0_mem : lam0 ∈ dualCone m ∩ ball lam0 1 := ⟨hlam0, mem_ball_self zero_lt_one⟩
  have hlip_local : ∀ᶠ lam in 𝓝[dualCone m] lam0,
      ‖primalMinimizer x0 h lam - primalMinimizer x0 h lam0‖ ≤
        Real.sqrt m * Gmax * ‖lam - lam0‖ := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds lam0 zero_lt_one)] with lam hlam_c hlam_b
    refine norm_primalMinimizer_sub_le_of_lipschitz x0 hh_cont hh_conv hlam_c hlam0 hGmax_nn
      fun i ↦ (hGi_lip i _ (hmaps lam ⟨hlam_c, hlam_b⟩) _ (hmaps lam0 hlam0_mem)).trans
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ hGi_nn j) (Finset.mem_univ i)) (norm_nonneg _))
  have hrhs : Tendsto (fun lam ↦ Real.sqrt m * Gmax * ‖lam - lam0‖) (𝓝[dualCone m] lam0) (𝓝 0) := by
    have hc : Continuous (fun lam : EuclideanSpace ℝ (Fin m) ↦
        Real.sqrt m * Gmax * ‖lam - lam0‖) := by fun_prop
    simpa using (hc.tendsto lam0).mono_left (nhdsWithin_le_nhds (s := dualCone m))
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hlip_local hrhs)

/-- Continuity of `dualGrad x0 h` on `dualCone m` for arbitrary convex constraints $h_i$. -/
theorem continuousOn_dualGrad {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i)) :
    ContinuousOn (dualGrad x0 h) (dualCone m) := by
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦
    by simpa using (hh_conv i).continuousOn isOpen_univ
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi hh_cont)).comp_continuousOn
    (continuousOn_primalMinimizer x0 hh_conv)

/-- Exact two-sided directional difference squeeze for $d(\lambda)$ on `dualCone m`:
$\langle \nabla d(\lambda_2), \lambda_2 - \lambda_1 \rangle \le d(\lambda_2) - d(\lambda_1) \le
\langle \nabla d(\lambda_1), \lambda_2 - \lambda_1 \rangle$. -/
theorem dualObj_sub_bounds {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam1 lam2 : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam1 : lam1 ∈ dualCone m) (hlam2 : lam2 ∈ dualCone m) :
    ⟪dualGrad x0 h lam2, lam2 - lam1⟫_ℝ ≤ dualObj x0 h lam2 - dualObj x0 h lam1 ∧
      dualObj x0 h lam2 - dualObj x0 h lam1 ≤ ⟪dualGrad x0 h lam1, lam2 - lam1⟫_ℝ := by
  have heq1 := dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv hlam1
  have heq2 := dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv hlam2
  have hle2 := dualObj_le_lagrangian x0 hh_cont hh_conv hlam2 (primalMinimizer x0 h lam1)
  have hle1 := dualObj_le_lagrangian x0 hh_cont hh_conv hlam1 (primalMinimizer x0 h lam2)
  have hlin : ∀ x : EuclideanSpace ℝ (Fin n),
      lagrangian x0 h x lam2 - lagrangian x0 h x lam1 = ⟪constraintVec h x, lam2 - lam1⟫_ℝ :=
    fun x ↦ by
      rw [lagrangian_def, lagrangian_def, real_inner_comm (lam2 - lam1) (constraintVec h x),
        inner_sub_left]; ring
  exact ⟨by rw [dualGrad_def]; linarith [hlin (primalMinimizer x0 h lam2)],
    by rw [dualGrad_def]; linarith [hlin (primalMinimizer x0 h lam1)]⟩

/-- Concave supergradient inequality for `dualObj x0 h` on `dualCone m`:
$d(\lambda_2) \le d(\lambda_1) + \langle \nabla d(\lambda_1), \lambda_2 - \lambda_1 \rangle$. -/
theorem dualObj_le_add_inner_dualGrad {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam1 lam2 : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam1 : lam1 ∈ dualCone m) (hlam2 : lam2 ∈ dualCone m) :
    dualObj x0 h lam2 ≤ dualObj x0 h lam1 + ⟪dualGrad x0 h lam1, lam2 - lam1⟫_ℝ := by
  linarith [(dualObj_sub_bounds x0 hh_cont hh_conv hlam1 hlam2).2]

/-- **Fréchet Differentiability of `dualObj` Within `dualCone m`** (including boundary points
where $\lambda_i = 0$): for any convex functions $h_i : \mathbb{R}^n \to \mathbb{R}$ and any
$\lambda \in \mathrm{dualCone}\ m$,
`HasFDerivWithinAt (dualObj x0 h) (innerSL ℝ (dualGrad x0 h lam)) (dualCone m) lam`. -/
theorem hasFDerivWithinAt_dualObj {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam : EuclideanSpace ℝ (Fin m)}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i)) (hlam : lam ∈ dualCone m) :
    HasFDerivWithinAt (dualObj x0 h) (innerSL ℝ (dualGrad x0 h lam)) (dualCone m) lam := by
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦
    by simpa using (hh_conv i).continuousOn isOpen_univ
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.1 ((continuousOn_dualGrad x0 hh_conv) lam hlam) ε hε
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds lam hδ_pos)] with lam' hlam' hball
  have hb := dualObj_sub_bounds x0 hh_cont hh_conv hlam hlam'
  have hnorm_grad : ‖dualGrad x0 h lam' - dualGrad x0 h lam‖ ≤ ε := by
    have hd := hδ hlam' (by simpa using hball); rw [dist_eq_norm] at hd; exact hd.le
  rw [Real.norm_eq_abs, innerSL_apply_apply]
  refine abs_le.2 ⟨?_, by linarith [hb.2, mul_nonneg hε.le (norm_nonneg (lam' - lam))]⟩
  have hlow : ⟪dualGrad x0 h lam' - dualGrad x0 h lam, lam' - lam⟫_ℝ ≤
      dualObj x0 h lam' - dualObj x0 h lam - ⟪dualGrad x0 h lam, lam' - lam⟫_ℝ := by
    rw [inner_sub_left]; linarith [hb.1]
  have hcs : -⟪dualGrad x0 h lam' - dualGrad x0 h lam, lam' - lam⟫_ℝ ≤
      ‖dualGrad x0 h lam' - dualGrad x0 h lam‖ * ‖lam' - lam‖ := by
    have h1 := real_inner_le_norm (dualGrad x0 h lam - dualGrad x0 h lam') (lam' - lam)
    rwa [show dualGrad x0 h lam - dualGrad x0 h lam' =
      -(dualGrad x0 h lam' - dualGrad x0 h lam) by abel, inner_neg_left, norm_neg] at h1
  linarith [mul_le_mul_of_nonneg_right hnorm_grad (norm_nonneg (lam' - lam))]

/-- **Interior Fréchet Differentiability of `dualObj`**: at every strictly positive multiplier
$\lambda$ ($\forall i,\, 0 < \lambda_i$), `dualObj x0 h` has full Fréchet derivative
`innerSL ℝ (dualGrad x0 h lam)`. -/
theorem hasFDerivAt_dualObj_of_pos {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam : EuclideanSpace ℝ (Fin m)}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i)) (hpos : ∀ i, 0 < lam i) :
    HasFDerivAt (dualObj x0 h) (innerSL ℝ (dualGrad x0 h lam)) lam := by
  have hopen : IsOpen {μ : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < μ i} := by
    rw [show {μ : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < μ i} =
      ⋂ i : Fin m, {μ : EuclideanSpace ℝ (Fin m) | 0 < μ i} by ext μ; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  exact (hasFDerivWithinAt_dualObj x0 hh_conv (fun i ↦ (hpos i).le)).hasFDerivAt
    (Filter.mem_of_superset (hopen.mem_nhds hpos) fun _ hμ i ↦ (hμ i).le)

/-- **Quadratic Smoothness Lower Bound on `dualCone m`**: if $\lambda_1, \lambda_2 \in
\mathrm{dualCone}\ m$ and $\|\nabla d(\gamma(t)) - \nabla d(\lambda_1)\| \le
L_{\mathrm{dual}} \|\gamma(t) - \lambda_1\|$ along $\gamma(t) = \lambda_1 + t(\lambda_2 -
\lambda_1)$ for $t \in [0, 1]$, then
$d(\lambda_2) \ge d(\lambda_1) + \langle \nabla d(\lambda_1), \lambda_2 - \lambda_1 \rangle -
\frac{L_{\mathrm{dual}}}{2}\|\lambda_2 - \lambda_1\|^2$. -/
theorem dualObj_ge_add_inner_sub_quad_of_segment_lipschitz {n m : ℕ}
    (x0 : EuclideanSpace ℝ (Fin n)) {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam1 lam2 : EuclideanSpace ℝ (Fin m)} {Ldual : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam1 : lam1 ∈ dualCone m) (hlam2 : lam2 ∈ dualCone m)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖dualGrad x0 h (lam1 + t • (lam2 - lam1)) - dualGrad x0 h lam1‖ ≤
        Ldual * ‖(lam1 + t • (lam2 - lam1)) - lam1‖) :
    dualObj x0 h lam1 + ⟪dualGrad x0 h lam1, lam2 - lam1⟫_ℝ -
      Ldual / 2 * ‖lam2 - lam1‖ ^ 2 ≤ dualObj x0 h lam2 := by
  set v := lam2 - lam1
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ lam1 + t • v
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ dualCone m := fun t ht ↦
    (convex_dualCone m).add_smul_sub_mem hlam1 hlam2 ht
  have hγ_deriv : ∀ t, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add lam1
  let φ : ℝ → ℝ := fun t ↦ dualObj x0 h (γ t)
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ ⟪dualGrad x0 h (γ t), v⟫_ℝ (Icc 0 1) t := fun t ht ↦ by
    simpa [φ, Function.comp_def] using
      (hasFDerivWithinAt_dualObj x0 hh_conv (hγ_mem t ht)).comp_hasDerivWithinAt t
        (hγ_deriv t).hasDerivWithinAt hγ_mem
  let ψ : ℝ → ℝ := fun t ↦
    φ t - dualObj x0 h lam1 - t * ⟪dualGrad x0 h lam1, v⟫_ℝ + Ldual / 2 * ‖v‖ ^ 2 * t ^ 2
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ
      (⟪dualGrad x0 h (γ t) - dualGrad x0 h lam1, v⟫_ℝ + Ldual * ‖v‖ ^ 2 * t) (Icc 0 1) t := by
    intro t ht
    have hd1 := (hφ_deriv t ht).sub_const (dualObj x0 h lam1)
    have hd2 : HasDerivWithinAt (fun s : ℝ ↦ s * ⟪dualGrad x0 h lam1, v⟫_ℝ)
        ⟪dualGrad x0 h lam1, v⟫_ℝ (Icc 0 1) t := by
      simpa using (hasDerivWithinAt_id t (Icc 0 1)).mul_const ⟪dualGrad x0 h lam1, v⟫_ℝ
    have hd3 : HasDerivWithinAt (fun s : ℝ ↦ Ldual / 2 * ‖v‖ ^ 2 * s ^ 2)
        (Ldual * ‖v‖ ^ 2 * t) (Icc 0 1) t :=
      ((((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul
        (Ldual / 2 * ‖v‖ ^ 2)).hasDerivWithinAt (s := Icc 0 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [sq]) (by simp [sq]) |>.congr_deriv
        (by simp only [id_eq]; ring)
    exact ((hd1.sub hd2).add hd3).congr_deriv (by rw [inner_sub_left])
  have hψ_mono : MonotoneOn ψ (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ ⟪dualGrad x0 h (γ t) - dualGrad x0 h lam1, v⟫_ℝ + Ldual * ‖v‖ ^ 2 * t)
      (convex_Icc 0 1) (fun t ht ↦ (hψ_deriv t ht).continuousWithinAt)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht ⊢
      exact (hψ_deriv t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
    · rw [interior_Icc] at ht
      have hlt := hlip t (Ioo_subset_Icc_self ht)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hlt
      have hcs : -⟪dualGrad x0 h (γ t) - dualGrad x0 h lam1, v⟫_ℝ ≤
          ‖dualGrad x0 h (γ t) - dualGrad x0 h lam1‖ * ‖v‖ := by
        have h1 := real_inner_le_norm (dualGrad x0 h lam1 - dualGrad x0 h (γ t)) v
        rwa [show dualGrad x0 h lam1 - dualGrad x0 h (γ t) =
          -(dualGrad x0 h (γ t) - dualGrad x0 h lam1) by abel, inner_neg_left, norm_neg] at h1
      nlinarith [mul_le_mul_of_nonneg_right hlt (norm_nonneg v)]
  have hle := hψ_mono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have h0 : ψ 0 = 0 := by simp [ψ, φ, γ]
  have h1 : ψ 1 = dualObj x0 h lam2 - dualObj x0 h lam1 - ⟪dualGrad x0 h lam1, v⟫_ℝ +
      Ldual / 2 * ‖v‖ ^ 2 := by simp [ψ, φ, γ, v]
  linarith

/-- Quadratic smoothness lower bound
$d(\lambda_2) \ge d(\lambda_1) + \langle \nabla d(\lambda_1), \lambda_2 - \lambda_1 \rangle -
\frac{m G^2}{2}\|\lambda_2 - \lambda_1\|^2$ when each $h_i$ is $G$-Lipschitz along the segment. -/
theorem dualObj_ge_add_inner_sub_quad_of_lipschitz {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam1 lam2 : EuclideanSpace ℝ (Fin m)} {G : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam1 : lam1 ∈ dualCone m) (hlam2 : lam2 ∈ dualCone m) (hG : 0 ≤ G)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      |h i (primalMinimizer x0 h (lam1 + t • (lam2 - lam1))) - h i (primalMinimizer x0 h lam1)| ≤
        G * ‖primalMinimizer x0 h (lam1 + t • (lam2 - lam1)) - primalMinimizer x0 h lam1‖) :
    dualObj x0 h lam1 + ⟪dualGrad x0 h lam1, lam2 - lam1⟫_ℝ -
      (m * G ^ 2) / 2 * ‖lam2 - lam1‖ ^ 2 ≤ dualObj x0 h lam2 := by
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦
    by simpa using (hh_conv i).continuousOn isOpen_univ
  exact dualObj_ge_add_inner_sub_quad_of_segment_lipschitz x0 hh_conv hlam1 hlam2 fun t ht ↦
    norm_dualGrad_sub_le_of_lipschitz x0 hh_cont hh_conv
      ((convex_dualCone m).add_smul_sub_mem hlam1 hlam2 ht) hlam1 hG (hlip t ht)

/-- **Source Discrepancy Counterexample** (`not_primalMinimizer_lipschitz_of_local_conv_lipschitz`):
for $n = 1$, $m = 3$, $x_0 = 0$, $h_0(x) = x_0^2 - 1$, $h_1(x) = x_0 - 1/2$,
$h_2(x) = -x_0 - 1/2$, $\mathcal{K} = [-1/2, 1/2]$ is nonempty and compact, Slater's condition holds
at $0$ (with optimal dual multiplier $\lambda^* = 0$ satisfying $d(0) = \|0 - x_0\|^2$), every $h_i$
is convex and $2$-smooth on $\mathbb{R}^1$, $\mathrm{conv}(\mathcal{K} \cup \{x_0\}) = \mathcal{K}$,
and every $h_i$ is $1$-Lipschitz on $\mathrm{conv}(\mathcal{K} \cup \{x_0\})$, yet at
$\lambda_1 = (0, 100, 0)$ and $\lambda_2 = (1, 100, 0)$ in `dualBox 3 100` (and `dualCone 3`),
$\|x^*_{\lambda_1} - x^*_{\lambda_2}\| > \sqrt{3} \cdot 1 \cdot \|\lambda_1 - \lambda_2\|$ and
$\|\nabla d(\lambda_1) - \nabla d(\lambda_2)\| > 3 \cdot 1^2 \cdot \|\lambda_1 - \lambda_2\|$. -/
theorem not_primalMinimizer_lipschitz_of_local_conv_lipschitz :
    let x0 : EuclideanSpace ℝ (Fin 1) := 0
    let h : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦
      if i.val = 0 then (x 0) ^ 2 - 1 else if i.val = 1 then x 0 - 1 / 2 else -x 0 - 1 / 2
    let gradH : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun i x ↦
      if i.val = 0 then (2 : ℝ) • x
      else if i.val = 1 then WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      else WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    let lam1 : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i ↦ if i.val = 1 then (100 : ℝ) else 0)
    let lam2 : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i ↦ if i.val = 0 then (1 : ℝ) else if i.val = 1 then 100 else 0)
    (constraintSet h).Nonempty ∧ IsCompact (constraintSet h) ∧ (∀ i, h i 0 < 0) ∧
    (∀ i, ConvexOn ℝ Set.univ (h i)) ∧ (∀ i, TauCeti.HasLipschitzGrad 2 (h i) (gradH i)) ∧
    convexHull ℝ (constraintSet h ∪ {x0}) = constraintSet h ∧
    (∀ i, ∀ x ∈ convexHull ℝ (constraintSet h ∪ {x0}),
      ∀ y ∈ convexHull ℝ (constraintSet h ∪ {x0}), |h i x - h i y| ≤ 1 * ‖x - y‖) ∧
    lam1 ∈ dualCone 3 ∧ lam2 ∈ dualCone 3 ∧
    lam1 ∈ dualBox 3 100 ∧ lam2 ∈ dualBox 3 100 ∧
    dualObj x0 h 0 = ‖(0 : EuclideanSpace ℝ (Fin 1)) - x0‖ ^ 2 ∧
    Real.sqrt 3 * 1 * ‖lam1 - lam2‖ < ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖ ∧
    3 * (1 : ℝ) ^ 2 * ‖lam1 - lam2‖ < ‖dualGrad x0 h lam1 - dualGrad x0 h lam2‖ := by
  intro x0 h gradH lam1 lam2
  have hnorm1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z ↦ by
    rw [← Real.sqrt_sq (norm_nonneg z), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
      Real.sqrt_sq_eq_abs]
  have hK_eq :
      constraintSet h = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2)} := by
    ext x; simp only [mem_constraintSet_iff, mem_ofPred_eq, mem_Icc]
    refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ i ↦ ?_⟩
    · have h1 := hx ⟨1, by decide⟩; have h2 := hx ⟨2, by decide⟩
      dsimp only [h] at h1 h2; norm_num at h1 h2; exact ⟨by linarith, by linarith⟩
    · fin_cases i <;> dsimp only [h] <;> norm_num
      · exact abs_le.2 ⟨by linarith, by linarith⟩
      · linarith
      · linarith
  have hSlater : ∀ i, h i 0 < 0 := fun i ↦ by fin_cases i <;> simp [h]
  have hx0_mem : x0 ∈ constraintSet h := fun i ↦ (hSlater i).le
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have he1_inner : ∀ y : EuclideanSpace ℝ (Fin 1), ⟪e1, y⟫_ℝ = y 0 := fun y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [e1]
  have hderiv : ∀ i x, HasFDerivAt (h i) (innerSL ℝ (gradH i x)) x := by
    intro i x; fin_cases i
    · change HasFDerivAt (h 0) (innerSL ℝ (gradH 0 x)) x
      have hd := ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_mul 2).sub_const 1
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
      · dsimp only [h]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; norm_num; ring
      · ext v; simp [gradH, two_smul]
    · change HasFDerivAt (h 1) (innerSL ℝ (gradH 1 x)) x
      refine (((innerSL ℝ e1).hasFDerivAt (x := x)).sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [h, he1_inner]) |>.congr_fderiv
          (by ext v; simp [gradH, e1])
    · change HasFDerivAt (h 2) (innerSL ℝ (gradH 2 x)) x
      refine (((innerSL ℝ (-e1)).hasFDerivAt (x := x)).sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [h, he1_inner]) |>.congr_fderiv ?_
      ext v; have hneg : -e1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) := by ext j; simp [e1]
      simp [gradH, hneg]
  have hsmooth : ∀ i, TauCeti.HasLipschitzGrad 2 (h i) (gradH i) := fun i ↦ by
    rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨zero_le_two, hderiv i, fun x y ↦ ?_⟩
    fin_cases i <;> dsimp only [gradH] <;> norm_num
    rw [← smul_sub, norm_smul, Real.norm_ofNat]
  have hconv : ∀ i, ConvexOn ℝ Set.univ (h i) := fun i ↦ by
    rw [← strongConvexOn_zero, strongConvexOn_univ_iff_first_order (hderiv i)]
    intro x y; simp only [zero_div, zero_mul, add_zero, PiLp.inner_apply, Fin.sum_univ_one,
      RCLike.inner_apply, conj_trivial]
    fin_cases i
    · change (x 0) ^ 2 - 1 + (y 0 - x 0) * (2 * x 0) ≤ (y 0) ^ 2 - 1
      nlinarith [sq_nonneg (y 0 - x 0)]
    · change x 0 - 1 / 2 + (y 0 - x 0) * 1 ≤ y 0 - 1 / 2; linarith
    · change -x 0 - 1 / 2 + (y 0 - x 0) * (-1) ≤ -y 0 - 1 / 2; linarith
  have hcont : ∀ i, Continuous (h i) := fun i ↦ (hsmooth i).continuous
  have hK_compact : IsCompact (constraintSet h) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_constraintSet hcont) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 / 2, fun x hx ↦ ?_⟩; rw [hK_eq, mem_ofPred_eq, mem_Icc] at hx
    rw [mem_closedBall_zero_iff, hnorm1]; exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hconv_hull : convexHull ℝ (constraintSet h ∪ {x0}) = constraintSet h := by
    rw [union_eq_self_of_subset_right (singleton_subset_iff.2 hx0_mem)]
    exact (convex_constraintSet hconv).convexHull_eq
  have hlocal_lip : ∀ i, ∀ x ∈ convexHull ℝ (constraintSet h ∪ {x0}),
      ∀ y ∈ convexHull ℝ (constraintSet h ∪ {x0}), |h i x - h i y| ≤ 1 * ‖x - y‖ := by
    rw [hconv_hull, hK_eq]; intro i x hx y hy; rw [mem_ofPred_eq, mem_Icc] at hx hy
    rw [one_mul, hnorm1]; change |h i x - h i y| ≤ |x 0 - y 0|
    fin_cases i <;> dsimp only [h] <;> norm_num
    · rw [show (x 0) ^ 2 - (y 0) ^ 2 = (x 0 + y 0) * (x 0 - y 0) by ring, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.2 ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)
    · rw [show -x 0 + y 0 = -(x 0 - y 0) by ring, abs_neg]
  have hlam1_box : lam1 ∈ dualBox 3 100 := fun i ↦ by fin_cases i <;> dsimp only [lam1] <;> norm_num
  have hlam2_box : lam2 ∈ dualBox 3 100 := fun i ↦ by fin_cases i <;> dsimp only [lam2] <;> norm_num
  have hlam1_cone : lam1 ∈ dualCone 3 := dualBox_subset_dualCone 3 100 hlam1_box
  have hlam2_cone : lam2 ∈ dualCone 3 := dualBox_subset_dualCone 3 100 hlam2_box
  have hd0 : dualObj x0 h 0 = ‖(0 : EuclideanSpace ℝ (Fin 1)) - x0‖ ^ 2 := by
    refine le_antisymm
      (dualObj_le_norm_sub_sq_of_mem_constraintSet x0 hcont hconv hx0_mem (zero_mem_dualCone _)) ?_
    rw [dualObj_eq_lagrangian_primalMinimizer x0 hcont hconv (zero_mem_dualCone _), lagrangian_def,
      inner_zero_left, add_zero]; simp [x0]
  set p1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-50 : ℝ))
  set p2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-25 : ℝ))
  have hp1_eq : primalMinimizer x0 h lam1 = p1 := by
    symm; refine primalMinimizer_unique x0 hcont hconv hlam1_cone fun x _ ↦ ?_
    change lagrangian x0 h p1 lam1 ≤ lagrangian x0 h x lam1
    rw [lagrangian_eq_add_sum, lagrangian_eq_add_sum, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [x0, sub_zero, hnorm1, sq_abs]
    change (-50 : ℝ) ^ 2 + (0 * _ + 100 * ((-50 : ℝ) - 1 / 2) + 0 * _) ≤
      (x 0) ^ 2 + (0 * _ + 100 * (x 0 - 1 / 2) + 0 * _); nlinarith [sq_nonneg (x 0 + 50)]
  have hp2_eq : primalMinimizer x0 h lam2 = p2 := by
    symm; refine primalMinimizer_unique x0 hcont hconv hlam2_cone fun x _ ↦ ?_
    change lagrangian x0 h p2 lam2 ≤ lagrangian x0 h x lam2
    rw [lagrangian_eq_add_sum, lagrangian_eq_add_sum, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [x0, sub_zero, hnorm1, sq_abs]
    change (-25 : ℝ) ^ 2 + (1 * ((-25 : ℝ) ^ 2 - 1) + 100 * ((-25 : ℝ) - 1 / 2) + 0 * _) ≤
      (x 0) ^ 2 + (1 * ((x 0) ^ 2 - 1) + 100 * (x 0 - 1 / 2) + 0 * _)
    nlinarith [sq_nonneg (x 0 + 25)]
  have hlam_dist : ‖lam1 - lam2‖ = 1 := by
    have hsq : ‖lam1 - lam2‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change ((0 : ℝ) - 1) ^ 2 + ((100 : ℝ) - 100) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 1; norm_num
    nlinarith [norm_nonneg (lam1 - lam2)]
  have hp_dist : ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖ = 25 := by
    rw [hp1_eq, hp2_eq, hnorm1]; change |(-50 : ℝ) - (-25)| = 25; norm_num
  have hsqrt3_lt : Real.sqrt 3 * 1 * ‖lam1 - lam2‖ <
      ‖primalMinimizer x0 h lam1 - primalMinimizer x0 h lam2‖ := by
    rw [hlam_dist, hp_dist, mul_one, mul_one]
    exact (Real.sqrt_lt_sqrt (by positivity) (by norm_num : (3 : ℝ) < 25 ^ 2)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hgrad_gt : 3 * (1 : ℝ) ^ 2 * ‖lam1 - lam2‖ < ‖dualGrad x0 h lam1 - dualGrad x0 h lam2‖ := by
    rw [hlam_dist]
    have hcoord : |(dualGrad x0 h lam1 - dualGrad x0 h lam2) 0| ≤
        ‖dualGrad x0 h lam1 - dualGrad x0 h lam2‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (dualGrad x0 h lam1 - dualGrad x0 h lam2) 0
    have hval : |(dualGrad x0 h lam1 - dualGrad x0 h lam2) 0| = 1875 := by
      rw [PiLp.sub_apply, dualGrad_apply, dualGrad_apply, hp1_eq, hp2_eq]
      change |((-50 : ℝ) ^ 2 - 1) - ((-25 : ℝ) ^ 2 - 1)| = 1875; norm_num
    linarith
  exact ⟨⟨0, hx0_mem⟩, hK_compact, hSlater, hconv, hsmooth, hconv_hull, hlocal_lip,
    hlam1_cone, hlam2_cone, hlam1_box, hlam2_box, hd0, hsqrt3_lt, hgrad_gt⟩

/-- **Dual Suboptimality Upper Bound in $\ell_\infty$ Distance**: if $x^* \in \mathcal{K}$,
$\lambda^* \in \mathrm{dualCone}\ m$, $d(\lambda^*) = \|x^* - x_0\|^2$, $|h_i(x^*)| \le H$,
$\lambda \in \mathrm{dualCone}\ m$, `dualGrad x0 h` is $(m G^2)$-Lipschitz along the segment from
$\lambda^*$ to $\lambda$, and $|\lambda_i - \lambda^*_i| \le \delta$ ($0 \le \delta$), then
$d(\lambda^*) - d(\lambda) \le m^2 G^2 \delta^2 + m H \delta$. -/
theorem dualObj_sub_le_of_lipschitz {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar lam : EuclideanSpace ℝ (Fin m)} {G H δ : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hxStar : xStar ∈ constraintSet h) (hlamStar : lamStar ∈ dualCone m)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2) (hH : ∀ i, |h i xStar| ≤ H)
    (hlam : lam ∈ dualCone m)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖dualGrad x0 h (lamStar + t • (lam - lamStar)) - dualGrad x0 h lamStar‖ ≤
        (m * G ^ 2) * ‖(lamStar + t • (lam - lamStar)) - lamStar‖)
    (hδ_nn : 0 ≤ δ) (hδ : ∀ i, |lam i - lamStar i| ≤ δ) :
    dualObj x0 h lamStar - dualObj x0 h lam ≤
      (m : ℝ) ^ 2 * G ^ 2 * δ ^ 2 + (m : ℝ) * H * δ := by
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦
    by simpa using (hh_conv i).continuousOn isOpen_univ
  have hquad := dualObj_ge_add_inner_sub_quad_of_segment_lipschitz x0 hh_conv hlamStar hlam hlip
  have hprim := primalMinimizer_eq_of_strong_duality x0 hh_cont hh_conv hxStar hlamStar hstrong
  have hinner_ge : -(m : ℝ) * H * δ ≤ ⟪dualGrad x0 h lamStar, lam - lamStar⟫_ℝ := by
    rw [dualGrad_def, hprim, real_inner_comm, inner_constraintVec_eq_sum]
    have hsum : ∑ i : Fin m, |((lam - lamStar) i) * h i xStar| ≤ (m : ℝ) * H * δ :=
      (Finset.sum_le_sum (g := fun _ : Fin m ↦ δ * H) fun i _ ↦ by
        rw [abs_mul, PiLp.sub_apply]; exact mul_le_mul (hδ i) (hH i) (abs_nonneg _) hδ_nn).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    have h1 : -(∑ i : Fin m, |((lam - lamStar) i) * h i xStar|) ≤
        ∑ i : Fin m, (lam - lamStar) i * h i xStar := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i _ ↦ neg_abs_le _
    linarith
  have hnorm_sq : ‖lam - lamStar‖ ^ 2 ≤ (m : ℝ) * δ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (Finset.sum_le_sum fun i _ ↦ sq_le_sq.2
      ((hδ i).trans_eq (abs_of_nonneg hδ_nn).symm)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hq_bound : (m * G ^ 2) / 2 * ‖lam - lamStar‖ ^ 2 ≤ (m : ℝ) ^ 2 * G ^ 2 * δ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hnorm_sq (by positivity : 0 ≤ (m * G ^ 2) / 2)
    nlinarith [show 0 ≤ (m : ℝ) ^ 2 * G ^ 2 * δ ^ 2 by positivity]
  linarith

private lemma exists_primalProjection_strong_duality_of_slater {n m : ℕ}
    (x0 : EuclideanSpace ℝ (Fin n)) {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hSlater : ∃ xHat, ∀ i, h i xHat < 0)
    (hlamStar : lamStar ∈ dualCone m)
    (hmax : IsMaxOn (dualObj x0 h) (dualCone m) lamStar) :
    (∀ i, Continuous (h i)) ∧
      ∃ xStar ∈ constraintSet h, IsMinOn (fun x ↦ ‖x - x0‖ ^ 2) (constraintSet h) xStar ∧
        dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2 := by
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦
    by simpa using (hh_conv i).continuousOn isOpen_univ
  have hK_ne : (constraintSet h).Nonempty :=
    let ⟨xHat, hxHat⟩ := hSlater; ⟨xHat, fun i ↦ (hxHat i).le⟩
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_min⟩, _⟩ :=
    existsUnique_primalProjection x0 hK_ne (isClosed_constraintSet hh_cont)
      (convex_constraintSet hh_conv)
  obtain ⟨lam0, hlam0_c, hlam0_max, hlam0_strong, _, _, _⟩ :=
    strong_duality_of_slater x0 hh_cont hh_conv hSlater hxStar_mem hxStar_min
  exact ⟨hh_cont, xStar, hxStar_mem, hxStar_min,
    (le_antisymm (hlam0_max hlamStar) (hmax hlam0_c)).trans hlam0_strong⟩

/-- **Self-Contained Dual Suboptimality Bound under Global $G$-Lipschitz Constraints and Slater**:
for any convex, globally $G$-Lipschitz constraints $h_i$ satisfying Slater's condition and bounded
by $|h_i(x)| \le H$ on $\mathcal{K}$, any dual maximizer $\lambda^* \in \mathrm{dualCone}\ m$ and
any $\lambda \in \mathrm{dualCone}\ m$ satisfy
$d(\lambda^*) - d(\lambda) \le m^2 G^2 \|\lambda^* - \lambda\|_\infty^2 +
m H \|\lambda^* - \lambda\|_\infty$. -/
theorem dualObj_sub_le_linfNorm_of_global_lipschitz {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lamStar lam : EuclideanSpace ℝ (Fin m)} {G H : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i)) (hG : 0 ≤ G)
    (hlip : ∀ i x y, |h i x - h i y| ≤ G * ‖x - y‖)
    (hSlater : ∃ xHat, ∀ i, h i xHat < 0)
    (hH : ∀ x ∈ constraintSet h, ∀ i, |h i x| ≤ H)
    (hlamStar : lamStar ∈ dualCone m) (hmax : IsMaxOn (dualObj x0 h) (dualCone m) lamStar)
    (hlam : lam ∈ dualCone m) :
    dualObj x0 h lamStar - dualObj x0 h lam ≤
      (m : ℝ) ^ 2 * G ^ 2 * linfNorm (lamStar - lam) ^ 2 +
        (m : ℝ) * H * linfNorm (lamStar - lam) := by
  obtain ⟨hh_cont, xStar, hxStar_mem, _, hstrong⟩ :=
    exists_primalProjection_strong_duality_of_slater x0 hh_conv hSlater hlamStar hmax
  refine dualObj_sub_le_of_lipschitz x0 hh_conv hxStar_mem hlamStar hstrong (hH xStar hxStar_mem)
    hlam (fun t ht ↦ norm_dualGrad_sub_le_of_lipschitz x0 hh_cont hh_conv
      ((convex_dualCone m).add_smul_sub_mem hlamStar hlam ht) hlamStar hG
      (fun i ↦ hlip i _ _)) (linfNorm_nonneg _) (fun i ↦ ?_)
  rw [show lam i - lamStar i = -(lamStar - lam) i by simp, abs_neg]
  exact abs_apply_le_linfNorm (lamStar - lam) i

/-- Under strong duality $d(\lambda^*) = \|x^* - x_0\|^2$, $x^*_{\lambda^*} = x^*$ and
$\nabla d(\lambda^*) = \mathbf{h}(x^*)$. -/
theorem dualGrad_eq_constraintVec_of_strong_duality {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hxStar : xStar ∈ constraintSet h) (hlam : lamStar ∈ dualCone m)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2) :
    primalMinimizer x0 h lamStar = xStar ∧ dualGrad x0 h lamStar = constraintVec h xStar := by
  have hp := primalMinimizer_eq_of_strong_duality x0 hh_cont hh_conv hxStar hlam hstrong
  exact ⟨hp, by rw [dualGrad_def, hp]⟩

/-- **Primal Minimizer Distance Bound from Constrained Dual Optimality**: if $D \subseteq
\mathrm{dualCone}\ m$ is convex, $\lambda^* \in D$ maximizes `dualObj x0 h` over $D$, and
$\lambda \in D$, then $\|x^*_\lambda - x^*_{\lambda^*}\|^2 \le d(\lambda^*) - d(\lambda)$. -/
theorem norm_primalMinimizer_sub_sq_le_dualObj_sub_of_isMaxOn {n m : ℕ}
    (x0 : EuclideanSpace ℝ (Fin n)) {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin m))} {lamStar lam : EuclideanSpace ℝ (Fin m)}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hD_sub : D ⊆ dualCone m) (hD_conv : Convex ℝ D)
    (hlamStar : lamStar ∈ D) (hmax : IsMaxOn (dualObj x0 h) D lamStar) (hlam : lam ∈ D) :
    ‖primalMinimizer x0 h lam - primalMinimizer x0 h lamStar‖ ^ 2 ≤
      dualObj x0 h lamStar - dualObj x0 h lam := by
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦
    by simpa using (hh_conv i).continuousOn isOpen_univ
  have hvi : ⟪dualGrad x0 h lamStar, lam - lamStar⟫_ℝ ≤ 0 := by
    let φ : ℝ → ℝ := fun t ↦ dualObj x0 h (lamStar + t • (lam - lamStar))
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, lamStar + t • (lam - lamStar) ∈ D := fun t ht ↦
      hD_conv.add_smul_sub_mem hlamStar hlam ht
    have hderiv_γ : HasDerivWithinAt (fun t : ℝ ↦ lamStar + t • (lam - lamStar))
        (lam - lamStar) (Icc 0 1) 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).smul_const (lam - lamStar)).const_add
        lamStar
    have hd0 : HasFDerivWithinAt (dualObj x0 h) (innerSL ℝ (dualGrad x0 h lamStar))
        (dualCone m) (lamStar + (0 : ℝ) • (lam - lamStar)) := by
      simpa only [zero_smul, add_zero] using hasFDerivWithinAt_dualObj x0 hh_conv (hD_sub hlamStar)
    have hd := hd0.comp_hasDerivWithinAt (0 : ℝ) hderiv_γ fun t ht ↦ hD_sub (hγ t ht)
    have hd' : HasDerivWithinAt φ ⟪dualGrad x0 h lamStar, lam - lamStar⟫_ℝ (Ioo 0 1) 0 :=
      (hd.mono Ioo_subset_Icc_self).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        (by simp [φ])
    rw [hasDerivWithinAt_iff_tendsto_slope,
      show Ioo (0 : ℝ) 1 \ {0} = Ioo 0 1 by ext t; simp] at hd'
    have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
      rw [show Ioo (0 : ℝ) 1 = Ioi 0 ∩ Iio 1 from rfl,
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))]
      infer_instance
    refine le_of_tendsto hd' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (by simpa [φ] using hmax (hγ t (Ioo_subset_Icc_self ht)))) ht.1.le
  have hgrow := norm_sub_primalMinimizer_sq_le x0 hh_cont hh_conv (hD_sub hlam)
    (primalMinimizer x0 h lamStar)
  rw [norm_sub_rev] at hgrow
  have hlag_eq : lagrangian x0 h (primalMinimizer x0 h lamStar) lam =
      dualObj x0 h lamStar + ⟪dualGrad x0 h lamStar, lam - lamStar⟫_ℝ := by
    rw [dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv (hD_sub hlamStar),
      lagrangian_def, lagrangian_def, dualGrad_def,
      real_inner_comm (lam - lamStar) (constraintVec h (primalMinimizer x0 h lamStar)),
      inner_sub_left]; ring
  linarith

/-- **Direct Dual-Gradient-to-Optimality Bound on $D \subseteq \mathrm{dualCone}\ m$**: under the
hypotheses of `norm_primalMinimizer_sub_sq_le_dualObj_sub_of_isMaxOn`, if each $h_i$ is
$G$-Lipschitz at $(x^*_\lambda, x^*_{\lambda^*})$ ($0 \le G$), then
$\|\nabla d(\lambda) - \nabla d(\lambda^*)\|^2 \le m G^2 (d(\lambda^*) - d(\lambda))$. -/
theorem norm_dualGrad_sub_sq_le_of_isMaxOn {n m : ℕ}
    (x0 : EuclideanSpace ℝ (Fin n)) {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin m))} {lamStar lam : EuclideanSpace ℝ (Fin m)} {G : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hD_sub : D ⊆ dualCone m) (hD_conv : Convex ℝ D)
    (hlamStar : lamStar ∈ D) (hmax : IsMaxOn (dualObj x0 h) D lamStar) (hlam : lam ∈ D)
    (hG : 0 ≤ G)
    (hlip : ∀ i, |h i (primalMinimizer x0 h lam) - h i (primalMinimizer x0 h lamStar)| ≤
      G * ‖primalMinimizer x0 h lam - primalMinimizer x0 h lamStar‖) :
    ‖dualGrad x0 h lam - dualGrad x0 h lamStar‖ ^ 2 ≤
      m * G ^ 2 * (dualObj x0 h lamStar - dualObj x0 h lam) := by
  have h1 := norm_constraintVec_sub_le hG hlip
  rw [← dualGrad_def, ← dualGrad_def] at h1
  have hsq1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h1
  have hprim := norm_primalMinimizer_sub_sq_le_dualObj_sub_of_isMaxOn x0 hh_conv hD_sub hD_conv
    hlamStar hmax hlam
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq1
  exact hsq1.trans (mul_le_mul_of_nonneg_left hprim (by positivity))

/-! ### 3. Set of $\varepsilon$-Optimal Dual Solutions and Sharpness Counterexample -/

/-- Radius / side-length formula $r(\varepsilon) = \frac{1}{2m} \min\{\varepsilon / H,
\sqrt{\varepsilon} / G\}$ for the $\ell_\infty$-ball of $\varepsilon$-optimal dual solutions. -/
def dualSolRadius (m : ℕ) (H G ε : ℝ) : ℝ :=
  (1 / (2 * (m : ℝ))) * min (ε / H) (Real.sqrt ε / G)

/-- Definitional unfolding of `dualSolRadius`. -/
theorem dualSolRadius_def (m : ℕ) (H G ε : ℝ) :
    dualSolRadius m H G ε = (1 / (2 * (m : ℝ))) * min (ε / H) (Real.sqrt ε / G) := by rfl

/-- Nonnegativity of `dualSolRadius` when $0 \le H$, $0 \le G$, and $0 \le \varepsilon$. -/
theorem dualSolRadius_nonneg {m : ℕ} {H G ε : ℝ} (hH : 0 ≤ H) (hG : 0 ≤ G) (hε : 0 ≤ ε) :
    0 ≤ dualSolRadius m H G ε := by
  rw [dualSolRadius_def]
  exact mul_nonneg (by positivity) (le_min (div_nonneg hε hH) (div_nonneg (Real.sqrt_nonneg ε) hG))

/-- Strict positivity of `dualSolRadius` when $0 < m$, $0 < H$, $0 < G$, and $0 < \varepsilon$. -/
theorem dualSolRadius_pos {m : ℕ} {H G ε : ℝ} (hm : 0 < m) (hH : 0 < H) (hG : 0 < G)
    (hε : 0 < ε) : 0 < dualSolRadius m H G ε := by
  rw [dualSolRadius_def]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  exact mul_pos (by positivity) (lt_min (div_pos hε hH) (div_pos (Real.sqrt_pos.2 hε) hG))

/-- **Existence of an $\ell_\infty$-Ball of $\varepsilon$-Optimal Dual Solutions in `dualBox m R`
for Any $0 \le \varepsilon$**: if $0 < m$, $0 < H$, $0 < G$, $0 \le \varepsilon$,
$r(\varepsilon) \le R$, $\lambda^* \in \mathrm{dualBox}\ m\ R$, $x^* \in \mathcal{K}$,
$d(\lambda^*) = \|x^* - x_0\|^2$, $|h_i(x^*)| \le H$, and `dualGrad x0 h` is $(m G^2)$-Lipschitz on
`dualBox m R`, then there exists a center $c \in \mathrm{dualBox}\ m\ R$ such that the
$\ell_\infty$-ball of diameter $r(\varepsilon)$ (`∀ i, |lam i - c i| ≤ r(ε) / 2`) lies inside the
$\varepsilon$-optimal dual solution set within `dualBox m R`. -/
theorem exists_linfBall_epsOpt_dualBox_of_nonneg {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)} {R H G ε : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hm : 0 < m) (hH_pos : 0 < H) (hG_pos : 0 < G) (hε : 0 ≤ ε)
    (hrR : dualSolRadius m H G ε ≤ R)
    (hlamStar : lamStar ∈ dualBox m R) (hxStar : xStar ∈ constraintSet h)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2) (hH : ∀ i, |h i xStar| ≤ H)
    (hlip : ∀ lam1 ∈ dualBox m R, ∀ lam2 ∈ dualBox m R,
      ‖dualGrad x0 h lam1 - dualGrad x0 h lam2‖ ≤ (m * G ^ 2) * ‖lam1 - lam2‖) :
    ∃ c ∈ dualBox m R,
      {lam : EuclideanSpace ℝ (Fin m) | ∀ i, |lam i - c i| ≤ dualSolRadius m H G ε / 2} ⊆
        {lam ∈ dualBox m R | dualObj x0 h lamStar - ε ≤ dualObj x0 h lam} := by
  set r := dualSolRadius m H G ε
  have hr_nn : 0 ≤ r := dualSolRadius_nonneg hH_pos.le hG_pos.le hε
  let c : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i ↦ if lamStar i ≤ R - r / 2 then max (lamStar i) (r / 2) else R - r / 2)
  have hc_apply : ∀ i,
      c i = if lamStar i ≤ R - r / 2 then max (lamStar i) (r / 2) else R - r / 2 := fun _ ↦ rfl
  have hc_bounds : ∀ i, r / 2 ≤ c i ∧ c i ≤ R - r / 2 ∧ |c i - lamStar i| ≤ r / 2 := fun i ↦ by
    have hi := hlamStar i; rw [hc_apply]
    split_ifs with hle
    · rcases le_total (lamStar i) (r / 2) with hm' | hm'
      · rw [max_eq_right hm']
        exact ⟨le_rfl, by linarith, abs_le.2 ⟨by linarith, by linarith [hi.1]⟩⟩
      · rw [max_eq_left hm']; exact ⟨hm', hle, by rw [sub_self, abs_zero]; linarith⟩
    · exact ⟨by linarith, le_rfl, abs_le.2 ⟨by linarith [hi.2], by linarith⟩⟩
  refine ⟨c, fun i ↦ ⟨by linarith [(hc_bounds i).1], by linarith [(hc_bounds i).2.1]⟩,
    fun lam hlam_ball ↦ ?_⟩
  have hlam_box : lam ∈ dualBox m R := fun i ↦ by
    have hb := hc_bounds i; have hd := abs_le.1 (hlam_ball i)
    exact ⟨by linarith [hb.1, hd.1], by linarith [hb.2.1, hd.2]⟩
  have hlam_dist : ∀ i, |lam i - lamStar i| ≤ r := fun i ↦ by
    have hb := abs_le.1 (hc_bounds i).2.2; have hd := abs_le.1 (hlam_ball i)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨hlam_box, ?_⟩
  have hsub := dualObj_sub_le_of_lipschitz x0 hh_conv hxStar
    (dualBox_subset_dualCone m R hlamStar) hstrong hH (dualBox_subset_dualCone m R hlam_box)
    (fun t ht ↦ hlip _ ((convex_dualBox m R).add_smul_sub_mem hlamStar hlam_box ht) _ hlamStar)
    hr_nn hlam_dist
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have hG_ne : G ≠ 0 := hG_pos.ne'; have hH_ne : H ≠ 0 := hH_pos.ne'
  have hmrG : (m : ℝ) * G * r ≤ Real.sqrt ε / 2 := by
    have hm1 := mul_le_mul_of_nonneg_left (min_le_right (ε / H) (Real.sqrt ε / G))
      (by positivity : 0 ≤ (m : ℝ) * G * (1 / (2 * m)))
    refine (by dsimp only [r]; rw [dualSolRadius_def]; linarith :
      (m : ℝ) * G * r ≤ (m : ℝ) * G * (1 / (2 * m)) * (Real.sqrt ε / G)).trans_eq (by field_simp)
  have hterm1 : (m : ℝ) ^ 2 * G ^ 2 * r ^ 2 ≤ ε / 4 :=
    (by ring : (m : ℝ) ^ 2 * G ^ 2 * r ^ 2 = ((m : ℝ) * G * r) ^ 2).trans_le
      (((sq_le_sq₀ (by positivity) (by positivity)).2 hmrG).trans_eq
        (by rw [div_pow, Real.sq_sqrt hε]; norm_num))
  have hterm2 : (m : ℝ) * H * r ≤ ε / 2 := by
    have hm1 := mul_le_mul_of_nonneg_left (min_le_left (ε / H) (Real.sqrt ε / G))
      (by positivity : 0 ≤ (m : ℝ) * H * (1 / (2 * m)))
    refine (by dsimp only [r]; rw [dualSolRadius_def]; linarith :
      (m : ℝ) * H * r ≤ (m : ℝ) * H * (1 / (2 * m)) * (ε / H)).trans_eq (by field_simp)
  linarith [hε]

/-- **Existence of an $\ell_\infty$-Ball of $\varepsilon$-Optimal Dual Solutions in `dualBox m R`**:
if $0 < m$, $0 < H$, $0 < G$, $\varepsilon \in [0, 1]$, $r(\varepsilon) \le R$,
$\lambda^* \in \mathrm{dualBox}\ m\ R$, $x^* \in \mathcal{K}$, $d(\lambda^*) = \|x^* - x_0\|^2$,
$|h_i(x^*)| \le H$, and `dualGrad x0 h` is $(m G^2)$-Lipschitz on `dualBox m R`, then there exists
a center $c \in \mathrm{dualBox}\ m\ R$ such that the $\ell_\infty$-ball of diameter
$r(\varepsilon)$ (`∀ i, |lam i - c i| ≤ r(ε) / 2`) lies inside the $\varepsilon$-optimal dual
solution set within `dualBox m R`. -/
theorem exists_linfBall_epsOpt_dualBox {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)} {R H G ε : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hm : 0 < m) (hH_pos : 0 < H) (hG_pos : 0 < G) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hrR : dualSolRadius m H G ε ≤ R)
    (hlamStar : lamStar ∈ dualBox m R) (hxStar : xStar ∈ constraintSet h)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2) (hH : ∀ i, |h i xStar| ≤ H)
    (hlip : ∀ lam1 ∈ dualBox m R, ∀ lam2 ∈ dualBox m R,
      ‖dualGrad x0 h lam1 - dualGrad x0 h lam2‖ ≤ (m * G ^ 2) * ‖lam1 - lam2‖) :
    ∃ c ∈ dualBox m R,
      {lam : EuclideanSpace ℝ (Fin m) | ∀ i, |lam i - c i| ≤ dualSolRadius m H G ε / 2} ⊆
        {lam ∈ dualBox m R | dualObj x0 h lamStar - ε ≤ dualObj x0 h lam} :=
  exists_linfBall_epsOpt_dualBox_of_nonneg x0 hh_conv hm hH_pos hG_pos hε.1 hrR hlamStar hxStar
    hstrong hH hlip

/-- **Self-Contained $\ell_\infty$-Ball of $\varepsilon$-Optimal Dual Solutions under Global
$G$-Lipschitz Constraints and Slater**: directly derives strong duality and $(m G^2)$-smoothness of
`dualGrad` from convex globally $G$-Lipschitz constraints and Slater's condition. -/
theorem exists_linfBall_epsOpt_dualBox_of_global_lipschitz {n m : ℕ}
    (x0 : EuclideanSpace ℝ (Fin n)) {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {lamStar : EuclideanSpace ℝ (Fin m)} {R H G ε : ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hm : 0 < m) (hH_pos : 0 < H) (hG_pos : 0 < G) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hrR : dualSolRadius m H G ε ≤ R)
    (hlip : ∀ i x y, |h i x - h i y| ≤ G * ‖x - y‖)
    (hSlater : ∃ xHat, ∀ i, h i xHat < 0)
    (hH : ∀ x ∈ constraintSet h, ∀ i, |h i x| ≤ H)
    (hlamStar : lamStar ∈ dualBox m R)
    (hmax : IsMaxOn (dualObj x0 h) (dualCone m) lamStar) :
    ∃ c ∈ dualBox m R, linfBall c (dualSolRadius m H G ε / 2) ⊆
      epsOptSet (dualBox m R) (dualObj x0 h) lamStar ε := by
  have hlamStar_c := dualBox_subset_dualCone m R hlamStar
  obtain ⟨hh_cont, xStar, hxStar_mem, _, hstrong⟩ :=
    exists_primalProjection_strong_duality_of_slater x0 hh_conv hSlater hlamStar_c hmax
  simpa only [linfBall_def, epsOptSet_def] using exists_linfBall_epsOpt_dualBox x0 hh_conv hm
    hH_pos hG_pos hε hrR hlamStar hxStar_mem hstrong (hH xStar hxStar_mem) fun lam1 h1 lam2 h2 ↦
      norm_dualGrad_sub_le_of_lipschitz x0 hh_cont hh_conv (dualBox_subset_dualCone m R h1)
        (dualBox_subset_dualCone m R h2) hG_pos.le (fun i ↦ hlip i _ _)

/-- **Sharpness Counterexample When `dualSolRadius m H G ε > R`**: whenever $0 < m$ and
$r > R \ge 0$, no $\ell_\infty$-ball of diameter $r$ (`{lam | ∀ i, |lam i - c i| ≤ r / 2}`) is
contained in `dualBox m R`. -/
theorem not_exists_linfBall_dualBox_of_gt_R {m : ℕ} {R r : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hgt : R < r) :
    ¬ ∃ c : EuclideanSpace ℝ (Fin m),
      {lam : EuclideanSpace ℝ (Fin m) | ∀ i, |lam i - c i| ≤ r / 2} ⊆ dualBox m R := by
  rintro ⟨c, hsub⟩; let i0 : Fin m := ⟨0, hm⟩
  have hlow := hsub (a := WithLp.toLp 2 (fun i ↦ c i - r / 2)) fun i ↦ by
    change |c i - r / 2 - c i| ≤ r / 2
    rw [show c i - r / 2 - c i = -(r / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have hhigh := hsub (a := WithLp.toLp 2 (fun i ↦ c i + r / 2)) fun i ↦ by
    change |c i + r / 2 - c i| ≤ r / 2
    rw [show c i + r / 2 - c i = r / 2 by ring, abs_of_nonneg (by linarith)]
  linarith [(hlow i0).1, (hhigh i0).2]

/-- Concrete witness at $n = 1$, $m = 1$, $R = 1$, $\varepsilon = 1 \in [0, 1]$, $H = 1/10$,
$G = 1/5$, $x_0 = 0$, and $h_0(x) = \frac{1}{10}(x_0^2 - 1)$ on $\mathcal{K} = [-1, 1]$ satisfying
nonemptiness, compactness, Slater's condition, convexity, $(1/5)$-smoothness, $(1/5)$-Lipschitzness
on $\mathrm{conv}(\mathcal{K} \cup \{x_0\})$, bound $|h_0(x)| \le 1/10$ on $\mathcal{K}$, and
optimal dual multiplier $\lambda^* = 0 \in \mathrm{dualBox}\ 1\ 1$, yet
`dualSolRadius 1 (1/10) (1/5) 1 = 5/2 > 1` so no $\ell_\infty$-ball of diameter $r(\varepsilon)$
fits inside `dualBox 1 1`. -/
theorem not_exists_linfBall_dualBox_witness :
    let x0 : EuclideanSpace ℝ (Fin 1) := 0
    let h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 10 : ℝ) * ((x 0) ^ 2 - 1)
    (constraintSet h).Nonempty ∧ IsCompact (constraintSet h) ∧ (∀ i, h i 0 < 0) ∧
    (∀ i, ConvexOn ℝ Set.univ (h i)) ∧
    (∀ i, TauCeti.HasLipschitzGrad (1 / 5) (h i) (fun x ↦ (1 / 5 : ℝ) • x)) ∧
    (∀ i, ∀ x ∈ convexHull ℝ (constraintSet h ∪ {x0}),
      ∀ y ∈ convexHull ℝ (constraintSet h ∪ {x0}), |h i x - h i y| ≤ (1 / 5) * ‖x - y‖) ∧
    (∀ i, ∀ x ∈ constraintSet h, |h i x| ≤ 1 / 10) ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ dualBox 1 1 ∧
    dualObj x0 h 0 = ‖(0 : EuclideanSpace ℝ (Fin 1)) - x0‖ ^ 2 ∧
    1 < dualSolRadius 1 (1 / 10) (1 / 5) 1 ∧
    ¬ ∃ c : EuclideanSpace ℝ (Fin 1),
      {lam : EuclideanSpace ℝ (Fin 1) |
        ∀ i, |lam i - c i| ≤ dualSolRadius 1 (1 / 10) (1 / 5) 1 / 2} ⊆ dualBox 1 1 := by
  intro x0 h
  have hnorm1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z ↦ by
    rw [← Real.sqrt_sq (norm_nonneg z), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
      Real.sqrt_sq_eq_abs]
  have hK_iff : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ constraintSet h ↔ x 0 ∈ Icc (-1 : ℝ) 1 :=
    fun x ↦ by
      simp only [mem_constraintSet_iff, mem_Icc]
      refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ _ ↦ by
        dsimp only [h]; nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : 0 ≤ 1 + x 0)]⟩
      have h0 := hx 0; dsimp only [h] at h0
      exact abs_le.1 ((sq_le_sq₀ (abs_nonneg _) zero_le_one).1 (by rw [sq_abs]; linarith))
  have hSlater : ∀ i, h i 0 < 0 := fun _ ↦ by dsimp only [h]; norm_num
  have hx0_mem : x0 ∈ constraintSet h := fun i ↦ (hSlater i).le
  have hderiv : ∀ i x, HasFDerivAt (h i) (innerSL ℝ ((1 / 5 : ℝ) • x)) x := fun _ x ↦ by
    have hd := ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_mul
      (1 / 5 : ℝ)).sub_const (1 / 10 : ℝ)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv
      (by ext v; simp)
    dsimp only [h]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; ring
  have hsmooth : ∀ i, TauCeti.HasLipschitzGrad (1 / 5) (h i) (fun x ↦ (1 / 5 : ℝ) • x) :=
    fun i ↦ ⟨by norm_num, hderiv i, fun x y ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]⟩
  have hconv : ∀ i, ConvexOn ℝ Set.univ (h i) := fun i ↦ by
    rw [← strongConvexOn_zero, strongConvexOn_univ_iff_first_order (hderiv i)]
    intro x y; simp only [zero_div, zero_mul, add_zero, PiLp.inner_apply, Fin.sum_univ_one,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, h]
    nlinarith [sq_nonneg (y 0 - x 0)]
  have hcont : ∀ i, Continuous (h i) := fun i ↦ (hsmooth i).continuous
  have hK_compact : IsCompact (constraintSet h) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_constraintSet hcont) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨1, fun x hx ↦ by rw [mem_closedBall_zero_iff, hnorm1]; exact abs_le.2 ((hK_iff x).1 hx)⟩
  have hconv_hull : convexHull ℝ (constraintSet h ∪ {x0}) = constraintSet h := by
    rw [union_eq_self_of_subset_right (singleton_subset_iff.2 hx0_mem)]
    exact (convex_constraintSet hconv).convexHull_eq
  have hlip : ∀ i, ∀ x ∈ convexHull ℝ (constraintSet h ∪ {x0}),
      ∀ y ∈ convexHull ℝ (constraintSet h ∪ {x0}), |h i x - h i y| ≤ (1 / 5) * ‖x - y‖ := by
    rw [hconv_hull]; intro _ x hx y hy
    obtain ⟨hx1, hx2⟩ := (hK_iff x).1 hx; obtain ⟨hy1, hy2⟩ := (hK_iff y).1 hy; rw [hnorm1]
    dsimp only [h]
    rw [show (1 / 10 : ℝ) * ((x 0) ^ 2 - 1) - (1 / 10) * ((y 0) ^ 2 - 1) =
      ((1 / 10) * (x 0 + y 0)) * (x 0 - y 0) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have hH : ∀ i, ∀ x ∈ constraintSet h, |h i x| ≤ 1 / 10 := fun _ x hx ↦ by
    obtain ⟨hx1, hx2⟩ := (hK_iff x).1 hx; dsimp only [h]
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (x 0)],
      by nlinarith [mul_nonneg (sub_nonneg.2 hx2) (by linarith : 0 ≤ 1 + x 0)]⟩
  have hd0 : dualObj x0 h 0 = ‖(0 : EuclideanSpace ℝ (Fin 1)) - x0‖ ^ 2 := by
    refine le_antisymm
      (dualObj_le_norm_sub_sq_of_mem_constraintSet x0 hcont hconv hx0_mem (zero_mem_dualCone _)) ?_
    rw [dualObj_eq_lagrangian_primalMinimizer x0 hcont hconv (zero_mem_dualCone _), lagrangian_def,
      inner_zero_left, add_zero]
    simp [x0]
  have hrad : dualSolRadius 1 (1 / 10) (1 / 5) 1 = 5 / 2 := by
    rw [dualSolRadius_def, Real.sqrt_one]; norm_num
  exact ⟨⟨0, hx0_mem⟩, hK_compact, hSlater, hconv, hsmooth, hlip, hH, zero_mem_dualBox zero_le_one,
    hd0, by rw [hrad]; norm_num,
    by rw [hrad]; exact not_exists_linfBall_dualBox_of_gt_R Nat.one_pos zero_le_one (by norm_num)⟩

/-! ### 4. Approximate Primal-Dual Oracle via Nesterov AGD and Scaling Invariance -/

/-- Approximate primal-dual oracle running $T_{\mathrm{int}}$ iterations of `nesterovAGD` on
$x \mapsto \mathcal{L}(x, \lambda)$ with $\alpha = 2$, $\beta = 2 + (\sum_i \lambda_i) L$, and
initial point $x_0$, returning
$(x_\lambda, \mathbf{h}(x_\lambda), \mathcal{L}(x_\lambda, \lambda))$. -/
def primalDualOracleNesterov {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : ℝ) (lam : EuclideanSpace ℝ (Fin m)) (T_int : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
  let β := 2 + (∑ i, lam i) * L
  let xLam := nesterovAGD (fun x ↦ (2 : ℝ) • (x - x0) + ∑ i, lam i • gradH i x) 2 β x0 T_int
  (xLam, constraintVec h xLam, lagrangian x0 h xLam lam)

/-- Definitional unfolding of `primalDualOracleNesterov`. -/
theorem primalDualOracleNesterov_def {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : ℝ) (lam : EuclideanSpace ℝ (Fin m)) (T_int : ℕ) :
    primalDualOracleNesterov x0 h gradH L lam T_int =
      let β := 2 + (∑ i, lam i) * L
      let xLam := nesterovAGD (fun x ↦ (2 : ℝ) • (x - x0) + ∑ i, lam i • gradH i x) 2 β x0 T_int
      (xLam, constraintVec h xLam, lagrangian x0 h xLam lam) := by rfl

@[simp, grind =]
theorem primalDualOracleNesterov_grad {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : ℝ) (lam : EuclideanSpace ℝ (Fin m)) (T_int : ℕ) :
    (primalDualOracleNesterov x0 h gradH L lam T_int).2.1 =
      constraintVec h (primalDualOracleNesterov x0 h gradH L lam T_int).1 := by rfl

/-- **Approximate Dual Gradient, Primal Distance, and Value Bounds from Primal Suboptimality**:
given any $\tilde{\varepsilon}$-optimal primal iterate $x_\lambda$ satisfying
$\mathcal{L}(x_\lambda, \lambda) - d(\lambda) \le \tilde{\varepsilon}$ for
$\lambda \in \mathrm{dualCone}\ m$, if each $h_i$ satisfies
$|h_i(x_\lambda) - h_i(x^*_\lambda)| \le G \|x_\lambda - x^*_\lambda\|$ ($0 \le G$), then:
1. $\|\mathbf{h}(x_\lambda) - \nabla d(\lambda)\| \le \sqrt{m G^2 \tilde{\varepsilon}}$;
2. $\|x_\lambda - x^*_\lambda\|^2 \le \tilde{\varepsilon}$;
3. $0 \le \mathcal{L}(x_\lambda, \lambda) - d(\lambda)$ and
   $|\mathcal{L}(x_\lambda, \lambda) - d(\lambda)| \le \tilde{\varepsilon}$. -/
theorem approx_oracle_bounds_of_lagrangian_sub_le {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam : EuclideanSpace ℝ (Fin m)}
    {xLam : EuclideanSpace ℝ (Fin n)} {G teps : ℝ}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam : lam ∈ dualCone m) (hsub : lagrangian x0 h xLam lam - dualObj x0 h lam ≤ teps)
    (hG : 0 ≤ G)
    (hlip : ∀ i, |h i xLam - h i (primalMinimizer x0 h lam)| ≤
      G * ‖xLam - primalMinimizer x0 h lam‖) :
    ‖constraintVec h xLam - dualGrad x0 h lam‖ ≤ Real.sqrt ((m : ℝ) * G ^ 2 * teps) ∧
    ‖xLam - primalMinimizer x0 h lam‖ ^ 2 ≤ teps ∧
    0 ≤ lagrangian x0 h xLam lam - dualObj x0 h lam ∧
    |lagrangian x0 h xLam lam - dualObj x0 h lam| ≤ teps := by
  have hval_nn : 0 ≤ lagrangian x0 h xLam lam - dualObj x0 h lam :=
    sub_nonneg.2 (dualObj_le_lagrangian x0 hh_cont hh_conv hlam xLam)
  have hdist_sq : ‖xLam - primalMinimizer x0 h lam‖ ^ 2 ≤ teps :=
    (norm_sub_primalMinimizer_sq_le x0 hh_cont hh_conv hlam xLam).trans hsub
  have hgrad : ‖constraintVec h xLam - dualGrad x0 h lam‖ ≤ Real.sqrt ((m : ℝ) * G ^ 2 * teps) := by
    rw [dualGrad_def]
    have hsq1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_constraintVec_sub_le hG hlip)
    refine Real.le_sqrt_of_sq_le (hsq1.trans ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    exact mul_le_mul_of_nonneg_left hdist_sq (by positivity)
  exact ⟨hgrad, hdist_sq, hval_nn, (abs_of_nonneg hval_nn).trans_le hsub⟩

/-- Uniform initial-distance bound $\|x_0 - x^*_\lambda\|^2 \le 2(B^2 + m^2 G^2 R^2)$ for all
$\lambda \in \mathrm{dualBox}\ m\ R$ when $\lambda^* \in \mathrm{dualBox}\ m\ R$,
$x^*_{\lambda^*} = x^*$, $\|x^* - x_0\| \le B$ ($0 \le B$, $0 \le G$, $0 \le R$), and
`primalMinimizer x0 h` is $(\sqrt{m}\, G)$-Lipschitz between $\lambda$ and $\lambda^*$. -/
theorem norm_sub_primalMinimizer_sq_le_two_mul {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar lam : EuclideanSpace ℝ (Fin m)} {B G R : ℝ}
    (hB_nn : 0 ≤ B) (hG_nn : 0 ≤ G) (hR_nn : 0 ≤ R)
    (hlamStar : lamStar ∈ dualBox m R) (hlam : lam ∈ dualBox m R)
    (hprim_star : primalMinimizer x0 h lamStar = xStar) (hB : ‖xStar - x0‖ ≤ B)
    (hlip_prim : ‖primalMinimizer x0 h lam - primalMinimizer x0 h lamStar‖ ≤
      Real.sqrt m * G * ‖lam - lamStar‖) :
    ‖x0 - primalMinimizer x0 h lam‖ ^ 2 ≤ 2 * (B ^ 2 + (m : ℝ) ^ 2 * G ^ 2 * R ^ 2) := by
  set xLam := primalMinimizer x0 h lam
  have htri : ‖x0 - xLam‖ ≤ ‖x0 - xStar‖ + ‖xStar - xLam‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x0 - xStar) (xStar - xLam)
  have hpara : ‖x0 - xLam‖ ^ 2 ≤ 2 * (‖x0 - xStar‖ ^ 2 + ‖xStar - xLam‖ ^ 2) := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
    nlinarith [sq_nonneg (‖x0 - xStar‖ - ‖xStar - xLam‖)]
  have h1 : ‖x0 - xStar‖ ^ 2 ≤ B ^ 2 := by
    rw [norm_sub_rev]; exact (sq_le_sq₀ (norm_nonneg _) hB_nn).2 hB
  have hlam_norm_sq : ‖lam - lamStar‖ ^ 2 ≤ (m : ℝ) * R ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hi1 := hlam i; have hi2 := hlamStar i
    exact sq_le_sq.2 ((abs_le.2 ⟨by rw [PiLp.sub_apply]; linarith [hi1.1, hi2.2],
      by rw [PiLp.sub_apply]; linarith [hi1.2, hi2.1]⟩).trans_eq (abs_of_nonneg hR_nn).symm)
  have h2 : ‖xStar - xLam‖ ^ 2 ≤ (m : ℝ) ^ 2 * G ^ 2 * R ^ 2 := by
    rw [← hprim_star, norm_sub_rev]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hlip_prim
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_left hlam_norm_sq (by positivity)).trans_eq (by ring))
  linarith

/-- Explicit internal Nesterov AGD iteration bound $T_{\mathrm{Internal}}$ on `dualBox m R`:
$\left\lceil \sqrt{(2 + m R L) / 2} \, \log\!\left(\frac{(2 + m R L) \cdot
2(B^2 + m^2 G^2 R^2)}{\tilde{\varepsilon}}\right) \right\rceil$. -/
def internalIterBound (m : ℕ) (R L B G teps : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt ((2 + (m : ℝ) * R * L) / 2) *
    Real.log ((2 + (m : ℝ) * R * L) * (2 * (B ^ 2 + (m : ℝ) ^ 2 * G ^ 2 * R ^ 2)) / teps))

/-- Definitional unfolding of `internalIterBound`. -/
theorem internalIterBound_def (m : ℕ) (R L B G teps : ℝ) :
    internalIterBound m R L B G teps =
      Nat.ceil (Real.sqrt ((2 + (m : ℝ) * R * L) / 2) *
        Real.log ((2 + (m : ℝ) * R * L) *
          (2 * (B ^ 2 + (m : ℝ) ^ 2 * G ^ 2 * R ^ 2)) / teps)) := by rfl

/-- Internal Nesterov AGD primal suboptimality guarantee on `dualBox m R`: for any
$\lambda \in \mathrm{dualBox}\ m\ R$ ($0 \le R$, $0 \le L$, $0 < \tilde{\varepsilon}$) and
$T_{\mathrm{int}} \ge \mathrm{internalIterBound}\ m\ R\ L\ B\ G\ \tilde{\varepsilon}$, the primal
point $x_\lambda$ returned by `primalDualOracleNesterov` satisfies
$\mathcal{L}(x_\lambda, \lambda) - d(\lambda) \le \tilde{\varepsilon}$. -/
theorem primalDualOracleNesterov_lagrangian_sub_le {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar lam : EuclideanSpace ℝ (Fin m)}
    {R L B G teps : ℝ} {T_int : ℕ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hL_nn : 0 ≤ L) (hR_nn : 0 ≤ R) (hB_nn : 0 ≤ B) (hG_nn : 0 ≤ G) (hteps : 0 < teps)
    (hlamStar : lamStar ∈ dualBox m R) (hlam : lam ∈ dualBox m R)
    (hprim_star : primalMinimizer x0 h lamStar = xStar) (hB : ‖xStar - x0‖ ≤ B)
    (hlip_prim : ‖primalMinimizer x0 h lam - primalMinimizer x0 h lamStar‖ ≤
      Real.sqrt m * G * ‖lam - lamStar‖)
    (hT : internalIterBound m R L B G teps ≤ T_int) :
    lagrangian x0 h (primalDualOracleNesterov x0 h gradH L lam T_int).1 lam -
      dualObj x0 h lam ≤ teps := by
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦
    by simpa using (hh_conv i).continuousOn isOpen_univ
  have hlam_cone : lam ∈ dualCone m := dualBox_subset_dualCone m R hlam
  set β := 2 + (∑ i, lam i) * L
  have hsum_nn : 0 ≤ ∑ i, lam i := Finset.sum_nonneg fun i _ ↦ (hlam i).1
  have hsum_le : ∑ i, lam i ≤ (m : ℝ) * R := (Finset.sum_le_sum fun i _ ↦ (hlam i).2).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have h2β : (2 : ℝ) ≤ β := by dsimp only [β]; linarith [mul_nonneg hsum_nn hL_nn]
  have hβ_le : β ≤ 2 + (m : ℝ) * R * L := by
    dsimp only [β]; linarith [mul_le_mul_of_nonneg_right hsum_le hL_nn]
  have hsc := strongConvexOn_lagrangian x0 hh_conv hlam_cone
  have hsm := hasLipschitzGrad_lagrangian x0 hh_smooth hlam_cone
  have hmin := primalMinimizer_isMinOn x0 hh_cont hh_conv hlam_cone
  have hdist := norm_sub_primalMinimizer_sq_le_two_mul x0 hB_nn hG_nn hR_nn hlamStar hlam
    hprim_star hB hlip_prim
  have hceil_le : Nat.ceil (Real.sqrt (β / 2) *
      Real.log (β * ‖x0 - primalMinimizer x0 h lam‖ ^ 2 / teps)) ≤
        internalIterBound m R L B G teps := by
    set A := β * ‖x0 - primalMinimizer x0 h lam‖ ^ 2 / teps
    have hA_nn : 0 ≤ A := div_nonneg (mul_nonneg (zero_le_two.trans h2β) (sq_nonneg _)) hteps.le
    by_cases hA : A ≤ 1
    · rw [Nat.ceil_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
        (Real.log_nonpos hA_nn hA))]; exact Nat.zero_le _
    · push Not at hA; rw [internalIterBound_def]
      have hA_le : A ≤ (2 + (m : ℝ) * R * L) * (2 * (B ^ 2 + (m : ℝ) ^ 2 * G ^ 2 * R ^ 2)) / teps :=
        div_le_div_of_nonneg_right (mul_le_mul hβ_le hdist (sq_nonneg _) (by positivity)) hteps.le
      exact Nat.ceil_mono (mul_le_mul
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hβ_le zero_le_two))
        (Real.log_le_log (zero_lt_one.trans hA) hA_le) (Real.log_nonneg hA.le) (Real.sqrt_nonneg _))
  have hagd := nesterovAGD_sub_le_of_iter zero_lt_two hteps hsc hsm hmin (hceil_le.trans hT)
  rwa [dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv hlam_cone]

/-- **End-to-End Approximate Dual Gradient, Primal Solution, and Value Oracle Guarantees**:
for any $\lambda \in \mathrm{dualBox}\ m\ R$ ($0 \le R$, $0 \le L$, $0 < \tilde{\varepsilon}$) and
$T_{\mathrm{int}} \ge \mathrm{internalIterBound}\ m\ R\ L\ B\ G\ \tilde{\varepsilon}$, the output
`(xLam, g, v) := primalDualOracleNesterov x0 h gradH L lam T_int` satisfies:
1. $\|g - \nabla d(\lambda)\| \le \sqrt{m G^2 \tilde{\varepsilon}}$;
2. $\|x_\lambda - x^*_\lambda\|^2 \le \tilde{\varepsilon}$;
3. $0 \le v - d(\lambda)$ and $|v - d(\lambda)| \le \tilde{\varepsilon}$. -/
theorem primalDualOracleNesterov_guarantees {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar lam : EuclideanSpace ℝ (Fin m)}
    {R L B G teps : ℝ} {T_int : ℕ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hL_nn : 0 ≤ L) (hR_nn : 0 ≤ R) (hB_nn : 0 ≤ B) (hG_nn : 0 ≤ G) (hteps : 0 < teps)
    (hlamStar : lamStar ∈ dualBox m R) (hlam : lam ∈ dualBox m R)
    (hprim_star : primalMinimizer x0 h lamStar = xStar) (hB : ‖xStar - x0‖ ≤ B)
    (hlip_prim : ‖primalMinimizer x0 h lam - primalMinimizer x0 h lamStar‖ ≤
      Real.sqrt m * G * ‖lam - lamStar‖)
    (hlip_xLam : ∀ i,
      |h i (primalDualOracleNesterov x0 h gradH L lam T_int).1 - h i (primalMinimizer x0 h lam)| ≤
        G * ‖(primalDualOracleNesterov x0 h gradH L lam T_int).1 - primalMinimizer x0 h lam‖)
    (hT : internalIterBound m R L B G teps ≤ T_int) :
    let out := primalDualOracleNesterov x0 h gradH L lam T_int
    ‖out.2.1 - dualGrad x0 h lam‖ ≤ Real.sqrt ((m : ℝ) * G ^ 2 * teps) ∧
    ‖out.1 - primalMinimizer x0 h lam‖ ^ 2 ≤ teps ∧
    0 ≤ out.2.2 - dualObj x0 h lam ∧ |out.2.2 - dualObj x0 h lam| ≤ teps := by
  intro out; have hh_cont : ∀ i, Continuous (h i) := fun i ↦
    by simpa using (hh_conv i).continuousOn isOpen_univ
  exact approx_oracle_bounds_of_lagrangian_sub_le x0 hh_cont hh_conv
    (dualBox_subset_dualCone m R hlam) (primalDualOracleNesterov_lagrangian_sub_le x0 hh_conv
      hh_smooth hL_nn hR_nn hB_nn hG_nn hteps hlamStar hlam hprim_star hB hlip_prim hT)
    hG_nn hlip_xLam

/-- **Self-Contained Approximate Primal-Dual Oracle Guarantees under Global $G$-Lipschitz
Constraints and Slater**: derives `primalMinimizer` optimality, initial-distance bound, and
Lipschitz stability directly from convex, $L$-smooth, globally $G$-Lipschitz constraints, Slater's
condition, $\min_{x \in \mathcal{K}} \|x - x_0\| \le B$, and a dual maximizer in `dualBox m R`. -/
theorem primalDualOracleNesterov_guarantees_of_global_lipschitz {n m : ℕ}
    (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)} {R L B G teps : ℝ} {T_int : ℕ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hL_nn : 0 ≤ L) (hR_nn : 0 ≤ R) (hB_nn : 0 ≤ B) (hG_nn : 0 ≤ G) (hteps : 0 < teps)
    (hlip : ∀ i x y, |h i x - h i y| ≤ G * ‖x - y‖)
    (hSlater : ∃ xHat, ∀ i, h i xHat < 0)
    (hB : ∃ x ∈ constraintSet h, ‖x - x0‖ ≤ B)
    (hR_dual : ∃ lamStar ∈ dualBox m R, IsMaxOn (dualObj x0 h) (dualCone m) lamStar)
    (hlam : lam ∈ dualBox m R)
    (hT : internalIterBound m R L B G teps ≤ T_int) :
    let out := primalDualOracleNesterov x0 h gradH L lam T_int
    ‖out.2.1 - dualGrad x0 h lam‖ ≤ Real.sqrt ((m : ℝ) * G ^ 2 * teps) ∧
    ‖out.1 - primalMinimizer x0 h lam‖ ^ 2 ≤ teps ∧
    0 ≤ out.2.2 - dualObj x0 h lam ∧ |out.2.2 - dualObj x0 h lam| ≤ teps := by
  obtain ⟨lamStar, hlamStar_box, hlamStar_max⟩ := hR_dual
  have hlamStar_c := dualBox_subset_dualCone m R hlamStar_box
  obtain ⟨hh_cont, xStar, hxStar_mem, hxStar_min, hstrong⟩ :=
    exists_primalProjection_strong_duality_of_slater x0 hh_conv hSlater hlamStar_c hlamStar_max
  obtain ⟨xFeas, hxFeas_mem, hxFeas_B⟩ := hB
  have hxStar_B : ‖xStar - x0‖ ≤ B :=
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hxStar_min hxFeas_mem)).trans hxFeas_B
  have hprim_star :=
    primalMinimizer_eq_of_strong_duality x0 hh_cont hh_conv hxStar_mem hlamStar_c hstrong
  exact primalDualOracleNesterov_guarantees x0 hh_conv hh_smooth hL_nn hR_nn hB_nn hG_nn hteps
    hlamStar_box hlam hprim_star hxStar_B
    (norm_primalMinimizer_sub_le_of_lipschitz x0 hh_cont hh_conv
      (dualBox_subset_dualCone m R hlam) hlamStar_c hG_nn (fun i ↦ hlip i _ _))
    (fun i ↦ hlip i _ _) hT

/-- **Constraint-Rescaling Invariance**: scaling every constraint $h_i$ by $s > 0$ leaves
`constraintSet` unchanged, scales gradient smoothness $L \mapsto s L$ and dual multiplier bound
$R \mapsto R / s$ (with $(1 / s) • \lambda^* \in \mathrm{dualBox}\ m\ (R / s)$ and identical dual
value), and leaves both $m (R / s) (s L) = m R L$ and `internalIterBound` invariant. -/
theorem constraint_scaling_invariance {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {lamStar : EuclideanSpace ℝ (Fin m)} {s R L B G teps : ℝ} (hs : 0 < s)
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i))
    (hlamStar : lamStar ∈ dualBox m R) :
    let hScaled : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ s * h i x
    let gradScaled : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun i x ↦ s • gradH i x
    constraintSet hScaled = constraintSet h ∧
    (∀ i, TauCeti.HasLipschitzGrad (s * L) (hScaled i) (gradScaled i)) ∧
    ((1 / s) • lamStar) ∈ dualBox m (R / s) ∧
    dualObj x0 hScaled ((1 / s) • lamStar) = dualObj x0 h lamStar ∧
    (m : ℝ) * (R / s) * (s * L) = (m : ℝ) * R * L ∧
    internalIterBound m (R / s) (s * L) B (s * G) teps = internalIterBound m R L B G teps := by
  intro hScaled gradScaled; have hs_ne : s ≠ 0 := hs.ne'
  refine ⟨?_, ?_, ?_, ?_, by field_simp, ?_⟩
  · ext x; simp only [mem_constraintSet_iff, hScaled]
    exact forall_congr' fun _ ↦ ⟨fun hle ↦ nonpos_of_mul_nonpos_right hle hs,
      fun hle ↦ mul_nonpos_of_nonneg_of_nonpos hs.le hle⟩
  · intro i; rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨mul_nonneg hs.le (hh_smooth i).nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
    · exact ((hh_smooth i).hasFDerivAt x |>.const_mul s).congr_fderiv (by ext v; simp [gradScaled])
    · dsimp only [gradScaled]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hh_smooth i).lipschitz x y) hs.le
  · intro i; have hi := hlamStar i; simp only [PiLp.smul_apply, smul_eq_mul, mem_Icc]
    exact ⟨mul_nonneg (by positivity) hi.1,
      (mul_le_mul_of_nonneg_left hi.2 (by positivity)).trans_eq (by ring)⟩
  · rw [dualObj_def, dualObj_def]; congr 1; ext v; simp only [mem_image, mem_univ, true_and]
    refine exists_congr fun x ↦ ?_; rw [lagrangian_eq_add_sum, lagrangian_eq_add_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ show ((1 / s) • lamStar) i * hScaled i x =
      lamStar i * h i x by simp only [PiLp.smul_apply, smul_eq_mul, hScaled]; field_simp]
  · rw [internalIterBound_def, internalIterBound_def,
      show (m : ℝ) * (R / s) * (s * L) = (m : ℝ) * R * L by field_simp,
      show (m : ℝ) ^ 2 * (s * G) ^ 2 * (R / s) ^ 2 = (m : ℝ) ^ 2 * G ^ 2 * R ^ 2 by field_simp]

end Papers.arxiv_2109_09835

end
