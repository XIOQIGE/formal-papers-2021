module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan Stipanović, "DN-ADMM: Distributed
Newton ADMM for Multi-agent Optimization", arXiv:2109.14243v1, https://arxiv.org/abs/2109.14243.
Original paper copyright (c) 2021 Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan
Stipanović, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_14243.OptimalityKKT
public import Papers.arxiv_2109_14243.SpectralContraction

/-!
# Distributed Newton ADMM Updates, Per-Agent Implementation, and Iterate Properties

This module formalizes the compact matrix formulation and the distributed per-agent implementation
of $K$-th order Distributed Newton ADMM (`DNADMM`), together with dual range invariance, anchor
subdifferential optimality, the second-order optimality residual identity, and the Lipschitz-Taylor
error bound.

Given $n$ agents communicating over an undirected graph `G : SimpleGraph (Fin n)` with edge
orientation `(src, tgt)`, anchor agent `l : Fin n`, local smooth costs
$f^i : \mathbb{R}^d \to \mathbb{R}$, nonsmooth regularizer $g : \mathbb{R}^d \to
\overline{\mathbb{R}}$, penalty parameter $\mu > 0$, proximal parameter $\varepsilon \ge 0$, and
truncation order $K \in \mathbb{N}$, we develop:
1. **Compact DN-ADMM($K$) updates**: predictor step `dnadmmThetaHat`, approximate Newton primal
   update `dnadmmNextX`, corrector step `dnadmmNextZHat`, dual update `dnadmmNextY`, coupled step
   `dnadmmStep`, and iterate sequences `dnadmmIter`, `dnadmmZeroIter`, and `dnadmmIterZHat`.
2. **Inner Taylor-Newton communication recurrence**: the $K$-round sequence `newtonDirSeq`
   evaluating $\widehat{H}_t^{-1}(K) \nabla_x \mathcal{L}_\mu$ via $D_t^{-1}$ and $N$.
3. **Distributed per-agent implementation**: local state `DistState`, gradient `distGradH`,
   repaired inner recurrence `distDirRepaired`, transition `distStep` and trajectory `distIter`,
   equivalence with `dnadmmStep` and `dnadmmIter`, and comparison against `distDirLiteral` /
   `distStepLiteral`.
4. **Dual range invariance and anchor subdifferential inclusion**: invariance of
   $\mathrm{range}(B^\top)$ and subdifferential membership $y_{t+1}^{m+1} \in \partial
   g(\hat{z}_{t+1})$.
5. **Second-order optimality residual and norm bound**: the approximation error `dnadmmError`
   ($e_t$), the exact KKT residual identity, the modulus `dnadmmGamma` ($\gamma$), and the bound
   $\|e_t\| \le \gamma \|x_{t+1} - x_t\|$.

## Main declarations

* **Compact DN-ADMM($K$) updates**: `DNADMM.dnadmmThetaHat`,
  `DNADMM.eq_dnadmmThetaHat_iff_forall_augLagrangian_le`, `DNADMM.dnadmmNextX`,
  `DNADMM.dnadmmNextZHat`, `DNADMM.eq_dnadmmNextZHat_iff_forall_augLagrangian_le`,
  `DNADMM.dnadmmNextY`, `DNADMM.edgeConcat_dnadmmNextY`, `DNADMM.edgeBlock_dnadmmNextY`,
  `DNADMM.anchorBlock_dnadmmNextY`, `DNADMM.dnadmmStep`, `DNADMM.dnadmmIter`,
  `DNADMM.dnadmmZeroIter`, `DNADMM.dnadmmIterZHat`.
* **Inner Taylor-Newton recurrence**: `DNADMM.approxInvHessian_zero`,
  `DNADMM.approxInvHessian_succ`, `DNADMM.newtonDirSeq`, `DNADMM.newtonDirSeq_eq_approxInvHessian`,
  `DNADMM.dnadmmNextX_eq_sub_newtonDirSeq`, `DNADMM.dnadmmNextX_zero_eq`.
* **Distributed per-agent implementation**: `DNADMM.DistState`, `DNADMM.DistState.zero`,
  `DNADMM.distGradH`, `DNADMM.ofAgentBlocks_distGradH_eq_augLagGradX`, `DNADMM.distDirRepaired`,
  `DNADMM.ofAgentBlocks_distDirRepaired_eq_newtonDirSeq`, `DNADMM.distStep`, `DNADMM.distIter`,
  `DNADMM.distStep_matches_dnadmmStep`, `DNADMM.distIter_matches_dnadmmIter`,
  `DNADMM.distIter_eq_dnadmmIter`, `DNADMM.distIter_zero_matches_dnadmmZeroIter`,
  `DNADMM.distDirLiteral`, `DNADMM.distStepLiteral`,
  `DNADMM.counterexample_algorithm1_literal_step10`.
* **Dual range & subdifferential properties**: `DNADMM.dnadmmNextY_mem_range`,
  `DNADMM.dnadmmIter_dual_mem_range`, `DNADMM.dnadmmZeroIter_dual_mem_range`,
  `DNADMM.toEuclideanLin_constraintB_transpose_dnadmmNextX_sub`,
  `DNADMM.edgeConcat_dnadmmNextY_sub`, `DNADMM.anchorBlock_dnadmmNextY_mem_subdifferential`,
  `DNADMM.anchorBlock_dnadmmIter_succ_mem_subdifferential`,
  `DNADMM.inner_dnadmmNextZHat_sub_anchorBlock_dnadmmNextY_nonneg`.
* **Second-order optimality residual & error bound**: `DNADMM.dnadmmError`,
  `DNADMM.dnadmmIterError`, `DNADMM.grad_sub_add_dual_add_dnadmmError_eq_zero`,
  `DNADMM.grad_sub_add_optimalDualY_add_dnadmmError_eq_zero`,
  `DNADMM.toEuclideanLin_constraintB_dnadmmNextY_sub_eq`,
  `DNADMM.dnadmmIter_grad_sub_add_dual_add_error_eq_zero`, `DNADMM.dnadmmGamma`,
  `DNADMM.dnadmmGamma_pos`, `DNADMM.dnadmmGamma_antitone`, `DNADMM.norm_dnadmmError_le`,
  `DNADMM.norm_dnadmmIterError_le`.

## Source correspondence

Read against `work.tex` (`arXiv:2109.14243v1`):
* Section III-B, `\label{27a}`–`\label{27d}` (lines 248–255): `DNADMM.dnadmmThetaHat`,
  `DNADMM.dnadmmNextX`, `DNADMM.dnadmmNextZHat`, `DNADMM.dnadmmNextY`, `DNADMM.dnadmmStep`,
  `DNADMM.dnadmmIter`, `DNADMM.dnadmmZeroIter`, `DNADMM.dnadmmIterZHat`.
* Section III-B, `\label{28}` (lines 256–262): `DNADMM.approxInvHessian_zero`,
  `DNADMM.approxInvHessian_succ`, `DNADMM.newtonDirSeq`,
  `DNADMM.newtonDirSeq_eq_approxInvHessian`, `DNADMM.dnadmmNextX_eq_sub_newtonDirSeq`.
* Section III-B, Algorithm 1 (lines 263–289): `DNADMM.DistState`, `DNADMM.distGradH`,
  `DNADMM.ofAgentBlocks_distGradH_eq_augLagGradX`, `DNADMM.distDirRepaired`,
  `DNADMM.ofAgentBlocks_distDirRepaired_eq_newtonDirSeq`, `DNADMM.distStep`, `DNADMM.distIter`,
  `DNADMM.distStep_matches_dnadmmStep`, `DNADMM.distIter_matches_dnadmmIter`,
  `DNADMM.distIter_eq_dnadmmIter`, `DNADMM.distIter_zero_matches_dnadmmZeroIter`,
  `DNADMM.distDirLiteral`, `DNADMM.distStepLiteral`,
  `DNADMM.counterexample_algorithm1_literal_step10`.
* Section IV, Lemma 2 (line 305) & Appendix A, `\label{d2}` (lines 591–608):
  `DNADMM.dnadmmNextY_mem_range`, `DNADMM.dnadmmIter_dual_mem_range`,
  `DNADMM.dnadmmZeroIter_dual_mem_range` (with `DNADMM.optimalDualY_spec` in `OptimalityKKT`).
* Section IV, Lemma 3, `\label{inclusion}` (lines 310–314) & Appendix B, `\label{35}`
  (lines 609–618): `DNADMM.anchorBlock_dnadmmNextY_mem_subdifferential`,
  `DNADMM.anchorBlock_dnadmmIter_succ_mem_subdifferential`,
  `DNADMM.inner_dnadmmNextZHat_sub_anchorBlock_dnadmmNextY_nonneg`.
* Section IV, Lemma 4, `\label{error}` (lines 315–325) & Appendix C
  (lines 620–641): `DNADMM.dnadmmError`, `DNADMM.grad_sub_add_dual_add_dnadmmError_eq_zero`,
  `DNADMM.grad_sub_add_optimalDualY_add_dnadmmError_eq_zero`,
  `DNADMM.toEuclideanLin_constraintB_dnadmmNextY_sub_eq`,
  `DNADMM.dnadmmIter_grad_sub_add_dual_add_error_eq_zero`.
* Section IV, Lemma 5, `\label{gamma}` (lines 326–337) & Appendix D,
  `\label{61}`–`\label{66}` (lines 643–704): `DNADMM.dnadmmGamma`, `DNADMM.dnadmmGamma_pos`,
  `DNADMM.dnadmmGamma_antitone`, `DNADMM.norm_dnadmmError_le`, `DNADMM.norm_dnadmmIterError_le`.

## Formalization Notes

In Algorithm 1, Step 10 (`work.tex`, `arXiv:2109.14243v1`,
line 276), the local preconditioner inverse $(D_t^{ii})^{-1}$ is omitted before the neighbor-sum
term $\frac{1}{\mu}\sum_{j \in \mathcal{N}^i}(u_t^i(k) + u_t^j(k))$ relative to equation `(14)`
(`\label{28}`, line 260) and compact update `(13b)` (`\label{27b}`, line 251). On a connected
3-agent distributed LASSO instance satisfying all standing assumptions, the literal Step 10 update
diverges from the compact DN-ADMM($K$) step at $K = 1$
(`DNADMM.counterexample_algorithm1_literal_step10`). Restoring $(D_t^{ii})^{-1}$ on the full right
hand side (`DNADMM.distDirRepaired`) recovers exact agreement with `(14)` and `(13a)`–`(13d)` for
all iterations (`DNADMM.distIter_eq_dnadmmIter`, `DNADMM.distIter_matches_dnadmmIter`,
`DNADMM.distIter_zero_matches_dnadmmZeroIter`).
-/

@[expose] public section

open scoped Gradient InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2109_14243

/-! ### 1. Compact DN-ADMM($K$) Primal-Dual Updates -/

section CompactUpdates

/-- Predictor anchor proximal step
$\hat{\theta}_{t+1} = \mathrm{prox}_{\mu g}(x_t^l + \mu y_t^{m+1})$ computed prior to the
approximate Newton primal update. -/
noncomputable def dnadmmThetaHat {n m d : ℕ} (l : Fin n) (μ : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) : EuclideanSpace ℝ (Fin d) :=
  proxOp μ g (agentBlock x l + μ • anchorBlock y)

/-- Definitional formula for `DNADMM.dnadmmThetaHat`. -/
lemma dnadmmThetaHat_def {n m d : ℕ} (l : Fin n) (μ : ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    dnadmmThetaHat l μ g x y = proxOp μ g (agentBlock x l + μ • anchorBlock y) := rfl

/-- Variational characterization of `dnadmmThetaHat`: for closed, proper, convex $g$ and $0 < \mu$,
$\hat{\theta} = \mathrm{dnadmmThetaHat}\, l\, \mu\, g\, x\, y$ if and only if
$[0, \dots, 0, \hat{\theta}^\top]^\top$ minimizes
$\hat{w} \mapsto \mathcal{L}_\mu(x, [0, \dots, 0, \hat{w}^\top]^\top; y)$. -/
theorem eq_dnadmmThetaHat_iff_forall_augLagrangian_le {n m d : ℕ} (src tgt : Fin m → Fin n)
    (l : Fin n) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EReal} (hg : IsClosedProperConvex g) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (thetaHat : EuclideanSpace ℝ (Fin d)) :
    thetaHat = dnadmmThetaHat l μ g x y ↔
      ∀ wHat : EuclideanSpace ℝ (Fin d),
        augLagrangian src tgt l μ f g x (embedAnchor m thetaHat) y ≤
          augLagrangian src tgt l μ f g x (embedAnchor m wHat) y := by
  rw [dnadmmThetaHat_def, eq_proxOp_iff_forall_augLagrangian_embedAnchor_le src tgt l f hg hμ x y]

section SharedCompactParams

variable {n m d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (src tgt : Fin m → Fin n)
  (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
  (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ)

/-- Compact $K$-th order approximate Newton primal update
$x_{t+1} = x_t - \widehat{H}_t^{-1}(K) \nabla_x \mathcal{L}_\mu(x_t, \theta_{t+1}; y_t)$. -/
noncomputable def dnadmmNextX (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) : EuclideanSpace ℝ (Fin n × Fin d) :=
  x - Matrix.toEuclideanLin (approxInvHessian G l μ ε f x K)
    (augLagGradX src tgt l μ f x (embedAnchor m (dnadmmThetaHat l μ g x y)) y)

/-- Definitional formula for `DNADMM.dnadmmNextX`. -/
lemma dnadmmNextX_def (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    dnadmmNextX G src tgt l μ ε f g K x y =
      x - Matrix.toEuclideanLin (approxInvHessian G l μ ε f x K)
        (augLagGradX src tgt l μ f x (embedAnchor m (dnadmmThetaHat l μ g x y)) y) := rfl

/-- Corrector anchor proximal update
$\hat{z}_{t+1} = \mathrm{prox}_{\mu g}(x_{t+1}^l + \mu y_t^{m+1})$ evaluated at the updated anchor
primal block $x_{t+1}^l$. -/
noncomputable def dnadmmNextZHat (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) : EuclideanSpace ℝ (Fin d) :=
  proxOp μ g (agentBlock (dnadmmNextX G src tgt l μ ε f g K x y) l + μ • anchorBlock y)

/-- Definitional formula for `DNADMM.dnadmmNextZHat`. -/
lemma dnadmmNextZHat_def (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    dnadmmNextZHat G src tgt l μ ε f g K x y =
      proxOp μ g (agentBlock (dnadmmNextX G src tgt l μ ε f g K x y) l + μ • anchorBlock y) := rfl

/-- Compact dual multiplier update
$y_{t+1} = y_t + \mu^{-1}(B^\top x_{t+1} - z_{t+1})$ with $z_{t+1} = [0, \dots, 0,
\hat{z}_{t+1}^\top]^\top$. -/
noncomputable def dnadmmNextY (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) : EuclideanSpace ℝ (Fin (m + 1) × Fin d) :=
  y + μ⁻¹ • (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ
      (dnadmmNextX G src tgt l μ ε f g K x y) -
    embedAnchor m (dnadmmNextZHat G src tgt l μ ε f g K x y))

/-- Definitional formula for `DNADMM.dnadmmNextY`. -/
lemma dnadmmNextY_def (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    dnadmmNextY G src tgt l μ ε f g K x y =
      y + μ⁻¹ • (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ
          (dnadmmNextX G src tgt l μ ε f g K x y) -
        embedAnchor m (dnadmmNextZHat G src tgt l μ ε f g K x y)) := rfl

/-- First $m$ edge blocks of `dnadmmNextY`:
$y_{t+1}^{[m]} = y_t^{[m]} + \mu^{-1} A^\top x_{t+1}$. -/
@[simp, grind =]
theorem edgeConcat_dnadmmNextY (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    edgeConcat (dnadmmNextY G src tgt l μ ε f g K x y) =
      edgeConcat y + μ⁻¹ • Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ
        (dnadmmNextX G src tgt l μ ε f g K x y) := by
  rw [dnadmmNextY_def, edgeConcat_add, edgeConcat_smul, edgeConcat_sub,
    edgeConcat_toEuclideanLin_constraintB_transpose, edgeConcat_embedAnchor, sub_zero]

/-- Single-edge block evaluation of `dnadmmNextY`:
$y_{t+1}^e = y_t^e + \mu^{-1}(x_{t+1}^{\mathrm{src}(e)} - x_{t+1}^{\mathrm{tgt}(e)})$. -/
@[simp, grind =]
theorem edgeBlock_dnadmmNextY (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (e : Fin m) :
    edgeBlock (dnadmmNextY G src tgt l μ ε f g K x y) e =
      edgeBlock y e + μ⁻¹ • (agentBlock (dnadmmNextX G src tgt l μ ε f g K x y) (src e) -
        agentBlock (dnadmmNextX G src tgt l μ ε f g K x y) (tgt e)) := by
  rw [dnadmmNextY_def, edgeBlock_add, edgeBlock_smul, edgeBlock_sub,
    edgeBlock_toEuclideanLin_constraintB_transpose, edgeBlock_embedAnchor, sub_zero]

/-- Anchor block of `dnadmmNextY`:
$y_{t+1}^{m+1} = y_t^{m+1} + \mu^{-1}(x_{t+1}^l - \hat{z}_{t+1})$. -/
@[simp, grind =]
theorem anchorBlock_dnadmmNextY (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    anchorBlock (dnadmmNextY G src tgt l μ ε f g K x y) =
      anchorBlock y + μ⁻¹ • (agentBlock (dnadmmNextX G src tgt l μ ε f g K x y) l -
        dnadmmNextZHat G src tgt l μ ε f g K x y) := by
  rw [dnadmmNextY_def, anchorBlock_add, anchorBlock_smul, anchorBlock_sub,
    anchorBlock_toEuclideanLin_constraintB_transpose, anchorBlock_embedAnchor]

/-- Coupled one-step primal-dual transition operator $(x_t, y_t) \mapsto (x_{t+1}, y_{t+1})$ of
$K$-th order Distributed Newton ADMM. -/
noncomputable def dnadmmStep
    (p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d) :=
  (dnadmmNextX G src tgt l μ ε f g K p.1 p.2, dnadmmNextY G src tgt l μ ε f g K p.1 p.2)

/-- Definitional formula for `DNADMM.dnadmmStep`. -/
lemma dnadmmStep_def
    (p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    dnadmmStep G src tgt l μ ε f g K p =
      (dnadmmNextX G src tgt l μ ε f g K p.1 p.2, dnadmmNextY G src tgt l μ ε f g K p.1 p.2) := rfl

@[simp, grind =]
lemma dnadmmStep_fst
    (p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    (dnadmmStep G src tgt l μ ε f g K p).1 = dnadmmNextX G src tgt l μ ε f g K p.1 p.2 := rfl

@[simp, grind =]
lemma dnadmmStep_snd
    (p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    (dnadmmStep G src tgt l μ ε f g K p).2 = dnadmmNextY G src tgt l μ ε f g K p.1 p.2 := rfl

/-- Primal-dual iterate sequence $(x_t, y_t)_{t \in \mathbb{N}}$ of $K$-th order DN-ADMM starting
from an arbitrary initial pair $p_0 = (x_0, y_0)$. -/
noncomputable def dnadmmIter
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)
  | 0 => p₀
  | t + 1 => dnadmmStep G src tgt l μ ε f g K (dnadmmIter p₀ t)

@[simp, grind =]
lemma dnadmmIter_zero
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    dnadmmIter G src tgt l μ ε f g K p₀ 0 = p₀ := rfl

@[simp, grind =]
lemma dnadmmIter_succ
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (t : ℕ) :
    dnadmmIter G src tgt l μ ε f g K p₀ (t + 1) =
      dnadmmStep G src tgt l μ ε f g K (dnadmmIter G src tgt l μ ε f g K p₀ t) := rfl

/-- Zero-initialized primal-dual iterate sequence $(x_t, y_t)_{t \in \mathbb{N}}$ of $K$-th order
DN-ADMM starting from $(x_0, y_0) = (0, 0)$. -/
noncomputable def dnadmmZeroIter (t : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d) :=
  dnadmmIter G src tgt l μ ε f g K (0, 0) t

/-- Definitional formula for `DNADMM.dnadmmZeroIter`. -/
lemma dnadmmZeroIter_def (t : ℕ) :
    dnadmmZeroIter G src tgt l μ ε f g K t = dnadmmIter G src tgt l μ ε f g K (0, 0) t := rfl

@[simp, grind =]
lemma dnadmmZeroIter_zero : dnadmmZeroIter G src tgt l μ ε f g K 0 = (0, 0) := rfl

@[simp, grind =]
lemma dnadmmZeroIter_succ (t : ℕ) :
    dnadmmZeroIter G src tgt l μ ε f g K (t + 1) =
      dnadmmStep G src tgt l μ ε f g K (dnadmmZeroIter G src tgt l μ ε f g K t) := rfl

/-- Corrector anchor proximal sequence $\hat{z}_{t+1} = \mathrm{prox}_{\mu g}(x_{t+1}^l + \mu
y_t^{m+1})$ along a DN-ADMM($K$) trajectory `dnadmmIter`. -/
noncomputable def dnadmmIterZHat
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  dnadmmNextZHat G src tgt l μ ε f g K
    (dnadmmIter G src tgt l μ ε f g K p₀ t).1 (dnadmmIter G src tgt l μ ε f g K p₀ t).2

/-- Definitional formula for `DNADMM.dnadmmIterZHat`. -/
lemma dnadmmIterZHat_def
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (t : ℕ) :
    dnadmmIterZHat G src tgt l μ ε f g K p₀ t =
      dnadmmNextZHat G src tgt l μ ε f g K
        (dnadmmIter G src tgt l μ ε f g K p₀ t).1 (dnadmmIter G src tgt l μ ε f g K p₀ t).2 := rfl

end SharedCompactParams

/-- Variational characterization of `dnadmmNextZHat`: for closed, proper, convex $g$ and $0 < \mu$,
$\hat{z} = \mathrm{dnadmmNextZHat}\, G\, \mathrm{src}\, \mathrm{tgt}\, l\, \mu\, \varepsilon\, f\,
g\, K\, x\, y$ if and only if $[0, \dots, 0, \hat{z}^\top]^\top$ minimizes
$\hat{w} \mapsto \mathcal{L}_\mu(x_{t+1}, [0, \dots, 0, \hat{w}^\top]^\top; y)$. -/
theorem eq_dnadmmNextZHat_iff_forall_augLagrangian_le {n m d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (src tgt : Fin m → Fin n) (l : Fin n) {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) (K : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (zHat : EuclideanSpace ℝ (Fin d)) :
    zHat = dnadmmNextZHat G src tgt l μ ε f g K x y ↔
      ∀ wHat : EuclideanSpace ℝ (Fin d),
        augLagrangian src tgt l μ f g
            (dnadmmNextX G src tgt l μ ε f g K x y) (embedAnchor m zHat) y ≤
          augLagrangian src tgt l μ f g
            (dnadmmNextX G src tgt l μ ε f g K x y) (embedAnchor m wHat) y := by
  rw [dnadmmNextZHat_def,
    eq_proxOp_iff_forall_augLagrangian_embedAnchor_le src tgt l f hg hμ _ y]

end CompactUpdates

/-! ### 2. Inner Taylor-Newton Communication Recurrence -/

section TaylorNewtonRecurrence

variable {n m d : ℕ}

private lemma toEuclideanLin_mul_vec {N K M : Type*} [Fintype K] [Fintype M]
    [DecidableEq K] [DecidableEq M] (A : Matrix N K ℝ) (C : Matrix K M ℝ)
    (v : EuclideanSpace ℝ M) :
    Matrix.toEuclideanLin (A * C) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin C v) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_vec {N : Type*} [Fintype N] [DecidableEq N]
    (v : EuclideanSpace ℝ N) : Matrix.toEuclideanLin (1 : Matrix N N ℝ) v = v := by
  ext i; simp

/-- Zeroth-order truncated Hessian inverse equals the block-diagonal inverse $D_t^{-1}$. -/
theorem approxInvHessian_zero (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    approxInvHessian G l μ ε f x 0 = (diagSplitD G l μ ε f x)⁻¹ := by
  rw [approxInvHessian_def, Finset.range_one, Finset.sum_singleton, pow_zero, Matrix.mul_one,
    invSqrtD_mul_self G l hμ hε hf x]

/-- Matrix Horner recurrence for the truncated Hessian inverse:
$\widehat{H}_t^{-1}(K + 1) = D_t^{-1} + D_t^{-1} N \widehat{H}_t^{-1}(K)$. -/
theorem approxInvHessian_succ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    approxInvHessian G l μ ε f x (K + 1) =
      (diagSplitD G l μ ε f x)⁻¹ +
        (diagSplitD G l μ ε f x)⁻¹ * offDiagSplitN G d μ * approxInvHessian G l μ ε f x K := by
  set Dhs := invSqrtD G l μ ε f x
  set S := normSplitS G l μ ε f x
  set P := ∑ i ∈ Finset.range (K + 1), S ^ i
  have hsum : ∑ i ∈ Finset.range (K + 2), S ^ i = 1 + S * P := by
    rw [Finset.sum_range_succ' (fun i ↦ S ^ i) (K + 1), pow_zero, add_comm]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' S i
  rw [approxInvHessian_def, hsum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  congr 1
  · exact invSqrtD_mul_self G l hμ hε hf x
  · calc
      Dhs * (S * P) * Dhs
          = (Dhs * Dhs) * offDiagSplitN G d μ * (Dhs * P * Dhs) := by
            dsimp only [S, Dhs]; rw [normSplitS_def]; simp only [mul_assoc]
      _ = (diagSplitD G l μ ε f x)⁻¹ * offDiagSplitN G d μ *
            approxInvHessian G l μ ε f x K := by
            rw [invSqrtD_mul_self G l hμ hε hf x, ← approxInvHessian_def]

/-- Inner Taylor-Newton communication sequence $u_t(k)$ initialized at $u_t(0) = D_t^{-1} g_t$ and
iterated via $u_t(k + 1) = D_t^{-1} g_t + D_t^{-1} N u_t(k)$. -/
noncomputable def newtonDirSeq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l : Fin n)
    (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x grad : EuclideanSpace ℝ (Fin n × Fin d)) : ℕ → EuclideanSpace ℝ (Fin n × Fin d)
  | 0 => Matrix.toEuclideanLin (diagSplitD G l μ ε f x)⁻¹ grad
  | k + 1 =>
      Matrix.toEuclideanLin (diagSplitD G l μ ε f x)⁻¹ grad +
        Matrix.toEuclideanLin (diagSplitD G l μ ε f x)⁻¹
          (Matrix.toEuclideanLin (offDiagSplitN G d μ) (newtonDirSeq G l μ ε f x grad k))

@[simp, grind =]
lemma newtonDirSeq_zero (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l : Fin n) (μ ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x grad : EuclideanSpace ℝ (Fin n × Fin d)) :
    newtonDirSeq G l μ ε f x grad 0 =
      Matrix.toEuclideanLin (diagSplitD G l μ ε f x)⁻¹ grad := rfl

@[simp, grind =]
lemma newtonDirSeq_succ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l : Fin n) (μ ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x grad : EuclideanSpace ℝ (Fin n × Fin d))
    (k : ℕ) :
    newtonDirSeq G l μ ε f x grad (k + 1) =
      Matrix.toEuclideanLin (diagSplitD G l μ ε f x)⁻¹ grad +
        Matrix.toEuclideanLin (diagSplitD G l μ ε f x)⁻¹
          (Matrix.toEuclideanLin (offDiagSplitN G d μ) (newtonDirSeq G l μ ε f x grad k)) := rfl

/-- Equivalence between $K$ rounds of the inner communication recurrence `newtonDirSeq` and
applying the $K$-th order truncated Hessian inverse `approxInvHessian`. -/
theorem newtonDirSeq_eq_approxInvHessian (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x grad : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    newtonDirSeq G l μ ε f x grad K =
      Matrix.toEuclideanLin (approxInvHessian G l μ ε f x K) grad := by
  induction K with
  | zero => rw [newtonDirSeq_zero, approxInvHessian_zero G l hμ hε hf x]
  | succ k ih =>
    rw [newtonDirSeq_succ, ih, approxInvHessian_succ G l hμ hε hf x k, map_add,
      LinearMap.add_apply, toEuclideanLin_mul_vec, toEuclideanLin_mul_vec]

/-- Reformulation of the primal update `dnadmmNextX` via $K$ rounds of `newtonDirSeq`. -/
theorem dnadmmNextX_eq_sub_newtonDirSeq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (src tgt : Fin m → Fin n) (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    dnadmmNextX G src tgt l μ ε f g K x y =
      x - newtonDirSeq G l μ ε f x
        (augLagGradX src tgt l μ f x (embedAnchor m (dnadmmThetaHat l μ g x y)) y) K := by
  rw [dnadmmNextX_def, newtonDirSeq_eq_approxInvHessian G l hμ hε hf]

/-- At order $K = 0$, the primal update `dnadmmNextX` applies the purely block-diagonal inverse
$D_t^{-1}$ with zero inner communication rounds. -/
theorem dnadmmNextX_zero_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (src tgt : Fin m → Fin n) (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    dnadmmNextX G src tgt l μ ε f g 0 x y =
      x - Matrix.toEuclideanLin (diagSplitD G l μ ε f x)⁻¹
        (augLagGradX src tgt l μ f x (embedAnchor m (dnadmmThetaHat l μ g x y)) y) := by
  rw [dnadmmNextX_eq_sub_newtonDirSeq G src tgt l hμ hε hf g 0 x y, newtonDirSeq_zero]

end TaylorNewtonRecurrence

/-! ### 3. Distributed Per-Agent Implementation and State Equivalence -/

section DistributedImplementation

/-- Distributed per-agent state across $n$ agents in dimension $d$, storing each agent's primal
decision vector $x^i \in \mathbb{R}^d$, edge-incidence dual vector $\phi^i \in \mathbb{R}^d$, and
the anchor dual multiplier $y^{m+1} \in \mathbb{R}^d$ held at the anchor agent. -/
@[ext]
structure DistState (n d : ℕ) where
  /-- Local primal decision vector $x^i \in \mathbb{R}^d$ held by agent $i$. -/
  x : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Local incidence-projected dual vector $\phi^i \in \mathbb{R}^d$ held by agent $i$. -/
  phi : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Anchor dual multiplier $y^{m+1} \in \mathbb{R}^d$ held by the anchor agent. -/
  yAnchor : EuclideanSpace ℝ (Fin d)

/-- Zero-initialized distributed per-agent state $(x_0^i, \phi_0^i, y_0^{m+1}) = (0, 0, 0)$. -/
noncomputable def DistState.zero (n d : ℕ) : DistState n d := ⟨0, 0, 0⟩

/-- Definitional formula for `DNADMM.DistState.zero`. -/
lemma DistState.zero_def (n d : ℕ) : DistState.zero n d = ⟨0, 0, 0⟩ := rfl

@[simp, grind =] lemma DistState.zero_x (n d : ℕ) : (DistState.zero n d).x = 0 := rfl
@[simp, grind =] lemma DistState.zero_phi (n d : ℕ) : (DistState.zero n d).phi = 0 := rfl
@[simp, grind =] lemma DistState.zero_yAnchor (n d : ℕ) : (DistState.zero n d).yAnchor = 0 := rfl

section SharedDistDefs

variable {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l : Fin n) (μ ε : ℝ)
  (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal)

/-- Local augmented Lagrangian primal gradient $h_t^i \in \mathbb{R}^d$ computed by agent $i$ from
neighbor primal states and local dual variables, including the proximal anchor correction when
$i = l$. -/
noncomputable def distGradH (s : DistState n d) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  ∇ (f i) (s.x i) + μ⁻¹ • ∑ j ∈ G.neighborFinset i, (s.x i - s.x j) + s.phi i +
    if i = l then μ⁻¹ • (s.x i - proxOp μ g (s.x i + μ • s.yAnchor)) + s.yAnchor else 0

/-- Definitional formula for `DNADMM.distGradH`. -/
lemma distGradH_def (s : DistState n d) (i : Fin n) :
    distGradH G l μ f g s i =
      ∇ (f i) (s.x i) + μ⁻¹ • ∑ j ∈ G.neighborFinset i, (s.x i - s.x j) + s.phi i +
        if i = l then μ⁻¹ • (s.x i - proxOp μ g (s.x i + μ • s.yAnchor)) + s.yAnchor else 0 :=
  rfl

/-- Repaired local communication recurrence $u_t^i(k)$ where each agent multiplies the full sum
$h_t^i + \mu^{-1} \sum_{j \in \mathcal{N}^i} (u_t^i(k) + u_t^j(k))$ by its local block inverse
$(D_t^{ii})^{-1}$. -/
noncomputable def distDirRepaired (xLoc hGrad : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin n → EuclideanSpace ℝ (Fin d)
  | 0, i => Matrix.toEuclideanLin (localDiagBlock G l μ ε f (ofAgentBlocks xLoc) i)⁻¹ (hGrad i)
  | k + 1, i =>
      Matrix.toEuclideanLin (localDiagBlock G l μ ε f (ofAgentBlocks xLoc) i)⁻¹
        (hGrad i + μ⁻¹ • ∑ j ∈ G.neighborFinset i,
          (distDirRepaired xLoc hGrad k i + distDirRepaired xLoc hGrad k j))

@[simp, grind =]
lemma distDirRepaired_zero (xLoc hGrad : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    distDirRepaired G l μ ε f xLoc hGrad 0 i =
      Matrix.toEuclideanLin (localDiagBlock G l μ ε f (ofAgentBlocks xLoc) i)⁻¹ (hGrad i) := rfl

@[simp, grind =]
lemma distDirRepaired_succ (xLoc hGrad : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin n) :
    distDirRepaired G l μ ε f xLoc hGrad (k + 1) i =
      Matrix.toEuclideanLin (localDiagBlock G l μ ε f (ofAgentBlocks xLoc) i)⁻¹
        (hGrad i + μ⁻¹ • ∑ j ∈ G.neighborFinset i,
          (distDirRepaired G l μ ε f xLoc hGrad k i +
            distDirRepaired G l μ ε f xLoc hGrad k j)) := rfl

/-- One outer iteration of the repaired distributed per-agent DN-ADMM($K$) update on `DistState`.
-/
noncomputable def distStep (K : ℕ) (s : DistState n d) : DistState n d :=
  let u := distDirRepaired G l μ ε f s.x (distGradH G l μ f g s) K
  let xNext : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ s.x i - u i
  let phiNext : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ s.phi i + μ⁻¹ • ∑ j ∈ G.neighborFinset i, (xNext i - xNext j)
  let zHatNext := proxOp μ g (xNext l + μ • s.yAnchor)
  ⟨xNext, phiNext, s.yAnchor + μ⁻¹ • (xNext l - zHatNext)⟩

/-- Definitional formula for `DNADMM.distStep`. -/
lemma distStep_def (K : ℕ) (s : DistState n d) :
    distStep G l μ ε f g K s =
      let u := distDirRepaired G l μ ε f s.x (distGradH G l μ f g s) K
      let xNext : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ s.x i - u i
      let phiNext : Fin n → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ s.phi i + μ⁻¹ • ∑ j ∈ G.neighborFinset i, (xNext i - xNext j)
      let zHatNext := proxOp μ g (xNext l + μ • s.yAnchor)
      ⟨xNext, phiNext, s.yAnchor + μ⁻¹ • (xNext l - zHatNext)⟩ := rfl

/-- Distributed per-agent iterate sequence generated by `distStep` from initial state `s₀`. -/
noncomputable def distIter (K : ℕ) (s₀ : DistState n d) : ℕ → DistState n d
  | 0 => s₀
  | t + 1 => distStep G l μ ε f g K (distIter K s₀ t)

@[simp, grind =]
lemma distIter_zero (K : ℕ) (s₀ : DistState n d) : distIter G l μ ε f g K s₀ 0 = s₀ := rfl

@[simp, grind =]
lemma distIter_succ (K : ℕ) (s₀ : DistState n d) (t : ℕ) :
    distIter G l μ ε f g K s₀ (t + 1) = distStep G l μ ε f g K (distIter G l μ ε f g K s₀ t) := rfl

/-- Literal pseudocode inner recurrence $(D_t^{ii})^{-1} h_t^i + \mu^{-1} \sum_{j \in
\mathcal{N}^i}(u_t^i(k) + u_t^j(k))$ omitting the local block inverse $(D_t^{ii})^{-1}$ before the
neighbor sum. -/
noncomputable def distDirLiteral (xLoc hGrad : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin n → EuclideanSpace ℝ (Fin d)
  | 0, i => Matrix.toEuclideanLin (localDiagBlock G l μ ε f (ofAgentBlocks xLoc) i)⁻¹ (hGrad i)
  | k + 1, i =>
      Matrix.toEuclideanLin (localDiagBlock G l μ ε f (ofAgentBlocks xLoc) i)⁻¹ (hGrad i) +
        μ⁻¹ • ∑ j ∈ G.neighborFinset i,
          (distDirLiteral xLoc hGrad k i + distDirLiteral xLoc hGrad k j)

@[simp, grind =]
lemma distDirLiteral_zero (xLoc hGrad : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    distDirLiteral G l μ ε f xLoc hGrad 0 i =
      Matrix.toEuclideanLin (localDiagBlock G l μ ε f (ofAgentBlocks xLoc) i)⁻¹ (hGrad i) := rfl

@[simp, grind =]
lemma distDirLiteral_succ (xLoc hGrad : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin n) :
    distDirLiteral G l μ ε f xLoc hGrad (k + 1) i =
      Matrix.toEuclideanLin (localDiagBlock G l μ ε f (ofAgentBlocks xLoc) i)⁻¹ (hGrad i) +
        μ⁻¹ • ∑ j ∈ G.neighborFinset i,
          (distDirLiteral G l μ ε f xLoc hGrad k i +
            distDirLiteral G l μ ε f xLoc hGrad k j) := rfl

/-- One outer iteration using the literal inner recurrence `distDirLiteral` (without
$(D_t^{ii})^{-1}$ on the neighbor sum). -/
noncomputable def distStepLiteral (K : ℕ) (s : DistState n d) : DistState n d :=
  let u := distDirLiteral G l μ ε f s.x (distGradH G l μ f g s) K
  let xNext : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ s.x i - u i
  let phiNext : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ s.phi i + μ⁻¹ • ∑ j ∈ G.neighborFinset i, (xNext i - xNext j)
  let zHatNext := proxOp μ g (xNext l + μ • s.yAnchor)
  ⟨xNext, phiNext, s.yAnchor + μ⁻¹ • (xNext l - zHatNext)⟩

/-- Definitional formula for `DNADMM.distStepLiteral`. -/
lemma distStepLiteral_def (K : ℕ) (s : DistState n d) :
    distStepLiteral G l μ ε f g K s =
      let u := distDirLiteral G l μ ε f s.x (distGradH G l μ f g s) K
      let xNext : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ s.x i - u i
      let phiNext : Fin n → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ s.phi i + μ⁻¹ • ∑ j ∈ G.neighborFinset i, (xNext i - xNext j)
      let zHatNext := proxOp μ g (xNext l + μ • s.yAnchor)
      ⟨xNext, phiNext, s.yAnchor + μ⁻¹ • (xNext l - zHatNext)⟩ := rfl

end SharedDistDefs

variable {n m d : ℕ}

/-- Stacking the local gradients `distGradH` across all agents reproduces the centralized augmented
Lagrangian gradient `augLagGradX` whenever $\phi = A y^{[m]}$ and $y_{\mathrm{anchor}} = y^{m+1}$.
-/
theorem ofAgentBlocks_distGradH_eq_augLagGradX {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (l : Fin n) (μ : ℝ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (g : EuclideanSpace ℝ (Fin d) → EReal) (s : DistState n d)
    {x : EuclideanSpace ℝ (Fin n × Fin d)} {y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hx : ofAgentBlocks s.x = x)
    (hphi : ofAgentBlocks s.phi = Matrix.toEuclideanLin (blockIncA src tgt d) (edgeConcat y))
    (hyAnc : s.yAnchor = anchorBlock y) :
    ofAgentBlocks (distGradH G l μ f g s) =
      augLagGradX src tgt l μ f x (embedAnchor m (dnadmmThetaHat l μ g x y)) y := by
  have hsx : ∀ j : Fin n, s.x j = agentBlock x j := fun j ↦ by rw [← hx, agentBlock_ofAgentBlocks]
  have hsphi : ∀ j : Fin n,
      s.phi j = agentBlock (Matrix.toEuclideanLin (blockIncA src tgt d) (edgeConcat y)) j :=
    fun j ↦ by rw [← hphi, agentBlock_ofAgentBlocks]
  have hBBx : Matrix.toEuclideanLin (constraintB src tgt l d)
      (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x) =
      Matrix.toEuclideanLin (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) x +
        Matrix.toEuclideanLin (blockAnchorE n d l) (agentBlock x l) := by
    rw [toEuclideanLin_constraintB_eq_add, edgeConcat_toEuclideanLin_constraintB_transpose,
      anchorBlock_toEuclideanLin_constraintB_transpose, ← toEuclideanLin_mul_vec,
      blockIncA_mul_transpose h d]
  apply ext_agentBlock; intro i
  rw [agentBlock_ofAgentBlocks, distGradH_def, augLagGradX_def, map_sub, hBBx,
    toEuclideanLin_constraintB_embedAnchor, toEuclideanLin_constraintB_eq_add, agentBlock_add,
    agentBlock_add, agentBlock_gradient_stackedSmoothCost hdiff, agentBlock_smul, agentBlock_sub,
    agentBlock_add, agentBlock_toEuclideanLin_lapMatrix_kronecker,
    agentBlock_toEuclideanLin_blockAnchorE, agentBlock_toEuclideanLin_blockAnchorE, agentBlock_add,
    agentBlock_toEuclideanLin_blockAnchorE, hsx i, hsphi i, hyAnc,
    Finset.sum_congr rfl fun j _ ↦ by rw [hsx j]]
  by_cases hil : i = l
  · subst hil; simp only [↓reduceIte, dnadmmThetaHat_def, smul_sub, smul_add]; abel
  · simp only [hil, ↓reduceIte, add_zero, sub_zero]

/-- Stacking `distDirRepaired` across all agents reproduces `newtonDirSeq` for every communication
round $k \in \mathbb{N}$. -/
theorem ofAgentBlocks_distDirRepaired_eq_newtonDirSeq (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (xLoc hGrad : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ofAgentBlocks (distDirRepaired G l μ ε f xLoc hGrad k) =
      newtonDirSeq G l μ ε f (ofAgentBlocks xLoc) (ofAgentBlocks hGrad) k := by
  induction k with
  | zero =>
    apply ext_agentBlock; intro i
    rw [agentBlock_ofAgentBlocks, distDirRepaired_zero, newtonDirSeq_zero,
      agentBlock_toEuclideanLin_inv_diagSplitD G l hμ hε hf, agentBlock_ofAgentBlocks]
  | succ k ih =>
    apply ext_agentBlock; intro i
    rw [agentBlock_ofAgentBlocks, distDirRepaired_succ, newtonDirSeq_succ, ← map_add,
      agentBlock_toEuclideanLin_inv_diagSplitD G l hμ hε hf, agentBlock_add,
      agentBlock_ofAgentBlocks, agentBlock_toEuclideanLin_offDiagSplitN, ← ih]
    simp only [agentBlock_ofAgentBlocks]

/-- **One-step distributed-to-compact state equivalence**: `distStep` preserves the exact
correspondence $x = \mathrm{ofAgentBlocks}(s.x)$, $\phi = A y^{[m]}$, and
$y_{\mathrm{anchor}} = y^{m+1}$ with `dnadmmStep`. -/
theorem distStep_matches_dnadmmStep {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ) (s : DistState n d)
    (p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (hx : ofAgentBlocks s.x = p.1)
    (hphi : ofAgentBlocks s.phi = Matrix.toEuclideanLin (blockIncA src tgt d) (edgeConcat p.2))
    (hyAnc : s.yAnchor = anchorBlock p.2) :
    ofAgentBlocks (distStep G l μ ε f g K s).x = (dnadmmStep G src tgt l μ ε f g K p).1 ∧
      ofAgentBlocks (distStep G l μ ε f g K s).phi =
        Matrix.toEuclideanLin (blockIncA src tgt d)
          (edgeConcat (dnadmmStep G src tgt l μ ε f g K p).2) ∧
      (distStep G l μ ε f g K s).yAnchor =
        anchorBlock (dnadmmStep G src tgt l μ ε f g K p).2 := by
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f i) := fun i ↦ (hf.2.2 i).1
  have hxNext : ofAgentBlocks (distStep G l μ ε f g K s).x =
      dnadmmNextX G src tgt l μ ε f g K p.1 p.2 := by
    change ofAgentBlocks (s.x - distDirRepaired G l μ ε f s.x (distGradH G l μ f g s) K) = _
    rw [ofAgentBlocks_sub, ofAgentBlocks_distDirRepaired_eq_newtonDirSeq G l hμ hε hf, hx,
      ofAgentBlocks_distGradH_eq_augLagGradX h l μ hdiff g s hx hphi hyAnc,
      ← dnadmmNextX_eq_sub_newtonDirSeq G src tgt l hμ hε hf g K p.1 p.2]
  have hsxNext : ∀ j : Fin n, (distStep G l μ ε f g K s).x j =
      agentBlock (dnadmmNextX G src tgt l μ ε f g K p.1 p.2) j := fun j ↦ by
    rw [← hxNext, agentBlock_ofAgentBlocks]
  refine ⟨hxNext, ?_, ?_⟩
  · rw [dnadmmStep_snd, edgeConcat_dnadmmNextY, map_add, map_smul, ← hphi,
      ← toEuclideanLin_mul_vec, blockIncA_mul_transpose h d]
    apply ext_agentBlock; intro i
    rw [agentBlock_ofAgentBlocks, agentBlock_add, agentBlock_ofAgentBlocks, agentBlock_smul,
      agentBlock_toEuclideanLin_lapMatrix_kronecker]
    change s.phi i + μ⁻¹ • ∑ j ∈ G.neighborFinset i,
        ((distStep G l μ ε f g K s).x i - (distStep G l μ ε f g K s).x j) = _
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [hsxNext i, hsxNext j]
  · rw [dnadmmStep_snd, anchorBlock_dnadmmNextY]
    change s.yAnchor + μ⁻¹ • ((distStep G l μ ε f g K s).x l -
      proxOp μ g ((distStep G l μ ε f g K s).x l + μ • s.yAnchor)) = _
    rw [hsxNext l, hyAnc, ← dnadmmNextZHat_def]

/-- **Multi-step distributed-to-compact trajectory equivalence**: if `s₀` and `p₀` satisfy the
state correspondence at $t = 0$, then `distIter` and `dnadmmIter` agree at every iteration
$t \in \mathbb{N}$. -/
theorem distIter_matches_dnadmmIter {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ) (s₀ : DistState n d)
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (hx₀ : ofAgentBlocks s₀.x = p₀.1)
    (hphi₀ : ofAgentBlocks s₀.phi = Matrix.toEuclideanLin (blockIncA src tgt d) (edgeConcat p₀.2))
    (hyAnc₀ : s₀.yAnchor = anchorBlock p₀.2) (t : ℕ) :
    ofAgentBlocks (distIter G l μ ε f g K s₀ t).x = (dnadmmIter G src tgt l μ ε f g K p₀ t).1 ∧
      ofAgentBlocks (distIter G l μ ε f g K s₀ t).phi =
        Matrix.toEuclideanLin (blockIncA src tgt d)
          (edgeConcat (dnadmmIter G src tgt l μ ε f g K p₀ t).2) ∧
      (distIter G l μ ε f g K s₀ t).yAnchor =
        anchorBlock (dnadmmIter G src tgt l μ ε f g K p₀ t).2 := by
  induction t with
  | zero => exact ⟨hx₀, hphi₀, hyAnc₀⟩
  | succ t ih =>
    rw [distIter_succ, dnadmmIter_succ]
    exact distStep_matches_dnadmmStep h l hμ hε hf g K _ _ ih.1 ih.2.1 ih.2.2

/-- **Stacked primal trajectory equality**: initializing `distIter` from the canonical distributed
projection of any centralized state $p_0 = (x_0, y_0)$ produces stacked primal iterates identical to
`dnadmmIter` at every step $t \in \mathbb{N}$. -/
theorem distIter_eq_dnadmmIter {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ)
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (t : ℕ) :
    ofAgentBlocks (distIter G l μ ε f g K
      ⟨agentBlock p₀.1,
        agentBlock (Matrix.toEuclideanLin (blockIncA src tgt d) (edgeConcat p₀.2)),
        anchorBlock p₀.2⟩ t).x =
      (dnadmmIter G src tgt l μ ε f g K p₀ t).1 :=
  (distIter_matches_dnadmmIter h l hμ hε hf g K _ p₀
    (ofAgentBlocks_agentBlock p₀.1) (ofAgentBlocks_agentBlock _) rfl t).1

/-- **Zero-initialized distributed-to-compact equivalence**: starting from `DistState.zero n d`,
`distIter` matches `dnadmmZeroIter` on all state components for all $t \in \mathbb{N}$. -/
theorem distIter_zero_matches_dnadmmZeroIter {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ) (t : ℕ) :
    ofAgentBlocks (distIter G l μ ε f g K (DistState.zero n d) t).x =
        (dnadmmZeroIter G src tgt l μ ε f g K t).1 ∧
      ofAgentBlocks (distIter G l μ ε f g K (DistState.zero n d) t).phi =
        Matrix.toEuclideanLin (blockIncA src tgt d)
          (edgeConcat (dnadmmZeroIter G src tgt l μ ε f g K t).2) ∧
      (distIter G l μ ε f g K (DistState.zero n d) t).yAnchor =
        anchorBlock (dnadmmZeroIter G src tgt l μ ε f g K t).2 := by
  rw [dnadmmZeroIter_def]
  exact distIter_matches_dnadmmIter h l hμ hε hf g K (DistState.zero n d) (0, 0)
    ofAgentBlocks_zero (by simp) anchorBlock_zero.symm t

private lemma localDiagBlock_lassoLocalCost_one_inv (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) (ε : ℝ) (b : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) {c : ℝ} (hc : c ≠ 0)
    (hc_eq : 1 + ((if i = l then (1 : ℝ)⁻¹ else 0) + 2 * (1 : ℝ)⁻¹ * (G.degree i : ℝ) + ε) = c) :
    (localDiagBlock G l 1 ε (fun j ↦ lassoLocalCost 1 (b j)) x i)⁻¹ =
      c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [localDiagBlock_def, hessianMatrix_lassoLocalCost, Matrix.transpose_one, Matrix.mul_one]
  conv_lhs => enter [1, 1]; rw [← one_smul ℝ (1 : Matrix (Fin d) (Fin d) ℝ)]
  rw [← add_smul, hc_eq]
  exact Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul])

/-- **Discrepancy witness on $P_3$**: for $n = 3$ agents in dimension $d = 2$ on the path graph
$P_3$ with anchor $l = 0$, truncation order $K = 1$, hyperparameters $\mu = 1$ and $\varepsilon =
60$, strongly convex quadratic local LASSO costs $f^i(x) = \frac{1}{2}\|x - b_i\|^2$ ($m_f = M_f =
1$), and $\ell_1$ regularizer $g = \|\cdot\|_1$, all standing assumptions hold while the literal
one-step update `distStepLiteral` differs from the compact DN-ADMM($1$) primal update at agent $1$.
-/
theorem counterexample_algorithm1_literal_step10 :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let src := canonicalSrc G; let tgt := canonicalTgt G
    let b : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then WithLp.toLp 2 ![1, 0] else 0
    let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i ↦ lassoLocalCost (1 : Matrix (Fin 2) (Fin 2) ℝ) (b i)
    let g : EuclideanSpace ℝ (Fin 2) → EReal := l1NormEReal 2
    G.IsGraphOrientation src tgt ∧ G.Connected ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 60 ∧
      IsTwiceDiffBoundedHessian 1 1 f ∧ IsClosedProperConvex g ∧
      ofAgentBlocks (distStepLiteral G 0 1 60 f g 1 (DistState.zero 3 2)).x ≠
        (dnadmmStep G src tgt 0 1 60 f g 1 (0, 0)).1 := by
  dsimp only
  set G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  set src := canonicalSrc G; set tgt := canonicalTgt G
  set b : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then WithLp.toLp 2 ![1, 0] else 0
  set f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i ↦ lassoLocalCost (1 : Matrix (Fin 2) (Fin 2) ℝ) (b i)
  set g : EuclideanSpace ℝ (Fin 2) → EReal := l1NormEReal 2
  set s₀ : DistState 3 2 := DistState.zero 3 2
  have horient : G.IsGraphOrientation src tgt := isGraphOrientation_canonical G
  have hconn : G.Connected := SimpleGraph.connected_pathGraph.mpr (by decide)
  have hε : (0 : ℝ) ≤ 60 := by norm_num
  have hf : IsTwiceDiffBoundedHessian 1 1 f :=
    isTwiceDiffBoundedHessian_lassoLocalCost (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) b
      zero_lt_one zero_lt_one fun _ ↦ by simp
  have hg : IsClosedProperConvex g := isClosedProperConvex_l1NormEReal 2
  refine ⟨horient, hconn, zero_lt_one, hε, hf, hg, fun hEq ↦ ?_⟩
  have hprox0 : proxOp 1 g 0 = 0 := by
    ext k; simp [g, proxOp_l1NormEReal_eq_sign_mul_max zero_lt_one]
  have hhGrad : ∀ i : Fin 3, distGradH G 0 1 f g s₀ i = -b i := fun i ↦ by
    rw [distGradH_def]
    simp only [s₀, DistState.zero_x, DistState.zero_phi, DistState.zero_yAnchor, Pi.zero_apply,
      sub_self, Finset.sum_const_zero, smul_zero, add_zero, hprox0, ite_self, f,
      gradient_lassoLocalCost, Matrix.transpose_one, map_zero, zero_sub, map_neg,
      toEuclideanLin_one_vec]
  have hdeg0 : G.degree 0 = 1 := by decide
  have hdeg1 : G.degree 1 = 2 := by decide
  have hnbhd1 : G.neighborFinset 1 = ({0, 2} : Finset (Fin 3)) := by decide
  have hD0_inv := localDiagBlock_lassoLocalCost_one_inv G 0 60 b (ofAgentBlocks s₀.x) 0
    (c := 64) (by norm_num) (by rw [hdeg0]; norm_num)
  have hD1_inv := localDiagBlock_lassoLocalCost_one_inv G 0 60 b (ofAgentBlocks s₀.x) 1
    (c := 65) (by norm_num) (by rw [hdeg1, ite_eq_right (by decide : (1 : Fin 3) ≠ 0)]; norm_num)
  have hb1 : b 1 = 0 := by simp [b]
  have hb2 : b 2 = 0 := by simp [b]
  have hu0_0 : distDirRepaired G 0 1 60 f s₀.x (distGradH G 0 1 f g s₀) 0 0 0 = -(64 : ℝ)⁻¹ := by
    rw [distDirRepaired_zero, hhGrad 0, hD0_inv, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_vec]; simp [b]
  have hu0_1 : distDirRepaired G 0 1 60 f s₀.x (distGradH G 0 1 f g s₀) 0 1 = 0 := by
    rw [distDirRepaired_zero, hhGrad 1, hb1, neg_zero, map_zero]
  have hu0_2 : distDirRepaired G 0 1 60 f s₀.x (distGradH G 0 1 f g s₀) 0 2 = 0 := by
    rw [distDirRepaired_zero, hhGrad 2, hb2, neg_zero, map_zero]
  have hsum_nbhd :
      (∑ j ∈ G.neighborFinset 1,
        (distDirRepaired G 0 1 60 f s₀.x (distGradH G 0 1 f g s₀) 0 1 +
          distDirRepaired G 0 1 60 f s₀.x (distGradH G 0 1 f g s₀) 0 j)) =
      distDirRepaired G 0 1 60 f s₀.x (distGradH G 0 1 f g s₀) 0 0 := by
    rw [hnbhd1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hu0_1, hu0_2, zero_add, add_zero,
      add_zero]
  have hsum_nbhd_lit :
      (∑ j ∈ G.neighborFinset 1,
        (distDirLiteral G 0 1 60 f s₀.x (distGradH G 0 1 f g s₀) 0 1 +
          distDirLiteral G 0 1 60 f s₀.x (distGradH G 0 1 f g s₀) 0 j)) =
      distDirRepaired G 0 1 60 f s₀.x (distGradH G 0 1 f g s₀) 0 0 := hsum_nbhd
  have hrep_val : ofAgentBlocks (distStep G 0 1 60 f g 1 s₀).x (1, 0) = (4160 : ℝ)⁻¹ := by
    change (s₀.x 1 - distDirRepaired G 0 1 60 f s₀.x (distGradH G 0 1 f g s₀) 1 1) 0 = _
    rw [PiLp.sub_apply, show s₀.x 1 0 = 0 from rfl, distDirRepaired_succ, hhGrad 1, hb1, neg_zero,
      zero_add, inv_one, one_smul, hsum_nbhd, hD1_inv, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_vec, PiLp.smul_apply, smul_eq_mul, hu0_0]; norm_num
  have hlit_val : ofAgentBlocks (distStepLiteral G 0 1 60 f g 1 s₀).x (1, 0) = (64 : ℝ)⁻¹ := by
    change (s₀.x 1 - distDirLiteral G 0 1 60 f s₀.x (distGradH G 0 1 f g s₀) 1 1) 0 = _
    rw [PiLp.sub_apply, show s₀.x 1 0 = 0 from rfl, distDirLiteral_succ, hhGrad 1, hb1, neg_zero,
      map_zero, zero_add, inv_one, one_smul, hsum_nbhd_lit, hu0_0]; norm_num
  have hmatch := (distStep_matches_dnadmmStep horient 0 zero_lt_one hε hf g 1 s₀ (0, 0)
    ofAgentBlocks_zero (by simp [s₀]) anchorBlock_zero.symm).1
  have h10 := congrArg (fun v ↦ v (1, 0)) (hEq.trans hmatch.symm)
  rw [hlit_val, hrep_val] at h10; norm_num at h10

end DistributedImplementation

/-! ### 4. Dual Range Invariance and Anchor Subdifferential Inclusion -/

section DualRangeAndSubdifferential

variable {n m d : ℕ}

/-- One-step dual range preservation: if $y \in \mathrm{range}(B^\top)$, then the updated dual
multiplier `dnadmmNextY` also lies in $\mathrm{range}(B^\top)$. -/
theorem dnadmmNextY_mem_range (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (src tgt : Fin m → Fin n) (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    {y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hy : y ∈ LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ)) :
    dnadmmNextY G src tgt l μ ε f g K x y ∈
      LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ) := by
  rw [dnadmmNextY_def]
  exact Submodule.add_mem _ hy (Submodule.smul_mem _ μ⁻¹
    (Submodule.sub_mem _ (LinearMap.mem_range_self _ _)
      (embedAnchor_mem_range_constraintB_transpose src tgt l d _)))

/-- Multi-step dual range preservation along `dnadmmIter` whenever $y_0 \in
\mathrm{range}(B^\top)$. -/
theorem dnadmmIter_dual_mem_range (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (src tgt : Fin m → Fin n) (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ)
    {p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hp₀ : p₀.2 ∈ LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ)) (t : ℕ) :
    (dnadmmIter G src tgt l μ ε f g K p₀ t).2 ∈
      LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ) := by
  induction t with
  | zero => exact hp₀
  | succ t ih =>
    rw [dnadmmIter_succ, dnadmmStep_snd]
    exact dnadmmNextY_mem_range G src tgt l μ ε f g K _ ih

/-- With zero initialization, every dual iterate of `dnadmmZeroIter` lies in
$\mathrm{range}(B^\top)$ for all $t \in \mathbb{N}$. -/
theorem dnadmmZeroIter_dual_mem_range (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (src tgt : Fin m → Fin n) (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ) (t : ℕ) :
    (dnadmmZeroIter G src tgt l μ ε f g K t).2 ∈
      LinearMap.range (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ) := by
  rw [dnadmmZeroIter_def]
  exact dnadmmIter_dual_mem_range G src tgt l μ ε f g K (Submodule.zero_mem _) t

/-- Primal-dual feasibility residual relation: for $0 < \mu$ and any KKT solution
$(x_\star, \hat{z}_\star, y_\star)$,
$B^\top(x_{t+1} - x_\star) = \mu(y_{t+1} - y_t) + (z_{t+1} - z_\star)$. -/
theorem toEuclideanLin_constraintB_transpose_dnadmmNextX_sub (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (src tgt : Fin m → Fin n) (l : Fin n) {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    {xStar : EuclideanSpace ℝ (Fin n × Fin d)} {zHatStar : EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar) :
    Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ
        (dnadmmNextX G src tgt l μ ε f g K x y - xStar) =
      μ • (dnadmmNextY G src tgt l μ ε f g K x y - y) +
        (embedAnchor m (dnadmmNextZHat G src tgt l μ ε f g K x y) - embedAnchor m zHatStar) := by
  have hfeas : Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ xStar = embedAnchor m zHatStar :=
    sub_eq_zero.mp (isKKTSolution_iff.mp hkkt).2.2
  have hy_sub : dnadmmNextY G src tgt l μ ε f g K x y - y =
      μ⁻¹ • (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ
          (dnadmmNextX G src tgt l μ ε f g K x y) -
        embedAnchor m (dnadmmNextZHat G src tgt l μ ε f g K x y)) := by
    rw [dnadmmNextY_def, add_sub_cancel_left]
  rw [map_sub, hfeas, hy_sub, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]; abel

/-- Edge-dual increment identity relative to any KKT primal point $x_\star$:
$y_{t+1}^{[m]} - y_t^{[m]} = \mu^{-1} A^\top (x_{t+1} - x_\star)$. -/
theorem edgeConcat_dnadmmNextY_sub (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (src tgt : Fin m → Fin n) (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    {xStar : EuclideanSpace ℝ (Fin n × Fin d)} {zHatStar : EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar) :
    edgeConcat (dnadmmNextY G src tgt l μ ε f g K x y) - edgeConcat y =
      μ⁻¹ • Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ
        (dnadmmNextX G src tgt l μ ε f g K x y - xStar) := by
  have hfeas := congrArg edgeConcat (sub_eq_zero.mp (isKKTSolution_iff.mp hkkt).2.2)
  rw [edgeConcat_toEuclideanLin_constraintB_transpose, edgeConcat_embedAnchor] at hfeas
  rw [edgeConcat_dnadmmNextY, add_sub_cancel_left, map_sub, hfeas, sub_zero]

/-- **Anchor dual subdifferential inclusion**: for $0 < \mu$ and closed, proper, convex $g$, the
updated anchor dual block satisfies $y_{t+1}^{m+1} \in \partial g(\hat{z}_{t+1})$. -/
theorem anchorBlock_dnadmmNextY_mem_subdifferential (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (src tgt : Fin m → Fin n) (l : Fin n) {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) (K : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    anchorBlock (dnadmmNextY G src tgt l μ ε f g K x y) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g
        (dnadmmNextZHat G src tgt l μ ε f g K x y) := by
  set xNext := dnadmmNextX G src tgt l μ ε f g K x y
  set v := agentBlock xNext l + μ • anchorBlock y
  have hsub := inv_mu_smul_sub_mem_subdifferential_proxOp hg hμ v
  have hvec : anchorBlock (dnadmmNextY G src tgt l μ ε f g K x y) = μ⁻¹ • (v - proxOp μ g v) := by
    rw [anchorBlock_dnadmmNextY, dnadmmNextZHat_def]; dsimp only [v, xNext]
    rw [show (agentBlock xNext l + μ • anchorBlock y) - proxOp μ g v =
      μ • anchorBlock y + (agentBlock xNext l - proxOp μ g v) by abel,
      smul_add, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  rwa [hvec, dnadmmNextZHat_def]

/-- Iterate-indexed anchor dual subdifferential inclusion along `dnadmmIter`:
$y_{t+1}^{m+1} \in \partial g(\hat{z}_{t+1})$ for all $t \in \mathbb{N}$. -/
theorem anchorBlock_dnadmmIter_succ_mem_subdifferential (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (src tgt : Fin m → Fin n) (l : Fin n) {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) (K : ℕ)
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (t : ℕ) :
    anchorBlock (dnadmmIter G src tgt l μ ε f g K p₀ (t + 1)).2 ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g
        (dnadmmIterZHat G src tgt l μ ε f g K p₀ t) := by
  rw [dnadmmIter_succ, dnadmmStep_snd, dnadmmIterZHat_def]
  exact anchorBlock_dnadmmNextY_mem_subdifferential G src tgt l hμ ε f hg K _ _

/-- Monotonicity consequence for the nonsmooth anchor primal-dual pair against any KKT solution:
$0 \le \langle \hat{z}_{t+1} - \hat{z}_\star, y_{t+1}^{m+1} - y_\star^{m+1} \rangle$. -/
theorem inner_dnadmmNextZHat_sub_anchorBlock_dnadmmNextY_nonneg (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (src tgt : Fin m → Fin n) (l : Fin n) {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) (K : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    {xStar : EuclideanSpace ℝ (Fin n × Fin d)} {zHatStar : EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar) :
    0 ≤ ⟪dnadmmNextZHat G src tgt l μ ε f g K x y - zHatStar,
      anchorBlock (dnadmmNextY G src tgt l μ ε f g K x y) - anchorBlock yStar⟫_ℝ :=
  inner_sub_nonneg_of_mem_subdifferential
    (anchorBlock_dnadmmNextY_mem_subdifferential G src tgt l hμ ε f hg K x y)
    (isKKTSolution_iff.mp hkkt).2.1

end DualRangeAndSubdifferential

/-! ### 5. Second-Order Optimality Residual and Error Norm Bound -/

section OptimalityResidualAndErrorBound

section ErrorDefs

variable {n m d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (src tgt : Fin m → Fin n)
  (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
  (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ)

/-- Second-order Newton-truncation and predictor-corrector error vector
$e_t = (\nabla F(x_t) + \nabla^2 F(x_t)(x_{t+1} - x_t) - \nabla F(x_{t+1})) +
(\widehat{H}_t(K) - H_t)(x_{t+1} - x_t) + \mu^{-1} B(z_{t+1} - \theta_{t+1})$. -/
noncomputable def dnadmmError (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) : EuclideanSpace ℝ (Fin n × Fin d) :=
  let xNext := dnadmmNextX G src tgt l μ ε f g K x y
  let zHatNext := dnadmmNextZHat G src tgt l μ ε f g K x y
  let thetaHat := dnadmmThetaHat l μ g x y
  (∇ (stackedSmoothCost f) x +
      Matrix.toEuclideanLin (hessianMatrix (stackedSmoothCost f) x) (xNext - x) -
      ∇ (stackedSmoothCost f) xNext) +
    Matrix.toEuclideanLin (approxHessian G l μ ε f x K - hessianH src tgt l μ ε f x) (xNext - x) +
    μ⁻¹ • Matrix.toEuclideanLin (constraintB src tgt l d)
      (embedAnchor m zHatNext - embedAnchor m thetaHat)

/-- Definitional formula for `DNADMM.dnadmmError`. -/
lemma dnadmmError_def (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    dnadmmError G src tgt l μ ε f g K x y =
      let xNext := dnadmmNextX G src tgt l μ ε f g K x y
      let zHatNext := dnadmmNextZHat G src tgt l μ ε f g K x y
      let thetaHat := dnadmmThetaHat l μ g x y
      (∇ (stackedSmoothCost f) x +
          Matrix.toEuclideanLin (hessianMatrix (stackedSmoothCost f) x) (xNext - x) -
          ∇ (stackedSmoothCost f) xNext) +
        Matrix.toEuclideanLin (approxHessian G l μ ε f x K - hessianH src tgt l μ ε f x)
          (xNext - x) +
        μ⁻¹ • Matrix.toEuclideanLin (constraintB src tgt l d)
          (embedAnchor m zHatNext - embedAnchor m thetaHat) := rfl

/-- Iterate-indexed error sequence $e_t$ along a DN-ADMM($K$) trajectory `dnadmmIter`. -/
noncomputable def dnadmmIterError
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  dnadmmError G src tgt l μ ε f g K
    (dnadmmIter G src tgt l μ ε f g K p₀ t).1 (dnadmmIter G src tgt l μ ε f g K p₀ t).2

/-- Definitional formula for `DNADMM.dnadmmIterError`. -/
lemma dnadmmIterError_def
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (t : ℕ) :
    dnadmmIterError G src tgt l μ ε f g K p₀ t =
      dnadmmError G src tgt l μ ε f g K
        (dnadmmIter G src tgt l μ ε f g K p₀ t).1 (dnadmmIter G src tgt l μ ε f g K p₀ t).2 := rfl

end ErrorDefs

variable {n m d : ℕ}

/-- **Exact primal-dual optimality residual identity**: for $0 < \mu$, $0 \le \varepsilon$,
bounded Hessians `IsTwiceDiffBoundedHessian m_f M_f f`, and any KKT triple
$(x_\star, \hat{z}_\star, y_\star)$,
$(\nabla F(x_{t+1}) - \nabla F(x_\star)) + B(y_{t+1} - y_\star) + e_t + \varepsilon(x_{t+1} - x_t)
= 0$. -/
theorem grad_sub_add_dual_add_dnadmmError_eq_zero (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (src tgt : Fin m → Fin n) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    {xStar : EuclideanSpace ℝ (Fin n × Fin d)} {zHatStar : EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar) :
    (∇ (stackedSmoothCost f) (dnadmmNextX G src tgt l μ ε f g K x y) -
        ∇ (stackedSmoothCost f) xStar) +
      Matrix.toEuclideanLin (constraintB src tgt l d)
        (dnadmmNextY G src tgt l μ ε f g K x y - yStar) +
      dnadmmError G src tgt l μ ε f g K x y +
      ε • (dnadmmNextX G src tgt l μ ε f g K x y - x) = 0 := by
  set xNext := dnadmmNextX G src tgt l μ ε f g K x y
  set zHatNext := dnadmmNextZHat G src tgt l μ ε f g K x y
  set yNext := dnadmmNextY G src tgt l μ ε f g K x y
  set thetaHat := dnadmmThetaHat l μ g x y
  set HhatInv := approxInvHessian G l μ ε f x K
  set Hhat := approxHessian G l μ ε f x K
  set H := hessianH src tgt l μ ε f x
  set gradLag := augLagGradX src tgt l μ f x (embedAnchor m thetaHat) y
  have hdet : IsUnit HhatInv.det :=
    (Matrix.isUnit_iff_isUnit_det HhatInv).mp (isUnit_approxInvHessian G l hμ hε hf x K)
  have hstep : gradLag + Matrix.toEuclideanLin Hhat (xNext - x) = 0 := by
    have hsub : xNext - x = -Matrix.toEuclideanLin HhatInv gradLag := by
      dsimp only [xNext]; rw [dnadmmNextX_def]; abel
    rw [hsub, map_neg, show Hhat = HhatInv⁻¹ from approxHessian_def G l μ ε f x K,
      ← toEuclideanLin_mul_vec, Matrix.nonsing_inv_mul HhatInv hdet, toEuclideanLin_one_vec,
      add_neg_cancel]
  have hH_expand : Matrix.toEuclideanLin Hhat (xNext - x) =
      Matrix.toEuclideanLin (Hhat - H) (xNext - x) +
        Matrix.toEuclideanLin (hessianMatrix (stackedSmoothCost f) x) (xNext - x) +
        μ⁻¹ • (Matrix.toEuclideanLin (constraintB src tgt l d)
            (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ xNext) -
          Matrix.toEuclideanLin (constraintB src tgt l d)
            (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x)) +
        ε • (xNext - x) := by
    have hRHS : Matrix.toEuclideanLin H (xNext - x) =
        Matrix.toEuclideanLin (hessianMatrix (stackedSmoothCost f) x) (xNext - x) +
          μ⁻¹ • (Matrix.toEuclideanLin (constraintB src tgt l d)
              (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ xNext) -
            Matrix.toEuclideanLin (constraintB src tgt l d)
              (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x)) +
          ε • (xNext - x) := by
      dsimp only [H]
      rw [hessianH_def, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul,
        map_smul, LinearMap.smul_apply, LinearMap.smul_apply, toEuclideanLin_one_vec,
        toEuclideanLin_mul_vec, map_sub (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ),
        map_sub (Matrix.toEuclideanLin (constraintB src tgt l d))]
    conv_lhs => rw [show Hhat = (Hhat - H) + H by abel]
    rw [map_add, LinearMap.add_apply, hRHS]; abel
  have hByNext : Matrix.toEuclideanLin (constraintB src tgt l d) yNext =
      Matrix.toEuclideanLin (constraintB src tgt l d) y +
        μ⁻¹ • (Matrix.toEuclideanLin (constraintB src tgt l d)
            (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ xNext) -
          Matrix.toEuclideanLin (constraintB src tgt l d) (embedAnchor m zHatNext)) := by
    dsimp only [yNext]; rw [dnadmmNextY_def, map_add, map_smul, map_sub]
  have herr : dnadmmError G src tgt l μ ε f g K x y =
      (∇ (stackedSmoothCost f) x +
          Matrix.toEuclideanLin (hessianMatrix (stackedSmoothCost f) x) (xNext - x) -
          ∇ (stackedSmoothCost f) xNext) +
        Matrix.toEuclideanLin (Hhat - H) (xNext - x) +
        μ⁻¹ • (Matrix.toEuclideanLin (constraintB src tgt l d) (embedAnchor m zHatNext) -
          Matrix.toEuclideanLin (constraintB src tgt l d) (embedAnchor m thetaHat)) := by
    rw [dnadmmError_def]
    change (∇ (stackedSmoothCost f) x +
          Matrix.toEuclideanLin (hessianMatrix (stackedSmoothCost f) x) (xNext - x) -
          ∇ (stackedSmoothCost f) xNext) + Matrix.toEuclideanLin (Hhat - H) (xNext - x) +
        μ⁻¹ • Matrix.toEuclideanLin (constraintB src tgt l d)
          (embedAnchor m zHatNext - embedAnchor m thetaHat) = _
    rw [map_sub (Matrix.toEuclideanLin (constraintB src tgt l d))]
  have hgl : gradLag =
      ∇ (stackedSmoothCost f) x +
        μ⁻¹ • (Matrix.toEuclideanLin (constraintB src tgt l d)
            (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x) -
          Matrix.toEuclideanLin (constraintB src tgt l d) (embedAnchor m thetaHat)) +
        Matrix.toEuclideanLin (constraintB src tgt l d) y := by
    dsimp only [gradLag]; rw [augLagGradX_def, map_sub]
  have hlhs_eq :
      (∇ (stackedSmoothCost f) xNext - ∇ (stackedSmoothCost f) xStar) +
        Matrix.toEuclideanLin (constraintB src tgt l d) (yNext - yStar) +
        dnadmmError G src tgt l μ ε f g K x y + ε • (xNext - x) =
      (gradLag + Matrix.toEuclideanLin Hhat (xNext - x)) -
        (∇ (stackedSmoothCost f) xStar +
          Matrix.toEuclideanLin (constraintB src tgt l d) yStar) := by
    rw [herr, hgl, hH_expand,
      map_sub (Matrix.toEuclideanLin (constraintB src tgt l d)) yNext yStar, hByNext]
    module
  rw [hlhs_eq, hstep, (isKKTSolution_iff.mp hkkt).1, sub_zero]

/-- Specialization of `grad_sub_add_dual_add_dnadmmError_eq_zero` to the canonical global optima
`optimalPrimalX` and `optimalDualY` on a connected oriented graph. -/
theorem grad_sub_add_optimalDualY_add_dnadmmError_eq_zero {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (hconn : G.Connected) (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    {g : EuclideanSpace ℝ (Fin d) → EReal} (hg : IsClosedProperConvex g) (K : ℕ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    (∇ (stackedSmoothCost f) (dnadmmNextX G src tgt l μ ε f g K x y) -
        ∇ (stackedSmoothCost f) (optimalPrimalX n f g)) +
      Matrix.toEuclideanLin (constraintB src tgt l d)
        (dnadmmNextY G src tgt l μ ε f g K x y - optimalDualY src tgt l f g) +
      dnadmmError G src tgt l μ ε f g K x y +
      ε • (dnadmmNextX G src tgt l μ ε f g K x y - x) = 0 :=
  grad_sub_add_dual_add_dnadmmError_eq_zero G src tgt l hμ hε hf g K x y
    (isKKTSolution_optimal h hconn l hf hg)

/-- Rearranged dual-residual form
$B(y_{t+1} - y_\star) = -(\nabla F(x_{t+1}) - \nabla F(x_\star) + \varepsilon(x_{t+1} - x_t) +
e_t)$. -/
theorem toEuclideanLin_constraintB_dnadmmNextY_sub_eq (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (src tgt : Fin m → Fin n) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    {xStar : EuclideanSpace ℝ (Fin n × Fin d)} {zHatStar : EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar) :
    Matrix.toEuclideanLin (constraintB src tgt l d)
        (dnadmmNextY G src tgt l μ ε f g K x y - yStar) =
      -((∇ (stackedSmoothCost f) (dnadmmNextX G src tgt l μ ε f g K x y) -
          ∇ (stackedSmoothCost f) xStar) +
        ε • (dnadmmNextX G src tgt l μ ε f g K x y - x) +
        dnadmmError G src tgt l μ ε f g K x y) := by
  have h0 := grad_sub_add_dual_add_dnadmmError_eq_zero G src tgt l hμ hε hf g K x y hkkt
  refine eq_neg_of_add_eq_zero_left ?_
  calc
    Matrix.toEuclideanLin (constraintB src tgt l d)
          (dnadmmNextY G src tgt l μ ε f g K x y - yStar) +
        ((∇ (stackedSmoothCost f) (dnadmmNextX G src tgt l μ ε f g K x y) -
            ∇ (stackedSmoothCost f) xStar) +
          ε • (dnadmmNextX G src tgt l μ ε f g K x y - x) +
          dnadmmError G src tgt l μ ε f g K x y)
        = (∇ (stackedSmoothCost f) (dnadmmNextX G src tgt l μ ε f g K x y) -
            ∇ (stackedSmoothCost f) xStar) +
          Matrix.toEuclideanLin (constraintB src tgt l d)
            (dnadmmNextY G src tgt l μ ε f g K x y - yStar) +
          dnadmmError G src tgt l μ ε f g K x y +
          ε • (dnadmmNextX G src tgt l μ ε f g K x y - x) := by abel
    _ = 0 := h0

/-- Iterate-indexed optimality residual identity along `dnadmmIter`. -/
theorem dnadmmIter_grad_sub_add_dual_add_error_eq_zero (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (src tgt : Fin m → Fin n) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (K : ℕ)
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    {xStar : EuclideanSpace ℝ (Fin n × Fin d)} {zHatStar : EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin (m + 1) × Fin d)}
    (hkkt : IsKKTSolution src tgt l f g xStar zHatStar yStar) (t : ℕ) :
    (∇ (stackedSmoothCost f) (dnadmmIter G src tgt l μ ε f g K p₀ (t + 1)).1 -
        ∇ (stackedSmoothCost f) xStar) +
      Matrix.toEuclideanLin (constraintB src tgt l d)
        ((dnadmmIter G src tgt l μ ε f g K p₀ (t + 1)).2 - yStar) +
      dnadmmIterError G src tgt l μ ε f g K p₀ t +
      ε • ((dnadmmIter G src tgt l μ ε f g K p₀ (t + 1)).1 -
        (dnadmmIter G src tgt l μ ε f g K p₀ t).1) = 0 := by
  rw [dnadmmIter_succ, dnadmmStep_fst, dnadmmStep_snd, dnadmmIterError_def]
  exact grad_sub_add_dual_add_dnadmmError_eq_zero G src tgt l hμ hε hf g K _ _ hkkt

/-- Error modulus $\gamma = 2 M_f + \frac{1}{\mu} + \left(M_f + \varepsilon +
\frac{1 + 2(n - 1)}{\mu}\right) \rho^{K+1}$ governing the norm of `dnadmmError`. -/
noncomputable def dnadmmGamma (n : ℕ) (μ ε m_f M_f : ℝ) (K : ℕ) : ℝ :=
  2 * M_f + 1 / μ +
    (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) * splittingContractionBound n μ m_f ε ^ (K + 1)

/-- Definitional formula for `DNADMM.dnadmmGamma`. -/
lemma dnadmmGamma_def (n : ℕ) (μ ε m_f M_f : ℝ) (K : ℕ) :
    dnadmmGamma n μ ε m_f M_f K =
      2 * M_f + 1 / μ +
        (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) *
          splittingContractionBound n μ m_f ε ^ (K + 1) := rfl

/-- Strict positivity of `dnadmmGamma` for $1 \le n$, $0 < \mu$, $0 \le \varepsilon$, $0 < m_f$,
and $m_f \le M_f$. -/
theorem dnadmmGamma_pos {n : ℕ} (hn : 1 ≤ n) {μ ε m_f M_f : ℝ}
    (hμ : 0 < μ) (hε : 0 ≤ ε) (hm : 0 < m_f) (hmM : m_f ≤ M_f) (K : ℕ) :
    0 < dnadmmGamma n μ ε m_f M_f K := by
  have hM : 0 < M_f := hm.trans_le hmM
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
  have hρ : 0 ≤ splittingContractionBound n μ m_f ε :=
    splittingContractionBound_nonneg hn hμ hm hε
  have hcoeff : 0 ≤ M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ := by positivity
  rw [dnadmmGamma_def]
  have htail : 0 ≤ (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) *
      splittingContractionBound n μ m_f ε ^ (K + 1) :=
    mul_nonneg hcoeff (pow_nonneg hρ (K + 1))
  have hlead : 0 < 2 * M_f + 1 / μ := by positivity
  linarith

/-- Increasing the inner truncation order $K$ monotonically decreases `dnadmmGamma`. -/
theorem dnadmmGamma_antitone {n : ℕ} (hn : 1 ≤ n) {μ ε m_f M_f : ℝ}
    (hμ : 0 < μ) (hε : 0 ≤ ε) (hm : 0 < m_f) (hmM : m_f ≤ M_f) :
    Antitone (dnadmmGamma n μ ε m_f M_f) := by
  intro K₁ K₂ hK
  have hM : 0 < M_f := hm.trans_le hmM
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
  have hρ_nn : 0 ≤ splittingContractionBound n μ m_f ε :=
    splittingContractionBound_nonneg hn hμ hm hε
  have hρ_le : splittingContractionBound n μ m_f ε ≤ 1 :=
    (splittingContractionBound_lt_one hn hμ hm hε).le
  have hpow : splittingContractionBound n μ m_f ε ^ (K₂ + 1) ≤
      splittingContractionBound n μ m_f ε ^ (K₁ + 1) :=
    pow_le_pow_of_le_one hρ_nn hρ_le (Nat.add_le_add_right hK 1)
  have hcoeff : 0 ≤ M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ := by positivity
  rw [dnadmmGamma_def, dnadmmGamma_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hpow hcoeff) _

/-- **Norm upper bound on the DN-ADMM($K$) error vector**: under graph orientation `(src, tgt)` of
`G`, $0 < \mu$, $0 \le \varepsilon$, bounded Hessians `IsTwiceDiffBoundedHessian m_f M_f f`, and
closed proper convex $g$, $\|e_t\| \le \gamma \|x_{t+1} - x_t\|$. -/
theorem norm_dnadmmError_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    {g : EuclideanSpace ℝ (Fin d) → EReal} (hg : IsClosedProperConvex g) (K : ℕ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    ‖dnadmmError G src tgt l μ ε f g K x y‖ ≤
      dnadmmGamma n μ ε m_f M_f K * ‖dnadmmNextX G src tgt l μ ε f g K x y - x‖ := by
  set xNext := dnadmmNextX G src tgt l μ ε f g K x y
  set zHatNext := dnadmmNextZHat G src tgt l μ ε f g K x y
  set thetaHat := dnadmmThetaHat l μ g x y
  set e₁ := ∇ (stackedSmoothCost f) x +
    Matrix.toEuclideanLin (hessianMatrix (stackedSmoothCost f) x) (xNext - x) -
    ∇ (stackedSmoothCost f) xNext
  set e₂ := Matrix.toEuclideanLin
    (approxHessian G l μ ε f x K - hessianH src tgt l μ ε f x) (xNext - x)
  set e₃ := μ⁻¹ • Matrix.toEuclideanLin (constraintB src tgt l d)
    (embedAnchor m zHatNext - embedAnchor m thetaHat)
  have h1 : ‖e₁‖ ≤ 2 * M_f * ‖xNext - x‖ :=
    hf.hasBoundedHessianSingle_stacked.norm_gradient_add_hessian_sub_le x xNext
  have h2 : ‖e₂‖ ≤ (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) *
      splittingContractionBound n μ m_f ε ^ (K + 1) * ‖xNext - x‖ :=
    norm_toEuclideanLin_approxHessian_sub_hessianH_le h l hμ hε hf x (xNext - x) K
  have h3 : ‖e₃‖ ≤ (1 / μ) * ‖xNext - x‖ := by
    dsimp only [e₃]
    rw [← embedAnchor_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le),
      norm_toEuclideanLin_constraintB_embedAnchor, ← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hμ.le)
    have hprox := norm_proxOp_sub_le hg hμ
      (agentBlock xNext l + μ • anchorBlock y) (agentBlock x l + μ • anchorBlock y)
    rw [← dnadmmNextZHat_def, ← dnadmmThetaHat_def,
      show (agentBlock xNext l + μ • anchorBlock y) - (agentBlock x l + μ • anchorBlock y) =
        agentBlock (xNext - x) l by rw [agentBlock_sub]; abel] at hprox
    exact hprox.trans (norm_agentBlock_le (xNext - x) l)
  have herr : dnadmmError G src tgt l μ ε f g K x y = e₁ + e₂ + e₃ := by rw [dnadmmError_def]
  rw [herr]
  calc
    ‖e₁ + e₂ + e₃‖ ≤ ‖e₁ + e₂‖ + ‖e₃‖ := norm_add_le _ _
    _ ≤ ‖e₁‖ + ‖e₂‖ + ‖e₃‖ := add_le_add_left (norm_add_le _ _) _
    _ ≤ 2 * M_f * ‖xNext - x‖ +
        (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) *
          splittingContractionBound n μ m_f ε ^ (K + 1) * ‖xNext - x‖ +
        (1 / μ) * ‖xNext - x‖ := add_le_add (add_le_add h1 h2) h3
    _ = dnadmmGamma n μ ε m_f M_f K * ‖xNext - x‖ := by rw [dnadmmGamma_def]; ring

/-- Iterate-indexed error norm bound $\|e_t\| \le \gamma \|x_{t+1} - x_t\|$ along `dnadmmIter`. -/
theorem norm_dnadmmIterError_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    {g : EuclideanSpace ℝ (Fin d) → EReal} (hg : IsClosedProperConvex g) (K : ℕ)
    (p₀ : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin (m + 1) × Fin d)) (t : ℕ) :
    ‖dnadmmIterError G src tgt l μ ε f g K p₀ t‖ ≤
      dnadmmGamma n μ ε m_f M_f K *
        ‖(dnadmmIter G src tgt l μ ε f g K p₀ (t + 1)).1 -
          (dnadmmIter G src tgt l μ ε f g K p₀ t).1‖ := by
  rw [dnadmmIterError_def, dnadmmIter_succ, dnadmmStep_fst]
  exact norm_dnadmmError_le h l hμ hε hf hg K _ _

end OptimalityResidualAndErrorBound

end Papers.arxiv_2109_14243
