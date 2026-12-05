module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan Stipanović, "DN-ADMM: Distributed
Newton ADMM for Multi-agent Optimization", arXiv:2109.14243v1, https://arxiv.org/abs/2109.14243.
Original paper copyright (c) 2021 Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan
Stipanović, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_14243.ConvexPrelims
public import Papers.arxiv_2109_14243.NetworkModel

/-!
# Stacked Multi-Agent Objectives, Augmented Lagrangian, and ADMM $z$-Update for DN-ADMM

This module formalizes the multi-agent objective aggregation, the consensus composite optimization
objective, the stacked nonsmooth regularizer, the augmented Lagrangian functional, and the exact
ADMM anchor-block $z$-update via completion of squares for Distributed Newton ADMM (`DNADMM`).

Given $n$ agents with private twice-differentiable cost functions $f^i : \mathbb{R}^d \to
\mathbb{R}$, a closed proper convex regularizer $g : \mathbb{R}^d \to \overline{\mathbb{R}}$, an
oriented network with endpoint maps `src tgt : Fin m → Fin n`, an anchor agent `l : Fin n`, and a
penalty parameter $\mu > 0$, we construct:
1. The stacked smooth objective $F(x) = \sum_{i=1}^n f^i(x^i)$ on $\mathbb{R}^{nd}$, its blockwise
   gradient $\nabla F(x) = [(\nabla f^1(x^1))^\top, \dots, (\nabla f^n(x^n))^\top]^\top$, its
   block-diagonal Hessian operator and matrix $\nabla^2 F(x) = \mathrm{diag}(\nabla^2 f^1(x^1),
   \dots, \nabla^2 f^n(x^n))$, and preservation of the uniform Loewner Hessian bounds
   $m_f I \preceq \nabla^2 F(x) \preceq M_f I$.
2. The centralized global smooth cost $\sum_{i=1}^n f^i(\hat{x})$, its gradient, Hessian, and
   scaled Loewner bounds $(n m_f) I \preceq \sum_{i=1}^n \nabla^2 f^i(\hat{x}) \preceq (n M_f) I$
   for $n > 0$, together with the global composite objective
   $\sum_{i=1}^n f^i(\hat{x}) + g(\hat{x})$ in `EReal`.
3. The anchor-block regularizer $G(z) = g(z^{m+1})$, the augmented Lagrangian
   $\mathcal{L}_\mu(x, z; y) = F(x) + G(z) + \langle y, B^\top x - z \rangle +
   \frac{1}{2\mu}\|B^\top x - z\|^2$ and its smooth $x$-part, the primal $x$-gradient
   $\nabla_x \mathcal{L}_\mu(x, z; y) = \nabla F(x) + \frac{1}{\mu} B(B^\top x - z) + B y$, and the
   exact equivalence between minimizing $\hat{z} \mapsto \mathcal{L}_\mu(x, [0, \dots, 0,
   \hat{z}^\top]^\top; y)$ and evaluating the proximal operator
   $\mathrm{prox}_{\mu g}(x^l + \mu y^{m+1})$.

## Main declarations

* **Stacked smooth objective**:
  `DNADMM.stackedSmoothCost`, `DNADMM.differentiable_stackedSmoothCost`,
  `DNADMM.gradient_stackedSmoothCost`, `DNADMM.agentBlock_gradient_stackedSmoothCost`,
  `DNADMM.differentiable_gradient_stackedSmoothCost`,
  `DNADMM.agentBlock_hessianOp_stackedSmoothCost`,
  `DNADMM.hessianMatrix_stackedSmoothCost_apply`,
  `DNADMM.agentBlock_toEuclideanLin_hessianMatrix_stackedSmoothCost`,
  `DNADMM.IsTwiceDiffBoundedHessian.hasBoundedHessianSingle_stacked`.
* **Global smooth and composite objectives**:
  `DNADMM.globalSmoothCost`, `DNADMM.stackedSmoothCost_constAgentBlocks`,
  `DNADMM.differentiable_globalSmoothCost`, `DNADMM.gradient_globalSmoothCost`,
  `DNADMM.differentiable_gradient_globalSmoothCost`, `DNADMM.hessianMatrix_globalSmoothCost`,
  `DNADMM.IsTwiceDiffBoundedHessian.hasBoundedHessianSingle_globalSmoothCost`,
  `DNADMM.globalObjective`.
* **Stacked regularizer, augmented Lagrangian, and ADMM $z$-update**:
  `DNADMM.stackedReg`, `DNADMM.stackedReg_embedAnchor`, `DNADMM.augLagSmoothPart`,
  `DNADMM.augLagrangian`, `DNADMM.augLagrangian_eq_smoothPart_add_reg`, `DNADMM.augLagGradX`,
  `DNADMM.gradient_augLagSmoothPart`,
  `DNADMM.eq_proxOp_iff_forall_augLagrangian_embedAnchor_le`.

## Source correspondence

Read against `work.tex`:

* Section I, `\label{1}` (lines 90–94): `DNADMM.globalSmoothCost`,
  `DNADMM.stackedSmoothCost_constAgentBlocks`, `DNADMM.gradient_globalSmoothCost`,
  `DNADMM.hessianMatrix_globalSmoothCost`,
  `DNADMM.IsTwiceDiffBoundedHessian.hasBoundedHessianSingle_globalSmoothCost`,
  `DNADMM.globalObjective`.
* Section II-A, `\label{4}` (lines 113–125):
  `DNADMM.stackedSmoothCost`, `DNADMM.gradient_stackedSmoothCost`,
  `DNADMM.agentBlock_hessianOp_stackedSmoothCost`,
  `DNADMM.hessianMatrix_stackedSmoothCost_apply`,
  `DNADMM.IsTwiceDiffBoundedHessian.hasBoundedHessianSingle_stacked`, `DNADMM.stackedReg`,
  `DNADMM.stackedReg_embedAnchor`.
* Section II-C, `\label{8}` (lines 145–160) & Section III-A (lines 170–173):
  `DNADMM.augLagSmoothPart`, `DNADMM.augLagrangian`,
  `DNADMM.augLagrangian_eq_smoothPart_add_reg`, `DNADMM.augLagGradX`,
  `DNADMM.gradient_augLagSmoothPart`.
* Section III-B, `\label{8b}` reduction (lines 239–246):
  `DNADMM.eq_proxOp_iff_forall_augLagrangian_embedAnchor_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Gradient InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2109_14243

/-! ### 1. Stacked smooth objective $F(x) = \sum_{i=1}^n f^i(x^i)$ -/

section StackedSmoothCost

/-- Stacked multi-agent smooth cost $F(x) = \sum_{i=1}^n f^i(x^i)$ on $\mathbb{R}^{nd}$. -/
noncomputable def stackedSmoothCost {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) : ℝ :=
  ∑ i : Fin n, f i (agentBlock x i)

/-- Definitional formula for `DNADMM.stackedSmoothCost`. -/
lemma stackedSmoothCost_def {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    stackedSmoothCost f x = ∑ i : Fin n, f i (agentBlock x i) := rfl

/-- Pointwise evaluation of `DNADMM.stackedSmoothCost`. -/
@[simp, grind =]
lemma stackedSmoothCost_apply {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    stackedSmoothCost f x = ∑ i : Fin n, f i (agentBlock x i) := rfl

private noncomputable def agentBlockCLM (n d : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ agentBlock x i
      map_add' := fun x y ↦ agentBlock_add x y i
      map_smul' := fun c x ↦ agentBlock_smul c x i }

@[simp]
private lemma agentBlockCLM_apply (n d : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    agentBlockCLM n d i x = agentBlock x i := rfl

private noncomputable def blockAnchorCLM (n d : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin d) :=
  (Matrix.toEuclideanLin (blockAnchorE n d i)).toContinuousLinearMap

private lemma ofAgentBlocks_eq_sum_blockAnchorCLM {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofAgentBlocks g = ∑ j : Fin n, blockAnchorCLM n d j (g j) := by
  apply ext_agentBlock
  intro i
  have hsum : agentBlock (∑ j : Fin n, blockAnchorCLM n d j (g j)) i =
      ∑ j : Fin n, agentBlock (blockAnchorCLM n d j (g j)) i := by
    change agentBlockCLM n d i (∑ j : Fin n, blockAnchorCLM n d j (g j)) = _
    rw [map_sum]
    rfl
  rw [agentBlock_ofAgentBlocks, hsum]
  simp [blockAnchorCLM]

private lemma hasGradientAt_stackedSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    HasGradientAt (stackedSmoothCost f)
      (ofAgentBlocks (fun i ↦ ∇ (f i) (agentBlock x i))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun y ↦ f i (agentBlock y i))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (∇ (f i) (agentBlock x i))).comp (agentBlockCLM n d i)) x := fun i ↦ by
    have hfi : HasFDerivAt (f i)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (∇ (f i) (agentBlock x i))) (agentBlock x i) :=
      hasGradientAt_iff_hasFDerivAt.mp (hf i (agentBlock x i)).hasGradientAt
    exact hfi.comp x (agentBlockCLM n d i).hasFDerivAt
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hfun : (∑ i : Fin n, fun y ↦ f i (agentBlock y i)) = stackedSmoothCost f := by
    ext y
    simp
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  rw [sum_apply, InnerProductSpace.toDual_apply_apply, inner_eq_sum_agentBlock]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    agentBlockCLM_apply, agentBlock_ofAgentBlocks]

/-- If every local cost $f^i$ is differentiable on $\mathbb{R}^d$, then `stackedSmoothCost f` is
differentiable on $\mathbb{R}^{nd}$. -/
theorem differentiable_stackedSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i)) :
    Differentiable ℝ (stackedSmoothCost f) :=
  fun x ↦ (hasGradientAt_stackedSmoothCost hf x).differentiableAt

/-- Blockwise gradient formula $\nabla F(x) = [(\nabla f^1(x^1))^\top, \dots,
(\nabla f^n(x^n))^\top]^\top$ for `stackedSmoothCost f` when each $f^i$ is differentiable. -/
theorem gradient_stackedSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∇ (stackedSmoothCost f) x = ofAgentBlocks (fun i ↦ ∇ (f i) (agentBlock x i)) :=
  (hasGradientAt_stackedSmoothCost hf x).gradient

/-- Agent-block evaluation $(\nabla F(x))^i = \nabla f^i(x^i)$ for `stackedSmoothCost f` when each
$f^i$ is differentiable. -/
theorem agentBlock_gradient_stackedSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (∇ (stackedSmoothCost f) x) i = ∇ (f i) (agentBlock x i) := by
  rw [gradient_stackedSmoothCost hf, agentBlock_ofAgentBlocks]

private lemma hasFDerivAt_gradient_stackedSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    HasFDerivAt (∇ (stackedSmoothCost f))
      (∑ j : Fin n, (blockAnchorCLM n d j).comp
        ((hessianOp (f j) (agentBlock x j)).comp (agentBlockCLM n d j))) x := by
  have hfun : ∇ (stackedSmoothCost f) =
      ∑ j : Fin n, fun y ↦ blockAnchorCLM n d j (∇ (f j) (agentBlock y j)) := by
    ext y p
    rw [gradient_stackedSmoothCost hf y, ofAgentBlocks_eq_sum_blockAnchorCLM, Finset.sum_apply]
  rw [hfun]
  have hterm : ∀ j : Fin n,
      HasFDerivAt (fun y ↦ blockAnchorCLM n d j (∇ (f j) (agentBlock y j)))
        ((blockAnchorCLM n d j).comp
          ((hessianOp (f j) (agentBlock x j)).comp (agentBlockCLM n d j))) x := fun j ↦ by
    have hgj : HasFDerivAt (∇ (f j)) (hessianOp (f j) (agentBlock x j))
        (agentBlockCLM n d j x) :=
      (hgrad j (agentBlock x j)).hasFDerivAt
    have hcomp₁ := HasFDerivAt.comp x hgj (agentBlockCLM n d j).hasFDerivAt
    exact HasFDerivAt.comp x (blockAnchorCLM n d j).hasFDerivAt hcomp₁
  exact HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j

/-- If every $f^i$ and $\nabla f^i$ is differentiable on $\mathbb{R}^d$, then
$\nabla (\mathrm{stackedSmoothCost}\, f)$ is differentiable on $\mathbb{R}^{nd}$. -/
theorem differentiable_gradient_stackedSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i))) :
    Differentiable ℝ (∇ (stackedSmoothCost f)) :=
  fun x ↦ (hasFDerivAt_gradient_stackedSmoothCost hf hgrad x).differentiableAt

/-- Block-diagonal action of the Euclidean Hessian operator of `stackedSmoothCost f`:
$(\nabla^2 F(x) v)^i = \nabla^2 f^i(x^i) v^i$. -/
theorem agentBlock_hessianOp_stackedSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x v : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (hessianOp (stackedSmoothCost f) x v) i =
      hessianOp (f i) (agentBlock x i) (agentBlock v i) := by
  rw [hessianOp_apply, (hasFDerivAt_gradient_stackedSmoothCost hf hgrad x).fderiv, sum_apply]
  change agentBlock
    (∑ j : Fin n, blockAnchorCLM n d j (hessianOp (f j) (agentBlock x j) (agentBlock v j))) i = _
  rw [← ofAgentBlocks_eq_sum_blockAnchorCLM, agentBlock_ofAgentBlocks]

private lemma agentBlock_single {n d : ℕ} (q : Fin n × Fin d) (i : Fin n) :
    agentBlock (EuclideanSpace.single q (1 : ℝ)) i =
      if i = q.1 then EuclideanSpace.single q.2 (1 : ℝ) else 0 := by
  ext a
  change (EuclideanSpace.single q (1 : ℝ)).ofLp (i, a) = _
  rw [PiLp.ofLp_single]
  by_cases hi : i = q.1
  · subst hi
    simp only [↓reduceIte, PiLp.ofLp_single, Pi.single_apply, Prod.ext_iff, true_and]
  · simp only [hi, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, Pi.single_apply, Prod.ext_iff,
      false_and]

/-- Block-diagonal entry formula for the Hessian matrix of `stackedSmoothCost f`:
$(\nabla^2 F(x))_{(i, a), (j, b)} = (\nabla^2 f^i(x^i))_{a, b}$ if $i = j$ and $0$ otherwise. -/
theorem hessianMatrix_stackedSmoothCost_apply {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (p q : Fin n × Fin d) :
    hessianMatrix (stackedSmoothCost f) x p q =
      if p.1 = q.1 then hessianMatrix (f p.1) (agentBlock x p.1) p.2 q.2 else 0 := by
  rw [hessianMatrix_apply]
  change agentBlock (hessianOp (stackedSmoothCost f) x (EuclideanSpace.single q 1)) p.1 p.2 = _
  rw [agentBlock_hessianOp_stackedSmoothCost hf hgrad, agentBlock_single]
  split_ifs with hpq
  · rfl
  · simp

/-- Block-diagonal Euclidean linear action of `hessianMatrix (stackedSmoothCost f) x`: the $i$-th
agent block of $\nabla^2 F(x) v$ equals $\nabla^2 f^i(x^i) v^i$. -/
theorem agentBlock_toEuclideanLin_hessianMatrix_stackedSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x v : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (Matrix.toEuclideanLin (hessianMatrix (stackedSmoothCost f) x) v) i =
      Matrix.toEuclideanLin (hessianMatrix (f i) (agentBlock x i)) (agentBlock v i) := by
  rw [toEuclideanLin_hessianMatrix, toEuclideanLin_hessianMatrix,
    agentBlock_hessianOp_stackedSmoothCost hf hgrad]

/-- **Uniform Hessian bounds for the stacked smooth objective**: if the local smooth costs satisfy
`IsTwiceDiffBoundedHessian m_f M_f f`, then $F(x) = \sum_{i=1}^n f^i(x^i)$ satisfies
`HasBoundedHessianSingle m_f M_f (stackedSmoothCost f)` ($m_f I \preceq \nabla^2 F(x) \preceq
M_f I$). -/
theorem IsTwiceDiffBoundedHessian.hasBoundedHessianSingle_stacked {n d : ℕ} {m_f M_f : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) :
    HasBoundedHessianSingle m_f M_f (stackedSmoothCost f) := by
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f i) := fun i ↦ (hf.2.2 i).1
  have hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)) := fun i ↦ (hf.2.2 i).2.1
  have hF_diff : Differentiable ℝ (stackedSmoothCost f) := differentiable_stackedSmoothCost hdiff
  have hF_grad : Differentiable ℝ (∇ (stackedSmoothCost f)) :=
    differentiable_gradient_stackedSmoothCost hdiff hgrad
  refine ⟨hf.1, hf.2.1, hF_diff, hF_grad, fun x ↦ ?_⟩
  rw [loewner_hessianMatrix_iff (isHermitian_hessianMatrix hF_diff (hF_grad x))]
  intro v
  rw [inner_eq_sum_agentBlock, norm_sq_eq_sum_agentBlock, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · rw [agentBlock_hessianOp_stackedSmoothCost hdiff hgrad]
    exact ((hf.apply i).inner_hessianOp_bounds (agentBlock x i) (agentBlock v i)).1
  · rw [agentBlock_hessianOp_stackedSmoothCost hdiff hgrad]
    exact ((hf.apply i).inner_hessianOp_bounds (agentBlock x i) (agentBlock v i)).2

end StackedSmoothCost

/-! ### 2. Global smooth and composite consensus objectives -/

section GlobalObjective

/-- Centralized global smooth cost $\sum_{i=1}^n f^i(\hat{x})$ evaluated at a common decision
vector $\hat{x} \in \mathbb{R}^d$. -/
noncomputable def globalSmoothCost {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, f i xHat

/-- Definitional formula for `DNADMM.globalSmoothCost`. -/
lemma globalSmoothCost_def {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) :
    globalSmoothCost f xHat = ∑ i : Fin n, f i xHat := rfl

/-- Pointwise evaluation of `DNADMM.globalSmoothCost`. -/
@[simp, grind =]
lemma globalSmoothCost_apply {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) :
    globalSmoothCost f xHat = ∑ i : Fin n, f i xHat := rfl

/-- Evaluating `stackedSmoothCost f` at the consensus vector $[\hat{x}^\top, \dots,
\hat{x}^\top]^\top$ recovers `globalSmoothCost f xHat`. -/
theorem stackedSmoothCost_constAgentBlocks {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) :
    stackedSmoothCost f (constAgentBlocks n xHat) = globalSmoothCost f xHat := by
  simp

private lemma hasGradientAt_globalSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (xHat : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (globalSmoothCost f) (∑ i : Fin n, ∇ (f i) xHat) xHat := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    hasGradientAt_iff_hasFDerivAt.mp (hf i xHat).hasGradientAt
  have hfun : (∑ i : Fin n, f i) = globalSmoothCost f := by
    ext y
    simp
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, InnerProductSpace.toDual_apply_apply, sum_inner]

/-- If every local cost $f^i$ is differentiable on $\mathbb{R}^d$, then `globalSmoothCost f` is
differentiable on $\mathbb{R}^d$. -/
theorem differentiable_globalSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i)) :
    Differentiable ℝ (globalSmoothCost f) :=
  fun xHat ↦ (hasGradientAt_globalSmoothCost hf xHat).differentiableAt

/-- Gradient of the global smooth cost:
$\nabla \left(\sum_{i=1}^n f^i\right)(\hat{x}) = \sum_{i=1}^n \nabla f^i(\hat{x})$. -/
theorem gradient_globalSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (xHat : EuclideanSpace ℝ (Fin d)) :
    ∇ (globalSmoothCost f) xHat = ∑ i : Fin n, ∇ (f i) xHat :=
  (hasGradientAt_globalSmoothCost hf xHat).gradient

private lemma hasFDerivAt_gradient_globalSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (xHat : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (∇ (globalSmoothCost f)) (∑ i : Fin n, hessianOp (f i) xHat) xHat := by
  have hfun : ∇ (globalSmoothCost f) = ∑ i : Fin n, ∇ (f i) := by
    ext y k
    rw [gradient_globalSmoothCost hf y, Finset.sum_apply]
  rw [hfun]
  exact HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hgrad i xHat).hasFDerivAt

/-- If every $f^i$ and $\nabla f^i$ is differentiable on $\mathbb{R}^d$, then
$\nabla (\mathrm{globalSmoothCost}\, f)$ is differentiable on $\mathbb{R}^d$. -/
theorem differentiable_gradient_globalSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i))) :
    Differentiable ℝ (∇ (globalSmoothCost f)) :=
  fun xHat ↦ (hasFDerivAt_gradient_globalSmoothCost hf hgrad xHat).differentiableAt

/-- Hessian matrix of the global smooth cost:
$\nabla^2 \left(\sum_{i=1}^n f^i\right)(\hat{x}) = \sum_{i=1}^n \nabla^2 f^i(\hat{x})$. -/
theorem hessianMatrix_globalSmoothCost {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (xHat : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (globalSmoothCost f) xHat = ∑ i : Fin n, hessianMatrix (f i) xHat := by
  ext j k
  rw [hessianMatrix_apply, hessianOp_apply,
    (hasFDerivAt_gradient_globalSmoothCost hf hgrad xHat).fderiv, sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply, Matrix.sum_apply]
  rfl

/-- For $n > 0$ agents satisfying `IsTwiceDiffBoundedHessian m_f M_f f`, the centralized smooth
cost `globalSmoothCost f` satisfies `HasBoundedHessianSingle (n * m_f) (n * M_f)`. -/
theorem IsTwiceDiffBoundedHessian.hasBoundedHessianSingle_globalSmoothCost {n d : ℕ}
    {m_f M_f : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : 0 < n) (hf : IsTwiceDiffBoundedHessian m_f M_f f) :
    HasBoundedHessianSingle ((n : ℝ) * m_f) ((n : ℝ) * M_f) (globalSmoothCost f) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f i) := fun i ↦ (hf.2.2 i).1
  have hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)) := fun i ↦ (hf.2.2 i).2.1
  have hG_diff : Differentiable ℝ (globalSmoothCost f) := differentiable_globalSmoothCost hdiff
  have hG_grad : Differentiable ℝ (∇ (globalSmoothCost f)) :=
    differentiable_gradient_globalSmoothCost hdiff hgrad
  refine ⟨mul_pos hn_pos hf.1, mul_pos hn_pos hf.2.1, hG_diff, hG_grad, fun xHat ↦ ?_⟩
  rw [loewner_hessianMatrix_iff (isHermitian_hessianMatrix hG_diff (hG_grad xHat))]
  intro v
  rw [hessianOp_apply, (hasFDerivAt_gradient_globalSmoothCost hdiff hgrad xHat).fderiv,
    sum_apply, sum_inner]
  have hlo : ∑ i : Fin n, m_f * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ⟪hessianOp (f i) xHat v, v⟫_ℝ :=
    Finset.sum_le_sum fun i _ ↦ ((hf.apply i).inner_hessianOp_bounds xHat v).1
  have hhi : ∑ i : Fin n, ⟪hessianOp (f i) xHat v, v⟫_ℝ ≤ ∑ i : Fin n, M_f * ‖v‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ ((hf.apply i).inner_hessianOp_bounds xHat v).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Extended-real global composite objective $\sum_{i=1}^n f^i(\hat{x}) + g(\hat{x})$ on
$\mathbb{R}^d$. -/
noncomputable def globalObjective {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (xHat : EuclideanSpace ℝ (Fin d)) : EReal :=
  (globalSmoothCost f xHat : EReal) + g xHat

/-- Definitional formula for `DNADMM.globalObjective`. -/
lemma globalObjective_def {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (xHat : EuclideanSpace ℝ (Fin d)) :
    globalObjective f g xHat = (globalSmoothCost f xHat : EReal) + g xHat := rfl

/-- Pointwise evaluation of `DNADMM.globalObjective`. -/
@[simp, grind =]
lemma globalObjective_apply {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (xHat : EuclideanSpace ℝ (Fin d)) :
    globalObjective f g xHat = (globalSmoothCost f xHat : EReal) + g xHat := rfl

end GlobalObjective

/-! ### 3. Stacked regularizer, augmented Lagrangian, and exact ADMM $z$-update -/

section AugmentedLagrangian

/-- Stacked nonsmooth regularizer $G(z) = g(z^{m+1})$ evaluating $g$ on the $(m + 1)$-th (anchor)
block of $z \in \mathbb{R}^{(m+1)d}$. -/
noncomputable def stackedReg {m d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (z : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) : EReal :=
  g (anchorBlock z)

/-- Definitional formula for `DNADMM.stackedReg`. -/
lemma stackedReg_def {m d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (z : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    stackedReg g z = g (anchorBlock z) := rfl

/-- Pointwise evaluation of `DNADMM.stackedReg`. -/
@[simp, grind =]
lemma stackedReg_apply {m d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (z : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    stackedReg g z = g (anchorBlock z) := rfl

/-- Evaluating `stackedReg g` on an embedded anchor vector $[0, \dots, 0, \hat{z}^\top]^\top$
recovers $g(\hat{z})$. -/
theorem stackedReg_embedAnchor (m : ℕ) {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (zHat : EuclideanSpace ℝ (Fin d)) :
    stackedReg g (embedAnchor m zHat) = g zHat := by
  simp

/-- Smooth real-valued part $F(x) + \langle y, B^\top x - z \rangle + \frac{1}{2\mu}\|B^\top x -
z\|^2$ of the augmented Lagrangian $\mathcal{L}_\mu(x, z; y)$. -/
noncomputable def augLagSmoothPart {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d))
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) : ℝ :=
  stackedSmoothCost f x +
    ⟪y, Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z⟫_ℝ +
    ‖Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z‖ ^ 2 / (2 * μ)

/-- Definitional formula for `DNADMM.augLagSmoothPart`. -/
lemma augLagSmoothPart_def {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d))
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    augLagSmoothPart src tgt l μ f x z y =
      stackedSmoothCost f x +
        ⟪y, Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z⟫_ℝ +
        ‖Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z‖ ^ 2 / (2 * μ) := rfl

/-- Extended-real augmented Lagrangian
$\mathcal{L}_\mu(x, z; y) = F(x) + G(z) + \langle y, B^\top x - z \rangle +
\frac{1}{2\mu}\|B^\top x - z\|^2$ associated with the consensus composite problem
$\min_{B^\top x = z} F(x) + G(z)$. -/
noncomputable def augLagrangian {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin n × Fin d))
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) : EReal :=
  (stackedSmoothCost f x : EReal) + stackedReg g z +
    ((⟪y, Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z⟫_ℝ +
      ‖Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z‖ ^ 2 / (2 * μ) : ℝ) : EReal)

/-- Definitional formula for `DNADMM.augLagrangian`. -/
lemma augLagrangian_def {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin n × Fin d))
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    augLagrangian src tgt l μ f g x z y =
      (stackedSmoothCost f x : EReal) + stackedReg g z +
        ((⟪y, Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z⟫_ℝ +
          ‖Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) :=
  rfl

private lemma ereal_coe_add_add_coe (r₁ r₂ : ℝ) (w : EReal) :
    (r₁ : EReal) + w + (r₂ : EReal) = ((r₁ + r₂ : ℝ) : EReal) + w := by
  induction w using EReal.rec with
  | bot => simp
  | top => simp
  | coe r₃ =>
    simp only [← EReal.coe_add]
    congr 1
    ring

/-- Decomposition of `augLagrangian` into its smooth real-valued part `augLagSmoothPart` plus the
nonsmooth regularizer `stackedReg g z`. -/
theorem augLagrangian_eq_smoothPart_add_reg {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    (μ : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin n × Fin d))
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    augLagrangian src tgt l μ f g x z y =
      (augLagSmoothPart src tgt l μ f x z y : EReal) + stackedReg g z := by
  rw [augLagrangian_def, augLagSmoothPart_def, ereal_coe_add_add_coe]
  congr 2
  ring

/-- Closed-form primal $x$-gradient expression
$\nabla F(x) + \mu^{-1} B(B^\top x - z) + B y$ of the augmented Lagrangian. -/
noncomputable def augLagGradX {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d))
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  ∇ (stackedSmoothCost f) x +
    μ⁻¹ • Matrix.toEuclideanLin (constraintB src tgt l d)
      (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z) +
    Matrix.toEuclideanLin (constraintB src tgt l d) y

/-- Definitional formula for `DNADMM.augLagGradX`. -/
lemma augLagGradX_def {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d))
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    augLagGradX src tgt l μ f x z y =
      ∇ (stackedSmoothCost f) x +
        μ⁻¹ • Matrix.toEuclideanLin (constraintB src tgt l d)
          (Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - z) +
        Matrix.toEuclideanLin (constraintB src tgt l d) y := rfl

private lemma inner_toEuclideanLin_transpose_right {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] (B : Matrix N M ℝ)
    (w : EuclideanSpace ℝ M) (u : EuclideanSpace ℝ N) :
    ⟪w, Matrix.toEuclideanLin Bᵀ u⟫_ℝ = ⟪Matrix.toEuclideanLin B w, u⟫_ℝ := by
  rw [real_inner_comm, real_inner_comm u (Matrix.toEuclideanLin B w)]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Gradient of `augLagSmoothPart` with respect to the stacked primal variable $x$ when $0 < \mu$
and every local cost $f^i$ is differentiable:
$\nabla_x \mathcal{L}_\mu^{\mathrm{smooth}}(x, z; y) = \nabla F(x) + \mu^{-1} B(B^\top x - z) +
B y$. -/
theorem gradient_augLagSmoothPart {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    {μ : ℝ} (hμ : 0 < μ) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (x : EuclideanSpace ℝ (Fin n × Fin d))
    (z y : EuclideanSpace ℝ (Fin (m + 1) × Fin d)) :
    ∇ (fun x ↦ augLagSmoothPart src tgt l μ f x z y) x =
      augLagGradX src tgt l μ f x z y := by
  set B := constraintB src tgt l d
  let T : EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1) × Fin d) :=
    (Matrix.toEuclideanLin Bᵀ).toContinuousLinearMap
  have hF : HasFDerivAt (stackedSmoothCost f)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin d))
        (∇ (stackedSmoothCost f) x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp (differentiable_stackedSmoothCost hf x).hasGradientAt
  have hlin_eq : (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ ⟪y, T u - z⟫_ℝ) =
      fun u ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin d))
        (Matrix.toEuclideanLin B y)) u - ⟪y, z⟫_ℝ := by
    ext u
    rw [inner_sub_right, InnerProductSpace.toDual_apply_apply]
    congr 1
    exact inner_toEuclideanLin_transpose_right B y u
  have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ ⟪y, T u - z⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin d))
        (Matrix.toEuclideanLin B y)) x := by
    rw [hlin_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin d))
      (Matrix.toEuclideanLin B y)).hasFDerivAt.sub_const ⟪y, z⟫_ℝ
  have hsq₀ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (m + 1) × Fin d) ↦ ‖w - z‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1) × Fin d))
        ((2 : ℝ) • (T x - z))) (T x) :=
    hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub z (T x))
  have hpen_eq : (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ ‖T u - z‖ ^ 2 / (2 * μ)) =
      fun u ↦ (2 * μ)⁻¹ * ‖T u - z‖ ^ 2 := by
    ext u
    exact div_eq_inv_mul _ _
  have hpen : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ ‖T u - z‖ ^ 2 / (2 * μ))
      (((2 * μ)⁻¹ : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1) × Fin d))
        ((2 : ℝ) • (T x - z))).comp T)) x := by
    rw [hpen_eq]
    exact (hsq₀.comp x T.hasFDerivAt).const_mul (2 * μ)⁻¹
  have htot : HasGradientAt (fun u ↦ augLagSmoothPart src tgt l μ f u z y)
      (augLagGradX src tgt l μ f x z y) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hF.add hlin).add hpen).congr_fderiv ?_
    ext v
    simp only [augLagGradX_def, add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left, smul_eq_mul, T,
      LinearMap.coe_toContinuousLinearMap']
    rw [inner_toEuclideanLin_transpose_right B (Matrix.toEuclideanLin Bᵀ x - z) v]
    have hμ_ne : μ ≠ 0 := hμ.ne'
    field_simp [hμ_ne]
    ring
  exact htot.gradient

private lemma ereal_coe_add_le_coe_add_iff (c : ℝ) (α β : EReal) :
    (c : EReal) + α ≤ (c : EReal) + β ↔ α ≤ β := by
  have hcancel : ∀ γ : EReal, ((-c : ℝ) : EReal) + ((c : EReal) + γ) = γ := fun γ ↦ by
    induction γ using EReal.rec with
    | bot => simp
    | top => simp
    | coe r =>
      simp only [← EReal.coe_add]
      congr 1
      ring
  constructor
  · intro h
    have h' : ((-c : ℝ) : EReal) + ((c : EReal) + α) ≤
        ((-c : ℝ) : EReal) + ((c : EReal) + β) := add_le_add le_rfl h
    rwa [hcancel α, hcancel β] at h'
  · exact fun h ↦ add_le_add le_rfl h

private lemma ereal_coe_add_add_coe_add (r₁ c₀ q : ℝ) (w : EReal) :
    (r₁ : EReal) + w + ((c₀ + q : ℝ) : EReal) =
      ((r₁ + c₀ : ℝ) : EReal) + (w + (q : EReal)) := by
  induction w using EReal.rec with
  | bot => simp
  | top => simp
  | coe r₃ =>
    simp only [← EReal.coe_add]
    congr 1
    ring

private lemma augLagrangian_embedAnchor_eq {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    {μ : ℝ} (hμ : 0 < μ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (uHat : EuclideanSpace ℝ (Fin d)) :
    augLagrangian src tgt l μ f g x (embedAnchor m uHat) y =
      ((stackedSmoothCost f x +
          ⟪edgeConcat y, Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x⟫_ℝ +
          ‖Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x‖ ^ 2 / (2 * μ) -
          (μ / 2) * ‖anchorBlock y‖ ^ 2 : ℝ) : EReal) +
        (g uHat +
          ((‖(agentBlock x l + μ • anchorBlock y) - uHat‖ ^ 2 / (2 * μ) : ℝ) : EReal)) := by
  set r : EuclideanSpace ℝ (Fin (m + 1) × Fin d) :=
    Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ x - embedAnchor m uHat
  have hr_edge : edgeConcat r = Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x := by
    simp [r]
  have hr_anc : anchorBlock r = agentBlock x l - uHat := by
    simp [r]
  have hinner : ⟪y, r⟫_ℝ =
      ⟪edgeConcat y, Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x⟫_ℝ +
        ⟪anchorBlock y, agentBlock x l - uHat⟫_ℝ := by
    rw [inner_eq_edgeConcat_add_anchorBlock, hr_edge, hr_anc]
  have hnorm : ‖r‖ ^ 2 =
      ‖Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x‖ ^ 2 +
        ‖agentBlock x l - uHat‖ ^ 2 := by
    rw [norm_sq_eq_edgeConcat_add_anchorBlock, hr_edge, hr_anc]
  have hcomp :
      ⟪anchorBlock y, agentBlock x l - uHat⟫_ℝ + ‖agentBlock x l - uHat‖ ^ 2 / (2 * μ) =
        ‖(agentBlock x l + μ • anchorBlock y) - uHat‖ ^ 2 / (2 * μ) -
          (μ / 2) * ‖anchorBlock y‖ ^ 2 := by
    have hv : (agentBlock x l + μ • anchorBlock y) - uHat =
        (agentBlock x l - uHat) + μ • anchorBlock y := by abel
    rw [hv, norm_add_sq_real, real_inner_smul_right,
      real_inner_comm (agentBlock x l - uHat) (anchorBlock y),
      norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]
    have hμ_ne : μ ≠ 0 := hμ.ne'
    field_simp [hμ_ne]
    ring
  have hquad :
      ⟪y, r⟫_ℝ + ‖r‖ ^ 2 / (2 * μ) =
        (⟪edgeConcat y, Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x⟫_ℝ +
          ‖Matrix.toEuclideanLin (blockIncA src tgt d)ᵀ x‖ ^ 2 / (2 * μ) -
          (μ / 2) * ‖anchorBlock y‖ ^ 2) +
          ‖(agentBlock x l + μ • anchorBlock y) - uHat‖ ^ 2 / (2 * μ) := by
    rw [hinner, hnorm, add_div]
    linarith [hcomp]
  rw [augLagrangian_def, stackedReg_embedAnchor]
  change (stackedSmoothCost f x : EReal) + g uHat +
    ((⟪y, r⟫_ℝ + ‖r‖ ^ 2 / (2 * μ) : ℝ) : EReal) = _
  rw [hquad, ereal_coe_add_add_coe_add, add_assoc (stackedSmoothCost f x)]
  congr 2
  ring

/-- **Completion-of-squares characterization of the exact ADMM $z$-update**: for closed, proper,
convex $g$ and $0 < \mu$, an anchor vector $\hat{z} \in \mathbb{R}^d$ equals
$\mathrm{prox}_{\mu g}(x^l + \mu y^{m+1})$ if and only if $[0, \dots, 0, \hat{z}^\top]^\top$
minimizes $\hat{w} \mapsto \mathcal{L}_\mu(x, [0, \dots, 0, \hat{w}^\top]^\top; y)$ over all
$\hat{w} \in \mathbb{R}^d$. -/
theorem eq_proxOp_iff_forall_augLagrangian_embedAnchor_le {n m d : ℕ}
    (src tgt : Fin m → Fin n) (l : Fin n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EReal} (hg : IsClosedProperConvex g)
    {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n × Fin d))
    (y : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) :
    zHat = proxOp μ g (agentBlock x l + μ • anchorBlock y) ↔
      ∀ wHat : EuclideanSpace ℝ (Fin d),
        augLagrangian src tgt l μ f g x (embedAnchor m zHat) y ≤
          augLagrangian src tgt l μ f g x (embedAnchor m wHat) y := by
  rw [eq_proxOp_iff_forall_le hg hμ (agentBlock x l + μ • anchorBlock y) zHat]
  refine forall_congr' fun wHat ↦ ?_
  rw [augLagrangian_embedAnchor_eq src tgt l hμ f g x y zHat,
    augLagrangian_embedAnchor_eq src tgt l hμ f g x y wHat,
    ereal_coe_add_le_coe_add_iff]

end AugmentedLagrangian

end Papers.arxiv_2109_14243
