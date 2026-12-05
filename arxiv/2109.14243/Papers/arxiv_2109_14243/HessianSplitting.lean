module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan Stipanović, "DN-ADMM: Distributed
Newton ADMM for Multi-agent Optimization", arXiv:2109.14243v1, https://arxiv.org/abs/2109.14243.
Original paper copyright (c) 2021 Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan
Stipanović, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2109_14243.StackedObjective

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Regularized Second-Order Model and Matrix Splitting for DN-ADMM

This module develops the regularized second-order Newton-ADMM model `DNADMM.quadModelSmoothX`,
the exact Hessian `DNADMM.hessianH`, and the distributed matrix splitting $H_t = D_t - N$ into a
block-diagonal preconditioner `DNADMM.diagSplitD` and an off-diagonal neighbor-coupling matrix
`DNADMM.offDiagSplitN` for Distributed Newton ADMM (`DNADMM`).

Given $n$ agents with local twice-differentiable cost functions
$f^i : \mathbb{R}^d \to \mathbb{R}$ having uniformly bounded Hessians
$m_f I \preceq \nabla^2 f^i(x) \preceq M_f I$, an undirected graph `G : SimpleGraph (Fin n)` with
orientation `(src, tgt)` and anchor agent `l : Fin n`, penalty parameter $\mu > 0$, and proximal
regularization $\varepsilon \ge 0$, we formalize:
1. **Regularized second-order model & exact Hessian $H_t$**: `hessianH`, its graph-Laplacian
   identity $H_t = \nabla^2 F(x_t) + \mu^{-1}(L + e^l(e^l)^\top) \otimes I_d + \varepsilon I$,
   symmetry, positive definiteness, the quadratic surrogate `quadModelSmoothX`, its gradient and
   Hessian, and the exact Newton-ADMM minimizer equivalence.
2. **Distributed matrix splitting $H_t = D_t - N$**: the Laplacian split `lapDiag` and `lapOffDiag`,
   positive semidefiniteness of the signless Laplacian $L_{\mathrm{dia}} - L_{\mathrm{off}}$, local
   diagonal blocks `localDiagBlock`, block-diagonal preconditioner `diagSplitD`, block-diagonal
   inversion $(D_t^{-1} v)^i = (D_t^{ii})^{-1} v^i$, two-sided Loewner bounds, neighbor coupling
   `offDiagSplitN`, and the exact splitting identity $H_t = D_t - N$.

## Main declarations

* **Exact Hessian & quadratic model**: `DNADMM.hessianH`, `DNADMM.hessianH_def`,
  `DNADMM.hessianH_eq_lapMatrix`, `DNADMM.isSymm_hessianH`, `DNADMM.isHermitian_hessianH`,
  `DNADMM.le_hessianH`, `DNADMM.posDef_hessianH`, `DNADMM.isUnit_hessianH`,
  `DNADMM.quadModelSmoothX`, `DNADMM.quadModelSmoothX_def`, `DNADMM.gradient_quadModelSmoothX`,
  `DNADMM.hessianMatrix_quadModelSmoothX`, `DNADMM.eq_newton_update_iff_forall_quadModelSmoothX_le`.
* **Matrix splitting $H_t = D_t - N$**: `DNADMM.lapDiag`, `DNADMM.lapOffDiag`,
  `DNADMM.lapMatrix_eq_lapDiag_add_lapOffDiag`, `DNADMM.posSemidef_lapDiag_sub_lapOffDiag`,
  `DNADMM.localDiagBlock`, `DNADMM.diagSplitD`, `DNADMM.diagSplitD_apply`,
  `DNADMM.agentBlock_toEuclideanLin_diagSplitD`, `DNADMM.isSymm_localDiagBlock`,
  `DNADMM.isSymm_diagSplitD`, `DNADMM.localDiagBlock_bounds`, `DNADMM.posDef_localDiagBlock`,
  `DNADMM.diagSplitD_bounds`, `DNADMM.posDef_diagSplitD`,
  `DNADMM.agentBlock_toEuclideanLin_inv_diagSplitD`, `DNADMM.offDiagSplitN`,
  `DNADMM.posSemidef_offDiagSplitN`, `DNADMM.agentBlock_toEuclideanLin_offDiagSplitN`,
  `DNADMM.hessianH_eq_diagSplitD_sub_offDiagSplitN`.

## Source correspondence

Corresponds to `work.tex` (`arXiv:2109.14243v1`):
* Section III-A, `\label{17}` (lines 163–180): `DNADMM.quadModelSmoothX`, `DNADMM.hessianH`,
  `DNADMM.hessianMatrix_quadModelSmoothX`, `DNADMM.eq_newton_update_iff_forall_quadModelSmoothX_le`.
* Section III-A, `\label{Dt}` (lines 181–190): `DNADMM.lapDiag`, `DNADMM.lapOffDiag`,
  `DNADMM.localDiagBlock`, `DNADMM.diagSplitD`, `DNADMM.offDiagSplitN`,
  `DNADMM.hessianH_eq_diagSplitD_sub_offDiagSplitN`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Gradient InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2109_14243

/-! ### 1. Regularized Second-Order Model and Exact Hessian $H_t$ -/

section ExactHessian

/-- The regularized quadratic-model Hessian matrix
$H_t = \nabla^2 F(x) + \mu^{-1} B B^\top + \varepsilon I_{nd}$. -/
noncomputable def hessianH {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  hessianMatrix (stackedSmoothCost f) x +
    μ⁻¹ • (constraintB src tgt l d * (constraintB src tgt l d)ᵀ) +
    ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)

/-- Definitional formula for `DNADMM.hessianH`. -/
lemma hessianH_def {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    hessianH src tgt l μ ε f x =
      hessianMatrix (stackedSmoothCost f) x +
        μ⁻¹ • (constraintB src tgt l d * (constraintB src tgt l d)ᵀ) +
        ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := rfl

/-- Graph-Laplacian expansion of `hessianH`: for any graph orientation `(src, tgt)` of `G`,
$H_t = \nabla^2 F(x) + \mu^{-1} ((L(G) + e^l (e^l)^\top) \otimes I_d) + \varepsilon I_{nd}$. -/
theorem hessianH_eq_lapMatrix {n m d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt) (l : Fin n) (μ ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    hessianH src tgt l μ ε f x =
      hessianMatrix (stackedSmoothCost f) x +
        μ⁻¹ • ((G.lapMatrix ℝ + Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1)) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℝ)) +
        ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by
  rw [hessianH_def, constraintB_mul_transpose h l d]

private lemma isSymm_constraintB_mul_transpose {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) :
    (constraintB src tgt l d * (constraintB src tgt l d)ᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- When every $f^i$ and $\nabla f^i$ is differentiable, `hessianH src tgt l μ ε f x` is
symmetric. -/
theorem isSymm_hessianH {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ ε : ℝ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (hessianH src tgt l μ ε f x).IsSymm := by
  have hF_symm : (hessianMatrix (stackedSmoothCost f) x).IsSymm :=
    isSymm_hessianMatrix (differentiable_stackedSmoothCost hdiff)
      (differentiable_gradient_stackedSmoothCost hdiff hgrad x)
  rw [hessianH_def]
  exact (hF_symm.add ((isSymm_constraintB_mul_transpose src tgt l).smul μ⁻¹)).add
    (Matrix.isSymm_one.smul ε)

/-- When every $f^i$ and $\nabla f^i$ is differentiable, `hessianH src tgt l μ ε f x` is
Hermitian. -/
theorem isHermitian_hessianH {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ ε : ℝ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (hessianH src tgt l μ ε f x).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact isSymm_hessianH src tgt l μ ε hdiff hgrad x

private lemma posSemidef_constraintB_mul_transpose {n m d : ℕ} (src tgt : Fin m → Fin n)
    (l : Fin n) :
    (constraintB src tgt l d * (constraintB src tgt l d)ᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (constraintB src tgt l d)

/-- Lower Loewner bound $(m_f + \varepsilon) I \preceq H_t$ under bounded Hessians and
$0 < \mu$. -/
theorem le_hessianH {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤
      hessianH src tgt l μ ε f x := by
  have hF_lo : m_f • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤
      hessianMatrix (stackedSmoothCost f) x :=
    (hf.hasBoundedHessianSingle_stacked.2.2.2.2 x).1
  have hB_psd : (μ⁻¹ • (constraintB src tgt l d * (constraintB src tgt l d)ᵀ)).PosSemidef :=
    (posSemidef_constraintB_mul_transpose src tgt l).smul (inv_nonneg.mpr hμ.le)
  have h1 : (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤
      hessianMatrix (stackedSmoothCost f) x +
        ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by
    rw [add_smul, add_comm (m_f • _), add_comm (hessianMatrix (stackedSmoothCost f) x)]
    exact add_le_add_right hF_lo _
  have h2 : hessianMatrix (stackedSmoothCost f) x +
        ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤
      hessianH src tgt l μ ε f x := by
    rw [hessianH_def]
    calc
      hessianMatrix (stackedSmoothCost f) x +
          ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
          ≤ hessianMatrix (stackedSmoothCost f) x +
              (μ⁻¹ • (constraintB src tgt l d * (constraintB src tgt l d)ᵀ) +
                ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) :=
            add_le_add_right (le_add_of_nonneg_left hB_psd.nonneg) _
      _ = hessianMatrix (stackedSmoothCost f) x +
            μ⁻¹ • (constraintB src tgt l d * (constraintB src tgt l d)ᵀ) +
            ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by
            rw [add_assoc]
  exact h1.trans h2

/-- Strictly positive definiteness of `hessianH` when $f$ satisfies
`IsTwiceDiffBoundedHessian m_f M_f f`, $0 < \mu$, and $0 \le \varepsilon$. -/
theorem posDef_hessianH {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (hessianH src tgt l μ ε f x).PosDef := by
  have hpos : ((m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (add_pos_of_pos_of_nonneg hf.1 hε)
  have hsub : (hessianH src tgt l μ ε f x -
      (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)).PosSemidef :=
    Matrix.le_iff.mp (le_hessianH src tgt l hμ hf x)
  have heq : hessianH src tgt l μ ε f x =
      (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) +
        (hessianH src tgt l μ ε f x -
          (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) := by
    abel
  rw [heq]
  exact hpos.add_posSemidef hsub

/-- Invertibility (`IsUnit`) of `hessianH` when $f$ satisfies
`IsTwiceDiffBoundedHessian m_f M_f f`, $0 < \mu$, and $0 \le \varepsilon$. -/
theorem isUnit_hessianH {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    IsUnit (hessianH src tgt l μ ε f x) :=
  (posDef_hessianH src tgt l hμ hε hf x).isUnit

/-- Regularized second-order quadratic surrogate $\hat{\mathcal{L}}_\mu(x; x_t, z_t, y_t)$ for
the smooth primal update of ADMM:
$\mathcal{L}_\mu^{\mathrm{smooth}}(x_t, z_t; y_t) +
\langle \nabla_x \mathcal{L}_\mu(x_t, z_t; y_t), x - x_t \rangle +
\frac{1}{2} \langle \nabla^2 F(x_t)(x - x_t), x - x_t \rangle +
\frac{1}{2\mu} \|B^\top(x - x_t)\|^2 + \frac{\varepsilon}{2} \|x - x_t\|^2$. -/
noncomputable def quadModelSmoothX {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_t : EuclideanSpace ℝ (Fin n × Fin d))
    (z_t y_t : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) : ℝ :=
  augLagSmoothPart src tgt l μ f x_t z_t y_t +
    ⟪augLagGradX src tgt l μ f x_t z_t y_t, x - x_t⟫_ℝ +
    (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin (hessianMatrix (stackedSmoothCost f) x_t) (x - x_t),
      x - x_t⟫_ℝ +
    ‖Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ (x - x_t)‖ ^ 2 / (2 * μ) +
    (ε / 2) * ‖x - x_t‖ ^ 2

/-- Definitional formula for `DNADMM.quadModelSmoothX`. -/
lemma quadModelSmoothX_def {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n) (μ ε : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_t : EuclideanSpace ℝ (Fin n × Fin d))
    (z_t y_t : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    quadModelSmoothX src tgt l μ ε f x_t z_t y_t x =
      augLagSmoothPart src tgt l μ f x_t z_t y_t +
        ⟪augLagGradX src tgt l μ f x_t z_t y_t, x - x_t⟫_ℝ +
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin (hessianMatrix (stackedSmoothCost f) x_t) (x - x_t),
          x - x_t⟫_ℝ +
        ‖Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ (x - x_t)‖ ^ 2 / (2 * μ) +
        (ε / 2) * ‖x - x_t‖ ^ 2 := rfl

private lemma inner_toEuclideanLin_constraintB_eq {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    (u v : EuclideanSpace ℝ (Fin n × Fin d)) :
    ⟪Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ u,
      Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ v⟫_ℝ =
      ⟪Matrix.toEuclideanLin (constraintB src tgt l d * (constraintB src tgt l d)ᵀ) u, v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, dotProduct_comm]

private lemma quadModelSmoothX_eq_quad {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    {μ ε : ℝ} (hμ : 0 < μ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_t : EuclideanSpace ℝ (Fin n × Fin d))
    (z_t y_t : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    quadModelSmoothX src tgt l μ ε f x_t z_t y_t x =
      augLagSmoothPart src tgt l μ f x_t z_t y_t +
        ⟪augLagGradX src tgt l μ f x_t z_t y_t, x - x_t⟫_ℝ +
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin (hessianH src tgt l μ ε f x_t) (x - x_t),
          x - x_t⟫_ℝ := by
  set H := hessianH src tgt l μ ε f x_t
  set δ := x - x_t
  have hnormB : ‖Matrix.toEuclideanLin (constraintB src tgt l d)ᵀ δ‖ ^ 2 / (2 * μ) =
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin
        (μ⁻¹ • (constraintB src tgt l d * (constraintB src tgt l d)ᵀ)) δ, δ⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_constraintB_eq,
      map_smul, LinearMap.smul_apply, real_inner_smul_left]
    have hμ_ne : μ ≠ 0 := hμ.ne'
    field_simp [hμ_ne]
  have hnormE : (ε / 2) * ‖δ‖ ^ 2 =
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin
        (ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) δ, δ⟫_ℝ := by
    have hone : Matrix.toEuclideanLin (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) δ = δ := by
      ext p; simp
    rw [← real_inner_self_eq_norm_sq, map_smul, LinearMap.smul_apply, hone, real_inner_smul_left]
    ring
  have hH_split : ⟪Matrix.toEuclideanLin H δ, δ⟫_ℝ =
      ⟪Matrix.toEuclideanLin (hessianMatrix (stackedSmoothCost f) x_t) δ, δ⟫_ℝ +
        ⟪Matrix.toEuclideanLin
          (μ⁻¹ • (constraintB src tgt l d * (constraintB src tgt l d)ᵀ)) δ, δ⟫_ℝ +
        ⟪Matrix.toEuclideanLin
          (ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) δ, δ⟫_ℝ := by
    simp only [H, hessianH_def, map_add, LinearMap.add_apply, inner_add_left]
  rw [quadModelSmoothX_def]
  dsimp only [δ] at hnormB hnormE hH_split
  linarith

private lemma hasGradientAt_quadModelSmoothX {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    {μ ε : ℝ} (hμ : 0 < μ) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x_t : EuclideanSpace ℝ (Fin n × Fin d))
    (z_t y_t : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    HasGradientAt (quadModelSmoothX src tgt l μ ε f x_t z_t y_t)
      (augLagGradX src tgt l μ f x_t z_t y_t +
        Matrix.toEuclideanLin (hessianH src tgt l μ ε f x_t) (x - x_t)) x := by
  set H := hessianH src tgt l μ ε f x_t
  set g₀ := augLagGradX src tgt l μ f x_t z_t y_t
  let T : EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin d) :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap
  have hH_sym : (T : EuclideanSpace ℝ (Fin n × Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n × Fin d)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_hessianH src tgt l μ ε hdiff hgrad x_t)
  have hfun : quadModelSmoothX src tgt l μ ε f x_t z_t y_t =
      fun u ↦ augLagSmoothPart src tgt l μ f x_t z_t y_t + ⟪g₀, u - x_t⟫_ℝ +
        (1 / 2 : ℝ) * ⟪T (u - x_t), u - x_t⟫_ℝ := by
    ext u
    exact quadModelSmoothX_eq_quad src tgt l hμ f x_t z_t y_t u
  rw [hfun]
  have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ u - x_t)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n × Fin d))) x :=
    (ContinuousLinearMap.id ℝ _).hasFDerivAt.sub_const x_t
  have hTsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ T (u - x_t)) T x :=
    T.hasFDerivAt.comp x hsub |>.congr_fderiv (by ext v; simp)
  have hquad : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ ⟪T (u - x_t), u - x_t⟫_ℝ)
      ((fderivInnerCLM ℝ (T (x - x_t), x - x_t)).comp
        (T.prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n × Fin d))))) x :=
    HasFDerivAt.inner ℝ hTsub hsub
  have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦
      augLagSmoothPart src tgt l μ f x_t z_t y_t + ⟪g₀, u - x_t⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin d)) g₀) x := by
    have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ ⟪g₀, u - x_t⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin d)) g₀) x := by
      have h_eq : (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ ⟪g₀, u - x_t⟫_ℝ) =
          fun u ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin d)) g₀) u -
            ⟪g₀, x_t⟫_ℝ := by
        ext u
        rw [inner_sub_right, InnerProductSpace.toDual_apply_apply]
      rw [h_eq]
      exact (InnerProductSpace.toDual ℝ _ g₀).hasFDerivAt.sub_const _
    exact h1.const_add _
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hlin.add (hquad.const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
    Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.id_apply]
  have h1 : ⟪T (x - x_t), ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n × Fin d)) v⟫_ℝ =
      ⟪T (x - x_t), v⟫_ℝ := rfl
  have h2 : ⟪T v, x - x_t⟫_ℝ = ⟪T (x - x_t), v⟫_ℝ :=
    (hH_sym v (x - x_t)).trans (real_inner_comm (T (x - x_t)) v)
  change ⟪g₀, v⟫_ℝ + (1 / 2 : ℝ) * (⟪T (x - x_t), ContinuousLinearMap.id ℝ _ v⟫_ℝ +
      ⟪T v, x - x_t⟫_ℝ) =
    ⟪g₀ + T (x - x_t), v⟫_ℝ
  rw [h1, h2, inner_add_left]
  ring

/-- The gradient of `quadModelSmoothX` at $x$ equals
$\nabla_x \mathcal{L}_\mu(x_t, z_t; y_t) + H_t (x - x_t)$. -/
theorem gradient_quadModelSmoothX {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    {μ ε : ℝ} (hμ : 0 < μ) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x_t : EuclideanSpace ℝ (Fin n × Fin d))
    (z_t y_t : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∇ (quadModelSmoothX src tgt l μ ε f x_t z_t y_t) x =
      augLagGradX src tgt l μ f x_t z_t y_t +
        Matrix.toEuclideanLin (hessianH src tgt l μ ε f x_t) (x - x_t) :=
  (hasGradientAt_quadModelSmoothX src tgt l hμ hdiff hgrad x_t z_t y_t x).gradient

/-- At every point $x \in \mathbb{R}^{nd}$, the Hessian matrix of `quadModelSmoothX` equals
`hessianH src tgt l μ ε f x_t`. -/
theorem hessianMatrix_quadModelSmoothX {n m d : ℕ} (src tgt : Fin m → Fin n) (l : Fin n)
    {μ ε : ℝ} (hμ : 0 < μ) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x_t : EuclideanSpace ℝ (Fin n × Fin d))
    (z_t y_t : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    hessianMatrix (quadModelSmoothX src tgt l μ ε f x_t z_t y_t) x =
      hessianH src tgt l μ ε f x_t := by
  set H := hessianH src tgt l μ ε f x_t
  let T : EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin d) :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap
  have hgrad_fun : ∇ (quadModelSmoothX src tgt l μ ε f x_t z_t y_t) =
      fun u ↦ (augLagGradX src tgt l μ f x_t z_t y_t - T x_t) + T u := by
    ext u p
    rw [gradient_quadModelSmoothX src tgt l hμ hdiff hgrad x_t z_t y_t u]
    change (augLagGradX src tgt l μ f x_t z_t y_t + T (u - x_t)) p =
      ((augLagGradX src tgt l μ f x_t z_t y_t - T x_t) + T u) p
    rw [map_sub]
    abel_nf
  have hfderiv : HasFDerivAt (∇ (quadModelSmoothX src tgt l μ ε f x_t z_t y_t)) T x := by
    rw [hgrad_fun]
    exact T.hasFDerivAt.const_add _
  ext p q
  rw [hessianMatrix_apply, hessianOp_apply, hfderiv.fderiv]
  simp only [T, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]

/-- **Newton-ADMM minimizer equivalence**: under bounded Hessians, $0 < \mu$, and
$0 \le \varepsilon$, $x = x_t - H_t^{-1} \nabla_x \mathcal{L}_\mu(x_t, z_t; y_t)$ if and only if
$x$ minimizes the regularized quadratic surrogate `quadModelSmoothX` over $\mathbb{R}^{nd}$. -/
theorem eq_newton_update_iff_forall_quadModelSmoothX_le {n m d : ℕ}
    (src tgt : Fin m → Fin n) (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x_t : EuclideanSpace ℝ (Fin n × Fin d))
    (z_t y_t : EuclideanSpace ℝ (Fin (m + 1) × Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    x = x_t - Matrix.toEuclideanLin (hessianH src tgt l μ ε f x_t)⁻¹
        (augLagGradX src tgt l μ f x_t z_t y_t) ↔
      ∀ w : EuclideanSpace ℝ (Fin n × Fin d),
        quadModelSmoothX src tgt l μ ε f x_t z_t y_t x ≤
          quadModelSmoothX src tgt l μ ε f x_t z_t y_t w := by
  set H := hessianH src tgt l μ ε f x_t
  set g₀ := augLagGradX src tgt l μ f x_t z_t y_t
  have hH_pd : H.PosDef := posDef_hessianH src tgt l hμ hε hf x_t
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pd.isUnit
  have hH_mul_inv : Matrix.toEuclideanLin H (Matrix.toEuclideanLin H⁻¹ g₀) = g₀ := by
    ext p
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv H hH_det, Matrix.one_mulVec]
  have hgrad_quad : ∀ w : EuclideanSpace ℝ (Fin n × Fin d),
      quadModelSmoothX src tgt l μ ε f x_t z_t y_t w -
          quadModelSmoothX src tgt l μ ε f x_t z_t y_t x =
        ⟪g₀ + Matrix.toEuclideanLin H (x - x_t), w - x⟫_ℝ +
          (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin H (w - x), w - x⟫_ℝ := by
    intro w
    rw [quadModelSmoothX_eq_quad src tgt l hμ f x_t z_t y_t w,
      quadModelSmoothX_eq_quad src tgt l hμ f x_t z_t y_t x]
    have hsplit : w - x_t = (x - x_t) + (w - x) := by abel
    have hsym_lin : ⟪Matrix.toEuclideanLin H (w - x), x - x_t⟫_ℝ =
        ⟪Matrix.toEuclideanLin H (x - x_t), w - x⟫_ℝ :=
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hH_pd.isHermitian) (w - x) (x - x_t)).trans
        (real_inner_comm (Matrix.toEuclideanLin H (x - x_t)) (w - x))
    rw [hsplit, inner_add_right, map_add, inner_add_left, inner_add_right, inner_add_right,
      hsym_lin, inner_add_left]
    ring
  constructor
  · rintro rfl w
    have hzero : g₀ + Matrix.toEuclideanLin H
        ((x_t - Matrix.toEuclideanLin H⁻¹ g₀) - x_t) = 0 := by
      rw [show (x_t - Matrix.toEuclideanLin H⁻¹ g₀) - x_t = -Matrix.toEuclideanLin H⁻¹ g₀ by abel,
        map_neg, hH_mul_inv, add_neg_cancel]
    have hdiff := hgrad_quad w
    rw [hzero, inner_zero_left, zero_add] at hdiff
    have hnonneg : 0 ≤ ⟪Matrix.toEuclideanLin H (w - (x_t - Matrix.toEuclideanLin H⁻¹ g₀)),
        w - (x_t - Matrix.toEuclideanLin H⁻¹ g₀)⟫_ℝ := by
      have hdot := hH_pd.posSemidef.dotProduct_mulVec_nonneg
        (w - (x_t - Matrix.toEuclideanLin H⁻¹ g₀)).ofLp
      simpa only [star_trivial, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
        dotProduct_comm] using hdot
    linarith
  · intro hmin
    have hzero : g₀ + Matrix.toEuclideanLin H (x - x_t) = 0 := by
      set r := g₀ + Matrix.toEuclideanLin H (x - x_t)
      by_contra hr
      have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
      set A := ⟪Matrix.toEuclideanLin H r, r⟫_ℝ
      have hA_nonneg : 0 ≤ A := by
        have hdot := hH_pd.posSemidef.dotProduct_mulVec_nonneg r.ofLp
        simpa only [A, star_trivial, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
          dotProduct_comm] using hdot
      set t : ℝ := ‖r‖ ^ 2 / (A + 1)
      have hval := hgrad_quad (x - t • r)
      have hle : 0 ≤ quadModelSmoothX src tgt l μ ε f x_t z_t y_t (x - t • r) -
          quadModelSmoothX src tgt l μ ε f x_t z_t y_t x := sub_nonneg.mpr (hmin (x - t • r))
      rw [hval, show (x - t • r) - x = -(t • r) by abel, inner_neg_right, real_inner_smul_right,
        map_neg, map_smul, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hcalc : -(t * ‖r‖ ^ 2) + (1 / 2 : ℝ) * (t * (t * A)) =
          -(‖r‖ ^ 2) ^ 2 * (A + 2) / (2 * (A + 1) ^ 2) := by
        dsimp only [t]
        field_simp [show A + 1 ≠ 0 by linarith]
        ring
      have hneg : -(‖r‖ ^ 2) ^ 2 * (A + 2) / (2 * (A + 1) ^ 2) < 0 := by
        have hnum : 0 < (‖r‖ ^ 2) ^ 2 * (A + 2) := mul_pos (sq_pos_of_pos hr_pos) (by linarith)
        have hden : 0 < 2 * (A + 1) ^ 2 := by positivity
        linarith [div_pos hnum hden, show -(‖r‖ ^ 2) ^ 2 * (A + 2) / (2 * (A + 1) ^ 2) =
          -((‖r‖ ^ 2) ^ 2 * (A + 2) / (2 * (A + 1) ^ 2)) by ring]
      linarith
    have hlin : Matrix.toEuclideanLin H (x - x_t) = -g₀ := eq_neg_of_add_eq_zero_right hzero
    have hinv_lin := congrArg (Matrix.toEuclideanLin H⁻¹) hlin
    have hcancel : Matrix.toEuclideanLin H⁻¹ (Matrix.toEuclideanLin H (x - x_t)) = x - x_t := by
      ext p
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
      rw [Matrix.nonsing_inv_mul H hH_det, Matrix.one_mulVec]
    rw [hcancel, map_neg] at hinv_lin
    have hx_eq : x = x_t - Matrix.toEuclideanLin H⁻¹ g₀ := by
      calc
        x = (x - x_t) + x_t := by abel
        _ = -Matrix.toEuclideanLin H⁻¹ g₀ + x_t := by rw [hinv_lin]
        _ = x_t - Matrix.toEuclideanLin H⁻¹ g₀ := by abel
    exact hx_eq

end ExactHessian

/-! ### 2. Matrix Splitting $H_t = D_t - N$ -/

section MatrixSplitting

/-- The diagonal component $L_{\mathrm{dia}} = \mathrm{diag}(\deg(i))$ of the graph Laplacian
`G.lapMatrix ℝ`. -/
def lapDiag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  G.degMatrix ℝ

/-- Definitional formula for `DNADMM.lapDiag`. -/
lemma lapDiag_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    lapDiag G = G.degMatrix ℝ := rfl

/-- Entrywise evaluation of `DNADMM.lapDiag`. -/
@[simp, grind =]
lemma lapDiag_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    lapDiag G i j = if i = j then (G.degree i : ℝ) else 0 := by
  simp [lapDiag_def, SimpleGraph.degMatrix, Matrix.diagonal_apply]

/-- The off-diagonal component $L_{\mathrm{off}} = -\mathcal{A}_{\mathrm{adj}}$ of the graph
Laplacian `G.lapMatrix ℝ`. -/
def lapOffDiag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  -G.adjMatrix ℝ

/-- Definitional formula for `DNADMM.lapOffDiag`. -/
lemma lapOffDiag_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    lapOffDiag G = -G.adjMatrix ℝ := rfl

/-- Entrywise evaluation of `DNADMM.lapOffDiag`. -/
@[simp, grind =]
lemma lapOffDiag_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    lapOffDiag G i j = if G.Adj i j then -1 else 0 := by
  simp only [lapOffDiag_def, Matrix.neg_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- Decomposition of the graph Laplacian $L = L_{\mathrm{dia}} + L_{\mathrm{off}}$. -/
theorem lapMatrix_eq_lapDiag_add_lapOffDiag {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.lapMatrix ℝ = lapDiag G + lapOffDiag G := by
  rw [lapDiag_def, lapOffDiag_def, SimpleGraph.lapMatrix, sub_eq_add_neg]

private lemma isSymm_lapDiag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (lapDiag G).IsSymm :=
  G.isSymm_degMatrix ℝ

private lemma isSymm_lapOffDiag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (lapOffDiag G).IsSymm :=
  G.isSymm_adjMatrix.neg

private lemma dotProduct_mulVec_lapDiag_sub_lapOffDiag {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n → ℝ) :
    v ⬝ᵥ ((lapDiag G - lapOffDiag G) *ᵥ v) =
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (v i + v j) ^ 2 else 0) / 2 := by
  have h1 : v ⬝ᵥ (lapDiag G *ᵥ v) =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v i else 0 := by
    rw [lapDiag_def, G.dotProduct_mulVec_degMatrix]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [G.degree_eq_sum_if_adj (R := ℝ) i, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have h2 : v ⬝ᵥ (lapOffDiag G *ᵥ v) =
      -(∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v j else 0) := by
    rw [lapOffDiag_def, Matrix.neg_mulVec, dotProduct_neg, G.dotProduct_mulVec_adjMatrix]
  rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, sub_neg_eq_add,
    ← add_self_div_two (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v i else 0)]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v i else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v i else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v i + v j * v j else 0 := by
    conv_lhs => enter [2]; rw [Finset.sum_comm]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if G.Adj j i then v j * v j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v j * v j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [G.adj_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hadd : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v i + v j * v j else 0) +
      2 * (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (v i + v j) ^ 2 else 0 := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Positive semidefiniteness of the signless Laplacian $L_{\mathrm{dia}} - L_{\mathrm{off}}$
since $v^\top (L_{\mathrm{dia}} - L_{\mathrm{off}}) v = \frac{1}{2} \sum_{i \sim j} (v_i + v_j)^2
\ge 0$. -/
theorem posSemidef_lapDiag_sub_lapOffDiag {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (lapDiag G - lapOffDiag G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (isSymm_lapDiag G).sub (isSymm_lapOffDiag G)
  · rw [star_trivial, dotProduct_mulVec_lapDiag_sub_lapOffDiag]
    positivity

/-- Local $d \times d$ diagonal block of the splitting preconditioner $D_t$:
$D_t^{ii} = \nabla^2 f^i(x^i) + \left(\mu^{-1} \mathbf{1}_{i=l} + 2 \mu^{-1} \deg(i) +
\varepsilon\right) I_d$. -/
noncomputable def localDiagBlock {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    Matrix (Fin d) (Fin d) ℝ :=
  hessianMatrix (f i) (agentBlock x i) +
    ((if i = l then μ⁻¹ else 0) + 2 * μ⁻¹ * (G.degree i : ℝ) + ε) •
      (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional formula for `DNADMM.localDiagBlock`. -/
lemma localDiagBlock_def {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    localDiagBlock G l μ ε f x i =
      hessianMatrix (f i) (agentBlock x i) +
        ((if i = l then μ⁻¹ else 0) + 2 * μ⁻¹ * (G.degree i : ℝ) + ε) •
          (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Block-diagonal splitting preconditioner
$D_t = \nabla^2 F(x) + \mu^{-1}(e^l (e^l)^\top \otimes I_d) +
2\mu^{-1}(L_{\mathrm{dia}} \otimes I_d) + \varepsilon I_{nd}$. -/
noncomputable def diagSplitD {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  hessianMatrix (stackedSmoothCost f) x +
    μ⁻¹ • (Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1) ⊗ₖ
      (1 : Matrix (Fin d) (Fin d) ℝ)) +
    (2 * μ⁻¹) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
    ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)

/-- Definitional formula for `DNADMM.diagSplitD`. -/
lemma diagSplitD_def {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    diagSplitD G l μ ε f x =
      hessianMatrix (stackedSmoothCost f) x +
        μ⁻¹ • (Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (2 * μ⁻¹) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
        ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := rfl

/-- Entrywise block-diagonal identity for `diagSplitD`: the $(i, j)$ block equals
`localDiagBlock G l μ ε f x i` when $i = j$ and $0$ otherwise. -/
theorem diagSplitD_apply {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (p q : Fin n × Fin d) :
    diagSplitD G l μ ε f x p q =
      if p.1 = q.1 then localDiagBlock G l μ ε f x p.1 p.2 q.2 else 0 := by
  rw [diagSplitD_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hessianMatrix_stackedSmoothCost_apply hdiff hgrad]
  change (if p.1 = q.1 then hessianMatrix (f p.1) (agentBlock x p.1) p.2 q.2 else 0) +
      μ⁻¹ * (Matrix.vecMulVec (Pi.single l (1 : ℝ)) (Pi.single l 1) p.1 q.1 *
        if p.2 = q.2 then (1 : ℝ) else 0) +
      2 * μ⁻¹ * (lapDiag G p.1 q.1 * if p.2 = q.2 then (1 : ℝ) else 0) +
      ε * (if p = q then (1 : ℝ) else 0) =
      if p.1 = q.1 then localDiagBlock G l μ ε f x p.1 p.2 q.2 else 0
  by_cases hpq : p.1 = q.1
  · rcases p with ⟨i, a⟩
    rcases q with ⟨j, b⟩
    dsimp only at hpq
    subst hpq
    simp only [↓reduceIte, localDiagBlock_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.single_apply, lapDiag_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hil : i = l <;> simp [hil] <;> ring
    · have hneq : (i, a) ≠ (i, b) := fun h ↦ hab (Prod.ext_iff.mp h).2
      simp [hab, hneq]
  · rcases p with ⟨i, a⟩
    rcases q with ⟨j, b⟩
    dsimp only at hpq
    have hneq : (i, a) ≠ (j, b) := fun h ↦ hpq (Prod.ext_iff.mp h).1
    simp only [Matrix.vecMulVec_apply, Pi.single_apply, lapDiag_apply, hpq, ↓reduceIte, hneq,
      mul_zero, zero_mul, add_zero, zero_add]
    by_cases hil : i = l <;> by_cases hjl : j = l
    · exact absurd (hil.trans hjl.symm) hpq
    · simp [hil, hjl]
    · simp [hil, hjl]
    · simp [hil, hjl]

/-- Block-diagonal Euclidean action $(D_t v)^i = D_t^{ii} v^i$. -/
theorem agentBlock_toEuclideanLin_diagSplitD {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) (μ ε : ℝ) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x v : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (Matrix.toEuclideanLin (diagSplitD G l μ ε f x) v) i =
      Matrix.toEuclideanLin (localDiagBlock G l μ ε f x i) (agentBlock v i) := by
  ext a
  simp only [agentBlock_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [diagSplitD_apply G l μ ε hdiff hgrad]
    simp
  · intro j _ hji
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [diagSplitD_apply G l μ ε hdiff hgrad]
    simp [hji.symm]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Symmetry of each local diagonal block `localDiagBlock`. -/
theorem isSymm_localDiagBlock {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    (localDiagBlock G l μ ε f x i).IsSymm := by
  rw [localDiagBlock_def]
  exact (isSymm_hessianMatrix (hdiff i) ((hgrad i) (agentBlock x i))).add
    (Matrix.isSymm_one.smul _)

/-- Symmetry of the block-diagonal preconditioner `diagSplitD`. -/
theorem isSymm_diagSplitD {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (diagSplitD G l μ ε f x).IsSymm := by
  ext p q
  rw [Matrix.transpose_apply, diagSplitD_apply G l μ ε hdiff hgrad,
    diagSplitD_apply G l μ ε hdiff hgrad]
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    exact (isSymm_localDiagBlock G l μ ε hdiff hgrad x i).apply a b
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

private lemma degree_le_pred {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : (G.degree i : ℝ) ≤ (n : ℝ) - 1 := by
  have hsub : G.neighborFinset i ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset i j).mp hj).ne.symm, Finset.mem_univ j⟩
  have hcard := Finset.card_le_card hsub
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at *
  have herase : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hlt : G.degree i < n := by
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    rw [herase] at hcard
    exact Nat.lt_of_le_pred (Fin.pos i) hcard
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hlt)
  have hle : G.degree i ≤ n - 1 := Nat.le_pred_of_lt hlt
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  exact (Nat.cast_le.mpr hle).trans_eq hcast

/-- Two-sided Loewner bounds on each local diagonal block `localDiagBlock`:
$(m_f + \varepsilon) I_d \preceq D_t^{ii} \preceq \left(M_f + \varepsilon +
\frac{1 + 2(n - 1)}{\mu}\right) I_d$. -/
theorem localDiagBlock_bounds {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    (m_f + ε) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ localDiagBlock G l μ ε f x i ∧
      localDiagBlock G l μ ε f x i ≤
        (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  set α : ℝ := (if i = l then μ⁻¹ else 0) + 2 * μ⁻¹ * (G.degree i : ℝ) + ε
  have hα_lo : ε ≤ α := by
    have h1 : 0 ≤ if i = l then μ⁻¹ else 0 := by split_ifs <;> positivity
    have h2 : 0 ≤ 2 * μ⁻¹ * (G.degree i : ℝ) := by positivity
    dsimp only [α]
    linarith
  have hα_hi : α ≤ ε + (1 + 2 * ((n : ℝ) - 1)) / μ := by
    have h1 : (if i = l then μ⁻¹ else 0) ≤ μ⁻¹ := by
      split_ifs
      · exact le_rfl
      · exact inv_nonneg.mpr hμ.le
    have hdeg := degree_le_pred G i
    have h2 : 2 * μ⁻¹ * (G.degree i : ℝ) ≤ 2 * μ⁻¹ * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hdeg (by positivity)
    have h3 : μ⁻¹ + 2 * μ⁻¹ * ((n : ℝ) - 1) = (1 + 2 * ((n : ℝ) - 1)) / μ := by
      field_simp [hμ.ne']
    dsimp only [α]
    linarith
  obtain ⟨hlo, hhi⟩ := (hf.apply i).2.2.2.2 (agentBlock x i)
  refine ⟨?_, ?_⟩
  · rw [localDiagBlock_def, add_smul]
    refine add_le_add hlo ?_
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hα_lo)
  · rw [localDiagBlock_def]
    have h1 : hessianMatrix (f i) (agentBlock x i) + α • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
        M_f • (1 : Matrix (Fin d) (Fin d) ℝ) + α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [Matrix.le_iff]
      have hsub : M_f • (1 : Matrix (Fin d) (Fin d) ℝ) -
          hessianMatrix (f i) (agentBlock x i) =
          (M_f • (1 : Matrix (Fin d) (Fin d) ℝ) + α • (1 : Matrix (Fin d) (Fin d) ℝ)) -
            (hessianMatrix (f i) (agentBlock x i) + α • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        abel
      rw [← hsub]
      exact Matrix.le_iff.mp hhi
    have h2 : M_f • (1 : Matrix (Fin d) (Fin d) ℝ) + α • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
        M_f • (1 : Matrix (Fin d) (Fin d) ℝ) +
          (ε + (1 + 2 * ((n : ℝ) - 1)) / μ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [Matrix.le_iff]
      have hsub : (M_f • (1 : Matrix (Fin d) (Fin d) ℝ) +
            (ε + (1 + 2 * ((n : ℝ) - 1)) / μ) • (1 : Matrix (Fin d) (Fin d) ℝ)) -
          (M_f • (1 : Matrix (Fin d) (Fin d) ℝ) + α • (1 : Matrix (Fin d) (Fin d) ℝ)) =
          (ε + (1 + 2 * ((n : ℝ) - 1)) / μ - α) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [sub_smul]
        abel
      rw [hsub]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hα_hi)
    refine (h1.trans h2).trans_eq ?_
    rw [← add_smul]
    congr 1
    ring

/-- Positive definiteness of each local diagonal block `localDiagBlock`. -/
theorem posDef_localDiagBlock {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    (localDiagBlock G l μ ε f x i).PosDef := by
  have hpos : ((m_f + ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (add_pos_of_pos_of_nonneg hf.1 hε)
  have hsub : (localDiagBlock G l μ ε f x i -
      (m_f + ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.le_iff.mp (localDiagBlock_bounds G l hμ hf x i).1
  rw [show localDiagBlock G l μ ε f x i =
      (m_f + ε) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (localDiagBlock G l μ ε f x i -
          (m_f + ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) by abel]
  exact hpos.add_posSemidef hsub

private lemma le_diagSplitD_of_forall {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (hgrad : ∀ i : Fin n, Differentiable ℝ (∇ (f i)))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) {c₁ c₂ : ℝ}
    (hb : ∀ i : Fin n,
      c₁ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ localDiagBlock G l μ ε f x i ∧
        localDiagBlock G l μ ε f x i ≤ c₂ • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    c₁ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤ diagSplitD G l μ ε f x ∧
      diagSplitD G l μ ε f x ≤ c₂ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by
  have hsym : (diagSplitD G l μ ε f x).IsSymm := isSymm_diagSplitD G l μ ε hdiff hgrad x
  have hD_herm : (diagSplitD G l μ ε f x).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsym
  have hdot : ∀ v : Fin n × Fin d → ℝ,
      v ⬝ᵥ (diagSplitD G l μ ε f x *ᵥ v) =
        ∑ i : Fin n, (agentBlock (WithLp.toLp 2 v) i).ofLp ⬝ᵥ
          (localDiagBlock G l μ ε f x i *ᵥ (agentBlock (WithLp.toLp 2 v) i).ofLp) := by
    intro v
    have hinner : v ⬝ᵥ (diagSplitD G l μ ε f x *ᵥ v) =
        ⟪Matrix.toEuclideanLin (diagSplitD G l μ ε f x) (WithLp.toLp 2 v),
          WithLp.toLp 2 v⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    rw [hinner, inner_eq_sum_agentBlock]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [agentBlock_toEuclideanLin_diagSplitD G l μ ε hdiff hgrad]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  have hnorm : ∀ v : Fin n × Fin d → ℝ,
      v ⬝ᵥ v = ∑ i : Fin n,
        (agentBlock (WithLp.toLp 2 v) i).ofLp ⬝ᵥ (agentBlock (WithLp.toLp 2 v) i).ofLp := by
    intro v
    have hv := norm_sq_eq_sum_agentBlock (WithLp.toLp 2 v)
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hv
    simpa only [dotProduct, ← sq] using hv
  rw [Matrix.le_iff, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨⟨hD_herm.sub (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (by simp))), fun v ↦ ?_⟩,
    ⟨(Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (by simp))).sub hD_herm, fun v ↦ ?_⟩⟩
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot, hnorm, Finset.mul_sum, sub_nonneg]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hbi := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (Matrix.le_iff.mp (hb i).1)).2 (agentBlock (WithLp.toLp 2 v) i).ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hbi
    exact hbi
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot, hnorm, Finset.mul_sum, sub_nonneg]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hbi := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (Matrix.le_iff.mp (hb i).2)).2 (agentBlock (WithLp.toLp 2 v) i).ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hbi
    exact hbi

/-- Two-sided Loewner bounds on `diagSplitD`:
$(m_f + \varepsilon) I_{nd} \preceq D_t \preceq \left(M_f + \varepsilon +
\frac{1 + 2(n - 1)}{\mu}\right) I_{nd}$. -/
theorem diagSplitD_bounds {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤ diagSplitD G l μ ε f x ∧
      diagSplitD G l μ ε f x ≤
        (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) •
          (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :=
  le_diagSplitD_of_forall G l μ ε (fun i ↦ (hf.2.2 i).1) (fun i ↦ (hf.2.2 i).2.1) x
    (localDiagBlock_bounds G l hμ hf x)

/-- Strictly positive definiteness of `diagSplitD` under bounded Hessians, $0 < \mu$, and
$0 \le \varepsilon$. -/
theorem posDef_diagSplitD {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (diagSplitD G l μ ε f x).PosDef := by
  have hpos : ((m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (add_pos_of_pos_of_nonneg hf.1 hε)
  have hsub : (diagSplitD G l μ ε f x -
      (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)).PosSemidef :=
    Matrix.le_iff.mp (diagSplitD_bounds G l hμ hf x).1
  rw [show diagSplitD G l μ ε f x =
      (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) +
        (diagSplitD G l μ ε f x -
          (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) by abel]
  exact hpos.add_posSemidef hsub

/-- Blockwise inversion of `diagSplitD`: when every $f^i$ and $\nabla f^i$ is differentiable and
`diagSplitD` is positive definite, $(D_t^{-1} v)^i = (D_t^{ii})^{-1} v^i$. -/
theorem agentBlock_toEuclideanLin_inv_diagSplitD {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x v : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (Matrix.toEuclideanLin (diagSplitD G l μ ε f x)⁻¹ v) i =
      Matrix.toEuclideanLin (localDiagBlock G l μ ε f x i)⁻¹ (agentBlock v i) := by
  have hdiff : ∀ j : Fin n, Differentiable ℝ (f j) := fun j ↦ (hf.2.2 j).1
  have hgrad : ∀ j : Fin n, Differentiable ℝ (∇ (f j)) := fun j ↦ (hf.2.2 j).2.1
  set D := diagSplitD G l μ ε f x
  set Di := localDiagBlock G l μ ε f x i
  have hD_det : IsUnit D.det :=
    (Matrix.isUnit_iff_isUnit_det D).mp (posDef_diagSplitD G l hμ hε hf x).isUnit
  have hDi_det : IsUnit Di.det :=
    (Matrix.isUnit_iff_isUnit_det Di).mp (posDef_localDiagBlock G l hμ hε hf x i).isUnit
  have hD_mul : Matrix.toEuclideanLin D (Matrix.toEuclideanLin D⁻¹ v) = v := by
    ext p
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv D hD_det, Matrix.one_mulVec]
  have hblock := congrArg (fun u ↦ agentBlock u i) hD_mul
  rw [agentBlock_toEuclideanLin_diagSplitD G l μ ε hdiff hgrad] at hblock
  have hinv := congrArg (Matrix.toEuclideanLin Di⁻¹) hblock
  have hDi_cancel : Matrix.toEuclideanLin Di⁻¹
      (Matrix.toEuclideanLin Di (agentBlock (Matrix.toEuclideanLin D⁻¹ v) i)) =
      agentBlock (Matrix.toEuclideanLin D⁻¹ v) i := by
    ext a
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
    rw [Matrix.nonsing_inv_mul Di hDi_det, Matrix.one_mulVec]
  exact hDi_cancel.symm.trans hinv

/-- Off-diagonal coupling matrix
$N = \mu^{-1} \left((L_{\mathrm{dia}} - L_{\mathrm{off}}) \otimes I_d\right)$. -/
noncomputable def offDiagSplitN {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (μ : ℝ) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  μ⁻¹ • ((lapDiag G - lapOffDiag G) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional formula for `DNADMM.offDiagSplitN`. -/
lemma offDiagSplitN_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (μ : ℝ) :
    offDiagSplitN G d μ = μ⁻¹ • ((lapDiag G - lapOffDiag G) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  rfl

/-- Positive semidefiniteness of `offDiagSplitN G d μ` when $0 < \mu$. -/
theorem posSemidef_offDiagSplitN {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (offDiagSplitN G d μ).PosSemidef := by
  rw [offDiagSplitN_def]
  exact ((posSemidef_lapDiag_sub_lapOffDiag G).kronecker Matrix.PosSemidef.one).smul
    (inv_nonneg.mpr hμ.le)

/-- Neighbor-sum Euclidean action $(N u)^i = \mu^{-1} \sum_{j \in \mathcal{N}^i} (u^i + u^j)$. -/
theorem agentBlock_toEuclideanLin_offDiagSplitN {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : ℝ) (u : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (Matrix.toEuclideanLin (offDiagSplitN G d μ) u) i =
      μ⁻¹ • ∑ j ∈ G.neighborFinset i, (agentBlock u i + agentBlock u j) := by
  ext a
  simp only [offDiagSplitN_def, agentBlock_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
  have hsum :
      (∑ j ∈ G.neighborFinset i, (agentBlock u i + agentBlock u j)) a =
        ∑ j ∈ G.neighborFinset i, (u (i, a) + u (j, a)) := by
    let g : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ agentBlock u i + agentBlock u j
    change (∑ j ∈ G.neighborFinset i, g j).ofLp a = ∑ j ∈ G.neighborFinset i, (u (i, a) + u (j, a))
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  rw [hsum]
  change μ⁻¹ * (((lapDiag G - lapOffDiag G) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ u.ofLp) (i, a) =
    μ⁻¹ * ∑ j ∈ G.neighborFinset i, (u.ofLp (i, a) + u.ofLp (j, a))
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.sub_apply, lapDiag_apply, lapOffDiag_apply, Matrix.one_apply]
  have hinner : ∀ j : Fin n,
      (∑ b : Fin d,
        (((if i = j then (G.degree i : ℝ) else 0) - (if G.Adj i j then (-1 : ℝ) else 0)) *
          (if a = b then (1 : ℝ) else 0)) * u.ofLp (j, b)) =
        ((if i = j then (G.degree i : ℝ) else 0) + (if G.Adj i j then (1 : ℝ) else 0)) *
          u.ofLp (j, a) := by
    intro j
    rw [Finset.sum_eq_single a]
    · by_cases h1 : i = j <;> by_cases h2 : G.Adj i j <;> simp [h1, h2]
    · intro b _ hba; simp [Ne.symm hba]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  simp_rw [hinner, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin n, (if i = j then (G.degree i : ℝ) else 0) * u.ofLp (j, a)) =
      ∑ j ∈ G.neighborFinset i, u.ofLp (i, a) := by
    rw [Finset.sum_eq_single i]
    · simp [SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    · intro j _ hji; simp [hji.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have h2 : (∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * u.ofLp (j, a)) =
      ∑ j ∈ G.neighborFinset i, u.ofLp (j, a) := by
    calc
      (∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * u.ofLp (j, a))
          = ∑ j : Fin n, if G.Adj i j then u.ofLp (j, a) else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      _ = ∑ j ∈ Finset.univ with G.Adj i j, u.ofLp (j, a) := by
            rw [← Finset.sum_filter]
      _ = ∑ j ∈ G.neighborFinset i, u.ofLp (j, a) := by
            refine Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
  rw [h1, h2, ← Finset.sum_add_distrib]

/-- **Exact Hessian splitting** $H_t = D_t - N$ for any graph orientation `(src, tgt)` of `G`. -/
theorem hessianH_eq_diagSplitD_sub_offDiagSplitN {n m d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    hessianH src tgt l μ ε f x = diagSplitD G l μ ε f x - offDiagSplitN G d μ := by
  rw [hessianH_eq_lapMatrix h l μ ε f x, diagSplitD_def, offDiagSplitN_def,
    lapMatrix_eq_lapDiag_add_lapOffDiag, Matrix.add_kronecker, Matrix.add_kronecker, smul_add,
    smul_add]
  have hsub_kr : (lapDiag G - lapOffDiag G) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) =
      lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) -
        lapOffDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [sub_eq_add_neg, Matrix.add_kronecker,
      show -lapOffDiag G = (-1 : ℝ) • lapOffDiag G by simp, Matrix.smul_kronecker, neg_smul,
      one_smul, ← sub_eq_add_neg]
  have hsplit : (2 * μ⁻¹) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) -
      μ⁻¹ • ((lapDiag G - lapOffDiag G) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      μ⁻¹ • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
        μ⁻¹ • (lapOffDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [hsub_kr, smul_sub, two_mul, add_smul]
    abel
  calc
    hessianMatrix (stackedSmoothCost f) x +
        (μ⁻¹ • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
          μ⁻¹ • (lapOffDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
          μ⁻¹ • (Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℝ))) +
        ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
        = hessianMatrix (stackedSmoothCost f) x +
            μ⁻¹ • (Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1) ⊗ₖ
              (1 : Matrix (Fin d) (Fin d) ℝ)) +
            (μ⁻¹ • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
              μ⁻¹ • (lapOffDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) +
            ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by abel
    _ = hessianMatrix (stackedSmoothCost f) x +
          μ⁻¹ • (Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℝ)) +
          ((2 * μ⁻¹) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) -
            μ⁻¹ • ((lapDiag G - lapOffDiag G) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) +
          ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by rw [← hsplit]
    _ = _ := by abel

end MatrixSplitting

end Papers.arxiv_2109_14243
