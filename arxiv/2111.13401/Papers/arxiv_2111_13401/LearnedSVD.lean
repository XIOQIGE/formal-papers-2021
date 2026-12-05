module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Benfenati, Giuseppe Bisazza, Paola Causin, "A Learned-SVD approach for Regularization
in Diffuse Optical Tomography", arXiv:2111.13401 (v2), https://arxiv.org/abs/2111.13401. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import PaperLib.Statistics.HighDimensional.RestrictedIsometry

/-!
# Learned-SVD Regularization Architecture, Spectral Filtering, and Neural Realization

This module formalizes the Learned-SVD regularization framework for discrete inverse problems in
Diffuse Optical Tomography from `arXiv:2111.13401v2`:

1. **Tikhonov and truncated-SVD spectral filtering**: `tikhonovFilter`, `tsvdFilter`,
   `tikhonovObj`, `svdFilteredSol`, `svdFilteredSol_eq_mulVec`, normal equation, quadratic excess,
   unique global minimization, SVD-choice invariance, $\ell_2$ stability, and TSVD range inversion.
2. **Abstract and linear Learned-SVD architectures**: `LearnedSVD`, `linearLearnedSVD`, Tikhonov
   optimality equivalence, orthogonal-projector idempotence and range preservation, full-rank
   inversion, diagram-label counterexample (`erratum_lsvd_diagram_S_not_inverse`), and general
   Lipschitz reconstruction error decomposition (`LearnedSVD.dist_reconstruct_le`).
3. **Feedforward neural-network instantiation**: `tanhLayer`, `sigmoidLayer`, `TanhMLP`, `7`-layer
   bridge architecture (`neuralLearnedSVD`), continuity, strict `(-1, 1)` and `(0, 1)` coordinate
   bounds, explicit Lipschitz bounds, and a non-degenerate `4 → 2 → 2 → 3` witness
   (`witnessNeuralLearnedSVD`, `witnessNeuralLearnedSVD_properties`).

## Main declarations

* Spectral filtering: `tikhonovFilter`, `tsvdFilter`, `tikhonovObj`, `svdFilteredSol`,
  `svdFilteredSol_eq_mulVec`, `tikhonov_normal_eq_svdFilteredSol`,
  `tikhonovObj_sub_svdFilteredSol`, `isMin_tikhonovObj_svdFilteredSol`,
  `existsUnique_isMin_tikhonovObj`, `svdFilteredSol_tikhonovFilter_eq_of_isCompactSVD`,
  `vecL2NormSq_svdFilteredSol_tikhonovFilter_le`,
  `vecL2NormSq_svdFilteredSol_tikhonovFilter_sub_le`,
  `vecL2NormSq_svdFilteredSol_tsvdFilter_le`, `mulVec_svdFilteredSol_tsvdFilter_mulVec`.
* Learned-SVD architectures: `LearnedSVD`, `linearLearnedSVD`,
  `linearLearnedSVD_reconstruct_eq_svdFilteredSol`, `isMin_tikhonovObj_linearLearnedSVD`,
  `linearLearnedSVD_reconstructY_idem`, `linearLearnedSVD_reconstructY_mulVec`,
  `linearLearnedSVD_reconstructMu_idem`, `linearLearnedSVD_reconstruct_mulVec_eq_self`,
  `erratum_lsvd_diagram_S_not_inverse`, `LearnedSVD.dist_reconstruct_le`,
  `LearnedSVD.reconstruct_eq_of_dist_eq_zero`.
* Neural realization: `tanhLayer`, `sigmoidLayer`, `TanhMLP`, `neuralLearnedSVD`,
  `continuous_neuralLearnedSVD_reconstruct`, `neuralLearnedSVD_reconstruct_mem_Ioo`,
  `neuralLearnedSVD_dist_reconstruct_le`, `witnessNeuralLearnedSVD`,
  `witnessNeuralLearnedSVD_properties`.

## Source correspondence

References to `arXiv:2111.13401v2`:
* `variational.tex` (``) and `lSVD.tex` (``, Remark 2):
  `tikhonovFilter`, `tikhonovObj`, `svdFilteredSol`, `tsvdFilter`,
  `tikhonov_normal_eq_svdFilteredSol`, `tikhonovObj_sub_svdFilteredSol`,
  `isMin_tikhonovObj_svdFilteredSol`, `existsUnique_isMin_tikhonovObj`,
  `svdFilteredSol_tikhonovFilter_eq_of_isCompactSVD`,
  `vecL2NormSq_svdFilteredSol_tikhonovFilter_le`.
* `lSVD.tex` (``, lines 27–54, ``, Remark 3):
  `LearnedSVD`, `linearLearnedSVD`, `linearLearnedSVD_reconstruct_eq_svdFilteredSol`,
  `isMin_tikhonovObj_linearLearnedSVD`, `linearLearnedSVD_reconstruct_mulVec_eq_self`,
  `erratum_lsvd_diagram_S_not_inverse`, `LearnedSVD.dist_reconstruct_le`.
* `numexp.tex` (Section 5.2, lines 58–70): `tanhLayer`, `sigmoidLayer`, `TanhMLP`,
  `neuralLearnedSVD`, `witnessNeuralLearnedSVD`.

## Formalization Notes

* In `lSVD.tex` (`arXiv:2111.13401v2`, line 51, `\eqref{eq:lSVDstruct}`), the swap label on
  $\Sigma : \mathbf{z}_y \to \mathbf{z}_\mu$ reads $\mathbf{S}$ rather than $\mathbf{S}^{-1}$ (cf.
  lines 19 and 42; `erratum_lsvd_diagram_S_not_inverse`), and line 33 writes
  $\phi_d^\mu(\boldsymbol{\mu}_a)$ for $\phi_d^\mu(\mathbf{z}_\mu)$ (line 52).
-/

@[expose] public section

open scoped Matrix NNReal Topology

namespace Matrix
export PaperLib.Matrix (vecL2NormSq vecL2NormSq_add vecL2NormSq_def vecL2NormSq_eq_zero_iff
  vecL2NormSq_nonneg)
end Matrix

namespace DiffuseOpticalTomography

/-! ### 1. Tikhonov Spectral Filter, Truncated SVD, and Quadratic Variational Optimality -/

section TikhonovAndTSVD

private lemma dotProduct_mulVec_eq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (y : Fin m → ℝ) : dotProduct (A *ᵥ u) y = dotProduct u (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

private lemma smul_one_mulVec {n : ℕ} (α : ℝ) (v : Fin n → ℝ) :
    (α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = α • v := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Tikhonov spectral filter $f_\alpha(\sigma) = \sigma / (\sigma^2 + \alpha)$. -/
noncomputable def tikhonovFilter (α σ : ℝ) : ℝ := σ / (σ ^ 2 + α)

/-- Definitional expansion of `tikhonovFilter`. -/
theorem tikhonovFilter_def (α σ : ℝ) : tikhonovFilter α σ = σ / (σ ^ 2 + α) := rfl
@[simp, grind =] theorem tikhonovFilter_zero (α : ℝ) : tikhonovFilter α 0 = 0 := by
  simp [tikhonovFilter_def]

/-- For $\alpha \ge 0$ and $\sigma > 0$, $f_\alpha(\sigma)$ is strictly positive. -/
theorem tikhonovFilter_pos {α σ : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) : 0 < tikhonovFilter α σ := by
  rw [tikhonovFilter_def]; exact div_pos hσ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) hα)

/-- Universal quadratic AM-GM bound $f_\alpha(\sigma)^2 \le (4\alpha)^{-1}$ for $\alpha > 0$. -/
theorem sq_tikhonovFilter_le {α : ℝ} (hα : 0 < α) (σ : ℝ) :
    (tikhonovFilter α σ) ^ 2 ≤ (4 * α)⁻¹ := by
  rw [tikhonovFilter_def, div_pow, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (σ ^ 2 - α)]

/-- Universal AM-GM bound $|f_\alpha(\sigma)| \le (2\sqrt{\alpha})^{-1}$ for $\alpha > 0$. -/
theorem abs_tikhonovFilter_le {α : ℝ} (hα : 0 < α) (σ : ℝ) :
    |tikhonovFilter α σ| ≤ (2 * Real.sqrt α)⁻¹ := by
  have hsq : ((2 * Real.sqrt α)⁻¹) ^ 2 = (4 * α)⁻¹ := by
    rw [inv_pow, mul_pow, Real.sq_sqrt hα.le]; ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq ▸ sq_tikhonovFilter_le hα σ) (by positivity))

/-- Sharpness of the AM-GM bound at $\sigma = \sqrt{\alpha}$ ($\alpha > 0$). -/
theorem tikhonovFilter_sqrt {α : ℝ} (hα : 0 < α) :
    tikhonovFilter α (Real.sqrt α) = (2 * Real.sqrt α)⁻¹ := by
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [tikhonovFilter_def, Real.sq_sqrt hα.le,
    show α + α = 2 * Real.sqrt α ^ 2 by rw [Real.sq_sqrt hα.le]; ring]
  field_simp [hs.ne']

/-- Pointwise limit $\lim_{\alpha \to 0^+} f_\alpha(\sigma) = \sigma^{-1}$ for $\sigma \ne 0$. -/
theorem tendsto_tikhonovFilter_nhdsWithin_zero {σ : ℝ} (hσ : σ ≠ 0) :
    Filter.Tendsto (fun α ↦ tikhonovFilter α σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds σ⁻¹) := by
  have hval : σ / (σ ^ 2 + 0) = σ⁻¹ := by
    rw [add_zero, sq, div_mul_eq_div_div, div_self hσ, one_div]
  have hcont : ContinuousAt (fun α : ℝ ↦ σ / (σ ^ 2 + α)) 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simp [pow_ne_zero 2 hσ])
  exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Quadratic Tikhonov objective $\frac{1}{2}\|J x - y\|_2^2 + \frac{\alpha}{2}\|x\|_2^2$. -/
noncomputable def tikhonovObj {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.vecL2NormSq (J *ᵥ x - y) + (α / 2) * Matrix.vecL2NormSq x

/-- Definitional expansion of `tikhonovObj`. -/
theorem tikhonovObj_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) :
    tikhonovObj J α y x =
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (J *ᵥ x - y) + (α / 2) * Matrix.vecL2NormSq x := rfl

/-- For $\alpha \ge 0$, the Tikhonov objective is everywhere nonnegative. -/
theorem tikhonovObj_nonneg {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {α : ℝ} (hα : 0 ≤ α)
    (y : Fin m → ℝ) (x : Fin n → ℝ) : 0 ≤ tikhonovObj J α y x :=
  add_nonneg (mul_nonneg (by norm_num) (Matrix.vecL2NormSq_nonneg _))
    (mul_nonneg (div_nonneg hα zero_le_two) (Matrix.vecL2NormSq_nonneg _))

/-- Spectral SVD-filtered solution $\sum_{k=1}^r f(\sigma_k) \langle u_k, y \rangle v_k$. -/
noncomputable def svdFilteredSol {m n r : ℕ} (D : Matrix.CompactSVD m n r) (f : ℝ → ℝ)
    (y : Fin m → ℝ) : Fin n → ℝ :=
  ∑ k : Fin r, (f (D.s k) * dotProduct (fun i ↦ D.U i k) y) • (fun j ↦ D.V j k)

/-- Definitional expansion of `svdFilteredSol`. -/
theorem svdFilteredSol_def {m n r : ℕ} (D : Matrix.CompactSVD m n r) (f : ℝ → ℝ)
    (y : Fin m → ℝ) :
    svdFilteredSol D f y =
      ∑ k : Fin r, (f (D.s k) * dotProduct (fun i ↦ D.U i k) y) • (fun j ↦ D.V j k) := rfl
@[simp, grind =] theorem svdFilteredSol_apply {m n r : ℕ} (D : Matrix.CompactSVD m n r)
    (f : ℝ → ℝ) (y : Fin m → ℝ) (j : Fin n) :
    svdFilteredSol D f y j =
      ∑ k : Fin r, f (D.s k) * dotProduct (fun i ↦ D.U i k) y * D.V j k := by
  simp [svdFilteredSol_def, Finset.sum_apply, smul_eq_mul]

/-- Matrix-vector factorization `svdFilteredSol D f y = (V * diag(f ∘ s) * Uᵀ) *ᵥ y`. -/
theorem svdFilteredSol_eq_mulVec {m n r : ℕ} (D : Matrix.CompactSVD m n r) (f : ℝ → ℝ)
    (y : Fin m → ℝ) :
    svdFilteredSol D f y = (D.V * Matrix.diagonal (fun k ↦ f (D.s k)) * D.Uᵀ) *ᵥ y := by
  ext j; rw [svdFilteredSol_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change _ = ∑ k : Fin r, D.V j k * (Matrix.diagonal (fun k ↦ f (D.s k)) *ᵥ (D.Uᵀ *ᵥ y)) k
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_diagonal]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; ring

/-- Subtraction linearity of `svdFilteredSol D f` in the data vector $y$. -/
theorem svdFilteredSol_sub {m n r : ℕ} (D : Matrix.CompactSVD m n r) (f : ℝ → ℝ)
    (y₁ y₂ : Fin m → ℝ) :
    svdFilteredSol D f (y₁ - y₂) = svdFilteredSol D f y₁ - svdFilteredSol D f y₂ := by
  rw [svdFilteredSol_eq_mulVec, svdFilteredSol_eq_mulVec, svdFilteredSol_eq_mulVec,
    Matrix.mulVec_sub]

section CompactSVDOp

variable {m n r : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n r}

private lemma mulVec_V_of_isCompactSVD (hD : D.IsCompactSVD J) (w : Fin r → ℝ) :
    J *ᵥ (D.V *ᵥ w) = D.U *ᵥ (Matrix.diagonal D.s *ᵥ w) := by
  obtain ⟨_, hV, _, hJ⟩ := (Matrix.CompactSVD.isCompactSVD_iff D J).mp hD
  rw [hJ, D.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec w D.Vᵀ D.V, hV, Matrix.one_mulVec]

private lemma transpose_mulVec_U_of_isCompactSVD (hD : D.IsCompactSVD J) (z : Fin r → ℝ) :
    Jᵀ *ᵥ (D.U *ᵥ z) = D.V *ᵥ (Matrix.diagonal D.s *ᵥ z) := by
  obtain ⟨hU, _, _, hJ⟩ := (Matrix.CompactSVD.isCompactSVD_iff D J).mp hD
  have hJt : Jᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
    rw [hJ, D.eval_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hJt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec z D.Uᵀ D.U, hU, Matrix.one_mulVec]

/-- **Tikhonov normal equation via compact SVD**: $(J^\top J + \alpha I_n) x^* = J^\top y$ at
$x^* = \mathrm{svdFilteredSol}(D, f_\alpha, y)$ for $\alpha > 0$. -/
theorem tikhonov_normal_eq_svdFilteredSol (hD : D.IsCompactSVD J) {α : ℝ} (hα : 0 < α)
    (y : Fin m → ℝ) :
    (Jᵀ * J + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ svdFilteredSol D (tikhonovFilter α) y =
      Jᵀ *ᵥ y := by
  obtain ⟨_, _, _, hJ⟩ := (Matrix.CompactSVD.isCompactSVD_iff D J).mp hD
  have hJt : Jᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
    rw [hJ, D.eval_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  let z : Fin r → ℝ := D.Uᵀ *ᵥ y
  let w : Fin r → ℝ := Matrix.diagonal (fun k ↦ tikhonovFilter α (D.s k)) *ᵥ z
  have hx : svdFilteredSol D (tikhonovFilter α) y = D.V *ᵥ w := by
    rw [svdFilteredSol_eq_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hx, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, mulVec_V_of_isCompactSVD hD,
    transpose_mulVec_U_of_isCompactSVD hD, smul_one_mulVec, ← Matrix.mulVec_smul,
    ← Matrix.mulVec_add, hJt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1; ext k
  simp only [w, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
    tikhonovFilter_def]
  have hden : D.s k ^ 2 + α ≠ 0 := by positivity
  field_simp [hden]

/-- **Exact quadratic excess identity**: around $x^* = \mathrm{svdFilteredSol}(D, f_\alpha, y)$,
$\mathcal{J}_\alpha(x) - \mathcal{J}_\alpha(x^*) = \frac{1}{2}\|J(x - x^*)\|_2^2 +
\frac{\alpha}{2}\|x - x^*\|_2^2$. -/
theorem tikhonovObj_sub_svdFilteredSol (hD : D.IsCompactSVD J) {α : ℝ} (hα : 0 < α)
    (y : Fin m → ℝ) (x : Fin n → ℝ) :
    tikhonovObj J α y x - tikhonovObj J α y (svdFilteredSol D (tikhonovFilter α) y) =
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (J *ᵥ (x - svdFilteredSol D (tikhonovFilter α) y)) +
        (α / 2) * Matrix.vecL2NormSq (x - svdFilteredSol D (tikhonovFilter α) y) := by
  let xStar := svdFilteredSol D (tikhonovFilter α) y
  let d := x - xStar
  have hx : x = xStar + d := (add_sub_cancel xStar x).symm
  have hJx : J *ᵥ x - y = (J *ᵥ xStar - y) + J *ᵥ d := by rw [hx, Matrix.mulVec_add]; abel
  have hnorm := tikhonov_normal_eq_svdFilteredSol hD hα y
  have hcross : dotProduct (J *ᵥ xStar - y) (J *ᵥ d) + α * dotProduct xStar d = 0 := by
    have h1 : dotProduct (J *ᵥ xStar - y) (J *ᵥ d) =
        dotProduct ((Jᵀ * J) *ᵥ xStar - Jᵀ *ᵥ y) d := by
      rw [dotProduct_comm, dotProduct_mulVec_eq_transpose, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, dotProduct_comm]
    have h2 : α * dotProduct xStar d =
        dotProduct ((α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ xStar) d := by
      rw [smul_one_mulVec, smul_dotProduct, smul_eq_mul]
    have hzero : (Jᵀ * J) *ᵥ xStar - Jᵀ *ᵥ y +
        (α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ xStar = 0 := by
      rw [sub_add_eq_add_sub, ← Matrix.add_mulVec, hnorm, sub_self]
    rw [h1, h2, ← add_dotProduct, hzero, zero_dotProduct]
  change tikhonovObj J α y x - tikhonovObj J α y xStar =
    (1 / 2 : ℝ) * Matrix.vecL2NormSq (J *ᵥ d) + (α / 2) * Matrix.vecL2NormSq d
  rw [tikhonovObj_def, tikhonovObj_def, hJx, Matrix.vecL2NormSq_add,
    show Matrix.vecL2NormSq x = Matrix.vecL2NormSq (xStar + d) from congrArg _ hx,
    Matrix.vecL2NormSq_add]
  linarith

/-- Global minimization of `tikhonovObj J α y` by `svdFilteredSol D (tikhonovFilter α) y`. -/
theorem isMin_tikhonovObj_svdFilteredSol (hD : D.IsCompactSVD J) {α : ℝ} (hα : 0 < α)
    (y : Fin m → ℝ) :
    IsMinOn (tikhonovObj J α y) Set.univ (svdFilteredSol D (tikhonovFilter α) y) := by
  rw [isMinOn_univ_iff]; intro x
  have hex := tikhonovObj_sub_svdFilteredSol hD hα y x
  have hnn : 0 ≤ (1 / 2 : ℝ) *
      Matrix.vecL2NormSq (J *ᵥ (x - svdFilteredSol D (tikhonovFilter α) y)) +
      (α / 2) * Matrix.vecL2NormSq (x - svdFilteredSol D (tikhonovFilter α) y) :=
    add_nonneg (mul_nonneg (by norm_num) (Matrix.vecL2NormSq_nonneg _))
      (mul_nonneg (by positivity) (Matrix.vecL2NormSq_nonneg _))
  linarith

/-- Exact global-minimizer characterization for `tikhonovObj J α y` ($\alpha > 0$). -/
theorem isMinOn_tikhonovObj_iff (hD : D.IsCompactSVD J) {α : ℝ} (hα : 0 < α)
    (y : Fin m → ℝ) (x : Fin n → ℝ) :
    IsMinOn (tikhonovObj J α y) Set.univ x ↔ x = svdFilteredSol D (tikhonovFilter α) y := by
  refine ⟨fun hmin ↦ ?_, fun hx ↦ hx ▸ isMin_tikhonovObj_svdFilteredSol hD hα y⟩
  have hle : tikhonovObj J α y x ≤ tikhonovObj J α y (svdFilteredSol D (tikhonovFilter α) y) :=
    isMinOn_univ_iff.mp hmin _
  have hex := tikhonovObj_sub_svdFilteredSol hD hα y x
  have hJnn : 0 ≤ (1 / 2 : ℝ) *
      Matrix.vecL2NormSq (J *ᵥ (x - svdFilteredSol D (tikhonovFilter α) y)) :=
    mul_nonneg (by norm_num) (Matrix.vecL2NormSq_nonneg _)
  have hxle : (α / 2) * Matrix.vecL2NormSq (x - svdFilteredSol D (tikhonovFilter α) y) ≤ 0 := by
    linarith
  have hx0 : Matrix.vecL2NormSq (x - svdFilteredSol D (tikhonovFilter α) y) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hxle (by positivity)) (Matrix.vecL2NormSq_nonneg _)
  exact sub_eq_zero.mp (Matrix.vecL2NormSq_eq_zero_iff.mp hx0)

/-- Spectral Parseval identity for `svdFilteredSol` when $D.V$ has orthonormal columns. -/
theorem vecL2NormSq_svdFilteredSol (hV : D.V.IsOrthonormalCols) (f : ℝ → ℝ) (y : Fin m → ℝ) :
    Matrix.vecL2NormSq (svdFilteredSol D f y) =
      ∑ k : Fin r, (f (D.s k)) ^ 2 * (dotProduct (fun i ↦ D.U i k) y) ^ 2 := by
  rw [svdFilteredSol_eq_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hV.vecL2NormSq_mulVec, Matrix.vecL2NormSq_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Matrix.mulVec_diagonal, mul_pow]; rfl

/-- General spectral filter $\ell_2$ stability bound $\|\mathrm{svdFilteredSol}(D, f, y)\|_2^2 \le
M \|y\|_2^2$ when $f(\sigma_k)^2 \le M$ ($M \ge 0$). -/
theorem vecL2NormSq_svdFilteredSol_le (hU : D.U.IsOrthonormalCols) (hV : D.V.IsOrthonormalCols)
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ k : Fin r, (f (D.s k)) ^ 2 ≤ M) (y : Fin m → ℝ) :
    Matrix.vecL2NormSq (svdFilteredSol D f y) ≤ M * Matrix.vecL2NormSq y := by
  rw [vecL2NormSq_svdFilteredSol hV]
  calc
    ∑ k : Fin r, (f (D.s k)) ^ 2 * (dotProduct (fun i ↦ D.U i k) y) ^ 2
        ≤ ∑ k : Fin r, M * ((D.Uᵀ *ᵥ y) k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hf k) (sq_nonneg _)
    _ = M * Matrix.vecL2NormSq (D.Uᵀ *ᵥ y) := by rw [← Finset.mul_sum, Matrix.vecL2NormSq_def]
    _ ≤ M * Matrix.vecL2NormSq y :=
          mul_le_mul_of_nonneg_left (hU.vecL2NormSq_transpose_mulVec_le y) hM

/-- **Universal Tikhonov $\ell_2$ stability bound**:
$\|\mathrm{svdFilteredSol}(D, f_\alpha, y)\|_2^2 \le (4\alpha)^{-1} \|y\|_2^2$ for $\alpha > 0$. -/
theorem vecL2NormSq_svdFilteredSol_tikhonovFilter_le (hD : D.IsCompactSVD J) {α : ℝ} (hα : 0 < α)
    (y : Fin m → ℝ) :
    Matrix.vecL2NormSq (svdFilteredSol D (tikhonovFilter α) y) ≤
      (4 * α)⁻¹ * Matrix.vecL2NormSq y := by
  obtain ⟨hU, hV, _, _⟩ := (Matrix.CompactSVD.isCompactSVD_def D J).mp hD
  exact vecL2NormSq_svdFilteredSol_le hU hV (by positivity)
    (fun k ↦ sq_tikhonovFilter_le hα (D.s k)) y

/-- **Noise-perturbation Lipschitz stability for Tikhonov SVD filtering** ($\alpha > 0$). -/
theorem vecL2NormSq_svdFilteredSol_tikhonovFilter_sub_le (hD : D.IsCompactSVD J)
    {α : ℝ} (hα : 0 < α) (y₁ y₂ : Fin m → ℝ) :
    Matrix.vecL2NormSq
        (svdFilteredSol D (tikhonovFilter α) y₁ - svdFilteredSol D (tikhonovFilter α) y₂) ≤
      (4 * α)⁻¹ * Matrix.vecL2NormSq (y₁ - y₂) := by
  rw [← svdFilteredSol_sub]; exact vecL2NormSq_svdFilteredSol_tikhonovFilter_le hD hα (y₁ - y₂)

end CompactSVDOp

/-- **Existence and uniqueness of the Tikhonov minimizer** for every $J$, $\alpha > 0$, and $y$. -/
theorem existsUnique_isMin_tikhonovObj {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {α : ℝ}
    (hα : 0 < α) (y : Fin m → ℝ) :
    ∃! xStar : Fin n → ℝ, IsMinOn (tikhonovObj J α y) Set.univ xStar := by
  have hD := (Matrix.isOrderedThinSVD_canonicalThinSVD J).1
  exact ⟨svdFilteredSol (Matrix.canonicalThinSVD J) (tikhonovFilter α) y,
    isMin_tikhonovObj_svdFilteredSol hD hα y, fun x hx ↦ (isMinOn_tikhonovObj_iff hD hα y x).mp hx⟩

/-- **SVD-choice invariance**: any two compact SVDs of $J$ yield identical Tikhonov solutions. -/
theorem svdFilteredSol_tikhonovFilter_eq_of_isCompactSVD {m n r₁ r₂ : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} {D₁ : Matrix.CompactSVD m n r₁}
    {D₂ : Matrix.CompactSVD m n r₂} (hD₁ : D₁.IsCompactSVD J) (hD₂ : D₂.IsCompactSVD J)
    {α : ℝ} (hα : 0 < α) (y : Fin m → ℝ) :
    svdFilteredSol D₁ (tikhonovFilter α) y = svdFilteredSol D₂ (tikhonovFilter α) y :=
  (isMinOn_tikhonovObj_iff hD₂ hα y _).mp (isMin_tikhonovObj_svdFilteredSol hD₁ hα y)

/-- Truncated SVD spectral filter $f_\tau(\sigma) = \sigma^{-1} \mathbf{1}_{\sigma \ge \tau,\,
\sigma > 0}$. -/
noncomputable def tsvdFilter (τ σ : ℝ) : ℝ := if τ ≤ σ ∧ 0 < σ then σ⁻¹ else 0

/-- Definitional expansion of `tsvdFilter`. -/
theorem tsvdFilter_def (τ σ : ℝ) : tsvdFilter τ σ = if τ ≤ σ ∧ 0 < σ then σ⁻¹ else 0 := rfl
@[simp, grind =] theorem tsvdFilter_zero_right (τ : ℝ) : tsvdFilter τ 0 = 0 := by
  simp [tsvdFilter_def]

/-- For $\tau > 0$, $f_\tau(\sigma)^2 \le (\tau^2)^{-1}$ for all $\sigma \in \mathbb{R}$. -/
theorem sq_tsvdFilter_le {τ : ℝ} (hτ : 0 < τ) (σ : ℝ) : (tsvdFilter τ σ) ^ 2 ≤ (τ ^ 2)⁻¹ := by
  rw [tsvdFilter_def]; split_ifs with h
  · rw [inv_pow, inv_le_inv₀ (sq_pos_of_pos h.2) (sq_pos_of_pos hτ)]
    exact pow_le_pow_left₀ hτ.le h.1 2
  · rw [zero_pow two_ne_zero]; positivity

/-- **Truncated-SVD $\ell_2$ stability bound**:
$\|\mathrm{svdFilteredSol}(D, \mathrm{tsvdFilter}\,\tau, y)\|_2^2 \le (\tau^2)^{-1} \|y\|_2^2$. -/
theorem vecL2NormSq_svdFilteredSol_tsvdFilter_le {m n r : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n r} (hD : D.IsCompactSVD J) {τ : ℝ} (hτ : 0 < τ)
    (y : Fin m → ℝ) :
    Matrix.vecL2NormSq (svdFilteredSol D (tsvdFilter τ) y) ≤
      (τ ^ 2)⁻¹ * Matrix.vecL2NormSq y := by
  obtain ⟨hU, hV, _, _⟩ := (Matrix.CompactSVD.isCompactSVD_def D J).mp hD
  exact vecL2NormSq_svdFilteredSol_le hU hV (by positivity)
    (fun k ↦ sq_tsvdFilter_le hτ (D.s k)) y

/-- **Exact range inversion for truncated SVD** when every nonzero singular value satisfies
$\tau \le \sigma_k$. -/
theorem mulVec_svdFilteredSol_tsvdFilter_mulVec {m n r : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n r} (hD : D.IsCompactSVD J) {τ : ℝ}
    (hτ_gap : ∀ k : Fin r, D.s k ≠ 0 → τ ≤ D.s k) (x : Fin n → ℝ) :
    J *ᵥ svdFilteredSol D (tsvdFilter τ) (J *ᵥ x) = J *ᵥ x := by
  obtain ⟨hU, _, hs, hJ⟩ := (Matrix.CompactSVD.isCompactSVD_iff D J).mp hD
  have hUtJ : D.Uᵀ *ᵥ (J *ᵥ x) = Matrix.diagonal D.s *ᵥ (D.Vᵀ *ᵥ x) := by
    rw [hJ, D.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec (Matrix.diagonal D.s *ᵥ (D.Vᵀ *ᵥ x)) D.Uᵀ D.U, hU, Matrix.one_mulVec]
  rw [svdFilteredSol_eq_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUtJ,
    mulVec_V_of_isCompactSVD hD,
    show J *ᵥ x = D.U *ᵥ (Matrix.diagonal D.s *ᵥ (D.Vᵀ *ᵥ x)) by
      rw [hJ, D.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]]
  congr 1; ext k; simp only [Matrix.mulVec_diagonal, tsvdFilter_def]
  by_cases hk : D.s k = 0
  · simp [hk]
  · have hcond : τ ≤ D.s k ∧ 0 < D.s k := ⟨hτ_gap k hk, lt_of_le_of_ne (hs k) (Ne.symm hk)⟩
    simp only [hcond, and_self, ↓reduceIte]; field_simp [hk]

end TikhonovAndTSVD

/-! ### 2. Generalized Learned-SVD Architecture, Linear Realization, and Error Decomposition -/

section LearnedSVDArchitecture

/-- Generalized Learned-SVD architecture coupling a data autoencoder `(encY, decY)`, a signal
autoencoder `(encMu, decMu)`, and a latent bridging operator `bridge`. -/
@[ext]
structure LearnedSVD (DataSpace LatentY LatentMu SignalSpace : Type*) where
  /-- Data encoder $\phi_e^y : \mathrm{DataSpace} \to \mathrm{LatentY}$. -/
  encY : DataSpace → LatentY
  /-- Data decoder $\phi_d^y : \mathrm{LatentY} \to \mathrm{DataSpace}$. -/
  decY : LatentY → DataSpace
  /-- Signal encoder $\phi_e^\mu : \mathrm{SignalSpace} \to \mathrm{LatentMu}$. -/
  encMu : SignalSpace → LatentMu
  /-- Signal decoder $\phi_d^\mu : \mathrm{LatentMu} \to \mathrm{SignalSpace}$. -/
  decMu : LatentMu → SignalSpace
  /-- Latent singular-value bridging operator $\Sigma : \mathrm{LatentY} \to \mathrm{LatentMu}$. -/
  bridge : LatentY → LatentMu

namespace LearnedSVD

section Basic

variable {DataSpace LatentY LatentMu SignalSpace : Type*}
  (L : LearnedSVD DataSpace LatentY LatentMu SignalSpace)

/-- Data autoencoder reconstruction map $\phi_d^y \circ \phi_e^y$. -/
def reconstructY : DataSpace → DataSpace := L.decY ∘ L.encY
/-- Definitional expansion of `LearnedSVD.reconstructY`. -/
theorem reconstructY_def : L.reconstructY = L.decY ∘ L.encY := rfl
@[simp, grind =] theorem reconstructY_apply (y : DataSpace) :
    L.reconstructY y = L.decY (L.encY y) := rfl

/-- Signal autoencoder reconstruction map $\phi_d^\mu \circ \phi_e^\mu$. -/
def reconstructMu : SignalSpace → SignalSpace := L.decMu ∘ L.encMu
/-- Definitional expansion of `LearnedSVD.reconstructMu`. -/
theorem reconstructMu_def : L.reconstructMu = L.decMu ∘ L.encMu := rfl
@[simp, grind =] theorem reconstructMu_apply (μ : SignalSpace) :
    L.reconstructMu μ = L.decMu (L.encMu μ) := rfl

/-- End-to-end Learned-SVD inverse reconstruction map $\phi_d^\mu \circ \Sigma \circ \phi_e^y$. -/
def reconstruct : DataSpace → SignalSpace := L.decMu ∘ L.bridge ∘ L.encY
/-- Definitional expansion of `LearnedSVD.reconstruct`. -/
theorem reconstruct_def : L.reconstruct = L.decMu ∘ L.bridge ∘ L.encY := rfl
@[simp, grind =] theorem reconstruct_apply (y : DataSpace) :
    L.reconstruct y = L.decMu (L.bridge (L.encY y)) := rfl

/-- Exact algebraic recovery under latent denoising, bridge matching, and signal autoencoding. -/
theorem reconstruct_eq_of_exact {yNoisy yClean : DataSpace} {μ : SignalSpace}
    (hDenoise : L.encY yNoisy = L.encY yClean) (hBridge : L.bridge (L.encY yClean) = L.encMu μ)
    (hAutoMu : L.reconstructMu μ = μ) : L.reconstruct yNoisy = μ := by
  rw [reconstruct_apply, hDenoise, hBridge, ← reconstructMu_apply, hAutoMu]

end Basic

section Continuity
variable {DataSpace LatentY LatentMu SignalSpace : Type*}

/-- Continuity of `reconstructY` from continuity of `encY` and `decY`. -/
theorem continuous_reconstructY [TopologicalSpace DataSpace] [TopologicalSpace LatentY]
    (L : LearnedSVD DataSpace LatentY LatentMu SignalSpace)
    (hEncY : Continuous L.encY) (hDecY : Continuous L.decY) : Continuous L.reconstructY :=
  hDecY.comp hEncY
/-- Continuity of `reconstructMu` from continuity of `encMu` and `decMu`. -/
theorem continuous_reconstructMu [TopologicalSpace LatentMu] [TopologicalSpace SignalSpace]
    (L : LearnedSVD DataSpace LatentY LatentMu SignalSpace)
    (hEncMu : Continuous L.encMu) (hDecMu : Continuous L.decMu) : Continuous L.reconstructMu :=
  hDecMu.comp hEncMu
/-- Continuity of `reconstruct` from continuity of `encY`, `bridge`, and `decMu`. -/
theorem continuous_reconstruct [TopologicalSpace DataSpace] [TopologicalSpace LatentY]
    [TopologicalSpace LatentMu] [TopologicalSpace SignalSpace]
    (L : LearnedSVD DataSpace LatentY LatentMu SignalSpace)
    (hEncY : Continuous L.encY) (hBridge : Continuous L.bridge) (hDecMu : Continuous L.decMu) :
    Continuous L.reconstruct := hDecMu.comp (hBridge.comp hEncY)
end Continuity

section ErrorDecomposition

variable {DataSpace LatentY LatentMu SignalSpace : Type*}

/-- **Nonlinear Learned-SVD reconstruction error decomposition** under Lipschitz `decMu` and
`bridge`. -/
theorem dist_reconstruct_le [PseudoMetricSpace LatentY] [PseudoMetricSpace LatentMu]
    [PseudoMetricSpace SignalSpace] (L : LearnedSVD DataSpace LatentY LatentMu SignalSpace)
    {K_d K_b : ℝ≥0} (hDec : LipschitzWith K_d L.decMu) (hBridge : LipschitzWith K_b L.bridge)
    (yNoisy yClean : DataSpace) (μ : SignalSpace) :
    dist (L.reconstruct yNoisy) μ ≤
      dist (L.reconstructMu μ) μ +
        (K_d : ℝ) * dist (L.bridge (L.encY yClean)) (L.encMu μ) +
        (K_d : ℝ) * (K_b : ℝ) * dist (L.encY yNoisy) (L.encY yClean) := by
  have htri1 := dist_triangle (L.reconstruct yNoisy) (L.decMu (L.bridge (L.encY yClean))) μ
  have htri2 := dist_triangle (L.decMu (L.bridge (L.encY yClean))) (L.reconstructMu μ) μ
  have h1 : dist (L.reconstruct yNoisy) (L.decMu (L.bridge (L.encY yClean))) ≤
      (K_d : ℝ) * (K_b : ℝ) * dist (L.encY yNoisy) (L.encY yClean) := by
    rw [reconstruct_apply, mul_assoc]
    exact (hDec.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hBridge.dist_le_mul _ _) K_d.coe_nonneg)
  have h2 : dist (L.decMu (L.bridge (L.encY yClean))) (L.reconstructMu μ) ≤
      (K_d : ℝ) * dist (L.bridge (L.encY yClean)) (L.encMu μ) := by
    rw [reconstructMu_apply]; exact hDec.dist_le_mul _ _
  linarith

/-- Metric exact-recovery corollary when all three error terms in `dist_reconstruct_le` vanish. -/
theorem reconstruct_eq_of_dist_eq_zero [PseudoMetricSpace LatentY] [PseudoMetricSpace LatentMu]
    [MetricSpace SignalSpace] (L : LearnedSVD DataSpace LatentY LatentMu SignalSpace)
    {K_d K_b : ℝ≥0} (hDec : LipschitzWith K_d L.decMu) (hBridge : LipschitzWith K_b L.bridge)
    {yNoisy yClean : DataSpace} {μ : SignalSpace} (hAutoMu : dist (L.reconstructMu μ) μ = 0)
    (hBridgeErr : dist (L.bridge (L.encY yClean)) (L.encMu μ) = 0)
    (hNoiseErr : dist (L.encY yNoisy) (L.encY yClean) = 0) : L.reconstruct yNoisy = μ := by
  have hle := L.dist_reconstruct_le hDec hBridge yNoisy yClean μ
  rw [hAutoMu, hBridgeErr, hNoiseErr, mul_zero, mul_zero, add_zero, add_zero] at hle
  exact dist_le_zero.mp hle

end ErrorDecomposition

end LearnedSVD

section LinearRealization

variable {m n r : ℕ}

/-- Classical linear SVD realization of `LearnedSVD` from a compact SVD $D$ and filter $f$. -/
noncomputable def linearLearnedSVD (D : Matrix.CompactSVD m n r) (f : ℝ → ℝ) :
    LearnedSVD (Fin m → ℝ) (Fin r → ℝ) (Fin r → ℝ) (Fin n → ℝ) where
  encY y := D.Uᵀ *ᵥ y
  decY z := D.U *ᵥ z
  encMu x := D.Vᵀ *ᵥ x
  decMu z := D.V *ᵥ z
  bridge z := Matrix.diagonal (f ∘ D.s) *ᵥ z

/-- Definitional expansion of `linearLearnedSVD`. -/
theorem linearLearnedSVD_def (D : Matrix.CompactSVD m n r) (f : ℝ → ℝ) :
    linearLearnedSVD D f =
      { encY := fun y ↦ D.Uᵀ *ᵥ y, decY := fun z ↦ D.U *ᵥ z,
        encMu := fun x ↦ D.Vᵀ *ᵥ x, decMu := fun z ↦ D.V *ᵥ z,
        bridge := fun z ↦ Matrix.diagonal (f ∘ D.s) *ᵥ z } := rfl
@[simp, grind =] theorem linearLearnedSVD_encY (D : Matrix.CompactSVD m n r) (f : ℝ → ℝ)
    (y : Fin m → ℝ) : (linearLearnedSVD D f).encY y = D.Uᵀ *ᵥ y := rfl
@[simp, grind =] theorem linearLearnedSVD_decY (D : Matrix.CompactSVD m n r) (f : ℝ → ℝ)
    (z : Fin r → ℝ) : (linearLearnedSVD D f).decY z = D.U *ᵥ z := rfl
@[simp, grind =] theorem linearLearnedSVD_encMu (D : Matrix.CompactSVD m n r) (f : ℝ → ℝ)
    (x : Fin n → ℝ) : (linearLearnedSVD D f).encMu x = D.Vᵀ *ᵥ x := rfl
@[simp, grind =] theorem linearLearnedSVD_decMu (D : Matrix.CompactSVD m n r) (f : ℝ → ℝ)
    (z : Fin r → ℝ) : (linearLearnedSVD D f).decMu z = D.V *ᵥ z := rfl
@[simp, grind =] theorem linearLearnedSVD_bridge (D : Matrix.CompactSVD m n r) (f : ℝ → ℝ)
    (z : Fin r → ℝ) : (linearLearnedSVD D f).bridge z = Matrix.diagonal (f ∘ D.s) *ᵥ z := rfl

/-- Reconstruction of `linearLearnedSVD D f` coincides with `svdFilteredSol D f`. -/
theorem linearLearnedSVD_reconstruct_eq_svdFilteredSol (D : Matrix.CompactSVD m n r)
    (f : ℝ → ℝ) (y : Fin m → ℝ) :
    (linearLearnedSVD D f).reconstruct y = svdFilteredSol D f y := by
  rw [LearnedSVD.reconstruct_apply, linearLearnedSVD_decMu, linearLearnedSVD_bridge,
    linearLearnedSVD_encY, svdFilteredSol_eq_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]; rfl

/-- **Learned-SVD subsumes Tikhonov regularization**: `(linearLearnedSVD D (tikhonovFilter α))`
uniquely minimizes `tikhonovObj J α y` for $\alpha > 0$. -/
theorem isMin_tikhonovObj_linearLearnedSVD {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n r} (hD : D.IsCompactSVD J) {α : ℝ} (hα : 0 < α)
    (y : Fin m → ℝ) (x : Fin n → ℝ) :
    IsMinOn (tikhonovObj J α y) Set.univ x ↔
      x = (linearLearnedSVD D (tikhonovFilter α)).reconstruct y := by
  rw [linearLearnedSVD_reconstruct_eq_svdFilteredSol]; exact isMinOn_tikhonovObj_iff hD hα y x

/-- Idempotence of the linear data autoencoder `reconstructY` ($U U^\top U U^\top = U U^\top$). -/
theorem linearLearnedSVD_reconstructY_idem {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n r} (hD : D.IsCompactSVD J) (f : ℝ → ℝ) (y : Fin m → ℝ) :
    (linearLearnedSVD D f).reconstructY ((linearLearnedSVD D f).reconstructY y) =
      (linearLearnedSVD D f).reconstructY y := by
  obtain ⟨hU, _, _, _⟩ := (Matrix.CompactSVD.isCompactSVD_iff D J).mp hD
  simp only [LearnedSVD.reconstructY_apply, linearLearnedSVD_decY, linearLearnedSVD_encY]
  rw [Matrix.mulVec_mulVec (D.Uᵀ *ᵥ y) D.Uᵀ D.U, hU, Matrix.one_mulVec]

/-- Self-adjointness of `reconstructY` with respect to the Euclidean dot product. -/
theorem linearLearnedSVD_reconstructY_selfAdjoint (D : Matrix.CompactSVD m n r)
    (f : ℝ → ℝ) (y₁ y₂ : Fin m → ℝ) :
    dotProduct ((linearLearnedSVD D f).reconstructY y₁) y₂ =
      dotProduct y₁ ((linearLearnedSVD D f).reconstructY y₂) := by
  simp only [LearnedSVD.reconstructY_apply, linearLearnedSVD_decY, linearLearnedSVD_encY]
  rw [dotProduct_mulVec_eq_transpose, dotProduct_mulVec_eq_transpose, Matrix.transpose_transpose]

/-- Clean-range preservation of the linear data autoencoder: `reconstructY (J *ᵥ x) = J *ᵥ x`. -/
theorem linearLearnedSVD_reconstructY_mulVec {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n r} (hD : D.IsCompactSVD J) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    (linearLearnedSVD D f).reconstructY (J *ᵥ x) = J *ᵥ x := by
  obtain ⟨hU, _, _, hJ⟩ := (Matrix.CompactSVD.isCompactSVD_iff D J).mp hD
  simp only [LearnedSVD.reconstructY_apply, linearLearnedSVD_decY, linearLearnedSVD_encY]
  rw [hJ, D.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec (Matrix.diagonal D.s *ᵥ (D.Vᵀ *ᵥ x)) D.Uᵀ D.U, hU, Matrix.one_mulVec]

/-- Idempotence of the signal autoencoder `reconstructMu` ($V V^\top V V^\top = V V^\top$). -/
theorem linearLearnedSVD_reconstructMu_idem {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n r} (hD : D.IsCompactSVD J) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    (linearLearnedSVD D f).reconstructMu ((linearLearnedSVD D f).reconstructMu x) =
      (linearLearnedSVD D f).reconstructMu x := by
  obtain ⟨_, hV, _, _⟩ := (Matrix.CompactSVD.isCompactSVD_iff D J).mp hD
  simp only [LearnedSVD.reconstructMu_apply, linearLearnedSVD_decMu, linearLearnedSVD_encMu]
  rw [Matrix.mulVec_mulVec (D.Vᵀ *ᵥ x) D.Vᵀ D.V, hV, Matrix.one_mulVec]

/-- Self-adjointness of `reconstructMu` with respect to the Euclidean dot product. -/
theorem linearLearnedSVD_reconstructMu_selfAdjoint (D : Matrix.CompactSVD m n r)
    (f : ℝ → ℝ) (x₁ x₂ : Fin n → ℝ) :
    dotProduct ((linearLearnedSVD D f).reconstructMu x₁) x₂ =
      dotProduct x₁ ((linearLearnedSVD D f).reconstructMu x₂) := by
  simp only [LearnedSVD.reconstructMu_apply, linearLearnedSVD_decMu, linearLearnedSVD_encMu]
  rw [dotProduct_mulVec_eq_transpose, dotProduct_mulVec_eq_transpose, Matrix.transpose_transpose]

/-- **Exact linear Learned-SVD inversion** when $V V^\top = I_n$, $\sigma_k > 0$, and
$f(\sigma_k) = \sigma_k^{-1}$. -/
theorem linearLearnedSVD_reconstruct_mulVec_eq_self {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n r} (hD : D.IsCompactSVD J) (hVVt : D.V * D.Vᵀ = 1)
    (hs : ∀ k : Fin r, 0 < D.s k) {f : ℝ → ℝ} (hf : ∀ k : Fin r, f (D.s k) = (D.s k)⁻¹)
    (x : Fin n → ℝ) : (linearLearnedSVD D f).reconstruct (J *ᵥ x) = x := by
  obtain ⟨hU, _, _, hJ⟩ := (Matrix.CompactSVD.isCompactSVD_iff D J).mp hD
  simp only [LearnedSVD.reconstruct_apply, linearLearnedSVD_decMu, linearLearnedSVD_bridge,
    linearLearnedSVD_encY]
  rw [hJ, D.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec (Matrix.diagonal D.s *ᵥ (D.Vᵀ *ᵥ x)) D.Uᵀ D.U, hU, Matrix.one_mulVec]
  have hdiag : Matrix.diagonal (f ∘ D.s) *ᵥ (Matrix.diagonal D.s *ᵥ (D.Vᵀ *ᵥ x)) =
      D.Vᵀ *ᵥ x := by
    ext k; simp only [Matrix.mulVec_diagonal, Function.comp_apply, hf k]
    exact inv_mul_cancel_left₀ (hs k).ne' _
  rw [hdiag, Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]

/-- Square-rank specialization ($r = n$) of exact linear Learned-SVD inversion. -/
theorem linearLearnedSVD_reconstruct_mulVec_eq_self_of_rank_eq
    {J : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n n} (hD : D.IsCompactSVD J)
    (hs : ∀ k : Fin n, 0 < D.s k) {f : ℝ → ℝ} (hf : ∀ k : Fin n, f (D.s k) = (D.s k)⁻¹)
    (x : Fin n → ℝ) : (linearLearnedSVD D f).reconstruct (J *ᵥ x) = x :=
  linearLearnedSVD_reconstruct_mulVec_eq_self hD
    (mul_eq_one_comm.mp (((Matrix.CompactSVD.isCompactSVD_iff D J).mp hD).2.1)) hs hf x

end LinearRealization

/-- **Counterexample to using $S$ (`f = id`) instead of $S^{-1}$ (`f = Inv.inv`) in the linear
Learned-SVD bridge**: on $J = \mathrm{diag}(2, 1)$ and $x = (1, 0)$, `f = id` outputs $(4, 0)$,
whereas `f = Inv.inv` recovers $x$ exactly. -/
theorem erratum_lsvd_diagram_S_not_inverse :
    let s : Fin 2 → ℝ := ![2, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal s
    let D : Matrix.CompactSVD 2 2 2 := ⟨1, s, 1⟩
    let x : Fin 2 → ℝ := ![1, 0]
    D.IsCompactSVD J ∧ IsUnit J.det ∧
      (linearLearnedSVD D id).reconstruct (J *ᵥ x) = ![4, 0] ∧
      (linearLearnedSVD D id).reconstruct (J *ᵥ x) ≠ x ∧
      (linearLearnedSVD D Inv.inv).reconstruct (J *ᵥ x) = x := by
  have hD : (⟨1, ![2, 1], 1⟩ : Matrix.CompactSVD 2 2 2).IsCompactSVD (Matrix.diagonal ![2, 1]) :=
    (Matrix.CompactSVD.isCompactSVD_iff _ _).mpr
      ⟨by simp, by simp, fun k ↦ by fin_cases k <;> norm_num, by simp [Matrix.CompactSVD.eval_def]⟩
  have hrec : (linearLearnedSVD ⟨1, ![2, 1], 1⟩ id).reconstruct
      (Matrix.diagonal ![2, 1] *ᵥ ![1, 0]) = ![4, 0] := by
    ext j; fin_cases j
    · simp [LearnedSVD.reconstruct_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [LearnedSVD.reconstruct_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hD, ?_, hrec, ?_, linearLearnedSVD_reconstruct_mulVec_eq_self_of_rank_eq hD
    (fun k ↦ by fin_cases k <;> norm_num) (fun _ ↦ rfl) _⟩
  · rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  · rw [hrec]; intro h; have h0 := congrFun h 0; norm_num at h0

end LearnedSVDArchitecture

/-! ### 3. Feedforward Neural-Network Instantiation (`tanh` Encoders/Bridge, `sigmoid` Decoders) -/

section NeuralLearnedSVD

private lemma tanh_eq_two_mul_sigmoid_sub_one (x : ℝ) :
    Real.tanh x = 2 * Real.sigmoid (2 * x) - 1 := by
  rw [Real.tanh_eq, Real.sigmoid_def, show -(2 * x) = -x + -x by ring, Real.exp_add, Real.exp_neg]
  have hu : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp [hu]; ring

private lemma continuous_real_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x ↦ 2 * Real.sigmoid (2 * x) - 1 from
    funext tanh_eq_two_mul_sigmoid_sub_one]
  exact (continuous_const.mul (continuous_sigmoid.comp (continuous_const.mul continuous_id))).sub
    continuous_const

private lemma strictMono_real_tanh : StrictMono Real.tanh := fun a b hab ↦ by
  rw [tanh_eq_two_mul_sigmoid_sub_one, tanh_eq_two_mul_sigmoid_sub_one]
  linarith [Real.sigmoid_strictMono (by linarith : 2 * a < 2 * b)]

private lemma lipschitzWith_quarter_sigmoid : LipschitzWith (4⁻¹ : ℝ≥0) Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_inv, NNReal.coe_ofNat, Real.deriv_sigmoid,
    Real.norm_of_nonneg (mul_nonneg (Real.sigmoid_pos x).le (by linarith [Real.sigmoid_lt_one x]))]
  nlinarith [sq_nonneg (Real.sigmoid x - 2⁻¹)]

private lemma lipschitzWith_one_sigmoid : LipschitzWith 1 Real.sigmoid :=
  lipschitzWith_quarter_sigmoid.weaken (by rw [← NNReal.coe_le_coe]; norm_num)

private lemma lipschitzWith_one_tanh : LipschitzWith 1 Real.tanh := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, tanh_eq_two_mul_sigmoid_sub_one,
    tanh_eq_two_mul_sigmoid_sub_one,
    show (2 * Real.sigmoid (2 * x) - 1) - (2 * Real.sigmoid (2 * y) - 1) =
      2 * (Real.sigmoid (2 * x) - Real.sigmoid (2 * y)) by ring,
    abs_mul, abs_of_nonneg zero_le_two]
  have hsig := lipschitzWith_quarter_sigmoid.dist_le_mul (2 * x) (2 * y)
  simp only [NNReal.coe_inv, NNReal.coe_ofNat, Real.dist_eq] at hsig ⊢
  have h2xy : |2 * x - 2 * y| = 2 * |x - y| := by rw [← mul_sub, abs_mul, abs_of_nonneg zero_le_two]
  rw [h2xy] at hsig; linarith

private lemma lipschitzWith_multidimAct {a : ℝ → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a) (d : ℕ) :
    LipschitzWith K (NeuralNetwork.multidimAct a (d := d)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ (dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mpr
    fun i ↦ (ha.dist_le_mul (x i) (y i)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) K.coe_nonneg)

section SingleLayers

variable {d₁ d₂ : ℕ} (L : NeuralNetwork.AffineLayer d₁ d₂)

/-- Row-$\ell_1$ ($\ell_\infty \to \ell_\infty$) Lipschitz constant $\max_i \sum_j |W_{ij}|$. -/
noncomputable def affineLayerLip : ℝ≥0 :=
  Finset.univ.sup fun i : Fin d₂ ↦ ∑ j : Fin d₁, ‖L.weight i j‖₊

/-- Definitional expansion of `affineLayerLip`. -/
theorem affineLayerLip_def :
    affineLayerLip L = Finset.univ.sup fun i : Fin d₂ ↦ ∑ j : Fin d₁, ‖L.weight i j‖₊ := rfl

/-- Every affine layer `L.eval` is `affineLayerLip L`-Lipschitz on `Fin d₁ → ℝ`. -/
theorem lipschitzWith_affineLayer_eval : LipschitzWith (affineLayerLip L) L.eval := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg (affineLayerLip L).coe_nonneg dist_nonneg)]; intro i
  have hsub : L.eval x i - L.eval y i = ∑ j : Fin d₁, L.weight i j * (x j - y j) := by
    simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_sub (L.weight i j) (x j) (y j)).symm
  rw [Real.dist_eq, hsub]
  calc |∑ j : Fin d₁, L.weight i j * (x j - y j)|
      ≤ ∑ j : Fin d₁, |L.weight i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d₁, ‖L.weight i j‖ * dist (x j) (y j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, Real.norm_eq_abs, Real.dist_eq]
    _ ≤ ∑ j : Fin d₁, ‖L.weight i j‖ * dist x y := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (norm_nonneg _)
    _ = ((∑ j : Fin d₁, ‖L.weight i j‖₊ : ℝ≥0) : ℝ) * dist x y := by
        rw [← Finset.sum_mul, NNReal.coe_sum]; simp [coe_nnNorm]
    _ ≤ (affineLayerLip L : ℝ) * dist x y := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        exact_mod_cast Finset.le_sup
          (f := fun k : Fin d₂ ↦ ∑ j : Fin d₁, ‖L.weight k j‖₊) (Finset.mem_univ i)

/-- Single fully connected affine layer followed by coordinatewise $\tanh$ activation. -/
noncomputable def tanhLayer (x : Fin d₁ → ℝ) : Fin d₂ → ℝ :=
  NeuralNetwork.multidimAct Real.tanh (L.eval x)
/-- Definitional expansion of `tanhLayer`. -/
theorem tanhLayer_def (x : Fin d₁ → ℝ) :
    tanhLayer L x = NeuralNetwork.multidimAct Real.tanh (L.eval x) := rfl
@[simp, grind =] theorem tanhLayer_apply (x : Fin d₁ → ℝ) (i : Fin d₂) :
    tanhLayer L x i = Real.tanh (L.eval x i) := rfl

/-- Continuity of `tanhLayer L`. -/
theorem continuous_tanhLayer : Continuous (tanhLayer L) :=
  (NeuralNetwork.continuous_multidimAct continuous_real_tanh).comp L.continuous_eval

/-- Lipschitz continuity of `tanhLayer L` with constant `affineLayerLip L`. -/
theorem lipschitzWith_tanhLayer : LipschitzWith (affineLayerLip L) (tanhLayer L) := by
  change LipschitzWith (affineLayerLip L) (NeuralNetwork.multidimAct Real.tanh ∘ L.eval)
  simpa only [one_mul] using
    (lipschitzWith_multidimAct lipschitzWith_one_tanh d₂).comp (lipschitzWith_affineLayer_eval L)

/-- Every output coordinate of `tanhLayer L x` satisfies `|tanhLayer L x i| < 1`. -/
theorem abs_tanhLayer_apply_lt_one (x : Fin d₁ → ℝ) (i : Fin d₂) : |tanhLayer L x i| < 1 :=
  Real.abs_tanh_lt_one (L.eval x i)

/-- Every output coordinate of `tanhLayer L x` lies strictly in `(-1, 1)`. -/
theorem tanhLayer_apply_mem_Ioo (x : Fin d₁ → ℝ) (i : Fin d₂) :
    tanhLayer L x i ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨Real.neg_one_lt_tanh (L.eval x i), Real.tanh_lt_one (L.eval x i)⟩

/-- Single fully connected affine layer followed by coordinatewise `Real.sigmoid` activation. -/
noncomputable def sigmoidLayer (x : Fin d₁ → ℝ) : Fin d₂ → ℝ :=
  NeuralNetwork.multidimAct Real.sigmoid (L.eval x)
/-- Definitional expansion of `sigmoidLayer`. -/
theorem sigmoidLayer_def (x : Fin d₁ → ℝ) :
    sigmoidLayer L x = NeuralNetwork.multidimAct Real.sigmoid (L.eval x) := rfl
@[simp, grind =] theorem sigmoidLayer_apply (x : Fin d₁ → ℝ) (i : Fin d₂) :
    sigmoidLayer L x i = Real.sigmoid (L.eval x i) := rfl

/-- Continuity of `sigmoidLayer L`. -/
theorem continuous_sigmoidLayer : Continuous (sigmoidLayer L) :=
  (NeuralNetwork.continuous_multidimAct continuous_sigmoid).comp L.continuous_eval

/-- Lipschitz continuity of `sigmoidLayer L` with constant `affineLayerLip L`. -/
theorem lipschitzWith_sigmoidLayer : LipschitzWith (affineLayerLip L) (sigmoidLayer L) := by
  change LipschitzWith (affineLayerLip L) (NeuralNetwork.multidimAct Real.sigmoid ∘ L.eval)
  simpa only [one_mul] using
    (lipschitzWith_multidimAct lipschitzWith_one_sigmoid d₂).comp (lipschitzWith_affineLayer_eval L)

/-- Every output coordinate of `sigmoidLayer L x` lies strictly in `(0, 1)`. -/
theorem sigmoidLayer_apply_mem_Ioo (x : Fin d₁ → ℝ) (i : Fin d₂) :
    sigmoidLayer L x i ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos (L.eval x i), Real.sigmoid_lt_one (L.eval x i)⟩

end SingleLayers

/-- Depth-indexed chain of `k ≥ 1` compatible affine layers with `Real.tanh` activations. -/
inductive TanhMLP : ℕ → ℕ → ℕ → Type
  /-- Single `tanh`-activated affine layer (`depth = 1`) from `ℝ^d₁` to `ℝ^d₂`. -/
  | single {d₁ d₂ : ℕ} (layer : NeuralNetwork.AffineLayer d₁ d₂) : TanhMLP 1 d₁ d₂
  /-- Prepending a `tanh`-activated affine layer `head` before a chain `tail` of depth `k + 1`. -/
  | cons {k d₁ d₂ d₃ : ℕ} (head : NeuralNetwork.AffineLayer d₁ d₂)
      (tail : TanhMLP (k + 1) d₂ d₃) : TanhMLP (k + 2) d₁ d₃

namespace TanhMLP

/-- Every `TanhMLP k d₁ d₂` has strictly positive layer depth `1 ≤ k`. -/
theorem one_le_depth {k d₁ d₂ : ℕ} (M : TanhMLP k d₁ d₂) : 1 ≤ k := by
  cases M with | single _ => exact le_rfl | cons _ _ => omega

/-- End-to-end map `(Fin d₁ → ℝ) → (Fin d₂ → ℝ)` realized by a `TanhMLP`. -/
noncomputable def realize : {k d₁ d₂ : ℕ} → TanhMLP k d₁ d₂ → (Fin d₁ → ℝ) → (Fin d₂ → ℝ)
  | _, _, _, single layer, x => tanhLayer layer x
  | _, _, _, cons head tail, x => tail.realize (tanhLayer head x)
@[simp, grind =] theorem realize_single {d₁ d₂ : ℕ} (layer : NeuralNetwork.AffineLayer d₁ d₂)
    (x : Fin d₁ → ℝ) : (single layer).realize x = tanhLayer layer x := rfl
@[simp, grind =] theorem realize_cons {k d₁ d₂ d₃ : ℕ} (head : NeuralNetwork.AffineLayer d₁ d₂)
    (tail : TanhMLP (k + 1) d₂ d₃) (x : Fin d₁ → ℝ) :
    (cons head tail).realize x = tail.realize (tanhLayer head x) := rfl

/-- Continuity of `TanhMLP.realize` for every depth `k`. -/
theorem continuous_realize {k d₁ d₂ : ℕ} (M : TanhMLP k d₁ d₂) : Continuous M.realize := by
  induction M with
  | single l => exact continuous_tanhLayer l | cons h _ ih => exact ih.comp (continuous_tanhLayer h)

/-- Explicit product Lipschitz constant of a `TanhMLP` on sup-normed coordinate spaces. -/
noncomputable def lipConst : {k d₁ d₂ : ℕ} → TanhMLP k d₁ d₂ → ℝ≥0
  | _, _, _, single layer => affineLayerLip layer
  | _, _, _, cons head tail => tail.lipConst * affineLayerLip head
@[simp, grind =] theorem lipConst_single {d₁ d₂ : ℕ} (layer : NeuralNetwork.AffineLayer d₁ d₂) :
    (single layer).lipConst = affineLayerLip layer := rfl
@[simp, grind =] theorem lipConst_cons {k d₁ d₂ d₃ : ℕ} (head : NeuralNetwork.AffineLayer d₁ d₂)
    (tail : TanhMLP (k + 1) d₂ d₃) :
    (cons head tail).lipConst = tail.lipConst * affineLayerLip head := rfl

/-- Global Lipschitz continuity of `M.realize` with constant `M.lipConst`. -/
theorem lipschitzWith_realize {k d₁ d₂ : ℕ} (M : TanhMLP k d₁ d₂) :
    LipschitzWith M.lipConst M.realize := by
  induction M with
  | single l => exact lipschitzWith_tanhLayer l
  | cons h _ ih => exact ih.comp (lipschitzWith_tanhLayer h)

/-- Strict coordinate magnitude bound `|M.realize x i| < 1` for every `TanhMLP`. -/
theorem abs_realize_lt_one {k d₁ d₂ : ℕ} (M : TanhMLP k d₁ d₂) (x : Fin d₁ → ℝ) (i : Fin d₂) :
    |M.realize x i| < 1 := by
  induction M with
  | single l => exact abs_tanhLayer_apply_lt_one l x i | cons h _ ih => exact ih (tanhLayer h x) i

/-- Every output coordinate of `M.realize x` lies strictly in `(-1, 1)`. -/
theorem realize_mem_Ioo {k d₁ d₂ : ℕ} (M : TanhMLP k d₁ d₂) (x : Fin d₁ → ℝ) (i : Fin d₂) :
    M.realize x i ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (M.abs_realize_lt_one x i)

end TanhMLP

/-- Concrete feedforward neural-network instantiation of `LearnedSVD`: single-layer `tanh`
encoders, single-layer `sigmoid` decoders, and a `7`-layer `tanh` MLP bridge. -/
noncomputable def neuralLearnedSVD {m lY lMu n : ℕ}
    (encYLayer : NeuralNetwork.AffineLayer m lY) (decYLayer : NeuralNetwork.AffineLayer lY m)
    (encMuLayer : NeuralNetwork.AffineLayer n lMu) (decMuLayer : NeuralNetwork.AffineLayer lMu n)
    (bridgeLayers : TanhMLP 7 lY lMu) :
    LearnedSVD (Fin m → ℝ) (Fin lY → ℝ) (Fin lMu → ℝ) (Fin n → ℝ) where
  encY := tanhLayer encYLayer
  decY := sigmoidLayer decYLayer
  encMu := tanhLayer encMuLayer
  decMu := sigmoidLayer decMuLayer
  bridge := bridgeLayers.realize

section NeuralArchitecture
variable {m lY lMu n : ℕ} (eY : NeuralNetwork.AffineLayer m lY)
  (dY : NeuralNetwork.AffineLayer lY m) (eM : NeuralNetwork.AffineLayer n lMu)
  (dM : NeuralNetwork.AffineLayer lMu n) (br : TanhMLP 7 lY lMu)

/-- Definitional expansion of `neuralLearnedSVD`. -/
theorem neuralLearnedSVD_def : neuralLearnedSVD eY dY eM dM br =
    { encY := tanhLayer eY, decY := sigmoidLayer dY, encMu := tanhLayer eM,
      decMu := sigmoidLayer dM, bridge := br.realize } := rfl
@[simp, grind =] theorem neuralLearnedSVD_encY :
    (neuralLearnedSVD eY dY eM dM br).encY = tanhLayer eY := rfl
@[simp, grind =] theorem neuralLearnedSVD_decY :
    (neuralLearnedSVD eY dY eM dM br).decY = sigmoidLayer dY := rfl
@[simp, grind =] theorem neuralLearnedSVD_encMu :
    (neuralLearnedSVD eY dY eM dM br).encMu = tanhLayer eM := rfl
@[simp, grind =] theorem neuralLearnedSVD_decMu :
    (neuralLearnedSVD eY dY eM dM br).decMu = sigmoidLayer dM := rfl
@[simp, grind =] theorem neuralLearnedSVD_bridge :
    (neuralLearnedSVD eY dY eM dM br).bridge = br.realize := rfl
/-- Continuity of `encY` of `neuralLearnedSVD`. -/
theorem continuous_neuralLearnedSVD_encY : Continuous (neuralLearnedSVD eY dY eM dM br).encY :=
  continuous_tanhLayer eY
/-- Continuity of `decY` of `neuralLearnedSVD`. -/
theorem continuous_neuralLearnedSVD_decY : Continuous (neuralLearnedSVD eY dY eM dM br).decY :=
  continuous_sigmoidLayer dY
/-- Continuity of `encMu` of `neuralLearnedSVD`. -/
theorem continuous_neuralLearnedSVD_encMu : Continuous (neuralLearnedSVD eY dY eM dM br).encMu :=
  continuous_tanhLayer eM
/-- Continuity of `decMu` of `neuralLearnedSVD`. -/
theorem continuous_neuralLearnedSVD_decMu : Continuous (neuralLearnedSVD eY dY eM dM br).decMu :=
  continuous_sigmoidLayer dM
/-- Continuity of the `7`-layer `tanh` bridge of `neuralLearnedSVD`. -/
theorem continuous_neuralLearnedSVD_bridge : Continuous (neuralLearnedSVD eY dY eM dM br).bridge :=
  br.continuous_realize
/-- Continuity of `reconstructY` of `neuralLearnedSVD`. -/
theorem continuous_neuralLearnedSVD_reconstructY :
    Continuous (neuralLearnedSVD eY dY eM dM br).reconstructY :=
  LearnedSVD.continuous_reconstructY _ (continuous_tanhLayer eY) (continuous_sigmoidLayer dY)
/-- Continuity of `reconstructMu` of `neuralLearnedSVD`. -/
theorem continuous_neuralLearnedSVD_reconstructMu :
    Continuous (neuralLearnedSVD eY dY eM dM br).reconstructMu :=
  LearnedSVD.continuous_reconstructMu _ (continuous_tanhLayer eM) (continuous_sigmoidLayer dM)
/-- Continuity of `reconstruct` of `neuralLearnedSVD`. -/
theorem continuous_neuralLearnedSVD_reconstruct :
    Continuous (neuralLearnedSVD eY dY eM dM br).reconstruct :=
  LearnedSVD.continuous_reconstruct _ (continuous_tanhLayer eY) br.continuous_realize
    (continuous_sigmoidLayer dM)
/-- Strict `(-1, 1)` coordinate bound (`|·| < 1`) for `encY` of `neuralLearnedSVD`. -/
theorem abs_neuralLearnedSVD_encY_lt_one (y : Fin m → ℝ) (k : Fin lY) :
    |(neuralLearnedSVD eY dY eM dM br).encY y k| < 1 := abs_tanhLayer_apply_lt_one eY y k
/-- Strict `(-1, 1)` coordinate bound (`|·| < 1`) for `encMu` of `neuralLearnedSVD`. -/
theorem abs_neuralLearnedSVD_encMu_lt_one (μ : Fin n → ℝ) (k : Fin lMu) :
    |(neuralLearnedSVD eY dY eM dM br).encMu μ k| < 1 := abs_tanhLayer_apply_lt_one eM μ k
/-- Strict `(-1, 1)` coordinate bound (`|·| < 1`) for `bridge` of `neuralLearnedSVD`. -/
theorem abs_neuralLearnedSVD_bridge_lt_one (z : Fin lY → ℝ) (k : Fin lMu) :
    |(neuralLearnedSVD eY dY eM dM br).bridge z k| < 1 := br.abs_realize_lt_one z k
/-- Strict `(0, 1)` coordinate bound for `decY` of `neuralLearnedSVD`. -/
theorem neuralLearnedSVD_decY_mem_Ioo (z : Fin lY → ℝ) (i : Fin m) :
    (neuralLearnedSVD eY dY eM dM br).decY z i ∈ Set.Ioo (0 : ℝ) 1 :=
  sigmoidLayer_apply_mem_Ioo dY z i
/-- Strict `(0, 1)` coordinate bound for `decMu` of `neuralLearnedSVD`. -/
theorem neuralLearnedSVD_decMu_mem_Ioo (z : Fin lMu → ℝ) (j : Fin n) :
    (neuralLearnedSVD eY dY eM dM br).decMu z j ∈ Set.Ioo (0 : ℝ) 1 :=
  sigmoidLayer_apply_mem_Ioo dM z j
/-- Strict `(0, 1)` coordinate bound for `reconstruct` of `neuralLearnedSVD`. -/
theorem neuralLearnedSVD_reconstruct_mem_Ioo (y : Fin m → ℝ) (j : Fin n) :
    (neuralLearnedSVD eY dY eM dM br).reconstruct y j ∈ Set.Ioo (0 : ℝ) 1 :=
  sigmoidLayer_apply_mem_Ioo dM _ j
/-- Specialization of `LearnedSVD.dist_reconstruct_le` to every `neuralLearnedSVD` network. -/
theorem neuralLearnedSVD_dist_reconstruct_le (yNoisy yClean : Fin m → ℝ) (μ : Fin n → ℝ) :
    let L := neuralLearnedSVD eY dY eM dM br
    dist (L.reconstruct yNoisy) μ ≤
      dist (L.reconstructMu μ) μ +
        (affineLayerLip dM : ℝ) * dist (L.bridge (L.encY yClean)) (L.encMu μ) +
        (affineLayerLip dM : ℝ) * (br.lipConst : ℝ) * dist (L.encY yNoisy) (L.encY yClean) :=
  LearnedSVD.dist_reconstruct_le _ (lipschitzWith_sigmoidLayer dM) br.lipschitzWith_realize
    yNoisy yClean μ
end NeuralArchitecture

/-- Coordinate-projection affine layer `(Matrix.of (δ_{ij}), 0)` from `ℝ^d₁` to `ℝ^d₂`. -/
noncomputable def witnessProjLayer (d₁ d₂ : ℕ) : NeuralNetwork.AffineLayer d₁ d₂ :=
  ⟨Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, 0⟩
/-- Definitional expansion of `witnessProjLayer`. -/
theorem witnessProjLayer_def (d₁ d₂ : ℕ) :
    witnessProjLayer d₁ d₂ = ⟨Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, 0⟩ := rfl

/-- Identity `2 × 2` affine layer `z ↦ z` used in the concrete `7`-layer bridge witness. -/
def witnessIdLayer2 : NeuralNetwork.AffineLayer 2 2 := ⟨1, 0⟩
/-- Definitional expansion of `witnessIdLayer2`. -/
theorem witnessIdLayer2_def : witnessIdLayer2 = ⟨1, 0⟩ := rfl
@[simp, grind =] theorem witnessIdLayer2_eval (z : Fin 2 → ℝ) : witnessIdLayer2.eval z = z := by
  simp [witnessIdLayer2_def, NeuralNetwork.AffineLayer.eval_def]

/-- Explicit `7`-layer `tanh` bridge on `ℝ^2` built from seven `witnessIdLayer2` layers. -/
def witnessBridge7 : TanhMLP 7 2 2 :=
  .cons witnessIdLayer2 (.cons witnessIdLayer2 (.cons witnessIdLayer2
    (.cons witnessIdLayer2 (.cons witnessIdLayer2 (.cons witnessIdLayer2
      (.single witnessIdLayer2))))))
/-- Definitional expansion of `witnessBridge7`. -/
theorem witnessBridge7_def :
    witnessBridge7 = .cons witnessIdLayer2 (.cons witnessIdLayer2 (.cons witnessIdLayer2
      (.cons witnessIdLayer2 (.cons witnessIdLayer2 (.cons witnessIdLayer2
        (.single witnessIdLayer2)))))) := rfl

/-- Concrete non-degenerate `neuralLearnedSVD` witness with `m = 4, lY = 2, lMu = 2, n = 3`. -/
noncomputable def witnessNeuralLearnedSVD :
    LearnedSVD (Fin 4 → ℝ) (Fin 2 → ℝ) (Fin 2 → ℝ) (Fin 3 → ℝ) :=
  neuralLearnedSVD (witnessProjLayer 4 2) (witnessProjLayer 2 4) (witnessProjLayer 3 2)
    (witnessProjLayer 2 3) witnessBridge7
/-- Definitional expansion of `witnessNeuralLearnedSVD`. -/
theorem witnessNeuralLearnedSVD_def :
    witnessNeuralLearnedSVD = neuralLearnedSVD (witnessProjLayer 4 2) (witnessProjLayer 2 4)
      (witnessProjLayer 3 2) (witnessProjLayer 2 3) witnessBridge7 := rfl

/-- Non-vacuity and non-degeneracy of `witnessNeuralLearnedSVD` (`m = 4, lY = 2, lMu = 2, n = 3`):
its reconstruction map is continuous, takes every coordinate strictly in `(0, 1)`, and is genuinely
non-constant (`reconstruct ![1, 0, 0, 0] ≠ reconstruct 0`). -/
theorem witnessNeuralLearnedSVD_properties :
    Continuous witnessNeuralLearnedSVD.reconstruct ∧
      (∀ (y : Fin 4 → ℝ) (j : Fin 3),
        witnessNeuralLearnedSVD.reconstruct y j ∈ Set.Ioo (0 : ℝ) 1) ∧
      witnessNeuralLearnedSVD.reconstruct ![1, 0, 0, 0] ≠
        witnessNeuralLearnedSVD.reconstruct 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [witnessNeuralLearnedSVD_def]; exact continuous_neuralLearnedSVD_reconstruct _ _ _ _ _
  · intro y j; rw [witnessNeuralLearnedSVD_def]
    exact neuralLearnedSVD_reconstruct_mem_Ioo _ _ _ _ _ y j
  · have hzero_step : tanhLayer witnessIdLayer2 0 = 0 := by
      ext k; rw [tanhLayer_apply, witnessIdLayer2_eval]; simp
    have hpos_step : ∀ {z : Fin 2 → ℝ}, 0 < z 0 → 0 < (tanhLayer witnessIdLayer2 z) 0 := fun hz ↦ by
      rw [tanhLayer_apply, witnessIdLayer2_eval, ← Real.tanh_zero]; exact strictMono_real_tanh hz
    have hrec0 : witnessNeuralLearnedSVD.reconstruct 0 0 = 2⁻¹ := by
      have henc0 : witnessNeuralLearnedSVD.encY 0 = 0 := by
        ext k; simp [witnessNeuralLearnedSVD_def, witnessProjLayer_def, tanhLayer_apply]
      rw [LearnedSVD.reconstruct_apply, henc0]
      simp [witnessNeuralLearnedSVD_def, witnessProjLayer_def, witnessBridge7_def, hzero_step,
        sigmoidLayer_apply]
    have henc1 : 0 < (witnessNeuralLearnedSVD.encY ![1, 0, 0, 0]) 0 := by
      have heval1 : (witnessProjLayer 4 2).eval ![1, 0, 0, 0] 0 = 1 := by
        simp [witnessProjLayer_def, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four]
      rw [witnessNeuralLearnedSVD_def, neuralLearnedSVD_encY, tanhLayer_apply, heval1,
        ← Real.tanh_zero]
      exact strictMono_real_tanh zero_lt_one
    let z₁ := witnessNeuralLearnedSVD.bridge (witnessNeuralLearnedSVD.encY ![1, 0, 0, 0])
    have hbr1 : 0 < z₁ 0 := by
      dsimp only [z₁]; rw [witnessNeuralLearnedSVD_def, neuralLearnedSVD_bridge, witnessBridge7_def]
      simp only [TanhMLP.realize_cons, TanhMLP.realize_single]
      exact hpos_step (hpos_step (hpos_step (hpos_step (hpos_step (hpos_step (hpos_step henc1))))))
    have hrec1 : 2⁻¹ < witnessNeuralLearnedSVD.reconstruct ![1, 0, 0, 0] 0 := by
      rw [LearnedSVD.reconstruct_apply]
      have hdec1 : witnessNeuralLearnedSVD.decMu z₁ 0 = Real.sigmoid (z₁ 0) := by
        simp [witnessNeuralLearnedSVD_def, witnessProjLayer_def, sigmoidLayer_apply,
          NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change 2⁻¹ < witnessNeuralLearnedSVD.decMu z₁ 0
      rw [hdec1, ← Real.sigmoid_zero]; exact Real.sigmoid_strictMono hbr1
    intro heq; linarith [congrFun heq 0]

end NeuralLearnedSVD

end DiffuseOpticalTomography
