module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Felipe Suarez, "Riemannian
   Perspective on Matrix Factorization", arXiv:2102.00937 (v1), https://arxiv.org/abs/2102.00937.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00937.Formulation
public import Papers.arxiv_2102_00937.GeodesicConvexity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Riemannian Gradient, Hessian, and Critical Points of the Full Objective

This module formalizes Section 4.1 and the first part of Section 4.2 of Kwangjun Ahn and Felipe
Suarez, *Riemannian Perspective on Matrix Factorization* (`arXiv:2102.00937v1`), under standard
Lean axioms.

## Main declarations

1. **Intrinsic Riemannian derivatives of $f_{\mathrm{full}}$ (`eqs. (4.1)–(4.2)`)**:
   `riemGradFull`, `riemHessFullQuad`, `grassmannGrad_fFull`, `inner_grassmannGrad_fFull_eq_masked`,
   `grassmannHess_fFull`, and `grassmannHess_fFull_eq_masked` identify the intrinsic Grassmannian
   gradient `grassmannGrad (fFull M)` and Hessian `grassmannHess (fFull M)` along `geodesicLift`
   with the paper's first- and second-derivative formulas.
2. **Compact gradient formula and gradient norm bounds (`Theorem 1`)**:
   `grassmannGrad_fFull_principalAlignment` proves
   $\mathrm{grad}\, f_{\mathrm{full}}(X_{\mathrm{p}}) =
   -\Delta_{\mathrm{p}} \sin(\Theta) \Xi \cos(\Theta)$,
   `norm_sq_grassmannGrad_fFull_ge_lower` proves
   $(\sigma_{\min}^4 / 4)\|\sin(2\Theta)\|_F^2 \le \|\mathrm{grad}\, f_{\mathrm{full}}(X)\|_F^2$,
   `norm_sq_grassmannGrad_fFull_eq_of_const_sigma` proves equality when singular values coincide,
   and `exists_norm_sq_grassmannGrad_fFull_gt_upper` exhibits a $\mathrm{Gr}(4, 2)$ counterexample
   when $\sigma_{\min} < \sigma_{\max}$.
3. **Critical point characterization (`Corollary 2`)**:
   `grassmannGrad_fFull_eq_zero_imp` proves that any critical point $[X]$ of $f_{\mathrm{full}}$
   has every principal angle $\theta_i([X], [U])$ equal to $0$ or $\pi / 2$, and
   `grassmannGrad_fFull_eq_zero_iff_sin_xi_cos` characterizes criticality via
   $\sin(\Theta)\,\Xi\,\cos(\Theta) = 0$.
4. **Compact Hessian formula (`Theorem 3`)**:
   `grassmannHess_fFull_principalAlignment` proves
   $\mathrm{hess}\, f_{\mathrm{full}}(X_{\mathrm{p}})[\Delta, \Delta] =
   \mathrm{Tr}[\cos(\Theta)\Delta^\top \Delta \cos(\Theta)\Xi] -
   \mathrm{Tr}[\sin(\Theta)\Delta_{\mathrm{p}}^\top \Delta \Delta^\top \Delta_{\mathrm{p}}
   \sin(\Theta)\Xi]$.

## Source correspondence

- `main.tex`, lines 391–502 (Section 4, equations (4.1)–(4.2),
  Theorem 1, Corollary 2, and Theorem 3).

## Formalization notes

- For $r \ge 2$ with $\sigma_{\min} < \sigma_{\max}$, $\Xi = Q^\top \Sigma^2 Q$ need not commute
  with $\sin(\Theta)$ and $\cos(\Theta)$, so the upper bound
  $\|\mathrm{grad}\, f_{\mathrm{full}}([X])\|_F^2 \le
  \frac{\sigma_{\max}^4}{4}\|\sin(2\Theta)\|_F^2$
  in Theorem 1 and the $(\Leftarrow)$ direction of Corollary 2 do not hold in general; see
  `exists_norm_sq_grassmannGrad_fFull_gt_upper` and `README.md#formalization-notes` Item 2.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2102_00937

/-! ### 1. Closed-Form Expressions and Intrinsic `grassmannGrad` / `grassmannHess` Bridges -/

section GrassmannCalculus

private lemma frobenius_norm_sq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Horizontal matrix formula for the Riemannian gradient of $f_{\mathrm{full}}$ at $X$:
$\mathrm{grad}\, f_{\mathrm{full}}(X) = -(I_m - X X^\top) M M^\top X$. -/
noncomputable def riemGradFull {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  -((1 - X * Xᵀ) * M * Mᵀ * X)

theorem riemGradFull_def {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) :
    riemGradFull M X = -((1 - X * Xᵀ) * M * Mᵀ * X) := rfl

theorem riemGradFull_mem_tangentSubspace {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : StiefelElem m r) :
    riemGradFull M X.1 ∈ tangentSubspace X.1 := by
  rw [mem_tangentSubspace_iff, riemGradFull_def, Matrix.mul_neg, neg_eq_zero,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc X.1ᵀ, X.2, Matrix.one_mul,
    sub_self, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]

theorem riemGradFull_mul_orthogonal {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    riemGradFull M (X * Q) = riemGradFull M X * Q := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
  have hproj : (X * Q) * (X * Q)ᵀ = X * Xᵀ := by
    calc (X * Q) * (X * Q)ᵀ = X * (Q * Qᵀ) * Xᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = X * Xᵀ := by rw [hQQt, Matrix.mul_one]
  simp only [riemGradFull_def, hproj, Matrix.neg_mul, Matrix.mul_assoc]

/-- Quadratic-form expression for the Riemannian Hessian of $f_{\mathrm{full}}$ at $X$ along
$\Delta \in T_X \mathrm{Gr}(m, r)$:
$-2 \langle \Delta \Delta^\top M, (I_m - X X^\top) M \rangle + \|(\Delta X^\top + X \Delta^\top)
M\|_F^2$. -/
noncomputable def riemHessFullQuad {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Δ : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  -2 * ((Δ * Δᵀ * M)ᵀ * ((1 - X * Xᵀ) * M)).trace + ‖(Δ * Xᵀ + X * Δᵀ) * M‖ ^ 2

theorem riemHessFullQuad_def {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Δ : Matrix (Fin m) (Fin r) ℝ) :
    riemHessFullQuad M X Δ =
      -2 * ((Δ * Δᵀ * M)ᵀ * ((1 - X * Xᵀ) * M)).trace + ‖(Δ * Xᵀ + X * Δᵀ) * M‖ ^ 2 := rfl

theorem riemHessFullQuad_mul_orthogonal {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X Δ : Matrix (Fin m) (Fin r) ℝ) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    riemHessFullQuad M (X * Q) (Δ * Q) = riemHessFullQuad M X Δ := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
  have h1 : (Δ * Q) * (Δ * Q)ᵀ = Δ * Δᵀ := by
    calc (Δ * Q) * (Δ * Q)ᵀ = Δ * (Q * Qᵀ) * Δᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Δ * Δᵀ := by rw [hQQt, Matrix.mul_one]
  have h2 : (X * Q) * (X * Q)ᵀ = X * Xᵀ := by
    calc (X * Q) * (X * Q)ᵀ = X * (Q * Qᵀ) * Xᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = X * Xᵀ := by rw [hQQt, Matrix.mul_one]
  have h3 : (Δ * Q) * (X * Q)ᵀ + (X * Q) * (Δ * Q)ᵀ = Δ * Xᵀ + X * Δᵀ := by
    calc (Δ * Q) * (X * Q)ᵀ + (X * Q) * (Δ * Q)ᵀ
        = Δ * (Q * Qᵀ) * Xᵀ + X * (Q * Qᵀ) * Δᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Δ * Xᵀ + X * Δᵀ := by rw [hQQt, Matrix.mul_one, Matrix.mul_one]
  rw [riemHessFullQuad_def, riemHessFullQuad_def, h1, h2, h3]

private lemma hasDerivAt_matrix_transpose {m n : ℕ}
    {f : ℝ → Matrix (Fin m) (Fin n) ℝ} {f' : Matrix (Fin m) (Fin n) ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hf) j)) i

private lemma hasDerivAt_trace_transpose_mul {m n : ℕ}
    {f g : ℝ → Matrix (Fin m) (Fin n) ℝ} {f' g' : Matrix (Fin m) (Fin n) ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ((f s)ᵀ * g s).trace)
      ((f'ᵀ * g t).trace + ((f t)ᵀ * g').trace) t := by
  have hm := hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hf) hg
  have htr : HasDerivAt (fun s ↦ ∑ i : Fin n, ((f s)ᵀ * g s) i i)
      (∑ i : Fin n, (f'ᵀ * g t + (f t)ᵀ * g') i i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hm) i)) i
  simpa [Matrix.trace, Matrix.diag, Finset.sum_add_distrib] using htr

/-- Directional derivative of $f_{\mathrm{full}}$ along any differentiable Stiefel curve $\gamma$
with velocity $\Delta \in \mathbb{R}^{m \times r}$ (in particular any horizontal velocity
$\Delta \in T_{\gamma(t_0)} \mathrm{Gr}(m, r)$). -/
theorem hasDerivAt_fFull_eq_inner_riemGradFull {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ → StiefelElem m r) {Δ : Matrix (Fin m) (Fin r) ℝ} {t₀ : ℝ}
    (hγ : HasDerivAt (fun t ↦ (γ t).1) Δ t₀) :
    HasDerivAt (fun t ↦ fFull M ⟦γ t⟧) ((riemGradFull M (γ t₀).1)ᵀ * Δ).trace t₀ := by
  let R : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ (1 - (γ t).1 * (γ t).1ᵀ) * M
  let R' : Matrix (Fin m) (Fin n) ℝ := -(Δ * (γ t₀).1ᵀ + (γ t₀).1 * Δᵀ) * M
  have hP_d : HasDerivAt (fun t ↦ (γ t).1 * (γ t).1ᵀ) (Δ * (γ t₀).1ᵀ + (γ t₀).1 * Δᵀ) t₀ :=
    hasDerivAt_matrix_mul hγ (hasDerivAt_matrix_transpose hγ)
  have hR_d : HasDerivAt R R' t₀ := by
    have h1 := (hasDerivAt_const t₀ (1 : Matrix (Fin m) (Fin m) ℝ)).sub hP_d
    have h2 := hasDerivAt_matrix_mul h1 (hasDerivAt_const t₀ M)
    refine h2.congr_deriv ?_
    ext i j; simp [R', Matrix.add_mul, Matrix.neg_mul]
  have hf_eq : (fun t ↦ fFull M ⟦γ t⟧) = fun t ↦ (1 / 2 : ℝ) * ((R t)ᵀ * R t).trace := by
    ext t; rw [fFull_mk, frobenius_norm_sq_eq_trace]
  have htr_d := hasDerivAt_trace_transpose_mul hR_d hR_d
  have hhalf := htr_d.const_mul (1 / 2 : ℝ)
  rw [← hf_eq] at hhalf
  refine hhalf.congr_deriv ?_
  have hsym_tr : ((R t₀)ᵀ * R').trace = (R'ᵀ * R t₀).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h_van : (((γ t₀).1 * Δᵀ * M)ᵀ * R t₀).trace = 0 := by
    have h1 : ((γ t₀).1 * Δᵀ * M)ᵀ * R t₀ = (Mᵀ * Δ) * ((γ t₀).1ᵀ * R t₀) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hXR : (γ t₀).1ᵀ * R t₀ = 0 := by
      simp only [R, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (γ t₀).1ᵀ,
        (γ t₀).2, Matrix.one_mul, sub_self, Matrix.zero_mul]
    rw [h1, hXR, Matrix.mul_zero, Matrix.trace_zero]
  have h_grad : (-(Δ * (γ t₀).1ᵀ * M)ᵀ * R t₀).trace =
      ((riemGradFull M (γ t₀).1)ᵀ * Δ).trace := by
    have hRsym : (1 - (γ t₀).1 * (γ t₀).1ᵀ)ᵀ = 1 - (γ t₀).1 * (γ t₀).1ᵀ := by
      simp [Matrix.transpose_sub]
    have hcomm := Matrix.trace_mul_comm (Mᵀ * (γ t₀).1) (Δᵀ * R t₀)
    have htr_t := Matrix.trace_transpose (Δᵀ * (R t₀ * (Mᵀ * (γ t₀).1)))
    calc (-(Δ * (γ t₀).1ᵀ * M)ᵀ * R t₀).trace
        = -((Mᵀ * (γ t₀).1) * (Δᵀ * R t₀)).trace := by
          simp only [Matrix.neg_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.trace_neg, Matrix.mul_assoc]
      _ = -(Δᵀ * (R t₀ * (Mᵀ * (γ t₀).1))).trace := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = -((Δᵀ * (R t₀ * (Mᵀ * (γ t₀).1)))ᵀ).trace := by rw [htr_t]
      _ = ((riemGradFull M (γ t₀).1)ᵀ * Δ).trace := by
          simp only [R, riemGradFull_def, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg,
            Matrix.transpose_mul, Matrix.transpose_transpose, hRsym, Matrix.mul_assoc]
  have hR'sum : R'ᵀ * R t₀ = -(Δ * (γ t₀).1ᵀ * M)ᵀ * R t₀ - ((γ t₀).1 * Δᵀ * M)ᵀ * R t₀ := by
    simp only [R', Matrix.neg_mul, Matrix.add_mul, Matrix.transpose_neg, Matrix.transpose_add,
      neg_add_rev, sub_eq_add_neg, add_comm]
  rw [hsym_tr, ← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul, hR'sum,
    Matrix.trace_sub, h_van, sub_zero, h_grad]

/-- Second derivative of $f_{\mathrm{full}}$ along a horizontal Stiefel curve $\gamma$ whose
acceleration at $t_0$ has zero horizontal projection $(I_m - \gamma(t_0)\gamma(t_0)^\top)\gamma''
= 0$. -/
theorem secondDeriv_fFull_along_geodesic {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ → StiefelElem m r) (γ' : ℝ → Matrix (Fin m) (Fin r) ℝ)
    {Δ γ'' : Matrix (Fin m) (Fin r) ℝ} {t₀ : ℝ}
    (hγ : HasDerivAt (fun t ↦ (γ t).1) Δ t₀)
    (hγ'_at : γ' t₀ = Δ)
    (hγ'_d : HasDerivAt γ' γ'' t₀)
    (hΔ : Δ ∈ tangentSubspace (γ t₀).1)
    (hacc : (1 - (γ t₀).1 * (γ t₀).1ᵀ) * γ'' = 0) :
    HasDerivAt (fun t ↦ ((riemGradFull M (γ t).1)ᵀ * γ' t).trace)
      (riemHessFullQuad M (γ t₀).1 Δ) t₀ := by
  let G : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t ↦ riemGradFull M (γ t).1
  let P : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦ 1 - (γ t).1 * (γ t).1ᵀ
  let P' : Matrix (Fin m) (Fin m) ℝ := -(Δ * (γ t₀).1ᵀ + (γ t₀).1 * Δᵀ)
  have hP_d : HasDerivAt P P' t₀ := by
    have h1 := hasDerivAt_matrix_mul hγ (hasDerivAt_matrix_transpose hγ)
    exact (hasDerivAt_const t₀ 1).sub h1 |>.congr_deriv (by ext i j; simp [P'])
  have hG_d : HasDerivAt G (-(P' * M * Mᵀ * (γ t₀).1 + P t₀ * M * Mᵀ * Δ)) t₀ := by
    have hPM := hasDerivAt_matrix_mul hP_d (hasDerivAt_const t₀ (M * Mᵀ))
    have hPMX := hasDerivAt_matrix_mul hPM hγ
    have hG_eq : G = fun t ↦ -(P t * (M * Mᵀ) * (γ t).1) := by
      ext t; simp [G, P, riemGradFull_def, Matrix.mul_assoc]
    rw [hG_eq]
    refine hPMX.fun_neg.congr_deriv ?_
    ext i j; simp [P', Matrix.mul_assoc, Matrix.add_mul, Matrix.neg_mul]
  have htr := hasDerivAt_trace_transpose_mul hG_d hγ'_d
  refine htr.congr_deriv ?_
  rw [hγ'_at]
  have hG0 : G t₀ = -(P t₀ * M * Mᵀ * (γ t₀).1) := rfl
  have hP_sym : (P t₀)ᵀ = P t₀ := by simp [P, Matrix.transpose_sub]
  have h1 : ((G t₀)ᵀ * γ'').trace = 0 := by
    calc ((G t₀)ᵀ * γ'').trace
        = -((γ t₀).1ᵀ * M * Mᵀ * (P t₀ * γ'')).trace := by
          simp only [hG0, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg,
            Matrix.transpose_mul, Matrix.transpose_transpose, hP_sym, Matrix.mul_assoc]
      _ = 0 := by
          have h0 : P t₀ * γ'' = 0 := hacc
          rw [h0, Matrix.mul_zero, Matrix.trace_zero, neg_zero]
  have h2 : ((-(P' * M * Mᵀ * (γ t₀).1 + P t₀ * M * Mᵀ * Δ))ᵀ * Δ).trace =
      riemHessFullQuad M (γ t₀).1 Δ := by
    have hP'_sym : P'ᵀ = P' := by
      simp only [P', Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, add_comm]
    have hXΔ : (γ t₀).1ᵀ * Δ = 0 := mem_tangentSubspace_iff.mp hΔ
    have hΔtX : Δᵀ * (γ t₀).1 = 0 := by
      rw [← Matrix.transpose_transpose (γ t₀).1, ← Matrix.transpose_mul, hXΔ,
        Matrix.transpose_zero]
    have hPΔ : P t₀ * Δ = Δ := by
      change (1 - (γ t₀).1 * (γ t₀).1ᵀ) * Δ = Δ
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hXΔ, Matrix.mul_zero, sub_zero]
    have htr1 : ((Δ * Δᵀ * M)ᵀ * (P t₀ * M)).trace = (Δᵀ * M * Mᵀ * Δ).trace := by
      have hΔP : Δᵀ * P t₀ = Δᵀ := by
        calc Δᵀ * P t₀ = (P t₀ * Δ)ᵀ := by rw [Matrix.transpose_mul, hP_sym]
          _ = Δᵀ := by rw [hPΔ]
      calc ((Δ * Δᵀ * M)ᵀ * (P t₀ * M)).trace
          = (Mᵀ * Δ * (Δᵀ * P t₀) * M).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = (Mᵀ * Δ * Δᵀ * M).trace := by rw [hΔP]
        _ = (Δᵀ * M * Mᵀ * Δ).trace := by
            have hc := Matrix.trace_mul_comm (Mᵀ * Δ) (Δᵀ * M)
            simpa only [Matrix.mul_assoc] using hc
    have htr_norm : ‖(Δ * (γ t₀).1ᵀ + (γ t₀).1 * Δᵀ) * M‖ ^ 2 =
        ((γ t₀).1ᵀ * M * Mᵀ * (γ t₀).1 * (Δᵀ * Δ)).trace + (Δᵀ * M * Mᵀ * Δ).trace := by
      rw [frobenius_norm_sq_eq_trace]
      have hΔtX' : ∀ Z : Matrix (Fin r) (Fin m) ℝ, Δᵀ * ((γ t₀).1 * Z) = 0 := fun Z ↦ by
        rw [← Matrix.mul_assoc, hΔtX, Matrix.zero_mul]
      have hXΔ' : ∀ Z : Matrix (Fin r) (Fin m) ℝ, (γ t₀).1ᵀ * (Δ * Z) = 0 := fun Z ↦ by
        rw [← Matrix.mul_assoc, hXΔ, Matrix.zero_mul]
      have hXX' : ∀ Z : Matrix (Fin r) (Fin m) ℝ, (γ t₀).1ᵀ * ((γ t₀).1 * Z) = Z := fun Z ↦ by
        rw [← Matrix.mul_assoc, (γ t₀).2, Matrix.one_mul]
      have hmid : ((γ t₀).1 * Δᵀ + Δ * (γ t₀).1ᵀ) * (Δ * (γ t₀).1ᵀ + (γ t₀).1 * Δᵀ) =
          (γ t₀).1 * (Δᵀ * Δ) * (γ t₀).1ᵀ + Δ * Δᵀ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hΔtX', hXΔ', hXX',
          Matrix.mul_zero, add_zero, zero_add]
      have hmul : ((Δ * (γ t₀).1ᵀ + (γ t₀).1 * Δᵀ) * M)ᵀ *
            ((Δ * (γ t₀).1ᵀ + (γ t₀).1 * Δᵀ) * M) =
          Mᵀ * (γ t₀).1 * (Δᵀ * Δ) * (γ t₀).1ᵀ * M + Mᵀ * Δ * Δᵀ * M := by
        calc ((Δ * (γ t₀).1ᵀ + (γ t₀).1 * Δᵀ) * M)ᵀ *
              ((Δ * (γ t₀).1ᵀ + (γ t₀).1 * Δᵀ) * M)
            = Mᵀ * (((γ t₀).1 * Δᵀ + Δ * (γ t₀).1ᵀ) *
                (Δ * (γ t₀).1ᵀ + (γ t₀).1 * Δᵀ)) * M := by
              rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul,
                Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
                add_comm (Δ * (γ t₀).1ᵀ)]
              simp only [Matrix.mul_assoc]
          _ = Mᵀ * ((γ t₀).1 * (Δᵀ * Δ) * (γ t₀).1ᵀ + Δ * Δᵀ) * M := by rw [hmid]
          _ = Mᵀ * (γ t₀).1 * (Δᵀ * Δ) * (γ t₀).1ᵀ * M + Mᵀ * Δ * Δᵀ * M := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [hmul, Matrix.trace_add]
      have ha : (Mᵀ * (γ t₀).1 * (Δᵀ * Δ) * (γ t₀).1ᵀ * M).trace =
          ((γ t₀).1ᵀ * M * Mᵀ * (γ t₀).1 * (Δᵀ * Δ)).trace := by
        have hc := Matrix.trace_mul_comm (Mᵀ * (γ t₀).1 * (Δᵀ * Δ)) ((γ t₀).1ᵀ * M)
        simpa only [Matrix.mul_assoc] using hc
      have hb : (Mᵀ * Δ * Δᵀ * M).trace = (Δᵀ * M * Mᵀ * Δ).trace := by
        have hc := Matrix.trace_mul_comm (Mᵀ * Δ) (Δᵀ * M)
        simpa only [Matrix.mul_assoc] using hc
      rw [ha, hb]
    have h_part1 : -((P' * M * Mᵀ * (γ t₀).1)ᵀ * Δ).trace =
        ((γ t₀).1ᵀ * M * Mᵀ * (γ t₀).1 * (Δᵀ * Δ)).trace := by
      have hP'Δ : P' * Δ = -((γ t₀).1 * (Δᵀ * Δ)) := by
        simp only [P', Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc, hXΔ, Matrix.mul_zero,
          zero_add]
      calc -((P' * M * Mᵀ * (γ t₀).1)ᵀ * Δ).trace
          = -((γ t₀).1ᵀ * M * Mᵀ * (P' * Δ)).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP'_sym, Matrix.mul_assoc]
        _ = ((γ t₀).1ᵀ * M * Mᵀ * (γ t₀).1 * (Δᵀ * Δ)).trace := by
            rw [hP'Δ, Matrix.mul_neg, Matrix.trace_neg, neg_neg]
            simp only [Matrix.mul_assoc]
    have h_part2 : -((P t₀ * M * Mᵀ * Δ)ᵀ * Δ).trace = -(Δᵀ * M * Mᵀ * Δ).trace := by
      calc -((P t₀ * M * Mᵀ * Δ)ᵀ * Δ).trace
          = -(Δᵀ * M * Mᵀ * (P t₀ * Δ)).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP_sym, Matrix.mul_assoc]
        _ = -(Δᵀ * M * Mᵀ * Δ).trace := by rw [hPΔ]
    calc ((-(P' * M * Mᵀ * (γ t₀).1 + P t₀ * M * Mᵀ * Δ))ᵀ * Δ).trace
        = -((P' * M * Mᵀ * (γ t₀).1)ᵀ * Δ).trace + -((P t₀ * M * Mᵀ * Δ)ᵀ * Δ).trace := by
          simp only [Matrix.transpose_neg, Matrix.transpose_add, Matrix.neg_mul, Matrix.add_mul,
            Matrix.trace_neg, Matrix.trace_add, neg_add]
      _ = ((γ t₀).1ᵀ * M * Mᵀ * (γ t₀).1 * (Δᵀ * Δ)).trace - (Δᵀ * M * Mᵀ * Δ).trace := by
          rw [h_part1, h_part2]; ring
      _ = -2 * ((Δ * Δᵀ * M)ᵀ * (P t₀ * M)).trace +
            ‖(Δ * (γ t₀).1ᵀ + (γ t₀).1 * Δᵀ) * M‖ ^ 2 := by
          rw [htr1, htr_norm]; ring
      _ = riemHessFullQuad M (γ t₀).1 Δ := rfl
  rw [h2, h1, add_zero]

/-- Intrinsic Riemannian gradient of `fFull M` equals `riemGradFull M X.1`. -/
@[simp]
theorem grassmannGrad_fFull {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : StiefelElem m r) :
    grassmannGrad (fFull M) X = riemGradFull M X.1 := by
  let skewMap : Matrix (Fin m) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := fun E ↦ tangentProj X.1 E * X.1ᵀ - X.1 * (tangentProj X.1 E)ᵀ
      map_add' := fun D₁ D₂ ↦ by
        simp only [tangentProj_add, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]; abel
      map_smul' := fun c D ↦ by
        simp only [tangentProj_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
          RingHom.id_apply, smul_sub] }
  let S : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    skewMap.toContinuousLinearMap
  have hexp_diff : DifferentiableAt ℝ (fun E ↦ NormedSpace.exp (S E)) 0 := by
    have h0 : HasFDerivAt NormedSpace.exp (1 : Matrix (Fin m) (Fin m) ℝ →L[ℝ] _) (S 0) := by
      rw [map_zero S]; exact hasFDerivAt_exp_zero
    exact (h0.comp 0 S.hasFDerivAt).differentiableAt
  have hZ_entry : ∀ (a : Fin m) (b : Fin r),
      DifferentiableAt ℝ (fun E : Matrix (Fin m) (Fin r) ℝ ↦ (geodesicLift X E 1).1 a b) 0 := by
    intro a b
    have heq : (fun E : Matrix (Fin m) (Fin r) ℝ ↦ (geodesicLift X E 1).1 a b) =
        fun E ↦ ∑ k : Fin m, NormedSpace.exp (S E) a k * X.1 k b := by
      ext E
      rw [geodesicLift_val_eq_exp_skew_mul, one_smul]
      simp [S, skewMap, Matrix.mul_apply]
    rw [heq]
    exact DifferentiableAt.fun_sum fun k _ ↦
      ((differentiableAt_pi.mp (differentiableAt_pi.mp hexp_diff a) k).mul_const (X.1 k b))
  let Rmat : Matrix (Fin m) (Fin r) ℝ → Matrix (Fin m) (Fin n) ℝ :=
    fun E ↦ (1 - (geodesicLift X E 1).1 * (geodesicLift X E 1).1ᵀ) * M
  have hR_entry : ∀ (i : Fin m) (j : Fin n),
      DifferentiableAt ℝ (fun E ↦ Rmat E i j) 0 := fun i j ↦ by
    have heq : (fun E ↦ Rmat E i j) = fun E ↦
        ∑ k : Fin m,
          ((1 : Matrix (Fin m) (Fin m) ℝ) i k -
            ∑ l : Fin r, (geodesicLift X E 1).1 i l * (geodesicLift X E 1).1 k l) * M k j := by
      ext E; simp [Rmat, Matrix.mul_apply, Matrix.sub_apply]
    rw [heq]
    refine DifferentiableAt.fun_sum fun k _ ↦
      (DifferentiableAt.sub (differentiableAt_const _) ?_).mul_const (M k j)
    exact DifferentiableAt.fun_sum fun l _ ↦ (hZ_entry i l).mul (hZ_entry k l)
  have hf_diff : DifferentiableAt ℝ
      (fun E : Matrix (Fin m) (Fin r) ℝ ↦ fFull M ⟦geodesicLift X E 1⟧) 0 := by
    have heq : (fun E : Matrix (Fin m) (Fin r) ℝ ↦ fFull M ⟦geodesicLift X E 1⟧) =
        fun E ↦ (1 / 2 : ℝ) * ∑ j : Fin n, ∑ i : Fin m, Rmat E i j * Rmat E i j := by
      ext E
      rw [fFull_mk]
      change (1 / 2 : ℝ) * ‖Rmat E‖ ^ 2 = _
      rw [frobenius_norm_sq_eq_trace]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]
    exact DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun j _ ↦
      DifferentiableAt.fun_sum fun i _ ↦ (hR_entry i j).mul (hR_entry i j)) _
  ext i j
  rw [grassmannGrad_apply_of_differentiableAt hf_diff i j]
  let Eij : Matrix (Fin m) (Fin r) ℝ := Matrix.single i j 1
  have hd := hasDerivAt_fFull_eq_inner_riemGradFull M (geodesicLift X Eij)
    (hasDerivAt_geodesicLift_zero X Eij)
  rw [hd.deriv, geodesicLift_zero]
  have hinner : ((riemGradFull M X.1)ᵀ * tangentProj X.1 Eij).trace =
      ⟪riemGradFull M X.1, Eij⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (riemGradFull M X.1),
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      ← inner_tangentProj_left, tangentProj_eq_self_of_mem (riemGradFull_mem_tangentSubspace M X)]
  rw [hinner, Matrix.frobenius_real_inner_eq_sum_mul]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Eij, ha.symm])
    (fun h ↦ (h (Finset.mem_univ i)).elim)]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Eij, hb.symm])
    (fun h ↦ (h (Finset.mem_univ j)).elim)]
  simp [Eij]

/-- Masked inner-product identity for the Riemannian gradient of `fFull`: for any
$\Delta \in \mathbb{R}^{m \times r}$ (in particular any $\Delta \in T_X \mathrm{Gr}(m, r)$),
$\langle \mathrm{grad}\, f_{\mathrm{full}}(X), \Delta \rangle = -\langle (\Delta X^\top +
X \Delta^\top) M, (I_m - X X^\top) M \rangle_{\mathrm{univ}}$. -/
theorem inner_grassmannGrad_fFull_eq_masked {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : StiefelElem m r) (Δ : Matrix (Fin m) (Fin r) ℝ) :
    ⟪grassmannGrad (fFull M) X, Δ⟫_ℝ =
      -maskedInner Set.univ ((Δ * X.1ᵀ + X.1 * Δᵀ) * M) ((1 - X.1 * X.1ᵀ) * M) := by
  rw [grassmannGrad_fFull, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, maskedInner_def, maskMatrix_univ, maskMatrix_univ]
  have hPsym : (1 - X.1 * X.1ᵀ)ᵀ = 1 - X.1 * X.1ᵀ := by simp [Matrix.transpose_sub]
  have hXP : X.1ᵀ * (1 - X.1 * X.1ᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, X.2, Matrix.one_mul, sub_self]
  have hvan : ((X.1 * Δᵀ * M)ᵀ * ((1 - X.1 * X.1ᵀ) * M)).trace = (0 : ℝ) := by
    have h1 : (X.1 * Δᵀ * M)ᵀ * ((1 - X.1 * X.1ᵀ) * M) =
        Mᵀ * Δ * (X.1ᵀ * (1 - X.1 * X.1ᵀ)) * M := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1, hXP, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hcomm := Matrix.trace_mul_comm (Mᵀ * X.1) (Δᵀ * ((1 - X.1 * X.1ᵀ) * M))
  have htr_t := Matrix.trace_transpose (Δᵀ * ((1 - X.1 * X.1ᵀ) * M * (Mᵀ * X.1)))
  have hmain : ((Δ * X.1ᵀ * M)ᵀ * ((1 - X.1 * X.1ᵀ) * M)).trace =
      -((riemGradFull M X.1)ᵀ * Δ).trace := by
    calc ((Δ * X.1ᵀ * M)ᵀ * ((1 - X.1 * X.1ᵀ) * M)).trace
        = ((Mᵀ * X.1) * (Δᵀ * ((1 - X.1 * X.1ᵀ) * M))).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Δᵀ * ((1 - X.1 * X.1ᵀ) * M * (Mᵀ * X.1))).trace := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = ((Δᵀ * ((1 - X.1 * X.1ᵀ) * M * (Mᵀ * X.1)))ᵀ).trace := by rw [← htr_t]
      _ = -((riemGradFull M X.1)ᵀ * Δ).trace := by
          simp only [riemGradFull_def, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg,
            Matrix.transpose_mul, Matrix.transpose_transpose, hPsym, Matrix.mul_assoc, neg_neg]
  rw [Matrix.add_mul, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, hvan, add_zero,
    hmain, neg_neg]

/-- Intrinsic Riemannian Hessian of `fFull M` along $\Delta \in T_X \mathrm{Gr}(m, r)$ equals
`riemHessFullQuad M X.1 Δ`. -/
theorem grassmannHess_fFull {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : StiefelElem m r) {Δ : Matrix (Fin m) (Fin r) ℝ} (hΔ : Δ ∈ tangentSubspace X.1) :
    grassmannHess (fFull M) X Δ = riemHessFullQuad M X.1 Δ := by
  have hproj : tangentProj X.1 Δ = Δ := tangentProj_eq_self_of_mem hΔ
  have hXΔ : X.1ᵀ * Δ = 0 := mem_tangentSubspace_iff.mp hΔ
  have hΔX : Δᵀ * X.1 = 0 := by
    rw [← Matrix.transpose_transpose X.1, ← Matrix.transpose_mul, hXΔ, Matrix.transpose_zero]
  let A : Matrix (Fin m) (Fin m) ℝ := Δ * X.1ᵀ - X.1 * Δᵀ
  have hskew : Aᵀ + A = 0 := by
    simp only [A, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
    abel
  have hAX : A * X.1 = Δ := by
    calc (Δ * X.1ᵀ - X.1 * Δᵀ) * X.1 = Δ * (X.1ᵀ * X.1) - X.1 * (Δᵀ * X.1) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Δ := by rw [X.2, hΔX, Matrix.mul_one, Matrix.mul_zero, sub_zero]
  have hAΔ : A * Δ = -(X.1 * (Δᵀ * Δ)) := by
    calc (Δ * X.1ᵀ - X.1 * Δᵀ) * Δ = Δ * (X.1ᵀ * Δ) - X.1 * (Δᵀ * Δ) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = -(X.1 * (Δᵀ * Δ)) := by rw [hXΔ, Matrix.mul_zero, zero_sub]
  let γ : ℝ → StiefelElem m r := geodesicLift X Δ
  let γ' : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t ↦ NormedSpace.exp (t • A) * Δ
  have hγ_val : ∀ t : ℝ, (γ t).1 = NormedSpace.exp (t • A) * X.1 := fun t ↦ by
    simpa only [γ, hproj] using geodesicLift_val_eq_exp_skew_mul X Δ t
  have hγ_d : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).1) (γ' t) t := fun t ↦ by
    have hd := hasDerivAt_matrix_mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)
      (hasDerivAt_const t X.1)
    have heq : (fun s ↦ (γ s).1) = fun s ↦ NormedSpace.exp (s • A) * X.1 := funext hγ_val
    rw [heq]
    exact hd.congr_deriv (by
      dsimp only [γ']; rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc, hAX]; rfl)
  have hexp_orth : ∀ t : ℝ, (NormedSpace.exp (t • A))ᵀ * NormedSpace.exp (t • A) = 1 := by
    have hconst : ∀ s : ℝ,
        HasDerivAt (fun u ↦ (NormedSpace.exp (u • A))ᵀ * NormedSpace.exp (u • A)) 0 s :=
      fun s ↦ by
        have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s
        have hm := hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hE) hE
        refine hm.congr_deriv ?_
        calc (A * NormedSpace.exp (s • A))ᵀ * NormedSpace.exp (s • A) +
              (NormedSpace.exp (s • A))ᵀ * (A * NormedSpace.exp (s • A))
            = (NormedSpace.exp (s • A))ᵀ * (Aᵀ + A) * NormedSpace.exp (s • A) := by
              simp only [Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          _ = 0 := by rw [hskew, Matrix.mul_zero, Matrix.zero_mul]
    intro t
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.transpose_one, Matrix.mul_one] using
      is_const_of_deriv_eq_zero (fun s ↦ (hconst s).differentiableAt)
        (fun s ↦ (hconst s).deriv) t 0
  have htan_all : ∀ t : ℝ, γ' t ∈ tangentSubspace (γ t).1 := fun t ↦ by
    rw [mem_tangentSubspace_iff, hγ_val t]
    calc (NormedSpace.exp (t • A) * X.1)ᵀ * (NormedSpace.exp (t • A) * Δ)
        = X.1ᵀ * ((NormedSpace.exp (t • A))ᵀ * NormedSpace.exp (t • A)) * Δ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = X.1ᵀ * Δ := by rw [hexp_orth t, Matrix.mul_one]
      _ = 0 := hXΔ
  have hγ'_d0 : HasDerivAt γ' (-(X.1 * (Δᵀ * Δ))) 0 := by
    have hd := hasDerivAt_matrix_mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0)
      (hasDerivAt_const (0 : ℝ) Δ)
    exact hd.congr_deriv (by
      rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_zero, add_zero, hAΔ])
  have hγ'0 : γ' 0 = Δ := by simp [γ']
  have hγ0 : γ 0 = X := geodesicLift_zero X Δ
  have hacc : (1 - (γ 0).1 * (γ 0).1ᵀ) * (-(X.1 * (Δᵀ * Δ))) = 0 := by
    rw [hγ0, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, X.2, Matrix.mul_one, sub_self, Matrix.zero_mul, neg_zero]
  have hderiv1 : (deriv fun s ↦ fFull M ⟦γ s⟧) =
      fun t ↦ ((riemGradFull M (γ t).1)ᵀ * γ' t).trace :=
    funext fun t ↦ (hasDerivAt_fFull_eq_inner_riemGradFull M γ (hγ_d t)).deriv
  have hderiv2 := secondDeriv_fFull_along_geodesic M γ γ' (hγ_d 0) rfl hγ'_d0 (htan_all 0) hacc
  rw [grassmannHess_def, hderiv1, hderiv2.deriv, hγ0, hγ'0]

/-- Masked inner-product and norm decomposition for the Riemannian Hessian of `fFull`: for any
$\Delta \in T_X \mathrm{Gr}(m, r)$,
$\mathrm{hess}\, f_{\mathrm{full}}(X)[\Delta, \Delta] =
-2 \langle \Delta \Delta^\top M, (I_m - X X^\top) M \rangle_{\mathrm{univ}} +
\|(\Delta X^\top + X \Delta^\top) M\|_{\mathrm{univ}}^2$. -/
theorem grassmannHess_fFull_eq_masked {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : StiefelElem m r) {Δ : Matrix (Fin m) (Fin r) ℝ} (hΔ : Δ ∈ tangentSubspace X.1) :
    grassmannHess (fFull M) X Δ =
      -2 * maskedInner Set.univ (Δ * Δᵀ * M) ((1 - X.1 * X.1ᵀ) * M) +
        maskedNorm Set.univ ((Δ * X.1ᵀ + X.1 * Δᵀ) * M) ^ 2 := by
  rw [grassmannHess_fFull M X hΔ, riemHessFullQuad_def, maskedInner_def, maskedNorm_sq,
    maskedInner_def, maskMatrix_univ, maskMatrix_univ, maskMatrix_univ,
    ← frobenius_norm_sq_eq_trace]

end GrassmannCalculus

/-! ### 2. Gradient Characterization, Norm Bounds, Critical Points, and Hessian Identity -/

section GradientAndHessianTheorems

/-- Compact gradient identity under `PrincipalAlignment` for $p = [X_{\mathrm{p}}]$ and
$M = U \Sigma V^\top$:
$\mathrm{grad}\, f_{\mathrm{full}}(X_{\mathrm{p}}) =
-\Delta_{\mathrm{p}} \sin(\Theta)\,\Xi\,\cos(\Theta)$. -/
theorem grassmannGrad_fFull_principalAlignment {m n r : ℕ} (G : GroundTruthSVD m n r)
    {p : GrassmannQuot m r} (P : PrincipalAlignment G.U p) :
    let θ := principalAngle p ⟦G.U⟧
    grassmannGrad (fFull G.matrix) P.Xp =
      -(P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ *
        Matrix.diagonal (fun i ↦ Real.cos (θ i))) := by
  intro θ
  rw [grassmannGrad_fFull, riemGradFull_def]
  have hP : (1 - P.Xp.1 * P.Xp.1ᵀ) * G.matrix =
      P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.Qᵀ *
        Matrix.diagonal G.σ * G.V.1ᵀ := by
    calc (1 - P.Xp.1 * P.Xp.1ᵀ) * G.matrix
        = ((1 - P.Xp.1 * P.Xp.1ᵀ) * P.Up.1) * P.Qᵀ * Matrix.diagonal G.σ * G.V.1ᵀ := by
          rw [G.matrix_def, P.U_val_eq]; simp only [Matrix.mul_assoc]
      _ = P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.Qᵀ *
            Matrix.diagonal G.σ * G.V.1ᵀ := by rw [P.residual]
  have hMX : G.matrixᵀ * P.Xp.1 =
      G.V.1 * Matrix.diagonal G.σ * P.Q * Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
    have hUX : P.Up.1ᵀ * P.Xp.1 = Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
      calc P.Up.1ᵀ * P.Xp.1 = (P.Xp.1ᵀ * P.Up.1)ᵀ := by simp [Matrix.transpose_mul]
        _ = Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
            rw [P.align, Matrix.diagonal_transpose]
    calc G.matrixᵀ * P.Xp.1
        = (G.V.1 * Matrix.diagonal G.σ * G.U.1ᵀ) * P.Xp.1 := by
          rw [G.matrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = G.V.1 * Matrix.diagonal G.σ * (P.Q * (P.Up.1ᵀ * P.Xp.1)) := by
          rw [P.U_val_eq]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc]
      _ = G.V.1 * Matrix.diagonal G.σ * P.Q * Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
          rw [hUX]; simp only [Matrix.mul_assoc]
  have hdiag : Matrix.diagonal G.σ * Matrix.diagonal G.σ =
      Matrix.diagonal (fun i ↦ G.σ i ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; rw [sq]
  congr 1
  calc (1 - P.Xp.1 * P.Xp.1ᵀ) * G.matrix * G.matrixᵀ * P.Xp.1
      = ((1 - P.Xp.1 * P.Xp.1ᵀ) * G.matrix) * (G.matrixᵀ * P.Xp.1) := by
        simp only [Matrix.mul_assoc]
    _ = P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.Qᵀ *
          Matrix.diagonal G.σ * (G.V.1ᵀ * G.V.1) * Matrix.diagonal G.σ * P.Q *
          Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
        rw [hP, hMX]; simp only [Matrix.mul_assoc]
    _ = P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) *
          (P.Qᵀ * (Matrix.diagonal G.σ * Matrix.diagonal G.σ) * P.Q) *
          Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
        rw [G.V.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ *
          Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
        rw [hdiag, PrincipalAlignment.xi_def]

/-- Exact Frobenius norm squared of the Riemannian gradient under `PrincipalAlignment`:
$\|\mathrm{grad}\, f_{\mathrm{full}}(X_{\mathrm{p}})\|_F^2 =
\sum_{i,j} \cos^2(\theta_i)\sin^2(\theta_j)\Xi_{i,j}^2$. -/
theorem norm_sq_grassmannGrad_fFull_eq {m n r : ℕ} (G : GroundTruthSVD m n r)
    {p : GrassmannQuot m r} (P : PrincipalAlignment G.U p) :
    let θ := principalAngle p ⟦G.U⟧
    ‖grassmannGrad (fFull G.matrix) P.Xp‖ ^ 2 =
      ∑ i : Fin r, ∑ j : Fin r,
        Real.cos (θ i) ^ 2 * Real.sin (θ j) ^ 2 * (P.xi G.σ i j) ^ 2 := by
  intro θ
  rw [grassmannGrad_fFull_principalAlignment G P, norm_neg, frobenius_norm_sq_eq_trace]
  have hS : Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.Δpᵀ * P.Δp *
      Matrix.diagonal (fun i ↦ Real.sin (θ i)) =
      Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) := by
    have hgs := P.gram_sin
    calc Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.Δpᵀ * P.Δp *
          Matrix.diagonal (fun i ↦ Real.sin (θ i))
        = (P.Δpᵀ * P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)))ᵀ *
            Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ Real.sin (θ i)) * Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
          rw [hgs, Matrix.diagonal_transpose]
      _ = Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) := by
          rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; rw [sq]
  have hXisym : (P.xi G.σ)ᵀ = P.xi G.σ := P.xi_isSymm G.σ
  have h1 : (P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ *
        Matrix.diagonal (fun i ↦ Real.cos (θ i)))ᵀ *
        (P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ *
          Matrix.diagonal (fun i ↦ Real.cos (θ i))) =
      Matrix.diagonal (fun i ↦ Real.cos (θ i)) *
        (P.xi G.σ * Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.xi G.σ *
          Matrix.diagonal (fun i ↦ Real.cos (θ i))) := by
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, hXisym, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal fun i ↦ Real.sin (θ i)),
      ← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.Δpᵀ),
      ← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.Δpᵀ * P.Δp), hS]
  rw [h1, Matrix.trace_mul_comm (Matrix.diagonal (fun i ↦ Real.cos (θ i)))]
  have hC : Matrix.diagonal (fun i ↦ Real.cos (θ i)) *
      Matrix.diagonal (fun i ↦ Real.cos (θ i)) =
      Matrix.diagonal (fun i ↦ Real.cos (θ i) ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; rw [sq]
  have h2 : (P.xi G.σ * Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.xi G.σ *
        Matrix.diagonal (fun i ↦ Real.cos (θ i)) *
        Matrix.diagonal (fun i ↦ Real.cos (θ i))).trace =
      (Matrix.diagonal (fun i ↦ Real.cos (θ i) ^ 2) * P.xi G.σ *
        Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.xi G.σ).trace := by
    rw [Matrix.mul_assoc (P.xi G.σ * _ * P.xi G.σ), hC]
    have hc := Matrix.trace_mul_comm (P.xi G.σ * Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) *
      P.xi G.σ) (Matrix.diagonal (fun i ↦ Real.cos (θ i) ^ 2))
    simpa only [Matrix.mul_assoc] using hc
  rw [h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxi_sym : ∀ j : Fin r, P.xi G.σ j i = P.xi G.σ i j := fun j ↦
    congrFun (congrFun hXisym i) j
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hxi_sym j]; ring

/-- Gradient norm lower bound: for any ground truth $M = U \Sigma V^\top$ of rank $r > 0$ and any
$X \in \mathrm{St}(m, r)$,
$\frac{\sigma_{\min}^4}{4}\|\sin(2\Theta([X], [U]))\|_F^2 \le
\|\mathrm{grad}\, f_{\mathrm{full}}(X)\|_F^2$. -/
theorem norm_sq_grassmannGrad_fFull_ge_lower {m n r : ℕ} (hr : 0 < r)
    (G : GroundTruthSVD m n r) (X : StiefelElem m r) :
    let θ := principalAngle ⟦X⟧ ⟦G.U⟧
    (1 / 4 : ℝ) * sigmaMin G.σ hr ^ 4 * (∑ i : Fin r, Real.sin (2 * θ i) ^ 2) ≤
      ‖grassmannGrad (fFull G.matrix) X‖ ^ 2 := by
  intro θ
  let p : GrassmannQuot m r := ⟦X⟧
  obtain ⟨P⟩ := PrincipalAlignment.nonempty G.U p
  obtain ⟨Q, hQ, hX_eq⟩ : GrassmannRel P.Xp X := Quotient.exact P.mk_Xp
  have hnorm_eq : ‖grassmannGrad (fFull G.matrix) X‖ =
      ‖grassmannGrad (fFull G.matrix) P.Xp‖ :=
    (congrArg (fun Z ↦ ‖grassmannGrad (fFull G.matrix) Z‖) (Subtype.ext hX_eq)).trans
      (norm_grassmannGrad_mul_orthogonal (fFull G.matrix) P.Xp hQ)
  rw [hnorm_eq, norm_sq_grassmannGrad_fFull_eq G P, Finset.mul_sum]
  dsimp only [θ, p]
  have hdiag : ∑ i : Fin r,
        Real.cos (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 *
          Real.sin (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 * (P.xi G.σ i i) ^ 2 ≤
      ∑ i : Fin r, ∑ j : Fin r,
        Real.cos (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 *
          Real.sin (principalAngle ⟦X⟧ ⟦G.U⟧ j) ^ 2 * (P.xi G.σ i j) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum
        (f := fun j ↦ Real.cos (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 *
          Real.sin (principalAngle ⟦X⟧ ⟦G.U⟧ j) ^ 2 * (P.xi G.σ i j) ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  refine le_trans ?_ hdiag
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hqi : sigmaMin G.σ hr ^ 2 ≤ P.xi G.σ i i :=
    (P.xi_diag_bounds G.σ hr (fun k ↦ (G.σ_pos k).le) i).1
  have hq4 : sigmaMin G.σ hr ^ 4 ≤ (P.xi G.σ i i) ^ 2 := by
    have hnn : 0 ≤ sigmaMin G.σ hr ^ 2 := sq_nonneg _
    nlinarith
  have hsin2 : (1 / 4 : ℝ) * Real.sin (2 * principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 =
      Real.cos (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 *
        Real.sin (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 := by
    rw [Real.sin_two_mul]; ring
  calc (1 / 4 : ℝ) * sigmaMin G.σ hr ^ 4 * Real.sin (2 * principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2
      = sigmaMin G.σ hr ^ 4 *
          (Real.cos (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 *
            Real.sin (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2) := by
        rw [← hsin2]; ring
    _ ≤ (P.xi G.σ i i) ^ 2 *
          (Real.cos (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 *
            Real.sin (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2) :=
        mul_le_mul_of_nonneg_right hq4 (by positivity)
    _ = Real.cos (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 *
          Real.sin (principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 * (P.xi G.σ i i) ^ 2 := by ring

/-- Exact gradient norm identity when all singular values of $M$ coincide ($\sigma_i = \sigma_0$):
$\|\mathrm{grad}\, f_{\mathrm{full}}(X)\|_F^2 = \frac{\sigma_0^4}{4}\|\sin(2\Theta)\|_F^2$. -/
theorem norm_sq_grassmannGrad_fFull_eq_of_const_sigma {m n r : ℕ} (G : GroundTruthSVD m n r)
    {σ₀ : ℝ} (hσ : ∀ i : Fin r, G.σ i = σ₀) (X : StiefelElem m r) :
    let θ := principalAngle ⟦X⟧ ⟦G.U⟧
    ‖grassmannGrad (fFull G.matrix) X‖ ^ 2 =
      (1 / 4 : ℝ) * σ₀ ^ 4 * ∑ i : Fin r, Real.sin (2 * θ i) ^ 2 := by
  intro θ
  let p : GrassmannQuot m r := ⟦X⟧
  obtain ⟨P⟩ := PrincipalAlignment.nonempty G.U p
  obtain ⟨Q, hQ, hX_eq⟩ : GrassmannRel P.Xp X := Quotient.exact P.mk_Xp
  have hnorm_eq : ‖grassmannGrad (fFull G.matrix) X‖ =
      ‖grassmannGrad (fFull G.matrix) P.Xp‖ :=
    (congrArg (fun Z ↦ ‖grassmannGrad (fFull G.matrix) Z‖) (Subtype.ext hX_eq)).trans
      (norm_grassmannGrad_mul_orthogonal (fFull G.matrix) P.Xp hQ)
  have hQtQ : P.Qᵀ * P.Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp P.Q_mem
  have hxi : P.xi G.σ = σ₀ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [PrincipalAlignment.xi_def]
    have hdiag : Matrix.diagonal (fun i ↦ G.σ i ^ 2) = σ₀ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, hσ]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQtQ]
  rw [hnorm_eq, norm_sq_grassmannGrad_fFull_eq G P, Finset.mul_sum]
  dsimp only [θ, p]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [hxi, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [Real.sin_two_mul]; ring
  · intro j _ hji
    simp [hxi, Matrix.one_apply_ne (Ne.symm hji)]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Counterexample on $\mathrm{Gr}(4, 2)$ ($2 r \le m \le n$, ordered singular values
$\sigma_0 = 2 > \sigma_1 = 1 > 0$) showing that the upper bound
$\frac{\sigma_{\max}^4}{4}\|\sin(2\Theta)\|_F^2$ fails and having $\theta_i \in \{0, \pi / 2\}$
does not imply $\mathrm{grad}\, f_{\mathrm{full}}(X) = 0$. -/
theorem exists_norm_sq_grassmannGrad_fFull_gt_upper :
    ∃ (G : GroundTruthSVD 4 4 2) (X : StiefelElem 4 2),
      Antitone G.σ ∧
      (∀ i : Fin 2, principalAngle (⟦X⟧ : GrassmannQuot 4 2) ⟦G.U⟧ i = 0 ∨
        principalAngle (⟦X⟧ : GrassmannQuot 4 2) ⟦G.U⟧ i = Real.pi / 2) ∧
      (1 / 4 : ℝ) * sigmaMax G.σ (by norm_num) ^ 4 *
        (∑ i : Fin 2, Real.sin (2 * principalAngle (⟦X⟧ : GrassmannQuot 4 2) ⟦G.U⟧ i) ^ 2) <
        ‖grassmannGrad (fFull G.matrix) X‖ ^ 2 := by
  let U0 : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hU0 : U0ᵀ * U0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U0, Matrix.mul_apply, Fin.sum_univ_four]
  let U : StiefelElem 4 2 := ⟨U0, hU0⟩
  let s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_inv_sq : s2⁻¹ * s2⁻¹ = 1 / 2 := by
    calc s2⁻¹ * s2⁻¹ = (s2 ^ 2)⁻¹ := by ring
      _ = 1 / 2 := by rw [hs2_sq]; norm_num
  let Xm : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if j = 0 then (if i = 0 ∨ i = 1 then s2⁻¹ else 0)
      else (if i = 2 then 1 else 0)
  have hXm : Xmᵀ * Xm = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Xm, Matrix.mul_apply, Fin.sum_univ_four, Function.swap]; linarith [hs2_inv_sq]
  let X : StiefelElem 4 2 := ⟨Xm, hXm⟩
  let σ : Fin 2 → ℝ := ![2, 1]
  let G : GroundTruthSVD 4 4 2 := ⟨U, U, σ, fun i ↦ by fin_cases i <;> norm_num [σ]⟩
  have hant : Antitone G.σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [G, σ]
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then s2⁻¹ else -s2⁻¹)
      else s2⁻¹
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> linarith [hs2_inv_sq]
  have hang : ∀ i : Fin 2, principalAngle (⟦X⟧ : GrassmannQuot 4 2) ⟦G.U⟧ i = 0 ∨
      principalAngle (⟦X⟧ : GrassmannQuot 4 2) ⟦G.U⟧ i = Real.pi / 2 := by
    let C := Matrix.CompactSVD.mk (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] Q
    have hsvd : C.IsCompactSVD (X.1ᵀ * U.1) := by
      refine (Matrix.CompactSVD.isCompactSVD_iff C (X.1ᵀ * U.1)).mpr
        ⟨by simp [C], (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hQ_orth,
          fun i ↦ by fin_cases i <;> norm_num [C], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [C, Q, X, U, Xm, U0, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
          Function.swap]
    have hord : (C.castRank (min_self 2).symm).IsOrderedThinSVD (X.1ᵀ * U.1) :=
      ⟨hsvd.castRank (min_self 2).symm, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [C]⟩
    intro i; fin_cases i
    · left
      rw [principalAngle_mk]
      have hsv0 : (X.1ᵀ * U.1).singularValue 0 = 1 := by
        simpa [Matrix.singularValue_def, C] using (hord.singularValues_eq ⟨0, by simp⟩).symm
      rw [hsv0, Real.arccos_one]
    · right
      rw [principalAngle_mk]
      have hsv1 : (X.1ᵀ * U.1).singularValue 1 = 0 := by
        simpa [Matrix.singularValue_def, C] using (hord.singularValues_eq ⟨1, by simp⟩).symm
      rw [hsv1, Real.arccos_zero]
  have hsin0 :
      (∑ i : Fin 2, Real.sin (2 * principalAngle (⟦X⟧ : GrassmannQuot 4 2) ⟦G.U⟧ i) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rcases hang i with h | h
      · simp [h]
      · rw [h, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, zero_pow two_ne_zero]
  have hgrad_00 : grassmannGrad (fFull G.matrix) X 0 0 = -(3 / 2 : ℝ) * s2⁻¹ := by
    rw [grassmannGrad_fFull, riemGradFull_def, G.matrix_def]
    simp only [G, U, U0, σ, X, Xm, Matrix.neg_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_four]
    norm_num
    linear_combination (5 * s2⁻¹) * hs2_inv_sq
  have hnorm_pos : 0 < ‖grassmannGrad (fFull G.matrix) X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace]
    let Gm := grassmannGrad (fFull G.matrix) X
    change 0 < (Gmᵀ * Gm).trace
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    have h00_pos : 0 < Gm 0 0 * Gm 0 0 := by
      dsimp only [Gm]
      rw [hgrad_00]
      have hs2_pos : 0 < s2⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
      exact mul_self_pos.mpr (mul_ne_zero (by norm_num) hs2_pos.ne')
    have hterm0 : Gm 0 0 * Gm 0 0 ≤ ∑ k : Fin 4, Gm k 0 * Gm k 0 :=
      Finset.single_le_sum (f := fun k : Fin 4 ↦ Gm k 0 * Gm k 0)
        (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ (0 : Fin 4))
    have hsum0 : (∑ k : Fin 4, Gm k 0 * Gm k 0) ≤
        ∑ j : Fin 2, ∑ k : Fin 4, Gm k j * Gm k j :=
      Finset.single_le_sum (f := fun j : Fin 2 ↦ ∑ k : Fin 4, Gm k j * Gm k j)
        (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)
        (Finset.mem_univ (0 : Fin 2))
    linarith
  refine ⟨G, X, hant, hang, ?_⟩
  rw [hsin0, mul_zero]
  exact hnorm_pos

/-- Exact criticality condition under `PrincipalAlignment`:
$\mathrm{grad}\, f_{\mathrm{full}}(X_{\mathrm{p}}) = 0 \iff \sin(\Theta)\,\Xi\,\cos(\Theta) = 0$. -/
theorem grassmannGrad_fFull_eq_zero_iff_sin_xi_cos {m n r : ℕ} (G : GroundTruthSVD m n r)
    {p : GrassmannQuot m r} (P : PrincipalAlignment G.U p) :
    let θ := principalAngle p ⟦G.U⟧
    grassmannGrad (fFull G.matrix) P.Xp = 0 ↔
      Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ *
        Matrix.diagonal (fun i ↦ Real.cos (θ i)) = 0 := by
  intro θ
  constructor
  · intro h
    have h0 : ‖grassmannGrad (fFull G.matrix) P.Xp‖ ^ 2 = 0 := by
      rw [h, norm_zero, zero_pow two_ne_zero]
    rw [norm_sq_grassmannGrad_fFull_eq G P] at h0
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    have hij_sq : Real.cos (θ j) ^ 2 * Real.sin (θ i) ^ 2 * (P.xi G.σ j i) ^ 2 = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ by positivity).mp h0 j (Finset.mem_univ j)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by positivity).mp hi i (Finset.mem_univ i)
    have hXisym : P.xi G.σ j i = P.xi G.σ i j := congrFun (congrFun (P.xi_isSymm G.σ) i) j
    rw [hXisym] at hij_sq
    have hprod : (Real.sin (θ i) * P.xi G.σ i j * Real.cos (θ j)) ^ 2 = 0 := by
      calc (Real.sin (θ i) * P.xi G.σ i j * Real.cos (θ j)) ^ 2
          = Real.cos (θ j) ^ 2 * Real.sin (θ i) ^ 2 * (P.xi G.σ i j) ^ 2 := by ring
        _ = 0 := hij_sq
    have hval := sq_eq_zero_iff.mp hprod
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simpa using hval
      · intro k _ hk; simp [hk.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro k _ hk; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro h
    rw [grassmannGrad_fFull_principalAlignment G P]
    change -(P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ *
      Matrix.diagonal (fun i ↦ Real.cos (θ i))) = 0
    rw [Matrix.mul_assoc P.Δp, Matrix.mul_assoc P.Δp, h, Matrix.mul_zero, neg_zero]

/-- Necessary condition for critical points: for any ground truth $M = U \Sigma V^\top$ of rank
$r > 0$, any critical point $X \in \mathrm{St}(m, r)$ with $\mathrm{grad}\, f_{\mathrm{full}}(X) =
0$ satisfies $\theta_i([X], [U]) \in \{0, \pi / 2\}$ for all $i \in \mathrm{Fin}\,r$. -/
theorem grassmannGrad_fFull_eq_zero_imp {m n r : ℕ} (hr : 0 < r) (G : GroundTruthSVD m n r)
    {X : StiefelElem m r} (hgrad : grassmannGrad (fFull G.matrix) X = 0) :
    ∀ i : Fin r, principalAngle ⟦X⟧ ⟦G.U⟧ i = 0 ∨ principalAngle ⟦X⟧ ⟦G.U⟧ i = Real.pi / 2 := by
  have hlow := norm_sq_grassmannGrad_fFull_ge_lower hr G X
  rw [hgrad, norm_zero, zero_pow two_ne_zero] at hlow
  have hmin_pos : 0 < sigmaMin G.σ hr := by
    rw [sigmaMin_def]
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne G.σ
    exact hi ▸ G.σ_pos i
  have hsum0 : ∑ i : Fin r, Real.sin (2 * principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 = 0 := by
    have hnonneg : 0 ≤ ∑ i : Fin r, Real.sin (2 * principalAngle ⟦X⟧ ⟦G.U⟧ i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc_pos : 0 < (1 / 4 : ℝ) * sigmaMin G.σ hr ^ 4 := by positivity
    exact le_antisymm (nonpos_of_mul_nonpos_right hlow hc_pos) hnonneg
  intro i
  have hsin0 : Real.sin (2 * principalAngle ⟦X⟧ ⟦G.U⟧ i) = 0 :=
    sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i))
  by_contra hne
  push Not at hne
  have hpos : 0 < principalAngle ⟦X⟧ ⟦G.U⟧ i :=
    lt_of_le_of_ne (principalAngle_nonneg ⟦X⟧ ⟦G.U⟧ i) hne.1.symm
  have hlt : principalAngle ⟦X⟧ ⟦G.U⟧ i < Real.pi / 2 :=
    lt_of_le_of_ne (principalAngle_le_pi_div_two ⟦X⟧ ⟦G.U⟧ i) hne.2
  have hsin_pos : 0 < Real.sin (2 * principalAngle ⟦X⟧ ⟦G.U⟧ i) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

/-- Compact Hessian identity under `PrincipalAlignment`: for any tangent direction
$\Delta \in T_{X_{\mathrm{p}}} \mathrm{Gr}(m, r)$,
$\mathrm{hess}\, f_{\mathrm{full}}(X_{\mathrm{p}})[\Delta, \Delta] =
\mathrm{Tr}[\cos(\Theta)\Delta^\top\Delta\cos(\Theta)\Xi] -
\mathrm{Tr}[\sin(\Theta)\Delta_{\mathrm{p}}^\top\Delta\Delta^\top\Delta_{\mathrm{p}}
\sin(\Theta)\Xi]$. -/
theorem grassmannHess_fFull_principalAlignment {m n r : ℕ} (G : GroundTruthSVD m n r)
    {p : GrassmannQuot m r} (P : PrincipalAlignment G.U p)
    {Δ : Matrix (Fin m) (Fin r) ℝ} (hΔ : Δ ∈ tangentSubspace P.Xp.1) :
    let θ := principalAngle p ⟦G.U⟧
    grassmannHess (fFull G.matrix) P.Xp Δ =
      (Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Δᵀ * Δ) *
          Matrix.diagonal (fun i ↦ Real.cos (θ i)) * P.xi G.σ).trace -
        (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * Δ) * (Δᵀ * P.Δp) *
          Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ).trace := by
  intro θ
  rw [grassmannHess_fFull G.matrix P.Xp hΔ]
  have hMMt : G.matrix * G.matrixᵀ = P.Up.1 * P.xi G.σ * P.Up.1ᵀ := by
    have hdiag : Matrix.diagonal G.σ * Matrix.diagonal G.σ =
        Matrix.diagonal (fun i ↦ G.σ i ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; rw [sq]
    calc G.matrix * G.matrixᵀ
        = G.U.1 * Matrix.diagonal G.σ * (G.V.1ᵀ * G.V.1) * Matrix.diagonal G.σ * G.U.1ᵀ := by
          rw [G.matrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = P.Up.1 * (P.Qᵀ * (Matrix.diagonal G.σ * Matrix.diagonal G.σ) * P.Q) * P.Up.1ᵀ := by
          rw [G.V.2, Matrix.mul_one, P.U_val_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = P.Up.1 * P.xi G.σ * P.Up.1ᵀ := by
          rw [hdiag, PrincipalAlignment.xi_def]
  have hXΔ : P.Xp.1ᵀ * Δ = 0 := mem_tangentSubspace_iff.mp hΔ
  have hΔtX : Δᵀ * P.Xp.1 = 0 := by
    rw [← Matrix.transpose_transpose P.Xp.1, ← Matrix.transpose_mul, hXΔ, Matrix.transpose_zero]
  have hPΔ : (1 - P.Xp.1 * P.Xp.1ᵀ) * Δ = Δ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hXΔ, Matrix.mul_zero, sub_zero]
  have hPsym : (1 - P.Xp.1 * P.Xp.1ᵀ)ᵀ = 1 - P.Xp.1 * P.Xp.1ᵀ := by
    simp [Matrix.transpose_sub]
  have hterm1 : ((Δ * Δᵀ * G.matrix)ᵀ * ((1 - P.Xp.1 * P.Xp.1ᵀ) * G.matrix)).trace =
      (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace := by
    have hΔP : Δᵀ * (1 - P.Xp.1 * P.Xp.1ᵀ) = Δᵀ := by
      calc Δᵀ * (1 - P.Xp.1 * P.Xp.1ᵀ) = ((1 - P.Xp.1 * P.Xp.1ᵀ) * Δ)ᵀ := by
            rw [Matrix.transpose_mul, hPsym]
        _ = Δᵀ := by rw [hPΔ]
    calc ((Δ * Δᵀ * G.matrix)ᵀ * ((1 - P.Xp.1 * P.Xp.1ᵀ) * G.matrix)).trace
        = (G.matrixᵀ * Δ * (Δᵀ * (1 - P.Xp.1 * P.Xp.1ᵀ)) * G.matrix).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (G.matrixᵀ * Δ * Δᵀ * G.matrix).trace := by rw [hΔP]
      _ = (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace := by
          have hc := Matrix.trace_mul_comm (G.matrixᵀ * Δ) (Δᵀ * G.matrix)
          simpa only [Matrix.mul_assoc] using hc
  have hterm2 : ‖(Δ * P.Xp.1ᵀ + P.Xp.1 * Δᵀ) * G.matrix‖ ^ 2 =
      (P.Xp.1ᵀ * G.matrix * G.matrixᵀ * P.Xp.1 * (Δᵀ * Δ)).trace +
        (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace := by
    rw [frobenius_norm_sq_eq_trace]
    have hΔtX' : ∀ Z : Matrix (Fin r) (Fin m) ℝ, Δᵀ * (P.Xp.1 * Z) = 0 := fun Z ↦ by
      rw [← Matrix.mul_assoc, hΔtX, Matrix.zero_mul]
    have hXΔ' : ∀ Z : Matrix (Fin r) (Fin m) ℝ, P.Xp.1ᵀ * (Δ * Z) = 0 := fun Z ↦ by
      rw [← Matrix.mul_assoc, hXΔ, Matrix.zero_mul]
    have hXX' : ∀ Z : Matrix (Fin r) (Fin m) ℝ, P.Xp.1ᵀ * (P.Xp.1 * Z) = Z := fun Z ↦ by
      rw [← Matrix.mul_assoc, P.Xp.2, Matrix.one_mul]
    have hmid : (P.Xp.1 * Δᵀ + Δ * P.Xp.1ᵀ) * (Δ * P.Xp.1ᵀ + P.Xp.1 * Δᵀ) =
        P.Xp.1 * (Δᵀ * Δ) * P.Xp.1ᵀ + Δ * Δᵀ := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hΔtX', hXΔ', hXX',
        Matrix.mul_zero, add_zero, zero_add]
    have hmul : ((Δ * P.Xp.1ᵀ + P.Xp.1 * Δᵀ) * G.matrix)ᵀ *
          ((Δ * P.Xp.1ᵀ + P.Xp.1 * Δᵀ) * G.matrix) =
        G.matrixᵀ * P.Xp.1 * (Δᵀ * Δ) * P.Xp.1ᵀ * G.matrix +
          G.matrixᵀ * Δ * Δᵀ * G.matrix := by
      calc ((Δ * P.Xp.1ᵀ + P.Xp.1 * Δᵀ) * G.matrix)ᵀ *
            ((Δ * P.Xp.1ᵀ + P.Xp.1 * Δᵀ) * G.matrix)
          = G.matrixᵀ * ((P.Xp.1 * Δᵀ + Δ * P.Xp.1ᵀ) *
              (Δ * P.Xp.1ᵀ + P.Xp.1 * Δᵀ)) * G.matrix := by
            rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul,
              Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
              add_comm (Δ * P.Xp.1ᵀ)]
            simp only [Matrix.mul_assoc]
        _ = G.matrixᵀ * (P.Xp.1 * (Δᵀ * Δ) * P.Xp.1ᵀ + Δ * Δᵀ) * G.matrix := by rw [hmid]
        _ = G.matrixᵀ * P.Xp.1 * (Δᵀ * Δ) * P.Xp.1ᵀ * G.matrix +
              G.matrixᵀ * Δ * Δᵀ * G.matrix := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_add]
    have ha : (G.matrixᵀ * P.Xp.1 * (Δᵀ * Δ) * P.Xp.1ᵀ * G.matrix).trace =
        (P.Xp.1ᵀ * G.matrix * G.matrixᵀ * P.Xp.1 * (Δᵀ * Δ)).trace := by
      have hc := Matrix.trace_mul_comm (G.matrixᵀ * P.Xp.1 * (Δᵀ * Δ)) (P.Xp.1ᵀ * G.matrix)
      simpa only [Matrix.mul_assoc] using hc
    have hb : (G.matrixᵀ * Δ * Δᵀ * G.matrix).trace = (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace := by
      have hc := Matrix.trace_mul_comm (G.matrixᵀ * Δ) (Δᵀ * G.matrix)
      simpa only [Matrix.mul_assoc] using hc
    rw [ha, hb]
  have h1 : (P.Xp.1ᵀ * G.matrix * G.matrixᵀ * P.Xp.1 * (Δᵀ * Δ)).trace =
      (Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Δᵀ * Δ) *
        Matrix.diagonal (fun i ↦ Real.cos (θ i)) * P.xi G.σ).trace := by
    have halign : P.Xp.1ᵀ * P.Up.1 = Matrix.diagonal (fun i ↦ Real.cos (θ i)) := P.align
    have hUX : P.Up.1ᵀ * P.Xp.1 = Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
      calc P.Up.1ᵀ * P.Xp.1 = (P.Xp.1ᵀ * P.Up.1)ᵀ := by simp [Matrix.transpose_mul]
        _ = Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
            rw [halign, Matrix.diagonal_transpose]
    calc (P.Xp.1ᵀ * G.matrix * G.matrixᵀ * P.Xp.1 * (Δᵀ * Δ)).trace
        = ((P.Xp.1ᵀ * P.Up.1) * P.xi G.σ * (P.Up.1ᵀ * P.Xp.1) * (Δᵀ * Δ)).trace := by
          rw [Matrix.mul_assoc P.Xp.1ᵀ G.matrix, hMMt]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i ↦ Real.cos (θ i)) *
            (P.xi G.σ * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Δᵀ * Δ))).trace := by
          rw [halign, hUX]; simp only [Matrix.mul_assoc]
      _ = (P.xi G.σ * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Δᵀ * Δ) *
            Matrix.diagonal (fun i ↦ Real.cos (θ i))).trace := by
          have hc := Matrix.trace_mul_comm (Matrix.diagonal (fun i ↦ Real.cos (θ i)))
            (P.xi G.σ * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Δᵀ * Δ))
          simpa only [Matrix.mul_assoc] using hc
      _ = (Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Δᵀ * Δ) *
            Matrix.diagonal (fun i ↦ Real.cos (θ i)) * P.xi G.σ).trace := by
          have hc := Matrix.trace_mul_comm (P.xi G.σ)
            (Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Δᵀ * Δ) *
              Matrix.diagonal (fun i ↦ Real.cos (θ i)))
          simpa only [Matrix.mul_assoc] using hc
  have h2 : (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace =
      (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * Δ) * (Δᵀ * P.Δp) *
        Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ).trace := by
    have hres : (1 - P.Xp.1 * P.Xp.1ᵀ) * P.Up.1 =
        P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) := P.residual
    have hUtΔ : P.Up.1ᵀ * Δ = Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * Δ) := by
      calc P.Up.1ᵀ * Δ = P.Up.1ᵀ * ((1 - P.Xp.1 * P.Xp.1ᵀ) * Δ) := by rw [hPΔ]
        _ = ((1 - P.Xp.1 * P.Xp.1ᵀ) * P.Up.1)ᵀ * Δ := by
            rw [Matrix.transpose_mul, hPsym, Matrix.mul_assoc]
        _ = (P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)))ᵀ * Δ := by rw [hres]
        _ = Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * Δ) := by
            rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hΔtU : Δᵀ * P.Up.1 = (Δᵀ * P.Δp) * Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
      calc Δᵀ * P.Up.1 = (P.Up.1ᵀ * Δ)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (Δᵀ * P.Δp) * Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
            rw [hUtΔ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
    calc (Δᵀ * G.matrix * G.matrixᵀ * Δ).trace
        = ((Δᵀ * P.Up.1) * P.xi G.σ * (P.Up.1ᵀ * Δ)).trace := by
          rw [Matrix.mul_assoc Δᵀ G.matrix, hMMt]; simp only [Matrix.mul_assoc]
      _ = ((Δᵀ * P.Δp) * (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ *
            Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * Δ))).trace := by
          rw [hΔtU, hUtΔ]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ *
            Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * Δ) * (Δᵀ * P.Δp)).trace := by
          have hc := Matrix.trace_mul_comm (Δᵀ * P.Δp)
            (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ *
              Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * Δ))
          simpa only [Matrix.mul_assoc] using hc
      _ = (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * Δ) * (Δᵀ * P.Δp) *
            Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ).trace := by
          have hc := Matrix.trace_mul_comm
            (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.xi G.σ)
            (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * Δ) * (Δᵀ * P.Δp))
          simpa only [Matrix.mul_assoc] using hc
  rw [riemHessFullQuad_def, hterm1, hterm2, h1, h2]
  ring

end GradientAndHessianTheorems

end Papers.arxiv_2102_00937
