module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.SphereMatrixFunctionals

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Partially Homogeneous Sphere–Matrix Complete Sphere Aggregation and Matrix Locking

This module formalizes Section 6.3 (`\label{sec:6.3}`, Lemma `\label{L6.2}` and Theorem
`\label{T6.3}`) of Seung-Yeal Ha, Dohyun Kim, and Hansol Park, *An algebraic approach for the weak
coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`,
`main.tex` lines 2288–2425) for partially homogeneous ensembles
`\eqref{F-19}` (`Ω_ℓ ≡ Ω₀`, `{A_j}` heterogeneous) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_14272.sphereMatrix_partiallyHomogeneous_sphere_aggregation`:
  literal Lemma 6.2: under `0 < A(X^0)`, `∃ i j, A i ≠ A j` (`\eqref{F-19}`),
  `D(U^0)^2 < 1 + √(1 - 4 D(A) / (κ A(X^0)))`, and `4 D(A) / A(X^0) < κ`, establishes
  `Tendsto (fun t ↦ smSphereDiam hN (x t)) atTop (𝓝 0)` and
  `∃ Tstar > 0, ∀ t > Tstar, smMatDiam hN (U t) ^ 2 < 1 - √(1 - 4 D(A) / (κ A(X^0)))`.
- `Papers.arxiv_2112_14272.sphereMatrix_partiallyHomogeneous_trapping`:
  general positive invariance of `{(4/5) A(X^0) < A(X), D(U)^2 < B_U, γ_U < A(U)}`, exponential
  decay of `1 - ⟪x_i(t), x_j(t)⟫`, and finite-time matrix-diameter trapping for every
  `δ > Real.sqrt (1 - √(1 - 4 D(A) / (κ A(X^0))))` (even when `D(A) = 0`).
- `Papers.arxiv_2112_14272.sphereMatrix_partiallyHomogeneous_gram_diff_exp`,
  `Papers.arxiv_2112_14272.sphereMatrix_partiallyHomogeneous_two_sol_gram_sync`:
  exponential decay of `‖U₁ t i * (U₁ t j)ᵀ - U₂ t i * (U₂ t j)ᵀ‖` for any two solutions once
  trapped inside `D(U) ≤ δ < 1 / 2` with exponential sphere aggregation.
- `Papers.arxiv_2112_14272.sphereMatrix_partiallyHomogeneous_partiallyLocked`:
  literal Theorem 6.3: under `0 < A(X^0)`,
  `D(U^0)^2 < 1 + √(1 - 4 D(A) / (κ A(X^0)))`, and `4 D(A) / A(X^0) < κ`, establishes
  `TendsToPartiallyLockedState hN x U` and exponential convergence
  `U t i * (U t j)ᵀ → G_inf i j ∈ SO(n)`.
- `Papers.arxiv_2112_14272.sphereMatrix_partiallyHomogeneous_witness`:
  concrete non-degenerate intended-domain witness (`N = 2`, `d = 2`, `n = 2`, `κ = 1`, `Ω₀ ≠ 0`,
  `A 0 ≠ A 1`, `x₀ 0 ≠ x₀ 1`, `U₀ 0 ≠ U₀ 1`) satisfying all hypotheses and conclusions of
  Lemma 6.2 and Theorem 6.3.

## Source correspondence & proof notes

- `main.tex` lines 2288–2425 (`arXiv:2112.14272v1`):
  - **Joint barrier on `{(4/5) A(X^0) < A(X), D(U)^2 < B_U, γ_U < A(U)}`**:
    under heterogeneous `{A_j}`, `A(U(t))` can initially decrease, whereas the sharp Ha–Ryoo
    coupling bound `mat_haRyoo_coupling_le_sharp` (`-(κ * mx) * (2 - D(U)^2) * D(U)^2`) together
    with the free-flow trace bound `-2 \mathrm{tr}(G_{ij}(A_i - A_j)) ≤ 2 D(U) D(A)` shows that
    on `[1 - √(1 - r₀), B_U]` (`r₀ := 4 D(A) / (κ A(X^0)) ∈ [0, 1)`,
    `B_U := (max (D(U^0)^2) (1 - √(1 - r₀)) + (1 + √(1 - r₀))) / 2 < 1 + √(1 - r₀) ≤ 2`), the
    polynomial dissipation `(2 - y) √y` satisfies `(2 - y) √y ≥ r₀ / √2 > (5 / 8) r₀`. Thus
    `ε_X = (4 / 5) A(X^0)` gives strict positive invariance and `smSphereDiam hN (x t) → 0`.
  - **Two-stage trapping in Theorem 6.3 (`main.tex:2386–2424`)**:
    once `smSphereDiam hN (x t) → 0`, `smSphereAlign hN (x t) → 1` enters `[4/5, 1]` after some
    finite time `T₁ ≥ 0`. Because `D(A) / κ < 1 / 4`, shifting to `T₁` drives `smMatDiam hN (U t)`
    below `√(6 / 25) < 1 / 2` in finite time `T₂`, entering the Gram contraction regime
    `-2κ(1 - 2 D(U)) < 0` (`sphereMatrix_partiallyHomogeneous_gram_diff_exp`) uniformly in time
    shifts and yielding exponential convergence in `SO(n)`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Local Matrix, Topology, and Shifted-Solution Helpers -/

section Helpers

private lemma continuous_x {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (j : Fin N) :
    Continuous (fun s ↦ x s j) :=
  continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_x s j).continuousAt

private lemma continuous_U {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (j : Fin N) :
    Continuous (fun s ↦ U s j) :=
  continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_U s j).continuousAt

private lemma hasDerivAt_inner_partiallyHomog {N d n : ℕ} {κ : ℝ}
    {Ω₀ : Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₀ U₀ x U) (t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ ⟪x s i, x s j⟫_ℝ)
      ((κ / (N : ℝ)) * ∑ k : Fin N,
        ((U t i * (U t k)ᵀ).trace * (⟪x t k, x t j⟫_ℝ - ⟪x t i, x t k⟫_ℝ * ⟪x t i, x t j⟫_ℝ) +
         (U t j * (U t k)ᵀ).trace *
           (⟪x t i, x t k⟫_ℝ - ⟪x t k, x t j⟫_ℝ * ⟪x t i, x t j⟫_ℝ))) t := by
  have hd := hasDerivAt_inner_sphereMatrix hsol t i j
  simpa only [sub_self, map_zero, LinearMap.zero_apply, inner_zero_right, zero_add] using hd

private lemma tendsto_sqrt_two_mul_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t ↦ Real.sqrt (2 * Real.exp (-c * t))) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t ↦ 2 * Real.exp (-c * t)) atTop (𝓝 (2 * 0)) :=
    tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc)))
  rw [mul_zero] at hexp
  have hcomp : Tendsto (fun t ↦ Real.sqrt (2 * Real.exp (-c * t))) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hexp
  rwa [Real.sqrt_zero] at hcomp

private lemma hasDerivAt_norm_sq_realMat {n : ℕ}
    {f : ℝ → Matrix (Fin n) (Fin n) ℝ} {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ⟪f t, f'⟫_ℝ) t := by
  have htr : HasDerivAt (fun s ↦ (f s * (f s)ᵀ).trace) (f' * (f t)ᵀ + f t * f'ᵀ).trace t :=
    hasDerivAt_trace_realMat (hasDerivAt_mul_realMat hf (hasDerivAt_transpose_realMat hf))
  refine (htr.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_mul_transpose]
  · have hswap : (f' * (f t)ᵀ).trace = (f t * f'ᵀ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
    rw [Matrix.trace_add, hswap, ← two_mul, frobenius_inner_eq_trace_mul_transpose]

private lemma trace_mul_eq_zero_of_symm_skew {n : ℕ}
    {S K : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (hK : Kᵀ = -K) :
    (S * K).trace = 0 := by
  have h1 : (S * K).trace = -(S * K).trace := by
    calc (S * K).trace = ((S * K)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Kᵀ * Sᵀ).trace := by rw [Matrix.transpose_mul]
      _ = (-K * S).trace := by rw [hK, hS]
      _ = -(K * S).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -(S * K).trace := by rw [Matrix.trace_mul_comm]
  linarith

private lemma real_inner_skew_mul_sub_mul_skew {n : ℕ}
    {A B D : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    ⟪D, A * D - D * B⟫_ℝ = 0 := by
  rw [inner_sub_right, frobenius_inner_eq_trace_mul_transpose,
    frobenius_inner_eq_trace_mul_transpose]
  have h1 : (D * (A * D)ᵀ).trace = 0 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc]
    have hS : (D * Dᵀ)ᵀ = D * Dᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hAt : (Aᵀ)ᵀ = -Aᵀ := by rw [Matrix.transpose_transpose, hA, neg_neg]
    exact trace_mul_eq_zero_of_symm_skew hS hAt
  have h2 : (D * (D * B)ᵀ).trace = 0 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hS : (Dᵀ * D)ᵀ = Dᵀ * D := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hBt : (Bᵀ)ᵀ = -Bᵀ := by rw [Matrix.transpose_transpose, hB, neg_neg]
    exact trace_mul_eq_zero_of_symm_skew hS hBt
  rw [h1, h2, sub_self]

private lemma norm_orthogonalGroup_eq_sqrt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖M‖ = Real.sqrt (n : ℝ) := by
  have hsq : ‖M‖ ^ 2 = (n : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_mul_transpose,
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hM, Matrix.trace_one, Fintype.card_fin]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    (hsq.trans (Real.sq_sqrt (Nat.cast_nonneg n)).symm)

private lemma orthogonalGroup_mul_transpose_mem {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    U * Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hUt := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hU
  have hVt := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hV
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᵀ V Uᵀ, hVt, Matrix.one_mul, hUt]

private lemma specialOrthogonalGroup_transpose_mem {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Vᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hV ⊢
  refine ⟨(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 ?_, ?_⟩
  · rw [Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hV.1
  · rw [Matrix.det_transpose]
    exact hV.2

private lemma isClosed_SO (n : ℕ) :
    IsClosed (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have heq : (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {M | M * Mᵀ = 1} ∩ {M | M.det = 1} := by
    ext M
    simp [SetLike.mem_coe, Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  rw [heq]
  have hcontT : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ Mᵀ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply i).comp
        (continuous_apply j : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j))
  exact (isClosed_eq (continuous_id.mul hcontT) continuous_const).inter
    (isClosed_eq continuous_id.matrix_det continuous_const)

private lemma isSphereMatrixSol_shift {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (T : ℝ) :
    IsSphereMatrixSol κ Ω A (x T) (U T) (fun s ↦ x (T + s)) (fun s ↦ U (T + s)) := by
  rw [isSphereMatrixSol_iff, isSphereMatrixODE_iff]
  refine ⟨hsol.skew_omega, hsol.skew_A, fun j ↦ hsol.norm_eq_one T j,
    fun j ↦ hsol.mem_specialOrthogonalGroup T j, fun j ↦ by simp, fun j ↦ by simp,
    fun s j ↦ ?_, fun s j ↦ ?_⟩
  · have hc := (hsol.hasDerivAt_x (T + s) j).scomp s ((hasDerivAt_id s).const_add T)
    simpa only [Function.comp_def, one_smul] using hc
  · refine hasDerivAt_realMat_of_entries fun a b ↦ ?_
    have hc := (hasDerivAt_realMat_entry (hsol.hasDerivAt_U (T + s) j) a b).scomp s
      ((hasDerivAt_id s).const_add T)
    simpa only [Function.comp_def, smul_eq_mul, one_mul] using hc

private lemma poly_dissip_sq_ge_of_Icc {c y B_U : ℝ}
    (hc_pos : 0 < c) (hcy : c ≤ y) (hyB : y ≤ B_U) (hB2 : B_U < 2) :
    min (c * (2 - c)) (B_U * (2 - B_U) ^ 2) ≤ (2 - y) ^ 2 * y := by
  have hy_pos : 0 < y := hc_pos.trans_le hcy
  have h2y_pos : 0 < 2 - y := by linarith
  have h2B_pos : 0 < 2 - B_U := by linarith
  rcases le_total y 1 with hy1 | h1y
  · have hquad : c * (2 - c) ≤ y * (2 - y) := by nlinarith
    have h2y_ge1 : 1 ≤ 2 - y := by linarith
    have h1 : y * (2 - y) ≤ (2 - y) ^ 2 * y := by nlinarith [mul_nonneg hy_pos.le h2y_pos.le]
    exact (min_le_left _ _).trans (hquad.trans h1)
  · rcases le_total B_U 1 with hB1 | h1B
    · have hy_eq : y = 1 := le_antisymm (hyB.trans hB1) h1y
      subst hy_eq
      have hquad : c * (2 - c) ≤ 1 * (2 - 1) := by nlinarith
      exact (min_le_left _ _).trans (by linarith)
    · have hquad : B_U * (2 - B_U) ≤ y * (2 - y) := by nlinarith
      have h2B_le : 2 - B_U ≤ 2 - y := by linarith
      have h1 : B_U * (2 - B_U) ^ 2 = (B_U * (2 - B_U)) * (2 - B_U) := by ring
      have h2 : (2 - y) ^ 2 * y = (y * (2 - y)) * (2 - y) := by ring
      have hmul : (B_U * (2 - B_U)) * (2 - B_U) ≤ (y * (2 - y)) * (2 - y) :=
        mul_le_mul hquad h2B_le h2B_pos.le (mul_nonneg hy_pos.le h2y_pos.le)
      exact (min_le_right _ _).trans (by linarith)

private lemma dissip_B_gt_of_r0 {r₀ B_U : ℝ}
    (hr₀_nn : 0 ≤ r₀) (hr₀_lt1 : r₀ < 1)
    (hBU_gt : 1 - Real.sqrt (1 - r₀) < B_U) (hBU_lt : B_U < 1 + Real.sqrt (1 - r₀)) :
    ((5 / 8 : ℝ) * r₀) ^ 2 < B_U * (2 - B_U) ^ 2 := by
  set s := Real.sqrt (1 - r₀)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (sub_pos.2 hr₀_lt1)
  have hs_le1 : s ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hs_sq : s * s = 1 - r₀ := Real.mul_self_sqrt (sub_nonneg.2 hr₀_lt1.le)
  have hB2 : B_U < 2 := by linarith
  have h2B_pos : 0 < 2 - B_U := by linarith
  have hB_pos : 0 < B_U := by linarith
  have hdiff : 0 < (B_U - (1 - s)) * ((1 + s) - B_U) :=
    mul_pos (sub_pos.2 hBU_gt) (sub_pos.2 hBU_lt)
  have hprod_gt : r₀ < B_U * (2 - B_U) := by
    have hid : B_U * (2 - B_U) - (1 - s * s) = (B_U - (1 - s)) * ((1 + s) - B_U) := by ring
    linarith
  have h2B_gt : r₀ / 2 < 2 - B_U := by
    have hmul2 : B_U * (2 - B_U) < 2 * (2 - B_U) := mul_lt_mul_of_pos_right hB2 h2B_pos
    linarith
  have hr₀_sq : ((5 / 8 : ℝ) * r₀) ^ 2 ≤ r₀ * (r₀ / 2) := by
    rw [show ((5 / 8 : ℝ) * r₀) ^ 2 = (25 / 64 : ℝ) * r₀ ^ 2 by ring,
      show r₀ * (r₀ / 2) = (32 / 64 : ℝ) * r₀ ^ 2 by ring]
    nlinarith [sq_nonneg r₀]
  have hmul : r₀ * (r₀ / 2) < (B_U * (2 - B_U)) * (2 - B_U) := by
    rcases eq_or_lt_of_le hr₀_nn with rfl | hr₀_pos
    · exact (mul_pos (mul_pos hB_pos h2B_pos) h2B_pos).trans_eq' (by ring)
    · exact mul_lt_mul hprod_gt h2B_gt.le (div_pos hr₀_pos two_pos)
        (mul_pos hB_pos h2B_pos).le
  linarith

end Helpers

/-! ### 2. Literal Lemma 6.2: Sphere Aggregation and Matrix Trapping -/

section SphereAggregation

private lemma partiallyHomogeneous_invariant {N d n : ℕ} (hN : 0 < N) (hn : 0 < n) {κ : ℝ}
    {Ω₀ : Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : 0 < smSphereAlign hN x₀)
    (hκ : 4 * smMatDiam hN A / smSphereAlign hN x₀ < κ)
    (hU₀ : smMatDiam hN U₀ ^ 2 <
      1 + Real.sqrt (1 - 4 * smMatDiam hN A / (κ * smSphereAlign hN x₀)))
    (hsol : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₀ U₀ x U) :
    let r₀ := 4 * smMatDiam hN A / (κ * smSphereAlign hN x₀)
    let B_U := (max (smMatDiam hN U₀ ^ 2) (1 - Real.sqrt (1 - r₀)) + (1 + Real.sqrt (1 - r₀))) / 2
    let γ_U := (n : ℝ) - B_U / 2
    ∀ t ≥ 0, (∀ p q, (4 / 5 : ℝ) * smSphereAlign hN x₀ < ⟪x t p, x t q⟫_ℝ) ∧
      (∀ p q, ‖U t p - U t q‖ ^ 2 < B_U) ∧
      ((4 / 5 : ℝ) * smSphereAlign hN x₀ < smSphereAlign hN (x t) ∧
        smMatDiam hN (U t) ^ 2 < B_U ∧ γ_U < smMatAlign hN (U t)) := by
  intro r₀ B_U γ_U
  have hA_nn : 0 ≤ smMatDiam hN A := smMatDiam_nonneg hN A
  have hκ_pos : 0 < κ :=
    (div_nonneg (mul_nonneg (by norm_num) hA_nn) hx₀.le).trans_lt hκ
  have hr₀_nn : 0 ≤ r₀ :=
    div_nonneg (mul_nonneg (by norm_num) hA_nn) (mul_pos hκ_pos hx₀).le
  have hr₀_lt1 : r₀ < 1 := by
    dsimp [r₀]
    rw [div_lt_one (mul_pos hκ_pos hx₀)]
    have h1 := (div_lt_iff₀ hx₀).1 hκ
    linarith
  set s := Real.sqrt (1 - r₀)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (sub_pos.2 hr₀_lt1)
  have hs_le1 : s ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hlow_lt_high : 1 - s < 1 + s := by linarith
  have hmax_lt_high : max (smMatDiam hN U₀ ^ 2) (1 - s) < 1 + s := max_lt hU₀ hlow_lt_high
  have hBU_gt_low : 1 - s < B_U := by
    dsimp [B_U]
    linarith [le_max_right (smMatDiam hN U₀ ^ 2) (1 - s), hmax_lt_high]
  have hBU_gt_U0 : smMatDiam hN U₀ ^ 2 < B_U := by
    dsimp [B_U]
    linarith [le_max_left (smMatDiam hN U₀ ^ 2) (1 - s), hmax_lt_high]
  have hBU_lt_high : B_U < 1 + s := by
    dsimp [B_U]; linarith
  have hBU_pos : 0 < B_U := by linarith
  have hBU_lt2 : B_U < 2 := by linarith
  have hBU_sq_pos : 0 < Real.sqrt B_U := Real.sqrt_pos.2 hBU_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ_pos : 0 < γ_U := by dsimp [γ_U]; linarith
  let ε_X : ℝ := (4 / 5 : ℝ) * smSphereAlign hN x₀
  have hεX_pos : 0 < ε_X := by dsimp [ε_X]; positivity
  have hεX_lt1 : ε_X < 1 := by
    have hle1 := smSphereAlign_le_one hN hsol.norm_init
    dsimp [ε_X]; linarith
  let f : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
    | .inl p, t => ε_X - ⟪x t p.1, x t p.2⟫_ℝ
    | .inr p, t => ‖U t p.1 - U t p.2‖ ^ 2 - B_U
  let f' : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
    | .inl p, t => -((κ / (N : ℝ)) * ∑ k : Fin N,
        ((U t p.1 * (U t k)ᵀ).trace *
            (⟪x t k, x t p.2⟫_ℝ - ⟪x t p.1, x t k⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ) +
         (U t p.2 * (U t k)ᵀ).trace *
            (⟪x t p.1, x t k⟫_ℝ - ⟪x t k, x t p.2⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ)))
    | .inr p, t => -2 * (U t p.1 * (U t p.2)ᵀ * (A p.1 - A p.2)).trace -
        (κ / (N : ℝ)) * ∑ k : Fin N,
          (⟪x t p.1, x t k⟫_ℝ *
              (U t k * (U t p.2)ᵀ - (U t p.1 * (U t k)ᵀ) * (U t p.1 * (U t p.2)ᵀ)).trace +
           ⟪x t p.2, x t k⟫_ℝ *
              (U t p.1 * (U t k)ᵀ - (U t p.1 * (U t p.2)ᵀ) * (U t k * (U t p.2)ᵀ)).trace)
  have hcont : ∀ c, ContinuousOn (f c) (Ici 0) := fun c ↦ by
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · exact (continuous_const.sub
        ((continuous_x hsol i).inner (continuous_x hsol j))).continuousOn
    · exact ((((continuous_U hsol i).sub (continuous_U hsol j)).norm.pow 2).sub
        continuous_const).continuousOn
  have hderiv : ∀ c, ∀ t > 0, HasDerivAt (f c) (f' c t) t := fun c t _ ↦ by
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · exact ((hasDerivAt_const t ε_X).sub
        (hasDerivAt_inner_partiallyHomog hsol t i j)).congr_deriv (zero_sub _)
    · exact (hasDerivAt_norm_sub_sq_mat_sphereMatrix hsol t i j).sub_const B_U
  have hf0 : ∀ c, f c 0 < 0 := fun c ↦ by
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · dsimp [f, ε_X]; rw [hsol.init_x i, hsol.init_x j]
      linarith [smSphereAlign_le hN x₀ i j]
    · dsimp [f]; rw [hsol.init_U i, hsol.init_U j]
      have hsq : ‖U₀ i - U₀ j‖ ^ 2 ≤ smMatDiam hN U₀ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_smMatDiam hN U₀ i j) 2
      linarith
  have hmax : ∀ t > 0, ∀ c, (∀ c', f c' t ≤ 0) → f c t = 0 → f' c t < 0 := by
    intro t _ c hle heq
    have hx_ge : ∀ p q, ε_X ≤ ⟪x t p, x t q⟫_ℝ := fun p q ↦ by
      have h := hle (.inl (p, q)); dsimp [f] at h; linarith
    have hU_le : ∀ p q, ‖U t p - U t q‖ ^ 2 ≤ B_U := fun p q ↦ by
      have h := hle (.inr (p, q)); dsimp [f] at h; linarith
    have hU_ge : ∀ p q, γ_U ≤ (U t p * (U t q)ᵀ).trace := fun p q ↦ by
      have hsq := norm_sub_sq_mat_SO (hsol.mem_orthogonalGroup t p)
        (hsol.mem_orthogonalGroup t q)
      have hle_pq := hU_le p q
      dsimp [γ_U]; linarith
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · have hij : ⟪x t i, x t j⟫_ℝ = ε_X := by dsimp [f] at heq; linarith
      have hcpl := inner_homog_at_min_ge hκ_pos.le hN (hsol.norm_eq_one t) hγ_pos.le hU_ge
        (by linarith : 0 < ⟪x t i, x t j⟫_ℝ) (fun p q ↦ by linarith [hx_ge p q])
      rw [hij] at hcpl
      have hpos : 0 < (κ * γ_U / 2) * ε_X * (1 - ε_X) :=
        mul_pos (mul_pos (div_pos (mul_pos hκ_pos hγ_pos) two_pos) hεX_pos)
          (sub_pos.2 hεX_lt1)
      dsimp [f']; rw [hij]; linarith only [hcpl, hpos]
    · have hij : ‖U t i - U t j‖ ^ 2 = B_U := by dsimp [f] at heq; linarith only [heq]
      have hcpl := mat_haRyoo_coupling_le_sharp hκ_pos.le hN hεX_pos.le hx_ge
        (fun k ↦ hsol.mem_orthogonalGroup t k) (hij.symm ▸ hBU_lt2.le)
        (fun p q ↦ hij.symm ▸ hU_le p q)
      rw [hij] at hcpl
      have hA_skew : (A i - A j)ᵀ = -(A i - A j) := by
        rw [Matrix.transpose_sub, hsol.skew_A i, hsol.skew_A j]; abel
      have hfree_abs := abs_trace_mul_skew_le (U t i * (U t j)ᵀ) hA_skew
      have hj_orth : U t j * (U t j)ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hsol.mem_orthogonalGroup t j)
      rw [← frobenius_norm_sub_eq_one_sub_mul_transpose (U t i) hj_orth] at hfree_abs
      have hnorm_eq : ‖U t i - U t j‖ = Real.sqrt B_U := by
        rw [← hij, Real.sqrt_sq (norm_nonneg _)]
      have hfree_le : -2 * (U t i * (U t j)ᵀ * (A i - A j)).trace ≤
          2 * Real.sqrt B_U * smMatDiam hN A := by
        have h1 : -(U t i * (U t j)ᵀ * (A i - A j)).trace ≤
            |(U t i * (U t j)ᵀ * (A i - A j)).trace| := neg_le_abs _
        have h2 : ‖U t i - U t j‖ * ‖A i - A j‖ ≤ Real.sqrt B_U * smMatDiam hN A := by
          rw [hnorm_eq]; exact mul_le_mul_of_nonneg_left (le_smMatDiam hN A i j) hBU_sq_pos.le
        linarith only [hfree_abs, h1, h2]
      have hB_gt := dissip_B_gt_of_r0 hr₀_nn hr₀_lt1 hBU_gt_low hBU_lt_high
      have hpoly_gt : (5 / 8 : ℝ) * r₀ < (2 - B_U) * Real.sqrt B_U := by
        have hsq : ((5 / 8 : ℝ) * r₀) ^ 2 < ((2 - B_U) * Real.sqrt B_U) ^ 2 := by
          have hB_sq : Real.sqrt B_U ^ 2 = B_U := Real.sq_sqrt hBU_pos.le
          calc ((5 / 8 : ℝ) * r₀) ^ 2
              < B_U * (2 - B_U) ^ 2 := hB_gt
            _ = (2 - B_U) ^ 2 * Real.sqrt B_U ^ 2 := by rw [hB_sq]; ring
            _ = ((2 - B_U) * Real.sqrt B_U) ^ 2 := (mul_pow _ _ 2).symm
        exact (sq_lt_sq₀ (by positivity) (mul_nonneg (by linarith) hBU_sq_pos.le)).1 hsq
      have hlt : 2 * Real.sqrt B_U * smMatDiam hN A < (κ * ε_X) * (2 - B_U) * B_U := by
        have hmul : 2 * smMatDiam hN A < (κ * ε_X) * ((2 - B_U) * Real.sqrt B_U) := by
          have hκX_pos : 0 < κ * ε_X := mul_pos hκ_pos hεX_pos
          have h1 := mul_lt_mul_of_pos_left hpoly_gt hκX_pos
          have h2 : κ * ε_X * ((5 / 8 : ℝ) * r₀) = 2 * smMatDiam hN A := by
            calc κ * ε_X * ((5 / 8 : ℝ) * r₀)
                = (2 * smMatDiam hN A) * ((κ * smSphereAlign hN x₀) / (κ * smSphereAlign hN x₀))
                  := by
                    dsimp [ε_X, r₀]; ring
              _ = 2 * smMatDiam hN A := by rw [div_self (mul_pos hκ_pos hx₀).ne', mul_one]
          linarith only [h1, h2]
        have hmul2 := mul_lt_mul_of_pos_left hmul hBU_sq_pos
        have hB_sq : Real.sqrt B_U * Real.sqrt B_U = B_U := Real.mul_self_sqrt hBU_pos.le
        calc 2 * Real.sqrt B_U * smMatDiam hN A
            = Real.sqrt B_U * (2 * smMatDiam hN A) := by ring
          _ < Real.sqrt B_U * ((κ * ε_X) * ((2 - B_U) * Real.sqrt B_U)) := hmul2
          _ = (κ * ε_X) * (2 - B_U) * (Real.sqrt B_U * Real.sqrt B_U) := by ring
          _ = (κ * ε_X) * (2 - B_U) * B_U := by rw [hB_sq]
      dsimp [f']; linarith only [hcpl, hfree_le, hlt]
  have hinv := forall_lt_of_hasDerivAt_at_max_Ici hcont hderiv hf0 hmax
  intro t ht
  have hx_lt : ∀ p q, ε_X < ⟪x t p, x t q⟫_ℝ := fun p q ↦ sub_lt_zero.1 (hinv t ht (.inl (p, q)))
  have hU_lt : ∀ p q, ‖U t p - U t q‖ ^ 2 < B_U :=
    fun p q ↦ sub_lt_zero.1 (hinv t ht (.inr (p, q)))
  have hx_align : ε_X < smSphereAlign hN (x t) := by
    rw [smSphereAlign_def]
    exact (Finset.lt_inf'_iff _).2 fun p _ ↦ hx_lt p.1 p.2
  have hU_diam : smMatDiam hN (U t) ^ 2 < B_U := by
    obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
      (⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
      (fun q ↦ ‖U t q.1 - U t q.2‖)
    rw [smMatDiam_def, hp]; exact hU_lt p.1 p.2
  have hU_align : γ_U < smMatAlign hN (U t) := by
    rw [smMatAlign_eq_dim_sub_half_smMatDiam_sq hN (fun j ↦ hsol.mem_orthogonalGroup t j)]
    dsimp [γ_U]; linarith
  exact ⟨hx_lt, hU_lt, hx_align, hU_diam, hU_align⟩

private lemma partiallyHomogeneous_trapping_of_bounds {N d n : ℕ} (hN : 0 < N) {κ : ℝ} (hκ : 0 < κ)
    {Ω₀ : Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₀ U₀ x U)
    {ε_X B_U C : ℝ} (hεX_pos : 0 < ε_X)
    (hx_ge : ∀ t ≥ 0, ∀ p q, ε_X ≤ ⟪x t p, x t q⟫_ℝ)
    (hC_pos : 0 < C) (hBU_lt2 : B_U < 2)
    (hU_lt : ∀ t ≥ 0, ∀ p q, ‖U t p - U t q‖ ^ 2 < B_U)
    (hu_c : (2 * smMatDiam hN A / (κ * ε_X)) ^ 2 < C * (2 - C))
    (hu_B : (2 * smMatDiam hN A / (κ * ε_X)) ^ 2 < B_U * (2 - B_U) ^ 2) :
    ∃ Tstar ≥ 0, ∀ t ≥ Tstar, smMatDiam hN (U t) ^ 2 < C := by
  let p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  have : Nonempty (Fin N × Fin N) := ⟨p₀⟩
  let m_sq : ℝ := min (C * (2 - C)) (B_U * (2 - B_U) ^ 2)
  let u : ℝ := 2 * smMatDiam hN A / (κ * ε_X)
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg two_pos.le (smMatDiam_nonneg hN A))
    (mul_pos hκ hεX_pos).le
  have hm_gt : u ^ 2 < m_sq := lt_min hu_c hu_B
  have hm_nn : 0 ≤ m_sq := (sq_nonneg u).trans hm_gt.le
  have hsqrt_m_gt : u < Real.sqrt m_sq :=
    (sq_lt_sq₀ hu_nn (Real.sqrt_nonneg _)).1 (hm_gt.trans_eq (Real.sq_sqrt hm_nn).symm)
  have hsub_pos : 0 < (κ * ε_X) * Real.sqrt m_sq - 2 * smMatDiam hN A := by
    have hκX_pos : 0 < κ * ε_X := mul_pos hκ hεX_pos
    have h1 := mul_lt_mul_of_pos_left hsqrt_m_gt hκX_pos
    have h2 : κ * ε_X * u = 2 * smMatDiam hN A := by
      dsimp [u]; exact mul_div_cancel₀ _ hκX_pos.ne'
    linarith only [h1, h2]
  let step : ℝ := Real.sqrt C * ((κ * ε_X) * Real.sqrt m_sq - 2 * smMatDiam hN A)
  have hstep_pos : 0 < step := mul_pos (Real.sqrt_pos.2 hC_pos) hsub_pos
  let f₂ : Fin N × Fin N → ℝ → ℝ := fun p t ↦ ‖U t p.1 - U t p.2‖ ^ 2
  let f₂' : Fin N × Fin N → ℝ → ℝ := fun p t ↦
    -2 * (U t p.1 * (U t p.2)ᵀ * (A p.1 - A p.2)).trace -
      (κ / (N : ℝ)) * ∑ k : Fin N,
        (⟪x t p.1, x t k⟫_ℝ *
            (U t k * (U t p.2)ᵀ - (U t p.1 * (U t k)ᵀ) * (U t p.1 * (U t p.2)ᵀ)).trace +
         ⟪x t p.2, x t k⟫_ℝ *
            (U t p.1 * (U t k)ᵀ - (U t p.1 * (U t p.2)ᵀ) * (U t k * (U t p.2)ᵀ)).trace)
  obtain ⟨Tstar, hT0, hT⟩ := exists_forall_lt_of_hasDerivAt_at_max_neg (f := f₂) (f' := f₂')
    (B := B_U) (C := C) hstep_pos
    (fun p ↦ (((continuous_U hsol p.1).sub (continuous_U hsol p.2)).norm.pow 2).continuousOn)
    (fun p t _ ↦ hasDerivAt_norm_sub_sq_mat_sphereMatrix hsol t p.1 p.2)
    (fun t ht p ↦ hU_lt t ht p.1 p.2)
    (fun t ht p hge hmax ↦ by
      have hmax_pq : ∀ r q, ‖U t r - U t q‖ ^ 2 ≤ ‖U t p.1 - U t p.2‖ ^ 2 := fun r q ↦ by
        change f₂ (r, q) t ≤ f₂ p t; rw [hmax]
        exact Finset.le_sup' (fun q' ↦ f₂ q' t) (Finset.mem_univ (r, q))
      have hU_lt_B : ‖U t p.1 - U t p.2‖ ^ 2 < B_U := hU_lt t ht.le p.1 p.2
      have hcpl := mat_haRyoo_coupling_le_sharp hκ.le hN hεX_pos.le
        (fun r q ↦ hx_ge t ht.le r q) (fun k ↦ hsol.mem_orthogonalGroup t k)
        (hU_lt_B.le.trans hBU_lt2.le) hmax_pq
      have hC_le_y : C ≤ ‖U t p.1 - U t p.2‖ ^ 2 := by simpa [f₂] using hge
      have hpoly := poly_dissip_sq_ge_of_Icc hC_pos hC_le_y hU_lt_B.le hBU_lt2
      have hsqrt_m_le : Real.sqrt m_sq ≤ (2 - ‖U t p.1 - U t p.2‖ ^ 2) * ‖U t p.1 - U t p.2‖ := by
        have hsq : Real.sqrt m_sq ^ 2 ≤
          ((2 - ‖U t p.1 - U t p.2‖ ^ 2) * ‖U t p.1 - U t p.2‖) ^ 2 := by
          calc Real.sqrt m_sq ^ 2 = m_sq := Real.sq_sqrt hm_nn
            _ ≤ (2 - ‖U t p.1 - U t p.2‖ ^ 2) ^ 2 * ‖U t p.1 - U t p.2‖ ^ 2 := hpoly
            _ = ((2 - ‖U t p.1 - U t p.2‖ ^ 2) * ‖U t p.1 - U t p.2‖) ^ 2 := by ring
        exact (sq_le_sq₀ (Real.sqrt_nonneg _)
          (mul_nonneg (by linarith) (norm_nonneg _))).1 hsq
      have hC_le_norm : Real.sqrt C ≤ ‖U t p.1 - U t p.2‖ :=
        (Real.sqrt_le_sqrt hC_le_y).trans_eq (Real.sqrt_sq (norm_nonneg _))
      have hcpl2 : -(κ * ε_X) * (2 - ‖U t p.1 - U t p.2‖ ^ 2) * ‖U t p.1 - U t p.2‖ ^ 2 ≤
          -‖U t p.1 - U t p.2‖ * ((κ * ε_X) * Real.sqrt m_sq) := by
        have h1 : (κ * ε_X) * Real.sqrt m_sq ≤
            (κ * ε_X) * ((2 - ‖U t p.1 - U t p.2‖ ^ 2) * ‖U t p.1 - U t p.2‖) :=
          mul_le_mul_of_nonneg_left hsqrt_m_le (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (U t p.1 - U t p.2))
        linarith only [h2]
      have hA_skew : (A p.1 - A p.2)ᵀ = -(A p.1 - A p.2) := by
        rw [Matrix.transpose_sub, hsol.skew_A p.1, hsol.skew_A p.2]; abel
      have hfree_abs := abs_trace_mul_skew_le (U t p.1 * (U t p.2)ᵀ) hA_skew
      have hp2_orth : U t p.2 * (U t p.2)ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hsol.mem_orthogonalGroup t p.2)
      rw [← frobenius_norm_sub_eq_one_sub_mul_transpose (U t p.1) hp2_orth] at hfree_abs
      have hfree_le : -2 * (U t p.1 * (U t p.2)ᵀ * (A p.1 - A p.2)).trace ≤
          2 * ‖U t p.1 - U t p.2‖ * smMatDiam hN A := by
        have h1 : -(U t p.1 * (U t p.2)ᵀ * (A p.1 - A p.2)).trace ≤
            |(U t p.1 * (U t p.2)ᵀ * (A p.1 - A p.2)).trace| := neg_le_abs _
        have h2 : ‖U t p.1 - U t p.2‖ * ‖A p.1 - A p.2‖ ≤
            ‖U t p.1 - U t p.2‖ * smMatDiam hN A :=
          mul_le_mul_of_nonneg_left (le_smMatDiam hN A p.1 p.2) (norm_nonneg _)
        linarith only [hfree_abs, h1, h2]
      have hmono : step ≤ ‖U t p.1 - U t p.2‖ * ((κ * ε_X) * Real.sqrt m_sq) -
          2 * ‖U t p.1 - U t p.2‖ * smMatDiam hN A := by
        have hmul := mul_le_mul_of_nonneg_right hC_le_norm hsub_pos.le
        calc step = Real.sqrt C * ((κ * ε_X) * Real.sqrt m_sq - 2 * smMatDiam hN A) := rfl
          _ ≤ ‖U t p.1 - U t p.2‖ * ((κ * ε_X) * Real.sqrt m_sq - 2 * smMatDiam hN A) := hmul
          _ = ‖U t p.1 - U t p.2‖ * ((κ * ε_X) * Real.sqrt m_sq) -
                2 * ‖U t p.1 - U t p.2‖ * smMatDiam hN A := by ring
      dsimp [f₂']; linarith only [hcpl, hcpl2, hfree_le, hmono])
  refine ⟨Tstar, hT0, fun t ht ↦ ?_⟩
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    (⟨p₀, Finset.mem_univ p₀⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
    (fun q ↦ ‖U t q.1 - U t q.2‖)
  rw [smMatDiam_def, hp]
  exact hT t ht p

/-- General positive invariance, exponential sphere aggregation, and arbitrary-margin
matrix-diameter trapping above `1 - √(1 - 4 D(A) / (κ A(X^0)))` for `\eqref{F-3}` with
`\eqref{F-19}`. -/
theorem sphereMatrix_partiallyHomogeneous_trapping {N d n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {κ : ℝ} {Ω₀ : Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : 0 < smSphereAlign hN x₀)
    (hκ : 4 * smMatDiam hN A / smSphereAlign hN x₀ < κ)
    (hU₀ : smMatDiam hN U₀ ^ 2 <
      1 + Real.sqrt (1 - 4 * smMatDiam hN A / (κ * smSphereAlign hN x₀)))
    (hsol : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₀ U₀ x U) :
    let r₀ := 4 * smMatDiam hN A / (κ * smSphereAlign hN x₀)
    let B_U := (max (smMatDiam hN U₀ ^ 2) (1 - Real.sqrt (1 - r₀)) + (1 + Real.sqrt (1 - r₀))) / 2
    let γ_U := (n : ℝ) - B_U / 2
    (∀ t ≥ 0, (4 / 5 : ℝ) * smSphereAlign hN x₀ < smSphereAlign hN (x t) ∧
      smMatDiam hN (U t) ^ 2 < B_U ∧ γ_U < smMatAlign hN (U t)) ∧
    (∃ C_X > 0, ∃ c_X > 0,
      (∀ t ≥ 0, ∀ i j, 1 - ⟪x t i, x t j⟫_ℝ ≤ C_X * Real.exp (-c_X * t)) ∧
      Tendsto (fun t ↦ smSphereDiam hN (x t)) atTop (𝓝 0)) ∧
    (∀ C, 0 < C → 1 - Real.sqrt (1 - r₀) ≤ C →
      ∃ Tstar ≥ 0, ∀ t ≥ Tstar, smMatDiam hN (U t) ^ 2 < C) := by
  intro r₀ B_U γ_U
  have hinv := partiallyHomogeneous_invariant hN hn hx₀ hκ hU₀ hsol
  have hA_nn : 0 ≤ smMatDiam hN A := smMatDiam_nonneg hN A
  have hκ_pos : 0 < κ :=
    (div_nonneg (mul_nonneg (by norm_num) hA_nn) hx₀.le).trans_lt hκ
  have hr₀_nn : 0 ≤ r₀ :=
    div_nonneg (mul_nonneg (by norm_num) hA_nn) (mul_pos hκ_pos hx₀).le
  have hr₀_lt1 : r₀ < 1 := by
    dsimp [r₀]
    rw [div_lt_one (mul_pos hκ_pos hx₀)]
    have h1 := (div_lt_iff₀ hx₀).1 hκ
    linarith
  set s := Real.sqrt (1 - r₀)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (sub_pos.2 hr₀_lt1)
  have hs_le1 : s ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hlow_lt_high : 1 - s < 1 + s := by linarith
  have hmax_lt_high : max (smMatDiam hN U₀ ^ 2) (1 - s) < 1 + s := max_lt hU₀ hlow_lt_high
  have hBU_gt_low : 1 - s < B_U := by
    dsimp [B_U]
    linarith [le_max_right (smMatDiam hN U₀ ^ 2) (1 - s), hmax_lt_high]
  have hBU_lt_high : B_U < 1 + s := by
    dsimp [B_U]; linarith
  have hBU_pos : 0 < B_U := by linarith
  have hBU_lt2 : B_U < 2 := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ_pos : 0 < γ_U := by dsimp [γ_U]; linarith
  let ε_X : ℝ := (4 / 5 : ℝ) * smSphereAlign hN x₀
  have hεX_pos : 0 < ε_X := by dsimp [ε_X]; positivity
  let p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  have : Nonempty (Fin N × Fin N) := ⟨p₀⟩
  let c_X : ℝ := κ * γ_U * ε_X / 2
  have hc_X : 0 < c_X := div_pos (mul_pos (mul_pos hκ_pos hγ_pos) hεX_pos) two_pos
  let f₁ : Fin N × Fin N → ℝ → ℝ := fun p t ↦ 1 - ⟪x t p.1, x t p.2⟫_ℝ
  let f₁' : Fin N × Fin N → ℝ → ℝ := fun p t ↦ -((κ / (N : ℝ)) * ∑ k : Fin N,
    ((U t p.1 * (U t k)ᵀ).trace *
        (⟪x t k, x t p.2⟫_ℝ - ⟪x t p.1, x t k⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ) +
     (U t p.2 * (U t k)ᵀ).trace *
        (⟪x t p.1, x t k⟫_ℝ - ⟪x t k, x t p.2⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ)))
  have hexp₁ := forall_le_exp_of_hasDerivAt_at_max (f := f₁) (f' := f₁') (a := c_X) (b := 0) hc_X
    (fun p ↦ (continuous_const.sub
      ((continuous_x hsol p.1).inner (continuous_x hsol p.2))).continuousOn)
    (fun p t _ ↦ ((hasDerivAt_const t 1).sub
      (hasDerivAt_inner_partiallyHomog hsol t p.1 p.2)).congr_deriv (zero_sub _))
    (fun t ht p hp_max ↦ by
      rw [add_zero]
      have hij_min : ∀ r q, ⟪x t p.1, x t p.2⟫_ℝ ≤ ⟪x t r, x t q⟫_ℝ := fun r q ↦ by
        have hle := Finset.le_sup' (fun q' : Fin N × Fin N ↦ f₁ q' t) (Finset.mem_univ (r, q))
        rw [← hp_max] at hle
        dsimp [f₁] at hle
        linarith
      have hU_ge : ∀ r q, γ_U ≤ (U t r * (U t q)ᵀ).trace := fun r q ↦
        (hinv t ht.le).2.2.2.2.le.trans (smMatAlign_le hN (U t) r q)
      have hij_ge : ε_X ≤ ⟪x t p.1, x t p.2⟫_ℝ := (hinv t ht.le).1 p.1 p.2 |>.le
      have hcoup := inner_homog_at_min_ge hκ_pos.le hN (hsol.norm_eq_one t) hγ_pos.le
        hU_ge (hεX_pos.trans_le hij_ge) hij_min
      have hij_le1 : ⟪x t p.1, x t p.2⟫_ℝ ≤ 1 :=
        (real_inner_le_norm _ _).trans
          (by rw [hsol.norm_eq_one t p.1, hsol.norm_eq_one t p.2, mul_one])
      have hcX_le : c_X * f₁ p t ≤
          (κ * γ_U / 2) * ⟪x t p.1, x t p.2⟫_ℝ * (1 - ⟪x t p.1, x t p.2⟫_ℝ) := by
        have h1 : (κ * γ_U / 2) * ε_X ≤ (κ * γ_U / 2) * ⟪x t p.1, x t p.2⟫_ℝ :=
          mul_le_mul_of_nonneg_left hij_ge
            (div_nonneg (mul_nonneg hκ_pos.le hγ_pos.le) zero_le_two)
        have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hij_le1)
        exact h2.trans_eq' (by dsimp [c_X, f₁]; ring)
      dsimp [f₁']
      linarith only [hcoup, hcX_le])
  have hM₁_le : Finset.univ.sup' Finset.univ_nonempty (fun q : Fin N × Fin N ↦ f₁ q 0) ≤ 1 := by
    refine Finset.sup'_le _ _ fun q _ ↦ ?_
    dsimp [f₁]; rw [hsol.init_x q.1, hsol.init_x q.2]
    linarith [hx₀.trans_le (smSphereAlign_le hN x₀ q.1 q.2)]
  have hx_exp : ∀ t ≥ 0, ∀ i j, 1 - ⟪x t i, x t j⟫_ℝ ≤ 1 * Real.exp (-c_X * t) :=
      fun t ht i j ↦ by
    have hdec := hexp₁ t ht (i, j)
    simp only [zero_div, zero_mul, add_zero] at hdec
    exact hdec.trans (mul_le_mul_of_nonneg_right hM₁_le (Real.exp_pos _).le)
  have hdiam_tend : Tendsto (fun t ↦ smSphereDiam hN (x t)) atTop (𝓝 0) := by
    have hdiam_le : ∀ t ≥ 0, smSphereDiam hN (x t) ≤ Real.sqrt (2 * Real.exp (-c_X * t)) :=
      fun t ht ↦ by
        refine Real.le_sqrt_of_sq_le ?_
        rw [smSphereDiam_sq hN (hsol.norm_eq_one t)]
        obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf'
          (⟨p₀, Finset.mem_univ p₀⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
          (fun r ↦ ⟪x t r.1, x t r.2⟫_ℝ)
        have hq' : smSphereAlign hN (x t) = ⟪x t q.1, x t q.2⟫_ℝ := by rw [smSphereAlign_def, hq]
        rw [hq']
        linarith [hx_exp t ht q.1 q.2]
    exact squeeze_zero' (Eventually.of_forall fun t ↦ smSphereDiam_nonneg hN (x t))
      (eventually_atTop.2 ⟨0, hdiam_le⟩) (tendsto_sqrt_two_mul_exp hc_X)
  refine ⟨fun t ht ↦ (hinv t ht).2.2, ⟨1, zero_lt_one, c_X, hc_X, hx_exp, hdiam_tend⟩, ?_⟩
  intro C hC_pos hC_ge
  by_cases hC_B : B_U ≤ C
  · exact ⟨0, le_rfl, fun t ht ↦ (hinv t ht).2.2.2.1.trans_le hC_B⟩
  · push Not at hC_B
    have hu_eq : 2 * smMatDiam hN A / (κ * ε_X) = (5 / 8 : ℝ) * r₀ := by
      dsimp [ε_X, r₀]
      rw [div_eq_iff (mul_pos hκ_pos (by positivity)).ne']
      calc 2 * smMatDiam hN A
          = 2 * smMatDiam hN A * ((κ * smSphereAlign hN x₀) / (κ * smSphereAlign hN x₀)) := by
              rw [div_self (mul_pos hκ_pos hx₀).ne', mul_one]
        _ = (5 / 8 : ℝ) * (4 * smMatDiam hN A / (κ * smSphereAlign hN x₀)) *
              (κ * (4 / 5 * smSphereAlign hN x₀)) := by ring
    have hu_c : (2 * smMatDiam hN A / (κ * ε_X)) ^ 2 < C * (2 - C) := by
      rw [hu_eq]
      have hCs : C < 1 + s := hC_B.trans hBU_lt_high
      have hC_lt2 : C < 2 := hC_B.trans hBU_lt2
      have hdiff_nn : 0 ≤ (C - (1 - s)) * ((1 + s) - C) :=
        mul_nonneg (sub_nonneg.2 hC_ge) (sub_nonneg.2 hCs.le)
      have hs_sq : s * s = 1 - r₀ := Real.mul_self_sqrt (sub_nonneg.2 hr₀_lt1.le)
      have hquad : r₀ ≤ C * (2 - C) := by nlinarith
      rcases eq_or_lt_of_le hr₀_nn with hr0_eq | hr₀_pos
      · have hpos : 0 < C * (2 - C) := mul_pos hC_pos (sub_pos.2 hC_lt2)
        rw [← hr0_eq]
        linarith [show ((5 / 8 : ℝ) * 0) ^ 2 = 0 by norm_num]
      · have hsq_lt : ((5 / 8 : ℝ) * r₀) ^ 2 < r₀ := by nlinarith
        exact hsq_lt.trans_le hquad
    have hu_B : (2 * smMatDiam hN A / (κ * ε_X)) ^ 2 < B_U * (2 - B_U) ^ 2 := by
      rw [hu_eq]
      exact dissip_B_gt_of_r0 hr₀_nn hr₀_lt1 hBU_gt_low hBU_lt_high
    exact partiallyHomogeneous_trapping_of_bounds hN hκ_pos hsol hεX_pos
      (fun t ht p q ↦ (hinv t ht).1 p q |>.le) hC_pos hBU_lt2
      (fun t ht p q ↦ (hinv t ht).2.1 p q) hu_c hu_B

/-- **Lemma 6.2**: under `0 < A(X^0)`, `∃ i j, A i ≠ A j` (`\eqref{F-19}`),
`D(U^0)^2 < 1 + √(1 - 4 D(A) / (κ A(X^0)))`, and `4 D(A) / A(X^0) < κ`, every solution `(x, U)`
of `\eqref{F-3}` with `\eqref{F-19}` satisfies `smSphereDiam hN (x t) → 0` as `t → ∞` and enters
`smMatDiam hN (U t) ^ 2 < 1 - √(1 - 4 D(A) / (κ A(X^0)))` for all `t > Tstar` for some
`Tstar > 0`. -/
theorem sphereMatrix_partiallyHomogeneous_sphere_aggregation {N d n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {κ : ℝ} {Ω₀ : Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : 0 < smSphereAlign hN x₀)
    (hA_het : ∃ i j, A i ≠ A j)
    (hU₀ : smMatDiam hN U₀ ^ 2 <
      1 + Real.sqrt (1 - 4 * smMatDiam hN A / (κ * smSphereAlign hN x₀)))
    (hκ : 4 * smMatDiam hN A / smSphereAlign hN x₀ < κ)
    (hsol : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₀ U₀ x U) :
    Tendsto (fun t ↦ smSphereDiam hN (x t)) atTop (𝓝 0) ∧
    ∃ Tstar > 0, ∀ t > Tstar,
      smMatDiam hN (U t) ^ 2 <
        1 - Real.sqrt (1 - 4 * smMatDiam hN A / (κ * smSphereAlign hN x₀)) := by
  obtain ⟨-, ⟨_, _, _, _, _, hdiam_tend⟩, htrap⟩ :=
    sphereMatrix_partiallyHomogeneous_trapping hN hn hx₀ hκ hU₀ hsol
  obtain ⟨i₀, j₀, hij₀⟩ := hA_het
  have hA_pos : 0 < smMatDiam hN A :=
    (norm_pos_iff.2 (sub_ne_zero.2 hij₀)).trans_le (le_smMatDiam hN A i₀ j₀)
  have hκ_pos : 0 < κ := (div_pos (mul_pos (by norm_num) hA_pos) hx₀).trans hκ
  set r₀ := 4 * smMatDiam hN A / (κ * smSphereAlign hN x₀)
  have hr₀_pos : 0 < r₀ := div_pos (mul_pos (by norm_num) hA_pos) (mul_pos hκ_pos hx₀)
  have hr₀_lt1 : r₀ < 1 := by
    dsimp [r₀]
    rw [div_lt_one (mul_pos hκ_pos hx₀)]
    have h1 := (div_lt_iff₀ hx₀).1 hκ
    linarith
  have hsqrt_lt1 : Real.sqrt (1 - r₀) < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  have hC_pos : 0 < 1 - Real.sqrt (1 - r₀) := sub_pos.2 hsqrt_lt1
  obtain ⟨T₀, _, hT₀⟩ := htrap (1 - Real.sqrt (1 - r₀)) hC_pos le_rfl
  refine ⟨hdiam_tend, max T₀ 1, by positivity, fun t ht ↦ hT₀ t ((le_max_left T₀ 1).trans ht.le)⟩

end SphereAggregation

/-! ### 3. Relative-Matrix Contraction and Theorem 6.3 -/

section PartiallyLocked

private lemma gram_diff_coupling_split {n : ℕ}
    (Gij Gik Gkj Gtij Gtik Gtkj : Matrix (Fin n) (Fin n) ℝ) :
    ((Gkj - Gik * Gij) - (Gtkj - Gtik * Gtij)) +
      ((Gik - Gij * Gkj) - (Gtik - Gtij * Gtkj)) =
    (-2 : ℝ) • (Gij - Gtij) +
      ((Gik - Gtik) * (1 - Gij) + (1 - Gtik) * (Gij - Gtij) +
       (Gij - Gtij) * (1 - Gkj) + (1 - Gtij) * (Gkj - Gtkj)) := by
  rw [show (-2 : ℝ) • (Gij - Gtij) = -((Gij - Gtij) + (Gij - Gtij)) by rw [neg_smul, two_smul]]
  noncomm_ring

private lemma gram_diff_main_inner_le {N n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (G Gt : Fin N → Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hG_close : ∀ p q, ‖(1 : Matrix (Fin n) (Fin n) ℝ) - G p q‖ ≤ δ)
    (hGt_close : ∀ p q, ‖(1 : Matrix (Fin n) (Fin n) ℝ) - Gt p q‖ ≤ δ)
    {i j : Fin N} (hmax : ∀ p q, ‖G p q - Gt p q‖ ≤ ‖G i j - Gt i j‖) (k : Fin N) :
    ⟪G i j - Gt i j,
      ((G k j - G i k * G i j) - (Gt k j - Gt i k * Gt i j)) +
      ((G i k - G i j * G k j) - (Gt i k - Gt i j * Gt k j))⟫_ℝ ≤
      -2 * (1 - 2 * δ) * ‖G i j - Gt i j‖ ^ 2 := by
  rw [gram_diff_coupling_split, inner_add_right, frobenius_inner_eq_trace_mul_transpose,
    Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← frobenius_inner_eq_trace_mul_transpose, real_inner_self_eq_norm_sq]
  let D := G i j - Gt i j
  let rem := (G i k - Gt i k) * (1 - G i j) + (1 - Gt i k) * D +
    D * (1 - G k j) + (1 - Gt i j) * (G k j - Gt k j)
  have hD_nn : 0 ≤ ‖D‖ := norm_nonneg _
  have hrem : ‖rem‖ ≤ 4 * δ * ‖D‖ := by
    have h1 : ‖(G i k - Gt i k) * (1 - G i j)‖ ≤ ‖D‖ * δ :=
      (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul (hmax i k) (hG_close i j)
        (norm_nonneg _) hD_nn)
    have h2 : ‖(1 - Gt i k) * D‖ ≤ δ * ‖D‖ :=
      (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul (hGt_close i k) le_rfl hD_nn hδ)
    have h3 : ‖D * (1 - G k j)‖ ≤ ‖D‖ * δ :=
      (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul le_rfl (hG_close k j)
        (norm_nonneg _) hD_nn)
    have h4 : ‖(1 - Gt i j) * (G k j - Gt k j)‖ ≤ δ * ‖D‖ :=
      (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul (hGt_close i j) (hmax k j)
        (norm_nonneg _) hδ)
    have htri : ‖rem‖ ≤ ‖(G i k - Gt i k) * (1 - G i j)‖ + ‖(1 - Gt i k) * D‖ +
        ‖D * (1 - G k j)‖ + ‖(1 - Gt i j) * (G k j - Gt k j)‖ := by
      dsimp [rem]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    linarith only [htri, h1, h2, h3, h4]
  have hinner : ⟪D, rem⟫_ℝ ≤ 4 * δ * ‖D‖ ^ 2 :=
    (real_inner_le_norm D rem).trans
      ((mul_le_mul_of_nonneg_left hrem hD_nn).trans_eq (by ring))
  change -2 * ‖D‖ ^ 2 + ⟪D, rem⟫_ℝ ≤ -2 * (1 - 2 * δ) * ‖D‖ ^ 2
  linarith only [hinner]

/-- Exponential contraction of relative matrix products `U₁ t i * (U₁ t j)ᵀ - U₂ t i * (U₂ t j)ᵀ`
between any two solutions `(x₁, U₁)` and `(x₂, U₂)` of the partially homogeneous system once both
are trapped inside `smMatDiam ≤ δ < 1 / 2` with exponential sphere aggregation. -/
theorem sphereMatrix_partiallyHomogeneous_gram_diff_exp {N d n : ℕ} (hN : 0 < N) {κ : ℝ}
    (hκ_pos : 0 < κ) {Ω₀ : Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₁₀ x₂₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₁₀ U₂₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₁ x₂ : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U₁ U₂ : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol₁ : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₁₀ U₁₀ x₁ U₁)
    (hsol₂ : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₂₀ U₂₀ x₂ U₂)
    {δ C_X c_X : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ < 1 / 2)
    (hC_pos : 0 < C_X) (hc_pos : 0 < c_X)
    (hU₁_trap : ∀ s ≥ 0, smMatDiam hN (U₁ s) ≤ δ)
    (hU₂_trap : ∀ s ≥ 0, smMatDiam hN (U₂ s) ≤ δ)
    (hx₁_exp : ∀ s ≥ 0, ∀ p q, 1 - ⟪x₁ s p, x₁ s q⟫_ℝ ≤ C_X * Real.exp (-c_X * s))
    (hx₂_exp : ∀ s ≥ 0, ∀ p q, 1 - ⟪x₂ s p, x₂ s q⟫_ℝ ≤ C_X * Real.exp (-c_X * s)) :
    let K₀ := 16 * κ * (n : ℝ) * C_X
    let μ := min (κ * (1 - 2 * δ)) (c_X / 2)
    let M := max (4 * (n : ℝ)) (K₀ / (κ * (1 - 2 * δ))) + 1
    0 < μ ∧ 0 < M ∧ ∀ s ≥ 0, ∀ i j,
      ‖U₁ s i * (U₁ s j)ᵀ - U₂ s i * (U₂ s j)ᵀ‖ ^ 2 < M * Real.exp (-μ * s) := by
  intro K₀ μ M
  have h1_2δ : 0 < 1 - 2 * δ := by linarith
  have ha_pos : 0 < κ * (1 - 2 * δ) := mul_pos hκ_pos h1_2δ
  have hμ_pos : 0 < μ := lt_min ha_pos (half_pos hc_pos)
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ 4 * (n : ℝ) := by positivity
    dsimp [M]; linarith [le_max_left (4 * (n : ℝ)) (K₀ / (κ * (1 - 2 * δ)))]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let G₁ : ℝ → Fin N → Fin N → Matrix (Fin n) (Fin n) ℝ := fun s p q ↦ U₁ s p * (U₁ s q)ᵀ
  let G₂ : ℝ → Fin N → Fin N → Matrix (Fin n) (Fin n) ℝ := fun s p q ↦ U₂ s p * (U₂ s q)ᵀ
  let D : (Fin N × Fin N) → ℝ → Matrix (Fin n) (Fin n) ℝ := fun p s ↦ G₁ s p.1 p.2 - G₂ s p.1 p.2
  let D' : (Fin N × Fin N) → ℝ → Matrix (Fin n) (Fin n) ℝ := fun p s ↦
    (A p.1 * D p s - D p s * A p.2) +
    (κ / (2 * (N : ℝ))) • ∑ k : Fin N,
      ((((G₁ s k p.2 - G₁ s p.1 k * G₁ s p.1 p.2) -
          (G₂ s k p.2 - G₂ s p.1 k * G₂ s p.1 p.2)) +
        ((G₁ s p.1 k - G₁ s p.1 p.2 * G₁ s k p.2) -
          (G₂ s p.1 k - G₂ s p.1 p.2 * G₂ s k p.2))) +
       (((⟪x₁ s p.1, x₁ s k⟫_ℝ - 1) • (G₁ s k p.2 - G₁ s p.1 k * G₁ s p.1 p.2) -
          (⟪x₂ s p.1, x₂ s k⟫_ℝ - 1) • (G₂ s k p.2 - G₂ s p.1 k * G₂ s p.1 p.2)) +
        ((⟪x₁ s p.2, x₁ s k⟫_ℝ - 1) • (G₁ s p.1 k - G₁ s p.1 p.2 * G₁ s k p.2) -
          (⟪x₂ s p.2, x₂ s k⟫_ℝ - 1) • (G₂ s p.1 k - G₂ s p.1 p.2 * G₂ s k p.2))))
  have hD_deriv : ∀ p s, HasDerivAt (D p) (D' p s) s := fun p s ↦ by
    have hd1 := hasDerivAt_relMat_sphereMatrix hsol₁ s p.1 p.2
    have hd2 := hasDerivAt_relMat_sphereMatrix hsol₂ s p.1 p.2
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp [D, D', G₁, G₂]
    have hsplit_free : (A p.1 * (U₁ s p.1 * (U₁ s p.2)ᵀ) - (U₁ s p.1 * (U₁ s p.2)ᵀ) * A p.2) -
        (A p.1 * (U₂ s p.1 * (U₂ s p.2)ᵀ) - (U₂ s p.1 * (U₂ s p.2)ᵀ) * A p.2) =
        A p.1 * (U₁ s p.1 * (U₁ s p.2)ᵀ - U₂ s p.1 * (U₂ s p.2)ᵀ) -
          (U₁ s p.1 * (U₁ s p.2)ᵀ - U₂ s p.1 * (U₂ s p.2)ᵀ) * A p.2 := by noncomm_ring
    rw [← sub_add_sub_comm, hsplit_free, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsm : ∀ (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ),
        c • X = X + (c - 1) • X := fun c X ↦ by rw [sub_smul, one_smul]; abel
    rw [hsm ⟪x₁ s p.1, x₁ s k⟫_ℝ, hsm ⟪x₁ s p.2, x₁ s k⟫_ℝ,
      hsm ⟪x₂ s p.1, x₂ s k⟫_ℝ, hsm ⟪x₂ s p.2, x₂ s k⟫_ℝ]
    abel
  let f : (Fin N × Fin N) → ℝ → ℝ := fun p s ↦ ‖D p s‖ ^ 2 - M * Real.exp (-μ * s)
  let f' : (Fin N × Fin N) → ℝ → ℝ := fun p s ↦
    2 * ⟪D p s, D' p s⟫_ℝ + μ * M * Real.exp (-μ * s)
  have hcont : ∀ p, ContinuousOn (f p) (Ici 0) := fun p ↦
    (((continuous_iff_continuousAt.2 fun s ↦ (hD_deriv p s).continuousAt).norm.pow 2).sub
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      ).continuousOn
  have hderiv : ∀ p, ∀ s > 0, HasDerivAt (f p) (f' p s) s := fun p s _ ↦ by
    have hexp : HasDerivAt (fun r ↦ M * Real.exp (-μ * r))
        (M * (Real.exp (-μ * s) * (-μ))) s := by
      simpa using (((hasDerivAt_id s).const_mul (-μ)).exp).const_mul M
    refine ((hasDerivAt_norm_sq_realMat (hD_deriv p s)).sub hexp).congr_deriv ?_
    dsimp [f']; ring
  have hf0 : ∀ p, f p 0 < 0 := fun p ↦ by
    dsimp [f, D, G₁, G₂]
    have h1 := norm_orthogonalGroup_eq_sqrt
      (orthogonalGroup_mul_transpose_mem (hsol₁.mem_orthogonalGroup 0 p.1)
        (hsol₁.mem_orthogonalGroup 0 p.2))
    have h2 := norm_orthogonalGroup_eq_sqrt
      (orthogonalGroup_mul_transpose_mem (hsol₂.mem_orthogonalGroup 0 p.1)
        (hsol₂.mem_orthogonalGroup 0 p.2))
    have hnorm : ‖U₁ 0 p.1 * (U₁ 0 p.2)ᵀ - U₂ 0 p.1 * (U₂ 0 p.2)ᵀ‖ ≤ 2 * Real.sqrt (n : ℝ) :=
      (norm_sub_le _ _).trans (by rw [h1, h2]; ring_nf; rfl)
    have hsq : ‖U₁ 0 p.1 * (U₁ 0 p.2)ᵀ - U₂ 0 p.1 * (U₂ 0 p.2)ᵀ‖ ^ 2 ≤ 4 * (n : ℝ) := by
      have h3 : (2 * Real.sqrt (n : ℝ)) ^ 2 = 4 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq h3
    have h4M : 4 * (n : ℝ) < M := by
      dsimp [M]; linarith [le_max_left (4 * (n : ℝ)) (K₀ / (κ * (1 - 2 * δ)))]
    simp only [mul_zero, Real.exp_zero, mul_one]; linarith
  have hmax : ∀ s > 0, ∀ p, (∀ q, f q s ≤ 0) → f p s = 0 → f' p s < 0 := by
    intro s hs p hle heq
    rcases p with ⟨i, j⟩
    have hD_eq : ‖D (i, j) s‖ ^ 2 = M * Real.exp (-μ * s) := by dsimp [f] at heq; linarith
    have hmax_D : ∀ a b, ‖D (a, b) s‖ ≤ ‖D (i, j) s‖ := fun a b ↦ by
      have hab : ‖D (a, b) s‖ ^ 2 ≤ ‖D (i, j) s‖ ^ 2 := by
        have h := hle (a, b); dsimp [f] at h; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hab
    have hG₁_close : ∀ a b, ‖(1 : Matrix (Fin n) (Fin n) ℝ) - G₁ s a b‖ ≤ δ := fun a b ↦ by
      dsimp [G₁]
      rw [← frobenius_norm_sub_eq_one_sub_mul_transpose (U₁ s a)
        ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hsol₁.mem_orthogonalGroup s b))]
      exact (le_smMatDiam hN (U₁ s) a b).trans (hU₁_trap s hs.le)
    have hG₂_close : ∀ a b, ‖(1 : Matrix (Fin n) (Fin n) ℝ) - G₂ s a b‖ ≤ δ := fun a b ↦ by
      dsimp [G₂]
      rw [← frobenius_norm_sub_eq_one_sub_mul_transpose (U₂ s a)
        ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hsol₂.mem_orthogonalGroup s b))]
      exact (le_smMatDiam hN (U₂ s) a b).trans (hU₂_trap s hs.le)
    have hG₁_orth : ∀ a b, G₁ s a b ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun a b ↦
      orthogonalGroup_mul_transpose_mem (hsol₁.mem_orthogonalGroup s a)
        (hsol₁.mem_orthogonalGroup s b)
    have hG₂_orth : ∀ a b, G₂ s a b ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun a b ↦
      orthogonalGroup_mul_transpose_mem (hsol₂.mem_orthogonalGroup s a)
        (hsol₂.mem_orthogonalGroup s b)
    have hG₁_norm : ∀ a b, ‖G₁ s a b‖ = Real.sqrt (n : ℝ) :=
      fun a b ↦ norm_orthogonalGroup_eq_sqrt (hG₁_orth a b)
    have hG₂_norm : ∀ a b, ‖G₂ s a b‖ = Real.sqrt (n : ℝ) :=
      fun a b ↦ norm_orthogonalGroup_eq_sqrt (hG₂_orth a b)
    have hD_norm : ‖D (i, j) s‖ ≤ 2 * Real.sqrt (n : ℝ) := by
      dsimp [D]; exact (norm_sub_le _ _).trans (by rw [hG₁_norm i j, hG₂_norm i j]; ring_nf; rfl)
    have hdiff_le : ∀ {X Y : Matrix (Fin n) (Fin n) ℝ},
        X ∈ Matrix.orthogonalGroup (Fin n) ℝ → Y ∈ Matrix.orthogonalGroup (Fin n) ℝ →
        ‖X - Y‖ ≤ 2 * Real.sqrt (n : ℝ) := fun {X Y} hX hY ↦
      (norm_sub_le X Y).trans (by
        rw [norm_orthogonalGroup_eq_sqrt hX, norm_orthogonalGroup_eq_sqrt hY]; ring_nf; rfl)
    have hG₁_diff_le : ∀ a b c e f' g',
        ‖G₁ s a b - G₁ s c e * G₁ s f' g'‖ ≤ 2 * Real.sqrt (n : ℝ) := fun a b c e f' g' ↦
      hdiff_le (hG₁_orth a b) (mul_mem (hG₁_orth c e) (hG₁_orth f' g'))
    have hG₂_diff_le : ∀ a b c e f' g',
        ‖G₂ s a b - G₂ s c e * G₂ s f' g'‖ ≤ 2 * Real.sqrt (n : ℝ) := fun a b c e f' g' ↦
      hdiff_le (hG₂_orth a b) (mul_mem (hG₂_orth c e) (hG₂_orth f' g'))
    have hx₁_abs : ∀ a b, |⟪x₁ s a, x₁ s b⟫_ℝ - 1| ≤ C_X * Real.exp (-c_X * s) := fun a b ↦ by
      have hle1 : ⟪x₁ s a, x₁ s b⟫_ℝ ≤ 1 :=
        (real_inner_le_norm _ _).trans
          (by rw [hsol₁.norm_eq_one s a, hsol₁.norm_eq_one s b, mul_one])
      rw [abs_of_nonpos (sub_nonpos.2 hle1), neg_sub]
      exact hx₁_exp s hs.le a b
    have hx₂_abs : ∀ a b, |⟪x₂ s a, x₂ s b⟫_ℝ - 1| ≤ C_X * Real.exp (-c_X * s) := fun a b ↦ by
      have hle1 : ⟪x₂ s a, x₂ s b⟫_ℝ ≤ 1 :=
        (real_inner_le_norm _ _).trans
          (by rw [hsol₂.norm_eq_one s a, hsol₂.norm_eq_one s b, mul_one])
      rw [abs_of_nonpos (sub_nonpos.2 hle1), neg_sub]
      exact hx₂_exp s hs.le a b
    have hsum_le : ∑ k : Fin N, ⟪D (i, j) s,
        ((((G₁ s k j - G₁ s i k * G₁ s i j) - (G₂ s k j - G₂ s i k * G₂ s i j)) +
          ((G₁ s i k - G₁ s i j * G₁ s k j) - (G₂ s i k - G₂ s i j * G₂ s k j))) +
         (((⟪x₁ s i, x₁ s k⟫_ℝ - 1) • (G₁ s k j - G₁ s i k * G₁ s i j) -
            (⟪x₂ s i, x₂ s k⟫_ℝ - 1) • (G₂ s k j - G₂ s i k * G₂ s i j)) +
          ((⟪x₁ s j, x₁ s k⟫_ℝ - 1) • (G₁ s i k - G₁ s i j * G₁ s k j) -
            (⟪x₂ s j, x₂ s k⟫_ℝ - 1) • (G₂ s i k - G₂ s i j * G₂ s k j))))⟫_ℝ ≤
        (N : ℝ) * (-2 * (1 - 2 * δ) * ‖D (i, j) s‖ ^ 2 +
          16 * (n : ℝ) * C_X * Real.exp (-c_X * s)) := by
      calc ∑ k : Fin N, _
          ≤ ∑ _k : Fin N, (-2 * (1 - 2 * δ) * ‖D (i, j) s‖ ^ 2 +
              16 * (n : ℝ) * C_X * Real.exp (-c_X * s)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [inner_add_right]
            refine add_le_add
              (gram_diff_main_inner_le hδ_pos.le (G₁ s) (G₂ s) hG₁_close hG₂_close hmax_D k) ?_
            have herr_norm : ‖((⟪x₁ s i, x₁ s k⟫_ℝ - 1) • (G₁ s k j - G₁ s i k * G₁ s i j) -
                  (⟪x₂ s i, x₂ s k⟫_ℝ - 1) • (G₂ s k j - G₂ s i k * G₂ s i j)) +
                ((⟪x₁ s j, x₁ s k⟫_ℝ - 1) • (G₁ s i k - G₁ s i j * G₁ s k j) -
                  (⟪x₂ s j, x₂ s k⟫_ℝ - 1) • (G₂ s i k - G₂ s i j * G₂ s k j))‖ ≤
                8 * Real.sqrt (n : ℝ) * (C_X * Real.exp (-c_X * s)) := by
              have hterm : ∀ {a₁ a₂ : ℝ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ},
                  |a₁| ≤ C_X * Real.exp (-c_X * s) → |a₂| ≤ C_X * Real.exp (-c_X * s) →
                  ‖M₁‖ ≤ 2 * Real.sqrt (n : ℝ) → ‖M₂‖ ≤ 2 * Real.sqrt (n : ℝ) →
                  ‖a₁ • M₁ - a₂ • M₂‖ ≤ 4 * Real.sqrt (n : ℝ) * (C_X * Real.exp (-c_X * s)) := by
                intro a₁ a₂ M₁ M₂ ha₁ ha₂ hM₁ hM₂
                have hb1 : ‖a₁ • M₁‖ ≤ (C_X * Real.exp (-c_X * s)) * (2 * Real.sqrt (n : ℝ)) := by
                  rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul ha₁ hM₁ (norm_nonneg _) (by positivity)
                have hb2 : ‖a₂ • M₂‖ ≤ (C_X * Real.exp (-c_X * s)) * (2 * Real.sqrt (n : ℝ)) := by
                  rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul ha₂ hM₂ (norm_nonneg _) (by positivity)
                exact (norm_sub_le _ _).trans (by linarith only [hb1, hb2])
              have ht1 := hterm (hx₁_abs i k) (hx₂_abs i k) (hG₁_diff_le k j i k i j)
                (hG₂_diff_le k j i k i j)
              have ht2 := hterm (hx₁_abs j k) (hx₂_abs j k) (hG₁_diff_le i k i j k j)
                (hG₂_diff_le i k i j k j)
              exact (norm_add_le _ _).trans (by linarith only [ht1, ht2])
            have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg n)
            calc ⟪D (i, j) s, _⟫_ℝ ≤ ‖D (i, j) s‖ * _ := real_inner_le_norm _ _
              _ ≤ (2 * Real.sqrt (n : ℝ)) *
                    (8 * Real.sqrt (n : ℝ) * (C_X * Real.exp (-c_X * s))) :=
                  mul_le_mul hD_norm herr_norm (norm_nonneg _) (by positivity)
              _ = 16 * (n : ℝ) * C_X * Real.exp (-c_X * s) := by
                  calc (2 * Real.sqrt (n : ℝ)) *
                        (8 * Real.sqrt (n : ℝ) * (C_X * Real.exp (-c_X * s)))
                      = 16 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
                          (C_X * Real.exp (-c_X * s)) := by ring
                    _ = 16 * (n : ℝ) * C_X * Real.exp (-c_X * s) := by rw [hsqrt_sq]; ring
        _ = (N : ℝ) * (-2 * (1 - 2 * δ) * ‖D (i, j) s‖ ^ 2 +
              16 * (n : ℝ) * C_X * Real.exp (-c_X * s)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hD_inner : 2 * ⟪D (i, j) s, D' (i, j) s⟫_ℝ ≤
        -2 * κ * (1 - 2 * δ) * ‖D (i, j) s‖ ^ 2 + K₀ * Real.exp (-c_X * s) := by
      dsimp [D']
      rw [inner_add_right, real_inner_skew_mul_sub_mul_skew (hsol₁.skew_A i) (hsol₁.skew_A j),
        zero_add, frobenius_inner_eq_trace_mul_transpose, Matrix.transpose_smul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, ← frobenius_inner_eq_trace_mul_transpose, inner_sum,
        ← mul_assoc]
      have hsimp : 2 * (κ / (2 * (N : ℝ))) * ((N : ℝ) * (-2 * (1 - 2 * δ) * ‖D (i, j) s‖ ^ 2 +
          16 * (n : ℝ) * C_X * Real.exp (-c_X * s))) =
          -2 * κ * (1 - 2 * δ) * ‖D (i, j) s‖ ^ 2 + K₀ * Real.exp (-c_X * s) := by
        dsimp [K₀]; field_simp [hN_pos.ne']
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq hsimp
    have hexp_cmp : Real.exp (-c_X * s) ≤ Real.exp (-μ * s) := Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right
        (neg_le_neg ((min_le_right _ _).trans (by linarith only [hc_pos]))) hs.le)
    have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
    have hM_gt : K₀ < κ * (1 - 2 * δ) * M := ((div_lt_iff₀ ha_pos).1
      (by dsimp [M]; linarith only [le_max_right (4 * (n : ℝ)) (K₀ / (κ * (1 -
        2 * δ)))])).trans_eq (mul_comm _ _)
    have hcoef_neg : (μ - 2 * κ * (1 - 2 * δ)) * M + K₀ < 0 := by
      have hμ_le : μ ≤ κ * (1 - 2 * δ) := min_le_left _ _
      have h1 : (μ - 2 * κ * (1 - 2 * δ)) * M ≤ -(κ * (1 - 2 * δ) * M) :=
        (mul_le_mul_of_nonneg_right (by linarith only [hμ_le]) hM_pos.le).trans_eq (neg_mul _ _)
      linarith only [h1, hM_gt]
    rw [hD_eq] at hD_inner
    have hK_le : K₀ * Real.exp (-c_X * s) ≤ K₀ * Real.exp (-μ * s) :=
      mul_le_mul_of_nonneg_left hexp_cmp hK₀_nn
    have hlin : 2 * ⟪D (i, j) s, D' (i, j) s⟫_ℝ + μ * M * Real.exp (-μ * s) ≤
        ((μ - 2 * κ * (1 - 2 * δ)) * M + K₀) * Real.exp (-μ * s) := by
      linarith only [hD_inner, hK_le,
        show (-2 * κ * (1 - 2 * δ) * (M * Real.exp (-μ * s)) + K₀ * Real.exp (-μ * s)) +
          μ * M * Real.exp (-μ * s) =
          ((μ - 2 * κ * (1 - 2 * δ)) * M + K₀) * Real.exp (-μ * s) by ring]
    exact hlin.trans_lt (mul_neg_of_neg_of_pos hcoef_neg (Real.exp_pos _))
  have hinv := forall_lt_of_hasDerivAt_at_max_Ici hcont hderiv hf0 hmax
  exact ⟨hμ_pos, hM_pos, fun s hs i j ↦ sub_lt_zero.1 (hinv s hs (i, j))⟩

private lemma sphereMatrix_partiallyHomogeneous_trap_half {N d n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {κ : ℝ} {Ω₀ : Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : 0 < smSphereAlign hN x₀)
    (hκ : 4 * smMatDiam hN A / smSphereAlign hN x₀ < κ)
    (hU₀ : smMatDiam hN U₀ ^ 2 <
      1 + Real.sqrt (1 - 4 * smMatDiam hN A / (κ * smSphereAlign hN x₀)))
    (hsol : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₀ U₀ x U) :
    ∃ Tstar ≥ 0, ∀ t ≥ Tstar, smMatDiam hN (U t) ≤ Real.sqrt (6 / 25) := by
  have hinv := partiallyHomogeneous_invariant hN hn hx₀ hκ hU₀ hsol
  obtain ⟨_, ⟨_, _, _, _, _, hdiam_tend⟩, _⟩ :=
    sphereMatrix_partiallyHomogeneous_trapping hN hn hx₀ hκ hU₀ hsol
  have hA_nn : 0 ≤ smMatDiam hN A := smMatDiam_nonneg hN A
  have hκ_pos : 0 < κ := (div_nonneg (mul_nonneg (by norm_num) hA_nn) hx₀.le).trans_lt hκ
  have hx₀_le1 : smSphereAlign hN x₀ ≤ 1 := smSphereAlign_le_one hN hsol.norm_init
  set r₀ := 4 * smMatDiam hN A / (κ * smSphereAlign hN x₀)
  set s := Real.sqrt (1 - r₀)
  set B_U := (max (smMatDiam hN U₀ ^ 2) (1 - s) + (1 + s)) / 2
  have hr₀_nn : 0 ≤ r₀ := div_nonneg (mul_nonneg (by norm_num) hA_nn) (mul_pos hκ_pos hx₀).le
  have hr₀_lt1 : r₀ < 1 := by
    dsimp [r₀]; rw [div_lt_one (mul_pos hκ_pos hx₀)]
    exact (div_lt_iff₀ hx₀).1 hκ
  have hs_pos : 0 < s := Real.sqrt_pos.2 (sub_pos.2 hr₀_lt1)
  have hs_le1 : s ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hmax_lt_high : max (smMatDiam hN U₀ ^ 2) (1 - s) < 1 + s :=
    max_lt hU₀ (by linarith)
  have hBU_gt_low : 1 - s < B_U := by
    dsimp [B_U]; linarith [le_max_right (smMatDiam hN U₀ ^ 2) (1 - s), hmax_lt_high]
  have hBU_lt_high : B_U < 1 + s := by dsimp [B_U]; linarith
  have hBU_lt2 : B_U < 2 := by linarith
  by_cases hB_le : B_U ≤ 6 / 25
  · refine ⟨0, le_rfl, fun t ht ↦ Real.le_sqrt_of_sq_le ?_⟩
    exact ((hinv t ht).2.2.2.1.le).trans hB_le
  · push Not at hB_le
    have halign_tend : Tendsto (fun t ↦ smSphereAlign hN (x t)) atTop (𝓝 1) := by
      have hlim : Tendsto (fun t ↦ 1 - smSphereDiam hN (x t) ^ 2 / 2) atTop
          (𝓝 (1 - (0 : ℝ) ^ 2 / 2)) :=
        tendsto_const_nhds.sub ((hdiam_tend.pow 2).div_const 2)
      have hlim1 : Tendsto (fun t ↦ 1 - smSphereDiam hN (x t) ^ 2 / 2) atTop (𝓝 1) := by
        simpa using hlim
      refine hlim1.congr' (Eventually.of_forall fun t ↦ ?_)
      linarith [smSphereDiam_sq hN (hsol.norm_eq_one t)]
    obtain ⟨T₁, hT₁⟩ :=
      eventually_atTop.1 (halign_tend.eventually (le_mem_nhds (by norm_num : (4 / 5 : ℝ) < 1)))
    let T1 := max T₁ 0
    have hT1_nn : 0 ≤ T1 := le_max_right T₁ 0
    have hx_ge : ∀ τ ≥ 0, ∀ p q, (4 / 5 : ℝ) ≤ ⟪x (T1 + τ) p, x (T1 + τ) q⟫_ℝ :=
      fun τ hτ p q ↦ (hT₁ (T1 + τ) (by linarith [le_max_left T₁ 0])).trans
        (smSphereAlign_le hN (x (T1 + τ)) p q)
    have hU_lt : ∀ τ ≥ 0, ∀ p q, ‖U (T1 + τ) p - U (T1 + τ) q‖ ^ 2 < B_U :=
      fun τ hτ p q ↦ (hinv (T1 + τ) (by linarith)).2.1 p q
    have hu_nn : 0 ≤ 2 * smMatDiam hN A / (κ * (4 / 5 : ℝ)) := by positivity
    have hda_κ : 4 * smMatDiam hN A / κ < 1 := by
      rw [div_lt_one hκ_pos]
      have h1 := (div_lt_iff₀ hx₀).1 hκ
      have h2 : κ * smSphereAlign hN x₀ ≤ κ * 1 := mul_le_mul_of_nonneg_left hx₀_le1 hκ_pos.le
      linarith
    have hu_lt : 2 * smMatDiam hN A / (κ * (4 / 5 : ℝ)) < 5 / 8 := by
      have hmul : 2 * smMatDiam hN A / (κ * (4 / 5 : ℝ)) =
        (5 / 8 : ℝ) * (4 * smMatDiam hN A / κ) := by
        ring
      rw [hmul]; linarith
    have hu_c : (2 * smMatDiam hN A / (κ * (4 / 5 : ℝ))) ^ 2 < (6 / 25 : ℝ) * (2 - 6 / 25) := by
      have hsq : (2 * smMatDiam hN A / (κ * (4 / 5 : ℝ))) ^ 2 < (5 / 8 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith) hu_lt
      linarith
    have hu_le_r0 : 2 * smMatDiam hN A / (κ * (4 / 5 : ℝ)) ≤ (5 / 8 : ℝ) * r₀ := by
      have h1 : 4 * smMatDiam hN A / κ ≤ r₀ := by
        dsimp [r₀]
        exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hA_nn)
          (mul_pos hκ_pos hx₀) (mul_le_of_le_one_right hκ_pos.le hx₀_le1)
      have hmul : 2 * smMatDiam hN A / (κ * (4 / 5 : ℝ)) =
        (5 / 8 : ℝ) * (4 * smMatDiam hN A / κ) := by
        ring
      rw [hmul]; linarith
    have hu_B : (2 * smMatDiam hN A / (κ * (4 / 5 : ℝ))) ^ 2 < B_U * (2 - B_U) ^ 2 := by
      have hsq : (2 * smMatDiam hN A / (κ * (4 / 5 : ℝ))) ^ 2 ≤ ((5 / 8 : ℝ) * r₀) ^ 2 :=
        sq_le_sq' (by linarith) hu_le_r0
      exact hsq.trans_lt (dissip_B_gt_of_r0 hr₀_nn hr₀_lt1 hBU_gt_low hBU_lt_high)
    obtain ⟨T₂, hT₂0, hT₂⟩ := partiallyHomogeneous_trapping_of_bounds hN hκ_pos
      (isSphereMatrixSol_shift hsol T1)
        (by norm_num) hx_ge (by norm_num) hBU_lt2 hU_lt hu_c hu_B
    refine ⟨T1 + T₂, by linarith, fun t ht ↦ Real.le_sqrt_of_sq_le ?_⟩
    have hsq := hT₂ (t - T1) (by linarith)
    simp only [add_sub_cancel] at hsq
    exact hsq.le

/-- Two-solution relative-matrix synchronization corollary for `\eqref{F-3}` with `\eqref{F-19}`:
any two solutions in the Theorem 6.3 coupling basin have
`‖U₁ t i * (U₁ t j)ᵀ - U₂ t i * (U₂ t j)ᵀ‖ → 0` exponentially as `t → ∞`. -/
theorem sphereMatrix_partiallyHomogeneous_two_sol_gram_sync {N d n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {κ : ℝ} {Ω₀ : Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₁₀ x₂₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₁₀ U₂₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₁ x₂ : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U₁ U₂ : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₁₀ : 0 < smSphereAlign hN x₁₀)
    (hκ₁ : 4 * smMatDiam hN A / smSphereAlign hN x₁₀ < κ)
    (hU₁₀ : smMatDiam hN U₁₀ ^ 2 <
      1 + Real.sqrt (1 - 4 * smMatDiam hN A / (κ * smSphereAlign hN x₁₀)))
    (hsol₁ : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₁₀ U₁₀ x₁ U₁)
    (hx₂₀ : 0 < smSphereAlign hN x₂₀)
    (hκ₂ : 4 * smMatDiam hN A / smSphereAlign hN x₂₀ < κ)
    (hU₂₀ : smMatDiam hN U₂₀ ^ 2 <
      1 + Real.sqrt (1 - 4 * smMatDiam hN A / (κ * smSphereAlign hN x₂₀)))
    (hsol₂ : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₂₀ U₂₀ x₂ U₂) :
    ∀ i j, Tendsto (fun t ↦ ‖U₁ t i * (U₁ t j)ᵀ - U₂ t i * (U₂ t j)ᵀ‖) atTop (𝓝 0) := by
  have hA_nn : 0 ≤ smMatDiam hN A := smMatDiam_nonneg hN A
  have hκ_pos : 0 < κ := (div_nonneg (mul_nonneg (by norm_num) hA_nn) hx₁₀.le).trans_lt hκ₁
  obtain ⟨-, ⟨C₁, hC₁, c₁, hc₁, hx₁_exp, -⟩, -⟩ :=
    sphereMatrix_partiallyHomogeneous_trapping hN hn hx₁₀ hκ₁ hU₁₀ hsol₁
  obtain ⟨-, ⟨C₂, hC₂, c₂, hc₂, hx₂_exp, -⟩, -⟩ :=
    sphereMatrix_partiallyHomogeneous_trapping hN hn hx₂₀ hκ₂ hU₂₀ hsol₂
  obtain ⟨T₁, hT₁0, hT₁⟩ :=
    sphereMatrix_partiallyHomogeneous_trap_half hN hn hx₁₀ hκ₁ hU₁₀ hsol₁
  obtain ⟨T₂, hT₂0, hT₂⟩ :=
    sphereMatrix_partiallyHomogeneous_trap_half hN hn hx₂₀ hκ₂ hU₂₀ hsol₂
  let δ : ℝ := Real.sqrt (6 / 25)
  have hδ_pos : 0 < δ := Real.sqrt_pos.2 (by norm_num)
  have hδ_half : δ < 1 / 2 := by
    have hlt : Real.sqrt (6 / 25) < Real.sqrt (1 / 4) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  let Tstar := max T₁ T₂
  have hTstar0 : 0 ≤ Tstar := le_trans hT₁0 (le_max_left _ _)
  let C_X := max C₁ C₂
  let c_X := min c₁ c₂
  have hCX_pos : 0 < C_X := lt_max_of_lt_left hC₁
  have hcX_pos : 0 < c_X := lt_min hc₁ hc₂
  obtain ⟨hμ_pos, _, hdiff⟩ := sphereMatrix_partiallyHomogeneous_gram_diff_exp hN hκ_pos
    (isSphereMatrixSol_shift hsol₁ Tstar) (isSphereMatrixSol_shift hsol₂ Tstar)
    hδ_pos hδ_half hCX_pos hcX_pos
    (fun s hs ↦ hT₁ (Tstar + s) (by linarith only [le_max_left T₁ T₂, hs]))
    (fun s hs ↦ hT₂ (Tstar + s) (by linarith only [le_max_right T₁ T₂, hs]))
    (fun s hs p q ↦ (hx₁_exp (Tstar + s) (by linarith only [hTstar0, hs]) p q).trans
      (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2
        (by nlinarith [min_le_left c₁ c₂, hc₁])) (Real.exp_pos _).le hCX_pos.le))
    (fun s hs p q ↦ (hx₂_exp (Tstar + s) (by linarith only [hTstar0, hs]) p q).trans
      (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2
        (by nlinarith [min_le_right c₁ c₂, hc₂])) (Real.exp_pos _).le hCX_pos.le))
  intro i j
  let M := max (4 * (n : ℝ)) ((16 * κ * (n : ℝ) * C_X) / (κ * (1 - 2 * δ))) + 1
  let μ := min (κ * (1 - 2 * δ)) (c_X / 2)
  have hlim_rhs : Tendsto (fun t ↦ Real.sqrt (M * Real.exp (-μ * (t - Tstar)))) atTop (𝓝 0) := by
    have harg : Tendsto (fun t ↦ -μ * (t - Tstar)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hμ_pos)
        (tendsto_atTop_add_const_right _ (-Tstar) tendsto_id)
    have hexp : Tendsto (fun t ↦ M * Real.exp (-μ * (t - Tstar))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul M
    have hcomp : Tendsto (fun t ↦ Real.sqrt (M * Real.exp (-μ * (t - Tstar))))
        atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hexp
    simpa [Real.sqrt_zero] using hcomp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs
  refine eventually_atTop.2 ⟨Tstar, fun t ht ↦ ?_⟩
  have hsq := hdiff (t - Tstar) (sub_nonneg.2 ht) i j
  rw [add_sub_cancel] at hsq
  exact Real.le_sqrt_of_sq_le hsq.le

private lemma so_cauchy_lim_of_shift_exp {n : ℕ} (G : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hG_so : ∀ t, G t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) {M μ Tstar : ℝ}
    (hμ : 0 < μ)
    (hshift : ∀ t ≥ Tstar, ∀ τ ≥ 0, ‖G t - G (t + τ)‖ ^ 2 ≤ M * Real.exp (-μ * (t - Tstar))) :
    ∃ G_inf ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, Tendsto G atTop (𝓝 G_inf) := by
  have hc : CauchySeq G := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun t : ℝ ↦ Real.sqrt (M * Real.exp (-μ * (t - Tstar))))
        atTop (𝓝 0) := by
      have harg : Tendsto (fun t ↦ -μ * (t - Tstar)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hμ)
          (tendsto_atTop_add_const_right _ (-Tstar) tendsto_id)
      have hexp : Tendsto (fun t ↦ M * Real.exp (-μ * (t - Tstar))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp harg).const_mul M
      have hcomp : Tendsto (fun t ↦ Real.sqrt (M * Real.exp (-μ * (t - Tstar))))
          atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hexp
      rwa [Real.sqrt_zero] at hcomp
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max Tstar M₀, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    rw [dist_eq_norm]
    rcases le_total t₁ t₂ with h12 | h21
    · have hle := Real.le_sqrt_of_sq_le
        (hshift t₁ ((le_max_left Tstar M₀).trans ht₁) (t₂ - t₁) (sub_nonneg.2 h12))
      rw [add_sub_cancel] at hle
      exact hle.trans_lt (hM₀ t₁ ((le_max_right Tstar M₀).trans ht₁))
    · rw [norm_sub_rev]
      have hle := Real.le_sqrt_of_sq_le
        (hshift t₂ ((le_max_left Tstar M₀).trans ht₂) (t₁ - t₂) (sub_nonneg.2 h21))
      rw [add_sub_cancel] at hle
      exact hle.trans_lt (hM₀ t₂ ((le_max_right Tstar M₀).trans ht₂))
  obtain ⟨G_inf, hG_lim⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨G_inf, (isClosed_SO n).mem_of_tendsto hG_lim (Eventually.of_forall hG_so), hG_lim⟩

private lemma partiallyHomogeneous_gram_shift_bound {N d n : ℕ} (hN : 0 < N) {κ : ℝ}
    (hκ_pos : 0 < κ)
    {Ω₀ : Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₀ U₀ x U)
    {C_X c_X Tstar : ℝ} (hCX_pos : 0 < C_X) (hcX_pos : 0 < c_X) (hT0 : 0 ≤ Tstar)
    (hx_exp : ∀ t ≥ 0, ∀ i j, 1 - ⟪x t i, x t j⟫_ℝ ≤ C_X * Real.exp (-c_X * t))
    (hT : ∀ t ≥ Tstar, smMatDiam hN (U t) ≤ Real.sqrt (6 / 25)) :
    let δ : ℝ := Real.sqrt (6 / 25)
    let μ : ℝ := min (κ * (1 - 2 * δ)) (c_X / 2)
    let M : ℝ := max (4 * (n : ℝ)) ((16 * κ * (n : ℝ) * C_X) / (κ * (1 - 2 * δ))) + 1
    0 < μ ∧ 0 < M ∧ ∀ τ ≥ 0, ∀ t ≥ Tstar, ∀ i j,
      ‖U t i * (U t j)ᵀ - U (t + τ) i * (U (t + τ) j)ᵀ‖ ^ 2 ≤
        M * Real.exp (-μ * (t - Tstar)) := by
  intro δ μ M
  have hδ_pos : 0 < δ := Real.sqrt_pos.2 (by norm_num)
  have hδ_half : δ < 1 / 2 := by
    have hlt : Real.sqrt (6 / 25) < Real.sqrt (1 / 4) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h1_2δ : 0 < 1 - 2 * δ := by linarith
  have hμ_pos : 0 < μ := lt_min (mul_pos hκ_pos h1_2δ) (half_pos hcX_pos)
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ 4 * (n : ℝ) := by positivity
    dsimp [M]; linarith [le_max_left (4 * (n : ℝ)) ((16 * κ * (n : ℝ) * C_X) / (κ * (1 - 2 * δ)))]
  refine ⟨hμ_pos, hM_pos, fun τ hτ t ht i j ↦ ?_⟩
  obtain ⟨-, -, hdiff⟩ := sphereMatrix_partiallyHomogeneous_gram_diff_exp hN hκ_pos
    (isSphereMatrixSol_shift hsol Tstar) (isSphereMatrixSol_shift hsol (Tstar + τ))
    hδ_pos hδ_half hCX_pos hcX_pos
    (fun s hs ↦ hT (Tstar + s) (by linarith only [hT0, hs]))
    (fun s hs ↦ hT (Tstar + τ + s) (by linarith only [hT0, hτ, hs]))
    (fun s hs p q ↦ (hx_exp (Tstar + s) (by linarith only [hT0, hs]) p q).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        have hle_s : c_X * s ≤ c_X * (Tstar + s) :=
          mul_le_mul_of_nonneg_left (by linarith only [hT0]) hcX_pos.le
        linarith only [hle_s])) hCX_pos.le))
    (fun s hs p q ↦ (hx_exp (Tstar + τ + s) (by linarith only [hT0, hτ, hs]) p q).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        have hle_s : c_X * s ≤ c_X * (Tstar + τ + s) :=
          mul_le_mul_of_nonneg_left (by linarith only [hT0, hτ]) hcX_pos.le
        linarith only [hle_s])) hCX_pos.le))
  have hsq := hdiff (t - Tstar) (sub_nonneg.2 ht) i j
  have hidx : Tstar + τ + (t - Tstar) = t + τ := by ring
  rw [add_sub_cancel, hidx] at hsq
  exact hsq.le

/-- **Theorem 6.3**: under `0 < A(X^0)`,
`D(U^0)^2 < 1 + √(1 - 4 D(A) / (κ A(X^0)))`, and `4 D(A) / A(X^0) < κ`, every solution `(x, U)`
of the partially homogeneous system `\eqref{F-3}` with `\eqref{F-19}` (`Ω_ℓ ≡ Ω₀`) tends to a
partially locked state `TendsToPartiallyLockedState hN x U`, with each `U_i(t) U_j(t)ᵀ` converging
exponentially in `SO(n)` to `G_inf i j`. -/
theorem sphereMatrix_partiallyHomogeneous_partiallyLocked {N d n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {κ : ℝ} {Ω₀ : Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : 0 < smSphereAlign hN x₀)
    (hκ : 4 * smMatDiam hN A / smSphereAlign hN x₀ < κ)
    (hU₀ : smMatDiam hN U₀ ^ 2 <
      1 + Real.sqrt (1 - 4 * smMatDiam hN A / (κ * smSphereAlign hN x₀)))
    (hsol : IsSphereMatrixSol κ (fun _ ↦ Ω₀) A x₀ U₀ x U) :
    TendsToPartiallyLockedState hN x U ∧
    ∃ G_inf : Fin N → Fin N → Matrix (Fin n) (Fin n) ℝ, ∃ C_U > 0, ∃ c_U > 0,
      (∀ i j, G_inf i j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      (∀ i j, Tendsto (fun t ↦ U t i * (U t j)ᵀ) atTop (𝓝 (G_inf i j))) ∧
      (∀ t ≥ 0, ∀ i j, ‖U t i * (U t j)ᵀ - G_inf i j‖ ≤ C_U * Real.exp (-c_U * t)) := by
  have hA_nn : 0 ≤ smMatDiam hN A := smMatDiam_nonneg hN A
  have hκ_pos : 0 < κ := (div_nonneg (mul_nonneg (by norm_num) hA_nn) hx₀.le).trans_lt hκ
  obtain ⟨-, ⟨C_X, hCX_pos, c_X, hcX_pos, hx_exp, hdiam_tend⟩, -⟩ :=
    sphereMatrix_partiallyHomogeneous_trapping hN hn hx₀ hκ hU₀ hsol
  obtain ⟨Tstar, hT0, hT⟩ :=
    sphereMatrix_partiallyHomogeneous_trap_half hN hn hx₀ hκ hU₀ hsol
  obtain ⟨hμ_pos, hM_pos, hshift_bound⟩ :=
    partiallyHomogeneous_gram_shift_bound hN hκ_pos hsol hCX_pos hcX_pos hT0 hx_exp hT
  let δ : ℝ := Real.sqrt (6 / 25)
  let μ : ℝ := min (κ * (1 - 2 * δ)) (c_X / 2)
  let M : ℝ := max (4 * (n : ℝ)) ((16 * κ * (n : ℝ) * C_X) / (κ * (1 - 2 * δ))) + 1
  choose G_inf hG_so hG_lim using fun i j ↦
    so_cauchy_lim_of_shift_exp (fun t ↦ U t i * (U t j)ᵀ)
      (fun t ↦ mul_mem (hsol.mem_specialOrthogonalGroup t i)
        (specialOrthogonalGroup_transpose_mem (hsol.mem_specialOrthogonalGroup t j)))
      hμ_pos (fun t ht τ hτ ↦ hshift_bound τ hτ t ht i j)
  have htend_part : TendsToPartiallyLockedState hN x U := by
    rw [tendsToPartiallyLockedState_iff]
    refine ⟨?_, fun i j ↦ ⟨G_inf i j, hG_so i j, hG_lim i j⟩⟩
    simpa only [smSphereDiam_def] using hdiam_tend
  let c_U : ℝ := μ / 2
  have hc_U : 0 < c_U := half_pos hμ_pos
  let C_U : ℝ :=
    max (Real.sqrt M * Real.exp (c_U * Tstar))
      (2 * Real.sqrt (n : ℝ) * Real.exp (c_U * Tstar)) + 1
  have hCU_pos : 0 < C_U := by
    have hnn : 0 ≤ Real.sqrt M * Real.exp (c_U * Tstar) := by positivity
    dsimp [C_U]; linarith [le_max_left (Real.sqrt M * Real.exp (c_U * Tstar))
      (2 * Real.sqrt (n : ℝ) * Real.exp (c_U * Tstar))]
  have hG_exp : ∀ t ≥ 0, ∀ i j, ‖U t i * (U t j)ᵀ - G_inf i j‖ ≤ C_U * Real.exp (-c_U * t) := by
    intro t ht i j
    rcases le_total Tstar t with hge | hle
    · have htail : ‖U t i * (U t j)ᵀ - G_inf i j‖ ≤
          Real.sqrt M * Real.exp (-c_U * (t - Tstar)) := by
        have hlim_norm : Tendsto (fun τ : ℝ ↦ ‖U t i * (U t j)ᵀ - U (t + τ) i * (U (t + τ) j)ᵀ‖)
            atTop (𝓝 ‖U t i * (U t j)ᵀ - G_inf i j‖) := by
          have hadd : Tendsto (fun τ : ℝ ↦ t + τ) atTop atTop :=
            tendsto_const_nhds.add_atTop tendsto_id
          exact (tendsto_const_nhds.sub ((hG_lim i j).comp hadd)).norm
        refine le_of_tendsto hlim_norm (eventually_atTop.2 ⟨0, fun τ hτ ↦ ?_⟩)
        have hsq := hshift_bound τ hτ t hge i j
        have hle' : ‖U t i * (U t j)ᵀ - U (t + τ) i * (U (t + τ) j)ᵀ‖ ^ 2 ≤
            (Real.sqrt M * Real.exp (-c_U * (t - Tstar))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hM_pos.le, ← Real.exp_nat_mul,
            show (2 : ℕ) * (-c_U * (t - Tstar)) = -μ * (t - Tstar) by
              dsimp [c_U]; ring]
          exact hsq
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hle'
      have hfactor : Real.sqrt M * Real.exp (-c_U * (t - Tstar)) =
          (Real.sqrt M * Real.exp (c_U * Tstar)) * Real.exp (-c_U * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hfactor] at htail
      have hle_CU : Real.sqrt M * Real.exp (c_U * Tstar) ≤ C_U := by
        dsimp [C_U]
        linarith [le_max_left (Real.sqrt M * Real.exp (c_U * Tstar))
          (2 * Real.sqrt (n : ℝ) * Real.exp (c_U * Tstar))]
      exact htail.trans (mul_le_mul_of_nonneg_right hle_CU (Real.exp_pos _).le)
    · have h1 := norm_orthogonalGroup_eq_sqrt
        (orthogonalGroup_mul_transpose_mem (hsol.mem_orthogonalGroup t i)
          (hsol.mem_orthogonalGroup t j))
      have h2 := norm_orthogonalGroup_eq_sqrt (hG_so i j).1
      have hnorm : ‖U t i * (U t j)ᵀ - G_inf i j‖ ≤ 2 * Real.sqrt (n : ℝ) :=
        (norm_sub_le _ _).trans (by rw [h1, h2]; ring_nf; rfl)
      have hexp1 : 1 ≤ Real.exp (c_U * Tstar) * Real.exp (-c_U * t) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        have hpos_mul : 0 ≤ c_U * (Tstar - t) := mul_nonneg hc_U.le (sub_nonneg.2 hle)
        linarith only [hpos_mul]
      have hbd : 2 * Real.sqrt (n : ℝ) ≤
          (2 * Real.sqrt (n : ℝ) * Real.exp (c_U * Tstar)) * Real.exp (-c_U * t) := by
        calc 2 * Real.sqrt (n : ℝ) = (2 * Real.sqrt (n : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (2 * Real.sqrt (n : ℝ)) * (Real.exp (c_U * Tstar) * Real.exp (-c_U * t)) :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ = (2 * Real.sqrt (n : ℝ) * Real.exp (c_U * Tstar)) * Real.exp (-c_U * t) := by ring
      have hle_CU : 2 * Real.sqrt (n : ℝ) * Real.exp (c_U * Tstar) ≤ C_U := by
        dsimp [C_U]
        linarith [le_max_right (Real.sqrt M * Real.exp (c_U * Tstar))
          (2 * Real.sqrt (n : ℝ) * Real.exp (c_U * Tstar))]
      exact hnorm.trans (hbd.trans (mul_le_mul_of_nonneg_right hle_CU (Real.exp_pos _).le))
  exact ⟨htend_part, G_inf, C_U, hCU_pos, c_U, hc_U, hG_so, hG_lim, hG_exp⟩

end PartiallyLocked

/-! ### 4. Non-Degenerate Intended-Domain Witness -/

section Witness

private def phSkewJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0

private lemma phSkewJ2_apply (i j : Fin 2) :
    phSkewJ2 i j = match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0 := rfl

private lemma phSkewJ2_transpose : phSkewJ2ᵀ = -phSkewJ2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phSkewJ2_apply]

private lemma phSkewJ2_norm : ‖phSkewJ2‖ = Real.sqrt 2 := by
  have hsq : ‖phSkewJ2‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [phSkewJ2_apply]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).1
    (hsq.trans (Real.sq_sqrt zero_le_two).symm)

private def phVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k : Fin 2 ↦ match k with | 0 => a | 1 => b)

private lemma phVec2_apply (a b : ℝ) (k : Fin 2) :
    phVec2 a b k = match k with | 0 => a | 1 => b := rfl

/-- **Non-degenerate partially homogeneous witness** (`N = 2, d = 2, n = 2, κ = 1`):
with `Ω₀ = J ≠ 0`, `A = ![0, (1/100) • J]` (`A 0 ≠ A 1`), `x₀ = ![(1, 0), (4/5, 3/5)]`
(`x₀ 0 ≠ x₀ 1`), and `U₀ = ![I₂, R_{3/5,4/5}]` (`U₀ 0 ≠ U₀ 1`), all literal hypotheses and
conclusions of `Papers.arxiv_2112_14272.sphereMatrix_partiallyHomogeneous_sphere_aggregation`
and `Papers.arxiv_2112_14272.sphereMatrix_partiallyHomogeneous_partiallyLocked` hold. -/
theorem sphereMatrix_partiallyHomogeneous_witness :
    ∃ (Ω₀ : Matrix (Fin 2) (Fin 2) ℝ) (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)) (U : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      Ω₀ ≠ 0 ∧ A 0 ≠ A 1 ∧ x₀ 0 ≠ x₀ 1 ∧ U₀ 0 ≠ U₀ 1 ∧
      0 < smSphereAlign (by decide : 0 < 2) x₀ ∧
      4 * smMatDiam (by decide : 0 < 2) A / smSphereAlign (by decide : 0 < 2) x₀ < (1 : ℝ) ∧
      smMatDiam (by decide : 0 < 2) U₀ ^ 2 <
        1 + Real.sqrt (1 - 4 * smMatDiam (by decide : 0 < 2) A /
          ((1 : ℝ) * smSphereAlign (by decide : 0 < 2) x₀)) ∧
      IsSphereMatrixSol (1 : ℝ) (fun _ ↦ Ω₀) A x₀ U₀ x U ∧
      TendsToPartiallyLockedState (by decide : 0 < 2) x U ∧
      ∃ G_inf : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, ∃ C_U > 0, ∃ c_U > 0,
        (∀ i j, G_inf i j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
        (∀ i j, Tendsto (fun t ↦ U t i * (U t j)ᵀ) atTop (𝓝 (G_inf i j))) ∧
        (∀ t ≥ 0, ∀ i j, ‖U t i * (U t j)ᵀ - G_inf i j‖ ≤ C_U * Real.exp (-c_U * t)) := by
  let Ω₀ : Matrix (Fin 2) (Fin 2) ℝ := phSkewJ2
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![0, (1 / 100 : ℝ) • phSkewJ2]
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![phVec2 1 0, phVec2 (4 / 5) (3 / 5)]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 4 / 5 | 0, 1 => -(3 / 5) | 1, 0 => 3 / 5 | 1, 1 => 4 / 5
  let U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, R]
  have hΩ₀_skew : Ω₀ᵀ = -Ω₀ := phSkewJ2_transpose
  have hA_skew : ∀ j, (A j)ᵀ = -A j := fun j ↦ by fin_cases j <;> simp [A, phSkewJ2_transpose]
  have hx₀_norm : ∀ j, ‖x₀ j‖ = 1 := fun j ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases j <;> norm_num [x₀, phVec2_apply])
  have hR_so2 : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; norm_num [R]
  have hU₀_so2 : ∀ j, U₀ j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun j ↦ by
    fin_cases j <;> simp [U₀, one_mem, hR_so2]
  have hΩ₀_ne : Ω₀ ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [Ω₀, phSkewJ2_apply] at h01
  have hA_ne : A 0 ≠ A 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [A, phSkewJ2_apply] at h01
  have hx₀_ne : x₀ 0 ≠ x₀ 1 := fun h ↦ by
    have h0 := congrArg (fun v ↦ v 0) h; norm_num [x₀, phVec2_apply] at h0
  have hU₀_ne : U₀ 0 ≠ U₀ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; norm_num [U₀, R] at h01
  have hx₀_align : smSphereAlign (by decide : 0 < 2) x₀ = 4 / 5 := by
    rw [smSphereAlign_def]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun p _ ↦ ?_)
    · have hle := Finset.inf'_le (fun p : Fin 2 × Fin 2 ↦ ⟪x₀ p.1, x₀ p.2⟫_ℝ)
        (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
      have heq : ⟪x₀ 0, x₀ 1⟫_ℝ = 4 / 5 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
        norm_num [x₀, phVec2_apply]
      linarith
    · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> norm_num [x₀, phVec2_apply]
  have hx₀_pos : 0 < smSphereAlign (by decide : 0 < 2) x₀ := by rw [hx₀_align]; norm_num
  have hR_dist_sq : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - R‖ ^ 2 = 4 / 5 := by
    rw [norm_sub_sq_mat_SO (one_mem (Matrix.orthogonalGroup (Fin 2) ℝ)) hR_so2.1, Matrix.one_mul,
      Matrix.trace_transpose]
    have htr : R.trace = 8 / 5 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, R, Matrix.of_apply]; norm_num
    rw [htr]; norm_num
  have hU₀_diam_sq : smMatDiam (by decide : 0 < 2) U₀ ^ 2 = 4 / 5 := by
    have hdiam : smMatDiam (by decide : 0 < 2) U₀ = ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - R‖ := by
      rw [smMatDiam_def]
      refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_)
        (Finset.le_sup' (f := fun q : Fin 2 × Fin 2 ↦ ‖U₀ q.1 - U₀ q.2‖)
          (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp only [U₀, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          sub_self, norm_zero, norm_nonneg, norm_sub_rev R 1, le_rfl]
    rw [hdiam, hR_dist_sq]
  have hA_diam : smMatDiam (by decide : 0 < 2) A = (1 / 100 : ℝ) * Real.sqrt 2 := by
    have hdiam : smMatDiam (by decide : 0 < 2) A = ‖A 0 - A 1‖ := by
      rw [smMatDiam_def]
      refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_)
        (Finset.le_sup' (f := fun q : Fin 2 × Fin 2 ↦ ‖A q.1 - A q.2‖)
          (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [sub_self, norm_zero, norm_sub_rev]
    rw [hdiam, show A 0 - A 1 = -(1 / 100 : ℝ) • phSkewJ2 by simp [A],
      norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num), phSkewJ2_norm]
  have hκ_cond :
      4 * smMatDiam (by decide : 0 < 2) A / smSphereAlign (by decide : 0 < 2) x₀ < (1 : ℝ) := by
    rw [hA_diam, hx₀_align]
    have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hU₀_cond : smMatDiam (by decide : 0 < 2) U₀ ^ 2 <
      1 + Real.sqrt (1 - 4 * smMatDiam (by decide : 0 < 2) A /
        ((1 : ℝ) * smSphereAlign (by decide : 0 < 2) x₀)) := by
    rw [hU₀_diam_sq]
    have hsqrt_pos : 0 < Real.sqrt (1 - 4 * smMatDiam (by decide : 0 < 2) A /
        ((1 : ℝ) * smSphereAlign (by decide : 0 < 2) x₀)) :=
      Real.sqrt_pos.2 (by rw [one_mul]; linarith)
    linarith
  obtain ⟨⟨x, U⟩, hsol, -⟩ := existsUnique_sphereMatrixSol (by decide : 0 < 2) (1 : ℝ)
    (fun _ ↦ Ω₀) A (fun _ ↦ hΩ₀_skew) hA_skew hx₀_norm hU₀_so2
  obtain ⟨hpart, hG⟩ := sphereMatrix_partiallyHomogeneous_partiallyLocked (by decide : 0 < 2)
    (by decide : 0 < 2) hx₀_pos hκ_cond hU₀_cond hsol
  exact ⟨Ω₀, A, x₀, U₀, x, U, hΩ₀_ne, hA_ne, hx₀_ne, hU₀_ne, hx₀_pos, hκ_cond, hU₀_cond, hsol,
    hpart, hG⟩
end Witness
end Papers.arxiv_2112_14272
end
end
