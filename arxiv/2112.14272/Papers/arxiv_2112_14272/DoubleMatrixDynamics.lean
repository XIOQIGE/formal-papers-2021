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

public import Papers.arxiv_2112_14272.DoubleMatrixAggregation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Double Matrix Dynamics: State-Locking and Orbital Stability

Formalization of the heterogeneous `SO(d₁) × SO(d₂)` state-locking and orbital-stability theorem
(repaired Proposition 2.4) from Section 2.2 of Seung-Yeal Ha, Dohyun Kim, and Hansol Park,
*An algebraic approach for the weak coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`,
`main.tex` lines 337–349). Proposition 2.5 is
formalized separately in `DoubleMatrixEquivalence.lean`.

## Main declarations

- **Repaired Proposition 2.4**:
  - `Papers.arxiv_2112_14272.realDoubleMatrix_stateLocking_and_orbitalStability`:
    co-rotating state-locking in the frame `P(t) = U₀(t)` and `SO(d₁) × SO(d₂)` orbital stability.
  - `Papers.arxiv_2112_14272.realDoubleMatrix_stateLocking_and_orbitalStability_witness`:
    non-degenerate heterogeneous witness (`N = 2, d₁ = d₂ = 2, κ = 100`).

## Source correspondence & discrepancy notes

- `main.tex` lines 337–349 (`arXiv:2112.14272v1`):
  Proposition 2.4.
- On `SO(d₁) × SO(d₂)` with non-vanishing net skew-symmetric drift, constant-frame state-locking
  with fixed `P` (`main.tex` line 344) fails (`prop24_stateLocking_so_drift_counterexample`),
  and holds instead in the co-rotating frame `P(t) = U₀(t)`
  (`realDoubleMatrix_stateLocking_and_orbitalStability`).
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 6. Repaired State-Locking and Orbital Stability on `SO(d₁) × SO(d₂)` -/

section RealProp24

private lemma hasDerivAt_real_norm_sq_mat {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ⟪f t, f'⟫_ℝ) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ a : m, ∑ b : n, f s a b * f s a b)
      (∑ a : m, ∑ b : n, (f' a b * f t a b + f t a b * f' a b)) t :=
    HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
      (hasDerivAt_mat_entry hf a b).mul (hasDerivAt_mat_entry hf a b)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  · simp only [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma trace_mul_eq_zero_of_symm_skew {d : ℕ}
    {S K : Matrix (Fin d) (Fin d) ℝ} (hS : Sᵀ = S) (hK : Kᵀ = -K) :
    (S * K).trace = 0 := by
  have h1 : (S * K).trace = -(S * K).trace := by
    calc (S * K).trace = ((S * K)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Kᵀ * Sᵀ).trace := by rw [Matrix.transpose_mul]
      _ = (-K * S).trace := by rw [hK, hS]
      _ = -(K * S).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -(S * K).trace := by rw [Matrix.trace_mul_comm]
  linarith

private lemma real_inner_skew_mul_sub_mul_skew {d : ℕ}
    {A B D : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    ⟪D, A * D - D * B⟫_ℝ = 0 := by
  rw [inner_sub_right, real_inner_orthogonal_eq_trace_mul_transpose,
    real_inner_orthogonal_eq_trace_mul_transpose]
  have h1 : (D * (A * D)ᵀ).trace = 0 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc]
    have hS : (D * Dᵀ)ᵀ = D * Dᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hAt : (Aᵀ)ᵀ = -Aᵀ := by
      rw [Matrix.transpose_transpose]
      calc A = Aᵀᵀ := (Matrix.transpose_transpose A).symm
        _ = (-A)ᵀ := by rw [hA]
        _ = -Aᵀ := Matrix.transpose_neg A
    exact trace_mul_eq_zero_of_symm_skew hS hAt
  have h2 : (D * (D * B)ᵀ).trace = 0 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hS : (Dᵀ * D)ᵀ = Dᵀ * D := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hBt : (Bᵀ)ᵀ = -Bᵀ := by
      rw [Matrix.transpose_transpose]
      calc B = Bᵀᵀ := (Matrix.transpose_transpose B).symm
        _ = (-B)ᵀ := by rw [hB]
        _ = -Bᵀ := Matrix.transpose_neg B
    exact trace_mul_eq_zero_of_symm_skew hS hBt
  rw [h1, h2, sub_self]

private lemma abs_trace_le_sqrt_dim_mul_norm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    |M.trace| ≤ Real.sqrt (d : ℝ) * ‖M‖ := by
  have htr : M.trace = ⟪(1 : Matrix (Fin d) (Fin d) ℝ), M⟫_ℝ := by
    rw [real_inner_orthogonal_eq_trace_mul_transpose, Matrix.one_mul, Matrix.trace_transpose]
  have h1norm : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = Real.sqrt (d : ℝ) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1; simp [Matrix.one_apply, apply_ite]
  rw [htr]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [h1norm])

private lemma realDoubleMatrix_pair_deriv {N d₁ d₂ : ℕ} {κ : ℝ}
    {A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
    {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hsol : IsRealDoubleMatrixSol κ A B U₀ V₀ U V) :
    let f : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
      | .inl p, t => ‖U t p.1 - U t p.2‖ ^ 2
      | .inr p, t => ‖V t p.1 - V t p.2‖ ^ 2
    let f' : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
      | .inl p, t => -2 * ((U t p.1 * (U t p.2)ᵀ) * (A p.1 - A p.2)).trace -
          (2 * κ / (N : ℝ)) * ∑ k : Fin N,
            (⟪V t p.1, V t k⟫_ℝ * (U t k * (U t p.2)ᵀ -
                U t p.1 * (U t k)ᵀ * (U t p.1 * (U t p.2)ᵀ)).trace +
             ⟪V t p.2, V t k⟫_ℝ * (U t p.1 * (U t k)ᵀ -
                U t p.1 * (U t p.2)ᵀ * (U t k * (U t p.2)ᵀ)).trace)
      | .inr p, t => -2 * ((V t p.1 * (V t p.2)ᵀ) * (B p.1 - B p.2)).trace -
          (2 * κ / (N : ℝ)) * ∑ k : Fin N,
            (⟪U t p.1, U t k⟫_ℝ * (V t k * (V t p.2)ᵀ -
                V t p.1 * (V t k)ᵀ * (V t p.1 * (V t p.2)ᵀ)).trace +
             ⟪U t p.2, U t k⟫_ℝ * (V t p.1 * (V t k)ᵀ -
                V t p.1 * (V t p.2)ᵀ * (V t k * (V t p.2)ᵀ)).trace)
    (∀ c, ContinuousOn (f c) (Ici 0)) ∧ (∀ c, ∀ t > 0, HasDerivAt (f c) (f' c t) t) := by
  refine ⟨fun c ↦ ?_, fun c t _ ↦ ?_⟩
  · rcases c with ⟨p, q⟩ | ⟨p, q⟩ <;> exact Continuous.continuousOn <| Continuous.pow
      (continuous_iff_continuousAt.2 fun s ↦ by
        first
        | exact (hsol.2.2.2.2.2.2.1 s p).continuousAt.sub
            (hsol.2.2.2.2.2.2.1 s q).continuousAt
        | exact (hsol.2.2.2.2.2.2.2 s p).continuousAt.sub
            (hsol.2.2.2.2.2.2.2 s q).continuousAt).norm 2
  · rcases c with ⟨p, q⟩ | ⟨p, q⟩
    · exact realDiamSq_hasDerivAt hsol p q t
    · exact realDiamSq_hasDerivAt hsol.symm p q t

private lemma realDoubleMatrix_lt_one_invariant {N d₁ d₂ : ℕ} (hN : 0 < N)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) {κ : ℝ} (hκ : 0 < κ)
    {A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
    {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hU₀ : matRealDiam hN U₀ < 1) (hV₀ : matRealDiam hN V₀ < 1)
    (hA_diam : 200 * matRealFreqDiam hN A < κ * (2 * (d₂ : ℝ) - 1))
    (hB_diam : 200 * matRealFreqDiam hN B < κ * (2 * (d₁ : ℝ) - 1))
    (hsol : IsRealDoubleMatrixSol κ A B U₀ V₀ U V) :
    ∀ t ≥ 0, (∀ p q, ‖U t p - U t q‖ ^ 2 < 1) ∧ (∀ p q, ‖V t p - V t q‖ ^ 2 < 1) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [matRealFreqDiam_def] at hA_diam hB_diam
  obtain ⟨hcont, hderiv⟩ := realDoubleMatrix_pair_deriv hsol
  dsimp only at hcont hderiv
  have hinv := forall_lt_of_hasDerivAt_at_max_Ici hcont hderiv (fun c ↦ by
    rcases c with ⟨p, q⟩ | ⟨p, q⟩
    · simp only [hsol.2.2.2.2.1 p, hsol.2.2.2.2.1 q]
      calc ‖U₀ p - U₀ q‖ ^ 2 ≤ matRealDiam hN U₀ ^ 2 := by
            gcongr; exact norm_sub_le_matRealDiam hN U₀ p q
        _ < 1 ^ 2 := sq_lt_sq' (by linarith [matRealDiam_nonneg hN U₀]) hU₀
        _ = 1 := one_pow 2
    · simp only [hsol.2.2.2.2.2.1 p, hsol.2.2.2.2.2.1 q]
      calc ‖V₀ p - V₀ q‖ ^ 2 ≤ matRealDiam hN V₀ ^ 2 := by
            gcongr; exact norm_sub_le_matRealDiam hN V₀ p q
        _ < 1 ^ 2 := sq_lt_sq' (by linarith [matRealDiam_nonneg hN V₀]) hV₀
        _ = 1 := one_pow 2) (fun t _ c hle heq ↦ by
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · dsimp only at hle heq ⊢
      have hnorm1 : ‖U t i - U t j‖ = 1 :=
        (sq_eq_one_iff.1 heq).resolve_right (by linarith [norm_nonneg (U t i - U t j)])
      have hd2 : (2 : ℝ) ≤ d₂ := by exact_mod_cast hd₂
      have hd_est := realDiamSq_deriv_le_at_max hN hκ.le hsol (BV := 1)
        (fun p q ↦ hle (.inr (p, q))) (by linarith)
        (fun p q ↦ (hle (.inl (p, q))).trans_eq heq.symm) (by linarith)
      dsimp only at hd_est
      rw [heq, hnorm1] at hd_est
      have := norm_sub_le_matRealDiam hN A i j; have := matRealDiam_nonneg hN A; nlinarith
    · dsimp only at hle heq ⊢
      have hnorm1 : ‖V t i - V t j‖ = 1 :=
        (sq_eq_one_iff.1 heq).resolve_right (by linarith [norm_nonneg (V t i - V t j)])
      have hd1 : (2 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
      have hd_est := realDiamSq_deriv_le_at_max hN hκ.le hsol.symm (BV := 1)
        (fun p q ↦ hle (.inl (p, q))) (by linarith)
        (fun p q ↦ (hle (.inr (p, q))).trans_eq heq.symm) (by linarith)
      dsimp only at hd_est
      rw [heq, hnorm1] at hd_est
      have := norm_sub_le_matRealDiam hN B i j; have := matRealDiam_nonneg hN B; nlinarith)
  exact fun t ht ↦ ⟨fun p q ↦ hinv t ht (.inl (p, q)), fun p q ↦ hinv t ht (.inr (p, q))⟩

private lemma realDoubleMatrix_enter_small_ball {N d₁ d₂ : ℕ} (hN : 0 < N)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) {κ : ℝ} (hκ : 0 < κ)
    {A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
    {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hU₀ : matRealDiam hN U₀ < 1) (hV₀ : matRealDiam hN V₀ < 1)
    (hA_diam : 200 * matRealFreqDiam hN A < κ * (2 * (d₂ : ℝ) - 1))
    (hB_diam : 200 * matRealFreqDiam hN B < κ * (2 * (d₁ : ℝ) - 1))
    (hsol : IsRealDoubleMatrixSol κ A B U₀ V₀ U V) :
    ∃ T ≥ 0, ∀ t ≥ T,
      (∀ p q, ‖U t p - U t q‖ ^ 2 < 1 / 100) ∧
      (∀ p q, ‖V t p - V t q‖ ^ 2 < 1 / 100) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hinv := realDoubleMatrix_lt_one_invariant hN hd₁ hd₂ hκ hU₀ hV₀ hA_diam hB_diam hsol
  rw [matRealFreqDiam_def] at hA_diam hB_diam
  obtain ⟨hcont, hderiv⟩ := realDoubleMatrix_pair_deriv hsol
  dsimp only at hcont hderiv
  let δ : ℝ := min ((κ * (2 * (d₂ : ℝ) - 1)) / 100 - 2 * matRealDiam hN A)
    ((κ * (2 * (d₁ : ℝ) - 1)) / 100 - 2 * matRealDiam hN B)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨T, hT0, hT⟩ := exists_forall_lt_of_hasDerivAt_at_max_neg (C := 1 / 100) hδ hcont hderiv
    (fun t ht c ↦ by
      rcases c with ⟨p, q⟩ | ⟨p, q⟩
      · exact (hinv t ht).1 p q
      · exact (hinv t ht).2 p q)
    (fun t ht c hge hmax ↦ by
      rcases c with ⟨i, j⟩ | ⟨i, j⟩
      · dsimp only at hge hmax ⊢
        have hlt1 : ‖U t i - U t j‖ ^ 2 < 1 := (hinv t ht.le).1 i j
        have hnorm_le : ‖U t i - U t j‖ ≤ 1 :=
          (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)
        have hd2 : (2 : ℝ) ≤ d₂ := by exact_mod_cast hd₂
        have hd_est := realDiamSq_deriv_le_at_max hN hκ.le hsol (BV := 1)
          (fun p q ↦ ((hinv t ht.le).2 p q).le) (by linarith)
          (fun p q ↦ by
            rw [hmax]
            exact Finset.le_sup' (fun j : (Fin N × Fin N) ⊕ (Fin N × Fin N) ↦
              match j, t with
              | .inl p, s => ‖U s p.1 - U s p.2‖ ^ 2
              | .inr p, s => ‖V s p.1 - V s p.2‖ ^ 2) (Finset.mem_univ (.inl (p, q))))
          (by linarith)
        dsimp only at hd_est
        have := norm_sub_le_matRealDiam hN A i j; have := matRealDiam_nonneg hN A
        have hk_pos : 0 < κ * (2 * (d₂ : ℝ) - 1) := mul_pos hκ (by linarith)
        have h1 : 2 * ‖U t i - U t j‖ * ‖A i - A j‖ ≤ 2 * matRealDiam hN A := by
          nlinarith [norm_nonneg (U t i - U t j), norm_nonneg (A i - A j)]
        have h2 : (1 / 100 : ℝ) ≤ (2 - ‖U t i - U t j‖ ^ 2) * ‖U t i - U t j‖ ^ 2 := by
          nlinarith [hge, hlt1]
        have h3 : (κ * (2 * (d₂ : ℝ) - 1)) / 100 ≤
            2 * κ * ((d₂ : ℝ) - 1 / 2) * (2 - ‖U t i - U t j‖ ^ 2) * ‖U t i - U t j‖ ^ 2 := by
          nlinarith [hk_pos, h2]
        have hδ_le : δ ≤ (κ * (2 * (d₂ : ℝ) - 1)) / 100 - 2 * matRealDiam hN A :=
          min_le_left _ _
        linarith
      · dsimp only at hge hmax ⊢
        have hlt1 : ‖V t i - V t j‖ ^ 2 < 1 := (hinv t ht.le).2 i j
        have hnorm_le : ‖V t i - V t j‖ ≤ 1 :=
          (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)
        have hd1 : (2 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
        have hd_est := realDiamSq_deriv_le_at_max hN hκ.le hsol.symm (BV := 1)
          (fun p q ↦ ((hinv t ht.le).1 p q).le) (by linarith)
          (fun p q ↦ by
            rw [hmax]
            exact Finset.le_sup' (fun j : (Fin N × Fin N) ⊕ (Fin N × Fin N) ↦
              match j, t with
              | .inl p, s => ‖U s p.1 - U s p.2‖ ^ 2
              | .inr p, s => ‖V s p.1 - V s p.2‖ ^ 2) (Finset.mem_univ (.inr (p, q))))
          (by linarith)
        dsimp only at hd_est
        have := norm_sub_le_matRealDiam hN B i j; have := matRealDiam_nonneg hN B
        have hk_pos : 0 < κ * (2 * (d₁ : ℝ) - 1) := mul_pos hκ (by linarith)
        have h1 : 2 * ‖V t i - V t j‖ * ‖B i - B j‖ ≤ 2 * matRealDiam hN B := by
          nlinarith [norm_nonneg (V t i - V t j), norm_nonneg (B i - B j)]
        have h2 : (1 / 100 : ℝ) ≤ (2 - ‖V t i - V t j‖ ^ 2) * ‖V t i - V t j‖ ^ 2 := by
          nlinarith [hge, hlt1]
        have h3 : (κ * (2 * (d₁ : ℝ) - 1)) / 100 ≤
            2 * κ * ((d₁ : ℝ) - 1 / 2) * (2 - ‖V t i - V t j‖ ^ 2) * ‖V t i - V t j‖ ^ 2 := by
          nlinarith [hk_pos, h2]
        have hδ_le : δ ≤ (κ * (2 * (d₁ : ℝ) - 1)) / 100 - 2 * matRealDiam hN B :=
          min_le_right _ _
        linarith)
  exact ⟨T, hT0, fun t ht ↦ ⟨fun p q ↦ hT t ht (.inl (p, q)), fun p q ↦ hT t ht (.inr (p, q))⟩⟩

private lemma gram_diff_inner_coupling_le {da db : ℕ} (hd : 2 ≤ db)
    {G Gt Gik Gkj Gtik Gtkj : Matrix (Fin da) (Fin da) ℝ}
    {vi vk vj vti vtk vtj : Matrix (Fin db) (Fin db) ℝ}
    {DHik DHjk : Matrix (Fin db) (Fin db) ℝ}
    (hGtij : Gt * Gtᵀ = 1)
    (hvi : vi * viᵀ = 1) (hvk : vk * vkᵀ = 1) (hvj : vj * vjᵀ = 1)
    (hDHik : ⟪vi, vk⟫_ℝ - ⟪vti, vtk⟫_ℝ = DHik.trace)
    (hDHjk : ⟪vj, vk⟫_ℝ - ⟪vtj, vtk⟫_ℝ = DHjk.trace)
    (h1G : ‖1 - G‖ ≤ 1 / 10) (h1Gkj : ‖1 - Gkj‖ ≤ 1 / 10)
    (h1Gtik : ‖1 - Gtik‖ ≤ 1 / 10) (h1Gtij : ‖1 - Gt‖ ≤ 1 / 10) (h1Gtkj : ‖1 - Gtkj‖ ≤ 1 / 10)
    (hvik_sq : ‖vi - vk‖ ^ 2 ≤ 1 / 100) (hvjk_sq : ‖vj - vk‖ ^ 2 ≤ 1 / 100)
    (hDGik : ‖Gik - Gtik‖ ≤ ‖G - Gt‖) (hDGkj : ‖Gkj - Gtkj‖ ≤ ‖G - Gt‖)
    (hDHik_le : ‖DHik‖ ≤ ‖G - Gt‖) (hDHjk_le : ‖DHjk‖ ≤ ‖G - Gt‖) :
    ⟪G - Gt,
      (⟪vi, vk⟫_ℝ • (Gkj - Gik * G) - ⟪vti, vtk⟫_ℝ • (Gtkj - Gtik * Gt)) +
      (⟪vj, vk⟫_ℝ • (Gik - G * Gkj) - ⟪vtj, vtk⟫_ℝ • (Gtik - Gt * Gtkj))⟫_ℝ ≤
      -(db : ℝ) / 2 * ‖G - Gt‖ ^ 2 := by
  let D := G - Gt; let Dik := Gik - Gtik; let Dkj := Gkj - Gtkj
  let α₁ := ⟪vi, vk⟫_ℝ; let α₂ := ⟪vj, vk⟫_ℝ
  have hdb : (2 : ℝ) ≤ db := by exact_mod_cast hd
  have hα1_eq : α₁ = (db : ℝ) - ‖vi - vk‖ ^ 2 / 2 := real_inner_eq_dim_sub_half_norm_sq hvi hvk
  have hα2_eq : α₂ = (db : ℝ) - ‖vj - vk‖ ^ 2 / 2 := real_inner_eq_dim_sub_half_norm_sq hvj hvk
  have hα1_lo : (db : ℝ) - 1 / 200 ≤ α₁ := by linarith
  have hα2_lo : (db : ℝ) - 1 / 200 ≤ α₂ := by linarith
  have hα1_hi : α₁ ≤ (db : ℝ) := by have := sq_nonneg ‖vi - vk‖; linarith
  have hα2_hi : α₂ ≤ (db : ℝ) := by have := sq_nonneg ‖vj - vk‖; linarith
  have hα1_nn : 0 ≤ α₁ := by linarith
  have hα2_nn : 0 ≤ α₂ := by linarith
  let R := -(db - α₁) • (Dkj - Dik) - (db - α₂) • (Dik - Dkj) +
    α₁ • (Dik * (1 - G) + (1 - Gtik) * D) + α₂ • (D * (1 - Gkj) + (1 - Gt) * Dkj) +
    (DHik.trace) • (Gtkj - Gtik * Gt) + (DHjk.trace) • (Gtik - Gt * Gtkj)
  have hdecomp : (⟪vi, vk⟫_ℝ • (Gkj - Gik * G) - ⟪vti, vtk⟫_ℝ • (Gtkj - Gtik * Gt)) +
      (⟪vj, vk⟫_ℝ • (Gik - G * Gkj) - ⟪vtj, vtk⟫_ℝ • (Gtik - Gt * Gtkj)) =
      (-(α₁ + α₂)) • D + R := by
    have hs1 : ⟪vi, vk⟫_ℝ • (Gkj - Gik * G) - ⟪vti, vtk⟫_ℝ • (Gtkj - Gtik * Gt) =
        α₁ • ((Gkj - Gik * G) - (Gtkj - Gtik * Gt)) + (DHik.trace) • (Gtkj - Gtik * Gt) := by
      rw [← hDHik]; simp only [α₁, sub_smul, smul_sub]; abel
    have hs2 : ⟪vj, vk⟫_ℝ • (Gik - G * Gkj) - ⟪vtj, vtk⟫_ℝ • (Gtik - Gt * Gtkj) =
        α₂ • ((Gik - G * Gkj) - (Gtik - Gt * Gtkj)) + (DHjk.trace) • (Gtik - Gt * Gtkj) := by
      rw [← hDHjk]; simp only [α₂, sub_smul, smul_sub]; abel
    have hm1 : (Gkj - Gik * G) - (Gtkj - Gtik * Gt) =
        -D + (Dkj - Dik) + (Dik * (1 - G) + (1 - Gtik) * D) := by
      dsimp [D, Dik, Dkj]; noncomm_ring
    have hm2 : (Gik - G * Gkj) - (Gtik - Gt * Gtkj) =
        -D + (Dik - Dkj) + (D * (1 - Gkj) + (1 - Gt) * Dkj) := by
      dsimp [D, Dik, Dkj]; noncomm_ring
    rw [hs1, hs2, hm1, hm2]; dsimp [R]
    simp only [smul_add, smul_sub, smul_neg, neg_smul, sub_smul, add_smul]
    abel
  have hsqrt_le : Real.sqrt (db : ℝ) ≤ (db : ℝ) := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hGtkj_bound : ‖Gtkj - Gtik * Gt‖ ≤ 3 / 10 := by
    rw [show Gtkj - Gtik * Gt = ((1 - Gtik) * Gt - (1 - Gtkj)) + (1 - Gt) by noncomm_ring]
    calc ‖((1 - Gtik) * Gt - (1 - Gtkj)) + (1 - Gt)‖
        ≤ ‖(1 - Gtik) * Gt - (1 - Gtkj)‖ + ‖1 - Gt‖ := norm_add_le _ _
      _ ≤ (‖(1 - Gtik) * Gt‖ + ‖1 - Gtkj‖) + ‖1 - Gt‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = (‖1 - Gtik‖ + ‖1 - Gtkj‖) + ‖1 - Gt‖ := by
          rw [frobenius_norm_mul_orthogonal_right _ hGtij]
      _ ≤ 3 / 10 := by linarith only [h1Gtik, h1Gtkj, h1Gtij]
  have hGtik_bound : ‖Gtik - Gt * Gtkj‖ ≤ 3 / 10 := by
    rw [show Gtik - Gt * Gtkj = (Gt * (1 - Gtkj) - (1 - Gtik)) + (1 - Gt) by noncomm_ring]
    calc ‖(Gt * (1 - Gtkj) - (1 - Gtik)) + (1 - Gt)‖
        ≤ ‖Gt * (1 - Gtkj) - (1 - Gtik)‖ + ‖1 - Gt‖ := norm_add_le _ _
      _ ≤ (‖Gt * (1 - Gtkj)‖ + ‖1 - Gtik‖) + ‖1 - Gt‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = (‖1 - Gtkj‖ + ‖1 - Gtik‖) + ‖1 - Gt‖ := by rw [frobenius_norm_orthogonal_left_mul hGtij]
      _ ≤ 3 / 10 := by linarith only [h1Gtkj, h1Gtik, h1Gtij]
  have hD_nn : 0 ≤ ‖D‖ := norm_nonneg _
  have hb1 : ‖-(db - α₁) • (Dkj - Dik)‖ ≤ (1 / 100) * ‖D‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith only [hα1_hi])]
    have hd1 : ‖Dkj - Dik‖ ≤ 2 * ‖D‖ :=
      (norm_sub_le _ _).trans (by
        linarith only [show ‖Dkj‖ ≤ ‖D‖ from hDGkj, show ‖Dik‖ ≤ ‖D‖ from hDGik])
    nlinarith only [hα1_lo, hα1_hi, hD_nn, hd1]
  have hb2 : ‖(db - α₂) • (Dik - Dkj)‖ ≤ (1 / 100) * ‖D‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hα2_hi])]
    have hd2 : ‖Dik - Dkj‖ ≤ 2 * ‖D‖ :=
      (norm_sub_le _ _).trans (by
        linarith only [show ‖Dik‖ ≤ ‖D‖ from hDGik, show ‖Dkj‖ ≤ ‖D‖ from hDGkj])
    nlinarith only [hα2_lo, hα2_hi, hD_nn, hd2]
  have hb3 : ‖α₁ • (Dik * (1 - G) + (1 - Gtik) * D)‖ ≤ ((db : ℝ) / 5) * ‖D‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα1_nn]
    have h1 : ‖Dik‖ * ‖1 - G‖ + ‖1 - Gtik‖ * ‖D‖ ≤ ‖D‖ * (1 / 10) + (1 / 10) * ‖D‖ := by gcongr
    have hm : ‖Dik * (1 - G) + (1 - Gtik) * D‖ ≤ (1 / 5) * ‖D‖ :=
      (norm_add_le _ _).trans ((add_le_add (Matrix.frobenius_norm_mul _ _)
        (Matrix.frobenius_norm_mul _ _)).trans (by linarith only [h1]))
    nlinarith only [hα1_hi, hα1_nn, hD_nn, hm]
  have hb4 : ‖α₂ • (D * (1 - Gkj) + (1 - Gt) * Dkj)‖ ≤ ((db : ℝ) / 5) * ‖D‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα2_nn]
    have h1 : ‖D‖ * ‖1 - Gkj‖ + ‖1 - Gt‖ * ‖Dkj‖ ≤ ‖D‖ * (1 / 10) + (1 / 10) * ‖D‖ := by gcongr
    have hm : ‖D * (1 - Gkj) + (1 - Gt) * Dkj‖ ≤ (1 / 5) * ‖D‖ :=
      (norm_add_le _ _).trans ((add_le_add (Matrix.frobenius_norm_mul _ _)
        (Matrix.frobenius_norm_mul _ _)).trans (by linarith only [h1]))
    nlinarith only [hα2_hi, hα2_nn, hD_nn, hm]
  have hb5 : ‖(DHik.trace) • (Gtkj - Gtik * Gt)‖ ≤ (3 * (db : ℝ) / 10) * ‖D‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have htr : |DHik.trace| ≤ (db : ℝ) * ‖D‖ :=
      (abs_trace_le_sqrt_dim_mul_norm DHik).trans
        (mul_le_mul hsqrt_le hDHik_le (norm_nonneg _) (by positivity))
    have hmul : |DHik.trace| * ‖Gtkj - Gtik * Gt‖ ≤ ((db : ℝ) * ‖D‖) * (3 / 10) := by gcongr
    linarith only [hmul]
  have hb6 : ‖(DHjk.trace) • (Gtik - Gt * Gtkj)‖ ≤ (3 * (db : ℝ) / 10) * ‖D‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have htr : |DHjk.trace| ≤ (db : ℝ) * ‖D‖ :=
      (abs_trace_le_sqrt_dim_mul_norm DHjk).trans
        (mul_le_mul hsqrt_le hDHjk_le (norm_nonneg _) (by positivity))
    have hmul : |DHjk.trace| * ‖Gtik - Gt * Gtkj‖ ≤ ((db : ℝ) * ‖D‖) * (3 / 10) := by gcongr
    linarith only [hmul]
  have hR_norm : ‖R‖ ≤ ((db : ℝ) + 1 / 50) * ‖D‖ := by
    let T1 := -(db - α₁) • (Dkj - Dik) - (db - α₂) • (Dik - Dkj)
    let T2 := T1 + α₁ • (Dik * (1 - G) + (1 - Gtik) * D)
    let T3 := T2 + α₂ • (D * (1 - Gkj) + (1 - Gt) * Dkj)
    let T4 := T3 + DHik.trace • (Gtkj - Gtik * Gt)
    have h1 : ‖T1‖ ≤ ‖-(db - α₁) • (Dkj - Dik)‖ + ‖(db - α₂) • (Dik - Dkj)‖ := norm_sub_le _ _
    have h2 : ‖T2‖ ≤ ‖T1‖ + ‖α₁ • (Dik * (1 - G) + (1 - Gtik) * D)‖ := norm_add_le _ _
    have h3 : ‖T3‖ ≤ ‖T2‖ + ‖α₂ • (D * (1 - Gkj) + (1 - Gt) * Dkj)‖ := norm_add_le _ _
    have h4 : ‖T4‖ ≤ ‖T3‖ + ‖DHik.trace • (Gtkj - Gtik * Gt)‖ := norm_add_le _ _
    have h5 : ‖R‖ ≤ ‖T4‖ + ‖DHjk.trace • (Gtik - Gt * Gtkj)‖ := norm_add_le _ _
    linarith only [h1, h2, h3, h4, h5, hb1, hb2, hb3, hb4, hb5, hb6]
  have hD_self : ⟪D, (-(α₁ + α₂)) • D⟫_ℝ = -(α₁ + α₂) * ‖D‖ ^ 2 := by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
  change ⟪D, _⟫_ℝ ≤ _
  rw [hdecomp, inner_add_right, hD_self]
  have hinner_R : ⟪D, R⟫_ℝ ≤ ((db : ℝ) + 1 / 50) * ‖D‖ ^ 2 :=
    (real_inner_le_norm D R).trans (by nlinarith only [hR_norm, hD_nn])
  have hsq_nn : 0 ≤ ‖D‖ ^ 2 := sq_nonneg _
  nlinarith only [hdb, hα1_lo, hα2_lo, hinner_R, hsq_nn]

private lemma realDoubleMatrix_gram_diff_side_le {N da db : ℕ} (hN : 0 < N) (hd : 2 ≤ db)
    {κ a : ℝ} (hκ : 0 ≤ κ) (hmin : a ≤ κ * (db : ℝ))
    {FA : Fin N → Matrix (Fin da) (Fin da) ℝ} (hFA : ∀ j, (FA j)ᵀ = -FA j)
    {Xa Xta : Fin N → Matrix (Fin da) (Fin da) ℝ}
    {Ya Yta : Fin N → Matrix (Fin db) (Fin db) ℝ}
    (hoX : ∀ p, Xa p * (Xa p)ᵀ = 1) (hoXt : ∀ p, Xta p * (Xta p)ᵀ = 1)
    (hoY : ∀ p, Ya p * (Ya p)ᵀ = 1)
    (hX_sm : ∀ p q, ‖Xa p - Xa q‖ ^ 2 ≤ 1 / 100)
    (hXt_sm : ∀ p q, ‖Xta p - Xta q‖ ^ 2 ≤ 1 / 100)
    (hY_sm : ∀ p q, ‖Ya p - Ya q‖ ^ 2 ≤ 1 / 100)
    {i j : Fin N}
    (hDG : ∀ p q, ‖Xa p * (Xa q)ᵀ - Xta p * (Xta q)ᵀ‖ ≤ ‖Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ‖)
    (hDH : ∀ p q, ‖Ya p * (Ya q)ᵀ - Yta p * (Yta q)ᵀ‖ ≤ ‖Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ‖) :
    2 * ⟪Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ,
      (FA i * (Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ) -
        (Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ) * FA j) +
      (κ / (N : ℝ)) • ∑ k : Fin N,
        ((⟪Ya i, Ya k⟫_ℝ • (Xa k * (Xa j)ᵀ - (Xa i * (Xa k)ᵀ) * (Xa i * (Xa j)ᵀ)) -
          ⟪Yta i, Yta k⟫_ℝ • (Xta k * (Xta j)ᵀ - (Xta i * (Xta k)ᵀ) * (Xta i * (Xta j)ᵀ))) +
         (⟪Ya j, Ya k⟫_ℝ • (Xa i * (Xa k)ᵀ - (Xa i * (Xa j)ᵀ) * (Xa k * (Xa j)ᵀ)) -
          ⟪Yta j, Yta k⟫_ℝ • (Xta i * (Xta k)ᵀ - (Xta i * (Xta j)ᵀ) * (Xta k * (Xta j)ᵀ))))⟫_ℝ ≤
      -a * ‖Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1X : ∀ p q, ‖(1 : Matrix (Fin da) (Fin da) ℝ) - Xa p * (Xa q)ᵀ‖ ≤ 1 / 10 := fun p q ↦ by
    rw [← frobenius_norm_sub_eq_one_sub_mul_transpose (Xa p) (hoX q)]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
      (by have := hX_sm p q; norm_num at this ⊢; linarith)
  have h1Xt : ∀ p q,
      ‖(1 : Matrix (Fin da) (Fin da) ℝ) - Xta p * (Xta q)ᵀ‖ ≤ 1 / 10 := fun p q ↦ by
    rw [← frobenius_norm_sub_eq_one_sub_mul_transpose (Xta p) (hoXt q)]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
      (by have := hXt_sm p q; norm_num at this ⊢; linarith)
  have hsum_le : ∑ k : Fin N, ⟪Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ,
      (⟪Ya i, Ya k⟫_ℝ • (Xa k * (Xa j)ᵀ - (Xa i * (Xa k)ᵀ) * (Xa i * (Xa j)ᵀ)) -
        ⟪Yta i, Yta k⟫_ℝ • (Xta k * (Xta j)ᵀ - (Xta i * (Xta k)ᵀ) * (Xta i * (Xta j)ᵀ))) +
      (⟪Ya j, Ya k⟫_ℝ • (Xa i * (Xa k)ᵀ - (Xa i * (Xa j)ᵀ) * (Xa k * (Xa j)ᵀ)) -
        ⟪Yta j, Yta k⟫_ℝ • (Xta i * (Xta k)ᵀ - (Xta i * (Xta j)ᵀ) * (Xta k * (Xta j)ᵀ)))⟫_ℝ ≤
      (N : ℝ) * (-(db : ℝ) / 2 * ‖Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ‖ ^ 2) := by
    calc ∑ k : Fin N, _
        ≤ ∑ _k : Fin N, (-(db : ℝ) / 2 * ‖Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ gram_diff_inner_coupling_le hd
            (orth_mul_transpose (hoXt i) (hoXt j)) (hoY i) (hoY k) (hoY j)
            (by simp only [real_inner_orthogonal_eq_trace_mul_transpose, Matrix.trace_sub])
            (by simp only [real_inner_orthogonal_eq_trace_mul_transpose, Matrix.trace_sub])
            (h1X i j) (h1X k j) (h1Xt i k) (h1Xt i j) (h1Xt k j)
            (hY_sm i k) (hY_sm j k) (hDG i k) (hDG k j) (hDH i k) (hDH j k)
      _ = (N : ℝ) * (-(db : ℝ) / 2 * ‖Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [inner_add_right, real_inner_skew_mul_sub_mul_skew (hFA i) (hFA j), zero_add,
    real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm, inner_sum]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * (κ / (N : ℝ)))
  have hsq_nn : 0 ≤ ‖Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ‖ ^ 2 := sq_nonneg _
  have hsimp : 2 * (κ / (N : ℝ)) * ((N : ℝ) * (-(db : ℝ) / 2 *
      ‖Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ‖ ^ 2)) =
      -κ * (db : ℝ) * ‖Xa i * (Xa j)ᵀ - Xta i * (Xta j)ᵀ‖ ^ 2 := by field_simp [hN_pos.ne']
  nlinarith

private lemma realDoubleMatrix_gram_diff_exp_decay {N d₁ d₂ : ℕ} (hN : 0 < N)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) {κ : ℝ} (hκ : 0 < κ)
    {A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ Utilde₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
    {V₀ Vtilde₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U Utilde : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
    {V Vtilde : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hsol : IsRealDoubleMatrixSol κ A B U₀ V₀ U V)
    (hsolt : IsRealDoubleMatrixSol κ A B Utilde₀ Vtilde₀ Utilde Vtilde)
    {T : ℝ}
    (hU_small : ∀ t ≥ T, ∀ p q, ‖U t p - U t q‖ ^ 2 ≤ 1 / 100)
    (hV_small : ∀ t ≥ T, ∀ p q, ‖V t p - V t q‖ ^ 2 ≤ 1 / 100)
    (hUt_small : ∀ t ≥ T, ∀ p q, ‖Utilde t p - Utilde t q‖ ^ 2 ≤ 1 / 100)
    (hVt_small : ∀ t ≥ T, ∀ p q, ‖Vtilde t p - Vtilde t q‖ ^ 2 ≤ 1 / 100) :
    let C : ℝ := 2 * max (Real.sqrt (d₁ : ℝ)) (Real.sqrt (d₂ : ℝ)) + 1
    let lam : ℝ := κ * min (d₁ : ℝ) (d₂ : ℝ) / 2
    0 < C ∧ 0 < lam ∧ ∀ t ≥ T, ∀ i j,
      ‖U t i * (U t j)ᵀ - Utilde t i * (Utilde t j)ᵀ‖ ≤ C * Real.exp (-lam * (t - T)) ∧
      ‖V t i * (V t j)ᵀ - Vtilde t i * (Vtilde t j)ᵀ‖ ≤ C * Real.exp (-lam * (t - T)) := by
  intro C lam
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hd1 : (2 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
  have hd2 : (2 : ℝ) ≤ d₂ := by exact_mod_cast hd₂
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hlam_pos : 0 < lam := by
    have : 0 < min (d₁ : ℝ) (d₂ : ℝ) := lt_min (by linarith) (by linarith)
    dsimp [lam]; positivity
  let a : ℝ := κ * min (d₁ : ℝ) (d₂ : ℝ)
  have ha : 0 < a := by dsimp [a, lam] at *; linarith
  let f : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
    | .inl p, s =>
        ‖U (T + s) p.1 * (U (T + s) p.2)ᵀ - Utilde (T + s) p.1 * (Utilde (T + s) p.2)ᵀ‖ ^ 2
    | .inr p, s =>
        ‖V (T + s) p.1 * (V (T + s) p.2)ᵀ - Vtilde (T + s) p.1 * (Vtilde (T + s) p.2)ᵀ‖ ^ 2
  let f' : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
    | .inl p, s =>
        let t := T + s
        2 * ⟪U t p.1 * (U t p.2)ᵀ - Utilde t p.1 * (Utilde t p.2)ᵀ,
          (A p.1 * (U t p.1 * (U t p.2)ᵀ - Utilde t p.1 * (Utilde t p.2)ᵀ) -
            (U t p.1 * (U t p.2)ᵀ - Utilde t p.1 * (Utilde t p.2)ᵀ) * A p.2) +
          (κ / (N : ℝ)) • ∑ k : Fin N,
            ((⟪V t p.1, V t k⟫_ℝ •
                (U t k * (U t p.2)ᵀ - (U t p.1 * (U t k)ᵀ) * (U t p.1 * (U t p.2)ᵀ)) -
              ⟪Vtilde t p.1, Vtilde t k⟫_ℝ •
                (Utilde t k * (Utilde t p.2)ᵀ -
                  (Utilde t p.1 * (Utilde t k)ᵀ) * (Utilde t p.1 * (Utilde t p.2)ᵀ))) +
             (⟪V t p.2, V t k⟫_ℝ •
                (U t p.1 * (U t k)ᵀ - (U t p.1 * (U t p.2)ᵀ) * (U t k * (U t p.2)ᵀ)) -
              ⟪Vtilde t p.2, Vtilde t k⟫_ℝ •
                (Utilde t p.1 * (Utilde t k)ᵀ -
                  (Utilde t p.1 * (Utilde t p.2)ᵀ) * (Utilde t k * (Utilde t p.2)ᵀ))))⟫_ℝ
    | .inr p, s =>
        let t := T + s
        2 * ⟪V t p.1 * (V t p.2)ᵀ - Vtilde t p.1 * (Vtilde t p.2)ᵀ,
          (B p.1 * (V t p.1 * (V t p.2)ᵀ - Vtilde t p.1 * (Vtilde t p.2)ᵀ) -
            (V t p.1 * (V t p.2)ᵀ - Vtilde t p.1 * (Vtilde t p.2)ᵀ) * B p.2) +
          (κ / (N : ℝ)) • ∑ k : Fin N,
            ((⟪U t p.1, U t k⟫_ℝ •
                (V t k * (V t p.2)ᵀ - (V t p.1 * (V t k)ᵀ) * (V t p.1 * (V t p.2)ᵀ)) -
              ⟪Utilde t p.1, Utilde t k⟫_ℝ •
                (Vtilde t k * (Vtilde t p.2)ᵀ -
                  (Vtilde t p.1 * (Vtilde t k)ᵀ) * (Vtilde t p.1 * (Vtilde t p.2)ᵀ))) +
             (⟪U t p.2, U t k⟫_ℝ •
                (V t p.1 * (V t k)ᵀ - (V t p.1 * (V t p.2)ᵀ) * (V t k * (V t p.2)ᵀ)) -
              ⟪Utilde t p.2, Utilde t k⟫_ℝ •
                (Vtilde t p.1 * (Vtilde t k)ᵀ -
                  (Vtilde t p.1 * (Vtilde t p.2)ᵀ) * (Vtilde t k * (Vtilde t p.2)ᵀ))))⟫_ℝ
  let c₀ : (Fin N × Fin N) ⊕ (Fin N × Fin N) := .inl (⟨0, hN⟩, ⟨0, hN⟩)
  have hderiv : ∀ c, ∀ s : ℝ, HasDerivAt (f c) (f' c s) s := fun c s ↦ by
    have hshift : HasDerivAt (fun r ↦ T + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add T
    rcases c with ⟨p, q⟩ | ⟨p, q⟩
    · have hd1 := realGram_hasDerivAt hsol p q (T + s)
      have hd2 := realGram_hasDerivAt hsolt p q (T + s)
      dsimp only at hd1 hd2
      have hd1' := hd1.scomp s hshift
      have hd2' := hd2.scomp s hshift
      simp only [one_smul] at hd1' hd2'
      refine (hasDerivAt_real_norm_sq_mat (hd1'.sub hd2')).congr_deriv ?_
      dsimp [f']
      refine congrArg (fun M : Matrix (Fin d₁) (Fin d₁) ℝ ↦
        2 * ⟪U (T + s) p * (U (T + s) q)ᵀ - Utilde (T + s) p * (Utilde (T + s) q)ᵀ, M⟫_ℝ) ?_
      rw [← sub_add_sub_comm, sub_sub_sub_comm, ← Matrix.mul_sub, ← Matrix.sub_mul, ← smul_sub,
        ← Finset.sum_sub_distrib]
      refine congrArg (_ + (κ / (N : ℝ)) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      abel
    · have hd1 := realGram_hasDerivAt hsol.symm p q (T + s)
      have hd2 := realGram_hasDerivAt hsolt.symm p q (T + s)
      dsimp only at hd1 hd2
      have hd1' := hd1.scomp s hshift
      have hd2' := hd2.scomp s hshift
      simp only [one_smul] at hd1' hd2'
      refine (hasDerivAt_real_norm_sq_mat (hd1'.sub hd2')).congr_deriv ?_
      dsimp [f']
      refine congrArg (fun M : Matrix (Fin d₂) (Fin d₂) ℝ ↦
        2 * ⟪V (T + s) p * (V (T + s) q)ᵀ - Vtilde (T + s) p * (Vtilde (T + s) q)ᵀ, M⟫_ℝ) ?_
      rw [← sub_add_sub_comm, sub_sub_sub_comm, ← Matrix.mul_sub, ← Matrix.sub_mul, ← smul_sub,
        ← Finset.sum_sub_distrib]
      refine congrArg (_ + (κ / (N : ℝ)) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      abel
  have hcont : ∀ c, ContinuousOn (f c) (Ici 0) :=
    fun c ↦ (continuous_iff_continuousAt.2 fun s ↦ (hderiv c s).continuousAt).continuousOn
  have hmax : ∀ s > 0, ∀ c,
      f c s = Finset.univ.sup' ⟨c₀, Finset.mem_univ c₀⟩ (fun c' ↦ f c' s) →
      f' c s ≤ -a * f c s + 0 := fun s hs c hsup ↦ by
    rw [add_zero]
    let t := T + s
    have ht : T ≤ t := by dsimp [t]; linarith
    have hsU := hsol.mem_specialOrthogonalGroup t; have hsUt := hsolt.mem_specialOrthogonalGroup t
    have hle_all : ∀ c', f c' s ≤ f c s := fun c' ↦ by
      rw [hsup]; exact Finset.le_sup' (fun d ↦ f d s) (Finset.mem_univ c')
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · exact realDoubleMatrix_gram_diff_side_le hN hd₂ hκ.le
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le) hsol.1
        (fun p ↦ so_orth (hsU p).1) (fun p ↦ so_orth (hsUt p).1) (fun p ↦ so_orth (hsU p).2)
        (hU_small t ht) (hUt_small t ht) (hV_small t ht)
        (fun p q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hle_all (.inl (p, q))))
        (fun p q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hle_all (.inr (p, q))))
    · exact realDoubleMatrix_gram_diff_side_le hN hd₁ hκ.le
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hκ.le) hsol.2.1
        (fun p ↦ so_orth (hsU p).2) (fun p ↦ so_orth (hsUt p).2) (fun p ↦ so_orth (hsU p).1)
        (hV_small t ht) (hVt_small t ht) (hU_small t ht)
        (fun p q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hle_all (.inr (p, q))))
        (fun p q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hle_all (.inl (p, q))))
  have hexp := forall_le_exp_of_hasDerivAt_at_max (a := a) (b := 0) ha hcont
    (fun c s _ ↦ hderiv c s) hmax
  have hf0_le : ∀ c', f c' 0 ≤ C ^ 2 := fun c' ↦ by
    have hsU := hsol.mem_specialOrthogonalGroup T; have hsUt := hsolt.mem_specialOrthogonalGroup T
    rcases c' with ⟨p, q⟩ | ⟨p, q⟩ <;> dsimp [f] <;> rw [add_zero] <;> gcongr
    · calc ‖U T p * (U T q)ᵀ - Utilde T p * (Utilde T q)ᵀ‖
          ≤ ‖U T p * (U T q)ᵀ‖ + ‖Utilde T p * (Utilde T q)ᵀ‖ := norm_sub_le _ _
        _ = 2 * Real.sqrt (d₁ : ℝ) := by
            rw [orth_norm (orth_mul_transpose (so_orth (hsU p).1) (so_orth (hsU q).1)),
              orth_norm (orth_mul_transpose (so_orth (hsUt p).1) (so_orth (hsUt q).1))]; ring
        _ ≤ C := by dsimp [C]; linarith [le_max_left (Real.sqrt (d₁ : ℝ)) (Real.sqrt (d₂ : ℝ))]
    · calc ‖V T p * (V T q)ᵀ - Vtilde T p * (Vtilde T q)ᵀ‖
          ≤ ‖V T p * (V T q)ᵀ‖ + ‖Vtilde T p * (Vtilde T q)ᵀ‖ := norm_sub_le _ _
        _ = 2 * Real.sqrt (d₂ : ℝ) := by
            rw [orth_norm (orth_mul_transpose (so_orth (hsU p).2) (so_orth (hsU q).2)),
              orth_norm (orth_mul_transpose (so_orth (hsUt p).2) (so_orth (hsUt q).2))]; ring
        _ ≤ C := by dsimp [C]; linarith [le_max_right (Real.sqrt (d₁ : ℝ)) (Real.sqrt (d₂ : ℝ))]
  have hfin : ∀ t ≥ T, ∀ c', f c' (t - T) ≤ (C * Real.exp (-lam * (t - T))) ^ 2 := fun t ht c' ↦ by
    have hle_t := hexp (t - T) (sub_nonneg.2 ht) c'
    simp only [zero_div, zero_mul, add_zero] at hle_t
    rw [mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-lam * (t - T)) = -a * (t - T) by dsimp [a, lam]; ring]
    exact hle_t.trans (mul_le_mul_of_nonneg_right
      (Finset.sup'_le _ _ fun d' _ ↦ hf0_le d') (Real.exp_nonneg _))
  refine ⟨hC_pos, hlam_pos, fun t ht i j ↦ ⟨?_, ?_⟩⟩
  · have h1 := hfin t ht (.inl (i, j)); dsimp [f] at h1; rw [add_sub_cancel] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1
  · have h1 := hfin t ht (.inr (i, j)); dsimp [f] at h1; rw [add_sub_cancel] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1

private lemma so_transpose_mem {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    Yᵀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hY ⊢
  refine ⟨(Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2 ?_, ?_⟩
  · rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hY.1
  · rw [Matrix.det_transpose]; exact hY.2

private lemma so_cauchy_lim {d : ℕ} (X : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hX_so : ∀ t, X t ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) {C lam T₀ : ℝ}
    (_hC : 0 < C) (hlam : 0 < lam)
    (hshift : ∀ t ≥ T₀, ∀ τ ≥ 0, ‖X t - X (t + τ)‖ ≤ C * Real.exp (-lam * (t - T₀))) :
    ∃ X_inf ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ, Tendsto X atTop (𝓝 X_inf) := by
  have hc : CauchySeq X := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hlim : Tendsto (fun M : ℝ ↦ C * Real.exp (-lam * (M - T₀))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℝ ↦ -lam * (M - T₀)) atTop atBot :=
        (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (neg_lt_zero.2 hlam)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max T₀ M₀, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    rw [dist_eq_norm]
    rcases le_total t₁ t₂ with h12 | h21
    · have hle := hshift t₁ ((le_max_left T₀ M₀).trans ht₁) (t₂ - t₁) (sub_nonneg.2 h12)
      rw [add_sub_cancel] at hle
      exact hle.trans_lt (hM₀ t₁ ((le_max_right T₀ M₀).trans ht₁))
    · rw [norm_sub_rev]
      have hle := hshift t₂ ((le_max_left T₀ M₀).trans ht₂) (t₁ - t₂) (sub_nonneg.2 h21)
      rw [add_sub_cancel] at hle
      exact hle.trans_lt (hM₀ t₂ ((le_max_right T₀ M₀).trans ht₂))
  obtain ⟨X_inf, hX_lim⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨X_inf, (isClosed_specialOrthogonalGroup d).mem_of_tendsto hX_lim
    (Eventually.of_forall hX_so), hX_lim⟩

private lemma realDoubleMatrix_orbital_W_deriv_bound {N da db : ℕ} (hN : 0 < N)
    (hb : 2 ≤ db) {κ : ℝ} (hκ : 0 < κ)
    {FA : Fin N → Matrix (Fin da) (Fin da) ℝ} {FB : Fin N → Matrix (Fin db) (Fin db) ℝ}
    {X₀ Xtilde₀ : Fin N → Matrix (Fin da) (Fin da) ℝ}
    {Y₀ Ytilde₀ : Fin N → Matrix (Fin db) (Fin db) ℝ}
    {X Xtilde : ℝ → Fin N → Matrix (Fin da) (Fin da) ℝ}
    {Y Ytilde : ℝ → Fin N → Matrix (Fin db) (Fin db) ℝ}
    (hS : IsRealDoubleMatrixSol κ FA FB X₀ Y₀ X Y)
    (hSt : IsRealDoubleMatrixSol κ FA FB Xtilde₀ Ytilde₀ Xtilde Ytilde)
    {T₀ CG lam : ℝ}
    (hG_dec : ∀ t ≥ T₀, ∀ i j,
      ‖X t i * (X t j)ᵀ - Xtilde t i * (Xtilde t j)ᵀ‖ ≤ CG * Real.exp (-lam * (t - T₀)) ∧
      ‖Y t i * (Y t j)ᵀ - Ytilde t i * (Ytilde t j)ᵀ‖ ≤ CG * Real.exp (-lam * (t - T₀)))
    (hY_sm : ∀ t ≥ T₀, ∀ p q, ‖Y t p - Y t q‖ ^ 2 < 1 / 100) :
    let i₀ : Fin N := ⟨0, hN⟩
    let W : ℝ → Matrix (Fin da) (Fin da) ℝ := fun t ↦ (X t i₀)ᵀ * Xtilde t i₀
    let CW : ℝ := 2 * κ * (Real.sqrt (da : ℝ) * Real.sqrt (db : ℝ) + (db : ℝ)) * CG
    ∀ t ≥ T₀, ∃ W', HasDerivAt W W' t ∧ ‖W'‖ ≤ CW * Real.exp (-lam * (t - T₀)) := by
  intro i₀ W CW t ht
  have hsX := hS.mem_specialOrthogonalGroup t; have hsXt := hSt.mem_specialOrthogonalGroup t
  have hoX0 := so_orth (hsX i₀).1; have hoXt0 := so_orth (hsXt i₀).1
  have hoY : ∀ k, Y t k * (Y t k)ᵀ = 1 := fun k ↦ so_orth (hsX k).2
  have hoXt : ∀ k, Xtilde t k * (Xtilde t k)ᵀ = 1 := fun k ↦ so_orth (hsXt k).1
  let K := (κ / (N : ℝ)) • ∑ k : Fin N,
    (⟪Y t i₀, Y t k⟫_ℝ • (X t k * (X t i₀)ᵀ) - ⟪Y t k, Y t i₀⟫_ℝ • (X t i₀ * (X t k)ᵀ))
  let Kt := (κ / (N : ℝ)) • ∑ k : Fin N,
    (⟪Ytilde t i₀, Ytilde t k⟫_ℝ • (Xtilde t k * (Xtilde t i₀)ᵀ) -
     ⟪Ytilde t k, Ytilde t i₀⟫_ℝ • (Xtilde t i₀ * (Xtilde t k)ᵀ))
  have hd := hasDerivAt_real_mul (hasDerivAt_real_transpose (hS.2.2.2.2.2.2.1 t i₀))
    (hSt.2.2.2.2.2.2.1 t i₀)
  refine ⟨(X t i₀)ᵀ * (Kt - K) * Xtilde t i₀, hd.congr_deriv ?_, ?_⟩
  · have hsum_X : (∑ k : Fin N,
        (⟪Y t i₀, Y t k⟫_ℝ • (X t k * (X t i₀)ᵀ * X t i₀) -
         ⟪Y t k, Y t i₀⟫_ℝ • (X t i₀ * (X t k)ᵀ * X t i₀))) =
        (∑ k : Fin N,
          (⟪Y t i₀, Y t k⟫_ℝ • (X t k * (X t i₀)ᵀ) -
           ⟪Y t k, Y t i₀⟫_ℝ • (X t i₀ * (X t k)ᵀ))) * X t i₀ := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    have hsum_Xt : (∑ k : Fin N,
        (⟪Ytilde t i₀, Ytilde t k⟫_ℝ • (Xtilde t k * (Xtilde t i₀)ᵀ * Xtilde t i₀) -
         ⟪Ytilde t k, Ytilde t i₀⟫_ℝ • (Xtilde t i₀ * (Xtilde t k)ᵀ * Xtilde t i₀))) =
        (∑ k : Fin N,
          (⟪Ytilde t i₀, Ytilde t k⟫_ℝ • (Xtilde t k * (Xtilde t i₀)ᵀ) -
           ⟪Ytilde t k, Ytilde t i₀⟫_ℝ • (Xtilde t i₀ * (Xtilde t k)ᵀ))) *
          Xtilde t i₀ := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    have hK_skew : Kᵀ = -K := by
      ext a b
      simp only [K, Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul, Matrix.mul_apply,
        real_inner_comm (Y t i₀)]
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      refine congrArg ((κ / (N : ℝ)) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      simp only [neg_sub, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum_X, hsum_Xt, ← Matrix.smul_mul, ← Matrix.smul_mul]
    change (FA i₀ * X t i₀ + K * X t i₀)ᵀ * Xtilde t i₀ +
        (X t i₀)ᵀ * (FA i₀ * Xtilde t i₀ + Kt * Xtilde t i₀) = _
    rw [← Matrix.add_mul, ← Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_add,
      hS.1 i₀, hK_skew]
    noncomm_ring
  · rw [frobenius_norm_mul_orthogonal_right _ hoXt0,
      frobenius_norm_orthogonal_left_mul (mul_eq_one_comm.1 hoX0)]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hpair : ∀ (p q : Fin N),
        ‖⟪Ytilde t p, Ytilde t q⟫_ℝ • (Xtilde t q * (Xtilde t p)ᵀ) -
          ⟪Y t p, Y t q⟫_ℝ • (X t q * (X t p)ᵀ)‖ ≤
        (Real.sqrt (da : ℝ) * Real.sqrt (db : ℝ) + (db : ℝ)) *
          (CG * Real.exp (-lam * (t - T₀))) := fun p q ↦ by
      have hsplit : ⟪Ytilde t p, Ytilde t q⟫_ℝ • (Xtilde t q * (Xtilde t p)ᵀ) -
          ⟪Y t p, Y t q⟫_ℝ • (X t q * (X t p)ᵀ) =
          (⟪Ytilde t p, Ytilde t q⟫_ℝ - ⟪Y t p, Y t q⟫_ℝ) • (Xtilde t q * (Xtilde t p)ᵀ) +
          ⟪Y t p, Y t q⟫_ℝ • (Xtilde t q * (Xtilde t p)ᵀ - X t q * (X t p)ᵀ) := by
        rw [sub_smul, smul_sub]; abel
      have hdY : |⟪Ytilde t p, Ytilde t q⟫_ℝ - ⟪Y t p, Y t q⟫_ℝ| ≤
          Real.sqrt (db : ℝ) * (CG * Real.exp (-lam * (t - T₀))) := by
        have htr : ⟪Ytilde t p, Ytilde t q⟫_ℝ - ⟪Y t p, Y t q⟫_ℝ =
            -(Y t p * (Y t q)ᵀ - Ytilde t p * (Ytilde t q)ᵀ).trace := by
          simp only [real_inner_orthogonal_eq_trace_mul_transpose, Matrix.trace_sub]; ring
        rw [htr, abs_neg]
        exact (abs_trace_le_sqrt_dim_mul_norm _).trans
          (mul_le_mul_of_nonneg_left (hG_dec t ht p q).2 (Real.sqrt_nonneg _))
      have hY_le : |⟪Y t p, Y t q⟫_ℝ| ≤ (db : ℝ) := by
        rw [real_inner_eq_dim_sub_half_norm_sq (hoY p) (hoY q), abs_of_nonneg]
        · have := sq_nonneg ‖Y t p - Y t q‖; linarith
        · have hsq : ‖Y t p - Y t q‖ ^ 2 ≤ 1 / 100 := (hY_sm t ht p q).le
          have : (2 : ℝ) ≤ db := by exact_mod_cast hb
          linarith
      have hdX : ‖Xtilde t q * (Xtilde t p)ᵀ - X t q * (X t p)ᵀ‖ ≤
          CG * Real.exp (-lam * (t - T₀)) := by
        rw [norm_sub_rev]; exact (hG_dec t ht q p).1
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, orth_norm (orth_mul_transpose (hoXt q) (hoXt p))]
      have : |⟪Ytilde t p, Ytilde t q⟫_ℝ - ⟪Y t p, Y t q⟫_ℝ| * Real.sqrt (da : ℝ) +
          |⟪Y t p, Y t q⟫_ℝ| * ‖Xtilde t q * (Xtilde t p)ᵀ - X t q * (X t p)ᵀ‖ ≤
          (Real.sqrt (db : ℝ) * (CG * Real.exp (-lam * (t - T₀)))) * Real.sqrt (da : ℝ) +
          (db : ℝ) * (CG * Real.exp (-lam * (t - T₀))) := by gcongr
      linarith
    dsimp [Kt, K]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hκ hN_pos),
      ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left
      (c := (N : ℝ) * (2 * (Real.sqrt (da : ℝ) * Real.sqrt (db : ℝ) + (db : ℝ)) *
        (CG * Real.exp (-lam * (t - T₀))))) ?_ (div_nonneg hκ.le hN_pos.le)).trans_eq ?_
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
      have hsw : ∀ a₁ a₂ b₁ b₂ : Matrix (Fin da) (Fin da) ℝ,
          (a₁ - a₂) - (b₁ - b₂) = (a₁ - b₁) - (a₂ - b₂) := fun _ _ _ _ ↦ by abel
      rw [hsw]
      exact (norm_sub_le _ _).trans ((add_le_add (hpair i₀ k) (hpair k i₀)).trans_eq (by ring))
    · dsimp [CW]; field_simp [hN_pos.ne']

private lemma realDoubleMatrix_orbital_half {N da db : ℕ} (hN : 0 < N)
    (ha : 2 ≤ da) (hb : 2 ≤ db) {κ : ℝ} (hκ : 0 < κ)
    {FA : Fin N → Matrix (Fin da) (Fin da) ℝ} {FB : Fin N → Matrix (Fin db) (Fin db) ℝ}
    {X₀ Xtilde₀ : Fin N → Matrix (Fin da) (Fin da) ℝ}
    {Y₀ Ytilde₀ : Fin N → Matrix (Fin db) (Fin db) ℝ}
    {X Xtilde : ℝ → Fin N → Matrix (Fin da) (Fin da) ℝ}
    {Y Ytilde : ℝ → Fin N → Matrix (Fin db) (Fin db) ℝ}
    (hX₀ : matRealDiam hN X₀ < 1) (hY₀ : matRealDiam hN Y₀ < 1)
    (hXt₀ : matRealDiam hN Xtilde₀ < 1) (hYt₀ : matRealDiam hN Ytilde₀ < 1)
    (hFA : 200 * matRealFreqDiam hN FA < κ * (2 * (db : ℝ) - 1))
    (hFB : 200 * matRealFreqDiam hN FB < κ * (2 * (da : ℝ) - 1))
    (hS : IsRealDoubleMatrixSol κ FA FB X₀ Y₀ X Y)
    (hSt : IsRealDoubleMatrixSol κ FA FB Xtilde₀ Ytilde₀ Xtilde Ytilde) :
    ∃ Z_inf ∈ Matrix.specialOrthogonalGroup (Fin da) ℝ,
      ∀ i, Tendsto (fun t ↦ ‖Xtilde t i - X t i * Z_inf‖) atTop (𝓝 0) := by
  obtain ⟨T₁, -, hT₁⟩ := realDoubleMatrix_enter_small_ball hN ha hb hκ hX₀ hY₀ hFA hFB hS
  obtain ⟨T₂, -, hT₂⟩ := realDoubleMatrix_enter_small_ball hN ha hb hκ hXt₀ hYt₀ hFA hFB hSt
  let T₀ := max T₁ T₂
  have hdec := realDoubleMatrix_gram_diff_exp_decay hN ha hb hκ hS hSt (T := T₀)
    (fun t ht p q ↦ (hT₁ t ((le_max_left T₁ T₂).trans ht)).1 p q |>.le)
    (fun t ht p q ↦ (hT₁ t ((le_max_left T₁ T₂).trans ht)).2 p q |>.le)
    (fun t ht p q ↦ (hT₂ t ((le_max_right T₁ T₂).trans ht)).1 p q |>.le)
    (fun t ht p q ↦ (hT₂ t ((le_max_right T₁ T₂).trans ht)).2 p q |>.le)
  let CG : ℝ := 2 * max (Real.sqrt (da : ℝ)) (Real.sqrt (db : ℝ)) + 1
  let lam : ℝ := κ * min (da : ℝ) (db : ℝ) / 2
  obtain ⟨hCG, hlam, hG_dec⟩ := hdec
  let i₀ : Fin N := ⟨0, hN⟩
  let W : ℝ → Matrix (Fin da) (Fin da) ℝ := fun t ↦ (X t i₀)ᵀ * Xtilde t i₀
  let CW : ℝ := 2 * κ * (Real.sqrt (da : ℝ) * Real.sqrt (db : ℝ) + (db : ℝ)) * CG
  have hCW_pos : 0 < CW := by
    have : (0 : ℝ) < da := Nat.cast_pos.2 (by omega)
    have : (0 : ℝ) < db := Nat.cast_pos.2 (by omega)
    dsimp [CW]; positivity
  have hW_deriv_bound := realDoubleMatrix_orbital_W_deriv_bound hN hb hκ hS hSt hG_dec
    (fun t ht p q ↦ (hT₁ t ((le_max_left T₁ T₂).trans ht)).2 p q)
  dsimp only at hW_deriv_bound
  let φ : ℝ → ℝ := fun s ↦ -(CW / lam) * Real.exp (-lam * (s - T₀))
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (CW * Real.exp (-lam * (s - T₀))) s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ -lam * (r - T₀)) (-lam) s := by
      simpa using ((hasDerivAt_id s).sub_const T₀).const_mul (-lam)
    refine ((hlin.exp).const_mul (-(CW / lam))).congr_deriv ?_
    calc -(CW / lam) * (Real.exp (-lam * (s - T₀)) * (-lam))
        = (CW / lam * lam) * Real.exp (-lam * (s - T₀)) := by ring
      _ = CW * Real.exp (-lam * (s - T₀)) := by rw [div_mul_cancel₀ _ hlam.ne']
  obtain ⟨Z_inf, hZ_so, hZ_lim⟩ := so_cauchy_lim W
    (fun t ↦ mul_mem (so_transpose_mem (hS.mem_specialOrthogonalGroup t i₀).1)
      (hSt.mem_specialOrthogonalGroup t i₀).1)
    (div_pos hCW_pos hlam) hlam fun t ht τ hτ ↦ by
      let W' : ℝ → Matrix (Fin da) (Fin da) ℝ := fun s ↦
        if h : T₀ ≤ s then (hW_deriv_bound s h).choose else 0
      have hW_cont : ContinuousOn (fun s ↦ W s - W t) (Icc t (t + τ)) := by
        refine ContinuousOn.sub (fun s hs ↦ ?_) continuousOn_const
        obtain ⟨w, hw, _⟩ := hW_deriv_bound s (ht.trans hs.1)
        exact hw.continuousAt.continuousWithinAt
      have hW_deriv : ∀ s ∈ Ico t (t + τ),
          HasDerivWithinAt (fun r ↦ W r - W t) (W' s) (Ici s) s := fun s hs ↦ by
        have hsT : T₀ ≤ s := ht.trans hs.1
        change HasDerivWithinAt _ (if h : T₀ ≤ s then _ else 0) _ _
        rw [dite_eq_left hsT]
        exact ((hW_deriv_bound s hsT).choose_spec.1.sub_const (W t)).hasDerivWithinAt
      have hW_bound : ∀ s ∈ Ico t (t + τ), ‖W' s‖ ≤ CW * Real.exp (-lam * (s - T₀)) :=
        fun s hs ↦ by
          have hsT : T₀ ≤ s := ht.trans hs.1
          change ‖if h : T₀ ≤ s then _ else 0‖ ≤ _
          rw [dite_eq_left hsT]
          exact (hW_deriv_bound s hsT).choose_spec.2
      have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary
        hW_cont hW_deriv (B := fun s ↦ φ s - φ t)
        (B' := fun s ↦ CW * Real.exp (-lam * (s - T₀)))
        (by simp) (fun s ↦ (hφ_deriv s).sub_const (φ t))
        hW_bound ⟨by linarith, le_rfl⟩
      rw [norm_sub_rev] at hmv
      have hφ_le : φ (t + τ) - φ t ≤ (CW / lam) * Real.exp (-lam * (t - T₀)) := by
        dsimp [φ]
        have : 0 ≤ (CW / lam) * Real.exp (-lam * (t + τ - T₀)) := by positivity
        linarith
      exact hmv.trans hφ_le
  refine ⟨Z_inf, hZ_so, fun i ↦ ?_⟩
  have hbound_i : ∀ t, ‖Xtilde t i - X t i * Z_inf‖ ≤
      ‖Xtilde t i * (Xtilde t i₀)ᵀ - X t i * (X t i₀)ᵀ‖ + ‖W t - Z_inf‖ := fun t ↦ by
    have hsX := hS.mem_specialOrthogonalGroup t; have hsXt := hSt.mem_specialOrthogonalGroup t
    have hoXt0 := so_orth (hsXt i₀).1
    have hsplit : Xtilde t i - X t i * Z_inf =
        (Xtilde t i * (Xtilde t i₀)ᵀ - X t i * (X t i₀)ᵀ) * Xtilde t i₀ +
        X t i * (W t - Z_inf) := by
      dsimp [W]
      rw [Matrix.sub_mul, Matrix.mul_assoc (Xtilde t i), mul_eq_one_comm.1 hoXt0,
        Matrix.mul_one, Matrix.mul_sub, ← Matrix.mul_assoc (X t i) (X t i₀)ᵀ (Xtilde t i₀),
        sub_add_sub_cancel]
    rw [hsplit]
    exact (norm_add_le _ _).trans (by
      rw [frobenius_norm_mul_orthogonal_right _ hoXt0,
        frobenius_norm_orthogonal_left_mul (so_orth (hsX i).1)])
  have hlim_G : Tendsto (fun t ↦ ‖Xtilde t i * (Xtilde t i₀)ᵀ - X t i * (X t i₀)ᵀ‖)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ -lam * (t - T₀)) atTop atBot :=
      (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (neg_lt_zero.2 hlam)
    have hlim : Tendsto (fun t ↦ CG * Real.exp (-lam * (t - T₀))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul CG
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    exact eventually_atTop.2 ⟨T₀, fun t ht ↦ by rw [norm_sub_rev]; exact (hG_dec t ht i i₀).1⟩
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound_i
    (by simpa using hlim_G.add (tendsto_iff_norm_sub_tendsto_zero.1 hZ_lim))

/-- Repaired state-locking (in the co-rotating frame `P(t) = U₀(t)`) and orbital stability for
the heterogeneous `SO(d₁) × SO(d₂)` double matrix model. -/
theorem realDoubleMatrix_stateLocking_and_orbitalStability {N d₁ d₂ : ℕ} (hN : 0 < N)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) {κ : ℝ} (hκ : 0 < κ)
    {A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
    {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hU₀ : matRealDiam hN U₀ < 1) (hV₀ : matRealDiam hN V₀ < 1)
    (hA_diam : 200 * matRealFreqDiam hN A < κ * (2 * (d₂ : ℝ) - 1))
    (hB_diam : 200 * matRealFreqDiam hN B < κ * (2 * (d₁ : ℝ) - 1))
    (hsol : IsRealDoubleMatrixSol κ A B U₀ V₀ U V) :
    (∃ (U_inf : Fin N → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ)
       (V_inf : Fin N → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ),
      (∀ i j, U_inf i j ∈ Matrix.specialOrthogonalGroup (Fin d₁) ℝ) ∧
      (∀ i j, V_inf i j ∈ Matrix.specialOrthogonalGroup (Fin d₂) ℝ) ∧
      (∀ i j, Tendsto (fun t ↦ U t i * (U t j)ᵀ) atTop (𝓝 (U_inf i j))) ∧
      (∀ i j, Tendsto (fun t ↦ V t i * (V t j)ᵀ) atTop (𝓝 (V_inf i j))) ∧
      (∀ i, Tendsto (fun t ↦ ‖U t i - U_inf i ⟨0, hN⟩ * U t ⟨0, hN⟩‖) atTop (𝓝 0)) ∧
      (∀ i, Tendsto (fun t ↦ ‖V t i - V_inf i ⟨0, hN⟩ * V t ⟨0, hN⟩‖) atTop (𝓝 0))) ∧
    (∀ {Utilde₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
       {Vtilde₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
       {Utilde : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
       {Vtilde : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ},
      matRealDiam hN Utilde₀ < 1 → matRealDiam hN Vtilde₀ < 1 →
      IsRealDoubleMatrixSol κ A B Utilde₀ Vtilde₀ Utilde Vtilde →
      ∃ X_inf ∈ Matrix.specialOrthogonalGroup (Fin d₁) ℝ,
      ∃ Y_inf ∈ Matrix.specialOrthogonalGroup (Fin d₂) ℝ,
        (∀ i, Tendsto (fun t ↦ ‖Utilde t i - U t i * X_inf‖) atTop (𝓝 0)) ∧
        (∀ i, Tendsto (fun t ↦ ‖Vtilde t i - V t i * Y_inf‖) atTop (𝓝 0))) := by
  obtain ⟨T, -, hT⟩ :=
    realDoubleMatrix_enter_small_ball hN hd₁ hd₂ hκ hU₀ hV₀ hA_diam hB_diam hsol
  have hshift_sol : ∀ τ : ℝ,
      IsRealDoubleMatrixSol κ A B (U τ) (V τ) (fun s ↦ U (s + τ)) (fun s ↦ V (s + τ)) :=
    fun τ ↦ ⟨hsol.1, hsol.2.1,
      fun j ↦ (hsol.mem_specialOrthogonalGroup τ j).1,
      fun j ↦ (hsol.mem_specialOrthogonalGroup τ j).2,
      fun j ↦ by simp, fun j ↦ by simp,
      fun t j ↦ hasDerivAt_mat_of_entries fun a b ↦ by
        have ha : HasDerivAt (fun s ↦ s + τ) 1 t := by simpa using (hasDerivAt_id t).add_const τ
        have hc := (hasDerivAt_mat_entry (hsol.2.2.2.2.2.2.1 (t + τ) j) a b).comp t ha
        rw [mul_one] at hc
        exact hc,
      fun t j ↦ hasDerivAt_mat_of_entries fun a b ↦ by
        have ha : HasDerivAt (fun s ↦ s + τ) 1 t := by simpa using (hasDerivAt_id t).add_const τ
        have hc := (hasDerivAt_mat_entry (hsol.2.2.2.2.2.2.2 (t + τ) j) a b).comp t ha
        rw [mul_one] at hc
        exact hc⟩
  have hshift_bound : ∀ τ ≥ 0,
      let C := 2 * max (Real.sqrt (d₁ : ℝ)) (Real.sqrt (d₂ : ℝ)) + 1
      let lam := κ * min (d₁ : ℝ) (d₂ : ℝ) / 2
      0 < C ∧ 0 < lam ∧ ∀ t ≥ T, ∀ i j,
        ‖U t i * (U t j)ᵀ - U (t + τ) i * (U (t + τ) j)ᵀ‖ ≤ C * Real.exp (-lam * (t - T)) ∧
        ‖V t i * (V t j)ᵀ - V (t + τ) i * (V (t + τ) j)ᵀ‖ ≤ C * Real.exp (-lam * (t - T)) :=
    fun τ hτ ↦ realDoubleMatrix_gram_diff_exp_decay hN hd₁ hd₂ hκ hsol (hshift_sol τ)
      (fun t ht p q ↦ (hT t ht).1 p q |>.le) (fun t ht p q ↦ (hT t ht).2 p q |>.le)
      (fun t ht p q ↦ (hT (t + τ) (by linarith)).1 p q |>.le)
      (fun t ht p q ↦ (hT (t + τ) (by linarith)).2 p q |>.le)
  choose U_inf hU_inf_so hU_inf_lim using fun i j ↦
    so_cauchy_lim (fun t ↦ U t i * (U t j)ᵀ)
      (fun t ↦ mul_mem (hsol.mem_specialOrthogonalGroup t i).1
        (so_transpose_mem (hsol.mem_specialOrthogonalGroup t j).1))
      (hshift_bound 0 le_rfl).1 (hshift_bound 0 le_rfl).2.1
      (fun t ht τ hτ ↦ ((hshift_bound τ hτ).2.2 t ht i j).1)
  choose V_inf hV_inf_so hV_inf_lim using fun i j ↦
    so_cauchy_lim (fun t ↦ V t i * (V t j)ᵀ)
      (fun t ↦ mul_mem (hsol.mem_specialOrthogonalGroup t i).2
        (so_transpose_mem (hsol.mem_specialOrthogonalGroup t j).2))
      (hshift_bound 0 le_rfl).1 (hshift_bound 0 le_rfl).2.1
      (fun t ht τ hτ ↦ ((hshift_bound τ hτ).2.2 t ht i j).2)
  have hcorot : ∀ {d : ℕ} (X : ℝ → Matrix (Fin d) (Fin d) ℝ) (X_inf : Matrix (Fin d) (Fin d) ℝ)
      (X₀ : ℝ → Matrix (Fin d) (Fin d) ℝ),
      (∀ t, X₀ t ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) →
      Tendsto (fun t ↦ X t * (X₀ t)ᵀ) atTop (𝓝 X_inf) →
      Tendsto (fun t ↦ ‖X t - X_inf * X₀ t‖) atTop (𝓝 0) := by
    intro d X X_inf X₀ hX₀ hlim
    have heq : ∀ t, ‖X t - X_inf * X₀ t‖ = ‖X t * (X₀ t)ᵀ - X_inf‖ := fun t ↦ by
      have ho0 := so_orth (hX₀ t)
      have hf : X t - X_inf * X₀ t = (X t * (X₀ t)ᵀ - X_inf) * X₀ t := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, mul_eq_one_comm.1 ho0, Matrix.mul_one]
      rw [hf, frobenius_norm_mul_orthogonal_right _ ho0]
    simp_rw [heq]; exact tendsto_iff_norm_sub_tendsto_zero.1 hlim
  refine ⟨⟨U_inf, V_inf, hU_inf_so, hV_inf_so, hU_inf_lim, hV_inf_lim,
    fun i ↦ hcorot _ _ _ (fun t ↦ (hsol.mem_specialOrthogonalGroup t ⟨0, hN⟩).1)
      (hU_inf_lim i ⟨0, hN⟩),
    fun i ↦ hcorot _ _ _ (fun t ↦ (hsol.mem_specialOrthogonalGroup t ⟨0, hN⟩).2)
      (hV_inf_lim i ⟨0, hN⟩)⟩, ?_⟩
  intro Utilde₀ Vtilde₀ Utilde Vtilde hUt₀ hVt₀ hsolt
  obtain ⟨X_inf, hX_so, hX_lim⟩ := realDoubleMatrix_orbital_half hN hd₁ hd₂ hκ
    hU₀ hV₀ hUt₀ hVt₀ hA_diam hB_diam hsol hsolt
  obtain ⟨Y_inf, hY_so, hY_lim⟩ := realDoubleMatrix_orbital_half hN hd₂ hd₁ hκ
    hV₀ hU₀ hVt₀ hUt₀ hB_diam hA_diam hsol.symm hsolt.symm
  exact ⟨X_inf, hX_so, Y_inf, hY_so, hX_lim, hY_lim⟩

/-- Non-degenerate heterogeneous witness (`N = 2, d₁ = d₂ = 2, κ = 100`, `A₀ ≠ A₁`, `B₀ ≠ B₁`,
`U₀ 0 ≠ U₀ 1`, `Utilde₀ 0 ≠ U₀ 0`) for `realDoubleMatrix_stateLocking_and_orbitalStability`. -/
theorem realDoubleMatrix_stateLocking_and_orbitalStability_witness :
    ∃ (A B U₀ V₀ Utilde₀ Vtilde₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (U V Utilde Vtilde : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      A 0 ≠ A 1 ∧ B 0 ≠ B 1 ∧ U₀ 0 ≠ U₀ 1 ∧ Utilde₀ 0 ≠ U₀ 0 ∧
      IsRealDoubleMatrixSol (100 : ℝ) A B U₀ V₀ U V ∧
      IsRealDoubleMatrixSol (100 : ℝ) A B Utilde₀ Vtilde₀ Utilde Vtilde ∧
      (∃ (U_inf V_inf : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ i j, U_inf i j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
        (∀ i j, V_inf i j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
        (∀ i j, Tendsto (fun t ↦ U t i * (U t j)ᵀ) atTop (𝓝 (U_inf i j))) ∧
        (∀ i j, Tendsto (fun t ↦ V t i * (V t j)ᵀ) atTop (𝓝 (V_inf i j))) ∧
        (∀ i, Tendsto (fun t ↦ ‖U t i - U_inf i 0 * U t 0‖) atTop (𝓝 0)) ∧
        (∀ i, Tendsto (fun t ↦ ‖V t i - V_inf i 0 * V t 0‖) atTop (𝓝 0))) ∧
      (∃ X_inf ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
       ∃ Y_inf ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
        (∀ i, Tendsto (fun t ↦ ‖Utilde t i - U t i * X_inf‖) atTop (𝓝 0)) ∧
        (∀ i, Tendsto (fun t ↦ ‖Vtilde t i - V t i * Y_inf‖) atTop (𝓝 0))) := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![0, skewJ2]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![0, skewJ2]
  let U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, rot2 (1 / 4)]
  let V₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 1]
  let Utilde₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![rot2 (1 / 8), 1]
  let Vtilde₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, rot2 (1 / 8)]
  have hA : ∀ j : Fin 2, (A j)ᵀ = -A j := fun j ↦ by
    fin_cases j <;> simp [A, skewJ2_transpose]
  have hU₀_so : ∀ j : Fin 2, U₀ j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun j ↦ by
    fin_cases j <;> simp [U₀, one_mem, rot2_mem_so2]
  have hV₀_so : ∀ j : Fin 2, V₀ j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun j ↦ by
    fin_cases j <;> exact one_mem _
  have hUt₀_so : ∀ j : Fin 2, Utilde₀ j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun j ↦ by
    fin_cases j <;> simp [Utilde₀, one_mem, rot2_mem_so2]
  have hVt₀_so : ∀ j : Fin 2, Vtilde₀ j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun j ↦ by
    fin_cases j <;> simp [Vtilde₀, one_mem, rot2_mem_so2]
  obtain ⟨⟨U, V⟩, hsol, -⟩ := existsUnique_realDoubleMatrixSol (100 : ℝ) A B hA hA hU₀_so hV₀_so
  obtain ⟨⟨Utilde, Vtilde⟩, hsolt, -⟩ :=
    existsUnique_realDoubleMatrixSol (100 : ℝ) A B hA hA hUt₀_so hVt₀_so
  dsimp only at hsol hsolt
  have hrot_sub_lt : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 4 →
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - rot2 r‖ < 1 := fun r hr0 hr4 ↦ by
    have ho := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (rot2_mem_so2 r)).1
    have hsq : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - rot2 r‖ ^ 2 < 1 ^ 2 := by
      rw [frobenius_norm_sub_eq_one_sub_mul_transpose (1 : Matrix (Fin 2) (Fin 2) ℝ) ho,
        Matrix.one_mul, frobenius_norm_one_sub_sq (mul_eq_one_comm.1 ho), Fintype.card_fin,
        Matrix.trace_transpose]
      have htr : (rot2 r).trace = 2 * Real.cos r := by
        simp [Matrix.trace, Fin.sum_univ_two]; ring
      have hcos_nn : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
      have hsin_le : Real.sin r ≤ r := Real.sin_le hr0
      have hsin_nn : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi
        hr0 (by linarith [Real.two_le_pi])
      have h1sub : 1 - Real.cos r ≤ 1 / 16 := by
        have hsq' : Real.sin r ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
        have hcs := Real.cos_sq_add_sin_sq r
        nlinarith
      rw [htr]; push_cast; linarith
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  have hdiam_pair : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ), ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - M‖ < 1 →
      matRealDiam (by decide : 0 < 2) ![1, M] < 1 ∧
      matRealDiam (by decide : 0 < 2) ![M, 1] < 1 := fun M hM ↦ by
    refine ⟨?_, ?_⟩ <;>
    · rw [matRealDiam_def]
      refine (Finset.sup'_lt_iff _).2 fun p _ ↦ ?_
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [sub_self, norm_zero, zero_lt_one, norm_sub_rev M 1, hM]
  have hU₀_d : matRealDiam (by decide : 0 < 2) U₀ < 1 :=
    (hdiam_pair (rot2 (1 / 4)) (hrot_sub_lt (1 / 4) (by norm_num) le_rfl)).1
  have hUt₀_d : matRealDiam (by decide : 0 < 2) Utilde₀ < 1 :=
    (hdiam_pair (rot2 (1 / 8)) (hrot_sub_lt (1 / 8) (by norm_num) (by norm_num))).2
  have hVt₀_d : matRealDiam (by decide : 0 < 2) Vtilde₀ < 1 :=
    (hdiam_pair (rot2 (1 / 8)) (hrot_sub_lt (1 / 8) (by norm_num) (by norm_num))).1
  have hV₀_d : matRealDiam (by decide : 0 < 2) V₀ < 1 := by
    have hV1 : V₀ = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by ext j; fin_cases j <;> rfl
    rw [hV1, matRealDiam_const]; exact zero_lt_one
  have hfreqA : 200 * matRealFreqDiam (by decide : 0 < 2) A <
      (100 : ℝ) * (2 * (2 : ℝ) - 1) := by
    have hJ : ‖skewJ2‖ = Real.sqrt 2 := by
      have hsq : ‖skewJ2‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        simp [Fin.sum_univ_two]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
        (hsq.trans (Real.sq_sqrt zero_le_two).symm)
    have hfd : matRealFreqDiam (by decide : 0 < 2) A ≤ Real.sqrt 2 := by
      rw [matRealFreqDiam_def, matRealDiam_def]
      refine Finset.sup'_le _ _ fun p _ ↦ ?_
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [A, norm_neg, hJ, Real.sqrt_nonneg]
    have hsqrt2 : Real.sqrt 2 < 3 / 2 :=
      (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    nlinarith
  obtain ⟨hlock, horb⟩ := realDoubleMatrix_stateLocking_and_orbitalStability (by decide : 0 < 2)
    le_rfl le_rfl (by norm_num) hU₀_d hV₀_d hfreqA hfreqA hsol
  obtain ⟨X_inf, hX_so, Y_inf, hY_so, hX_lim, hY_lim⟩ := horb hUt₀_d hVt₀_d hsolt
  have hA01 : A 0 ≠ A 1 := fun h ↦ by
    have := congrFun (congrFun h 1) 0; simp [A] at this
  have hU01 : U₀ 0 ≠ U₀ 1 := fun h ↦ by
    have h10 := congrFun (congrFun h 1) 0
    simp only [U₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne
      (by decide : (1 : Fin 2) ≠ 0), rot2_apply] at h10
    have hsin : 0 < Real.sin (1 / 4) := Real.sin_pos_of_pos_of_lt_pi
      (by norm_num) (by linarith [Real.two_le_pi])
    linarith
  have hUt0 : Utilde₀ 0 ≠ U₀ 0 := fun h ↦ by
    have h10 := congrFun (congrFun h 1) 0
    simp only [Utilde₀, U₀, Matrix.cons_val_zero, Matrix.one_apply_ne
      (by decide : (1 : Fin 2) ≠ 0), rot2_apply] at h10
    have hsin : 0 < Real.sin (1 / 8) := Real.sin_pos_of_pos_of_lt_pi
      (by norm_num) (by linarith [Real.two_le_pi])
    linarith
  exact ⟨A, B, U₀, V₀, Utilde₀, Vtilde₀, U, V, Utilde, Vtilde,
    hA01, hA01, hU01, hUt0, hsol, hsolt, hlock, ⟨X_inf, hX_so, Y_inf, hY_so, hX_lim, hY_lim⟩⟩

end RealProp24

end Papers.arxiv_2112_14272

end

end
