/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Anthony Man-Cho So,
   "Linear Convergence of a Proximal Alternating Minimization Method with Extrapolation for
   $\ell_1$-Norm Principal Component Analysis", arXiv:2107.07107,
   https://arxiv.org/abs/2107.07107. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07107.LOOCErrorBound
public import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL

/-!
# Kurdyka–Łojasiewicz Exponent for Linear Optimization over the Stiefel Manifold

This module proves Theorem 3 (`thm:KL-LO-OC`) of `arXiv:2107.07107`: the linear optimization
problem over the Stiefel manifold `(LO-OC)` satisfies the Kurdyka–Łojasiewicz (`KL`) inequality with
uniform exponent `1 / 2`, neighborhood radius `ε_g ∈ (0, 1)`, and constant `η_g > 0`, and
therefore `loocObj A` satisfies `VariationalAnalysis.HasTwoSidedLojasiewiczAt _ Q (1 / 2)` at every
point `Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)`.

All theorems are proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace Papers.arxiv_2107_07107

private lemma loocObj_eq_fn {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    loocObj A = fun Z : Matrix m n ℝ ↦
      (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet m n) Z :=
  funext fun Z ↦ loocObj_def A Z

private lemma frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  have hsq : ‖Mᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma frobenius_real_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa [conj_trivial] using Matrix.frobenius_inner_smul_left c A B

private lemma frobenius_real_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]

/-- On `Matrix.stiefelMatrixSet m n`, the limiting subdifferential of `loocObj A` is nonempty. -/
theorem limitingSubdiff_loocObj_nonempty {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {Q : Matrix m n ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet m n) :
    (VariationalAnalysis.limitingSubdiff (loocObj A) Q).Nonempty := by
  let ξ : Matrix m n ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun H ↦ ⟪A, H⟫_ℝ
        map_add' := fun H₁ H₂ ↦ inner_add_right A H₁ H₂
        map_smul' := fun c H ↦ by
          simpa [RingHom.id_apply, smul_eq_mul] using frobenius_real_inner_smul_right c A H }
      ‖A‖
      fun H ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm A H
  refine ⟨ξ, ?_⟩
  rw [loocObj_eq_fn A, Matrix.mem_limitingSubdiff_linear_add_stiefel_iff]
  exact ⟨hQ, 0, Submodule.zero_mem _, fun H ↦ by simp⟩

private lemma loocObj_toReal_of_mem {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {Q : Matrix m n ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet m n) :
    (loocObj A Q).toReal = ⟪A, Q⟫_ℝ := by
  rw [loocObj_def, VariationalAnalysis.charIndicator_of_mem hQ, add_zero, EReal.toReal_coe]

private lemma looc_quadratic_error_identity {d K : ℕ}
    {A Q W : Matrix (Fin d) (Fin K) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K))
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K))
    (hgrad : Matrix.stiefelCanonicalGrad W A = 0) :
    |⟪A, Q - W⟫_ℝ| = (1 / 2 : ℝ) * |⟪Aᵀ * W, (Q - W)ᵀ * (Q - W)⟫_ℝ| := by
  have hQtQ : Qᵀ * Q = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hQ)
  have hWtW : Wᵀ * W = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hW)
  have hA1 : A = W * Aᵀ * W :=
    sub_eq_zero.mp (by simpa [Matrix.stiefelCanonicalGrad_def] using hgrad)
  have hA2 : A = W * Wᵀ * A :=
    sub_eq_zero.mp (stiefelCanonicalGrad_eq_zero_eqs hW hgrad).2
  have hterm1 : ⟪Aᵀ * W, Wᵀ * Q⟫_ℝ = ⟪A, Q⟫_ℝ := by
    conv_rhs => rw [hA1]
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hterm2 : ⟪Aᵀ * W, Qᵀ * W⟫_ℝ = ⟪A, Q⟫_ℝ := by
    have htr1 : ⟪Aᵀ * W, Qᵀ * W⟫_ℝ = (Wᵀ * Q * Aᵀ * W).trace := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.trace_transpose, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    have htr2 : ⟪A, Q⟫_ℝ = (Wᵀ * Q * Aᵀ * W).trace := by
      conv_lhs => rw [hA2]
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.trace_mul_comm Aᵀ, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.trace_mul_comm W]
    rw [htr1, htr2]
  have hterm3 : ⟪Aᵀ * W, (1 : Matrix (Fin K) (Fin K) ℝ)⟫_ℝ = ⟪A, W⟫_ℝ := by
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_one]
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hexp : (Q - W)ᵀ * (Q - W) = (2 : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) - Qᵀ * W - Wᵀ * Q := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQtQ, hWtW,
      two_smul]
    abel
  have hinner : ⟪Aᵀ * W, (Q - W)ᵀ * (Q - W)⟫_ℝ = -2 * ⟪A, Q - W⟫_ℝ := by
    rw [hexp, inner_sub_right, inner_sub_right, frobenius_real_inner_smul_right,
      hterm3, hterm2, hterm1, inner_sub_right]
    ring
  rw [hinner, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  ring

/-- **Theorem 3 (`thm:KL-LO-OC`)**: Linear optimization over the Stiefel manifold `(LO-OC)`
admits uniform KL constants `ε_g ∈ (0, 1)` and `η_g > 0` with exponent `1 / 2` across all
limiting critical points `Q_* ∈ {Q ∈ St(d, K) | 0 ∈ ∂g(Q)}`. -/
theorem kl_loocObj {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) :
    ∃ ε_g ∈ Set.Ioo (0 : ℝ) 1, ∃ η_g > (0 : ℝ),
      ∀ Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K),
        ∀ Q_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K),
          0 ∈ VariationalAnalysis.limitingSubdiff (loocObj A) Q_star →
            ‖Q - Q_star‖ ≤ ε_g →
              η_g * |(loocObj A Q).toReal - (loocObj A Q_star).toReal| ^ (1 / 2 : ℝ) ≤
                Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) := by
  obtain ⟨hr_d, hr_K, U_A, V_A, a, hU, hV, hanti, ha_pos, hA⟩ := exists_fullSVD_blockDiagA A
  by_cases hr0 : A.rank = 0
  · have hblk0 : blockDiagA hr_d hr_K a = 0 := by
      ext i j
      simp [blockDiagA_apply, hr0]
    have hA0 : A = 0 := by rw [hA, hblk0, Matrix.mul_zero, Matrix.zero_mul]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one,
      fun Q hQ Q_star hQ_star _ _ ↦ ?_⟩
    rw [loocObj_toReal_of_mem A hQ, loocObj_toReal_of_mem A hQ_star, hA0, inner_zero_left,
      inner_zero_left, sub_self, abs_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact Metric.infDist_nonneg
  · have hr1 : 1 ≤ A.rank := Nat.one_le_iff_ne_zero.mpr hr0
    obtain ⟨P, hP⟩ := exists_singValPartition hr1 a hanti ha_pos
    have hA_norm_pos : 0 < ‖A‖ := by
      have hconj : U_Aᵀ * A * V_A = blockDiagA hr_d hr_K a := by
        have hUU : U_Aᵀ * U_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
        have hVV : V_Aᵀ * V_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hV
        calc U_Aᵀ * A * V_A =
              U_Aᵀ * (U_A * blockDiagA hr_d hr_K a * V_Aᵀ) * V_A := by
                conv_lhs => rw [hA]
          _ = (U_Aᵀ * U_A) * blockDiagA hr_d hr_K a * (V_Aᵀ * V_A) := by
              simp only [Matrix.mul_assoc]
          _ = blockDiagA hr_d hr_K a := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
      have hnorm_eq : ‖blockDiagA hr_d hr_K a‖ = ‖A‖ := by
        rw [← hconj, frobenius_norm_orthogonal_conj hU hV]
      have hne0 : blockDiagA hr_d hr_K a ≠ 0 := fun hzero ↦ by
        have h00 := congrArg (fun M : Matrix _ _ ℝ ↦
          M (Fin.castLE hr_d ⟨0, hr1⟩) (Fin.castLE hr_K ⟨0, hr1⟩)) hzero
        have h01 : ∀ h : 0 < A.rank, a ⟨0, h⟩ = 0 := by simpa [blockDiagA_apply] using h00
        exact (ha_pos ⟨0, hr1⟩).ne' (h01 hr1)
      exact hnorm_eq ▸ norm_pos_iff.mpr hne0
    let c₀ : ℝ := 2 * ebKappa P ^ 2 * ‖A‖
    have hc₀_pos : 0 < c₀ := mul_pos (mul_pos two_pos (pow_pos (ebKappa_pos P) 2)) hA_norm_pos
    let η_g : ℝ := (Real.sqrt c₀)⁻¹
    have hη_pos : 0 < η_g := inv_pos.2 (Real.sqrt_pos.2 hc₀_pos)
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, η_g, hη_pos,
      fun Q hQ Q_star hQ_star hQ_star_crit hnorm_le ↦ ?_⟩
    have hKd : K ≤ d := by
      simpa [Fintype.card_fin] using (Matrix.mem_stiefelMatrixSet_iff.mp hQ).card_le
    let Φ : Matrix (Fin d) (Fin K) ℝ → Matrix (Fin d) (Fin K) ℝ := fun W ↦ U_A * W * V_Aᵀ
    have hΦ_cont : Continuous Φ :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    let qVec : (Fin A.rank → Bool) → (Fin A.rank → ℝ) := fun b j ↦ if b j then 1 else -1
    have hqVec : ∀ b j, qVec b j = 1 ∨ qVec b j = -1 := fun b j ↦ by
      by_cases hb : b j <;> simp [qVec, hb]
    let critSet : Set (Matrix (Fin d) (Fin K) ℝ) :=
      ⋃ b : Fin A.rank → Bool, Φ '' critBlockSet P hr_d hr_K (qVec b)
    have hcrit_iff : ∀ W : Matrix (Fin d) (Fin K) ℝ,
        0 ∈ VariationalAnalysis.limitingSubdiff (loocObj A) W ↔ W ∈ critSet := by
      intro W
      rw [zero_mem_limitingSubdiff_loocObj_iff]
      have hU' : U_A * U_Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
      have hV' : V_A * V_Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin K) ℝ).mp hV
      have hinv : Φ (U_Aᵀ * W * V_A) = W := by
        calc U_A * (U_Aᵀ * W * V_A) * V_Aᵀ = (U_A * U_Aᵀ) * W * (V_A * V_Aᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = W := by rw [hU', hV', Matrix.one_mul, Matrix.mul_one]
      have hst : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ↔
          U_Aᵀ * W * V_A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) :=
        (orthogonal_conj_mem_stiefelMatrixSet_iff hU hV W).symm
      have hgr : Matrix.stiefelCanonicalGrad W A = 0 ↔
          Matrix.stiefelCanonicalGrad (U_Aᵀ * W * V_A) (blockDiagA hr_d hr_K a) = 0 := by
        conv_lhs => rw [hA]
        exact (stiefelCanonicalGrad_orthogonal_conj_eq_zero_iff hU hV _ W).symm
      rw [hst, hgr, crit_looc_blockDiag_iff P hr_d hr_K hP]
      constructor
      · rintro ⟨q, hq, hmem⟩
        let b : Fin A.rank → Bool := fun j ↦ decide (q j = 1)
        have hqb : qVec b = q := funext fun j ↦ by
          rcases hq j with h1 | h1
          · simp [qVec, b, h1]
          · simp [qVec, b, h1]; norm_num
        refine Set.mem_iUnion.2 ⟨b, U_Aᵀ * W * V_A, hqb ▸ hmem, hinv⟩
      · intro hW
        rcases Set.mem_iUnion.1 hW with ⟨b, W₀, hW₀, rfl⟩
        have hconj : U_Aᵀ * Φ W₀ * V_A = W₀ := by
          have hUU : U_Aᵀ * U_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
          have hVV : V_Aᵀ * V_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hV
          calc U_Aᵀ * (U_A * W₀ * V_Aᵀ) * V_A =
                (U_Aᵀ * U_A) * W₀ * (V_Aᵀ * V_A) := by simp only [Matrix.mul_assoc]
            _ = W₀ := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
        rw [hconj]
        exact ⟨qVec b, hqVec b, hW₀⟩
    have hcrit_comp : IsCompact critSet :=
      isCompact_iUnion fun b ↦ (isCompact_critBlockSet P hr_d hr_K (qVec b)).image hΦ_cont
    obtain ⟨W_tilde, hW_tilde_crit, hW_tilde_dist⟩ :=
      hcrit_comp.exists_infDist_eq_dist ⟨Q_star, (hcrit_iff Q_star).1 hQ_star_crit⟩ Q
    have hQW_tilde_le : ‖Q - W_tilde‖ ≤ 1 / 2 := by
      have h1 : ‖Q - W_tilde‖ = Metric.infDist Q critSet := by
        rw [← dist_eq_norm, ← hW_tilde_dist]
      have h2 : Metric.infDist Q critSet ≤ ‖Q - Q_star‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem ((hcrit_iff Q_star).1 hQ_star_crit)
      exact (h1 ▸ h2).trans hnorm_le
    rcases Set.mem_iUnion.1 ((hcrit_iff Q_star).1 hQ_star_crit) with
      ⟨b_star, Q_star₀, hQ_star₀, hΦ_Q_star⟩
    rcases Set.mem_iUnion.1 hW_tilde_crit with ⟨b_tilde, W₀, hW₀, hΦ_W_tilde⟩
    have hsame_comp : critBlockSet P hr_d hr_K (qVec b_star) =
        critBlockSet P hr_d hr_K (qVec b_tilde) := by
      rcases critBlockSet_eq_or_disjoint_dist_ge_two P hr_d hr_K (hqVec b_star) (hqVec b_tilde)
        with heq | ⟨_, hsep⟩
      · exact heq
      · exfalso
        have h2 : 2 ≤ ‖Q_star₀ - W₀‖ := hsep Q_star₀ hQ_star₀ W₀ hW₀
        have hnorm_eq : ‖Q_star - W_tilde‖ = ‖Q_star₀ - W₀‖ := by
          have hUU : U_Aᵀ * U_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
          have hVV : V_Aᵀ * V_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hV
          have hc : ∀ M, U_Aᵀ * Φ M * V_A = M := fun M ↦ by
            calc U_Aᵀ * (U_A * M * V_Aᵀ) * V_A =
                  (U_Aᵀ * U_A) * M * (V_Aᵀ * V_A) := by simp only [Matrix.mul_assoc]
              _ = M := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
          rw [← frobenius_norm_sub_orthogonal_conj hU hV Q_star W_tilde,
            ← hΦ_Q_star, ← hΦ_W_tilde, hc Q_star₀, hc W₀]
        have htri : ‖Q_star - W_tilde‖ ≤ ‖Q - Q_star‖ + ‖Q - W_tilde‖ := by
          calc ‖Q_star - W_tilde‖ = ‖(Q_star - Q) + (Q - W_tilde)‖ := by abel_nf
            _ ≤ ‖Q_star - Q‖ + ‖Q - W_tilde‖ := norm_add_le _ _
            _ = ‖Q - Q_star‖ + ‖Q - W_tilde‖ := by rw [norm_sub_rev]
        linarith
    have hQ_star_in_tilde : Q_star₀ ∈ critBlockSet P hr_d hr_K (qVec b_tilde) :=
      hsame_comp ▸ hQ_star₀
    have hdist_lt : Metric.infDist Q (Φ '' critBlockSet P hr_d hr_K (qVec b_tilde)) < 1 := by
      have hle :
          Metric.infDist Q (Φ '' critBlockSet P hr_d hr_K (qVec b_tilde)) ≤ ‖Q - W_tilde‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem ⟨W₀, hW₀, hΦ_W_tilde⟩
      linarith
    obtain ⟨W_opt, hW_opt_mem, _, hW_opt_eb⟩ :=
      looc_local_error_bound hr_d hr_K hU hV hP hA (hqVec b_tilde) hQ hdist_lt
    rcases hW_opt_mem with ⟨W_opt₀, hW_opt₀, hΦ_W_opt⟩
    have hW_opt_crit : 0 ∈ VariationalAnalysis.limitingSubdiff (loocObj A) W_opt := by
      rw [hcrit_iff]
      exact Set.mem_iUnion.2 ⟨b_tilde, W_opt₀, hW_opt₀, hΦ_W_opt⟩
    obtain ⟨hW_opt_st, hW_opt_grad⟩ := (zero_mem_limitingSubdiff_loocObj_iff A W_opt).1 hW_opt_crit
    have hg_eq : loocObj A Q_star = loocObj A W_opt := by
      rw [← hΦ_Q_star, ← hΦ_W_opt]
      change loocObj A (Φ Q_star₀) = loocObj A (Φ W_opt₀)
      rw [hA, loocObj_orthogonal_conj hU hV, loocObj_orthogonal_conj hU hV]
      have hinv1 : U_Aᵀ * Φ Q_star₀ * V_A = Q_star₀ := by
        have hUU : U_Aᵀ * U_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
        have hVV : V_Aᵀ * V_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hV
        calc U_Aᵀ * (U_A * Q_star₀ * V_Aᵀ) * V_A =
              (U_Aᵀ * U_A) * Q_star₀ * (V_Aᵀ * V_A) := by simp only [Matrix.mul_assoc]
          _ = Q_star₀ := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
      have hinv2 : U_Aᵀ * Φ W_opt₀ * V_A = W_opt₀ := by
        have hUU : U_Aᵀ * U_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
        have hVV : V_Aᵀ * V_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hV
        calc U_Aᵀ * (U_A * W_opt₀ * V_Aᵀ) * V_A =
              (U_Aᵀ * U_A) * W_opt₀ * (V_Aᵀ * V_A) := by simp only [Matrix.mul_assoc]
          _ = W_opt₀ := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
      rw [hinv1, hinv2]
      exact loocObj_const_on_critBlockSet hP (hqVec b_tilde) hQ_star_in_tilde hW_opt₀
    have hval_diff : |(loocObj A Q).toReal - (loocObj A Q_star).toReal| =
        |⟪A, Q - W_opt⟫_ℝ| := by
      rw [hg_eq, loocObj_toReal_of_mem A hQ, loocObj_toReal_of_mem A hW_opt_st, inner_sub_right]
    have hAW_norm : ‖Aᵀ * W_opt‖ ≤ ‖A‖ := by
      have hspec : Matrix.spectralNorm W_opt ≤ 1 :=
        (Matrix.mem_stiefelMatrixSet_iff.mp hW_opt_st).spectralNorm_le_one
      calc ‖Aᵀ * W_opt‖ = ‖(Aᵀ * W_opt)ᵀ‖ := (frobenius_norm_transpose _).symm
        _ = ‖W_optᵀ * A‖ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ ≤ Matrix.spectralNorm W_optᵀ * ‖A‖ :=
            Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _
        _ = Matrix.spectralNorm W_opt * ‖A‖ := by rw [Matrix.spectralNorm_transpose]
        _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hspec (norm_nonneg _)
        _ = ‖A‖ := one_mul _
    have hQdiff_sq : ‖(Q - W_opt)ᵀ * (Q - W_opt)‖ ≤ ‖Q - W_opt‖ ^ 2 := by
      calc ‖(Q - W_opt)ᵀ * (Q - W_opt)‖ ≤ ‖(Q - W_opt)ᵀ‖ * ‖Q - W_opt‖ :=
            Matrix.frobenius_norm_mul _ _
        _ = ‖Q - W_opt‖ ^ 2 := by rw [frobenius_norm_transpose, sq]
    have hinf_half := loocObj_half_canonicalGrad_le_infDist A hQ
    have hgrad_le_inf : ‖Matrix.stiefelCanonicalGrad Q A‖ ≤
        2 * Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) := by linarith
    have hsq_bound : |(loocObj A Q).toReal - (loocObj A Q_star).toReal| ≤
        c₀ * Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) ^ 2 := by
      rw [hval_diff, looc_quadratic_error_identity hQ hW_opt_st hW_opt_grad]
      calc (1 / 2 : ℝ) * |⟪Aᵀ * W_opt, (Q - W_opt)ᵀ * (Q - W_opt)⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (‖Aᵀ * W_opt‖ * ‖(Q - W_opt)ᵀ * (Q - W_opt)‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ (1 / 2 : ℝ) * (‖A‖ * ‖Q - W_opt‖ ^ 2) := by gcongr
        _ ≤ (1 / 2 : ℝ) * (‖A‖ * (ebKappa P * ‖Matrix.stiefelCanonicalGrad Q A‖) ^ 2) := by
            have hkb_nn : 0 ≤ ebKappa P := (ebKappa_pos P).le
            gcongr
        _ ≤ (1 / 2 : ℝ) * (‖A‖ * (ebKappa P *
              (2 * Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q))) ^ 2) := by
            have hkb_nn : 0 ≤ ebKappa P := (ebKappa_pos P).le
            gcongr
        _ = c₀ * Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) ^ 2 := by
            dsimp only [c₀]; ring
    rw [← Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt |(loocObj A Q).toReal - (loocObj A Q_star).toReal| ≤
        Real.sqrt c₀ * Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) := by
      calc Real.sqrt |(loocObj A Q).toReal - (loocObj A Q_star).toReal|
          ≤ Real.sqrt (c₀ *
              Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) ^ 2) :=
            Real.sqrt_le_sqrt hsq_bound
        _ = Real.sqrt c₀ * Real.sqrt
              (Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) ^ 2) :=
            Real.sqrt_mul hc₀_pos.le _
        _ = Real.sqrt c₀ *
              Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) := by
            rw [Real.sqrt_sq Metric.infDist_nonneg]
    calc η_g * Real.sqrt |(loocObj A Q).toReal - (loocObj A Q_star).toReal|
        ≤ η_g * (Real.sqrt c₀ *
            Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q)) :=
          mul_le_mul_of_nonneg_left hsqrt_le hη_pos.le
      _ = Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) := by
          dsimp only [η_g]
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hc₀_pos).ne', one_mul]

/-- Every point `Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)` satisfies
`VariationalAnalysis.HasTwoSidedLojasiewiczAt (loocObj A) Q (1 / 2)`. -/
theorem hasTwoSidedLojasiewiczAt_loocObj {d K : ℕ} (A Q : Matrix (Fin d) (Fin K) ℝ)
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    VariationalAnalysis.HasTwoSidedLojasiewiczAt (loocObj A) Q (1 / 2) := by
  by_cases h0 : (0 : Matrix (Fin d) (Fin K) ℝ →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (loocObj A) Q
  · obtain ⟨ε_g, ⟨hε_pos, _⟩, η_g, hη_pos, hkl⟩ := kl_loocObj A
    rw [VariationalAnalysis.hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, loocObj_ne_bot A Q, (loocObj_ne_top_iff A Q).2 hQ,
      Metric.closedBall Q ε_g, Metric.closedBall_mem_nhds Q hε_pos, 1, zero_lt_one, η_g, hη_pos,
      fun y hy _ hytop _ _ ξ hξ ↦ ?_⟩
    have hy_st : y ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) := (loocObj_ne_top_iff A y).1 hytop
    have hnorm : ‖y - Q‖ ≤ ε_g := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hinf := hkl y hy_st Q hQ h0 hnorm
    have hle_norm : Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) y) ≤ ‖ξ‖ := by
      have hdist := Metric.infDist_le_dist_of_mem (x := 0) hξ
      rwa [dist_zero_left] at hdist
    exact hinf.trans hle_norm
  · exact VariationalAnalysis.hasTwoSidedLojasiewiczAt_of_zero_notMem_limitingSubdiff
      (loocObj_ne_bot A Q) ((loocObj_ne_top_iff A Q).2 hQ) h0 ⟨by norm_num, by norm_num⟩

end Papers.arxiv_2107_07107
