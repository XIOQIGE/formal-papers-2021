module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Motta, "Joint Mean-Vector and
   Var-Matrix estimation for Locally Stationary VAR(1) processes", arXiv:2104.11358 (v1),
   https://arxiv.org/abs/2104.11358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11358.BlockInverse
public import Papers.arxiv_2104_11358.Defs

/-!
# Local-Constant Weighted Least Squares Estimation (Proposition 1)

This module formalizes Proposition 1 (``) and Appendix A (``)
of Motta (`arXiv:2104.11358v1`).

## Main declarations

* `Papers.arxiv_2104_11358.localConstWlsLoss_eq_trace`: matrix trace representation
  (``) of the local-constant weighted least squares objective.
* `Papers.arxiv_2104_11358.localConstRegEst_isMinOn` and
  `Papers.arxiv_2104_11358.localConstWlsLoss_eq_min_iff`: global optimality and uniqueness of
  `B̂(u) = (X_1ᵀ K_T(u) Z_0)(Z_0ᵀ K_T(u) Z_0)⁻¹` (``).
* `Papers.arxiv_2104_11358.weightedRegEst_eq_augRegMatrix`: general block decomposition
  of `(X_1ᵀ W Z_0)(Z_0ᵀ W Z_0)⁻¹` into `[m_W | A_W]` for any `T × T` weight matrix `W`.
* `Papers.arxiv_2104_11358.localConstLagMean_eq_sum`,
  `Papers.arxiv_2104_11358.localConstLeadMean_eq_sum`,
  `Papers.arxiv_2104_11358.localConstLagCov_eq_centered`,
  `Papers.arxiv_2104_11358.localConstLagCov_eq_sum`,
  `Papers.arxiv_2104_11358.localConstCrossCov_eq_centered`, and
  `Papers.arxiv_2104_11358.localConstCrossCov_eq_sum`: equivalence of the matrix, centered-design,
  and outer-product sum formulas in Equations (``)–(``).
* `Papers.arxiv_2104_11358.prop_localco`: Proposition 1, showing that `B̂(u)` uniquely minimizes
  the local-constant WLS objective and decomposes into `[m̂(u) | Â(u)]` with
  `Â(u) = Ĝ(u, 1) Ĝ(u, 0)⁻¹` and `m̂(u) = μ̂_1(u) - Â(u) μ̂_0(u)`.

## Source correspondence

* Section 3, Proposition 1 (``), Equations (``), (``),
  (``), (``), (``), (``), (``).
* Appendix A (``), Equations (``), (``), and block
  derivations on lines 53–168.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_11358

open scoped Matrix

private lemma sum_unit (f : Unit → ℝ) : ∑ u : Unit, f u = f () :=
  Fintype.sum_unique f

private lemma unit_matrix_inv_apply (M : Matrix Unit Unit ℝ) :
    M⁻¹ () () = (M () ())⁻¹ := by
  by_cases h : M () () = 0
  · have hM : M = 0 := by
      ext ⟨⟩ ⟨⟩
      exact h
    simp [hM]
  · have hdet : IsUnit M.det := by
      simpa only [Matrix.det_unique] using Ne.isUnit h
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) ()) ()
    simp only [Matrix.mul_apply, sum_unit, Matrix.one_apply_eq] at hmul
    exact eq_inv_of_mul_eq_one_right hmul

private lemma unit_matrix_eq_smul_one (M : Matrix Unit Unit ℝ) :
    M = M () () • (1 : Matrix Unit Unit ℝ) := by
  ext ⟨⟩ ⟨⟩
  simp

private lemma trace_mul_gram_diag_mul_transpose_eq_sum {T : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (Z : Matrix (Fin T) κ ℝ) (w : Fin T → ℝ) (Δ : Matrix ι κ ℝ) :
    Matrix.trace (Δ * (Zᵀ * Matrix.diagonal w * Z) * Δᵀ) =
      ∑ t : Fin T, w t * ∑ i : ι, ((Δ * Zᵀ) i t) ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm : ∀ (i : ι) (t : Fin T),
      (∑ x : κ, ∑ x_1 : κ, Δ i x_1 * (Z t x_1 * w t * Z t x) * Δ i x) =
        w t * ((Δ * Zᵀ) i t) ^ 2 := by
    intro i t
    have h1 : (∑ x : κ, Δ i x * Z t x) = (Δ * Zᵀ) i t := by
      simp [Matrix.mul_apply]
    calc (∑ x : κ, ∑ y : κ, Δ i y * (Z t y * w t * Z t x) * Δ i x)
        = ∑ x : κ, (∑ y : κ, Δ i y * Z t y) * (w t * (Δ i x * Z t x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          ring
      _ = w t * ((Δ * Zᵀ) i t) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, h1, sq]
          ring
  have hinner : ∀ i : ι,
      (∑ x : κ, (∑ x_1 : κ, Δ i x_1 * ∑ t : Fin T, Z t x_1 * w t * Z t x) * Δ i x) =
        ∑ t : Fin T, w t * ((Δ * Zᵀ) i t) ^ 2 := by
    intro i
    calc (∑ x : κ, (∑ x_1 : κ, Δ i x_1 * ∑ t : Fin T, Z t x_1 * w t * Z t x) * Δ i x)
        = ∑ x : κ, ∑ t : Fin T, ∑ x_1 : κ, Δ i x_1 * (Z t x_1 * w t * Z t x) * Δ i x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ t : Fin T, ∑ x : κ, ∑ x_1 : κ, Δ i x_1 * (Z t x_1 * w t * Z t x) * Δ i x :=
          Finset.sum_comm
      _ = ∑ t : Fin T, w t * ((Δ * Zᵀ) i t) ^ 2 :=
          Finset.sum_congr rfl fun t _ ↦ hterm i t
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

section MatrixTraceAndOptimality

/-- Matrix trace identity (``) for the local-constant WLS objective:
`∑_{t=1}^T ‖X_t - B Z_t‖^2 K_h(t/T - u) = tr((X_1 - Z_0 Bᵀ)ᵀ K_T(u) (X_1 - Z_0 Bᵀ))`. -/
theorem localConstWlsLoss_eq_trace {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) (B : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) :
    localConstWlsLoss X K h u B =
      Matrix.trace
        ((leadDesignMatrix X - augDesignMatrix X * Bᵀ)ᵀ * kernelWeightDiag T K h u *
          (leadDesignMatrix X - augDesignMatrix X * Bᵀ)) := by
  rw [localConstWlsLoss_def, Matrix.trace]
  have hrow : ∀ (t : Fin T) (i : Fin r),
      (augDesignMatrix X * Bᵀ) t i = (B *ᵥ augLagVec (X t.castSucc)) i := by
    intro t i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, sum_unit, augDesignMatrix_apply_inl,
      augDesignMatrix_apply_inr, augLagVec_inl, augLagVec_inr]
    simp_rw [mul_comm (X t.castSucc _)]
    ring
  have hdiag : ∀ i : Fin r,
      ((leadDesignMatrix X - augDesignMatrix X * Bᵀ)ᵀ * kernelWeightDiag T K h u *
        (leadDesignMatrix X - augDesignMatrix X * Bᵀ)).diag i =
      ∑ t : Fin T,
        (X t.succ i - (B *ᵥ augLagVec (X t.castSucc)) i) ^ 2 *
          scaledKernel K h (rescaledTime T t - u) := by
    intro i
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      leadDesignMatrix_apply, kernelWeightDiag_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hrow]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  simp_rw [hdiag]
  rw [Finset.sum_comm (f := fun (i : Fin r) (t : Fin T) ↦
    (X t.succ i - (B *ᵥ augLagVec (X t.castSucc)) i) ^ 2 *
      scaledKernel K h (rescaledTime T t - u))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_mul]

/-- Quadratic completion-of-squares expansion of the weighted least squares trace objective
around any solution `B₀` of the normal equations `B₀ (Zᵀ W Z) = Yᵀ W Z` for symmetric `W`. -/
theorem trace_weighted_sq_eq_add {T : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : Matrix (Fin T) ι ℝ) (Z : Matrix (Fin T) κ ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) (hW : Wᵀ = W)
    {B₀ : Matrix ι κ ℝ} (hB₀G : B₀ * (Zᵀ * W * Z) = Yᵀ * W * Z)
    (B : Matrix ι κ ℝ) :
    Matrix.trace ((Y - Z * Bᵀ)ᵀ * W * (Y - Z * Bᵀ)) =
      Matrix.trace ((Y - Z * B₀ᵀ)ᵀ * W * (Y - Z * B₀ᵀ)) +
        Matrix.trace ((B - B₀) * (Zᵀ * W * Z) * (B - B₀)ᵀ) := by
  set G : Matrix κ κ ℝ := Zᵀ * W * Z
  set R₀ : Matrix (Fin T) ι ℝ := Y - Z * B₀ᵀ
  set Δ : Matrix ι κ ℝ := B - B₀
  have hGT : Gᵀ = G := by
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose, hW, Matrix.mul_assoc]
  have hGB₀T : G * B₀ᵀ = Zᵀ * W * Y := by
    have h1 := congrArg Matrix.transpose hB₀G
    simp only [Matrix.transpose_mul, hGT, hW, Matrix.transpose_transpose, Matrix.mul_assoc] at h1
    simpa only [Matrix.mul_assoc] using h1
  have hZWR₀ : Zᵀ * W * R₀ = 0 := by
    dsimp [R₀]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (Zᵀ * W) Z B₀ᵀ]
    change Zᵀ * W * Y - G * B₀ᵀ = 0
    rw [hGB₀T, sub_self]
  have hR₀WZ : R₀ᵀ * W * Z = 0 := by
    have h1 := congrArg Matrix.transpose hZWR₀
    simp only [Matrix.transpose_mul, hW, Matrix.transpose_transpose, Matrix.transpose_zero,
      Matrix.mul_assoc] at h1
    simpa only [Matrix.mul_assoc] using h1
  have hsplit : Y - Z * Bᵀ = R₀ - Z * Δᵀ := by
    dsimp [R₀, Δ]
    rw [Matrix.transpose_sub, Matrix.mul_sub, sub_sub_sub_cancel_right]
  rw [hsplit]
  have hexp : (R₀ - Z * Δᵀ)ᵀ * W * (R₀ - Z * Δᵀ) =
      R₀ᵀ * W * R₀ - (Z * Δᵀ)ᵀ * W * R₀ - R₀ᵀ * W * (Z * Δᵀ) +
        (Z * Δᵀ)ᵀ * W * (Z * Δᵀ) := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  have hcross1 : Matrix.trace ((Z * Δᵀ)ᵀ * W * R₀) = 0 := by
    have h1 : (Z * Δᵀ)ᵀ * W * R₀ = Δ * (Zᵀ * W * R₀) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1, hZWR₀, Matrix.mul_zero, Matrix.trace_zero]
  have hcross2 : Matrix.trace (R₀ᵀ * W * (Z * Δᵀ)) = 0 := by
    have h2 : R₀ᵀ * W * (Z * Δᵀ) = (R₀ᵀ * W * Z) * Δᵀ := by
      simp only [Matrix.mul_assoc]
    rw [h2, hR₀WZ, Matrix.zero_mul, Matrix.trace_zero]
  have hquad : (Z * Δᵀ)ᵀ * W * (Z * Δᵀ) = Δ * G * Δᵀ := by
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hcross1, hcross2, hquad]
  ring

/-- Nonnegativity of the quadratic form `tr(Δ (Zᵀ diag(w) Z) Δᵀ)` when `w t ≥ 0`. -/
theorem trace_mul_gram_diag_mul_transpose_nonneg {T : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (Z : Matrix (Fin T) κ ℝ) (w : Fin T → ℝ) (hw : ∀ t : Fin T, 0 ≤ w t)
    (Δ : Matrix ι κ ℝ) :
    0 ≤ Matrix.trace (Δ * (Zᵀ * Matrix.diagonal w * Z) * Δᵀ) := by
  rw [trace_mul_gram_diag_mul_transpose_eq_sum]
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw t) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Definiteness of `tr(Δ (Zᵀ diag(w) Z) Δᵀ)` when `w t ≥ 0` and `Zᵀ diag(w) Z` is nonsingular. -/
theorem eq_zero_of_trace_mul_gram_diag_mul_transpose_eq_zero {T : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Z : Matrix (Fin T) κ ℝ) (w : Fin T → ℝ) (hw : ∀ t : Fin T, 0 ≤ w t)
    (hG : IsUnit (Zᵀ * Matrix.diagonal w * Z).det) (Δ : Matrix ι κ ℝ)
    (htr : Matrix.trace (Δ * (Zᵀ * Matrix.diagonal w * Z) * Δᵀ) = 0) :
    Δ = 0 := by
  rw [trace_mul_gram_diag_mul_transpose_eq_sum] at htr
  have hterm : ∀ t ∈ Finset.univ, w t * ∑ i : ι, ((Δ * Zᵀ) i t) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
      mul_nonneg (hw t) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp htr
  have hDZ : Δ * Zᵀ * Matrix.diagonal w = 0 := by
    ext i t
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]
    have ht0 := hterm t (Finset.mem_univ t)
    rcases mul_eq_zero.mp ht0 with hwt | hsum0
    · simp [hwt]
    · have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ((Δ * Zᵀ) j t)).mp
        hsum0 i (Finset.mem_univ i)
      have hsq0 : (Δ * Zᵀ) i t = 0 := sq_eq_zero_iff.mp hi0
      simp only [Matrix.mul_apply] at hsq0
      rw [hsq0, zero_mul]
  have hΔG : Δ * (Zᵀ * Matrix.diagonal w * Z) = 0 := by
    calc Δ * (Zᵀ * Matrix.diagonal w * Z) = (Δ * Zᵀ * Matrix.diagonal w) * Z := by
          simp only [Matrix.mul_assoc]
      _ = (0 : Matrix ι (Fin T) ℝ) * Z := by rw [hDZ]
      _ = 0 := Matrix.zero_mul Z
  calc Δ = Δ * ((Zᵀ * Matrix.diagonal w * Z) * (Zᵀ * Matrix.diagonal w * Z)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hG, Matrix.mul_one]
    _ = (Δ * (Zᵀ * Matrix.diagonal w * Z)) * (Zᵀ * Matrix.diagonal w * Z)⁻¹ := by
        rw [← Matrix.mul_assoc Δ]
    _ = 0 := by rw [hΔG, Matrix.zero_mul]

/-- Normal equation satisfied by `weightedRegEst X W` whenever `Z_0ᵀ W Z_0` is nonsingular. -/
theorem weightedRegEst_mul_gram {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ)
    (hG : IsUnit ((augDesignMatrix X)ᵀ * W * augDesignMatrix X).det) :
    weightedRegEst X W * ((augDesignMatrix X)ᵀ * W * augDesignMatrix X) =
      (leadDesignMatrix X)ᵀ * W * augDesignMatrix X := by
  rw [weightedRegEst_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]

/-- `B̂(u)` globally minimizes the local-constant WLS loss (``) whenever the kernel
weights are nonnegative and `Z_0ᵀ K_T(u) Z_0` is nonsingular. -/
theorem localConstRegEst_isMinOn {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hw : ∀ t : Fin T, 0 ≤ scaledKernel K h (rescaledTime T t - u))
    (hG : IsUnit ((augDesignMatrix X)ᵀ * kernelWeightDiag T K h u * augDesignMatrix X).det)
    (B : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) :
    localConstWlsLoss X K h u (localConstRegEst X K h u) ≤ localConstWlsLoss X K h u B := by
  set B₀ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ := localConstRegEst X K h u
  set Y : Matrix (Fin T) (Fin r) ℝ := leadDesignMatrix X
  set Z : Matrix (Fin T) (Unit ⊕ Fin r) ℝ := augDesignMatrix X
  set Kmat : Matrix (Fin T) (Fin T) ℝ := kernelWeightDiag T K h u
  have hsym : Kmatᵀ = Kmat := by
    simp [Kmat, kernelWeightDiag_def]
  have hnorm : B₀ * (Zᵀ * Kmat * Z) = Yᵀ * Kmat * Z := by
    dsimp [B₀, Y, Z, Kmat]
    rw [localConstRegEst_def]
    exact weightedRegEst_mul_gram X (kernelWeightDiag T K h u) hG
  have hquad := trace_weighted_sq_eq_add Y Z Kmat hsym hnorm B
  rw [localConstWlsLoss_eq_trace, localConstWlsLoss_eq_trace]
  change Matrix.trace ((Y - Z * B₀ᵀ)ᵀ * Kmat * (Y - Z * B₀ᵀ)) ≤
    Matrix.trace ((Y - Z * Bᵀ)ᵀ * Kmat * (Y - Z * Bᵀ))
  rw [hquad]
  have hKdiag : Kmat = Matrix.diagonal fun t ↦ scaledKernel K h (rescaledTime T t - u) :=
    kernelWeightDiag_def T K h u
  rw [hKdiag]
  exact le_add_of_nonneg_right (trace_mul_gram_diag_mul_transpose_nonneg Z
    (fun t ↦ scaledKernel K h (rescaledTime T t - u)) hw (B - B₀))

/-- Uniqueness of the global minimizer `B̂(u)` of the local-constant WLS loss. -/
theorem localConstWlsLoss_eq_min_iff {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hw : ∀ t : Fin T, 0 ≤ scaledKernel K h (rescaledTime T t - u))
    (hG : IsUnit ((augDesignMatrix X)ᵀ * kernelWeightDiag T K h u * augDesignMatrix X).det)
    (B : Matrix (Fin r) (Unit ⊕ Fin r) ℝ) :
    localConstWlsLoss X K h u B = localConstWlsLoss X K h u (localConstRegEst X K h u) ↔
      B = localConstRegEst X K h u := by
  constructor
  · intro heq
    set B₀ : Matrix (Fin r) (Unit ⊕ Fin r) ℝ := localConstRegEst X K h u
    set Y : Matrix (Fin T) (Fin r) ℝ := leadDesignMatrix X
    set Z : Matrix (Fin T) (Unit ⊕ Fin r) ℝ := augDesignMatrix X
    set Kmat : Matrix (Fin T) (Fin T) ℝ := kernelWeightDiag T K h u
    have hsym : Kmatᵀ = Kmat := by
      simp [Kmat, kernelWeightDiag_def]
    have hnorm : B₀ * (Zᵀ * Kmat * Z) = Yᵀ * Kmat * Z := by
      dsimp [B₀, Y, Z, Kmat]
      rw [localConstRegEst_def]
      exact weightedRegEst_mul_gram X (kernelWeightDiag T K h u) hG
    have hquad := trace_weighted_sq_eq_add Y Z Kmat hsym hnorm B
    rw [localConstWlsLoss_eq_trace, localConstWlsLoss_eq_trace] at heq
    change Matrix.trace ((Y - Z * Bᵀ)ᵀ * Kmat * (Y - Z * Bᵀ)) =
      Matrix.trace ((Y - Z * B₀ᵀ)ᵀ * Kmat * (Y - Z * B₀ᵀ)) at heq
    have htr0 : Matrix.trace ((B - B₀) * (Zᵀ * Kmat * Z) * (B - B₀)ᵀ) = 0 := by
      linarith
    have hKdiag : Kmat = Matrix.diagonal fun t ↦ scaledKernel K h (rescaledTime T t - u) :=
      kernelWeightDiag_def T K h u
    have hGdiag : IsUnit
        (Zᵀ * Matrix.diagonal (fun t ↦ scaledKernel K h (rescaledTime T t - u)) * Z).det := by
      simpa only [← hKdiag] using hG
    rw [hKdiag] at htr0
    exact sub_eq_zero.mp (eq_zero_of_trace_mul_gram_diag_mul_transpose_eq_zero
      Z (fun t ↦ scaledKernel K h (rescaledTime T t - u)) hw hGdiag (B - B₀) htr0)
  · rintro rfl
    rfl

end MatrixTraceAndOptimality

section SymmetricWeightBlockDecomposition

/-- Block-matrix decomposition of `Z_0ᵀ W Z_0` into `(Unit ⊕ Fin r) × (Unit ⊕ Fin r)` blocks. -/
theorem augGram_eq_fromBlocks {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (W : Matrix (Fin T) (Fin T) ℝ) :
    (augDesignMatrix X)ᵀ * W * augDesignMatrix X =
      Matrix.fromBlocks
        ((onesCol T)ᵀ * W * onesCol T)
        ((onesCol T)ᵀ * W * lagDesignMatrix X)
        ((lagDesignMatrix X)ᵀ * W * onesCol T)
        ((lagDesignMatrix X)ᵀ * W * lagDesignMatrix X) := by
  ext i j
  rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
    simp [Matrix.mul_apply, augDesignMatrix_apply_inl, augDesignMatrix_apply_inr,
      onesCol_apply, lagDesignMatrix_apply]

/-- Schur complement of `Z_0ᵀ W Z_0` with respect to the `(1, 1)` scalar block `1_Tᵀ W 1_T`. -/
theorem augGram_schurComplement_eq_weightedLagCov {T r : ℕ}
    (X : Fin (T + 1) → Fin r → ℝ) (W : Matrix (Fin T) (Fin T) ℝ) :
    (lagDesignMatrix X)ᵀ * W * lagDesignMatrix X -
      ((lagDesignMatrix X)ᵀ * W * onesCol T) * ((onesCol T)ᵀ * W * onesCol T)⁻¹ *
        ((onesCol T)ᵀ * W * lagDesignMatrix X) =
      weightedLagCov X W := by
  rw [weightedLagCov_def]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, sum_unit,
    unit_matrix_inv_apply, weightedWeightSum_def]
  ring

/-- Nonsingularity of `Z_0ᵀ W Z_0` whenever `1_Tᵀ W 1_T ≠ 0` and `G_W(u, 0)` is nonsingular. -/
theorem isUnit_det_augGram_of_weightedLagCov {T r : ℕ}
    (X : Fin (T + 1) → Fin r → ℝ) (W : Matrix (Fin T) (Fin T) ℝ)
    (hsum : weightedWeightSum W ≠ 0) (hG0 : IsUnit (weightedLagCov X W).det) :
    IsUnit ((augDesignMatrix X)ᵀ * W * augDesignMatrix X).det := by
  rw [augGram_eq_fromBlocks]
  refine isUnit_det_fromBlocks_of_isUnit₁₁ _ _ _ _ ?_ ?_
  · simpa only [Matrix.det_unique, weightedWeightSum_def] using Ne.isUnit hsum
  · rw [augGram_schurComplement_eq_weightedLagCov]
    exact hG0

/-- General block decomposition of `B_W = (X_1ᵀ W Z_0)(Z_0ᵀ W Z_0)⁻¹` into `[m_W | A_W]` for any
`T × T` weight matrix `W`. -/
theorem weightedRegEst_eq_augRegMatrix {T r : ℕ}
    (X : Fin (T + 1) → Fin r → ℝ) (W : Matrix (Fin T) (Fin T) ℝ)
    (hsum : weightedWeightSum W ≠ 0) (hG0 : IsUnit (weightedLagCov X W).det) :
    weightedRegEst X W = augRegMatrix (weightedInterceptEst X W) (weightedVarEst X W) := by
  set X₀ : Matrix (Fin T) (Fin r) ℝ := lagDesignMatrix X
  set X₁ : Matrix (Fin T) (Fin r) ℝ := leadDesignMatrix X
  set A₁₁ : Matrix Unit Unit ℝ := (onesCol T)ᵀ * W * onesCol T
  set B₁₂ : Matrix Unit (Fin r) ℝ := (onesCol T)ᵀ * W * X₀
  set C₂₁ : Matrix (Fin r) Unit ℝ := X₀ᵀ * W * onesCol T
  set D₂₂ : Matrix (Fin r) (Fin r) ℝ := X₀ᵀ * W * X₀
  set G₀ : Matrix (Fin r) (Fin r) ℝ := weightedLagCov X W
  set G₁ : Matrix (Fin r) (Fin r) ℝ := weightedCrossCov X W
  have h11 : IsUnit (A₁₁ () ()) := by
    simpa only [A₁₁, weightedWeightSum_def] using Ne.isUnit hsum
  have hSchur : D₂₂ - C₂₁ * A₁₁⁻¹ * B₁₂ = G₀ :=
    augGram_schurComplement_eq_weightedLagCov X W
  have hS : IsUnit (D₂₂ - C₂₁ * A₁₁⁻¹ * B₁₂).det := by
    rw [hSchur]
    exact hG0
  rw [weightedRegEst_def, augGram_eq_fromBlocks]
  change (X₁ᵀ * W * augDesignMatrix X) * (Matrix.fromBlocks A₁₁ B₁₂ C₂₁ D₂₂)⁻¹ = _
  rw [partinv_fromBlocks_unit_eq A₁₁ B₁₂ C₂₁ D₂₂ h11 hS, hSchur]
  have hsplit_left : ∀ i : Fin r, ∀ j : Unit ⊕ Fin r,
      ((X₁ᵀ * W * augDesignMatrix X) *
        Matrix.fromBlocks
          (A₁₁⁻¹ + A₁₁⁻¹ * B₁₂ * G₀⁻¹ * C₂₁ * A₁₁⁻¹)
          (-(A₁₁⁻¹ * B₁₂ * G₀⁻¹))
          (-(G₀⁻¹ * C₂₁ * A₁₁⁻¹))
          G₀⁻¹) i j =
      (Matrix.fromBlocks
        (X₁ᵀ * W * onesCol T)
        (X₁ᵀ * W * X₀)
        (0 : Matrix Unit Unit ℝ)
        (0 : Matrix Unit (Fin r) ℝ) *
        Matrix.fromBlocks
          (A₁₁⁻¹ + A₁₁⁻¹ * B₁₂ * G₀⁻¹ * C₂₁ * A₁₁⁻¹)
          (-(A₁₁⁻¹ * B₁₂ * G₀⁻¹))
          (-(G₀⁻¹ * C₂₁ * A₁₁⁻¹))
          G₀⁻¹) (Sum.inl i) j := by
    intro i j
    rcases j with ⟨⟩ | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, augDesignMatrix_apply_inl,
        augDesignMatrix_apply_inr, onesCol_apply, X₀, lagDesignMatrix_apply]
  rw [Matrix.fromBlocks_multiply] at hsplit_left
  have hG₁_eq : X₁ᵀ * W * X₀ - (X₁ᵀ * W * onesCol T) * A₁₁⁻¹ * B₁₂ = G₁ := by
    dsimp [G₁, B₁₂, A₁₁]
    rw [weightedCrossCov_def]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, sum_unit,
      unit_matrix_inv_apply, weightedWeightSum_def]
    ring
  have hlead_mul : ∀ i : Fin r,
      ((X₁ᵀ * W * onesCol T) * A₁₁⁻¹) i () = weightedLeadMean X W i := by
    intro i
    simp only [Matrix.mul_apply, sum_unit, unit_matrix_inv_apply, A₁₁,
      weightedWeightSum_def, weightedLeadMean_apply, X₁]
    ring
  have hlag_mul : ∀ k : Fin r,
      (C₂₁ * A₁₁⁻¹) k () = weightedLagMean X W k := by
    intro k
    simp only [Matrix.mul_apply, sum_unit, unit_matrix_inv_apply, A₁₁,
      weightedWeightSum_def, weightedLagMean_apply, C₂₁, X₀]
    ring
  ext i j
  rcases j with ⟨⟩ | j
  · rw [hsplit_left i (Sum.inl ()), Matrix.fromBlocks_apply₁₁, augRegMatrix_apply_inl,
      weightedInterceptEst_def, Pi.sub_apply, weightedVarEst_def]
    have hblock₁₁ :
        (X₁ᵀ * W * onesCol T) * (A₁₁⁻¹ + A₁₁⁻¹ * B₁₂ * G₀⁻¹ * C₂₁ * A₁₁⁻¹) +
          (X₁ᵀ * W * X₀) * (-(G₀⁻¹ * C₂₁ * A₁₁⁻¹)) =
        (X₁ᵀ * W * onesCol T) * A₁₁⁻¹ - G₁ * G₀⁻¹ * (C₂₁ * A₁₁⁻¹) := by
      rw [Matrix.mul_add, Matrix.mul_neg, ← hG₁_eq, Matrix.sub_mul, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [hblock₁₁, Matrix.sub_apply, hlead_mul]
    simp only [Matrix.mul_apply, hlag_mul, Matrix.mulVec, dotProduct, G₁, G₀]
  · rw [hsplit_left i (Sum.inr j), Matrix.fromBlocks_apply₁₂, augRegMatrix_apply_inr,
      weightedVarEst_def]
    have hblock₁₂ :
        (X₁ᵀ * W * onesCol T) * (-(A₁₁⁻¹ * B₁₂ * G₀⁻¹)) + (X₁ᵀ * W * X₀) * G₀⁻¹ =
        G₁ * G₀⁻¹ := by
      rw [Matrix.mul_neg, ← hG₁_eq, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [hblock₁₂]

end SymmetricWeightBlockDecomposition

section KernelMomentIdentities

/-- Summation formula (``) for the local-constant lagged mean `μ̂_0(u)`. -/
theorem localConstLagMean_eq_sum {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) (i : Fin r) :
    weightedLagMean X (kernelWeightDiag T K h u) i =
      ∑ t : Fin T,
        (scaledKernel K h (rescaledTime T t - u) /
          ∑ s : Fin T, scaledKernel K h (rescaledTime T s - u)) * X t.castSucc i := by
  rw [weightedLagMean_apply, weightedWeightSum_def]
  have hdenom : ((onesCol T)ᵀ * kernelWeightDiag T K h u * onesCol T) () () =
      ∑ s : Fin T, scaledKernel K h (rescaledTime T s - u) := by
    simp [Matrix.mul_apply, onesCol_apply, kernelWeightDiag_apply]
  have hnum : ((lagDesignMatrix X)ᵀ * kernelWeightDiag T K h u * onesCol T) i () =
      ∑ t : Fin T, X t.castSucc i * scaledKernel K h (rescaledTime T t - u) := by
    simp [Matrix.mul_apply, onesCol_apply, lagDesignMatrix_apply, kernelWeightDiag_apply]
  rw [hdenom, hnum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Summation formula (``) for the local-constant lead mean `μ̂_1(u)`. -/
theorem localConstLeadMean_eq_sum {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) (i : Fin r) :
    weightedLeadMean X (kernelWeightDiag T K h u) i =
      ∑ t : Fin T,
        (scaledKernel K h (rescaledTime T t - u) /
          ∑ s : Fin T, scaledKernel K h (rescaledTime T s - u)) * X t.succ i := by
  rw [weightedLeadMean_apply, weightedWeightSum_def]
  have hdenom : ((onesCol T)ᵀ * kernelWeightDiag T K h u * onesCol T) () () =
      ∑ s : Fin T, scaledKernel K h (rescaledTime T s - u) := by
    simp [Matrix.mul_apply, onesCol_apply, kernelWeightDiag_apply]
  have hnum : ((leadDesignMatrix X)ᵀ * kernelWeightDiag T K h u * onesCol T) i () =
      ∑ t : Fin T, X t.succ i * scaledKernel K h (rescaledTime T t - u) := by
    simp [Matrix.mul_apply, onesCol_apply, leadDesignMatrix_apply, kernelWeightDiag_apply]
  rw [hdenom, hnum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Centered matrix identity (``, second equality) for `Ĝ(u, 0)` whenever the total
kernel weight is nonzero. -/
theorem localConstLagCov_eq_centered {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hsum : weightedWeightSum (kernelWeightDiag T K h u) ≠ 0) :
    let μ₀ := weightedLagMean X (kernelWeightDiag T K h u)
    let C₀ : Matrix (Fin T) (Fin r) ℝ :=
      lagDesignMatrix X - onesCol T * Matrix.replicateRow Unit μ₀
    weightedLagCov X (kernelWeightDiag T K h u) = C₀ᵀ * kernelWeightDiag T K h u * C₀ := by
  intro μ₀ C₀
  set Kmat : Matrix (Fin T) (Fin T) ℝ := kernelWeightDiag T K h u
  set s : ℝ := weightedWeightSum Kmat
  set X₀ : Matrix (Fin T) (Fin r) ℝ := lagDesignMatrix X
  have hsym : Kmatᵀ = Kmat := by simp [Kmat, kernelWeightDiag_def]
  have h1K1 : (onesCol T)ᵀ * Kmat * onesCol T = s • (1 : Matrix Unit Unit ℝ) := by
    simpa [s, weightedWeightSum_def] using unit_matrix_eq_smul_one ((onesCol T)ᵀ * Kmat * onesCol T)
  have h1μ : onesCol T * Matrix.replicateRow Unit μ₀ =
      s⁻¹ • (onesCol T * ((onesCol T)ᵀ * Kmat * X₀)) := by
    have hsym_mat : ((onesCol T)ᵀ * Kmat * X₀)ᵀ = X₀ᵀ * Kmat * onesCol T := by
      simp only [Matrix.transpose_mul, hsym, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hsym_jk : ∀ j : Fin r, (X₀ᵀ * Kmat * onesCol T) j () = ((onesCol T)ᵀ * Kmat * X₀) () j :=
      fun j ↦ (congrFun (congrFun hsym_mat j) ()).symm
    ext t j
    rw [Matrix.mul_apply, sum_unit, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum_unit,
      ← hsym_jk j]
    simp only [onesCol_apply, Matrix.replicateRow_apply, μ₀, weightedLagMean_apply, s, Kmat, X₀]
    ring
  have hT : (onesCol T * ((onesCol T)ᵀ * Kmat * X₀))ᵀ =
      (X₀ᵀ * Kmat * onesCol T) * (onesCol T)ᵀ := by
    simp only [Matrix.transpose_mul, hsym, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hquad : (onesCol T * ((onesCol T)ᵀ * Kmat * X₀))ᵀ * Kmat *
      (onesCol T * ((onesCol T)ᵀ * Kmat * X₀)) =
      s • ((X₀ᵀ * Kmat * onesCol T) * ((onesCol T)ᵀ * Kmat * X₀)) := by
    rw [hT]
    calc ((X₀ᵀ * Kmat * onesCol T) * (onesCol T)ᵀ) * Kmat *
          (onesCol T * ((onesCol T)ᵀ * Kmat * X₀))
        = (X₀ᵀ * Kmat * onesCol T) * (((onesCol T)ᵀ * Kmat * onesCol T) *
            ((onesCol T)ᵀ * Kmat * X₀)) := by
          simp only [Matrix.mul_assoc]
      _ = (X₀ᵀ * Kmat * onesCol T) * ((s • (1 : Matrix Unit Unit ℝ)) *
            ((onesCol T)ᵀ * Kmat * X₀)) := by
          rw [h1K1]
      _ = s • ((X₀ᵀ * Kmat * onesCol T) * ((onesCol T)ᵀ * Kmat * X₀)) := by
          rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have hcross_eq : (onesCol T * ((onesCol T)ᵀ * Kmat * X₀))ᵀ * Kmat * X₀ =
      (X₀ᵀ * Kmat * onesCol T) * ((onesCol T)ᵀ * Kmat * X₀) := by
    rw [hT]
    simp only [Matrix.mul_assoc]
  dsimp [C₀]
  change weightedLagCov X Kmat = (X₀ - onesCol T * Matrix.replicateRow Unit μ₀)ᵀ * Kmat *
    (X₀ - onesCol T * Matrix.replicateRow Unit μ₀)
  rw [h1μ, Matrix.transpose_sub, Matrix.transpose_smul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, weightedLagCov_def]
  rw [hquad, hcross_eq, smul_smul, inv_mul_cancel₀ hsum, one_smul]
  change X₀ᵀ * Kmat * X₀ - s⁻¹ • ((X₀ᵀ * Kmat * onesCol T) * ((onesCol T)ᵀ * Kmat * X₀)) = _
  simp only [Matrix.mul_assoc]
  abel_nf
  simp

/-- Outer-product summation identity (``, last equality) for `Ĝ(u, 0)`. -/
theorem localConstLagCov_eq_sum {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hsum : weightedWeightSum (kernelWeightDiag T K h u) ≠ 0) :
    let μ₀ := weightedLagMean X (kernelWeightDiag T K h u)
    weightedLagCov X (kernelWeightDiag T K h u) =
      ∑ t : Fin T,
        scaledKernel K h (rescaledTime T t - u) •
          Matrix.vecMulVec (X t.castSucc - μ₀) (X t.castSucc - μ₀) := by
  intro μ₀
  rw [localConstLagCov_eq_centered X K h u hsum]
  set C₀ : Matrix (Fin T) (Fin r) ℝ :=
    lagDesignMatrix X - onesCol T * Matrix.replicateRow Unit μ₀
  have hC₀ : ∀ t : Fin T, ∀ k : Fin r, C₀ t k = X t.castSucc k - μ₀ k := by
    intro t k
    simp [C₀, Matrix.sub_apply, Matrix.mul_apply, onesCol_apply, Matrix.replicateRow_apply,
      lagDesignMatrix_apply]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kernelWeightDiag_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hC₀, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Centered matrix identity (``, second equality) for `Ĝ(u, 1)` whenever the total
kernel weight is nonzero. -/
theorem localConstCrossCov_eq_centered {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hsum : weightedWeightSum (kernelWeightDiag T K h u) ≠ 0) :
    let μ₀ := weightedLagMean X (kernelWeightDiag T K h u)
    let μ₁ := weightedLeadMean X (kernelWeightDiag T K h u)
    let C₀ : Matrix (Fin T) (Fin r) ℝ :=
      lagDesignMatrix X - onesCol T * Matrix.replicateRow Unit μ₀
    let C₁ : Matrix (Fin T) (Fin r) ℝ :=
      leadDesignMatrix X - onesCol T * Matrix.replicateRow Unit μ₁
    weightedCrossCov X (kernelWeightDiag T K h u) = C₁ᵀ * kernelWeightDiag T K h u * C₀ := by
  intro μ₀ μ₁ C₀ C₁
  set Kmat : Matrix (Fin T) (Fin T) ℝ := kernelWeightDiag T K h u
  set s : ℝ := weightedWeightSum Kmat
  set X₀ : Matrix (Fin T) (Fin r) ℝ := lagDesignMatrix X
  set X₁ : Matrix (Fin T) (Fin r) ℝ := leadDesignMatrix X
  have hsym : Kmatᵀ = Kmat := by simp [Kmat, kernelWeightDiag_def]
  have h1K1 : (onesCol T)ᵀ * Kmat * onesCol T = s • (1 : Matrix Unit Unit ℝ) := by
    simpa [s, weightedWeightSum_def] using unit_matrix_eq_smul_one ((onesCol T)ᵀ * Kmat * onesCol T)
  have h1μ₀ : onesCol T * Matrix.replicateRow Unit μ₀ =
      s⁻¹ • (onesCol T * ((onesCol T)ᵀ * Kmat * X₀)) := by
    have hsym_mat : ((onesCol T)ᵀ * Kmat * X₀)ᵀ = X₀ᵀ * Kmat * onesCol T := by
      simp only [Matrix.transpose_mul, hsym, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hsym_jk : ∀ j : Fin r, (X₀ᵀ * Kmat * onesCol T) j () = ((onesCol T)ᵀ * Kmat * X₀) () j :=
      fun j ↦ (congrFun (congrFun hsym_mat j) ()).symm
    ext t j
    rw [Matrix.mul_apply, sum_unit, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum_unit,
      ← hsym_jk j]
    simp only [onesCol_apply, Matrix.replicateRow_apply, μ₀, weightedLagMean_apply, s, Kmat, X₀]
    ring
  have h1μ₁ : onesCol T * Matrix.replicateRow Unit μ₁ =
      s⁻¹ • (onesCol T * ((onesCol T)ᵀ * Kmat * X₁)) := by
    have hsym_mat : ((onesCol T)ᵀ * Kmat * X₁)ᵀ = X₁ᵀ * Kmat * onesCol T := by
      simp only [Matrix.transpose_mul, hsym, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hsym_jk : ∀ j : Fin r, (X₁ᵀ * Kmat * onesCol T) j () = ((onesCol T)ᵀ * Kmat * X₁) () j :=
      fun j ↦ (congrFun (congrFun hsym_mat j) ()).symm
    ext t j
    rw [Matrix.mul_apply, sum_unit, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum_unit,
      ← hsym_jk j]
    simp only [onesCol_apply, Matrix.replicateRow_apply, μ₁, weightedLeadMean_apply, s, Kmat, X₁]
    ring
  have hT₁ : (onesCol T * ((onesCol T)ᵀ * Kmat * X₁))ᵀ =
      (X₁ᵀ * Kmat * onesCol T) * (onesCol T)ᵀ := by
    simp only [Matrix.transpose_mul, hsym, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hquad : (onesCol T * ((onesCol T)ᵀ * Kmat * X₁))ᵀ * Kmat *
      (onesCol T * ((onesCol T)ᵀ * Kmat * X₀)) =
      s • ((X₁ᵀ * Kmat * onesCol T) * ((onesCol T)ᵀ * Kmat * X₀)) := by
    rw [hT₁]
    calc ((X₁ᵀ * Kmat * onesCol T) * (onesCol T)ᵀ) * Kmat *
          (onesCol T * ((onesCol T)ᵀ * Kmat * X₀))
        = (X₁ᵀ * Kmat * onesCol T) * (((onesCol T)ᵀ * Kmat * onesCol T) *
            ((onesCol T)ᵀ * Kmat * X₀)) := by
          simp only [Matrix.mul_assoc]
      _ = (X₁ᵀ * Kmat * onesCol T) * ((s • (1 : Matrix Unit Unit ℝ)) *
            ((onesCol T)ᵀ * Kmat * X₀)) := by
          rw [h1K1]
      _ = s • ((X₁ᵀ * Kmat * onesCol T) * ((onesCol T)ᵀ * Kmat * X₀)) := by
          rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have hcross_eq : (onesCol T * ((onesCol T)ᵀ * Kmat * X₁))ᵀ * Kmat * X₀ =
      (X₁ᵀ * Kmat * onesCol T) * ((onesCol T)ᵀ * Kmat * X₀) := by
    rw [hT₁]
    simp only [Matrix.mul_assoc]
  dsimp [C₀, C₁]
  change weightedCrossCov X Kmat = (X₁ - onesCol T * Matrix.replicateRow Unit μ₁)ᵀ * Kmat *
    (X₀ - onesCol T * Matrix.replicateRow Unit μ₀)
  rw [h1μ₀, h1μ₁, Matrix.transpose_sub, Matrix.transpose_smul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, weightedCrossCov_def]
  rw [hquad, hcross_eq, smul_smul, inv_mul_cancel₀ hsum, one_smul]
  change X₁ᵀ * Kmat * X₀ - s⁻¹ • ((X₁ᵀ * Kmat * onesCol T) * ((onesCol T)ᵀ * Kmat * X₀)) = _
  simp only [Matrix.mul_assoc]
  abel_nf
  simp

/-- Outer-product summation identity (``, last equality) for `Ĝ(u, 1)`. -/
theorem localConstCrossCov_eq_sum {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hsum : weightedWeightSum (kernelWeightDiag T K h u) ≠ 0) :
    let μ₀ := weightedLagMean X (kernelWeightDiag T K h u)
    let μ₁ := weightedLeadMean X (kernelWeightDiag T K h u)
    weightedCrossCov X (kernelWeightDiag T K h u) =
      ∑ t : Fin T,
        scaledKernel K h (rescaledTime T t - u) •
          Matrix.vecMulVec (X t.succ - μ₁) (X t.castSucc - μ₀) := by
  intro μ₀ μ₁
  rw [localConstCrossCov_eq_centered X K h u hsum]
  set C₀ : Matrix (Fin T) (Fin r) ℝ :=
    lagDesignMatrix X - onesCol T * Matrix.replicateRow Unit μ₀
  set C₁ : Matrix (Fin T) (Fin r) ℝ :=
    leadDesignMatrix X - onesCol T * Matrix.replicateRow Unit μ₁
  have hC₀ : ∀ t : Fin T, ∀ k : Fin r, C₀ t k = X t.castSucc k - μ₀ k := by
    intro t k
    simp [C₀, Matrix.sub_apply, Matrix.mul_apply, onesCol_apply, Matrix.replicateRow_apply,
      lagDesignMatrix_apply]
  have hC₁ : ∀ t : Fin T, ∀ k : Fin r, C₁ t k = X t.succ k - μ₁ k := by
    intro t k
    simp [C₁, Matrix.sub_apply, Matrix.mul_apply, onesCol_apply, Matrix.replicateRow_apply,
      leadDesignMatrix_apply]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kernelWeightDiag_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hC₀, hC₁, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

end KernelMomentIdentities

section Proposition1

/-- **Proposition 1** (``): Under nonnegative kernel weights, nonzero total
weight `1_Tᵀ K_T(u) 1_T ≠ 0`, and nonsingular lag-0 scatter matrix `Ĝ(u, 0)`, the local-constant
estimator `B̂(u) = (X_1ᵀ K_T(u) Z_0)(Z_0ᵀ K_T(u) Z_0)⁻¹` uniquely minimizes the local-constant WLS
objective and decomposes into `B̂(u) = [m̂(u) | Â(u)]` with `Â(u) = Ĝ(u, 1) Ĝ(u, 0)⁻¹` and
`m̂(u) = μ̂_1(u) - Â(u) μ̂_0(u)`. -/
theorem prop_localco {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ)
    (hw : ∀ t : Fin T, 0 ≤ scaledKernel K h (rescaledTime T t - u))
    (hsum : weightedWeightSum (kernelWeightDiag T K h u) ≠ 0)
    (hG0 : IsUnit (weightedLagCov X (kernelWeightDiag T K h u)).det) :
    (∀ B : Matrix (Fin r) (Unit ⊕ Fin r) ℝ,
      localConstWlsLoss X K h u (localConstRegEst X K h u) ≤ localConstWlsLoss X K h u B) ∧
    localConstRegEst X K h u =
      augRegMatrix (localConstInterceptEst X K h u) (localConstVarEst X K h u) := by
  have hGram : IsUnit ((augDesignMatrix X)ᵀ * kernelWeightDiag T K h u * augDesignMatrix X).det :=
    isUnit_det_augGram_of_weightedLagCov X (kernelWeightDiag T K h u) hsum hG0
  refine ⟨localConstRegEst_isMinOn X K h u hw hGram, ?_⟩
  rw [localConstRegEst_def, localConstInterceptEst_def, localConstVarEst_def]
  exact weightedRegEst_eq_augRegMatrix X (kernelWeightDiag T K h u) hsum hG0

end Proposition1

end Papers.arxiv_2104_11358
