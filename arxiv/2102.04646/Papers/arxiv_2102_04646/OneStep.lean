module

public import Papers.arxiv_2102_04646.Defs

/-!
# Convergence of $\alpha$-Circulant Preconditioned Iteration for One-Step Methods

Formalization of Section 2 of `arXiv:2102.04646` (staged `2021-02-08` source): convergence
estimates for the block $\alpha$-circulant preconditioned parallel-in-time iteration applied to
one-step time discretizations of linear evolutionary systems $y' + A y = g$ with
$\sigma(A) \subseteq \mathbb{C}^+$.

## Main declarations

- `Papers.arxiv_2102_04646.oneStepPrecond_scalar_isUnit`,
  `Papers.arxiv_2102_04646.isUnit_oneStepPrecond_of_norm_le_one`: invertibility of the scalar
  and space-time preconditioner $\mathcal{P}_\alpha$ whenever $0 \le \alpha < 1$ and every
  eigenvalue satisfies $|\mathcal{R}(\Delta t \lambda)| \le 1$.
- `Papers.arxiv_2102_04646.oneStep_headTail_iff`,
  `Papers.arxiv_2102_04646.oneStep_headTail_bound`: exact equivalence with the head-tail coupled
  difference equations and componentwise/sup-norm decay estimates.
- `Papers.arxiv_2102_04646.oneStep_precondIter_err_bound`,
  `Papers.arxiv_2102_04646.oneStep_rk_precondIter_err_bound`,
  `Papers.arxiv_2102_04646.oneStep_rk_precondIter_err_bound_of_isAStable`: global error
  contraction `‖(I_t ⊗ P⁻¹) err^{k+1}‖_∞ ≤ (α / (1 - α)) ‖(I_t ⊗ P⁻¹) err^k‖_∞`, geometric decay,
  and linear convergence for $0 \le \alpha < 1 / 2$ (both for general functional-calculus stability
  operators and for Runge–Kutta `rkStabilityMatrix`, plus the unconditional $A$-stable corollary).
- `Papers.arxiv_2102_04646.erratum_oneStep_sign_display`,
  `Papers.arxiv_2102_04646.erratum_thm_single_P_vs_Pinv`,
  `Papers.arxiv_2102_04646.erratum_thm_single_unbounded_alpha`: compiling counterexamples to
  source discrepancies in Section 2.

## Source correspondence

- `manuscript.tex`, Section 2 (``):
  - ``: diagonalizability `A = P D_A P⁻¹`, right-half-plane spectrum
    `IsRightHalfPlaneSpectrum A`, and `∀ λ ∈ spectrum ℂ A, ‖R_fn (Δt * λ)‖ ≤ 1`.
  - ``, ``, ``, ``:
    `oneStep_headTail_iff`, `oneStep_headTail_bound`.
  - `` (``), ``:
    `oneStep_precondIter_err_bound`, `oneStep_rk_precondIter_err_bound`,
    `oneStep_rk_precondIter_err_bound_of_isAStable`.

## Formalization Notes

- Display at lines 326–331 of `manuscript.tex` flips the sign on the right-hand side
  (`\xi^{k+1}_{N_t} - \xi^k_{N_t}` instead of `\xi^k_{N_t} - \xi^{k+1}_{N_t}`), refuted by
  `erratum_oneStep_sign_display`.
- Theorem `` (and ``) writes `(I_t ⊗ P) err` instead of
  `(I_t ⊗ P⁻¹) err` for `A = P D_A P⁻¹` and omits `0 ≤ α < 1`, refuted on genuine `m = 2`,
  `N_t = 2` Backward Euler and `α = 2` instances in `erratum_thm_single_P_vs_Pinv` and
  `erratum_thm_single_unbounded_alpha`.
-/

@[expose] public section

namespace Papers.arxiv_2102_04646

open scoped Matrix Kronecker Matrix.Norms.Operator
open Polynomial

section ScalarPrecondAndHeadTail

private lemma subdiagShift_smul_isNilpotent (N_t : ℕ) (r : ℂ) :
    (r • (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ)) ^ N_t = 0 := by
  rw [smul_pow, Matrix.subdiagShift_pow_self_eq_zero, smul_zero]

private lemma isUnit_one_add_smul_subdiagShift (N_t : ℕ) (r : ℂ) :
    IsUnit ((1 : Matrix (Fin N_t) (Fin N_t) ℂ) + r • Matrix.subdiagShift N_t) := by
  let S : Matrix (Fin N_t) (Fin N_t) ℂ := -(r • Matrix.subdiagShift N_t)
  have hS_nil : S ^ N_t = 0 := by
    rw [show S = (-r) • (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ) by
      ext i j; simp only [S, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.subdiagShift_apply]; split_ifs <;> simp,
      subdiagShift_smul_isNilpotent]
  let invS : Matrix (Fin N_t) (Fin N_t) ℂ := ∑ k ∈ Finset.range N_t, S ^ k
  have hpow_l : ∀ n : ℕ, (1 - S) * ∑ k ∈ Finset.range n, S ^ k = 1 - S ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
      abel
  have hpow_r : ∀ n : ℕ, (∑ k ∈ Finset.range n, S ^ k) * (1 - S) = 1 - S ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, pow_succ]
      abel
  have hmul : (1 - S) * invS = 1 := by rw [hpow_l N_t, hS_nil, sub_zero]
  have hmul' : invS * (1 - S) = 1 := by rw [hpow_r N_t, hS_nil, sub_zero]
  exact ⟨⟨1 - S, invS, by simpa [S, sub_neg_eq_add] using hmul,
    by simpa [S, sub_neg_eq_add] using hmul'⟩, by simp [S, sub_neg_eq_add]⟩

/-- Scalar preconditioner invertibility: for `0 ≤ α < 1` and `‖r‖ ≤ 1`,
`I_{N_t} + r • C(α)` is invertible in `Matrix (Fin N_t) (Fin N_t) ℂ`. -/
theorem oneStepPrecond_scalar_isUnit (N_t : ℕ) {r : ℂ} (hr : ‖r‖ ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsUnit ((1 : Matrix (Fin N_t) (Fin N_t) ℂ) + r • Matrix.twistedShift N_t (α : ℂ)) := by
  rcases Nat.eq_zero_or_pos N_t with rfl | hNt
  · refine ⟨1, Subsingleton.elim _ _⟩
  have : NeZero N_t := ⟨hNt.ne'⟩
  rcases hα0.eq_or_lt with rfl | hαpos
  · simpa using isUnit_one_add_smul_subdiagShift N_t r
  let V := blockFourierMatrix N_t α
  let Vinv := blockFourierMatrixInv N_t α
  have hVinv : V * Vinv = 1 := by
    dsimp only [V, Vinv]
    rw [blockFourierMatrix_def, blockFourierMatrixInv_def, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.posDFTMatrix N_t)ᴴ, Matrix.posDFTMatrix_conjTranspose_mul_self,
      Matrix.one_mul, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_twistedScaleDiag hαpos))]
  have hinvV : Vinv * V = 1 := by
    dsimp only [V, Vinv]
    rw [blockFourierMatrixInv_def, blockFourierMatrix_def, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.twistedScaleDiag N_t α),
      Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_twistedScaleDiag hαpos)),
      Matrix.one_mul, Matrix.posDFTMatrix_mul_conjTranspose_self]
  have hshift : Matrix.twistedShift N_t (α : ℂ) =
      V * Matrix.diagonal (blockFourierEigenvalues N_t α) * Vinv := by
    have h1 := Matrix.twistedShift_diagonalization (N := N_t) hαpos
    rw [show (Matrix.twistedShift N_t α).map Complex.ofReal = Matrix.twistedShift N_t (α : ℂ) from
      Matrix.map_twistedShift Complex.ofRealHom N_t α] at h1
    have hd : (fun k : Fin N_t ↦ Complex.ofReal (α ^ (1 / (N_t : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N_t : ℂ))) =
        blockFourierEigenvalues N_t α :=
      funext fun k ↦ (blockFourierEigenvalues_apply N_t α k).symm
    rw [h1, hd, show V = (Matrix.twistedScaleDiag N_t α)⁻¹ * (Matrix.posDFTMatrix N_t)ᴴ from rfl,
      show Vinv = Matrix.posDFTMatrix N_t * Matrix.twistedScaleDiag N_t α from rfl]
    simp only [Matrix.mul_assoc]
  have hVunit : IsUnit V := ⟨⟨V, Vinv, hVinv, hinvV⟩, rfl⟩
  have hVinv_eq : V⁻¹ = Vinv := Matrix.inv_eq_right_inv hVinv
  have hdiag : (1 : Matrix (Fin N_t) (Fin N_t) ℂ) + r • Matrix.twistedShift N_t (α : ℂ) =
      V * Matrix.diagonal (fun n ↦ 1 + r * blockFourierEigenvalues N_t α n) * V⁻¹ := by
    rw [hVinv_eq, hshift, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
      show (1 : Matrix (Fin N_t) (Fin N_t) ℂ) = V * 1 * Vinv by rw [Matrix.mul_one, hVinv],
      ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_one, ← Matrix.diagonal_add]
    rfl
  rw [hdiag, isUnit_conj_iff hVunit, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro n _
  have hnorm_eig : ‖blockFourierEigenvalues N_t α n‖ < 1 := by
    rw [blockFourierEigenvalues_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (Real.rpow_nonneg hαpos.le _),
      show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (N_t : ℂ) =
        Complex.ofReal (2 * Real.pi * (n : ℝ) / (N_t : ℝ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Real.rpow_lt_one hαpos.le hα1 (by positivity)
  have hnorm_prod : ‖r * blockFourierEigenvalues N_t α n‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans_lt hnorm_eig
  intro h0
  have h1 : 1 ≤ ‖r * blockFourierEigenvalues N_t α n‖ := by
    have heq : (-1 : ℂ) = r * blockFourierEigenvalues N_t α n := by linear_combination -h0
    simpa using (congrArg norm heq).le
  linarith

private lemma oneStepAllAtOnce_diagonal_mulVec {N_t m : ℕ} (d : Fin m → ℂ)
    (v : Fin N_t × Fin m → ℂ) (n : Fin N_t) (j : Fin m) :
    (oneStepAllAtOnce N_t (Matrix.diagonal d) *ᵥ v) (n, j) =
      ((1 + d j • (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ)) *ᵥ
        fun n' ↦ v (n', j)) n := by
  simp only [oneStepAllAtOnce_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.subdiagShift_apply,
    Fintype.sum_prod_type]
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      split_ifs <;> ring
    · intro k _ hk; simp [hk.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma oneStepPrecond_diagonal_mulVec {N_t m : ℕ} (α : ℂ) (d : Fin m → ℂ)
    (v : Fin N_t × Fin m → ℂ) (n : Fin N_t) (j : Fin m) :
    (oneStepPrecond N_t α (Matrix.diagonal d) *ᵥ v) (n, j) =
      ((1 + d j • Matrix.twistedShift N_t α) *ᵥ fun n' ↦ v (n', j)) n := by
  simp only [oneStepPrecond_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.twistedShift_apply,
    Fintype.sum_prod_type]
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      split_ifs <;> ring
    · intro k _ hk; simp [hk.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Invertibility of the block `α`-circulant preconditioner `P_α` for a diagonalizable matrix
`R_mat = P * diagonal r_eig * P⁻¹` whenever `‖r_eig j‖ ≤ 1` and `0 ≤ α < 1`. -/
theorem isUnit_oneStepPrecond_of_norm_le_one {N_t m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsUnit P) {r_eig : Fin m → ℂ} (hr : ∀ j : Fin m, ‖r_eig j‖ ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsUnit (oneStepPrecond N_t (α : ℂ) (P * Matrix.diagonal r_eig * P⁻¹)) := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let Q1 : Matrix (Fin N_t × Fin m) (Fin N_t × Fin m) ℂ := 1 ⊗ₖ P
  let Q1inv : Matrix (Fin N_t × Fin m) (Fin N_t × Fin m) ℂ := 1 ⊗ₖ P⁻¹
  have hQ1_lr : Q1 * Q1inv = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hPdet,
      Matrix.one_kronecker_one]
  have hQ1_rl : Q1inv * Q1 = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.nonsing_inv_mul _ hPdet,
      Matrix.one_kronecker_one]
  have hQ1 : IsUnit Q1 := ⟨⟨Q1, Q1inv, hQ1_lr, hQ1_rl⟩, rfl⟩
  have hQ1inv_eq : Q1⁻¹ = Q1inv := Matrix.inv_eq_right_inv hQ1_lr
  let Kc1 : Matrix (Fin m × Fin N_t) (Fin N_t × Fin m) ℂ := Matrix.kroneckerComm ℂ (Fin m) (Fin N_t)
  let Kc2 : Matrix (Fin N_t × Fin m) (Fin m × Fin N_t) ℂ := Matrix.kroneckerComm ℂ (Fin N_t) (Fin m)
  have hK12 : Kc1 * Kc2 = 1 := Matrix.kroneckerComm_mul_self_swap
  have hK21 : Kc2 * Kc1 = 1 := Matrix.kroneckerComm_mul_self_swap
  have hdec := conj_one_kronecker_oneStepPrecond (N_t := N_t) hP (α : ℂ) r_eig
  have hblock : Kc1 * oneStepPrecond N_t (α : ℂ) (Matrix.diagonal r_eig) * Kc2 =
      Matrix.blockDiagLeft (fun j : Fin m ↦
        (1 : Matrix (Fin N_t) (Fin N_t) ℂ) + r_eig j • Matrix.twistedShift N_t (α : ℂ)) := by
    rw [oneStepPrecond_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.kroneckerComm_mul_kronecker_mul, Matrix.kroneckerComm_mul_kronecker_mul,
      Matrix.blockDiagLeft_add, ← Matrix.one_kronecker_eq_blockDiagLeft,
      ← Matrix.diagonal_kronecker_eq_blockDiagLeft]
  have hBunit : IsUnit (Matrix.blockDiagLeft (fun j : Fin m ↦
      (1 : Matrix (Fin N_t) (Fin N_t) ℂ) + r_eig j • Matrix.twistedShift N_t (α : ℂ))) :=
    (Matrix.isUnit_blockDiagLeft_iff _).mpr fun j ↦
      oneStepPrecond_scalar_isUnit N_t (hr j) hα0 hα1
  have hDiagUnit : IsUnit (oneStepPrecond N_t (α : ℂ) (Matrix.diagonal r_eig)) := by
    rcases hBunit with ⟨u, hu⟩
    let uMat : Matrix (Fin m × Fin N_t) (Fin m × Fin N_t) ℂ := (u : _)
    let uInv : Matrix (Fin m × Fin N_t) (Fin m × Fin N_t) ℂ := ((u⁻¹ : _) : _)
    let invD : Matrix (Fin N_t × Fin m) (Fin N_t × Fin m) ℂ := Kc2 * uInv * Kc1
    have hD_eq : oneStepPrecond N_t (α : ℂ) (Matrix.diagonal r_eig) =
        Kc2 * uMat * Kc1 := by
      rw [show uMat = (u : _) from rfl, hu, ← hblock]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Kc2 Kc1, hK21, Matrix.one_mul, Matrix.mul_one]
    refine ⟨⟨oneStepPrecond N_t (α : ℂ) (Matrix.diagonal r_eig), invD, ?_, ?_⟩, rfl⟩
    · rw [hD_eq]
      calc (Kc2 * uMat * Kc1) * (Kc2 * uInv * Kc1)
          = Kc2 * (uMat * (Kc1 * Kc2) * uInv) * Kc1 := by simp only [Matrix.mul_assoc]
        _ = Kc2 * (uMat * uInv) * Kc1 := by rw [hK12, Matrix.mul_one]
        _ = 1 := by
          rw [show uMat * uInv = 1 from u.mul_inv, Matrix.mul_one, hK21]
    · rw [hD_eq]
      calc (Kc2 * uInv * Kc1) * (Kc2 * uMat * Kc1)
          = Kc2 * (uInv * (Kc1 * Kc2) * uMat) * Kc1 := by simp only [Matrix.mul_assoc]
        _ = Kc2 * (uInv * uMat) * Kc1 := by rw [hK12, Matrix.mul_one]
        _ = 1 := by
          rw [show uInv * uMat = 1 from u.inv_mul, Matrix.mul_one, hK21]
  have hEq : oneStepPrecond N_t (α : ℂ) (P * Matrix.diagonal r_eig * P⁻¹) =
      Q1 * oneStepPrecond N_t (α : ℂ) (Matrix.diagonal r_eig) * Q1⁻¹ := by
    rw [hQ1inv_eq, ← hdec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q1 Q1inv, hQ1_lr, Matrix.one_mul, Matrix.mul_one]
  rw [hEq]
  exact (isUnit_conj_iff hQ1).mpr hDiagUnit

/-- **Head-tail coupled difference characterization** (`eq2.5`): for `[NeZero N_t]`,
`(I + r • C(α)) ξ^{k+1} = ((I + r • C(α)) - (I + r • B)) ξ^k` holds if and only if
the augmented sequence `ξ_seq = Fin.cons (α * (ξ^{k+1}_{N_t-1} - ξ^k_{N_t-1})) ξ^{k+1}`
satisfies `ξ_seq (n.succ) + r * ξ_seq (n.castSucc) = 0` for all `n : Fin N_t`. -/
theorem oneStep_headTail_iff {N_t : ℕ} [NeZero N_t] (α r : ℂ) (ξ_next ξ_cur : Fin N_t → ℂ) :
    (1 + r • Matrix.twistedShift N_t α) *ᵥ ξ_next =
        ((1 + r • Matrix.twistedShift N_t α) -
          (1 + r • (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ))) *ᵥ ξ_cur ↔
      let lastIdx : Fin N_t := ⟨N_t - 1, Nat.sub_lt (NeZero.pos N_t) zero_lt_one⟩
      let ξ₀ : ℂ := α * (ξ_next lastIdx - ξ_cur lastIdx)
      let ξ_seq : Fin (N_t + 1) → ℂ := Fin.cons ξ₀ ξ_next
      ∀ n : Fin N_t, ξ_seq n.succ + r * ξ_seq n.castSucc = 0 := by
  let lastIdx : Fin N_t := ⟨N_t - 1, Nat.sub_lt (NeZero.pos N_t) zero_lt_one⟩
  let ξ₀ : ℂ := α * (ξ_next lastIdx - ξ_cur lastIdx)
  let ξ_seq : Fin (N_t + 1) → ℂ := Fin.cons ξ₀ ξ_next
  change _ ↔ ∀ n : Fin N_t, ξ_seq n.succ + r * ξ_seq n.castSucc = 0
  have hM : ((1 : Matrix (Fin N_t) (Fin N_t) ℂ) + r • Matrix.twistedShift N_t α) -
        (1 + r • (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ)) =
      r • (Matrix.twistedShift N_t α - Matrix.subdiagShift N_t) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub]
  have hRHS : (((1 : Matrix (Fin N_t) (Fin N_t) ℂ) + r • Matrix.twistedShift N_t α) -
        (1 + r • (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ))) *ᵥ ξ_cur =
      fun i : Fin N_t ↦ if (i : ℕ) = 0 then α * r * ξ_cur lastIdx else 0 := by
    rw [hM, Matrix.smul_mulVec]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.sub_apply]
    have hdiff : ∀ j : Fin N_t,
        Matrix.twistedShift N_t α i j -
            (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ) i j =
          if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = N_t then α else 0 := fun j ↦ by
      simp only [Matrix.twistedShift_apply, Matrix.subdiagShift_apply]
      by_cases h1 : (i : ℕ) = (j : ℕ) + 1
      · simp [h1]
      · simp [h1]
    simp_rw [hdiff]
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ite_true, true_and]
      rw [Finset.sum_eq_single lastIdx]
      · have hl : (lastIdx : ℕ) + 1 = N_t := by
          dsimp [lastIdx]; exact Nat.sub_add_cancel (NeZero.pos N_t)
        simp only [hl, ite_true]
        ring
      · intro j _ hj
        have hj' : (j : ℕ) + 1 ≠ N_t := fun h ↦ hj (Fin.ext (by dsimp [lastIdx]; omega))
        simp [hj']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp [hi]
  have hLHS : ∀ i : Fin N_t,
      ((1 + r • Matrix.twistedShift N_t α) *ᵥ ξ_next) i =
        if (i : ℕ) = 0 then ξ_next i + α * r * ξ_next lastIdx
        else ξ_next i + r * ξ_next ⟨(i : ℕ) - 1, by omega⟩ := fun i ↦ by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct]
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ite_true]
      congr 1
      rw [Finset.sum_eq_single lastIdx]
      · have hne0 : (0 : ℕ) ≠ N_t := (NeZero.ne N_t).symm
        have hl : (lastIdx : ℕ) + 1 = N_t := by
          dsimp [lastIdx]; exact Nat.sub_add_cancel (NeZero.pos N_t)
        rw [Matrix.twistedShift_apply, hi, hl]
        simp only [hne0, ite_false, true_and, ite_true]
        ring
      · intro j _ hj
        have h1 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
        have h2 : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = N_t) := fun h ↦
          hj (Fin.ext (by dsimp [lastIdx]; omega))
        simp only [Matrix.twistedShift_apply, h1, h2, ite_false, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hi, ite_false]
      congr 1
      let pred : Fin N_t := ⟨(i : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single pred]
      · have hp : (i : ℕ) = (pred : ℕ) + 1 := by dsimp [pred]; omega
        rw [Matrix.twistedShift_apply, ite_eq_left_iff.2 fun h ↦ absurd hp h, one_mul]
      · intro j _ hj
        have h1 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hj (Fin.ext (by dsimp [pred]; omega))
        have h2 : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = N_t) := fun h ↦ hi h.1
        simp only [Matrix.twistedShift_apply, h1, h2, ite_false, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hRHS, funext_iff]
  refine ⟨fun h n ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h n
    rw [hLHS n] at hi
    by_cases hn : (n : ℕ) = 0
    · simp only [hn, ite_true] at hi
      have hn0 : n = 0 := Fin.ext hn
      subst hn0
      simp only [ξ_seq, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, ξ₀]
      linear_combination hi
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hm_lt : m < N_t := by have := n.isLt; omega
      have hcast : n.castSucc = Fin.succ ⟨m, hm_lt⟩ := Fin.ext (by simp [hm])
      simp only [hn, ite_false] at hi
      rw [show (⟨(n : ℕ) - 1, by omega⟩ : Fin N_t) = ⟨m, hm_lt⟩ from
        Fin.ext (by dsimp; omega)] at hi
      rw [hcast]
      simp only [ξ_seq, Fin.cons_succ]
      linear_combination hi
  · rw [hLHS i]
    have hni := h i
    by_cases hi0 : (i : ℕ) = 0
    · simp only [hi0, ite_true]
      have hi' : i = 0 := Fin.ext hi0
      subst hi'
      simp only [ξ_seq, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, ξ₀] at hni
      linear_combination hni
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hm_lt : m < N_t := by have := i.isLt; omega
      have hcast : i.castSucc = Fin.succ ⟨m, hm_lt⟩ := Fin.ext (by simp [hm])
      rw [hcast] at hni
      simp only [ξ_seq, Fin.cons_succ] at hni
      simp only [hi0, ite_false]
      rw [show (⟨(i : ℕ) - 1, by omega⟩ : Fin N_t) = ⟨m, hm_lt⟩ from Fin.ext (by dsimp; omega)]
      linear_combination hni

/-- **Scalar head-tail contraction bound** (`eq2.13`): when `‖r‖ ≤ 1`, `0 ≤ α < 1`, and
`ξ_next, ξ_cur : Fin N_t → ℂ` satisfy the head-tail coupled recurrence,
- `∀ n, ‖ξ_next n‖ ≤ (α / (1 - α)) * ‖ξ_cur lastIdx‖ ≤ (α / (1 - α)) * ‖ξ_cur‖`,
- `‖ξ_next‖ ≤ (α / (1 - α)) * ‖ξ_cur‖`,
- `ξ_next` is itself monotonically non-increasing along time: `i ≤ j → ‖ξ_next j‖ ≤ ‖ξ_next i‖`. -/
theorem oneStep_headTail_bound {N_t : ℕ} [NeZero N_t] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {r : ℂ} (hr : ‖r‖ ≤ 1) {ξ_next ξ_cur : Fin N_t → ℂ}
    (heq : (1 + r • Matrix.twistedShift N_t (α : ℂ)) *ᵥ ξ_next =
      ((1 + r • Matrix.twistedShift N_t (α : ℂ)) -
        (1 + r • (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ))) *ᵥ ξ_cur) :
    let lastIdx : Fin N_t := ⟨N_t - 1, Nat.sub_lt (NeZero.pos N_t) zero_lt_one⟩
    (∀ n : Fin N_t, ‖ξ_next n‖ ≤ (α / (1 - α)) * ‖ξ_cur lastIdx‖) ∧
      ‖ξ_next‖ ≤ (α / (1 - α)) * ‖ξ_cur‖ ∧
      (∀ i j : Fin N_t, i ≤ j → ‖ξ_next j‖ ≤ ‖ξ_next i‖) := by
  intro lastIdx
  have hht := (oneStep_headTail_iff (α : ℂ) r ξ_next ξ_cur).mp heq
  dsimp only at hht
  let ξ₀ : ℂ := (α : ℂ) * (ξ_next lastIdx - ξ_cur lastIdx)
  let ξ_seq : Fin (N_t + 1) → ℂ := Fin.cons ξ₀ ξ_next
  have hstep : ∀ n : Fin N_t, ‖ξ_seq n.succ‖ ≤ ‖ξ_seq n.castSucc‖ := fun n ↦ by
    have hn : ξ_seq n.succ = -(r * ξ_seq n.castSucc) := eq_neg_of_add_eq_zero_left (hht n)
    rw [hn, norm_neg, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hr
  have hmono_seq : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < N_t + 1),
      ‖ξ_seq ⟨b, hb⟩‖ ≤ ‖ξ_seq ⟨a, Nat.lt_of_le_of_lt hab hb⟩‖ := by
    intro a b hab hb
    induction b with
    | zero =>
      obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
      exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hb_lt : b < N_t := Nat.lt_of_succ_lt_succ hb
        have hstep_b := hstep ⟨b, hb_lt⟩
        have ih_b := ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_succ_of_lt hb_lt)
        exact hstep_b.trans ih_b
  have hle_zero : ∀ n : Fin N_t, ‖ξ_next n‖ ≤ ‖ξ₀‖ := fun n ↦ by
    have h1 := hmono_seq (Nat.zero_le (n.succ : ℕ)) n.succ.isLt
    change ‖ξ_seq n.succ‖ ≤ ‖ξ_seq 0‖ at h1
    simpa [ξ_seq, Fin.cons_succ, Fin.cons_zero] using h1
  have hlast_le : ‖ξ_next lastIdx‖ ≤ ‖ξ₀‖ := hle_zero lastIdx
  have hξ₀_le : ‖ξ₀‖ ≤ α * ‖ξ_next lastIdx‖ + α * ‖ξ_cur lastIdx‖ := by
    calc ‖ξ₀‖ = ‖(α : ℂ)‖ * ‖ξ_next lastIdx - ξ_cur lastIdx‖ := norm_mul _ _
      _ = α * ‖ξ_next lastIdx - ξ_cur lastIdx‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hα0]
      _ ≤ α * (‖ξ_next lastIdx‖ + ‖ξ_cur lastIdx‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hα0
      _ = α * ‖ξ_next lastIdx‖ + α * ‖ξ_cur lastIdx‖ := by ring
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have hlast_bound : ‖ξ_next lastIdx‖ ≤ (α / (1 - α)) * ‖ξ_cur lastIdx‖ := by
    have h1 : (1 - α) * ‖ξ_next lastIdx‖ ≤ α * ‖ξ_cur lastIdx‖ := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mα]
    linarith
  have hcomp : ∀ n : Fin N_t, ‖ξ_next n‖ ≤ (α / (1 - α)) * ‖ξ_cur lastIdx‖ := fun n ↦ by
    calc ‖ξ_next n‖ ≤ ‖ξ₀‖ := hle_zero n
      _ ≤ α * ‖ξ_next lastIdx‖ + α * ‖ξ_cur lastIdx‖ := hξ₀_le
      _ ≤ α * ((α / (1 - α)) * ‖ξ_cur lastIdx‖) + α * ‖ξ_cur lastIdx‖ := by
          gcongr
      _ = (α / (1 - α)) * ‖ξ_cur lastIdx‖ := by
          have hne : (1 - α) ≠ 0 := h1mα.ne'
          field_simp [hne]; ring
  have hnorm_bound : ‖ξ_next‖ ≤ (α / (1 - α)) * ‖ξ_cur‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg hα0 h1mα.le) (norm_nonneg _))).mpr
      fun n ↦ (hcomp n).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ξ_cur lastIdx) (div_nonneg hα0 h1mα.le)
  have hmono : ∀ i j : Fin N_t, i ≤ j → ‖ξ_next j‖ ≤ ‖ξ_next i‖ := fun i j hij ↦ by
    have h1 := hmono_seq (Nat.succ_le_succ hij) j.succ.isLt
    change ‖ξ_seq j.succ‖ ≤ ‖ξ_seq i.succ‖ at h1
    simpa [ξ_seq, Fin.cons_succ] using h1
  exact ⟨hcomp, hnorm_bound, hmono⟩

end ScalarPrecondAndHeadTail

section MainTheorem

/-- **Global error convergence estimate for preconditioned one-step iteration**: under
diagonalizability `A = P D_A P⁻¹` and stability `‖R_fn (Δt λ)‖ ≤ 1` for all `λ ∈ σ(A)`, for any
`0 ≤ α < 1` and `R_mat = P * diagonal (fun j ↦ R_fn (Δt * eig j)) * P⁻¹`:
1. `P_α` is invertible;
2. `‖(I_t ⊗ P⁻¹) err^{k+1}‖_∞ ≤ (α / (1 - α)) * ‖(I_t ⊗ P⁻¹) err^k‖_∞` for all `k ≥ 0`;
3. componentwise `‖((I_t ⊗ P⁻¹) err^{k+1}) (n, j)‖ ≤ (α / (1 - α)) * ‖((I_t ⊗ P⁻¹) err^k) (n, j)‖`
   for all `k ≥ 1`, `n : Fin N_t`, `j : Fin m`;
4. global norm decay `‖err^k‖_∞ ≤ ‖(I_t ⊗ P)‖ * (α / (1 - α)) ^ k * ‖(I_t ⊗ P⁻¹) err^0‖_∞`;
5. if `α < 1 / 2`, the preconditioned iteration converges linearly to `uExact`. -/
theorem oneStep_precondIter_err_bound {N_t m : ℕ} (Δt : ℝ)
    {A P : Matrix (Fin m) (Fin m) ℂ} {eig : Fin m → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal eig * P⁻¹)
    (R_fn : ℂ → ℂ) (hstab : ∀ lam ∈ spectrum ℂ A, ‖R_fn ((Δt : ℂ) * lam)‖ ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {b uExact : Fin N_t × Fin m → ℂ} (u₀ : Fin N_t × Fin m → ℂ)
    (hb : oneStepAllAtOnce N_t
        (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹) *ᵥ uExact = b) :
    IsUnit (oneStepPrecond N_t (α : ℂ)
        (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹)) ∧
      (∀ k : ℕ, ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter
            (oneStepAllAtOnce N_t
              (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
            (oneStepPrecond N_t (α : ℂ)
              (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
            b u₀ (k + 1) - uExact)‖ ≤
        (α / (1 - α)) * ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter
            (oneStepAllAtOnce N_t
              (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
            (oneStepPrecond N_t (α : ℂ)
              (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
            b u₀ k - uExact)‖) ∧
      (∀ k ≥ 1, ∀ (n : Fin N_t) (j : Fin m),
        ‖(((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter
            (oneStepAllAtOnce N_t
              (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
            (oneStepPrecond N_t (α : ℂ)
              (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
            b u₀ (k + 1) - uExact)) (n, j)‖ ≤
        (α / (1 - α)) * ‖(((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter
            (oneStepAllAtOnce N_t
              (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
            (oneStepPrecond N_t (α : ℂ)
              (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
            b u₀ k - uExact)) (n, j)‖) ∧
      (∀ k : ℕ, ‖precondIter
          (oneStepAllAtOnce N_t
            (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
          (oneStepPrecond N_t (α : ℂ)
            (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
          b u₀ k - uExact‖ ≤
        ‖(1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P‖ * (α / (1 - α)) ^ k *
          ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ (u₀ - uExact)‖) ∧
      (α < 1 / 2 → Filter.Tendsto (fun k : ℕ ↦ ‖precondIter
          (oneStepAllAtOnce N_t
            (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
          (oneStepPrecond N_t (α : ℂ)
            (P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹))
          b u₀ k - uExact‖) Filter.atTop (nhds 0)) := by
  let R_mat := P * Matrix.diagonal (fun j ↦ R_fn ((Δt : ℂ) * eig j)) * P⁻¹
  let K := oneStepAllAtOnce N_t R_mat
  let P_α := oneStepPrecond N_t (α : ℂ) R_mat
  let Q := (1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹
  let err : ℕ → Fin N_t × Fin m → ℂ := fun k ↦ precondIter K P_α b u₀ k - uExact
  change IsUnit P_α ∧
      (∀ k : ℕ, ‖Q *ᵥ err (k + 1)‖ ≤ (α / (1 - α)) * ‖Q *ᵥ err k‖) ∧
      (∀ k ≥ 1, ∀ (n : Fin N_t) (j : Fin m),
        ‖(Q *ᵥ err (k + 1)) (n, j)‖ ≤ (α / (1 - α)) * ‖(Q *ᵥ err k) (n, j)‖) ∧
      (∀ k : ℕ, ‖err k‖ ≤ ‖(1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P‖ *
        (α / (1 - α)) ^ k * ‖Q *ᵥ err 0‖) ∧
      (α < 1 / 2 → Filter.Tendsto (fun k : ℕ ↦ ‖err k‖) Filter.atTop (nhds 0))
  let r_eig : Fin m → ℂ := fun j ↦ R_fn ((Δt : ℂ) * eig j)
  have hr_bound : ∀ j : Fin m, ‖r_eig j‖ ≤ 1 := fun j ↦
    hstab (eig j) ((mem_spectrum_iff_of_diagonalized hP hA).mpr ⟨j, rfl⟩)
  have hPα_unit : IsUnit P_α :=
    isUnit_oneStepPrecond_of_norm_le_one hP hr_bound hα0 hα1
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let Qinv : Matrix (Fin N_t × Fin m) (Fin N_t × Fin m) ℂ :=
    (1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P
  have hQ_lr : Q * Qinv = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.nonsing_inv_mul _ hPdet,
      Matrix.one_kronecker_one]
  have hQ_rl : Qinv * Q = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hPdet,
      Matrix.one_kronecker_one]
  have hQ_unit : IsUnit Q := ⟨⟨Q, Qinv, hQ_lr, hQ_rl⟩, rfl⟩
  have hQinv_eq : Q⁻¹ = Qinv := Matrix.inv_eq_right_inv hQ_lr
  have hPα_det : IsUnit P_α.det := (Matrix.isUnit_iff_isUnit_det P_α).mp hPα_unit
  have hζ_eq : ∀ k : ℕ,
      oneStepPrecond N_t (α : ℂ) (Matrix.diagonal r_eig) *ᵥ (Q *ᵥ err (k + 1)) =
        (oneStepPrecond N_t (α : ℂ) (Matrix.diagonal r_eig) -
          oneStepAllAtOnce N_t (Matrix.diagonal r_eig)) *ᵥ (Q *ᵥ err k) := fun k ↦ by
    have herr_step : P_α *ᵥ err (k + 1) = (P_α - K) *ᵥ err k := by
      have hsub := precondIter_sub_eq_one_sub_inv_mul K P_α hb u₀ k
      change err (k + 1) = (1 - P_α⁻¹ * K) *ᵥ err k at hsub
      have hmul := congr_arg (P_α *ᵥ ·) hsub
      rwa [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hPα_det, Matrix.one_mul] at hmul
    have hq := congr_arg (Q *ᵥ ·) herr_step
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hq
    have hLHS_dec : Q * P_α = oneStepPrecond N_t (α : ℂ) (Matrix.diagonal r_eig) * Q := by
      rw [← conj_one_kronecker_oneStepPrecond (N_t := N_t) hP (α : ℂ) r_eig]
      change _ = (Q * P_α * Qinv) * Q
      simp only [Matrix.mul_assoc, hQ_rl, Matrix.mul_one]
    have hRHS_dec : Q * (P_α - K) =
        (oneStepPrecond N_t (α : ℂ) (Matrix.diagonal r_eig) -
          oneStepAllAtOnce N_t (Matrix.diagonal r_eig)) * Q := by
      rw [Matrix.mul_sub, hLHS_dec, Matrix.sub_mul]
      congr 1
      rw [← conj_one_kronecker_oneStepAllAtOnce (N_t := N_t) hP r_eig]
      change _ = (Q * K * Qinv) * Q
      simp only [Matrix.mul_assoc, hQ_rl, Matrix.mul_one]
    rwa [hLHS_dec, hRHS_dec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hq
  have hscalar_eq : ∀ (k : ℕ) (j : Fin m),
      (1 + r_eig j • Matrix.twistedShift N_t (α : ℂ)) *ᵥ (fun n ↦ (Q *ᵥ err (k + 1)) (n, j)) =
        ((1 + r_eig j • Matrix.twistedShift N_t (α : ℂ)) -
          (1 + r_eig j • (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ))) *ᵥ
          (fun n ↦ (Q *ᵥ err k) (n, j)) := fun k j ↦ by
    ext n
    have hn := congr_fun (hζ_eq k) (n, j)
    rw [oneStepPrecond_diagonal_mulVec, Matrix.sub_mulVec, Pi.sub_apply,
      oneStepPrecond_diagonal_mulVec, oneStepAllAtOnce_diagonal_mulVec,
      ← Pi.sub_apply, ← Matrix.sub_mulVec] at hn
    exact hn
  have hρ0 : 0 ≤ α / (1 - α) := div_nonneg hα0 (sub_pos.mpr hα1).le
  have hnorm_step : ∀ k : ℕ, ‖Q *ᵥ err (k + 1)‖ ≤ (α / (1 - α)) * ‖Q *ᵥ err k‖ := by
    intro k
    rcases Nat.eq_zero_or_pos N_t with rfl | hNt
    · have h0 : Q *ᵥ err (k + 1) = 0 := funext fun p ↦ Fin.elim0 p.1
      rw [h0, norm_zero]
      exact mul_nonneg hρ0 (norm_nonneg _)
    have : NeZero N_t := ⟨hNt.ne'⟩
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hρ0 (norm_nonneg _))).mpr fun ⟨n, j⟩ ↦ ?_
    have hht := (oneStep_headTail_bound hα0 hα1 (hr_bound j) (hscalar_eq k j)).2.1
    calc ‖(Q *ᵥ err (k + 1)) (n, j)‖
        ≤ ‖fun n' : Fin N_t ↦ (Q *ᵥ err (k + 1)) (n', j)‖ :=
          norm_le_pi_norm (fun n' : Fin N_t ↦ (Q *ᵥ err (k + 1)) (n', j)) n
      _ ≤ (α / (1 - α)) * ‖fun n' ↦ (Q *ᵥ err k) (n', j)‖ := hht
      _ ≤ (α / (1 - α)) * ‖Q *ᵥ err k‖ := by
          refine mul_le_mul_of_nonneg_left
            ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun n' ↦
              norm_le_pi_norm (Q *ᵥ err k) (n', j)) hρ0
  have hcomp_step : ∀ k ≥ 1, ∀ (n : Fin N_t) (j : Fin m),
      ‖(Q *ᵥ err (k + 1)) (n, j)‖ ≤ (α / (1 - α)) * ‖(Q *ᵥ err k) (n, j)‖ := by
    intro k hk n j
    obtain ⟨k0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have : NeZero N_t := ⟨(Nat.zero_lt_of_lt n.isLt).ne'⟩
    let lastIdx : Fin N_t := ⟨N_t - 1, Nat.sub_lt (NeZero.pos N_t) zero_lt_one⟩
    have hcomp := (oneStep_headTail_bound hα0 hα1 (hr_bound j) (hscalar_eq (k0 + 1) j)).1 n
    have hmono := (oneStep_headTail_bound hα0 hα1 (hr_bound j) (hscalar_eq k0 j)).2.2 n lastIdx
      (Nat.le_sub_one_of_lt n.isLt)
    exact hcomp.trans (mul_le_mul_of_nonneg_left hmono hρ0)
  have hdecay := precondIter_err_norm_le_pow_of_contraction Q hQ_unit u₀ hρ0 hnorm_step
  refine ⟨hPα_unit, hnorm_step, hcomp_step, ?_, fun hαhalf ↦ ?_⟩
  · intro k
    simpa [hQinv_eq, err] using hdecay.2.1 k
  · have hρ1 : α / (1 - α) < 1 := (div_lt_one (sub_pos.mpr hα1)).mpr (by linarith)
    exact hdecay.2.2 hρ1

/-- **Runge–Kutta specialization of the preconditioned error contraction bound**: instantiation of
`oneStep_precondIter_err_bound` with `R_mat = rkStabilityMatrix T Δt A` and
`R_fn z = T.stabilityFunction (-z)` for any `s`-stage Butcher tableau `T`. -/
theorem oneStep_rk_precondIter_err_bound {s N_t m : ℕ} (T : ButcherTableau s) (Δt : ℝ)
    {A P : Matrix (Fin m) (Fin m) ℂ} {eig : Fin m → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal eig * P⁻¹)
    (hdet : ∀ lam ∈ spectrum ℂ A, (T.stabilityPencil (-(Δt : ℂ) * lam)).det ≠ 0)
    (hstab : ∀ lam ∈ spectrum ℂ A, ‖T.stabilityFunction (-(Δt : ℂ) * lam)‖ ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {b uExact : Fin N_t × Fin m → ℂ} (u₀ : Fin N_t × Fin m → ℂ)
    (hb : oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A) *ᵥ uExact = b) :
    IsUnit (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) ∧
      (∀ k : ℕ, ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
            (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) b u₀ (k + 1) - uExact)‖ ≤
        (α / (1 - α)) * ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
            (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) b u₀ k - uExact)‖) ∧
      (∀ k ≥ 1, ∀ (n : Fin N_t) (j : Fin m),
        ‖(((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
            (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A))
            b u₀ (k + 1) - uExact)) (n, j)‖ ≤
        (α / (1 - α)) * ‖(((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
            (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) b u₀ k - uExact)) (n, j)‖) ∧
      (∀ k : ℕ, ‖precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
          (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) b u₀ k - uExact‖ ≤
        ‖(1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P‖ * (α / (1 - α)) ^ k *
          ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ (u₀ - uExact)‖) ∧
      (α < 1 / 2 → Filter.Tendsto (fun k : ℕ ↦ ‖precondIter
          (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
          (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) b u₀ k - uExact‖)
        Filter.atTop (nhds 0)) := by
  have hdet_j : ∀ j : Fin m, (T.stabilityPencil (-(Δt : ℂ) * eig j)).det ≠ 0 := fun j ↦
    hdet (eig j) ((mem_spectrum_iff_of_diagonalized hP hA).mpr ⟨j, rfl⟩)
  have hR_eq : rkStabilityMatrix T Δt A =
      P * Matrix.diagonal (fun j ↦ T.stabilityFunction (-(Δt : ℂ) * eig j)) * P⁻¹ :=
    (rkStabilityMatrix_eq_conj_diagonal T Δt hP hA hdet_j).2
  have hstab' : ∀ lam ∈ spectrum ℂ A,
      ‖(fun z : ℂ ↦ T.stabilityFunction (-z)) ((Δt : ℂ) * lam)‖ ≤ 1 :=
    fun lam hlam ↦ by simpa [neg_mul] using hstab lam hlam
  have hR_eq' : rkStabilityMatrix T Δt A =
      P * Matrix.diagonal (fun j ↦ (fun z : ℂ ↦ T.stabilityFunction (-z)) ((Δt : ℂ) * eig j)) *
        P⁻¹ := by
    simpa [neg_mul] using hR_eq
  simpa only [← hR_eq'] using
    oneStep_precondIter_err_bound Δt hP hA (fun z ↦ T.stabilityFunction (-z)) hstab'
      hα0 hα1 u₀ (hR_eq' ▸ hb)

/-- **Unconditional Runge–Kutta convergence for $A$-stable tableaus**: whenever `T.IsAStable`,
`0 ≤ Δt`, and `IsRightHalfPlaneSpectrum A`, the spectral stability hypothesis holds automatically
and the preconditioned Runge–Kutta iteration obeys the uniform contraction estimate. -/
theorem oneStep_rk_precondIter_err_bound_of_isAStable {s N_t m : ℕ} {T : ButcherTableau s}
    (hT : T.IsAStable) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {A P : Matrix (Fin m) (Fin m) ℂ} {eig : Fin m → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal eig * P⁻¹) (hspec : IsRightHalfPlaneSpectrum A)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {b uExact : Fin N_t × Fin m → ℂ} (u₀ : Fin N_t × Fin m → ℂ)
    (hb : oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A) *ᵥ uExact = b) :
    IsUnit (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) ∧
      (∀ k : ℕ, ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
            (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) b u₀ (k + 1) - uExact)‖ ≤
        (α / (1 - α)) * ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
            (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) b u₀ k - uExact)‖) ∧
      (∀ k ≥ 1, ∀ (n : Fin N_t) (j : Fin m),
        ‖(((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
            (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A))
            b u₀ (k + 1) - uExact)) (n, j)‖ ≤
        (α / (1 - α)) * ‖(((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ
          (precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
            (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) b u₀ k - uExact)) (n, j)‖) ∧
      (∀ k : ℕ, ‖precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
          (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) b u₀ k - uExact‖ ≤
        ‖(1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P‖ * (α / (1 - α)) ^ k *
          ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ P⁻¹) *ᵥ (u₀ - uExact)‖) ∧
      (α < 1 / 2 → Filter.Tendsto (fun k : ℕ ↦ ‖precondIter
          (oneStepAllAtOnce N_t (rkStabilityMatrix T Δt A))
          (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix T Δt A)) b u₀ k - uExact‖)
        Filter.atTop (nhds 0)) := by
  have hre : ∀ lam ∈ spectrum ℂ A, (-(Δt : ℂ) * lam).re ≤ 0 := fun lam hlam ↦ by
    have hlam_re : 0 ≤ lam.re := hspec lam hlam
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact neg_nonpos.mpr (mul_nonneg hΔt hlam_re)
  exact oneStep_rk_precondIter_err_bound T Δt hP hA
    (fun lam hlam ↦ (hT _ (hre lam hlam)).1) (fun lam hlam ↦ (hT _ (hre lam hlam)).2)
    hα0 hα1 u₀ hb

end MainTheorem

section ErrataCounterexamples

private lemma precondIter_step_eq_of_solve {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K P_α : Matrix ι ι ℂ} (hPα : IsUnit P_α) {u_cur u_next : ι → ℂ}
    (hsolve : P_α *ᵥ u_next = (P_α - K) *ᵥ u_cur) :
    (1 - P_α⁻¹ * K) *ᵥ u_cur = u_next := by
  have hPα_det : IsUnit P_α.det := (Matrix.isUnit_iff_isUnit_det P_α).mp hPα
  have h := congr_arg (P_α⁻¹ *ᵥ ·) hsolve
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPα_det, Matrix.one_mulVec,
    Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hPα_det, Matrix.one_mulVec] at h
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  exact h.symm

/-- **Intermediate head-tail right-hand-side sign refutation**:
`(I_t + R(z) C_t) ξ^{k+1} = α [R(z)(ξ^{k+1}_{N_t} - ξ^k_{N_t}); 0]` has the opposite sign on the
right-hand side relative to `P_α(z) ξ^{k+1} = (P_α(z) - K(z)) ξ^k`, refuted at
`N_t = 2, R(z) = 1, α = 1/4, ξ^k = ![0, 1]`. -/
theorem erratum_oneStep_sign_display :
    let N_t : ℕ := 2
    let r : ℂ := 1
    let α : ℂ := 1 / 4
    let P_α := (1 : Matrix (Fin N_t) (Fin N_t) ℂ) + r • Matrix.twistedShift N_t α
    let K := (1 : Matrix (Fin N_t) (Fin N_t) ℂ) +
      r • (Matrix.subdiagShift N_t : Matrix (Fin N_t) (Fin N_t) ℂ)
    let ξ_cur : Fin N_t → ℂ := ![0, 1]
    let ξ_next : Fin N_t → ℂ := ![1 / 3, -(1 / 3)]
    P_α *ᵥ ξ_next = (P_α - K) *ᵥ ξ_cur ∧
      (K *ᵥ ξ_next) 0 ≠ α * (r * (ξ_next 1 - ξ_cur 1)) := by
  dsimp only
  constructor
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.twistedShift_apply,
        Matrix.subdiagShift_apply]
      norm_num
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.twistedShift_apply,
        Matrix.subdiagShift_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.subdiagShift_apply]
    norm_num

/-- **Refutation of unflipped `(I_t ⊗ P) err` norm bound**:
for Backward Euler (`A`-stable, `T = backwardEulerTableau`) with `m = 2`, `N_t = 2`, `Δt = 1`,
`D_A = ![0, 1 / 9]`, `P = !![1, 10; 0, 1]`, `A = P * diagonal D_A * P⁻¹`, `α = 1 / 4 ∈ (0, 1/2)`,
`b = 0`, `uExact = 0`, and `u₀ = (0, 0, -1940, 319)`:
the spectral stability hypotheses hold, yet `‖(I_t ⊗ P) err¹‖_∞ = 90` and
`‖(I_t ⊗ P) err²‖_∞ = 50610 / 319 > 30 = (α / (1 - α)) ‖(I_t ⊗ P) err¹‖_∞`. -/
theorem erratum_thm_single_P_vs_Pinv :
    let eig : Fin 2 → ℂ := ![0, 1 / 9]
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      match i.1, j.1 with | 0, 0 => 1 | 0, 1 => 10 | 1, 1 => 1 | _, _ => 0
    let A := P * Matrix.diagonal eig * P⁻¹
    let K := oneStepAllAtOnce 2 (rkStabilityMatrix backwardEulerTableau 1 A)
    let P_α := oneStepPrecond 2 ((1 / 4 : ℝ) : ℂ) (rkStabilityMatrix backwardEulerTableau 1 A)
    let u₀ : Fin 2 × Fin 2 → ℂ := fun p ↦
      match p.1.1, p.2.1 with | 1, 0 => -1940 | 1, 1 => 319 | _, _ => 0
    let Q_bad := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P
    IsUnit P ∧ IsRightHalfPlaneSpectrum A ∧ backwardEulerTableau.IsAStable ∧
      (∀ lam ∈ spectrum ℂ A, (backwardEulerTableau.stabilityPencil (-(1 : ℂ) * lam)).det ≠ 0 ∧
        ‖backwardEulerTableau.stabilityFunction (-(1 : ℂ) * lam)‖ ≤ 1) ∧
      IsUnit P_α ∧ K *ᵥ (0 : Fin 2 × Fin 2 → ℂ) = 0 ∧
      ‖Q_bad *ᵥ (precondIter K P_α 0 u₀ 1 - 0)‖ = 90 ∧
      ‖Q_bad *ᵥ (precondIter K P_α 0 u₀ 2 - 0)‖ = 50610 / 319 ∧
      ¬ (‖Q_bad *ᵥ (precondIter K P_α 0 u₀ 2 - 0)‖ ≤
        ((1 / 4 : ℝ) / (1 - (1 / 4 : ℝ))) * ‖Q_bad *ᵥ (precondIter K P_α 0 u₀ 1 - 0)‖) := by
  dsimp only
  set eig : Fin 2 → ℂ := ![0, 1 / 9]
  set P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 => 1 | 0, 1 => 10 | 1, 1 => 1 | _, _ => 0
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 => 1 | 0, 1 => -10 | 1, 1 => 1 | _, _ => 0
  have hPPinv : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply]
  have hPinvP : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply]
  have hPunit : IsUnit P := ⟨⟨P, Pinv, hPPinv, hPinvP⟩, rfl⟩
  have hPinv_eq : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hPPinv
  set A := P * Matrix.diagonal eig * P⁻¹
  have hspec : IsRightHalfPlaneSpectrum A :=
    (isRightHalfPlaneSpectrum_iff_forall_re_nonneg hPunit rfl).mpr fun j ↦ by
      fin_cases j <;> simp [eig]
  have hAstable : backwardEulerTableau.IsAStable := backwardEulerTableau_isAStable
  have hdet_stab : ∀ lam ∈ spectrum ℂ A,
      (backwardEulerTableau.stabilityPencil (-(1 : ℂ) * lam)).det ≠ 0 ∧
        ‖backwardEulerTableau.stabilityFunction (-(1 : ℂ) * lam)‖ ≤ 1 := fun lam hlam ↦ by
    have hre : (-(1 : ℂ) * lam).re ≤ 0 := by
      have := hspec lam hlam; simp only [neg_mul, Complex.neg_re, one_mul]; linarith
    exact hAstable (-(1 : ℂ) * lam) hre
  have hR_eq : rkStabilityMatrix backwardEulerTableau 1 A =
      P * Matrix.diagonal (![1, 9 / 10] : Fin 2 → ℂ) * P⁻¹ := by
    have hdet_j : ∀ j : Fin 2, (backwardEulerTableau.stabilityPencil (-(1 : ℂ) * eig j)).det ≠ 0 :=
      fun j ↦ (hdet_stab (eig j) ((mem_spectrum_iff_of_diagonalized hPunit rfl).mpr ⟨j, rfl⟩)).1
    rw [(rkStabilityMatrix_eq_conj_diagonal backwardEulerTableau 1 hPunit rfl hdet_j).2]
    refine congrArg (fun d ↦ P * Matrix.diagonal d * P⁻¹) (funext fun j ↦ ?_)
    fin_cases j
    · change backwardEulerTableau.stabilityFunction (-(1 : ℂ) * eig 0) = 1
      simp [eig]
    · change backwardEulerTableau.stabilityFunction (-(1 : ℂ) * eig 1) = 9 / 10
      have hne : -(1 : ℂ) * eig 1 ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp [eig] at this; norm_num at this
      rw [backwardEulerTableau_stabilityFunction hne]
      simp [eig]; norm_num
  let R_ex : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 => 1 | 0, 1 => -1 | 1, 1 => 9 / 10 | _, _ => 0
  have hR_mat_val : rkStabilityMatrix backwardEulerTableau 1 A = R_ex := by
    rw [hR_eq, hPinv_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv, R_ex, Matrix.mul_apply]
    norm_num
  rw [hR_mat_val]
  let K := oneStepAllAtOnce 2 R_ex
  let P_α := oneStepPrecond 2 ((1 / 4 : ℝ) : ℂ) R_ex
  let u₀ : Fin 2 × Fin 2 → ℂ := fun p ↦
    match p.1.1, p.2.1 with | 1, 0 => -1940 | 1, 1 => 319 | _, _ => 0
  let Q_bad := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P
  have hPα_unit : IsUnit P_α := by
    change IsUnit (oneStepPrecond 2 ((1 / 4 : ℝ) : ℂ) R_ex)
    rw [← hR_mat_val, hR_eq]
    exact isUnit_oneStepPrecond_of_norm_le_one hPunit (fun j ↦ by fin_cases j <;> norm_num)
      (by norm_num) (by norm_num)
  let u₁ : Fin 2 × Fin 2 → ℂ := fun p ↦
    match p.1.1, p.2.1 with
    | 0, 0 => -810 | 0, 1 => 90
    | 1, 0 => 900 | 1, 1 => -81
    | _, _ => 0
  have hu1_val : precondIter K P_α 0 u₀ 1 = u₁ := by
    have hsolve : P_α *ᵥ u₁ = (P_α - K) *ᵥ u₀ := by
      ext ⟨n, j⟩; fin_cases n <;> fin_cases j <;>
        simp [P_α, K, oneStepPrecond_apply, oneStepAllAtOnce_apply, R_ex, u₀, u₁,
          Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
        norm_num
    have hstep1 :=
      precondIter_sub_eq_one_sub_inv_mul K P_α (uExact := 0) (Matrix.mulVec_zero K) u₀ 0
    simp only [sub_zero, precondIter_zero] at hstep1
    rw [hstep1, precondIter_step_eq_of_solve hPα_unit hsolve]
  let u₂ : Fin 2 × Fin 2 → ℂ := fun p ↦
    match p.1.1, p.2.1 with
    | 0, 0 => 36030 / 319 + 72900 / 319 | 0, 1 => -(7290 / 319)
    | 1, 0 => -(50610 / 319) - 65610 / 319 | 1, 1 => 6561 / 319
    | _, _ => 0
  have hu2_val : precondIter K P_α 0 u₀ 2 = u₂ := by
    have hsolve : P_α *ᵥ u₂ = (P_α - K) *ᵥ u₁ := by
      ext ⟨n, j⟩; fin_cases n <;> fin_cases j <;>
        simp [P_α, K, oneStepPrecond_apply, oneStepAllAtOnce_apply, R_ex, u₁, u₂,
          Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
        norm_num
    have hstep2 :=
      precondIter_sub_eq_one_sub_inv_mul K P_α (uExact := 0) (Matrix.mulVec_zero K) u₀ 1
    simp only [sub_zero] at hstep2
    rw [hstep2, hu1_val, precondIter_step_eq_of_solve hPα_unit hsolve]
  have hQ1 : Q_bad *ᵥ (precondIter K P_α 0 u₀ 1 - 0) = fun p ↦
      match p.1.1, p.2.1 with
      | 0, 0 => 90 | 0, 1 => 90 | 1, 0 => 90 | 1, 1 => -81 | _, _ => 0 := by
    rw [sub_zero, hu1_val]
    ext ⟨n, j⟩; fin_cases n <;> fin_cases j <;>
      simp [Q_bad, P, u₁, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  have hQ2 : Q_bad *ᵥ (precondIter K P_α 0 u₀ 2 - 0) = fun p ↦
      match p.1.1, p.2.1 with
      | 0, 0 => 36030 / 319 | 0, 1 => -(7290 / 319)
      | 1, 0 => -(50610 / 319) | 1, 1 => 6561 / 319 | _, _ => 0 := by
    rw [sub_zero, hu2_val]
    ext ⟨n, j⟩; fin_cases n <;> fin_cases j <;>
      simp [Q_bad, P, u₂, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  have hnorm1 : ‖Q_bad *ᵥ (precondIter K P_α 0 u₀ 1 - 0)‖ = 90 := by
    rw [hQ1]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨n, j⟩ ↦ ?_) ?_
    · fin_cases n <;> fin_cases j <;> norm_num
    · have hle := norm_le_pi_norm (fun p : Fin 2 × Fin 2 ↦
        match p.1.1, p.2.1 with
        | 0, 0 => (90 : ℂ) | 0, 1 => 90 | 1, 0 => 90 | 1, 1 => -81 | _, _ => 0) (0, 1)
      dsimp only at hle; norm_num at hle; exact hle
  have hnorm2 : ‖Q_bad *ᵥ (precondIter K P_α 0 u₀ 2 - 0)‖ = 50610 / 319 := by
    rw [hQ2]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨n, j⟩ ↦ ?_) ?_
    · fin_cases n <;> fin_cases j <;> norm_num
    · have hle := norm_le_pi_norm (fun p : Fin 2 × Fin 2 ↦
        match p.1.1, p.2.1 with
        | 0, 0 => (36030 / 319 : ℂ) | 0, 1 => -(7290 / 319)
        | 1, 0 => -(50610 / 319) | 1, 1 => 6561 / 319 | _, _ => 0) (1, 0)
      dsimp only at hle; norm_num at hle; exact hle
  refine ⟨hPunit, hspec, hAstable, hdet_stab, hPα_unit, Matrix.mulVec_zero K, hnorm1, hnorm2, ?_⟩
  rw [hnorm1, hnorm2]
  norm_num

/-- **Necessity of `0 ≤ α < 1` for the contraction estimate**: for Backward Euler at `A = 0`
(`m = 1`, `N_t = 2`, `P = 1`, `α = 2`), spectral stability holds, yet `α / (1 - α) = -2 < 0`,
refuting `‖(I_t ⊗ P⁻¹) err^{k+1}‖ ≤ (α / (1 - α)) ‖(I_t ⊗ P⁻¹) err^k‖` at `k = 1`. -/
theorem erratum_thm_single_unbounded_alpha :
    let R0 := rkStabilityMatrix backwardEulerTableau 1 (0 : Matrix (Fin 1) (Fin 1) ℂ)
    let K := oneStepAllAtOnce 2 R0
    let P_α := oneStepPrecond 2 ((2 : ℝ) : ℂ) R0
    let u₀ : Fin 2 × Fin 1 → ℂ := fun p ↦ if p.1 = 1 then 1 else 0
    IsRightHalfPlaneSpectrum (0 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      (∀ lam ∈ spectrum ℂ (0 : Matrix (Fin 1) (Fin 1) ℂ),
        ‖backwardEulerTableau.stabilityFunction (-(1 : ℂ) * lam)‖ ≤ 1) ∧
      IsUnit P_α ∧
      ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
          (precondIter K P_α 0 u₀ 1 - 0)‖ = 2 ∧
      ¬ (‖((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
            (precondIter K P_α 0 u₀ 2 - 0)‖ ≤
          ((2 : ℝ) / (1 - (2 : ℝ))) *
            ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
              (precondIter K P_α 0 u₀ 1 - 0)‖) := by
  dsimp only
  have hP1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℂ) := isUnit_one
  have hA0 : (0 : Matrix (Fin 1) (Fin 1) ℂ) =
      1 * Matrix.diagonal 0 * (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ := by simp
  have hspec : IsRightHalfPlaneSpectrum (0 : Matrix (Fin 1) (Fin 1) ℂ) :=
    (isRightHalfPlaneSpectrum_iff_forall_re_nonneg hP1 hA0).mpr fun _ ↦ by simp
  have hstab : ∀ lam ∈ spectrum ℂ (0 : Matrix (Fin 1) (Fin 1) ℂ),
      ‖backwardEulerTableau.stabilityFunction (-(1 : ℂ) * lam)‖ ≤ 1 := fun lam hlam ↦ by
    obtain ⟨j, rfl⟩ := (mem_spectrum_iff_of_diagonalized hP1 hA0).mp hlam
    simp
  have hR1 : rkStabilityMatrix backwardEulerTableau 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    have hdet0 : ∀ j : Fin 1,
        (backwardEulerTableau.stabilityPencil (-(1 : ℂ) * (0 : Fin 1 → ℂ) j)).det ≠ 0 := by
      simp
    rw [(rkStabilityMatrix_eq_conj_diagonal backwardEulerTableau 1 hP1 hA0 hdet0).2]
    simp
  rw [hR1]
  set K := oneStepAllAtOnce 2 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  set P_α := oneStepPrecond 2 ((2 : ℝ) : ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
  set u₀ : Fin 2 × Fin 1 → ℂ := fun p ↦ if p.1 = 1 then 1 else 0
  have hPα_unit : IsUnit P_α := by
    let Pinv : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
      Matrix.of fun p q ↦
        match p.1.1, q.1.1 with
        | 0, 0 => -1 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => -1 | _, _ => 0
    have hmul1 : P_α * Pinv = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [P_α, oneStepPrecond_apply, Pinv, Matrix.mul_apply, Fintype.sum_prod_type] <;>
        norm_num
    have hmul2 : Pinv * P_α = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [P_α, oneStepPrecond_apply, Pinv, Matrix.mul_apply, Fintype.sum_prod_type] <;>
        norm_num
    exact ⟨⟨P_α, Pinv, hmul1, hmul2⟩, rfl⟩
  let u₁ : Fin 2 × Fin 1 → ℂ := fun p ↦ if p.1 = 0 then -2 else 2
  have hu1 : precondIter K P_α 0 u₀ 1 = u₁ := by
    have hsolve : P_α *ᵥ u₁ = (P_α - K) *ᵥ u₀ := by
      ext ⟨i, a⟩; fin_cases i <;> fin_cases a <;>
        simp [P_α, K, oneStepPrecond_apply, oneStepAllAtOnce_apply, u₀, u₁,
          Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      norm_num
    have hstep1 :=
      precondIter_sub_eq_one_sub_inv_mul K P_α (uExact := 0) (Matrix.mulVec_zero K) u₀ 0
    simp only [sub_zero, precondIter_zero] at hstep1
    rw [hstep1, precondIter_step_eq_of_solve hPα_unit hsolve]
  have hnorm1 : ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
      (precondIter K P_α 0 u₀ 1 - 0)‖ = 2 := by
    rw [Matrix.one_kronecker_one, Matrix.one_mulVec, sub_zero, hu1]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨i, a⟩ ↦ ?_) ?_
    · fin_cases i <;> fin_cases a <;> (dsimp only [u₁]; simp)
    · simpa [u₁] using norm_le_pi_norm u₁ (1, 0)
  refine ⟨hspec, hstab, hPα_unit, hnorm1, ?_⟩
  rw [hnorm1]
  intro hbad
  have hnonneg : 0 ≤ ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
      (precondIter K P_α 0 u₀ 2 - 0)‖ := norm_nonneg _
  linarith

end ErrataCounterexamples

end Papers.arxiv_2102_04646
