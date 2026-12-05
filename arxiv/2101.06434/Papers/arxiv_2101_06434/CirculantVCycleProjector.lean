module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.CirculantVCycleCoarse
public import Papers.arxiv_2101_06434.VCycle

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Block-Circulant V-Cycle Fourier Galerkin Projector and Repaired Lemma 4.7 Bounds

Formalization of the $2d \times 2d$ Fourier-block representation of the Galerkin projector
$\Pi_{2k, k}$ (`\eqref{eq:con_notay_block}`, `\eqref{eq:bound_1_2_vcycle}`, lines 1063–1148)
and the repaired uniform Galerkin-projector bounds for Lemma 4.7 (`\label{lem:convergence_vcycle}`)
in Section 4.2 of Bolten, Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard
Lean axioms.

## Main declarations

* `vCycleSymbolProjector`, `opNorm_vCycleSymbolProjector_add_pi`,
  `l2_opNorm_galerkinProjector_circulant_eq_max_grid`: $2d \times 2d$ Fourier-block
  representation reducing $\|\Pi_{2k, k}\|_2$ to the coarse Fourier grid.
* `opNorm_vCycleSymbolProjector_le_of_bounds`,
  `exists_galerkinProjector_blockCirculant_bounded`: sharp repaired Lemma 4.7 via uniform
  half-period bounds on `‖f θ * p θ * (coarseSymbol f p (2 * θ))⁻¹‖` and
  `‖p (θ + π) * (coarseSymbol f p (2 * θ))⁻¹‖`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

private lemma periodic_coarseSymbol_p {d : ℕ} {f p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : Function.Periodic f (2 * Real.pi)) (hp : Function.Periodic p (2 * Real.pi)) :
    Function.Periodic (coarseSymbol f p) (2 * Real.pi) := fun θ ↦ by
  have hhalf : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  have hhalf_pi : θ / 2 + Real.pi + Real.pi = θ / 2 + 2 * Real.pi := by ring
  rw [coarseSymbol_def, coarseSymbol_def, hhalf, hhalf_pi, hf (θ / 2), hp (θ / 2), add_comm]

private def aliasingPermEquiv (k d : ℕ) : (Fin (2 * k) × Fin d) ≃ (Fin k × (Fin 2 × Fin d)) where
  toFun := fun ⟨j, α⟩ ↦
    have hk : 0 < k := by have := j.isLt; omega
    (⟨j.val % k, Nat.mod_lt _ hk⟩, (⟨j.val / k, by
      have hj := j.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)⟩, α))
  invFun := fun ⟨i, ⟨b, α⟩⟩ ↦
    (⟨b.val * k + i.val, by have := b.isLt; have := i.isLt; nlinarith⟩, α)
  left_inv := fun ⟨j, α⟩ ↦ by
    ext
    · dsimp only
      have hdiv := Nat.div_add_mod j.val k
      nlinarith
    · rfl
  right_inv := fun ⟨i, ⟨b, α⟩⟩ ↦ by
    have hi := i.isLt; have hb := b.isLt
    have hmod : (b.val * k + i.val) % k = i.val := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hi]
    have hdiv : (b.val * k + i.val) / k = b.val := by
      have hk : 0 < k := by omega
      rw [mul_comm b.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt hi, add_zero]
    ext <;> simp [hmod, hdiv]

private lemma l2_opNorm_le_iff_of_nonneg {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ x : n → ℂ, ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖ := by
  refine ⟨fun h x ↦ (l2_opNorm_mulVec A (WithLp.toLp 2 x)).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
    fun h ↦ ?_⟩
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ h x.ofLp

private lemma l2_opNorm_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    (U X M : Matrix m m ℂ) (hUUH : U * Uᴴ = 1) (hUHU : Uᴴ * U = 1)
    (hconj : Uᴴ * X * U = M) : ‖X‖ = ‖M‖ := by
  have hnorm1 : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ norm_one.le
  have hU_norm : ‖U‖ ≤ 1 := by
    have h1 := l2_opNorm_conjTranspose_mul_self U
    rw [hUHU] at h1
    nlinarith [norm_nonneg U, sq_nonneg (‖U‖ - 1), hnorm1]
  have hUH_norm : ‖Uᴴ‖ ≤ 1 := by simpa only [l2_opNorm_conjTranspose] using hU_norm
  have hX_eq : X = U * M * Uᴴ := by
    rw [← hconj]
    calc X = (U * Uᴴ) * X * (U * Uᴴ) := by rw [hUUH, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * X * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  refine le_antisymm ?_ ?_
  · rw [hX_eq]
    calc ‖U * M * Uᴴ‖ ≤ ‖U * M‖ * ‖Uᴴ‖ := l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖M‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖M‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hU_norm (norm_nonneg _))
          hUH_norm (norm_nonneg _) (by positivity)
      _ = ‖M‖ := by ring
  · rw [← hconj]
    calc ‖Uᴴ * X * U‖ ≤ ‖Uᴴ * X‖ * ‖U‖ := l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖X‖) * ‖U‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖X‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hUH_norm (norm_nonneg _))
          hU_norm (norm_nonneg _) (by positivity)
      _ = ‖X‖ := by ring

private lemma l2_opNorm_blockDiag_perm {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {γ : Type*} [Fintype γ] [DecidableEq γ]
    (σ : γ ≃ α × β) (M : Matrix γ γ ℂ) (B : α → Matrix β β ℂ)
    (hM : ∀ i₁ i₂ u₁ u₂, M (σ.symm (i₁, u₁)) (σ.symm (i₂, u₂)) =
      if i₁ = i₂ then B i₁ u₁ u₂ else 0) :
    ‖M‖ = Finset.univ.sup' Finset.univ_nonempty fun i : α ↦ ‖B i‖ := by
  have hM_mulVec : ∀ (x : γ → ℂ) (i : α) (u₁ : β),
      (M *ᵥ x) (σ.symm (i, u₁)) = ((B i) *ᵥ (fun u₂ ↦ x (σ.symm (i, u₂)))) u₁ := fun x i u₁ ↦ by
    rw [mulVec, dotProduct, ← Equiv.sum_comp σ.symm, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [hM i i u₁, ↓reduceIte]; rfl
    · intro i₂ _ hi₂
      refine Finset.sum_eq_zero fun u₂ _ ↦ ?_
      rw [hM i i₂ u₁ u₂]
      simp [Ne.symm hi₂]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hM_norm_sq : ∀ x : γ → ℂ,
      ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 =
        ∑ i : α, ‖WithLp.toLp 2 (B i *ᵥ (fun u₂ ↦ x (σ.symm (i, u₂))))‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp σ.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    change ‖(M *ᵥ x) (σ.symm (i, u₁))‖ ^ 2 = ‖(B i *ᵥ fun u₂ ↦ x (σ.symm (i, u₂))) u₁‖ ^ 2
    rw [hM_mulVec]
  have hx_norm_sq : ∀ x : γ → ℂ,
      ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : α, ‖WithLp.toLp 2 (fun u₂ ↦ x (σ.symm (i, u₂)))‖ ^ 2 :=
    fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp σ.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
  set supNorm : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : α ↦ ‖B i‖
  obtain ⟨i₀⟩ := ‹Nonempty α›
  have hsup_nn : 0 ≤ supNorm :=
    (norm_nonneg (B i₀)).trans (Finset.le_sup' (fun i : α ↦ ‖B i‖) (Finset.mem_univ i₀))
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_le_iff_of_nonneg M hsup_nn]
    intro x
    have hsq : ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 ≤ (supNorm * ‖WithLp.toLp 2 x‖) ^ 2 := by
      rw [hM_norm_sq, mul_pow, hx_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set y := WithLp.toLp 2 (fun u₂ ↦ x (σ.symm (i, u₂)))
      set z := WithLp.toLp 2 (B i *ᵥ (fun u₂ ↦ x (σ.symm (i, u₂))))
      have hBi : ‖z‖ ≤ ‖B i‖ * ‖y‖ := l2_opNorm_mulVec (B i) y
      have hBsup : ‖B i‖ ≤ supNorm := Finset.le_sup' (fun j ↦ ‖B j‖) (Finset.mem_univ i)
      calc ‖z‖ ^ 2 ≤ (‖B i‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBi 2
        _ = ‖B i‖ ^ 2 * ‖y‖ ^ 2 := by ring
        _ ≤ supNorm ^ 2 * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hBsup 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hsup_nn (norm_nonneg _))).mp hsq
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [l2_opNorm_le_iff_of_nonneg (B i) (norm_nonneg M)]
    intro y
    let x : γ → ℂ := fun p ↦ if (σ p).1 = i then y (σ p).2 else 0
    have hx_block : ∀ j : α, (fun u₂ ↦ x (σ.symm (j, u₂))) = if j = i then y else 0 :=
      fun j ↦ by
        ext u₂; dsimp only [x]; rw [Equiv.apply_symm_apply]
        by_cases hj : j = i <;> simp [hj]
    have hx_norm : ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 y‖ := by
      have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
        rw [hx_norm_sq, Finset.sum_eq_single i]
        · simp [hx_block i]
        · intro j _ hj; simp [hx_block j, hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hMx_ge : ‖WithLp.toLp 2 (B i *ᵥ y)‖ ≤ ‖WithLp.toLp 2 (M *ᵥ x)‖ := by
      have hsq : ‖WithLp.toLp 2 (B i *ᵥ y)‖ ^ 2 ≤ ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 := by
        rw [hM_norm_sq]
        have hle := Finset.single_le_sum (f := fun j : α ↦
          ‖WithLp.toLp 2 (B j *ᵥ (fun u₂ ↦ x (σ.symm (j, u₂))))‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        simpa [hx_block i] using hle
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact hMx_ge.trans ((l2_opNorm_mulVec M (WithLp.toLp 2 x)).trans_eq (by rw [hx_norm]))

section VCycleSymbolProjector

/-- $2d \times 2d$ Fourier-block representation of the Galerkin projector
$\Pi_{2k, k} = P_{2k, k} (P_{2k, k}^{\mathrm{H}} \mathcal{A}_{2k}(\mathbf{f}) P_{2k, k})^{-1}
P_{2k, k}^{\mathrm{H}} \mathcal{A}_{2k}(\mathbf{f})$ on `Fin 2 × Fin d`:
$$\Pi_{\mathrm{sym}}(\mathbf{f}, \mathbf{p}, \theta) = \frac{1}{2}
\begin{bmatrix} \mathbf{p}(\theta) \\ \mathbf{p}(\theta + \pi) \end{bmatrix}
\hat{\mathbf{f}}(2\theta)^{-1}
\begin{bmatrix} \mathbf{p}(\theta)^{\mathrm{H}} &
  \mathbf{p}(\theta + \pi)^{\mathrm{H}} \end{bmatrix}
\begin{bmatrix} \mathbf{f}(\theta) & 0 \\ 0 & \mathbf{f}(\theta + \pi) \end{bmatrix}.$$ -/
noncomputable def vCycleSymbolProjector {d : ℕ} (f p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
  (2⁻¹ : ℂ) • (aliasingBlockCol p θ * (coarseSymbol f p (2 * θ))⁻¹ *
    (aliasingBlockCol p θ)ᴴ * aliasingBlockDiag f θ)

/-- Unfolded definition of `vCycleSymbolProjector`. -/
theorem vCycleSymbolProjector_def {d : ℕ} (f p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    vCycleSymbolProjector f p θ = (2⁻¹ : ℂ) • (aliasingBlockCol p θ *
      (coarseSymbol f p (2 * θ))⁻¹ * (aliasingBlockCol p θ)ᴴ * aliasingBlockDiag f θ) := by rfl

/-- Symmetry of the $l_2$ operator norm under shifting $\theta \mapsto \theta + \pi$:
`‖vCycleSymbolProjector f p (θ + Real.pi)‖ = ‖vCycleSymbolProjector f p θ‖` whenever `f` and `p`
are $2\pi$-periodic. -/
theorem opNorm_vCycleSymbolProjector_add_pi {d : ℕ} {f p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hp_per : Function.Periodic p (2 * Real.pi)) (θ : ℝ) :
    ‖vCycleSymbolProjector f p (θ + Real.pi)‖ = ‖vCycleSymbolProjector f p θ‖ := by
  let S : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
    of fun (b₁, α₁) (b₂, α₂) ↦ if b₁ ≠ b₂ ∧ α₁ = α₂ then 1 else 0
  have hS_unit : Sᴴ * S = 1 := by
    ext ⟨b₁, α₁⟩ ⟨b₂, α₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases b₁ <;> fin_cases b₂ <;>
      simp [S, conjTranspose_apply, of_apply, Matrix.one_apply, eq_comm (a := α₁)]
  have hS_herm : S.IsHermitian := by
    ext ⟨b₁, α₁⟩ ⟨b₂, α₂⟩
    by_cases h1 : b₁ ≠ b₂ ∧ α₁ = α₂ <;> simp [S, conjTranspose_apply, h1, eq_comm]
  have hS_sq : S * S = 1 := by
    calc S * S = Sᴴ * S := by rw [hS_herm.eq]
      _ = 1 := hS_unit
  have hS_norm : ‖S‖ ≤ 1 := by
    have hnorm1 : ‖(1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ norm_one.le
    have h1 := l2_opNorm_conjTranspose_mul_self S
    rw [hS_unit] at h1
    nlinarith [norm_nonneg S, sq_nonneg (‖S‖ - 1), hnorm1]
  have hadd2 : θ + Real.pi + Real.pi = θ + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
  have hp_pi : p (θ + Real.pi + Real.pi) = p θ := by rw [hadd2]; exact hp_per.int_mul 1 θ
  have hf_pi : f (θ + Real.pi + Real.pi) = f θ := by rw [hadd2]; exact hf_per.int_mul 1 θ
  have hcs_pi : coarseSymbol f p (2 * (θ + Real.pi)) = coarseSymbol f p (2 * θ) := by
    rw [show 2 * (θ + Real.pi) = 2 * θ + (1 : ℤ) * (2 * Real.pi) by push_cast; ring]
    exact (periodic_coarseSymbol_p hf_per hp_per).int_mul 1 (2 * θ)
  have hS_col : S * aliasingBlockCol p θ = aliasingBlockCol p (θ + Real.pi) := by
    ext ⟨b, α⟩ β
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_eq_single α,
      Finset.sum_eq_single α]
    · fin_cases b <;> simp [S, aliasingBlockCol_apply, hp_pi]
    · intro γ _ hγ; simp [S, hγ.symm]
    · intro h; exact absurd (Finset.mem_univ α) h
    · intro γ _ hγ; simp [S, hγ.symm]
    · intro h; exact absurd (Finset.mem_univ α) h
  have hSD : ∀ (b₁ : Fin 2) (α₁ : Fin d) (b : Fin 2) (γ : Fin d),
      (S * aliasingBlockDiag f θ) (b₁, α₁) (b, γ) =
        if b₁ + 1 = b then (if b = 0 then f θ α₁ γ else f (θ + Real.pi) α₁ γ) else 0 := by
    intro b₁ α₁ b γ
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_eq_single α₁,
      Finset.sum_eq_single α₁]
    · fin_cases b₁ <;> fin_cases b <;> simp [S, aliasingBlockDiag_apply]
    · intro γ' _ hγ'; simp [S, hγ'.symm]
    · intro h; exact absurd (Finset.mem_univ α₁) h
    · intro γ' _ hγ'; simp [S, hγ'.symm]
    · intro h; exact absurd (Finset.mem_univ α₁) h
  have hS_diag : S * aliasingBlockDiag f θ * S = aliasingBlockDiag f (θ + Real.pi) := by
    ext ⟨b₁, α₁⟩ ⟨b₂, α₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_eq_single α₂,
      Finset.sum_eq_single α₂]
    · fin_cases b₁ <;> fin_cases b₂ <;> simp [hSD, S, aliasingBlockDiag_apply, hf_pi]
    · intro γ _ hγ; simp [S, hγ]
    · intro h; exact absurd (Finset.mem_univ α₂) h
    · intro γ _ hγ; simp [S, hγ]
    · intro h; exact absurd (Finset.mem_univ α₂) h
  have hconj_eq :
      S * vCycleSymbolProjector f p θ * S = vCycleSymbolProjector f p (θ + Real.pi) := by
    have hcol_H : (aliasingBlockCol p θ)ᴴ * S = (aliasingBlockCol p (θ + Real.pi))ᴴ := by
      rw [← hS_col, conjTranspose_mul, hS_herm.eq]
    rw [vCycleSymbolProjector_def, vCycleSymbolProjector_def, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc S * (aliasingBlockCol p θ * (coarseSymbol f p (2 * θ))⁻¹ *
            (aliasingBlockCol p θ)ᴴ * aliasingBlockDiag f θ) * S
        = (S * aliasingBlockCol p θ) * (coarseSymbol f p (2 * θ))⁻¹ *
            ((aliasingBlockCol p θ)ᴴ * (S * S) * aliasingBlockDiag f θ) * S := by
          rw [hS_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = aliasingBlockCol p (θ + Real.pi) * (coarseSymbol f p (2 * (θ + Real.pi)))⁻¹ *
            ((aliasingBlockCol p θ)ᴴ * S) * (S * aliasingBlockDiag f θ * S) := by
          rw [hS_col, hcs_pi]; simp only [Matrix.mul_assoc]
      _ = aliasingBlockCol p (θ + Real.pi) * (coarseSymbol f p (2 * (θ + Real.pi)))⁻¹ *
            (aliasingBlockCol p (θ + Real.pi))ᴴ * aliasingBlockDiag f (θ + Real.pi) := by
          rw [hcol_H, hS_diag]
  have hrev_eq : S * vCycleSymbolProjector f p (θ + Real.pi) * S = vCycleSymbolProjector f p θ := by
    rw [← hconj_eq]
    calc S * (S * vCycleSymbolProjector f p θ * S) * S
        = (S * S) * vCycleSymbolProjector f p θ * (S * S) := by simp only [Matrix.mul_assoc]
      _ = vCycleSymbolProjector f p θ := by rw [hS_sq, Matrix.one_mul, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · rw [← hconj_eq]
    calc ‖S * vCycleSymbolProjector f p θ * S‖
        ≤ ‖S * vCycleSymbolProjector f p θ‖ * ‖S‖ := l2_opNorm_mul _ _
      _ ≤ (‖S‖ * ‖vCycleSymbolProjector f p θ‖) * ‖S‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg S)
      _ ≤ (1 * ‖vCycleSymbolProjector f p θ‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)) hS_norm
            (norm_nonneg S) (by positivity)
      _ = ‖vCycleSymbolProjector f p θ‖ := by ring
  · rw [← hrev_eq]
    calc ‖S * vCycleSymbolProjector f p (θ + Real.pi) * S‖
        ≤ ‖S * vCycleSymbolProjector f p (θ + Real.pi)‖ * ‖S‖ := l2_opNorm_mul _ _
      _ ≤ (‖S‖ * ‖vCycleSymbolProjector f p (θ + Real.pi)‖) * ‖S‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg S)
      _ ≤ (1 * ‖vCycleSymbolProjector f p (θ + Real.pi)‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)) hS_norm
            (norm_nonneg S) (by positivity)
      _ = ‖vCycleSymbolProjector f p (θ + Real.pi)‖ := by ring

private lemma unitary_blockDiag_coarse_inv (k : ℕ) [NeZero k] {d : ℕ}
    (f p : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hc_unit : ∀ i : Fin k, IsUnit (coarseSymbol f p (fourierGridPoint k i)).det) :
    let P := circulantProjector k p
    let A := blockCirculant (2 * k) f
    let U₁ : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ := unitaryDFT1D k ⊗ₖ 1
    U₁ᴴ * (amgCoarseMatrix Pᴴ A P)⁻¹ * U₁ =
      blockDiagGrid k (fun θ ↦ (coarseSymbol f p θ)⁻¹) := by
  intro P A U₁
  have hU₁_mul : U₁ * U₁ᴴ = 1 := unitaryDFT1D_kronecker_one_mul_conjTranspose k d
  have hU₁_adj_mul : U₁ᴴ * U₁ = 1 := conjTranspose_mul_unitaryDFT1D_kronecker_one k d
  have hAc_diag : U₁ᴴ * (amgCoarseMatrix Pᴴ A P) * U₁ = blockDiagGrid k (coarseSymbol f p) := by
    rw [amgCoarseMatrix_def, show Pᴴ * A * P = blockCirculant k (coarseSymbol f p) from
        conjTranspose_circulantProjector_mul_blockCirculant k f p, blockCirculant_def]
    have hassoc : U₁ᴴ * ((unitaryDFT1D k ⊗ₖ 1) * blockDiagGrid k (coarseSymbol f p) *
          ((unitaryDFT1D k)ᴴ ⊗ₖ 1)) * U₁ =
        (U₁ᴴ * U₁) * blockDiagGrid k (coarseSymbol f p) * (U₁ᴴ * U₁) := by
      simp only [U₁, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
    rw [hassoc, hU₁_adj_mul, Matrix.one_mul, Matrix.mul_one]
  let invD := blockDiagGrid k (fun θ ↦ (coarseSymbol f p θ)⁻¹)
  have hdiag_inv : blockDiagGrid k (coarseSymbol f p) * invD = 1 := by
    ext ⟨i₁, α⟩ ⟨i₂, β⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hi : i₁ = i₂
    · subst hi; rw [Finset.sum_eq_single i₁]
      · have hprod : coarseSymbol f p (fourierGridPoint k i₁) *
            (coarseSymbol f p (fourierGridPoint k i₁))⁻¹ = 1 :=
          mul_nonsing_inv _ (hc_unit i₁)
        simpa [invD, Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff] using
          congr_fun (congr_fun hprod α) β
      · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hm.symm]
      · intro habs; exact absurd (Finset.mem_univ i₁) habs
    · simp only [Matrix.one_apply, Prod.mk.injEq, hi, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases hm : i₁ = m
      · subst hm; simp [invD, hi]
      · simp [invD, hm]
  have hinv_diag : invD * blockDiagGrid k (coarseSymbol f p) = 1 := by
    ext ⟨i₁, α⟩ ⟨i₂, β⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hi : i₁ = i₂
    · subst hi; rw [Finset.sum_eq_single i₁]
      · have hprod : (coarseSymbol f p (fourierGridPoint k i₁))⁻¹ *
            coarseSymbol f p (fourierGridPoint k i₁) = 1 :=
          nonsing_inv_mul _ (hc_unit i₁)
        simpa [invD, Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff] using
          congr_fun (congr_fun hprod α) β
      · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [invD, hm.symm]
      · intro habs; exact absurd (Finset.mem_univ i₁) habs
    · simp only [Matrix.one_apply, Prod.mk.injEq, hi, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases hm : i₁ = m
      · subst hm; simp [invD, hi]
      · simp [invD, hm]
  have hdet_P : IsUnit (amgCoarseMatrix Pᴴ A P).det := by
    have hunit_diag : IsUnit (blockDiagGrid k (coarseSymbol f p)).det :=
      (blockDiagGrid k (coarseSymbol f p)).isUnit_iff_isUnit_det.mp
        ⟨⟨blockDiagGrid k (coarseSymbol f p), invD, hdiag_inv, hinv_diag⟩, rfl⟩
    have hconj_eq : amgCoarseMatrix Pᴴ A P =
        U₁ * blockDiagGrid k (coarseSymbol f p) * U₁ᴴ := by
      rw [amgCoarseMatrix_def, show Pᴴ * A * P = blockCirculant k (coarseSymbol f p) from
        conjTranspose_circulantProjector_mul_blockCirculant k f p, blockCirculant_def]
      simp only [U₁, conjTranspose_kronecker, conjTranspose_one]
    have hdet_U₁ : IsUnit U₁.det :=
      (Matrix.isUnit_iff_isUnit_det U₁).mp ⟨⟨U₁, U₁ᴴ, hU₁_mul, hU₁_adj_mul⟩, rfl⟩
    have hdet_U₁H : IsUnit U₁ᴴ.det :=
      (Matrix.isUnit_iff_isUnit_det U₁ᴴ).mp ⟨⟨U₁ᴴ, U₁, hU₁_adj_mul, hU₁_mul⟩, rfl⟩
    rw [hconj_eq, det_mul, det_mul]
    exact (hdet_U₁.mul hunit_diag).mul hdet_U₁H
  refine (Matrix.inv_eq_right_inv (A := U₁ᴴ * amgCoarseMatrix Pᴴ A P * U₁) ?_).symm.trans ?_
  · calc (U₁ᴴ * amgCoarseMatrix Pᴴ A P * U₁) * (U₁ᴴ * (amgCoarseMatrix Pᴴ A P)⁻¹ * U₁)
        = U₁ᴴ * (amgCoarseMatrix Pᴴ A P * (U₁ * U₁ᴴ) * (amgCoarseMatrix Pᴴ A P)⁻¹) * U₁ := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hU₁_mul, Matrix.mul_one, mul_nonsing_inv _ hdet_P, Matrix.mul_one, hU₁_adj_mul]
  · refine Matrix.inv_eq_right_inv ?_; rw [hAc_diag]; exact hdiag_inv

/-- Exact Fourier block-diagonalization formula for the Galerkin projector norm
$\|\Pi_{2k, k}\|_2$ (`\eqref{eq:con_notay_block}`, lines 1072–1128):
when `coarseSymbol f p (fourierGridPoint k i)` is invertible (e.g. `PosDef`) for all `i : Fin k`,
`‖galerkinProjector (blockCirculant (2 * k) f) (circulantProjector k p)‖` equals the maximum over
`i : Fin k` of `‖vCycleSymbolProjector f p (fourierGridPoint (2 * k) ⟨i.val, _⟩)‖`. -/
theorem l2_opNorm_galerkinProjector_circulant_eq_max_grid (k : ℕ) [NeZero k] {d : ℕ}
    (f p : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hc_unit : ∀ i : Fin k, IsUnit (coarseSymbol f p (fourierGridPoint k i)).det) :
    let P := circulantProjector k p
    let A := blockCirculant (2 * k) f
    ‖galerkinProjector A P‖ =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦
        ‖vCycleSymbolProjector f p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩)‖ := by
  intro P A
  have : NeZero (2 * k) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne k)⟩
  let U₂ : Matrix (Fin (2 * k) × Fin d) (Fin (2 * k) × Fin d) ℂ := unitaryDFT1D (2 * k) ⊗ₖ 1
  let U₁ : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ := unitaryDFT1D k ⊗ₖ 1
  let B : Matrix (Fin (2 * k) × Fin d) (Fin k × Fin d) ℂ := U₂ᴴ * P * U₁
  have hU₂_mul : U₂ * U₂ᴴ = 1 := unitaryDFT1D_kronecker_one_mul_conjTranspose (2 * k) d
  have hU₂_adj_mul : U₂ᴴ * U₂ = 1 := conjTranspose_mul_unitaryDFT1D_kronecker_one (2 * k) d
  have hU₁_mul : U₁ * U₁ᴴ = 1 := unitaryDFT1D_kronecker_one_mul_conjTranspose k d
  have hB_eq : B = of fun (j, α) (i, β) ↦ if j.val % k = i.val then
      ((Real.sqrt 2 : ℂ)⁻¹ • p (fourierGridPoint (2 * k) j)) α β else 0 := by
    dsimp only [B, U₂, U₁, P]
    rw [conjTranspose_kronecker, conjTranspose_one]
    exact fourier_conj_circulantProjector k p
  have hAc_inv := unitary_blockDiag_coarse_inv k f p hc_unit
  let Mmat := B * blockDiagGrid k (fun θ ↦ (coarseSymbol f p θ)⁻¹) * Bᴴ * blockDiagGrid (2 * k) f
  have hFourier_proj : U₂ᴴ * galerkinProjector A P * U₂ = Mmat := by
    have hP_B : U₂ᴴ * P = B * U₁ᴴ := by
      dsimp only [B]; simp only [Matrix.mul_assoc, hU₁_mul, Matrix.mul_one]
    have hPH_B : Pᴴ * U₂ = U₁ * Bᴴ := by
      have := congrArg Matrix.conjTranspose hP_B
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using this
    have hA_diag : U₂ᴴ * A * U₂ = blockDiagGrid (2 * k) f := by
      rw [show A = blockCirculant (2 * k) f from rfl, blockCirculant_def]
      have hassoc : U₂ᴴ * ((unitaryDFT1D (2 * k) ⊗ₖ 1) * blockDiagGrid (2 * k) f *
            ((unitaryDFT1D (2 * k))ᴴ ⊗ₖ 1)) * U₂ =
          (U₂ᴴ * U₂) * blockDiagGrid (2 * k) f * (U₂ᴴ * U₂) := by
        simp only [U₂, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
      rw [hassoc, hU₂_adj_mul, Matrix.one_mul, Matrix.mul_one]
    rw [galerkinProjector_def, amgCoarseCorrection_def]
    calc U₂ᴴ * (P * (amgCoarseMatrix Pᴴ A P)⁻¹ * Pᴴ * A) * U₂
        = U₂ᴴ * P * (amgCoarseMatrix Pᴴ A P)⁻¹ * Pᴴ * (U₂ * U₂ᴴ) * A * U₂ := by
            rw [hU₂_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U₂ᴴ * P) * (amgCoarseMatrix Pᴴ A P)⁻¹ * (Pᴴ * U₂) * (U₂ᴴ * A * U₂) := by
            simp only [Matrix.mul_assoc]
      _ = B * (U₁ᴴ * (amgCoarseMatrix Pᴴ A P)⁻¹ * U₁) * Bᴴ * blockDiagGrid (2 * k) f := by
            rw [hP_B, hPH_B, hA_diag]; simp only [Matrix.mul_assoc]
      _ = Mmat := by dsimp only [Mmat]; rw [hAc_inv]
  let σ := aliasingPermEquiv k d
  have hM_perm : ∀ i₁ i₂ : Fin k, ∀ u₁ u₂ : Fin 2 × Fin d,
      Mmat (σ.symm (i₁, u₁)) (σ.symm (i₂, u₂)) =
        if i₁ = i₂ then
          vCycleSymbolProjector f p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩) u₁ u₂
        else 0 := by
    intro i₁ i₂ ⟨b₁, α₁⟩ ⟨b₂, α₂⟩
    have hσ_mod : ∀ (i : Fin k) (b : Fin 2) (α : Fin d), (σ.symm (i, (b, α))).1.val % k = i.val :=
      fun i b _ ↦ by dsimp [σ, aliasingPermEquiv]; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt i.isLt]
    have hσ_snd : ∀ (i : Fin k) (b : Fin 2) (α : Fin d), (σ.symm (i, (b, α))).2 = α :=
      fun _ _ _ ↦ rfl
    have hσ_grid : ∀ (i : Fin k) (b : Fin 2) (α : Fin d),
        fourierGridPoint (2 * k) (σ.symm (i, (b, α))).1 =
          if b = 0 then fourierGridPoint (2 * k) ⟨i.val, by omega⟩
          else fourierGridPoint (2 * k) ⟨i.val, by omega⟩ + Real.pi := by
      intro i b α
      fin_cases b
      · simp [σ, aliasingPermEquiv]
      · change fourierGridPoint (2 * k) (σ.symm (i, (1, α))).1 =
          fourierGridPoint (2 * k) ⟨i.val, by omega⟩ + Real.pi
        have h1 : (1 : Fin 2).val * k + i.val = i.val + k := by simp; ring
        have hpi : fourierGridPoint (2 * k) (σ.symm (i, (1, α))).1 =
            fourierGridPoint (2 * k) ⟨i.val + k, by have := i.isLt; omega⟩ := by
          congr 1; exact Fin.ext (by dsimp [σ, aliasingPermEquiv]; exact h1)
        exact hpi.trans (fourierGridPoint_add_half i)
    have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by positivity), Complex.ofReal_ofNat]
    have hdiag_mul : ∀ x : Fin (2 * k) × Fin d,
        Mmat x (σ.symm (i₂, (b₂, α₂))) =
          ∑ γ₂ : Fin d,
            (B * blockDiagGrid k (fun θ ↦ (coarseSymbol f p θ)⁻¹) * Bᴴ) x
              ((σ.symm (i₂, (b₂, α₂))).1, γ₂) *
            f (fourierGridPoint (2 * k) (σ.symm (i₂, (b₂, α₂))).1) γ₂ α₂ := fun x ↦ by
      dsimp only [Mmat]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (σ.symm (i₂, (b₂, α₂))).1]
      · simp [blockDiagGrid_apply, hσ_snd]
      · intro j _ hj; exact Finset.sum_eq_zero fun _ _ ↦ by simp [blockDiagGrid_apply, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmid_entry : ∀ i_1 i_2 : Fin k, ∀ u_1 u_2 : Fin 2 × Fin d,
        (B * blockDiagGrid k (fun θ ↦ (coarseSymbol f p θ)⁻¹) * Bᴴ)
          (σ.symm (i_1, u_1)) (σ.symm (i_2, u_2)) =
          if i_1 = i_2 then
            ((2⁻¹ : ℂ) • (aliasingBlockCol p (fourierGridPoint (2 * k) ⟨i_1.val, by omega⟩) *
              (coarseSymbol f p (2 * fourierGridPoint (2 * k) ⟨i_1.val, by omega⟩))⁻¹ *
              (aliasingBlockCol p (fourierGridPoint (2 * k) ⟨i_1.val, by omega⟩))ᴴ)) u_1 u_2
          else 0 := by
      intro i_1 i_2 ⟨c₁, ρ₁⟩ ⟨c₂, ρ₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hi' : i_1 = i_2
      · subst hi'; simp only [↓reduceIte]
        set θ₀ : ℝ := fourierGridPoint (2 * k) ⟨i_1.val, by omega⟩
        have hB1 : ∀ γ₁ : Fin d, B (σ.symm (i_1, (c₁, ρ₁))) (i_1, γ₁) =
            (Real.sqrt 2 : ℂ)⁻¹ * aliasingBlockCol p θ₀ (c₁, ρ₁) γ₁ := fun γ₁ ↦ by
          rw [hB_eq, of_apply]
          simp only [hσ_mod, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, aliasingBlockCol_apply,
            hσ_grid, hσ_snd]
          by_cases hc : c₁ = 0 <;> simp [hc, θ₀]
        have hB2 : ∀ γ₂ : Fin d, Bᴴ (i_1, γ₂) (σ.symm (i_1, (c₂, ρ₂))) =
            star (Real.sqrt 2 : ℂ)⁻¹ * (aliasingBlockCol p θ₀)ᴴ γ₂ (c₂, ρ₂) := fun γ₂ ↦ by
          rw [conjTranspose_apply, hB_eq, of_apply]
          simp only [hσ_mod, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, star_mul,
            conjTranspose_apply, aliasingBlockCol_apply, hσ_grid, hσ_snd]
          rw [mul_comm]
          by_cases hc : c₂ = 0 <;> simp [hc, θ₀]
        have hdouble : fourierGridPoint k i_1 = 2 * θ₀ := by
          dsimp only [θ₀]; rw [← fourierGridPoint_div_two i_1]; ring
        rw [Finset.sum_eq_single i_1]
        · have hcol : ∀ γ₂ : Fin d,
              (∑ m : Fin k, ∑ γ₁ : Fin d, B (σ.symm (i_1, (c₁, ρ₁))) (m, γ₁) *
                blockDiagGrid k (fun θ ↦ (coarseSymbol f p θ)⁻¹) (m, γ₁) (i_1, γ₂)) =
              ∑ γ₁ : Fin d, ((Real.sqrt 2 : ℂ)⁻¹ * aliasingBlockCol p θ₀ (c₁, ρ₁) γ₁) *
                (coarseSymbol f p (2 * θ₀))⁻¹ γ₁ γ₂ := fun γ₂ ↦ by
            rw [Finset.sum_eq_single i_1]
            · simp only [blockDiagGrid_apply, ↓reduceIte, hdouble]
              refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_; rw [hB1 γ₁]
            · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [blockDiagGrid_apply, hm]
            · intro h; exact absurd (Finset.mem_univ i_1) h
          simp_rw [Matrix.mul_apply, Fintype.sum_prod_type]
          calc ∑ γ₂ : Fin d,
                  (∑ m : Fin k, ∑ γ₁ : Fin d, B (σ.symm (i_1, (c₁, ρ₁))) (m, γ₁) *
                    blockDiagGrid k (fun θ ↦ (coarseSymbol f p θ)⁻¹) (m, γ₁) (i_1, γ₂)) *
                    Bᴴ (i_1, γ₂) (σ.symm (i_1, (c₂, ρ₂)))
              = ∑ γ₂ : Fin d,
                  (∑ γ₁ : Fin d, ((Real.sqrt 2 : ℂ)⁻¹ * aliasingBlockCol p θ₀ (c₁, ρ₁) γ₁) *
                    (coarseSymbol f p (2 * θ₀))⁻¹ γ₁ γ₂) *
                  (star (Real.sqrt 2 : ℂ)⁻¹ * (aliasingBlockCol p θ₀)ᴴ γ₂ (c₂, ρ₂)) := by
                refine Finset.sum_congr rfl fun γ₂ _ ↦ by rw [hcol γ₂, hB2 γ₂]
            _ = ((Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹) *
                  ∑ γ₂ : Fin d,
                    (∑ γ₁ : Fin d, aliasingBlockCol p θ₀ (c₁, ρ₁) γ₁ *
                      (coarseSymbol f p (2 * θ₀))⁻¹ γ₁ γ₂) *
                    (aliasingBlockCol p θ₀)ᴴ γ₂ (c₂, ρ₂) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
                have hinner :
                    (∑ γ₁ : Fin d, ((Real.sqrt 2 : ℂ)⁻¹ * aliasingBlockCol p θ₀ (c₁, ρ₁) γ₁) *
                      (coarseSymbol f p (2 * θ₀))⁻¹ γ₁ γ₂) =
                    (Real.sqrt 2 : ℂ)⁻¹ * ∑ γ₁ : Fin d,
                      aliasingBlockCol p θ₀ (c₁, ρ₁) γ₁ * (coarseSymbol f p (2 * θ₀))⁻¹ γ₁ γ₂ := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun γ₁ _ ↦ by ring
                rw [hinner]; ring
            _ = (2⁻¹ : ℂ) *
                  ((aliasingBlockCol p θ₀ * (coarseSymbol f p (2 * θ₀))⁻¹ *
                    (aliasingBlockCol p θ₀)ᴴ) (c₁, ρ₁) (c₂, ρ₂)) := by
                rw [hsq2]
                simp_rw [Matrix.mul_apply]
        · intro m _ hm
          refine Finset.sum_eq_zero fun γ₂ _ ↦ ?_
          have hm' : i_1.val ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
          have hBm : Bᴴ (m, γ₂) (σ.symm (i_1, (c₂, ρ₂))) = 0 := by
            simp [conjTranspose_apply, hB_eq, hσ_mod, hm']
          rw [hBm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i_1) h
      · simp only [hi', ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun γ₂ _ ↦ ?_
        by_cases hm : m = i_2
        · rw [hm]
          have hleft : (B * blockDiagGrid k (fun θ ↦ (coarseSymbol f p θ)⁻¹))
              (σ.symm (i_1, (c₁, ρ₁))) (i_2, γ₂) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun γ₁ _ ↦ ?_
            by_cases hm' : m' = i_2
            · rw [hm']
              have hne : i_1.val ≠ i_2.val := fun h ↦ hi' (Fin.ext h)
              simp [hB_eq, of_apply, hσ_mod, hne]
            · simp [blockDiagGrid_apply, hm']
          rw [hleft, zero_mul]
        · have hm' : i_2.val ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
          have hBm : Bᴴ (m, γ₂) (σ.symm (i_2, (c₂, ρ₂))) = 0 := by
            simp [conjTranspose_apply, hB_eq, hσ_mod, hm']
          rw [hBm, mul_zero]
    rw [hdiag_mul]
    have hperm_pair : ∀ γ₂ : Fin d, ((σ.symm (i₂, (b₂, α₂))).1, γ₂) = σ.symm (i₂, (b₂, γ₂)) :=
      fun γ₂ ↦ by fin_cases b₂ <;> rfl
    simp_rw [hperm_pair]
    have hmid_sub : ∀ γ₂ : Fin d,
        (B * blockDiagGrid k (fun θ ↦ (coarseSymbol f p θ)⁻¹) * Bᴴ)
          (σ.symm (i₁, (b₁, α₁))) (σ.symm (i₂, (b₂, γ₂))) =
          if i₁ = i₂ then
            ((2⁻¹ : ℂ) • (aliasingBlockCol p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩) *
              (coarseSymbol f p (2 * fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩))⁻¹ *
              (aliasingBlockCol p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩))ᴴ))
              (b₁, α₁) (b₂, γ₂)
          else 0 := fun γ₂ ↦ hmid_entry i₁ i₂ (b₁, α₁) (b₂, γ₂)
    simp_rw [hmid_sub]
    by_cases hi : i₁ = i₂
    · subst hi; simp only [↓reduceIte]
      rw [vCycleSymbolProjector_def, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single b₂]
      · simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, aliasingBlockDiag_apply,
          ↓reduceIte, hσ_grid]
        refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
        by_cases hb₂ : b₂ = 0 <;> simp [hb₂, mul_assoc]
      · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [aliasingBlockDiag_apply, hb']
      · intro h; exact absurd (Finset.mem_univ b₂) h
    · simp [hi]
  rw [l2_opNorm_unitary_conj U₂ (galerkinProjector A P) Mmat hU₂_mul hU₂_adj_mul hFourier_proj]
  exact l2_opNorm_blockDiag_perm σ Mmat
    (fun i ↦ vCycleSymbolProjector f p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩)) hM_perm

end VCycleSymbolProjector

section RepairedLemmaFourSeven


/-- **Repaired Lemma 4.7 (uniform symbol bound)**: if `(coarseSymbol f p (2 * θ)).PosDef`,
`‖f θ * p θ * (coarseSymbol f p (2 * θ))⁻¹‖ ≤ M₁`,
`‖p (θ + π) * (coarseSymbol f p (2 * θ))⁻¹‖ ≤ M₂`,
`‖p θ‖ ≤ M_p`, `‖p (θ + π)‖ ≤ M_p`, and `‖f (θ + π)‖ ≤ M_f`, then
`‖vCycleSymbolProjector f p θ‖ ≤ 2 * M_p * (M₁ + M_f * M₂)`.
Notice how the two exact conditions in `\eqref{eq:bound_1_2_vcycle}` — bounding
`‖f θ * p θ * (coarseSymbol f p (2 * θ))⁻¹‖` and `‖p (θ + π) * (coarseSymbol f p (2 * θ))⁻¹‖` —
jointly bound all four $d \times d$ blocks of `vCycleSymbolProjector f p θ` (using adjoint symmetry
`‖Aᴴ‖ = ‖A‖` for the transpose cross-blocks!). -/
theorem opNorm_vCycleSymbolProjector_le_of_bounds {d : ℕ}
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ : ℝ}
    (hf_herm : ∀ t, (f t).IsHermitian)
    (hcs_herm : (coarseSymbol f p (2 * θ)).IsHermitian)
    {M₁ M₂ M_p M_f : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hM₁ : ‖f θ * p θ * (coarseSymbol f p (2 * θ))⁻¹‖ ≤ M₁)
    (hM₂ : ‖p (θ + Real.pi) * (coarseSymbol f p (2 * θ))⁻¹‖ ≤ M₂)
    (hp₀ : ‖p θ‖ ≤ M_p) (hp_pi : ‖p (θ + Real.pi)‖ ≤ M_p)
    (hf_pi : ‖f (θ + Real.pi)‖ ≤ M_f) :
    ‖vCycleSymbolProjector f p θ‖ ≤ 2 * M_p * (M₁ + M_f * M₂) := by
  have hM_p_nn : 0 ≤ M_p := (norm_nonneg _).trans hp₀
  have hM_f_nn : 0 ≤ M_f := (norm_nonneg _).trans hf_pi
  have hcs_inv_herm : ((coarseSymbol f p (2 * θ))⁻¹).IsHermitian := by
    rw [IsHermitian, conjTranspose_nonsing_inv, hcs_herm.eq]
  have hadj₁ : ‖(coarseSymbol f p (2 * θ))⁻¹ * (p θ)ᴴ * f θ‖ ≤ M₁ := by
    have heq : (f θ * p θ * (coarseSymbol f p (2 * θ))⁻¹)ᴴ =
        (coarseSymbol f p (2 * θ))⁻¹ * (p θ)ᴴ * f θ := by
      rw [conjTranspose_mul, conjTranspose_mul, hcs_inv_herm.eq, (hf_herm θ).eq, Matrix.mul_assoc]
    rwa [← heq, l2_opNorm_conjTranspose]
  have hadj₂ : ‖(coarseSymbol f p (2 * θ))⁻¹ * (p (θ + Real.pi))ᴴ‖ ≤ M₂ := by
    have heq : (p (θ + Real.pi) * (coarseSymbol f p (2 * θ))⁻¹)ᴴ =
        (coarseSymbol f p (2 * θ))⁻¹ * (p (θ + Real.pi))ᴴ := by
      rw [conjTranspose_mul, hcs_inv_herm.eq]
    rwa [← heq, l2_opNorm_conjTranspose]
  have hadj₃ : ‖(coarseSymbol f p (2 * θ))⁻¹ * (p (θ + Real.pi))ᴴ * f (θ + Real.pi)‖ ≤
      M₂ * M_f :=
    (l2_opNorm_mul _ _).trans (mul_le_mul hadj₂ hf_pi (norm_nonneg _) hM₂_nn)
  set B : ℝ := M_p * (M₁ + M_f * M₂)
  have hB_nn : 0 ≤ B := by positivity
  have hblk : ∀ (b₁ b₂ : Fin 2) (u : Fin d → ℂ),
      ‖WithLp.toLp 2 (fun α₁ ↦
        ∑ α₂ : Fin d, vCycleSymbolProjector f p θ (b₁, α₁) (b₂, α₂) * u α₂)‖ ≤
        (2⁻¹ : ℝ) * B * ‖WithLp.toLp 2 u‖ := by
    intro b₁ b₂ u
    let P_b : Matrix (Fin d) (Fin d) ℂ := if b₁ = 0 then p θ else p (θ + Real.pi)
    let Q_b : Matrix (Fin d) (Fin d) ℂ :=
      if b₂ = 0 then (coarseSymbol f p (2 * θ))⁻¹ * (p θ)ᴴ * f θ
      else (coarseSymbol f p (2 * θ))⁻¹ * (p (θ + Real.pi))ᴴ * f (θ + Real.pi)
    have hP_norm : ‖P_b‖ ≤ M_p := by
      dsimp only [P_b]; split_ifs <;> assumption
    have hQ_norm : ‖Q_b‖ ≤ M₁ + M_f * M₂ := by
      dsimp only [Q_b]; split_ifs
      · linarith [mul_nonneg hM_f_nn hM₂_nn]
      · linarith [hadj₃]
    have hvec_eq : (fun α₁ ↦
        ∑ α₂ : Fin d, vCycleSymbolProjector f p θ (b₁, α₁) (b₂, α₂) * u α₂) =
        (2⁻¹ : ℂ) • ((P_b * Q_b) *ᵥ u) := by
      ext α₁
      have hvc : ∀ α₂ : Fin d, vCycleSymbolProjector f p θ (b₁, α₁) (b₂, α₂) =
          (2⁻¹ : ℂ) * (P_b * Q_b) α₁ α₂ := fun α₂ ↦ by
        rw [vCycleSymbolProjector_def, Matrix.smul_apply, smul_eq_mul]
        congr 1
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b₂]
        · have hmid : ∀ γ₂ : Fin d,
              (aliasingBlockCol p θ * (coarseSymbol f p (2 * θ))⁻¹ *
                (aliasingBlockCol p θ)ᴴ) (b₁, α₁) (b₂, γ₂) =
              ∑ γ₁ : Fin d, P_b α₁ γ₁ *
                ∑ δ : Fin d, (coarseSymbol f p (2 * θ))⁻¹ γ₁ δ *
                  (if b₂ = 0 then (p θ)ᴴ δ γ₂ else (p (θ + Real.pi))ᴴ δ γ₂) := fun γ₂ ↦ by
            have hcol_inv : ∀ δ : Fin d,
                (aliasingBlockCol p θ * (coarseSymbol f p (2 * θ))⁻¹) (b₁, α₁) δ =
                  ∑ γ₁ : Fin d, P_b α₁ γ₁ * (coarseSymbol f p (2 * θ))⁻¹ γ₁ δ := fun δ ↦ by
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
              by_cases hb₁ : b₁ = 0 <;> simp [P_b, aliasingBlockCol_apply, hb₁]
            rw [Matrix.mul_apply]
            simp_rw [hcol_inv, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ ↦ ?_
            rw [mul_assoc]
            congr 2
            by_cases hb₂ : b₂ = 0 <;> simp [conjTranspose_apply, aliasingBlockCol_apply, hb₂]
          simp_rw [hmid]
          have hright : ∀ γ₂ : Fin d, aliasingBlockDiag f θ (b₂, γ₂) (b₂, α₂) =
              (if b₂ = 0 then f θ γ₂ α₂ else f (θ + Real.pi) γ₂ α₂) := fun γ₂ ↦ by
            by_cases hb₂ : b₂ = 0 <;> simp [aliasingBlockDiag_apply, hb₂]
          simp_rw [hright]
          rw [Matrix.mul_apply (M := P_b) (N := Q_b)]
          have hswap : ∀ γ₂ : Fin d,
              (∑ γ₁ : Fin d, P_b α₁ γ₁ *
                ∑ δ : Fin d, (coarseSymbol f p (2 * θ))⁻¹ γ₁ δ *
                  (if b₂ = 0 then (p θ)ᴴ δ γ₂ else (p (θ + Real.pi))ᴴ δ γ₂)) *
                (if b₂ = 0 then f θ γ₂ α₂ else f (θ + Real.pi) γ₂ α₂) =
              ∑ γ₁ : Fin d, P_b α₁ γ₁ *
                ((∑ δ : Fin d, (coarseSymbol f p (2 * θ))⁻¹ γ₁ δ *
                  (if b₂ = 0 then (p θ)ᴴ δ γ₂ else (p (θ + Real.pi))ᴴ δ γ₂)) *
                (if b₂ = 0 then f θ γ₂ α₂ else f (θ + Real.pi) γ₂ α₂)) := fun γ₂ ↦ by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun γ₁ _ ↦ mul_assoc _ _ _
          simp_rw [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          dsimp only [Q_b]
          by_cases hb₂ : b₂ = 0
          · simp only [hb₂, ↓reduceIte, Matrix.mul_apply, Finset.sum_mul]
          · simp only [hb₂, ↓reduceIte, Matrix.mul_apply, Finset.sum_mul]
        · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [aliasingBlockDiag_apply, hb']
        · intro h; exact absurd (Finset.mem_univ b₂) h
      calc ∑ α₂ : Fin d, vCycleSymbolProjector f p θ (b₁, α₁) (b₂, α₂) * u α₂
          = ∑ α₂ : Fin d, (2⁻¹ : ℂ) * ((P_b * Q_b) α₁ α₂ * u α₂) := by
              refine Finset.sum_congr rfl fun α₂ _ ↦ by rw [hvc α₂, mul_assoc]
        _ = (2⁻¹ : ℂ) * ∑ α₂ : Fin d, (P_b * Q_b) α₁ α₂ * u α₂ := by rw [← Finset.mul_sum]
        _ = ((2⁻¹ : ℂ) • ((P_b * Q_b) *ᵥ u)) α₁ := by rfl
    rw [hvec_eq]
    change ‖(2⁻¹ : ℂ) • WithLp.toLp 2 ((P_b * Q_b) *ᵥ u)‖ ≤ _
    rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by norm_num, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (l2_opNorm_mulVec (P_b * Q_b) (WithLp.toLp 2 u)).trans
      (mul_le_mul_of_nonneg_right ((l2_opNorm_mul P_b Q_b).trans
        (mul_le_mul hP_norm hQ_norm (norm_nonneg _) hM_p_nn)) (norm_nonneg _))
  rw [l2_opNorm_le_iff_of_nonneg (vCycleSymbolProjector f p θ) (by positivity)]
  intro x
  let x₀ : Fin d → ℂ := fun α ↦ x (0, α)
  let x₁ : Fin d → ℂ := fun α ↦ x (1, α)
  have hx_norm_sq : ‖WithLp.toLp 2 x‖ ^ 2 =
      ‖WithLp.toLp 2 x₀‖ ^ 2 + ‖WithLp.toLp 2 x₁‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, x₀, x₁]
  have hpi_row : ∀ b₁ : Fin 2,
      ‖WithLp.toLp 2 (fun α₁ ↦ (vCycleSymbolProjector f p θ *ᵥ x) (b₁, α₁))‖ ≤
        B * ‖WithLp.toLp 2 x‖ := fun b₁ ↦ by
    let v₀ : Fin d → ℂ := fun α₁ ↦
      ∑ α₂ : Fin d, vCycleSymbolProjector f p θ (b₁, α₁) (0, α₂) * x₀ α₂
    let v₁ : Fin d → ℂ := fun α₁ ↦
      ∑ α₂ : Fin d, vCycleSymbolProjector f p θ (b₁, α₁) (1, α₂) * x₁ α₂
    have hsum : (fun α₁ ↦ (vCycleSymbolProjector f p θ *ᵥ x) (b₁, α₁)) = v₀ + v₁ := by
      ext α₁; simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.add_apply,
        v₀, v₁, x₀, x₁]
    rw [hsum]
    have htri : ‖WithLp.toLp 2 (v₀ + v₁)‖ ≤ ‖WithLp.toLp 2 v₀‖ + ‖WithLp.toLp 2 v₁‖ :=
      norm_add_le (WithLp.toLp 2 v₀) (WithLp.toLp 2 v₁)
    have h0 := hblk b₁ 0 x₀
    have h1 := hblk b₁ 1 x₁
    have hx₀_le : ‖WithLp.toLp 2 x₀‖ ≤ ‖WithLp.toLp 2 x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x₀)),
        ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x))]
      exact Real.sqrt_le_sqrt (by linarith [hx_norm_sq, sq_nonneg ‖WithLp.toLp 2 x₁‖])
    have hx₁_le : ‖WithLp.toLp 2 x₁‖ ≤ ‖WithLp.toLp 2 x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x₁)),
        ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x))]
      exact Real.sqrt_le_sqrt (by linarith [hx_norm_sq, sq_nonneg ‖WithLp.toLp 2 x₀‖])
    have h0' : ‖WithLp.toLp 2 v₀‖ ≤ 2⁻¹ * B * ‖WithLp.toLp 2 x‖ :=
      h0.trans (mul_le_mul_of_nonneg_left hx₀_le (by positivity))
    have h1' : ‖WithLp.toLp 2 v₁‖ ≤ 2⁻¹ * B * ‖WithLp.toLp 2 x‖ :=
      h1.trans (mul_le_mul_of_nonneg_left hx₁_le (by positivity))
    linarith
  have hsq : ‖WithLp.toLp 2 (vCycleSymbolProjector f p θ *ᵥ x)‖ ^ 2 ≤
      (2 * B * ‖WithLp.toLp 2 x‖) ^ 2 := by
    have hsplit : ‖WithLp.toLp 2 (vCycleSymbolProjector f p θ *ᵥ x)‖ ^ 2 =
        ‖WithLp.toLp 2 (fun α₁ ↦ (vCycleSymbolProjector f p θ *ᵥ x) (0, α₁))‖ ^ 2 +
        ‖WithLp.toLp 2 (fun α₁ ↦ (vCycleSymbolProjector f p θ *ᵥ x) (1, α₁))‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hsplit]
    have h0sq := pow_le_pow_left₀ (norm_nonneg _) (hpi_row 0) 2
    have h1sq := pow_le_pow_left₀ (norm_nonneg _) (hpi_row 1) 2
    nlinarith [sq_nonneg (B * ‖WithLp.toLp 2 x‖)]
  have hsq' : ‖WithLp.toLp 2 (vCycleSymbolProjector f p θ *ᵥ x)‖ ^ 2 ≤
      (2 * M_p * (M₁ + M_f * M₂) * ‖WithLp.toLp 2 x‖) ^ 2 := by
    simpa only [B, mul_assoc] using hsq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq'

/-- **Global Galerkin projector bound from half-period block bounds (`Repaired Lemma 4.7`)**:
if `f` and `p` are continuous and $2\pi$-periodic, `(f t).IsHermitian`, and for every
`θ ∈ Set.Icc (θ₀ - Real.pi / 2) (θ₀ + Real.pi / 2)` (with `θ ≠ θ₀` if `coarseSymbol` vanishes
at `2 * θ₀`) where `coarseSymbol f p (2 * θ)` is invertible we have
`‖f θ * p θ * (coarseSymbol f p (2 * θ))⁻¹‖ ≤ M₁` and
`‖p (θ + π) * (coarseSymbol f p (2 * θ))⁻¹‖ ≤ M₂`, then `‖vCycleSymbolProjector f p θ‖ ≤ δ`
for **all** `θ : ℝ` with `(coarseSymbol f p (2 * θ)).IsHermitian`, and hence
`‖galerkinProjector (blockCirculant (2 * k) f) (circulantProjector k p)‖ ≤ δ` uniformly in `k`.
(Because `‖vCycleSymbolProjector f p (θ + π)‖ = ‖vCycleSymbolProjector f p θ‖`!) -/
theorem exists_galerkinProjector_blockCirculant_bounded {d : ℕ}
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_herm : ∀ t, (f t).IsHermitian)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p (2 * Real.pi))
    (θ₀ : ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hbd : ∀ θ : ℝ, θ ∈ Set.Icc (θ₀ - Real.pi / 2) (θ₀ + Real.pi / 2) →
      (∀ m : ℤ, 2 * θ ≠ 2 * θ₀ + (m : ℝ) * (2 * Real.pi)) →
        ‖f θ * p θ * (coarseSymbol f p (2 * θ))⁻¹‖ ≤ M₁ ∧
        ‖p (θ + Real.pi) * (coarseSymbol f p (2 * θ))⁻¹‖ ≤ M₂) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ θ : ℝ, (∀ m : ℤ, 2 * θ ≠ 2 * θ₀ + (m : ℝ) * (2 * Real.pi)) →
        ‖vCycleSymbolProjector f p θ‖ ≤ δ) ∧
      (∀ k : ℕ, [NeZero k] →
        (∀ i : Fin k, IsUnit (coarseSymbol f p (fourierGridPoint k i)).det) →
        (∀ i : Fin k, ∀ m : ℤ,
          2 * fourierGridPoint (2 * k) ⟨i.val, by omega⟩ ≠ 2 * θ₀ + (m : ℝ) * (2 * Real.pi)) →
        ‖galerkinProjector (blockCirculant (2 * k) f) (circulantProjector k p)‖ ≤ δ) := by
  obtain ⟨t_p, -, ht_p⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    (continuous_norm.comp hp_cont).continuousOn
  obtain ⟨t_f, -, ht_f⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    (continuous_norm.comp hf_cont).continuousOn
  set Mp : ℝ := ‖p t_p‖
  set Mf : ℝ := ‖f t_f‖
  have hMp_le : ∀ t : ℝ, ‖p t‖ ≤ Mp := fun t ↦ by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℤ := ⌊t / (2 * Real.pi)⌋
    let t_red : ℝ := t - (m : ℝ) * (2 * Real.pi)
    have hmem : t_red ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨sub_nonneg.mpr ((le_div_iff₀ h2pi).mp (Int.floor_le _)), sub_le_iff_le_add'.mpr ?_⟩
      linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))]
    have hper : p t = p t_red := by
      rw [show t = t_red + (m : ℝ) * (2 * Real.pi) by dsimp only [t_red]; ring]
      exact hp_per.int_mul m t_red
    rw [hper]; exact ht_p hmem
  have hMf_le : ∀ t : ℝ, ‖f t‖ ≤ Mf := fun t ↦ by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℤ := ⌊t / (2 * Real.pi)⌋
    let t_red : ℝ := t - (m : ℝ) * (2 * Real.pi)
    have hmem : t_red ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨sub_nonneg.mpr ((le_div_iff₀ h2pi).mp (Int.floor_le _)), sub_le_iff_le_add'.mpr ?_⟩
      linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))]
    have hper : f t = f t_red := by
      rw [show t = t_red + (m : ℝ) * (2 * Real.pi) by dsimp only [t_red]; ring]
      exact hf_per.int_mul m t_red
    rw [hper]; exact ht_f hmem
  let δ : ℝ := 2 * Mp * (M₁ + Mf * M₂) + 1
  have hδ_pos : 0 < δ := by
    have h1 : 0 ≤ Mp := norm_nonneg _
    have h2 : 0 ≤ Mf := norm_nonneg _
    positivity
  have hsym_bd : ∀ θ : ℝ, (∀ m : ℤ, 2 * θ ≠ 2 * θ₀ + (m : ℝ) * (2 * Real.pi)) →
      ‖vCycleSymbolProjector f p θ‖ ≤ δ := fun θ hθ ↦ by
    have hpi_pos := Real.pi_pos
    let m : ℤ := ⌊(θ - (θ₀ - Real.pi / 2)) / Real.pi⌋
    let θ_red : ℝ := θ - (m : ℝ) * Real.pi
    have hmem : θ_red ∈ Set.Icc (θ₀ - Real.pi / 2) (θ₀ + Real.pi / 2) := by
      refine ⟨?_, ?_⟩
      · have h := (le_div_iff₀ hpi_pos).mp (Int.floor_le ((θ - (θ₀ - Real.pi / 2)) / Real.pi))
        dsimp only [θ_red, m]; linarith
      · have h := (div_lt_iff₀ hpi_pos).mp
          (Int.lt_floor_add_one ((θ - (θ₀ - Real.pi / 2)) / Real.pi))
        dsimp only [θ_red, m]; linarith
    have havoid_red : ∀ m' : ℤ, 2 * θ_red ≠ 2 * θ₀ + (m' : ℝ) * (2 * Real.pi) := fun m' heq ↦
      hθ (m' + m) (by dsimp only [θ_red] at heq; push_cast; linarith)
    have hper_norm : ‖vCycleSymbolProjector f p θ‖ = ‖vCycleSymbolProjector f p θ_red‖ := by
      have hm_eq : θ = θ_red + (m : ℝ) * Real.pi := by dsimp only [θ_red]; ring
      rw [hm_eq]
      rcases Int.even_or_odd m with ⟨q, hmq⟩ | ⟨q, hmq⟩
      · rw [hmq]
        have hsh : θ_red + ((q + q : ℤ) : ℝ) * Real.pi = θ_red + (q : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        have hsh2 : 2 * (θ_red + ((q + q : ℤ) : ℝ) * Real.pi) =
            2 * θ_red + ((2 * q : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        have hsh_pi : θ_red + ((q + q : ℤ) : ℝ) * Real.pi + Real.pi =
            (θ_red + Real.pi) + (q : ℝ) * (2 * Real.pi) := by push_cast; ring
        have hper_v : vCycleSymbolProjector f p (θ_red + ((q + q : ℤ) : ℝ) * Real.pi) =
            vCycleSymbolProjector f p θ_red := by
          have hcol : aliasingBlockCol p (θ_red + ((q + q : ℤ) : ℝ) * Real.pi) =
              aliasingBlockCol p θ_red := by
            ext ⟨b, α⟩ β
            simp only [aliasingBlockCol_apply]
            split_ifs
            · rw [hsh, hp_per.int_mul q]
            · rw [hsh_pi, hp_per.int_mul q]
          have hdiag : aliasingBlockDiag f (θ_red + ((q + q : ℤ) : ℝ) * Real.pi) =
              aliasingBlockDiag f θ_red := by
            ext ⟨b₁, α⟩ ⟨b₂, β⟩
            simp only [aliasingBlockDiag_apply]
            split_ifs
            · rw [hsh, hf_per.int_mul q]
            · rw [hsh_pi, hf_per.int_mul q]
            · rfl
          have hcs : coarseSymbol f p (2 * (θ_red + ((q + q : ℤ) : ℝ) * Real.pi)) =
              coarseSymbol f p (2 * θ_red) := by
            rw [hsh2]; exact (periodic_coarseSymbol_p hf_per hp_per).int_mul (2 * q) (2 * θ_red)
          rw [vCycleSymbolProjector_def, vCycleSymbolProjector_def, hcol, hdiag, hcs]
        rw [hper_v]
      · rw [hmq]
        have hsh : θ_red + ((2 * q + 1 : ℤ) : ℝ) * Real.pi =
            (θ_red + Real.pi) + (q : ℝ) * (2 * Real.pi) := by push_cast; ring
        have hsh2 : 2 * (θ_red + ((2 * q + 1 : ℤ) : ℝ) * Real.pi) =
            2 * (θ_red + Real.pi) + ((2 * q : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        have hsh_pi : θ_red + ((2 * q + 1 : ℤ) : ℝ) * Real.pi + Real.pi =
            (θ_red + Real.pi + Real.pi) + (q : ℝ) * (2 * Real.pi) := by push_cast; ring
        have hper_v : vCycleSymbolProjector f p (θ_red + ((2 * q + 1 : ℤ) : ℝ) * Real.pi) =
            vCycleSymbolProjector f p (θ_red + Real.pi) := by
          have hcol : aliasingBlockCol p (θ_red + ((2 * q + 1 : ℤ) : ℝ) * Real.pi) =
              aliasingBlockCol p (θ_red + Real.pi) := by
            ext ⟨b, α⟩ β
            simp only [aliasingBlockCol_apply]
            split_ifs
            · rw [hsh, hp_per.int_mul q]
            · rw [hsh_pi, hp_per.int_mul q]
          have hdiag : aliasingBlockDiag f (θ_red + ((2 * q + 1 : ℤ) : ℝ) * Real.pi) =
              aliasingBlockDiag f (θ_red + Real.pi) := by
            ext ⟨b₁, α⟩ ⟨b₂, β⟩
            simp only [aliasingBlockDiag_apply]
            split_ifs
            · rw [hsh, hf_per.int_mul q]
            · rw [hsh_pi, hf_per.int_mul q]
            · rfl
          have hcs : coarseSymbol f p (2 * (θ_red + ((2 * q + 1 : ℤ) : ℝ) * Real.pi)) =
              coarseSymbol f p (2 * (θ_red + Real.pi)) := by
            rw [hsh2]
            exact (periodic_coarseSymbol_p hf_per hp_per).int_mul (2 * q) (2 * (θ_red + Real.pi))
          rw [vCycleSymbolProjector_def, vCycleSymbolProjector_def, hcol, hdiag, hcs]
        rw [hper_v, opNorm_vCycleSymbolProjector_add_pi hf_per hp_per θ_red]
    rw [hper_norm]
    rcases hbd θ_red hmem havoid_red with ⟨hbd1, hbd2⟩
    have hpi_le := opNorm_vCycleSymbolProjector_le_of_bounds hf_herm
      (coarseSymbol_isHermitian hf_herm p (2 * θ_red)) hM₁ hM₂ hbd1 hbd2
      (hMp_le θ_red) (hMp_le (θ_red + Real.pi)) (hMf_le (θ_red + Real.pi))
    linarith
  refine ⟨δ, hδ_pos, hsym_bd, fun k _ hunit havoid ↦ ?_⟩
  rw [l2_opNorm_galerkinProjector_circulant_eq_max_grid k f p hunit, Finset.sup'_le_iff]
  intro i _
  exact hsym_bd _ (havoid i)


end RepairedLemmaFourSeven

end Papers.arxiv_2101_06434
