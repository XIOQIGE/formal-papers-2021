module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.Defs
public import PaperLib.Optimization.Control.PositiveSystem.Rationality

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Shared Representer Parametrization, Block Gram Identities, and Scaled Realizations

Reusable RKHS parametrization, block matrix-evaluation identities, kernel-section rearrangements,
finite-Hankel-rank inheritance, and scaled decaying state-space realizations shared across Section
5.2 (`FiniteDimensionalQP`), Section 6, and Section 7 (`NonSimplePole`, `MultipleSimplePoles`,
`ZeroSpectralRadius`) of M. Khosravi and R. S. Smith, *Regularized Identification with Internal
Positivity Side-Information*, `arXiv:2111.00407v1`, proved under standard Lean axioms.

## Main declarations

- **Kernel symmetry and scaled decaying realizations**: `seqRKHS_symm`,
  `impulse_succ_zero_of_shiftedHankelRank_zero`, `exists_scaled_decay_realization`.
- **Augmented representer feature map and linear reconstruction**: `augFeatureVec`,
  `reconstructLinMap`, `representerPhi_mem_range_reconstruct`, `seqKerFun_mem_range_reconstruct`,
  `range_reconstructLinMap_eq_span`, `mem_span_augFeatureVec_iff_exists_reconstructH`.
- **Block QP matrix identities**: `reconstructH_causalReadout`, `reconstructH_eval_pos`,
  `reconstructH_norm_sq`, `qpGramMatrix_quadForm_nonneg`,
  `qpObjective_eq_regObjective_reconstructH`, `isQPFeasible_iff_truncPositivitySet_reconstructH`.
- **Kernel-section expansion and finite Hankel rank**: `reconstructH_eq_sum_seqKerFun`,
  `hasFiniteHankelRank_reconstructH`, `continuous_causalReadout_H`, `continuous_eval_H`,
  `midpoint_norm_sq_H`.

## Source correspondence

Anchored to `sec_005_TowardsFiniteDim.tex` (`arXiv:2111.00407v1`,
`\label{eqn:hm_sum_phi_i}`, `\label{eqn:Lu_hm_t}`, `\label{eqn:Lu_tj_hm}`,
`\label{eqn:hm_sum_kernel_setion}`, `\label{eqn:h_m_sum_k}`) and `sec_007_Extentions.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 1. Kernel Symmetry and Scaled Decaying Realizations -/

/-- Symmetry $K(r, s) = K(s, r)$ of any sequence kernel realized by a real sequence RKHS. -/
theorem seqRKHS_symm {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    (r s : ℕ) : K r s = K s r := by
  rw [← RKHS.inner_seqKerFun_seqKerFun hKH r s, real_inner_comm,
    RKHS.inner_seqKerFun_seqKerFun hKH s r]

/-- If the shifted Hankel rank of $g$ is zero, then $g_{t + 1} = 0$ for all $t \in \mathbb{N}$. -/
theorem impulse_succ_zero_of_shiftedHankelRank_zero {g : ℕ → ℝ}
    (hr0 : PositiveSystem.shiftedHankelRank g = 0) (t : ℕ) : g (t + 1) = 0 := by
  have hle : ((PositiveSystem.truncShiftedHankelMatrix g (t + 1) 1).rank : ℕ∞) ≤ 0 := by
    rw [← hr0, PositiveSystem.shiftedHankelRank_def]
    exact le_iSup_of_le t (le_iSup_of_le 0 le_rfl)
  have hrank0 : (PositiveSystem.truncShiftedHankelMatrix g (t + 1) 1).rank = 0 :=
    Nat.le_zero.mp (Nat.cast_le.mp hle)
  have hrange :
      LinearMap.range (PositiveSystem.truncShiftedHankelMatrix g (t + 1) 1).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hrank0
  have hmv : (PositiveSystem.truncShiftedHankelMatrix g (t + 1) 1) *ᵥ
      (Pi.single (0 : Fin 1) (1 : ℝ)) = 0 := by
    rw [← Submodule.mem_bot ℝ, ← hrange]
    exact ⟨Pi.single (0 : Fin 1) (1 : ℝ), rfl⟩
  simpa [Matrix.mulVec_single] using congrFun hmv ⟨t, Nat.lt_succ_self t⟩

/-- Any finite-Hankel-rank sequence $h$ with $\lim_{t \to \infty} \rho^{-t} h_t = 0$ ($\rho > 0$)
admits a scaled realization $h_{t + 1} = \rho^{t + 1} c^\top B^t b$ with $B^t \to 0$ entrywise. -/
theorem exists_scaled_decay_realization {h : ℕ → ℝ}
    (hh_fhr : PositiveSystem.HasFiniteHankelRank h) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hh_lim : Filter.Tendsto (fun t : ℕ ↦ h t / ρ ^ t) Filter.atTop (nhds 0)) :
    ∃ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℝ) (b c : Fin m → ℝ),
      (∀ i j : Fin m, Filter.Tendsto (fun t : ℕ ↦ (B ^ t) i j) Filter.atTop (nhds 0)) ∧
      ∀ t : ℕ, h (t + 1) = ρ ^ (t + 1) * (c ⬝ᵥ ((B ^ t) *ᵥ b)) := by
  obtain ⟨r, hr, S, hS_imp, hr_min, _⟩ :=
    PositiveSystem.exists_minimal_realization_of_hasFiniteHankelRank hh_fhr
  rcases hr_min with rfl | hmin
  · have hh_zero : ∀ t : ℕ, h (t + 1) = 0 :=
      impulse_succ_zero_of_shiftedHankelRank_zero hr.symm
    refine ⟨0, 0, 0, 0, fun i ↦ i.elim0, fun t ↦ ?_⟩
    simp [hh_zero t, dotProduct]
  · rw [← hS_imp] at hh_lim
    let B : Matrix (Fin (max 1 r)) (Fin (max 1 r)) ℝ := ρ⁻¹ • S.A
    have hB : ∀ i j, Filter.Tendsto (fun t : ℕ ↦ (B ^ t) i j) Filter.atTop (nhds 0) :=
      PositiveSystem.tendsto_smul_pow_of_isMinimal_of_tendsto S hmin hρ0 hh_lim
    refine ⟨max 1 r, B, S.b, ρ⁻¹ • S.c, hB, fun t ↦ ?_⟩
    have hht : h (t + 1) = S.c ⬝ᵥ ((S.A ^ t) *ᵥ S.b) := by
      rw [← hS_imp, PositiveSystem.LinearStateSpace.impulseResponse_succ]
    have hA_eq : S.A ^ t = (ρ ^ t) • B ^ t := by
      dsimp [B]
      rw [smul_pow, inv_pow, smul_smul, mul_inv_cancel₀ (pow_ne_zero t hρ0.ne'), one_smul]
    rw [hht, hA_eq, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, pow_succ]
    have hρ_ne : ρ ≠ 0 := hρ0.ne'
    field_simp

/-! ### 2. Augmented Representer Feature Map and Linear Reconstruction -/

/-- Combined representer feature family $(\varphi_0, \dots, \varphi_{n_{\mathscr{D}} - 1},
\mathbb{k}_0, \dots, \mathbb{k}_m)$ indexed by `Fin (n_D + (m + 1))`. -/
noncomputable def augFeatureVec (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (t_min : ℤ)
    (m : ℕ) : Fin (n_D + (m + 1)) → H :=
  Fin.addCases (representerPhi H D t_min) (fun s ↦ RKHS.seqKerFun H s.1)

theorem augFeatureVec_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (t_min : ℤ)
    (m : ℕ) :
    augFeatureVec H D t_min m =
      Fin.addCases (representerPhi H D t_min) (fun s ↦ RKHS.seqKerFun H s.1) := by rfl

@[simp]
lemma augFeatureVec_castAdd (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (t_min : ℤ)
    (m : ℕ) (i : Fin n_D) :
    augFeatureVec H D t_min m (Fin.castAdd (m + 1) i) = representerPhi H D t_min i := by
  simp [augFeatureVec_def]

@[simp]
lemma augFeatureVec_natAdd (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (t_min : ℤ)
    (m : ℕ) (s : Fin (m + 1)) :
    augFeatureVec H D t_min m (Fin.natAdd n_D s) = RKHS.seqKerFun H s.1 := by
  simp [augFeatureVec_def]

/-- Linear map $x \mapsto \mathrm{reconstructH}\;H\;D\;t_{\min}\;m\;x$ from
$\mathbb{R}^{n_{\mathscr{D}} + m + 1}$ into $H$. -/
noncomputable def reconstructLinMap (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (t_min : ℤ) (m : ℕ) :
    (Fin (n_D + (m + 1)) → ℝ) →ₗ[ℝ] H where
  toFun := reconstructH H D t_min m
  map_add' x y := by
    simp only [reconstructH_def, xData_apply, xPos_apply, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [reconstructH_def, xData_apply, xPos_apply, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, smul_add, RingHom.id_apply]

@[simp]
lemma reconstructLinMap_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (t_min : ℤ)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) :
    reconstructLinMap H D t_min m x = reconstructH H D t_min m x := by rfl

/-- Reconstruction equals $\sum_{k} x_k \, \psi_k$ over `augFeatureVec`. -/
theorem reconstructH_eq_sum_augFeatureVec (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (t_min : ℤ) (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) :
    reconstructH H D t_min m x = ∑ k : Fin (n_D + (m + 1)), x k • augFeatureVec H D t_min m k := by
  rw [Fin.sum_univ_add, reconstructH_def]
  simp [xData_apply, xPos_apply]

theorem representerPhi_mem_range_reconstruct (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (t_min : ℤ) (m : ℕ) (i : Fin n_D) :
    representerPhi H D t_min i ∈ LinearMap.range (reconstructLinMap H D t_min m) := by
  refine ⟨joinParamVec (Pi.single i 1) 0, ?_⟩
  rw [reconstructLinMap_apply, reconstructH_def, xData_joinParamVec, xPos_joinParamVec]
  simp [Pi.single_apply]

theorem seqKerFun_mem_range_reconstruct (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (t_min : ℤ) (m : ℕ) (s : Fin (m + 1)) :
    RKHS.seqKerFun H s.1 ∈ LinearMap.range (reconstructLinMap H D t_min m) := by
  refine ⟨joinParamVec 0 (Pi.single s 1), ?_⟩
  rw [reconstructLinMap_apply, reconstructH_def, xData_joinParamVec, xPos_joinParamVec]
  simp [Pi.single_apply]

/-- The range of `reconstructLinMap` coincides with the linear span of `augFeatureVec`. -/
theorem range_reconstructLinMap_eq_span (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (t_min : ℤ) (m : ℕ) :
    LinearMap.range (reconstructLinMap H D t_min m) =
      Submodule.span ℝ (Set.range (augFeatureVec H D t_min m)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [reconstructLinMap_apply, reconstructH_eq_sum_augFeatureVec]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) k
    · simpa using representerPhi_mem_range_reconstruct H D t_min m i
    · simpa using seqKerFun_mem_range_reconstruct H D t_min m s

theorem mem_span_augFeatureVec_iff_exists_reconstructH (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (t_min : ℤ) (m : ℕ) (h : H) :
    h ∈ Submodule.span ℝ (Set.range (augFeatureVec H D t_min m)) ↔
      ∃ x : Fin (n_D + (m + 1)) → ℝ, h = reconstructH H D t_min m x := by
  rw [← range_reconstructLinMap_eq_span, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩

/-! ### 3. Block QP Matrix Identities -/

/-- Causal readout of `reconstructH H D t_min m x` at sample $i$ equals $([O\ L] x)_i$. -/
theorem reconstructH_causalReadout {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) (i : Fin n_D) :
    PositiveSystem.causalReadoutSeq D.u (D.t i) (reconstructH H D t_min m x) =
      (qpPredMatrix K D.u D.t m *ᵥ x) i := by
  rw [← inner_representerPhi D hu _ i, reconstructH_def, inner_add_left, sum_inner, sum_inner,
    qpPredMatrix_mulVec, Pi.add_apply, Matrix.mulVec_apply, Matrix.mulVec_apply, dotProduct,
    dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, real_inner_comm, ← matO_eq_inner_representerPhi hKH D hu i j]
    simp [Matrix.row_apply, mul_comm]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_smul_left, inner_representerPhi D hu _ i]
    simp only [Matrix.row_apply, matL_apply, conj_trivial, mul_comm]
    congr 2
    ext r
    rw [RKHS.seqKerFun_apply hKH s.1 r, RKHS.kernelSection_apply]

/-- Pointwise evaluation of `reconstructH H D t_min m x` at $s \le m$ equals $([L^\top\ K] x)_s$. -/
theorem reconstructH_eval_pos {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) (s : Fin (m + 1)) :
    reconstructH H D t_min m x s.1 = (qpPosMatrix K D.u D.t m *ᵥ x) s := by
  rw [reconstructH_apply hKH D hu m x s.1, reconstructSeq_def, qpPosMatrix_mulVec,
    Pi.add_apply, Matrix.mulVec_apply, Matrix.mulVec_apply, dotProduct, dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.row_apply, Matrix.transpose_apply, matL_apply, xData_apply, mul_comm]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.row_apply, matK_apply, xPos_apply]
    rw [seqRKHS_symm hKH s.1 r.1, mul_comm]

/-- Squared RKHS norm of `reconstructH H D t_min m x` equals the Gram quadratic form
$x^\top \begin{bmatrix} O & L \\ L^\top & K \end{bmatrix} x$. -/
theorem reconstructH_norm_sq {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) :
    ‖reconstructH H D t_min m x‖ ^ 2 = dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x) := by
  rw [← real_inner_self_eq_norm_sq, reconstructH_def, inner_add_left, inner_add_right,
    inner_add_right, qpGramMatrix_quadForm]
  have h11 : ⟪∑ i : Fin n_D, xData x i • representerPhi H D t_min i,
      ∑ j : Fin n_D, xData x j • representerPhi H D t_min j⟫_ℝ =
      dotProduct (xData x) (matO K D.u D.t *ᵥ xData x) := by
    rw [sum_inner, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Matrix.mulVec_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, ← matO_eq_inner_representerPhi hKH D hu i j]
    simp only [Matrix.row_apply, conj_trivial, xData_apply]
    ring
  have h12 : ⟪∑ i : Fin n_D, xData x i • representerPhi H D t_min i,
      ∑ s : Fin (m + 1), xPos x s • RKHS.seqKerFun H s.1⟫_ℝ =
      dotProduct (xData x) (matL K D.u D.t m *ᵥ xPos x) := by
    rw [sum_inner, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Matrix.mulVec_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, real_inner_comm, inner_representerPhi D hu _ i]
    simp only [Matrix.row_apply, matL_apply, conj_trivial]
    have hsec : (RKHS.seqKerFun H s.1 : ℕ → ℝ) = RKHS.kernelSection K s.1 := by
      ext r; rw [RKHS.seqKerFun_apply hKH s.1 r, RKHS.kernelSection_apply]
    rw [hsec]; ring
  have h21 : ⟪∑ s : Fin (m + 1), xPos x s • RKHS.seqKerFun H s.1,
      ∑ i : Fin n_D, xData x i • representerPhi H D t_min i⟫_ℝ =
      dotProduct (xPos x) ((matL K D.u D.t m)ᵀ *ᵥ xData x) := by
    rw [sum_inner, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_sum, Matrix.mulVec_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_representerPhi D hu _ i]
    simp only [Matrix.row_apply, Matrix.transpose_apply, matL_apply, conj_trivial]
    have hsec : (RKHS.seqKerFun H s.1 : ℕ → ℝ) = RKHS.kernelSection K s.1 := by
      ext r; rw [RKHS.seqKerFun_apply hKH s.1 r, RKHS.kernelSection_apply]
    rw [hsec]; ring
  have h22 : ⟪∑ s : Fin (m + 1), xPos x s • RKHS.seqKerFun H s.1,
      ∑ r : Fin (m + 1), xPos x r • RKHS.seqKerFun H r.1⟫_ℝ =
      dotProduct (xPos x) (matK K m *ᵥ xPos x) := by
    rw [sum_inner, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_sum, Matrix.mulVec_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RKHS.inner_seqKerFun_seqKerFun hKH]
    simp only [Matrix.row_apply, matK_apply, conj_trivial, xPos_apply]
    ring
  rw [h11, h12, h21, h22]; ring

/-- Positive semidefiniteness of the block regularization Gram matrix `qpGramMatrix`. -/
theorem qpGramMatrix_quadForm_nonneg {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (m : ℕ) (x : Fin (n_D + (m + 1)) → ℝ) :
    0 ≤ dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x) := by
  rw [← reconstructH_norm_sq hKH D hu m x]
  exact sq_nonneg _

/-- Exact equality between the finite-dimensional QP objective at $(a, x)$ and the RKHS objective
`regObjective` at $(a, \mathrm{reconstructH}\;x)$. -/
theorem qpObjective_eq_regObjective_reconstructH {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ} (D : IdentificationData n_D) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) (ρ lam : ℝ) (m : ℕ) (a : ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) :
    qpObjective K D ρ lam m a x = regObjective D ρ lam a (reconstructH H D t_min m x) := by
  rw [qpObjective_def, regObjective_apply, empiricalLoss_def,
    ← reconstructH_norm_sq hKH D hu m x]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [reconstructH_causalReadout hKH D hu m x i, vecY_apply, vecB_apply]

/-- Equivalence between finite-dimensional QP feasibility at $(a, x)$ and membership of
`(augPair a (reconstructH H D t_min m x))` in `truncPositivitySet ρ a_min m`. -/
theorem isQPFeasible_iff_truncPositivitySet_reconstructH {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ} (D : IdentificationData n_D) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) (ρ a_min : ℝ) (m : ℕ) (a : ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) :
    IsQPFeasible K D.u D.t ρ a_min m a x ↔
      augPair a (reconstructH H D t_min m x) ∈ truncPositivitySet ρ a_min m := by
  rw [isQPFeasible_iff, mem_truncPositivitySet_iff]
  simp only [augFst_augPair, augSnd_augPair]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hs t htm
    have h := hs ⟨t, Nat.lt_succ_of_le htm⟩
    rwa [← reconstructH_eval_pos hKH D hu m x ⟨t, Nat.lt_succ_of_le htm⟩, vecC_apply] at h
  · intro ht s
    have h := ht s.1 (Nat.le_of_lt_succ s.2)
    rwa [reconstructH_eval_pos hKH D hu m x s, ← vecC_apply ρ m s] at h

/-! ### 4. Kernel-Section Rearrangement, Finite Hankel Rank, and Continuity Helpers -/

/-- Rearrangement of `reconstructH` into a pure linear combination $\sum_{s=0}^{\bar{t}} \bar{x}_s
\mathbb{k}_s$ whenever $m \le \bar{t}$ and $t_i - \underline{t} \le \bar{t}$ for all $i$. -/
theorem reconstructH_eq_sum_seqKerFun (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (t_min : ℤ) (m t_bar : ℕ) (hm : m ≤ t_bar)
    (ht : ∀ i : Fin n_D, D.t i - t_min ≤ (t_bar : ℤ)) (x : Fin (n_D + (m + 1)) → ℝ) :
    ∃ x_bar : Fin (t_bar + 1) → ℝ,
      reconstructH H D t_min m x = ∑ s : Fin (t_bar + 1), x_bar s • RKHS.seqKerFun H s.1 := by
  let L_bar : (Fin (t_bar + 1) → ℝ) →ₗ[ℝ] H :=
    { toFun := fun c ↦ ∑ s : Fin (t_bar + 1), c s • RKHS.seqKerFun H s.1
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_smul, ← Finset.smul_sum] }
  suffices hmem : reconstructH H D t_min m x ∈ LinearMap.range L_bar by
    rcases hmem with ⟨x_bar, hx_bar⟩
    exact ⟨x_bar, hx_bar.symm⟩
  have hsingle : ∀ s : Fin (t_bar + 1), RKHS.seqKerFun H s.1 ∈ LinearMap.range L_bar := fun s ↦ by
    refine ⟨Pi.single s 1, ?_⟩
    change (∑ r : Fin (t_bar + 1),
      (Pi.single s (1 : ℝ) : Fin (t_bar + 1) → ℝ) r • RKHS.seqKerFun H r.1) = _
    simp [Pi.single_apply]
  rw [reconstructH_def]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_)
  · rw [representerPhi_def]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
    have hs_lt : s < t_bar + 1 := by
      have h1 := Finset.mem_range.mp hs
      have h2 := ht i
      omega
    exact hsingle ⟨s, hs_lt⟩
  · exact hsingle ⟨s.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ s.2) hm)⟩

/-- Every element in the range of `reconstructH` over a finite-Hankel-rank kernel has finite
Hankel rank. -/
theorem hasFiniteHankelRank_reconstructH {K : ℕ → ℕ → ℝ}
    (hK_fhr : RKHS.IsFiniteHankelRankKernel K) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) (t_min : ℤ) (m : ℕ)
    (x : Fin (n_D + (m + 1)) → ℝ) :
    PositiveSystem.HasFiniteHankelRank (reconstructH H D t_min m x : ℕ → ℝ) := by
  have hcoe_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → H),
      ((∑ i ∈ s, f i : H) : ℕ → ℝ) = fun t ↦ ∑ i ∈ s, (f i : ℕ → ℝ) t := fun s f ↦ by
    ext t
    rw [← RKHS.inner_seqKerFun _ t, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ RKHS.inner_seqKerFun (f i) t
  have hcoe_smul : ∀ (c : ℝ) (f : H), ((c • f : H) : ℕ → ℝ) = c • (f : ℕ → ℝ) := fun c f ↦ by
    ext t
    rw [← RKHS.inner_seqKerFun _ t, inner_smul_left, RKHS.inner_seqKerFun]
    simp
  have hcoe_add : ∀ (f₁ f₂ : H), ((f₁ + f₂ : H) : ℕ → ℝ) = (f₁ : ℕ → ℝ) + (f₂ : ℕ → ℝ) :=
    fun f₁ f₂ ↦ by
      ext t
      rw [← RKHS.inner_seqKerFun _ t, inner_add_left, RKHS.inner_seqKerFun, RKHS.inner_seqKerFun]
      rfl
  have hphi_fhr : ∀ i : Fin n_D,
      PositiveSystem.HasFiniteHankelRank (representerPhi H D t_min i : ℕ → ℝ) := fun i ↦ by
    rw [representerPhi_def, hcoe_sum]
    refine PositiveSystem.HasFiniteHankelRank.sum _ fun s _ ↦ ?_
    rw [hcoe_smul]
    exact (RKHS.hasFiniteHankelRank_seqKerFun hK_fhr hKH s).smul _
  rw [reconstructH_def, hcoe_add]
  refine PositiveSystem.HasFiniteHankelRank.add ?_ ?_
  · rw [hcoe_sum]
    refine PositiveSystem.HasFiniteHankelRank.sum _ fun i _ ↦ ?_
    rw [hcoe_smul]
    exact (hphi_fhr i).smul _
  · rw [hcoe_sum]
    refine PositiveSystem.HasFiniteHankelRank.sum _ fun s _ ↦ ?_
    rw [hcoe_smul]
    exact (RKHS.hasFiniteHankelRank_seqKerFun hK_fhr hKH s.1).smul _

/-- Continuity of the causal readout $h \mapsto L_{t_i}^u(h)$ on $H$ under `VanishesBefore`. -/
theorem continuous_causalReadout_H {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min) (i : Fin n_D) :
    Continuous (fun h : H ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) h) := by
  have heq : (fun h : H ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) h) =
      fun h : H ↦ ⟪h, representerPhi H D t_min i⟫_ℝ := by
    ext h; exact (inner_representerPhi D hu h i).symm
  rw [heq]
  exact continuous_id.inner continuous_const

/-- Continuity of pointwise evaluation $h \mapsto h_t$ on $H$. -/
theorem continuous_eval_H {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (t : ℕ) :
    Continuous (fun h : H ↦ h t) := by
  have heq : (fun h : H ↦ h t) = fun h : H ↦ ⟪h, RKHS.seqKerFun H t⟫_ℝ := by
    ext h; exact (RKHS.inner_seqKerFun h t).symm
  rw [heq]
  exact continuous_id.inner continuous_const

/-- Parallelogram midpoint identity $\|(u + v)/2\|^2 = \frac{1}{2}\|u\|^2 + \frac{1}{2}\|v\|^2 -
\frac{1}{4}\|u - v\|^2$. -/
theorem midpoint_norm_sq_H {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    ‖((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm v u]
  ring

end Papers.arxiv_2111_00407
