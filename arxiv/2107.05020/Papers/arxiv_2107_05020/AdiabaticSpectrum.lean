module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjing Cui, Yifeng Xiong, Soon Xin Ng,
   Lajos Hanzo, "Quantum Approximate Optimization Algorithm Based Maximum Likelihood Detection",
   arXiv:2107.05020 (v1), https://arxiv.org/abs/2107.05020. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ParametricLinear
public import Papers.arxiv_2107_05020.AdiabaticEvolution

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Instantaneous Adiabatic Spectrum, Spectral Gap, and Physical-Time Propagator

This module formalizes the spectral and dynamical foundations of Section III-B and Section IV-A of
`arXiv:2107.05020v1` under standard Lean axioms:
1. Instantaneous ordered eigenvalues $\lambda_0(\tau) \le \cdots \le \lambda_{2^N - 1}(\tau)$ and
   orthonormal eigenstates $|\psi_l(\tau)\rangle$ of $\tilde{H}(\tau)$ (Eqs. (17)–(19)), Weyl
   Lipschitz continuity in $\tau$, single-qubit analytical eigenvalue matching, and the minimum
   spectral gap $g = \min_{0 \le \tau \le 1}(\lambda_1(\tau) - \lambda_0(\tau))$ (Eq. (21)).
2. The physical-time Schrödinger evolution operator $U_T(t, 0)$ solving
   $i \frac{\mathrm{d}}{\mathrm{d}t}|\psi(t)\rangle = \tilde{H}(t / T)|\psi(t)\rangle$
   (Eqs. (10)–(11)), unitarity, time-independent eigenstate expectation values, and exact
   dimensionless-time rescaling $U_T(T, 0) = X_{T^{-1}}(1, 0)$.

## Main declarations

- `Papers.arxiv_2107_05020.adiabaticOp`,
  `Papers.arxiv_2107_05020.adiabaticEigenvalue`,
  `Papers.arxiv_2107_05020.adiabaticEigenstate`,
  `Papers.arxiv_2107_05020.monotone_adiabaticEigenvalue`,
  `Papers.arxiv_2107_05020.adiabaticEigenvalue_abs_sub_le`,
  `Papers.arxiv_2107_05020.adiabaticEigenvalue_one_zero`,
  `Papers.arxiv_2107_05020.adiabaticEigenvalue_one_one`,
  `Papers.arxiv_2107_05020.adiabaticSpectralGap`,
  `Papers.arxiv_2107_05020.adiabaticMinGap`,
  `Papers.arxiv_2107_05020.exists_adiabaticMinGap_attained`,
  `Papers.arxiv_2107_05020.adiabaticMinGap_pos_iff`:
  ordered adiabatic spectrum, Weyl Lipschitz continuity, and minimum spectral gap.
- `Papers.arxiv_2107_05020.tdseHamiltonian`,
  `Papers.arxiv_2107_05020.tdseGen`,
  `Papers.arxiv_2107_05020.rescaledGen`,
  `Papers.arxiv_2107_05020.tdsePropagator`,
  `Papers.arxiv_2107_05020.tdseState`,
  `Papers.arxiv_2107_05020.tdsePropagator_mem_unitary`,
  `Papers.arxiv_2107_05020.tdseState_hasDerivWithinAt`,
  `Papers.arxiv_2107_05020.tdsePropagator_eq_rescaledPropagator`:
  physical-time Schrödinger propagator, TDSE verification, and rescaling to $[0, 1]$.

## Source correspondence

- `qaoa_ml.tex`:
  - Section III-B (`\label{eq:TDSE}`, lines 274–290) and Section IV-A (`\label{sec:sub_ae}`,
    Eqs. (14)–(21), lines 337–370).
- Note on Eq. (19) (line 350): `qaoa_ml.tex` prints the index upper bound as $\lambda_{N-1}(\tau)$
  instead of $\lambda_{2^N - 1}(\tau)$ (`two_lt_finrank_qubitSpace_two` notes $2 < 2^2$ for
  $N = 2$).
-/

@[expose] public section

open Complex Filter Metric Set TauCeti Topology
open scoped BigOperators ContDiff InnerProductSpace Real Matrix

namespace Papers.arxiv_2107_05020

/-! ### Instantaneous Eigenvalues, Weyl Continuity, and Minimum Spectral Gap -/

/-- Bounded continuous linear operator on `QubitSpace N` corresponding to
`adiabaticHamiltonian`. -/
noncomputable def adiabaticOp {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (τ : ℝ) :
    QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
  (adiabaticHamiltonian H_f τ).toContinuousLinearMap

/-- Definitional expansion of `adiabaticOp`. -/
lemma adiabaticOp_def {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (τ : ℝ) :
    adiabaticOp H_f τ = (adiabaticHamiltonian H_f τ).toContinuousLinearMap := rfl

/-- Evaluation of `adiabaticOp H_f τ` on a state vector. -/
@[simp, grind =]
lemma adiabaticOp_apply {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (τ : ℝ)
    (ψ : QuantumInformation.QubitSpace N) :
    adiabaticOp H_f τ ψ = adiabaticHamiltonian H_f τ ψ := rfl

/-- Affine decomposition `adiabaticOp H_f τ = (1 - τ) • H_B + τ • H_f`. -/
lemma adiabaticOp_eq_smul_add {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (τ : ℝ) :
    adiabaticOp H_f τ =
      (1 - τ) • (QuantumInformation.qaoaMixerHamiltonian.toContinuousLinearMap) +
        τ • H_f.toContinuousLinearMap := by
  ext ψ z
  simp only [adiabaticOp_apply, adiabaticHamiltonian_apply, add_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', PiLp.add_apply, PiLp.smul_apply, Complex.coe_smul]

/-- Self-adjointness of `adiabaticOp H_f τ` when `H_f` is symmetric. -/
lemma isSelfAdjoint_adiabaticOp {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (τ : ℝ) :
    IsSelfAdjoint (adiabaticOp H_f τ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_adiabaticHamiltonian hHf τ)

/-- Smoothness (`C^∞`) of `τ ↦ adiabaticOp H_f τ` over `ℝ`. -/
lemma contDiff_adiabaticOp {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) :
    ContDiff ℝ ∞ (adiabaticOp H_f) := by
  have hfun : adiabaticOp H_f = fun τ : ℝ ↦
      (1 - τ) • (QuantumInformation.qaoaMixerHamiltonian.toContinuousLinearMap) +
        τ • H_f.toContinuousLinearMap := funext (adiabaticOp_eq_smul_add H_f)
  rw [hfun]
  exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)

/-- Ascending instantaneous eigenvalues
$\lambda_0(\tau) \le \lambda_1(\tau) \le \cdots \le \lambda_{2^N - 1}(\tau)$ of
$\tilde{H}(\tau)$. -/
noncomputable def adiabaticEigenvalue {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (τ : ℝ) (k : Fin (2 ^ N)) : ℝ :=
  (isSymmetric_adiabaticHamiltonian hHf τ).eigenvalues (finrank_qubitSpace N) k.rev

/-- Definitional expansion of `adiabaticEigenvalue`. -/
lemma adiabaticEigenvalue_def {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (τ : ℝ) (k : Fin (2 ^ N)) :
    adiabaticEigenvalue hHf τ k =
      (isSymmetric_adiabaticHamiltonian hHf τ).eigenvalues (finrank_qubitSpace N) k.rev := rfl

/-- Orthonormal instantaneous eigenstates $|\psi_k(\tau)\rangle$ corresponding to
`adiabaticEigenvalue hHf τ k`. -/
noncomputable def adiabaticEigenstate {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (τ : ℝ) (k : Fin (2 ^ N)) : QuantumInformation.QubitSpace N :=
  (isSymmetric_adiabaticHamiltonian hHf τ).eigenvectorBasis (finrank_qubitSpace N) k.rev

/-- Definitional expansion of `adiabaticEigenstate`. -/
lemma adiabaticEigenstate_def {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (τ : ℝ) (k : Fin (2 ^ N)) :
    adiabaticEigenstate hHf τ k =
      (isSymmetric_adiabaticHamiltonian hHf τ).eigenvectorBasis (finrank_qubitSpace N) k.rev :=
  rfl

/-- The instantaneous eigenvalues are nondecreasing: $\lambda_j(\tau) \le \lambda_k(\tau)$ for
$j \le k$. -/
theorem monotone_adiabaticEigenvalue {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (τ : ℝ) :
    Monotone (adiabaticEigenvalue hHf τ) := fun _ _ hjk ↦
  (isSymmetric_adiabaticHamiltonian hHf τ).eigenvalues_antitone (finrank_qubitSpace N)
    (Fin.rev_le_rev.mpr hjk)

/-- Time-independent Schrödinger eigenvalue equation
$\tilde{H}(\tau) |\psi_k(\tau)\rangle = \lambda_k(\tau) |\psi_k(\tau)\rangle$. -/
theorem adiabaticHamiltonian_adiabaticEigenstate {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (τ : ℝ) (k : Fin (2 ^ N)) :
    adiabaticHamiltonian H_f τ (adiabaticEigenstate hHf τ k) =
      ((adiabaticEigenvalue hHf τ k : ℝ) : ℂ) • adiabaticEigenstate hHf τ k :=
  (isSymmetric_adiabaticHamiltonian hHf τ).apply_eigenvectorBasis (finrank_qubitSpace N) k.rev

/-- The instantaneous eigenstates form an orthonormal family in `QubitSpace N`. -/
lemma orthonormal_adiabaticEigenstate {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (τ : ℝ) :
    Orthonormal ℂ (adiabaticEigenstate hHf τ) := by
  rw [orthonormal_iff_ite]
  intro i j
  have h := orthonormal_iff_ite.mp
    ((isSymmetric_adiabaticHamiltonian hHf τ).eigenvectorBasis
      (finrank_qubitSpace N)).orthonormal
    i.rev j.rev
  simpa [adiabaticEigenstate, Fin.rev_inj] using h

/-- Each instantaneous eigenstate $|\psi_k(\tau)\rangle$ is normalized. -/
lemma isNormalizedState_adiabaticEigenstate {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (τ : ℝ) (k : Fin (2 ^ N)) :
    QuantumInformation.IsNormalizedState (adiabaticEigenstate hHf τ k) :=
  (QuantumInformation.isNormalizedState_iff _).mpr ((orthonormal_adiabaticEigenstate hHf τ).1 k)

/-- **Time-Independent Eigenstate Expectation Identity** (Section III-B, line 289): if
$H|\psi\rangle = \lambda|\psi\rangle$ for a normalized state $\psi$, then
$\langle H \rangle_\psi = \lambda$. -/
theorem expectationValue_eq_of_eigenstate {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    {ψ : QuantumInformation.QubitSpace N} {μ : ℝ} (hψ : QuantumInformation.IsNormalizedState ψ)
    (heig : H ψ = (μ : ℂ) • ψ) :
    QuantumInformation.expectationValue H ψ = μ := by
  rw [QuantumInformation.expectationValue_apply, heig, inner_smul_right, hψ.inner_self_eq_one,
    mul_one, Complex.ofReal_re]

/-- **Weyl Lipschitz Continuity** of each instantaneous eigenvalue
$\tau \mapsto \lambda_k(\tau)$. -/
theorem adiabaticEigenvalue_abs_sub_le {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (τ₁ τ₂ : ℝ) (k : Fin (2 ^ N)) :
    |adiabaticEigenvalue hHf τ₁ k - adiabaticEigenvalue hHf τ₂ k| ≤
      |τ₁ - τ₂| * ‖adiabaticOp H_f 1 - adiabaticOp H_f 0‖ := by
  have hW := (isSymmetric_adiabaticHamiltonian hHf τ₁).abs_eigenvalues_sub_le_opNorm
    (isSymmetric_adiabaticHamiltonian hHf τ₂) (finrank_qubitSpace N) k.rev
  have hdiff :
      (adiabaticHamiltonian H_f τ₁ - adiabaticHamiltonian H_f τ₂).toContinuousLinearMap =
        (τ₁ - τ₂) • (adiabaticOp H_f 1 - adiabaticOp H_f 0) := by
    refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext fun z ↦ ?_
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply,
      adiabaticHamiltonian_apply, smul_apply, sub_apply, adiabaticOp_apply, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, Complex.real_smul]
    push_cast
    ring
  rw [hdiff, norm_smul, Real.norm_eq_abs] at hW
  exact hW

/-- Continuity of each instantaneous eigenvalue curve $\tau \mapsto \lambda_k(\tau)$. -/
lemma continuous_adiabaticEigenvalue {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (k : Fin (2 ^ N)) :
    Continuous (fun τ ↦ adiabaticEigenvalue hHf τ k) := by
  rw [Metric.continuous_iff]
  intro τ₀ ε hε
  set L : ℝ := ‖adiabaticOp H_f 1 - adiabaticOp H_f 0‖ + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun τ hτ ↦ ?_⟩
  rw [Real.dist_eq] at hτ ⊢
  calc |adiabaticEigenvalue hHf τ k - adiabaticEigenvalue hHf τ₀ k|
      ≤ |τ - τ₀| * ‖adiabaticOp H_f 1 - adiabaticOp H_f 0‖ :=
        adiabaticEigenvalue_abs_sub_le hHf τ τ₀ k
    _ ≤ |τ - τ₀| * L :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    _ < (ε / L) * L := mul_lt_mul_of_pos_right hτ hL
    _ = ε := div_mul_cancel₀ ε hL.ne'

private lemma sum_adiabaticEigenvalue_fin_two {a b c τ : ℝ} :
    adiabaticEigenvalue (isSymmetric_mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c) τ
        ⟨0, by decide⟩ +
      adiabaticEigenvalue (isSymmetric_mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c) τ
        ⟨1, by decide⟩ =
      2 * (a + c) * τ := by
  set H_f := mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c
  set hHf := isSymmetric_mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c
  set b0 := (isSymmetric_adiabaticHamiltonian hHf τ).eigenvectorBasis (finrank_qubitSpace 1)
  have hb_ket : ∀ z : Fin 1 → Bool,
      ⟪QuantumInformation.ket z, adiabaticHamiltonian H_f τ (QuantumInformation.ket z)⟫_ℂ =
        ∑ k : Fin (2 ^ 1), ⟪QuantumInformation.ket z, b0 k⟫_ℂ *
          ⟪b0 k, adiabaticHamiltonian H_f τ (QuantumInformation.ket z)⟫_ℂ := fun z ↦ by
    simpa [RCLike.inner_apply] using
      (b0.sum_inner_mul_inner (QuantumInformation.ket z)
        (adiabaticHamiltonian H_f τ (QuantumInformation.ket z))).symm
  have hdiag : ∀ k : Fin (2 ^ 1),
      ∑ z : Fin 1 → Bool, ⟪QuantumInformation.ket z, b0 k⟫_ℂ *
        ⟪b0 k, adiabaticHamiltonian H_f τ (QuantumInformation.ket z)⟫_ℂ =
        ((isSymmetric_adiabaticHamiltonian hHf τ).eigenvalues (finrank_qubitSpace 1) k : ℂ) := by
    intro k
    have heig := (isSymmetric_adiabaticHamiltonian hHf τ).apply_eigenvectorBasis
      (finrank_qubitSpace 1) k
    have hconj : ∀ z : Fin 1 → Bool,
        ⟪b0 k, adiabaticHamiltonian H_f τ (QuantumInformation.ket z)⟫_ℂ =
          ((isSymmetric_adiabaticHamiltonian hHf τ).eigenvalues (finrank_qubitSpace 1) k : ℂ) *
            ⟪b0 k, QuantumInformation.ket z⟫_ℂ := fun z ↦ by
      dsimp only [b0]
      rw [← (isSymmetric_adiabaticHamiltonian hHf τ) _ (QuantumInformation.ket z), heig,
        inner_smul_left]
      simp [Complex.conj_ofReal]
    simp_rw [hconj]
    have hpull :
        (∑ z : Fin 1 → Bool, ⟪QuantumInformation.ket z, b0 k⟫_ℂ *
          (((isSymmetric_adiabaticHamiltonian hHf τ).eigenvalues (finrank_qubitSpace 1) k : ℂ) *
            ⟪b0 k, QuantumInformation.ket z⟫_ℂ)) =
          ((isSymmetric_adiabaticHamiltonian hHf τ).eigenvalues (finrank_qubitSpace 1) k : ℂ) *
            ∑ z : Fin 1 → Bool, ⟪b0 k, QuantumInformation.ket z⟫_ℂ *
              ⟪QuantumInformation.ket z, b0 k⟫_ℂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hpull]
    have hid : ∑ z : Fin 1 → Bool, ⟪b0 k, QuantumInformation.ket z⟫_ℂ *
        ⟪QuantumInformation.ket z, b0 k⟫_ℂ = 1 := by
      let kb := ketBasis 1
      have hsum := kb.sum_inner_mul_inner (b0 k) (b0 k)
      have hnorm : ⟪b0 k, b0 k⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b0.orthonormal.1 k]; simp
      have hrew : (∑ z : Fin 1 → Bool, ⟪b0 k, QuantumInformation.ket z⟫_ℂ *
          ⟪QuantumInformation.ket z, b0 k⟫_ℂ) =
          ∑ z : Fin 1 → Bool, ⟪b0 k, kb z⟫_ℂ * ⟪kb z, b0 k⟫_ℂ := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [ketBasis_apply]
      rw [hrew]
      simpa only [hnorm, RCLike.inner_apply] using hsum
    rw [hid, mul_one]
  have htr_c :
      ((adiabaticEigenvalue hHf τ ⟨0, by decide⟩ +
        adiabaticEigenvalue hHf τ ⟨1, by decide⟩ : ℝ) : ℂ) =
        ∑ z : Fin 1 → Bool,
          ⟪QuantumInformation.ket z, adiabaticHamiltonian H_f τ (QuantumInformation.ket z)⟫_ℂ := by
    have hu : (Finset.univ : Finset (Fin (2 ^ 1))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    simp_rw [hb_ket]
    rw [Finset.sum_comm]
    simp_rw [hdiag]
    rw [hu, Finset.sum_pair (by decide)]
    dsimp only [adiabaticEigenvalue]
    have hr0 : (⟨0, by decide⟩ : Fin (2 ^ 1)).rev = ⟨1, by decide⟩ := rfl
    have hr1 : (⟨1, by decide⟩ : Fin (2 ^ 1)).rev = ⟨0, by decide⟩ := rfl
    rw [hr0, hr1, Complex.ofReal_add]
    ring
  have hket_sum :
      (∑ z : Fin 1 → Bool,
        ⟪QuantumInformation.ket z, adiabaticHamiltonian H_f τ (QuantumInformation.ket z)⟫_ℂ) =
        ((2 * (a + c) * τ : ℝ) : ℂ) := by
    have h00 : ⟪QuantumInformation.ket ![false],
        adiabaticHamiltonian H_f τ (QuantumInformation.ket ![false])⟫_ℂ =
        (((a - 2 * b + c) * τ : ℝ) : ℂ) := by
      simp only [adiabaticHamiltonian_apply, inner_add_right, inner_smul_right,
        QuantumInformation.qaoaMixerHamiltonian_apply, Fin.sum_univ_one,
        QuantumInformation.inner_ket_pauliXOp_ket, mul_zero, zero_add]
      rw [mlProblemHamiltonian_ket, inner_smul_right, QuantumInformation.inner_ket_self, mul_one,
        mlBitObjective_apply, mlBpskObjective_def, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one]
      have hf : Finset.univ.filter (fun l : Fin 1 ↦ (0 : Fin 1) < l) = ∅ := by decide
      simp only [hf, Finset.sum_empty, Matrix.of_apply, bitToBpsk_apply,
        Matrix.cons_val_fin_one, QuantumInformation.bitSpin_false]
      push_cast; ring
    have h11 : ⟪QuantumInformation.ket ![true],
        adiabaticHamiltonian H_f τ (QuantumInformation.ket ![true])⟫_ℂ =
        (((a + 2 * b + c) * τ : ℝ) : ℂ) := by
      simp only [adiabaticHamiltonian_apply, inner_add_right, inner_smul_right,
        QuantumInformation.qaoaMixerHamiltonian_apply, Fin.sum_univ_one,
        QuantumInformation.inner_ket_pauliXOp_ket, mul_zero, zero_add]
      dsimp only [H_f]
      rw [mlProblemHamiltonian_one_ket_true, inner_smul_right, QuantumInformation.inner_ket_self,
        mul_one]
      push_cast; ring
    have heqv : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hz : z 0
      · left; ext k; fin_cases k; exact hz
      · right; ext k; fin_cases k; exact hz
    have hne_z : (![false] : Fin 1 → Bool) ≠ ![true] := by
      intro hq; simpa using congrFun hq 0
    rw [heqv, Finset.sum_pair hne_z, h00, h11]
    push_cast; ring
  exact Complex.ofReal_injective (htr_c.trans hket_sum)

private lemma singleQubitAdiabaticEigenvalue_root {a b c τ : ℝ} (k : Fin (2 ^ 1)) :
    let hHf := isSymmetric_mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c
    (adiabaticEigenvalue hHf τ k - singleQubitEigenvalueLow a b c τ) *
      (adiabaticEigenvalue hHf τ k - singleQubitEigenvalueHigh a b c τ) = 0 := by
  intro hHf
  set H_f := mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c
  set l := adiabaticEigenvalue hHf τ k
  set ψ := adiabaticEigenstate hHf τ k
  set v : EuclideanSpace ℂ (Fin 2) := QuantumInformation.singleQubitSpaceEquiv ψ
  have hv_ne : v ≠ 0 := by
    intro h0
    have hψ0 : ψ = 0 := QuantumInformation.singleQubitSpaceEquiv.injective (by simpa [v] using h0)
    have hn : ‖ψ‖ = 1 := (isNormalizedState_adiabaticEigenstate hHf τ k).norm_eq_one
    rw [hψ0, norm_zero] at hn
    exact zero_ne_one hn
  have heig : adiabaticHamiltonian H_f τ ψ = (l : ℂ) • ψ :=
    adiabaticHamiltonian_adiabaticEigenstate hHf τ k
  have hmat : ((singleQubitAdiabaticMat a b c τ - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      Complex.ofReal) *ᵥ v.ofLp = 0 := by
    have hconj := congrArg (fun T ↦ T v) (singleQubitSpaceEquiv_adiabaticHamiltonian a b c τ)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hconj
    have hv_symm : QuantumInformation.singleQubitSpaceEquiv.symm.toLinearEquiv v = ψ :=
      QuantumInformation.singleQubitSpaceEquiv.symm_apply_apply ψ
    rw [hv_symm, heig, map_smul] at hconj
    change (l : ℂ) • v = _ at hconj
    ext i
    have hci := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u.ofLp i) hconj
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.map_apply] at hci
    rw [Pi.zero_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.ofReal_sub, apply_ite Complex.ofReal,
      Complex.ofReal_zero, sub_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hci, sub_self]
  have hdet0 :
      ((singleQubitAdiabaticMat a b c τ - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        Complex.ofReal).det = 0 := by
    by_contra hne
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hne hmat
    exact hv_ne (by ext i; exact congrFun h0 i)
  have hdet_r :
      (singleQubitAdiabaticMat a b c τ - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    have hm :
        ((singleQubitAdiabaticMat a b c τ - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
          Complex.ofReal).det =
          (((singleQubitAdiabaticMat a b c τ -
            l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det : ℝ) : ℂ) := by
      simp only [Matrix.det_fin_two, Matrix.map_apply, Complex.ofReal_sub, Complex.ofReal_mul]
    rw [hm, Complex.ofReal_eq_zero] at hdet0
    exact hdet0
  rwa [det_singleQubitAdiabaticMat_sub_smul_one] at hdet_r

/-- For $N = 1$, the lower adiabatic eigenvalue `adiabaticEigenvalue _ τ 0` matches the analytical
branch `singleQubitEigenvalueLow a b c τ`. -/
theorem adiabaticEigenvalue_one_zero (a b c τ : ℝ) :
    adiabaticEigenvalue (isSymmetric_mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c) τ
      ⟨0, by decide⟩ = singleQubitEigenvalueLow a b c τ := by
  set hHf := isSymmetric_mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c
  set l₀ := adiabaticEigenvalue hHf τ ⟨0, by decide⟩
  set l₁ := adiabaticEigenvalue hHf τ ⟨1, by decide⟩
  set L := singleQubitEigenvalueLow a b c τ
  set H := singleQubitEigenvalueHigh a b c τ
  have hsum : l₀ + l₁ = L + H := by
    dsimp only [L, H]
    rw [sum_adiabaticEigenvalue_fin_two, singleQubitEigenvalueLow_def,
      singleQubitEigenvalueHigh_def]
    ring
  have hord : l₀ ≤ l₁ := monotone_adiabaticEigenvalue hHf τ (by decide)
  have hLH : L ≤ H := singleQubitEigenvalueLow_le_high a b c τ
  rcases mul_eq_zero.mp (singleQubitAdiabaticEigenvalue_root (a := a) (b := b) (c := c) (τ := τ)
      ⟨0, by decide⟩) with h0 | h0
  · exact sub_eq_zero.mp h0
  · have hl0 : l₀ = H := sub_eq_zero.mp h0
    linarith

/-- For $N = 1$, the upper adiabatic eigenvalue `adiabaticEigenvalue _ τ 1` matches the analytical
branch `singleQubitEigenvalueHigh a b c τ`. -/
theorem adiabaticEigenvalue_one_one (a b c τ : ℝ) :
    adiabaticEigenvalue (isSymmetric_mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c) τ
      ⟨1, by decide⟩ = singleQubitEigenvalueHigh a b c τ := by
  have hsum := sum_adiabaticEigenvalue_fin_two (a := a) (b := b) (c := c) (τ := τ)
  rw [adiabaticEigenvalue_one_zero, singleQubitEigenvalueLow_def] at hsum
  rw [singleQubitEigenvalueHigh_def]
  linarith

/-- Instantaneous spectral gap $\lambda_1(\tau) - \lambda_0(\tau)$ of $\tilde{H}(\tau)$ for a
system of $N \ge 1$ qubits. -/
noncomputable def adiabaticSpectralGap {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (τ : ℝ) : ℝ :=
  adiabaticEigenvalue hHf τ
      ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ -
    adiabaticEigenvalue hHf τ
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩

/-- Definitional expansion of `adiabaticSpectralGap`. -/
lemma adiabaticSpectralGap_def {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (τ : ℝ) :
    adiabaticSpectralGap hHf hN τ =
      adiabaticEigenvalue hHf τ
          ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2)
            (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ -
        adiabaticEigenvalue hHf τ
          ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2)
            (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ := rfl

/-- Minimum spectral gap $g = \min_{0 \le \tau \le 1}(\lambda_1(\tau) - \lambda_0(\tau))$
(Eq. (21)) for $N \ge 1$ qubits. -/
noncomputable def adiabaticMinGap {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) : ℝ :=
  sInf (adiabaticSpectralGap hHf hN '' Icc 0 1)

/-- Continuity of the instantaneous spectral gap
$\tau \mapsto \lambda_1(\tau) - \lambda_0(\tau)$. -/
lemma continuous_adiabaticSpectralGap {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) :
    Continuous (adiabaticSpectralGap hHf hN) := by
  change Continuous (fun τ ↦
    adiabaticEigenvalue hHf τ
        ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ -
      adiabaticEigenvalue hHf τ
        ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩)
  exact (continuous_adiabaticEigenvalue hHf _).sub (continuous_adiabaticEigenvalue hHf _)

/-- Every $\tau \in [0, 1]$ satisfies `adiabaticMinGap hHf hN ≤ adiabaticSpectralGap hHf hN τ`. -/
theorem adiabaticMinGap_le {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    adiabaticMinGap hHf hN ≤ adiabaticSpectralGap hHf hN τ := by
  have hcomp : IsCompact (adiabaticSpectralGap hHf hN '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (continuous_adiabaticSpectralGap hHf hN)
  exact csInf_le hcomp.bddBelow ⟨τ, hτ, rfl⟩

/-- **Attainment of the Minimum Spectral Gap**: there exists $\tau^* \in [0, 1]$ at which
$\lambda_1(\tau^*) - \lambda_0(\tau^*) = g$. -/
theorem exists_adiabaticMinGap_attained {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) :
    ∃ τStar ∈ Icc (0 : ℝ) 1, adiabaticSpectralGap hHf hN τStar = adiabaticMinGap hHf hN := by
  obtain ⟨τStar, hτStar, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩
    (continuous_adiabaticSpectralGap hHf hN).continuousOn
  refine ⟨τStar, hτStar, le_antisymm ?_ (adiabaticMinGap_le hHf hN hτStar)⟩
  exact le_csInf ⟨adiabaticSpectralGap hHf hN 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
    fun _ ⟨t, ht, hteq⟩ ↦ hteq ▸ hmin ht

/-- **Minimum-Gap Positivity Equivalence**: $g > 0$ if and only if
$\lambda_0(\tau) < \lambda_1(\tau)$ for every $\tau \in [0, 1]$. -/
theorem adiabaticMinGap_pos_iff {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) :
    0 < adiabaticMinGap hHf hN ↔
      ∀ τ ∈ Icc (0 : ℝ) 1,
        adiabaticEigenvalue hHf τ
          ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2)
            (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ <
          adiabaticEigenvalue hHf τ
          ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2)
            (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ := by
  constructor
  · intro hg τ hτ
    have hle := hg.trans_le (adiabaticMinGap_le hHf hN hτ)
    dsimp only [adiabaticSpectralGap] at hle
    linarith
  · intro hlt
    obtain ⟨τStar, hτStar, hmin⟩ := exists_adiabaticMinGap_attained hHf hN
    rw [← hmin]
    exact sub_pos.mpr (hlt τStar hτStar)

/-- Note on source Eq. (19): for $N = 2$ qubits the Hilbert space `QubitSpace 2` has dimension
$2^2 = 4 > 2$. -/
lemma two_lt_finrank_qubitSpace_two :
    2 < Module.finrank ℂ (QuantumInformation.QubitSpace 2) := by
  rw [finrank_qubitSpace]
  decide

/-! ### Physical-Time Schrödinger Propagator and Rescaling to Dimensionless Time -/

/-- Physical-time Hamiltonian $H(t) = \tilde{H}(t / T)$ on `QubitSpace N` (Eq. (11)). -/
noncomputable def tdseHamiltonian {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (T t : ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  adiabaticHamiltonian H_f (t / T)

/-- Skew-adjoint physical-time TDSE generator $-i \tilde{H}(t / T)$ on `QubitSpace N`. -/
noncomputable def tdseGen {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (T t : ℝ) :
    QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
  (-Complex.I) • adiabaticOp H_f (t / T)

/-- Dimensionless-time skew-adjoint adiabatic generator $-i \tilde{H}(s)$ on `QubitSpace N`. -/
noncomputable def rescaledGen {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (s : ℝ) :
    QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
  (-Complex.I) • adiabaticOp H_f s

/-- Definitional expansion of `rescaledGen`. -/
lemma rescaledGen_def {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (s : ℝ) :
    rescaledGen H_f s = (-Complex.I) • adiabaticOp H_f s := rfl

lemma continuous_tdseGen {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (T : ℝ) :
    Continuous (tdseGen H_f T) := by
  change Continuous (fun t ↦ (-Complex.I) • adiabaticOp H_f (t / T))
  exact (continuous_const (y := (-Complex.I : ℂ))).smul
    ((contDiff_adiabaticOp H_f).continuous.comp (continuous_id.div_const T))

lemma contDiff_rescaledGen {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) :
    ContDiff ℝ ∞ (rescaledGen H_f) := by
  change ContDiff ℝ ∞ (fun s ↦ (-Complex.I) • adiabaticOp H_f s)
  exact (contDiff_const (c := (-Complex.I : ℂ))).smul (contDiff_adiabaticOp H_f)

lemma star_rescaledGen {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (s : ℝ) :
    star (rescaledGen H_f s) = -rescaledGen H_f s := by
  dsimp only [rescaledGen]
  rw [star_smul, star_def, map_neg, Complex.conj_I,
    (isSelfAdjoint_adiabaticOp hHf s).star_eq, neg_smul]

lemma star_tdseGen {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (T t : ℝ) :
    star (tdseGen H_f T t) = -tdseGen H_f T t :=
  star_rescaledGen hHf (t / T)

/-- Unitarity of any Dyson `linearPropagator` generated by a continuous skew-adjoint family. -/
lemma linearPropagator_mem_unitary_of_skew {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ → H →L[ℂ] H} (hp : Continuous p)
    (hskew : ∀ s, star (p s) = -p s) (t r : ℝ) :
    linearPropagator p t r ∈ unitary (H →L[ℂ] H) := by
  have hmem := fun u ↦ dysonSeries_mem_unitary hp.neg (fun s ↦ by simp [hskew s]) u
  have hstar : star (dysonSeries (-p) t) = dysonSeriesLeft p t := by
    rw [← mul_one (star (dysonSeries (-p) t)), ← dysonSeries_neg_mul_dysonSeriesLeft hp t,
      ← mul_assoc, Unitary.star_mul_self_of_mem (hmem t), one_mul]
  rw [linearPropagator_def]
  exact Submonoid.mul_mem _ (hstar ▸ Unitary.star_mem (hmem t)) (hmem r)

/-- Physical-time unitary propagator $U_T(t, s)$ solving the time-dependent Schrödinger equation
$i \frac{\mathrm{d}}{\mathrm{d}t} U_T(t, s) = H(t) U_T(t, s)$ on $[0, T]$ via `linearPropagator`. -/
noncomputable def tdsePropagator {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    {T : ℝ} (hT : 0 < T) (t s : ℝ) :
    QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
  linearPropagator (extendIcc 0 T hT.le (tdseGen H_f T)) t s

/-- Physical-time Schrödinger state $|\psi_T(t)\rangle = U_T(t, 0)|\psi_0\rangle$. -/
noncomputable def tdseState {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    {T : ℝ} (hT : 0 < T) (ψ₀ : QuantumInformation.QubitSpace N) (t : ℝ) :
    QuantumInformation.QubitSpace N :=
  tdsePropagator H_f hT t 0 ψ₀

/-- Definitional expansion of `tdseState`. -/
lemma tdseState_def {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    {T : ℝ} (hT : 0 < T) (ψ₀ : QuantumInformation.QubitSpace N) (t : ℝ) :
    tdseState H_f hT ψ₀ t = tdsePropagator H_f hT t 0 ψ₀ := rfl

/-- Unitarity of the physical-time Schrödinger propagator `tdsePropagator`. -/
theorem tdsePropagator_mem_unitary {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) {T : ℝ} (hT : 0 < T) (t s : ℝ) :
    tdsePropagator H_f hT t s ∈
      unitary (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) := by
  refine linearPropagator_mem_unitary_of_skew
    (continuous_extendIcc_of_continuousOn hT.le (continuous_tdseGen H_f T).continuousOn)
    (fun r ↦ ?_) t s
  rw [extendIcc_apply]
  exact star_tdseGen hHf T _

/-- Norm preservation along the physical-time Schrödinger evolution. -/
@[simp]
lemma norm_tdseState {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) {T : ℝ} (hT : 0 < T) (ψ₀ : QuantumInformation.QubitSpace N) (t : ℝ) :
    ‖tdseState H_f hT ψ₀ t‖ = ‖ψ₀‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (tdsePropagator_mem_unitary hHf hT t 0) ψ₀

/-- Normalized initial states remain normalized under `tdseState`. -/
lemma isNormalizedState_tdseState {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) {T : ℝ} (hT : 0 < T) {ψ₀ : QuantumInformation.QubitSpace N}
    (hψ₀ : QuantumInformation.IsNormalizedState ψ₀) (t : ℝ) :
    QuantumInformation.IsNormalizedState (tdseState H_f hT ψ₀ t) := by
  rwa [QuantumInformation.isNormalizedState_iff, norm_tdseState hHf hT,
    ← QuantumInformation.isNormalizedState_iff]

/-- Initial condition $|\psi_T(0)\rangle = |\psi_0\rangle$. -/
@[simp]
lemma tdseState_zero {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    {T : ℝ} (hT : 0 < T) (ψ₀ : QuantumInformation.QubitSpace N) :
    tdseState H_f hT ψ₀ 0 = ψ₀ := by
  dsimp only [tdseState, tdsePropagator]
  rw [linearPropagator_self
    (continuous_extendIcc_of_continuousOn hT.le (continuous_tdseGen H_f T).continuousOn) 0,
    one_apply_eq_self]

/-- **Time-Dependent Schrödinger Equation (Eq. (10))**: for every $t \in [0, T]$, the state
`tdseState H_f hT ψ₀` has derivative within $[0, T]$ satisfying
$i \frac{\mathrm{d}}{\mathrm{d}t}|\psi_T(t)\rangle = H(t)|\psi_T(t)\rangle$. -/
theorem tdseState_hasDerivWithinAt {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    {T : ℝ} (hT : 0 < T) (ψ₀ : QuantumInformation.QubitSpace N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (tdseState H_f hT ψ₀)
      ((-Complex.I) • tdseHamiltonian H_f T t (tdseState H_f hT ψ₀ t)) (Icc 0 T) t := by
  have hd := hasDerivWithinAt_linearPropagator_extendIcc_left hT.le
    (continuous_tdseGen H_f T).continuousOn ht 0
  let ev : (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) →L[ℝ]
      QuantumInformation.QubitSpace N :=
    (ContinuousLinearMap.apply ℂ (QuantumInformation.QubitSpace N) ψ₀).restrictScalars ℝ
  refine (ev.hasFDerivAt.comp_hasDerivWithinAt t hd).congr_deriv ?_
  change (tdseGen H_f T t * tdsePropagator H_f hT t 0) ψ₀ = _
  dsimp only [tdseGen, tdseHamiltonian, tdseState]
  rw [mul_apply_eq_comp, smul_apply, adiabaticOp_apply]

/-- Corollarial form of Eq. (10) multiplied by $i$:
$i \frac{\mathrm{d}}{\mathrm{d}t}|\psi_T(t)\rangle = H(t)|\psi_T(t)\rangle$. -/
theorem Complex_I_smul_derivWithin_tdseState {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    {T : ℝ} (hT : 0 < T) (ψ₀ : QuantumInformation.QubitSpace N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Complex.I • derivWithin (tdseState H_f hT ψ₀) (Icc 0 T) t =
      tdseHamiltonian H_f T t (tdseState H_f hT ψ₀ t) := by
  rw [(tdseState_hasDerivWithinAt H_f hT ψ₀ ht).derivWithin (uniqueDiffOn_Icc hT t ht),
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- Dimensionless-time propagator $X_\varepsilon(s, r)$ generated by
$\varepsilon^{-1}(-i \tilde{H})$ on $[0, 1]$. -/
noncomputable def rescaledPropagator {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (ε s r : ℝ) :
    QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
  linearPropagator (extendIcc 0 1 zero_le_one (fun u ↦ ε⁻¹ • rescaledGen H_f u)) s r

/-- Definitional expansion of `rescaledPropagator`. -/
lemma rescaledPropagator_def {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (ε s r : ℝ) :
    rescaledPropagator H_f ε s r =
      linearPropagator (extendIcc 0 1 zero_le_one (fun u ↦ ε⁻¹ • rescaledGen H_f u)) s r := rfl

private lemma projIcc_div_eq {T t : ℝ} (hT : 0 < T) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one (t / T) : ℝ) = (Set.projIcc 0 T hT.le t : ℝ) / T := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [Set.projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg ht0 hT.le),
      Set.projIcc_of_le_left hT.le ht0, zero_div]
  · rcases le_or_gt t T with htT | htT
    · rw [Set.projIcc_of_mem zero_le_one ⟨(div_pos ht0 hT).le, (div_le_one hT).mpr htT⟩,
        Set.projIcc_of_mem hT.le ⟨ht0.le, htT⟩]
    · rw [Set.projIcc_of_right_le zero_le_one ((one_le_div hT).mpr htT.le),
        Set.projIcc_of_right_le hT.le htT.le, div_self hT.ne']

/-- **Time-Rescaling Identity**: $U_T(T, 0) = X_{T^{-1}}(1, 0)$, identifying the final
physical-time Schrödinger propagator at $t = T$ with the dimensionless-time propagator at
$\varepsilon = T^{-1}$. -/
theorem tdsePropagator_eq_rescaledPropagator {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    {T : ℝ} (hT : 0 < T) :
    tdsePropagator H_f hT T 0 = rescaledPropagator H_f T⁻¹ 1 0 := by
  let p := extendIcc 0 1 zero_le_one (fun u ↦ (T⁻¹)⁻¹ • rescaledGen H_f u)
  let q := extendIcc 0 T hT.le (tdseGen H_f T)
  have hp : Continuous p := continuous_extendIcc_of_continuousOn zero_le_one
    ((contDiff_rescaledGen H_f).continuous.const_smul (T⁻¹)⁻¹).continuousOn
  have hq : Continuous q := continuous_extendIcc_of_continuousOn hT.le
    (continuous_tdseGen H_f T).continuousOn
  let Y : ℝ → QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
    fun t ↦ linearPropagator p (t / T) 0
  have hY_deriv : ∀ t : ℝ, HasDerivAt Y (q t * Y t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun τ ↦ linearPropagator p τ 0) (p (t / T) * Y t) (t / T) :=
      hasDerivAt_linearPropagator_left hp (t / T) 0
    have hd2 : HasDerivAt (fun t : ℝ ↦ t / T) T⁻¹ t :=
      (hasDerivAt_id t).div_const T |>.congr_deriv (one_div T)
    refine (hd1.scomp t hd2).congr_deriv ?_
    have hsm : T⁻¹ • p (t / T) = q t := by
      dsimp only [p, q]
      rw [extendIcc_apply, extendIcc_apply]
      dsimp only [tdseGen, rescaledGen]
      rw [projIcc_div_eq hT, inv_inv, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hT.ne', one_smul]
    rw [← smul_mul_assoc, hsm]
  have heq := eq_linearPropagator_mul hq hY_deriv T 0
  have hY0 : Y 0 = 1 := by
    dsimp only [Y]; rw [zero_div, linearPropagator_self hp 0]
  change Y T = tdsePropagator H_f hT T 0 * Y 0 at heq
  rw [hY0, mul_one] at heq
  dsimp only [Y] at heq
  rw [div_self hT.ne'] at heq
  exact heq.symm

end Papers.arxiv_2107_05020
