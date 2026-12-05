module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty, "Optimal
   Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical Systems",
   arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02403.BandwidthConstraints
public import Papers.arxiv_2102_02403.CodesignKC
public import Papers.arxiv_2102_02403.CodesignKOmega
public import Papers.arxiv_2102_02403.CounterexamplePlants

import Mathlib.Tactic

/-!
# Co-Design and Bandwidth Counterexamples to Source Discrepancies (`arXiv:2102.02403v1`)

This module constructs concrete cyber-physical system counterexamples on canonical `CpsPlant`,
`LqrWeights`, `CyberTopology`, `BandwidthParams`, `lyapunovP`, and `lyapunovL` carriers disproving
the first three statement discrepancies in `MAIN.tex`:

1. `erratum_theoremktau_disproof`: disproves Theorem 2 (``, `(28a)`–`(28c)`),
   where the `+\alpha I \succeq 0` sign admits destabilizing gain perturbations `K = -2 I_2`.
2. `erratum_theoremkc_disproof` and `erratum_theoremkc_sign_corrected_disproof`: disproves
   Theorem 3 (``, `(30a)`–`(30c)`) both under `+\alpha I \succeq 0` (even with
   `\hat{N}_d = N_d`) and after flipping the sign to `\preceq 0` when `E_d(c) \ne 0`.
3. `erratum_propositionkcktau_disproof`: disproves both parts of Proposition 1
   (``, `(32)`/`(34)`) caused by subtracting the positive denominator `D`
   (`p_1 - p_2`, `p_3 - p_4`, and the `p_2 = -\tau_o^*` exponent typo).

Counterexamples for eq. `(40)`/`(36)` and Proposition 2 live in
`Papers.arxiv_2102_02403.ErrataADMMAndTopology`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder
open scoped Matrix.Norms.L2Operator

/-! ### 1. Erratum 1: Theorem 2 (``, eqs. `(28a)`–`(28c)`) -/

section ErratumTheoremKtau

/-- Unrepaired `(K, \omega_o)` SDP relaxation predicate using the positive semidefinite sign
`+\alpha I \succeq 0`. -/
noncomputable def TheoremKtauRawCondition {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K_star : Matrix (Fin m) (Fin n) ℝ) (omega_star c_star : ℝ)
    (dK : Matrix (Fin m) (Fin n) ℝ) (dP : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (dOmega alpha zeta1 zeta2 : ℝ) : Prop :=
  let P_star := lyapunovP (N := N) wts T K_star (1 / omega_star) c_star
  let Acl_star := closedLoopMat (N := N) plant T K_star (1 / omega_star) c_star
  let P := P_star + dP
  let Ctilde_star := tildeC (N := N) T K_star c_star
  let dCtilde := tildeC (N := N) T dK c_star
  let A1 := -(scriptB N plant.B * dCtilde) + dOmega • lambdaMat N n
  let phi0 := Acl_starᵀ * P + P * Acl_star
  let phi1 := A1ᵀ * P_star + P_star * A1
  let psi0 := tildeQ N wts.Q + Ctilde_starᵀ * wts.R * Ctilde_star +
    dCtildeᵀ * wts.R * Ctilde_star + Ctilde_starᵀ * wts.R * dCtilde
  0 < alpha ∧
  (phi0 + phi1 + psi0 + alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)).PosSemidef ∧
  |dOmega| ≤ zeta1 ∧ ‖dP‖ ≤ zeta2 ∧
  2 * zeta1 * ‖(lambdaMat N n)ᵀ * dP‖ +
    2 * zeta2 * ‖scriptB N plant.B * dCtilde‖ + ‖CFC.sqrt wts.R * dCtilde‖ ^ 2 ≤ alpha

/-- Counterexample showing that `TheoremKtauRawCondition` admits destabilizing perturbations
`dK = -2 I_2` from the stabilizing nominal tuple `(0, 1, 0)` on `unitNegOnePlant`. -/
theorem erratum_theoremktau_disproof :
    ∃ (dK : Matrix (Fin 2) (Fin 2) ℝ) (dP : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ)
      (dOmega alpha zeta1 zeta2 : ℝ),
      InStabilitySet (N := 2) unitNegOnePlant twoNodeIdTopology (0, 1, 0) ∧
      TheoremKtauRawCondition (N := 2) unitIdentityWeights twoNodeIdTopology 0 1 0
        dK dP dOmega alpha zeta1 zeta2 ∧
      ¬ InStabilitySet (N := 2) unitNegOnePlant twoNodeIdTopology
          (0 + dK, 1 / (1 + dOmega), 0) := by
  let dK : Matrix (Fin 2) (Fin 2) ℝ := -(2 : ℝ) • 1
  let dCtilde := tildeC (N := 2) twoNodeIdTopology dK 0
  let P_star := lyapunovP (N := 2) unitIdentityWeights twoNodeIdTopology 0 (1 / 1) 0
  let A1 := -(scriptB 2 unitNegOnePlant.B * dCtilde) + (0 : ℝ) • lambdaMat 2 2
  let S := A1ᵀ * P_star + P_star * A1
  let rhs : ℝ := 2 * 1 * ‖(lambdaMat 2 2)ᵀ * (0 : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ)‖ +
    2 * 1 * ‖scriptB 2 unitNegOnePlant.B * dCtilde‖ +
    ‖CFC.sqrt unitIdentityWeights.R * dCtilde‖ ^ 2
  let alpha : ℝ := max (rhs + 1) (‖S‖ + 1)
  refine ⟨dK, 0, 0, alpha, 1, 1, inStabilitySet_unitNegOne_zero, ?_, ?_⟩
  · have hPspec := lyapunovP_spec (N := 2) unitIdentityWeights twoNodeIdTopology (K := 0)
      (tauO := 1 / 1) (c := 0) (by simpa using closedLoopMat_unitNegOne_zero_hurw)
    have hCt0 : tildeC (N := 2) twoNodeIdTopology 0 0 = 0 := by
      simp [tildeC_def, gainInter_def, gainIntra_def]
    have hphi0 : (closedLoopMat (N := 2) unitNegOnePlant twoNodeIdTopology 0 (1 / 1) 0)ᵀ *
        (P_star + 0) + (P_star + 0) *
        closedLoopMat (N := 2) unitNegOnePlant twoNodeIdTopology 0 (1 / 1) 0 =
        -tildeQ 2 unitIdentityWeights.Q := by
      have h1 := hPspec.1
      rw [closedLoopOutputGram_def, hCt0] at h1
      simpa [P_star] using h1
    have hpsi0 : tildeQ 2 unitIdentityWeights.Q +
        (tildeC (N := 2) twoNodeIdTopology 0 0)ᵀ * unitIdentityWeights.R *
          tildeC (N := 2) twoNodeIdTopology 0 0 +
        dCtildeᵀ * unitIdentityWeights.R * tildeC (N := 2) twoNodeIdTopology 0 0 +
        (tildeC (N := 2) twoNodeIdTopology 0 0)ᵀ * unitIdentityWeights.R * dCtilde =
        tildeQ 2 unitIdentityWeights.Q := by
      rw [hCt0]
      simp
    have hSsymm : S.IsSymm := by
      change (A1ᵀ * P_star + P_star * A1).IsSymm
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPspec.2.1.eq, add_comm]
    have halpha_S : ‖S‖ ≤ alpha := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    dsimp only [TheoremKtauRawCondition]
    refine ⟨lt_of_lt_of_le (by linarith [show 0 ≤ rhs by positivity]) (le_max_left _ _), ?_,
      by norm_num, by simp, (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)⟩
    rw [hpsi0]
    exact psd_cancel_add_smul hphi0 rfl hSsymm halpha_S
  · rw [inStabilitySet_iff]
    rintro ⟨_, hHurw, _⟩
    have htau : (1 / (1 + 0 : ℝ)) = 1 := by norm_num
    rw [zero_add, htau] at hHurw
    exact not_isHurwitz_unitNegOne_destab hHurw

end ErratumTheoremKtau

/-! ### 3. Erratum 2: Theorem 3 (``, eqs. `(30a)`–`(30c)`) -/

section ErratumTheoremKc

/-- Linearized LMI matrix expression on the left-hand side of the `(K, c)` SDP condition using
`affineNdApprox N n chi`. -/
noncomputable def theoremKcLmiMat {N n m r ncn : ℕ} [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    (K_star : Matrix (Fin m) (Fin n) ℝ) (tauO_star c_star : ℝ)
    (chi : Matrix (Fin N) (Fin 2) ℝ) (dK : Matrix (Fin m) (Fin n) ℝ)
    (dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) (dc alpha : ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  let c := c_star + dc
  let L_star := lyapunovL (N := N) plant T K_star tauO_star c_star
  let Acl_star := closedLoopMat (N := N) plant T K_star tauO_star c_star
  let L := L_star + dL
  let dNd := affineNdApprox N n chi c - ndMat N n c_star
  let A1 := -(scriptB N plant.B *
    (gainInter T K_star * dNdᵀ + gainInter T dK * (ndMat N n c_star)ᵀ +
      gainIntra T dK * (noMat N n)ᵀ))
  Acl_star * L + L * Acl_starᵀ + (A1 * L_star + L_star * A1ᵀ) +
    scriptB N plant.B * (scriptB N plant.B)ᵀ +
    alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)

/-- Perturbation-norm upper bound for the unrepaired `(K, c)` SDP formulation. -/
noncomputable def theoremKcNormBound {N n m r ncn : ℕ} [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    (K_star : Matrix (Fin m) (Fin n) ℝ) (tauO_star c_star : ℝ)
    (chi : Matrix (Fin N) (Fin 2) ℝ) (dK : Matrix (Fin m) (Fin n) ℝ)
    (dc alpha beta S_bound : ℝ) : Prop :=
  let L_star := lyapunovL (N := N) plant T K_star tauO_star c_star
  let dNd := affineNdApprox N n chi (c_star + dc) - ndMat N n c_star
  let dKd := gainInter T dK
  2 * beta * ‖scriptB N plant.B * (dKd * (ndMat N n c_star)ᵀ + gainIntra T dK * (noMat N n)ᵀ)‖ +
    2 * (beta * S_bound * ‖scriptB N plant.B * dKd‖ +
      beta * ‖scriptB N plant.B * gainInter T K_star * dNdᵀ‖ +
      S_bound * ‖scriptB N plant.B * dKd‖ * ‖L_star‖) ≤ alpha

/-- Unrepaired `(K, c)` SDP condition using `+\alpha I \succeq 0`. -/
noncomputable def TheoremKcRawCondition {N n m r ncn : ℕ} [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    (K_star : Matrix (Fin m) (Fin n) ℝ) (tauO_star c_star : ℝ)
    (chi : Matrix (Fin N) (Fin 2) ℝ) (c_lo c_hi : ℝ)
    (dK : Matrix (Fin m) (Fin n) ℝ) (dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (dc alpha beta S_bound : ℝ) : Prop :=
  0 < beta ∧ 0 < alpha ∧ ‖ndMat N n (c_star + dc)‖ ≤ S_bound ∧
  (theoremKcLmiMat (N := N) plant T K_star tauO_star c_star chi dK dL dc alpha).PosSemidef ∧
  c_lo ≤ c_star + dc ∧ c_star + dc ≤ c_hi ∧ ‖dL‖ ≤ beta ∧
  theoremKcNormBound (N := N) plant T K_star tauO_star c_star chi dK dc alpha beta S_bound

/-- Sign-corrected `(K, c)` SDP condition with `\preceq 0` while still omitting any approximation
error bound on `N_d(c) - \hat{N}_d(c)`. -/
noncomputable def TheoremKcSignCorrectedCondition {N n m r ncn : ℕ} [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    (K_star : Matrix (Fin m) (Fin n) ℝ) (tauO_star c_star : ℝ)
    (chi : Matrix (Fin N) (Fin 2) ℝ) (c_lo c_hi : ℝ)
    (dK : Matrix (Fin m) (Fin n) ℝ) (dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (dc alpha beta S_bound : ℝ) : Prop :=
  0 < beta ∧ 0 < alpha ∧ ‖ndMat N n (c_star + dc)‖ ≤ S_bound ∧
  (-(theoremKcLmiMat (N := N) plant T K_star tauO_star c_star chi dK dL dc alpha)).PosSemidef ∧
  c_lo ≤ c_star + dc ∧ c_star + dc ≤ c_hi ∧ ‖dL‖ ≤ beta ∧
  theoremKcNormBound (N := N) plant T K_star tauO_star c_star chi dK dc alpha beta S_bound

/-- Counterexample showing that `TheoremKcRawCondition` with exact affine approximant admits
destabilizing perturbations `dK = -2 I_2` on `unitNegOnePlant`. -/
theorem erratum_theoremkc_disproof :
    let chi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (1 : ℝ) else 0) else if j = 0 then -1 else 1
    ∃ (dK : Matrix (Fin 2) (Fin 2) ℝ) (dL : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ)
      (dc alpha beta S_bound : ℝ),
      InStabilitySet (N := 2) unitNegOnePlant twoNodeIdTopology (0, 1, 0) ∧
      TheoremKcRawCondition (N := 2) unitNegOnePlant twoNodeIdTopology 0 1 0
        chi 0 1 dK dL dc alpha beta S_bound ∧
      ¬ InStabilitySet (N := 2) unitNegOnePlant twoNodeIdTopology (0 + dK, 1, 0 + dc) := by
  let chi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else 0) else if j = 0 then -1 else 1
  let dK : Matrix (Fin 2) (Fin 2) ℝ := -(2 : ℝ) • 1
  let L_star := lyapunovL (N := 2) unitNegOnePlant twoNodeIdTopology 0 1 0
  let dNd := affineNdApprox 2 2 chi (0 + 0) - ndMat 2 2 0
  let dKd := gainInter twoNodeIdTopology dK
  let dKo := gainIntra twoNodeIdTopology dK
  let A1 := -(scriptB 2 unitNegOnePlant.B *
    (gainInter twoNodeIdTopology 0 * dNdᵀ + dKd * (ndMat 2 2 0)ᵀ + dKo * (noMat 2 2)ᵀ))
  let S := A1 * L_star + L_star * A1ᵀ
  let S_bound := ‖ndMat 2 2 (0 + 0)‖
  let rhs : ℝ := 2 * 1 * ‖scriptB 2 unitNegOnePlant.B *
      (dKd * (ndMat 2 2 0)ᵀ + dKo * (noMat 2 2)ᵀ)‖ +
    2 * (1 * S_bound * ‖scriptB 2 unitNegOnePlant.B * dKd‖ +
      1 * ‖scriptB 2 unitNegOnePlant.B * gainInter twoNodeIdTopology 0 * dNdᵀ‖ +
      S_bound * ‖scriptB 2 unitNegOnePlant.B * dKd‖ * ‖L_star‖)
  let alpha : ℝ := max (rhs + 1) (‖S‖ + 1)
  refine ⟨dK, 0, 0, alpha, 1, S_bound, inStabilitySet_unitNegOne_zero, ?_, ?_⟩
  · have hLspec := lyapunovL_spec (N := 2) unitNegOnePlant twoNodeIdTopology (K := 0)
      (tauO := 1) (c := 0) closedLoopMat_unitNegOne_zero_hurw
    have hBw_eq : scriptBw 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        scriptB 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    have hphi0 : closedLoopMat (N := 2) unitNegOnePlant twoNodeIdTopology 0 1 0 * (L_star + 0) +
        (L_star + 0) * (closedLoopMat (N := 2) unitNegOnePlant twoNodeIdTopology 0 1 0)ᵀ =
        -(scriptB 2 unitNegOnePlant.B * (scriptB 2 unitNegOnePlant.B)ᵀ) := by
      simpa [L_star, hBw_eq] using hLspec.1
    have hSsymm : S.IsSymm := by
      change (A1 * L_star + L_star * A1ᵀ).IsSymm
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hLspec.2.1.eq, add_comm]
    have halpha_S : ‖S‖ ≤ alpha := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    dsimp only [TheoremKcRawCondition, theoremKcLmiMat, theoremKcNormBound]
    refine ⟨one_pos, lt_of_lt_of_le (by linarith [show 0 ≤ rhs by positivity]) (le_max_left _ _),
      le_rfl, ?_, by norm_num, by norm_num, by simp,
      (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)⟩
    exact psd_cancel_add_smul hphi0 rfl hSsymm halpha_S
  · rw [inStabilitySet_iff]
    rintro ⟨_, hHurw, _⟩
    rw [zero_add, add_zero] at hHurw
    exact not_isHurwitz_unitNegOne_destab hHurw

/-- Counterexample showing that even `TheoremKcSignCorrectedCondition` admits destabilizing updates
on `unstableTwoPlant` when the affine approximation error `N_d(c) - \hat{N}_d(c)` is nonzero. -/
theorem erratum_theoremkc_sign_corrected_disproof :
    let K_star : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
    let chi : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0
    ∃ (dK : Matrix (Fin 2) (Fin 2) ℝ) (dL : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ)
      (dc alpha beta S_bound : ℝ),
      InStabilitySet (N := 2) unstableTwoPlant twoNodeIdTopology (K_star, 1, 0) ∧
      TheoremKcSignCorrectedCondition (N := 2) unstableTwoPlant twoNodeIdTopology K_star 1 0
        chi 0 1 dK dL dc alpha beta S_bound ∧
      ¬ InStabilitySet (N := 2) unstableTwoPlant twoNodeIdTopology
          (K_star + dK, 1, 0 + dc) := by
  let K_star : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
  let chi : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0
  have hAcl_star_eq : closedLoopMat (N := 2) unstableTwoPlant twoNodeIdTopology K_star 1 0 =
      Matrix.of fun p q : DiscIdx 2 2 ↦
        if p.1 = 0 ∧ q.1 = 0 then (if p.2 = q.2 then (-1 : ℝ) else 0)
        else if p.1 = 0 ∧ q.1 = 1 then (if p.2 = q.2 then (1 : ℝ) else 0)
        else if p.1 = 1 ∧ q.1 = 1 then (if p.2 = q.2 then (-2 : ℝ) else 0)
        else 0 := by
    have htc : ∀ i j a b : Fin 2,
        (scriptB 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) * tildeC (N := 2) twoNodeIdTopology K_star 0)
          (i, a) (j, b) = if i = 1 ∧ j = 1 then (if a = b then (4 : ℝ) else 0) else 0 := by
      intro i j a b
      rw [scriptB_def, Matrix.mul_one, tildeC_def, gainInter_twoNode_smul_one,
        gainIntra_twoNode_smul_one, Matrix.zero_mul, add_zero, ndMat_def,
        liftM_two_mul_vecKronId_transpose]
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [ndVec_two_zero_0, ndVec_two_zero_1]
    rw [closedLoopMat_eq_lemma1 (by decide) unstableTwoPlant twoNodeIdTopology K_star
      one_ne_zero 0]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      lambdaMat_apply, lambdaScalarMat_two, barA_apply, unstableTwoPlant_A, unstableTwoPlant_B,
      htc, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> by_cases hab : a = b <;>
      simp [hab, Matrix.one_apply]
    norm_num
  have hAcl_star_hurw :
      (closedLoopMat (N := 2) unstableTwoPlant twoNodeIdTopology K_star 1 0).IsHurwitzStable := by
    rw [hAcl_star_eq]
    exact twoBlockDiag_isHurwitzStable (-1) (-2) (by norm_num) (by norm_num)
  have hIn_star : InStabilitySet (N := 2) unstableTwoPlant twoNodeIdTopology (K_star, 1, 0) := by
    rw [inStabilitySet_iff]
    exact ⟨one_pos, hAcl_star_hurw, le_rfl, zero_le_one⟩
  let dL : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ :=
    Matrix.diagonal fun p : DiscIdx 2 2 ↦ if p.1 = 0 then (2 : ℝ) else 1
  let S_bound : ℝ := ‖ndMat 2 2 1‖
  refine ⟨0, dL, 1, 3, 2, S_bound, hIn_star, ?_, ?_⟩
  · have hLspec := lyapunovL_spec (N := 2) unstableTwoPlant twoNodeIdTopology (K := K_star)
      (tauO := 1) (c := 0) hAcl_star_hurw
    have hBw_eq : scriptBw 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        scriptB 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    have hNhat_eq : affineNdApprox 2 2 chi 1 = ndMat 2 2 0 := by
      ext ⟨i, a⟩ b
      rw [affineNdApprox_def, vecKronId_apply, ndMat_two_zero]
      fin_cases i <;> simp [chi, Matrix.mulVec, dotProduct]
    have hdL_norm : ‖dL‖ ≤ 2 := by
      rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun p ↦ ?_
      fin_cases p <;> norm_num
    have hAcl_dL : closedLoopMat (N := 2) unstableTwoPlant twoNodeIdTopology K_star 1 0 * dL +
        dL * (closedLoopMat (N := 2) unstableTwoPlant twoNodeIdTopology K_star 1 0)ᵀ =
        Matrix.of fun p q : DiscIdx 2 2 ↦
          if p.1 = 0 ∧ q.1 = 0 then (if p.2 = q.2 then (-4 : ℝ) else 0)
          else if p.1 = 1 ∧ q.1 = 1 then (if p.2 = q.2 then (-4 : ℝ) else 0)
          else if p.2 = q.2 then 1 else 0 := by
      rw [hAcl_star_eq]
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [dL, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply,
        Matrix.transpose_apply, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num
    have hzero : affineNdApprox 2 2 chi (0 + 1) - ndMat 2 2 0 = 0 := by
      rw [zero_add, hNhat_eq, sub_self]
    have hdI : gainInter twoNodeIdTopology (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      simp [gainInter_def]
    have hdO : gainIntra twoNodeIdTopology (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      simp [gainIntra_def]
    dsimp only [TheoremKcSignCorrectedCondition, theoremKcLmiMat, theoremKcNormBound]
    refine ⟨by norm_num, by norm_num, by simp [S_bound], ?_, by norm_num, by norm_num,
      hdL_norm, ?_⟩
    · rw [hzero, hdI, hdO]
      simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, neg_zero]
      set Acl := closedLoopMat (N := 2) unstableTwoPlant twoNodeIdTopology K_star 1 0
      set L := lyapunovL (N := 2) unstableTwoPlant twoNodeIdTopology K_star 1 0
      set B := scriptB 2 unstableTwoPlant.B
      have hsum : Acl * L + L * Aclᵀ = -(B * Bᵀ) := by simpa [B, hBw_eq] using hLspec.1
      have hmat : -(Acl * (L + dL) + (L + dL) * Aclᵀ + B * Bᵀ +
          (3 : ℝ) • (1 : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ)) =
          Matrix.of fun p q : DiscIdx 2 2 ↦
            if p.1 = q.1 then (if p.2 = q.2 then (1 : ℝ) else 0)
            else (if p.2 = q.2 then (-1 : ℝ) else 0) := by
        have hr : Acl * (L + dL) + (L + dL) * Aclᵀ + B * Bᵀ =
            (Acl * L + L * Aclᵀ + B * Bᵀ) + (Acl * dL + dL * Aclᵀ) := by
          rw [Matrix.mul_add, Matrix.add_mul]
          abel
        rw [hr, hsum, neg_add_cancel, zero_add, hAcl_dL]
        ext ⟨i, a⟩ ⟨j, b⟩
        simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Matrix.of_apply]
        fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num
      rw [hmat]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
        ext ⟨i, a⟩ ⟨j, b⟩
        fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp
      · have hquad :
            x ⬝ᵥ ((Matrix.of fun p q : DiscIdx 2 2 ↦
              if p.1 = q.1 then (if p.2 = q.2 then (1 : ℝ) else 0)
              else (if p.2 = q.2 then (-1 : ℝ) else 0)) *ᵥ x) =
              (x (0, 0) - x (1, 0)) ^ 2 + (x (0, 1) - x (1, 1)) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type,
            Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          ring
        rw [star_trivial, hquad]
        positivity
    · rw [hzero, hdI, hdO]
      simp
  · rw [inStabilitySet_iff]
    rintro ⟨_, hHurw, _⟩
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hHurw
    let lam : ℂ := (1 + Complex.I * (Real.sqrt 7 : ℂ)) / 2
    let v : DiscIdx 2 2 → ℂ := fun p ↦
      if p.1 = 0 ∧ p.2 = 0 then 1 else if p.1 = 1 ∧ p.2 = 0 then lam + 1 else 0
    have hv : v ≠ 0 := by
      intro h
      have hv00 : v (0, 0) = 0 := congrFun h (0, 0)
      simp [v] at hv00
    have hlam2 : lam ^ 2 = lam - 2 := by
      have hsq7 : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      calc lam ^ 2 = (1 + 2 * Complex.I * (Real.sqrt 7 : ℂ) +
            Complex.I ^ 2 * (Real.sqrt 7 : ℂ) ^ 2) / 4 := by simp only [lam]; ring
        _ = lam - 2 := by rw [Complex.I_sq, hsq7]; simp only [lam]; ring
    have heig : ((closedLoopMat (N := 2) unstableTwoPlant twoNodeIdTopology
        (K_star + 0) 1 (0 + 1)).map (algebraMap ℝ ℂ)) *ᵥ v = lam • v := by
      have hAcl :
          closedLoopMat (N := 2) unstableTwoPlant twoNodeIdTopology (K_star + 0) 1 (0 + 1) =
          Matrix.of fun p q : DiscIdx 2 2 ↦
            if p.1 = 0 ∧ q.1 = 0 then -(if p.2 = q.2 then (1 : ℝ) else 0)
            else if p.1 = 0 ∧ q.1 = 1 then (if p.2 = q.2 then (1 : ℝ) else 0)
            else if p.1 = 1 ∧ q.1 = 0 then -(if p.2 = q.2 then (4 : ℝ) else 0)
            else if p.1 = 1 ∧ q.1 = 1 then (if p.2 = q.2 then (2 : ℝ) else 0)
            else 0 := by
        have htc : ∀ i j a b : Fin 2,
            (scriptB 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) *
              tildeC (N := 2) twoNodeIdTopology K_star 1) (i, a) (j, b) =
              if i = 1 ∧ j = 0 then (if a = b then (4 : ℝ) else 0) else 0 := by
          intro i j a b
          rw [scriptB_def, Matrix.mul_one, tildeC_def, gainInter_twoNode_smul_one,
            gainIntra_twoNode_smul_one, Matrix.zero_mul, add_zero, ndMat_def,
            liftM_two_mul_vecKronId_transpose]
          fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
            simp [ndVec_two_one_0, ndVec_two_one_1]
        rw [add_zero, zero_add, closedLoopMat_eq_lemma1 (by decide) unstableTwoPlant
          twoNodeIdTopology K_star one_ne_zero 1]
        ext ⟨i, a⟩ ⟨j, b⟩
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          lambdaMat_apply, lambdaScalarMat_two, barA_apply, unstableTwoPlant_A, unstableTwoPlant_B,
          htc, Matrix.of_apply]
        fin_cases i <;> fin_cases j <;> by_cases hab : a = b <;>
          simp [hab, Matrix.one_apply]
      rw [hAcl]
      ext ⟨i, a⟩
      fin_cases i <;> fin_cases a <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, v]
      · linear_combination -hlam2
    have hneg := hHurw lam v hv heig
    have hre : lam.re = 1 / 2 := by
      simp [lam, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linarith

end ErratumTheoremKc

/-! ### 3. Erratum 3: Proposition 1 (``, `(32)`/`(34)`) -/

section ErratumProp1

/-- Quadratic `N_1(c) - D_1(c)` with linear `p_2 = -\tau_o^*` in `c`. -/
def prop1RawPart1Poly (tauO_star tauDpr tauCpr mCp mCc sbw_star : ℝ)
    (ncp_star ncc_star : ℕ) (c : ℝ) : ℝ :=
  let p1 := sbw_star * tauO_star ^ 2
  let p2 := -tauO_star
  let q1 := tauO_star * (-sbw_star * (tauO_star + (tauDpr - tauCpr)) -
    2 * mCp * (ncp_star : ℝ) + mCc * (ncc_star : ℝ))
  let q2 := tauO_star * (tauO_star + (tauDpr - tauCpr))
  let r1 := (sbw_star * tauDpr + 2 * mCp * (ncp_star : ℝ)) * (tauO_star - tauCpr) -
    mCc * (ncc_star : ℝ) * tauDpr
  let r2 := -tauDpr * (tauO_star - tauCpr)
  (p1 - p2) * c ^ 2 + (q1 - q2) * c + (r1 - r2)

/-- Quadratic `N_1(c) - D_1(c)` with repaired `p_2 = -(\tau_o^*)^2`. -/
def prop1FixedP2Part1Poly (tauO_star tauDpr tauCpr mCp mCc sbw_star : ℝ)
    (ncp_star ncc_star : ℕ) (c : ℝ) : ℝ :=
  let p1 := sbw_star * tauO_star ^ 2
  let p2 := -tauO_star ^ 2
  let q1 := tauO_star * (-sbw_star * (tauO_star + (tauDpr - tauCpr)) -
    2 * mCp * (ncp_star : ℝ) + mCc * (ncc_star : ℝ))
  let q2 := tauO_star * (tauO_star + (tauDpr - tauCpr))
  let r1 := (sbw_star * tauDpr + 2 * mCp * (ncp_star : ℝ)) * (tauO_star - tauCpr) -
    mCc * (ncc_star : ℝ) * tauDpr
  let r2 := -tauDpr * (tauO_star - tauCpr)
  (p1 - p2) * c ^ 2 + (q1 - q2) * c + (r1 - r2)

/-- Quadratic `N_2(\tau_o) - D_2(\tau_o)` subtracting the positive denominator in `\tau_o`. -/
def prop1RawPart2Poly (tauDpr tauCpr mCp mCc sbw_star c_star : ℝ)
    (ncp_star ncc_star : ℕ) (tauO : ℝ) : ℝ :=
  let c_bar := 1 - c_star
  let p4 := c_star * c_bar
  let p3 := -sbw_star * p4
  let q3 := 2 * mCp * (ncp_star : ℝ) * c_bar + mCc * (ncc_star : ℝ) * c_star +
    sbw_star * (c_star * tauCpr + c_bar * tauDpr)
  let q4 := -c_star * tauCpr - c_bar * tauDpr
  let r3 := -(sbw_star * tauDpr * tauCpr + 2 * mCp * (ncp_star : ℝ) * tauCpr +
    mCc * (ncc_star : ℝ) * tauDpr)
  let r4 := tauDpr * tauCpr
  (p3 - p4) * tauO ^ 2 + (q3 - q4) * tauO + (r3 - r4)

/-- Stable `2 × 2` plant `(A = -10 I_2, B = I_2, B_w = I_2)`. -/
def negTenPlant : CpsPlant 2 2 2 :=
  { A := -(10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), B := 1, Bw := 1
    stabilizable := by
      rw [Matrix.isContinuousStabilizable_iff]
      refine ⟨0, ?_⟩
      rw [Matrix.mul_zero, add_zero, Matrix.isHurwitzStable_iff_forall_eigenvector]
      intro z v hv hmul
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hr : -(10 : ℂ) * v i = z * v i := by
        have h := congrFun hmul i
        fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
      have hz : z = -10 := mul_right_cancel₀ hi (by linear_combination -hr)
      rw [hz]
      simp only [Complex.neg_re, Complex.re_ofNat]
      norm_num }

/-- Counterexample on `negTenPlant` and `twoNodeIdTopology` showing that `N_1 - D_1 \le 0` (with
either `p_2 = -\tau_o^*` or `p_2 = -\tau_o^{*2}`) and `N_2 - D_2 \le 0` both admit choices of `c`
and `\tau_o` violating the bandwidth budget `S_{BW} \le S_b`. -/
theorem erratum_propositionkcktau_disproof :
    let K_star : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1 / 100
    let bp : BandwidthParams :=
      { kappa := 1, tauCpr := 1, tauDpr := 1, mCc := 1, mCp := 1
        kappa_pos := one_pos, tauCpr_pos := one_pos, tauDpr_pos := one_pos
        mCc_pos := one_pos, mCp_pos := one_pos }
    let tauO_star : ℝ := 10
    let c_star : ℝ := 1 / 2
    let Sb : ℝ := 5 / 2
    let ncp_star := interLinkCount K_star
    let ncc_star := intraChannelCount twoNodeIdTopology K_star
    let sbw_star := bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp)
      (bp.kappa * bp.mCc) ncp_star ncc_star (c_star * tauO_star) tauO_star
    InStabilitySet (N := 2) negTenPlant twoNodeIdTopology (K_star, tauO_star, c_star) ∧
    sbw_star ≤ Sb ∧
    (∃ c : ℝ, bp.tauDpr / tauO_star < c ∧ c < 1 - bp.tauCpr / tauO_star ∧
      prop1RawPart1Poly tauO_star bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        sbw_star ncp_star ncc_star c ≤ 0 ∧
      prop1FixedP2Part1Poly tauO_star bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        sbw_star ncp_star ncc_star c ≤ 0 ∧
      Sb < bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        ncp_star ncc_star (c * tauO_star) tauO_star) ∧
    (∃ tauO tauDtr tauCtr : ℝ,
      0 < tauDtr ∧ 0 < tauCtr ∧
      tauO = tauDtr + tauCtr + bp.tauDpr + bp.tauCpr ∧
      c_star * tauCtr - (1 - c_star) * tauDtr =
        (1 - c_star) * bp.tauDpr - c_star * bp.tauCpr ∧
      prop1RawPart2Poly bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        sbw_star c_star ncp_star ncc_star tauO ≤ 0 ∧
      Sb < bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        ncp_star ncc_star (c_star * tauO) tauO) := by
  let K_star : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1 / 100
  let bp : BandwidthParams :=
    { kappa := 1, tauCpr := 1, tauDpr := 1, mCc := 1, mCp := 1
      kappa_pos := one_pos, tauCpr_pos := one_pos, tauDpr_pos := one_pos
      mCc_pos := one_pos, mCp_pos := one_pos }
  have hKd0 : gainInter twoNodeIdTopology K_star = 0 := by
    rw [gainInter_def, twoNodeIdTopology_interLayerMask]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K_star, Matrix.hadamard_apply]
  have hKo_eq : gainIntra twoNodeIdTopology K_star = K_star := by
    rw [gainIntra_def, twoNodeIdTopology_intraLayerMask]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K_star, Matrix.hadamard_apply]
  have hAcl_eq : closedLoopMat (N := 2) negTenPlant twoNodeIdTopology K_star 10 (1 / 2) =
      Matrix.of fun p q : DiscIdx 2 2 ↦
        if p.1 = 0 ∧ q.1 = 0 then -(if p.2 = q.2 then (1 / 10 : ℝ) else 0)
        else if p.1 = 0 ∧ q.1 = 1 then (if p.2 = q.2 then (1 / 10 : ℝ) else 0)
        else if p.1 = 1 ∧ q.1 = 0 then (if p.2 ≠ q.2 then -(1 / 100 : ℝ) else 0)
        else if p.1 = 1 ∧ q.1 = 1 then -(if p.2 = q.2 then (10 : ℝ) else 0)
        else 0 := by
    have htc : ∀ i j a b : Fin 2,
        (scriptB 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          tildeC (N := 2) twoNodeIdTopology K_star (1 / 2)) (i, a) (j, b) =
          if i = 1 ∧ j = 0 then (if a ≠ b then (1 / 100 : ℝ) else 0) else 0 := by
      intro i j a b
      rw [scriptB_def, Matrix.mul_one, tildeC_def, hKd0, hKo_eq, Matrix.zero_mul, zero_add,
        noMat_def, liftM_two_mul_vecKronId_transpose]
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [K_star]
    rw [closedLoopMat_eq_lemma1 (by decide) negTenPlant twoNodeIdTopology K_star (by norm_num)
      (1 / 2)]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      lambdaMat_apply, lambdaScalarMat_two, barA_apply, negTenPlant, htc, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  have hHurw :
      (closedLoopMat (N := 2) negTenPlant twoNodeIdTopology K_star 10
        (1 / 2)).IsHurwitzStable := by
    rw [hAcl_eq, Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro z v hv hmul
    by_contra hz_not
    rw [not_lt] at hz_not
    have hre1 : (1 / 10 : ℝ) ≤ ‖z + (1 / 10 : ℂ)‖ :=
      le_trans (by linarith) <| (le_abs_self (z.re + 1 / 10)).trans <| by
        simpa using Complex.abs_re_le_norm (z + (1 / 10 : ℂ))
    have hre2 : (10 : ℝ) ≤ ‖z + (10 : ℂ)‖ :=
      le_trans (by linarith) <| (le_abs_self (z.re + 10)).trans <| by
        simpa using Complex.abs_re_le_norm (z + (10 : ℂ))
    have h0_bound : ∀ a : Fin 2, ‖v (0, a)‖ ≤ ‖v (1, a)‖ := fun a ↦ by
      have hr : -(1 / 10 : ℂ) * v (0, a) + (1 / 10 : ℂ) * v (1, a) = z * v (0, a) := by
        have hrow := congrFun hmul (0, a)
        fin_cases a <;>
          simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] using hrow
      have hn := congrArg norm (show (z + (1 / 10 : ℂ)) * v (0, a) = (1 / 10 : ℂ) * v (1, a) by
        linear_combination -hr)
      rw [norm_mul, norm_mul, show ‖(1 / 10 : ℂ)‖ = (1 / 10 : ℝ) by norm_num] at hn
      linarith [mul_le_mul_of_nonneg_right hre1 (norm_nonneg (v (0, a)))]
    have h1_bound : ∀ a : Fin 2, 1000 * ‖v (1, a)‖ ≤ ‖v (0, 1 - a)‖ := fun a ↦ by
      have hr : -(1 / 100 : ℂ) * v (0, 1 - a) + -(10 : ℂ) * v (1, a) = z * v (1, a) := by
        have hrow := congrFun hmul (1, a)
        fin_cases a <;>
          simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] using hrow
      have hn := congrArg norm
        (show (z + (10 : ℂ)) * v (1, a) = -(1 / 100 : ℂ) * v (0, 1 - a) by linear_combination -hr)
      rw [norm_mul, norm_mul, show ‖-(1 / 100 : ℂ)‖ = (1 / 100 : ℝ) by norm_num] at hn
      linarith [mul_le_mul_of_nonneg_right hre2 (norm_nonneg (v (1, a)))]
    have h1a : 1000 * ‖v (1, 0)‖ ≤ ‖v (0, 1)‖ := by simpa using h1_bound 0
    have h1b : 1000 * ‖v (1, 1)‖ ≤ ‖v (0, 0)‖ := by simpa using h1_bound 1
    have b0 := h0_bound 0
    have b1 := h0_bound 1
    have h10 : ‖v (1, 0)‖ = 0 := by have := norm_nonneg (v (1, 0)); linarith
    have h11 : ‖v (1, 1)‖ = 0 := by have := norm_nonneg (v (1, 1)); linarith
    have h00 : ‖v (0, 0)‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    have h01 : ‖v (0, 1)‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    apply hv
    ext ⟨i, a⟩
    rw [norm_eq_zero] at h00 h01 h10 h11
    fin_cases i <;> fin_cases a <;> [exact h00; exact h01; exact h10; exact h11]
  have hncp : interLinkCount K_star = 4 := by
    classical
    have hrow : nonzeroRowCount K_star = 2 := by
      rw [nonzeroRowCount_def, @Finset.filter_true_of_mem _ _ (Classical.decPred _) _
        (fun i _ ↦ ?_), Finset.card_fin]
      fin_cases i <;> [exact ⟨1, by simp [K_star]⟩; exact ⟨0, by simp [K_star]⟩]
    have hcol : nonzeroColCount K_star = 2 := by
      rw [nonzeroColCount_def, @Finset.filter_true_of_mem _ _ (Classical.decPred _) _
        (fun j _ ↦ ?_), Finset.card_fin]
      fin_cases j <;> [exact ⟨1, by simp [K_star]⟩; exact ⟨0, by simp [K_star]⟩]
    rw [interLinkCount_def, hrow, hcol]
  have hncc : intraChannelCount twoNodeIdTopology K_star = 2 := by
    have hblk : ∀ p q : Fin 2, blockNonzero twoNodeIdTopology K_star p q ↔ p ≠ q := by
      intro p q
      simp only [blockNonzero_def, twoNodeIdTopology_inputMem, twoNodeIdTopology_stateMem]
      fin_cases p <;> fin_cases q
      · simp [K_star]
      · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, 1, rfl, rfl, by simp [K_star]⟩⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨1, 0, rfl, rfl, by simp [K_star]⟩⟩
      · simp [K_star]
    have hout : ∀ q : Fin 2, outgoingIntraLinks twoNodeIdTopology K_star q = 1 := fun q ↦ by
      rw [outgoingIntraLinks_def]
      have heq : (@Finset.filter (Fin 2) (fun p : Fin 2 ↦ p ≠ q ∧ blockNonzero twoNodeIdTopology
          K_star p q) (Classical.decPred _) Finset.univ) = {1 - q} := by
        ext p
        rw [@Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.mem_singleton, hblk]
        fin_cases p <;> fin_cases q <;> decide
      rw [heq, Finset.card_singleton]
    rw [intraChannelCount_def, Fin.sum_univ_two, hout 0, hout 1, twoNodeIdTopology_nVec]
    decide
  have hsbw_star : bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp)
      (bp.kappa * bp.mCc) (interLinkCount K_star) (intraChannelCount twoNodeIdTopology K_star)
      ((1 / 2 : ℝ) * 10) 10 = 5 / 2 := by
    rw [bandwidthCostDelays_def, hncp, hncc]
    norm_num [bp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inStabilitySet_iff]
    exact ⟨by norm_num, hHurw, by norm_num, by norm_num⟩
  · rw [hsbw_star]
  · refine ⟨4 / 5, by norm_num [bp], by norm_num [bp], ?_, ?_, ?_⟩
    · rw [hsbw_star, hncp, hncc, prop1RawPart1Poly]
      norm_num [bp]
    · rw [hsbw_star, hncp, hncc, prop1FixedP2Part1Poly]
      norm_num [bp]
    · rw [bandwidthCostDelays_def, hncp, hncc]
      norm_num [bp]
  · refine ⟨8, 3, 3, by norm_num, by norm_num, by norm_num [bp], by norm_num [bp], ?_, ?_⟩
    · rw [hsbw_star, hncp, hncc, prop1RawPart2Poly]
      norm_num [bp]
    · rw [bandwidthCostDelays_def, hncp, hncc]
      norm_num [bp]

end ErratumProp1

end Papers.arxiv_2102_02403
