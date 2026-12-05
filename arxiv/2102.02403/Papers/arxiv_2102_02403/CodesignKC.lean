module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty,
   "Optimal Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical
   Systems", arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_02403.CodesignKOmega

import Mathlib.Tactic

/-!
# Co-Design of `(K, c)` — Repaired Theorem 3

This module formalizes the affine delay-vector approximation `\hat{N}_d(c)` (eq. `(29)`) and the
repaired `(K, c)` SDP relaxation from Section III-C (``, eqs. `(30a)`–`(30c)`)
and Appendix E of Nandini Negi and Aranya Chakrabortty, *Optimal Co-Designs of Communication and
Control in Bandwidth-Constrained Cyber-Physical Systems* (`arXiv:2102.02403v1`).

## Main declarations

- `Papers.arxiv_2102_02403.affineNdApprox`, `Papers.arxiv_2102_02403.affineNdApprox_two_exact`:
  piecewise affine approximation `\hat{N}_d(c) = (\chi^{(i)} [c, 1]^T) \otimes I_n` (`(29)`) and
  exact agreement with `ndMat 2 n c` when `N = 2`.
- `Papers.arxiv_2102_02403.codesignKCA1`, `Papers.arxiv_2102_02403.codesignKCA2`,
  `Papers.arxiv_2102_02403.codesignKCAErr`, `Papers.arxiv_2102_02403.codesignKCPhi0`–
  `codesignKCPhi4`, `Papers.arxiv_2102_02403.codesignKCPhiErr`: perturbation matrices for the
  `(K, c)` SDP relaxation.
- `Papers.arxiv_2102_02403.IsCodesignKCFeasible`,
  `Papers.arxiv_2102_02403.codesignKC_repaired_isHurwitz`,
  `Papers.arxiv_2102_02403.codesignKC_repaired_isHurwitz_exact`,
  `Papers.arxiv_2102_02403.codesignKC_repaired_isHurwitz_of_affineApprox`: repaired Theorem 3
  guaranteeing `(K^* + \Delta K, \tau_o^*, c) \in \mathbb{K}`.

## Source correspondence

- Affine approximation `(29)` (`MAIN.tex:415`) and Theorem 3 (``, eqs.
  `(30a)`–`(30c)`, Appendix E).

## Formalization Notes

Theorem 3 in the source text reverses the LMI sign (`+\alpha I \succeq 0`), omits symmetry and
positive definiteness of `L^* + \Delta L`, bounds `N_d(c)` instead of `\Delta\hat{N}_d` in
`(30c)`, and omits the affine approximation error bound on `E_d(c) = N_d(c) - \hat{N}_d(c)`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder

/-! ### 1. Affine Approximation of `N_d(c)` -/

section AffineNdApproximation

/-- Piecewise affine subinterval approximation `\hat{N}_d(c) = (\chi [c, 1]^T) \otimes I_n`. -/
def affineNdApprox (N n : ℕ) (chi : Matrix (Fin N) (Fin 2) ℝ) (c : ℝ) :
    Matrix (DiscIdx N n) (Fin n) ℝ :=
  vecKronId N n (chi *ᵥ ![c, 1])

theorem affineNdApprox_def (N n : ℕ) (chi : Matrix (Fin N) (Fin 2) ℝ) (c : ℝ) :
    affineNdApprox N n chi c = vecKronId N n (chi *ᵥ ![c, 1]) := rfl

theorem affineNdApprox_apply (N n : ℕ) (chi : Matrix (Fin N) (Fin 2) ℝ) (c : ℝ)
    (i : Fin N) (a b : Fin n) :
    affineNdApprox N n chi c (i, a) b =
      if a = b then chi i 0 * c + chi i 1 else 0 := by
  simp [affineNdApprox, vecKronId_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For `N = 2`, the Chebyshev delay matrix `N_d(c)` is exactly affine and coincides with
`affineNdApprox 2 n` at `[[1, 0], [-1, 1]]`. -/
theorem affineNdApprox_two_exact (n : ℕ) (c : ℝ) :
    affineNdApprox 2 n
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then (1 : ℝ) else 0)
          else if j = 0 then -1 else 1)
        c =
      ndMat 2 n c := by
  rw [affineNdApprox_def, ndMat_eq_vecKronId_ndVec (by decide) n c]
  congr 1
  ext j
  rw [ndVec_def]
  have hu0 : unitChebNode 2 0 = -1 := unitChebNode_zero (by decide)
  have hu1 : unitChebNode 2 1 = 0 := unitChebNode_last (by decide)
  have hpoly_lin : ∀ k : Fin 2, ∀ x : ℝ,
      (unitLagrangePoly 2 k).eval x =
        (unitLagrangePoly 2 k).coeff 0 + (unitLagrangePoly 2 k).coeff 1 * x := by
    intro k x
    have hdeg : (unitLagrangePoly 2 k).natDegree < 2 :=
      lt_of_le_of_lt (unitLagrangePoly_natDegree_le 2 k) (by decide)
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  fin_cases j
  · have h0 : (unitLagrangePoly 2 0).eval (unitChebNode 2 1) = 0 :=
      unitLagrangePoly_eval_ne (by decide : (1 : Fin 2) ≠ 0)
    have hm1 : (unitLagrangePoly 2 0).eval (unitChebNode 2 0) = 1 :=
      unitLagrangePoly_eval_self (by decide) 0
    rw [hu1, hpoly_lin 0 0] at h0
    rw [hu0, hpoly_lin 0 (-1)] at hm1
    have hc0 : (unitLagrangePoly 2 0).coeff 0 = 0 := by linarith
    have hc1 : (unitLagrangePoly 2 0).coeff 1 = -1 := by linarith
    have heval : (unitLagrangePoly 2 0).eval (-c) = c := by
      rw [hpoly_lin 0 (-c), hc0, hc1]
      ring
    dsimp
    rw [heval]
    simp [Matrix.mulVec, dotProduct]
  · have h0 : (unitLagrangePoly 2 1).eval (unitChebNode 2 1) = 1 :=
      unitLagrangePoly_eval_self (by decide) 1
    have hm1 : (unitLagrangePoly 2 1).eval (unitChebNode 2 0) = 0 :=
      unitLagrangePoly_eval_ne (by decide : (0 : Fin 2) ≠ 1)
    rw [hu1, hpoly_lin 1 0] at h0
    rw [hu0, hpoly_lin 1 (-1)] at hm1
    have hc0 : (unitLagrangePoly 2 1).coeff 0 = 1 := by linarith
    have hc1 : (unitLagrangePoly 2 1).coeff 1 = 1 := by linarith
    have heval : (unitLagrangePoly 2 1).eval (-c) = 1 - c := by
      rw [hpoly_lin 1 (-c), hc0, hc1]
      ring
    dsimp
    rw [heval]
    simp [Matrix.mulVec, dotProduct]
    ring

end AffineNdApproximation

/-! ### 2. Co-Design of `(K, c)` — Repaired SDP Relaxation -/

section CodesignKC

open scoped Matrix.Norms.L2Operator

/-- First-order closed-loop perturbation
`A_1 = -\mathcal{B} (K_d^* \Delta\hat{N}_d^T + \Delta K_d N_d(c^*)^T + \Delta K_o N_o^T)`. -/
noncomputable def codesignKCA1 {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (KStar dK : Matrix (Fin m) (Fin n) ℝ) (cStar : ℝ)
    (dNdApprox : Matrix (DiscIdx N n) (Fin n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  -scriptB N plant.B * (gainInter T KStar * dNdApproxᵀ +
    gainInter T dK * (ndMat N n cStar)ᵀ + gainIntra T dK * (noMat N n)ᵀ)

/-- Second-order closed-loop perturbation `A_2 = -\mathcal{B} \Delta K_d \Delta\hat{N}_d^T`. -/
noncomputable def codesignKCA2 {N n m r ncn : ℕ} (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (dK : Matrix (Fin m) (Fin n) ℝ)
    (dNdApprox : Matrix (DiscIdx N n) (Fin n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  -scriptB N plant.B * gainInter T dK * dNdApproxᵀ

/-- Affine approximation error matrix `A_{\mathrm{err}} = -\mathcal{B} (K_d^* + \Delta K_d)
E_d^T` where `E_d = N_d(c) - \hat{N}_d(c)`. -/
noncomputable def codesignKCAErr {N n m r ncn : ℕ} (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (KStar dK : Matrix (Fin m) (Fin n) ℝ)
    (ndErr : Matrix (DiscIdx N n) (Fin n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  -scriptB N plant.B * gainInter T (KStar + dK) * ndErrᵀ

/-- Zeroth-order Lyapunov matrix `\phi_0 = A_{cl}^* L + L (A_{cl}^*)^T`. -/
def codesignKCPhi0 {N n : ℕ} (AclStar L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  AclStar * L + L * AclStarᵀ

/-- First-order cross term `\phi_1 = A_1 L^* + L^* A_1^T`. -/
def codesignKCPhi1 {N n : ℕ} (A1 LStar : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  A1 * LStar + LStar * A1ᵀ

/-- Perturbation term `\phi_2 = A_1 \Delta L + \Delta L A_1^T`. -/
def codesignKCPhi2 {N n : ℕ} (A1 dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  A1 * dL + dL * A1ᵀ

/-- Perturbation term `\phi_3 = A_2 L^* + L^* A_2^T`. -/
def codesignKCPhi3 {N n : ℕ} (A2 LStar : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  A2 * LStar + LStar * A2ᵀ

/-- Perturbation term `\phi_4 = A_2 \Delta L + \Delta L A_2^T`. -/
def codesignKCPhi4 {N n : ℕ} (A2 dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  A2 * dL + dL * A2ᵀ

/-- Error Lyapunov term `\phi_{\mathrm{err}} = A_{\mathrm{err}} L + L A_{\mathrm{err}}^T`. -/
def codesignKCPhiErr {N n : ℕ} (Aerr L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  Aerr * L + L * Aerrᵀ

/-- Definitional equation for `codesignKCA1`. -/
theorem codesignKCA1_def {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (KStar dK : Matrix (Fin m) (Fin n) ℝ) (cStar : ℝ)
    (dNdApprox : Matrix (DiscIdx N n) (Fin n) ℝ) :
    codesignKCA1 (N := N) plant T KStar dK cStar dNdApprox =
      -scriptB N plant.B * (gainInter T KStar * dNdApproxᵀ +
        gainInter T dK * (ndMat N n cStar)ᵀ + gainIntra T dK * (noMat N n)ᵀ) := rfl

/-- Definitional equation for `codesignKCPhi0`. -/
theorem codesignKCPhi0_def {N n : ℕ} (AclStar L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    codesignKCPhi0 AclStar L = AclStar * L + L * AclStarᵀ := rfl

/-- Definitional equation for `codesignKCPhi1`. -/
theorem codesignKCPhi1_def {N n : ℕ} (A1 LStar : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    codesignKCPhi1 A1 LStar = A1 * LStar + LStar * A1ᵀ := rfl

/-- Decomposition of `closedLoopMat` at `(K^* + \Delta K, \tau_o^*, c)` relative to an
approximant `ndApprox c`. -/
theorem closedLoopMat_add_c_eq {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (KStar dK : Matrix (Fin m) (Fin n) ℝ)
    (tauOStar cStar c : ℝ) (ndApprox : ℝ → Matrix (DiscIdx N n) (Fin n) ℝ) :
    closedLoopMat (N := N) plant T (KStar + dK) tauOStar c =
      closedLoopMat (N := N) plant T KStar tauOStar cStar +
        codesignKCA1 (N := N) plant T KStar dK cStar (ndApprox c - ndMat N n cStar) +
        codesignKCA2 (N := N) plant T dK (ndApprox c - ndMat N n cStar) +
        codesignKCAErr (N := N) plant T KStar dK (ndMat N n c - ndApprox c) := by
  have hKd : gainInter T (KStar + dK) = gainInter T KStar + gainInter T dK := by
    simp [gainInter_def, Matrix.add_hadamard]
  have hKo : gainIntra T (KStar + dK) = gainIntra T KStar + gainIntra T dK := by
    simp [gainIntra_def, Matrix.add_hadamard]
  have hNd : ndMat N n c =
      ndMat N n cStar + ((ndApprox c - ndMat N n cStar) + (ndMat N n c - ndApprox c)) := by
    abel
  rw [closedLoopMat_def, closedLoopMat_def, tildeC_def, tildeC_def]
  simp only [codesignKCA1, codesignKCA2, codesignKCAErr, hKd, hKo]
  conv_lhs => rw [hNd]
  simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.neg_mul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
  ring

/-- Exact controllability Lyapunov residual decomposition for `(K, \tau_o^*, c)`. -/
theorem closedLoopMat_lyapunov_split_kC {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (KStar dK : Matrix (Fin m) (Fin n) ℝ)
    (tauOStar cStar c : ℝ) (ndApprox : ℝ → Matrix (DiscIdx N n) (Fin n) ℝ)
    (LStar dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    let AclStar := closedLoopMat (N := N) plant T KStar tauOStar cStar
    let Acl := closedLoopMat (N := N) plant T (KStar + dK) tauOStar c
    let dNdApprox := ndApprox c - ndMat N n cStar
    let ndErr := ndMat N n c - ndApprox c
    let A1 := codesignKCA1 (N := N) plant T KStar dK cStar dNdApprox
    let A2 := codesignKCA2 (N := N) plant T dK dNdApprox
    let Aerr := codesignKCAErr (N := N) plant T KStar dK ndErr
    Acl * (LStar + dL) + (LStar + dL) * Aclᵀ +
        scriptBw N plant.Bw * (scriptBw N plant.Bw)ᵀ =
      (codesignKCPhi0 AclStar (LStar + dL) + codesignKCPhi1 A1 LStar +
          scriptBw N plant.Bw * (scriptBw N plant.Bw)ᵀ) +
        (codesignKCPhi2 A1 dL + codesignKCPhi3 A2 LStar + codesignKCPhi4 A2 dL +
          codesignKCPhiErr Aerr (LStar + dL)) := by
  intro AclStar Acl dNdApprox ndErr A1 A2 Aerr
  have hAcl : Acl = AclStar + A1 + A2 + Aerr :=
    closedLoopMat_add_c_eq plant T KStar dK tauOStar cStar c ndApprox
  rw [hAcl]
  simp only [codesignKCPhi0, codesignKCPhi1, codesignKCPhi2, codesignKCPhi3, codesignKCPhi4,
    codesignKCPhiErr, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  abel

/-- Repaired SDP feasibility predicate for co-designing `(K, c)` at fixed `\tau_o^*` with
approximant `\hat{N}_d(c)` satisfying `\|N_d(c) - \hat{N}_d(c)\| \le \varepsilon_d`,
enforcing `-(\phi_0 + \phi_1 + \mathcal{B}_w \mathcal{B}_w^T + \alpha I) \succ 0`, symmetry and
positive definiteness of `L^* + \Delta L`, `S_d \ge \|\Delta\hat{N}_d\|`, and the approximation
error term `2 \varepsilon_d \|\mathcal{B} (K_d^* + \Delta K_d)\| (\|L^*\| + \beta)` in
`\alpha`. -/
def IsCodesignKCFeasible {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (KStar : Matrix (Fin m) (Fin n) ℝ) (tauOStar cStar : ℝ)
    (dK : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (ndApprox : ℝ → Matrix (DiscIdx N n) (Fin n) ℝ)
    (alpha beta Sd epsD : ℝ) : Prop :=
  let AclStar := closedLoopMat (N := N) plant T KStar tauOStar cStar
  let LStar := lyapunovL (N := N) plant T KStar tauOStar cStar
  let dNdApprox := ndApprox c - ndMat N n cStar
  let ndErr := ndMat N n c - ndApprox c
  let A1 := codesignKCA1 (N := N) plant T KStar dK cStar dNdApprox
  let phi0 := codesignKCPhi0 AclStar (LStar + dL)
  let phi1 := codesignKCPhi1 A1 LStar
  let BwMat := scriptBw N plant.Bw * (scriptBw N plant.Bw)ᵀ
  0 ≤ c ∧ c ≤ 1 ∧
  0 < beta ∧
  0 < alpha ∧
  dL.IsSymm ∧
  (LStar + dL).PosDef ∧
  ‖dL‖ ≤ beta ∧
  ‖dNdApprox‖ ≤ Sd ∧
  ‖ndErr‖ ≤ epsD ∧
  2 * beta * ‖scriptB N plant.B * (gainInter T dK * (ndMat N n cStar)ᵀ +
      gainIntra T dK * (noMat N n)ᵀ)‖ +
    2 * (beta * Sd * ‖scriptB N plant.B * gainInter T dK‖ +
      beta * ‖scriptB N plant.B * gainInter T KStar * dNdApproxᵀ‖ +
      Sd * ‖scriptB N plant.B * gainInter T dK‖ * ‖LStar‖ +
      epsD * ‖scriptB N plant.B * gainInter T (KStar + dK)‖ * (‖LStar‖ + beta)) ≤ alpha ∧
  (-(phi0 + phi1 + BwMat + alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ))).PosDef

/-- Any feasible solution of the repaired `(K, c)` co-design SDP yields a stabilizing tuple
`(K^* + \Delta K, \tau_o^*, c)` in `InStabilitySet`. -/
theorem codesignKC_repaired_isHurwitz {N n m r ncn : ℕ} [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    {KStar : Matrix (Fin m) (Fin n) ℝ} {tauOStar cStar : ℝ}
    (hstar : InStabilitySetOpen (N := N) plant T (KStar, tauOStar, cStar))
    {dK : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} {dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    {ndApprox : ℝ → Matrix (DiscIdx N n) (Fin n) ℝ} {alpha beta Sd epsD : ℝ}
    (hfeas : IsCodesignKCFeasible (N := N) plant T KStar tauOStar cStar dK c dL ndApprox
      alpha beta Sd epsD) :
    InStabilitySet (N := N) plant T (KStar + dK, tauOStar, c) := by
  rcases hfeas with
    ⟨hc0, hc1, _hbeta_pos, _halpha_pos, hdL_symm, hL_posDef, hbeta, hSd, hepsD, halpha, hsdp⟩
  refine ⟨⟨hstar.1, ?_⟩, hc0, hc1⟩
  set AclStar := closedLoopMat (N := N) plant T KStar tauOStar cStar
  set Acl := closedLoopMat (N := N) plant T (KStar + dK) tauOStar c
  set LStar := lyapunovL (N := N) plant T KStar tauOStar cStar
  set dNdApprox := ndApprox c - ndMat N n cStar
  set ndErr := ndMat N n c - ndApprox c
  set A1 := codesignKCA1 (N := N) plant T KStar dK cStar dNdApprox
  set A2 := codesignKCA2 (N := N) plant T dK dNdApprox
  set Aerr := codesignKCAErr (N := N) plant T KStar dK ndErr
  set phi0 := codesignKCPhi0 AclStar (LStar + dL)
  set phi1 := codesignKCPhi1 A1 LStar
  set phi2 := codesignKCPhi2 A1 dL
  set phi3 := codesignKCPhi3 A2 LStar
  set phi4 := codesignKCPhi4 A2 dL
  set phiErr := codesignKCPhiErr Aerr (LStar + dL)
  set BwMat := scriptBw N plant.Bw * (scriptBw N plant.Bw)ᵀ
  have hLStar_symm : LStar.IsSymm := (lyapunovL_spec plant T hstar.2).2.1
  have hL_symm : (LStar + dL).IsSymm := hLStar_symm.add hdL_symm
  have hphi2_symm : phi2.IsSymm := isSymm_mul_add_transpose_self A1 dL hdL_symm
  have hphi3_symm : phi3.IsSymm := isSymm_mul_add_transpose_self A2 LStar hLStar_symm
  have hphi4_symm : phi4.IsSymm := isSymm_mul_add_transpose_self A2 dL hdL_symm
  have hphiErr_symm : phiErr.IsSymm := isSymm_mul_add_transpose_self Aerr (LStar + dL) hL_symm
  have hnorm2 : ‖phi2‖ ≤
      2 * beta * ‖scriptB N plant.B * (gainInter T dK * (ndMat N n cStar)ᵀ +
        gainIntra T dK * (noMat N n)ᵀ)‖ +
      2 * beta * ‖scriptB N plant.B * gainInter T KStar * dNdApproxᵀ‖ := by
    have hp2 := l2_opNorm_mul_add_transpose_self_le A1 dL hdL_symm
    have hA1_eq : A1 = -(scriptB N plant.B * gainInter T KStar * dNdApproxᵀ) -
        scriptB N plant.B * (gainInter T dK * (ndMat N n cStar)ᵀ +
          gainIntra T dK * (noMat N n)ᵀ) := by
      simp only [A1, codesignKCA1, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    have hA1dL : ‖A1 * dL‖ ≤ ‖A1‖ * beta :=
      (norm_mul_le A1 dL).trans (mul_le_mul_of_nonneg_left hbeta (norm_nonneg A1))
    have hA1_bd : ‖A1‖ ≤
        ‖scriptB N plant.B * gainInter T KStar * dNdApproxᵀ‖ +
        ‖scriptB N plant.B * (gainInter T dK * (ndMat N n cStar)ᵀ +
          gainIntra T dK * (noMat N n)ᵀ)‖ := by
      rw [hA1_eq]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])
    have hbd' : 2 * ‖A1 * dL‖ ≤
        2 * (‖scriptB N plant.B * gainInter T KStar * dNdApproxᵀ‖ +
          ‖scriptB N plant.B * (gainInter T dK * (ndMat N n cStar)ᵀ +
            gainIntra T dK * (noMat N n)ᵀ)‖) * beta := by
      calc 2 * ‖A1 * dL‖ ≤ 2 * (‖A1‖ * beta) := by linarith
        _ ≤ 2 * ((‖scriptB N plant.B * gainInter T KStar * dNdApproxᵀ‖ +
              ‖scriptB N plant.B * (gainInter T dK * (ndMat N n cStar)ᵀ +
                gainIntra T dK * (noMat N n)ᵀ)‖) * beta) := by
              have hb0 : 0 ≤ beta := (norm_nonneg dL).trans hbeta
              nlinarith
        _ = _ := by ring
    have hcomm :
        2 * (‖scriptB N plant.B * gainInter T KStar * dNdApproxᵀ‖ +
          ‖scriptB N plant.B * (gainInter T dK * (ndMat N n cStar)ᵀ +
            gainIntra T dK * (noMat N n)ᵀ)‖) * beta =
        2 * beta * ‖scriptB N plant.B * (gainInter T dK * (ndMat N n cStar)ᵀ +
            gainIntra T dK * (noMat N n)ᵀ)‖ +
          2 * beta * ‖scriptB N plant.B * gainInter T KStar * dNdApproxᵀ‖ := by ring
    exact hp2.trans (hbd'.trans_eq hcomm)
  have hSd_nn : 0 ≤ Sd := (norm_nonneg _).trans hSd
  have hepsD_nn : 0 ≤ epsD := (norm_nonneg _).trans hepsD
  have hA2_bd : ‖A2‖ ≤ Sd * ‖scriptB N plant.B * gainInter T dK‖ := by
    have hA2 : A2 = -(scriptB N plant.B * gainInter T dK) * dNdApproxᵀ := by
      simp only [A2, codesignKCA2, Matrix.neg_mul]
    rw [hA2]
    calc ‖-(scriptB N plant.B * gainInter T dK) * dNdApproxᵀ‖
        ≤ ‖-(scriptB N plant.B * gainInter T dK)‖ * ‖dNdApproxᵀ‖ :=
            Matrix.l2_opNorm_mul _ _
      _ = ‖scriptB N plant.B * gainInter T dK‖ * ‖dNdApprox‖ := by
            rw [norm_neg, ← Matrix.conjTranspose_eq_transpose_of_trivial,
              Matrix.l2_opNorm_conjTranspose]
      _ ≤ ‖scriptB N plant.B * gainInter T dK‖ * Sd :=
            mul_le_mul_of_nonneg_left hSd (norm_nonneg _)
      _ = Sd * ‖scriptB N plant.B * gainInter T dK‖ := mul_comm _ _
  have hnorm3 : ‖phi3‖ ≤ 2 * Sd * ‖scriptB N plant.B * gainInter T dK‖ * ‖LStar‖ := by
    have hp3 := l2_opNorm_mul_add_transpose_self_le A2 LStar hLStar_symm
    calc ‖phi3‖ ≤ 2 * ‖A2 * LStar‖ := hp3
      _ ≤ 2 * (‖A2‖ * ‖LStar‖) := by gcongr; exact norm_mul_le _ _
      _ ≤ 2 * ((Sd * ‖scriptB N plant.B * gainInter T dK‖) * ‖LStar‖) := by gcongr
      _ = _ := by ring
  have hnorm4 : ‖phi4‖ ≤ 2 * beta * Sd * ‖scriptB N plant.B * gainInter T dK‖ := by
    have hp4 := l2_opNorm_mul_add_transpose_self_le A2 dL hdL_symm
    have hSd_mul_nn : 0 ≤ Sd * ‖scriptB N plant.B * gainInter T dK‖ :=
      mul_nonneg hSd_nn (norm_nonneg _)
    calc ‖phi4‖ ≤ 2 * ‖A2 * dL‖ := hp4
      _ ≤ 2 * (‖A2‖ * ‖dL‖) := by gcongr; exact norm_mul_le _ _
      _ ≤ 2 * ((Sd * ‖scriptB N plant.B * gainInter T dK‖) * beta) := by gcongr
      _ = _ := by ring
  have hnormErr : ‖phiErr‖ ≤
      2 * epsD * ‖scriptB N plant.B * gainInter T (KStar + dK)‖ * (‖LStar‖ + beta) := by
    have hpE := l2_opNorm_mul_add_transpose_self_le Aerr (LStar + dL) hL_symm
    have hAerr_bd : ‖Aerr‖ ≤ epsD * ‖scriptB N plant.B * gainInter T (KStar + dK)‖ := by
      have hAe : Aerr = -(scriptB N plant.B * gainInter T (KStar + dK)) * ndErrᵀ := by
        simp only [Aerr, codesignKCAErr, Matrix.neg_mul]
      rw [hAe]
      calc ‖-(scriptB N plant.B * gainInter T (KStar + dK)) * ndErrᵀ‖
          ≤ ‖-(scriptB N plant.B * gainInter T (KStar + dK))‖ * ‖ndErrᵀ‖ :=
              Matrix.l2_opNorm_mul _ _
        _ = ‖scriptB N plant.B * gainInter T (KStar + dK)‖ * ‖ndErr‖ := by
              rw [norm_neg, ← Matrix.conjTranspose_eq_transpose_of_trivial,
                Matrix.l2_opNorm_conjTranspose]
        _ ≤ ‖scriptB N plant.B * gainInter T (KStar + dK)‖ * epsD :=
              mul_le_mul_of_nonneg_left hepsD (norm_nonneg _)
        _ = epsD * ‖scriptB N plant.B * gainInter T (KStar + dK)‖ := mul_comm _ _
    have hL_bd : ‖LStar + dL‖ ≤ ‖LStar‖ + beta := (norm_add_le LStar dL).trans (by linarith)
    have heps_mul_nn : 0 ≤ epsD * ‖scriptB N plant.B * gainInter T (KStar + dK)‖ :=
      mul_nonneg hepsD_nn (norm_nonneg _)
    calc ‖phiErr‖ ≤ 2 * ‖Aerr * (LStar + dL)‖ := hpE
      _ ≤ 2 * (‖Aerr‖ * ‖LStar + dL‖) := by gcongr; exact norm_mul_le _ _
      _ ≤ 2 * ((epsD * ‖scriptB N plant.B * gainInter T (KStar + dK)‖) *
            (‖LStar‖ + beta)) := by
            gcongr
      _ = _ := by ring
  have hrem_norm : ‖phi2 + phi3 + phi4 + phiErr‖ ≤ alpha := by
    have h1 := norm_add_le (phi2 + phi3 + phi4) phiErr
    have h2 := norm_add_le (phi2 + phi3) phi4
    have h3 := norm_add_le phi2 phi3
    linarith
  have hrem_symm : (phi2 + phi3 + phi4 + phiErr).IsSymm :=
    ((hphi2_symm.add hphi3_symm).add hphi4_symm).add hphiErr_symm
  have hrem_psd :
      (alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) -
        (phi2 + phi3 + phi4 + phiErr)).PosSemidef :=
    smul_one_sub_posSemidef_of_l2_opNorm_le hrem_symm hrem_norm
  have hBw_psd : BwMat.PosSemidef := by
    simpa [BwMat, Matrix.conjTranspose_transpose, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self (scriptBw N plant.Bw)ᵀ
  have hsplit :=
    closedLoopMat_lyapunov_split_kC plant T KStar dK tauOStar cStar c ndApprox LStar dL
  have hlyap_eq : -(Acl * (LStar + dL) + (LStar + dL) * Aclᵀ) =
      BwMat + (-(phi0 + phi1 + BwMat + alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)) +
        (alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) -
          (phi2 + phi3 + phi4 + phiErr))) := by
    have heq : Acl * (LStar + dL) + (LStar + dL) * Aclᵀ =
        (phi0 + phi1 + BwMat) + (phi2 + phi3 + phi4 + phiErr) - BwMat := by
      dsimp only [phi0, phi1, phi2, phi3, phi4, phiErr, Acl, AclStar, dNdApprox, ndErr,
        A1, A2, Aerr, BwMat] at hsplit ⊢
      rw [← hsplit]
      abel
    rw [heq]
    abel
  have hlyap_posDef : (-(Acl * (LStar + dL) + (LStar + dL) * Aclᵀ)).PosDef := by
    rw [hlyap_eq]
    exact posSemidef_add_posDef hBw_psd (posDef_add_posSemidef hsdp hrem_psd)
  exact Matrix.isHurwitzStable_of_posDef_lyapunov_right hL_posDef hlyap_posDef

/-- Exact-`N_d` specialization of the `(K, c)` co-design SDP with `\hat{N}_d = N_d` and
`\varepsilon_d = 0`. -/
theorem codesignKC_repaired_isHurwitz_exact {N n m r ncn : ℕ} [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    {KStar : Matrix (Fin m) (Fin n) ℝ} {tauOStar cStar : ℝ}
    (hstar : InStabilitySetOpen (N := N) plant T (KStar, tauOStar, cStar))
    {dK : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} {dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    {alpha beta Sd : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hbeta_pos : 0 < beta) (halpha_pos : 0 < alpha)
    (hdL_symm : dL.IsSymm)
    (hL_posDef : (lyapunovL (N := N) plant T KStar tauOStar cStar + dL).PosDef)
    (hbeta : ‖dL‖ ≤ beta) (hSd : ‖ndMat N n c - ndMat N n cStar‖ ≤ Sd)
    (halpha : 2 * beta * ‖scriptB N plant.B * (gainInter T dK * (ndMat N n cStar)ᵀ +
        gainIntra T dK * (noMat N n)ᵀ)‖ +
      2 * (beta * Sd * ‖scriptB N plant.B * gainInter T dK‖ +
        beta * ‖scriptB N plant.B * gainInter T KStar * (ndMat N n c - ndMat N n cStar)ᵀ‖ +
        Sd * ‖scriptB N plant.B * gainInter T dK‖ *
          ‖lyapunovL (N := N) plant T KStar tauOStar cStar‖) ≤ alpha)
    (hsdp : (-(codesignKCPhi0 (closedLoopMat (N := N) plant T KStar tauOStar cStar)
        (lyapunovL (N := N) plant T KStar tauOStar cStar + dL) +
      codesignKCPhi1 (codesignKCA1 (N := N) plant T KStar dK cStar
          (ndMat N n c - ndMat N n cStar))
        (lyapunovL (N := N) plant T KStar tauOStar cStar) +
      scriptBw N plant.Bw * (scriptBw N plant.Bw)ᵀ +
      alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ))).PosDef) :
    InStabilitySet (N := N) plant T (KStar + dK, tauOStar, c) := by
  refine codesignKC_repaired_isHurwitz plant T hstar
    (dL := dL) (ndApprox := ndMat N n) (alpha := alpha) (beta := beta) (Sd := Sd) (epsD := 0) ?_
  refine ⟨hc0, hc1, hbeta_pos, halpha_pos, hdL_symm, hL_posDef, hbeta, hSd, ?_, ?_, hsdp⟩
  · simp
  · simpa using halpha

/-- Affine-approximant specialization of the `(K, c)` co-design SDP with
`\hat{N}_d(c) = affineNdApprox N n chi c`. -/
theorem codesignKC_repaired_isHurwitz_of_affineApprox {N n m r ncn : ℕ} [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    {KStar : Matrix (Fin m) (Fin n) ℝ} {tauOStar cStar : ℝ}
    (hstar : InStabilitySetOpen (N := N) plant T (KStar, tauOStar, cStar))
    {chi : Matrix (Fin N) (Fin 2) ℝ}
    {dK : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} {dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    {alpha beta Sd epsD : ℝ}
    (hfeas : IsCodesignKCFeasible (N := N) plant T KStar tauOStar cStar dK c dL
      (affineNdApprox N n chi) alpha beta Sd epsD) :
    InStabilitySet (N := N) plant T (KStar + dK, tauOStar, c) :=
  codesignKC_repaired_isHurwitz plant T hstar hfeas

end CodesignKC

end Papers.arxiv_2102_02403
