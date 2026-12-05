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

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Analysis.Matrix.NumericalRange
public import Papers.arxiv_2102_02403.SpectralDiscretization
public import Papers.arxiv_2102_02403.StabilityLyapunov
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Tactic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Symmetric Spectral Bounds and Co-Design of `(K, \tau_o)` (Repaired Theorem 2)

This module formalizes the `L^2`-operator spectral perturbation lemmas (numerical range and
ascending Weyl bounds) and the repaired `(K, \tau_o)` SDP relaxation from Section III-C
(``, eqs. `(28a)`–`(28c)`) and Appendix D of Nandini Negi and Aranya
Chakrabortty, *Optimal Co-Designs of Communication and Control in Bandwidth-Constrained
Cyber-Physical Systems* (`arXiv:2102.02403v1`).

## Main declarations

- `Papers.arxiv_2102_02403.smul_one_sub_posSemidef_of_l2_opNorm_le`,
  `Papers.arxiv_2102_02403.posSemidef_add_norm_smul_one`,
  `Papers.arxiv_2102_02403.ascendingWeyl_perturbation_bound`: numerical-range and Weyl spectral
  perturbation bounds.
- `Papers.arxiv_2102_02403.codesignKOmegaA1`, `Papers.arxiv_2102_02403.codesignKOmegaPhi0`,
  `Papers.arxiv_2102_02403.codesignKOmegaPhi1`, `Papers.arxiv_2102_02403.codesignKOmegaPhi2`,
  `Papers.arxiv_2102_02403.codesignKOmegaPsi0`, `Papers.arxiv_2102_02403.codesignKOmegaPsi1`:
  perturbation matrices for the `(K, \omega_o)` SDP relaxation.
- `Papers.arxiv_2102_02403.IsCodesignKOmegaFeasible`,
  `Papers.arxiv_2102_02403.codesignKOmega_repaired_isHurwitz`,
  `Papers.arxiv_2102_02403.codesignKOmega_repaired_isHurwitz_of_strictAlpha`: repaired
  Theorem 2 guaranteeing closed-loop Hurwitz stability.

## Source correspondence

- Theorem 2 (``, eqs. `(28a)`–`(28c)`, Appendix D eqs. `(66)`–`(68)`).

## Formalization Notes

Theorem 2 in the source text reverses the LMI sign (`+\alpha I \succeq 0`), omits symmetry and
positive definiteness of `P^* + \Delta P` and positivity of `\omega_o`, drops a transpose on
`\tilde{C}^*` in `\psi_0`, and misprints `\Delta P A_1^T` in Appendix eq. `(66)`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder

/-! ### 1. Symmetric Perturbation Bounds via Numerical Range and Ascending Weyl -/

section SpectralBounds

open scoped Matrix.Norms.L2Operator

/-- Symmetry of `Mᵀ * S + S * M` when `S` is symmetric. -/
theorem isSymm_transpose_mul_add_self {ι : Type*} [Fintype ι] (M S : Matrix ι ι ℝ)
    (hS : S.IsSymm) :
    (Mᵀ * S + S * M).IsSymm := by
  ext i j
  simp only [Matrix.IsSymm] at hS
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply]
  have h1 : (∑ k, M k i * S k j) = ∑ k, S j k * M k i := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkj : S k j = S j k := (congr_fun (congr_fun hS k) j).symm
    rw [hkj, mul_comm]
  have h2 : (∑ k, S i k * M k j) = ∑ k, M k j * S k i := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hik : S i k = S k i := (congr_fun (congr_fun hS i) k).symm
    rw [hik, mul_comm]
  rw [h1, h2, add_comm]

/-- Symmetry of `M * S + S * Mᵀ` when `S` is symmetric. -/
theorem isSymm_mul_add_transpose_self {ι : Type*} [Fintype ι] (M S : Matrix ι ι ℝ)
    (hS : S.IsSymm) :
    (M * S + S * Mᵀ).IsSymm := by
  simpa [Matrix.transpose_transpose] using isSymm_transpose_mul_add_self Mᵀ S hS

/-- Operator-norm bound `‖Mᵀ * S + S * M‖ ≤ 2 * ‖Mᵀ * S‖` for symmetric `S`. -/
theorem l2_opNorm_transpose_mul_add_self_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M S : Matrix ι ι ℝ) (hS : S.IsSymm) :
    ‖Mᵀ * S + S * M‖ ≤ 2 * ‖Mᵀ * S‖ := by
  have hT : (Mᵀ * S)ᴴ = S * M := by
    calc (Mᵀ * S)ᴴ = (Mᵀ * S)ᵀ := rfl
      _ = Sᵀ * Mᵀᵀ := Matrix.transpose_mul Mᵀ S
      _ = S * M := by rw [hS.eq, Matrix.transpose_transpose]
  calc ‖Mᵀ * S + S * M‖
      ≤ ‖Mᵀ * S‖ + ‖S * M‖ := norm_add_le _ _
    _ = ‖Mᵀ * S‖ + ‖(Mᵀ * S)ᴴ‖ := by rw [hT]
    _ = ‖Mᵀ * S‖ + ‖Mᵀ * S‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ = 2 * ‖Mᵀ * S‖ := by ring

/-- Operator-norm bound `‖M * S + S * Mᵀ‖ ≤ 2 * ‖M * S‖` for symmetric `S`. -/
theorem l2_opNorm_mul_add_transpose_self_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M S : Matrix ι ι ℝ) (hS : S.IsSymm) :
    ‖M * S + S * Mᵀ‖ ≤ 2 * ‖M * S‖ := by
  simpa [Matrix.transpose_transpose] using l2_opNorm_transpose_mul_add_self_le Mᵀ S hS

/-- Exact `L^2`-operator norm formula `‖Cᵀ * R * C‖ = ‖R^(1/2) * C‖^2` for PSD `R`. -/
theorem l2_opNorm_transpose_mul_posSemidef_mul {m : ℕ} {q : Type*} [Fintype q]
    [DecidableEq q] {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosSemidef) (C : Matrix (Fin m) q ℝ) :
    ‖Cᵀ * R * C‖ = ‖CFC.sqrt R * C‖ ^ 2 := by
  have hRsq : CFC.sqrt R * (CFC.sqrt R)ᵀ = R := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hR
  have hRsymm : (CFC.sqrt R)ᵀ = CFC.sqrt R :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R)).isHermitian.isSymm
  have hR2 : CFC.sqrt R * CFC.sqrt R = R := by
    calc CFC.sqrt R * CFC.sqrt R = CFC.sqrt R * (CFC.sqrt R)ᵀ := by rw [hRsymm]
      _ = R := hRsq
  have hfac : Cᵀ * R * C = (CFC.sqrt R * C)ᴴ * (CFC.sqrt R * C) := by
    calc Cᵀ * R * C = Cᵀ * (CFC.sqrt R * CFC.sqrt R) * C := by rw [hR2]
      _ = (Cᵀ * (CFC.sqrt R)ᵀ) * (CFC.sqrt R * C) := by
            rw [hRsymm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (CFC.sqrt R * C)ᴴ * (CFC.sqrt R * C) := by
            rw [← Matrix.transpose_mul]; rfl
  rw [hfac, Matrix.l2_opNorm_conjTranspose_mul_self, sq]

/-- Quadratic-form bound `|v ⬝ᵥ H *ᵥ v| ≤ ‖H‖ * (v ⬝ᵥ v)` via numerical range. -/
theorem abs_dotProduct_mulVec_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (v : ι → ℝ) :
    |v ⬝ᵥ (H *ᵥ v)| ≤ ‖H‖ * (v ⬝ᵥ v) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · let w : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hw_ne : w ≠ 0 := by
      intro h
      apply hv
      exact congrArg WithLp.ofLp h
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let u : EuclideanSpace ℝ ι := (‖w‖⁻¹) • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ hw_norm_pos.ne']
    have hz_mem : (star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)) ∈ H.numericalRange :=
      Matrix.mem_numericalRange_iff_exists_dotProduct.mpr ⟨u, hu_norm, rfl⟩
    have hz_le : ‖star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)‖ ≤ ‖H‖ :=
      Matrix.norm_le_l2_opNorm_of_mem_numericalRange hz_mem
    have hdot_u : star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) = (‖w‖⁻¹ * ‖w‖⁻¹) * (v ⬝ᵥ (H *ᵥ v)) := by
      have hu_of : u.ofLp = (‖w‖⁻¹) • v := rfl
      rw [hu_of, star_trivial, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]
      ring
    have hw_sq : ‖w‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w, sq, dotProduct]
    rw [hdot_u, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg w))
        (inv_nonneg.mpr (norm_nonneg w)))] at hz_le
    have hmul := mul_le_mul_of_nonneg_left hz_le (sq_nonneg ‖w‖)
    have hcancel : ‖w‖ ^ 2 * (‖w‖⁻¹ * ‖w‖⁻¹ * |v ⬝ᵥ (H *ᵥ v)|) = |v ⬝ᵥ (H *ᵥ v)| := by
      have hw0 : ‖w‖ ≠ 0 := hw_norm_pos.ne'
      field_simp [hw0]
    rw [hcancel, hw_sq, mul_comm (v ⬝ᵥ v) ‖H‖] at hmul
    exact hmul

/-- Positive semidefiniteness of `r • 1 - H` when `H` is symmetric and `‖H‖ ≤ r`. -/
theorem smul_one_sub_posSemidef_of_l2_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) {r : ℝ} (hr : ‖H‖ ≤ r) :
    (r • (1 : Matrix ι ι ℝ) - H).PosSemidef := by
  have hHerm : (r • (1 : Matrix ι ι ℝ) - H).IsHermitian := by
    simpa using Matrix.IsHermitian.smul_one_sub_smul_real (A := H) hH r 1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have habs := (abs_le.mp ((abs_dotProduct_mulVec_le_l2_opNorm H v).trans
    (mul_le_mul_of_nonneg_right hr hv_nn))).2
  linarith

/-- Positive semidefiniteness of `H + α • 1` when `H` is symmetric and `‖H‖ ≤ α`. -/
theorem posSemidef_add_norm_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) {alpha : ℝ} (halpha : ‖H‖ ≤ alpha) :
    (H + alpha • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have heq : H + alpha • (1 : Matrix ι ι ℝ) = alpha • (1 : Matrix ι ι ℝ) - (-H) := by
    rw [sub_neg_eq_add, add_comm]
  rw [heq]
  exact smul_one_sub_posSemidef_of_l2_opNorm_le hH.neg (by simpa [norm_neg] using halpha)

/-- Positive semidefiniteness of `r • 1 - (H₁ + H₂)` when `‖H₁‖ + ‖H₂‖ ≤ r`. -/
theorem isSymm_posSemidef_sum_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₂ : Matrix ι ι ℝ} (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm) {r : ℝ}
    (hr : ‖H₁‖ + ‖H₂‖ ≤ r) :
    (r • (1 : Matrix ι ι ℝ) - (H₁ + H₂)).PosSemidef := by
  have hnorm : ‖H₁ + H₂‖ ≤ r := (norm_add_le H₁ H₂).trans hr
  exact smul_one_sub_posSemidef_of_l2_opNorm_le (hH₁.add hH₂) hnorm

/-- Positive definiteness of `eps • 1` for strictly positive `eps`. -/
theorem smul_one_posDef_of_pos {ι : Type*} [Finite ι] [DecidableEq ι]
    {eps : ℝ} (heps : 0 < eps) :
    (eps • (1 : Matrix ι ι ℝ)).PosDef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.smul_one_real eps, fun v hv ↦ ?_⟩
  rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hpos : 0 < v ⬝ᵥ v := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact mul_pos heps hpos

/-- Sum of a positive semidefinite matrix and a positive definite matrix is positive definite. -/
theorem posSemidef_add_posDef {ι : Type*} [Finite ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hB ⊢
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA
  refine ⟨hA.1.add hB.1, fun v hv ↦ ?_⟩
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
  have h1 : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa only [star_trivial] using hA.2 v
  have h2 : 0 < v ⬝ᵥ (B *ᵥ v) := by simpa only [star_trivial] using hB.2 hv
  linarith

/-- Sum of a positive definite matrix and a positive semidefinite matrix is positive definite. -/
theorem posDef_add_posSemidef {ι : Type*} [Finite ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  rw [add_comm]
  exact posSemidef_add_posDef hB hA

/-- Ascending Weyl bound on the largest eigenvalue of a symmetric sum `H₁ + H₂`. -/
theorem ascendingWeyl_perturbation_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H₁ H₂ : Matrix ι ι ℝ} (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm) :
    let hn : 0 < Fintype.card ι := Fintype.card_pos
    let hS : (H₁ + H₂).IsHermitian := hH₁.add hH₂
    hS.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
      ‖H₁‖ + ‖H₂‖ := by
  intro hn hS
  have hH₁' : H₁.IsHermitian := hH₁
  have hH₂' : H₂.IsHermitian := hH₂
  have hweyl := hH₁'.eigenvaluesInc_last_add_le hH₂' hS hn
  have hbd : ∀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian),
      hA.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ ‖A‖ := by
    intro A hA
    let k : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have hnorm : |hA.eigenvaluesInc k| ≤ ‖hA.eigenvalues‖ := by
      have hidx : hA.eigenvaluesInc k = hA.eigenvalues (e k.rev) := by
        simp [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues, e]
      rw [hidx, ← Real.norm_eq_abs]
      exact norm_le_pi_norm hA.eigenvalues _
    rw [← Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hA] at hnorm
    exact (abs_le.mp hnorm).2
  exact hweyl.trans (add_le_add (hbd hH₁') (hbd hH₂'))

end SpectralBounds

/-! ### 2. Co-Design of `(K, \tau_o)` — Repaired Theorem 2 (``) -/

section CodesignKOmega

open scoped Matrix.Norms.L2Operator

/-- First-order closed-loop perturbation `A_1 = \Delta\omega \Lambda - \mathcal{B}
\Delta\tilde{C}` in the `(K, \omega_o)` SDP relaxation. -/
noncomputable def codesignKOmegaA1 {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (dK : Matrix (Fin m) (Fin n) ℝ) (dOmega cStar : ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  dOmega • lambdaMat N n - scriptB N plant.B * tildeC T dK cStar

/-- Zeroth-order Lyapunov matrix `\phi_0 = (A_{cl}^*)^T P + P A_{cl}^*`. -/
def codesignKOmegaPhi0 {N n : ℕ} (AclStar P : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  AclStarᵀ * P + P * AclStar

/-- Cross-term Lyapunov matrix `\phi_1 = A_1^T P^* + P^* A_1`. -/
def codesignKOmegaPhi1 {N n : ℕ} (A1 PStar : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  A1ᵀ * PStar + PStar * A1

/-- Second-order perturbation matrix `\phi_2 = A_1^T \Delta P + \Delta P A_1`. -/
def codesignKOmegaPhi2 {N n : ℕ} (A1 dP : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  A1ᵀ * dP + dP * A1

/-- Linearized output-weight matrix `\psi_0 = \tilde{Q} + \tilde{C}^{*T} R \tilde{C}^* +
\Delta\tilde{C}^T R \tilde{C}^* + \tilde{C}^{*T} R \Delta\tilde{C}`. -/
noncomputable def codesignKOmegaPsi0 {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (KStar dK : Matrix (Fin m) (Fin n) ℝ) (cStar : ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  tildeQ N wts.Q + (tildeC T KStar cStar)ᵀ * wts.R * tildeC T KStar cStar +
    (tildeC T dK cStar)ᵀ * wts.R * tildeC T KStar cStar +
    (tildeC T KStar cStar)ᵀ * wts.R * tildeC T dK cStar

/-- Quadratic output-weight perturbation `\psi_1 = \Delta\tilde{C}^T R \Delta\tilde{C}`. -/
noncomputable def codesignKOmegaPsi1 {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (dK : Matrix (Fin m) (Fin n) ℝ) (cStar : ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  (tildeC T dK cStar)ᵀ * wts.R * tildeC T dK cStar

/-- Definitional equation for `codesignKOmegaA1`. -/
theorem codesignKOmegaA1_def {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (dK : Matrix (Fin m) (Fin n) ℝ) (dOmega cStar : ℝ) :
    codesignKOmegaA1 (N := N) plant T dK dOmega cStar =
      dOmega • lambdaMat N n - scriptB N plant.B * tildeC T dK cStar := rfl

/-- Definitional equation for `codesignKOmegaPhi0`. -/
theorem codesignKOmegaPhi0_def {N n : ℕ} (AclStar P : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    codesignKOmegaPhi0 AclStar P = AclStarᵀ * P + P * AclStar := rfl

/-- Definitional equation for `codesignKOmegaPhi1`. -/
theorem codesignKOmegaPhi1_def {N n : ℕ} (A1 PStar : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    codesignKOmegaPhi1 A1 PStar = A1ᵀ * PStar + PStar * A1 := rfl

/-- Definitional equation for `codesignKOmegaPsi0`. -/
theorem codesignKOmegaPsi0_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (KStar dK : Matrix (Fin m) (Fin n) ℝ) (cStar : ℝ) :
    codesignKOmegaPsi0 (N := N) wts T KStar dK cStar =
      tildeQ N wts.Q + (tildeC T KStar cStar)ᵀ * wts.R * tildeC T KStar cStar +
        (tildeC T dK cStar)ᵀ * wts.R * tildeC T KStar cStar +
        (tildeC T KStar cStar)ᵀ * wts.R * tildeC T dK cStar := rfl

/-- Additive decomposition of `closedLoopMat` under `K^* + \Delta K` and
`\omega_o^* + \Delta\omega = 1 / \tau_o`. -/
theorem closedLoopMat_inv_add_eq {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    (KStar dK : Matrix (Fin m) (Fin n) ℝ) {omegaStar dOmega : ℝ}
    (homegaStar : omegaStar ≠ 0) (homega : omegaStar + dOmega ≠ 0) (cStar : ℝ) :
    closedLoopMat (N := N) plant T (KStar + dK) (1 / (omegaStar + dOmega)) cStar =
      closedLoopMat (N := N) plant T KStar (1 / omegaStar) cStar +
        codesignKOmegaA1 plant T dK dOmega cStar := by
  have htauStar : (1 / omegaStar : ℝ) ≠ 0 := one_div_ne_zero homegaStar
  have htau : (1 / (omegaStar + dOmega) : ℝ) ≠ 0 := one_div_ne_zero homega
  rw [closedLoopMat_eq_lemma1 hN plant T (KStar + dK) htau cStar,
    closedLoopMat_eq_lemma1 hN plant T KStar htauStar cStar,
    one_div_one_div, one_div_one_div, tildeC_add_left, Matrix.mul_add, codesignKOmegaA1,
    add_smul]
  abel

/-- Exact Lyapunov residual decomposition for `(K, 1 / \omega_o, c^*)`:
`A_{cl}^T P + P A_{cl} + Q_{cl}(K, c^*) = (\phi_0 + \phi_1 + \psi_0) + (\phi_2 + \psi_1)`. -/
theorem closedLoopMat_lyapunov_split_kOmega {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (KStar dK : Matrix (Fin m) (Fin n) ℝ) {omegaStar dOmega : ℝ}
    (homegaStar : omegaStar ≠ 0) (homega : omegaStar + dOmega ≠ 0) (cStar : ℝ)
    (PStar dP : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    let AclStar := closedLoopMat (N := N) plant T KStar (1 / omegaStar) cStar
    let Acl := closedLoopMat (N := N) plant T (KStar + dK) (1 / (omegaStar + dOmega)) cStar
    let A1 := codesignKOmegaA1 (N := N) plant T dK dOmega cStar
    Aclᵀ * (PStar + dP) + (PStar + dP) * Acl +
        closedLoopOutputGram (N := N) wts T (KStar + dK) cStar =
      (codesignKOmegaPhi0 AclStar (PStar + dP) + codesignKOmegaPhi1 A1 PStar +
          codesignKOmegaPsi0 wts T KStar dK cStar) +
        (codesignKOmegaPhi2 A1 dP + codesignKOmegaPsi1 wts T dK cStar) := by
  intro AclStar Acl A1
  have hAcl : Acl = AclStar + A1 :=
    closedLoopMat_inv_add_eq hN plant T KStar dK homegaStar homega cStar
  have hC : tildeC (N := N) T (KStar + dK) cStar =
      tildeC (N := N) T KStar cStar + tildeC (N := N) T dK cStar :=
    tildeC_add_left T KStar dK cStar
  rw [hAcl, closedLoopOutputGram_def, hC]
  simp only [codesignKOmegaPhi0, codesignKOmegaPhi1, codesignKOmegaPhi2,
    codesignKOmegaPsi0, codesignKOmegaPsi1, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  abel

/-- Operator-norm upper bound on `\phi_2 = A_1^T \Delta P + \Delta P A_1`. -/
theorem codesignKOmegaPhi2_l2_opNorm_le {N n m r ncn : ℕ} [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    (dK : Matrix (Fin m) (Fin n) ℝ) {dOmega cStar zeta1 zeta2 : ℝ}
    (dP : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) (hdP_symm : dP.IsSymm)
    (hzeta1 : |dOmega| ≤ zeta1) (hzeta2 : ‖dP‖ ≤ zeta2) :
    ‖codesignKOmegaPhi2 (codesignKOmegaA1 (N := N) plant T dK dOmega cStar) dP‖ ≤
      2 * zeta1 * ‖(lambdaMat N n)ᵀ * dP‖ +
        2 * zeta2 * ‖scriptB N plant.B * tildeC (N := N) T dK cStar‖ := by
  set A1 := codesignKOmegaA1 (N := N) plant T dK dOmega cStar
  have h1 : ‖codesignKOmegaPhi2 A1 dP‖ ≤ 2 * ‖A1ᵀ * dP‖ :=
    l2_opNorm_transpose_mul_add_self_le A1 dP hdP_symm
  have hA1 : A1ᵀ * dP =
      dOmega • ((lambdaMat N n)ᵀ * dP) -
        (scriptB N plant.B * tildeC (N := N) T dK cStar)ᵀ * dP := by
    simp only [A1, codesignKOmegaA1, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.sub_mul, Matrix.smul_mul]
  have h2 : ‖A1ᵀ * dP‖ ≤
      zeta1 * ‖(lambdaMat N n)ᵀ * dP‖ +
        zeta2 * ‖scriptB N plant.B * tildeC (N := N) T dK cStar‖ := by
    rw [hA1]
    have htri : ‖dOmega • ((lambdaMat N n)ᵀ * dP) -
        (scriptB N plant.B * tildeC (N := N) T dK cStar)ᵀ * dP‖ ≤
        ‖dOmega • ((lambdaMat N n)ᵀ * dP)‖ +
          ‖(scriptB N plant.B * tildeC (N := N) T dK cStar)ᵀ * dP‖ := norm_sub_le _ _
    have hs1 : ‖dOmega • ((lambdaMat N n)ᵀ * dP)‖ ≤ zeta1 * ‖(lambdaMat N n)ᵀ * dP‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hzeta1 (norm_nonneg _)
    have hs2 : ‖(scriptB N plant.B * tildeC (N := N) T dK cStar)ᵀ * dP‖ ≤
        zeta2 * ‖scriptB N plant.B * tildeC (N := N) T dK cStar‖ := by
      calc ‖(scriptB N plant.B * tildeC (N := N) T dK cStar)ᵀ * dP‖
          ≤ ‖(scriptB N plant.B * tildeC (N := N) T dK cStar)ᵀ‖ * ‖dP‖ := norm_mul_le _ _
        _ = ‖scriptB N plant.B * tildeC (N := N) T dK cStar‖ * ‖dP‖ := by
              rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
        _ ≤ ‖scriptB N plant.B * tildeC (N := N) T dK cStar‖ * zeta2 :=
              mul_le_mul_of_nonneg_left hzeta2 (norm_nonneg _)
        _ = zeta2 * ‖scriptB N plant.B * tildeC (N := N) T dK cStar‖ := mul_comm _ _
    exact htri.trans (add_le_add hs1 hs2)
  linarith

/-- Exact `L^2`-operator norm of `\psi_1 = \Delta\tilde{C}^T R \Delta\tilde{C}`. -/
theorem codesignKOmegaPsi1_l2_opNorm_eq {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (dK : Matrix (Fin m) (Fin n) ℝ) (cStar : ℝ) :
    ‖codesignKOmegaPsi1 (N := N) wts T dK cStar‖ =
      ‖CFC.sqrt wts.R * tildeC (N := N) T dK cStar‖ ^ 2 :=
  l2_opNorm_transpose_mul_posSemidef_mul wts.R_posDef.posSemidef (tildeC (N := N) T dK cStar)

/-- Repaired SDP feasibility predicate for co-designing `(K, \tau_o)` at fixed `c^*` with
`\omega_o = \omega_o^* + \Delta\omega = 1 / \tau_o`, enforcing negative definiteness
`-(\phi_0 + \phi_1 + \psi_0 + \alpha I) \succ 0`, symmetry and positive definiteness of
`P^* + \Delta P`, strict positivity `0 < \omega_o^* + \Delta\omega`, and the transpose
`\tilde{C}^{*T}` in `\psi_0`. -/
def IsCodesignKOmegaFeasible {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (KStar : Matrix (Fin m) (Fin n) ℝ) (omegaStar cStar : ℝ)
    (dK : Matrix (Fin m) (Fin n) ℝ) (dOmega : ℝ) (dP : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (alpha zeta1 zeta2 : ℝ) : Prop :=
  let AclStar := closedLoopMat (N := N) plant T KStar (1 / omegaStar) cStar
  let PStar := lyapunovP (N := N) wts T KStar (1 / omegaStar) cStar
  let A1 := codesignKOmegaA1 (N := N) plant T dK dOmega cStar
  let phi0 := codesignKOmegaPhi0 AclStar (PStar + dP)
  let phi1 := codesignKOmegaPhi1 A1 PStar
  let psi0 := codesignKOmegaPsi0 (N := N) wts T KStar dK cStar
  0 < omegaStar + dOmega ∧
  dP.IsSymm ∧
  (PStar + dP).PosDef ∧
  0 < alpha ∧
  |dOmega| ≤ zeta1 ∧
  ‖dP‖ ≤ zeta2 ∧
  2 * zeta1 * ‖(lambdaMat N n)ᵀ * dP‖ +
    2 * zeta2 * ‖scriptB N plant.B * tildeC (N := N) T dK cStar‖ +
    ‖CFC.sqrt wts.R * tildeC (N := N) T dK cStar‖ ^ 2 ≤ alpha ∧
  (-(phi0 + phi1 + psi0 + alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ))).PosDef

/-- Any feasible solution of the repaired `(K, \tau_o)` co-design SDP yields a stabilizing tuple
`(K^* + \Delta K, 1/(\omega_o^* + \Delta\omega), c^*)` in `InStabilitySetOpen`. -/
theorem codesignKOmega_repaired_isHurwitz {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {KStar : Matrix (Fin m) (Fin n) ℝ} {omegaStar cStar : ℝ}
    (hstar : InStabilitySetOpen (N := N) plant T (KStar, 1 / omegaStar, cStar))
    {dK : Matrix (Fin m) (Fin n) ℝ} {dOmega : ℝ} {dP : Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    {alpha zeta1 zeta2 : ℝ}
    (hfeas : IsCodesignKOmegaFeasible (N := N) wts T KStar omegaStar cStar dK dOmega dP
      alpha zeta1 zeta2) :
    InStabilitySetOpen (N := N) plant T
      (KStar + dK, 1 / (omegaStar + dOmega), cStar) := by
  have homegaStar_pos : 0 < omegaStar := one_div_pos.mp hstar.1
  rcases hfeas with ⟨homega_pos, hdP_symm, hP_posDef, _halpha_pos, hz1, hz2, halpha, hsdp⟩
  refine ⟨one_div_pos.mpr homega_pos, ?_⟩
  set AclStar := closedLoopMat (N := N) plant T KStar (1 / omegaStar) cStar
  set Acl := closedLoopMat (N := N) plant T (KStar + dK) (1 / (omegaStar + dOmega)) cStar
  set PStar := lyapunovP (N := N) wts T KStar (1 / omegaStar) cStar
  set A1 := codesignKOmegaA1 (N := N) plant T dK dOmega cStar
  set phi0 := codesignKOmegaPhi0 AclStar (PStar + dP)
  set phi1 := codesignKOmegaPhi1 A1 PStar
  set phi2 := codesignKOmegaPhi2 A1 dP
  set psi0 := codesignKOmegaPsi0 (N := N) wts T KStar dK cStar
  set psi1 := codesignKOmegaPsi1 (N := N) wts T dK cStar
  have hphi2_symm : phi2.IsSymm := isSymm_transpose_mul_add_self A1 dP hdP_symm
  have hpsi1_symm : psi1.IsSymm := by
    ext i j
    simp only [psi1, codesignKOmegaPsi1, Matrix.transpose_apply, Matrix.mul_apply]
    have hRs : wts.R.IsSymm := wts.R_posDef.isHermitian.isSymm
    calc ∑ k, (∑ l, (tildeC T dK cStar)ᵀ j l * wts.R l k) * tildeC T dK cStar k i
        = ∑ k, ∑ l, tildeC T dK cStar l j * wts.R l k * tildeC T dK cStar k i := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            rfl
      _ = ∑ l, ∑ k, tildeC T dK cStar k i * wts.R k l * tildeC T dK cStar l j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have hRkl : wts.R l k = wts.R k l := (congr_fun (congr_fun hRs l) k).symm
            rw [hRkl]
            ring
      _ = ∑ l, (∑ k, (tildeC T dK cStar)ᵀ i k * wts.R k l) * tildeC T dK cStar l j := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
            rfl
  have hnorm_sum : ‖phi2‖ + ‖psi1‖ ≤ alpha := by
    have hp2 := codesignKOmegaPhi2_l2_opNorm_le (N := N) plant T dK (cStar := cStar) dP
      hdP_symm hz1 hz2
    have hp1 := codesignKOmegaPsi1_l2_opNorm_eq (N := N) wts T dK cStar
    linarith
  have hrem_psd :
      (alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) - (phi2 + psi1)).PosSemidef :=
    isSymm_posSemidef_sum_sub_smul hphi2_symm hpsi1_symm hnorm_sum
  have hQ_psd : (closedLoopOutputGram (N := N) wts T (KStar + dK) cStar).PosSemidef :=
    posSemidef_closedLoopOutputGram wts T (KStar + dK) cStar
  have hsplit := closedLoopMat_lyapunov_split_kOmega hN wts T KStar dK homegaStar_pos.ne'
    homega_pos.ne' cStar PStar dP
  have hlyap_eq : -(Aclᵀ * (PStar + dP) + (PStar + dP) * Acl) =
      closedLoopOutputGram (N := N) wts T (KStar + dK) cStar +
        (-(phi0 + phi1 + psi0 + alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)) +
          (alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) - (phi2 + psi1))) := by
    have heq : Aclᵀ * (PStar + dP) + (PStar + dP) * Acl =
        (phi0 + phi1 + psi0 + (phi2 + psi1)) -
          closedLoopOutputGram (N := N) wts T (KStar + dK) cStar := by
      dsimp only [phi0, phi1, phi2, psi0, psi1, Acl, AclStar, A1] at hsplit ⊢
      rw [← hsplit]
      abel
    rw [heq]
    abel
  have hlyap_posDef : (-(Aclᵀ * (PStar + dP) + (PStar + dP) * Acl)).PosDef := by
    rw [hlyap_eq]
    exact posSemidef_add_posDef hQ_psd (posDef_add_posSemidef hsdp hrem_psd)
  exact Matrix.isHurwitzStable_of_posDef_lyapunov hP_posDef hlyap_posDef

/-- Non-strict LMI variant of the `(K, \tau_o)` SDP stability theorem using a strictly positive
perturbation slack `\alpha > 2\zeta_1 \|\Lambda^T \Delta P\| + 2\zeta_2 \|\mathcal{B}
\Delta\tilde{C}\| + \|R^{1/2} \Delta\tilde{C}\|^2`. -/
theorem codesignKOmega_repaired_isHurwitz_of_strictAlpha {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {KStar : Matrix (Fin m) (Fin n) ℝ} {omegaStar cStar : ℝ}
    (hstar : InStabilitySetOpen (N := N) plant T (KStar, 1 / omegaStar, cStar))
    {dK : Matrix (Fin m) (Fin n) ℝ} {dOmega : ℝ} {dP : Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    {alpha zeta1 zeta2 : ℝ}
    (homega_pos : 0 < omegaStar + dOmega)
    (hdP_symm : dP.IsSymm)
    (hP_posDef : (lyapunovP (N := N) wts T KStar (1 / omegaStar) cStar + dP).PosDef)
    (hz1 : |dOmega| ≤ zeta1) (hz2 : ‖dP‖ ≤ zeta2)
    (halpha_strict : 2 * zeta1 * ‖(lambdaMat N n)ᵀ * dP‖ +
      2 * zeta2 * ‖scriptB N plant.B * tildeC (N := N) T dK cStar‖ +
      ‖CFC.sqrt wts.R * tildeC (N := N) T dK cStar‖ ^ 2 < alpha)
    (hsdp : (-(codesignKOmegaPhi0 (closedLoopMat (N := N) plant T KStar (1 / omegaStar) cStar)
        (lyapunovP (N := N) wts T KStar (1 / omegaStar) cStar + dP) +
      codesignKOmegaPhi1 (codesignKOmegaA1 (N := N) plant T dK dOmega cStar)
        (lyapunovP (N := N) wts T KStar (1 / omegaStar) cStar) +
      codesignKOmegaPsi0 (N := N) wts T KStar dK cStar +
      alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ))).PosSemidef) :
    InStabilitySetOpen (N := N) plant T (KStar + dK, 1 / (omegaStar + dOmega), cStar) := by
  have homegaStar_pos : 0 < omegaStar := one_div_pos.mp hstar.1
  let bound : ℝ := 2 * zeta1 * ‖(lambdaMat N n)ᵀ * dP‖ +
    2 * zeta2 * ‖scriptB N plant.B * tildeC (N := N) T dK cStar‖ +
    ‖CFC.sqrt wts.R * tildeC (N := N) T dK cStar‖ ^ 2
  let eps : ℝ := alpha - bound
  have heps_pos : 0 < eps := sub_pos.mpr halpha_strict
  set AclStar := closedLoopMat (N := N) plant T KStar (1 / omegaStar) cStar
  set Acl := closedLoopMat (N := N) plant T (KStar + dK) (1 / (omegaStar + dOmega)) cStar
  set PStar := lyapunovP (N := N) wts T KStar (1 / omegaStar) cStar
  set A1 := codesignKOmegaA1 (N := N) plant T dK dOmega cStar
  set phi0 := codesignKOmegaPhi0 AclStar (PStar + dP)
  set phi1 := codesignKOmegaPhi1 A1 PStar
  set phi2 := codesignKOmegaPhi2 A1 dP
  set psi0 := codesignKOmegaPsi0 (N := N) wts T KStar dK cStar
  set psi1 := codesignKOmegaPsi1 (N := N) wts T dK cStar
  have hphi2_symm : phi2.IsSymm := isSymm_transpose_mul_add_self A1 dP hdP_symm
  have hpsi1_symm : psi1.IsSymm := by
    have hR := wts.R_posDef.posSemidef
    have hfac : psi1 = (CFC.sqrt wts.R * tildeC (N := N) T dK cStar)ᵀ *
        (CFC.sqrt wts.R * tildeC (N := N) T dK cStar) := by
      have hsq : CFC.sqrt wts.R * (CFC.sqrt wts.R)ᵀ = wts.R :=
        Matrix.PosSemidef.sqrt_mul_transpose_sqrt hR
      have hsymm : (CFC.sqrt wts.R)ᵀ = CFC.sqrt wts.R :=
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg wts.R)).isHermitian.isSymm
      have hR2 : CFC.sqrt wts.R * CFC.sqrt wts.R = wts.R := by
        calc CFC.sqrt wts.R * CFC.sqrt wts.R = CFC.sqrt wts.R * (CFC.sqrt wts.R)ᵀ := by rw [hsymm]
          _ = wts.R := hsq
      simp only [psi1, codesignKOmegaPsi1, Matrix.transpose_mul, hsymm, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt wts.R) (CFC.sqrt wts.R) _, hR2]
    rw [hfac]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian.isSymm
  have hnorm_sum : ‖phi2‖ + ‖psi1‖ ≤ bound := by
    have hp2 := codesignKOmegaPhi2_l2_opNorm_le (N := N) plant T dK (cStar := cStar) dP
      hdP_symm hz1 hz2
    have hp1 := codesignKOmegaPsi1_l2_opNorm_eq (N := N) wts T dK cStar
    linarith
  have hrem_psd :
      (bound • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) - (phi2 + psi1)).PosSemidef :=
    isSymm_posSemidef_sum_sub_smul hphi2_symm hpsi1_symm hnorm_sum
  have hQ_psd : (closedLoopOutputGram (N := N) wts T (KStar + dK) cStar).PosSemidef :=
    posSemidef_closedLoopOutputGram wts T (KStar + dK) cStar
  have hsplit := closedLoopMat_lyapunov_split_kOmega hN wts T KStar dK homegaStar_pos.ne'
    homega_pos.ne' cStar PStar dP
  have hlyap_eq : -(Aclᵀ * (PStar + dP) + (PStar + dP) * Acl) =
      closedLoopOutputGram (N := N) wts T (KStar + dK) cStar +
        (-(phi0 + phi1 + psi0 + alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)) +
          ((bound • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) - (phi2 + psi1)) +
            eps • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ))) := by
    have heq : Aclᵀ * (PStar + dP) + (PStar + dP) * Acl =
        (phi0 + phi1 + psi0 + (phi2 + psi1)) -
          closedLoopOutputGram (N := N) wts T (KStar + dK) cStar := by
      dsimp only [phi0, phi1, phi2, psi0, psi1, Acl, AclStar, A1] at hsplit ⊢
      rw [← hsplit]
      abel
    have halpha_eq : (alpha • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)) =
        bound • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) +
          eps • (1 : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) := by
      rw [← add_smul]
      congr 1
      dsimp [eps]
      ring
    rw [heq, halpha_eq]
    abel
  refine ⟨one_div_pos.mpr homega_pos, ?_⟩
  have hlyap_posDef : (-(Aclᵀ * (PStar + dP) + (PStar + dP) * Acl)).PosDef := by
    rw [hlyap_eq]
    exact posSemidef_add_posDef hQ_psd
      (posSemidef_add_posDef hsdp
        (posSemidef_add_posDef hrem_psd (smul_one_posDef_of_pos heps_pos)))
  exact Matrix.isHurwitzStable_of_posDef_lyapunov hP_posDef hlyap_posDef

end CodesignKOmega

end Papers.arxiv_2102_02403
