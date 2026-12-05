module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, Hung-Yuan Fan, "An
   efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations",
   arXiv:2111.08923, https://arxiv.org/abs/2111.08923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08923.Operators

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Riccati–Stein Identities and Loewner Monotonicity

Section 2.1 of Chiang and Fan (`arXiv:2111.08923v1`) under standard Lean axioms:

- Lemma 2.1:
  identities relating `X - dareOp A B R H X` to `Matrix.hermitianSteinMap` and `dareQuadK` /
  `darePairK`.
- Exact difference formula `dareOp_sub_dareOp` and Loewner order-preservation `dareOp_mono` and
  `dareMap_mono`.
- Reformulations `(2.4a)`–`(2.4c)`, `(2.6)`, and Lemma 2.2.

## Main declarations

- `Papers.arxiv_2111_08923.conjTranspose_mul_dareAuxU`,
  `Papers.arxiv_2111_08923.dareGain_sub_dareGain`,
  `Papers.arxiv_2111_08923.darePairK_eq_closedLoop_quad`,
  `Papers.arxiv_2111_08923.lem2p1_i`, `Papers.arxiv_2111_08923.lem2p1_ii`,
  `Papers.arxiv_2111_08923.lem2p1_iii`.
- `Papers.arxiv_2111_08923.dareOp_sub_dareOp`, `Papers.arxiv_2111_08923.dareOp_mono`,
  `Papers.arxiv_2111_08923.dareMap_mono`.
- `Papers.arxiv_2111_08923.stein_closedLoop_self`,
  `Papers.arxiv_2111_08923.stein_closedLoop_of_mem_dareSolSet`,
  `Papers.arxiv_2111_08923.stein_closedLoop_self_of_mem_dareSolSet`,
  `Papers.arxiv_2111_08923.dareSolSet_eq_steinFixedSet`,
  `Papers.arxiv_2111_08923.lem2p7_i`, `Papers.arxiv_2111_08923.lem2p7_ii`,
  `Papers.arxiv_2111_08923.lem2p7_iii`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- `\label{lem2p1}`, `\label{Req-a}`–`\label{Req-c}` (`L211–282`): Lemma 2.1.
- `\label{K123}`, `\label{S2}` (`L285–312`).
- `\label{lem2p7}` (`L315–353`): Lemma 2.2.

## Formalization notes

None in this module; see `Papers/arxiv_2111_08923/README.md`.
-/

public section

open Filter Set
open scoped Topology Matrix ComplexOrder

namespace Papers.arxiv_2111_08923

/-! ### 1. Section 2.1 Riccati–Stein identities -/

section RiccatiSteinIdentities

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] in
/-- Auxiliary identity $B^{\mathrm{H}} U_{\widehat{X}} = R F_{\widehat{X}}$ for
`Xhat ∈ inDareDom B R` (`\label{lem2p1}`(iii)). -/
theorem conjTranspose_mul_dareAuxU (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {Xhat : Matrix n n ℂ} (hXhat : inDareDom B R Xhat) :
    Bᴴ * dareAuxU A B R Xhat = R * dareGain A B R Xhat := by
  let S : Matrix m m ℂ := R + Bᴴ * Xhat * B
  have hS_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp (inDareDom_iff.mp hXhat).2)
  have hSFX : (R + Bᴴ * Xhat * B) * dareGain A B R Xhat = Bᴴ * Xhat * A := by
    rw [dareGain_def]
    calc S * (S⁻¹ * Bᴴ * Xhat * A) = (S * S⁻¹) * Bᴴ * Xhat * A := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * Xhat * A := by rw [hS_inv, Matrix.one_mul]
  rw [dareAuxU_def, dareClosedLoop_def, Matrix.mul_sub, Matrix.mul_sub]
  rw [Matrix.add_mul] at hSFX
  calc Bᴴ * (Xhat * A) - Bᴴ * (Xhat * (B * dareGain A B R Xhat))
      = Bᴴ * Xhat * A - Bᴴ * Xhat * B * dareGain A B R Xhat := by simp only [Matrix.mul_assoc]
    _ = R * dareGain A B R Xhat :=
          sub_eq_iff_eq_add.mpr (by rw [← hSFX, add_comm])

omit [DecidableEq n] in
/-- Feedback-gain difference formula for `X, Xhat ∈ inDareDom B R`:
$F_{\widehat{X}} - F_X = (R + B^{\mathrm{H}} X B)^{-1} B^{\mathrm{H}} (\widehat{X} - X)
T_{\widehat{X}}$. -/
theorem dareGain_sub_dareGain (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {Xhat X : Matrix n n ℂ} (hXhat : inDareDom B R Xhat) (hX : inDareDom B R X) :
    dareGain A B R Xhat - dareGain A B R X =
      (R + Bᴴ * X * B)⁻¹ * Bᴴ * (Xhat - X) * dareClosedLoop A B R Xhat := by
  let S : Matrix m m ℂ := R + Bᴴ * X * B
  have hX_unit : IsUnit S := (inDareDom_iff.mp hX).2
  have hS_left : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hX_unit)
  have hS_right : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hX_unit)
  have hSFX : S * dareGain A B R X = Bᴴ * X * A := by
    rw [dareGain_def]
    calc S * (S⁻¹ * Bᴴ * X * A) = (S * S⁻¹) * Bᴴ * X * A := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * X * A := by rw [hS_right, Matrix.one_mul]
  have hRF : R * dareGain A B R Xhat = Bᴴ * Xhat * dareClosedLoop A B R Xhat := by
    simpa only [dareAuxU_def, Matrix.mul_assoc] using (conjTranspose_mul_dareAuxU A hXhat).symm
  have hprod :
      S * (dareGain A B R Xhat - dareGain A B R X) =
        Bᴴ * (Xhat - X) * dareClosedLoop A B R Xhat := by
    dsimp [S]
    rw [Matrix.mul_sub, Matrix.add_mul, hRF, hSFX, dareClosedLoop_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  calc dareGain A B R Xhat - dareGain A B R X
      = S⁻¹ * (S * (dareGain A B R Xhat - dareGain A B R X)) := by
          rw [← Matrix.mul_assoc, hS_left, Matrix.one_mul]
    _ = (R + Bᴴ * X * B)⁻¹ * Bᴴ * (Xhat - X) * dareClosedLoop A B R Xhat := by
          rw [hprod]
          simp only [S, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- Closed-loop quadratic form of $K(\widehat{X}, X)$ for `X, Xhat ∈ inDareDom B R`. -/
theorem darePairK_eq_closedLoop_quad (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {Xhat X : Matrix n n ℂ} (hR : R.IsHermitian) (hXhat : inDareDom B R Xhat)
    (hX : inDareDom B R X) :
    darePairK A B R Xhat X =
      ((Xhat - X) * dareClosedLoop A B R Xhat)ᴴ *
        (B * (R + Bᴴ * X * B)⁻¹ * Bᴴ) *
        ((Xhat - X) * dareClosedLoop A B R Xhat) := by
  obtain ⟨hX_her, hX_unit⟩ := inDareDom_iff.mp hX
  obtain ⟨hXhat_her, -⟩ := inDareDom_iff.mp hXhat
  let S : Matrix m m ℂ := R + Bᴴ * X * B
  have hS_her : S.IsHermitian := hR.add (Matrix.isHermitian_conjTranspose_mul_mul B hX_her)
  have hS_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hX_unit)
  have hdiff_her : (Xhat - X).IsHermitian := hXhat_her.sub hX_her
  rw [darePairK_def, dareQuadK_def, dareGain_sub_dareGain A hXhat hX]
  change (S⁻¹ * Bᴴ * (Xhat - X) * dareClosedLoop A B R Xhat)ᴴ * S *
    (S⁻¹ * Bᴴ * (Xhat - X) * dareClosedLoop A B R Xhat) = _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS_her.inv.eq,
    hdiff_her.eq]
  calc (dareClosedLoop A B R Xhat)ᴴ * ((Xhat - X) * (B * S⁻¹)) * S *
        (S⁻¹ * Bᴴ * (Xhat - X) * dareClosedLoop A B R Xhat)
      = (dareClosedLoop A B R Xhat)ᴴ * (Xhat - X) * B * S⁻¹ * (S * S⁻¹) * Bᴴ *
          (Xhat - X) * dareClosedLoop A B R Xhat := by simp only [Matrix.mul_assoc]
    _ = (dareClosedLoop A B R Xhat)ᴴ * (Xhat - X) * (B * S⁻¹ * Bᴴ) *
          ((Xhat - X) * dareClosedLoop A B R Xhat) := by
          rw [hS_inv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- **Lemma 2.1(i)**: for `R > 0`, `X ∈ inDareDom B R`, and
any `F : Matrix m n ℂ`, $X - \mathcal{R}(X) = \mathcal{S}_{A_F}(X) - H_F + K_F(X)$. -/
theorem lem2p1_i (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    (H : Matrix n n ℂ) (F : Matrix m n ℂ) {X : Matrix n n ℂ}
    (hR : R.PosDef) (hX : inDareDom B R X) :
    X - dareOp A B R H X =
      Matrix.hermitianSteinMap (dareFeedbackMat A B F) X - dareCostMat H R F +
        dareQuadK A B R F X := by
  obtain ⟨hX_her, hX_unit⟩ := inDareDom_iff.mp hX
  let S : Matrix m m ℂ := R + Bᴴ * X * B
  let FX : Matrix m n ℂ := dareGain A B R X
  have hS_her : S.IsHermitian :=
    hR.isHermitian.add (Matrix.isHermitian_conjTranspose_mul_mul B hX_her)
  have hS_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hX_unit)
  have hSFX : S * FX = Bᴴ * X * A := by
    dsimp [FX]; rw [dareGain_def]
    calc S * (S⁻¹ * Bᴴ * X * A) = (S * S⁻¹) * Bᴴ * X * A := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * X * A := by rw [hS_inv, Matrix.one_mul]
  have hFXhS : FXᴴ * S = Aᴴ * X * B := by
    calc FXᴴ * S = FXᴴ * Sᴴ := by rw [hS_her.eq]
      _ = (S * FX)ᴴ := (Matrix.conjTranspose_mul S FX).symm
      _ = (Bᴴ * X * A)ᴴ := by rw [hSFX]
      _ = Aᴴ * X * B := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hX_her.eq, Matrix.mul_assoc]
  have hFXhSFX : FXᴴ * S * FX = Aᴴ * X * B * S⁻¹ * Bᴴ * X * A := by
    rw [hFXhS]; dsimp [FX, S]; rw [dareGain_def]; simp only [Matrix.mul_assoc]
  have hK : dareQuadK A B R F X =
      Fᴴ * R * F + Fᴴ * Bᴴ * X * B * F - Fᴴ * Bᴴ * X * A - Aᴴ * X * B * F +
        Aᴴ * X * B * S⁻¹ * Bᴴ * X * A := by
    rw [dareQuadK_def]
    change (F - FX)ᴴ * S * (F - FX) = _
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    have h1 : Fᴴ * S * FX = Fᴴ * Bᴴ * X * A := by
      calc Fᴴ * S * FX = Fᴴ * (S * FX) := Matrix.mul_assoc _ _ _
        _ = Fᴴ * Bᴴ * X * A := by rw [hSFX]; simp only [Matrix.mul_assoc]
    have h3 : Fᴴ * S * F = Fᴴ * R * F + Fᴴ * Bᴴ * X * B * F := by
      dsimp [S]; rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
    rw [h1, hFXhSFX, hFXhS, h3]
    abel
  have hStein : Matrix.hermitianSteinMap (dareFeedbackMat A B F) X =
      X - Aᴴ * X * A + Aᴴ * X * B * F + Fᴴ * Bᴴ * X * A - Fᴴ * Bᴴ * X * B * F := by
    rw [Matrix.hermitianSteinMap_apply, dareFeedbackMat_def]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  rw [dareOp_eq_dareOpA A H hR hX, dareOpA_def, dareCostMat_def, hK, hStein]
  dsimp [S]
  abel

/-- **Lemma 2.1(ii)**. -/
theorem lem2p1_ii (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    (H Xhat : Matrix n n ℂ) {X : Matrix n n ℂ} (hR : R.PosDef) (hX : inDareDom B R X) :
    X - dareOp A B R H X =
        Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) X -
          dareClosedCost A B R H Xhat + darePairK A B R Xhat X ∧
      X - dareOp A B R H X =
        Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) X - H +
          (darePairK A B R Xhat X - darePairK A B R Xhat 0) := by
  have hReqB :
      X - dareOp A B R H X =
        Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) X -
          dareClosedCost A B R H Xhat + darePairK A B R Xhat X := by
    have h0 := lem2p1_i A H (dareGain A B R Xhat) hR hX
    rw [dareFeedbackMat_dareGain, ← darePairK_def, dareCostMat_def, ← dareClosedCost_def] at h0
    exact h0
  refine ⟨hReqB, ?_⟩
  rw [hReqB, dareClosedCost_eq_add_darePairK_zero]
  abel

/-- Exact difference identity $\mathcal{R}(Y) - \mathcal{R}(X) = T_Y^{\mathrm{H}} (Y - X) T_Y +
K(Y, X)$ for `X, Y ∈ inDareDom B R`. -/
theorem dareOp_sub_dareOp (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    (H : Matrix n n ℂ) {X Y : Matrix n n ℂ}
    (hR : R.PosDef) (hX : inDareDom B R X) (hY : inDareDom B R Y) :
    dareOp A B R H Y - dareOp A B R H X =
      (dareClosedLoop A B R Y)ᴴ * (Y - X) * dareClosedLoop A B R Y +
        darePairK A B R Y X := by
  have h1 := (lem2p1_ii A H Y hR hX).1
  have h2 := (lem2p1_ii A H Y hR hY).1
  rw [darePairK_self, add_zero, Matrix.hermitianSteinMap_apply] at h2
  rw [Matrix.hermitianSteinMap_apply] at h1
  have hdiff :
      dareOp A B R H Y - dareOp A B R H X =
        (Y - X) + (X - dareOp A B R H X) - (Y - dareOp A B R H Y) := by abel
  rw [hdiff, h1, h2, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Loewner order-preservation of `dareOp` on `inDareDom B R`. -/
theorem dareOp_mono (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    (H : Matrix n n ℂ) {X Y : Matrix n n ℂ} (hR : R.PosDef)
    (hX : inDareDom B R X) (hY : inDareDom B R Y)
    (hRX : (R + Bᴴ * X * B).PosSemidef) (hYX : (Y - X).PosSemidef) :
    (dareOp A B R H Y - dareOp A B R H X).PosSemidef := by
  rw [dareOp_sub_dareOp A H hR hX hY]
  exact (hYX.conjTranspose_mul_mul_same _).add (posSemidef_darePairK A B Y hRX)

/-- **Lemma 2.1(iii)**. -/
theorem lem2p1_iii (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    (H : Matrix n n ℂ) {Xhat X : Matrix n n ℂ}
    (hR : R.PosDef) (hX : inDareDom B R X) (hXhat : inDareDom B R Xhat) :
    Bᴴ * dareAuxU A B R Xhat = R * dareGain A B R Xhat ∧
      dareClosedCost A B R H Xhat =
        H + (dareAuxU A B R Xhat)ᴴ * dareG B R * dareAuxU A B R Xhat ∧
      (dareAuxU A B R Xhat - dareAuxU A B R X)ᴴ *
          (dareG B R + dareG B R * X * dareG B R) *
          (dareAuxU A B R Xhat - dareAuxU A B R X) =
        darePairK A B R Xhat X ∧
      X - dareOp A B R H X =
        Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) X -
          dareClosedCost A B R H Xhat +
          (dareAuxU A B R Xhat - dareAuxU A B R X)ᴴ *
            (dareG B R + dareG B R * X * dareG B R) *
            (dareAuxU A B R Xhat - dareAuxU A B R X) := by
  have hBU_hat : Bᴴ * dareAuxU A B R Xhat = R * dareGain A B R Xhat :=
    conjTranspose_mul_dareAuxU A hXhat
  have hBU_X : Bᴴ * dareAuxU A B R X = R * dareGain A B R X :=
    conjTranspose_mul_dareAuxU A hX
  have hR_left : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hR_right : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hF_hat : dareGain A B R Xhat = R⁻¹ * Bᴴ * dareAuxU A B R Xhat := by
    calc dareGain A B R Xhat = R⁻¹ * (R * dareGain A B R Xhat) := by
            rw [← Matrix.mul_assoc, hR_left, Matrix.one_mul]
      _ = R⁻¹ * Bᴴ * dareAuxU A B R Xhat := by rw [← hBU_hat, Matrix.mul_assoc]
  have hF_X : dareGain A B R X = R⁻¹ * Bᴴ * dareAuxU A B R X := by
    calc dareGain A B R X = R⁻¹ * (R * dareGain A B R X) := by
            rw [← Matrix.mul_assoc, hR_left, Matrix.one_mul]
      _ = R⁻¹ * Bᴴ * dareAuxU A B R X := by rw [← hBU_X, Matrix.mul_assoc]
  have hCost :
      dareClosedCost A B R H Xhat =
        H + (dareAuxU A B R Xhat)ᴴ * dareG B R * dareAuxU A B R Xhat := by
    rw [dareClosedCost_def, hF_hat]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hR.isHermitian.inv.eq]
    calc (dareAuxU A B R Xhat)ᴴ * (B * R⁻¹) * R * (R⁻¹ * Bᴴ * dareAuxU A B R Xhat)
        = (dareAuxU A B R Xhat)ᴴ * B * R⁻¹ * (R * R⁻¹) * Bᴴ * dareAuxU A B R Xhat := by
            simp only [Matrix.mul_assoc]
      _ = (dareAuxU A B R Xhat)ᴴ * dareG B R * dareAuxU A B R Xhat := by
            rw [hR_right, Matrix.mul_one, dareG_def]; simp only [Matrix.mul_assoc]
  have hPair :
      (dareAuxU A B R Xhat - dareAuxU A B R X)ᴴ *
          (dareG B R + dareG B R * X * dareG B R) *
          (dareAuxU A B R Xhat - dareAuxU A B R X) =
        darePairK A B R Xhat X := by
    let ΔU : Matrix n n ℂ := dareAuxU A B R Xhat - dareAuxU A B R X
    have hF_diff : dareGain A B R Xhat - dareGain A B R X = R⁻¹ * Bᴴ * ΔU := by
      rw [hF_hat, hF_X, ← Matrix.mul_sub]
    rw [darePairK_def, dareQuadK_def, hF_diff]
    change ΔUᴴ * (dareG B R + dareG B R * X * dareG B R) * ΔU =
      (R⁻¹ * Bᴴ * ΔU)ᴴ * (R + Bᴴ * X * B) * (R⁻¹ * Bᴴ * ΔU)
    have hmid :
        B * R⁻¹ * (R + Bᴴ * X * B) * R⁻¹ * Bᴴ =
          dareG B R + dareG B R * X * dareG B R := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      have h1 : B * R⁻¹ * R * R⁻¹ * Bᴴ = dareG B R := by
        calc B * R⁻¹ * R * R⁻¹ * Bᴴ = B * (R⁻¹ * R) * R⁻¹ * Bᴴ := by simp only [Matrix.mul_assoc]
          _ = dareG B R := by rw [hR_left, Matrix.mul_one, dareG_def]
      have h2 : B * R⁻¹ * (Bᴴ * X * B) * R⁻¹ * Bᴴ = dareG B R * X * dareG B R := by
        rw [dareG_def]; simp only [Matrix.mul_assoc]
      rw [h1, h2]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hR.isHermitian.inv.eq]
    calc ΔUᴴ * (dareG B R + dareG B R * X * dareG B R) * ΔU
        = ΔUᴴ * (B * R⁻¹ * (R + Bᴴ * X * B) * R⁻¹ * Bᴴ) * ΔU := by rw [hmid]
      _ = ΔUᴴ * (B * R⁻¹) * (R + Bᴴ * X * B) * (R⁻¹ * Bᴴ * ΔU) := by
            simp only [Matrix.mul_assoc]
  refine ⟨hBU_hat, hCost, hPair, ?_⟩
  rw [hPair]
  exact (lem2p1_ii A H Xhat hR hX).1

/-- Reformulation `(2.4a)`:
$\mathcal{S}_{T_{\widehat{X}}}(\widehat{X}) = \widehat{X} - \mathcal{R}(\widehat{X}) + H +
K(\widehat{X}, 0)$. -/
theorem stein_closedLoop_self (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    (H : Matrix n n ℂ) {Xhat : Matrix n n ℂ} (hR : R.PosDef) (hXhat : inDareDom B R Xhat) :
    Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) Xhat =
      Xhat - dareOp A B R H Xhat + H + darePairK A B R Xhat 0 := by
  have hK := (lem2p1_ii A H Xhat hR hXhat).2
  rw [darePairK_self, zero_sub] at hK
  calc Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) Xhat
      = (Xhat - dareOp A B R H Xhat) + H + darePairK A B R Xhat 0 := by rw [hK]; abel
    _ = Xhat - dareOp A B R H Xhat + H + darePairK A B R Xhat 0 := by abel

/-- Reformulation `(2.4b)`: for `X ∈ dareSolSet A B R H`,
$\mathcal{S}_{T_{\widehat{X}}}(X) = H + (K(\widehat{X}, 0) - K(\widehat{X}, X))$. -/
theorem stein_closedLoop_of_mem_dareSolSet (A : Matrix n n ℂ) {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H : Matrix n n ℂ} (Xhat : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hR : R.PosDef) (hX : X ∈ dareSolSet A B R H) :
    Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) X =
      H + (darePairK A B R Xhat 0 - darePairK A B R Xhat X) := by
  obtain ⟨hX_dom, hX_eq⟩ := mem_dareSolSet_iff.mp hX
  have hK := (lem2p1_ii A H Xhat hR hX_dom).2
  rw [← hX_eq, sub_self] at hK
  calc Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) X
      = Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) X -
          (Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) X - H +
            (darePairK A B R Xhat X - darePairK A B R Xhat 0)) := by rw [← hK, sub_zero]
    _ = H + (darePairK A B R Xhat 0 - darePairK A B R Xhat X) := by abel

/-- Reformulation `(2.4c)`: for `X ∈ dareSolSet A B R H`,
$\mathcal{S}_{T_X}(X) = H + K(X, 0)$. -/
theorem stein_closedLoop_self_of_mem_dareSolSet (A : Matrix n n ℂ) {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H X : Matrix n n ℂ} (hR : R.PosDef) (hX : X ∈ dareSolSet A B R H) :
    Matrix.hermitianSteinMap (dareClosedLoop A B R X) X = H + darePairK A B R X 0 := by
  simpa only [darePairK_self, sub_zero] using stein_closedLoop_of_mem_dareSolSet A X hR hX

/-- Equivalent Stein characterization `(2.6)` of `dareSolSet`. -/
theorem dareSolSet_eq_steinFixedSet (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    (H : Matrix n n ℂ) {X : Matrix n n ℂ} (hR : R.PosDef) :
    X ∈ dareSolSet A B R H ↔
      inDareDom B R X ∧
        Matrix.hermitianSteinMap (dareClosedLoop A B R X) X = H + darePairK A B R X 0 := by
  refine ⟨fun hX ↦ ⟨(mem_dareSolSet_iff.mp hX).1, stein_closedLoop_self_of_mem_dareSolSet A hR hX⟩,
    ?_⟩
  rintro ⟨hdom, hstein⟩
  rw [mem_dareSolSet_iff]
  refine ⟨hdom, sub_eq_zero.mp ?_⟩
  have hK2 := stein_closedLoop_self A H hR hdom
  calc X - dareOp A B R H X
      = (X - dareOp A B R H X + H + darePairK A B R X 0) -
          (H + darePairK A B R X 0) := by abel
    _ = 0 := by rw [← hK2, hstein, sub_self]

/-- **Lemma 2.2(i)**: if `X, Xhat ∈ dareSolSet A B R H`, then
`Xhat - X ∈ steinDiffSolSet A B R Xhat X`. -/
theorem lem2p7_i (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H Xhat X : Matrix n n ℂ} (hR : R.PosDef)
    (hX : X ∈ dareSolSet A B R H) (hXhat : Xhat ∈ dareSolSet A B R H) :
    Xhat - X ∈ steinDiffSolSet A B R Xhat X := by
  rw [mem_steinDiffSolSet_iff]
  refine ⟨(inDareDom_iff.mp (mem_dareSolSet_iff.mp hXhat).1).1.sub
    (inDareDom_iff.mp (mem_dareSolSet_iff.mp hX).1).1, ?_⟩
  rw [map_sub, stein_closedLoop_self_of_mem_dareSolSet A hR hXhat,
    stein_closedLoop_of_mem_dareSolSet A Xhat hR hX]
  abel

/-- **Lemma 2.2(ii)**: if `X ∈ dareSolSet A B R H`, `Xhat ∈ inDareDom B R`, and
`Xhat - X ∈ steinDiffSolSet A B R Xhat X`, then `Xhat ∈ dareSolSet A B R H`. -/
theorem lem2p7_ii (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H Xhat X : Matrix n n ℂ} (hR : R.PosDef)
    (hX : X ∈ dareSolSet A B R H) (hXhat_dom : inDareDom B R Xhat)
    (hdiff : Xhat - X ∈ steinDiffSolSet A B R Xhat X) :
    Xhat ∈ dareSolSet A B R H := by
  rw [dareSolSet_eq_steinFixedSet A H hR]
  refine ⟨hXhat_dom, ?_⟩
  have hadd : Xhat = X + (Xhat - X) := by abel
  calc Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) Xhat
      = Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) (X + (Xhat - X)) := by rw [← hadd]
    _ = Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) X +
          Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) (Xhat - X) := map_add _ _ _
    _ = H + darePairK A B R Xhat 0 := by
          rw [stein_closedLoop_of_mem_dareSolSet A Xhat hR hX,
            (mem_steinDiffSolSet_iff.mp hdiff).2]
          abel

/-- **Lemma 2.2(iii)**: if `Xhat ∈ dareSolSet A B R H`, `X ∈ inDareDom B R`,
and `Xhat - X ∈ steinDiffSolSet A B R Xhat X`, then `X ∈ dareSolSet A B R H`. -/
theorem lem2p7_iii (A : Matrix n n ℂ) {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H Xhat X : Matrix n n ℂ} (hR : R.PosDef)
    (hXhat : Xhat ∈ dareSolSet A B R H) (hX_dom : inDareDom B R X)
    (hdiff : Xhat - X ∈ steinDiffSolSet A B R Xhat X) :
    X ∈ dareSolSet A B R H := by
  rw [mem_dareSolSet_iff]
  refine ⟨hX_dom, sub_eq_zero.mp ?_⟩
  have hsub : X = Xhat - (Xhat - X) := by abel
  have hSX :
      Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) X =
        H + darePairK A B R Xhat 0 - darePairK A B R Xhat X := by
    calc Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) X
        = Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) (Xhat - (Xhat - X)) := by
            rw [← hsub]
      _ = Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) Xhat -
            Matrix.hermitianSteinMap (dareClosedLoop A B R Xhat) (Xhat - X) := map_sub _ _ _
      _ = H + darePairK A B R Xhat 0 - darePairK A B R Xhat X := by
            rw [stein_closedLoop_self_of_mem_dareSolSet A hR hXhat,
              (mem_steinDiffSolSet_iff.mp hdiff).2]
  have hK := (lem2p1_ii A H Xhat hR hX_dom).2
  rw [hSX] at hK
  rw [hK]
  abel

end RiccatiSteinIdentities

section DareMapMono

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Loewner order-preservation of `dareMap` on the positive semidefinite cone. -/
theorem dareMap_mono (A : Matrix n n ℂ) {G : Matrix n n ℂ} (H : Matrix n n ℂ)
    {X Y : Matrix n n ℂ} (hG : G.PosSemidef) (hX : X.PosSemidef)
    (hYX : (Y - X).PosSemidef) :
    (dareMap A G H Y - dareMap A G H X).PosSemidef := by
  have hY : Y.PosSemidef := add_sub_cancel X Y ▸ hX.add hYX
  obtain ⟨L, hGL⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG
  have hG_eq : G = dareG Lᴴ (1 : Matrix n n ℂ) := by
    rw [dareG_one_right, Matrix.conjTranspose_conjTranspose, hGL]
  rw [hG_eq, ← dareOp_def, ← dareOp_def]
  exact dareOp_mono A H Matrix.PosDef.one
    (inDareDom_of_posSemidef Matrix.PosDef.one Lᴴ hX)
    (inDareDom_of_posSemidef Matrix.PosDef.one Lᴴ hY)
    (posDef_add_conj_of_posSemidef Matrix.PosDef.one Lᴴ hX).posSemidef hYX

end DareMapMono

end Papers.arxiv_2111_08923
