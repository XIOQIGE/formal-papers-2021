module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandan Kumar Sheemar, Symeon Chatzinotas,
   Dirk Slock, Eva Lagunas, Jorge Querol, "Parallel and Distributed Hybrid Beamforming for
   Multicell Millimeter Wave MIMO Full Duplex", arXiv:2112.02335 (v11),
   https://arxiv.org/abs/2112.02335. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02335.LagrangianDefs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Vec
public import PaperLib.Analysis.Matrix.Fischer
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Optimal Digital Beamforming, Vectorized Analog Beamforming, and Analog Combining

This module formalizes Section IV-A/B/C and Appendices A/B of `arXiv:2112.02335v11`
(`main.tex`):
1. **Digital beamforming** (`\label{Largrangian_min}` lines 617–623, `\label{kkt_uplink}` and
   `\label{kkt_downlink}` lines 650–659, Theorem 1 `\label{digital_BF_solution}` with
   `\label{digital_solution_DL}` and `\label{digital_solution_UL}` lines 663–677, Appendix A
   `\label{AP.1}` lines 1521–1553): Cholesky whitening `A₂ = Rᴴ R`, top-`d` GDE directions with
   guarded water-filling `optStreamPower`, global optimality over rectangular `V`, generalized
   eigenvector and weighted KKT identities, column-norm factorization, UL/DL specializations,
   direct optimality for `minorizedLagrangian`, and unweighted KKT counterexample.
2. **Vectorized analog beamforming** (`\label{analog_BF_resated}` lines 688–692,
   `\label{kkt_analog_beamformer}` lines 694–698, Theorem 2 `\label{analog_BF_solution}` and
   `\label{analog_BF}` lines 700–710, reworded in v11 to refer to `\eqref{analog_BF_resated}`,
   Appendix B `\label{AP.2}` lines 1600–1613): repaired bilateral KKT, push-through identity,
   Kronecker equivalence, single-RF optimality, and counterexamples to cyclic inversion order and
   dominant-GDE stationarity on `M_b = M_RF = d = 2`.
3. **Analog combining** (`\label{combiner_opt}` lines 735–739, `\label{analog_combiner}`
   lines 749–751): antenna-level combiner objective, `cellULWSR` match at `β_b = 0`, single-pencil
   and single-user GDE optimality, and counterexamples to full-rank concavity and multi-user GDE
   optimality (`U_b = 3`).
-/

public section

namespace Papers.arxiv_2112_02335

open Matrix BigOperators
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### 1. Shared linear-algebra and scalar water-filling helpers -/

/-- Guarded 1D water-filling stream power `max 0 (w - μ⁻¹)` for `μ > 0` (and `0` otherwise). -/
noncomputable def optStreamPower (w μ : ℝ) : ℝ := if 0 < μ then max 0 (w - μ⁻¹) else 0

theorem optStreamPower_def (w μ : ℝ) :
    optStreamPower w μ = if 0 < μ then max 0 (w - μ⁻¹) else 0 := by rfl

/-- `optStreamPower` is non-negative for all `w` and `μ`. -/
theorem optStreamPower_nonneg (w μ : ℝ) : 0 ≤ optStreamPower w μ := by
  rw [optStreamPower_def]; split_ifs; exacts [le_max_left 0 _, le_rfl]

/-- Scalar 1D optimality: for `w ≥ 0`, `μ ≥ 0`, `p ≥ 0`, `optStreamPower w μ` maximizes
`p ↦ w * log (1 + μ * p) - p`. -/
theorem scalar_waterfilling_le {w μ p : ℝ} (hw : 0 ≤ w) (hμ : 0 ≤ μ) (hp : 0 ≤ p) :
    w * Real.log (1 + μ * p) - p ≤
      w * Real.log (1 + μ * optStreamPower w μ) - optStreamPower w μ := by
  rw [optStreamPower_def]; rcases hμ.eq_or_lt with rfl | hμpos
  · simp [hp]
  · simp only [hμpos, ↓reduceIte]
    have h1p : 0 < 1 + μ * p := by nlinarith
    by_cases hact : w ≤ μ⁻¹
    · rw [max_eq_left (by linarith), mul_zero, add_zero, Real.log_one, mul_zero, sub_zero]
      have hwm : w * μ ≤ 1 := by
        simpa [inv_mul_cancel₀ hμpos.ne'] using mul_le_mul_of_nonneg_right hact hμpos.le
      nlinarith [Real.log_le_sub_one_of_pos h1p]
    · push Not at hact; rw [max_eq_right (by linarith)]
      have hwmpos : 0 < w * μ :=
        lt_trans zero_lt_one (by simpa [inv_mul_cancel₀ hμpos.ne'] using
          mul_lt_mul_of_pos_right hact hμpos)
      have hlog := mul_le_mul_of_nonneg_left
        (Real.log_div h1p.ne' hwmpos.ne' ▸ Real.log_le_sub_one_of_pos (div_pos h1p hwmpos)) hw
      have hwpos : 0 < w := lt_trans (inv_pos.mpr hμpos) hact
      have hwmul : w * ((1 + μ * p) / (w * μ) - 1) = p - (w - μ⁻¹) := by
        field_simp [hμpos.ne', hwpos.ne']; ring
      rw [show 1 + μ * (w - μ⁻¹) = w * μ by field_simp [hμpos.ne']; ring]; linarith

private lemma diagonal_ofReal_conjTranspose {n : Type*} [DecidableEq n] (f : n → ℝ) :
    (Matrix.diagonal fun i ↦ (f i : ℂ))ᴴ = Matrix.diagonal fun i ↦ (f i : ℂ) := by
  ext i j; by_cases h : i = j <;> simp [h, Ne.symm]

private lemma exists_isometric_factor {m d : ℕ} (hd : d ≤ m) (X : Matrix (Fin m) (Fin d) ℂ) :
    ∃ (Q : Matrix (Fin m) (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ),
      Qᴴ * Q = 1 ∧ X = Q * B := by
  let e : Fin d ⊕ Fin (m - d) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))
  obtain ⟨W, V, σ, _, hX'⟩ := Matrix.exists_unitary_tall_svd (X.submatrix e id)
  let Q : Matrix (Fin m) (Fin d) ℂ := W.1.submatrix e.symm Sum.inl
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i : Fin d ↦ (σ i : ℂ)
  have hQD : (W.1 * Matrix.fromRows D 0).submatrix e.symm id = Q * D := by
    ext i k; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Q]
  refine ⟨Q, D * V.1ᴴ, ?_, ?_⟩
  · ext i j
    have hE := congr_arg (fun M ↦ M (Sum.inl i) (Sum.inl j)) (Matrix.mem_unitaryGroup_iff'.mp W.2)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Sum.inl.injEq] at hE ⊢
    rw [← hE]; exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  · ext i j
    have hE := congr_arg (fun M ↦ M (e.symm i) j) hX'
    have hEntry := congr_arg (fun M ↦ (M * V.1ᴴ) i j) hQD
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, e.apply_symm_apply] at hE hEntry
    rw [hE, ← Matrix.mul_assoc]; exact hEntry

private lemma det_one_add_conjTranspose_mul_self {d : Type*} [Fintype d] [DecidableEq d]
    (Y : Matrix d d ℂ) : (1 + Yᴴ * Y).det = (1 + Y * Yᴴ).det := by
  exact Matrix.det_one_add_mul_comm Yᴴ Y

private noncomputable def eigenPerm (m : ℕ) : Fin m ≃ Fin m :=
  (finCongr (Fintype.card_fin m).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))

private noncomputable def sortedEigenvalues {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (i : Fin m) : ℝ :=
  hM.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)

private noncomputable def sortedUnitary {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) : Matrix (Fin m) (Fin m) ℂ :=
  hM.eigenvectorUnitary.1.submatrix id (eigenPerm m)

private lemma eigenvalues_eigenPerm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (i : Fin m) : hM.eigenvalues (eigenPerm m i) = sortedEigenvalues hM i := by
  simp [eigenPerm, sortedEigenvalues, Matrix.IsHermitian.eigenvalues]

private lemma sortedUnitary_conjTranspose_mul_self {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) : (sortedUnitary hM)ᴴ * sortedUnitary hM = 1 := by
  ext i j
  simpa [sortedUnitary, Matrix.mul_apply, Matrix.one_apply, (eigenPerm m).injective.eq_iff] using
    congr_arg (fun X ↦ X (eigenPerm m i) (eigenPerm m j))
      (Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2)

private lemma sortedUnitary_mul_conjTranspose {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) : sortedUnitary hM * (sortedUnitary hM)ᴴ = 1 := by
  ext i j
  have h := congr_arg (fun X ↦ X i j) (Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h ⊢
  rw [← h]; exact Fintype.sum_equiv (eigenPerm m) _ _ fun _ ↦ rfl

private lemma sortedUnitary_spectral {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) :
    M = sortedUnitary hM * Matrix.diagonal (fun i ↦ (sortedEigenvalues hM i : ℂ)) *
      (sortedUnitary hM)ᴴ := by
  have hspec : M = hM.eigenvectorUnitary.1 *
      Matrix.diagonal (fun i : Fin m ↦ (hM.eigenvalues i : ℂ)) * hM.eigenvectorUnitary.1ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hM.spectral_theorem
  ext i j; conv_lhs => rw [hspec]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  exact (Fintype.sum_equiv (eigenPerm m) _ _ fun r ↦ by
    simp [sortedUnitary, eigenvalues_eigenPerm]).symm

private lemma sortedEigenvalues_conjTranspose_mul_mul_le {m d : ℕ} (hd : d ≤ m)
    {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian)
    {Q : Matrix (Fin m) (Fin d) ℂ} (hQ : Qᴴ * Q = 1) (r : Fin d) :
    sortedEigenvalues (Matrix.isHermitian_conjTranspose_mul_mul Q hM) r ≤
      sortedEigenvalues hM (Fin.castLE hd r) := by
  have hle := (Matrix.Interlaces.conjTranspose_mul_mul hM hQ).eigenvaluesInc_le
    (Fin.cast (Fintype.card_fin d).symm r).rev
  rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev,
    Matrix.IsHermitian.eigenvaluesInc_def] at hle
  refine hle.trans_eq ?_; dsimp only [sortedEigenvalues]
  congr 1; ext; simp only [Fin.val_rev, Fin.val_cast, Fin.val_castLE, Fintype.card_fin]; omega

private lemma logReDet_one_add_diagSqrt_le {d : ℕ} {ν : Fin d → ℝ} (hν : ∀ r, 0 ≤ ν r)
    {D : Matrix (Fin d) (Fin d) ℂ} (hD : D.PosSemidef) :
    logReDet (1 + Matrix.diagonal (fun r ↦ (Real.sqrt (ν r) : ℂ)) * D *
      Matrix.diagonal (fun r ↦ (Real.sqrt (ν r) : ℂ))) ≤
      ∑ r : Fin d, Real.log (1 + ν r * (D r r).re) := by
  let S : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun r ↦ (Real.sqrt (ν r) : ℂ)
  have hSh : Sᴴ = S := diagonal_ofReal_conjTranspose _
  have hMpd : (1 + S * D * S).PosDef := Matrix.PosDef.one.add_posSemidef
    (by nth_rw 2 [← hSh]; exact hD.mul_mul_conjTranspose_same S)
  have hhad := hMpd.posSemidef.det_le_prod_diag_of_fischer
  have hdiag : ∀ r : Fin d, (1 + S * D * S) r r = ((1 + ν r * (D r r).re : ℝ) : ℂ) := fun r ↦ by
    have hDr : D r r = ((D r r).re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (hD.diag_nonneg (i := r))).2])
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, hDr]
    change (1 : ℂ) + (Real.sqrt (ν r) : ℂ) * ((D r r).re : ℂ) * (Real.sqrt (ν r) : ℂ) = _
    norm_cast; rw [mul_assoc, mul_comm (D r r).re, ← mul_assoc, Real.mul_self_sqrt (hν r)]
  rw [show ∏ r : Fin d, (1 + S * D * S) r r = ((∏ r : Fin d, (1 + ν r * (D r r).re) : ℝ) : ℂ) by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun r _ ↦ hdiag r] at hhad
  have hre_le : (1 + S * D * S).det.re ≤ ∏ r : Fin d, (1 + ν r * (D r r).re) := by
    have h := (Complex.le_def.mp hhad).1; rwa [Complex.ofReal_re] at h
  rw [logReDet_def]
  exact (Real.log_le_log (det_eq_coe_re_and_pos_of_posDef hMpd).2 hre_le).trans_eq
    (Real.log_prod fun r _ ↦
      (by nlinarith [hν r, (Complex.nonneg_iff.mp (hD.diag_nonneg (i := r))).1] :
        0 < 1 + ν r * (D r r).re).ne')

/-! ### 2. Optimal digital beamforming -/

/-- Digital beamforming Lagrangian objective `w * log det(I + Vᴴ A₁ V) - Re Tr(Vᴴ A₂ V)`. -/
noncomputable def digitalBeamObj {m d : ℕ} (w : ℝ)
    (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin m) (Fin d) ℂ) : ℝ :=
  w * logReDet (1 + Vᴴ * A₁ * V) - reTrace (Vᴴ * A₂ * V)

theorem digitalBeamObj_def {m d : ℕ} (w : ℝ)
    (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin m) (Fin d) ℂ) :
    digitalBeamObj w A₁ A₂ V = w * logReDet (1 + Vᴴ * A₁ * V) - reTrace (Vᴴ * A₂ * V) := by rfl

/-- Cholesky-whitened signal matrix `(R⁻¹)ᴴ A₁ R⁻¹` where `A₂ = Rᴴ R` (`L = Rᴴ`). -/
noncomputable def whitenedSignalMatrix {m : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℂ)
    {A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₂ : A₂.PosDef) : Matrix (Fin m) (Fin m) ℂ :=
  (hA₂.choleskyUpper⁻¹)ᴴ * A₁ * hA₂.choleskyUpper⁻¹

theorem whitenedSignalMatrix_def {m : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℂ)
    {A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₂ : A₂.PosDef) :
    whitenedSignalMatrix A₁ hA₂ = (hA₂.choleskyUpper⁻¹)ᴴ * A₁ * hA₂.choleskyUpper⁻¹ := by rfl

/-- `whitenedSignalMatrix A₁ hA₂` is positive semidefinite when `A₁` is positive semidefinite. -/
theorem posSemidef_whitenedSignalMatrix {m : ℕ} {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) : (whitenedSignalMatrix A₁ hA₂).PosSemidef :=
  hA₁.conjTranspose_mul_mul_same hA₂.choleskyUpper⁻¹

private lemma conjTranspose_mul_cholesky {m d : ℕ} {A₂ : Matrix (Fin m) (Fin m) ℂ}
    (hA₂ : A₂.PosDef) (X : Matrix (Fin m) (Fin d) ℂ) :
    Xᴴ * A₂ * X = (hA₂.choleskyUpper * X)ᴴ * (hA₂.choleskyUpper * X) := by
  conv_lhs => rw [← hA₂.conjTranspose_choleskyUpper_mul_self]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma conjTranspose_mul_whitened {m d : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℂ)
    {A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₂ : A₂.PosDef) (X : Matrix (Fin m) (Fin d) ℂ) :
    Xᴴ * A₁ * X =
      (hA₂.choleskyUpper * X)ᴴ * whitenedSignalMatrix A₁ hA₂ * (hA₂.choleskyUpper * X) := by
  let R := hA₂.choleskyUpper
  have hR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hA₂.isUnit_choleskyUpper
  have hRh : IsUnit Rᴴ.det := by rwa [Matrix.det_conjTranspose, isUnit_star]
  have hmid : Rᴴ * whitenedSignalMatrix A₁ hA₂ * R = A₁ := by
    rw [whitenedSignalMatrix_def, Matrix.conjTranspose_nonsing_inv,
      show Rᴴ * (Rᴴ⁻¹ * A₁ * R⁻¹) * R = (Rᴴ * Rᴴ⁻¹) * A₁ * (R⁻¹ * R) by
        simp only [R, Matrix.mul_assoc],
      Matrix.mul_nonsing_inv Rᴴ hRh, Matrix.nonsing_inv_mul R hR, Matrix.one_mul, Matrix.mul_one]
  conv_lhs => rw [← hmid]
  simp only [R, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Descending generalized eigenvalues of `(A₁, A₂)` ordered from largest to smallest. -/
noncomputable def generalizedEigenvalues {m : ℕ} {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) (i : Fin m) : ℝ :=
  sortedEigenvalues (posSemidef_whitenedSignalMatrix hA₁ hA₂).isHermitian i

theorem generalizedEigenvalues_def {m : ℕ} {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) (i : Fin m) :
    generalizedEigenvalues hA₁ hA₂ i =
      (posSemidef_whitenedSignalMatrix hA₁ hA₂).isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm i) := by rfl

/-- Generalized eigenvalues of `(A₁, A₂)` are non-negative. -/
theorem generalizedEigenvalues_nonneg {m : ℕ} {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) (i : Fin m) :
    0 ≤ generalizedEigenvalues hA₁ hA₂ i := by
  dsimp only [generalizedEigenvalues]; rw [← eigenvalues_eigenPerm]
  exact (posSemidef_whitenedSignalMatrix hA₁ hA₂).eigenvalues_nonneg _

/-- `generalizedEigenvalues` is sorted in descending order (`Antitone`). -/
theorem generalizedEigenvalues_antitone {m : ℕ} {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) : Antitone (generalizedEigenvalues hA₁ hA₂) :=
  fun _ _ hij ↦ (posSemidef_whitenedSignalMatrix hA₁ hA₂).isHermitian.eigenvalues₀_antitone
    (by simpa using hij)

/-- Top-`d` generalized dominant eigenvector matrix `D_d(A₁, A₂)` with `Dᴴ A₂ D = I`. -/
noncomputable def gdeDirections {m d : ℕ} (hd : d ≤ m) {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) : Matrix (Fin m) (Fin d) ℂ :=
  hA₂.choleskyUpper⁻¹ *
    (sortedUnitary (posSemidef_whitenedSignalMatrix hA₁ hA₂).isHermitian).submatrix
      id (Fin.castLE hd)

/-- Optimal digital beamformer `V* = D_d(A₁, A₂) * diag(√p*)` with water-filling amplitudes. -/
noncomputable def optDigitalBeamformer {m d : ℕ} (hd : d ≤ m) (w : ℝ)
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) :
    Matrix (Fin m) (Fin d) ℂ :=
  gdeDirections hd hA₁ hA₂ * Matrix.diagonal fun r : Fin d ↦
    (Real.sqrt (optStreamPower w (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r))) : ℂ)

theorem optDigitalBeamformer_def {m d : ℕ} (hd : d ≤ m) (w : ℝ)
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) :
    optDigitalBeamformer hd w hA₁ hA₂ =
      gdeDirections hd hA₁ hA₂ * Matrix.diagonal fun r : Fin d ↦
        (Real.sqrt (optStreamPower w (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r))) : ℂ) := by
  rfl

private lemma gdeDirections_gram_A₂ {m d : ℕ} (hd : d ≤ m) {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) :
    (gdeDirections hd hA₁ hA₂)ᴴ * A₂ * gdeDirections hd hA₁ hA₂ = 1 := by
  have hR : IsUnit hA₂.choleskyUpper.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA₂.isUnit_choleskyUpper
  let hMw := (posSemidef_whitenedSignalMatrix hA₁ hA₂).isHermitian
  rw [conjTranspose_mul_cholesky hA₂]
  dsimp only [gdeDirections]
  rw [← Matrix.mul_assoc hA₂.choleskyUpper, Matrix.mul_nonsing_inv _ hR, Matrix.one_mul]
  ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_arg (fun M ↦ M (Fin.castLE hd i) (Fin.castLE hd j))
      (sortedUnitary_conjTranspose_mul_self hMw)

/-- Generalized eigenvector equation `A₁ * D_d = A₂ * D_d * diag(μ_{1..d})`. -/
theorem gdeDirections_generalized_eigen {m d : ℕ} (hd : d ≤ m)
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) :
    A₁ * gdeDirections hd hA₁ hA₂ =
      A₂ * gdeDirections hd hA₁ hA₂ *
        Matrix.diagonal fun r : Fin d ↦ (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r) : ℂ) := by
  let R := hA₂.choleskyUpper
  have hR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hA₂.isUnit_choleskyUpper
  have hRh : IsUnit Rᴴ.det := by rwa [Matrix.det_conjTranspose, isUnit_star]
  let hMw := (posSemidef_whitenedSignalMatrix hA₁ hA₂).isHermitian
  let U := sortedUnitary hMw
  let Ud := U.submatrix id (Fin.castLE hd)
  have hMwU : whitenedSignalMatrix A₁ hA₂ * U =
      U * Matrix.diagonal (fun i : Fin m ↦ (sortedEigenvalues hMw i : ℂ)) := by
    conv_lhs => rw [sortedUnitary_spectral hMw]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, sortedUnitary_conjTranspose_mul_self hMw,
      Matrix.mul_one]
  have hMwUd : whitenedSignalMatrix A₁ hA₂ * Ud =
      Ud * Matrix.diagonal fun r : Fin d ↦ (sortedEigenvalues hMw (Fin.castLE hd r) : ℂ) := by
    ext i r
    have h := congr_arg (fun M ↦ M i (Fin.castLE hd r)) hMwU
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
    rw [Matrix.mul_apply, Matrix.mul_diagonal]; exact h
  have hA₁R : A₁ * R⁻¹ = Rᴴ * whitenedSignalMatrix A₁ hA₂ := by
    rw [whitenedSignalMatrix_def, Matrix.conjTranspose_nonsing_inv,
      show Rᴴ * (Rᴴ⁻¹ * A₁ * R⁻¹) = (Rᴴ * Rᴴ⁻¹) * (A₁ * R⁻¹) by simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv Rᴴ hRh, Matrix.one_mul]
  have hA₂R : A₂ * R⁻¹ = Rᴴ := by
    rw [← hA₂.conjTranspose_choleskyUpper_mul_self, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R hR, Matrix.mul_one]
  change A₁ * (R⁻¹ * Ud) = A₂ * (R⁻¹ * Ud) * _
  rw [← Matrix.mul_assoc, hA₁R, Matrix.mul_assoc, hMwUd, ← Matrix.mul_assoc A₂ R⁻¹, hA₂R,
    Matrix.mul_assoc]; rfl

/-- Generalized eigenvector identity `A₁ * V* = A₂ * V* * diag(μ_{1..d})`. -/
theorem optDigitalBeamformer_generalized_eigen {m d : ℕ} (hd : d ≤ m) (w : ℝ)
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) :
    A₁ * optDigitalBeamformer hd w hA₁ hA₂ =
      A₂ * optDigitalBeamformer hd w hA₁ hA₂ *
        Matrix.diagonal fun r : Fin d ↦ (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r) : ℂ) := by
  let Dg := gdeDirections hd hA₁ hA₂
  let Dm : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun r ↦ (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r) : ℂ)
  let Dp : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun r ↦
    (Real.sqrt (optStreamPower w (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r))) : ℂ)
  have hcomm : Dm * Dp = Dp * Dm := by
    simp only [Dm, Dp, Matrix.diagonal_mul_diagonal]; congr 1; ext r; ring
  change A₁ * (Dg * Dp) = A₂ * (Dg * Dp) * Dm
  rw [← Matrix.mul_assoc, gdeDirections_generalized_eigen hd hA₁ hA₂]
  change A₂ * Dg * Dm * Dp = A₂ * (Dg * Dp) * Dm
  rw [Matrix.mul_assoc (A₂ * Dg), hcomm]; simp only [Matrix.mul_assoc]

private lemma optDigitalBeamformer_gram_A₁ {m d : ℕ} (hd : d ≤ m) (w : ℝ)
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) :
    (optDigitalBeamformer hd w hA₁ hA₂)ᴴ * A₁ * optDigitalBeamformer hd w hA₁ hA₂ =
      Matrix.diagonal fun r : Fin d ↦
        ((generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r) *
          optStreamPower w (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r)) : ℝ) : ℂ) := by
  let Dg := gdeDirections hd hA₁ hA₂
  let p : Fin d → ℝ := fun r ↦ optStreamPower w (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r))
  let P : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun r ↦ (Real.sqrt (p r) : ℂ)
  have hDgA₁ : Dgᴴ * A₁ * Dg =
      Matrix.diagonal fun r ↦ (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r) : ℂ) := by
    rw [Matrix.mul_assoc, gdeDirections_generalized_eigen hd hA₁ hA₂]
    change Dgᴴ * (A₂ * Dg * _) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gdeDirections_gram_A₂ hd hA₁ hA₂, Matrix.one_mul]
  change (Dg * P)ᴴ * A₁ * (Dg * P) = _
  rw [show (Dg * P)ᴴ * A₁ * (Dg * P) = P * (Dgᴴ * A₁ * Dg) * P by
    simp only [P, Matrix.conjTranspose_mul, diagonal_ofReal_conjTranspose, Matrix.mul_assoc], hDgA₁]
  simp only [P, Matrix.diagonal_mul_diagonal]; congr 1; ext r; norm_cast
  rw [mul_assoc, mul_comm (generalizedEigenvalues hA₁ hA₂ _), ← mul_assoc,
    Real.mul_self_sqrt (optStreamPower_nonneg _ _), mul_comm]

private lemma optDigitalBeamformer_gram_A₂ {m d : ℕ} (hd : d ≤ m) (w : ℝ)
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) :
    (optDigitalBeamformer hd w hA₁ hA₂)ᴴ * A₂ * optDigitalBeamformer hd w hA₁ hA₂ =
      Matrix.diagonal fun r : Fin d ↦
        ((optStreamPower w (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r)) : ℝ) : ℂ) := by
  let p : Fin d → ℝ := fun r ↦ optStreamPower w (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r))
  let P : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun r ↦ (Real.sqrt (p r) : ℂ)
  rw [optDigitalBeamformer_def]
  change (gdeDirections hd hA₁ hA₂ * P)ᴴ * A₂ * (gdeDirections hd hA₁ hA₂ * P) = _
  have hPh : Pᴴ = P := diagonal_ofReal_conjTranspose _
  rw [show (gdeDirections hd hA₁ hA₂ * P)ᴴ * A₂ * (gdeDirections hd hA₁ hA₂ * P) =
      P * ((gdeDirections hd hA₁ hA₂)ᴴ * A₂ * gdeDirections hd hA₁ hA₂) * P by
    simp only [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc],
    gdeDirections_gram_A₂ hd hA₁ hA₂, Matrix.mul_one]
  dsimp only [P]; rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext r; norm_cast; exact Real.mul_self_sqrt (optStreamPower_nonneg _ _)

/-- Closed-form value of `digitalBeamObj` at `optDigitalBeamformer`. -/
theorem digitalBeamObj_optDigitalBeamformer {m d : ℕ} (hd : d ≤ m) (w : ℝ)
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) :
    digitalBeamObj w A₁ A₂ (optDigitalBeamformer hd w hA₁ hA₂) =
      ∑ r : Fin d,
        (w * Real.log (1 + generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r) *
          optStreamPower w (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r))) -
         optStreamPower w (generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r))) := by
  let μ : Fin d → ℝ := fun r ↦ generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r)
  let p : Fin d → ℝ := fun r ↦ optStreamPower w (μ r)
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) +
      (optDigitalBeamformer hd w hA₁ hA₂)ᴴ * A₁ * optDigitalBeamformer hd w hA₁ hA₂ =
      Matrix.diagonal fun r ↦ ((1 + μ r * p r : ℝ) : ℂ) := by
    rw [optDigitalBeamformer_gram_A₁ hd w hA₁ hA₂]; ext i j; by_cases h : i = j <;> simp [h, μ, p]
  rw [digitalBeamObj_def, show logReDet (1 + (optDigitalBeamformer hd w hA₁ hA₂)ᴴ * A₁ *
      optDigitalBeamformer hd w hA₁ hA₂) = ∑ r : Fin d, Real.log (1 + μ r * p r) by
    rw [h1, logReDet_def, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
    exact Real.log_prod fun r _ ↦
      (by nlinarith [generalizedEigenvalues_nonneg hA₁ hA₂ (Fin.castLE hd r),
        optStreamPower_nonneg w (μ r)] : 0 < 1 + μ r * p r).ne',
    show reTrace ((optDigitalBeamformer hd w hA₁ hA₂)ᴴ * A₂ * optDigitalBeamformer hd w hA₁ hA₂) =
      ∑ r : Fin d, p r by
      rw [optDigitalBeamformer_gram_A₂ hd w hA₁ hA₂, reTrace_def, Matrix.trace_diagonal]
      simp [p, μ],
    Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- Global optimality of `optDigitalBeamformer` over all `m × d` complex matrices `V` (`d ≤ m`)
when `0 ≤ w`, `A₁.PosSemidef`, and `A₂.PosDef`. -/
theorem digitalBeamObj_le_optDigitalBeamformer {m d : ℕ} (hd : d ≤ m) {w : ℝ} (hw : 0 ≤ w)
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef)
    (V : Matrix (Fin m) (Fin d) ℂ) :
    digitalBeamObj w A₁ A₂ V ≤
      digitalBeamObj w A₁ A₂ (optDigitalBeamformer hd w hA₁ hA₂) := by
  have hMw_psd := posSemidef_whitenedSignalMatrix hA₁ hA₂
  obtain ⟨Q, B, hQ, hVt⟩ := exists_isometric_factor hd (hA₂.choleskyUpper * V)
  let S : Matrix (Fin d) (Fin d) ℂ := Qᴴ * whitenedSignalMatrix A₁ hA₂ * Q
  have hS_psd : S.PosSemidef := hMw_psd.conjTranspose_mul_mul_same Q
  have hS_herm : S.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul Q hMw_psd.isHermitian
  let Us : Matrix (Fin d) (Fin d) ℂ := sortedUnitary hS_herm
  let ν : Fin d → ℝ := sortedEigenvalues hS_herm
  have hν_nn : ∀ r, 0 ≤ ν r := fun r ↦ by
    dsimp only [ν]; rw [← eigenvalues_eigenPerm]; exact hS_psd.eigenvalues_nonneg _
  let D : Matrix (Fin d) (Fin d) ℂ := Usᴴ * (B * Bᴴ) * Us
  have hD_psd : D.PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose B).conjTranspose_mul_mul_same Us
  have htr_eq : reTrace (Vᴴ * A₂ * V) = ∑ r : Fin d, (D r r).re := by
    rw [conjTranspose_mul_cholesky hA₂ V, hVt,
      show (Q * B)ᴴ * (Q * B) = Bᴴ * (Qᴴ * Q) * B by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc],
      hQ, Matrix.mul_one, reTrace_mul_comm, reTrace_def, show (B * Bᴴ).trace = D.trace by
        change (B * Bᴴ).trace = (Usᴴ * (B * Bᴴ) * Us).trace
        rw [Matrix.trace_mul_comm (Usᴴ * (B * Bᴴ)) Us, ← Matrix.mul_assoc,
          sortedUnitary_mul_conjTranspose hS_herm, Matrix.one_mul], Matrix.trace, Complex.re_sum]
    rfl
  let diagSqrtν : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun r ↦ (Real.sqrt (ν r) : ℂ)
  let Y : Matrix (Fin d) (Fin d) ℂ := diagSqrtν * Usᴴ * B
  have hYHY : Yᴴ * Y = Vᴴ * A₁ * V := by
    rw [conjTranspose_mul_whitened A₁ hA₂ V, hVt]
    have hsq : diagSqrtν * diagSqrtν = Matrix.diagonal fun r ↦ (ν r : ℂ) := by
      simp only [diagSqrtν, Matrix.diagonal_mul_diagonal]
      congr 1; ext r; norm_cast; exact Real.mul_self_sqrt (hν_nn r)
    rw [show Yᴴ * Y = Bᴴ * (Us * (diagSqrtν * diagSqrtν) * Usᴴ) * B by
      simp only [Y, diagSqrtν, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        diagonal_ofReal_conjTranspose, Matrix.mul_assoc], hsq, ← sortedUnitary_spectral hS_herm]
    simp only [S, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hlog_le : logReDet (1 + Vᴴ * A₁ * V) ≤ ∑ r : Fin d, Real.log (1 + ν r * (D r r).re) := by
    rw [show logReDet (1 + Vᴴ * A₁ * V) = logReDet (1 + diagSqrtν * D * diagSqrtν) by
      have hYYH : Y * Yᴴ = diagSqrtν * D * diagSqrtν := by
        simp only [Y, D, diagSqrtν, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          diagonal_ofReal_conjTranspose, Matrix.mul_assoc]
      simp only [logReDet_def, ← hYHY, ← hYYH, det_one_add_conjTranspose_mul_self Y]]
    exact logReDet_one_add_diagSqrt_le hν_nn hD_psd
  rw [digitalBeamObj_def, digitalBeamObj_optDigitalBeamformer hd w hA₁ hA₂, htr_eq]
  have hwlog := mul_le_mul_of_nonneg_left hlog_le hw
  rw [Finset.mul_sum] at hwlog
  refine (by rw [Finset.sum_sub_distrib]; linarith : _ ≤
    ∑ r : Fin d, (w * Real.log (1 + ν r * (D r r).re) - (D r r).re)).trans
    (Finset.sum_le_sum fun r _ ↦ ?_)
  have hDr_nn : 0 ≤ (D r r).re := (Complex.nonneg_iff.mp (hD_psd.diag_nonneg (i := r))).1
  have hmono : Real.log (1 + ν r * (D r r).re) ≤
      Real.log (1 + generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r) * (D r r).re) := by
    have heig : ν r * (D r r).re ≤
        generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r) * (D r r).re :=
      mul_le_mul_of_nonneg_right
        (sortedEigenvalues_conjTranspose_mul_mul_le hd hMw_psd.isHermitian hQ r) hDr_nn
    exact Real.log_le_log (by nlinarith [hν_nn r]) (by linarith)
  exact (by linarith [mul_le_mul_of_nonneg_left hmono hw] : _ ≤
    w * Real.log (1 + generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r) * (D r r).re) -
      (D r r).re).trans
    (scalar_waterfilling_le hw (generalizedEigenvalues_nonneg hA₁ hA₂ (Fin.castLE hd r)) hDr_nn)

/-- Repaired weighted KKT stationarity holds unconditionally for `optDigitalBeamformer` (both on
active streams and on zero-power inactive streams):
`w • A₁ V* (I + V*ᴴ A₁ V*)⁻¹ - A₂ V* = 0`. -/
theorem optDigitalBeamformer_kkt {m d : ℕ} (hd : d ≤ m) (w : ℝ)
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) :
    let V := optDigitalBeamformer hd w hA₁ hA₂
    (w : ℂ) • (A₁ * V * (1 + Vᴴ * A₁ * V)⁻¹) - A₂ * V = 0 := by
  intro V
  let μ : Fin d → ℝ := fun r ↦ generalizedEigenvalues hA₁ hA₂ (Fin.castLE hd r)
  let p : Fin d → ℝ := fun r ↦ optStreamPower w (μ r)
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) + Vᴴ * A₁ * V =
      Matrix.diagonal fun r ↦ ((1 + μ r * p r : ℝ) : ℂ) := by
    rw [optDigitalBeamformer_gram_A₁ hd w hA₁ hA₂]; ext i j; by_cases h : i = j <;> simp [h, μ, p]
  have hinv : ((1 : Matrix (Fin d) (Fin d) ℂ) + Vᴴ * A₁ * V)⁻¹ =
      Matrix.diagonal fun r ↦ (((1 + μ r * p r)⁻¹ : ℝ) : ℂ) :=
    Matrix.inv_eq_right_inv (by
      rw [h1, Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j
      · subst h
        have hpos : 0 < 1 + μ i * p i := by
          nlinarith [generalizedEigenvalues_nonneg hA₁ hA₂ (Fin.castLE hd i),
            optStreamPower_nonneg w (μ i)]
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        norm_cast; exact mul_inv_cancel₀ hpos.ne'
      · simp [h])
  have hLHS : (w : ℂ) • (A₁ * V * ((1 : Matrix (Fin d) (Fin d) ℂ) + Vᴴ * A₁ * V)⁻¹) =
      A₂ * gdeDirections hd hA₁ hA₂ * Matrix.diagonal (fun r : Fin d ↦
        ((w * μ r * Real.sqrt (p r) * (1 + μ r * p r)⁻¹ : ℝ) : ℂ)) := by
    rw [hinv]; dsimp only [V]
    rw [optDigitalBeamformer_generalized_eigen hd w hA₁ hA₂, optDigitalBeamformer_def]
    simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.mul_smul, ← Matrix.mul_smul]
    refine congr_arg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ A₂ * (gdeDirections hd hA₁ hA₂ * M)) ?_
    ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast [μ, p]; ring
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [hLHS]; dsimp only [V]; rw [optDigitalBeamformer_def, ← Matrix.mul_assoc]
  rw [show (Matrix.diagonal fun r : Fin d ↦
      ((w * μ r * Real.sqrt (p r) * (1 + μ r * p r)⁻¹ : ℝ) : ℂ)) =
      Matrix.diagonal fun r : Fin d ↦ (Real.sqrt (p r) : ℂ) by
    congr 1; ext r; norm_cast; dsimp only [p]; rw [optStreamPower_def]
    split_ifs with hμ
    · by_cases hwμ : w - (μ r)⁻¹ ≤ 0
      · rw [max_eq_left hwμ, Real.sqrt_zero]; ring
      · push Not at hwμ; rw [max_eq_right hwμ.le]
        have hwpos : 0 < w := lt_trans (inv_pos.mpr hμ) (by linarith)
        rw [show 1 + μ r * (w - (μ r)⁻¹) = w * μ r by field_simp [hμ.ne']; ring]
        field_simp [hμ.ne', hwpos.ne']
    · rw [Real.sqrt_zero]; ring]
  exact sub_self _

/-- Normalization-plus-power factorization: scaling nonzero columns of `optDigitalBeamformer` to
unit Euclidean norm and right-multiplying by squared column norms recovers the beamformer. -/
theorem optDigitalBeamformer_eq_unitNorm_mul_sqrtPower {m d : ℕ} (hd : d ≤ m) (w : ℝ)
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℂ} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosDef) :
    let V := optDigitalBeamformer hd w hA₁ hA₂
    let cNorm : Fin d → ℝ := fun r ↦ Real.sqrt (∑ i : Fin m, ‖V i r‖ ^ 2)
    let U_norm : Matrix (Fin m) (Fin d) ℂ :=
      Matrix.of fun i r ↦ if cNorm r = 0 then 0 else V i r / (cNorm r : ℂ)
    V = U_norm * Matrix.diagonal (fun r : Fin d ↦ (Real.sqrt (cNorm r ^ 2) : ℂ)) ∧
      ∀ r : Fin d, cNorm r ≠ 0 → ∑ i : Fin m, ‖U_norm i r‖ ^ 2 = 1 := by
  intro V cNorm U_norm; refine ⟨?_, ?_⟩
  · ext i r
    rw [Matrix.mul_diagonal, show U_norm i r = if cNorm r = 0 then 0 else V i r / (cNorm r : ℂ)
      from rfl, Real.sqrt_sq (Real.sqrt_nonneg _)]
    split_ifs with h0
    · rw [zero_mul]
      have hsum0 : ∑ k : Fin m, ‖V k r‖ ^ 2 = 0 := by
        have := Real.sq_sqrt (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg ‖V k r‖)
        nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)))
    · exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0)).symm
  · intro r hr
    have hsq := Real.sq_sqrt (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg ‖V k r‖)
    have hc2 : ∑ k : Fin m, ‖V k r‖ ^ 2 ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hr
    simp only [U_norm, Matrix.of_apply, hr, ↓reduceIte, norm_div, Complex.norm_real,
      Real.norm_eq_abs, div_pow, sq_abs, ← Finset.sum_div]
    rw [show cNorm r ^ 2 = ∑ k : Fin m, ‖V k r‖ ^ 2 from hsq, div_self hc2]

/-- Specialization to uplink digital beamforming `U_{k_b}` with `(Σ_{k_b}^1, Σ_{k_b}^2)`. -/
theorem optULDigitalBeamformer_optimal (net : MulticellFDNetwork)
    {F : CombinerFamily net} {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ b k, (T_hat b k).PosSemidef) (hQ : ∀ b j, (Q_hat b j).PosSemidef)
    (hF : ∀ c, Function.Injective (F c).mulVec) {lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ}
    {b : Fin net.B} {k : Fin (net.U_b b)} (hlam : 0 < lam b k) (hd : net.d_ul b k ≤ net.M_ul b k)
    (U : Matrix (Fin (net.M_ul b k)) (Fin (net.d_ul b k)) ℂ) :
    digitalBeamObj (net.w_ul b k) (sigmaUL1 net F T_hat Q_hat b k)
        (sigmaUL2 net F T_hat Q_hat lam b k) U ≤
      digitalBeamObj (net.w_ul b k) (sigmaUL1 net F T_hat Q_hat b k)
        (sigmaUL2 net F T_hat Q_hat lam b k)
        (optDigitalBeamformer hd (net.w_ul b k)
          (posSemidef_sigmaUL1 net hT hQ (hF b) k) (posDef_sigmaUL2 net hT hQ hF hlam)) :=
  digitalBeamObj_le_optDigitalBeamformer hd (net.w_ul_nonneg b k)
    (posSemidef_sigmaUL1 net hT hQ (hF b) k) (posDef_sigmaUL2 net hT hQ hF hlam) U

/-- Specialization to downlink digital beamforming `V_{j_b}` with
`(W_bᴴ Σ_{j_b}^1 W_b, W_bᴴ Σ_{j_b}^2 W_b)` for column-injective `W_b`. -/
theorem optDLDigitalBeamformer_optimal (net : MulticellFDNetwork)
    {F : CombinerFamily net} {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ b k, (T_hat b k).PosSemidef) (hQ : ∀ b j, (Q_hat b j).PosSemidef)
    (hF : ∀ c, Function.Injective (F c).mulVec) {psi : Fin net.B → ℝ} {b : Fin net.B}
    (hpsi : 0 < psi b) (j : Fin (net.D_b b))
    {W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ}
    (hW : Function.Injective W_b.mulVec) (hd : net.d_dl b j ≤ net.M_RF b)
    (V : Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ) :
    digitalBeamObj (net.w_dl b j) (W_bᴴ * sigmaDL1 net T_hat Q_hat b j * W_b)
        (W_bᴴ * sigmaDL2 net F T_hat Q_hat psi b j * W_b) V ≤
      digitalBeamObj (net.w_dl b j) (W_bᴴ * sigmaDL1 net T_hat Q_hat b j * W_b)
        (W_bᴴ * sigmaDL2 net F T_hat Q_hat psi b j * W_b)
        (optDigitalBeamformer hd (net.w_dl b j)
          ((posSemidef_sigmaDL1 net hT hQ b j).conjTranspose_mul_mul_same W_b)
          ((posDef_sigmaDL2 net hT hQ hF hpsi j).conjTranspose_mul_mul_same hW)) :=
  digitalBeamObj_le_optDigitalBeamformer hd (net.w_dl_nonneg b j)
    ((posSemidef_sigmaDL1 net hT hQ b j).conjTranspose_mul_mul_same W_b)
    ((posDef_sigmaDL2 net hT hQ hF hpsi j).conjTranspose_mul_mul_same hW) V

/-- Global optimality of `optDigitalBeamformer` for all uplink digital beamformers `U_{k_b}` in
`minorizedLagrangian` with the remaining beamformer variables `(V, W, F)` fixed. -/
theorem minorizedLagrangian_ulDigital_optimal (net : MulticellFDNetwork)
    {F_hat : CombinerFamily net} {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ b k, (T_hat b k).PosSemidef) (hQ : ∀ b j, (Q_hat b j).PosSemidef)
    (hF : ∀ c, Function.Injective (F_hat c).mulVec)
    {lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ} (psi : Fin net.B → ℝ)
    (hlam : ∀ b k, 0 < lam b k) (hd : ∀ b k, net.d_ul b k ≤ net.M_ul b k)
    (bf : HybridBeamformer net) :
    let bf_opt : HybridBeamformer net :=
      { bf with
        U := fun b k ↦ optDigitalBeamformer (hd b k) (net.w_ul b k)
          (posSemidef_sigmaUL1 net hT hQ (hF b) k) (posDef_sigmaUL2 net hT hQ hF (hlam b k)) }
    minorizedLagrangian net F_hat T_hat Q_hat lam psi bf ≤
      minorizedLagrangian net F_hat T_hat Q_hat lam psi bf_opt := by
  intro bf_opt
  rw [minorizedLagrangian_def, minorizedLagrangian_def]
  refine Finset.sum_le_sum fun b _ ↦ add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine Finset.sum_le_sum fun k _ ↦ add_le_add ?_ le_rfl
  rw [← digitalBeamObj_def, ← digitalBeamObj_def]
  exact optULDigitalBeamformer_optimal net hT hQ hF (hlam b k) (hd b k) (bf.U b k)

/-- Global optimality of `optDigitalBeamformer` for all downlink digital beamformers `V_{j_b}` in
`minorizedLagrangian` with the remaining beamformer variables `(U, W, F)` fixed and each `W_b`
column-injective. -/
theorem minorizedLagrangian_dlDigital_optimal (net : MulticellFDNetwork)
    {F_hat : CombinerFamily net} {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ b k, (T_hat b k).PosSemidef) (hQ : ∀ b j, (Q_hat b j).PosSemidef)
    (hF : ∀ c, Function.Injective (F_hat c).mulVec)
    (lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ) {psi : Fin net.B → ℝ}
    (hpsi : ∀ b, 0 < psi b) (hd : ∀ b j, net.d_dl b j ≤ net.M_RF b)
    (bf : HybridBeamformer net) (hW : ∀ b, Function.Injective (bf.W b).mulVec) :
    let bf_opt : HybridBeamformer net :=
      { bf with
        V := fun b j ↦ optDigitalBeamformer (hd b j) (net.w_dl b j)
          ((posSemidef_sigmaDL1 net hT hQ b j).conjTranspose_mul_mul_same (bf.W b))
          ((posDef_sigmaDL2 net hT hQ hF (hpsi b) j).conjTranspose_mul_mul_same (hW b)) }
    minorizedLagrangian net F_hat T_hat Q_hat lam psi bf ≤
      minorizedLagrangian net F_hat T_hat Q_hat lam psi bf_opt := by
  intro bf_opt
  rw [minorizedLagrangian_def, minorizedLagrangian_def]
  refine Finset.sum_le_sum fun b _ ↦ add_le_add (add_le_add le_rfl ?_) le_rfl
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hopt := optDLDigitalBeamformer_optimal net hT hQ hF (hpsi b) j (hW b) (hd b j) (bf.V b j)
  rw [digitalBeamObj_def, digitalBeamObj_def] at hopt
  simpa only [Matrix.mul_assoc] using hopt

/-- Erratum counterexample for unweighted digital KKT conditions when `w = 2 ≠ 1`: `V* = 1`
globally maximizes `digitalBeamObj 2 1 1` and satisfies weighted KKT, while unweighted KKT fails. -/
theorem erratum_unweighted_digital_kkt :
    let A₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let V : Matrix (Fin 1) (Fin 1) ℂ := 1
    (∀ X : Matrix (Fin 1) (Fin 1) ℂ, digitalBeamObj 2 A₁ A₂ X ≤ digitalBeamObj 2 A₁ A₂ V) ∧
      ((2 : ℂ) • (A₁ * V * (1 + Vᴴ * A₁ * V)⁻¹) - A₂ * V = 0) ∧
      (A₁ * V * (1 + Vᴴ * A₁ * V)⁻¹ - A₂ * V ≠ 0) := by
  dsimp only
  have hinv2 : ((1 : Matrix (Fin 1) (Fin 1) ℂ) + 1)⁻¹ =
      ((2 : ℂ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp; norm_num)
  refine ⟨fun X ↦ ?_, by ext i j; fin_cases i; fin_cases j; simp [hinv2], fun h0 ↦ ?_⟩
  · have hns : (X 0 0).re * (X 0 0).re + (X 0 0).im * (X 0 0).im = ‖X 0 0‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [digitalBeamObj_def, digitalBeamObj_def, logReDet_def, logReDet_def,
      show ((1 : Matrix (Fin 1) (Fin 1) ℂ) +
          Xᴴ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * X).det.re = 1 + ‖X 0 0‖ ^ 2 by
        simp [Matrix.mul_apply, hns],
      show reTrace (Xᴴ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * X) = ‖X 0 0‖ ^ 2 by
        simp [reTrace_def, Matrix.trace, Matrix.mul_apply, hns]]
    have hscal := scalar_waterfilling_le (w := 2) (μ := 1) (p := ‖X 0 0‖ ^ 2)
      (by norm_num) (by norm_num) (sq_nonneg _)
    rw [show optStreamPower 2 1 = 1 by rw [optStreamPower_def]; norm_num] at hscal
    simpa [reTrace_def, Matrix.trace] using hscal
  · have h := congr_arg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) h0
    simp only [Matrix.conjTranspose_one, Matrix.mul_one, hinv2, Matrix.sub_apply,
      Matrix.one_apply_eq] at h
    norm_num at h

/-! ### 3. Vectorized analog beamforming -/

/-- Unconstrained analog beamformer objective across all DL users `j ∈ Fin D`. -/
noncomputable def analogBeamObj {M M_RF D : ℕ} {d : Fin D → ℕ}
    (w : Fin D → ℝ) (S1 S2 : Fin D → Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ j : Fin D, Matrix (Fin M_RF) (Fin (d j)) ℂ) (W : Matrix (Fin M) (Fin M_RF) ℂ) : ℝ :=
  ∑ j : Fin D, (w j * logReDet (1 + (V j)ᴴ * Wᴴ * S1 j * W * V j) -
    reTrace ((V j)ᴴ * Wᴴ * S2 j * W * V j))

theorem analogBeamObj_def {M M_RF D : ℕ} {d : Fin D → ℕ}
    (w : Fin D → ℝ) (S1 S2 : Fin D → Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ j : Fin D, Matrix (Fin M_RF) (Fin (d j)) ℂ) (W : Matrix (Fin M) (Fin M_RF) ℂ) :
    analogBeamObj w S1 S2 V W =
      ∑ j : Fin D, (w j * logReDet (1 + (V j)ᴴ * Wᴴ * S1 j * W * V j) -
        reTrace ((V j)ᴴ * Wᴴ * S2 j * W * V j)) := by rfl

/-- Repaired bilateral KKT matrix equation for the unconstrained analog beamformer `W`. -/
def analogBeamKKT {M M_RF D : ℕ} {d : Fin D → ℕ}
    (w : Fin D → ℝ) (S1 S2 : Fin D → Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ j : Fin D, Matrix (Fin M_RF) (Fin (d j)) ℂ) (W : Matrix (Fin M) (Fin M_RF) ℂ) : Prop :=
  ∑ j : Fin D, ((w j : ℂ) • (S1 j * W * V j * (1 + (V j)ᴴ * Wᴴ * S1 j * W * V j)⁻¹ * (V j)ᴴ) -
    S2 j * W * V j * (V j)ᴴ) = 0

theorem analogBeamKKT_def {M M_RF D : ℕ} {d : Fin D → ℕ}
    (w : Fin D → ℝ) (S1 S2 : Fin D → Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ j : Fin D, Matrix (Fin M_RF) (Fin (d j)) ℂ) (W : Matrix (Fin M) (Fin M_RF) ℂ) :
    analogBeamKKT w S1 S2 V W ↔
      ∑ j : Fin D, ((w j : ℂ) • (S1 j * W * V j * (1 + (V j)ᴴ * Wᴴ * S1 j * W * V j)⁻¹ * (V j)ᴴ) -
        S2 j * W * V j * (V j)ᴴ) = 0 := by rfl

/-- Push-through identity `V (I + Vᴴ Wᴴ S1 W V)⁻¹ Vᴴ = V Vᴴ (I + Wᴴ S1 W V Vᴴ)⁻¹`. -/
theorem analogBeamKKT_pushthrough {M M_RF d : ℕ}
    (S1 : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin M) (Fin M_RF) ℂ)
    (V : Matrix (Fin M_RF) (Fin d) ℂ)
    (hU : IsUnit ((1 : Matrix (Fin d) (Fin d) ℂ) + Vᴴ * Wᴴ * S1 * W * V)) :
    V * (1 + Vᴴ * Wᴴ * S1 * W * V)⁻¹ * Vᴴ = (V * Vᴴ) * (1 + Wᴴ * S1 * W * (V * Vᴴ))⁻¹ := by
  have hpush : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ),
      IsUnit (1 + B * A) → (1 + A * B)⁻¹ * A = A * (1 + B * A)⁻¹ := by
    intro m n A B hBA
    have hdet_BA : IsUnit (1 + B * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hBA
    have hdet_AB : IsUnit (1 + A * B).det := by
      rw [Matrix.det_one_add_mul_comm]; exact hdet_BA
    have hcomm : A * (1 + B * A) = (1 + A * B) * A := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    calc (1 + A * B)⁻¹ * A
        = (1 + A * B)⁻¹ * A * 1 := (Matrix.mul_one _).symm
      _ = (1 + A * B)⁻¹ * A * ((1 + B * A) * (1 + B * A)⁻¹) := by
            rw [Matrix.mul_nonsing_inv (1 + B * A) hdet_BA]
      _ = (1 + A * B)⁻¹ * (A * (1 + B * A)) * (1 + B * A)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = ((1 + A * B)⁻¹ * (1 + A * B)) * A * (1 + B * A)⁻¹ := by
            rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = A * (1 + B * A)⁻¹ := by
            rw [Matrix.nonsing_inv_mul (1 + A * B) hdet_AB, Matrix.one_mul]
  have hU' : IsUnit ((1 : Matrix (Fin d) (Fin d) ℂ) + (Vᴴ * Wᴴ * S1 * W) * V) := by
    simpa only [Matrix.mul_assoc] using hU
  have h1 : IsUnit ((1 : Matrix (Fin M_RF) (Fin M_RF) ℂ) + (Wᴴ * S1 * W) * (V * Vᴴ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_one_add_mul_comm]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_one_add_mul_comm] at hU'
    simpa only [Matrix.mul_assoc] using hU'
  have hpt1 := hpush V (Vᴴ * Wᴴ * S1 * W) hU'
  have hpt2 := hpush (V * Vᴴ) (Wᴴ * S1 * W) h1
  rw [show (1 : Matrix (Fin d) (Fin d) ℂ) + Vᴴ * Wᴴ * S1 * W * V =
    1 + (Vᴴ * Wᴴ * S1 * W) * V by simp only [Matrix.mul_assoc], ← hpt1]
  simpa only [Matrix.mul_assoc] using hpt2

/-- Left Kronecker operator `K₁(W)` in the vectorized analog KKT equation. -/
noncomputable def analogKroneckerLHS {M M_RF D : ℕ} {d : Fin D → ℕ}
    (w : Fin D → ℝ) (S1 : Fin D → Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ j : Fin D, Matrix (Fin M_RF) (Fin (d j)) ℂ) (W : Matrix (Fin M) (Fin M_RF) ℂ) :
    Matrix (Fin M_RF × Fin M) (Fin M_RF × Fin M) ℂ :=
  ∑ j : Fin D, (w j : ℂ) • (((V j * (1 + (V j)ᴴ * Wᴴ * S1 j * W * V j)⁻¹ * (V j)ᴴ)ᵀ) ⊗ₖ S1 j)

theorem analogKroneckerLHS_def {M M_RF D : ℕ} {d : Fin D → ℕ}
    (w : Fin D → ℝ) (S1 : Fin D → Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ j : Fin D, Matrix (Fin M_RF) (Fin (d j)) ℂ) (W : Matrix (Fin M) (Fin M_RF) ℂ) :
    analogKroneckerLHS w S1 V W = ∑ j : Fin D,
      (w j : ℂ) • (((V j * (1 + (V j)ᴴ * Wᴴ * S1 j * W * V j)⁻¹ * (V j)ᴴ)ᵀ) ⊗ₖ S1 j) := by rfl

/-- Right Kronecker operator `K₂` in the vectorized analog KKT equation. -/
def analogKroneckerRHS {M M_RF D : ℕ} {d : Fin D → ℕ}
    (S2 : Fin D → Matrix (Fin M) (Fin M) ℂ) (V : ∀ j : Fin D, Matrix (Fin M_RF) (Fin (d j)) ℂ) :
    Matrix (Fin M_RF × Fin M) (Fin M_RF × Fin M) ℂ :=
  ∑ j : Fin D, ((V j * (V j)ᴴ)ᵀ) ⊗ₖ S2 j

theorem analogKroneckerRHS_def {M M_RF D : ℕ} {d : Fin D → ℕ}
    (S2 : Fin D → Matrix (Fin M) (Fin M) ℂ) (V : ∀ j : Fin D, Matrix (Fin M_RF) (Fin (d j)) ℂ) :
    analogKroneckerRHS S2 V = ∑ j : Fin D, ((V j * (V j)ᴴ)ᵀ) ⊗ₖ S2 j := by rfl

/-- Equivalence between the bilateral analog KKT condition and the vectorized Kronecker equation
`K₁(W) *ᵥ vec W = K₂ *ᵥ vec W`. -/
theorem analogBeamKKT_iff_kronecker {M M_RF D : ℕ} {d : Fin D → ℕ}
    (w : Fin D → ℝ) (S1 S2 : Fin D → Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ j : Fin D, Matrix (Fin M_RF) (Fin (d j)) ℂ) (W : Matrix (Fin M) (Fin M_RF) ℂ) :
    analogBeamKKT w S1 S2 V W ↔
      analogKroneckerLHS w S1 V W *ᵥ W.vec = analogKroneckerRHS S2 V *ᵥ W.vec := by
  let eV := Matrix.vecLinearEquiv ℂ (Fin M) (Fin M_RF)
  have hvec_lhs : analogKroneckerLHS w S1 V W *ᵥ W.vec = eV (∑ j : Fin D,
      (w j : ℂ) • (S1 j * W * V j * (1 + (V j)ᴴ * Wᴴ * S1 j * W * V j)⁻¹ * (V j)ᴴ)) := by
    rw [analogKroneckerLHS_def, Matrix.sum_mulVec, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose, map_smul]
    dsimp only [eV]; rw [Matrix.coe_vecLinearEquiv]; congr 2; simp only [Matrix.mul_assoc]
  have hvec_rhs : analogKroneckerRHS S2 V *ᵥ W.vec =
      eV (∑ j : Fin D, S2 j * W * V j * (V j)ᴴ) := by
    rw [analogKroneckerRHS_def, Matrix.sum_mulVec, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
    dsimp only [eV]; rw [Matrix.coe_vecLinearEquiv]; congr 1; simp only [Matrix.mul_assoc]
  rw [analogBeamKKT_def, Finset.sum_sub_distrib, sub_eq_zero, hvec_lhs, hvec_rhs]
  exact ⟨fun h ↦ congr_arg eV h, fun h ↦ eV.injective h⟩

/-- Single-user, single-RF-chain (`D = 1`, `M_RF = 1`, `d_0 = 1`) global optimality of a scaled
dominant generalized eigenvector `optDigitalBeamformer`. -/
theorem analogBeamObj_single_rf_optimal {M : ℕ} (hM : 1 ≤ M) {w : ℝ} (hw : 0 ≤ w)
    {S1 S2 : Matrix (Fin M) (Fin M) ℂ} (hS1 : S1.PosSemidef) (hS2 : S2.PosDef)
    (V0 : Matrix (Fin 1) (Fin 1) ℂ) (hV0 : V0 0 0 ≠ 0) (W : Matrix (Fin M) (Fin 1) ℂ) :
    analogBeamObj (fun _ : Fin 1 ↦ w) (fun _ ↦ S1) (fun _ ↦ S2) (fun _ ↦ V0) W ≤
      analogBeamObj (fun _ : Fin 1 ↦ w) (fun _ ↦ S1) (fun _ ↦ S2) (fun _ ↦ V0)
        ((V0 0 0)⁻¹ • optDigitalBeamformer hM w hS1 hS2) := by
  have hmul : ∀ X : Matrix (Fin M) (Fin 1) ℂ,
      analogBeamObj (fun _ : Fin 1 ↦ w) (fun _ ↦ S1) (fun _ ↦ S2) (fun _ ↦ V0) X =
        digitalBeamObj w S1 S2 (X * V0) := fun X ↦ by
    rw [analogBeamObj_def, digitalBeamObj_def, Fin.sum_univ_one]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hmul W, hmul _, show ((V0 0 0)⁻¹ • optDigitalBeamformer hM w hS1 hS2) * V0 =
      optDigitalBeamformer hM w hS1 hS2 by
    ext i j; fin_cases j
    change (((V0 0 0)⁻¹ • optDigitalBeamformer hM w hS1 hS2) * V0) i 0 =
      optDigitalBeamformer hM w hS1 hS2 i 0
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one]
    rw [mul_assoc, mul_comm (optDigitalBeamformer hM w hS1 hS2 i 0), ← mul_assoc,
      inv_mul_cancel₀ hV0, one_mul]]
  exact digitalBeamObj_le_optDigitalBeamformer hM hw hS1 hS2 (W * V0)

/-- Erratum counterexample for the cyclic inversion order printed in the analog KKT equation:
`V Vᴴ (I + A V Vᴴ)⁻¹ ≠ V Vᴴ (I + V Vᴴ A)⁻¹` on non-commuting `2 × 2` matrices. -/
theorem erratum_analog_kkt_cyclic_order :
    let V : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    (V * Vᴴ) * (1 + A * (V * Vᴴ))⁻¹ ≠ (V * Vᴴ) * (1 + (V * Vᴴ) * A)⁻¹ := by
  intro V A
  have hVV : V * Vᴴ = V := by ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply]
  have hLinv : (1 + A * V)⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i.1 = 0 ∧ j.1 = 0 then (1 / 2 : ℂ) else if i.1 = 1 ∧ j.1 = 0 then (-1 / 2 : ℂ) else
      if i.1 = 1 ∧ j.1 = 1 then 1 else 0 :=
    Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [V, A, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
          Fin.sum_univ_two] <;> norm_num)
  have hRinv : (1 + V * A)⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i.1 = 0 ∧ j.1 = 0 then (1 / 2 : ℂ) else if i.1 = 0 ∧ j.1 = 1 then (-1 / 2 : ℂ) else
      if i.1 = 1 ∧ j.1 = 1 then 1 else 0 :=
    Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [V, A, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
          Fin.sum_univ_two] <;> norm_num)
  rw [hVV, hLinv, hRinv]; intro heq
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
  simp only [V, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] at h01; norm_num at h01

/-- Erratum counterexample for the dominant-eigenvector vectorized analog beamformer claim on
`M_b = M_RF = 2, D = 1, d = 2`, `w = 1`, `V = I`, `S1 = diag(4, 2)`, `S2 = I`:
`W* = diag(√(3/4), √(1/2))` is globally optimal and satisfies `analogBeamKKT` (Kronecker
generalized eigenvalue `1`), whereas the Kronecker pencil at `W*` has strictly larger generalized
eigenvalue `2 > 1` on `u_dom` orthogonal to `vec W*` whose reshaped matrix violates KKT. -/
theorem erratum_thm2_dominant_eigenvector_not_stationary :
    let S1 : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.diagonal fun i : Fin 2 ↦ ((if i.1 = 0 then 4 else 2 : ℝ) : ℂ)
    let S2 : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let V : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let W_star : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun i : Fin 2 ↦
        ((if i.1 = 0 then Real.sqrt (3 / 4) else Real.sqrt (1 / 2) : ℝ) : ℂ)
    let u_dom : Fin 2 × Fin 2 → ℂ := Pi.single (⟨1, by decide⟩, ⟨0, by decide⟩) 1
    (∀ W : Matrix (Fin 2) (Fin 2) ℂ,
        analogBeamObj w S1 S2 V W ≤ analogBeamObj w S1 S2 V W_star) ∧
      analogBeamKKT w S1 S2 V W_star ∧
      (analogKroneckerLHS w S1 V W_star *ᵥ W_star.vec =
        analogKroneckerRHS S2 V *ᵥ W_star.vec) ∧
      (analogKroneckerLHS w S1 V W_star *ᵥ u_dom =
        (2 : ℂ) • (analogKroneckerRHS S2 V *ᵥ u_dom)) ∧
      (star W_star.vec ⬝ᵥ u_dom = 0) ∧
      ¬ analogBeamKKT w S1 S2 V ((Matrix.vecLinearEquiv ℂ (Fin 2) (Fin 2)).symm u_dom) := by
  intro S1 S2 V w W_star u_dom
  have hsq34 : Real.sqrt (3 / 4) * Real.sqrt (3 / 4) = 3 / 4 := Real.mul_self_sqrt (by norm_num)
  have hsq12 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hWH : W_starᴴ = W_star := diagonal_ofReal_conjTranspose _
  have hWSW : W_starᴴ * W_star =
      Matrix.diagonal fun i : Fin 2 ↦ ((if i.1 = 0 then 3 / 4 else 1 / 2 : ℝ) : ℂ) := by
    rw [hWH]; dsimp only [W_star]; rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;>
      simp only [↓reduceIte, one_ne_zero] <;> norm_cast
  have hG : (1 : Matrix (Fin 2) (Fin 2) ℂ) + W_starᴴ * S1 0 * W_star =
      Matrix.diagonal fun i : Fin 2 ↦ ((if i.1 = 0 then 4 else 2 : ℝ) : ℂ) := by
    rw [hWH]; dsimp only [S1, W_star]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.zero_eta,
        Fin.mk_one, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, zero_ne_one] <;>
      norm_cast <;> linarith [hsq34, hsq12]
  have hGinv : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + W_starᴴ * S1 0 * W_star)⁻¹ =
      Matrix.diagonal fun i : Fin 2 ↦ ((if i.1 = 0 then 4⁻¹ else 2⁻¹ : ℝ) : ℂ) :=
    Matrix.inv_eq_right_inv (by
      rw [hG, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hKKT : analogBeamKKT w S1 S2 V W_star := by
    rw [analogBeamKKT_def, Fin.sum_univ_one]
    simp only [w, S2, V, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      Complex.ofReal_one, one_smul, hGinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S1, W_star] <;> ring
  have hW_opt : ∀ W : Matrix (Fin 2) (Fin 2) ℂ,
      analogBeamObj w S1 S2 V W ≤ analogBeamObj w S1 S2 V W_star := fun W ↦ by
    have hObj : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        analogBeamObj w S1 S2 V X = digitalBeamObj 1 (S1 0) (S2 0) X := fun X ↦ by
      rw [analogBeamObj_def, digitalBeamObj_def, Fin.sum_univ_one]; simp [w, V]
    rw [hObj W, hObj W_star]
    let B : Matrix (Fin 2) (Fin 2) ℂ := W * Wᴴ
    have hB_psd : B.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose W
    let dS : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun i : Fin 2 ↦ (Real.sqrt (if i.1 = 0 then (4 : ℝ) else 2) : ℂ)
    have hdSH : dSᴴ = dS := diagonal_ofReal_conjTranspose _
    have hdS2 : dS * dS = S1 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [dS, S1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply] <;>
        norm_cast <;> simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hlog_le : logReDet (1 + Wᴴ * S1 0 * W) ≤
        Real.log (1 + 4 * (B 0 0).re) + Real.log (1 + 2 * (B 1 1).re) := by
      have hdet : (1 + Wᴴ * S1 0 * W).det = (1 + dS * B * dS).det := by
        rw [show Wᴴ * S1 0 * W = (dS * W)ᴴ * (dS * W) by
          simp only [Matrix.conjTranspose_mul, hdSH, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc dS dS W, hdS2],
          show dS * B * dS = (dS * W) * (dS * W)ᴴ by
            simp only [B, Matrix.conjTranspose_mul, hdSH, Matrix.mul_assoc],
          det_one_add_conjTranspose_mul_self]
      rw [logReDet_def, hdet, ← logReDet_def]
      simpa [dS, Fin.sum_univ_two] using
        logReDet_one_add_diagSqrt_le (ν := fun i : Fin 2 ↦ if i.1 = 0 then 4 else 2)
          (fun i ↦ by fin_cases i <;> norm_num) hB_psd
    have htr : reTrace (Wᴴ * S2 0 * W) = (B 0 0).re + (B 1 1).re := by
      rw [show Wᴴ * S2 0 * W = Wᴴ * W by simp [S2], reTrace_mul_comm]
      simp [B, reTrace_def, Matrix.trace, Fin.sum_univ_two]
    have hval_star : digitalBeamObj 1 (S1 0) (S2 0) W_star =
        (Real.log (1 + 4 * (3 / 4)) - 3 / 4) + (Real.log (1 + 2 * (1 / 2)) - 1 / 2) := by
      rw [digitalBeamObj_def, one_mul, hG, logReDet_def, Matrix.det_diagonal, Fin.prod_univ_two,
        show reTrace (W_starᴴ * S2 0 * W_star) = 3 / 4 + 1 / 2 by
          rw [show W_starᴴ * S2 0 * W_star = W_starᴴ * W_star by simp [S2], hWSW, reTrace_def,
            Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num,
        show (((if (0 : Fin 2).1 = 0 then 4 else 2 : ℝ) : ℂ) *
          ((if (1 : Fin 2).1 = 0 then 4 else 2 : ℝ) : ℂ)).re = 4 * 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      norm_num; ring
    have h0 := scalar_waterfilling_le (w := 1) (μ := 4) (p := (B 0 0).re)
      (by norm_num) (by norm_num) (Complex.nonneg_iff.mp (hB_psd.diag_nonneg (i := 0))).1
    have h1 := scalar_waterfilling_le (w := 1) (μ := 2) (p := (B 1 1).re)
      (by norm_num) (by norm_num) (Complex.nonneg_iff.mp (hB_psd.diag_nonneg (i := 1))).1
    have hp4 : optStreamPower 1 4 = 3 / 4 := by rw [optStreamPower_def]; norm_num
    have hp2 : optStreamPower 1 2 = 1 / 2 := by rw [optStreamPower_def]; norm_num
    rw [hp4, one_mul, one_mul] at h0; rw [hp2, one_mul, one_mul] at h1
    rw [digitalBeamObj_def, one_mul, htr, hval_star]; linarith
  refine ⟨hW_opt, hKKT, (analogBeamKKT_iff_kronecker w S1 S2 V W_star).mp hKKT, ?_, ?_, ?_⟩
  · ext ⟨c, r⟩
    simp only [analogKroneckerLHS_def, analogKroneckerRHS_def, Fin.sum_univ_one, w, S2, V,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Complex.ofReal_one, one_smul,
      hGinv, u_dom, Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul]
    fin_cases c <;> fin_cases r
    · simp [S1]
    · simp [S1]
    · simp [S1]; norm_num
    · simp [S1]
  · simp [u_dom, W_star, Matrix.vec]
  · intro hbad; rw [analogBeamKKT_def, Fin.sum_univ_one] at hbad
    let U0 : Matrix (Fin 2) (Fin 2) ℂ := (Matrix.vecLinearEquiv ℂ (Fin 2) (Fin 2)).symm u_dom
    have hU0 : U0 = Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U0, u_dom, Matrix.vecLinearEquiv_symm_apply]
    have hG0inv : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + U0ᴴ * S1 0 * U0)⁻¹ =
        Matrix.diagonal fun i : Fin 2 ↦ if i.1 = 0 then (1 : ℂ) else (5 : ℂ)⁻¹ :=
      Matrix.inv_eq_right_inv (by
        rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) + U0ᴴ * S1 0 * U0 =
            Matrix.diagonal fun i : Fin 2 ↦ if i.1 = 0 then (1 : ℂ) else 5 by
          rw [hU0]; ext i j; fin_cases i <;> fin_cases j <;>
            simp only [S1, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply,
              Fin.sum_univ_two] <;> norm_num,
          Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> simp)
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
      (by simpa only [w, S2, V, U0, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
            Complex.ofReal_one, one_smul] using hbad :
        S1 0 * U0 * (1 + U0ᴴ * S1 0 * U0)⁻¹ - S2 0 * U0 = 0)
    rw [hG0inv, hU0] at h01
    simp only [S1, S2, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_two] at h01
    norm_num at h01

/-! ### 4. Analog combining -/

/-- Antenna-level analog combiner objective
`∑_{k ∈ Fin (U_b b)} w_{k_b} (log det(F_bᴴ R_b^a F_b) - log det(F_bᴴ R_{\overline{k_b}}^a F_b))`. -/
noncomputable def analogCombinerObj (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B)
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) : ℝ :=
  ∑ k : Fin (net.U_b b), net.w_ul b k *
    (logReDet (F_bᴴ * ulAntennaTotalCov net T Q b * F_b) -
     logReDet (F_bᴴ * ulAntennaInterferenceCov net T Q b k * F_b))

theorem analogCombinerObj_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B)
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) :
    analogCombinerObj net T Q b F_b = ∑ k : Fin (net.U_b b), net.w_ul b k *
      (logReDet (F_bᴴ * ulAntennaTotalCov net T Q b * F_b) -
       logReDet (F_bᴴ * ulAntennaInterferenceCov net T Q b k * F_b)) := by rfl

/-- When `β_b = 0` and `F b` has linearly independent columns, `analogCombinerObj` equals
`cellULWSR`. -/
theorem analogCombinerObj_eq_cellULWSR (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    {b : Fin net.B} (hbeta : net.beta_bs b = 0) (hF : Function.Injective (F b).mulVec) :
    analogCombinerObj net T Q b (F b) = cellULWSR net F T Q b := by
  rw [analogCombinerObj_def, cellULWSR_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ulWeightedRate_def, ulTotalCov_eq_of_beta_bs_zero net F T Q hbeta,
    ulInterferenceCov_eq_of_beta_bs_zero net F T Q hbeta k,
    logReDet_inv_mul_of_posDef
      ((posDef_ulAntennaInterferenceCov net hT hQ b k).conjTranspose_mul_mul_same hF)
      ((posDef_ulAntennaTotalCov net hT hQ b).conjTranspose_mul_mul_same hF)]

/-- Single-pencil generalized log-determinant ratio `log det(Fᴴ A F) - log det(Fᴴ B F)`. -/
noncomputable def analogCombinerPencilObj {n r : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) (Fin r) ℂ) : ℝ :=
  logReDet (Fᴴ * A * F) - logReDet (Fᴴ * B * F)

theorem analogCombinerPencilObj_def {n r : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) (Fin r) ℂ) :
    analogCombinerPencilObj A B F = logReDet (Fᴴ * A * F) - logReDet (Fᴴ * B * F) := by rfl

/-- Global optimality of top-`r` GDE directions `gdeDirections hr hA.posSemidef hB` for the
generalized log-det ratio over all full-column-rank `F ∈ ℂ^{n × r}` (`r ≤ n`). -/
theorem analogCombinerPencilObj_le_gde {n r : ℕ} (hr : r ≤ n)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (F : Matrix (Fin n) (Fin r) ℂ) (hF : Function.Injective F.mulVec) :
    analogCombinerPencilObj A B F ≤
      analogCombinerPencilObj A B (gdeDirections hr hA.posSemidef hB) := by
  have hR : IsUnit hB.choleskyUpper.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit_choleskyUpper
  let Mw := whitenedSignalMatrix A hB
  have hMw_pd : Mw.PosDef := hA.conjTranspose_mul_mul_same fun x y hxy ↦ by
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hR] using
      congr_arg (hB.choleskyUpper *ᵥ ·) hxy
  obtain ⟨Q, C, hQ, hFt⟩ := exists_isometric_factor hr (hB.choleskyUpper * F)
  have hF_B : Fᴴ * B * F = Cᴴ * C := by
    rw [conjTranspose_mul_cholesky hB F, hFt,
      show (Q * C)ᴴ * (Q * C) = Cᴴ * (Qᴴ * Q) * C by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], hQ, Matrix.mul_one]
  let S : Matrix (Fin r) (Fin r) ℂ := Qᴴ * Mw * Q
  have hF_A : Fᴴ * A * F = Cᴴ * S * C := by
    rw [conjTranspose_mul_whitened A hB F, hFt]
    simp only [S, Mw, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hS_pd : S.PosDef := hMw_pd.conjTranspose_mul_mul_same fun x y hxy ↦ by
    simpa [Matrix.mulVec_mulVec, hQ] using congr_arg (Qᴴ *ᵥ ·) hxy
  have hS_herm : S.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul Q hMw_pd.isHermitian
  have hratio : analogCombinerPencilObj A B F = logReDet S := by
    rw [analogCombinerPencilObj_def, hF_A, hF_B]
    have hdetA : (Cᴴ * S * C).det = (Cᴴ * C).det * S.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
    obtain ⟨hSdet, hSpos⟩ := det_eq_coe_re_and_pos_of_posDef hS_pd
    obtain ⟨hCCdet, hCCpos⟩ := det_eq_coe_re_and_pos_of_posDef
      (hF_B ▸ hB.conjTranspose_mul_mul_same hF)
    rw [logReDet_def, logReDet_def, logReDet_def, show (Cᴴ * S * C).det.re =
        (Cᴴ * C).det.re * S.det.re by
      conv_lhs => rw [hdetA, hCCdet, hSdet, ← Complex.ofReal_mul, Complex.ofReal_re],
      Real.log_mul hCCpos.ne' hSpos.ne', add_sub_cancel_left]
  have hgde_val : analogCombinerPencilObj A B (gdeDirections hr hA.posSemidef hB) =
      ∑ i : Fin r, Real.log (generalizedEigenvalues hA.posSemidef hB (Fin.castLE hr i)) := by
    rw [analogCombinerPencilObj_def, gdeDirections_gram_A₂ hr hA.posSemidef hB, logReDet_one,
      sub_zero, show (gdeDirections hr hA.posSemidef hB)ᴴ * A * gdeDirections hr hA.posSemidef hB =
        Matrix.diagonal fun i : Fin r ↦
          (generalizedEigenvalues hA.posSemidef hB (Fin.castLE hr i) : ℂ) by
        rw [Matrix.mul_assoc, gdeDirections_generalized_eigen hr hA.posSemidef hB,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, gdeDirections_gram_A₂ hr hA.posSemidef hB,
          Matrix.one_mul],
      logReDet_def, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re, Real.log_prod]
    intro i _
    exact (show 0 < generalizedEigenvalues hA.posSemidef hB (Fin.castLE hr i) by
      dsimp only [generalizedEigenvalues]; rw [← eigenvalues_eigenPerm]
      exact hMw_pd.eigenvalues_pos _).ne'
  have hS_log : logReDet S = ∑ i : Fin r, Real.log (sortedEigenvalues hS_herm i) := by
    rw [logReDet_def, show S.det = ∏ i : Fin r, (sortedEigenvalues hS_herm i : ℂ) by
      rw [hS_herm.det_eq_prod_eigenvalues]
      exact (Fintype.prod_equiv (eigenPerm r) _ _ fun i ↦ by simp [eigenvalues_eigenPerm]).symm,
      ← Complex.ofReal_prod, Complex.ofReal_re, Real.log_prod]
    exact fun i _ ↦ (show 0 < sortedEigenvalues hS_herm i by
      rw [← eigenvalues_eigenPerm]; exact hS_pd.eigenvalues_pos _).ne'
  rw [hratio, hgde_val, hS_log]
  refine Finset.sum_le_sum fun i _ ↦ Real.log_le_log
    (by rw [← eigenvalues_eigenPerm]; exact hS_pd.eigenvalues_pos _)
    (sortedEigenvalues_conjTranspose_mul_mul_le hr hMw_pd.isHermitian hQ i)

/-- Single-UL-user (`U_b b = 1`) global optimality of the GDE analog combiner for
`analogCombinerObj` over all full-column-rank `F_b ∈ ℂ^{N_b × N_RF}`. -/
theorem analogCombinerObj_single_user_optimal (net : MulticellFDNetwork)
    {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    {b : Fin net.B} (hU : net.U_b b = 1) (hr : net.N_RF b ≤ net.N_b b)
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) (hF : Function.Injective F_b.mulVec) :
    let k0 : Fin (net.U_b b) := ⟨0, by omega⟩
    let F_opt := gdeDirections hr (posDef_ulAntennaTotalCov net hT hQ b).posSemidef
      (posDef_ulAntennaInterferenceCov net hT hQ b k0)
    analogCombinerObj net T Q b F_b ≤ analogCombinerObj net T Q b F_opt := by
  intro k0 F_opt
  have hsingle : ∀ X : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ,
      analogCombinerObj net T Q b X = net.w_ul b k0 * analogCombinerPencilObj
        (ulAntennaTotalCov net T Q b) (ulAntennaInterferenceCov net T Q b k0) X := fun X ↦ by
    rw [analogCombinerObj_def, analogCombinerPencilObj_def, Finset.sum_eq_single k0]
    · intro k _ hk; exact absurd (Fin.ext (by omega)) hk
    · intro h; exact absurd (Finset.mem_univ k0) h
  rw [hsingle F_b, hsingle F_opt]
  exact mul_le_mul_of_nonneg_left
    (analogCombinerPencilObj_le_gde hr (posDef_ulAntennaTotalCov net hT hQ b)
      (posDef_ulAntennaInterferenceCov net hT hQ b k0) F_b hF) (net.w_ul_nonneg b k0)

/-- Erratum counterexample disproving concavity of the analog combiner objective on
full-column-rank combiners: `F₁ = [1, 1]ᵀ`, `F₂ = [-1, 1]ᵀ`, and midpoint `[0, 1]ᵀ` all have full
column rank, yet the midpoint value `0` is strictly below the endpoint average `log (11 / 2)`. -/
theorem erratum_analog_combiner_nonconcave :
    let R_tot : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun i : Fin 2 ↦ if i.1 = 0 then (10 : ℂ) else 1
    let R_int : Matrix (Fin 2) (Fin 2) ℂ := 1
    let F1 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let F2 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i.1 = 0 then (-1 : ℂ) else 1
    let Fmid : Matrix (Fin 2) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • F1 + ((1 / 2 : ℝ) : ℂ) • F2
    Function.Injective F1.mulVec ∧ Function.Injective F2.mulVec ∧ Function.Injective Fmid.mulVec ∧
      analogCombinerPencilObj R_tot R_int Fmid <
        (1 / 2 : ℝ) * analogCombinerPencilObj R_tot R_int F1 +
          (1 / 2 : ℝ) * analogCombinerPencilObj R_tot R_int F2 := by
  intro R_tot R_int F1 F2 Fmid
  have hFmid_eq : Fmid =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i.1 = 0 then (0 : ℂ) else 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fmid, F1, F2]; norm_num
  have hInj : ∀ (F : Matrix (Fin 2) (Fin 1) ℂ), F 1 0 = 1 → Function.Injective F.mulVec := by
    intro F h1 x y hxy; have h := congr_fun hxy 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, h1, one_mul] at h
    ext j; fin_cases j; exact h
  refine ⟨hInj F1 rfl, hInj F2 rfl, hInj Fmid (by rw [hFmid_eq]; rfl), ?_⟩
  rw [show analogCombinerPencilObj R_tot R_int F1 = Real.log 11 - Real.log 2 by
      rw [analogCombinerPencilObj_def, logReDet_def, logReDet_def]
      simp [R_tot, R_int, F1, Matrix.mul_apply, Fin.sum_univ_two]; norm_num,
    show analogCombinerPencilObj R_tot R_int F2 = Real.log 11 - Real.log 2 by
      rw [analogCombinerPencilObj_def, logReDet_def, logReDet_def]
      simp [R_tot, R_int, F2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num,
    show analogCombinerPencilObj R_tot R_int Fmid = 0 by
      rw [analogCombinerPencilObj_def, hFmid_eq, logReDet_def, logReDet_def]
      simp [R_tot, R_int, Matrix.mul_apply, Fin.sum_univ_two]]
  linarith [Real.log_lt_log (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) < 11 by norm_num)]

/-- Concrete 1-cell, 3-UL-user, 2-receive-antenna, 1-RF-chain `MulticellFDNetwork` (`β_0 = 0`,
`k_ul = 0`, `σ_0^2 = 1`) separating the weighted-sum GDE combiner from the multi-user UL WSR
maximizer. -/
abbrev threeULUserCounterexampleNetwork : MulticellFDNetwork :=
  { B := 1, D_b := fun _ ↦ 0, U_b := fun _ ↦ 3, M_b := fun _ ↦ 1, N_b := fun _ ↦ 2,
    M_RF := fun _ ↦ 1, N_RF := fun _ ↦ 1, N_dl := fun _ j ↦ Fin.elim0 j, M_ul := fun _ _ ↦ 1,
    d_dl := fun _ j ↦ Fin.elim0 j, d_ul := fun _ _ ↦ 1, n_phase := fun _ ↦ 4,
    k_ul := fun _ _ ↦ 0, beta_dl := fun _ j ↦ Fin.elim0 j, k_bs := fun _ ↦ 0,
    beta_bs := fun _ ↦ 0, sigma_bs_sq := fun _ ↦ 1, sigma_dl_sq := fun _ j ↦ Fin.elim0 j,
    w_ul := fun _ _ ↦ 1, w_dl := fun _ j ↦ Fin.elim0 j, p_ul := fun _ _ ↦ 10, p_bs := fun _ ↦ 1,
    H_bs_dl := fun _ j _ ↦ Fin.elim0 j,
    H_ul_bs := fun _ _ k ↦ Matrix.of fun i _ ↦
      if k.1 < 2 then (if i.1 = 0 then 1 else 0) else (if i.1 = 1 then 1 else 0),
    H_ci := fun _ j _ _ ↦ Fin.elim0 j, H_bs_bs := fun _ _ ↦ 0,
    sigma_bs_sq_pos := fun _ ↦ by norm_num, sigma_dl_sq_pos := fun _ j ↦ Fin.elim0 j,
    k_ul_nonneg := fun _ _ ↦ by norm_num, beta_dl_nonneg := fun _ j ↦ Fin.elim0 j,
    k_bs_nonneg := fun _ ↦ by norm_num, beta_bs_nonneg := fun _ ↦ by norm_num,
    w_ul_nonneg := fun _ _ ↦ by norm_num, w_dl_nonneg := fun _ j ↦ Fin.elim0 j,
    p_ul_nonneg := fun _ _ ↦ by norm_num, p_bs_nonneg := fun _ ↦ by norm_num,
    n_phase_pos := fun _ ↦ by norm_num }

/-- Erratum counterexample for multi-user suboptimality of the weighted-sum GDE analog combiner:
on `threeULUserCounterexampleNetwork`, the weighted-sum pencil `(diag(21, 18), diag(15, 13))` has
unique dominant generalized eigenvector `e_0` (`21/15 > 18/13`), yet `e_1` achieves strictly higher
true UL WSR (`log 6 > log (49 / 16)`). -/
theorem erratum_analog_combiner_multiuser_suboptimal :
    let b0 : Fin threeULUserCounterexampleNetwork.B := ⟨0, by decide⟩
    let T : ULCovFamily threeULUserCounterexampleNetwork :=
      fun _ k ↦ if k.1 < 2 then (3 : ℂ) • 1 else (5 : ℂ) • 1
    let Q : DLCovFamily threeULUserCounterexampleNetwork := fun _ j ↦ Fin.elim0 j
    let e0 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let e1 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i.1 = 1 then 1 else 0
    let A_sum := ∑ k : Fin 3,
      (threeULUserCounterexampleNetwork.w_ul b0 k : ℂ) •
        ulAntennaTotalCov threeULUserCounterexampleNetwork T Q b0
    let B_sum := ∑ k : Fin 3,
      (threeULUserCounterexampleNetwork.w_ul b0 k : ℂ) •
        ulAntennaInterferenceCov threeULUserCounterexampleNetwork T Q b0 k
    (∀ b k, (T b k).PosSemidef) ∧
      Function.Injective e0.mulVec ∧ Function.Injective e1.mulVec ∧
      analogCombinerPencilObj A_sum B_sum e1 < analogCombinerPencilObj A_sum B_sum e0 ∧
      analogCombinerObj threeULUserCounterexampleNetwork T Q b0 e0 <
        analogCombinerObj threeULUserCounterexampleNetwork T Q b0 e1 := by
  intro b0 T Q e0 e1 A_sum B_sum
  have hT_psd : ∀ b k, (T b k).PosSemidef := fun b k ↦ by
    dsimp only [T]; split_ifs
    · exact Matrix.PosDef.one.posSemidef.smul (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩)
    · exact Matrix.PosDef.one.posSemidef.smul (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩)
  have hRtot : ulAntennaTotalCov threeULUserCounterexampleNetwork T Q b0 =
      Matrix.diagonal fun i : Fin 2 ↦ ((if i = 0 then 7 else 6 : ℝ) : ℂ) := by
    rw [ulAntennaTotalCov_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [threeULUserCounterexampleNetwork, T, b0, Fin.sum_univ_three, Matrix.mul_apply] <;>
      norm_num
  have hRint : ∀ k : Fin 3,
      ulAntennaInterferenceCov threeULUserCounterexampleNetwork T Q b0 k =
        if k.1 < 2 then
          Matrix.diagonal fun i : Fin 2 ↦ ((if i = 0 then 4 else 6 : ℝ) : ℂ)
        else Matrix.diagonal fun i : Fin 2 ↦ ((if i = 0 then 7 else 1 : ℝ) : ℂ) := by
    intro k; rw [ulAntennaInterferenceCov_def, hRtot]
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [threeULUserCounterexampleNetwork, MulticellFDNetwork.H_ul_def, T, b0,
        Matrix.sub_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_one]
  have he0_inj : Function.Injective e0.mulVec := fun x y hxy ↦ by
    have h := congr_fun hxy 0
    ext j; fin_cases j
    simpa [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using h
  have he1_inj : Function.Injective e1.mulVec := fun x y hxy ↦ by
    have h := congr_fun hxy 1
    ext j; fin_cases j
    simpa [e1, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using h
  have hquad0 (a b : ℝ) :
      logReDet (e0ᴴ * (Matrix.diagonal fun i : Fin 2 ↦
        ((if i = 0 then a else b : ℝ) : ℂ)) * e0) = Real.log a := by
    rw [logReDet_def]
    simp [e0, Matrix.mul_apply]
  have hquad1 (a b : ℝ) :
      logReDet (e1ᴴ * (Matrix.diagonal fun i : Fin 2 ↦
        ((if i = 0 then a else b : ℝ) : ℂ)) * e1) = Real.log b := by
    rw [logReDet_def]
    simp [e1, Matrix.mul_apply, Fin.sum_univ_two]
  have hAsum : A_sum = Matrix.diagonal fun i : Fin 2 ↦
      ((if i = 0 then 21 else 18 : ℝ) : ℂ) := by
    dsimp only [A_sum]; rw [hRtot]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hBsum : B_sum = Matrix.diagonal fun i : Fin 2 ↦
      ((if i = 0 then 15 else 13 : ℝ) : ℂ) := by
    dsimp only [B_sum]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hRint, threeULUserCounterexampleNetwork, Fin.sum_univ_three] <;> norm_num
  refine ⟨hT_psd, he0_inj, he1_inj, ?_, ?_⟩
  · rw [analogCombinerPencilObj_def, analogCombinerPencilObj_def, hAsum, hBsum,
      hquad1, hquad1, hquad0, hquad0,
      ← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · have hsum0 : analogCombinerObj threeULUserCounterexampleNetwork T Q b0 e0 =
        Real.log (49 / 16) := by
      rw [analogCombinerObj_def]
      change (∑ k : Fin 3, (1 : ℝ) *
        (logReDet (e0ᴴ * ulAntennaTotalCov threeULUserCounterexampleNetwork T Q b0 * e0) -
         logReDet (e0ᴴ *
           ulAntennaInterferenceCov threeULUserCounterexampleNetwork T Q b0 k * e0))) =
        Real.log (49 / 16)
      simp only [one_mul, Fin.sum_univ_three, hRtot, hRint]
      norm_num [hquad0]
      rw [show Real.log 7 - Real.log 4 + (Real.log 7 - Real.log 4) =
          Real.log (7 * 7) - Real.log (4 * 4) by
        rw [Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num)]; ring,
        ← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hsum1 : analogCombinerObj threeULUserCounterexampleNetwork T Q b0 e1 = Real.log 6 := by
      rw [analogCombinerObj_def]
      change (∑ k : Fin 3, (1 : ℝ) *
        (logReDet (e1ᴴ * ulAntennaTotalCov threeULUserCounterexampleNetwork T Q b0 * e1) -
         logReDet (e1ᴴ *
           ulAntennaInterferenceCov threeULUserCounterexampleNetwork T Q b0 k * e1))) =
        Real.log 6
      simp only [one_mul, Fin.sum_univ_three, hRtot, hRint]; norm_num [hquad1]
    rw [hsum0, hsum1]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Concrete 1-cell, 1-DL-user, `M_b = M_RF = 2` network instance whose `sigmaDL1`/`sigmaDL2`
realize `diag(4, 2)` and `I_2` in `erratum_thm2_network_realization`. -/
noncomputable abbrev thm2CounterexampleNet : MulticellFDNetwork :=
  { B := 1, D_b := fun _ ↦ 1, U_b := fun _ ↦ 0, M_b := fun _ ↦ 2, N_b := fun _ ↦ 1,
    M_RF := fun _ ↦ 2, N_RF := fun _ ↦ 1, N_dl := fun _ _ ↦ 2, M_ul := fun _ k ↦ Fin.elim0 k,
    d_dl := fun _ _ ↦ 2, d_ul := fun _ k ↦ Fin.elim0 k, n_phase := fun _ ↦ 4,
    k_ul := fun _ k ↦ Fin.elim0 k, beta_dl := fun _ _ ↦ 0, k_bs := fun _ ↦ 0,
    beta_bs := fun _ ↦ 0, sigma_bs_sq := fun _ ↦ 1, sigma_dl_sq := fun _ _ ↦ 1,
    w_ul := fun _ k ↦ Fin.elim0 k, w_dl := fun _ _ ↦ 1, p_ul := fun _ k ↦ Fin.elim0 k,
    p_bs := fun _ ↦ 1,
    H_bs_dl := fun _ _ _ ↦
      Matrix.diagonal fun i : Fin 2 ↦ ((if i.1 = 0 then (2 : ℝ) else Real.sqrt 2 : ℝ) : ℂ),
    H_ul_bs := fun _ _ k ↦ Fin.elim0 k, H_ci := fun _ _ _ k ↦ Fin.elim0 k,
    H_bs_bs := fun _ _ ↦ 0,
    sigma_bs_sq_pos := fun _ ↦ zero_lt_one, sigma_dl_sq_pos := fun _ _ ↦ zero_lt_one,
    k_ul_nonneg := fun _ k ↦ Fin.elim0 k, beta_dl_nonneg := fun _ _ ↦ le_rfl,
    k_bs_nonneg := fun _ ↦ le_rfl, beta_bs_nonneg := fun _ ↦ le_rfl,
    w_ul_nonneg := fun _ k ↦ Fin.elim0 k, w_dl_nonneg := fun _ _ ↦ zero_le_one,
    p_ul_nonneg := fun _ k ↦ Fin.elim0 k, p_bs_nonneg := fun _ ↦ zero_le_one,
    n_phase_pos := fun _ ↦ by decide }

/-- Network-level realization of `erratum_thm2_dominant_eigenvector_not_stationary`: the
matrices `S1 = diag(4, 2)` and `S2 = I_2` arise as `sigmaDL1` and `sigmaDL2` on a concrete
`MulticellFDNetwork` with strictly positive noise variances, rate weights, power budgets, and
multiplier `ψ_0 = 1`. -/
theorem erratum_thm2_network_realization :
    let F_hat : CombinerFamily thm2CounterexampleNet := fun _ ↦ 1
    let T_hat : ULCovFamily thm2CounterexampleNet := fun _ k ↦ Fin.elim0 k
    let Q_hat : DLCovFamily thm2CounterexampleNet := fun _ _ ↦ 0
    let psi : Fin thm2CounterexampleNet.B → ℝ := fun _ ↦ 1
    (∀ b, 0 < psi b) ∧ (∀ b j, 0 < thm2CounterexampleNet.w_dl b j) ∧
      (∀ b, 0 < thm2CounterexampleNet.p_bs b) ∧
      (∀ b k, (T_hat b k).PosSemidef) ∧ (∀ b j, (Q_hat b j).PosSemidef) ∧
      (∀ c, Function.Injective (F_hat c).mulVec) ∧
      sigmaDL1 thm2CounterexampleNet T_hat Q_hat 0 0 =
        (Matrix.diagonal fun i : Fin 2 ↦ ((if i.1 = 0 then 4 else 2 : ℝ) : ℂ)) ∧
      sigmaDL2 thm2CounterexampleNet F_hat T_hat Q_hat psi 0 0 = 1 := by
  intro F_hat T_hat Q_hat psi
  refine ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ k ↦ Fin.elim0 k, fun _ _ ↦ Matrix.PosSemidef.zero,
    fun _ x y hxy ↦ by simpa [F_hat] using hxy, ?_, ?_⟩
  · have hdi : dlInterferenceCov thm2CounterexampleNet T_hat Q_hat 0 0 = 1 := by
      rw [dlInterferenceCov_def, dlTotalCov_def, MulticellFDNetwork.H_dl_def]
      simp [thm2CounterexampleNet, Q_hat]
    rw [sigmaDL1_def, hdi, inv_one, Matrix.mul_one, MulticellFDNetwork.H_dl_def]
    simp only [thm2CounterexampleNet, diagonal_ofReal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i
    · simp only [↓reduceIte]; norm_num
    · simp only [one_ne_zero, ↓reduceIte, Complex.ofReal_ofNat]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  · have h0 : gradDLInCellUL thm2CounterexampleNet F_hat T_hat Q_hat 0 = 0 := by
      simp [gradDLInCellUL_def]
    have h1 : gradDLInCellDL thm2CounterexampleNet T_hat Q_hat 0 0 = 0 := by
      simp [gradDLInCellDL_def]
    have h2 : gradDLOutCellUL thm2CounterexampleNet F_hat T_hat Q_hat 0 = 0 := by
      simp [gradDLOutCellUL_def]
    have h3 : gradDLOutCellDL thm2CounterexampleNet T_hat Q_hat 0 = 0 := by
      simp [gradDLOutCellDL_def]
    rw [sigmaDL2_def, h0, h1, h2, h3]
    simp [psi]

/-- Concrete 1-cell, 1-UL-user, 2-receive-antenna network instance whose antenna-level
covariances realize `R_tot = diag(10, 1)` and `R_int = I_2` in
`erratum_analog_combiner_nonconcave_network_realization`. -/
noncomputable abbrev combinerNonconcaveNet : MulticellFDNetwork :=
  { B := 1, D_b := fun _ ↦ 0, U_b := fun _ ↦ 1, M_b := fun _ ↦ 1, N_b := fun _ ↦ 2,
    M_RF := fun _ ↦ 1, N_RF := fun _ ↦ 1, N_dl := fun _ j ↦ Fin.elim0 j, M_ul := fun _ _ ↦ 1,
    d_dl := fun _ j ↦ Fin.elim0 j, d_ul := fun _ _ ↦ 1, n_phase := fun _ ↦ 4,
    k_ul := fun _ _ ↦ 0, beta_dl := fun _ j ↦ Fin.elim0 j, k_bs := fun _ ↦ 0,
    beta_bs := fun _ ↦ 0, sigma_bs_sq := fun _ ↦ 1, sigma_dl_sq := fun _ j ↦ Fin.elim0 j,
    w_ul := fun _ _ ↦ 1, w_dl := fun _ j ↦ Fin.elim0 j, p_ul := fun _ _ ↦ 1, p_bs := fun _ ↦ 1,
    H_bs_dl := fun _ j _ ↦ Fin.elim0 j,
    H_ul_bs := fun _ _ _ ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i.1 = 0 then (3 : ℂ) else 0,
    H_ci := fun _ j _ _ ↦ Fin.elim0 j, H_bs_bs := fun _ _ ↦ 0,
    sigma_bs_sq_pos := fun _ ↦ zero_lt_one, sigma_dl_sq_pos := fun _ j ↦ Fin.elim0 j,
    k_ul_nonneg := fun _ _ ↦ le_rfl, beta_dl_nonneg := fun _ j ↦ Fin.elim0 j,
    k_bs_nonneg := fun _ ↦ le_rfl, beta_bs_nonneg := fun _ ↦ le_rfl,
    w_ul_nonneg := fun _ _ ↦ zero_le_one, w_dl_nonneg := fun _ j ↦ Fin.elim0 j,
    p_ul_nonneg := fun _ _ ↦ zero_le_one, p_bs_nonneg := fun _ ↦ zero_le_one,
    n_phase_pos := fun _ ↦ by decide }

/-- Network-level realization of `erratum_analog_combiner_nonconcave`: the antenna-level
covariances `R_tot = diag(10, 1)` and `R_int = I_2` arise from a concrete `MulticellFDNetwork`
with strictly positive thermal noise, weights, and power budgets. -/
theorem erratum_analog_combiner_nonconcave_network_realization :
    let T : ULCovFamily combinerNonconcaveNet := fun _ _ ↦ 1
    let Q : DLCovFamily combinerNonconcaveNet := fun _ j ↦ Fin.elim0 j
    (∀ b k, (T b k).PosSemidef) ∧ (∀ b j, (Q b j).PosSemidef) ∧
      ulAntennaTotalCov combinerNonconcaveNet T Q 0 =
        (Matrix.diagonal fun i : Fin 2 ↦ if i.1 = 0 then (10 : ℂ) else 1) ∧
      ulAntennaInterferenceCov combinerNonconcaveNet T Q 0 0 = 1 := by
  intro T Q
  refine ⟨fun _ _ ↦ Matrix.PosDef.one.posSemidef, fun _ j ↦ Fin.elim0 j, ?_, ?_⟩
  · rw [ulAntennaTotalCov_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [combinerNonconcaveNet, T, Matrix.mul_apply]; norm_num
  · rw [ulAntennaInterferenceCov_def, ulAntennaTotalCov_def, MulticellFDNetwork.H_ul_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [combinerNonconcaveNet, T, Matrix.mul_apply]

end Papers.arxiv_2112_02335
