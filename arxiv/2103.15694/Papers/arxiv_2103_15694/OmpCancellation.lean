module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musa Furkan Keskin, Henk Wymeersch, Visa
   Koivunen, "MIMO-OFDM Joint Radar-Communications: Is ICI Friend or Foe?", arXiv:2103.15694
   (v1), https://arxiv.org/abs/2103.15694. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15694.GlrtDetection

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# OMP Iterative Interference Cancellation and Algorithm 2 (GLRT-OMP)

Formalizes the orthogonal matching pursuit (OMP) iterative interference cancellation stage and
Algorithm 2 for multi-target joint CFO and channel estimation at a
fixed azimuth angle.

## Main declarations

- Stacked atoms & sparsity: `Papers.arxiv_2103_15694.ompAtomMatrix`, `channelStackEquiv`,
  `multiTargetApesObj`, `card_le_of_isUnit_ompAtomGram`, `isUnit_ompAtomGram_one`.
- Channel & optimality: `ompNullSpaceScm`, `ompChannelEstVec`, `ompClosedFormChannel`,
  `multiTargetApesObj_eq_quadForm_add_channelError`, `isLeast_multiTargetApesObj_joint`.
- Residual & Loewner order: `ompResidualSlice`, `ompResidualSlice_mulVec_eq_nullProjector`,
  `ompAtomMatrix_conjTranspose_mulVec_residual_eq_zero`, `nullProjector_le_of_range_le`,
  `ompNullSpaceScm_append_le`.
- Algorithm 2 loop: `OmpCancelState`, `ompResidualGlrtStat`, `ompResidualGlrtStat_nonneg`,
  `ompResidualGlrtStat_eq_angleCellLogGlrt`, `ompInit`, `ompStep`, `ompCancelLoop`,
  `ompCancelLoop_length_le`, `ompCancelLoop_residual_orthog`.

## Source correspondence

`arXiv:2103.15694v1`, Section IV-B, Eqs. `\label{eq_apes_multiple}`--
`\label{eq_residual}`, and Algorithm 2.

## Formalization Notes

None in the identities, optimality characterizations, Loewner inequalities, and invariants below.
-/

public section

namespace Papers.arxiv_2103_15694

open Matrix Complex Real
open scoped Matrix MatrixOrder ComplexOrder

/-! ### Multi-Target Stacked Atoms, Channel Equivalence, and Sparsity Rank Bound -/

/-- Stacked multi-target atom matrix `Φ_m^{(P)} = [D(ν₀) X̄_m ... D(ν_{P-1}) X̄_m]`. -/
noncomputable def ompAtomMatrix {N L P : ℕ} (hL : L ≤ N) (f_c T : ℝ) (ν : Fin P → ℝ)
    (x_m : Fin N → ℂ) : Matrix (Fin N) (Fin P × Fin L) ℂ :=
  Matrix.of fun n pℓ ↦ (iciMatrix N f_c T (ν pℓ.1) * transformedPilotMatrix N L hL x_m) n pℓ.2

lemma ompAtomMatrix_def {N L P : ℕ} (hL : L ≤ N) (f_c T : ℝ) (ν : Fin P → ℝ)
    (x_m : Fin N → ℂ) : ompAtomMatrix hL f_c T ν x_m = Matrix.of fun n pℓ ↦
      (iciMatrix N f_c T (ν pℓ.1) * transformedPilotMatrix N L hL x_m) n pℓ.2 := by rfl

@[simp] lemma ompAtomMatrix_apply {N L P : ℕ} (hL : L ≤ N) (f_c T : ℝ) (ν : Fin P → ℝ)
    (x_m : Fin N → ℂ) (n : Fin N) (pℓ : Fin P × Fin L) :
    ompAtomMatrix hL f_c T ν x_m n pℓ =
      (iciMatrix N f_c T (ν pℓ.1) * transformedPilotMatrix N L hL x_m) n pℓ.2 := by rfl

/-- Stacked channel vector `h̃_m^{(P)} = [h_{m,0}ᵀ ... h_{m,P-1}ᵀ]ᵀ` for symbol `m`. -/
def stackChannelCols {L M P : ℕ} (H : Fin P → Matrix (Fin L) (Fin M) ℂ) (m : Fin M) :
    Fin P × Fin L → ℂ := fun pℓ ↦ H pℓ.1 pℓ.2 m

lemma stackChannelCols_def {L M P : ℕ} (H : Fin P → Matrix (Fin L) (Fin M) ℂ) (m : Fin M) :
    stackChannelCols H m = fun pℓ ↦ H pℓ.1 pℓ.2 m := by rfl

@[simp] lemma stackChannelCols_apply {L M P : ℕ} (H : Fin P → Matrix (Fin L) (Fin M) ℂ)
    (m : Fin M) (pℓ : Fin P × Fin L) : stackChannelCols H m pℓ = H pℓ.1 pℓ.2 m := by rfl

/-- Inverse unstacking of per-symbol vectors `h̃_m^{(P)}` into channel matrices `{H_p}`. -/
def unstackChannelCols {L M P : ℕ} (H_tilde : Fin M → Fin P × Fin L → ℂ) :
    Fin P → Matrix (Fin L) (Fin M) ℂ := fun p ↦ Matrix.of fun ℓ m ↦ H_tilde m (p, ℓ)

lemma unstackChannelCols_def {L M P : ℕ} (H_tilde : Fin M → Fin P × Fin L → ℂ) :
    unstackChannelCols H_tilde = fun p ↦ Matrix.of fun ℓ m ↦ H_tilde m (p, ℓ) := by rfl

@[simp] lemma unstackChannelCols_apply {L M P : ℕ} (H_tilde : Fin M → Fin P × Fin L → ℂ)
    (p : Fin P) (ℓ : Fin L) (m : Fin M) :
    unstackChannelCols H_tilde p ℓ m = H_tilde m (p, ℓ) := by rfl

@[simp] lemma unstackChannelCols_stackChannelCols {L M P : ℕ}
    (H : Fin P → Matrix (Fin L) (Fin M) ℂ) :
    unstackChannelCols (stackChannelCols H) = H := by ext p ℓ m; rfl

@[simp] lemma stackChannelCols_unstackChannelCols {L M P : ℕ}
    (H_tilde : Fin M → Fin P × Fin L → ℂ) :
    stackChannelCols (unstackChannelCols H_tilde) = H_tilde := by ext m pℓ; rfl

/-- Equivalence between per-target channel families `{H_p}` and stacked channel vectors. -/
def channelStackEquiv (L M P : ℕ) :
    (Fin P → Matrix (Fin L) (Fin M) ℂ) ≃ (Fin M → Fin P × Fin L → ℂ) :=
  ⟨stackChannelCols, unstackChannelCols, unstackChannelCols_stackChannelCols,
    stackChannelCols_unstackChannelCols⟩

/-- Action of `Φ_m^{(P)}` on `h̃_m^{(P)}` equals `∑ p, D(ν_p) X̄_m h_{m,p}`. -/
theorem ompAtomMatrix_mulVec_eq_sum {N L M P : ℕ} (hL : L ≤ N) (f_c T : ℝ) (ν : Fin P → ℝ)
    (x_m : Fin N → ℂ) (H : Fin P → Matrix (Fin L) (Fin M) ℂ) (m : Fin M) :
    (ompAtomMatrix hL f_c T ν x_m).mulVec (stackChannelCols H m) =
      ∑ p : Fin P, (iciMatrix N f_c T (ν p) * transformedPilotMatrix N L hL x_m).mulVec
        (fun ℓ ↦ H p ℓ m) := by
  ext n; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, ompAtomMatrix_apply,
    stackChannelCols_apply, Fintype.sum_prod_type]

/-- Multi-target APES objective in summed form `∑_m ‖Ȳ_m w* - ∑_p D(ν_p) X̄_m h_{m,p}‖²`. -/
noncomputable def multiTargetApesObjSum {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (ν : Fin P → ℝ) (w : Fin N_R → ℂ) (H : Fin P → Matrix (Fin L) (Fin M) ℂ) : ℝ :=
  ∑ m : Fin M, vecNormSq ((Ybar m).mulVec (star w) - ∑ p : Fin P,
    (iciMatrix N f_c T (ν p) * transformedPilotMatrix N L hL (fun n ↦ X n m)).mulVec
      (fun ℓ ↦ H p ℓ m))

lemma multiTargetApesObjSum_def {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (w : Fin N_R → ℂ) (H : Fin P → Matrix (Fin L) (Fin M) ℂ) :
    multiTargetApesObjSum hL f_c T Ybar X ν w H =
      ∑ m : Fin M, vecNormSq ((Ybar m).mulVec (star w) - ∑ p : Fin P, (iciMatrix N f_c T (ν p) *
        transformedPilotMatrix N L hL (fun n ↦ X n m)).mulVec (fun ℓ ↦ H p ℓ m)) := by rfl

/-- Multi-target APES objective in stacked form `∑_m ‖Ȳ_m w* - Φ_m^{(P)} h̃_m^{(P)}‖²`. -/
noncomputable def multiTargetApesObj {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (ν : Fin P → ℝ) (w : Fin N_R → ℂ) (H_tilde : Fin M → Fin P × Fin L → ℂ) : ℝ :=
  ∑ m : Fin M, vecNormSq ((Ybar m).mulVec (star w) -
    (ompAtomMatrix hL f_c T ν (fun n ↦ X n m)).mulVec (H_tilde m))

lemma multiTargetApesObj_def {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (ν : Fin P → ℝ) (w : Fin N_R → ℂ) (H_tilde : Fin M → Fin P × Fin L → ℂ) :
    multiTargetApesObj hL f_c T Ybar X ν w H_tilde =
      ∑ m : Fin M, vecNormSq ((Ybar m).mulVec (star w) -
        (ompAtomMatrix hL f_c T ν (fun n ↦ X n m)).mulVec (H_tilde m)) := by rfl

/-- Nonnegativity of the stacked multi-target APES objective. -/
theorem multiTargetApesObj_nonneg {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (ν : Fin P → ℝ) (w : Fin N_R → ℂ) (H_tilde : Fin M → Fin P × Fin L → ℂ) :
    0 ≤ multiTargetApesObj hL f_c T Ybar X ν w H_tilde := by
  rw [multiTargetApesObj_def]; exact Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _

/-- Exact equivalence between the summed and stacked multi-target APES objectives. -/
theorem multiTargetApesObjSum_eq_multiTargetApesObj {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (ν : Fin P → ℝ) (w : Fin N_R → ℂ) (H : Fin P → Matrix (Fin L) (Fin M) ℂ) :
    multiTargetApesObjSum hL f_c T Ybar X ν w H =
      multiTargetApesObj hL f_c T Ybar X ν w (stackChannelCols H) := by
  rw [multiTargetApesObjSum_def, multiTargetApesObj_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [ompAtomMatrix_mulVec_eq_sum]

/-- Sparsity rank bound: invertibility of `(Φ_m^{(P)})ᴴ Φ_m^{(P)}` implies `P * L ≤ N`. -/
theorem card_le_of_isUnit_ompAtomGram {N L P : ℕ} {hL : L ≤ N} {f_c T : ℝ} {ν : Fin P → ℝ}
    {x_m : Fin N → ℂ}
    (hΦ : IsUnit ((ompAtomMatrix hL f_c T ν x_m)ᴴ * ompAtomMatrix hL f_c T ν x_m)) :
    P * L ≤ N := by
  have h1 := Matrix.rank_of_isUnit _ hΦ
  have h2 := Matrix.rank_conjTranspose_mul_self (ompAtomMatrix hL f_c T ν x_m)
  have h3 := Matrix.rank_le_card_height (ompAtomMatrix hL f_c T ν x_m)
  simp only [Fintype.card_prod, Fintype.card_fin] at h1 h3; omega

/-- Division form of the sparsity rank bound: `0 < L` and invertible Gram imply `P ≤ N / L`. -/
theorem card_le_div_of_isUnit_ompAtomGram {N L P : ℕ} {hL : L ≤ N} {f_c T : ℝ} {ν : Fin P → ℝ}
    {x_m : Fin N → ℂ} (hLpos : 0 < L)
    (hΦ : IsUnit ((ompAtomMatrix hL f_c T ν x_m)ᴴ * ompAtomMatrix hL f_c T ν x_m)) :
    P ≤ N / L :=
  (Nat.le_div_iff_mul_le hLpos).mpr (card_le_of_isUnit_ompAtomGram hΦ)

/-- Base case `P = 1`: `(Φ_m^{(1)})ᴴ Φ_m^{(1)}` is invertible when `∀ n, x_m n ≠ 0`. -/
theorem isUnit_ompAtomGram_one {N L : ℕ} [NeZero N] (hL : L ≤ N) (f_c T : ℝ) (ν : Fin 1 → ℝ)
    {x_m : Fin N → ℂ} (hx : ∀ n : Fin N, x_m n ≠ 0) :
    IsUnit ((ompAtomMatrix hL f_c T ν x_m)ᴴ * ompAtomMatrix hL f_c T ν x_m) := by
  refine (Matrix.PosDef.conjTranspose_mul_self _ fun u v huv ↦ ?_).isUnit
  have hzero : (ompAtomMatrix hL f_c T ν x_m).mulVec (u - v) = 0 := by
    simpa [Matrix.mulVec_sub, sub_eq_zero] using huv
  set X_m := transformedPilotMatrix N L hL x_m
  let d : Fin L → ℂ := fun ℓ ↦ u (0, ℓ) - v (0, ℓ)
  have hXd : (iciMatrix N f_c T (ν 0) * X_m).mulVec d = 0 := by
    ext n; simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, d, X_m]
      using congr_fun hzero n
  have hX_zero : X_m.mulVec d = 0 := by
    have hD := congr_arg (iciMatrix N f_c T (ν 0))ᴴ.mulVec hXd
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, conjTranspose_iciMatrix_mul_self,
      Matrix.one_mul, Matrix.mulVec_zero] at hD
  have hd0 : d = 0 := Matrix.mulVec_injective_of_isUnit
    (isUnit_conjTranspose_mul_transformedPilotMatrix hL hx) (show _ = _ *ᵥ 0 by
      rw [← Matrix.mulVec_mulVec, hX_zero, Matrix.mulVec_zero, Matrix.mulVec_zero])
  ext ⟨p, ℓ⟩; fin_cases p; exact sub_eq_zero.mp (congr_fun hd0 ℓ)

/-! ### Multi-Target Concentrated Channel, Null-Space SCM, and Joint Optimality -/

/-- Multi-target null-space SCM `Q^{(P)} = ∑_m Ȳ_mᴴ Π_{Φ_m^{(P)}}^⊥ Ȳ_m`. -/
noncomputable def ompNullSpaceScm {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (ν : Fin P → ℝ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  ∑ m : Fin M, (Ybar m)ᴴ * nullProjector (ompAtomMatrix hL f_c T ν (fun n ↦ X n m)) * Ybar m

lemma ompNullSpaceScm_def {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ) :
    ompNullSpaceScm hL f_c T Ybar X ν = ∑ m : Fin M, (Ybar m)ᴴ *
      nullProjector (ompAtomMatrix hL f_c T ν (fun n ↦ X n m)) * Ybar m := by rfl

/-- Hermitian symmetry of the multi-target null-space sample covariance matrix `Q^{(P)}`. -/
theorem isHermitian_ompNullSpaceScm {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ) :
    (ompNullSpaceScm hL f_c T Ybar X ν).IsHermitian := by
  rw [ompNullSpaceScm_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simp [Matrix.conjTranspose_mul, (isHermitian_nullProjector _).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `Q^{(P)}` when every stacked atom Gram matrix is invertible. -/
theorem posSemidef_ompNullSpaceScm {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (hΦ : ∀ m : Fin M, IsUnit ((ompAtomMatrix hL f_c T ν (fun n ↦ X n m))ᴴ *
      ompAtomMatrix hL f_c T ν (fun n ↦ X n m))) :
    (ompNullSpaceScm hL f_c T Ybar X ν).PosSemidef := by
  rw [ompNullSpaceScm_def]; exact Matrix.posSemidef_sum Finset.univ fun m _ ↦
    (posSemidef_nullProjector (hΦ m)).conjTranspose_mul_mul_same (Ybar m)

/-- Concentrated channel `[(Φ_m^{(P)})ᴴ Φ_m^{(P)}]⁻¹ (Φ_m^{(P)})ᴴ Ȳ_m w*` for symbol `m`. -/
noncomputable def ompChannelEstVec {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (m : Fin M) (w : Fin N_R → ℂ) : Fin P × Fin L → ℂ :=
  let Φ := ompAtomMatrix hL f_c T ν (fun n ↦ X n m)
  (Φᴴ * Φ)⁻¹.mulVec (Φᴴ.mulVec ((Ybar m).mulVec (star w)))

lemma ompChannelEstVec_def {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (m : Fin M) (w : Fin N_R → ℂ) :
    ompChannelEstVec hL f_c T Ybar X ν m w =
      let Φ := ompAtomMatrix hL f_c T ν (fun n ↦ X n m)
      (Φᴴ * Φ)⁻¹.mulVec (Φᴴ.mulVec ((Ybar m).mulVec (star w))) := by rfl

/-- Closed-form multi-target stacked channel estimate `ĥ̃_m^{(P)}` at angle `θ`. -/
noncomputable def ompClosedFormChannel {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (wavelength spacing θ : ℝ) (m : Fin M) : Fin P × Fin L → ℂ :=
  let a := ulaSteering N_R wavelength spacing θ
  let Qinv := (ompNullSpaceScm hL f_c T Ybar X ν)⁻¹
  let Φ := ompAtomMatrix hL f_c T ν (fun n ↦ X n m)
  (a ⬝ᵥ Qinv.mulVec (star a))⁻¹ •
    ((Φᴴ * Φ)⁻¹.mulVec (Φᴴ.mulVec ((Ybar m).mulVec (Qinv.mulVec (star a)))))

lemma ompClosedFormChannel_def {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (wavelength spacing θ : ℝ) (m : Fin M) :
    ompClosedFormChannel hL f_c T Ybar X ν wavelength spacing θ m =
      let a := ulaSteering N_R wavelength spacing θ
      let Qinv := (ompNullSpaceScm hL f_c T Ybar X ν)⁻¹
      let Φ := ompAtomMatrix hL f_c T ν (fun n ↦ X n m)
      (a ⬝ᵥ Qinv.mulVec (star a))⁻¹ •
        ((Φᴴ * Φ)⁻¹.mulVec (Φᴴ.mulVec ((Ybar m).mulVec (Qinv.mulVec (star a))))) := by rfl

/-- `ompClosedFormChannel` equals `ompChannelEstVec` evaluated at the Capon beamformer. -/
theorem ompClosedFormChannel_eq_ompChannelEstVec_capon {N M L N_R P : ℕ} (hL : L ≤ N)
    (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ) (wavelength spacing θ : ℝ) (m : Fin M) :
    ompClosedFormChannel hL f_c T Ybar X ν wavelength spacing θ m =
      ompChannelEstVec hL f_c T Ybar X ν m (caponBeamformer (ompNullSpaceScm hL f_c T Ybar X ν)
        (ulaSteering N_R wavelength spacing θ)) := by
  rw [ompClosedFormChannel_def, ompChannelEstVec_def, star_caponBeamformer_of_isHermitian
    (isHermitian_ompNullSpaceScm hL f_c T Ybar X ν)]; simp only [Matrix.mulVec_smul]

private lemma vecNormSq_sub_of_orthog {ι : Type*} [Fintype ι] {u v : ι → ℂ}
    (huv : star u ⬝ᵥ v = 0) : vecNormSq (u - v) = vecNormSq u + vecNormSq v := by
  have hvu : star v ⬝ᵥ u = 0 := by
    simpa [dotProduct, star_sum, mul_comm] using congr_arg star huv
  have hdot : star (u - v) ⬝ᵥ (u - v) = star u ⬝ᵥ u + star v ⬝ᵥ v := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, huv, hvu]; ring
  simp only [vecNormSq_eq_re_dotProduct, hdot, Complex.add_re]

/-- Concentrates `multiTargetApesObj` into `(wᵀ Q^{(P)} w*).re` plus squared channel error. -/
theorem multiTargetApesObj_eq_quadForm_add_channelError {N M L N_R P : ℕ} (hL : L ≤ N)
    (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (ν : Fin P → ℝ) (hΦ : ∀ m : Fin M, IsUnit ((ompAtomMatrix hL f_c T ν (fun n ↦ X n m))ᴴ *
      ompAtomMatrix hL f_c T ν (fun n ↦ X n m)))
    (w : Fin N_R → ℂ) (H_tilde : Fin M → Fin P × Fin L → ℂ) :
    multiTargetApesObj hL f_c T Ybar X ν w H_tilde =
      RCLike.re (w ⬝ᵥ (ompNullSpaceScm hL f_c T Ybar X ν).mulVec (star w)) +
        ∑ m : Fin M, vecNormSq ((ompAtomMatrix hL f_c T ν (fun n ↦ X n m)).mulVec
          (H_tilde m - ompChannelEstVec hL f_c T Ybar X ν m w)) := by
  rw [multiTargetApesObj_def, ompNullSpaceScm_def]
  simp only [Matrix.sum_mulVec, dotProduct_sum, map_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set Φ := ompAtomMatrix hL f_c T ν (fun n ↦ X n m); set y_m := (Ybar m).mulVec (star w)
  have hproj : Φ.mulVec (ompChannelEstVec hL f_c T Ybar X ν m w) =
      (rangeProjector Φ).mulVec y_m := by
    simp only [ompChannelEstVec_def, rangeProjector_def, y_m, Φ, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  have hdiff : y_m - Φ.mulVec (H_tilde m) = (nullProjector Φ).mulVec y_m -
      Φ.mulVec (H_tilde m - ompChannelEstVec hL f_c T Ybar X ν m w) := by
    rw [Matrix.mulVec_sub, hproj]
    nth_rw 1 [show y_m = (rangeProjector Φ).mulVec y_m + (nullProjector Φ).mulVec y_m by
      rw [← Matrix.add_mulVec, rangeProjector_add_nullProjector, Matrix.one_mulVec]]; abel
  have horth : star ((nullProjector Φ).mulVec y_m) ⬝ᵥ
      Φ.mulVec (H_tilde m - ompChannelEstVec hL f_c T Ybar X ν m w) = 0 := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      show (nullProjector Φ)ᴴ * Φ = 0 by
        rw [(isHermitian_nullProjector Φ).eq, nullProjector_mul_matrix (hΦ m)],
      Matrix.vecMul_zero, zero_dotProduct]
  rw [hdiff, vecNormSq_sub_of_orthog horth]; congr 1
  set A := nullProjector Φ * Ybar m
  have hAA : Aᴴ * A = (Ybar m)ᴴ * nullProjector Φ * Ybar m := by
    simp only [A, Matrix.conjTranspose_mul, (isHermitian_nullProjector Φ).eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (nullProjector Φ), nullProjector_mul_self (hΦ m)]
  rw [show (nullProjector Φ).mulVec y_m = A.mulVec (star w) by
      simp [A, y_m, Matrix.mulVec_mulVec],
    vecNormSq_eq_re_dotProduct, Matrix.star_mulVec, star_star, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hAA]; rfl

/-- Evaluating `multiTargetApesObj` at `ompChannelEstVec` gives the null-space SCM form. -/
theorem multiTargetApesObj_channelEst {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (hΦ : ∀ m : Fin M, IsUnit ((ompAtomMatrix hL f_c T ν (fun n ↦ X n m))ᴴ *
      ompAtomMatrix hL f_c T ν (fun n ↦ X n m))) (w : Fin N_R → ℂ) :
    multiTargetApesObj hL f_c T Ybar X ν w (fun m ↦ ompChannelEstVec hL f_c T Ybar X ν m w) =
      RCLike.re (w ⬝ᵥ (ompNullSpaceScm hL f_c T Ybar X ν).mulVec (star w)) := by
  rw [multiTargetApesObj_eq_quadForm_add_channelError hL f_c T Ybar X ν hΦ]; simp

/-- `multiTargetApesObj` at Capon/APES minimizer equals `(caponQuadMetric Q^{(P)} a_R)⁻¹`. -/
theorem multiTargetApesObj_capon_eq_inv_caponQuadMetric {N M L N_R P : ℕ} [NeZero N_R]
    (hL : L ≤ N) (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (hΦ : ∀ m : Fin M, IsUnit ((ompAtomMatrix hL f_c T ν (fun n ↦ X n m))ᴴ *
      ompAtomMatrix hL f_c T ν (fun n ↦ X n m)))
    (wavelength spacing θ : ℝ) (hQ : (ompNullSpaceScm hL f_c T Ybar X ν).PosDef) :
    multiTargetApesObj hL f_c T Ybar X ν (caponBeamformer (ompNullSpaceScm hL f_c T Ybar X ν)
          (ulaSteering N_R wavelength spacing θ))
        (ompClosedFormChannel hL f_c T Ybar X ν wavelength spacing θ) =
      (caponQuadMetric (ompNullSpaceScm hL f_c T Ybar X ν)
        (ulaSteering N_R wavelength spacing θ))⁻¹ := by
  rw [show ompClosedFormChannel hL f_c T Ybar X ν wavelength spacing θ = fun m ↦
      ompChannelEstVec hL f_c T Ybar X ν m (caponBeamformer (ompNullSpaceScm hL f_c T Ybar X ν)
        (ulaSteering N_R wavelength spacing θ)) from funext fun m ↦
      ompClosedFormChannel_eq_ompChannelEstVec_capon hL f_c T Ybar X ν wavelength spacing θ m,
    multiTargetApesObj_channelEst hL f_c T Ybar X ν hΦ, caponQuadMetric_def]
  exact (caponQuadForm_eq_inv_re_iff hQ (ulaSteering_ne_zero N_R wavelength spacing θ)
    (star_caponBeamformer_dotProduct hQ (ulaSteering_ne_zero N_R wavelength spacing θ))).mpr rfl

/-- Joint optimality of `caponBeamformer` and `ompClosedFormChannel` for `multiTargetApesObj`. -/
theorem isLeast_multiTargetApesObj_joint {N M L N_R P : ℕ} [NeZero N_R]
    (hL : L ≤ N) (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (hΦ : ∀ m : Fin M, IsUnit ((ompAtomMatrix hL f_c T ν (fun n ↦ X n m))ᴴ *
      ompAtomMatrix hL f_c T ν (fun n ↦ X n m)))
    (wavelength spacing θ : ℝ) (hQ : (ompNullSpaceScm hL f_c T Ybar X ν).PosDef) :
    IsLeast {r : ℝ | ∃ w ∈ steeringConstraintSet N_R wavelength spacing θ,
        ∃ H_tilde : Fin M → Fin P × Fin L → ℂ,
          r = multiTargetApesObj hL f_c T Ybar X ν w H_tilde}
      (caponQuadMetric (ompNullSpaceScm hL f_c T Ybar X ν)
        (ulaSteering N_R wavelength spacing θ))⁻¹ := by
  refine ⟨⟨caponBeamformer (ompNullSpaceScm hL f_c T Ybar X ν)
      (ulaSteering N_R wavelength spacing θ),
    caponBeamformer_mem_steeringConstraintSet hQ wavelength spacing θ,
    ompClosedFormChannel hL f_c T Ybar X ν wavelength spacing θ,
    (multiTargetApesObj_capon_eq_inv_caponQuadMetric hL f_c T Ybar X ν hΦ
      wavelength spacing θ hQ).symm⟩, ?_⟩
  rintro _ ⟨w, hw, H_tilde, rfl⟩
  rw [multiTargetApesObj_eq_quadForm_add_channelError hL f_c T Ybar X ν hΦ w H_tilde,
    caponQuadMetric_def]
  refine ((isLeast_caponQuadForm_steeringConstraintSet hQ wavelength spacing θ).2
    ⟨w, hw, rfl⟩).trans ?_
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _)

/-! ### OMP Residue Update, Exact Orthogonality, and Loewner Monotonicity -/

/-- OMP residual observation slice `Ȳ_m^{(P)} = Ȳ_m - Φ_m^{(P)} ĥ̃_m^{(P)} a_R(θ)ᵀ`. -/
noncomputable def ompResidualSlice {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (wavelength spacing θ : ℝ) (m : Fin M) : Matrix (Fin N) (Fin N_R) ℂ :=
  Ybar m - unconjOuterProd ((ompAtomMatrix hL f_c T ν (fun n ↦ X n m)).mulVec
    (ompClosedFormChannel hL f_c T Ybar X ν wavelength spacing θ m))
    (ulaSteering N_R wavelength spacing θ)

lemma ompResidualSlice_def {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (wavelength spacing θ : ℝ) (m : Fin M) :
    ompResidualSlice hL f_c T Ybar X ν wavelength spacing θ m = Ybar m - unconjOuterProd
      ((ompAtomMatrix hL f_c T ν (fun n ↦ X n m)).mulVec
        (ompClosedFormChannel hL f_c T Ybar X ν wavelength spacing θ m))
      (ulaSteering N_R wavelength spacing θ) := by rfl

/-- Applying `Φ_m^{(P)}` to `ompChannelEstVec` projects `Ȳ_m w*` onto `range(Φ_m^{(P)})`. -/
theorem ompAtomMatrix_mulVec_ompChannelEstVec_eq {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (m : Fin M) (w : Fin N_R → ℂ) :
    (ompAtomMatrix hL f_c T ν (fun n ↦ X n m)).mulVec
        (ompChannelEstVec hL f_c T Ybar X ν m w) =
      (rangeProjector (ompAtomMatrix hL f_c T ν (fun n ↦ X n m))).mulVec
        ((Ybar m).mulVec (star w)) := by
  simp only [ompChannelEstVec_def, rangeProjector_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Beamformed OMP residual `Ȳ_m^{(P)} ŵ*` equals `Π_{Φ_m^{(P)}}^⊥ (Ȳ_m ŵ*)`. -/
theorem ompResidualSlice_mulVec_eq_nullProjector {N M L N_R P : ℕ} [NeZero N_R]
    (hL : L ≤ N) (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ) (wavelength spacing θ : ℝ)
    (hQ : (ompNullSpaceScm hL f_c T Ybar X ν).PosDef) (m : Fin M) :
    let w_hat := caponBeamformer (ompNullSpaceScm hL f_c T Ybar X ν)
      (ulaSteering N_R wavelength spacing θ)
    (ompResidualSlice hL f_c T Ybar X ν wavelength spacing θ m).mulVec (star w_hat) =
      (nullProjector (ompAtomMatrix hL f_c T ν (fun n ↦ X n m))).mulVec
        ((Ybar m).mulVec (star w_hat)) := by
  intro w_hat
  have hcon : ulaSteering N_R wavelength spacing θ ⬝ᵥ star w_hat = 1 := by
    rw [dotProduct_comm]
    exact star_caponBeamformer_dotProduct hQ (ulaSteering_ne_zero N_R wavelength spacing θ)
  rw [ompResidualSlice_def, Matrix.sub_mulVec, unconjOuterProd_mulVec, hcon, one_smul,
    ompClosedFormChannel_eq_ompChannelEstVec_capon, ompAtomMatrix_mulVec_ompChannelEstVec_eq,
    nullProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Exact orthogonality of the beamformed OMP residual: `(Φ_m^{(P)})ᴴ Ȳ_m^{(P)} ŵ* = 0`. -/
theorem ompAtomMatrix_conjTranspose_mulVec_residual_eq_zero {N M L N_R P : ℕ} [NeZero N_R]
    (hL : L ≤ N) (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (hΦ : ∀ m : Fin M, IsUnit ((ompAtomMatrix hL f_c T ν (fun n ↦ X n m))ᴴ *
      ompAtomMatrix hL f_c T ν (fun n ↦ X n m)))
    (wavelength spacing θ : ℝ) (hQ : (ompNullSpaceScm hL f_c T Ybar X ν).PosDef) (m : Fin M) :
    let w_hat := caponBeamformer (ompNullSpaceScm hL f_c T Ybar X ν)
      (ulaSteering N_R wavelength spacing θ)
    (ompAtomMatrix hL f_c T ν (fun n ↦ X n m))ᴴ.mulVec
      ((ompResidualSlice hL f_c T Ybar X ν wavelength spacing θ m).mulVec (star w_hat)) = 0 := by
  intro w_hat
  rw [ompResidualSlice_mulVec_eq_nullProjector hL f_c T Ybar X ν wavelength spacing θ hQ m,
    Matrix.mulVec_mulVec, conjTranspose_mul_nullProjector (hΦ m), Matrix.zero_mulVec]

/-- Per-atom orthogonality of the beamformed OMP residual: `(D(ν_p) X̄_m)ᴴ Ȳ_m^{(P)} ŵ* = 0`. -/
theorem atom_conjTranspose_mulVec_residual_eq_zero {N M L N_R P : ℕ} [NeZero N_R]
    (hL : L ≤ N) (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (hΦ : ∀ m : Fin M, IsUnit ((ompAtomMatrix hL f_c T ν (fun n ↦ X n m))ᴴ *
      ompAtomMatrix hL f_c T ν (fun n ↦ X n m))) (wavelength spacing θ : ℝ)
    (hQ : (ompNullSpaceScm hL f_c T Ybar X ν).PosDef) (m : Fin M) (p : Fin P) :
    let w_hat := caponBeamformer (ompNullSpaceScm hL f_c T Ybar X ν)
      (ulaSteering N_R wavelength spacing θ)
    (iciMatrix N f_c T (ν p) * transformedPilotMatrix N L hL (fun n ↦ X n m))ᴴ.mulVec
      ((ompResidualSlice hL f_c T Ybar X ν wavelength spacing θ m).mulVec (star w_hat)) = 0 := by
  intro w_hat
  have horth := ompAtomMatrix_conjTranspose_mulVec_residual_eq_zero hL f_c T Ybar X ν hΦ
    wavelength spacing θ hQ m
  ext ℓ
  simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using congr_fun horth (p, ℓ)

/-- Quadratic form of the residual SCM `R^{(P)}` at `ŵ` equals that of `Q^{(P)}` at `ŵ`. -/
theorem residualScm_caponQuadForm_eq_ompNullSpaceScm {N M L N_R P : ℕ} [NeZero N_R]
    (hL : L ≤ N) (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (ν : Fin P → ℝ)
    (hΦ : ∀ m : Fin M, IsUnit ((ompAtomMatrix hL f_c T ν (fun n ↦ X n m))ᴴ *
      ompAtomMatrix hL f_c T ν (fun n ↦ X n m)))
    (wavelength spacing θ : ℝ) (hQ : (ompNullSpaceScm hL f_c T Ybar X ν).PosDef) :
    let w_hat := caponBeamformer (ompNullSpaceScm hL f_c T Ybar X ν)
      (ulaSteering N_R wavelength spacing θ)
    w_hat ⬝ᵥ (spatialCovMatrix
        (ompResidualSlice hL f_c T Ybar X ν wavelength spacing θ)).mulVec (star w_hat) =
      w_hat ⬝ᵥ (ompNullSpaceScm hL f_c T Ybar X ν).mulVec (star w_hat) := by
  intro w_hat
  rw [spatialCovMatrix_def, ompNullSpaceScm_def, Matrix.sum_mulVec, Matrix.sum_mulVec,
    dotProduct_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set Yres := ompResidualSlice hL f_c T Ybar X ν wavelength spacing θ m
  set Φ := ompAtomMatrix hL f_c T ν (fun n ↦ X n m); set A := nullProjector Φ * Ybar m
  have hres : Yres.mulVec (star w_hat) = A.mulVec (star w_hat) := by
    dsimp only [Yres, A, Φ, w_hat]
    rw [ompResidualSlice_mulVec_eq_nullProjector hL f_c T Ybar X ν wavelength spacing θ hQ m,
      Matrix.mulVec_mulVec]
  have hAA : Aᴴ * A = (Ybar m)ᴴ * nullProjector Φ * Ybar m := by
    simp only [A, Matrix.conjTranspose_mul, (isHermitian_nullProjector Φ).eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (nullProjector Φ), nullProjector_mul_self (hΦ m)]
  rw [show w_hat ⬝ᵥ (Yresᴴ * Yres).mulVec (star w_hat) =
      star (Yres.mulVec (star w_hat)) ⬝ᵥ Yres.mulVec (star w_hat) by
    rw [Matrix.star_mulVec, star_star, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec], hres,
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, star_star, hAA]

/-- Loewner monotonicity: `range(A) ≤ range(B)` with invertible Grams gives `Π_B^⊥ ≤ Π_A^⊥`. -/
theorem nullProjector_le_of_range_le {m n₁ n₂ : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq m] [DecidableEq n₁] [DecidableEq n₂] {A : Matrix m n₁ ℂ} {B : Matrix m n₂ ℂ}
    (hA : IsUnit (Aᴴ * A)) (hB : IsUnit (Bᴴ * B))
    (hrange : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    nullProjector B ≤ nullProjector A := by
  have hBA_vec : ∀ v : m → ℂ, (rangeProjector B * rangeProjector A).mulVec v =
      (rangeProjector A).mulVec v := by
    intro v
    have hmem : (rangeProjector A).mulVec v ∈ LinearMap.range A.mulVecLin := by
      refine ⟨(Aᴴ * A)⁻¹.mulVec (Aᴴ.mulVec v), ?_⟩; change A.mulVec _ = _
      simp only [rangeProjector_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    obtain ⟨z, hz⟩ := hrange hmem; change B.mulVec z = (rangeProjector A).mulVec v at hz
    rw [← Matrix.mulVec_mulVec, ← hz, Matrix.mulVec_mulVec, rangeProjector_mul_matrix hB]
  have hBA : rangeProjector B * rangeProjector A = rangeProjector A := by
    ext i j
    simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using congr_fun (hBA_vec (Pi.single j 1)) i
  have hAB : rangeProjector A * rangeProjector B = rangeProjector A := by
    simpa only [Matrix.conjTranspose_mul, (isHermitian_rangeProjector A).eq,
      (isHermitian_rangeProjector B).eq] using congr_arg Matrix.conjTranspose hBA
  have hdiff_idem : (rangeProjector B - rangeProjector A)ᴴ *
      (rangeProjector B - rangeProjector A) = rangeProjector B - rangeProjector A := by
    rw [Matrix.conjTranspose_sub, (isHermitian_rangeProjector B).eq,
      (isHermitian_rangeProjector A).eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      rangeProjector_mul_self hB, rangeProjector_mul_self hA, hBA, hAB]; abel
  rw [Matrix.le_iff, nullProjector_def, nullProjector_def, show (1 - rangeProjector A) -
      (1 - rangeProjector B) = rangeProjector B - rangeProjector A by abel, ← hdiff_idem]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Appending a CFO atom `ν_new` via `Fin.snoc` enlarges the column space of `ompAtomMatrix`. -/
theorem ompAtomMatrix_snoc_mulVec_range_le {N L P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (ν : Fin P → ℝ) (ν_new : ℝ) (x_m : Fin N → ℂ) :
    LinearMap.range (ompAtomMatrix hL f_c T ν x_m).mulVecLin ≤
      LinearMap.range (ompAtomMatrix hL f_c T (Fin.snoc ν ν_new) x_m).mulVecLin := by
  rintro _ ⟨u, rfl⟩
  refine ⟨fun pℓ ↦ Fin.lastCases 0 (fun p ↦ u (p, pℓ.2)) pℓ.1, ?_⟩
  change (ompAtomMatrix hL f_c T (Fin.snoc ν ν_new) x_m).mulVec _ =
    (ompAtomMatrix hL f_c T ν x_m).mulVec u
  ext n; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ompAtomMatrix_apply,
    Fin.sum_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, mul_zero, Finset.sum_const_zero, add_zero]

/-- Invertibility of `(Φ_m^{(P+1)})ᴴ Φ_m^{(P+1)}` implies that of `(Φ_m^{(P)})ᴴ Φ_m^{(P)}`. -/
theorem isUnit_ompAtomGram_of_snoc {N L P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (ν : Fin P → ℝ) (ν_new : ℝ) (x_m : Fin N → ℂ)
    (hΦ : IsUnit ((ompAtomMatrix hL f_c T (Fin.snoc ν ν_new) x_m)ᴴ *
      ompAtomMatrix hL f_c T (Fin.snoc ν ν_new) x_m)) :
    IsUnit ((ompAtomMatrix hL f_c T ν x_m)ᴴ * ompAtomMatrix hL f_c T ν x_m) := by
  refine (Matrix.PosDef.conjTranspose_mul_self _ fun u₁ u₂ hu ↦ ?_).isUnit
  have hzero : (ompAtomMatrix hL f_c T ν x_m).mulVec (u₁ - u₂) = 0 := by
    simpa [Matrix.mulVec_sub, sub_eq_zero] using hu
  let v : Fin (P + 1) × Fin L → ℂ :=
    fun pℓ ↦ Fin.lastCases 0 (fun p ↦ (u₁ - u₂) (p, pℓ.2)) pℓ.1
  have hv_zero : (ompAtomMatrix hL f_c T (Fin.snoc ν ν_new) x_m).mulVec v = 0 := by
    ext n; simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_castSucc,
      Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.snoc_last, v] using
      congr_fun hzero n
  have hv0 : v = 0 := Matrix.mulVec_injective_of_isUnit hΦ
    (show _ = _ *ᵥ 0 by simp only [← Matrix.mulVec_mulVec, hv_zero, Matrix.mulVec_zero])
  ext ⟨p, ℓ⟩; simpa [v, Fin.lastCases_castSucc, sub_eq_zero] using congr_fun hv0 (p.castSucc, ℓ)

/-- Loewner monotonicity of `ompNullSpaceScm` under atom augmentation: `Q^{(P+1)} ≤ Q^{(P)}`. -/
theorem ompNullSpaceScm_append_le {N M L N_R P : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (ν : Fin P → ℝ) (ν_new : ℝ)
    (hΦ : ∀ m : Fin M, IsUnit ((ompAtomMatrix hL f_c T (Fin.snoc ν ν_new) (fun n ↦ X n m))ᴴ *
      ompAtomMatrix hL f_c T (Fin.snoc ν ν_new) (fun n ↦ X n m))) :
    ompNullSpaceScm hL f_c T Ybar X (Fin.snoc ν ν_new) ≤ ompNullSpaceScm hL f_c T Ybar X ν := by
  rw [Matrix.le_iff, ompNullSpaceScm_def, ompNullSpaceScm_def, ← Finset.sum_sub_distrib]
  refine Matrix.posSemidef_sum Finset.univ fun m _ ↦ ?_
  have hle := nullProjector_le_of_range_le
    (isUnit_ompAtomGram_of_snoc hL f_c T ν ν_new (fun n ↦ X n m) (hΦ m)) (hΦ m)
    (ompAtomMatrix_snoc_mulVec_range_le hL f_c T ν ν_new (fun n ↦ X n m))
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using
    (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same (Ybar m)

/-! ### Algorithm 2 Formal Loop: Joint GLRT Detection and OMP Interference Cancellation -/

/-- GLRT log-likelihood ratio statistic `Λ_log` on residual `Yres` for CFO `ν` (`Eq. (49)`). -/
noncomputable def ompResidualGlrtStat {N M L N_R : ℕ} (hL : L ≤ N) (f_c T σ_sq : ℝ)
    (Yres : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ ν : ℝ) : ℝ :=
  let a := ulaSteering N_R wavelength spacing θ
  σ_sq⁻¹ * ((caponQuadMetric (spatialCovMatrix Yres) a)⁻¹ -
    (caponQuadMetric (nullSpaceScm f_c T Yres
      (fun m ↦ transformedPilotMatrix N L hL (fun n ↦ X n m)) ν) a)⁻¹)

lemma ompResidualGlrtStat_def {N M L N_R : ℕ} (hL : L ≤ N) (f_c T σ_sq : ℝ)
    (Yres : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ ν : ℝ) :
    ompResidualGlrtStat hL f_c T σ_sq Yres X wavelength spacing θ ν =
      let a := ulaSteering N_R wavelength spacing θ
      σ_sq⁻¹ * ((caponQuadMetric (spatialCovMatrix Yres) a)⁻¹ -
        (caponQuadMetric (nullSpaceScm f_c T Yres
          (fun m ↦ transformedPilotMatrix N L hL (fun n ↦ X n m)) ν) a)⁻¹) := by rfl

/-- Nonnegativity of `ompResidualGlrtStat` via `Q(ν) ≤ R` and Loewner inversion antitonicity. -/
theorem ompResidualGlrtStat_nonneg {N M L N_R : ℕ} [NeZero N_R] (hL : L ≤ N)
    {f_c T σ_sq : ℝ} (hσ : 0 ≤ σ_sq) (Yres : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (wavelength spacing θ ν : ℝ)
    (hX : ∀ m : Fin M, IsUnit ((transformedPilotMatrix N L hL (fun n ↦ X n m))ᴴ *
      transformedPilotMatrix N L hL (fun n ↦ X n m)))
    (hQ : (nullSpaceScm f_c T Yres
      (fun m ↦ transformedPilotMatrix N L hL (fun n ↦ X n m)) ν).PosDef) :
    0 ≤ ompResidualGlrtStat hL f_c T σ_sq Yres X wavelength spacing θ ν := by
  set a := ulaSteering N_R wavelength spacing θ; set R := spatialCovMatrix Yres
  set Qν := nullSpaceScm f_c T Yres (fun m ↦ transformedPilotMatrix N L hL (fun n ↦ X n m)) ν
  have hQR : Qν ≤ R := nullSpaceScm_le_spatialCovMatrix f_c T Yres hX ν
  have hR_pos : R.PosDef := by
    simpa only [add_sub_cancel] using hQ.add_posSemidef (Matrix.le_iff.mp hQR)
  have hquad_le : caponQuadMetric R a ≤ caponQuadMetric Qν a := by
    rw [caponQuadMetric_def, caponQuadMetric_def]
    have hre := (Matrix.le_iff.mp (hQ.transpose.inv_le_inv
      (Matrix.le_iff.mpr (Matrix.le_iff.mp hQR).transpose))).re_dotProduct_nonneg a
    rwa [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hre
  rw [ompResidualGlrtStat_def]
  exact mul_nonneg (inv_nonneg.mpr hσ) (sub_nonneg.mpr
    (inv_anti₀ (caponQuadMetric_pos hR_pos (ulaSteering_ne_zero N_R _ _ _)) hquad_le))

/-- At a maximizing CFO `ν₀ ∈ S`, `ompResidualGlrtStat` coincides with `angleCellLogGlrt`. -/
theorem ompResidualGlrtStat_eq_angleCellLogGlrt {N M L N_R : ℕ} [NeZero N_R] (hL : L ≤ N)
    {f_c T σ_bar : ℝ} (hσ : 0 < σ_bar) (Yres : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (wavelength spacing θ : ℝ)
    (hX : ∀ m : Fin M, IsUnit ((transformedPilotMatrix N L hL (fun n ↦ X n m))ᴴ *
      transformedPilotMatrix N L hL (fun n ↦ X n m)))
    {S : Set ℝ} (hQ : ∀ ν ∈ S, (nullSpaceScm f_c T Yres
      (fun m ↦ transformedPilotMatrix N L hL (fun n ↦ X n m)) ν).PosDef)
    {ν₀ : ℝ} (hν₀ : ν₀ ∈ S) (hmax : ∀ ν ∈ S,
      apesCfoMetric f_c T Yres (fun m ↦ transformedPilotMatrix N L hL (fun n ↦ X n m))
        wavelength spacing θ ν ≤
      apesCfoMetric f_c T Yres (fun m ↦ transformedPilotMatrix N L hL (fun n ↦ X n m))
        wavelength spacing θ ν₀) :
    ompResidualGlrtStat hL f_c T (σ_bar ^ 2) Yres X wavelength spacing θ ν₀ =
      angleCellLogGlrt wavelength spacing f_c T θ σ_bar Yres
        (fun m ↦ transformedPilotMatrix N L hL (fun n ↦ X n m)) S := by
  let Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ :=
    fun m ↦ transformedPilotMatrix N L hL (fun n ↦ X n m)
  have hR := posDef_spatialCovMatrix_of_posDef_nullSpaceScm f_c T Yres hX (hQ ν₀ hν₀)
  have hMax : IsGreatest ((apesCfoMetric f_c T Yres Xbar wavelength spacing θ) '' S)
      (apesCfoMetric f_c T Yres Xbar wavelength spacing θ ν₀) :=
    ⟨⟨ν₀, hν₀, rfl⟩, by rintro _ ⟨ν, hν, rfl⟩; exact hmax ν hν⟩
  rw [angleCellLogGlrt_eq_capon_sub_apes wavelength spacing f_c T θ σ_bar Yres hR hX hQ hσ hMax,
    ompResidualGlrtStat_def]
  dsimp only
  rw [caponQuadMetric_def, caponQuadMetric_def, ← apesCfoMetric_def]
  ring

/-- State of Algorithm 2: atoms `atoms`, residuals `Yres`, channels. -/
structure OmpCancelState (N M L N_R : ℕ) where
  /-- List of CFO atoms selected in previous OMP iterations. -/
  atoms : List ℝ
  /-- Current space/fast-time residual observation slices `Ȳ_m^{(P)}`. -/
  Yres : Fin M → Matrix (Fin N) (Fin N_R) ℂ
  /-- Updated `L × M` time-domain channel estimates for each selected CFO atom. -/
  channels : List (Matrix (Fin L) (Fin M) ℂ)

/-- Vector view `Fin s.atoms.length → ℝ` of the detected CFO atoms in `s`. -/
def OmpCancelState.atomVec {N M L N_R : ℕ} (s : OmpCancelState N M L N_R) :
    Fin s.atoms.length → ℝ := fun p ↦ s.atoms[p]

lemma OmpCancelState.atomVec_def {N M L N_R : ℕ} (s : OmpCancelState N M L N_R) :
    s.atomVec = fun p : Fin s.atoms.length ↦ s.atoms[p] := by rfl

@[simp] lemma OmpCancelState.atomVec_apply {N M L N_R : ℕ} (s : OmpCancelState N M L N_R)
    (p : Fin s.atoms.length) : s.atomVec p = s.atoms[p] := by rfl

/-- Initial state `P = 0`, `A = ∅`, `Ȳ_m^{(0)} = Ȳ_m` of Algorithm 2. -/
def ompInit (L : ℕ) {N M N_R : ℕ} (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    OmpCancelState N M L N_R := ⟨[], Ybar, []⟩

lemma ompInit_def (L : ℕ) {N M N_R : ℕ} (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    ompInit L Ybar = ⟨[], Ybar, []⟩ := by rfl

@[simp] lemma ompInit_atoms (L : ℕ) {N M N_R : ℕ} (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    (ompInit L Ybar).atoms = [] := by rfl

@[simp] lemma ompInit_Yres (L : ℕ) {N M N_R : ℕ} (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    (ompInit L Ybar).Yres = Ybar := by rfl

@[simp] lemma ompInit_channels (L : ℕ) {N M N_R : ℕ} (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    (ompInit L Ybar).channels = [] := by rfl

/-- OMP step: append `ν_new`, update channels (`Eq. (55)`) and residuals (`Eq. (57)`). -/
noncomputable def ompStep {N M L N_R : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) (s : OmpCancelState N M L N_R) (ν_new : ℝ) :
    OmpCancelState N M L N_R :=
  let atoms' := s.atoms ++ [ν_new]; let ν' : Fin atoms'.length → ℝ := fun p ↦ atoms'[p]
  ⟨atoms', ompResidualSlice hL f_c T Ybar X ν' wavelength spacing θ,
    List.ofFn (unstackChannelCols (ompClosedFormChannel hL f_c T Ybar X ν' wavelength spacing θ))⟩

lemma ompStep_def {N M L N_R : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) (s : OmpCancelState N M L N_R) (ν_new : ℝ) :
    ompStep hL f_c T Ybar X wavelength spacing θ s ν_new =
      let atoms' := s.atoms ++ [ν_new]; let ν' : Fin atoms'.length → ℝ := fun p ↦ atoms'[p]
      ⟨atoms', ompResidualSlice hL f_c T Ybar X ν' wavelength spacing θ, List.ofFn
        (unstackChannelCols (ompClosedFormChannel hL f_c T Ybar X ν' wavelength spacing θ))⟩ := by
  rfl

@[simp] lemma ompStep_atoms {N M L N_R : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) (s : OmpCancelState N M L N_R) (ν_new : ℝ) :
    (ompStep hL f_c T Ybar X wavelength spacing θ s ν_new).atoms = s.atoms ++ [ν_new] := by rfl

@[simp] lemma ompStep_Yres {N M L N_R : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) (s : OmpCancelState N M L N_R) (ν_new : ℝ) :
    (ompStep hL f_c T Ybar X wavelength spacing θ s ν_new).Yres =
      ompResidualSlice hL f_c T Ybar X
        (ompStep hL f_c T Ybar X wavelength spacing θ s ν_new).atomVec
        wavelength spacing θ := by rfl

/-- Bounded GLRT-OMP loop stepping while `atoms.length < maxTargets`. -/
noncomputable def ompCancelLoop {N M L N_R : ℕ} (hL : L ≤ N) (f_c T σ_sq η : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) (selectCfo : (Fin M → Matrix (Fin N) (Fin N_R) ℂ) → ℝ)
    (maxTargets : ℕ) (s : OmpCancelState N M L N_R) : OmpCancelState N M L N_R :=
  if s.atoms.length < maxTargets then
    let ν_new := selectCfo s.Yres
    if η < ompResidualGlrtStat hL f_c T σ_sq s.Yres X wavelength spacing θ ν_new then
      ompCancelLoop hL f_c T σ_sq η Ybar X wavelength spacing θ selectCfo maxTargets
        (ompStep hL f_c T Ybar X wavelength spacing θ s ν_new)
    else s
  else s
termination_by maxTargets - s.atoms.length
decreasing_by simp; omega

/-- Loop invariant: `channels.length = atoms.length` and `Yres` matches `ompResidualSlice`. -/
def OmpResidualInvariant {N M L N_R : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) (s : OmpCancelState N M L N_R) : Prop :=
  s.channels.length = s.atoms.length ∧
    ∀ m : Fin M, s.Yres m = ompResidualSlice hL f_c T Ybar X s.atomVec wavelength spacing θ m

lemma OmpResidualInvariant_def {N M L N_R : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) (s : OmpCancelState N M L N_R) :
    OmpResidualInvariant hL f_c T Ybar X wavelength spacing θ s ↔
      s.channels.length = s.atoms.length ∧ ∀ m : Fin M, s.Yres m =
        ompResidualSlice hL f_c T Ybar X s.atomVec wavelength spacing θ m := Iff.rfl

/-- Initialization `ompInit L Ybar` satisfies `OmpResidualInvariant`. -/
theorem ompInit_invariant {N M L N_R : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) :
    OmpResidualInvariant hL f_c T Ybar X wavelength spacing θ (ompInit L Ybar) := by
  refine ⟨rfl, fun m ↦ ?_⟩
  rw [ompInit_Yres, ompResidualSlice_def]
  have hmv : (ompAtomMatrix hL f_c T (ompInit L Ybar).atomVec (fun n ↦ X n m)).mulVec
      (ompClosedFormChannel hL f_c T Ybar X (ompInit L Ybar).atomVec
        wavelength spacing θ m) = 0 := by ext n; simp [Matrix.mulVec, dotProduct]
  rw [hmv, show unconjOuterProd (0 : Fin N → ℂ) (ulaSteering N_R wavelength spacing θ) = 0 by
    ext i j; simp [unconjOuterProd_apply], sub_zero]

/-- Single OMP step `ompStep` establishes `OmpResidualInvariant`. -/
theorem ompStep_invariant {N M L N_R : ℕ} (hL : L ≤ N) (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) (s : OmpCancelState N M L N_R) (ν_new : ℝ) :
    OmpResidualInvariant hL f_c T Ybar X wavelength spacing θ
      (ompStep hL f_c T Ybar X wavelength spacing θ s ν_new) :=
  ⟨by rw [ompStep_def]; simp, fun _ ↦ rfl⟩

/-- Termination bound and prefix monotonicity for Algorithm 2 (`ompCancelLoop`). -/
theorem ompCancelLoop_length_le {N M L N_R : ℕ} (hL : L ≤ N) (f_c T σ_sq η : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) (selectCfo : (Fin M → Matrix (Fin N) (Fin N_R) ℂ) → ℝ)
    (maxTargets : ℕ) (s : OmpCancelState N M L N_R) (hs : s.atoms.length ≤ maxTargets) :
    let s_out := ompCancelLoop hL f_c T σ_sq η Ybar X wavelength spacing θ selectCfo maxTargets s
    s_out.atoms.length ≤ maxTargets ∧ s.atoms <+: s_out.atoms ∧
      s.atoms.length ≤ s_out.atoms.length := by
  fun_induction ompCancelLoop hL f_c T σ_sq η Ybar X wavelength spacing θ selectCfo maxTargets s
  · rename_i s hlt ν_new hglrt ih; obtain ⟨hlen, hpref, _⟩ := ih (by simp; omega)
    have hpref' : s.atoms <+: (ompStep hL f_c T Ybar X wavelength spacing θ s ν_new).atoms := by
      simp
    exact ⟨hlen, hpref'.trans hpref, (hpref'.trans hpref).length_le⟩
  all_goals exact ⟨hs, List.prefix_refl _, le_rfl⟩

/-- `ompCancelLoop` preserves `OmpResidualInvariant`. -/
theorem ompCancelLoop_invariant {N M L N_R : ℕ} (hL : L ≤ N) (f_c T σ_sq η : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) (selectCfo : (Fin M → Matrix (Fin N) (Fin N_R) ℂ) → ℝ)
    (maxTargets : ℕ) (s : OmpCancelState N M L N_R)
    (hinv : OmpResidualInvariant hL f_c T Ybar X wavelength spacing θ s) :
    OmpResidualInvariant hL f_c T Ybar X wavelength spacing θ
      (ompCancelLoop hL f_c T σ_sq η Ybar X wavelength spacing θ selectCfo maxTargets s) := by
  fun_induction ompCancelLoop hL f_c T σ_sq η Ybar X wavelength spacing θ selectCfo maxTargets s
  · rename_i s hlt ν_new hglrt ih
    exact ih (ompStep_invariant hL f_c T Ybar X wavelength spacing θ s ν_new)
  all_goals exact hinv

/-- Atom-orthogonality invariant for the Algorithm 2 output residual `s_out.Yres m *ᵥ ŵ*`. -/
theorem ompCancelLoop_residual_orthog {N M L N_R : ℕ} [NeZero N_R] (hL : L ≤ N)
    (f_c T σ_sq η : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (wavelength spacing θ : ℝ) (selectCfo : (Fin M → Matrix (Fin N) (Fin N_R) ℂ) → ℝ)
    (maxTargets : ℕ) (s : OmpCancelState N M L N_R)
    (hinv : OmpResidualInvariant hL f_c T Ybar X wavelength spacing θ s)
    (hΦ : ∀ m : Fin M,
      IsUnit ((ompAtomMatrix hL f_c T (ompCancelLoop hL f_c T σ_sq η Ybar X
        wavelength spacing θ selectCfo maxTargets s).atomVec (fun n ↦ X n m))ᴴ *
        ompAtomMatrix hL f_c T (ompCancelLoop hL f_c T σ_sq η Ybar X
          wavelength spacing θ selectCfo maxTargets s).atomVec (fun n ↦ X n m)))
    (hQ : (ompNullSpaceScm hL f_c T Ybar X (ompCancelLoop hL f_c T σ_sq η Ybar X
      wavelength spacing θ selectCfo maxTargets s).atomVec).PosDef) :
    let s_out := ompCancelLoop hL f_c T σ_sq η Ybar X wavelength spacing θ selectCfo maxTargets s
    let w_hat := caponBeamformer (ompNullSpaceScm hL f_c T Ybar X s_out.atomVec)
      (ulaSteering N_R wavelength spacing θ)
    ∀ (m : Fin M) (p : Fin s_out.atoms.length),
      (iciMatrix N f_c T (s_out.atomVec p) *
          transformedPilotMatrix N L hL (fun n ↦ X n m))ᴴ.mulVec
        (s_out.Yres m |>.mulVec (star w_hat)) = 0 := by
  intro s_out w_hat m p
  rw [(ompCancelLoop_invariant hL f_c T σ_sq η Ybar X wavelength spacing θ
    selectCfo maxTargets s hinv).2 m]
  exact atom_conjTranspose_mulVec_residual_eq_zero hL f_c T Ybar X s_out.atomVec hΦ
    wavelength spacing θ hQ m p

end Papers.arxiv_2103_15694

end
