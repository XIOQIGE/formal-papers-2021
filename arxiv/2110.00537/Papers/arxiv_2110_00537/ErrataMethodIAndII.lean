module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owe Axelsson, Maeddeh Pourbagher, Davod
   Khojasteh Salkuyeh, "Robust iteration methods for complex systems with an indefinite matrix
   term", arXiv:2110.00537, https://arxiv.org/abs/2110.00537. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00537.ConvergenceIAndII
public import Papers.arxiv_2110_00537.Defs
public import Papers.arxiv_2110_00537.SpectralBounds
public import Papers.arxiv_2110_00537.SplittingIAndII

/-!
# Formalization Notes Counterexamples for Method I Proof Formulas

Concrete `Fin 2` counterexample theorems under standard Lean axioms showing that two literal
formula discrepancies in Theorem 1 of Axelsson, Pourbagher, and Salkuyeh
(`arXiv:2110.00537`, `OA-MP-DKS.tex`) fail on genuine Hermitian
positive definite matrices `W₁`, `W₂`, and `T`:

1. `erratum_line237_similarity_exponent`: `OA-MP-DKS.tex` line 237 prints
   `T^{1/2} W₂ B W₂⁻¹ T^{-1/2} = B̂` instead of `T^{-1/2} W₂ B W₂⁻¹ T^{1/2} = B̂`.
2. `erratum_line246_norm_missing_inv`: `OA-MP-DKS.tex` line 246 displays
   `‖I - i Ŵᵢ⁻¹‖ = √(1 + ‖Ŵᵢ‖⁻²)` instead of `‖(I - i Ŵᵢ⁻¹)⁻¹‖ = (√(1 + ‖Ŵᵢ‖⁻²))⁻¹`.

## Main declarations

- `Papers.arxiv_2110_00537.erratum_line237_similarity_exponent`,
  `Papers.arxiv_2110_00537.erratum_line246_norm_missing_inv`.

## Source correspondence

- `OA-MP-DKS.tex` (`arXiv:2110.00537`, Section `\label{sec02}`):
  lines 237 and 246.

## Formalization Notes

Both declarations formalize concrete counterexamples to the printed formulas at lines 237 and 246.
-/

public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2110_00537

section CounterexampleHelpers

private lemma complex_ofReal_pos_of_pos {r : ℝ} (hr : 0 < r) : (0 : ℂ) < (r : ℂ) :=
  Complex.lt_def.mpr ⟨by simp [hr], by simp⟩

private lemma posDef_diagonal_fin2 {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) :
    (Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)]).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · simpa using complex_ofReal_pos_of_pos hd₀
  · simpa using complex_ofReal_pos_of_pos hd₁

private lemma posDef_two_one_one_two :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℂ) else 1).PosDef := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then (2 : ℂ) else 1
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun z hz ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · have hsum : star z ⬝ᵥ (W *ᵥ z) =
        ((Complex.normSq (z 0 + z 1) + Complex.normSq (z 0) + Complex.normSq (z 1) : ℝ) : ℂ) := by
      simp only [W, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Pi.star_apply,
        Complex.star_def]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.normSq_apply]
        norm_num
        ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_im]
        norm_num
        ring
    have hz01 : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hz
      funext i
      fin_cases i <;> simp [hboth]
    have hpos : 0 < Complex.normSq (z 0 + z 1) + Complex.normSq (z 0) + Complex.normSq (z 1) := by
      have hnn0 : 0 ≤ Complex.normSq (z 0 + z 1) := Complex.normSq_nonneg _
      have hnn1 : 0 ≤ Complex.normSq (z 0) := Complex.normSq_nonneg _
      have hnn2 : 0 ≤ Complex.normSq (z 1) := Complex.normSq_nonneg _
      rcases hz01 with hz0 | hz1
      · have h := Complex.normSq_pos.mpr hz0
        linarith
      · have h := Complex.normSq_pos.mpr hz1
        linarith
    rw [hsum]
    exact complex_ofReal_pos_of_pos hpos

private lemma inv_diagonal_fin2 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

private lemma posDefInvSqrt_one {n : Type*} [Fintype n] [DecidableEq n] :
    posDefInvSqrt (Matrix.PosDef.one : (1 : Matrix n n ℂ).PosDef) = 1 := by
  let h1 : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
  let X : Matrix n n ℂ := posDefInvSqrt h1
  have hX : X.PosDef := posDefInvSqrt_posDef h1
  have hXsq : X * X = 1 := by
    dsimp only [X]
    rw [posDefInvSqrt_mul_self h1, inv_one]
  have heig : ∀ i : n, hX.isHermitian.eigenvalues i = 1 := by
    intro i
    let v : n → ℂ := ⇑(hX.isHermitian.eigenvectorBasis i)
    have hv : v ≠ 0 := by
      intro h0
      apply hX.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
      ext j
      exact congr_fun h0 j
    have hXv : X *ᵥ v = (hX.isHermitian.eigenvalues i : ℂ) • v := by
      simpa [v, RCLike.real_smul_eq_coe_smul] using hX.isHermitian.mulVec_eigenvectorBasis i
    have hX2v : (X * X) *ᵥ v = ((hX.isHermitian.eigenvalues i : ℝ) ^ 2 : ℂ) • v := by
      rw [← mulVec_mulVec, hXv, mulVec_smul, hXv, smul_smul]
      congr 1
      ring
    rw [hXsq, one_mulVec] at hX2v
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have hj_eq := congr_arg (fun f : n → ℂ ↦ f j) hX2v
    simp only [Pi.smul_apply, smul_eq_mul] at hj_eq
    have h1eq : (1 : ℂ) = ((hX.isHermitian.eigenvalues i : ℝ) ^ 2 : ℂ) := by
      have hmul := congr_arg (· * (v j)⁻¹) hj_eq
      rw [mul_assoc, mul_inv_cancel₀ hj, mul_one] at hmul
      exact hmul
    have hsq : hX.isHermitian.eigenvalues i ^ 2 = 1 := by
      exact_mod_cast h1eq.symm
    have hpos : 0 < hX.isHermitian.eigenvalues i := hX.eigenvalues_pos i
    nlinarith
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues : n → ℂ) =
      (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        heig, Complex.ofReal_one, Matrix.one_apply_eq]
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  calc X = (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues : n → ℂ) *
        star (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by
          conv_lhs => rw [hX.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    _ = (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        star (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by rw [hdiag, Matrix.mul_one]
    _ = 1 := by
          rw [← Unitary.coe_star]
          exact Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary

private lemma scaledMat_one {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    scaledMat W (Matrix.PosDef.one : (1 : Matrix n n ℂ).PosDef) = W := by
  rw [scaledMat_def, posDefInvSqrt_one, Matrix.one_mul, Matrix.mul_one]

end CounterexampleHelpers

section ErrataMethodI

/-- **Erratum (`OA-MP-DKS.tex`, line 237)**: `T¹ᐟ² W₂ B W₂⁻¹ T⁻¹ᐟ² = B̂` fails on non-commuting
`Fin 2` positive definite matrices because the similarity exponents are swapped; the exact identity
is `T⁻¹ᐟ² W₂ B W₂⁻¹ T¹ᐟ² = B̂` (`methodIB_similarity_hat`). -/
theorem erratum_line237_similarity_exponent :
    let W₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then (2 : ℂ) else 1
    let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    W₁.PosDef ∧ W₂.PosDef ∧ ∃ (hT : T.PosDef),
      posDefSqrt hT * W₂ * methodIB W₁ W₂ T * W₂⁻¹ * posDefInvSqrt hT ≠
        methodIHat W₁ W₂ hT := by
  intro W₁ W₂ T
  have hW₁ : W₁.PosDef := Matrix.PosDef.one
  have hW₂ : W₂.PosDef := posDef_two_one_one_two
  have hT : T.PosDef := posDef_diagonal_fin2 (by norm_num) (by norm_num)
  refine ⟨hW₁, hW₂, hT, fun heq ↦ ?_⟩
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := W₂ * methodIB W₁ W₂ T * W₂⁻¹
  have hconj : posDefInvSqrt hT * M₀ * posDefSqrt hT = posDefSqrt hT * M₀ * posDefInvSqrt hT := by
    have hsim := (methodIB_similarity_hat hW₁ hW₂ hT).symm
    have hSinv : (posDefInvSqrt hT * W₂)⁻¹ = W₂⁻¹ * posDefSqrt hT := by
      refine Matrix.inv_eq_right_inv ?_
      calc (posDefInvSqrt hT * W₂) * (W₂⁻¹ * posDefSqrt hT)
          = posDefInvSqrt hT * (W₂ * W₂⁻¹) * posDefSqrt hT := by simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [Matrix.mul_nonsing_inv _ (W₂.isUnit_iff_isUnit_det.mp hW₂.isUnit),
                Matrix.mul_one, posDefInvSqrt_mul_posDefSqrt hT]
    rw [hSinv] at hsim
    calc posDefInvSqrt hT * M₀ * posDefSqrt hT
        = (posDefInvSqrt hT * W₂) * methodIB W₁ W₂ T * (W₂⁻¹ * posDefSqrt hT) := by
            simp only [M₀, Matrix.mul_assoc]
      _ = methodIHat W₁ W₂ hT := hsim.symm
      _ = posDefSqrt hT * W₂ * methodIB W₁ W₂ T * W₂⁻¹ * posDefInvSqrt hT := heq.symm
      _ = posDefSqrt hT * M₀ * posDefInvSqrt hT := by simp only [M₀, Matrix.mul_assoc]
  have hcomm_M₀ : M₀ * T = T * M₀ := by
    have hmul := congr_arg (fun X ↦ posDefSqrt hT * X * posDefSqrt hT) hconj
    calc M₀ * T
        = (posDefSqrt hT * posDefInvSqrt hT) * M₀ * (posDefSqrt hT * posDefSqrt hT) := by
            rw [posDefSqrt_mul_posDefInvSqrt hT, Matrix.one_mul, posDefSqrt_mul_self hT]
      _ = posDefSqrt hT * (posDefInvSqrt hT * M₀ * posDefSqrt hT) * posDefSqrt hT := by
            simp only [Matrix.mul_assoc]
      _ = posDefSqrt hT * (posDefSqrt hT * M₀ * posDefInvSqrt hT) * posDefSqrt hT := hmul
      _ = (posDefSqrt hT * posDefSqrt hT) * M₀ * (posDefInvSqrt hT * posDefSqrt hT) := by
            simp only [Matrix.mul_assoc]
      _ = T * M₀ := by
            rw [posDefSqrt_mul_self hT, posDefInvSqrt_mul_posDefSqrt hT, Matrix.mul_one]
  have hM₀_eq : M₀ = (1 - Complex.I • (T * W₂⁻¹))⁻¹ * (1 + Complex.I • T)⁻¹ := by
    have hsim := methodIB_similarity_W₂ hW₁ hW₂ hT
    change M₀ = _ at hsim
    rw [show W₁⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℂ) by simp [W₁], Matrix.mul_one] at hsim
    exact hsim
  have h1T : IsUnit (1 + Complex.I • T) := by
    simpa [one_smul] using isUnit_real_smul_one_add_I_smul hT.isHermitian one_ne_zero
  have h1T_inv : (1 + Complex.I • T) * (1 + Complex.I • T)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((1 + Complex.I • T).isUnit_iff_isUnit_det.mp h1T)
  have h1T_comm : (1 + Complex.I • T) * T = T * (1 + Complex.I • T) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
      mul_smul_comm]
  have h1T_inv_comm : (1 + Complex.I • T)⁻¹ * T = T * (1 + Complex.I • T)⁻¹ := by
    have hmul := congr_arg (fun X ↦ (1 + Complex.I • T)⁻¹ * X * (1 + Complex.I • T)⁻¹) h1T_comm.symm
    have hinv1T : (1 + Complex.I • T)⁻¹ * (1 + Complex.I • T) = 1 :=
      Matrix.nonsing_inv_mul _ ((1 + Complex.I • T).isUnit_iff_isUnit_det.mp h1T)
    calc (1 + Complex.I • T)⁻¹ * T
        = (1 + Complex.I • T)⁻¹ * T * ((1 + Complex.I • T) * (1 + Complex.I • T)⁻¹) := by
            rw [h1T_inv, Matrix.mul_one]
      _ = (1 + Complex.I • T)⁻¹ * (T * (1 + Complex.I • T)) * (1 + Complex.I • T)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (1 + Complex.I • T)⁻¹ * ((1 + Complex.I • T) * T) * (1 + Complex.I • T)⁻¹ := hmul
      _ = ((1 + Complex.I • T)⁻¹ * (1 + Complex.I • T)) * T * (1 + Complex.I • T)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = T * (1 + Complex.I • T)⁻¹ := by rw [hinv1T, Matrix.one_mul]
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1 - Complex.I • (T * W₂⁻¹)
  have hcomm_Ainv : A⁻¹ * T = T * A⁻¹ := by
    have h := hcomm_M₀
    rw [hM₀_eq] at h
    have hmul := congr_arg (· * (1 + Complex.I • T)) h
    calc A⁻¹ * T
        = A⁻¹ * T * ((1 + Complex.I • T)⁻¹ * (1 + Complex.I • T)) := by
            have hinv1T : (1 + Complex.I • T)⁻¹ * (1 + Complex.I • T) = 1 :=
              Matrix.nonsing_inv_mul _ ((1 + Complex.I • T).isUnit_iff_isUnit_det.mp h1T)
            rw [hinv1T, Matrix.mul_one]
      _ = (A⁻¹ * (T * (1 + Complex.I • T)⁻¹)) * (1 + Complex.I • T) := by
            simp only [Matrix.mul_assoc]
      _ = (A⁻¹ * ((1 + Complex.I • T)⁻¹ * T)) * (1 + Complex.I • T) := by rw [h1T_inv_comm]
      _ = ((A⁻¹ * (1 + Complex.I • T)⁻¹) * T) * (1 + Complex.I • T) := by
            simp only [Matrix.mul_assoc]
      _ = (T * (A⁻¹ * (1 + Complex.I • T)⁻¹)) * (1 + Complex.I • T) := by rw [hmul]
      _ = T * A⁻¹ * ((1 + Complex.I • T)⁻¹ * (1 + Complex.I • T)) := by
            simp only [Matrix.mul_assoc]
      _ = T * A⁻¹ := by
            have hinv1T : (1 + Complex.I • T)⁻¹ * (1 + Complex.I • T) = 1 :=
              Matrix.nonsing_inv_mul _ ((1 + Complex.I • T).isUnit_iff_isUnit_det.mp h1T)
            rw [hinv1T, Matrix.mul_one]
  have hA_unit : IsUnit A := by
    have hW₂_unit : IsUnit W₂ := hW₂.isUnit
    have hA_eq : A = (W₂ - Complex.I • T) * W₂⁻¹ := by
      rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ (W₂.isUnit_iff_isUnit_det.mp hW₂_unit),
        smul_mul_assoc]
    rw [hA_eq]
    exact (isUnit_sub_I_smul hW₂.isHermitian hT).mul
      (isUnit_iff_exists_inv.mpr ⟨W₂,
        Matrix.nonsing_inv_mul _ (W₂.isUnit_iff_isUnit_det.mp hW₂_unit)⟩)
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA_unit)
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA_unit)
  have hcomm_A : A * T = T * A := by
    calc A * T = A * (T * (A⁻¹ * A)) := by rw [hAinvA, Matrix.mul_one]
      _ = A * ((T * A⁻¹) * A) := by simp only [Matrix.mul_assoc]
      _ = A * ((A⁻¹ * T) * A) := by rw [hcomm_Ainv]
      _ = (A * A⁻¹) * T * A := by simp only [Matrix.mul_assoc]
      _ = T * A := by rw [hAAinv, Matrix.one_mul]
  have hcomm_TW₂inv : (T * W₂⁻¹) * T = T * (T * W₂⁻¹) := by
    have hsub := hcomm_A
    simp only [A, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      smul_mul_assoc, mul_smul_comm] at hsub
    have hneg : -(Complex.I • (T * W₂⁻¹ * T)) = -(Complex.I • (T * (T * W₂⁻¹))) :=
      add_left_cancel (a := T) (by simpa [sub_eq_add_neg] using hsub)
    have hsmul : Complex.I • (T * W₂⁻¹ * T) = Complex.I • (T * (T * W₂⁻¹)) := neg_inj.mp hneg
    have hmul := congr_arg ((-Complex.I) • ·) hsmul
    simpa [smul_smul] using hmul
  have hcomm_W₂invT : W₂⁻¹ * T = T * W₂⁻¹ := by
    have hTinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul _ (T.isUnit_iff_isUnit_det.mp hT.isUnit)
    calc W₂⁻¹ * T = (T⁻¹ * T) * (W₂⁻¹ * T) := by rw [hTinvT, Matrix.one_mul]
      _ = T⁻¹ * ((T * W₂⁻¹) * T) := by simp only [Matrix.mul_assoc]
      _ = T⁻¹ * (T * (T * W₂⁻¹)) := by rw [hcomm_TW₂inv]
      _ = (T⁻¹ * T) * (T * W₂⁻¹) := by simp only [Matrix.mul_assoc]
      _ = T * W₂⁻¹ := by rw [hTinvT, Matrix.one_mul]
  have hcomm_TW₂ : T * W₂ = W₂ * T := by
    have hW₂W₂inv : W₂ * W₂⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (W₂.isUnit_iff_isUnit_det.mp hW₂.isUnit)
    have hW₂invW₂ : W₂⁻¹ * W₂ = 1 :=
      Matrix.nonsing_inv_mul _ (W₂.isUnit_iff_isUnit_det.mp hW₂.isUnit)
    calc T * W₂ = (W₂ * W₂⁻¹) * (T * W₂) := by rw [hW₂W₂inv, Matrix.one_mul]
      _ = W₂ * (W₂⁻¹ * T) * W₂ := by simp only [Matrix.mul_assoc]
      _ = W₂ * (T * W₂⁻¹) * W₂ := by rw [hcomm_W₂invT]
      _ = W₂ * T * (W₂⁻¹ * W₂) := by simp only [Matrix.mul_assoc]
      _ = W₂ * T := by rw [hW₂invW₂, Matrix.mul_one]
  have hentry := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hcomm_TW₂
  simp only [T, W₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ite_true, ite_false,
    eq_false (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply] at hentry
  norm_num at hentry

/-- **Erratum (`OA-MP-DKS.tex`, line 246)**: `‖I - i Ŵ⁻¹‖ = √(1 + ‖Ŵ‖⁻²)` fails for
`W = Ŵ = diag(1, 2)` (`√2 ≠ √(5/4)`); the exact formula is for the inverse norm
`‖(I - i Ŵ⁻¹)⁻¹‖ = (√(1 + ‖Ŵ‖⁻²))⁻¹` (`l2_opNorm_inv_one_sub_I_smul_inv`). -/
theorem erratum_line246_norm_missing_inv :
    let W₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
    let T : Matrix (Fin 2) (Fin 2) ℂ := 1
    W₂.PosDef ∧ ∃ (hT : T.PosDef),
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • (scaledMat W₂ hT)⁻¹‖ ≠
        Real.sqrt (1 + ‖scaledMat W₂ hT‖ ^ (-2 : ℤ)) := by
  intro W₂ T
  have hW₂ : W₂.PosDef := posDef_diagonal_fin2 (by norm_num) (by norm_num)
  have hT : T.PosDef := Matrix.PosDef.one
  refine ⟨hW₂, hT, fun heq ↦ ?_⟩
  have hscaled : scaledMat W₂ hT = W₂ := scaledMat_one W₂
  have hW₂_inv : W₂⁻¹ = Matrix.diagonal ![(1 : ℂ), (2 : ℂ)⁻¹] := by
    dsimp only [W₂]
    simpa using inv_diagonal_fin2 (a := (1 : ℂ)) (b := 2) (by norm_num) (by norm_num)
  have hW₂_norm : ‖W₂‖ = 2 := by
    rw [show W₂ = Matrix.diagonal ![(1 : ℂ), 2] from rfl, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> norm_num
    · have h1 := norm_le_pi_norm ![(1 : ℂ), 2] (1 : Fin 2)
      simpa using h1
  have hmat : (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • W₂⁻¹ =
      Matrix.diagonal ![1 - Complex.I, 1 - Complex.I * (2 : ℂ)⁻¹] := by
    rw [hW₂_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hlhs : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • W₂⁻¹‖ = Real.sqrt 2 := by
    rw [hmat, Matrix.l2_opNorm_diagonal]
    have h0 : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def]
      congr 1
      norm_num [Complex.normSq_apply]
    have h1 : ‖(1 : ℂ) - Complex.I * (2 : ℂ)⁻¹‖ = Real.sqrt (5 / 4) := by
      rw [Complex.norm_def]
      congr 1
      norm_num [Complex.normSq_apply]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg 2)]
      intro i
      fin_cases i
      · change ‖(1 : ℂ) - Complex.I‖ ≤ Real.sqrt 2
        rw [h0]
      · change ‖(1 : ℂ) - Complex.I * (2 : ℂ)⁻¹‖ ≤ Real.sqrt 2
        rw [h1]
        exact Real.sqrt_le_sqrt (by norm_num)
    · have h := norm_le_pi_norm ![(1 : ℂ) - Complex.I, 1 - Complex.I * (2 : ℂ)⁻¹] (0 : Fin 2)
      simpa [h0] using h
  rw [hscaled, hlhs, hW₂_norm] at heq
  have hsq := congr_arg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

end ErrataMethodI

end Papers.arxiv_2110_00537
