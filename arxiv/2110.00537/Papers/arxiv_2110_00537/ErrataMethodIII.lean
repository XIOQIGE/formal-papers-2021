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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Papers.arxiv_2110_00537.ConvergenceIAndII
public import Papers.arxiv_2110_00537.ConvergenceIII
public import Papers.arxiv_2110_00537.Defs
public import Papers.arxiv_2110_00537.SpectralBounds
public import Papers.arxiv_2110_00537.SplittingIAndII
public import Papers.arxiv_2110_00537.SplittingIII

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Formalization Notes Counterexamples for Unscaled Norm Bounds and Method III

Concrete `Fin 2` counterexample theorems under standard Lean axioms showing that the remaining
printed formula discrepancies in Section 2 of Axelsson, Pourbagher, and Salkuyeh
(`arXiv:2110.00537`, `OA-MP-DKS.tex`) fail on genuine Hermitian
positive definite matrices `W₁`, `W₂`, and `T`:

1. `erratum_line276_and_331_335_343_unscaled_B_norm`: `OA-MP-DKS.tex` lines 276, 331, 335, and 343
   bound `‖B‖` rather than the similarity-transformed norm `‖B̂‖`; on a positive definite `Fin 2`
   system with `‖Ŵ₂‖ = 1 ≤ 1`, `1 < ‖B‖` for Method I, Method II, and Method III at `α = 1` and
   `α = 2`.
2. `erratum_line320_methodIII_shift`: `OA-MP-DKS.tex` line 320 omits the inverse exponents and
   reverses factor order in the Method III shift vector `g`.
3. `erratum_line325_methodIII_splitting`: `OA-MP-DKS.tex` line 325 swaps the signs of `i W₁` and
   `i W₂` in the Method III remainder matrix `N`, breaking `M - N = A` and `M⁻¹ N = B`.
4. `erratum_line337_optimal_alpha`: `OA-MP-DKS.tex` line 337 prints `α = 1/2 + √(1/2 + ‖W₂‖²)`
   instead of the true minimizer `α₀ = 1/2 + √(1/4 + ‖Ŵ₂‖²)`.

## Main declarations

- `Papers.arxiv_2110_00537.erratum_line276_and_331_335_343_unscaled_B_norm`,
  `Papers.arxiv_2110_00537.erratum_line320_methodIII_shift`,
  `Papers.arxiv_2110_00537.erratum_line325_methodIII_splitting`,
  `Papers.arxiv_2110_00537.erratum_line337_optimal_alpha`.

## Source correspondence

- `OA-MP-DKS.tex` (`arXiv:2110.00537`, Section `\label{sec02}`):
  lines 276, 320, 325, 331, 335, 337, and 343.

## Formalization Notes

All declarations formalize concrete counterexamples to the typographical errata listed above.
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

private lemma posDef_one_ten_ten_one01 :
    (Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (1 : ℂ) else 101) else 10).PosDef := by
  let W : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℂ) else 101) else 10
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun z hz ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · have hsum : star z ⬝ᵥ (W *ᵥ z) =
        ((Complex.normSq (z 0 + 10 * z 1) + Complex.normSq (z 1) : ℝ) : ℂ) := by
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
    have hpos : 0 < Complex.normSq (z 0 + 10 * z 1) + Complex.normSq (z 1) := by
      by_cases hz1 : z 1 = 0
      · have hz0 : z 0 ≠ 0 := Or.resolve_right hz01 (not_not.mpr hz1)
        have h0 : 0 < Complex.normSq (z 0 + 10 * z 1) := by
          rw [hz1, mul_zero, add_zero]
          exact Complex.normSq_pos.mpr hz0
        linarith [Complex.normSq_nonneg (z 1)]
      · have h1 : 0 < Complex.normSq (z 1) := Complex.normSq_pos.mpr hz1
        linarith [Complex.normSq_nonneg (z 0 + 10 * z 1)]
    rw [hsum]
    exact complex_ofReal_pos_of_pos hpos

private lemma inv_diagonal_fin2 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

private lemma inv_fin2 {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d))⁻¹ =
      (a * d - b * c)⁻¹ • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then d else -b) else (if j = 0 then -c else a) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.ext_iff] <;>
    norm_num
  · have hmul : a * ((a * d - b * c)⁻¹ * d) + -(b * ((a * d - b * c)⁻¹ * c)) =
        (a * d - b * c) * (a * d - b * c)⁻¹ := by ring
    rw [hmul, mul_inv_cancel₀ hdet]
  · ring
  · ring
  · have hmul : -(c * ((a * d - b * c)⁻¹ * b)) + d * ((a * d - b * c)⁻¹ * a) =
        (a * d - b * c) * (a * d - b * c)⁻¹ := by ring
    rw [hmul, mul_inv_cancel₀ hdet]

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

private lemma scaledMat_self {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ}
    (hT : T.PosDef) :
    scaledMat T hT = 1 := by
  symm
  calc (1 : Matrix n n ℂ)
      = (posDefInvSqrt hT * posDefSqrt hT) * (posDefSqrt hT * posDefInvSqrt hT) := by
          rw [posDefInvSqrt_mul_posDefSqrt hT, posDefSqrt_mul_posDefInvSqrt hT, Matrix.mul_one]
    _ = posDefInvSqrt hT * (posDefSqrt hT * posDefSqrt hT) * posDefInvSqrt hT := by
          simp only [Matrix.mul_assoc]
    _ = scaledMat T hT := by rw [posDefSqrt_mul_self hT, scaledMat_def]

end CounterexampleHelpers

section ErrataMethodIII

private noncomputable def ceW₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℂ) else 101) else 10

private noncomputable def ceW₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), 1000]

private noncomputable def ceT : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), 1000]

private lemma ceW₁_posDef : ceW₁.PosDef := posDef_one_ten_ten_one01

private lemma ceW₂_posDef : ceW₂.PosDef := posDef_diagonal_fin2 (by norm_num) (by norm_num)

private lemma ceT_posDef : ceT.PosDef := posDef_diagonal_fin2 (by norm_num) (by norm_num)

private lemma ce_sqrt_lt {a b : ℂ} (hb_pos : 0 < Complex.normSq b)
    (hab : Complex.normSq b < Complex.normSq a) : 1 < ‖a / b‖ := by
  have hgt : 1 < Complex.normSq (a / b) := by
    rw [Complex.normSq_div, one_lt_div hb_pos]
    exact hab
  rw [Complex.norm_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one hgt

private lemma ce_h1mI : (1 : ℂ) - Complex.I ≠ 0 := by
  intro h; have := congr_arg Complex.re h; norm_num at this

private lemma ce_h1pI : (1 : ℂ) + Complex.I ≠ 0 := by
  intro h; have := congr_arg Complex.re h; norm_num at this

private lemma ce_h2pI : (2 : ℂ) + Complex.I ≠ 0 := by
  intro h; have := congr_arg Complex.re h; norm_num at this

private lemma ce_hd1 : (-999 : ℂ) + 1101 * Complex.I ≠ 0 := by
  intro h; have := congr_arg Complex.re h; norm_num at this

private lemma ce_hd2 : (999 : ℂ) - 1101 * Complex.I ≠ 0 := by
  intro h; have := congr_arg Complex.re h; norm_num at this

private lemma ce_hd3 : (3999 : ℂ) - 2202 * Complex.I ≠ 0 := by
  intro h; have := congr_arg Complex.re h; norm_num at this

private lemma ce_W₁_eval :
    ceW₁ 0 0 = 1 ∧ ceW₁ 0 1 = 10 ∧ ceW₁ 1 0 = 10 ∧ ceW₁ 1 1 = 101 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ceW₁]

private lemma ce_W₂_eval :
    ceW₂ 0 0 = 1 ∧ ceW₂ 0 1 = 0 ∧ ceW₂ 1 0 = 0 ∧ ceW₂ 1 1 = 1000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ceW₂]

private lemma ce_T_eval :
    ceT 0 0 = 1 ∧ ceT 0 1 = 0 ∧ ceT 1 0 = 0 ∧ ceT 1 1 = 1000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ceT]

private lemma ce_W₂_sub_inv : (ceW₂ - Complex.I • ceT)⁻¹ =
    Matrix.diagonal ![((1 : ℂ) - Complex.I)⁻¹, ((1000 : ℂ) * (1 - Complex.I))⁻¹] := by
  have heq : ceW₂ - Complex.I • ceT =
      Matrix.diagonal ![(1 : ℂ) - Complex.I, 1000 * (1 - Complex.I)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ceW₂, ceT, Matrix.diagonal]; ring
  rw [heq]
  exact inv_diagonal_fin2 ce_h1mI (mul_ne_zero (by norm_num) ce_h1mI)

private lemma ce_W₁_add_inv : (ceW₁ + Complex.I • ceT)⁻¹ =
    ((-999 : ℂ) + 1101 * Complex.I)⁻¹ •
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (101 : ℂ) + 1000 * Complex.I else -10)
        else (if j = 0 then -10 else 1 + Complex.I) := by
  have heq : ceW₁ + Complex.I • ceT = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (1 : ℂ) + Complex.I else 10)
      else (if j = 0 then 10 else 101 + 1000 * Complex.I) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ceW₁, ceT]; ring
  have hdet : ((1 : ℂ) + Complex.I) * (101 + 1000 * Complex.I) - 10 * 10 =
      -999 + 1101 * Complex.I := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 1000 * hI2
  rw [heq, inv_fin2 (hdet ▸ ce_hd1), hdet]

private lemma ce_T_add_inv : (ceT + Complex.I • ceW₂)⁻¹ =
    Matrix.diagonal ![((1 : ℂ) + Complex.I)⁻¹, ((1000 : ℂ) * (1 + Complex.I))⁻¹] := by
  have heq : ceT + Complex.I • ceW₂ =
      Matrix.diagonal ![(1 : ℂ) + Complex.I, 1000 * (1 + Complex.I)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ceW₂, ceT, Matrix.diagonal]; ring
  rw [heq]
  exact inv_diagonal_fin2 ce_h1pI (mul_ne_zero (by norm_num) ce_h1pI)

private lemma ce_T_sub_inv : (ceT - Complex.I • ceW₁)⁻¹ =
    ((999 : ℂ) - 1101 * Complex.I)⁻¹ •
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1000 : ℂ) - 101 * Complex.I else 10 * Complex.I)
        else (if j = 0 then 10 * Complex.I else 1 - Complex.I) := by
  have heq : ceT - Complex.I • ceW₁ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (1 : ℂ) - Complex.I else -(10 * Complex.I))
      else (if j = 0 then -(10 * Complex.I) else 1000 - 101 * Complex.I) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ceW₁, ceT] <;> ring
  have hdet : ((1 : ℂ) - Complex.I) * (1000 - 101 * Complex.I) -
      (-(10 * Complex.I)) * (-(10 * Complex.I)) = 999 - 1101 * Complex.I := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 1 * hI2
  rw [heq, inv_fin2 (hdet ▸ ce_hd2), hdet]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma ce_2T_sub_inv : (((2 : ℝ) : ℂ) • ceT - Complex.I • ceW₁)⁻¹ =
    ((3999 : ℂ) - 2202 * Complex.I)⁻¹ •
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (2000 : ℂ) - 101 * Complex.I else 10 * Complex.I)
        else (if j = 0 then 10 * Complex.I else 2 - Complex.I) := by
  have heq : ((2 : ℝ) : ℂ) • ceT - Complex.I • ceW₁ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (2 : ℂ) - Complex.I else -(10 * Complex.I))
      else (if j = 0 then -(10 * Complex.I) else 2000 - 101 * Complex.I) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ceW₁, ceT] <;> ring
  have hdet : ((2 : ℂ) - Complex.I) * (2000 - 101 * Complex.I) -
      (-(10 * Complex.I)) * (-(10 * Complex.I)) = 3999 - 2202 * Complex.I := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 1 * hI2
  rw [heq, inv_fin2 (hdet ▸ ce_hd3), hdet]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma ce_2T_add_inv : (((2 : ℝ) : ℂ) • ceT + Complex.I • ceW₂)⁻¹ =
    Matrix.diagonal ![((2 : ℂ) + Complex.I)⁻¹, ((1000 : ℂ) * (2 + Complex.I))⁻¹] := by
  have heq : ((2 : ℝ) : ℂ) • ceT + Complex.I • ceW₂ =
      Matrix.diagonal ![(2 : ℂ) + Complex.I, 1000 * (2 + Complex.I)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ceW₂, ceT, Matrix.diagonal]; ring
  rw [heq]
  exact inv_diagonal_fin2 ce_h2pI (mul_ne_zero (by norm_num) ce_h2pI)

private lemma ce_hB1 : 1 < ‖methodIB ceW₁ ceW₂ ceT‖ := by
  have h1 := isUnit_add_I_smul ceW₁_posDef.isHermitian ceT_posDef
  have h2 := isUnit_sub_I_smul ceW₂_posDef.isHermitian ceT_posDef
  have hentry : methodIB ceW₁ ceW₂ ceT 0 1 =
      ((10000 : ℂ) * Complex.I) / ((1 - Complex.I) * (-999 + 1101 * Complex.I)) := by
    rw [methodIB_eq h1 h2 ceT_posDef.isUnit, ce_W₂_sub_inv, ce_W₁_add_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ite_true, ite_false,
      eq_false (by decide : (0 : Fin 2) ≠ 1), eq_false (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, zero_mul, add_zero,
      ce_W₁_eval, ce_W₂_eval]
    field_simp [ce_h1mI, ce_hd1]
    apply Complex.ext <;> simp <;> ring
  have hlt : 1 < ‖methodIB ceW₁ ceW₂ ceT 0 1‖ := by
    rw [hentry]
    refine ce_sqrt_lt ?_ ?_
    · rw [Complex.normSq_mul]
      norm_num [Complex.normSq_apply]
    · rw [Complex.normSq_mul]
      norm_num [Complex.normSq_apply]
  exact hlt.trans_le (Matrix.norm_apply_le_l2_opNorm _ 0 1)

private lemma ce_hB2 : 1 < ‖methodIIB ceW₁ ceW₂ ceT‖ := by
  have h1 := isUnit_T_sub_I_smul ceW₁_posDef.isHermitian ceT_posDef
  have h2 := isUnit_T_add_I_smul ceW₂_posDef.isHermitian ceT_posDef
  have hentry : methodIIB ceW₁ ceW₂ ceT 0 1 =
      (10000 : ℂ) / ((1 + Complex.I) * (999 - 1101 * Complex.I)) := by
    rw [methodIIB_eq h1 h2 ceT_posDef.isUnit, ce_T_add_inv, ce_T_sub_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ite_true, ite_false,
      eq_false (by decide : (0 : Fin 2) ≠ 1), eq_false (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, zero_mul, add_zero,
      ce_W₁_eval, ce_W₂_eval]
    field_simp [ce_h1pI, ce_hd2]
    apply Complex.ext <;> simp <;> ring
  have hlt : 1 < ‖methodIIB ceW₁ ceW₂ ceT 0 1‖ := by
    rw [hentry]
    refine ce_sqrt_lt ?_ ?_
    · rw [Complex.normSq_mul]
      norm_num [Complex.normSq_apply]
    · rw [Complex.normSq_mul]
      norm_num [Complex.normSq_apply]
  exact hlt.trans_le (Matrix.norm_apply_le_l2_opNorm _ 0 1)

private lemma ce_hB3_1 :
    1 < ‖Matrix.splittingIterMatrix (methodIIIM ceW₁ ceW₂ ceT 1)
      (methodIIINExact ceW₁ ceW₂ ceT 1)‖ := by
  have h1 : IsUnit ((1 : ℂ) • ceT - Complex.I • ceW₁) := by
    simpa using isUnit_real_smul_sub_I_smul ceW₁_posDef.isHermitian ceT_posDef one_ne_zero
  have h2 : IsUnit ((1 : ℂ) • ceT + Complex.I • ceW₂) := by
    simpa using isUnit_real_smul_add_I_smul ceW₂_posDef.isHermitian ceT_posDef one_ne_zero
  have hentry : Matrix.splittingIterMatrix (methodIIIM ceW₁ ceW₂ ceT 1)
      (methodIIINExact ceW₁ ceW₂ ceT 1) 0 1 =
      (10000 : ℂ) / ((1 + Complex.I) * (999 - 1101 * Complex.I)) := by
    rw [methodIIIB_exact_eq h1 h2 ceT_posDef.isUnit (by norm_num)]
    have hT_sub1 : (((1 : ℝ) : ℂ) • ceT - Complex.I • ceW₁)⁻¹ = (ceT - Complex.I • ceW₁)⁻¹ := by
      simp
    have hT_add1 : (((1 : ℝ) : ℂ) • ceT + Complex.I • ceW₂)⁻¹ = (ceT + Complex.I • ceW₂)⁻¹ := by
      simp
    rw [hT_sub1, hT_add1, ce_T_sub_inv, ce_T_add_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ite_true, ite_false,
      eq_false (by decide : (0 : Fin 2) ≠ 1), eq_false (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, ce_W₁_eval, ce_W₂_eval, ce_T_eval]
    field_simp [ce_h1pI, ce_hd2]
    apply Complex.ext <;> simp <;> ring
  have hlt : 1 < ‖Matrix.splittingIterMatrix (methodIIIM ceW₁ ceW₂ ceT 1)
      (methodIIINExact ceW₁ ceW₂ ceT 1) 0 1‖ := by
    rw [hentry]
    refine ce_sqrt_lt ?_ ?_
    · rw [Complex.normSq_mul]
      norm_num [Complex.normSq_apply]
    · rw [Complex.normSq_mul]
      norm_num [Complex.normSq_apply]
  exact hlt.trans_le (Matrix.norm_apply_le_l2_opNorm _ 0 1)

private lemma ce_hB3_2 :
    1 < ‖Matrix.splittingIterMatrix (methodIIIM ceW₁ ceW₂ ceT 2)
      (methodIIINExact ceW₁ ceW₂ ceT 2)‖ := by
  have h1 := isUnit_real_smul_sub_I_smul ceW₁_posDef.isHermitian ceT_posDef
    (by norm_num : (2 : ℝ) ≠ 0)
  have h2 := isUnit_real_smul_add_I_smul ceW₂_posDef.isHermitian ceT_posDef
    (by norm_num : (2 : ℝ) ≠ 0)
  have hentry : Matrix.splittingIterMatrix (methodIIIM ceW₁ ceW₂ ceT 2)
      (methodIIINExact ceW₁ ceW₂ ceT 2) 0 1 =
      ((1 - Complex.I) * (30000 * Complex.I)) /
        ((2 + Complex.I) * (3999 - 2202 * Complex.I)) := by
    rw [methodIIIB_exact_eq h1 h2 ceT_posDef.isUnit (by norm_num), ce_2T_sub_inv, ce_2T_add_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ite_true, ite_false,
      eq_false (by decide : (0 : Fin 2) ≠ 1), eq_false (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, ce_W₁_eval, ce_W₂_eval,
      ce_T_eval]
    field_simp [ce_h2pI, ce_hd3]
    apply Complex.ext <;> simp <;> ring
  have hlt : 1 < ‖Matrix.splittingIterMatrix (methodIIIM ceW₁ ceW₂ ceT 2)
      (methodIIINExact ceW₁ ceW₂ ceT 2) 0 1‖ := by
    rw [hentry]
    refine ce_sqrt_lt ?_ ?_
    · rw [Complex.normSq_mul]
      norm_num [Complex.normSq_apply]
    · rw [Complex.normSq_mul, Complex.normSq_mul]
      norm_num [Complex.normSq_apply]
  exact hlt.trans_le (Matrix.norm_apply_le_l2_opNorm _ 0 1)

private lemma ce_unscaled_conjuncts :
    ceW₁.PosDef ∧ ceW₂.PosDef ∧ ∃ (hT : ceT.PosDef),
      ‖scaledMat ceW₂ hT‖ ≤ 1 ∧
        ‖methodIHat ceW₁ ceW₂ hT‖ ≤ 1 / Real.sqrt 2 ∧
        1 < ‖methodIB ceW₁ ceW₂ ceT‖ ∧
        ¬ (‖methodIB ceW₁ ceW₂ ceT‖ ≤ 1 / Real.sqrt 2) ∧
        1 < ‖methodIIB ceW₁ ceW₂ ceT‖ ∧
        1 < ‖Matrix.splittingIterMatrix (methodIIIM ceW₁ ceW₂ ceT 1)
          (methodIIINExact ceW₁ ceW₂ ceT 1)‖ ∧
        1 < ‖Matrix.splittingIterMatrix (methodIIIM ceW₁ ceW₂ ceT 2)
          (methodIIINExact ceW₁ ceW₂ ceT 2)‖ ∧
        ¬ (‖Matrix.splittingIterMatrix (methodIIIM ceW₁ ceW₂ ceT 2)
            (methodIIINExact ceW₁ ceW₂ ceT 2)‖ ^ 2 ≤
            1 - (2 * (2 : ℝ) - 1) / ((2 : ℝ) ^ 2 + ‖scaledMat ceW₂ hT‖ ^ 2)) ∧
        ¬ (‖Matrix.splittingIterMatrix (methodIIIM ceW₁ ceW₂ ceT 1)
            (methodIIINExact ceW₁ ceW₂ ceT 1)‖ ≤
            (Real.sqrt (1 + ‖scaledMat ceW₂ hT‖ ^ (-2 : ℤ)))⁻¹) := by
  have hscaled : scaledMat ceW₂ ceT_posDef = 1 := scaledMat_self ceT_posDef
  have hnorm_W₂ : ‖scaledMat ceW₂ ceT_posDef‖ ≤ 1 := by
    rw [hscaled]
    exact Matrix.l2_opNorm_one_le
  have hhat_bound : ‖methodIHat ceW₁ ceW₂ ceT_posDef‖ ≤ 1 / Real.sqrt 2 :=
    (methodIB_eigenvalue_le_inv_sqrt_two ceW₁_posDef ceW₂_posDef ceT_posDef (Or.inr hnorm_W₂)).1
  have hnorm_W₂_eq : ‖scaledMat ceW₂ ceT_posDef‖ = 1 := by
    rw [hscaled, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  refine ⟨ceW₁_posDef, ceW₂_posDef, ceT_posDef, hnorm_W₂, hhat_bound, ce_hB1, ?_, ce_hB2,
    ce_hB3_1, ce_hB3_2, ?_, ?_⟩
  · intro hle
    have hsqrt : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith [ce_hB1]
  · intro hle
    rw [hnorm_W₂_eq] at hle
    have hsq1 : 1 < ‖Matrix.splittingIterMatrix (methodIIIM ceW₁ ceW₂ ceT 2)
        (methodIIINExact ceW₁ ceW₂ ceT 2)‖ ^ 2 := by nlinarith [ce_hB3_2]
    norm_num at hle
    linarith
  · intro hle
    rw [hnorm_W₂_eq] at hle
    have hlt1 : (Real.sqrt (1 + (1 : ℝ) ^ (-2 : ℤ)))⁻¹ < 1 := by
      norm_num
      refine inv_lt_one_of_one_lt₀ ?_
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith [ce_hB3_1]

/-- **Erratum (`OA-MP-DKS.tex`, lines 244, 276, 331, 335, 343)**: on a positive definite `Fin 2`
system with `‖Ŵ₂‖ = 1 ≤ 1`, `‖B̂‖ ≤ 1/√2` while the unscaled iteration matrices of Method I,
Method II, and Method III at `α = 1` and `α = 2` all satisfy `1 < ‖B‖`, refuting `‖B̂‖ = √ρ(B*B)`
(line 244), `‖B‖ ≤ 1/√2` (line 276), `‖B‖ ≤ √(...) √(...) < 1` (line 331),
`‖B‖² ≤ 1 - (2α - 1)/(α² + ‖Ŵ₂‖²)` (line 335), and `‖B‖ ≤ 1/√(1 + ‖Ŵ₂‖⁻²)` (line 343). -/
theorem erratum_line276_and_331_335_343_unscaled_B_norm :
    let W₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℂ) else 101) else 10
    let W₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1000]
    let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1000]
    W₁.PosDef ∧ W₂.PosDef ∧ ∃ (hT : T.PosDef),
      ‖scaledMat W₂ hT‖ ≤ 1 ∧
        ‖methodIHat W₁ W₂ hT‖ ≤ 1 / Real.sqrt 2 ∧
        1 < ‖methodIB W₁ W₂ T‖ ∧
        ¬ (‖methodIB W₁ W₂ T‖ ≤ 1 / Real.sqrt 2) ∧
        1 < ‖methodIIB W₁ W₂ T‖ ∧
        1 < ‖Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T 1) (methodIIINExact W₁ W₂ T 1)‖ ∧
        1 < ‖Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T 2) (methodIIINExact W₁ W₂ T 2)‖ ∧
        ¬ (‖Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T 2) (methodIIINExact W₁ W₂ T 2)‖ ^ 2 ≤
            1 - (2 * (2 : ℝ) - 1) / ((2 : ℝ) ^ 2 + ‖scaledMat W₂ hT‖ ^ 2)) ∧
        ¬ (‖Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T 1) (methodIIINExact W₁ W₂ T 1)‖ ≤
            (Real.sqrt (1 + ‖scaledMat W₂ hT‖ ^ (-2 : ℤ)))⁻¹) := by
  exact ce_unscaled_conjuncts

/-- **Erratum (`OA-MP-DKS.tex`, line 320)**: the printed Method III shift vector
`(2α - 1) i (α T + i W₂) T⁻¹ (α T - i W₁) b` omits the inverse exponents and reverses the factor
order relative to `methodIIIG`. -/
theorem erratum_line320_methodIII_shift :
    let W₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let T : Matrix (Fin 2) (Fin 2) ℂ := 1
    let α : ℝ := 2
    let b : Fin 2 → ℂ := fun _ ↦ 1
    let x : Fin 2 → ℂ := 0
    W₁.PosDef ∧ W₂.PosDef ∧ T.PosDef ∧ 1 ≤ α ∧
      methodIIISweep W₁ W₂ T α b x ≠
        Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T α) (methodIIINExact W₁ W₂ T α) *ᵥ x -
          ((((2 * α - 1 : ℝ) : ℂ) * Complex.I) •
            (((α : ℂ) • T + Complex.I • W₂) * T⁻¹ * ((α : ℂ) • T - Complex.I • W₁))) *ᵥ b := by
  intro W₁ W₂ T α b x
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, by norm_num, fun heq ↦ ?_⟩
  have h1 : IsUnit ((α : ℂ) • T - Complex.I • W₁) :=
    isUnit_real_smul_sub_I_smul Matrix.PosDef.one.isHermitian Matrix.PosDef.one (by norm_num)
  have h2 : IsUnit ((α : ℂ) • T + Complex.I • W₂) :=
    isUnit_real_smul_add_I_smul Matrix.PosDef.one.isHermitian Matrix.PosDef.one (by norm_num)
  rw [methodIIISweep_eq h1 h2 Matrix.PosDef.one.isUnit (by norm_num), mulVec_zero, zero_sub,
    zero_sub] at heq
  have hneg : methodIIIG W₁ W₂ T α b =
      ((((2 * α - 1 : ℝ) : ℂ) * Complex.I) •
        (((α : ℂ) • T + Complex.I • W₂) * T⁻¹ * ((α : ℂ) • T - Complex.I • W₁))) *ᵥ b :=
    neg_inj.mp heq
  have h2sub_inv : ((α : ℂ) • T - Complex.I • W₁)⁻¹ =
      Matrix.diagonal ![((2 : ℂ) - Complex.I)⁻¹, ((2 : ℂ) - Complex.I)⁻¹] := by
    have heq2 : (α : ℂ) • T - Complex.I • W₁ =
        Matrix.diagonal ![(2 : ℂ) - Complex.I, (2 : ℂ) - Complex.I] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [α, T, W₁]
    rw [heq2]
    exact inv_diagonal_fin2
      (by intro h; have := congr_arg Complex.re h; norm_num at this)
      (by intro h; have := congr_arg Complex.re h; norm_num at this)
  have h2add_inv : ((α : ℂ) • T + Complex.I • W₂)⁻¹ =
      Matrix.diagonal ![((2 : ℂ) + Complex.I)⁻¹, ((2 : ℂ) + Complex.I)⁻¹] := by
    have heq2 : (α : ℂ) • T + Complex.I • W₂ =
        Matrix.diagonal ![(2 : ℂ) + Complex.I, (2 : ℂ) + Complex.I] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [α, T, W₂]
    rw [heq2]
    exact inv_diagonal_fin2
      (by intro h; have := congr_arg Complex.re h; norm_num at this)
      (by intro h; have := congr_arg Complex.re h; norm_num at this)
  have h0 := congr_fun hneg 0
  rw [methodIIIG_def, h2sub_inv, h2add_inv] at h0
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.diagonal_apply, ite_true, ite_false,
    eq_false (by decide : (0 : Fin 2) ≠ 1), eq_false (by decide : (1 : Fin 2) ≠ 0),
    Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, Matrix.one_apply, zero_mul,
    add_zero, W₁, W₂, T, b, α] at h0
  norm_num at h0
  have hprod : (2 - Complex.I) * (2 + Complex.I) = (5 : ℂ) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -hI2
  have hinv5 : (2 - Complex.I)⁻¹ * (2 + Complex.I)⁻¹ = (5 : ℂ)⁻¹ := by
    rw [← mul_inv, hprod]
  have hmul5 : (2 + Complex.I) * (2 - Complex.I) = (5 : ℂ) := by
    rw [mul_comm, hprod]
  rw [hinv5, hmul5] at h0
  norm_num at h0

/-- **Erratum (`OA-MP-DKS.tex`, line 325)**: the printed Method III remainder matrix `methodIIIN`
with signs `- i W₂` and `+ i W₁` fails both `M - N = A` and `M⁻¹ N = B`; the exact remainder is
`methodIIINExact` (`methodIIIM_sub_methodIIINExact`, `methodIIIB_exact_eq`). -/
theorem erratum_line325_methodIII_splitting :
    let W₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
    let T : Matrix (Fin 2) (Fin 2) ℂ := 1
    let α : ℝ := 2
    W₁.PosDef ∧ W₂.PosDef ∧ T.PosDef ∧ 1 ≤ α ∧
      methodIIIM W₁ W₂ T α - methodIIIN W₁ W₂ T α ≠ systemMatrix W₁ W₂ T ∧
        Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T α) (methodIIIN W₁ W₂ T α) ≠
          Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T α) (methodIIINExact W₁ W₂ T α) := by
  intro W₁ W₂ T α
  have hW₁ : W₁.PosDef := Matrix.PosDef.one
  have hW₂ : W₂.PosDef := by
    have heq : W₂ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp [W₂, Complex.real_smul]
    rw [heq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hT : T.PosDef := Matrix.PosDef.one
  refine ⟨hW₁, hW₂, hT, by norm_num, ?_, ?_⟩
  · intro heq
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    simp only [methodIIIM_def, methodIIIN_def, systemMatrix_def, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      inv_one, Matrix.one_apply, W₁, W₂, T, α] at h00
    have hre := congr_arg Complex.re h00
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat] at hre
    norm_num at hre
  · intro heq
    have hmul := congr_arg (methodIIIM W₁ W₂ T α * ·) heq
    have hM := isUnit_methodIIIM hW₁ hW₂ hT (by norm_num : (1 : ℝ) ≤ α)
    have hMM : methodIIIM W₁ W₂ T α * (methodIIIM W₁ W₂ T α)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((methodIIIM W₁ W₂ T α).isUnit_iff_isUnit_det.mp hM)
    rw [Matrix.splittingIterMatrix_def, Matrix.splittingIterMatrix_def,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMM, Matrix.one_mul, Matrix.one_mul] at hmul
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmul
    simp only [methodIIIN_def, methodIIINExact_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_two, inv_one, Matrix.one_apply, W₁, W₂, T, α] at h00
    norm_num at h00
    have him := congr_arg Complex.im h00
    simp [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] at him
    norm_num at him

/-- **Erratum (`OA-MP-DKS.tex`, line 337)**: the printed formula
`α_paper = 1/2 + √(1/2 + ‖W₂‖²)` fails to minimize `1 - (2α - 1)/(α² + ‖Ŵ₂‖²)` both in the
radicand constant (`1/2` vs `1/4` at `W₂ = T = 1`) and in the unscaled norm (`‖W₂‖` vs `‖Ŵ₂‖`
at `W₂ = T = 4 I`); the exact minimizer is `α₀ = 1/2 + √(1/4 + ‖Ŵ₂‖²)`
(`methodIII_optimal_alpha`). -/
theorem erratum_line337_optimal_alpha :
    let W₂_unit : Matrix (Fin 2) (Fin 2) ℂ := 1
    let T_unit : Matrix (Fin 2) (Fin 2) ℂ := 1
    let α₀_unit := 1 / 2 + Real.sqrt (1 / 4 + ‖scaledMat W₂_unit (Matrix.PosDef.one :
      T_unit.PosDef)‖ ^ 2)
    let α_paper_unit := 1 / 2 + Real.sqrt (1 / 2 + ‖W₂_unit‖ ^ 2)
    let W₂_scaled : Matrix (Fin 2) (Fin 2) ℂ := (4 : ℂ) • 1
    let T_scaled : Matrix (Fin 2) (Fin 2) ℂ := (4 : ℂ) • 1
    W₂_unit.PosDef ∧ W₂_scaled.PosDef ∧ ∃ (hTu : T_unit.PosDef) (hTs : T_scaled.PosDef),
      1 - (2 * α₀_unit - 1) / (α₀_unit ^ 2 + ‖scaledMat W₂_unit hTu‖ ^ 2) <
        1 - (2 * α_paper_unit - 1) / (α_paper_unit ^ 2 + ‖scaledMat W₂_unit hTu‖ ^ 2) ∧
      let α₀_s := 1 / 2 + Real.sqrt (1 / 4 + ‖scaledMat W₂_scaled hTs‖ ^ 2)
      let α_unscaled := 1 / 2 + Real.sqrt (1 / 4 + ‖W₂_scaled‖ ^ 2)
      1 - (2 * α₀_s - 1) / (α₀_s ^ 2 + ‖scaledMat W₂_scaled hTs‖ ^ 2) <
        1 - (2 * α_unscaled - 1) / (α_unscaled ^ 2 + ‖scaledMat W₂_scaled hTs‖ ^ 2) := by
  intro W₂_unit T_unit α₀_unit α_paper_unit W₂_scaled T_scaled
  have hW₂u : W₂_unit.PosDef := Matrix.PosDef.one
  have hTu : T_unit.PosDef := Matrix.PosDef.one
  have h4pos : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M = (4 : ℂ) • 1 → M.PosDef := by
    intro M hM
    rw [hM, show (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (4 : ℝ) • 1 by
      ext i j; simp [Complex.real_smul]]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hW₂s : W₂_scaled.PosDef := h4pos W₂_scaled rfl
  have hTs : T_scaled.PosDef := h4pos T_scaled rfl
  have hstrict_min : ∀ c α : ℝ, c = 1 → 1 / 2 + Real.sqrt (1 / 4 + 1) < α →
      1 - (2 * (1 / 2 + Real.sqrt (1 / 4 + c ^ 2)) - 1) /
          ((1 / 2 + Real.sqrt (1 / 4 + c ^ 2)) ^ 2 + c ^ 2) <
        1 - (2 * α - 1) / (α ^ 2 + c ^ 2) := by
    intro c α hc hα
    subst hc
    rw [one_pow]
    set r := Real.sqrt ((1 : ℝ) / 4 + 1)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
    have hr_sq : r ^ 2 = 1 / 4 + 1 := Real.sq_sqrt (by norm_num)
    have hval0 : (2 * (1 / 2 + r) - 1) / ((1 / 2 + r) ^ 2 + 1) = 2 / (1 + 2 * r) := by
      have hnum : 2 * (1 / 2 + r) - 1 = 2 * r := by ring
      have hden : (1 / 2 + r) ^ 2 + 1 = r * (1 + 2 * r) := by nlinarith [hr_sq]
      rw [hnum, hden]
      have h12r : 1 + 2 * r ≠ 0 := by linarith
      field_simp [hr_pos.ne', h12r]
    rw [hval0]
    suffices h : (2 * α - 1) / (α ^ 2 + 1) < 2 / (1 + 2 * r) by linarith
    have hden_pos : 0 < α ^ 2 + 1 := by positivity
    have h12r_pos : 0 < 1 + 2 * r := by linarith
    rw [div_lt_div_iff₀ hden_pos h12r_pos]
    have hdiff_pos : 0 < (α - (1 / 2 + r)) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith [hr_sq]
  refine ⟨hW₂u, hW₂s, hTu, hTs, ?_, ?_⟩
  · have hn1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    have hsc1 : ‖scaledMat W₂_unit hTu‖ = 1 := by
      rw [scaledMat_one, hn1]
    have hgt : 1 / 2 + Real.sqrt (1 / 4 + 1) < α_paper_unit := by
      dsimp only [α_paper_unit, W₂_unit]
      rw [hn1]
      have hlt_rad : (1 : ℝ) / 4 + 1 < 1 / 2 + 1 ^ 2 := by norm_num
      linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4 + 1) hlt_rad]
    simpa only [α₀_unit, hsc1] using hstrict_min ‖scaledMat W₂_unit hTu‖ α_paper_unit hsc1 hgt
  · intro α₀_s α_unscaled
    have hsc_s : ‖scaledMat W₂_scaled hTs‖ = 1 := by
      rw [scaledMat_self hTs, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    have hn4 : ‖W₂_scaled‖ = 4 := by
      have hd : W₂_scaled = Matrix.diagonal ![(4 : ℂ), 4] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [W₂_scaled]
      rw [hd, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i; fin_cases i <;> norm_num
      · exact (norm_le_pi_norm ![(4 : ℂ), 4] (0 : Fin 2)).trans' (by norm_num)
    have hgt : 1 / 2 + Real.sqrt (1 / 4 + 1) < α_unscaled := by
      dsimp only [α_unscaled]
      rw [hn4]
      have hlt_rad : (1 : ℝ) / 4 + 1 < 1 / 4 + 4 ^ 2 := by norm_num
      linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4 + 1) hlt_rad]
    simpa only [α₀_s, hsc_s] using hstrict_min ‖scaledMat W₂_scaled hTs‖ α_unscaled hsc_s hgt

end ErrataMethodIII

end Papers.arxiv_2110_00537
