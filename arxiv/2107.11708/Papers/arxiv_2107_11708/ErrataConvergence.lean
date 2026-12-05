module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Yu, Ning Dong, "Large-Scale Algebraic
   Riccati Equations with High-Rank Nonlinear Terms and Constant Terms", arXiv:2107.11708v1,
   https://arxiv.org/abs/2107.11708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11708.Convergence
public import Papers.arxiv_2107_11708.FSDA

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel

/-!
# Corollary 2.2 Errata, Repaired Banded/Low-Rank Convergence, and Non-Zero Factor Remark

Formalizes compiling, non-degenerate counterexamples and repaired convergence theorems for
Corollary 2.2 (`HrGH.tex` lines 545--564) and Remark 2.2 (`HrGH.tex` lines 566--568) in
`HrGH.tex` (`arXiv:2107.11708`), inside
`namespace Papers.arxiv_2107_11708`.

## Main declarations

* Shared diagonal matrix helpers: `isBanded_diagonal`, `posDef_finTwo_diagonal`,
  `finTwo_diag_mul_diag`, `finTwo_diag_inv`, `finTwo_diag_isUnit`.
* Corollary 2.2 counterexample and repaired theorem (`HrGH.tex` lines 545--564): `cor22DA0`,
  `cor22L10`, `cor22L20`, `cor22DG0`, `cor22DH0`, `cor22WitnessInit`,
  `cor22Witness_hypotheses`, `cor22XDVal`, `cor22SDVal`, `cor22XD`, `cor22_counterexample`,
  `cor22_repaired`.
* Non-convergence of individual `A`-factors (`HrGH.tex` lines 566--568):
  `fsdaStateSeq_preserves_initial_cols`, `remark22_factors_not_convergent`.

## Source correspondence

* `HrGH.tex` lines 545--564 (Corollary 2.2): `cor22_counterexample`, `cor22_repaired`.
* `HrGH.tex` lines 566--568 (Remark): `fsdaStateSeq_preserves_initial_cols`,
  `remark22_factors_not_convergent`.

## Formalization Notes

Literal Corollary 2.2 (`HrGH.tex` lines 545--564) omits the independent banded-recursion rate
`ρ(S_D)` / `ρ(T_D)` when `(D₀^A, D₀^G, D₀^H)` decouples from `(A₀, G₀, H₀)`, prints `ρ(T)` rather
than `ρ(S)` on `L_{1,k}^A K_k^A (L_{2,k}^A)ᵀ`, and asserts fixed-size entrywise convergence of
growing-dimension factors `L_k^H, K_k^H, L_k^G, K_k^G` (`cor22_counterexample`, `cor22_repaired`),
while noting that `ρ(S) = ρ(T)` always holds under the hypotheses of Theorem 2.1 when `ρ(S) < 1`
and `ρ(T) < 1`.
-/

open Filter
open scoped Matrix Topology

@[expose] public section

namespace Papers.arxiv_2107_11708

/-! ### Shared Diagonal Matrix Helpers -/

section SharedHelpers

/-- Any diagonal matrix is banded with lower and upper bandwidths `(0, 0)`. -/
theorem isBanded_diagonal {N : ℕ} (d : Fin N → ℝ) :
    (Matrix.diagonal d).IsBanded 0 0 := fun i j hgt ↦ by
  have hij : i ≠ j := by
    intro h; subst h; rcases hgt with h1 | h1 <;> omega
  exact Matrix.diagonal_apply_ne d hij

/-- A `2 × 2` real diagonal matrix with positive diagonal entries is positive definite. -/
theorem posDef_finTwo_diagonal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ (Matrix.diagonal ![a, b] *ᵥ x) = a * x 0 ^ 2 + b * x 1 ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec_diagonal, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, sq]
      ring
    rw [hquad]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i <;> dsimp at hi <;>
      nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Product of two `2 × 2` real diagonal matrices. -/
theorem finTwo_diag_mul_diag (a b c d : ℝ) :
    Matrix.diagonal ![a, b] * Matrix.diagonal ![c, d] = Matrix.diagonal ![a * c, b * d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Inverse of a `2 × 2` real diagonal matrix with nonzero diagonal entries. -/
theorem finTwo_diag_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [finTwo_diag_mul_diag, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Invertibility of a `2 × 2` real diagonal matrix with nonzero diagonal entries. -/
theorem finTwo_diag_isUnit {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (Matrix.diagonal ![a, b]) := by
  refine ⟨⟨Matrix.diagonal ![a, b], Matrix.diagonal ![a⁻¹, b⁻¹], ?_, ?_⟩, rfl⟩
  · rw [finTwo_diag_mul_diag, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [finTwo_diag_mul_diag, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb]
    ext i j; fin_cases i <;> fin_cases j <;> simp

end SharedHelpers

/-! ### 1. Corollary 2.2 Errata: Banded Splitting vs. Closed-Loop Decay -/

section Corollary22Errata

/-- Banded matrix `D₀^A` of the rank-1 `2 × 2` banded-splitting counterexample. -/
noncomputable def cor22DA0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 40 / 401]

/-- Left low-rank factor `L₁₀^A` of the rank-1 `2 × 2` banded-splitting counterexample. -/
noncomputable def cor22L10 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if (i : ℕ) = 0 then (2 : ℝ) else 0

/-- Right low-rank factor `L₂₀^A` of the rank-1 `2 × 2` banded-splitting counterexample. -/
noncomputable def cor22L20 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if (i : ℕ) = 0 then (-1 : ℝ) else 0

/-- Banded nonlinear term `D₀^G` of the rank-1 `2 × 2` banded-splitting counterexample. -/
noncomputable def cor22DG0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 399 / 401]

/-- Banded constant term `D₀^H` of the rank-1 `2 × 2` banded-splitting counterexample. -/
noncomputable def cor22DH0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 399 / 401]

/-- Non-degenerate rank-1 `2 × 2` FSDA counterexample: `D₀^A` is invertible diagonal
`(2, 40/401)`, `L₁₀^A, L₂₀^A` are rank-1 factors with `A₀ = diag(0, 40/401) ≠ 0`, and
`D₀^G = D₀^H = diag(1, 399/401) > 0`. -/
noncomputable def cor22WitnessInit : BandedLRInit 2 1 where
  dA0 := cor22DA0; l10 := cor22L10; l20 := cor22L20
  dG0 := cor22DG0; dH0 := cor22DH0
  bwA := (0, 0); bwG := (0, 0); bwH := (0, 0)
  dA0_isBanded := isBanded_diagonal _; dG0_isBanded := isBanded_diagonal _
  dH0_isBanded := isBanded_diagonal _
  dG0_isSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [cor22DG0]
  dH0_isSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [cor22DH0]

private theorem cor22_dA0_eq : cor22WitnessInit.dA0 = cor22DA0 := rfl
private theorem cor22_dG0_eq : cor22WitnessInit.dG0 = cor22DG0 := rfl
private theorem cor22_dH0_eq : cor22WitnessInit.dH0 = cor22DH0 := rfl

private theorem cor22_toA_eq : cor22WitnessInit.toA = Matrix.diagonal ![0, 40 / 401] := by
  rw [BandedLRInit.toA_apply]; change cor22DA0 + cor22L10 * cor22L20ᵀ = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [cor22DA0, cor22L10, cor22L20, Matrix.mul_apply]

private theorem finTwo_diag_pow (a b : ℝ) (k : ℕ) :
    (Matrix.diagonal ![a, b]) ^ k = Matrix.diagonal ![a ^ k, b ^ k] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih => rw [pow_succ, ih, finTwo_diag_mul_diag, pow_succ a k, pow_succ b k]

private theorem finTwo_diag_l1OpNorm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Matrix.diagonal ![a, b]).l1OpNorm = max a b := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have hs0 : ((∑ i : Fin 2, ‖(Matrix.diagonal ![a, b]) i 0‖₊ : NNReal) : ℝ) = a := by
    simp [Fin.sum_univ_two, abs_of_nonneg ha]
  have hs1 : ((∑ i : Fin 2, ‖(Matrix.diagonal ![a, b]) i 1‖₊ : NNReal) : ℝ) = b := by
    simp [Fin.sum_univ_two, abs_of_nonneg hb]
  have hsup : (Finset.univ.sup fun j : Fin 2 ↦ ∑ i : Fin 2, ‖(Matrix.diagonal ![a, b]) i j‖₊) ≤
      ⟨max a b, le_max_of_le_left ha⟩ := by
    refine Finset.sup_le fun j _ ↦ NNReal.coe_le_coe.mp ?_
    fin_cases j
    · change ((∑ i : Fin 2, ‖(Matrix.diagonal ![a, b]) i 0‖₊ : NNReal) : ℝ) ≤ max a b
      rw [hs0]; exact le_max_left _ _
    · change ((∑ i : Fin 2, ‖(Matrix.diagonal ![a, b]) i 1‖₊ : NNReal) : ℝ) ≤ max a b
      rw [hs1]; exact le_max_right _ _
  refine le_antisymm (NNReal.coe_le_coe.mpr hsup) (max_le ?_ ?_)
  · nth_rw 1 [← hs0]; exact NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun c : Fin 2 ↦ ∑ i : Fin 2, ‖(Matrix.diagonal ![a, b]) i c‖₊) (Finset.mem_univ 0))
  · nth_rw 1 [← hs1]; exact NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun c : Fin 2 ↦ ∑ i : Fin 2, ‖(Matrix.diagonal ![a, b]) i c‖₊) (Finset.mem_univ 1))

private theorem finTwo_diag_realSpectralRadius {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Matrix.diagonal ![a, b]).realSpectralRadius = max a b := by
  let M := Matrix.diagonal ![a, b]
  have hev : ∀ k : ℕ, 1 ≤ k → ((M ^ k).l1OpNorm) ^ ((1 : ℝ) / (k : ℝ)) = max a b := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hm_nn : 0 ≤ max a b := le_max_of_le_left ha
    have hpow_max : max (a ^ k) (b ^ k) = (max a b) ^ k := by
      rcases le_total a b with hab | hab
      · simp [hab, pow_le_pow_left₀ ha hab k]
      · simp [hab, pow_le_pow_left₀ hb hab k]
    rw [show M ^ k = Matrix.diagonal ![a ^ k, b ^ k] from finTwo_diag_pow a b k,
      finTwo_diag_l1OpNorm (pow_nonneg ha k) (pow_nonneg hb k), hpow_max,
      ← Real.rpow_natCast (max a b) k, ← Real.rpow_mul hm_nn,
      mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  exact tendsto_nhds_unique M.tendsto_l1OpNorm_pow_one_div_realSpectralRadius
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with k hk; exact (hev k hk).symm))

/-- Standing and convergence hypotheses of `cor22WitnessInit`: `A₀ ≠ 0`, `IsUnit D₀^A`,
`G₀, H₀ > 0`, `X = Y = I > 0` solve DARE and dual DARE, and `ρ(S) = ρ(T) = 1/20 < 1`. -/
theorem cor22Witness_hypotheses :
    cor22WitnessInit.toA ≠ 0 ∧
      IsUnit cor22WitnessInit.dA0 ∧
      cor22WitnessInit.toG.PosDef ∧
      cor22WitnessInit.toH.PosDef ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      IsDareSolution cor22WitnessInit.toA cor22WitnessInit.toG cor22WitnessInit.toH 1 ∧
      IsDualDareSolution cor22WitnessInit.toA cor22WitnessInit.toG cor22WitnessInit.toH 1 ∧
      sdaClosedLoopS cor22WitnessInit.toA cor22WitnessInit.toG 1 = Matrix.diagonal ![0, 1 / 20] ∧
      sdaClosedLoopT cor22WitnessInit.toA cor22WitnessInit.toH 1 = Matrix.diagonal ![0, 1 / 20] ∧
      (sdaClosedLoopS cor22WitnessInit.toA cor22WitnessInit.toG 1).realSpectralRadius = 1 / 20 ∧
      (sdaClosedLoopT cor22WitnessInit.toA cor22WitnessInit.toH 1).realSpectralRadius = 1 / 20 ∧
      (sdaClosedLoopS cor22WitnessInit.toA cor22WitnessInit.toG 1).realSpectralRadius < 1 ∧
      (sdaClosedLoopT cor22WitnessInit.toA cor22WitnessInit.toH 1).realSpectralRadius < 1 := by
  have hGpd : cor22WitnessInit.toG.PosDef := posDef_finTwo_diagonal (by norm_num) (by norm_num)
  have hHpd : cor22WitnessInit.toH.PosDef := posDef_finTwo_diagonal (by norm_num) (by norm_num)
  have h1pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    exact posDef_finTwo_diagonal zero_lt_one zero_lt_one
  have hinv_eq : (1 + cor22WitnessInit.toG * (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      Matrix.diagonal ![1 / 2, 401 / 800] := by
    change (1 + cor22DG0 * 1)⁻¹ = _
    have hsum : 1 + cor22DG0 * 1 = Matrix.diagonal ![2, 800 / 401] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [cor22DG0]; all_goals norm_num
    rw [hsum, finTwo_diag_inv (by norm_num) (by norm_num)]; norm_num
  have hGH : cor22WitnessInit.toH = cor22WitnessInit.toG := rfl
  have hinvH_eq : (1 + cor22WitnessInit.toH * (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      Matrix.diagonal ![1 / 2, 401 / 800] := by rw [hGH, hinv_eq]
  have hS_eq : sdaClosedLoopS cor22WitnessInit.toA cor22WitnessInit.toG 1 =
      Matrix.diagonal ![0, 1 / 20] := by
    rw [sdaClosedLoopS_apply, hinv_eq, cor22_toA_eq, finTwo_diag_mul_diag]; norm_num
  have hAT : cor22WitnessInit.toAᵀ = cor22WitnessInit.toA := by
    rw [cor22_toA_eq, Matrix.diagonal_transpose]
  have hT_eq : sdaClosedLoopT cor22WitnessInit.toA cor22WitnessInit.toH 1 =
      Matrix.diagonal ![0, 1 / 20] := by
    rw [sdaClosedLoopT_apply, hinvH_eq, hAT, cor22_toA_eq, finTwo_diag_mul_diag]; norm_num
  have hS_rad : (sdaClosedLoopS cor22WitnessInit.toA cor22WitnessInit.toG 1).realSpectralRadius =
      1 / 20 := by rw [hS_eq, finTwo_diag_realSpectralRadius (by norm_num) (by norm_num)]; norm_num
  have hT_rad : (sdaClosedLoopT cor22WitnessInit.toA cor22WitnessInit.toH 1).realSpectralRadius =
      1 / 20 := by rw [hT_eq, finTwo_diag_realSpectralRadius (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_, finTwo_diag_isUnit (by norm_num) (by norm_num), hGpd, hHpd, h1pd, ?_, ?_, hS_eq,
    hT_eq, hS_rad, hT_rad, by linarith, by linarith⟩
  · intro h0; have h11 := congrFun (congrFun h0 1) 1; rw [cor22_toA_eq] at h11; norm_num at h11
  · refine ⟨isUnit_one_add_mul_of_posSemidef hGpd.posSemidef h1pd.posSemidef, ?_⟩
    rw [dareResidual_apply, hinv_eq, cor22_toA_eq, BandedLRInit.toH_apply, cor22_dH0_eq,
      Matrix.mul_one, Matrix.diagonal_transpose, finTwo_diag_mul_diag, finTwo_diag_mul_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp [cor22DH0]; norm_num
  · refine ⟨isUnit_one_add_mul_of_posSemidef hHpd.posSemidef h1pd.posSemidef, ?_⟩
    rw [dualDareResidual_apply, hinvH_eq, hAT, cor22_toA_eq, BandedLRInit.toG_apply,
      cor22_dG0_eq, Matrix.mul_one, finTwo_diag_mul_diag, finTwo_diag_mul_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp [cor22DG0]; norm_num

/-- Scalar `(0, 0)` stabilizing solution `2 + √5` of the decoupled banded DARE. -/
noncomputable def cor22XDVal : ℝ := 2 + Real.sqrt 5
/-- Closed-loop `(0, 0)` multiplier `(3 - √5) / 2` of the decoupled banded DARE. -/
noncomputable def cor22SDVal : ℝ := (3 - Real.sqrt 5) / 2
/-- Stabilizing solution `X_D = diag(2 + √5, 1)` of the decoupled banded DARE. -/
noncomputable def cor22XD : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![cor22XDVal, 1]

private theorem cor22_sqrt5_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 9 / 4 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private theorem cor22_sD_bounds : 3 / 8 < cor22SDVal ∧ cor22SDVal < 1 / 2 :=
  ⟨by dsimp only [cor22SDVal]; linarith [cor22_sqrt5_bounds.2],
   by dsimp only [cor22SDVal]; linarith [cor22_sqrt5_bounds.1]⟩

private theorem cor22_xD_bounds : 4 < cor22XDVal ∧ cor22XDVal < 17 / 4 :=
  ⟨by dsimp only [cor22XDVal]; linarith [cor22_sqrt5_bounds.1],
   by dsimp only [cor22XDVal]; linarith [cor22_sqrt5_bounds.2]⟩

private theorem cor22_XD_dare :
    cor22XD.PosDef ∧
      IsDareSolution cor22DA0 cor22DG0 cor22DH0 cor22XD ∧
      IsDualDareSolution cor22DA0 cor22DG0 cor22DH0 cor22XD ∧
      sdaClosedLoopS cor22DA0 cor22DG0 cor22XD = Matrix.diagonal ![cor22SDVal, 1 / 20] ∧
      (sdaClosedLoopS cor22DA0 cor22DG0 cor22XD).realSpectralRadius < 1 ∧
      (sdaClosedLoopT cor22DA0 cor22DH0 cor22XD).realSpectralRadius < 1 := by
  have hx0 : 0 < cor22XDVal := by linarith [cor22_xD_bounds.1]
  have hXDpd : cor22XD.PosDef := posDef_finTwo_diagonal hx0 zero_lt_one
  have h1x : 1 + cor22XDVal ≠ 0 := by linarith
  have hsum : 1 + cor22DG0 * cor22XD = Matrix.diagonal ![1 + cor22XDVal, 800 / 401] := by
    rw [cor22DG0, cor22XD, finTwo_diag_mul_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hinv : (1 + cor22DG0 * cor22XD)⁻¹ =
      Matrix.diagonal ![(1 + cor22XDVal)⁻¹, 401 / 800] := by
    rw [hsum, finTwo_diag_inv h1x (by norm_num)]; norm_num
  have hu : IsUnit (1 + cor22DG0 * cor22XD) := by
    rw [hsum]; exact finTwo_diag_isUnit h1x (by norm_num)
  have hxsq : cor22XDVal ^ 2 = 4 * cor22XDVal + 1 := by
    dsimp only [cor22XDVal]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hdare_res : dareResidual cor22DA0 cor22DG0 cor22DH0 cor22XD = 0 := by
    rw [dareResidual_apply, hinv, cor22DA0, cor22DH0, cor22XD, Matrix.diagonal_transpose,
      finTwo_diag_mul_diag, finTwo_diag_mul_diag, finTwo_diag_mul_diag]
    have h00 : -cor22XDVal + 2 * cor22XDVal * (1 + cor22XDVal)⁻¹ * 2 + 1 = 0 := by
      have hfac : -cor22XDVal + 2 * cor22XDVal * (1 + cor22XDVal)⁻¹ * 2 + 1 =
          (-(cor22XDVal ^ 2) + 4 * cor22XDVal + 1) * (1 + cor22XDVal)⁻¹ := by
        field_simp [h1x]; ring
      rw [hfac, hxsq]; ring
    ext i j; fin_cases i <;> fin_cases j
    · change -cor22XDVal + 2 * cor22XDVal * (1 + cor22XDVal)⁻¹ * 2 + 1 = 0; exact h00
    · change -0 + 0 + 0 = (0 : ℝ); norm_num
    · change -0 + 0 + 0 = (0 : ℝ); norm_num
    · change -1 + (40 / 401) * 1 * (401 / 800) * (40 / 401) + 399 / 401 = (0 : ℝ); norm_num
  have hAT : cor22DA0ᵀ = cor22DA0 := by rw [cor22DA0, Matrix.diagonal_transpose]
  have hdual_res : dualDareResidual cor22DA0 cor22DG0 cor22DH0 cor22XD = 0 := by
    have h1 := hdare_res
    rw [dareResidual_apply, hAT, show cor22DH0 = cor22DG0 from rfl] at h1
    rw [dualDareResidual_apply, hAT, show cor22DH0 = cor22DG0 from rfl]; exact h1
  have hsD_eq : 2 * (1 + cor22XDVal)⁻¹ = cor22SDVal := by
    have h35 : 3 + Real.sqrt 5 ≠ 0 := by linarith [cor22_sqrt5_bounds.1]
    have hmul : (3 + Real.sqrt 5) * cor22SDVal = 2 := by
      dsimp only [cor22SDVal]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    have hdiv : cor22SDVal = 2 / (3 + Real.sqrt 5) := eq_div_of_mul_eq h35 (by linarith [hmul])
    dsimp only [cor22XDVal]; rw [hdiv]; field_simp [h35]; ring
  have hSD_eq : sdaClosedLoopS cor22DA0 cor22DG0 cor22XD =
      Matrix.diagonal ![cor22SDVal, 1 / 20] := by
    rw [sdaClosedLoopS_apply, hinv, cor22DA0, finTwo_diag_mul_diag]
    rw [show (1 + cor22XDVal)⁻¹ * 2 = cor22SDVal by linarith]; norm_num
  have hTD_eq : sdaClosedLoopT cor22DA0 cor22DH0 cor22XD =
      Matrix.diagonal ![cor22SDVal, 1 / 20] := by
    have h2 := hSD_eq; rw [sdaClosedLoopS_apply] at h2
    rw [sdaClosedLoopT_apply, hAT, show cor22DH0 = cor22DG0 from rfl]; exact h2
  have hSD_rad : (sdaClosedLoopS cor22DA0 cor22DG0 cor22XD).realSpectralRadius < 1 := by
    rw [hSD_eq, finTwo_diag_realSpectralRadius (by linarith [cor22_sD_bounds.1]) (by norm_num)]
    exact max_lt (by linarith [cor22_sD_bounds.2]) (by norm_num)
  exact ⟨hXDpd, ⟨hu, hdare_res⟩, ⟨by simpa only [cor22DG0, cor22DH0] using hu, hdual_res⟩,
    hSD_eq, hSD_rad, by rw [hTD_eq, ← hSD_eq]; exact hSD_rad⟩

private theorem isDiag_sdaNext {A G H : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, i ≠ j → A i j = 0) (hG : ∀ i j, i ≠ j → G i j = 0)
    (hH : ∀ i j, i ≠ j → H i j = 0) :
    (∀ i j, i ≠ j → sdaNextA A G H i j = 0) ∧
      (∀ i j, i ≠ j → sdaNextG A G H i j = 0) ∧
      (∀ i j, i ≠ j → sdaNextH A G H i j = 0) := by
  have toDiag : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, i ≠ j → M i j = 0) →
      M = Matrix.diagonal (fun i ↦ M i i) := fun M hM ↦ by
    ext i j; by_cases hij : i = j <;> simp [hij, hM]
  have h1GH : 1 + G * H = Matrix.diagonal ![1 + G 0 0 * H 0 0, 1 + G 1 1 * H 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hG, hH]
  have hinv_diag : ∀ i j : Fin 2, i ≠ j → ((1 + G * H)⁻¹) i j = 0 := fun i j hij ↦ by
    by_cases h0 : 1 + G 0 0 * H 0 0 = 0
    · simp [Matrix.inv_def, show (1 + G * H).det = 0 by rw [h1GH, Matrix.det_diagonal]; simp [h0]]
    · by_cases h1 : 1 + G 1 1 * H 1 1 = 0
      · simp [Matrix.inv_def, show (1 + G * H).det = 0 by rw [h1GH, Matrix.det_diagonal]; simp [h1]]
      · rw [h1GH, finTwo_diag_inv h0 h1]; exact Matrix.diagonal_apply_ne _ hij
  have hAd := toDiag A hA; have hGd := toDiag G hG; have hHd := toDiag H hH
  have hinvd := toDiag (1 + G * H)⁻¹ hinv_diag
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [sdaNextA_apply, hinvd, hAd, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact Matrix.diagonal_apply_ne _ hij
  · rw [sdaNextG_apply, hinvd, hAd, hGd, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.add_apply]
    simp only [Matrix.diagonal_apply_ne _ hij, add_zero]
  · rw [sdaNextH_apply, hinvd, hAd, hHd, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.add_apply]
    simp only [Matrix.diagonal_apply_ne _ hij, add_zero]

private theorem cor22_bandedSeq_isDiag (k : ℕ) :
    (∀ i j, i ≠ j → (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).1 i j = 0) ∧
      (∀ i j, i ≠ j → (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).2.1 i j = 0) ∧
      (∀ i j, i ≠ j → (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).2.2 i j = 0) := by
  induction k with
  | zero => exact ⟨fun _ _ h ↦ Matrix.diagonal_apply_ne _ h,
      fun _ _ h ↦ Matrix.diagonal_apply_ne _ h, fun _ _ h ↦ Matrix.diagonal_apply_ne _ h⟩
  | succ k ih => rw [sdaSeq_succ]; exact isDiag_sdaNext ih.1 ih.2.1 ih.2.2

private theorem abs_entry_le_l1OpNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |M i j| ≤ M.l1OpNorm := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have h1 : ‖M i j‖₊ ≤ ∑ i' : Fin m, ‖M i' j‖₊ :=
    Finset.single_le_sum (f := fun i' : Fin m ↦ ‖M i' j‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  have h2 : (∑ i' : Fin m, ‖M i' j‖₊) ≤
      Finset.univ.sup fun c : Fin n ↦ ∑ i' : Fin m, ‖M i' c‖₊ :=
    Finset.le_sup (f := fun c : Fin n ↦ ∑ i' : Fin m, ‖M i' c‖₊) (Finset.mem_univ j)
  simpa only [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (h1.trans h2)

private theorem l1OpNorm_le_sum_abs (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.l1OpNorm ≤ ∑ j : Fin 2, ∑ i : Fin 2, |M i j| := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have hnn : 0 ≤ ∑ j : Fin 2, ∑ i : Fin 2, |M i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  change ((Finset.univ.sup fun j : Fin 2 ↦ ∑ i : Fin 2, ‖M i j‖₊ : NNReal) : ℝ) ≤
    ((⟨∑ j : Fin 2, ∑ i : Fin 2, |M i j|, hnn⟩ : NNReal) : ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦ NNReal.coe_le_coe.mp ?_)
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j : Fin 2 ↦ ∑ i : Fin 2, |M i j|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

private theorem tendsto_l1OpNorm_zero {f : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto (fun k ↦ (f k).l1OpNorm) atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ Matrix.l1OpNorm_nonneg _) (fun k ↦ l1OpNorm_le_sum_abs (f k)) ?_
  have hz : ((0 : ℝ) + 0) + (0 + 0) = 0 := by ring
  have hentry : ∀ i j : Fin 2, Tendsto (fun k ↦ |f k i j|) atTop (𝓝 0) := fun i j ↦ by
    have hij := (((continuous_apply j : Continuous (fun v : Fin 2 → ℝ ↦ v j)).comp
      (continuous_apply i : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i))).tendsto
      0).comp hf
    have hres : Tendsto (fun k ↦ |f k i j|) atTop (𝓝 |(0 : ℝ)|) :=
      (continuous_abs.tendsto 0).comp hij
    rwa [abs_zero] at hres
  simp only [Fin.sum_univ_two]; rw [← hz]
  exact ((hentry 0 0).add (hentry 1 0)).add ((hentry 0 1).add (hentry 1 1))

private theorem bddAbove_rpow_of_tendsto_zero {f : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ ((f k).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) := by
  have hev : ∀ᶠ k : ℕ in atTop, ((f k).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ)) ≤ 1 := by
    filter_upwards [(tendsto_l1OpNorm_zero hf).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with k hk
    exact (Real.rpow_le_rpow (Matrix.l1OpNorm_nonneg _) hk (by positivity)).trans_eq
      (Real.one_rpow _)
  exact ⟨1, hev⟩

private theorem le_limsup_rpow_of_lower {f : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : Tendsto f atTop (𝓝 0)) (hlow : ∀ k : ℕ, c ^ (2 ^ k) ≤ (f k).l1OpNorm) :
    c ≤ Filter.limsup (fun k : ℕ ↦ ((f k).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop := by
  refine Filter.le_limsup_of_frequently_le
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun k ↦ ?_))
    (bddAbove_rpow_of_tendsto_zero hf)
  have hk_pos : (0 : ℝ) < (2 ^ k : ℝ) := pow_pos (by norm_num) k
  have hr := Real.rpow_le_rpow (pow_nonneg hc (2 ^ k)) (hlow k) (one_div_nonneg.mpr hk_pos.le)
  rwa [← Real.rpow_natCast c (2 ^ k), ← Real.rpow_mul hc, Nat.cast_pow, Nat.cast_ofNat,
    mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hr

private theorem le_limsup_of_tendsto_nonzero {f : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hf : Tendsto f atTop (𝓝 M)) (hM : M ≠ 0) :
    (1 : ℝ) ≤ Filter.limsup (fun k : ℕ ↦ ((f k).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop := by
  have hex : ∃ i j : Fin 2, M i j ≠ 0 := by
    by_contra h; push Not at h; apply hM; ext i j; exact h i j
  rcases hex with ⟨i₀, j₀, hij⟩
  let c : ℝ := |M i₀ j₀| / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hlt_c : c < |M i₀ j₀| := half_lt_self (abs_pos.mpr hij)
  have hentry : ∀ i j : Fin 2, Tendsto (fun k ↦ |f k i j|) atTop (𝓝 |M i j|) := fun i j ↦
    ((continuous_abs.comp ((continuous_apply j : Continuous (fun v : Fin 2 → ℝ ↦ v j)).comp
      (continuous_apply i : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i)))).tendsto
      M).comp hf
  have hev : ∀ᶠ k : ℕ in atTop, c ≤ (f k).l1OpNorm := by
    filter_upwards [(hentry i₀ j₀).eventually (le_mem_nhds hlt_c)] with k hk
    exact hk.trans (abs_entry_le_l1OpNorm (f k) i₀ j₀)
  let B : ℝ := max (∑ j : Fin 2, ∑ i : Fin 2, (|M i j| + 1)) 1
  have hB_ev : ∀ᶠ k : ℕ in atTop, (f k).l1OpNorm ≤ B := by
    have hall : ∀ᶠ k : ℕ in atTop, ∀ j : Fin 2, ∀ i : Fin 2, |f k i j| ≤ |M i j| + 1 :=
      Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun i ↦
        (hentry i j).eventually (ge_mem_nhds (by linarith : |M i j| < |M i j| + 1))
    filter_upwards [hall] with k hk
    exact (l1OpNorm_le_sum_abs (f k)).trans
      ((Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hk j i).trans (le_max_left _ _))
  have h12 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 ^ k : ℝ)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).congr
      fun k ↦ by simp only [one_div, inv_pow]
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ ((f k).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) := by
    have hev' : ∀ᶠ k : ℕ in atTop, ((f k).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ)) ≤ B := by
      filter_upwards [hB_ev] with k hk
      have hpow1 : (1 : ℝ) / (2 ^ k : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ k)) (by positivity)
      calc ((f k).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))
          ≤ B ^ ((1 : ℝ) / (2 ^ k : ℝ)) :=
            Real.rpow_le_rpow (Matrix.l1OpNorm_nonneg _) hk (by positivity)
        _ ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hpow1
        _ = B := Real.rpow_one _
    exact ⟨B, hev'⟩
  have hlo : Tendsto (fun k : ℕ ↦ c ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hc.ne').tendsto.comp h12
  have hle_y : ∀ y < (1 : ℝ),
      y ≤ Filter.limsup (fun k : ℕ ↦ ((f k).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop := by
    intro y hy
    refine Filter.le_limsup_of_frequently_le ?_ hbdd
    exact (hev.and (hlo.eventually (le_mem_nhds hy))).frequently.mono fun k ⟨hk1, hk2⟩ ↦
      hk2.trans (Real.rpow_le_rpow hc.le hk1 (by positivity))
  by_contra hlt; push Not at hlt
  have hmid := hle_y ((1 + Filter.limsup (fun k : ℕ ↦
      ((f k).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop) / 2) (by linarith)
  linarith

private theorem cor22_dA_lower (k : ℕ) :
    (3 / 8 : ℝ) ^ (2 ^ k) ≤ (fsdaStateSeq cor22WitnessInit k).dA 0 0 := by
  have hd := cor22_XD_dare
  have hdG0_psd : cor22DG0.PosSemidef :=
    (posDef_finTwo_diagonal (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 399 / 401)).posSemidef
  have hdH0_psd : cor22DH0.PosSemidef := hdG0_psd
  have hs := fsdaStateSeq_eq_sdaSeq_of_posSemidef
    (cor22_dG0_eq.symm ▸ hdG0_psd) (cor22_dH0_eq.symm ▸ hdH0_psd) k
  have hbd := fsdaBandedSeq_eq_sdaSeq cor22DA0 hdG0_psd hdH0_psd k
  have hitem1 := linXu_item1 hdG0_psd hdH0_psd hd.1 hd.2.1 k
  have hdiag := cor22_bandedSeq_isDiag k
  have hpsd := sdaSeq_posSemidef cor22DA0 hdG0_psd hdH0_psd k
  have hSD_pow : (sdaClosedLoopS cor22DA0 cor22DG0 cor22XD) ^ (2 ^ k) =
      Matrix.diagonal ![cor22SDVal ^ (2 ^ k), (1 / 20 : ℝ) ^ (2 ^ k)] := by
    rw [hd.2.2.2.1, finTwo_diag_pow]
  have hdA_eq : (fsdaStateSeq cor22WitnessInit k).dA =
      (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).1 := by
    rw [hs.2.2.2.1, cor22_dA0_eq, cor22_dG0_eq, cor22_dH0_eq]; exact congrArg Prod.fst hbd
  have h00 : (fsdaStateSeq cor22WitnessInit k).dA 0 0 =
      (1 + (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).2.1 0 0 * cor22XDVal) *
        cor22SDVal ^ (2 ^ k) := by
    rw [hdA_eq, hitem1, hSD_pow, Matrix.mul_apply, Fin.sum_univ_two]
    simp [cor22XD, hdiag.2.1 0 1 (by decide)]
  rw [h00]
  have hle1 : (1 : ℝ) ≤ 1 + (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).2.1 0 0 * cor22XDVal :=
    le_add_of_nonneg_right (mul_nonneg hpsd.1.diag_nonneg (by linarith [cor22_xD_bounds.1]))
  exact (pow_le_pow_left₀ (by norm_num) cor22_sD_bounds.1.le (2 ^ k)).trans
    (le_mul_of_one_le_left (pow_nonneg (by linarith [cor22_sD_bounds.1]) _) hle1)

private theorem fsdaDims_one_zero : fsdaDims 1 0 = (1, 1, 0, 0) := rfl
private theorem fsdaDims_one_one : fsdaDims 1 1 = (2, 2, 2, 2) := rfl
private theorem fsdaDims_one_step (k : ℕ) :
    fsdaDims 1 (k + 2) =
      let d := fsdaDims 1 (k + 1)
      (d.1 + (d.2.2.1 + d.2.2.2) + d.1, d.2.1 + (d.2.2.2 + d.2.2.1) + d.2.1,
       d.2.2.1 + d.1 + (d.2.2.1 + d.2.2.2) + d.2.1,
       d.2.2.2 + d.2.1 + (d.2.2.2 + d.2.2.1) + d.1) := rfl

/-- **Counterexample to the naive banded/low-rank rate assertions**: on `cor22WitnessInit`,
`ρ(S) = ρ(T) = 1/20 < 1` and `X = Y = I > 0`, yet for `s := fsdaStateSeq cor22WitnessInit`:
1. `ρ(S) < limsup ||D_k^A||_1^{1/2^k}` (`1/20 < 3/8 ≤ limsup`);
2. `ρ(T) < limsup ||L_{1,k}^A K_k^A (L_{2,k}^A)ᵀ||_1^{1/2^k}`;
3. `D_k^H` and `D_k^G` converge to `cor22XD ≠ I = X = Y`;
4. for every fixed matrix `D_X` (and `D_Y`), `ρ(S)^2 < limsup ||D_k^H - D_X||_1^{1/2^k}` and
   `ρ(T)^2 < limsup ||D_k^G - D_Y||_1^{1/2^k}`;
5. uncompressed factor dimensions grow strictly at every step `k`. -/
theorem cor22_counterexample :
    let s := fsdaStateSeq cor22WitnessInit
    let S := sdaClosedLoopS cor22WitnessInit.toA cor22WitnessInit.toG 1
    let T := sdaClosedLoopT cor22WitnessInit.toA cor22WitnessInit.toH 1
    S.realSpectralRadius <
      Filter.limsup (fun k : ℕ ↦ ((s k).dA.l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ∧
    T.realSpectralRadius <
      Filter.limsup (fun k : ℕ ↦
        (((s k).l1A * (s k).kA * (s k).l2Aᵀ).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ∧
    (Tendsto (fun k ↦ (s k).dH) atTop (𝓝 cor22XD) ∧
      cor22XD ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (Tendsto (fun k ↦ (s k).dG) atTop (𝓝 cor22XD) ∧
      cor22XD ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ D_X : Matrix (Fin 2) (Fin 2) ℝ, S.realSpectralRadius ^ 2 <
      Filter.limsup (fun k : ℕ ↦
        (((s k).dH - D_X).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop) ∧
    (∀ D_Y : Matrix (Fin 2) (Fin 2) ℝ, T.realSpectralRadius ^ 2 <
      Filter.limsup (fun k : ℕ ↦
        (((s k).dG - D_Y).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop) ∧
    (∀ k : ℕ, (fsdaDims 1 k).2.2.2 < (fsdaDims 1 (k + 1)).2.2.2 ∧
      (fsdaDims 1 k).2.2.1 < (fsdaDims 1 (k + 1)).2.2.1) := by
  intro s S T
  rcases cor22Witness_hypotheses with ⟨_, _, hGpd, hHpd, h1pd, hdare, hdual,
    hS_eq, _, hS_rad, hT_rad, hS_lt, _⟩
  rcases cor22_XD_dare with ⟨hXDpd, hdareD, hdualD, hSD_eq, hSD_rad, hTD_rad⟩
  have hdG0_psd : cor22WitnessInit.dG0.PosSemidef := by
    rw [← BandedLRInit.toG_apply]; exact hGpd.posSemidef
  have hdH0_psd : cor22WitnessInit.dH0.PosSemidef := by
    rw [← BandedLRInit.toH_apply]; exact hHpd.posSemidef
  have hdG0_psd' : cor22DG0.PosSemidef := cor22_dG0_eq ▸ hdG0_psd
  have hdH0_psd' : cor22DH0.PosSemidef := cor22_dH0_eq ▸ hdH0_psd
  have hs_seq := fsdaStateSeq_eq_sdaSeq_of_posSemidef hdG0_psd hdH0_psd
  have hconv := fsdaBandedSeq_convergence cor22WitnessInit hdG0_psd hdH0_psd
    hXDpd hXDpd hdareD hdualD hSD_rad hTD_rad
  have hdA_lim : Tendsto (fun k ↦ (s k).dA) atTop (𝓝 0) :=
    hconv.1.congr fun k ↦ (hs_seq k).2.2.2.1.symm
  have h1_bound : S.realSpectralRadius <
      Filter.limsup (fun k : ℕ ↦ ((s k).dA.l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop := by
    have h38 := le_limsup_rpow_of_lower (by norm_num : (0 : ℝ) ≤ 3 / 8) hdA_lim fun k ↦
      ((cor22_dA_lower k).trans (le_abs_self _)).trans (abs_entry_le_l1OpNorm (s k).dA 0 0)
    rw [hS_rad]; linarith
  have hS_pow_col0 : ∀ m : ℕ, ∀ i : Fin 2, (S ^ (m + 1)) i 0 = 0 := fun m i ↦ by
    have hS0 : S 0 0 = 0 := by rw [show S = _ from hS_eq]; simp
    have hS1 : S 1 0 = 0 := by rw [show S = _ from hS_eq]; simp
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, hS0, hS1]; simp
  have hlr_eq : ∀ k : ℕ, ((s k).l1A * (s k).kA * (s k).l2Aᵀ) 0 0 = -(s k).dA 0 0 := fun k ↦ by
    have hAk : (s k).toA 0 0 = 0 := by
      rw [(hs_seq k).1, linXu_item1 hGpd.posSemidef hHpd.posSemidef h1pd hdare k]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
      rw [hm, Matrix.mul_apply, Fin.sum_univ_two, hS_pow_col0 m 0, hS_pow_col0 m 1]; simp
    rw [BandedLRState.toA_apply, Matrix.add_apply] at hAk; linarith
  have hlr_lim : Tendsto (fun k ↦ (s k).l1A * (s k).kA * (s k).l2Aᵀ) atTop (𝓝 0) :=
    (fsda_lowRankA_decay s hGpd.posSemidef hHpd.posSemidef h1pd h1pd hdare hdual hS_lt
      (fun k ↦ (hs_seq k).1)).2 hdA_lim
  have h2_bound : T.realSpectralRadius < Filter.limsup (fun k : ℕ ↦
      (((s k).l1A * (s k).kA * (s k).l2Aᵀ).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop := by
    have h38 := le_limsup_rpow_of_lower (by norm_num : (0 : ℝ) ≤ 3 / 8) hlr_lim fun k ↦ by
      have h00 := (cor22_dA_lower k).trans (le_abs_self _)
      rw [← abs_neg, ← hlr_eq k] at h00
      exact h00.trans (abs_entry_le_l1OpNorm _ 0 0)
    rw [hT_rad]; linarith
  have hdH_lim : Tendsto (fun k ↦ (s k).dH) atTop (𝓝 cor22XD) :=
    hconv.2.1.congr fun k ↦ (hs_seq k).2.2.2.2.2.1.symm
  have hdG_lim : Tendsto (fun k ↦ (s k).dG) atTop (𝓝 cor22XD) :=
    hconv.2.2.1.congr fun k ↦ (hs_seq k).2.2.2.2.1.symm
  have hXD_ne : cor22XD ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp only [cor22XD, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      Matrix.cons_val_zero] at h00
    linarith [cor22_xD_bounds.1]
  have hdH_rate : ∀ D_X : Matrix (Fin 2) (Fin 2) ℝ, S.realSpectralRadius ^ 2 <
      Filter.limsup (fun k : ℕ ↦
        (((s k).dH - D_X).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop := by
    intro D_X
    by_cases hdx : D_X = cor22XD
    · subst hdx
      have hsub0 : Tendsto (fun k ↦ (s k).dH - cor22XD) atTop (𝓝 0) := by
        simpa only [sub_self] using hdH_lim.sub (tendsto_const_nhds (x := cor22XD))
      have h964 := le_limsup_rpow_of_lower (by norm_num : (0 : ℝ) ≤ 9 / 64) hsub0 fun k ↦ by
        have hdH_eq : (s k).dH = (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).2.2 := by
          rw [(hs_seq k).2.2.2.2.2.1, cor22_dA0_eq, cor22_dG0_eq, cor22_dH0_eq,
            fsdaBandedSeq_eq_sdaSeq cor22DA0 hdG0_psd' hdH0_psd' k]
        have hitem2 := linXu_item2 hdG0_psd' hdH0_psd' hXDpd hXDpd hdareD hdualD k
        have hpsd := sdaSeq_posSemidef cor22DA0 hdG0_psd' hdH0_psd' k
        have hG_mid :
            (cor22XD * (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).2.1 * cor22XD).PosSemidef := by
          have hsym : cor22XDᴴ = cor22XD := hXDpd.isHermitian.eq
          simpa only [hsym, Matrix.mul_assoc] using hpsd.1.conjTranspose_mul_mul_same cor22XD
        have hSD_pow : (sdaClosedLoopS cor22DA0 cor22DG0 cor22XD) ^ (2 ^ k) =
            Matrix.diagonal ![cor22SDVal ^ (2 ^ k), (1 / 20 : ℝ) ^ (2 ^ k)] := by
          rw [hSD_eq, finTwo_diag_pow]
        have hSDT : (sdaClosedLoopS cor22DA0 cor22DG0 cor22XD)ᵀ =
            sdaClosedLoopS cor22DA0 cor22DG0 cor22XD := by
          rw [hSD_eq, Matrix.diagonal_transpose]
        have h00_err : (cor22XD - (s k).dH) 0 0 =
            cor22SDVal ^ (2 * 2 ^ k) * (cor22XD + cor22XD *
              (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).2.1 * cor22XD) 0 0 := by
          rw [hdH_eq, hitem2.2.2.2.1, hSDT, hSD_pow, Matrix.mul_apply, Fin.sum_univ_two]
          simp only [Matrix.diagonal_apply_eq, ne_eq, Fin.isValue, Matrix.mul_apply,
            Fin.sum_univ_two, zero_ne_one, not_false_eq_true, Matrix.diagonal_apply_ne,
            mul_zero, add_zero, one_ne_zero, zero_mul, Matrix.cons_val_zero]
          rw [show 2 * 2 ^ k = 2 ^ k + 2 ^ k by ring, pow_add]; ring
        have hpow_964 : (9 / 64 : ℝ) ^ (2 ^ k) ≤ cor22SDVal ^ (2 * 2 ^ k) := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith [cor22_sD_bounds.1]) _
        have hmid4 : 4 ≤ (cor22XD + cor22XD *
            (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).2.1 * cor22XD) 0 0 := by
          rw [Matrix.add_apply]
          have : cor22XD 0 0 = cor22XDVal := by simp [cor22XD]
          linarith [cor22_xD_bounds.1, hG_mid.diag_nonneg (i := 0)]
        have h00_ge : (9 / 64 : ℝ) ^ (2 ^ k) ≤ |(cor22XD - (s k).dH) 0 0| := by
          have h4 : 4 * (9 / 64 : ℝ) ^ (2 ^ k) ≤ (cor22XD - (s k).dH) 0 0 := by
            rw [h00_err]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 64) (2 ^ k)]
          have h1 : (9 / 64 : ℝ) ^ (2 ^ k) ≤ 4 * (9 / 64 : ℝ) ^ (2 ^ k) := by
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 64) (2 ^ k)]
          exact (h1.trans h4).trans (le_abs_self _)
        rw [Matrix.sub_apply, abs_sub_comm, ← Matrix.sub_apply] at h00_ge
        exact h00_ge.trans (abs_entry_le_l1OpNorm ((s k).dH - cor22XD) 0 0)
      rw [hS_rad]; linarith
    · have h1 := le_limsup_of_tendsto_nonzero (hdH_lim.sub tendsto_const_nhds)
        (sub_ne_zero.mpr (Ne.symm hdx))
      rw [hS_rad]; linarith
  have hdG_eq_dH : ∀ k : ℕ, (s k).dG = (s k).dH := fun k ↦ by
    have hsw := sdaSeq_transpose_swap cor22DA0 hdG0_psd' hdH0_psd' k
    have hAT : cor22DA0ᵀ = cor22DA0 := by rw [cor22DA0, Matrix.diagonal_transpose]
    have h1 : (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).2.1 =
        (sdaSeq cor22DA0 cor22DG0 cor22DH0 k).2.2 := by
      have hh : cor22DH0 = cor22DG0 := rfl
      have hs := congrArg (fun x ↦ x.2.1) hsw
      simpa only [hAT, hh] using hs
    have hbd := fsdaBandedSeq_eq_sdaSeq cor22DA0 hdG0_psd' hdH0_psd' k
    rw [(hs_seq k).2.2.2.2.1, (hs_seq k).2.2.2.2.2.1, cor22_dA0_eq, cor22_dG0_eq,
      cor22_dH0_eq, hbd, h1]
  have hdG_rate : ∀ D_Y : Matrix (Fin 2) (Fin 2) ℝ, T.realSpectralRadius ^ 2 <
      Filter.limsup (fun k : ℕ ↦
        (((s k).dG - D_Y).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop := by
    intro D_Y; simp_rw [hdG_eq_dH]; rw [hT_rad, ← hS_rad]; exact hdH_rate D_Y
  have hdims : ∀ k : ℕ, (fsdaDims 1 k).2.2.2 < (fsdaDims 1 (k + 1)).2.2.2 ∧
      (fsdaDims 1 k).2.2.1 < (fsdaDims 1 (k + 1)).2.2.1 := by
    have hpos : ∀ m : ℕ, 0 < (fsdaDims 1 m).1 ∧ 0 < (fsdaDims 1 m).2.1 := by
      intro m; induction m with
      | zero => rw [fsdaDims_one_zero]; dsimp only; omega
      | succ m ih => cases m with
        | zero => rw [fsdaDims_one_one]; dsimp only; omega
        | succ m =>
          have ih' : 0 < (fsdaDims 1 (m + 1)).1 ∧ 0 < (fsdaDims 1 (m + 1)).2.1 := ih
          rw [fsdaDims_one_step]; dsimp only; omega
    intro k; cases k with
    | zero => rw [fsdaDims_one_zero, fsdaDims_one_one]; dsimp only; omega
    | succ k => have hp := hpos (k + 1); rw [fsdaDims_one_step]; dsimp only; omega
  exact ⟨h1_bound, h2_bound, ⟨hdH_lim, hXD_ne⟩, ⟨hdG_lim, hXD_ne⟩, hdH_rate, hdG_rate, hdims⟩

private theorem l1OpNorm_sub_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B).l1OpNorm = (B - A).l1OpNorm := by
  rw [← neg_sub B A]; simp only [Matrix.l1OpNorm_eq_sup_sum, Matrix.neg_apply, nnNorm_neg]

private theorem le_max_of_forall_gt {L a b : ℝ} (h : ∀ r > b, L ≤ max a r) : L ≤ max a b := by
  by_contra hlt; push Not at hlt
  have hle := h ((max a b + L) / 2) (by linarith [le_max_right a b])
  rw [max_eq_right (by linarith [le_max_left a b])] at hle
  linarith

/-- **Repaired banded/low-rank convergence**: when both `(A₀, G₀, H₀)` and `(D₀^A, D₀^G, D₀^H)`
admit positive definite stabilizing DARE/dual-DARE solutions `(X, Y)` (`ρ(S), ρ(T) < 1`) and
`(X_D, Y_D)` (`ρ(S_D), ρ(T_D) < 1`), the banded FSDA iterates `D_k^H, D_k^G` increase
monotonically in Loewner order below `X_D, Y_D` and converge with `D_k^A → 0` at `limsup` root
bounds `ρ(S_D)`, `ρ(S_D)^2`, and `ρ(T_D)^2`, while the low-rank products converge to `0`,
`X - X_D`, and `Y - Y_D` at `limsup` root bounds `max ρ(S) ρ(S_D)`, `max (ρ(S)^2) (ρ(S_D)^2)`,
and `max (ρ(T)^2) (ρ(T_D)^2)`. -/
theorem cor22_repaired {N ma : ℕ} (init : BandedLRInit N ma)
    {X Y X_D Y_D : Matrix (Fin N) (Fin N) ℝ}
    (hdG : init.dG0.PosSemidef) (hdH : init.dH0.PosSemidef)
    (hX : X.PosDef) (hY : Y.PosDef) (hXD : X_D.PosDef) (hYD : Y_D.PosDef)
    (hdare : IsDareSolution init.toA init.toG init.toH X)
    (hdual : IsDualDareSolution init.toA init.toG init.toH Y)
    (hdareD : IsDareSolution init.dA0 init.dG0 init.dH0 X_D)
    (hdualD : IsDualDareSolution init.dA0 init.dG0 init.dH0 Y_D)
    (hS : (sdaClosedLoopS init.toA init.toG X).realSpectralRadius < 1)
    (hT : (sdaClosedLoopT init.toA init.toH Y).realSpectralRadius < 1)
    (hSD : (sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius < 1)
    (hTD : (sdaClosedLoopT init.dA0 init.dH0 Y_D).realSpectralRadius < 1) :
    let s := fsdaStateSeq init
    Tendsto (fun k ↦ (s k).dA) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ (s k).dH) atTop (𝓝 X_D) ∧
    Tendsto (fun k ↦ (s k).dG) atTop (𝓝 Y_D) ∧
    Tendsto (fun k ↦ (s k).l1A * (s k).kA * (s k).l2Aᵀ) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ (s k).lH * (s k).kH * (s k).lHᵀ) atTop (𝓝 (X - X_D)) ∧
    Tendsto (fun k ↦ (s k).lG * (s k).kG * (s k).lGᵀ) atTop (𝓝 (Y - Y_D)) ∧
    Filter.limsup (fun k : ℕ ↦ ((s k).dA.l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      (sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius ∧
    Filter.limsup (fun k : ℕ ↦
        (((s k).l1A * (s k).kA * (s k).l2Aᵀ).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      max (sdaClosedLoopS init.toA init.toG X).realSpectralRadius
        (sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius ∧
    (∀ k : ℕ, ((s (k + 1)).dH - (s k).dH).PosSemidef ∧ (X_D - (s k).dH).PosSemidef ∧
      ((s (k + 1)).dG - (s k).dG).PosSemidef ∧ (Y_D - (s k).dG).PosSemidef) ∧
    Filter.limsup (fun k : ℕ ↦ (((s k).dH - X_D).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      (sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius ^ 2 ∧
    Filter.limsup (fun k : ℕ ↦ (((s k).dG - Y_D).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      (sdaClosedLoopT init.dA0 init.dH0 Y_D).realSpectralRadius ^ 2 ∧
    Filter.limsup (fun k : ℕ ↦
        (((s k).lH * (s k).kH * (s k).lHᵀ - (X - X_D)).l1OpNorm) ^
          ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      max ((sdaClosedLoopS init.toA init.toG X).realSpectralRadius ^ 2)
        ((sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius ^ 2) ∧
    Filter.limsup (fun k : ℕ ↦
        (((s k).lG * (s k).kG * (s k).lGᵀ - (Y - Y_D)).l1OpNorm) ^
          ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      max ((sdaClosedLoopT init.toA init.toH Y).realSpectralRadius ^ 2)
        ((sdaClosedLoopT init.dA0 init.dH0 Y_D).realSpectralRadius ^ 2) := by
  have hs := fsdaStateSeq_eq_sdaSeq_of_posSemidef hdG hdH
  have hd_eq := fsdaBandedSeq_eq_sdaSeq init.dA0 hdG hdH
  have hdH_eq : ∀ k : ℕ, (fsdaStateSeq init k).dH = (sdaSeq init.dA0 init.dG0 init.dH0 k).2.2 :=
    fun k ↦ by rw [(hs k).2.2.2.2.2.1, hd_eq k]
  have hdG_eq : ∀ k : ℕ, (fsdaStateSeq init k).dG = (sdaSeq init.dA0 init.dG0 init.dH0 k).2.1 :=
    fun k ↦ by rw [(hs k).2.2.2.2.1, hd_eq k]
  have hG : init.toG.PosSemidef := by rw [BandedLRInit.toG_apply]; exact hdG
  have hH : init.toH.PosSemidef := by rw [BandedLRInit.toH_apply]; exact hdH
  have hbd := fsdaBandedSeq_convergence init hdG hdH hXD hYD hdareD hdualD hSD hTD
  have hdA_lim : Tendsto (fun k ↦ (fsdaStateSeq init k).dA) atTop (𝓝 0) :=
    hbd.1.congr fun k ↦ (hs k).2.2.2.1.symm
  have hdH_lim : Tendsto (fun k ↦ (fsdaStateSeq init k).dH) atTop (𝓝 X_D) :=
    hbd.2.1.congr fun k ↦ (hs k).2.2.2.2.2.1.symm
  have hdG_lim : Tendsto (fun k ↦ (fsdaStateSeq init k).dG) atTop (𝓝 Y_D) :=
    hbd.2.2.1.congr fun k ↦ (hs k).2.2.2.2.1.symm
  have hlrA := fsda_lowRankA_decay (fsdaStateSeq init) hG hH hX hY hdare hdual hS
    (fun k ↦ (hs k).1)
  have hlrH := fsda_lowRankH_tendsto_and_decay (dX := X_D) (fsdaStateSeq init)
    hG hH hX hY hdare hdual hS (fun k ↦ (hs k).2.2.1)
  have hlrG := fsda_lowRankG_tendsto_and_decay (dY := Y_D) (fsdaStateSeq init)
    hG hH hX hY hdare hdual hT (fun k ↦ (hs k).2.1)
  have hA_d := sdaSeq_A_decay_of_realSpectralRadius_lt_one hdG hdH hXD hYD hdareD hdualD hSD
  have hH_d := sdaSeq_H_decay_of_realSpectralRadius_lt_one hdG hdH hXD hYD hdareD hdualD hSD
  have hG_d := sdaSeq_G_decay_of_realSpectralRadius_lt_one hdG hdH hXD hYD hdareD hdualD hTD
  have hdA_rpow : Filter.limsup (fun k : ℕ ↦
      ((fsdaStateSeq init k).dA.l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      (sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius := by
    have heq : (fun k : ℕ ↦ ((fsdaStateSeq init k).dA.l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) =
        (fun k : ℕ ↦ ((fsdaBandedSeq init.dA0 init.dG0 init.dH0 k).1.l1OpNorm) ^
          ((1 : ℝ) / (2 ^ k : ℝ))) := funext fun k ↦ by rw [(hs k).2.2.2.1]
    rw [heq]; exact hbd.2.2.2.1
  have hrpowA : Filter.limsup (fun k : ℕ ↦
      (((fsdaStateSeq init k).l1A * (fsdaStateSeq init k).kA *
        (fsdaStateSeq init k).l2Aᵀ).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      max (sdaClosedLoopS init.toA init.toG X).realSpectralRadius
        (sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius :=
    le_max_of_forall_gt fun r hr ↦ by
      have hr_nn : 0 ≤ r :=
        (sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius_nonneg.trans hr.le
      obtain ⟨C_D, hCD0, hCD⟩ := hA_d.1 r hr
      have hCD' : ∀ k : ℕ, (fsdaStateSeq init k).dA.l1OpNorm ≤ C_D * r ^ (2 ^ k) := fun k ↦ by
        rw [(hs k).2.2.2.1, hd_eq k]; exact hCD k
      exact (hlrA.1 hr_nn ⟨C_D, hCD0, hCD'⟩).2
  have hmono_bd : ∀ k : ℕ,
      ((fsdaStateSeq init (k + 1)).dH - (fsdaStateSeq init k).dH).PosSemidef ∧
        (X_D - (fsdaStateSeq init k).dH).PosSemidef ∧
        ((fsdaStateSeq init (k + 1)).dG - (fsdaStateSeq init k).dG).PosSemidef ∧
        (Y_D - (fsdaStateSeq init k).dG).PosSemidef := fun k ↦ by
    have hlx := linXu_theorem21 hdG hdH hXD hYD hdareD hdualD k
    rw [hdH_eq (k + 1), hdH_eq k, hdG_eq (k + 1), hdG_eq k]
    exact ⟨hlx.2.1.2.1, hlx.2.1.2.2.1, hlx.2.2.2.1, hlx.2.2.2.2.1⟩
  have hdH_rpow : Filter.limsup (fun k : ℕ ↦
      (((fsdaStateSeq init k).dH - X_D).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      (sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius ^ 2 := by
    have heq : (fun k : ℕ ↦
        (((fsdaStateSeq init k).dH - X_D).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) =
      fun k : ℕ ↦ ((X_D - (fsdaBandedSeq init.dA0 init.dG0 init.dH0 k).2.2).l1OpNorm) ^
        ((1 : ℝ) / (2 ^ k : ℝ)) := funext fun k ↦ by rw [(hs k).2.2.2.2.2.1, l1OpNorm_sub_comm]
    rw [heq]; exact hbd.2.2.2.2.1
  have hdG_rpow : Filter.limsup (fun k : ℕ ↦
      (((fsdaStateSeq init k).dG - Y_D).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      (sdaClosedLoopT init.dA0 init.dH0 Y_D).realSpectralRadius ^ 2 := by
    have heq : (fun k : ℕ ↦
        (((fsdaStateSeq init k).dG - Y_D).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) =
      fun k : ℕ ↦ ((Y_D - (fsdaBandedSeq init.dA0 init.dG0 init.dH0 k).2.1).l1OpNorm) ^
        ((1 : ℝ) / (2 ^ k : ℝ)) := funext fun k ↦ by rw [(hs k).2.2.2.2.1, l1OpNorm_sub_comm]
    rw [heq]; exact hbd.2.2.2.2.2
  have hrpowH : Filter.limsup (fun k : ℕ ↦
      (((fsdaStateSeq init k).lH * (fsdaStateSeq init k).kH * (fsdaStateSeq init k).lHᵀ -
        (X - X_D)).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      max ((sdaClosedLoopS init.toA init.toG X).realSpectralRadius ^ 2)
        ((sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius ^ 2) :=
    le_max_of_forall_gt fun r hr ↦ by
      have hr_pos : 0 < r := (sq_nonneg _).trans_lt hr
      obtain ⟨C_D, hCD0, hCD⟩ := hH_d.1 (Real.sqrt r) (Real.lt_sqrt_of_sq_lt hr)
      have hCD' : ∀ k : ℕ, ((fsdaStateSeq init k).dH - X_D).l1OpNorm ≤ C_D * r ^ (2 ^ k) :=
        fun k ↦ by
          have hpow : Real.sqrt r ^ (2 * 2 ^ k) = r ^ (2 ^ k) := by
            rw [pow_mul, Real.sq_sqrt hr_pos.le]
          rw [hdH_eq k, l1OpNorm_sub_comm, ← hpow]; exact hCD k
      exact (hlrH.2 hr_pos.le ⟨C_D, hCD0, hCD'⟩).2
  have hrpowG : Filter.limsup (fun k : ℕ ↦
      (((fsdaStateSeq init k).lG * (fsdaStateSeq init k).kG * (fsdaStateSeq init k).lGᵀ -
        (Y - Y_D)).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      max ((sdaClosedLoopT init.toA init.toH Y).realSpectralRadius ^ 2)
        ((sdaClosedLoopT init.dA0 init.dH0 Y_D).realSpectralRadius ^ 2) :=
    le_max_of_forall_gt fun r hr ↦ by
      have hr_pos : 0 < r := (sq_nonneg _).trans_lt hr
      obtain ⟨C_D, hCD0, hCD⟩ := hG_d.1 (Real.sqrt r) (Real.lt_sqrt_of_sq_lt hr)
      have hCD' : ∀ k : ℕ, ((fsdaStateSeq init k).dG - Y_D).l1OpNorm ≤ C_D * r ^ (2 ^ k) :=
        fun k ↦ by
          have hpow : Real.sqrt r ^ (2 * 2 ^ k) = r ^ (2 ^ k) := by
            rw [pow_mul, Real.sq_sqrt hr_pos.le]
          rw [hdG_eq k, l1OpNorm_sub_comm, ← hpow]; exact hCD k
      exact (hlrG.2 hr_pos.le ⟨C_D, hCD0, hCD'⟩).2
  exact ⟨hdA_lim, hdH_lim, hdG_lim, hlrA.2 hdA_lim, hlrH.1 hdH_lim, hlrG.1 hdG_lim,
    hdA_rpow, hrpowA, hmono_bd, hdH_rpow, hdG_rpow, hrpowH, hrpowG⟩

end Corollary22Errata

/-! ### 2. Remark (Lines 566--568): Non-Zero Individual `A`-Factors Despite Product Convergence -/

section Remark22NonConvergence

private theorem finFromCols_inl {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) (i : Fin r) (j : Fin c₁) :
    finFromCols A B i (finSumFinEquiv (Sum.inl j)) = A i j := by
  rw [finFromCols_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

private theorem finFromRows_inl {r₁ r₂ c : ℕ} (A : Matrix (Fin r₁) (Fin c) ℝ)
    (B : Matrix (Fin r₂) (Fin c) ℝ) (i : Fin r₁) (j : Fin c) :
    finFromRows A B (finSumFinEquiv (Sum.inl i)) j = A i j := by
  rw [finFromRows_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

private theorem finFromBlocks_inl_inr {r₁ r₂ c₁ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) ℝ) (B : Matrix (Fin r₁) (Fin c₂) ℝ)
    (C : Matrix (Fin r₂) (Fin c₁) ℝ) (D : Matrix (Fin r₂) (Fin c₂) ℝ)
    (i : Fin r₁) (j : Fin c₂) :
    finFromBlocks A B C D (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = B i j := by
  rw [finFromBlocks_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rfl

/-- Every FSDA iterate `fsdaStateSeq init k` embeds all initial columns of `init.l10` inside
`l1A`, all initial columns of `init.l20` inside `l2A`, and the `ma × ma` identity matrix inside
`kA`. -/
theorem fsdaStateSeq_preserves_initial_cols {N ma : ℕ} (init : BandedLRInit N ma) :
    ∀ k : ℕ,
      (∀ c : Fin ma, ∃ c', ∀ r : Fin N, (fsdaStateSeq init k).l1A r c' = init.l10 r c) ∧
      (∀ c : Fin ma, ∃ c', ∀ r : Fin N, (fsdaStateSeq init k).l2A r c' = init.l20 r c) ∧
      (∀ i j : Fin ma, ∃ i' j',
        (fsdaStateSeq init k).kA i' j' = (1 : Matrix (Fin ma) (Fin ma) ℝ) i j) := by
  intro k
  induction k with
  | zero => exact ⟨fun c ↦ ⟨c, fun _ ↦ rfl⟩, fun c ↦ ⟨c, fun _ ↦ rfl⟩, fun i j ↦ ⟨i, j, rfl⟩⟩
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨fun c ↦ ⟨finSumFinEquiv (Sum.inl c), fun r ↦ ?_⟩,
        fun c ↦ ⟨finSumFinEquiv (Sum.inl c), fun r ↦ ?_⟩,
        fun i j ↦ ⟨finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inr j), ?_⟩⟩
      · exact finFromCols_inl _ _ r c
      · exact finFromCols_inl _ _ r c
      · exact finFromBlocks_inl_inr _ _ _ _ i j
    | succ k =>
      rcases ih with ⟨ih1, ih2, ih3⟩
      refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun i j ↦ ?_⟩
      · obtain ⟨c₁, hc₁⟩ := ih1 c
        refine ⟨finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl c₁))), fun r ↦ ?_⟩
        exact (finFromCols_inl _ _ r _).trans ((finFromCols_inl _ _ r _).trans (hc₁ r))
      · obtain ⟨c₂, hc₂⟩ := ih2 c
        refine ⟨finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl c₂))), fun r ↦ ?_⟩
        exact (finFromCols_inl _ _ r _).trans ((finFromCols_inl _ _ r _).trans (hc₂ r))
      · obtain ⟨i₁, j₁, hij⟩ := ih3 i j
        refine ⟨finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i₁))),
          finSumFinEquiv (Sum.inr j₁), ?_⟩
        exact (finFromBlocks_inl_inr _ _ _ _ _ _).trans ((finFromRows_inl _ _ _ _).trans hij)

/-- **Non-convergence of individual low-rank factors**: on `cor22WitnessInit`, the low-rank product
`L_{1,k}^A K_k^A (L_{2,k}^A)ᵀ` converges quadratically to `0`, yet for every step `k` the
individual matrices `L_{1,k}^A`, `L_{2,k}^A`, and `K_k^A` stay bounded away from `0` in `l1OpNorm`
(`≥ 2`, `≥ 1`, `≥ 1`) and never converge to `0`. -/
theorem remark22_factors_not_convergent :
    let s := fsdaStateSeq cor22WitnessInit
    Tendsto (fun k ↦ (s k).l1A * (s k).kA * (s k).l2Aᵀ) atTop (𝓝 0) ∧
      (∀ k : ℕ, 2 ≤ (s k).l1A.l1OpNorm ∧ 1 ≤ (s k).l2A.l1OpNorm ∧ 1 ≤ (s k).kA.l1OpNorm) ∧
      (∀ k : ℕ, (s k).l1A ≠ 0 ∧ (s k).l2A ≠ 0 ∧ (s k).kA ≠ 0) ∧
      ¬ Tendsto (fun k ↦ (s k).l1A.l1OpNorm) atTop (𝓝 0) ∧
      ¬ Tendsto (fun k ↦ (s k).l2A.l1OpNorm) atTop (𝓝 0) ∧
      ¬ Tendsto (fun k ↦ (s k).kA.l1OpNorm) atTop (𝓝 0) := by
  intro s
  rcases cor22Witness_hypotheses with ⟨_, _, hGpd, hHpd, h1pd, hdare, hdual,
    _, _, _, _, hS_lt, hT_lt⟩
  rcases cor22_XD_dare with ⟨hXDpd, hdareD, hdualD, _, hSD_lt, hTD_lt⟩
  have hdG0_psd : cor22WitnessInit.dG0.PosSemidef := by
    rw [← BandedLRInit.toG_apply]; exact hGpd.posSemidef
  have hdH0_psd : cor22WitnessInit.dH0.PosSemidef := by
    rw [← BandedLRInit.toH_apply]; exact hHpd.posSemidef
  have hrep := cor22_repaired cor22WitnessInit hdG0_psd hdH0_psd h1pd h1pd hXDpd hXDpd
    hdare hdual hdareD hdualD hS_lt hT_lt hSD_lt hTD_lt
  have hnorms : ∀ k : ℕ,
      2 ≤ (s k).l1A.l1OpNorm ∧ 1 ≤ (s k).l2A.l1OpNorm ∧ 1 ≤ (s k).kA.l1OpNorm := fun k ↦ by
    obtain ⟨h1, h2, h3⟩ := fsdaStateSeq_preserves_initial_cols cor22WitnessInit k
    obtain ⟨c1, hc1⟩ := h1 0
    obtain ⟨c2, hc2⟩ := h2 0
    obtain ⟨i3, j3, hk3⟩ := h3 0 0
    have hl1 : (s k).l1A 0 c1 = 2 := by rw [hc1 0]; simp [cor22WitnessInit, cor22L10]
    have hl2 : (s k).l2A 0 c2 = -1 := by rw [hc2 0]; simp [cor22WitnessInit, cor22L20]
    have hkA : (s k).kA i3 j3 = 1 := by rw [hk3]; simp
    refine ⟨?_, ?_, ?_⟩
    · calc (2 : ℝ) = |(s k).l1A 0 c1| := by rw [hl1]; norm_num
        _ ≤ (s k).l1A.l1OpNorm := abs_entry_le_l1OpNorm (s k).l1A 0 c1
    · calc (1 : ℝ) = |(s k).l2A 0 c2| := by rw [hl2]; norm_num
        _ ≤ (s k).l2A.l1OpNorm := abs_entry_le_l1OpNorm (s k).l2A 0 c2
    · calc (1 : ℝ) = |(s k).kA i3 j3| := by rw [hkA]; norm_num
        _ ≤ (s k).kA.l1OpNorm := abs_entry_le_l1OpNorm (s k).kA i3 j3
  have hne : ∀ k : ℕ, (s k).l1A ≠ 0 ∧ (s k).l2A ≠ 0 ∧ (s k).kA ≠ 0 := fun k ↦ by
    obtain ⟨h1, h2, h3⟩ := fsdaStateSeq_preserves_initial_cols cor22WitnessInit k
    obtain ⟨c1, hc1⟩ := h1 0
    obtain ⟨c2, hc2⟩ := h2 0
    obtain ⟨i3, j3, hk3⟩ := h3 0 0
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have := congrFun (congrFun hz 0) c1
      rw [hc1 0] at this; simp [cor22WitnessInit, cor22L10] at this
    · have := congrFun (congrFun hz 0) c2
      rw [hc2 0] at this; simp [cor22WitnessInit, cor22L20] at this
    · have := congrFun (congrFun hz i3) j3
      rw [hk3] at this; simp at this
  have hn1 : ¬ Tendsto (fun k ↦ (s k).l1A.l1OpNorm) atTop (𝓝 0) := fun ht ↦ by
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
    linarith [(hnorms k).1]
  have hn2 : ¬ Tendsto (fun k ↦ (s k).l2A.l1OpNorm) atTop (𝓝 0) := fun ht ↦ by
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
    linarith [(hnorms k).2.1]
  have hn3 : ¬ Tendsto (fun k ↦ (s k).kA.l1OpNorm) atTop (𝓝 0) := fun ht ↦ by
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
    linarith [(hnorms k).2.2]
  exact ⟨hrep.2.2.2.1, hnorms, hne, hn1, hn2, hn3⟩

end Remark22NonConvergence

end Papers.arxiv_2107_11708

end
