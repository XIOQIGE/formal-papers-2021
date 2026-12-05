module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Muller, Elina Robeva, Konstantin
   Usevich, "Robust Eigenvectors of Symmetric Tensors", arXiv:2111.06880 (v3),
   https://arxiv.org/abs/2111.06880, DOI: https://doi.org/10.1137/21M1462052. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06880.EquiangularTensors
public import Papers.arxiv_2111_06880.SimplexFrame

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Robustness of Regular Simplex Tensor Eigenvectors and Table 1 Sharpness

Formalizes Section 4.3 Theorem 4.6 and the sharp low-order non-robustness boundary of Table 1 from
Tommi Muller, Elina Robeva, and Konstantin Usevich, *Robust Eigenvectors of Symmetric Tensors*,
`arXiv:2111.06880v3`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.06880».IsUnitRegularSimplexFrame.isUnitETF`,
  `Papers.«arxiv-2111.06880».regularSimplexTensor_eq_etfAllOnesTensor`,
  `Papers.«arxiv-2111.06880».IsUnitRegularSimplexFrame.mulVec_ones_eq_zero`: bridges from unit
  regular $n$-simplex frames to unit equiangular tight frames, `etfAllOnesTensor`, and the all-ones
  kernel identity.
* `Papers.«arxiv-2111.06880».simplexGamma`, `Papers.«arxiv-2111.06880».simplexGammaReal`,
  `Papers.«arxiv-2111.06880».simplexGamma_lt_succ_right`,
  `Papers.«arxiv-2111.06880».simplexGamma_lt_succ_left`,
  `Papers.«arxiv-2111.06880».simplexGamma_pos`,
  `Papers.«arxiv-2111.06880».hasDerivAt_simplexGammaReal_left`,
  `Papers.«arxiv-2111.06880».hasDerivAt_simplexGammaReal_right`: integer and real versions of
  $\gamma(n, d) = n^{d - 1} + n - d - d n$, base evaluations, discrete strict monotonicity,
  positivity for $n \ge 2$, $d \ge 3$, $n + d \ge 7$, and partial derivatives.
* `Papers.«arxiv-2111.06880».isRobustEigenvector_regularSimplexTensor`,
  `Papers.«arxiv-2111.06880».isRobustEigenvector_canonicalRegularSimplexMatrix`,
  `Papers.«arxiv-2111.06880».isRobustEigenvector_mercedesBenzMatrix_of_five_le`: robustness of
  every frame vector of a regular $n$-simplex tensor when $n \ge 2$, $d \ge 3$, and $n + d \ge 7$.
* `Papers.«arxiv-2111.06880».not_isRobustEigenvector_regularSimplexTensor_two_two`,
  `Papers.«arxiv-2111.06880».not_isRobustEigenvector_regularSimplexTensor_two_three`,
  `Papers.«arxiv-2111.06880».not_isRobustEigenvector_regularSimplexTensor_two_four`,
  `Papers.«arxiv-2111.06880».isRobustEigenvector_mercedesBenzMatrix_iff`: non-robustness at
  $d \in \{2, 3, 4\}$ and the sharp characterization $d \ge 5$ on regular $2$-simplex frames and
  `mercedesBenzMatrix`.

## Source correspondence

* `main_revision1.tex`, Section 4.3–4.4:
  - ETF and kernel bridges (`main_revision1.tex:503–561, 580`) ->
    `IsUnitRegularSimplexFrame.isUnitETF`, `IsUnitRegularSimplexFrame.equiangularSign_of_ne`,
    `IsUnitRegularSimplexFrame.mulVec_ones_eq_zero`, `regularSimplexTensor_eq_etfAllOnesTensor`.
  - Quantity $\gamma(n, d)$, base cases, and partial derivatives (`main_revision1.tex:585–601`) ->
    `simplexGamma`, `simplexGammaReal`, `simplexGammaReal_natCast`, `simplexGamma_two_five`,
    `simplexGamma_three_four`, `simplexGamma_four_three`, `simplexGamma_lt_succ_right`,
    `simplexGamma_lt_succ_left`, `simplexGamma_pos`, `hasDerivAt_simplexGammaReal_left`,
    `partial_left_simplexGammaReal_pos`, `hasDerivAt_simplexGammaReal_right`,
    `partial_right_simplexGammaReal_pos`.
  - Theorem 4.6 (`main_revision1.tex:574–602`) ->
    `simplex_even_bound_eq`, `simplex_odd_bound_eq`, `simplex_even_bound_lt_odd_bound`,
    `simplex_odd_bound_lt_one_iff`, `isRobustEigenvector_regularSimplexTensor`,
    `isRobustEigenvector_canonicalRegularSimplexMatrix`,
    `isRobustEigenvector_mercedesBenzMatrix_of_five_le`.
  - Table 1 sharpness (`main_revision1.tex:614–642`) ->
    `euclidVecContract_regularSimplexTensor_two`,
    `not_isRobustEigenvector_regularSimplexTensor_two`,
    `not_isRobustEigenvector_regularSimplexTensor_two_two`,
    `not_isRobustEigenvector_regularSimplexTensor_two_three`,
    `not_isRobustEigenvector_regularSimplexTensor_two_four`,
    `isRobustEigenvector_regularSimplexTensor_two_frameCol_iff`,
    `isRobustEigenvector_mercedesBenzMatrix_iff`.

## Formalization notes

* `main_revision1.tex:592–596` (proof of Theorem 4.6, `arXiv:2111.06880v3`): states that both
  partial derivatives $\frac{\partial \gamma}{\partial n}(n, d) = (d - 1)(n^{d - 2} - 1)$ and
  $\frac{\partial \gamma}{\partial d}(n, d) = \ln(n) n^{d - 1} - (n + 1)$ are positive for all
  $n \ge 2$ and $d \ge 3$. At $(n, d) = (2, 3)$, $\frac{\partial \gamma}{\partial d}(2, 3) =
  4 \ln(2) - 3 \approx -0.2274 < 0$ (`errata_thm4_5_proof_partial_d_two_three_neg`), whereas
  $\frac{\partial \gamma}{\partial d}(n, d) > 0$ holds throughout $n \ge 2$, $d \ge 3$,
  $n + d \ge 6$ (`partial_right_simplexGammaReal_pos`), which includes the entire region
  $n + d \ge 7$ used to propagate positivity from $(2, 5)$, $(3, 4)$, and $(4, 3)$.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2111_06880
open CubicTensor Matrix EuclideanSpace Filter

/-! ### Section 1: ETF and kernel bridges for unit regular simplex frames -/

section SimplexETFBridges
variable {n : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}

/-- Every unit regular `n`-simplex frame is a unit-norm equiangular tight frame with coherence
`1 / n`. -/
theorem IsUnitRegularSimplexFrame.isUnitETF (hΦ : IsUnitRegularSimplexFrame Φ) :
    IsUnitETF Φ (1 / (n : ℝ)) :=
  (isUnitETF_iff Φ (1 / (n : ℝ))).mpr ⟨hΦ.one_le, Nat.le_succ n, by
    simpa [Nat.cast_add, Nat.cast_one] using hΦ.isRegularSimplexETF.isSimplexETF.isETF⟩
/-- Off-diagonal columns of a unit regular `n`-simplex frame have `equiangularSign` equal to
`-1`. -/
theorem IsUnitRegularSimplexFrame.equiangularSign_of_ne (hΦ : IsUnitRegularSimplexFrame Φ)
    {i j : Fin (n + 1)} (hij : i ≠ j) : equiangularSign Φ i j = -1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hΦ.one_le
  rw [equiangularSign_def, hΦ.inner_frameCol_of_ne hij, ite_eq_right_iff.mpr fun hge ↦
    absurd hge (not_le.mpr (neg_neg_of_pos (div_pos zero_lt_one hn)))]
/-- Operator `ℓ²` norm `‖Φ * Φᵀ‖ = (n + 1) / n` for a unit regular `n`-simplex frame. -/
theorem IsUnitRegularSimplexFrame.l2_opNorm_mul_transpose (hΦ : IsUnitRegularSimplexFrame Φ) :
    ‖Φ * Φᵀ‖ = ((n : ℝ) + 1) / (n : ℝ) := by
  simpa [Nat.cast_add, Nat.cast_one] using hΦ.isUnitETF.l2_opNorm_mul_transpose
/-- A unit regular `n`-simplex frame matrix annihilates the all-ones vector `(1, ..., 1)ᵀ`. -/
theorem IsUnitRegularSimplexFrame.mulVec_ones_eq_zero (hΦ : IsUnitRegularSimplexFrame Φ) :
    Φ *ᵥ (fun _ : Fin (n + 1) ↦ (1 : ℝ)) = 0 :=
  (hΦ.mulVec_eq_zero_iff_const _).mpr ⟨1, rfl⟩
/-- `regularSimplexTensor d Φ` coincides definitionally with `etfAllOnesTensor d Φ`. -/
theorem regularSimplexTensor_eq_etfAllOnesTensor (d : ℕ) (Φ : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    regularSimplexTensor d Φ = etfAllOnesTensor d Φ := by
  rw [regularSimplexTensor_def, etfAllOnesTensor_def]

end SimplexETFBridges

/-! ### Section 2: Polynomial-exponential quantity `γ(n, d)`, monotonicity, and derivatives -/

section SimplexGamma

/-- Integer polynomial-exponential quantity `γ(n, d) = n ^ (d - 1) + n - d - d * n` governing
spectral-radius contraction for regular `n`-simplex tensors of order `d ≥ 1`. -/
def simplexGamma (n d : ℕ) : ℤ := (n : ℤ) ^ (d - 1) + (n : ℤ) - (d : ℤ) - (d : ℤ) * (n : ℤ)
/-- Definitional unfolding of `simplexGamma`. -/
theorem simplexGamma_def (n d : ℕ) :
    simplexGamma n d = (n : ℤ) ^ (d - 1) + (n : ℤ) - (d : ℤ) - (d : ℤ) * (n : ℤ) := rfl
/-- Real-variable extension `γ(n, d) = n ^ (d - 1) + n - d - d * n` via `Real.rpow`. -/
noncomputable def simplexGammaReal (n d : ℝ) : ℝ := n ^ (d - 1) + n - d - d * n
/-- Definitional unfolding of `simplexGammaReal`. -/
theorem simplexGammaReal_def (n d : ℝ) : simplexGammaReal n d = n ^ (d - 1) + n - d - d * n := rfl
/-- Compatibility between `simplexGammaReal` and `simplexGamma` for natural numbers with
`1 ≤ d`. -/
theorem simplexGammaReal_natCast {n d : ℕ} (hd : 1 ≤ d) :
    simplexGammaReal (n : ℝ) (d : ℝ) = (simplexGamma n d : ℝ) := by
  rw [simplexGammaReal_def, simplexGamma_def, show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub hd, Nat.cast_one], Real.rpow_natCast]
  push_cast; rfl

/-- Base evaluation `γ(2, 5) = 3`. -/
theorem simplexGamma_two_five : simplexGamma 2 5 = 3 := by decide
/-- Base evaluation `γ(3, 4) = 14`. -/
theorem simplexGamma_three_four : simplexGamma 3 4 = 14 := by decide
/-- Base evaluation `γ(4, 3) = 5`. -/
theorem simplexGamma_four_three : simplexGamma 4 3 = 5 := by decide
/-- Boundary evaluation `γ(2, 3) = -3`. -/
theorem simplexGamma_two_three : simplexGamma 2 3 = -3 := by decide
/-- Boundary evaluation `γ(2, 4) = -2`. -/
theorem simplexGamma_two_four : simplexGamma 2 4 = -2 := by decide
/-- Boundary evaluation `γ(3, 3) = 0`. -/
theorem simplexGamma_three_three : simplexGamma 3 3 = 0 := by decide

/-- For `2 ≤ n`, `3 ≤ d`, and `n + d < 7`, `simplexGamma n d ≤ 0`. -/
theorem simplexGamma_nonpos_of_lt_seven {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) (hlt : n + d < 7) :
    simplexGamma n d ≤ 0 := by
  have hn4 : n ≤ 3 := by omega
  interval_cases n
  · have hd4 : d ≤ 4 := by omega
    interval_cases d <;> decide
  · have hd3 : d = 3 := by omega
    subst hd3; decide

private lemma int_add_one_pow_ge (N : ℤ) (hN : 0 ≤ N) :
    ∀ m : ℕ, N ^ m + (m : ℤ) * N ^ (m - 1) ≤ (N + 1) ^ m
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := int_add_one_pow_ge N hN (k + 1)
    have hmul : (N ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * N ^ k) * (N + 1) ≤ (N + 1) ^ (k + 2) := by
      rw [pow_succ (N + 1) (k + 1)]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hexp : (N ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * N ^ k) * (N + 1) =
        N ^ (k + 2) + ((k + 2 : ℕ) : ℤ) * N ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * N ^ k := by
      rw [pow_succ N (k + 1), pow_succ N k]; push_cast; ring
    have hnn : 0 ≤ ((k + 1 : ℕ) : ℤ) * N ^ k := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hN k)
    change N ^ (k + 2) + ((k + 2 : ℕ) : ℤ) * N ^ (k + 1) ≤ (N + 1) ^ (k + 2)
    linarith

/-- Strict discrete monotonicity of `simplexGamma n d` in `d` for `2 ≤ n` and `3 ≤ d`. -/
theorem simplexGamma_lt_succ_right {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    simplexGamma n d < simplexGamma n (d + 1) := by
  rw [simplexGamma_def, simplexGamma_def, Nat.add_sub_cancel]
  set N : ℤ := (n : ℤ)
  have hN2 : (2 : ℤ) ≤ N := Nat.ofNat_le_cast.mpr hn
  have hpow_eq : N ^ d = N ^ (d - 1) * N := by rw [← pow_succ, show d - 1 + 1 = d by omega]
  have hpow_ge : N ^ 2 ≤ N ^ (d - 1) := pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ d - 1)
  have hquad : N + 2 ≤ N ^ 2 * (N - 1) := by
    have : N ^ 2 * (N - 1) - (N + 2) = (N - 2) * (N ^ 2 + N + 1) := by ring
    nlinarith
  have hmul : N ^ 2 * (N - 1) ≤ N ^ (d - 1) * (N - 1) :=
    mul_le_mul_of_nonneg_right hpow_ge (by linarith)
  push_cast; linarith

/-- Strict discrete monotonicity of `simplexGamma n d` in `n` for `2 ≤ n` and `3 ≤ d`. -/
theorem simplexGamma_lt_succ_left {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    simplexGamma n d < simplexGamma (n + 1) d := by
  rw [simplexGamma_def, simplexGamma_def]
  set N : ℤ := (n : ℤ)
  have hN2 : (2 : ℤ) ≤ N := Nat.ofNat_le_cast.mpr hn
  let m : ℕ := d - 1
  have hm2 : 2 ≤ m := by omega
  have hd_eq : (d : ℤ) = (m : ℤ) + 1 := by exact_mod_cast (show d = m + 1 by omega)
  have hstep := int_add_one_pow_ge N (by linarith) m
  have hNm : 2 ≤ N ^ (m - 1) := (pow_one (2 : ℤ)).symm.le.trans
    ((pow_le_pow_left₀ (by norm_num) hN2 1).trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have hmN : 2 * (m : ℤ) ≤ (m : ℤ) * N ^ (m - 1) := by nlinarith
  change N ^ m + N - (d : ℤ) - (d : ℤ) * N <
    ((n + 1 : ℕ) : ℤ) ^ m + ((n + 1 : ℕ) : ℤ) - (d : ℤ) - (d : ℤ) * ((n + 1 : ℕ) : ℤ)
  rw [Nat.cast_add, Nat.cast_one]
  change N ^ m + N - (d : ℤ) - (d : ℤ) * N < (N + 1) ^ m + (N + 1) - (d : ℤ) - (d : ℤ) * (N + 1)
  linarith

private lemma simplexGamma_mono_right {n d₁ d₂ : ℕ} (hn : 2 ≤ n) (hd₁ : 3 ≤ d₁)
    (hle : d₁ ≤ d₂) : simplexGamma n d₁ ≤ simplexGamma n d₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step k hdk ih => exact ih.trans (simplexGamma_lt_succ_right hn (hd₁.trans hdk)).le

private lemma simplexGamma_mono_left {n₁ n₂ d : ℕ} (hn₁ : 2 ≤ n₁) (hd : 3 ≤ d)
    (hle : n₁ ≤ n₂) : simplexGamma n₁ d ≤ simplexGamma n₂ d := by
  induction hle with
  | refl => exact le_rfl
  | @step k hnk ih => exact ih.trans (simplexGamma_lt_succ_left (hn₁.trans hnk) hd).le

/-- Strict positivity `0 < simplexGamma n d` whenever `2 ≤ n`, `3 ≤ d`, and `7 ≤ n + d`. -/
theorem simplexGamma_pos {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) (hsum : 7 ≤ n + d) :
    0 < simplexGamma n d := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact lt_of_lt_of_le (by decide : (0 : ℤ) < simplexGamma 2 5)
      (simplexGamma_mono_right (by decide) (by decide) (by omega))
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
    · exact lt_of_lt_of_le (by decide : (0 : ℤ) < simplexGamma 3 4)
        (simplexGamma_mono_right (by decide) (by decide) (by omega))
    · exact lt_of_lt_of_le (by decide : (0 : ℤ) < simplexGamma 4 3)
        ((simplexGamma_mono_left (by decide) (by decide) (Nat.succ_le_of_lt hn4)).trans
          (simplexGamma_mono_right hn (by decide) hd))

/-- Sharp characterization of `0 < simplexGamma n d` in the regime `2 ≤ n` and `3 ≤ d`. -/
theorem simplexGamma_pos_iff {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    0 < simplexGamma n d ↔ 7 ≤ n + d :=
  ⟨fun hpos ↦ by by_contra! hlt; linarith [simplexGamma_nonpos_of_lt_seven hn hd hlt],
    simplexGamma_pos hn hd⟩

/-- Partial derivative of `simplexGammaReal` with respect to its first variable `n` (`0 < n`). -/
theorem hasDerivAt_simplexGammaReal_left {n : ℝ} (hn : 0 < n) (d : ℝ) :
    HasDerivAt (fun x : ℝ ↦ simplexGammaReal x d) ((d - 1) * (n ^ (d - 2) - 1)) n := by
  have hp := Real.hasDerivAt_rpow_const (p := d - 1) (Or.inl hn.ne')
  have hlin : HasDerivAt (fun x : ℝ ↦ x - d - d * x) (1 - 0 - d * 1) n :=
    ((hasDerivAt_id n).sub (hasDerivAt_const n d)).sub ((hasDerivAt_id n).const_mul d)
  refine (hp.add hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by rw [simplexGammaReal_def]; dsimp only [Pi.add_apply]; ring)
    |>.congr_deriv ?_
  rw [show d - 1 - 1 = d - 2 by ring]; ring

/-- Evaluation of `deriv (fun x ↦ simplexGammaReal x d) n` for `0 < n`. -/
theorem deriv_simplexGammaReal_left {n : ℝ} (hn : 0 < n) (d : ℝ) :
    deriv (fun x : ℝ ↦ simplexGammaReal x d) n = (d - 1) * (n ^ (d - 2) - 1) :=
  (hasDerivAt_simplexGammaReal_left hn d).deriv
/-- Positivity of the first partial derivative `(d - 1) * (n ^ (d - 2) - 1)` for all real
`2 ≤ n` and `3 ≤ d`. -/
theorem partial_left_simplexGammaReal_pos {n d : ℝ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    0 < (d - 1) * (n ^ (d - 2) - 1) := by
  have hn_ge : n ≤ n ^ (d - 2) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n) (by linarith : (1 : ℝ) ≤ d - 2)
  exact mul_pos (by linarith) (by linarith)

/-- Partial derivative of `simplexGammaReal` with respect to its second variable `d` (`0 < n`). -/
theorem hasDerivAt_simplexGammaReal_right {n : ℝ} (hn : 0 < n) (d : ℝ) :
    HasDerivAt (simplexGammaReal n) (Real.log n * n ^ (d - 1) - (n + 1)) d := by
  have hexp : HasDerivAt (fun y : ℝ ↦ n ^ (y - 1)) ((n ^ (d - 1) * Real.log n) * (1 - 0)) d :=
    (Real.hasStrictDerivAt_const_rpow hn (d - 1)).hasDerivAt.comp d
      ((hasDerivAt_id d).sub (hasDerivAt_const d 1))
  have hlin : HasDerivAt (fun y : ℝ ↦ n - y - y * n) (0 - 1 - 1 * n) d :=
    ((hasDerivAt_const d n).sub (hasDerivAt_id d)).sub ((hasDerivAt_id d).mul_const n)
  refine (hexp.add hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by rw [simplexGammaReal_def]; dsimp only [Pi.add_apply]; ring)
    |>.congr_deriv ?_
  ring

/-- Evaluation of `deriv (simplexGammaReal n) d` for `0 < n`. -/
theorem deriv_simplexGammaReal_right {n : ℝ} (hn : 0 < n) (d : ℝ) :
    deriv (simplexGammaReal n) d = Real.log n * n ^ (d - 1) - (n + 1) :=
  (hasDerivAt_simplexGammaReal_right hn d).deriv
/-- Positivity of the second partial derivative `Real.log n * n ^ (d - 1) - (n + 1)` on the real
region `2 ≤ n`, `3 ≤ d`, and `6 ≤ n + d`. -/
theorem partial_right_simplexGammaReal_pos {n d : ℝ} (hn : 2 ≤ n) (hd : 3 ≤ d)
    (hsum : 6 ≤ n + d) : 0 < Real.log n * n ^ (d - 1) - (n + 1) := by
  have hlog_gt : (0.693 : ℝ) < Real.log n :=
    (by linarith [Real.log_two_gt_d9] : (0.693 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) hn)
  rcases le_or_gt n (5 / 2 : ℝ) with hn_low | hn_high
  · have hpow1 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (d - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hpow2 : (2 : ℝ) ^ (d - 1) ≤ n ^ (d - 1) :=
      Real.rpow_le_rpow (by norm_num) hn (by linarith)
    have h25_pos : (0 : ℝ) < (2 : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hsq32 : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = 32 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hnd : (11 / 2 : ℝ) < n ^ (d - 1) :=
      (by nlinarith : (11 / 2 : ℝ) < (2 : ℝ) ^ (5 / 2 : ℝ)).trans_le (hpow1.trans hpow2)
    nlinarith
  · have hpow_sq : n ^ 2 ≤ n ^ (d - 1) := by
      rw [← Real.rpow_natCast n 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
    have hquad : 0 < (0.693 : ℝ) * (n - 5 / 2) ^ 2 + (2.465 : ℝ) * (n - 5 / 2) + 0.83125 := by
      positivity
    nlinarith

/-- Proof-step counterexample at `(n, d) = (2, 3)`: `Real.log 2 * 2 ^ (3 - 1) - (2 + 1) < 0`,
showing that `∂γ/∂d` is negative at `(2, 3)` before becoming strictly positive for `n + d ≥ 6`. -/
theorem errata_thm4_5_proof_partial_d_two_three_neg :
    Real.log 2 * (2 : ℝ) ^ (3 - 1 : ℕ) - (2 + 1) < 0 := by
  have hlog := Real.log_two_lt_d9; norm_num at *; linarith
/-- Equivalent `deriv` formulation of the `(n, d) = (2, 3)` sign check:
`deriv (simplexGammaReal 2) 3 < 0`. -/
theorem deriv_simplexGammaReal_two_three_neg : deriv (simplexGammaReal 2) 3 < 0 := by
  rw [deriv_simplexGammaReal_right (by norm_num),
    show (2 : ℝ) ^ ((3 : ℝ) - 1) = (2 : ℝ) ^ (3 - 1 : ℕ) by norm_num]
  exact errata_thm4_5_proof_partial_d_two_three_neg

end SimplexGamma

/-! ### Section 3: Robustness of regular `n`-simplex tensor eigenvectors (`n + d ≥ 7`) -/

section Theorem45

/-- Algebraic simplification of the even-order spectral-radius bound for a regular `n`-simplex
frame (`2 ≤ n`, `3 ≤ d`). -/
theorem simplex_even_bound_eq {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    (((n : ℝ) + 1) / n * (1 / (n : ℝ)) ^ (d - 2) * ((d : ℝ) - 1)) /
        (1 + (1 / (n : ℝ)) ^ (d - 2) * (((n : ℝ) + 1) / n - 1)) =
      (((n : ℝ) + 1) * ((d : ℝ) - 1)) / ((n : ℝ) ^ (d - 1) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_split : (n : ℝ) ^ (d - 1) = (n : ℝ) * (n : ℝ) ^ (d - 2) := by
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
  have hsub_pos : (0 : ℝ) < ((n : ℝ) + 1) / n - 1 := by
    rw [show ((n : ℝ) + 1) / n - 1 = 1 / (n : ℝ) by field_simp; ring]; positivity
  rw [div_eq_div_iff (by positivity) (by positivity), div_pow, one_pow, hd_split]
  field_simp
  ring

/-- Algebraic simplification of the odd-order spectral-radius bound for a regular `n`-simplex
frame (`2 ≤ n`, `3 ≤ d`). -/
theorem simplex_odd_bound_eq {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    (((n : ℝ) + 1) / n * (1 / (n : ℝ)) ^ (d - 2) * ((d : ℝ) - 1)) /
        (1 - (1 / (n : ℝ)) ^ (d - 1)) =
      (((n : ℝ) + 1) * ((d : ℝ) - 1)) / ((n : ℝ) ^ (d - 1) - 1) := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hpow_gt : (1 : ℝ) < (n : ℝ) ^ (d - 1) := one_lt_pow₀ (by linarith) (by omega : d - 1 ≠ 0)
  have hden1_ne : (n : ℝ) ^ (d - 1) - 1 ≠ 0 := by linarith
  have hpow1_ne : (n : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hn_ne
  have hpow2_ne : (n : ℝ) ^ (d - 2) ≠ 0 := pow_ne_zero _ hn_ne
  have hden0_ne : 1 - 1 / (n : ℝ) ^ (d - 1) ≠ 0 := by
    intro h0; have h1 : (1 : ℝ) / (n : ℝ) ^ (d - 1) = 1 := by linarith
    rw [div_eq_iff hpow1_ne, one_mul] at h1; linarith
  rw [div_pow, one_pow, div_pow, one_pow]
  field_simp [hn_ne, hpow1_ne, hpow2_ne, hden1_ne, hden0_ne]
  rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']; ring

/-- Strict comparison between the simplified even-order and odd-order spectral-radius bounds for
`2 ≤ n` and `3 ≤ d`. -/
theorem simplex_even_bound_lt_odd_bound {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    (((n : ℝ) + 1) * ((d : ℝ) - 1)) / ((n : ℝ) ^ (d - 1) + 1) <
      (((n : ℝ) + 1) * ((d : ℝ) - 1)) / ((n : ℝ) ^ (d - 1) - 1) := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hpow_gt : (1 : ℝ) < (n : ℝ) ^ (d - 1) := one_lt_pow₀ (by linarith) (by omega : d - 1 ≠ 0)
  exact div_lt_div_of_pos_left (by nlinarith) (by linarith) (by linarith)

/-- Equivalence `((n + 1) * (d - 1)) / (n ^ (d - 1) - 1) < 1 ↔ 0 < simplexGamma n d` for `2 ≤ n`
and `3 ≤ d`. -/
theorem simplex_odd_bound_lt_one_iff {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    (((n : ℝ) + 1) * ((d : ℝ) - 1)) / ((n : ℝ) ^ (d - 1) - 1) < 1 ↔ 0 < simplexGamma n d := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hpow_gt : (1 : ℝ) < (n : ℝ) ^ (d - 1) := one_lt_pow₀ (by linarith) (by omega : d - 1 ≠ 0)
  rw [div_lt_one (by linarith), ← Int.cast_pos (R := ℝ), simplexGamma_def]
  push_cast; constructor <;> intro h <;> linarith

/-- Every frame vector `Φ.frameCol j` of a unit regular `n`-simplex frame `Φ` is a robust
eigenvector of `regularSimplexTensor d Φ` whenever `2 ≤ n`, `3 ≤ d`, and `7 ≤ n + d`. -/
theorem isRobustEigenvector_regularSimplexTensor {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d)
    (hsum : 7 ≤ n + d) {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ)
    (j : Fin (n + 1)) : IsRobustEigenvector (regularSimplexTensor d Φ) (Φ.frameCol j) := by
  rw [regularSimplexTensor_eq_etfAllOnesTensor]
  have hetf : IsUnitETF Φ (1 / (n : ℝ)) := hΦ.isUnitETF
  have hodd_frac_lt : (((n : ℝ) + 1) * ((d : ℝ) - 1)) / ((n : ℝ) ^ (d - 1) - 1) < 1 :=
    (simplex_odd_bound_lt_one_iff hn hd).mpr (simplexGamma_pos hn hd hsum)
  rcases Nat.even_or_odd d with heven | hodd
  · refine isRobustEigenvector_etfAllOnesTensor_of_bound heven (by omega) hetf ?_ j
    rw [Nat.cast_add, Nat.cast_one, simplex_even_bound_eq hn hd]
    exact (simplex_even_bound_lt_odd_bound hn hd).trans hodd_frac_lt
  · refine isRobustEigenvector_etfAllOnesTensor_of_odd_of_mulVec_eq_zero hodd hd
      hetf.isUnitEquiangularSet.2 (hetf.coherence_lt_one_of_two_le hn) hΦ.mulVec_ones_eq_zero ?_ j
    rw [hΦ.l2_opNorm_mul_transpose, simplex_odd_bound_eq hn hd]; exact hodd_frac_lt

/-- Specialization to the systematic canonical regular `n`-simplex frame
`canonicalRegularSimplexMatrix n` for `2 ≤ n`, `3 ≤ d`, and `7 ≤ n + d`. -/
theorem isRobustEigenvector_canonicalRegularSimplexMatrix {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d)
    (hsum : 7 ≤ n + d) (j : Fin (n + 1)) :
    IsRobustEigenvector (regularSimplexTensor d (canonicalRegularSimplexMatrix n))
      ((canonicalRegularSimplexMatrix n).frameCol j) :=
  isRobustEigenvector_regularSimplexTensor hn hd hsum
    (isUnitRegularSimplexFrame_canonicalRegularSimplexMatrix (by omega)) j
/-- Every column of `mercedesBenzMatrix` is a robust eigenvector of
`regularSimplexTensor d mercedesBenzMatrix` for all `5 ≤ d`. -/
theorem isRobustEigenvector_mercedesBenzMatrix_of_five_le {d : ℕ} (hd : 5 ≤ d) (j : Fin 3) :
    IsRobustEigenvector (regularSimplexTensor d mercedesBenzMatrix)
      (mercedesBenzMatrix.frameCol j) :=
  isRobustEigenvector_regularSimplexTensor (by decide) (by omega) (by omega)
    isUnitRegularSimplexFrame_mercedesBenzMatrix j

end Theorem45

/-! ### Section 4: Sharpness at `d ∈ {2, 3, 4}` and complete characterization for `n = 2` -/

section Table1Sharpness

/-- For any unit regular `n`-simplex frame `Φ`, the order-`2` contraction satisfies
`euclidVecContract (regularSimplexTensor 2 Φ) x = ((n + 1) / n) • x`. -/
theorem euclidVecContract_regularSimplexTensor_two {n : ℕ} {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract (regularSimplexTensor 2 Φ) x = (((n : ℝ) + 1) / (n : ℝ)) • x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hΦ.one_le
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrec := congrArg ((((n : ℝ) + 1) / (n : ℝ)) • ·) (hΦ.eq_smul_sum_inner_frameCol x)
  have hmul : ((n : ℝ) + 1) / (n : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [smul_smul, hmul, one_smul] at hrec
  rw [euclidVecContract_regularSimplexTensor (by decide : 1 ≤ 2)]
  simpa only [Nat.reduceSub, pow_one] using hrec.symm

/-- Every unit vector `u` in `ℝ^n` is a fixed point of
`tensorPowerMap (regularSimplexTensor 2 Φ)`. -/
theorem tensorPowerMap_regularSimplexTensor_two_fixed_of_norm_eq_one {n : ℕ}
    {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    tensorPowerMap (regularSimplexTensor 2 Φ) u = u := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hΦ.one_le
  have hc_pos : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := by positivity
  rw [tensorPowerMap_def, euclidVecContract_regularSimplexTensor_two hΦ u, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc_pos, hu, mul_one, inv_smul_smul₀ hc_pos.ne']

private lemma exists_unit_orthogonal_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ ⟪v, w⟫_ℝ = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hsum_le : v i₀ ^ 2 + v i₁ ^ 2 ≤ 1 := by
    have hpair : ∑ i ∈ ({i₀, i₁} : Finset (Fin n)), ‖v i‖ ^ 2 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    rw [Finset.sum_pair hij, ← EuclideanSpace.norm_sq_eq, hv, one_pow] at hpair
    simpa only [Real.norm_eq_abs, sq_abs] using hpair
  have hex : ∃ idx : Fin n, v idx ^ 2 < 1 := by
    by_cases h0 : v i₀ ^ 2 < 1
    · exact ⟨i₀, h0⟩
    · exact ⟨i₁, by linarith⟩
  obtain ⟨idx, hidx⟩ := hex
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single idx 1
  have hve : ⟪v, e⟫_ℝ = v idx := by simp [e, EuclideanSpace.inner_single_right]
  have he_norm : ‖e‖ = 1 := by simp [e]
  let u : EuclideanSpace ℝ (Fin n) := e - ⟪v, e⟫_ℝ • v
  have hvu : ⟪v, u⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
      sub_self]
  have hu_sq : ‖u‖ ^ 2 = 1 - v idx ^ 2 := by
    rw [show u = e - ⟪v, e⟫_ℝ • v from rfl, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, he_norm, hv, real_inner_comm v e, hve]
    ring
  have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
  refine ⟨‖u‖⁻¹ • u, ?_, by rw [real_inner_smul_right, hvu, mul_zero]⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu_pos.ne']

private lemma not_isRobustEigenvectorUpToSign_of_unit_fixed {d n : ℕ} (hn : 2 ≤ n)
    {T : CubicTensor d n ℝ}
    (hfix : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → tensorPowerMap T u = u)
    (v : EuclideanSpace ℝ (Fin n)) : ¬ IsRobustEigenvectorUpToSign T v := by
  rw [isRobustEigenvectorUpToSign_iff]
  rintro ⟨_, hv_norm, ε, hε, hconv⟩
  obtain ⟨w, hw_norm, hvw⟩ := exists_unit_orthogonal_of_two_le hn hv_norm
  let t : ℝ := min (ε / 4) 1
  have ht_pos : 0 < t := lt_min (by linarith) zero_lt_one
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  let a : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
  let b : ℝ := (2 * t) / (1 + t ^ 2)
  let x₀ : EuclideanSpace ℝ (Fin n) := a • v + b • w
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]; field_simp [hden_pos.ne']; ring
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [show x₀ = a • v + b • w from rfl, norm_add_sq_real, real_inner_smul_left,
        real_inner_smul_right, hvw, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hv_norm, hw_norm]
      linear_combination hab
    nlinarith [norm_nonneg x₀]
  have hx₀_ball : x₀ ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff_sq : ‖x₀ - v‖ ^ 2 ≤ (2 * t) ^ 2 := by
      have heq : x₀ - v = (a - 1) • v + b • w := by simp [x₀, sub_smul]; abel
      rw [heq, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hvw, norm_smul,
        norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hv_norm,
        hw_norm]
      have hcalc : (a - 1) ^ 2 * 1 ^ 2 + 2 * ((a - 1) * (b * 0)) + b ^ 2 * 1 ^ 2 =
          (4 * t ^ 2) / (1 + t ^ 2) := by
        dsimp [a, b]; field_simp [hden_pos.ne']; ring
      rw [hcalc, div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg t]
    have hle : ‖x₀ - v‖ ≤ 2 * t := by nlinarith [norm_nonneg (x₀ - v)]
    have ht_le : t ≤ ε / 4 := min_le_left _ _
    linarith
  have hiter (k : ℕ) : (tensorPowerMap T)^[k] x₀ = x₀ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix x₀ hx₀_norm]
  obtain ⟨s, hs_abs, hs_tend⟩ := hconv x₀ hx₀_ball
  have hb_pos : 0 < b := div_pos (by linarith) hden_pos
  have hconst (k : ℕ) : |⟪w, s k • (tensorPowerMap T)^[k] x₀⟫_ℝ| = b := by
    rw [hiter k, real_inner_smul_right, show ⟪w, x₀⟫_ℝ = b by
      rw [show x₀ = a • v + b • w from rfl, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_comm v w, hvw, real_inner_self_eq_norm_sq, hw_norm]
      ring, abs_mul, hs_abs k, one_mul, abs_of_pos hb_pos]
  have ht_lim : Tendsto (fun k : ℕ ↦ |⟪w, s k • (tensorPowerMap T)^[k] x₀⟫_ℝ|) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = |⟪w, v⟫_ℝ| by rw [real_inner_comm v w, hvw, abs_zero]]
    exact ((continuous_abs.comp (innerSL ℝ w).continuous).tendsto v).comp hs_tend
  have ht_b : Tendsto (fun k : ℕ ↦ |⟪w, s k • (tensorPowerMap T)^[k] x₀⟫_ℝ|) atTop (𝓝 b) := by
    simp_rw [hconst]; exact tendsto_const_nhds
  linarith [tendsto_nhds_unique ht_b ht_lim]

/-- For every `2 ≤ n` and every unit regular `n`-simplex frame `Φ`, no vector `v ∈ ℝ^n` is a
robust eigenvector (even up to sign) of `regularSimplexTensor 2 Φ`. -/
theorem not_isRobustEigenvector_regularSimplexTensor_two {n : ℕ} (hn : 2 ≤ n)
    {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ¬ IsRobustEigenvector (regularSimplexTensor 2 Φ) v ∧
      ¬ IsRobustEigenvectorUpToSign (regularSimplexTensor 2 Φ) v := by
  have hnot := not_isRobustEigenvectorUpToSign_of_unit_fixed hn
    (fun _ hu ↦ tensorPowerMap_regularSimplexTensor_two_fixed_of_norm_eq_one hΦ hu) v
  exact ⟨fun h ↦ hnot h.isRobustEigenvectorUpToSign, hnot⟩

/-- Non-robustness at `(n, d) = (2, 2)` for every frame column of a unit regular `2`-simplex
frame. -/
theorem not_isRobustEigenvector_regularSimplexTensor_two_two {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) (j : Fin 3) :
    ¬ IsRobustEigenvector (regularSimplexTensor 2 Φ) (Φ.frameCol j) :=
  (not_isRobustEigenvector_regularSimplexTensor_two (by decide) hΦ (Φ.frameCol j)).1

/-- Non-robustness at `(n, d) = (2, 4)` (both strict and up to sign) for every frame column of a
unit regular `2`-simplex frame. -/
theorem not_isRobustEigenvector_regularSimplexTensor_two_four {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) (j : Fin 3) :
    ¬ IsRobustEigenvector (regularSimplexTensor 4 Φ) (Φ.frameCol j) :=
  fun h ↦ not_isRobustEigenvectorUpToSign_of_unit_fixed (by decide)
    (fun _ hu ↦ tensorPowerMap_regularSimplexTensor_four_fixed_of_norm_eq_one hΦ hu)
    (Φ.frameCol j) h.isRobustEigenvectorUpToSign

private lemma fin_two_perp_basis {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) :
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-e₁ 1, e₁ 0]
    ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), w = ⟪e₁, w⟫_ℝ • e₁ + ⟪e₂, w⟫_ℝ • e₂ := by
  intro e₂
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq e₁
    rw [he₁, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  have he₂_sq : ‖e₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [e₂, cons_val_zero, cons_val_one]
    linear_combination he₁_sq
  have he₂_norm : ‖e₂‖ = 1 := by nlinarith [norm_nonneg e₂]
  have horth : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₂]; ring
  refine ⟨he₂_norm, horth, fun w ↦ ?_⟩
  ext a
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases a <;> simp only [e₂, RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul,
    cons_val_zero, cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · linear_combination -w 0 * he₁_sq
  · linear_combination -w 1 * he₁_sq

private lemma euclidVecContract_regularSimplexTensor_two_three_circle
    {Φ : Matrix (Fin 2) (Fin 3) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ) (j : Fin 3) (θ : ℝ) :
    let e₁ := Φ.frameCol j
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-e₁ 1, e₁ 0]
    let u := fun φ : ℝ ↦ Real.cos φ • e₁ + Real.sin φ • e₂
    euclidVecContract (regularSimplexTensor 3 Φ) (u θ) = (3 / 4 : ℝ) • u (-2 * θ) := by
  intro e₁ e₂ u
  have he₁_norm : ‖e₁‖ = 1 := hΦ.norm_frameCol_eq_one j
  obtain ⟨he₂_norm, horth, hexpand⟩ := fin_two_perp_basis he₁_norm
  let a : Fin 3 → ℝ := fun k ↦ ⟪Φ.frameCol k, e₁⟫_ℝ
  let b : Fin 3 → ℝ := fun k ↦ ⟪Φ.frameCol k, e₂⟫_ℝ
  have hsum3 (f : Fin 3 → ℝ) : ∑ k : Fin 3, f k = f j + f (j + 1) + f (j + 2) := by
    fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
  have hne1 : j + 1 ≠ j := by fin_cases j <;> decide
  have hne2 : j + 2 ≠ j := by fin_cases j <;> decide
  have haj : a j = 1 := by simp [a, e₁, he₁_norm]
  have ha1 : a (j + 1) = -(1 / 2 : ℝ) := by simpa [a, e₁] using hΦ.inner_frameCol_of_ne hne1
  have ha2 : a (j + 2) = -(1 / 2 : ℝ) := by simpa [a, e₁] using hΦ.inner_frameCol_of_ne hne2
  have hbj : b j = 0 := horth
  have hbsum : b j + b (j + 1) + b (j + 2) = 0 := by
    have h0 : ∑ k : Fin 3, b k = 0 := by
      dsimp [b]; rw [← sum_inner, hΦ.sum_frameCol_eq_zero, inner_zero_left]
    rwa [hsum3] at h0
  have hbsq : b j ^ 2 + b (j + 1) ^ 2 + b (j + 2) ^ 2 = 3 / 2 := by
    have hsq := hΦ.sum_inner_sq_eq e₂
    rw [he₂_norm, hsum3] at hsq
    norm_num at hsq
    exact hsq
  have hb2 : b (j + 2) = -b (j + 1) := by linarith
  have hb1_sq : b (j + 1) ^ 2 = 3 / 4 := by
    rw [hbj, hb2, neg_sq] at hbsq
    linarith
  have hku (k : Fin 3) : ⟪Φ.frameCol k, u θ⟫_ℝ = a k * Real.cos θ + b k * Real.sin θ := by
    simp [u, a, b, inner_add_right, real_inner_smul_right, mul_comm]
  let w := euclidVecContract (regularSimplexTensor 3 Φ) (u θ)
  have hw1 : ⟪e₁, w⟫_ℝ = (3 / 4 : ℝ) * Real.cos (-2 * θ) := by
    rw [show w = _ from euclidVecContract_regularSimplexTensor (by decide : 1 ≤ 3) Φ (u θ),
      inner_sum]
    simp_rw [Nat.reduceSub, real_inner_smul_right, hku,
      show ∀ k, ⟪e₁, Φ.frameCol k⟫_ℝ = a k from fun k ↦ real_inner_comm (Φ.frameCol k) e₁]
    rw [hsum3, haj, ha1, ha2, hbj, hb2, show -2 * θ = -(θ + θ) by ring, Real.cos_neg,
      Real.cos_add]
    linear_combination -Real.sin θ ^ 2 * hb1_sq
  have hw2 : ⟪e₂, w⟫_ℝ = (3 / 4 : ℝ) * Real.sin (-2 * θ) := by
    rw [show w = _ from euclidVecContract_regularSimplexTensor (by decide : 1 ≤ 3) Φ (u θ),
      inner_sum]
    simp_rw [Nat.reduceSub, real_inner_smul_right, hku,
      show ∀ k, ⟪e₂, Φ.frameCol k⟫_ℝ = b k from fun k ↦ real_inner_comm (Φ.frameCol k) e₂]
    rw [hsum3, haj, ha1, ha2, hbj, hb2, show -2 * θ = -(θ + θ) by ring, Real.sin_neg,
      Real.sin_add]
    linear_combination -2 * Real.cos θ * Real.sin θ * hb1_sq
  change w = (3 / 4 : ℝ) • u (-2 * θ)
  rw [hexpand w, hw1, hw2, smul_add, smul_smul, smul_smul]

/-- Non-robustness up to sign at `(n, d) = (2, 3)` for every frame column of a unit regular
`2`-simplex frame, proved via period-doubling angle dynamics `θ ↦ -2 * θ` on the unit circle. -/
theorem not_isRobustEigenvectorUpToSign_regularSimplexTensor_two_three
    {Φ : Matrix (Fin 2) (Fin 3) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ) (j : Fin 3) :
    ¬ IsRobustEigenvectorUpToSign (regularSimplexTensor 3 Φ) (Φ.frameCol j) := by
  let T := regularSimplexTensor 3 Φ
  let e₁ := Φ.frameCol j
  let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-e₁ 1, e₁ 0]
  have he₁_norm : ‖e₁‖ = 1 := hΦ.norm_frameCol_eq_one j
  obtain ⟨he₂_norm, horth, _⟩ := fin_two_perp_basis he₁_norm
  let u (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := Real.cos θ • e₁ + Real.sin θ • e₂
  have hu_norm (θ : ℝ) : ‖u θ‖ = 1 := by
    have hsq : ‖u θ‖ ^ 2 = 1 := by
      rw [show u θ = Real.cos θ • e₁ + Real.sin θ • e₂ from rfl, norm_add_sq_real,
        real_inner_smul_left, real_inner_smul_right, horth, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, he₁_norm,
        he₂_norm]
      linear_combination Real.sin_sq_add_cos_sq θ
    nlinarith [norm_nonneg (u θ)]
  have htp_u (θ : ℝ) : tensorPowerMap T (u θ) = u (-2 * θ) := by
    have hc := euclidVecContract_regularSimplexTensor_two_three_circle hΦ j θ
    rw [tensorPowerMap_def, hc, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      hu_norm (-2 * θ), mul_one, inv_smul_smul₀ (by norm_num)]
  have hiter_u (k : ℕ) (θ : ℝ) : (tensorPowerMap T)^[k] (u θ) = u ((-2 : ℝ) ^ k * θ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, htp_u, pow_succ']
      congr 1; ring
  rw [isRobustEigenvectorUpToSign_iff]
  rintro ⟨_, _, ε, hε, hconv⟩
  have hu0 : u 0 = e₁ := by simp [u]
  have hcont_u : Continuous u :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have ht_ang : Tendsto (fun p : ℕ ↦ 2 * Real.pi / (3 * (4 : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 4)).const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  obtain ⟨P, hP⟩ := eventually_atTop.mp (((hu0 ▸ (hcont_u.tendsto 0).comp ht_ang) :
    Tendsto _ atTop (𝓝 e₁)).eventually (Metric.ball_mem_nhds _ hε))
  let θ₀ : ℝ := 2 * Real.pi / (3 * (4 : ℝ) ^ P)
  obtain ⟨s, hs_abs, hs_tend⟩ := hconv (u θ₀) (hP P le_rfl)
  have htail (m : ℕ) : (tensorPowerMap T)^[m + 2 * P] (u θ₀) = u (2 * Real.pi / 3) := by
    induction m with
    | zero =>
      rw [zero_add, hiter_u]
      congr 1
      dsimp [θ₀]
      rw [show (-2 : ℝ) ^ (2 * P) = (4 : ℝ) ^ P by rw [pow_mul]; norm_num]
      field_simp [pow_ne_zero P (by norm_num : (4 : ℝ) ≠ 0)]
    | succ m ih =>
      rw [Nat.succ_add, Function.iterate_succ_apply', ih, htp_u]
      have hang : -2 * (2 * Real.pi / 3) = 2 * Real.pi / 3 - 2 * Real.pi := by ring
      simp [u, hang, Real.sin_sub_two_pi, Real.cos_sub_two_pi]
  have he₁_u (φ : ℝ) : ⟪e₁, u φ⟫_ℝ = Real.cos φ := by
    rw [show u φ = Real.cos φ • e₁ + Real.sin φ • e₂ from rfl, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, horth, real_inner_self_eq_norm_sq, he₁_norm]
    ring
  have hev : ∀ᶠ k : ℕ in atTop, |⟪e₁, s k • (tensorPowerMap T)^[k] (u θ₀)⟫_ℝ| ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop (2 * P)] with k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [htail m, real_inner_smul_right, abs_mul, hs_abs _, one_mul, he₁_u,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hlim1 : Tendsto (fun k : ℕ ↦ |⟪e₁, s k • (tensorPowerMap T)^[k] (u θ₀)⟫_ℝ|) atTop
      (𝓝 1) := by
    rw [show (1 : ℝ) = |⟪e₁, e₁⟫_ℝ| by simp [he₁_norm]]
    exact ((continuous_abs.comp (innerSL ℝ e₁).continuous).tendsto e₁).comp hs_tend
  linarith [le_of_tendsto hlim1 hev]

/-- Non-robustness at `(n, d) = (2, 3)` for every frame column of a unit regular `2`-simplex
frame. -/
theorem not_isRobustEigenvector_regularSimplexTensor_two_three {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) (j : Fin 3) :
    ¬ IsRobustEigenvector (regularSimplexTensor 3 Φ) (Φ.frameCol j) :=
  fun h ↦ not_isRobustEigenvectorUpToSign_regularSimplexTensor_two_three hΦ j
    h.isRobustEigenvectorUpToSign

/-- Complete sharp order threshold for any unit regular `2`-simplex frame `Φ` and `2 ≤ d`:
`Φ.frameCol j` is a robust eigenvector of `regularSimplexTensor d Φ` if and only if `5 ≤ d`. -/
theorem isRobustEigenvector_regularSimplexTensor_two_frameCol_iff {d : ℕ} (hd : 2 ≤ d)
    {Φ : Matrix (Fin 2) (Fin 3) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ) (j : Fin 3) :
    IsRobustEigenvector (regularSimplexTensor d Φ) (Φ.frameCol j) ↔ 5 ≤ d := by
  refine ⟨fun hrob ↦ ?_, fun hd5 ↦ isRobustEigenvector_regularSimplexTensor (by decide)
    (by omega) (by omega) hΦ j⟩
  by_contra! hlt
  interval_cases d
  · exact not_isRobustEigenvector_regularSimplexTensor_two_two hΦ j hrob
  · exact not_isRobustEigenvector_regularSimplexTensor_two_three hΦ j hrob
  · exact not_isRobustEigenvector_regularSimplexTensor_two_four hΦ j hrob

/-- Complete sharp order characterization on `mercedesBenzMatrix` for `2 ≤ d`:
`mercedesBenzMatrix.frameCol j` is a robust eigenvector of
`regularSimplexTensor d mercedesBenzMatrix` if and only if `5 ≤ d`. -/
theorem isRobustEigenvector_mercedesBenzMatrix_iff {d : ℕ} (hd : 2 ≤ d) (j : Fin 3) :
    IsRobustEigenvector (regularSimplexTensor d mercedesBenzMatrix)
      (mercedesBenzMatrix.frameCol j) ↔ 5 ≤ d :=
  isRobustEigenvector_regularSimplexTensor_two_frameCol_iff hd
    isUnitRegularSimplexFrame_mercedesBenzMatrix j

/-- Counterexample at `(n, d) = (2, 4)` showing Conjecture 4.9 requires `(n, d) ≠ (2, 4)`:
`u = (1, 0) ∈ ℝ^2` is a unit real eigenvector of `regularSimplexTensor 4 mercedesBenzMatrix`
outside `signedSimplexSet mercedesBenzMatrix` with `d = 4 < 6`. -/
theorem errata_conj4_8_two_four_not_mem_signedSimplexSet :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ‖u‖ = 1 ∧ IsEuclidEigenvector (regularSimplexTensor 4 mercedesBenzMatrix) u ∧
      ¬ (u ∈ signedSimplexSet mercedesBenzMatrix ∨ (Even 4 ∧ 6 ≤ 4 ∧
        ∃ w ∈ signedSimplexSet mercedesBenzMatrix,
          u ∈ frontier (convergenceRegion (regularSimplexTensor 4 mercedesBenzMatrix) w))) := by
  intro u; have hu : ‖u‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one 0
  refine ⟨hu, (isEuclidEigenpair_regularSimplexTensor_four_of_norm_eq_one
    isUnitRegularSimplexFrame_mercedesBenzMatrix hu).isEuclidEigenvector, ?_⟩
  rintro (hmem | ⟨_, hd6, _⟩)
  · obtain ⟨j, hj | hj⟩ := mem_signedSimplexSet_iff.mp hmem
    · have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hj
      fin_cases j <;> norm_num [u, mercedesBenzMatrix_apply, EuclideanSpace.single] at h1
    · have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hj
      fin_cases j <;> norm_num [u, mercedesBenzMatrix_apply, EuclideanSpace.single] at h1
  · omega

end Table1Sharpness

end Papers.arxiv_2111_06880
