module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Feng, Biqian Feng, Yongpeng Wu, Li
   Shen, Wenjun Zhang, "MIMO Transmission Under Discrete Input Signal Constraints",
   arXiv:2106.15836 (v1), https://arxiv.org/abs/2106.15836. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Group.Integral

/-!
# MIMO Discrete-Input System Model, $M$-QAM Constellations, and Gaussian Channel Densities

This module formalizes Section II of `arXiv:2106.15836v1` (`ICCC210629.tex`):
1. Square $M$-QAM ($M = L^2$, with $L = \sqrt{M}$) symbol constellations built from the bipolar
   PAM alphabet $\chi = \{\pm 1, \pm 3, \dots, \pm(L - 1)\}$, together with symmetry, minimum
   and maximum symbol energy bounds $2 \le \|x\|^2 \le 2(L-1)^2$, and the uniform constellation
   average energy $\frac{1}{L^2}\sum_x \|x\|^2 = \frac{2(L^2 - 1)}{3}$.
2. The linear MIMO Gaussian channel model
   $\mathbf{y} = \mathbf{H}\mathbf{G}\mathbf{\Delta}\mathbf{x} + \mathbf{v}$ and its
   SVD-diagonalized equivalent model
   $\bar{\mathbf{y}} = \mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}\mathbf{x}
   + \mathbf{v}'$ under $\mathbf{U}_G = \mathbf{V}_H$ and
   $\bar{\mathbf{y}} = \mathbf{U}_H^H\mathbf{y}$.
3. Circularly symmetric complex Gaussian noise density $p(\mathbf{v})$, conditional channel
   transition density $p(\bar{\mathbf{y}} \mid \mathbf{x})$, marginal output density
   $p(\bar{\mathbf{y}})$, exact Gaussian normalization
   $\int p(\bar{\mathbf{y}} \mid \mathbf{x}) = 1$, unitary invariance of complex Gaussian density,
   and invariance of mutual information `InformationTheory.mutualInfoRV` under
   $\bar{\mathbf{y}} = \mathbf{U}_H^H\mathbf{y}$.

## Main declarations

* `pamPoint`, `qamSymbol`, `mimoSymbol`: 1D PAM points, 2D $M$-QAM symbols, and $N_t$-antenna
  constellation vectors.
* `two_le_normSq_qamSymbol`, `normSq_qamSymbol_le`, `avg_normSq_qamSymbol`: energy bounds and
  uniform constellation average energy $\frac{2(L^2 - 1)}{3}$.
* `mimoChannelOutput`, `equivChannelOutput`, `conjTranspose_mulVec_mimoChannelOutput`: original
  and SVD-equivalent MIMO channel models and their algebraic equivalence.
* `complexGaussianPDF`, `condChannelPDF`, `outputPDF`: complex Gaussian noise density,
  conditional channel transition density, and marginal output density.
* `integral_complexGaussianPDF`, `integral_condChannelPDF`, `complexGaussianPDF_unitary_mulVec`,
  `mutualInfoRV_unitary_left`: normalization of conditional densities and unitary invariance of
  mutual information.

## Source correspondence

* `\label{model_1}` (`ICCC210629.tex:100`): `mimoChannelOutput`.
* `\label{model_2}` (`ICCC210629.tex:107`): `equivChannelOutput`,
  `conjTranspose_mulVec_mimoChannelOutput`, `mutualInfoRV_unitary_left`.
* `\label{py}`, `\label{pv}` (`ICCC210629.tex:114-131`): `outputPDF`,
  `condChannelPDF`, `complexGaussianPDF`, `integral_condChannelPDF`.

## Formalization Notes

* In `\label{pyx}` (`ICCC210629.tex:119`), the exponent of $p(\bar{\mathbf{y}} \mid \mathbf{x})$
  is printed without its minus sign; `condChannelPDF` uses the normalized Gaussian exponent
  $-\|\bar{\mathbf{y}} - \mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}
  \mathbf{x}\|^2 / \sigma^2$ consistent with `\label{pv}` and `\label{I}`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate
open MeasureTheory InformationTheory

namespace Papers.arxiv_2106_15836

/-! ### 1. $M$-QAM Symbol Constellations and Energy Identities -/

section QAMConstellation

/-- The $k$-th point in the $L$-point bipolar PAM alphabet $\{-(L-1), -(L-3), \dots, L-1\}$,
indexed by `k : Fin L`. For even $L = \sqrt{M}$, this equals $\{\pm 1, \pm 3, \dots, \pm(L-1)\}$. -/
def pamPoint (L : ℕ) (k : Fin L) : ℝ :=
  2 * (k : ℝ) + 1 - (L : ℝ)

/-- Definitional expansion of `pamPoint`. -/
theorem pamPoint_def (L : ℕ) (k : Fin L) :
    pamPoint L k = 2 * (k : ℝ) + 1 - (L : ℝ) := rfl

/-- Reflecting the index `k ↦ k.rev` negates `pamPoint L k`. -/
@[simp]
theorem pamPoint_rev (L : ℕ) (k : Fin L) :
    pamPoint L k.rev = -pamPoint L k := by
  simp only [pamPoint_def, Fin.val_rev]
  have hk : (k : ℕ) + 1 ≤ L := k.isLt
  have hcast : ((L - (k + 1) : ℕ) : ℝ) = (L : ℝ) - ((k : ℝ) + 1) := by
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
  rw [hcast]
  ring

/-- Every point in the even-$L$ PAM alphabet has magnitude at least $1$. -/
theorem one_le_abs_pamPoint {L : ℕ} (hL : Even L) (k : Fin L) :
    1 ≤ |pamPoint L k| := by
  rcases hL with ⟨m, rfl⟩
  have hval : pamPoint (m + m) k = ((2 * (k : ℤ) + 1 - 2 * (m : ℤ) : ℤ) : ℝ) := by
    simp [pamPoint_def]
    ring
  rw [hval, ← Int.cast_abs]
  have habs : (1 : ℤ) ≤ |2 * (k : ℤ) + 1 - 2 * (m : ℤ)| := by
    rcases le_or_gt (2 * (m : ℤ)) (2 * (k : ℤ) + 1) with h | h
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg (by omega)]
      omega
  exact_mod_cast habs

/-- Every point in the $L$-PAM alphabet has magnitude at most $L - 1$. -/
theorem abs_pamPoint_le {L : ℕ} (k : Fin L) :
    |pamPoint L k| ≤ (L : ℝ) - 1 := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk1 : (k : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast k.isLt
  rw [pamPoint_def, abs_le]
  constructor <;> linarith

/-- The 2D square $M$-QAM constellation symbol ($M = L^2$) indexed by `(a, b) : Fin L × Fin L`. -/
def qamSymbol (L : ℕ) (s : Fin L × Fin L) : ℂ :=
  (pamPoint L s.1 : ℂ) + (pamPoint L s.2 : ℂ) * Complex.I

/-- Definitional expansion of `qamSymbol`. -/
theorem qamSymbol_def (L : ℕ) (s : Fin L × Fin L) :
    qamSymbol L s = (pamPoint L s.1 : ℂ) + (pamPoint L s.2 : ℂ) * Complex.I := rfl

/-- Real part of `qamSymbol`. -/
@[simp]
theorem qamSymbol_re (L : ℕ) (s : Fin L × Fin L) :
    (qamSymbol L s).re = pamPoint L s.1 := by
  simp [qamSymbol_def]

/-- Imaginary part of `qamSymbol`. -/
@[simp]
theorem qamSymbol_im (L : ℕ) (s : Fin L × Fin L) :
    (qamSymbol L s).im = pamPoint L s.2 := by
  simp [qamSymbol_def]

/-- Squared Euclidean norm `Complex.normSq` of a QAM symbol. -/
theorem normSq_qamSymbol (L : ℕ) (s : Fin L × Fin L) :
    Complex.normSq (qamSymbol L s) = pamPoint L s.1 ^ 2 + pamPoint L s.2 ^ 2 := by
  simp [Complex.normSq_apply, sq]

/-- Coordinate reflection negates `qamSymbol`. -/
@[simp]
theorem qamSymbol_rev (L : ℕ) (s : Fin L × Fin L) :
    qamSymbol L (s.1.rev, s.2.rev) = -qamSymbol L s := by
  apply Complex.ext <;> simp

/-- Coordinate reflection preserves the squared norm of `qamSymbol`. -/
theorem normSq_qamSymbol_rev (L : ℕ) (s : Fin L × Fin L) :
    Complex.normSq (qamSymbol L (s.1.rev, s.2.rev)) = Complex.normSq (qamSymbol L s) := by
  rw [qamSymbol_rev, Complex.normSq_neg]

/-- Minimum squared energy of a QAM symbol: for even $L$, $\|s\|^2 \ge 2$. -/
theorem two_le_normSq_qamSymbol {L : ℕ} (hL : Even L) (s : Fin L × Fin L) :
    2 ≤ Complex.normSq (qamSymbol L s) := by
  rw [normSq_qamSymbol]
  have h1 : (1 : ℝ) ≤ pamPoint L s.1 ^ 2 := by
    have := one_le_abs_pamPoint hL s.1
    nlinarith [sq_abs (pamPoint L s.1)]
  have h2 : (1 : ℝ) ≤ pamPoint L s.2 ^ 2 := by
    have := one_le_abs_pamPoint hL s.2
    nlinarith [sq_abs (pamPoint L s.2)]
  linarith

/-- Maximum squared energy of a QAM symbol: for $1 \le L$, $\|s\|^2 \le 2(L - 1)^2$. -/
theorem normSq_qamSymbol_le {L : ℕ} (hL : 1 ≤ L) (s : Fin L × Fin L) :
    Complex.normSq (qamSymbol L s) ≤ 2 * ((L : ℝ) - 1) ^ 2 := by
  rw [normSq_qamSymbol]
  have hnn : (0 : ℝ) ≤ (L : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have h1 : pamPoint L s.1 ^ 2 ≤ ((L : ℝ) - 1) ^ 2 := by
    have := abs_pamPoint_le s.1
    nlinarith [sq_abs (pamPoint L s.1), abs_nonneg (pamPoint L s.1)]
  have h2 : pamPoint L s.2 ^ 2 ≤ ((L : ℝ) - 1) ^ 2 := by
    have := abs_pamPoint_le s.2
    nlinarith [sq_abs (pamPoint L s.2), abs_nonneg (pamPoint L s.2)]
  linarith

/-- Uniform sum of squared PAM points: $\sum_{k=0}^{L-1} (2k + 1 - L)^2 = \frac{L(L^2 - 1)}{3}$. -/
theorem sum_pamPoint_sq (L : ℕ) :
    ∑ k : Fin L, pamPoint L k ^ 2 = (L : ℝ) * ((L : ℝ) ^ 2 - 1) / 3 := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ k : Fin n,
        pamPoint (n + 1) k.castSucc ^ 2 = (pamPoint n k - 1) ^ 2 := fun k ↦ by
      simp only [pamPoint_def, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hcast]
    have hsum_lin : ∑ k : Fin n, pamPoint n k = 0 := by
      let revPerm : Fin n ≃ Fin n :=
        { toFun := Fin.rev
          invFun := Fin.rev
          left_inv := Fin.rev_rev
          right_inv := Fin.rev_rev }
      have hrev := Equiv.sum_comp revPerm (fun k : Fin n ↦ pamPoint n k)
      change ∑ k : Fin n, pamPoint n k.rev = ∑ k : Fin n, pamPoint n k at hrev
      have hneg : ∑ k : Fin n, pamPoint n k.rev = -∑ k : Fin n, pamPoint n k := by
        simp [Finset.sum_neg_distrib]
      linarith
    have hlast : pamPoint (n + 1) (Fin.last n) ^ 2 = (n : ℝ) ^ 2 := by
      simp only [pamPoint_def, Fin.val_last, Nat.cast_add, Nat.cast_one]
      ring
    have hexp : ∑ k : Fin n, (pamPoint n k - 1) ^ 2 =
        (∑ k : Fin n, pamPoint n k ^ 2) - 2 * (∑ k : Fin n, pamPoint n k) + (n : ℝ) := by
      simp only [sub_sq, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, ih, hsum_lin, hlast]
    push_cast
    ring

/-- Uniform average energy of a 2D square $M$-QAM constellation ($M = L^2$):
$\frac{1}{L^2} \sum_{s} \|x_s\|^2 = \frac{2(L^2 - 1)}{3}$. -/
theorem avg_normSq_qamSymbol {L : ℕ} (hL : 0 < L) :
    (∑ s : Fin L × Fin L, Complex.normSq (qamSymbol L s)) / ((L : ℝ) ^ 2) =
      2 * ((L : ℝ) ^ 2 - 1) / 3 := by
  have hsum : ∑ s : Fin L × Fin L, Complex.normSq (qamSymbol L s) =
      2 * (L : ℝ) * (∑ k : Fin L, pamPoint L k ^ 2) := by
    simp_rw [normSq_qamSymbol]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  rw [hsum, sum_pamPoint_sq]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  field_simp [hL_ne]

/-- The $N_t$-antenna modulated symbol vector $\mathbf{x} = (x_1, \dots, x_{N_t})^T$
associated with a tuple of $M$-QAM constellation indices. -/
def mimoSymbol (L N_t : ℕ) (idx : Fin N_t → Fin L × Fin L) : Fin N_t → ℂ :=
  fun j ↦ qamSymbol L (idx j)

/-- Definitional expansion of `mimoSymbol`. -/
theorem mimoSymbol_def (L N_t : ℕ) (idx : Fin N_t → Fin L × Fin L) :
    mimoSymbol L N_t idx = fun j ↦ qamSymbol L (idx j) := rfl

/-- Entry evaluation of `mimoSymbol`. -/
@[simp]
theorem mimoSymbol_apply (L N_t : ℕ) (idx : Fin N_t → Fin L × Fin L) (j : Fin N_t) :
    mimoSymbol L N_t idx j = qamSymbol L (idx j) := rfl

end QAMConstellation

/-! ### 2. Original and SVD-Equivalent MIMO Channel Models -/

section ChannelModel

/-- Original MIMO Gaussian channel input-output relation (Eq. (1)):
$\mathbf{y} = \mathbf{H}\mathbf{G}\mathbf{\Delta}\mathbf{x} + \mathbf{v}$. -/
def mimoChannelOutput {N_r N_t : ℕ}
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (G Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (x : Fin N_t → ℂ) (v : Fin N_r → ℂ) : Fin N_r → ℂ :=
  H *ᵥ (G *ᵥ (Δ *ᵥ x)) + v

/-- Definitional expansion of `mimoChannelOutput`. -/
theorem mimoChannelOutput_def {N_r N_t : ℕ}
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (G Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (x : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    mimoChannelOutput H G Δ x v = H *ᵥ (G *ᵥ (Δ *ᵥ x)) + v := rfl

/-- SVD-diagonalized equivalent MIMO channel input-output relation (Eq. (2)):
$\bar{\mathbf{y}} = \mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}\mathbf{x}
+ \mathbf{v}$. -/
def equivChannelOutput {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (x : Fin N_t → ℂ) (v : Fin N_r → ℂ) : Fin N_r → ℂ :=
  Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ x))) + v

/-- Definitional expansion of `equivChannelOutput`. -/
theorem equivChannelOutput_def {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (x : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    equivChannelOutput Sigma_H Sigma_G Φ Δ x v =
      Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ x))) + v := rfl

/-- **SVD Channel Reduction (Eq. (2))**: when
$\mathbf{H} = \mathbf{U}_H \mathbf{\Sigma}_H \mathbf{V}_H^H$ and
$\mathbf{G} = \mathbf{V}_H \mathbf{\Sigma}_G \mathbf{\Phi}$ with unitary
$\mathbf{U}_H, \mathbf{V}_H$, multiplying $\mathbf{y}$ on the left by $\mathbf{U}_H^H$ yields
the parallelized channel model
$\bar{\mathbf{y}} = \mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}\mathbf{x}
+ \mathbf{U}_H^H\mathbf{v}$. -/
theorem conjTranspose_mulVec_mimoChannelOutput {N_r N_t : ℕ}
    (U_H : Matrix.unitaryGroup (Fin N_r) ℂ)
    (V_H : Matrix.unitaryGroup (Fin N_t) ℂ)
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (x : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    (U_H : Matrix (Fin N_r) (Fin N_r) ℂ)ᴴ *ᵥ
      mimoChannelOutput
        ((U_H : Matrix (Fin N_r) (Fin N_r) ℂ) * Sigma_H *
          (V_H : Matrix (Fin N_t) (Fin N_t) ℂ)ᴴ)
        ((V_H : Matrix (Fin N_t) (Fin N_t) ℂ) * Sigma_G * Φ)
        Δ x v =
      equivChannelOutput Sigma_H Sigma_G Φ Δ x
        ((U_H : Matrix (Fin N_r) (Fin N_r) ℂ)ᴴ *ᵥ v) := by
  have hU : (U_H : Matrix (Fin N_r) (Fin N_r) ℂ)ᴴ *
      (U_H : Matrix (Fin N_r) (Fin N_r) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U_H
  have hV : (V_H : Matrix (Fin N_t) (Fin N_t) ℂ)ᴴ *
      (V_H : Matrix (Fin N_t) (Fin N_t) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self V_H
  simp only [mimoChannelOutput_def, equivChannelOutput_def, Matrix.mulVec_add,
    Matrix.mulVec_mulVec]
  congr 1
  have hmat :
      (U_H : Matrix (Fin N_r) (Fin N_r) ℂ)ᴴ *
        (((U_H : Matrix (Fin N_r) (Fin N_r) ℂ) * Sigma_H *
            (V_H : Matrix (Fin N_t) (Fin N_t) ℂ)ᴴ) *
          ((V_H : Matrix (Fin N_t) (Fin N_t) ℂ) * Sigma_G * Φ * Δ)) =
      Sigma_H * (Sigma_G * (Φ * Δ)) := by
    calc (U_H : Matrix (Fin N_r) (Fin N_r) ℂ)ᴴ *
          (((U_H : Matrix (Fin N_r) (Fin N_r) ℂ) * Sigma_H *
              (V_H : Matrix (Fin N_t) (Fin N_t) ℂ)ᴴ) *
            ((V_H : Matrix (Fin N_t) (Fin N_t) ℂ) * Sigma_G * Φ * Δ))
        = ((U_H : Matrix (Fin N_r) (Fin N_r) ℂ)ᴴ *
            (U_H : Matrix (Fin N_r) (Fin N_r) ℂ)) *
            (Sigma_H * (((V_H : Matrix (Fin N_t) (Fin N_t) ℂ)ᴴ *
              (V_H : Matrix (Fin N_t) (Fin N_t) ℂ)) *
              (Sigma_G * (Φ * Δ)))) := by
          simp only [Matrix.mul_assoc]
      _ = Sigma_H * (Sigma_G * (Φ * Δ)) := by
          rw [hU, hV, Matrix.one_mul, Matrix.one_mul]
  rw [hmat]

end ChannelModel

/-! ### 3. Complex Gaussian Noise Density, Conditional Densities, and Mutual Information -/

section GaussianDensities

/-- Squared Euclidean norm $\|\mathbf{v}\|^2 = \sum_{j=1}^{N} |v_j|^2$ of a complex vector. -/
def vecNormSq {N : ℕ} (v : Fin N → ℂ) : ℝ :=
  ∑ j : Fin N, Complex.normSq (v j)

/-- Definitional expansion of `vecNormSq`. -/
theorem vecNormSq_def {N : ℕ} (v : Fin N → ℂ) :
    vecNormSq v = ∑ j : Fin N, Complex.normSq (v j) := rfl

/-- `vecNormSq` is always nonnegative. -/
theorem vecNormSq_nonneg {N : ℕ} (v : Fin N → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- `vecNormSq` of the zero vector is zero. -/
@[simp]
theorem vecNormSq_zero (N : ℕ) : vecNormSq (0 : Fin N → ℂ) = 0 := by
  simp [vecNormSq_def]

/-- `vecNormSq` is invariant under negation. -/
@[simp]
theorem vecNormSq_neg {N : ℕ} (v : Fin N → ℂ) : vecNormSq (-v) = vecNormSq v := by
  simp [vecNormSq_def]

/-- `vecNormSq` is invariant under left multiplication by any unitary matrix $U \in U(N)$. -/
theorem vecNormSq_unitary_mulVec {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (v : Fin N → ℂ) :
    vecNormSq ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) = vecNormSq v := by
  have hU : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U
  have hdot : ∀ w : Fin N → ℂ,
      (vecNormSq w : ℂ) = star w ⬝ᵥ w := fun w ↦ by
    simp only [vecNormSq_def, dotProduct, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul', Complex.ofReal_sum, ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [hdot, hdot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- Circularly symmetric complex Gaussian noise density $p(\mathbf{v}) =
\frac{1}{(\pi\sigma^2)^{N_r}} \exp\left(-\frac{\|\mathbf{v}\|^2}{\sigma^2}\right)$ (Eq. (6)). -/
noncomputable def complexGaussianPDF (N_r : ℕ) (σ : ℝ) (v : Fin N_r → ℂ) : ℝ :=
  (Real.pi * σ ^ 2)⁻¹ ^ N_r * Real.exp (-vecNormSq v / σ ^ 2)

/-- Definitional expansion of `complexGaussianPDF`. -/
theorem complexGaussianPDF_def (N_r : ℕ) (σ : ℝ) (v : Fin N_r → ℂ) :
    complexGaussianPDF N_r σ v =
      (Real.pi * σ ^ 2)⁻¹ ^ N_r * Real.exp (-vecNormSq v / σ ^ 2) := rfl

/-- `complexGaussianPDF` is strictly positive whenever $\sigma \ne 0$. -/
theorem complexGaussianPDF_pos (N_r : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (v : Fin N_r → ℂ) :
    0 < complexGaussianPDF N_r σ v := by
  have hpi : 0 < Real.pi * σ ^ 2 := by positivity
  rw [complexGaussianPDF_def]
  exact mul_pos (pow_pos (inv_pos.mpr hpi) N_r) (Real.exp_pos _)

/-- `complexGaussianPDF` is always nonnegative. -/
theorem complexGaussianPDF_nonneg (N_r : ℕ) (σ : ℝ) (v : Fin N_r → ℂ) :
    0 ≤ complexGaussianPDF N_r σ v := by
  rw [complexGaussianPDF_def]
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity)) N_r) (Real.exp_nonneg _)

/-- `complexGaussianPDF` is invariant under unitary transformations
$\mathbf{v} \mapsto \mathbf{U}\mathbf{v}$. -/
theorem complexGaussianPDF_unitary_mulVec {N_r : ℕ}
    (U : Matrix.unitaryGroup (Fin N_r) ℂ) (σ : ℝ) (v : Fin N_r → ℂ) :
    complexGaussianPDF N_r σ ((U : Matrix (Fin N_r) (Fin N_r) ℂ) *ᵥ v) =
      complexGaussianPDF N_r σ v := by
  simp only [complexGaussianPDF_def, vecNormSq_unitary_mulVec]

/-- 1D complex Gaussian integral:
$\int_{z \in \mathbb{C}} \exp(-|z|^2 / \sigma^2)\,dz = \pi \sigma^2$ for $\sigma \ne 0$. -/
theorem integral_complex_exp_neg_normSq {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ z : ℂ, Real.exp (-Complex.normSq z / σ ^ 2) = Real.pi * σ ^ 2 := by
  have hb : 0 < (1 / σ ^ 2 : ℝ) := by positivity
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hconv :
      (∫ z : ℂ, Real.exp (-Complex.normSq z / σ ^ 2)) =
      ∫ p : ℝ × ℝ, Real.exp (-(1 / σ ^ 2) * p.1 ^ 2) * Real.exp (-(1 / σ ^ 2) * p.2 ^ 2) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Complex.measurableEquivRealProd_apply, Complex.normSq_apply, sq]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hconv, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-(1 / σ ^ 2) * x ^ 2))
      (fun y : ℝ ↦ Real.exp (-(1 / σ ^ 2) * y ^ 2)),
    integral_gaussian]
  have hdiv : Real.pi / (1 / σ ^ 2) = Real.pi * σ ^ 2 := by field_simp [hσ]
  rw [hdiv, Real.mul_self_sqrt (by positivity)]

/-- Multivariate complex Gaussian PDF normalization:
$\int_{\mathbf{v} \in \mathbb{C}^{N_r}} p(\mathbf{v})\,d\mathbf{v} = 1$ for $\sigma \ne 0$. -/
theorem integral_complexGaussianPDF (N_r : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ v : Fin N_r → ℂ, complexGaussianPDF N_r σ v = 1 := by
  have hprod : ∀ v : Fin N_r → ℂ,
      complexGaussianPDF N_r σ v =
      (Real.pi * σ ^ 2)⁻¹ ^ N_r * ∏ j : Fin N_r, Real.exp (-Complex.normSq (v j) / σ ^ 2) :=
    fun v ↦ by
      simp only [complexGaussianPDF_def, vecNormSq_def, ← Real.exp_sum]
      congr 2
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  simp_rw [hprod]
  rw [integral_const_mul,
    integral_fintype_prod_volume_eq_pow (fun z : ℂ ↦ Real.exp (-Complex.normSq z / σ ^ 2)),
    Fintype.card_fin, integral_complex_exp_neg_normSq hσ]
  have hpi : Real.pi * σ ^ 2 ≠ 0 := by positivity
  rw [← mul_pow, inv_mul_cancel₀ hpi, one_pow]

/-- Conditional channel transition density $p(\bar{\mathbf{y}} \mid \mathbf{x})$ (Eq. (4) with
normalized negative Gaussian exponent):
$p(\bar{\mathbf{y}} \mid \mathbf{x}) = \frac{1}{(\pi\sigma^2)^{N_r}}
\exp\left(-\frac{\|\bar{\mathbf{y}} - \mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}
\mathbf{\Delta}\mathbf{x}\|^2}{\sigma^2}\right)$. -/
noncomputable def condChannelPDF {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x : Fin N_t → ℂ) (y : Fin N_r → ℂ) : ℝ :=
  complexGaussianPDF N_r σ (y - Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ x))))

/-- Definitional expansion of `condChannelPDF`. -/
theorem condChannelPDF_def {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x : Fin N_t → ℂ) (y : Fin N_r → ℂ) :
    condChannelPDF Sigma_H Sigma_G Φ Δ σ x y =
      complexGaussianPDF N_r σ (y - Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ x)))) := rfl

/-- Normalization of the conditional channel transition density:
$\int_{\bar{\mathbf{y}} \in \mathbb{C}^{N_r}} p(\bar{\mathbf{y}} \mid \mathbf{x})\,
d\bar{\mathbf{y}} = 1$. -/
theorem integral_condChannelPDF {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (x : Fin N_t → ℂ) :
    ∫ y : Fin N_r → ℂ, condChannelPDF Sigma_H Sigma_G Φ Δ σ x y = 1 := by
  simp only [condChannelPDF_def]
  rw [integral_sub_right_eq_self (fun v ↦ complexGaussianPDF N_r σ v)
    (Sigma_H *ᵥ (Sigma_G *ᵥ (Φ *ᵥ (Δ *ᵥ x))))]
  exact integral_complexGaussianPDF N_r hσ

/-- Marginal channel output density $p(\bar{\mathbf{y}}) = \sum_i p(\mathbf{x}_i)\,
p(\bar{\mathbf{y}} \mid \mathbf{x}_i)$ (Eq. (3)). -/
noncomputable def outputPDF {L N_r N_t : ℕ}
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (y : Fin N_r → ℂ) : ℝ :=
  ∑ idx : Fin N_t → Fin L × Fin L,
    (p idx).toReal * condChannelPDF Sigma_H Sigma_G Φ Δ σ (mimoSymbol L N_t idx) y

/-- Definitional expansion of `outputPDF`. -/
theorem outputPDF_def {L N_r N_t : ℕ}
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (y : Fin N_r → ℂ) :
    outputPDF p Sigma_H Sigma_G Φ Δ σ y =
      ∑ idx : Fin N_t → Fin L × Fin L,
        (p idx).toReal * condChannelPDF Sigma_H Sigma_G Φ Δ σ (mimoSymbol L N_t idx) y := rfl

/-- **Invariance of mutual information under unitary receiver rotation** ($\bar{\mathbf{y}} =
\mathbf{U}_H^H\mathbf{y}$, Section II): for any random input $X$ and received output $Y$,
$\mathcal{I}(X; \mathbf{U}_H^H Y) = \mathcal{I}(X; Y)$. -/
theorem mutualInfoRV_unitary_left {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {N_r : ℕ}
    (U_H : Matrix.unitaryGroup (Fin N_r) ℂ)
    {X : Ω → α} {Y : Ω → Fin N_r → ℂ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X (fun ω ↦ (U_H : Matrix (Fin N_r) (Fin N_r) ℂ)ᴴ *ᵥ Y ω) P =
      mutualInfoRV X Y P := by
  let U := (U_H : Matrix (Fin N_r) (Fin N_r) ℂ)
  have hU_UH : U * Uᴴ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U_H.property
  let f : (Fin N_r → ℂ) → (Fin N_r → ℂ) := fun y ↦ Uᴴ *ᵥ y
  let g : (Fin N_r → ℂ) → (Fin N_r → ℂ) := fun y ↦ U *ᵥ y
  have hf_meas : Measurable f := by
    fun_prop
  have hg_meas : Measurable g := by
    fun_prop
  have hgf : ∀ y, g (f y) = y := fun y ↦ by
    simp [f, g, Matrix.mulVec_mulVec, hU_UH]
  refine le_antisymm ?_ ?_
  · exact mutualInfoRV_comp_le hX hY measurable_id hf_meas
  · have hY' : AEMeasurable (fun ω ↦ f (Y ω)) P := hf_meas.comp_aemeasurable hY
    have hle := mutualInfoRV_comp_le hX hY' measurable_id hg_meas
    simpa only [Function.comp_def, id_eq, hgf] using hle

end GaussianDensities

end Papers.arxiv_2106_15836
