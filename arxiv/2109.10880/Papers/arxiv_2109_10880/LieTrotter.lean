module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.TProdNorms

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-!
# Lie–Trotter Product Formula for T-Product Tensors and Continuous Power Limit

Formalizes the Lie–Trotter product formula for bounded T-product tensors and the continuous
`θ → 0⁺` product-power limit for T-positive definite (TPD) tensors:

1. **Normed-algebra Lie–Trotter formula**: `O(1 / n^2)` Cauchy-product exponential remainder
   estimate (`m = 2`), telescoping noncommutative power difference bound, and `Fin r` inductive
   product-of-exponentials convergence in any complete normed `ℝ`-algebra `𝔸` with `‖(1 : 𝔸)‖ ≤ 1`.
2. **T-product Lie–Trotter formula**:
   `L2Operator` norm, Frobenius norm, and `Tensor3D` convergence of
   `tPow ((List.ofFn fun k ↦ tExp (((n : ℝ)⁻¹ : 𝕜) • L k)).foldl tProd tIdentity) n` to
   `tExp (∑ k, L k)` over any `[RCLike 𝕜]`.
3. **Continuous `θ → 0⁺` product-power limit**: for TPD tensors `C i`,
   convergence of `tRpow (tAbs ((List.ofFn fun i ↦ tRpow (C i) θ).foldl tProd tIdentity)) θ⁻¹`
   to `tExp (∑ i, tLog (C i))` as `θ → 0⁺` in `bcirc` `L2Operator` norm, `Tensor3D`, and `tEigVec`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Asymptotics Filter Matrix Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2109_10880

/-! ### 1. Lie–Trotter Product Formula in Complete Normed `ℝ`-Algebras -/

section NormedAlgebraLieTrotter

attribute [local instance] TauCeti.normedAlgebraRatOfReal

private lemma norm_pow_le_of_norm_one_le {𝔸 : Type*} [NormedRing 𝔸]
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) : ∀ k : ℕ, ‖x ^ k‖ ≤ ‖x‖ ^ k
  | 0 => by simpa only [pow_zero] using h1
  | k + 1 => norm_pow_le' x k.succ_pos

private lemma norm_exp_inv_smul_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) (n : ℕ) :
    ‖NormedSpace.exp ((n : ℝ)⁻¹ • x)‖ ≤ Real.exp ((n : ℝ)⁻¹ * ‖x‖) := by
  refine (TauCeti.norm_exp_smul_le h1 x (n : ℝ)⁻¹).trans_eq ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_comm]

private lemma exp_nsmul_inv_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (x : 𝔸) {n : ℕ} (hn : 1 ≤ n) : (NormedSpace.exp ((n : ℝ)⁻¹ • x)) ^ n = NormedSpace.exp x := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, mul_inv_cancel₀ hn0,
    one_smul]

private lemma exp_eq_one_add_add_tsum_succ_succ {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) :
    NormedSpace.exp x = 1 + x + ∑' k : ℕ, (((k + 2)! : ℝ)⁻¹) • x ^ (k + 2) := by
  have hhas := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have hsplit := (hhas.summable.sum_add_tsum_nat_add 2).symm
  rw [hhas.tsum_eq] at hsplit
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one] using hsplit

private lemma tsum_succ_succ_norm_exp_le {a : ℝ} (ha : 0 ≤ a) :
    ∑' k : ℕ, (((k + 2)! : ℝ)⁻¹) * a ^ (k + 2) ≤ Real.exp a := by
  have hhas : HasSum (fun k : ℕ ↦ ((k ! : ℝ)⁻¹) * a ^ k) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a
  have hsplit := hhas.summable.sum_add_tsum_nat_add 2
  rw [hhas.tsum_eq] at hsplit
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_zero, pow_one] at hsplit
  linarith

private lemma norm_exp_smul_add_sub_mul_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (A B : 𝔸) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖NormedSpace.exp (t • (A + B)) - NormedSpace.exp (t • A) * NormedSpace.exp (t • B)‖ ≤
      2 * Real.exp (‖A‖ + ‖B‖) * t ^ 2 := by
  let fA : ℕ → 𝔸 := fun i ↦ ((i ! : ℝ)⁻¹) • (t • A) ^ i
  let fB : ℕ → 𝔸 := fun j ↦ ((j ! : ℝ)⁻¹) • (t • B) ^ j
  let h : ℕ → 𝔸 := fun l ↦ ∑ kl ∈ Finset.antidiagonal l, fA kl.1 * fB kl.2
  have hfA : Summable fun i ↦ ‖fA i‖ := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (t • A)
  have hfB : Summable fun j ↦ ‖fB j‖ := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (t • B)
  have hh_sum : Summable h := (summable_norm_sum_mul_antidiagonal_of_summable_norm hfA hfB).of_norm
  have hmul : NormedSpace.exp (t • A) * NormedSpace.exp (t • B) = ∑' l : ℕ, h l := by
    rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).tsum_eq,
      ← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfA hfB
  have hh_split : ∑' l : ℕ, h l = 1 + (t • A + t • B) + ∑' k : ℕ, h (k + 2) := by
    have h0 : h 0 = 1 := by simp [h, fA, fB]
    have h1' : h 1 = t • A + t • B := by
      simp only [h, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_cons, Finset.map_singleton, Finset.sum_singleton, fA, fB]
      simp [Nat.factorial_zero, Nat.factorial_one, add_comm]
    simpa [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1'] using
      (hh_sum.sum_add_tsum_nat_add 2).symm
  have hdiff : NormedSpace.exp (t • (A + B)) -
      NormedSpace.exp (t • A) * NormedSpace.exp (t • B) =
      (∑' k : ℕ, (((k + 2)! : ℝ)⁻¹) • (t • (A + B)) ^ (k + 2)) - ∑' k : ℕ, h (k + 2) := by
    rw [exp_eq_one_add_add_tsum_succ_succ, smul_add, hmul, hh_split]; abel
  have hexp_ab : HasSum (fun k : ℕ ↦ ((k ! : ℝ)⁻¹) * (‖A‖ + ‖B‖) ^ k)
      (Real.exp (‖A‖ + ‖B‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖A‖ + ‖B‖)
  have hhas_dom : HasSum (fun k : ℕ ↦ t ^ 2 * ((((k + 2)! : ℝ)⁻¹) * (‖A‖ + ‖B‖) ^ (k + 2)))
      (t ^ 2 * ∑' k : ℕ, (((k + 2)! : ℝ)⁻¹) * (‖A‖ + ‖B‖) ^ (k + 2)) :=
    (hexp_ab.summable.comp_injective (add_left_injective 2)).hasSum.mul_left (t ^ 2)
  have hbound := tsum_succ_succ_norm_exp_le (add_nonneg (norm_nonneg A) (norm_nonneg B))
  have ht_pow : ∀ k : ℕ, t ^ (k + 2) ≤ t ^ 2 := fun k ↦ by
    rw [add_comm, pow_add]; exact mul_le_of_le_one_right (sq_nonneg t) (pow_le_one₀ ht0 ht1)
  have hnorm1 : ‖∑' k : ℕ, (((k + 2)! : ℝ)⁻¹) • (t • (A + B)) ^ (k + 2)‖ ≤
      t ^ 2 * Real.exp (‖A‖ + ‖B‖) := by
    refine (tsum_of_norm_bounded hhas_dom fun k ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hbound (sq_nonneg t))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), smul_pow,
      norm_smul, Real.norm_of_nonneg (pow_nonneg ht0 _)]
    have hpow := (norm_pow_le' (A + B) (Nat.succ_pos (k + 1))).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) (k + 2))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (ht_pow k) hpow (norm_nonneg _)
      (sq_nonneg t)) (by positivity)).trans_eq (by ring)
  have hnorm2 : ‖∑' k : ℕ, h (k + 2)‖ ≤ t ^ 2 * Real.exp (‖A‖ + ‖B‖) := by
    refine (tsum_of_norm_bounded hhas_dom fun k ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hbound (sq_nonneg t))
    have hsum_anti : ∑ kl ∈ Finset.antidiagonal (k + 2),
        ((kl.1 ! : ℝ)⁻¹ * ‖A‖ ^ kl.1) * ((kl.2 ! : ℝ)⁻¹ * ‖B‖ ^ kl.2) =
        (((k + 2)! : ℝ)⁻¹) * (‖A‖ + ‖B‖) ^ (k + 2) := by
      rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((k + 2 - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : ((k + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac := Nat.cast_choose (K := ℝ) hik
      dsimp only
      calc ((i ! : ℝ)⁻¹ * ‖A‖ ^ i) * (((k + 2 - i)! : ℝ)⁻¹ * ‖B‖ ^ (k + 2 - i))
          = ((i ! : ℝ)⁻¹ * ((k + 2 - i)! : ℝ)⁻¹) * (‖A‖ ^ i * ‖B‖ ^ (k + 2 - i)) := by ring
        _ = (((k + 2)! : ℝ)⁻¹ * ((k + 2).choose i : ℝ)) * (‖A‖ ^ i * ‖B‖ ^ (k + 2 - i)) := by
            rw [hfac]; field_simp
        _ = ((k + 2)! : ℝ)⁻¹ * (‖A‖ ^ i * ‖B‖ ^ (k + 2 - i) * ((k + 2).choose i : ℝ)) := by ring
    have hterm : ‖h (k + 2)‖ ≤ t ^ (k + 2) * (((k + 2)! : ℝ)⁻¹ * (‖A‖ + ‖B‖) ^ (k + 2)) := by
      rw [← hsum_anti, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl hkl ↦ ?_)
      have hA_le : ‖fA kl.1‖ ≤ (kl.1 ! : ℝ)⁻¹ * (t ^ kl.1 * ‖A‖ ^ kl.1) := by
        simp only [fA, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          smul_pow, Real.norm_of_nonneg (pow_nonneg ht0 _)]
        gcongr; exact norm_pow_le_of_norm_one_le h1 A kl.1
      have hB_le : ‖fB kl.2‖ ≤ (kl.2 ! : ℝ)⁻¹ * (t ^ kl.2 * ‖B‖ ^ kl.2) := by
        simp only [fB, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          smul_pow, Real.norm_of_nonneg (pow_nonneg ht0 _)]
        gcongr; exact norm_pow_le_of_norm_one_le h1 B kl.2
      refine (norm_mul_le _ _).trans ((mul_le_mul hA_le hB_le (norm_nonneg _)
        (by positivity)).trans_eq ?_)
      rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
    exact hterm.trans (mul_le_mul_of_nonneg_right (ht_pow k) (by positivity))
  rw [hdiff]
  calc ‖(∑' k : ℕ, (((k + 2)! : ℝ)⁻¹) • (t • (A + B)) ^ (k + 2)) - ∑' k : ℕ, h (k + 2)‖
      ≤ ‖∑' k : ℕ, (((k + 2)! : ℝ)⁻¹) • (t • (A + B)) ^ (k + 2)‖ + ‖∑' k : ℕ, h (k + 2)‖ :=
        norm_sub_le _ _
    _ ≤ 2 * Real.exp (‖A‖ + ‖B‖) * t ^ 2 := by linarith

/-- Single-step `O(1 / n^2)` Cauchy-product exponential remainder estimate for `m = 2`: in any
complete normed `ℝ`-algebra `𝔸`
with `‖(1 : 𝔸)‖ ≤ 1`, `‖exp ((n : ℝ)⁻¹ • (A + B)) - exp ((n : ℝ)⁻¹ • A) * exp ((n : ℝ)⁻¹ • B)‖ ≤
2 * Real.exp (‖A‖ + ‖B‖) / (n : ℝ) ^ 2` for every `n ≥ 1`. -/
theorem norm_exp_add_sub_exp_mul_exp_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (A B : 𝔸) {n : ℕ} (hn : 1 ≤ n) :
    ‖NormedSpace.exp ((n : ℝ)⁻¹ • (A + B)) -
        NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)‖ ≤
      2 * Real.exp (‖A‖ + ‖B‖) / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hn1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  simpa only [inv_pow, div_eq_mul_inv] using norm_exp_smul_add_sub_mul_le h1 A B hn0 hn1

private lemma norm_pow_sub_pow_le_of_le {𝔸 : Type*} [NormedRing 𝔸] {C D : 𝔸} {M : ℝ}
    (hC : ‖C‖ ≤ M) (hD : ‖D‖ ≤ M) : ∀ n : ℕ, ‖C ^ n - D ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖C - D‖
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := norm_pow_sub_pow_le_of_le hC hD (k + 1)
    have hM0 : 0 ≤ M := (norm_nonneg C).trans hC
    have hid : C ^ (k + 2) - D ^ (k + 2) =
        C * (C ^ (k + 1) - D ^ (k + 1)) + (C - D) * D ^ (k + 1) := by
      simp only [pow_succ', mul_sub, sub_mul]; abel
    have hDpow : ‖D ^ (k + 1)‖ ≤ M ^ (k + 1) :=
      (norm_pow_le' D k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg D) hD (k + 1))
    rw [hid]
    calc ‖C * (C ^ (k + 1) - D ^ (k + 1)) + (C - D) * D ^ (k + 1)‖
        ≤ ‖C‖ * ‖C ^ (k + 1) - D ^ (k + 1)‖ + ‖C - D‖ * ‖D ^ (k + 1)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M * (((k + 1 : ℕ) : ℝ) * M ^ k * ‖C - D‖) + ‖C - D‖ * M ^ (k + 1) := by
          gcongr; simpa only [Nat.add_sub_cancel] using ih
      _ = ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * ‖C - D‖ := by push_cast; rw [pow_succ]; ring

/-- Telescoping noncommutative power-difference bound in terms of `max ‖C‖ ‖D‖`. -/
theorem norm_pow_sub_pow_le {𝔸 : Type*} [NormedRing 𝔸] (C D : 𝔸) (n : ℕ) :
    ‖C ^ n - D ^ n‖ ≤ (n : ℝ) * (max ‖C‖ ‖D‖) ^ (n - 1) * ‖C - D‖ :=
  norm_pow_sub_pow_le_of_le (le_max_left _ _) (le_max_right _ _) n

private lemma norm_pow_exp_inv_sub_exp_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {X S : 𝔸} {a E : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    (hX : ‖X‖ ≤ Real.exp ((n : ℝ)⁻¹ * a))
    (hY : ‖NormedSpace.exp ((n : ℝ)⁻¹ • S)‖ ≤ Real.exp ((n : ℝ)⁻¹ * a))
    (hdiff : ‖X - NormedSpace.exp ((n : ℝ)⁻¹ • S)‖ ≤ E / (n : ℝ) ^ 2) :
    ‖X ^ n - NormedSpace.exp S‖ ≤ Real.exp a * E / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hMpow : (Real.exp ((n : ℝ)⁻¹ * a)) ^ (n - 1) ≤ Real.exp a := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hle1 : ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hn_pos]; exact Nat.cast_le.mpr (Nat.sub_le n 1)
    calc ((n - 1 : ℕ) : ℝ) * ((n : ℝ)⁻¹ * a) = (((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) * a := by ring
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right hle1 ha
      _ = a := one_mul a
  rw [← exp_nsmul_inv_smul S hn]
  calc ‖X ^ n - (NormedSpace.exp ((n : ℝ)⁻¹ • S)) ^ n‖
      ≤ (n : ℝ) * (Real.exp ((n : ℝ)⁻¹ * a)) ^ (n - 1) * ‖X - NormedSpace.exp ((n : ℝ)⁻¹ • S)‖ :=
        norm_pow_sub_pow_le_of_le hX hY n
    _ ≤ (n : ℝ) * Real.exp a * (E / (n : ℝ) ^ 2) := by gcongr
    _ = Real.exp a * E / (n : ℝ) := by
        rw [sq, div_eq_mul_inv, mul_inv]
        calc (n : ℝ) * Real.exp a * (E * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹))
            = Real.exp a * E * ((n : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ := by ring
          _ = Real.exp a * E / (n : ℝ) := by
              rw [mul_inv_cancel₀ hn_pos.ne', mul_one, div_eq_mul_inv]

/-- Quantitative `O(1 / n)` Lie–Trotter error bound for two elements in a complete normed
`ℝ`-algebra (`m = 2`):
`‖exp (A + B) - (exp ((n : ℝ)⁻¹ • A) * exp ((n : ℝ)⁻¹ • B)) ^ n‖ ≤
2 * Real.exp (2 * ‖A‖ + 2 * ‖B‖) / (n : ℝ)` for every `n ≥ 1`. -/
theorem norm_exp_add_sub_mul_pow_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (A B : 𝔸) {n : ℕ} (hn : 1 ≤ n) :
    ‖NormedSpace.exp (A + B) -
        (NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)) ^ n‖ ≤
      2 * Real.exp (2 * ‖A‖ + 2 * ‖B‖) / (n : ℝ) := by
  have hY : ‖NormedSpace.exp ((n : ℝ)⁻¹ • (A + B))‖ ≤ Real.exp ((n : ℝ)⁻¹ * (‖A‖ + ‖B‖)) :=
    (norm_exp_inv_smul_le h1 (A + B) n).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (norm_add_le A B) (inv_nonneg.mpr (Nat.cast_nonneg n))))
  have hX : ‖NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)‖ ≤
      Real.exp ((n : ℝ)⁻¹ * (‖A‖ + ‖B‖)) :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_exp_inv_smul_le h1 A n)
      (norm_exp_inv_smul_le h1 B n) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, ← mul_add]))
  have hdiff : ‖NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B) -
      NormedSpace.exp ((n : ℝ)⁻¹ • (A + B))‖ ≤ 2 * Real.exp (‖A‖ + ‖B‖) / (n : ℝ) ^ 2 := by
    rw [norm_sub_rev]; exact norm_exp_add_sub_exp_mul_exp_le h1 A B hn
  have hle := norm_pow_exp_inv_sub_exp_le
    (add_nonneg (norm_nonneg A) (norm_nonneg B)) hn hX hY hdiff
  have h2e : Real.exp (‖A‖ + ‖B‖) * (2 * Real.exp (‖A‖ + ‖B‖)) =
      2 * Real.exp (2 * ‖A‖ + 2 * ‖B‖) := by
    rw [mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [norm_sub_rev]
  exact hle.trans_eq (by rw [h2e])

/-- Two-factor Lie–Trotter product formula in any complete normed `ℝ`-algebra `𝔸` with
`‖(1 : 𝔸)‖ ≤ 1`. -/
theorem tendsto_exp_mul_exp_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) (A B : 𝔸) :
    Tendsto (fun n : ℕ ↦ (NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)) ^ n)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [norm_sub_rev]; exact norm_exp_add_sub_mul_pow_le h1 A B hn⟩)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ 2 * Real.exp (2 * ‖A‖ + 2 * ‖B‖) / (n : ℝ)) atTop (𝓝 0))

/-- Exponential norm bound for finite ordered products in a complete normed `ℝ`-algebra `𝔸` with
`‖(1 : 𝔸)‖ ≤ 1`. -/
theorem norm_prod_exp_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) : ∀ {r : ℕ} (L : Fin r → 𝔸) {n : ℕ}, 1 ≤ n →
      ‖(List.ofFn fun k : Fin r ↦ NormedSpace.exp ((n : ℝ)⁻¹ • L k)).prod‖ ≤
        Real.exp ((n : ℝ)⁻¹ * ∑ k : Fin r, ‖L k‖)
  | 0, _, _, _ => by simpa using h1
  | r + 1, L, n, hn => by
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, mul_add, Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_exp_inv_smul_le h1 (L 0) n)
      (norm_prod_exp_le h1 (fun k : Fin r ↦ L k.succ) hn) (norm_nonneg _) (Real.exp_pos _).le)

/-- Inductive `O(1 / n^2)` single-step error estimate for arbitrary finite products of exponentials
in a complete normed `ℝ`-algebra `𝔸` with `‖(1 : 𝔸)‖ ≤ 1`. -/
theorem exists_norm_prod_exp_sub_exp_sum_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) :
    ∀ {r : ℕ} (L : Fin r → 𝔸), ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n →
      ‖(List.ofFn fun k : Fin r ↦ NormedSpace.exp ((n : ℝ)⁻¹ • L k)).prod -
          NormedSpace.exp ((n : ℝ)⁻¹ • ∑ k : Fin r, L k)‖ ≤ C / (n : ℝ) ^ 2
  | 0, _ => ⟨0, le_rfl, fun n _ ↦ by simp⟩
  | r + 1, L => by
    obtain ⟨Cr, hCr0, hCr⟩ := exists_norm_prod_exp_sub_exp_sum_le h1 (fun k : Fin r ↦ L k.succ)
    let S : 𝔸 := ∑ k : Fin r, L k.succ
    refine ⟨Real.exp ‖L 0‖ * Cr + 2 * Real.exp (‖L 0‖ + ‖S‖), by positivity, fun n hn ↦ ?_⟩
    let E0 := NormedSpace.exp ((n : ℝ)⁻¹ • L 0)
    let Pr := (List.ofFn fun k : Fin r ↦ NormedSpace.exp ((n : ℝ)⁻¹ • L k.succ)).prod
    let ES := NormedSpace.exp ((n : ℝ)⁻¹ • S)
    have hE0_le : ‖E0‖ ≤ Real.exp ‖L 0‖ := (norm_exp_inv_smul_le h1 (L 0) n).trans
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hn))))
    have hsplit : (List.ofFn fun k : Fin (r + 1) ↦ NormedSpace.exp ((n : ℝ)⁻¹ • L k)).prod -
        NormedSpace.exp ((n : ℝ)⁻¹ • ∑ k : Fin (r + 1), L k) =
        E0 * (Pr - ES) - (NormedSpace.exp ((n : ℝ)⁻¹ • (L 0 + S)) - E0 * ES) := by
      rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]; dsimp only [E0, Pr, ES, S]
      rw [mul_sub]; abel
    have h2 := norm_exp_add_sub_exp_mul_exp_le h1 (L 0) S hn
    rw [hsplit]
    calc ‖E0 * (Pr - ES) - (NormedSpace.exp ((n : ℝ)⁻¹ • (L 0 + S)) - E0 * ES)‖
        ≤ ‖E0‖ * ‖Pr - ES‖ + ‖NormedSpace.exp ((n : ℝ)⁻¹ • (L 0 + S)) - E0 * ES‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ Real.exp ‖L 0‖ * (Cr / (n : ℝ) ^ 2) + 2 * Real.exp (‖L 0‖ + ‖S‖) / (n : ℝ) ^ 2 := by
          gcongr; exact hCr n hn
      _ = (Real.exp ‖L 0‖ * Cr + 2 * Real.exp (‖L 0‖ + ‖S‖)) / (n : ℝ) ^ 2 := by ring

/-- Arbitrary finite-product Lie–Trotter formula in a complete normed `ℝ`-algebra `𝔸` with
`‖(1 : 𝔸)‖ ≤ 1`. -/
theorem tendsto_prod_exp_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) {r : ℕ} (L : Fin r → 𝔸) :
    Tendsto (fun n : ℕ ↦
        (List.ofFn fun k : Fin r ↦ NormedSpace.exp ((n : ℝ)⁻¹ • L k)).prod ^ n)
      atTop (𝓝 (NormedSpace.exp (∑ k : Fin r, L k))) := by
  obtain ⟨C, _, hC⟩ := exists_norm_prod_exp_sub_exp_sum_le h1 L
  let K : ℝ := Real.exp (∑ k : Fin r, ‖L k‖) * C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ K / n) _ _)
  have hY : ‖NormedSpace.exp ((n : ℝ)⁻¹ • ∑ k : Fin r, L k)‖ ≤
      Real.exp ((n : ℝ)⁻¹ * ∑ k : Fin r, ‖L k‖) :=
    (norm_exp_inv_smul_le h1 _ n).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))))
  exact norm_pow_exp_inv_sub_exp_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hn
    (norm_prod_exp_le h1 L hn) hY (hC n hn)

end NormedAlgebraLieTrotter

/-! ### 2. Lie–Trotter Product Formula for T-Product Tensors -/

section TensorLieTrotter

private lemma bcirc_foldl_tProd {p d : ℕ} {R : Type*} [CommRing R]
    (l : List (Tensor3D (Fin d) (Fin d) p R)) (acc : Tensor3D (Fin d) (Fin d) p R) :
    bcirc (l.foldl tProd acc) = bcirc acc * (l.map bcirc).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, bcirc_tProd,
      Matrix.mul_assoc]

private lemma bcirc_sum {p d : ℕ} {R : Type*} [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Tensor3D (Fin d) (Fin d) p R) :
    bcirc (∑ i ∈ s, f i) = ∑ i ∈ s, bcirc (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma bcirc_tPow_foldl_tExp {p d r : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (L : Fin r → Tensor3D (Fin d) (Fin d) p 𝕜) (n : ℕ) :
    bcirc (tPow ((List.ofFn fun k : Fin r ↦
        tExp (((n : ℝ)⁻¹ : 𝕜) • L k)).foldl tProd tIdentity) n) =
      (List.ofFn fun k : Fin r ↦ NormedSpace.exp ((n : ℝ)⁻¹ • bcirc (L k))).prod ^ n := by
  rw [bcirc_tPow, bcirc_foldl_tProd, bcirc_tIdentity, Matrix.one_mul, List.map_ofFn]
  congr 2; refine congrArg List.ofFn (funext fun k ↦ ?_)
  rw [Function.comp_apply, bcirc_tExp, bcirc_smul]
  congr 1; ext i j; simp [RCLike.real_smul_eq_coe_mul]

section L2OpLieTrotter
open scoped Matrix.Norms.L2Operator

/-- `L2Operator`-norm Lie–Trotter product formula for T-product tensors. -/
theorem tendsto_l2_opNorm_bcirc_tPow_prod_tExp {p d r : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (L : Fin r → Tensor3D (Fin d) (Fin d) p 𝕜) :
    Tendsto (fun n : ℕ ↦
        ‖bcirc (tPow ((List.ofFn fun k : Fin r ↦ tExp (((n : ℝ)⁻¹ : 𝕜) • L k)).foldl
          tProd tIdentity) n - tExp (∑ k : Fin r, L k))‖) atTop (𝓝 0) := by
  let : NormedAlgebra ℝ (Matrix (Fin p × Fin d) (Fin p × Fin d) 𝕜) :=
    Matrix.l2OpNormedAlgebraReal
  have ht := tendsto_prod_exp_pow (Matrix.l2_opNorm_one_le (𝕜 := 𝕜) (n := Fin p × Fin d))
    (fun k : Fin r ↦ bcirc (L k))
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht
  refine ht.congr fun n ↦ ?_
  rw [bcirc_sub, bcirc_tPow_foldl_tExp, bcirc_tExp, bcirc_sum]

end L2OpLieTrotter

section FrobeniusLieTrotter
open scoped Matrix.Norms.Frobenius

/-- Frobenius-norm Lie–Trotter product formula for T-product tensors. -/
theorem tendsto_frobenius_bcirc_tPow_prod_tExp {p d r : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (L : Fin r → Tensor3D (Fin d) (Fin d) p 𝕜) :
    Tendsto (fun n : ℕ ↦
        ‖bcirc (tPow ((List.ofFn fun k : Fin r ↦ tExp (((n : ℝ)⁻¹ : 𝕜) • L k)).foldl
          tProd tIdentity) n - tExp (∑ k : Fin r, L k))‖) atTop (𝓝 0) := by
  have hmul := (tendsto_l2_opNorm_bcirc_tPow_prod_tExp L).const_mul
    (Real.sqrt (Fintype.card (Fin p × Fin d) : ℝ))
  rw [mul_zero] at hmul
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun _ ↦ Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm _) hmul

end FrobeniusLieTrotter

/-- Lie–Trotter product formula for T-product tensors:
for any finite sequence `L : Fin r → Tensor3D (Fin d) (Fin d) p 𝕜`,
`tPow ((List.ofFn fun k ↦ tExp (((n : ℝ)⁻¹ : 𝕜) • L k)).foldl tProd tIdentity) n` converges to
`tExp (∑ k : Fin r, L k)` as `n → ∞`. -/
theorem tProd_lieTrotter {p d r : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (L : Fin r → Tensor3D (Fin d) (Fin d) p 𝕜) :
    Tendsto (fun n : ℕ ↦
        tPow ((List.ofFn fun k : Fin r ↦ tExp (((n : ℝ)⁻¹ : 𝕜) • L k)).foldl tProd tIdentity) n)
      atTop (𝓝 (tExp (∑ k : Fin r, L k))) := by
  open scoped Matrix.Norms.L2Operator in
  have hop := tendsto_l2_opNorm_bcirc_tPow_prod_tExp L
  refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hop
  simpa only [bcirc_sub, Matrix.sub_apply, Pi.sub_apply, bcirc_apply, sub_zero] using
    Matrix.norm_apply_le_l2_opNorm (bcirc (tPow ((List.ofFn fun k : Fin r ↦
      tExp (((n : ℝ)⁻¹ : 𝕜) • L k)).foldl tProd tIdentity) n - tExp (∑ k : Fin r, L k)))
      (k, a) (0, b)

end TensorLieTrotter

/-! ### 3. Continuous `θ → 0⁺` Product-Power Limit -/

section ContinuousProductPowerLimit

private lemma isHermitian_sum {p m : ℕ} {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (s : Finset ι)
    {f : ι → Tensor3D (Fin m) (Fin m) p 𝕜} (hf : ∀ i ∈ s, IsHermitian (f i)) :
    IsHermitian (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, isHermitian_def]; ext k a b; simp [tConjTranspose_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Hermiticity of a finite sum of `tLog` of TPD tensors. -/
theorem isHermitian_sum_tLog {p m n : ℕ} [NeZero p] {C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : ∀ i, IsTPD (C i)) : IsHermitian (∑ i : Fin n, tLog (C i)) :=
  isHermitian_sum Finset.univ fun i _ ↦ isHermitian_tLog ((isTPD_def _).mp (hC i)).1

section AsymptoticsHelpers

private lemma isBigO_exp_smul_sub_one_add {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) :
    (fun θ : ℝ ↦ NormedSpace.exp (θ • A) - (1 + θ • A)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hquad : (fun θ : ℝ ↦ NormedSpace.exp (θ • A) -
      (1 + θ • A + (2⁻¹ : ℝ) • (θ • A) ^ 2)) =O[𝓝 (0 : ℝ)] fun θ ↦ ‖θ • A‖ ^ 3 := by
    have ht : Tendsto (fun θ : ℝ ↦ θ • A) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous fun θ : ℝ ↦ θ • A := continuous_id.smul continuous_const
      simpa using hc.tendsto 0
    exact (NormedSpace.isBigO_exp_sub_quadratic (𝕂 := ℝ) (A := 𝔸)).comp_tendsto ht
  have h3 : (fun θ : ℝ ↦ ‖θ • A‖ ^ 3) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    refine IsBigO.of_bound (‖A‖ ^ 3) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
    have hθ1 : |θ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hθ : |θ| < 1).le
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), Real.norm_of_nonneg (sq_nonneg θ),
      norm_smul, Real.norm_eq_abs, mul_pow, pow_succ |θ| 2, sq_abs]
    calc θ ^ 2 * |θ| * ‖A‖ ^ 3 ≤ θ ^ 2 * 1 * ‖A‖ ^ 3 := by gcongr
      _ = ‖A‖ ^ 3 * θ ^ 2 := by ring
  have h2 : (fun θ : ℝ ↦ (2⁻¹ : ℝ) • (θ • A) ^ 2) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    refine IsBigO.of_bound (2⁻¹ * ‖A‖ ^ 2) (Eventually.of_forall fun θ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (sq_nonneg θ),
      smul_pow, norm_smul, Real.norm_of_nonneg (sq_nonneg θ)]
    have hpow := norm_pow_le' A (by decide : 0 < 2)
    calc 2⁻¹ * (θ ^ 2 * ‖A ^ 2‖) ≤ 2⁻¹ * (θ ^ 2 * ‖A‖ ^ 2) := by gcongr
      _ = 2⁻¹ * ‖A‖ ^ 2 * θ ^ 2 := by ring
  refine ((hquad.trans h3).add h2).congr' (Eventually.of_forall fun θ ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; abel_nf

private lemma isBigO_mul_sub_one_add {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {P Q : ℝ → 𝔸} {A B : 𝔸}
    (hP : (fun θ : ℝ ↦ P θ - (1 + θ • A)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2)
    (hQ : (fun θ : ℝ ↦ Q θ - (1 + θ • B)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2) :
    (fun θ : ℝ ↦ P θ * Q θ - (1 + θ • (A + B))) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
  have h1A : (fun θ : ℝ ↦ (1 : 𝔸) + θ • A) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0).isBigO_one ℝ
  have h1B : (fun θ : ℝ ↦ (1 : 𝔸) + θ • B) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0).isBigO_one ℝ
  have hcross : (fun θ : ℝ ↦ θ ^ 2 • (A * B)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 :=
    IsBigO.of_bound ‖A * B‖ (Eventually.of_forall fun θ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg θ), mul_comm])
  have hsq1 : (fun θ : ℝ ↦ θ ^ 2 * θ ^ 2) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    have hbd : (fun θ : ℝ ↦ θ ^ 2) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
      ((continuous_pow 2).tendsto 0).isBigO_one ℝ
    simpa only [one_mul] using hbd.mul (isBigO_refl _ _)
  have hm1 : (fun θ : ℝ ↦ (1 + θ • A) * (Q θ - (1 + θ • B))) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    simpa only [one_mul] using h1A.mul hQ
  have hm2 : (fun θ : ℝ ↦ (P θ - (1 + θ • A)) * (1 + θ • B)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    simpa only [mul_one] using hP.mul h1B
  refine (((hcross.add hm1).add hm2).add ((hP.mul hQ).trans hsq1)).congr'
    (Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  simp only [mul_sub, sub_mul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, smul_smul, sq, smul_add]
  abel

private lemma isBigO_prod_exp_smul_sub_one_add {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] : ∀ {n : ℕ} (A : Fin n → 𝔸),
      (fun θ : ℝ ↦ (List.ofFn fun i : Fin n ↦ NormedSpace.exp (θ • A i)).prod -
        (1 + θ • ∑ i : Fin n, A i)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2
  | 0, _ => by simpa using isBigO_zero (fun θ : ℝ ↦ θ ^ 2) (𝓝 (0 : ℝ))
  | n + 1, A => by
    have hmul := isBigO_mul_sub_one_add (isBigO_exp_smul_sub_one_add (A 0))
      (isBigO_prod_exp_smul_sub_one_add (fun i : Fin n ↦ A i.succ))
    refine hmul.congr' (Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]

end AsymptoticsHelpers

section ProductPowerLimit
open scoped Matrix.Norms.L2Operator MatrixOrder

private lemma cfc_real_log_eq_normedSpace_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hball : ‖M - 1‖ < 1) :
    cfc Real.log M = NormedSpace.log M := by
  let +nondep : ContinuousStar (Matrix ι ι ℝ) :=
    ⟨(Isometry.of_dist_eq fun A B ↦ by
      simp only [dist_eq_norm, Matrix.star_eq_conjTranspose, ← Matrix.conjTranspose_sub,
        Matrix.l2_opNorm_conjTranspose]).continuous⟩
  have hlog_herm : (NormedSpace.log M).IsHermitian := by
    change star (NormedSpace.log M) = NormedSpace.log M
    rw [NormedSpace.star_log M, Matrix.star_eq_conjTranspose, hM.eq]
  have hexp_log : NormedSpace.exp (NormedSpace.log M) = M := by
    let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
    exact NormedSpace.exp_log_of_mem_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hball)
  conv_lhs => rw [← hexp_log]
  exact hlog_herm.cfc_log_exp

private lemma bcirc_prod_tRpow {p m n : ℕ} [NeZero p] {C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : ∀ i, IsTPD (C i)) (θ : ℝ) :
    bcirc ((List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity) =
      (List.ofFn fun i : Fin n ↦ NormedSpace.exp (θ • cfc Real.log (bcirc (C i)))).prod := by
  rw [bcirc_foldl_tProd, bcirc_tIdentity, Matrix.one_mul, List.map_ofFn]
  congr 1; refine congrArg List.ofFn (funext fun i ↦ ?_)
  simp only [Function.comp_apply, bcirc_tRpow (hC i).isTPSD]
  exact (isTPD_iff_bcirc_posDef.mp (hC i)).rpow_eq_exp_smul_cfc_log θ

private lemma isUnit_bcirc_prod_tRpow {p m n : ℕ} [NeZero p]
    {C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ} (hC : ∀ i, IsTPD (C i)) (θ : ℝ) :
    IsUnit (bcirc ((List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity)) := by
  rw [bcirc_prod_tRpow hC]
  let : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) :=
    .restrictScalars ℚ ℝ _
  have hmem : ∀ A ∈ List.ofFn (fun i : Fin n ↦
      NormedSpace.exp (θ • cfc Real.log (bcirc (C i)))), IsUnit A := fun A hA ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA; exact NormedSpace.isUnit_exp _
  clear * - hmem
  generalize List.ofFn (fun i : Fin n ↦
    NormedSpace.exp (θ • cfc Real.log (bcirc (C i)))) = l at hmem ⊢
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact (hmem a (List.mem_cons_self ..)).mul
      (ih fun x hx ↦ hmem x (List.mem_cons_of_mem a hx))

private lemma bcirc_tRpow_tAbs_eq_exp {p m n : ℕ} [NeZero p]
    {C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ} (hC : ∀ i, IsTPD (C i)) (θ : ℝ) :
    let P := (List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity
    bcirc (tRpow (tAbs P) θ⁻¹) =
      NormedSpace.exp ((1 / (2 * θ)) • cfc Real.log ((bcirc P)ᴴ * bcirc P)) := by
  intro P
  let : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  have hM_pd : ((bcirc P)ᴴ * bcirc P).PosDef := Matrix.PosDef.conjTranspose_mul_self (bcirc P)
    (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_bcirc_prod_tRpow hC θ))
  rw [bcirc_tRpow (isTPSD_tAbs P) θ⁻¹, tAbs_eq_tRpow_half P, bcirc_tRpow
    (by rw [isTPSD_iff_bcirc_posSemidef, bcirc_tProd, bcirc_tConjTranspose]
        exact Matrix.posSemidef_conjTranspose_mul_self (bcirc P)) (1 / 2 : ℝ),
    bcirc_tProd, bcirc_tConjTranspose,
    CFC.rpow_rpow _ (1 / 2 : ℝ) θ⁻¹ (Matrix.isStrictlyPositive_iff_posDef.mpr hM_pd),
    hM_pd.rpow_eq_exp_smul_cfc_log]
  congr 2; ring

/-- Continuous `θ → 0⁺` product-power limit in `L2Operator` norm:
for TPD tensors `C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ`,
`‖bcirc (tRpow (tAbs (∏ C_i^θ)) θ⁻¹ - tExp (∑ i, tLog (C i)))‖ → 0` as `θ → 0⁺`. -/
theorem tendsto_l2_opNorm_bcirc_tRpow_tAbs_prod_tRpow {p m n : ℕ} [NeZero p]
    {C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ} (hC : ∀ i, IsTPD (C i)) :
    Tendsto (fun θ : ℝ ↦
        ‖bcirc (tRpow (tAbs ((List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl
          tProd tIdentity)) θ⁻¹ - tExp (∑ i : Fin n, tLog (C i)))‖)
      (𝓝[>] 0) (𝓝 0) := by
  let : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) :=
    .restrictScalars ℚ ℝ _
  let L : Fin n → Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ := fun i ↦ cfc Real.log (bcirc (C i))
  let S : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ := ∑ i : Fin n, L i
  let P : ℝ → Tensor3D (Fin m) (Fin m) p ℝ :=
    fun θ ↦ (List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity
  let M : ℝ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ := fun θ ↦ (bcirc (P θ))ᴴ * bcirc (P θ)
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc).eq
  have hP_bigO : (fun θ : ℝ ↦ bcirc (P θ) - (1 + θ • S)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    refine (isBigO_prod_exp_smul_sub_one_add L).congr' (Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [P, S, L]; rw [bcirc_prod_tRpow hC]
  have hPH_bigO : (fun θ : ℝ ↦ (bcirc (P θ))ᴴ - (1 + θ • S)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    refine (hP_bigO.norm_left.congr' (Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)).of_norm_left
    have heq : (bcirc (P θ))ᴴ - (1 + θ • S) = (bcirc (P θ) - (1 + θ • S))ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, star_trivial, hS_herm.eq]
    dsimp only; rw [heq, Matrix.l2_opNorm_conjTranspose]
  have hM_bigO : (fun θ : ℝ ↦ M θ - (1 + (2 * θ) • S)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    refine (isBigO_mul_sub_one_add hPH_bigO hP_bigO).congr' (Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [M]; rw [two_mul, add_smul, smul_add]
  have hH_bigO : (fun θ : ℝ ↦ M θ - 1) =O[𝓝 (0 : ℝ)] id := by
    have h2S : (fun θ : ℝ ↦ (2 * θ) • S) =O[𝓝 (0 : ℝ)] id :=
      IsBigO.of_bound (2 * ‖S‖) (Eventually.of_forall fun θ ↦ by
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two, id_eq]; ring_nf; rfl)
    have hpow2 : (fun θ : ℝ ↦ θ ^ 2) =O[𝓝 (0 : ℝ)] id := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
      have hθ1 : |θ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hθ : |θ| < 1).le
      rw [Real.norm_of_nonneg (sq_nonneg θ), Real.norm_eq_abs, id_eq, one_mul, ← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg θ) hθ1
    refine (h2S.add (hM_bigO.trans hpow2)).congr' (Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; abel
  have hH_tend : Tendsto (fun θ : ℝ ↦ M θ - 1) (𝓝 (0 : ℝ)) (𝓝 0) :=
    hH_bigO.trans_tendsto tendsto_id
  have hev_ball : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ‖M θ - 1‖ < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((tendsto_norm_zero.comp hH_tend).eventually (gt_mem_nhds zero_lt_one))
  have hlog_rem : (fun θ : ℝ ↦ NormedSpace.log (M θ) - (M θ - 1)) =O[𝓝 (0 : ℝ)]
      fun θ ↦ θ ^ 2 := by
    have hquad : (fun θ : ℝ ↦ NormedSpace.log (M θ) -
        (M θ - 1 - (2⁻¹ : ℝ) • (M θ - 1) ^ 2)) =O[𝓝 (0 : ℝ)] fun θ ↦ ‖M θ - 1‖ ^ 3 :=
      ((NormedSpace.isBigO_log_one_add_sub_quadratic (𝕂 := ℝ)
        (A := Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ)).comp_tendsto hH_tend).congr'
        (Eventually.of_forall fun θ ↦ by
          dsimp only [Function.comp_apply]
          rw [add_comm (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ), sub_add_cancel])
        (Eventually.of_forall fun _ ↦ rfl)
    have hH2 : (fun θ : ℝ ↦ (2⁻¹ : ℝ) • (M θ - 1) ^ 2) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 :=
      ((hH_bigO.mul hH_bigO).congr' (Eventually.of_forall fun _ ↦ (sq _).symm)
        (Eventually.of_forall fun _ ↦ (sq _).symm)).const_smul_left (2⁻¹ : ℝ)
    have hθ3 : (fun θ : ℝ ↦ θ ^ 3) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
      have hθ1 : |θ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hθ : |θ| < 1).le
      rw [Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (sq_nonneg θ), one_mul, pow_succ, sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg θ) hθ1
    have hH3 : (fun θ : ℝ ↦ ‖M θ - 1‖ ^ 3) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
      have h := hH_bigO.norm_left.mul (hH_bigO.norm_left.mul hH_bigO.norm_left)
      refine (h.congr' (Eventually.of_forall fun _ ↦ by ring)
        (Eventually.of_forall fun _ ↦ by simp [pow_succ, mul_assoc])).trans hθ3
    refine ((hquad.trans hH3).sub hH2).congr' (Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; abel
  have hlog_bigO : (fun θ : ℝ ↦ cfc Real.log (M θ) - (2 * θ) • S) =O[𝓝[>] (0 : ℝ)]
      fun θ ↦ θ ^ 2 := by
    have hcfc_ev : (fun θ : ℝ ↦ cfc Real.log (M θ)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun θ ↦ NormedSpace.log (M θ) := by
      filter_upwards [hev_ball] with θ hball
      have hM_pd : (M θ).PosDef := Matrix.PosDef.conjTranspose_mul_self (bcirc (P θ))
        (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_bcirc_prod_tRpow hC θ))
      exact cfc_real_log_eq_normedSpace_log hM_pd.isHermitian hball
    exact ((hlog_rem.mono nhdsWithin_le_nhds).add (hM_bigO.mono nhdsWithin_le_nhds)).congr'
      (hcfc_ev.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ]; abel)
      (Eventually.of_forall fun _ ↦ rfl)
  have harg_tend : Tendsto (fun θ : ℝ ↦ (1 / (2 * θ)) • cfc Real.log (M θ)) (𝓝[>] 0) (𝓝 S) := by
    have hinv : (fun θ : ℝ ↦ (1 / (2 * θ) : ℝ)) =O[𝓝[>] (0 : ℝ)] fun θ ↦ θ⁻¹ :=
      IsBigO.of_bound (1 / 2) (Eventually.of_forall fun θ ↦ by
        simp only [Real.norm_eq_abs, one_div, _root_.mul_inv_rev, abs_mul, abs_inv, abs_two]
        ring_nf; rfl)
    have hscaled : (fun θ : ℝ ↦ (1 / (2 * θ)) • (cfc Real.log (M θ) - (2 * θ) • S)) =O[𝓝[>] 0]
        fun θ ↦ θ := (hinv.smul hlog_bigO).congr' (Eventually.of_forall fun _ ↦ rfl)
      (by filter_upwards [eventually_mem_nhdsWithin] with θ (hθ : 0 < θ)
          simp only [smul_eq_mul, sq]; field_simp [hθ.ne'])
    have hdiff0 : Tendsto (fun θ : ℝ ↦ (1 / (2 * θ)) • cfc Real.log (M θ) - S) (𝓝[>] 0) (𝓝 0) :=
      (hscaled.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).congr' (by
        filter_upwards [eventually_mem_nhdsWithin] with θ (hθ : 0 < θ)
        rw [smul_sub, smul_smul, one_div_mul_cancel (by positivity), one_smul])
    simpa only [sub_add_cancel, zero_add] using hdiff0.add_const S
  have hexp_tend : Tendsto (fun θ : ℝ ↦ NormedSpace.exp ((1 / (2 * θ)) • cfc Real.log (M θ)))
      (𝓝[>] 0) (𝓝 (NormedSpace.exp S)) :=
    (NormedSpace.exp_continuous.tendsto S).comp harg_tend
  rw [tendsto_iff_norm_sub_tendsto_zero] at hexp_tend
  refine hexp_tend.congr fun θ ↦ ?_
  rw [bcirc_sub, bcirc_tRpow_tAbs_eq_exp hC θ, bcirc_tExp, bcirc_sum]
  dsimp only [M, P, S, L]
  simp_rw [bcirc_tLog ((isTPD_def _).mp (hC _)).1]

/-- Continuous `θ → 0⁺` product-power limit:
for `C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ` with `∀ i, IsTPD (C i)`,
`tRpow (tAbs ((List.ofFn fun i ↦ tRpow (C i) θ).foldl tProd tIdentity)) θ⁻¹ →
tExp (∑ i, tLog (C i))` as `θ → 0⁺`. -/
theorem tendsto_tRpow_tAbs_prod_tRpow {p m n : ℕ} [NeZero p]
    {C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ} (hC : ∀ i, IsTPD (C i)) :
    Tendsto (fun θ : ℝ ↦
        tRpow (tAbs ((List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity)) θ⁻¹)
      (𝓝[>] 0) (𝓝 (tExp (∑ i : Fin n, tLog (C i)))) := by
  open scoped Matrix.Norms.L2Operator in
  have hop := tendsto_l2_opNorm_bcirc_tRpow_tAbs_prod_tRpow hC
  refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun θ ↦ ?_) hop
  simpa only [bcirc_sub, Matrix.sub_apply, Pi.sub_apply, bcirc_apply, sub_zero] using
    Matrix.norm_apply_le_l2_opNorm (bcirc (tRpow (tAbs ((List.ofFn fun i : Fin n ↦
      tRpow (C i) θ).foldl tProd tIdentity)) θ⁻¹ - tExp (∑ i : Fin n, tLog (C i))))
      (k, a) (0, b)

/-- Sorted T-eigenvalue convergence for the `θ → 0⁺` product-power limit. -/
theorem tendsto_tEigVec_tRpow_tAbs_prod_tRpow {p m n : ℕ} [NeZero p]
    {C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ} (hC : ∀ i, IsTPD (C i)) :
    Tendsto (fun θ : ℝ ↦
        (isHermitian_tRpow (isTPSD_tAbs ((List.ofFn fun i : Fin n ↦
          tRpow (C i) θ).foldl tProd tIdentity)) θ⁻¹).tEigVec)
      (𝓝[>] 0) (𝓝 (isHermitian_tExp (isHermitian_sum_tLog hC)).tEigVec) := by
  open scoped Matrix.Norms.L2Operator in
  have hop := tendsto_l2_opNorm_bcirc_tRpow_tAbs_prod_tRpow hC
  rw [tendsto_pi_nhds]; intro idx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun θ ↦ ?_) hop
  let hA := (isHermitian_tRpow (isTPSD_tAbs ((List.ofFn fun i : Fin n ↦
    tRpow (C i) θ).foldl tProd tIdentity)) θ⁻¹).bcirc_isHermitian
  let hB := (isHermitian_tExp (isHermitian_sum_tLog hC)).bcirc_isHermitian
  simpa only [Real.norm_eq_abs, IsHermitian.tEigVec_def, bcirc_sub] using
    hA.abs_eigenvalues₀_sub_le_norm hB
      (Fin.cast (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) idx)

end ProductPowerLimit

end ContinuousProductPowerLimit

end Papers.arxiv_2109_10880
