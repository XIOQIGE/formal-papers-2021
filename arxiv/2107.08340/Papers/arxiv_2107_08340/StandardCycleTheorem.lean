module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_08340.StandardCycleSeriesT
public import Papers.arxiv_2107_08340.StandardCycleTildeOperators

import Mathlib.Tactic.Ring

/-!
# Tilde-Operator Expansion of `F` and Proof of the Standard Cycle Coalgebra Braid Theorem

Following Subsection 3.2 (lines 672–674 and 1441–1541) of Guccione, Guccione, and Valqui
(`arXiv:2107.08340v1`), this module derives the `y`-coefficient identities for powers of `T(x, y)`
from its first-order PDE, proves the expansion `∂̃^k F = ∑_{h=1}^k (T^h)_k ∂̃_y^h F` for all
`k ≥ 1`, deduces the key tilde-operator identity on `F`, and concludes that the structure constants
`sccCoeff f v₀` satisfy the cycle-coalgebra polynomial braid equations `R(i, j, k) = R(i, k, j)`.

## Main declarations

* `Papers.arxiv_2107_08340.bivarYCoeff_sccSeriesT_pow_diag`,
  `Papers.arxiv_2107_08340.bivarYCoeff_sccSeriesT_rec_one`,
  `Papers.arxiv_2107_08340.bivarYCoeff_sccSeriesT_pow_rec`,
  `Papers.arxiv_2107_08340.bivarYCoeff_sccSeriesT_pow_succ_diag`: diagonal and recursive
  `y`-coefficient identities for powers of `T(x, y)`.
* `Papers.arxiv_2107_08340.sccTildePartial_one_bivarOfX_mul`,
  `Papers.arxiv_2107_08340.sccTildePartial_one_sccTildePartialY_sccBigF`: derivation and
  action formulas for `∂̃^1` on `K⟦x⟧`-multiples and on `∂̃_y^h F`.
* `Papers.arxiv_2107_08340.sccTildePartial_sccBigF_eq_sum`: expansion
  `∂̃^k F = ∑_{h=1}^k (T^h)_k ∂̃_y^h F` for `k ≥ 1`.
* `Papers.arxiv_2107_08340.sccTildePartial_sccBigF_main_eq`: key tilde-operator identity on `F`
  for `j > 0`.
* `Papers.arxiv_2107_08340.satisfiesBraidPolyEq_sccCoeff`,
  `Papers.arxiv_2107_08340.braidSumR_sccCoeff_symm`: the standard cycle-coalgebra structure
  constants satisfy `R(i, j, k) = R(i, k, j)` for all `i, j, k`.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, lines 672–674 and 1441–1541):
  * `` (Proposition 3.30):
    `Papers.arxiv_2107_08340.sccTildePartial_sccBigF_eq_sum` (with coefficient identities
    `\eqref{caso h igual 1}`, `\eqref{caso h entre 1 y k}`, `\eqref{caso h igual a k+1}` in
    `bivarYCoeff_sccSeriesT_rec_one`, `bivarYCoeff_sccSeriesT_pow_rec`, and
    `bivarYCoeff_sccSeriesT_pow_succ_diag`).
  * `` (Corollary 3.31):
    `Papers.arxiv_2107_08340.sccTildePartial_sccBigF_main_eq`.
  * `` (Theorem 3.2):
    `Papers.arxiv_2107_08340.satisfiesBraidPolyEq_sccCoeff`,
    `Papers.arxiv_2107_08340.braidSumR_sccCoeff_symm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-! ### 1. Coefficient Identities for `T^h` and Action Formulas for `∂̃^1` -/

section HelperIdentities

/-- Diagonal `y`-coefficient `(T^j)_j = (f^{v₀})^j` for all `j ≥ 0` when `1 ≤ v₀`. -/
theorem bivarYCoeff_sccSeriesT_pow_diag (f : PowerSeries K) {v₀ : ℕ} (hv₀ : 1 ≤ v₀) (j : ℕ) :
    bivarYCoeff j (sccSeriesT f v₀ ^ j) = (f ^ v₀) ^ j := by
  induction j with
  | zero =>
    have h1 : (1 : MvPowerSeries (Fin 2) K) = bivarOfX 1 := by simp
    rw [pow_zero, pow_zero, h1, bivarYCoeff_bivarOfX]
    simp
  | succ j ih =>
    rw [pow_succ, bivarYCoeff_mul, Finset.sum_eq_single (j, 1)]
    · rw [ih, bivarYCoeff_one_sccSeriesT f hv₀, pow_succ]
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      rcases Nat.eq_zero_or_pos ab.2 with h2 | h2
      · rw [h2, bivarYCoeff_zero_sccSeriesT, mul_zero]
      · have h1 : ab.1 < j := by
          have : ab.2 ≠ 1 := fun h' ↦ hne (by ext <;> omega)
          omega
        rw [bivarYCoeff_pow_eq_zero_of_lt (bivarYCoeff_zero_sccSeriesT f v₀) h1, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : j + 1 = j + 1)) hmem

private lemma bivarYCoeff_one_add_X_one_mul_pderiv_one (P : MvPowerSeries (Fin 2) K) (k : ℕ) :
    bivarYCoeff k ((1 + MvPowerSeries.X 1) * MvPowerSeries.pderiv 1 P) =
      (k + 1 : K) • bivarYCoeff (k + 1) P + (k : K) • bivarYCoeff k P := by
  rw [add_mul, one_mul, map_add, bivarYCoeff_pderiv_one]
  congr 1
  rcases k with _ | k
  · simp
  · rw [bivarYCoeff_X_one_mul, bivarYCoeff_pderiv_one]
    push_cast
    rfl

private lemma one_add_X_one_mul_pderiv_one_sccSeriesT_pow {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {h : ℕ} (hh : 1 ≤ h) :
    (1 + MvPowerSeries.X 1) * MvPowerSeries.pderiv 1 (sccSeriesT f v₀ ^ h) =
      bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 (sccSeriesT f v₀ ^ h) +
        (h : K) • (bivarOfX (f ^ v₀) * sccSeriesT f v₀ ^ (h - 1)) +
        (h : K) • (bivarOfX (f ^ v₀) * sccSeriesT f v₀ ^ h) := by
  have hp1 : MvPowerSeries.pderiv 1 (sccSeriesT f v₀ ^ h) =
      (h : K) • (sccSeriesT f v₀ ^ (h - 1) * MvPowerSeries.pderiv 1 (sccSeriesT f v₀)) := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, smul_eq_mul]
  have hp0 : MvPowerSeries.pderiv 0 (sccSeriesT f v₀ ^ h) =
      (h : K) • (sccSeriesT f v₀ ^ (h - 1) * MvPowerSeries.pderiv 0 (sccSeriesT f v₀)) := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, smul_eq_mul]
  have hpow : sccSeriesT f v₀ ^ (h - 1) * sccSeriesT f v₀ = sccSeriesT f v₀ ^ h := by
    rw [← pow_succ, Nat.sub_add_cancel hh]
  rw [hp1, hp0, mul_smul_comm, mul_smul_comm]
  have h1 : (1 + MvPowerSeries.X 1) *
        (sccSeriesT f v₀ ^ (h - 1) * MvPowerSeries.pderiv 1 (sccSeriesT f v₀)) =
      sccSeriesT f v₀ ^ (h - 1) *
        ((1 + MvPowerSeries.X 1) * MvPowerSeries.pderiv 1 (sccSeriesT f v₀)) := by ring
  rw [h1, one_add_X_one_mul_pderiv_one_sccSeriesT hf, add_comm (sccSeriesT f v₀) 1,
    mul_add, mul_add, mul_one, mul_add, smul_add, smul_add, ← add_assoc]
  congr 1
  · congr 1
    · congr 1
      ring
    · congr 1
      ring
  · congr 1
    calc
      sccSeriesT f v₀ ^ (h - 1) * (bivarOfX (f ^ v₀) * sccSeriesT f v₀)
          = bivarOfX (f ^ v₀) * (sccSeriesT f v₀ ^ (h - 1) * sccSeriesT f v₀) := by ring
      _ = bivarOfX (f ^ v₀) * sccSeriesT f v₀ ^ h := by rw [hpow]

/-- Recursive `y`-coefficient identity for powers `T^h` (`h ≥ 1`) derived from the PDE for `T`:
`(k + 1) (T^h)_{k+1} + k (T^h)_k = ∂̃_x^1 ((T^h)_k) + h f^{v₀} (T^{h-1})_k + h f^{v₀} (T^h)_k`. -/
theorem bivarYCoeff_sccSeriesT_pow_rec {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    (k + 1 : K) • bivarYCoeff (k + 1) (sccSeriesT f v₀ ^ h) +
        (k : K) • bivarYCoeff k (sccSeriesT f v₀ ^ h) =
      sccTildePartialX1 f v₀ 1 (bivarYCoeff k (sccSeriesT f v₀ ^ h)) +
        (h : K) • (f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀ ^ (h - 1))) +
        (h : K) • (f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀ ^ h)) := by
  have hc := congrArg (bivarYCoeff k) (one_add_X_one_mul_pderiv_one_sccSeriesT_pow hf hh)
  rw [bivarYCoeff_one_add_X_one_mul_pderiv_one, map_add, map_add, map_smul, map_smul,
    bivarYCoeff_bivarOfX_mul, bivarYCoeff_pderiv_zero, bivarYCoeff_bivarOfX_mul,
    bivarYCoeff_bivarOfX_mul, ← sccTildePartialX1_one f v₀] at hc
  exact hc

/-- Degree-one `y`-coefficient recurrence for `T`:
`(k + 1) T_{k+1} + k T_k = ∂̃_x^1 (T_k) + f^{v₀} T_k` for all `k ≥ 1`. -/
theorem bivarYCoeff_sccSeriesT_rec_one {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1 : K) • bivarYCoeff (k + 1) (sccSeriesT f v₀) +
        (k : K) • bivarYCoeff k (sccSeriesT f v₀) =
      sccTildePartialX1 f v₀ 1 (bivarYCoeff k (sccSeriesT f v₀)) +
        f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀) := by
  have hrec := bivarYCoeff_sccSeriesT_pow_rec hf le_rfl k
  have h1 : bivarYCoeff k (1 : MvPowerSeries (Fin 2) K) = 0 := by
    have h1x : (1 : MvPowerSeries (Fin 2) K) = bivarOfX 1 := by simp
    rw [h1x, bivarYCoeff_bivarOfX, ite_eq_right_iff.mpr (by omega)]
  simpa [h1] using hrec

/-- Top-diagonal recurrence `(k + 1) (T^{k+1})_{k+1} = (k + 1) f^{v₀} (T^k)_k` when `1 ≤ v₀`. -/
theorem bivarYCoeff_sccSeriesT_pow_succ_diag (f : PowerSeries K) {v₀ : ℕ}
    (hv₀ : 1 ≤ v₀) (k : ℕ) :
    (k + 1 : K) • bivarYCoeff (k + 1) (sccSeriesT f v₀ ^ (k + 1)) =
      (k + 1 : K) • (f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀ ^ k)) := by
  rw [bivarYCoeff_sccSeriesT_pow_diag f hv₀ (k + 1), bivarYCoeff_sccSeriesT_pow_diag f hv₀ k,
    pow_succ']

/-- Leibniz rule for `∂̃^1` on a `K⟦x⟧`-multiple `a(x) P(x, y)`:
`∂̃^1 (a(x) P) = (∂̃_x^1 a)(x) P + a(x) ∂̃^1 P`. -/
theorem sccTildePartial_one_bivarOfX_mul (f : PowerSeries K) (v₀ : ℕ)
    (a : PowerSeries K) (P : MvPowerSeries (Fin 2) K) :
    sccTildePartial f v₀ 1 (bivarOfX a * P) =
      bivarOfX (sccTildePartialX1 f v₀ 1 a) * P + bivarOfX a * sccTildePartial f v₀ 1 P := by
  rw [sccTildePartial_one, LinearMap.add_apply, LinearMap.add_apply,
    sccTildePartialX_one, sccTildePartialX_one, Derivation.leibniz, pderiv_zero_bivarOfX,
    smul_eq_mul, smul_eq_mul, sccTildePartialX1_one,
    sccTildePartialY_def, bivarOfX_mul_bivarMapY, ← sccTildePartialY_def, map_mul]
  ring

private lemma sccTildePartial_one_comm_sccTildePartialY (f : PowerSeries K) (v₀ h : ℕ)
    (P : MvPowerSeries (Fin 2) K) :
    sccTildePartial f v₀ 1 (sccTildePartialY f v₀ h P) =
      sccTildePartialY f v₀ h (sccTildePartial f v₀ 1 P) := by
  rw [sccTildePartial_one, LinearMap.add_apply, LinearMap.add_apply, map_add,
    sccTildePartialX_comm_sccTildePartialY]
  congr 1
  exact LinearMap.congr_fun (sccTildePartialY_comm f v₀ 1 h) P

/-- Action of `∂̃^1` on `∂̃_y^h F`:
`∂̃^1 (∂̃_y^h F) = f(x)^{v₀} ((h + 1) ∂̃_y^{h+1} F + h ∂̃_y^h F)`. -/
theorem sccTildePartial_one_sccTildePartialY_sccBigF {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (h : ℕ) :
    sccTildePartial f v₀ 1 (sccTildePartialY f v₀ h (sccBigF f v₀)) =
      bivarOfX (f ^ v₀) *
        ((h + 1 : K) • sccTildePartialY f v₀ (h + 1) (sccBigF f v₀) +
          (h : K) • sccTildePartialY f v₀ h (sccBigF f v₀)) := by
  rw [sccTildePartial_one_comm_sccTildePartialY, sccTildePartial_one_sccBigF hf,
    sccTildePartialY_def, bivarOfX_mul_bivarMapY, ← sccTildePartialY_def]
  congr 1
  have hcomm : sccTildePartialY f v₀ h (sccTildePartialY f v₀ 1 (sccBigF f v₀)) =
      sccTildePartialY f v₀ 1 (sccTildePartialY f v₀ h (sccBigF f v₀)) :=
    LinearMap.congr_fun (sccTildePartialY_comm f v₀ h 1) (sccBigF f v₀)
  have hrec := LinearMap.congr_fun (nsmul_sccTildePartialY_succ f v₀ h) (sccBigF f v₀)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    Nat.cast_add, Nat.cast_one] at hrec
  rw [hcomm, ← eq_sub_iff_add_eq.mp hrec]

end HelperIdentities

/-! ### 2. Expansion of `∂̃^k F`, Key Tilde-Operator Identity, and Braid Theorem -/

section MainTheorem

/-- Expansion of `∂̃^k F` in terms of `∂̃_y^h F` with coefficients from powers of `T(x, y)`:
`∂̃^k F = ∑_{h=1}^k (T^h)_k ∂̃_y^h F` for all `k ≥ 1`. -/
theorem sccTildePartial_sccBigF_eq_sum {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {k : ℕ} (hk : 1 ≤ k) :
    sccTildePartial f v₀ k (sccBigF f v₀) =
      ∑ h ∈ Finset.Icc 1 k,
        bivarOfX (bivarYCoeff k (sccSeriesT f v₀ ^ h)) *
          sccTildePartialY f v₀ h (sccBigF f v₀) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, pow_one,
      bivarYCoeff_one_sccSeriesT f hf.one_le, sccTildePartial_one_sccBigF hf]
  | succ k hk ih =>
    have hk1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    refine smul_right_injective (M := MvPowerSeries (Fin 2) K) hk1 ?_
    dsimp only
    have hrec := LinearMap.congr_fun (nsmul_sccTildePartial_succ f v₀ k) (sccBigF f v₀)
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply] at hrec
    rw [hrec, ih, sub_eq_iff_eq_add, Nat.cast_add, Nat.cast_one]
    symm
    have htop : bivarYCoeff k (sccSeriesT f v₀ ^ (k + 1)) = 0 :=
      bivarYCoeff_pow_eq_zero_of_lt (bivarYCoeff_zero_sccSeriesT f v₀) (Nat.lt_succ_self k)
    have hbot : bivarYCoeff k (sccSeriesT f v₀ ^ 0) = 0 := by
      have h1x : (1 : MvPowerSeries (Fin 2) K) = bivarOfX 1 := by simp
      rw [pow_zero, h1x, bivarYCoeff_bivarOfX, ite_eq_right_iff.mpr (by omega)]
    have hIcc_sub : Finset.Icc 1 k ⊆ Finset.Icc 1 (k + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ k)
    have h_ext (g : ℕ → MvPowerSeries (Fin 2) K) (hg : g (k + 1) = 0) :
        ∑ h ∈ Finset.Icc 1 k, g h = ∑ h ∈ Finset.Icc 1 (k + 1), g h := by
      refine Finset.sum_subset hIcc_sub fun h hh hn ↦ ?_
      rw [Finset.mem_Icc] at hh hn
      have : h = k + 1 := by omega
      subst this; exact hg
    have hlhs :
        (k + 1 : K) • ∑ h ∈ Finset.Icc 1 (k + 1),
            bivarOfX (bivarYCoeff (k + 1) (sccSeriesT f v₀ ^ h)) *
              sccTildePartialY f v₀ h (sccBigF f v₀) +
          (k : K) • ∑ h ∈ Finset.Icc 1 k,
            bivarOfX (bivarYCoeff k (sccSeriesT f v₀ ^ h)) *
              sccTildePartialY f v₀ h (sccBigF f v₀) =
        ∑ h ∈ Finset.Icc 1 (k + 1),
          bivarOfX ((k + 1 : K) • bivarYCoeff (k + 1) (sccSeriesT f v₀ ^ h) +
            (k : K) • bivarYCoeff k (sccSeriesT f v₀ ^ h)) *
            sccTildePartialY f v₀ h (sccBigF f v₀) := by
      rw [h_ext (fun h ↦ bivarOfX (bivarYCoeff k (sccSeriesT f v₀ ^ h)) *
          sccTildePartialY f v₀ h (sccBigF f v₀)) (by rw [htop, map_zero, zero_mul]),
        Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [map_add, map_smul, map_smul, add_mul, smul_mul_assoc, smul_mul_assoc]
    have hshift :
        ∑ h ∈ Finset.Icc 1 k,
            bivarOfX ((h + 1 : K) • (f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀ ^ h))) *
              sccTildePartialY f v₀ (h + 1) (sccBigF f v₀) =
          ∑ h ∈ Finset.Icc 1 (k + 1),
            bivarOfX ((h : K) • (f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀ ^ (h - 1)))) *
              sccTildePartialY f v₀ h (sccBigF f v₀) := by
      symm
      have hIcc (m : ℕ) : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
        ext n; simp
      rw [hIcc (k + 1), Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 2),
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
        hIcc k, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      have h1_zero :
          bivarOfX ((1 : K) • (f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀ ^ (1 - 1)))) *
            sccTildePartialY f v₀ 1 (sccBigF f v₀) = 0 := by
        rw [Nat.sub_self, hbot, mul_zero, smul_zero, map_zero, zero_mul]
      rw [Nat.cast_one, h1_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : 2 + i = 1 + i + 1 := by omega
      rw [h1, Nat.add_sub_cancel]
      push_cast
      rfl
    have hrhs :
        sccTildePartial f v₀ 1 (∑ h ∈ Finset.Icc 1 k,
            bivarOfX (bivarYCoeff k (sccSeriesT f v₀ ^ h)) *
              sccTildePartialY f v₀ h (sccBigF f v₀)) =
          ∑ h ∈ Finset.Icc 1 (k + 1),
            bivarOfX (sccTildePartialX1 f v₀ 1 (bivarYCoeff k (sccSeriesT f v₀ ^ h)) +
              (h : K) • (f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀ ^ (h - 1))) +
              (h : K) • (f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀ ^ h))) *
              sccTildePartialY f v₀ h (sccBigF f v₀) := by
      rw [map_sum]
      have hsplit :
          ∑ h ∈ Finset.Icc 1 k, sccTildePartial f v₀ 1
              (bivarOfX (bivarYCoeff k (sccSeriesT f v₀ ^ h)) *
                sccTildePartialY f v₀ h (sccBigF f v₀)) =
            (∑ h ∈ Finset.Icc 1 k,
              bivarOfX (sccTildePartialX1 f v₀ 1 (bivarYCoeff k (sccSeriesT f v₀ ^ h))) *
                sccTildePartialY f v₀ h (sccBigF f v₀)) +
            (∑ h ∈ Finset.Icc 1 k,
              bivarOfX ((h + 1 : K) • (f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀ ^ h))) *
                sccTildePartialY f v₀ (h + 1) (sccBigF f v₀)) +
            (∑ h ∈ Finset.Icc 1 k,
              bivarOfX ((h : K) • (f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀ ^ h))) *
                sccTildePartialY f v₀ h (sccBigF f v₀)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [sccTildePartial_one_bivarOfX_mul, sccTildePartial_one_sccTildePartialY_sccBigF hf,
          map_smul, map_smul, map_mul]
        simp only [Algebra.smul_def]
        ring
      rw [hsplit, hshift,
        h_ext (fun h ↦
          bivarOfX (sccTildePartialX1 f v₀ 1 (bivarYCoeff k (sccSeriesT f v₀ ^ h))) *
            sccTildePartialY f v₀ h (sccBigF f v₀)) (by rw [htop, map_zero, map_zero, zero_mul]),
        h_ext (fun h ↦
          bivarOfX ((h : K) • (f ^ v₀ * bivarYCoeff k (sccSeriesT f v₀ ^ h))) *
            sccTildePartialY f v₀ h (sccBigF f v₀))
          (by rw [htop, mul_zero, smul_zero, map_zero, zero_mul]),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [map_add, map_add, add_mul, add_mul]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [Finset.mem_Icc] at hh
    rw [bivarYCoeff_sccSeriesT_pow_rec hf hh.1 k]

/-- Key tilde-operator identity on `F`: for every `j > 0`,
`∑_{i=1}^j ((f - 1)^i)_j • ∂̃^i F = ∑_{i=1}^j ((f - 1)(F)^i)_j ∂̃_y^i F`. -/
theorem sccTildePartial_sccBigF_main_eq {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {j : ℕ} (hj : 0 < j) :
    ∑ i ∈ Finset.Icc 1 j,
        (coeff j ((f - 1) ^ i)) • sccTildePartial f v₀ i (sccBigF f v₀) =
      ∑ i ∈ Finset.Icc 1 j,
        bivarOfX (bivarYCoeff j (subst (sccBigF f v₀) (f - 1) ^ i)) *
          sccTildePartialY f v₀ i (sccBigF f v₀) := by
  have hf0 : coeff 0 (f - 1) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact hf.constantCoeff_sub_one
  have hF_eq : subst (sccBigF f v₀) (f - 1) =
      bivarSubstY hf.constantCoeff_sub_one (sccSeriesT f v₀) := by
    rw [sccBigF_def]
    exact overF_bivarSwap_sccBigG_eq_bivarSubstY_sccSeriesT hf
  have hcoeff (i : ℕ) :
      bivarYCoeff j (subst (sccBigF f v₀) (f - 1) ^ i) =
        ∑ k ∈ Finset.Icc 1 j,
          (coeff j ((f - 1) ^ k)) • bivarYCoeff k (sccSeriesT f v₀ ^ i) := by
    rw [hF_eq, ← map_pow, bivarYCoeff_bivarSubstY]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_Icc]
    constructor
    · by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      exact hk (by rw [pow_zero, coeff_one, ite_eq_right_iff.mpr (by omega), zero_smul])
    · by_contra hgt
      exact hk (by rw [coeff_pow_eq_zero_of_lt hf0 (by omega), zero_smul])
  symm
  calc
    ∑ i ∈ Finset.Icc 1 j,
        bivarOfX (bivarYCoeff j (subst (sccBigF f v₀) (f - 1) ^ i)) *
          sccTildePartialY f v₀ i (sccBigF f v₀)
        = ∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j,
            (coeff j ((f - 1) ^ k)) •
              (bivarOfX (bivarYCoeff k (sccSeriesT f v₀ ^ i)) *
                sccTildePartialY f v₀ i (sccBigF f v₀)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hcoeff i, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, smul_mul_assoc]
    _ = ∑ k ∈ Finset.Icc 1 j, ∑ i ∈ Finset.Icc 1 j,
          (coeff j ((f - 1) ^ k)) •
            (bivarOfX (bivarYCoeff k (sccSeriesT f v₀ ^ i)) *
              sccTildePartialY f v₀ i (sccBigF f v₀)) := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 j,
          (coeff j ((f - 1) ^ k)) • sccTildePartial f v₀ k (sccBigF f v₀) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          rw [← Finset.smul_sum, sccTildePartial_sccBigF_eq_sum hf hk.1]
          congr 1
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right hk.2) fun i hi hn ↦ ?_
          rw [Finset.mem_Icc] at hi hn
          rw [bivarYCoeff_pow_eq_zero_of_lt (bivarYCoeff_zero_sccSeriesT f v₀) (by omega),
            map_zero, zero_mul]

/-- Main braid theorem: for any standard parameter series `f` of degree `v₀ ≥ 1`, the structure
constants `sccCoeff f v₀` satisfy all cycle-coalgebra polynomial braid equations. -/
theorem satisfiesBraidPolyEq_sccCoeff {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    SatisfiesBraidPolyEq (sccCoeff f v₀) :=
  satisfiesBraidPolyEq_of_sccTildePartial_sccBigF_eq hf fun _ hj ↦
    sccTildePartial_sccBigF_main_eq hf hj

/-- Symmetry `R(i, j, k) = R(i, k, j)` of the cycle-coalgebra braid sums for `sccCoeff f v₀`. -/
theorem braidSumR_sccCoeff_symm {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (i j k : ℕ) :
    braidSumR (sccCoeff f v₀) i j k = braidSumR (sccCoeff f v₀) i k j :=
  (satisfiesBraidPolyEq_iff.mp (satisfiesBraidPolyEq_sccCoeff hf)) i j k

end MainTheorem

end Papers.arxiv_2107_08340

end

end
