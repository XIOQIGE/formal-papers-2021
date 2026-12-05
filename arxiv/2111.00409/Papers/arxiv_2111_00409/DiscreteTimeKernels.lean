module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain",
   arXiv:2111.00409 (v2), https://arxiv.org/abs/2111.00409. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00409.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Standard Discrete-Time Stable Kernels, Mercer Positivity, Integrability, and Steady-State Norms

This module formalizes the three standard discrete-time kernels on `ℕ × ℕ`—the Tuned/Correlated
(TC), Diagonally/Correlated (DC), and Stable Spline (SS) kernels—together with complete proofs that
each is a Mercer kernel (`IsMercerKernel`), satisfies the exponential decay and integrability
conditions (`IsIntegrableKernelDT`), admits exact closed-form expressions for its row sums `φ_{0,t}`
and double sum `‖φ₀‖²`, and satisfies the standing non-zero row-sum assumption
(`IsNonzeroIntegralKernelDT`), from Section IV-A and Appendices A-A and A-H of Mohammad Khosravi
and Roy S. Smith, *"Kernel-based Impulse Response Identification with Side-Information on
Steady-State Gain"* (`arXiv:2111.00409v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00409.kernelTCDT`, `Papers.arxiv_2111_00409.kernelDCDT`, and
  `Papers.arxiv_2111_00409.kernelSSDT`: the discrete-time TC, DC, and SS kernels on `ℕ × ℕ`.
* `Papers.arxiv_2111_00409.posSemidef_min_of_nonneg`,
  `Papers.arxiv_2111_00409.isMercerKernel_kernelTCDT`,
  `Papers.arxiv_2111_00409.isMercerKernel_kernelDCDT`, and
  `Papers.arxiv_2111_00409.isMercerKernel_kernelSSDT`: positive semidefiniteness of the `min`
  kernel on `[0, ∞)` and Mercer-kernel proofs for all three standard discrete-time kernels.
* `Papers.arxiv_2111_00409.isIntegrableKernelDT_of_exp_bound`,
  `Papers.arxiv_2111_00409.tsum_tsum_abs_le_of_exp_bound`,
  `Papers.arxiv_2111_00409.abs_kernelTCDT_le`, `Papers.arxiv_2111_00409.abs_kernelDCDT_le`,
  `Papers.arxiv_2111_00409.abs_kernelSSDT_le`,
  `Papers.arxiv_2111_00409.isIntegrableKernelDT_kernelTCDT`,
  `Papers.arxiv_2111_00409.isIntegrableKernelDT_kernelDCDT`, and
  `Papers.arxiv_2111_00409.isIntegrableKernelDT_kernelSSDT`: exponential decay bounds and
  unconditional absolute summability on `ℕ × ℕ`.
* `Papers.arxiv_2111_00409.phiZeroTCDT`, `Papers.arxiv_2111_00409.phiZeroDCDT`,
  `Papers.arxiv_2111_00409.phiZeroSSDT`, `Papers.arxiv_2111_00409.normPhiZeroTCDT`,
  `Papers.arxiv_2111_00409.normPhiZeroDCDT`, `Papers.arxiv_2111_00409.normPhiZeroSSDT`,
  `Papers.arxiv_2111_00409.tsum_kernelTCDT_eq_phiZeroTCDT`,
  `Papers.arxiv_2111_00409.tsum_kernelDCDT_eq_phiZeroDCDT`,
  `Papers.arxiv_2111_00409.tsum_kernelSSDT_eq_phiZeroSSDT`,
  `Papers.arxiv_2111_00409.tsum_phiZeroTCDT_eq_normPhiZeroTCDT`,
  `Papers.arxiv_2111_00409.tsum_phiZeroDCDT_eq_normPhiZeroDCDT`,
  `Papers.arxiv_2111_00409.tsum_phiZeroSSDT_eq_normPhiZeroSSDT`,
  `Papers.arxiv_2111_00409.tsum_tsum_kernelTCDT_eq_normPhiZeroTCDT`,
  `Papers.arxiv_2111_00409.tsum_tsum_kernelDCDT_eq_normPhiZeroDCDT`, and
  `Papers.arxiv_2111_00409.tsum_tsum_kernelSSDT_eq_normPhiZeroSSDT`: closed-form formulas for
  `φ_{0,t}` and `‖φ₀‖²`.
* `Papers.arxiv_2111_00409.isNonzeroIntegralKernelDT_kernelTCDT`,
  `Papers.arxiv_2111_00409.isNonzeroIntegralKernelDT_kernelDCDT`, and
  `Papers.arxiv_2111_00409.isNonzeroIntegralKernelDT_kernelSSDT`: verification of the standing
  non-zero row-sum assumption for all three standard discrete-time kernels.

## Source correspondence

* `sec_04_MainOptimization.tex`, lines 68–86 (the `v2` revision states `|γ| ∈ (0, √(α⁻¹))` on
  line 85;
  our theorems prove the stronger bound `|γ| < α⁻¹/²` including `γ = 0`): `kernelDCDT`,
  `kernelTCDT`, `kernelSSDT`, `isMercerKernel_kernelTCDT`, `isMercerKernel_kernelDCDT`,
  `isMercerKernel_kernelSSDT`.
* `sec_99_Appendix.tex`, lines 3–55:
  `isIntegrableKernelDT_of_exp_bound`, `tsum_tsum_abs_le_of_exp_bound`, `abs_kernelTCDT_le`,
  `abs_kernelDCDT_le`, `abs_kernelSSDT_le`, `isIntegrableKernelDT_kernelTCDT`,
  `isIntegrableKernelDT_kernelDCDT`, `isIntegrableKernelDT_kernelSSDT`.
* `sec_99_Appendix.tex`, lines 580–747:
  `phiZeroTCDT`, `phiZeroDCDT`, `phiZeroSSDT`, `normPhiZeroTCDT`, `normPhiZeroDCDT`,
  `normPhiZeroSSDT`, `tsum_kernelTCDT_eq_phiZeroTCDT`, `tsum_kernelDCDT_eq_phiZeroDCDT`,
  `tsum_kernelSSDT_eq_phiZeroSSDT`, `tsum_phiZeroTCDT_eq_normPhiZeroTCDT`,
  `tsum_phiZeroDCDT_eq_normPhiZeroDCDT`, `tsum_phiZeroSSDT_eq_normPhiZeroSSDT`,
  `tsum_tsum_kernelTCDT_eq_normPhiZeroTCDT`, `tsum_tsum_kernelDCDT_eq_normPhiZeroDCDT`,
  `tsum_tsum_kernelSSDT_eq_normPhiZeroSSDT`, `isNonzeroIntegralKernelDT_kernelTCDT`,
  `isNonzeroIntegralKernelDT_kernelDCDT`, `isNonzeroIntegralKernelDT_kernelSSDT`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00409

open scoped BigOperators
open MeasureTheory

/-! ### Section 1: Standard Discrete-Time Kernels -/

section StandardDiscreteTimeKernels

/-- The discrete-time Tuned/Correlated (TC) kernel on `ℕ × ℕ`: `k^{TC}(s, t) = α^{max(s, t)}`. -/
def kernelTCDT (α : ℝ) (s t : ℕ) : ℝ := α ^ max s t

/-- Definitional expansion of `kernelTCDT`. -/
theorem kernelTCDT_def (α : ℝ) : kernelTCDT α = fun s t ↦ α ^ max s t := by rfl

@[simp, grind =]
theorem kernelTCDT_apply (α : ℝ) (s t : ℕ) : kernelTCDT α s t = α ^ max s t := by rfl

/-- The discrete-time TC kernel is symmetric in `(s, t)`. -/
theorem kernelTCDT_symm (α : ℝ) (s t : ℕ) : kernelTCDT α s t = kernelTCDT α t s := by
  simp [max_comm]

/-- For `0 ≤ α`, the discrete-time TC kernel is non-negative everywhere on `ℕ × ℕ`. -/
theorem kernelTCDT_nonneg {α : ℝ} (hα : 0 ≤ α) (s t : ℕ) : 0 ≤ kernelTCDT α s t := by
  rw [kernelTCDT_apply]; exact pow_nonneg hα (max s t)

/-- For `s ≤ t`, `kernelTCDT α s t = α ^ t`. -/
theorem kernelTCDT_of_le (α : ℝ) {s t : ℕ} (h : s ≤ t) : kernelTCDT α s t = α ^ t := by
  rw [kernelTCDT_apply, Nat.max_eq_right h]

/-- For `t ≤ s`, `kernelTCDT α s t = α ^ s`. -/
theorem kernelTCDT_of_ge (α : ℝ) {s t : ℕ} (h : t ≤ s) : kernelTCDT α s t = α ^ s := by
  rw [kernelTCDT_apply, Nat.max_eq_left h]

/-- Diagonal evaluation `kernelTCDT α t t = α ^ t`. -/
theorem kernelTCDT_self (α : ℝ) (t : ℕ) : kernelTCDT α t t = α ^ t := by simp

/-- The discrete-time Diagonally/Correlated (DC) kernel on `ℕ × ℕ`:
`k^{DC}(s, t) = α^{max(s, t)} γ^{|s - t|}`. -/
def kernelDCDT (α γ : ℝ) (s t : ℕ) : ℝ := α ^ max s t * γ ^ (max s t - min s t)

/-- Definitional expansion of `kernelDCDT`. -/
theorem kernelDCDT_def (α γ : ℝ) :
    kernelDCDT α γ = fun s t ↦ α ^ max s t * γ ^ (max s t - min s t) := by rfl

@[simp, grind =]
theorem kernelDCDT_apply (α γ : ℝ) (s t : ℕ) :
    kernelDCDT α γ s t = α ^ max s t * γ ^ (max s t - min s t) := by rfl

/-- Equivalence of `kernelDCDT` with the integer absolute-difference exponent `|(s : ℤ) - (t : ℤ)|`.
-/
theorem kernelDCDT_eq_natAbs (α γ : ℝ) (s t : ℕ) :
    kernelDCDT α γ s t = α ^ max s t * γ ^ Int.natAbs ((s : ℤ) - (t : ℤ)) := by
  rw [kernelDCDT_apply]; congr 2; omega

/-- The discrete-time DC kernel is symmetric in `(s, t)`. -/
theorem kernelDCDT_symm (α γ : ℝ) (s t : ℕ) : kernelDCDT α γ s t = kernelDCDT α γ t s := by
  simp [max_comm, min_comm]

/-- Setting `γ = 1` in the discrete-time DC kernel recovers the discrete-time TC kernel. -/
@[simp, grind =]
theorem kernelDCDT_one_eq_kernelTCDT (α : ℝ) : kernelDCDT α 1 = kernelTCDT α := by
  ext s t; simp

/-- For `s ≤ t`, `kernelDCDT α γ s t = α ^ t * γ ^ (t - s)`. -/
theorem kernelDCDT_of_le (α γ : ℝ) {s t : ℕ} (h : s ≤ t) :
    kernelDCDT α γ s t = α ^ t * γ ^ (t - s) := by
  rw [kernelDCDT_apply, Nat.max_eq_right h, Nat.min_eq_left h]

/-- For `t ≤ s`, `kernelDCDT α γ s t = α ^ s * γ ^ (s - t)`. -/
theorem kernelDCDT_of_ge (α γ : ℝ) {s t : ℕ} (h : t ≤ s) :
    kernelDCDT α γ s t = α ^ s * γ ^ (s - t) := by
  rw [kernelDCDT_apply, Nat.max_eq_left h, Nat.min_eq_right h]

/-- Diagonal evaluation `kernelDCDT α γ t t = α ^ t`. -/
theorem kernelDCDT_self (α γ : ℝ) (t : ℕ) : kernelDCDT α γ t t = α ^ t := by simp

/-- The discrete-time Stable Spline (SS) kernel on `ℕ × ℕ`:
`k^{SS}(s, t) = α^{max(s, t) + s + t} - (1 / 3) α^{3 max(s, t)}`. -/
noncomputable def kernelSSDT (α : ℝ) (s t : ℕ) : ℝ :=
  α ^ (max s t + s + t) - (1 / 3 : ℝ) * α ^ (3 * max s t)

/-- Definitional expansion of `kernelSSDT`. -/
theorem kernelSSDT_def (α : ℝ) :
    kernelSSDT α = fun s t ↦ α ^ (max s t + s + t) - (1 / 3 : ℝ) * α ^ (3 * max s t) := by rfl

@[simp, grind =]
theorem kernelSSDT_apply (α : ℝ) (s t : ℕ) :
    kernelSSDT α s t = α ^ (max s t + s + t) - (1 / 3 : ℝ) * α ^ (3 * max s t) := by rfl

/-- The discrete-time SS kernel is symmetric in `(s, t)`. -/
theorem kernelSSDT_symm (α : ℝ) (s t : ℕ) : kernelSSDT α s t = kernelSSDT α t s := by
  simp [max_comm, add_assoc, add_comm s t]

/-- For `s ≤ t`, `kernelSSDT α s t = α ^ (2 * t + s) - (1 / 3) * α ^ (3 * t)`. -/
theorem kernelSSDT_of_le (α : ℝ) {s t : ℕ} (h : s ≤ t) :
    kernelSSDT α s t = α ^ (2 * t + s) - (1 / 3 : ℝ) * α ^ (3 * t) := by
  rw [kernelSSDT_apply, Nat.max_eq_right h, show t + s + t = 2 * t + s by omega]

/-- For `t ≤ s`, `kernelSSDT α s t = α ^ (2 * s + t) - (1 / 3) * α ^ (3 * s)`. -/
theorem kernelSSDT_of_ge (α : ℝ) {s t : ℕ} (h : t ≤ s) :
    kernelSSDT α s t = α ^ (2 * s + t) - (1 / 3 : ℝ) * α ^ (3 * s) := by
  rw [kernelSSDT_apply, Nat.max_eq_left h, show s + s + t = 2 * s + t by omega]

/-- Diagonal evaluation `kernelSSDT α t t = (2 / 3) * α ^ (3 * t)`. -/
theorem kernelSSDT_self (α : ℝ) (t : ℕ) : kernelSSDT α t t = (2 / 3 : ℝ) * α ^ (3 * t) := by
  rw [kernelSSDT_of_le α le_rfl, show 2 * t + t = 3 * t by omega]; ring

end StandardDiscreteTimeKernels

/-! ### Section 2: Mercer Positivity of the Standard Discrete-Time Kernels -/

section MercerPositivityDT

private lemma sum_sum_mul_eq_mul_sq (m : ℕ) (c : ℝ) (b : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, c * b i * b j) = c * (∑ i : Fin m, b i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For any non-negative tuple `x : Fin m → ℝ` and weights `a : Fin m → ℝ`, the `min`-kernel
quadratic form `∑_i ∑_j a_i min(x_i, x_j) a_j` is non-negative. -/
theorem posSemidef_min_of_nonneg (m : ℕ) (x : Fin m → ℝ) (hx : ∀ i : Fin m, 0 ≤ x i)
    (a : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, a i * min (x i) (x j) * a j := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    let c : ℝ := x i₀
    let y : Fin (m + 1) → ℝ := fun i ↦ x i - c
    have hc : 0 ≤ c := hx i₀
    have hy : ∀ i : Fin (m + 1), 0 ≤ y i := fun i ↦ sub_nonneg.mpr (hi₀ i (Finset.mem_univ i))
    have hy₀ : y i₀ = 0 := sub_self (x i₀)
    have hmin : ∀ i j : Fin (m + 1), min (x i) (x j) = c + min (y i) (y j) := fun i j ↦ by
      rcases le_total (x i) (x j) with hij | hji
      · rw [min_eq_left hij, min_eq_left (sub_le_sub_right hij c)]; ring
      · rw [min_eq_right hji, min_eq_right (sub_le_sub_right hji c)]; ring
    have hsplit :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a i * min (x i) (x j) * a j) =
          c * (∑ i : Fin (m + 1), a i) ^ 2 +
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a i * min (y i) (y j) * a j := by
      rw [← sum_sum_mul_eq_mul_sq (m + 1) c a, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hmin i j]; ring
    have hrem :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a i * min (y i) (y j) * a j) =
          ∑ k : Fin m, ∑ l : Fin m,
            a (i₀.succAbove k) * min (y (i₀.succAbove k)) (y (i₀.succAbove l)) *
              a (i₀.succAbove l) := by
      rw [Fin.sum_univ_succAbove _ i₀]
      have hrow0 : (∑ j : Fin (m + 1), a i₀ * min (y i₀) (y j) * a j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hy₀, min_eq_left (hy j), mul_zero, zero_mul]
      rw [hrow0, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_succAbove _ i₀, hy₀, min_eq_right (hy (i₀.succAbove k)), mul_zero, zero_mul,
        zero_add]
    rw [hsplit, hrem]
    exact add_nonneg (mul_nonneg hc (sq_nonneg _))
      (ih (fun k ↦ y (i₀.succAbove k)) (fun k ↦ hy (i₀.succAbove k)) (fun k ↦ a (i₀.succAbove k)))

private lemma pow_max_eq_min_pow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s t : ℕ) :
    α ^ max s t = min (α ^ s) (α ^ t) := by
  rcases le_total s t with hst | hts
  · rw [Nat.max_eq_right hst, min_eq_right (pow_le_pow_of_le_one hα0 hα1 hst)]
  · rw [Nat.max_eq_left hts, min_eq_left (pow_le_pow_of_le_one hα0 hα1 hts)]

/-- For `0 < α < 1`, the discrete-time Tuned/Correlated kernel `kernelTCDT α` is a Mercer kernel. -/
theorem isMercerKernel_kernelTCDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsMercerKernel (kernelTCDT α) where
  symm := kernelTCDT_symm α
  ne_zero := ⟨0, 0, by simp⟩
  posSemidef m t a := by
    have hcongr :
        (∑ i : Fin m, ∑ j : Fin m, a i * kernelTCDT α (t i) (t j) * a j) =
          ∑ i : Fin m, ∑ j : Fin m, a i * min (α ^ t i) (α ^ t j) * a j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [kernelTCDT_apply, pow_max_eq_min_pow hα0.le hα1.le]
    rw [hcongr]
    exact posSemidef_min_of_nonneg m (fun i ↦ α ^ t i) (fun i ↦ pow_nonneg hα0.le (t i)) a

private lemma rpow_neg_half_eq_inv_sqrt {α : ℝ} (hα : 0 ≤ α) :
    α ^ (-(1 / 2 : ℝ)) = (Real.sqrt α)⁻¹ := by
  rw [Real.rpow_neg hα, ← Real.sqrt_eq_rpow]

private lemma kernelDCDT_eq_rescaled_kernelTCDT {α γ : ℝ} (hγ : γ ≠ 0) (s t : ℕ) :
    kernelDCDT α γ s t = (γ⁻¹) ^ s * kernelTCDT (α * γ ^ 2) s t * (γ⁻¹) ^ t := by
  wlog hst : s ≤ t generalizing s t
  · rw [kernelDCDT_symm, kernelTCDT_symm, this t s (le_of_not_ge hst)]; ring
  rw [kernelDCDT_of_le α γ hst, kernelTCDT_of_le (α * γ ^ 2) hst, mul_pow, ← pow_mul]
  have hexp : 2 * t = (t - s) + (s + t) := by omega
  calc
    α ^ t * γ ^ (t - s) = α ^ t * (γ ^ (t - s) * (γ ^ (s + t) * (γ ^ (s + t))⁻¹)) := by
      rw [mul_inv_cancel₀ (pow_ne_zero (s + t) hγ), mul_one]
    _ = (γ⁻¹) ^ s * (α ^ t * γ ^ (2 * t)) * (γ⁻¹) ^ t := by
      rw [← mul_assoc (γ ^ (t - s)), ← pow_add, ← hexp, inv_pow, pow_add]; ring

/-- For `0 < α < 1` and `|γ| < α ^ (-(1 / 2 : ℝ))`, the discrete-time Diagonally/Correlated kernel
`kernelDCDT α γ` is a Mercer kernel. -/
theorem isMercerKernel_kernelDCDT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ))) :
    IsMercerKernel (kernelDCDT α γ) where
  symm := kernelDCDT_symm α γ
  ne_zero := ⟨0, 0, by simp⟩
  posSemidef m t a := by
    by_cases hγ0 : γ = 0
    · subst hγ0
      let S : Finset ℕ := Finset.univ.image t
      have hdiag : ∀ i j : Fin m,
          a i * kernelDCDT α 0 (t i) (t j) * a j =
            ∑ s ∈ S, α ^ s * (if t i = s then a i else 0) * (if t j = s then a j else 0) := by
        intro i j
        rw [Finset.sum_eq_single (t i)]
        · by_cases hij : t i = t j
          · simp only [← hij, kernelDCDT_apply, max_self, min_self, tsub_self, pow_zero, mul_one,
              ↓reduceIte]
            ring
          · simp [Ne.symm hij, kernelDCDT_apply,
              zero_pow (show max (t i) (t j) - min (t i) (t j) ≠ 0 by omega)]
        · intro s _ hsi; simp [Ne.symm hsi]
        · intro hmem; exact False.elim (hmem (Finset.mem_image_of_mem t (Finset.mem_univ i)))
      have hswap : ∀ i : Fin m,
          (∑ j : Fin m, ∑ s ∈ S,
              α ^ s * (if t i = s then a i else 0) * (if t j = s then a j else 0)) =
            ∑ s ∈ S, ∑ j : Fin m,
              α ^ s * (if t i = s then a i else 0) * (if t j = s then a j else 0) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hdiag, hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun s _ ↦ ?_
      rw [sum_sum_mul_eq_mul_sq]
      exact mul_nonneg (pow_nonneg hα0.le s) (sq_nonneg _)
    · have hβ0 : 0 < α * γ ^ 2 := mul_pos hα0 (sq_pos_of_ne_zero hγ0)
      have hβ1 : α * γ ^ 2 < 1 := by
        rcases le_or_gt |γ| 1 with hle1 | hgt1
        · have hγsq : γ ^ 2 ≤ 1 := by
            rw [← sq_abs]
            simpa using pow_le_pow_left₀ (abs_nonneg γ) hle1 2
          exact lt_of_le_of_lt (mul_le_of_le_one_right hα0.le hγsq) hα1
        · have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
          have hγ_inv : |γ| < (Real.sqrt α)⁻¹ := by rwa [rpow_neg_half_eq_inv_sqrt hα0.le] at hγ
          have hprod_lt : |γ| * Real.sqrt α < 1 := by
            calc
              |γ| * Real.sqrt α < (Real.sqrt α)⁻¹ * Real.sqrt α :=
                mul_lt_mul_of_pos_right hγ_inv hsqrt_pos
              _ = 1 := inv_mul_cancel₀ (ne_of_gt hsqrt_pos)
          have hsq : (|γ| * Real.sqrt α) ^ 2 < 1 ^ 2 :=
            pow_lt_pow_left₀ hprod_lt (mul_nonneg (le_of_lt (lt_trans zero_lt_one hgt1))
              hsqrt_pos.le) (by decide)
          rwa [mul_pow, sq_abs, Real.sq_sqrt hα0.le, one_pow, mul_comm] at hsq
      have hcongr :
          (∑ i : Fin m, ∑ j : Fin m, a i * kernelDCDT α γ (t i) (t j) * a j) =
            ∑ i : Fin m, ∑ j : Fin m,
              (a i * (γ⁻¹) ^ t i) * kernelTCDT (α * γ ^ 2) (t i) (t j) *
                (a j * (γ⁻¹) ^ t j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [kernelDCDT_eq_rescaled_kernelTCDT hγ0]; ring
      rw [hcongr]
      exact (isMercerKernel_kernelTCDT hβ0 hβ1).posSemidef m t (fun i ↦ a i * (γ⁻¹) ^ t i)

private lemma integral_hinge_prod_eq_min_cubic {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) :
    2 * (∫ u in (0 : ℝ)..1, max (x - u) 0 * max (y - u) 0) =
      x * y * min x y - (1 / 3 : ℝ) * (min x y) ^ 3 := by
  let z : ℝ := min x y
  have hz0 : 0 ≤ z := le_min hx0 hy0
  have hz1 : z ≤ 1 := le_trans (min_le_left x y) hx1
  let f : ℝ → ℝ := fun u ↦ max (x - u) 0 * max (y - u) 0
  have hf_cont : Continuous f := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 z) (hf_cont.intervalIntegrable (μ := volume) z 1)
  have htail : (∫ u in z..1, f u) = 0 := by
    have hzero : Set.EqOn f (fun _ ↦ 0) (Set.uIcc z 1) := fun u hu ↦ by
      rw [Set.uIcc_of_le hz1] at hu
      rcases min_choice x y with hzx | hzy
      · simp [f, max_eq_right (show x - u ≤ 0 by linarith [hu.1, hzx])]
      · simp [f, max_eq_right (show y - u ≤ 0 by linarith [hu.1, hzy])]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hhead_congr :
      (∫ u in (0 : ℝ)..z, f u) = ∫ u in (0 : ℝ)..z, (x - u) * (y - u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hz0] at hu
    simp [f, max_eq_left (sub_nonneg.mpr (le_trans hu.2 (min_le_left x y))),
      max_eq_left (sub_nonneg.mpr (le_trans hu.2 (min_le_right x y)))]
  let F : ℝ → ℝ := fun u ↦ x * y * u - (x + y) / 2 * u ^ 2 + (1 / 3 : ℝ) * u ^ 3
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) z, HasDerivAt F ((x - u) * (y - u)) u := fun u _ ↦ by
    have hd1 : HasDerivAt (fun v : ℝ ↦ x * y * v) (x * y * 1) u :=
      (hasDerivAt_id u).const_mul (x * y)
    have hd2 : HasDerivAt (fun v : ℝ ↦ (x + y) / 2 * v ^ 2)
        ((x + y) / 2 * ((2 : ℕ) * u ^ (2 - 1))) u := (hasDerivAt_pow 2 u).const_mul ((x + y) / 2)
    have hd3 : HasDerivAt (fun v : ℝ ↦ (1 / 3 : ℝ) * v ^ 3)
        ((1 / 3 : ℝ) * ((3 : ℕ) * u ^ (3 - 1))) u := (hasDerivAt_pow 3 u).const_mul (1 / 3 : ℝ)
    convert (hd1.sub hd2).add hd3 using 1
    push_cast; ring
  have hint_poly : IntervalIntegrable (fun u : ℝ ↦ (x - u) * (y - u)) volume 0 z :=
    (by fun_prop : Continuous fun u : ℝ ↦ (x - u) * (y - u)).intervalIntegrable 0 z
  rw [← hsplit, htail, add_zero, hhead_congr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_poly]
  simp only [F, z]
  rcases min_choice x y with h | h <;> (rw [h]; ring)

private lemma kernelSSDT_eq_integral_hinge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s t : ℕ) :
    kernelSSDT α s t =
      2 * ∫ u in (0 : ℝ)..1, max (α ^ s - u) 0 * max (α ^ t - u) 0 := by
  rw [integral_hinge_prod_eq_min_cubic (pow_nonneg hα0.le s) (pow_le_one₀ hα0.le hα1.le)
    (pow_nonneg hα0.le t), ← pow_max_eq_min_pow hα0.le hα1.le s t, kernelSSDT_apply, ← pow_mul,
    mul_comm (max s t) 3, ← pow_add, ← pow_add, show s + t + max s t = max s t + s + t by omega]

/-- For `0 < α < 1`, the discrete-time Stable Spline kernel `kernelSSDT α` is a Mercer kernel. -/
theorem isMercerKernel_kernelSSDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsMercerKernel (kernelSSDT α) where
  symm := kernelSSDT_symm α
  ne_zero := ⟨0, 0, by norm_num [kernelSSDT]⟩
  posSemidef m t a := by
    have hterm : ∀ i j : Fin m,
        a i * kernelSSDT α (t i) (t j) * a j =
          ∫ u in (0 : ℝ)..1,
            2 * (a i * max (α ^ t i - u) 0) * (a j * max (α ^ t j - u) 0) := fun i j ↦ by
      rw [kernelSSDT_eq_integral_hinge hα0 hα1 (t i) (t j),
        show a i * (2 * ∫ u in (0 : ℝ)..1, max (α ^ t i - u) 0 * max (α ^ t j - u) 0) * a j =
          (2 * a i * a j) * ∫ u in (0 : ℝ)..1, max (α ^ t i - u) 0 * max (α ^ t j - u) 0 by ring,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    have hint_ij : ∀ (i j : Fin m),
        IntervalIntegrable
          (fun u : ℝ ↦ 2 * (a i * max (α ^ t i - u) 0) * (a j * max (α ^ t j - u) 0))
          volume 0 1 := fun i j ↦
      (by fun_prop : Continuous fun u : ℝ ↦
        2 * (a i * max (α ^ t i - u) 0) * (a j * max (α ^ t j - u) 0)).intervalIntegrable 0 1
    have hinner : ∀ i : Fin m,
        (∑ j : Fin m, ∫ u in (0 : ℝ)..1,
            2 * (a i * max (α ^ t i - u) 0) * (a j * max (α ^ t j - u) 0)) =
          ∫ u in (0 : ℝ)..1, ∑ j : Fin m,
            2 * (a i * max (α ^ t i - u) 0) * (a j * max (α ^ t j - u) 0) := fun i ↦
      (intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij i j).symm
    have hint_i : ∀ i : Fin m,
        IntervalIntegrable
          (fun u : ℝ ↦ ∑ j : Fin m,
            2 * (a i * max (α ^ t i - u) 0) * (a j * max (α ^ t j - u) 0))
          volume 0 1 := fun i ↦
      (by fun_prop : Continuous fun u : ℝ ↦ ∑ j : Fin m,
        2 * (a i * max (α ^ t i - u) 0) * (a j * max (α ^ t j - u) 0)).intervalIntegrable 0 1
    simp_rw [hterm, hinner]
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
    have hsq :
        (∫ u in (0 : ℝ)..1, ∑ i : Fin m, ∑ j : Fin m,
            2 * (a i * max (α ^ t i - u) 0) * (a j * max (α ^ t j - u) 0)) =
          ∫ u in (0 : ℝ)..1, 2 * (∑ i : Fin m, a i * max (α ^ t i - u) 0) ^ 2 :=
      intervalIntegral.integral_congr fun u _ ↦
        sum_sum_mul_eq_mul_sq m 2 (fun i ↦ a i * max (α ^ t i - u) 0)
    rw [hsq]
    exact intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ by positivity

end MercerPositivityDT

/-! ### Section 3: Exponential Decay Bounds and Integrability of Standard Discrete-Time Kernels -/

section ExponentialDecayAndIntegrabilityDT

private lemma sqrt_lt_one_of_lt_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Real.sqrt α < 1 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hα0 hα1

private lemma tsum_exp_majorant_row {α C : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (s : ℕ) :
    (∑' t : ℕ, C * (Real.sqrt α) ^ (s + t)) =
      (C * (1 - Real.sqrt α)⁻¹) * (Real.sqrt α) ^ s := by
  have hrow : (fun t : ℕ ↦ C * (Real.sqrt α) ^ (s + t)) =
      fun t : ℕ ↦ (C * (Real.sqrt α) ^ s) * (Real.sqrt α) ^ t := by
    ext t; rw [pow_add, mul_assoc]
  rw [hrow, tsum_mul_left,
    tsum_geometric_of_lt_one (Real.sqrt_nonneg α) (sqrt_lt_one_of_lt_one hα0 hα1)]
  ring

private lemma summable_uncurry_exp_majorant {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C) :
    Summable (fun p : ℕ × ℕ ↦ C * (Real.sqrt α) ^ (p.1 + p.2)) := by
  have hgeom : Summable (fun n : ℕ ↦ (Real.sqrt α) ^ n) :=
    summable_geometric_of_lt_one (Real.sqrt_nonneg α) (sqrt_lt_one_of_lt_one hα0.le hα1)
  rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg hC (pow_nonneg (Real.sqrt_nonneg α) _))]
  refine ⟨fun s ↦ ?_, ?_⟩
  · simpa only [pow_add, mul_assoc] using hgeom.mul_left (C * (Real.sqrt α) ^ s)
  · simpa only [tsum_exp_majorant_row hα0.le hα1] using hgeom.mul_left (C * (1 - Real.sqrt α)⁻¹)

/-- If `0 < α < 1`, `0 ≤ C`, and `|k s t| ≤ C * (Real.sqrt α) ^ (s + t)` for all `s, t ∈ ℕ`, then
`k` is an integrable discrete-time kernel (`IsIntegrableKernelDT k`). -/
theorem isIntegrableKernelDT_of_exp_bound {k : ℕ → ℕ → ℝ} {α C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hk : ∀ s t : ℕ, |k s t| ≤ C * (Real.sqrt α) ^ (s + t)) :
    IsIntegrableKernelDT k := by
  rw [isIntegrableKernelDT_iff]
  exact Summable.of_nonneg_of_le (fun p ↦ abs_nonneg (k p.1 p.2)) (fun p ↦ hk p.1 p.2)
    (summable_uncurry_exp_majorant hα0 hα1 hC)

/-- If `0 < α < 1`, `0 ≤ C`, and `|k s t| ≤ C * (Real.sqrt α) ^ (s + t)` for all `s, t ∈ ℕ`, then
the iterated absolute sum satisfies `∑' s : ℕ, ∑' t : ℕ, |k s t| ≤ C / (1 - √α) ^ 2`. -/
theorem tsum_tsum_abs_le_of_exp_bound {k : ℕ → ℕ → ℝ} {α C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hk : ∀ s t : ℕ, |k s t| ≤ C * (Real.sqrt α) ^ (s + t)) :
    (∑' s : ℕ, ∑' t : ℕ, |k s t|) ≤ C / (1 - Real.sqrt α) ^ 2 := by
  have hsqrt1 : Real.sqrt α < 1 := sqrt_lt_one_of_lt_one hα0.le hα1
  have hsub : 1 - Real.sqrt α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hsqrt1)
  have hmaj := summable_uncurry_exp_majorant hα0 hα1 hC
  have hint := isIntegrableKernelDT_of_exp_bound hα0 hα1 hC hk
  calc
    (∑' s : ℕ, ∑' t : ℕ, |k s t|) ≤
        ∑' s : ℕ, ∑' t : ℕ, C * (Real.sqrt α) ^ (s + t) :=
      Summable.tsum_le_tsum
        (fun s ↦ Summable.tsum_le_tsum (fun t ↦ hk s t) (hint.summable_abs_row s)
          (hmaj.prod_factor s))
        hint.summable_tsum_abs_row hmaj.prod
    _ = (C * (1 - Real.sqrt α)⁻¹) * ∑' s : ℕ, (Real.sqrt α) ^ s := by
      simp_rw [tsum_exp_majorant_row hα0.le hα1]; exact tsum_mul_left
    _ = C / (1 - Real.sqrt α) ^ 2 := by
      rw [tsum_geometric_of_lt_one (Real.sqrt_nonneg α) hsqrt1]; field_simp

/-- For `0 < α < 1` and `s, t ∈ ℕ`, the discrete-time TC kernel satisfies the exponential bound
`|kernelTCDT α s t| ≤ (√α) ^ (s + t)`. -/
theorem abs_kernelTCDT_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s t : ℕ) :
    |kernelTCDT α s t| ≤ (Real.sqrt α) ^ (s + t) := by
  have hα_eq : α ^ max s t = (Real.sqrt α) ^ (2 * max s t) := by
    rw [pow_mul, Real.sq_sqrt hα0.le]
  rw [kernelTCDT_apply, abs_of_nonneg (pow_nonneg hα0.le _), hα_eq]
  exact pow_le_pow_of_le_one (Real.sqrt_nonneg α) (sqrt_lt_one_of_lt_one hα0.le hα1).le (by omega)

/-- For `0 < α`, `|γ| ≤ α ^ (-(1 / 2 : ℝ))`, and `s, t ∈ ℕ`, the discrete-time DC kernel satisfies
the exponential bound `|kernelDCDT α γ s t| ≤ (√α) ^ (s + t)`. -/
theorem abs_kernelDCDT_le {α γ : ℝ} (hα0 : 0 < α) (hγ : |γ| ≤ α ^ (-(1 / 2 : ℝ)))
    (s t : ℕ) :
    |kernelDCDT α γ s t| ≤ (Real.sqrt α) ^ (s + t) := by
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hγ_inv : |γ| ≤ (Real.sqrt α)⁻¹ := by rwa [rpow_neg_half_eq_inv_sqrt hα0.le] at hγ
  have hpow_ne : (Real.sqrt α) ^ (max s t - min s t) ≠ 0 := pow_ne_zero _ (ne_of_gt hsqrt_pos)
  rw [kernelDCDT_apply, abs_mul, abs_of_nonneg (pow_nonneg hα0.le _), abs_pow]
  calc
    α ^ max s t * |γ| ^ (max s t - min s t) ≤
        α ^ max s t * ((Real.sqrt α)⁻¹) ^ (max s t - min s t) := by gcongr
    _ = ((Real.sqrt α) ^ (2 * max s t)) * ((Real.sqrt α) ^ (max s t - min s t))⁻¹ := by
      rw [pow_mul, Real.sq_sqrt hα0.le, inv_pow]
    _ = (Real.sqrt α) ^ (s + t) := by
      rw [show 2 * max s t = (s + t) + (max s t - min s t) by omega, pow_add, mul_assoc,
        mul_inv_cancel₀ hpow_ne, mul_one]

/-- For `0 < α < 1` and `s, t ∈ ℕ`, the discrete-time SS kernel satisfies the exponential bound
`|kernelSSDT α s t| ≤ (4 / 3) * (√α) ^ (s + t)`. -/
theorem abs_kernelSSDT_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s t : ℕ) :
    |kernelSSDT α s t| ≤ (4 / 3 : ℝ) * (Real.sqrt α) ^ (s + t) := by
  have h1 : α ^ (max s t + s + t) ≤ α ^ max s t :=
    pow_le_pow_of_le_one hα0.le hα1.le (by omega)
  have h2 : α ^ (3 * max s t) ≤ α ^ max s t :=
    pow_le_pow_of_le_one hα0.le hα1.le (by omega)
  have h3 : α ^ max s t ≤ (Real.sqrt α) ^ (s + t) := by
    simpa [abs_of_nonneg (pow_nonneg hα0.le _)] using abs_kernelTCDT_le hα0 hα1 s t
  rw [kernelSSDT_apply]
  calc
    |α ^ (max s t + s + t) - (1 / 3 : ℝ) * α ^ (3 * max s t)| ≤
        |α ^ (max s t + s + t)| + |(1 / 3 : ℝ) * α ^ (3 * max s t)| := abs_sub _ _
    _ = α ^ (max s t + s + t) + (1 / 3 : ℝ) * α ^ (3 * max s t) := by
      rw [abs_of_nonneg (pow_nonneg hα0.le _),
        abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hα0.le _))]
    _ ≤ (Real.sqrt α) ^ (s + t) + (1 / 3 : ℝ) * (Real.sqrt α) ^ (s + t) := by
      linarith [le_trans h1 h3, le_trans h2 h3]
    _ = (4 / 3 : ℝ) * (Real.sqrt α) ^ (s + t) := by ring

/-- For `0 < α < 1`, the discrete-time TC kernel is an integrable kernel on `ℕ × ℕ`. -/
theorem isIntegrableKernelDT_kernelTCDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsIntegrableKernelDT (kernelTCDT α) :=
  isIntegrableKernelDT_of_exp_bound hα0 hα1 zero_le_one fun s t ↦ by
    simpa using abs_kernelTCDT_le hα0 hα1 s t

/-- For `0 < α < 1` and `|γ| < α ^ (-(1 / 2 : ℝ))`, the discrete-time DC kernel is an integrable
kernel on `ℕ × ℕ`. -/
theorem isIntegrableKernelDT_kernelDCDT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ))) :
    IsIntegrableKernelDT (kernelDCDT α γ) :=
  isIntegrableKernelDT_of_exp_bound hα0 hα1 zero_le_one fun s t ↦ by
    simpa using abs_kernelDCDT_le hα0 hγ.le s t

/-- For `0 < α < 1`, the discrete-time SS kernel is an integrable kernel on `ℕ × ℕ`. -/
theorem isIntegrableKernelDT_kernelSSDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsIntegrableKernelDT (kernelSSDT α) :=
  isIntegrableKernelDT_of_exp_bound hα0 hα1 (by positivity : (0 : ℝ) ≤ 4 / 3)
    (abs_kernelSSDT_le hα0 hα1)

/-- For `0 < α < 1`, `∑' s : ℕ, ∑' t : ℕ, |kernelTCDT α s t| ≤ 1 / (1 - √α) ^ 2`. -/
theorem tsum_tsum_abs_kernelTCDT_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' s : ℕ, ∑' t : ℕ, |kernelTCDT α s t|) ≤ 1 / (1 - Real.sqrt α) ^ 2 :=
  tsum_tsum_abs_le_of_exp_bound hα0 hα1 zero_le_one fun s t ↦ by
    simpa using abs_kernelTCDT_le hα0 hα1 s t

/-- For `0 < α < 1` and `|γ| < α ^ (-(1 / 2 : ℝ))`,
`∑' s : ℕ, ∑' t : ℕ, |kernelDCDT α γ s t| ≤ 1 / (1 - √α) ^ 2`. -/
theorem tsum_tsum_abs_kernelDCDT_le {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ))) :
    (∑' s : ℕ, ∑' t : ℕ, |kernelDCDT α γ s t|) ≤ 1 / (1 - Real.sqrt α) ^ 2 :=
  tsum_tsum_abs_le_of_exp_bound hα0 hα1 zero_le_one fun s t ↦ by
    simpa using abs_kernelDCDT_le hα0 hγ.le s t

/-- For `0 < α < 1`, `∑' s : ℕ, ∑' t : ℕ, |kernelSSDT α s t| ≤ (4 / 3) / (1 - √α) ^ 2`. -/
theorem tsum_tsum_abs_kernelSSDT_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' s : ℕ, ∑' t : ℕ, |kernelSSDT α s t|) ≤ (4 / 3 : ℝ) / (1 - Real.sqrt α) ^ 2 :=
  tsum_tsum_abs_le_of_exp_bound hα0 hα1 (by positivity : (0 : ℝ) ≤ 4 / 3)
    (abs_kernelSSDT_le hα0 hα1)

end ExponentialDecayAndIntegrabilityDT

/-! ### Section 4: Closed-Form Steady-State Representer `φ₀`, Squared Norm `‖φ₀‖²`, and
Non-Zero Integral Assumption -/

section ClosedFormSteadyStateDT

/-- Closed-form discrete-time steady-state gain representer `φ_{0,t}` for the TC kernel:
`φ_{0,t} = (t + 1 / (1 - α)) α^t`. -/
noncomputable def phiZeroTCDT (α : ℝ) (t : ℕ) : ℝ := ((t : ℝ) + 1 / (1 - α)) * α ^ t

/-- Definitional expansion of `phiZeroTCDT`. -/
theorem phiZeroTCDT_def (α : ℝ) (t : ℕ) :
    phiZeroTCDT α t = ((t : ℝ) + 1 / (1 - α)) * α ^ t := by rfl

/-- Closed-form discrete-time steady-state gain representer `φ_{0,t}` for the DC kernel, extended
continuously at `γ = 1` via `phiZeroTCDT α t`:
`φ_{0,t} = ((γ - γ^{t + 1}) / (1 - γ) + 1 / (1 - α γ)) α^t` for `γ ≠ 1`, and `phiZeroTCDT α t`
for `γ = 1`. -/
noncomputable def phiZeroDCDT (α γ : ℝ) (t : ℕ) : ℝ :=
  if γ = 1 then phiZeroTCDT α t
  else ((γ - γ ^ (t + 1)) / (1 - γ) + 1 / (1 - α * γ)) * α ^ t

/-- Definitional expansion of `phiZeroDCDT`. -/
theorem phiZeroDCDT_def (α γ : ℝ) (t : ℕ) :
    phiZeroDCDT α γ t =
      if γ = 1 then phiZeroTCDT α t
      else ((γ - γ ^ (t + 1)) / (1 - γ) + 1 / (1 - α * γ)) * α ^ t := by rfl

/-- At `γ = 1`, `phiZeroDCDT α 1 t = phiZeroTCDT α t`. -/
@[simp, grind =]
theorem phiZeroDCDT_one (α : ℝ) (t : ℕ) :
    phiZeroDCDT α 1 t = phiZeroTCDT α t := by
  simp [phiZeroDCDT]

/-- For `γ ≠ 1`, `phiZeroDCDT α γ t = ((γ - γ ^ (t + 1)) / (1 - γ) + 1 / (1 - α * γ)) * α ^ t`.
-/
theorem phiZeroDCDT_of_ne_one {α γ : ℝ} (hγ1 : γ ≠ 1) (t : ℕ) :
    phiZeroDCDT α γ t = ((γ - γ ^ (t + 1)) / (1 - γ) + 1 / (1 - α * γ)) * α ^ t := by
  simp [phiZeroDCDT, hγ1]

/-- Closed-form discrete-time steady-state gain representer `φ_{0,t}` for the SS kernel:
`φ_{0,t} = ((1 + α - α^{t + 1}) / (1 - α²) - α^t / (3 (1 - α³)) - t α^t / 3) α^{2 t}`. -/
noncomputable def phiZeroSSDT (α : ℝ) (t : ℕ) : ℝ :=
  ((1 + α - α ^ (t + 1)) / (1 - α ^ 2) - α ^ t / (3 * (1 - α ^ 3)) - (t : ℝ) * α ^ t / 3) *
    α ^ (2 * t)

/-- Definitional expansion of `phiZeroSSDT`. -/
theorem phiZeroSSDT_def (α : ℝ) (t : ℕ) :
    phiZeroSSDT α t =
      ((1 + α - α ^ (t + 1)) / (1 - α ^ 2) - α ^ t / (3 * (1 - α ^ 3)) - (t : ℝ) * α ^ t / 3) *
        α ^ (2 * t) := by rfl

/-- Closed-form squared RKHS norm `‖φ₀‖²` for the discrete-time TC kernel:
`‖φ₀‖² = (α + 1) / (1 - α)²`. -/
noncomputable def normPhiZeroTCDT (α : ℝ) : ℝ := (α + 1) / (1 - α) ^ 2

/-- Definitional expansion of `normPhiZeroTCDT`. -/
theorem normPhiZeroTCDT_def (α : ℝ) : normPhiZeroTCDT α = (α + 1) / (1 - α) ^ 2 := by rfl

/-- Closed-form squared RKHS norm `‖φ₀‖²` for the discrete-time DC kernel:
`‖φ₀‖² = (1 + α γ) / ((1 - α) (1 - α γ))`. -/
noncomputable def normPhiZeroDCDT (α γ : ℝ) : ℝ :=
  (1 + α * γ) / ((1 - α) * (1 - α * γ))

/-- Definitional expansion of `normPhiZeroDCDT`. -/
theorem normPhiZeroDCDT_def (α γ : ℝ) :
    normPhiZeroDCDT α γ = (1 + α * γ) / ((1 - α) * (1 - α * γ)) := by rfl

/-- Closed-form squared RKHS norm `‖φ₀‖²` for the discrete-time SS kernel:
`‖φ₀‖² = (2 / 3) (α⁴ + α³ + 3 α² + α + 1) / ((α³ - 1)² (α + 1))`. -/
noncomputable def normPhiZeroSSDT (α : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (α ^ 4 + α ^ 3 + 3 * α ^ 2 + α + 1) / ((α ^ 3 - 1) ^ 2 * (α + 1))

/-- Definitional expansion of `normPhiZeroSSDT`. -/
theorem normPhiZeroSSDT_def (α : ℝ) :
    normPhiZeroSSDT α =
      (2 / 3 : ℝ) * (α ^ 4 + α ^ 3 + 3 * α ^ 2 + α + 1) / ((α ^ 3 - 1) ^ 2 * (α + 1)) := by rfl

private lemma sum_range_pow_eq_div {r : ℝ} (hr : r ≠ 1) (t : ℕ) :
    (∑ s ∈ Finset.range t, r ^ s) = (1 - r ^ t) / (1 - r) := by
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hr))]
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

private lemma sum_range_pow_sub_eq_div {γ : ℝ} (hγ : γ ≠ 1) (t : ℕ) :
    (∑ s ∈ Finset.range t, γ ^ (t - s)) = (γ - γ ^ (t + 1)) / (1 - γ) := by
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hγ))]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [add_mul, ih]; ring

private lemma abs_mul_lt_one_of_abs_lt_rpow_neg_half {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ))) :
    |α * γ| < 1 := by
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hγ_inv : |γ| < (Real.sqrt α)⁻¹ := by rwa [rpow_neg_half_eq_inv_sqrt hα0.le] at hγ
  rw [abs_mul, abs_of_pos hα0]
  calc
    α * |γ| < α * (Real.sqrt α)⁻¹ := mul_lt_mul_of_pos_left hγ_inv hα0
    _ = Real.sqrt α * (Real.sqrt α * (Real.sqrt α)⁻¹) := by
      rw [← mul_assoc, Real.mul_self_sqrt hα0.le]
    _ = Real.sqrt α := by rw [mul_inv_cancel₀ (ne_of_gt hsqrt_pos), mul_one]
    _ < 1 := sqrt_lt_one_of_lt_one hα0.le hα1

/-- For `0 < α < 1` and `t ∈ ℕ`, the row sum of the discrete-time TC kernel satisfies
`∑' s : ℕ, kernelTCDT α t s = phiZeroTCDT α t`. -/
theorem tsum_kernelTCDT_eq_phiZeroTCDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℕ) :
    (∑' s : ℕ, kernelTCDT α t s) = phiZeroTCDT α t := by
  have hsum := (isIntegrableKernelDT_kernelTCDT hα0 hα1).summable_row t
  rw [← hsum.sum_add_tsum_nat_add t]
  have hhead : (∑ s ∈ Finset.range t, kernelTCDT α t s) = (t : ℝ) * α ^ t := by
    rw [Finset.sum_congr rfl fun s hs ↦ kernelTCDT_of_ge α (le_of_lt (Finset.mem_range.mp hs))]
    simp
  have htail : (∑' k : ℕ, kernelTCDT α t (k + t)) = (1 / (1 - α)) * α ^ t := by
    have hcongr : (fun k : ℕ ↦ kernelTCDT α t (k + t)) = fun k ↦ α ^ t * α ^ k := by
      ext k; rw [kernelTCDT_of_le α (Nat.le_add_left t k), add_comm, pow_add]
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hα0.le hα1, one_div, mul_comm]
  rw [hhead, htail, phiZeroTCDT_def]; ring

/-- For all `0 < α < 1`, `|γ| < α ^ (-(1 / 2 : ℝ))` (including `γ = 1`), and `t ∈ ℕ`, the row
sum of the discrete-time DC kernel satisfies `∑' s : ℕ, kernelDCDT α γ t s = phiZeroDCDT α γ t`. -/
theorem tsum_kernelDCDT_eq_phiZeroDCDT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ))) (t : ℕ) :
    (∑' s : ℕ, kernelDCDT α γ t s) = phiZeroDCDT α γ t := by
  by_cases hγ1 : γ = 1
  · subst hγ1
    rw [kernelDCDT_one_eq_kernelTCDT, phiZeroDCDT_one]
    exact tsum_kernelTCDT_eq_phiZeroTCDT hα0 hα1 t
  · have hαγ : |α * γ| < 1 := abs_mul_lt_one_of_abs_lt_rpow_neg_half hα0 hα1 hγ
    have hsum := (isIntegrableKernelDT_kernelDCDT hα0 hα1 hγ).summable_row t
    rw [← hsum.sum_add_tsum_nat_add t]
    have hhead :
        (∑ s ∈ Finset.range t, kernelDCDT α γ t s) = ((γ - γ ^ (t + 1)) / (1 - γ)) * α ^ t := by
      rw [Finset.sum_congr rfl fun s hs ↦ kernelDCDT_of_ge α γ (le_of_lt (Finset.mem_range.mp hs)),
        ← Finset.mul_sum, sum_range_pow_sub_eq_div hγ1, mul_comm]
    have htail : (∑' k : ℕ, kernelDCDT α γ t (k + t)) = (1 / (1 - α * γ)) * α ^ t := by
      have hcongr : (fun k : ℕ ↦ kernelDCDT α γ t (k + t)) = fun k ↦ α ^ t * (α * γ) ^ k := by
        ext k
        rw [kernelDCDT_of_le α γ (Nat.le_add_left t k), Nat.add_sub_cancel, add_comm k t, pow_add,
          mul_pow, mul_assoc]
      rw [hcongr, tsum_mul_left,
        tsum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hαγ), one_div, mul_comm]
    rw [hhead, htail, phiZeroDCDT_of_ne_one hγ1]; ring

/-- For `0 < α < 1` and `t ∈ ℕ`, the row sum of the discrete-time SS kernel satisfies
`∑' s : ℕ, kernelSSDT α t s = phiZeroSSDT α t`. -/
theorem tsum_kernelSSDT_eq_phiZeroSSDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℕ) :
    (∑' s : ℕ, kernelSSDT α t s) = phiZeroSSDT α t := by
  have hα2_0 : 0 ≤ α ^ 2 := by positivity
  have hα2_1 : α ^ 2 < 1 := pow_lt_one₀ hα0.le hα1 (by decide)
  have hα3_0 : 0 < α ^ 3 := by positivity
  have hα3_1 : α ^ 3 < 1 := pow_lt_one₀ hα0.le hα1 (by decide)
  have h1subα : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  have h1addα : 1 + α ≠ 0 := by linarith
  have h1subα3 : 1 - α ^ 3 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα3_1)
  have hshift : (fun k : ℕ ↦ α ^ (max t (k + t) + t + (k + t))) =
      fun k : ℕ ↦ α ^ (3 * t) * (α ^ 2) ^ k := by
    ext k
    rw [Nat.max_eq_right (Nat.le_add_left t k), ← pow_mul, ← pow_add,
      show k + t + t + (k + t) = 3 * t + 2 * k by omega]
  have hsum1 : Summable (fun s : ℕ ↦ α ^ (max t s + t + s)) := by
    rw [← summable_nat_add_iff t, hshift]
    exact (summable_geometric_of_lt_one hα2_0 hα2_1).mul_left (α ^ (3 * t))
  have hsum2 : Summable (fun s : ℕ ↦ (1 / 3 : ℝ) * kernelTCDT (α ^ 3) t s) :=
    ((isIntegrableKernelDT_kernelTCDT hα3_0 hα3_1).summable_row t).mul_left (1 / 3 : ℝ)
  have hdecomp : (fun s : ℕ ↦ kernelSSDT α t s) =
      fun s : ℕ ↦ α ^ (max t s + t + s) - (1 / 3 : ℝ) * kernelTCDT (α ^ 3) t s := by
    ext s; simp [pow_mul]
  rw [hdecomp, hsum1.tsum_sub hsum2, tsum_mul_left, tsum_kernelTCDT_eq_phiZeroTCDT hα3_0 hα3_1 t,
    ← hsum1.sum_add_tsum_nat_add t]
  have hhead :
      (∑ s ∈ Finset.range t, α ^ (max t s + t + s)) = α ^ (2 * t) * ((1 - α ^ t) / (1 - α)) := by
    have hcongr : ∀ s ∈ Finset.range t, α ^ (max t s + t + s) = α ^ (2 * t) * α ^ s := fun s hs ↦ by
      rw [Nat.max_eq_left (le_of_lt (Finset.mem_range.mp hs)), ← pow_add,
        show t + t + s = 2 * t + s by omega]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_range_pow_eq_div (ne_of_lt hα1)]
  have htail :
      (∑' k : ℕ, α ^ (max t (k + t) + t + (k + t))) = α ^ (3 * t) * (1 / (1 - α ^ 2)) := by
    rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hα2_0 hα2_1, one_div]
  have hpow3 : α ^ (3 * t) = α ^ t * α ^ (2 * t) := by
    rw [← pow_add, show 3 * t = t + 2 * t by omega]
  rw [hhead, htail, phiZeroTCDT_def, phiZeroSSDT_def, ← pow_mul α 3 t, hpow3, pow_succ α t,
    show 1 - α ^ 2 = (1 - α) * (1 + α) by ring]
  field_simp; ring

/-- For `0 < α < 1`, `phiZeroTCDT α` has sum `normPhiZeroTCDT α` over `ℕ`. -/
theorem hasSum_phiZeroTCDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasSum (phiZeroTCDT α) (normPhiZeroTCDT α) := by
  have h1 : HasSum (fun t : ℕ ↦ (t : ℝ) * α ^ t) (α / (1 - α) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, abs_of_pos hα0] using hα1)
  have h2 : HasSum (fun t : ℕ ↦ (1 / (1 - α)) * α ^ t) ((1 / (1 - α)) * (1 - α)⁻¹) :=
    (hasSum_geometric_of_lt_one hα0.le hα1).mul_left (1 / (1 - α))
  have hcongr : phiZeroTCDT α = fun t : ℕ ↦ (t : ℝ) * α ^ t + (1 / (1 - α)) * α ^ t := by
    ext t; rw [phiZeroTCDT_def, add_mul]
  have hsum_eq : α / (1 - α) ^ 2 + (1 / (1 - α)) * (1 - α)⁻¹ = normPhiZeroTCDT α := by
    have hne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
    rw [normPhiZeroTCDT_def, ← one_div]; field_simp
  rw [hcongr, ← hsum_eq]
  exact h1.add h2

/-- For `0 < α < 1`, `phiZeroTCDT α` is summable on `ℕ`. -/
theorem summable_phiZeroTCDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : Summable (phiZeroTCDT α) :=
  (hasSum_phiZeroTCDT hα0 hα1).summable

/-- For `0 < α < 1`, `∑' t : ℕ, phiZeroTCDT α t = normPhiZeroTCDT α`. -/
theorem tsum_phiZeroTCDT_eq_normPhiZeroTCDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' t : ℕ, phiZeroTCDT α t) = normPhiZeroTCDT α :=
  (hasSum_phiZeroTCDT hα0 hα1).tsum_eq

/-- For `0 < α < 1`, the iterated sum of the discrete-time TC kernel satisfies
`∑' t : ℕ, ∑' s : ℕ, kernelTCDT α t s = normPhiZeroTCDT α`. -/
theorem tsum_tsum_kernelTCDT_eq_normPhiZeroTCDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' t : ℕ, ∑' s : ℕ, kernelTCDT α t s) = normPhiZeroTCDT α := by
  simp_rw [tsum_kernelTCDT_eq_phiZeroTCDT hα0 hα1]
  exact tsum_phiZeroTCDT_eq_normPhiZeroTCDT hα0 hα1

/-- For `0 < α < 1`, `0 < normPhiZeroTCDT α`. -/
theorem normPhiZeroTCDT_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < normPhiZeroTCDT α := by
  rw [normPhiZeroTCDT_def]; have : 0 < 1 - α := sub_pos.mpr hα1; positivity

/-- For all `0 < α < 1` and `|γ| < α ^ (-(1 / 2 : ℝ))` (including `γ = 1`), `phiZeroDCDT α γ`
has sum `normPhiZeroDCDT α γ` over `ℕ`. -/
theorem hasSum_phiZeroDCDT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ))) :
    HasSum (phiZeroDCDT α γ) (normPhiZeroDCDT α γ) := by
  by_cases hγ1 : γ = 1
  · subst hγ1
    have hcongr : phiZeroDCDT α 1 = phiZeroTCDT α := funext (phiZeroDCDT_one α)
    have hnorm : normPhiZeroTCDT α = normPhiZeroDCDT α 1 := by
      rw [normPhiZeroTCDT_def, normPhiZeroDCDT_def, mul_one, sq, add_comm]
    rw [hcongr, ← hnorm]
    exact hasSum_phiZeroTCDT hα0 hα1
  · have hαγ : |α * γ| < 1 := abs_mul_lt_one_of_abs_lt_rpow_neg_half hα0 hα1 hγ
    have h1 := (hasSum_geometric_of_lt_one hα0.le hα1).mul_left (γ / (1 - γ) + 1 / (1 - α * γ))
    have h2 :
        HasSum (fun t : ℕ ↦ (γ / (1 - γ)) * (α * γ) ^ t) ((γ / (1 - γ)) * (1 - α * γ)⁻¹) :=
      (hasSum_geometric_of_norm_lt_one
        (by simpa [Real.norm_eq_abs] using hαγ)).mul_left (γ / (1 - γ))
    have hcongr : phiZeroDCDT α γ =
        fun t : ℕ ↦ (γ / (1 - γ) + 1 / (1 - α * γ)) * α ^ t - (γ / (1 - γ)) * (α * γ) ^ t := by
      ext t; rw [phiZeroDCDT_of_ne_one hγ1, pow_succ, mul_pow]; ring
    have hsum_eq :
        (γ / (1 - γ) + 1 / (1 - α * γ)) * (1 - α)⁻¹ - (γ / (1 - γ)) * (1 - α * γ)⁻¹ =
          normPhiZeroDCDT α γ := by
      have hneα : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
      have hneγ : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ1)
      have hneαγ : 1 - α * γ ≠ 0 := by linarith [(abs_lt.mp hαγ).2]
      have hneγα : 1 - γ * α ≠ 0 := by linarith [(abs_lt.mp hαγ).2]
      rw [normPhiZeroDCDT_def, ← one_div, ← one_div]; field_simp; ring
    rw [hcongr, ← hsum_eq]
    exact h1.sub h2

/-- For all `0 < α < 1` and `|γ| < α ^ (-(1 / 2 : ℝ))` (including `γ = 1`), `phiZeroDCDT α γ` is
summable on `ℕ`. -/
theorem summable_phiZeroDCDT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ))) : Summable (phiZeroDCDT α γ) :=
  (hasSum_phiZeroDCDT hα0 hα1 hγ).summable

/-- For all `0 < α < 1` and `|γ| < α ^ (-(1 / 2 : ℝ))` (including `γ = 1`),
`∑' t : ℕ, phiZeroDCDT α γ t = normPhiZeroDCDT α γ`. -/
theorem tsum_phiZeroDCDT_eq_normPhiZeroDCDT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ))) :
    (∑' t : ℕ, phiZeroDCDT α γ t) = normPhiZeroDCDT α γ :=
  (hasSum_phiZeroDCDT hα0 hα1 hγ).tsum_eq

/-- For all `0 < α < 1` and `|γ| < α ^ (-(1 / 2 : ℝ))` (including `γ = 1`), the iterated sum of the
discrete-time DC kernel satisfies `∑' t : ℕ, ∑' s : ℕ, kernelDCDT α γ t s = normPhiZeroDCDT α γ`. -/
theorem tsum_tsum_kernelDCDT_eq_normPhiZeroDCDT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ))) :
    (∑' t : ℕ, ∑' s : ℕ, kernelDCDT α γ t s) = normPhiZeroDCDT α γ := by
  simp_rw [tsum_kernelDCDT_eq_phiZeroDCDT hα0 hα1 hγ]
  exact tsum_phiZeroDCDT_eq_normPhiZeroDCDT hα0 hα1 hγ

/-- For `0 < α < 1` and `|γ| < α ^ (-(1 / 2 : ℝ))`, `0 < normPhiZeroDCDT α γ`. -/
theorem normPhiZeroDCDT_pos {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ))) : 0 < normPhiZeroDCDT α γ := by
  have hαγ : |α * γ| < 1 := abs_mul_lt_one_of_abs_lt_rpow_neg_half hα0 hα1 hγ
  rw [normPhiZeroDCDT_def]
  have h1 : 0 < 1 + α * γ := by linarith [(abs_lt.mp hαγ).1]
  have h2 : 0 < 1 - α := sub_pos.mpr hα1
  have h3 : 0 < 1 - α * γ := by linarith [(abs_lt.mp hαγ).2]
  positivity

/-- For `0 < α < 1`, `phiZeroSSDT α` has sum `normPhiZeroSSDT α` over `ℕ`. -/
theorem hasSum_phiZeroSSDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasSum (phiZeroSSDT α) (normPhiZeroSSDT α) := by
  have hα2_0 : 0 ≤ α ^ 2 := by positivity
  have hα2_1 : α ^ 2 < 1 := pow_lt_one₀ hα0.le hα1 (by decide)
  have hα3_0 : 0 ≤ α ^ 3 := by positivity
  have hα3_1 : α ^ 3 < 1 := pow_lt_one₀ hα0.le hα1 (by decide)
  have hnorm3 : ‖α ^ 3‖ < 1 := by rwa [Real.norm_of_nonneg hα3_0]
  have h1 := (hasSum_geometric_of_lt_one hα2_0 hα2_1).mul_left (1 / (1 - α))
  have h2 := (hasSum_geometric_of_lt_one hα3_0 hα3_1).mul_left
    (α / (1 - α ^ 2) + 1 / (3 * (1 - α ^ 3)))
  have h3 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm3).mul_left (1 / 3 : ℝ)
  have h1subα : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  have h1addα : 1 + α ≠ 0 := by linarith
  have hαadd1 : α + 1 ≠ 0 := by linarith
  have hα3sub1 : α ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hα3_1)
  have hcongr : phiZeroSSDT α =
      fun t : ℕ ↦ (1 / (1 - α)) * (α ^ 2) ^ t -
        (α / (1 - α ^ 2) + 1 / (3 * (1 - α ^ 3))) * (α ^ 3) ^ t -
        (1 / 3 : ℝ) * ((t : ℝ) * (α ^ 3) ^ t) := by
    ext t
    have hsplit : (1 + α - α ^ t * α) / (1 - α ^ 2) =
        1 / (1 - α) - (α / (1 - α ^ 2)) * α ^ t := by
      rw [show 1 - α ^ 2 = (1 - α) * (1 + α) by ring]; field_simp
    have hpow3 : α ^ t * α ^ (2 * t) = α ^ (3 * t) := by
      rw [← pow_add, show t + 2 * t = 3 * t by omega]
    rw [phiZeroSSDT_def, pow_succ α t, ← pow_mul α 2 t, ← pow_mul α 3 t, hsplit]
    calc
      (1 / (1 - α) - α / (1 - α ^ 2) * α ^ t - α ^ t / (3 * (1 - α ^ 3)) -
          (t : ℝ) * α ^ t / 3) * α ^ (2 * t) =
        (1 / (1 - α)) * α ^ (2 * t) -
          (α / (1 - α ^ 2) + 1 / (3 * (1 - α ^ 3))) * (α ^ t * α ^ (2 * t)) -
          (1 / 3 : ℝ) * ((t : ℝ) * (α ^ t * α ^ (2 * t))) := by ring
      _ = (1 / (1 - α)) * α ^ (2 * t) -
          (α / (1 - α ^ 2) + 1 / (3 * (1 - α ^ 3))) * α ^ (3 * t) -
          (1 / 3 : ℝ) * ((t : ℝ) * α ^ (3 * t)) := by rw [hpow3]
  have hsum_eq :
      (1 / (1 - α)) * (1 - α ^ 2)⁻¹ -
        (α / (1 - α ^ 2) + 1 / (3 * (1 - α ^ 3))) * (1 - α ^ 3)⁻¹ -
        (1 / 3 : ℝ) * (α ^ 3 / (1 - α ^ 3) ^ 2) = normPhiZeroSSDT α := by
    rw [normPhiZeroSSDT_def, ← one_div, ← one_div,
      show 1 - α ^ 2 = (1 - α) * (α + 1) by ring, show 1 - α ^ 3 = -(α ^ 3 - 1) by ring]
    field_simp; ring
  rw [hcongr, ← hsum_eq]
  exact (h1.sub h2).sub h3

/-- For `0 < α < 1`, `phiZeroSSDT α` is summable on `ℕ`. -/
theorem summable_phiZeroSSDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : Summable (phiZeroSSDT α) :=
  (hasSum_phiZeroSSDT hα0 hα1).summable

/-- For `0 < α < 1`, `∑' t : ℕ, phiZeroSSDT α t = normPhiZeroSSDT α`. -/
theorem tsum_phiZeroSSDT_eq_normPhiZeroSSDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' t : ℕ, phiZeroSSDT α t) = normPhiZeroSSDT α :=
  (hasSum_phiZeroSSDT hα0 hα1).tsum_eq

/-- For `0 < α < 1`, the iterated sum of the discrete-time SS kernel satisfies
`∑' t : ℕ, ∑' s : ℕ, kernelSSDT α t s = normPhiZeroSSDT α`. -/
theorem tsum_tsum_kernelSSDT_eq_normPhiZeroSSDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' t : ℕ, ∑' s : ℕ, kernelSSDT α t s) = normPhiZeroSSDT α := by
  simp_rw [tsum_kernelSSDT_eq_phiZeroSSDT hα0 hα1]
  exact tsum_phiZeroSSDT_eq_normPhiZeroSSDT hα0 hα1

/-- For `0 < α < 1`, `0 < normPhiZeroSSDT α`. -/
theorem normPhiZeroSSDT_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < normPhiZeroSSDT α := by
  rw [normPhiZeroSSDT_def]
  have hα3_1 : α ^ 3 < 1 := pow_lt_one₀ hα0.le hα1 (by decide)
  have hsq : 0 < (α ^ 3 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hα3_1))
  positivity

/-- For `0 < α < 1`, the discrete-time TC kernel satisfies the standing non-zero row-sum assumption
`IsNonzeroIntegralKernelDT (kernelTCDT α)`. -/
theorem isNonzeroIntegralKernelDT_kernelTCDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsNonzeroIntegralKernelDT (kernelTCDT α) := by
  rw [isNonzeroIntegralKernelDT_iff]
  refine ⟨isMercerKernel_kernelTCDT hα0 hα1, isIntegrableKernelDT_kernelTCDT hα0 hα1, 0, ?_⟩
  rw [tsum_kernelTCDT_eq_phiZeroTCDT hα0 hα1 0, phiZeroTCDT_def]
  simp only [CharP.cast_eq_zero, zero_add, pow_zero, mul_one]
  exact ne_of_gt (one_div_pos.mpr (sub_pos.mpr hα1))

/-- For `0 < α < 1` and `|γ| < α ^ (-(1 / 2 : ℝ))`, the discrete-time DC kernel satisfies the
standing non-zero row-sum assumption `IsNonzeroIntegralKernelDT (kernelDCDT α γ)`. -/
theorem isNonzeroIntegralKernelDT_kernelDCDT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ))) :
    IsNonzeroIntegralKernelDT (kernelDCDT α γ) := by
  rw [isNonzeroIntegralKernelDT_iff]
  refine ⟨isMercerKernel_kernelDCDT hα0 hα1 hγ, isIntegrableKernelDT_kernelDCDT hα0 hα1 hγ, ?_⟩
  by_contra h
  push Not at h
  have hzero : (∑' t : ℕ, ∑' s : ℕ, kernelDCDT α γ t s) = 0 := by simp_rw [h, tsum_zero]
  linarith [tsum_tsum_kernelDCDT_eq_normPhiZeroDCDT hα0 hα1 hγ, normPhiZeroDCDT_pos hα0 hα1 hγ]

/-- For `0 < α < 1`, the discrete-time SS kernel satisfies the standing non-zero row-sum assumption
`IsNonzeroIntegralKernelDT (kernelSSDT α)`. -/
theorem isNonzeroIntegralKernelDT_kernelSSDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsNonzeroIntegralKernelDT (kernelSSDT α) := by
  rw [isNonzeroIntegralKernelDT_iff]
  refine ⟨isMercerKernel_kernelSSDT hα0 hα1, isIntegrableKernelDT_kernelSSDT hα0 hα1, ?_⟩
  by_contra h
  push Not at h
  have hzero : (∑' t : ℕ, ∑' s : ℕ, kernelSSDT α t s) = 0 := by simp_rw [h, tsum_zero]
  linarith [tsum_tsum_kernelSSDT_eq_normPhiZeroSSDT hα0 hα1, normPhiZeroSSDT_pos hα0 hα1]

end ClosedFormSteadyStateDT

end Papers.arxiv_2111_00409
