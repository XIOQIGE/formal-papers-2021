module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jianjun Jin and Shuan Tang, "Generalized Hilbert series operators", arXiv:2104.04949 (v1; Filomat
35 (2021), no. 13, 4577-4586), https://arxiv.org/abs/2104.04949. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Auxiliary Analytic Estimates for Generalized Hilbert Series Operators

This module establishes the real-analytic estimates needed for the boundedness and norm analysis of
generalized Hilbert series operators on weighted $\ell^p$ sequence spaces: Euler's second Beta
integral and reflection formula, integral-sum comparison inequalities over $\mathbb{N}_+$, Schur
weight coefficient bounds $W_{\alpha,\beta}^{[1]}(n)$ and $W_{\alpha,\beta}^{[2]}(m)$, two-sided
Gamma-ratio asymptotics, Zhu's power-series estimate $\sum_{n=1}^\infty n^{c-1} x^n \asymp
x (1 - x)^{-c}$, and Bernoulli's inequality for real exponents $p \ge 1$.

## Main declarations

* `Papers.arxiv_2104_04949.beta_eq_integral_Ioi`, `Papers.arxiv_2104_04949.beta_pos`,
  `Papers.arxiv_2104_04949.beta_one_sub_eq_pi_div_sin`,
  `Papers.arxiv_2104_04949.integrableOn_Ioi_inv_one_add_mul_rpow`,
  `Papers.arxiv_2104_04949.integral_Ioi_inv_one_add_mul_rpow`: Euler's second Beta integral on
  $(0, \infty)$ and the reflection evaluation $\pi / \sin(\pi s)$.
* `Papers.arxiv_2104_04949.tsum_pnat_ge_integral_Ioi`,
  `Papers.arxiv_2104_04949.tsum_pnat_le_one_add_integral_Ioi`,
  `Papers.arxiv_2104_04949.tsum_pnat_tail_le_integral_Ioi`,
  `Papers.arxiv_2104_04949.tsum_pnat_tail_ge_integral_Ioi`,
  `Papers.arxiv_2104_04949.integral_Ioi_rpow_neg_one_sub`: integral-sum comparison inequalities
  on $\mathbb{N}_+$ and explicit tail power integrals.
* `Papers.arxiv_2104_04949.weightCoeff1`, `Papers.arxiv_2104_04949.weightCoeff2`,
  `Papers.arxiv_2104_04949.weightCoeff1_def`, `Papers.arxiv_2104_04949.weightCoeff2_def`,
  `Papers.arxiv_2104_04949.weightCoeff1_nonneg`, `Papers.arxiv_2104_04949.weightCoeff2_nonneg`,
  `Papers.arxiv_2104_04949.summable_weightCoeff1_term`,
  `Papers.arxiv_2104_04949.weightCoeff1_le`,
  `Papers.arxiv_2104_04949.summable_weightCoeff2_term`,
  `Papers.arxiv_2104_04949.weightCoeff2_le`: weight coefficients $W_{\alpha,\beta}^{[1]}$ and
  $W_{\alpha,\beta}^{[2]}$ and their Beta-function upper bounds.
* `Papers.arxiv_2104_04949.exists_gamma_ratio_asymp`,
  `Papers.arxiv_2104_04949.exists_mul_beta_nat_asymp`,
  `Papers.arxiv_2104_04949.exists_mul_beta_nat_le`: two-sided Gamma-ratio asymptotics and decay
  of $(n - 1) B(n - 1, 1 + s)$.
* `Papers.arxiv_2104_04949.summable_pnat_rpow_mul_pow`,
  `Papers.arxiv_2104_04949.exists_tsum_pnat_rpow_mul_pow_bounds`,
  `Papers.arxiv_2104_04949.exists_tsum_pnat_rpow_mul_pow_asymp`: summability and sharp two-sided
  power-series estimates for $\sum_{n=1}^\infty n^{c-1} x^n$.
* `Papers.arxiv_2104_04949.one_sub_mul_le_rpow_one_sub`: Bernoulli's inequality for real
  exponents $p \ge 1$.

## Source correspondence

* `main.tex` (`arXiv:2104.04949v1`):
  - Beta function integral representation and reflection formula (Section 2, lines 175–181;
    Section 3, Eq. (3.7)): `beta_eq_integral_Ioi`, `beta_pos`, `beta_one_sub_eq_pi_div_sin`,
    `integrableOn_Ioi_inv_one_add_mul_rpow`, `integral_Ioi_inv_one_add_mul_rpow`.
  - Weight coefficients and bounds (Eqs. (2.1) and (2.2)):
    `weightCoeff1`, `weightCoeff2`, `weightCoeff1_le`, `weightCoeff2_le`.
  - Gamma-ratio asymptotic for `(2) ⇒ (3)` (Section 2, lines 215–218):
    `exists_gamma_ratio_asymp`, `exists_mul_beta_nat_asymp`, `exists_mul_beta_nat_le`.
  - Zhu's power-series estimate (Eq. (2.4)): `summable_pnat_rpow_mul_pow`,
    `exists_tsum_pnat_rpow_mul_pow_bounds`, `exists_tsum_pnat_rpow_mul_pow_asymp`.
  - Bernoulli's inequality and integral-sum comparisons (Eqs. (3.9), (3.10), and (3.11)):
    `one_sub_mul_le_rpow_one_sub`, `tsum_pnat_ge_integral_Ioi`,
    `tsum_pnat_le_one_add_integral_Ioi`, `tsum_pnat_tail_le_integral_Ioi`,
    `tsum_pnat_tail_ge_integral_Ioi`, `integral_Ioi_rpow_neg_one_sub`.
-/

public section

namespace Papers.arxiv_2104_04949

open MeasureTheory Set

/-! ### Beta function and reflection formula -/

/-- Euler's second Beta integral on `(0, ∞)`:
`B(u, v) = ∫ t in (0, ∞), t ^ (u - 1) / (1 + t) ^ (u + v)` for `u > 0` and `v > 0`. -/
theorem beta_eq_integral_Ioi {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ProbabilityTheory.beta u v = ∫ t in Set.Ioi (0 : ℝ), t ^ (u - 1) / (1 + t) ^ (u + v) := by
  rw [← TauCeti.integral_rpow_mul_one_add_rpow hu hv]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + t), div_eq_mul_inv]

/-- Positivity of Euler's Beta function `B(u, v)` for positive real parameters `u, v`. -/
theorem beta_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < ProbabilityTheory.beta u v :=
  ProbabilityTheory.beta_pos hu hv

/-- Euler's reflection evaluation `B(s, 1 - s) = π / sin (π * s)` for `0 < s < 1`. -/
theorem beta_one_sub_eq_pi_div_sin {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ProbabilityTheory.beta s (1 - s) = Real.pi / Real.sin (Real.pi * s) := by
  rw [beta_eq_integral_Ioi hs0 (sub_pos.mpr hs1)]
  have h := TauCeti.integral_rpow_div_add s 1 hs0 hs1 zero_lt_one
  rw [Real.one_rpow, one_mul] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [add_sub_cancel, Real.rpow_one, add_comm]

/-- Integrability of `t ↦ (1 + t)⁻¹ * t ^ (-s)` on `(0, ∞)` for `0 < s < 1`. -/
theorem integrableOn_Ioi_inv_one_add_mul_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun t : ℝ ↦ (1 + t)⁻¹ * t ^ (-s)) (Set.Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_div_add (1 - s) 1 (sub_pos.mpr hs1) (by linarith) zero_lt_one
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [show (1 - s) - 1 = -s by ring, div_eq_mul_inv, mul_comm, add_comm]

/-- Exact evaluation `∫ t in (0, ∞), (1 + t)⁻¹ * t ^ (-s) = π / sin (π * s)` for `0 < s < 1`. -/
theorem integral_Ioi_inv_one_add_mul_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ t in Set.Ioi (0 : ℝ), (1 + t)⁻¹ * t ^ (-s) = Real.pi / Real.sin (Real.pi * s) := by
  have h := TauCeti.integral_rpow_div_add (1 - s) 1 (sub_pos.mpr hs1) (by linarith) zero_lt_one
  rw [Real.one_rpow, one_mul, show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring,
    Real.sin_pi_sub] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [show (1 - s) - 1 = -s by ring, div_eq_mul_inv, mul_comm, add_comm]

/-! ### Sum-integral comparisons over `ℕ+` -/

/-- Equivalence between `ℕ+` and `ℕ` shifting by `1`. -/
private def pnatSuccEquiv : ℕ+ ≃ ℕ where
  toFun n := (n : ℕ) - 1
  invFun k := ⟨k + 1, Nat.succ_pos k⟩
  left_inv n := PNat.eq (Nat.sub_add_cancel n.pos)
  right_inv k := Nat.add_sub_cancel k 1

private lemma pnatSuccEquiv_symm_coe (k : ℕ) :
    ((pnatSuccEquiv.symm k : ℕ+) : ℕ) = k + 1 := rfl

private lemma summable_and_tsum_pnat_le_integral_Ioi_zero {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Ioi (0 : ℝ)))
    (hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x)
    (hint : IntegrableOn f (Set.Ioi (0 : ℝ))) :
    Summable (fun n : ℕ+ ↦ f (n : ℝ)) ∧
      ∑' n : ℕ+, f (n : ℝ) ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hpartial : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℝ) ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
    intro M
    have hanti : AntitoneOn f (Set.Ioc (0 : ℝ) ((0 : ℝ) + (M : ℕ))) :=
      hf.mono fun x hx ↦ hx.1
    have hint_Icc : IntegrableOn f (Set.Icc (0 : ℝ) ((0 : ℝ) + (M : ℕ))) :=
      (hint.mono_set Ioc_subset_Ioi_self).congr_set_ae Ioc_ae_eq_Icc.symm
    have h1 := hanti.sum_le_integral_of_integrableOn hint_Icc
    simp only [zero_add] at h1
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg M)] at h1
    exact h1.trans (setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg) Ioc_subset_Ioi_self.eventuallySubset)
  have hsum_nat : Summable (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ)) :=
    summable_of_sum_range_le (fun k ↦ hnonneg _ (Set.mem_Ioi.mpr (by positivity))) hpartial
  have hle_nat : ∑' k : ℕ, f ((k + 1 : ℕ) : ℝ) ≤ ∫ x in Set.Ioi (0 : ℝ), f x :=
    le_of_tendsto hsum_nat.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpartial)
  have hcomp : (fun n : ℕ+ ↦ f (n : ℝ)) ∘ pnatSuccEquiv.symm =
      fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ) := by
    ext k
    simp only [Function.comp_apply, pnatSuccEquiv_symm_coe]
  refine ⟨pnatSuccEquiv.symm.summable_iff.mp (hcomp.symm ▸ hsum_nat), ?_⟩
  rw [← pnatSuccEquiv.symm.tsum_eq]
  simpa only [pnatSuccEquiv_symm_coe] using hle_nat

/-- Lower integral bound for a nonnegative antitone series over `ℕ+`:
`∫ x in (1, ∞), f x ≤ ∑' n : ℕ+, f n`. -/
theorem tsum_pnat_ge_integral_Ioi {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Ici (1 : ℝ)))
    (hnonneg : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ f x)
    (hsum : Summable fun n : ℕ+ ↦ f (n : ℝ)) :
    ∫ x in Set.Ioi (1 : ℝ), f x ≤ ∑' n : ℕ+, f (n : ℝ) := by
  have hcomp : (fun n : ℕ+ ↦ f (n : ℝ)) ∘ pnatSuccEquiv.symm =
      fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ) := by
    ext k
    simp only [Function.comp_apply, pnatSuccEquiv_symm_coe]
  have hsum_shift : Summable (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ)) :=
    hcomp ▸ pnatSuccEquiv.symm.summable_iff.mpr hsum
  have hsum_nat : Summable (fun n : ℕ ↦ f (n : ℝ)) :=
    (summable_nat_add_iff 1).mp hsum_shift
  have hle := AntitoneOn.integral_le_tsum_comp_add (f := f) 1
    (by simpa using hf) hsum_nat (by simpa using hnonneg)
  rw [← pnatSuccEquiv.symm.tsum_eq]
  simpa only [pnatSuccEquiv_symm_coe, Nat.cast_one] using hle

/-- Upper integral bound for a nonnegative antitone series over `ℕ+`:
`∑' n : ℕ+, f n ≤ f 1 + ∫ x in (1, ∞), f x`. -/
theorem tsum_pnat_le_one_add_integral_Ioi {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Ici (1 : ℝ)))
    (hnonneg : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ f x)
    (hint : IntegrableOn f (Set.Ioi (1 : ℝ))) :
    ∑' n : ℕ+, f (n : ℝ) ≤ f 1 + ∫ x in Set.Ioi (1 : ℝ), f x := by
  have hsum_nat : Summable (fun n : ℕ ↦ f (n : ℝ)) :=
    AntitoneOn.summable_of_integrableOn_Ioi (N := 1)
      (by simpa using hf) (by simpa using hint) (by simpa using hnonneg)
  have hsum_shift : Summable (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hsum_nat
  have hle := AntitoneOn.tsum_comp_add_le_integral (f := f) 1
    (by simpa using hf) (by simpa using hint) (by simpa using hnonneg)
  rw [Nat.cast_one] at hle
  rw [← pnatSuccEquiv.symm.tsum_eq]
  have heq : (∑' k : ℕ, f ((pnatSuccEquiv.symm k : ℕ+) : ℝ)) =
      f 1 + ∑' k : ℕ, f ((k + 1 + 1 : ℕ) : ℝ) := by
    simpa only [pnatSuccEquiv_symm_coe, Nat.cast_add, Nat.cast_one, zero_add] using
      hsum_shift.tsum_eq_zero_add
  rw [heq]
  linarith

/-- Upper integral bound for the tail `n > N` of a nonnegative antitone series over `ℕ+`:
`∑' n : ℕ+, (if N < n then f n else 0) ≤ ∫ x in (N, ∞), f x`. -/
theorem tsum_pnat_tail_le_integral_Ioi {f : ℝ → ℝ} {N : ℕ}
    (hf : AntitoneOn f (Set.Ici (N : ℝ)))
    (hnonneg : ∀ x ∈ Set.Ioi (N : ℝ), 0 ≤ f x)
    (hint : IntegrableOn f (Set.Ioi (N : ℝ))) :
    ∑' n : ℕ+, (if N < (n : ℕ) then f (n : ℝ) else 0) ≤ ∫ x in Set.Ioi (N : ℝ), f x := by
  have hsum_nat : Summable (fun n : ℕ ↦ f (n : ℝ)) :=
    hf.summable_of_integrableOn_Ioi hint hnonneg
  have hsum_tail : Summable (fun k : ℕ ↦ f ((k + N + 1 : ℕ) : ℝ)) := by
    simpa only [add_assoc] using (summable_nat_add_iff (N + 1)).mpr hsum_nat
  have hsum_ite : Summable (fun k : ℕ ↦ if N < k + 1 then f ((k + 1 : ℕ) : ℝ) else 0) := by
    rw [← summable_nat_add_iff N]
    refine hsum_tail.congr fun k ↦ ?_
    have hlt : N < k + N + 1 := by omega
    simp only [hlt, ↓reduceIte]
  rw [← pnatSuccEquiv.symm.tsum_eq]
  have hsplit : (∑' k : ℕ, if N < k + 1 then f ((k + 1 : ℕ) : ℝ) else 0) =
      ∑' k : ℕ, f ((k + N + 1 : ℕ) : ℝ) := by
    rw [← hsum_ite.sum_add_tsum_nat_add N]
    have hzero : (∑ k ∈ Finset.range N, if N < k + 1 then f ((k + 1 : ℕ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hnot : ¬ N < k + 1 := by
        have := Finset.mem_range.mp hk
        omega
      simp only [hnot, ↓reduceIte]
    rw [hzero, zero_add]
    refine tsum_congr fun k ↦ ?_
    have hlt : N < k + N + 1 := by omega
    simp only [hlt, ↓reduceIte]
  have hrew : (∑' k : ℕ, if N < ((pnatSuccEquiv.symm k : ℕ+) : ℕ) then
        f ((pnatSuccEquiv.symm k : ℕ+) : ℝ) else 0) =
      ∑' k : ℕ, if N < k + 1 then f ((k + 1 : ℕ) : ℝ) else 0 := by
    rfl
  rw [hrew, hsplit]
  exact hf.tsum_comp_add_le_integral N hint hnonneg

/-- Lower integral bound for the tail `n > N` of a nonnegative antitone series over `ℕ+`:
`∫ x in (N + 1, ∞), f x ≤ ∑' n : ℕ+, (if N < n then f n else 0)`. -/
theorem tsum_pnat_tail_ge_integral_Ioi {f : ℝ → ℝ} {N : ℕ}
    (hf : AntitoneOn f (Set.Ici ((N + 1 : ℕ) : ℝ)))
    (hnonneg : ∀ x ∈ Set.Ioi ((N + 1 : ℕ) : ℝ), 0 ≤ f x)
    (hsum : Summable fun n : ℕ+ ↦ if N < (n : ℕ) then f (n : ℝ) else 0) :
    ∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ), f x ≤
      ∑' n : ℕ+, (if N < (n : ℕ) then f (n : ℝ) else 0) := by
  have hcomp : (fun n : ℕ+ ↦ if N < (n : ℕ) then f (n : ℝ) else 0) ∘ pnatSuccEquiv.symm =
      fun k : ℕ ↦ if N < k + 1 then f ((k + 1 : ℕ) : ℝ) else 0 := by
    ext k
    rfl
  have hsum_ite : Summable (fun k : ℕ ↦ if N < k + 1 then f ((k + 1 : ℕ) : ℝ) else 0) :=
    hcomp ▸ pnatSuccEquiv.symm.summable_iff.mpr hsum
  have hsum_tail : Summable (fun k : ℕ ↦ f ((k + (N + 1) : ℕ) : ℝ)) := by
    have h1 := (summable_nat_add_iff N).mpr hsum_ite
    refine h1.congr fun k ↦ ?_
    have hlt : N < k + (N + 1) := by omega
    simp only [add_assoc, hlt, ↓reduceIte]
  have hsum_nat : Summable (fun n : ℕ ↦ f (n : ℝ)) :=
    (summable_nat_add_iff (N + 1)).mp hsum_tail
  have hle := hf.integral_le_tsum_comp_add (N + 1) hsum_nat hnonneg
  rw [← pnatSuccEquiv.symm.tsum_eq]
  have hsplit : (∑' k : ℕ, if N < k + 1 then f ((k + 1 : ℕ) : ℝ) else 0) =
      ∑' k : ℕ, f ((k + (N + 1) : ℕ) : ℝ) := by
    rw [← hsum_ite.sum_add_tsum_nat_add N]
    have hzero : (∑ k ∈ Finset.range N, if N < k + 1 then f ((k + 1 : ℕ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hnot : ¬ N < k + 1 := by
        have := Finset.mem_range.mp hk
        omega
      simp only [hnot, ↓reduceIte]
    rw [hzero, zero_add]
    refine tsum_congr fun k ↦ ?_
    have hlt : N < k + (N + 1) := by omega
    simp only [add_assoc, hlt, ↓reduceIte]
  have hrew : (∑' k : ℕ, if N < ((pnatSuccEquiv.symm k : ℕ+) : ℕ) then
        f ((pnatSuccEquiv.symm k : ℕ+) : ℝ) else 0) =
      ∑' k : ℕ, if N < k + 1 then f ((k + 1 : ℕ) : ℝ) else 0 := by
    rfl
  rw [hrew, hsplit]
  exact hle

/-- Tail power integral evaluation `∫ x in (c, ∞), x ^ (-1 - τ) = (τ * c ^ τ)⁻¹` for `c > 0` and
`τ > 0`. -/
theorem integral_Ioi_rpow_neg_one_sub {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    ∫ x in Set.Ioi c, x ^ (-1 - τ) = (τ * c ^ τ)⁻¹ := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hc, show -1 - τ + 1 = -τ by ring,
    Real.rpow_neg hc.le]
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hc0 : c ^ τ ≠ 0 := (Real.rpow_pos_of_pos hc τ).ne'
  field_simp [hτ0, hc0]

/-! ### Weight coefficients and Beta bounds -/

/-- The first Schur weight coefficient
`W_{α,β}^{[1]}(n) = ∑' m : ℕ+, (m + n) ^ (-(1 + (β - α) / p)) *`
`n ^ ((1 + α) * (1 - 1 / p)) / m ^ (1 - (1 + β) / p)`. -/
noncomputable def weightCoeff1 (p α β : ℝ) (n : ℕ+) : ℝ :=
  ∑' m : ℕ+, (1 / ((m : ℝ) + (n : ℝ)) ^ (1 + (β - α) / p)) *
    ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + β) / p))

/-- The second Schur weight coefficient
`W_{α,β}^{[2]}(m) = ∑' n : ℕ+, (m + n) ^ (-(1 + (β - α) / p)) *`
`m ^ ((1 / (p - 1)) * (1 - (1 + β) / p)) / n ^ ((1 + α) / p)`. -/
noncomputable def weightCoeff2 (p α β : ℝ) (m : ℕ+) : ℝ :=
  ∑' n : ℕ+, (1 / ((m : ℝ) + (n : ℝ)) ^ (1 + (β - α) / p)) *
    ((m : ℝ) ^ ((1 / (p - 1)) * (1 - (1 + β) / p)) / (n : ℝ) ^ ((1 + α) / p))

/-- Definitional unfolding of `Papers.arxiv_2104_04949.weightCoeff1`. -/
theorem weightCoeff1_def (p α β : ℝ) (n : ℕ+) :
    weightCoeff1 p α β n =
      ∑' m : ℕ+, (1 / ((m : ℝ) + (n : ℝ)) ^ (1 + (β - α) / p)) *
        ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + β) / p)) := by rfl

/-- Definitional unfolding of `Papers.arxiv_2104_04949.weightCoeff2`. -/
theorem weightCoeff2_def (p α β : ℝ) (m : ℕ+) :
    weightCoeff2 p α β m =
      ∑' n : ℕ+, (1 / ((m : ℝ) + (n : ℝ)) ^ (1 + (β - α) / p)) *
        ((m : ℝ) ^ ((1 / (p - 1)) * (1 - (1 + β) / p)) / (n : ℝ) ^ ((1 + α) / p)) := by rfl

/-- Nonnegativity of `Papers.arxiv_2104_04949.weightCoeff1`. -/
theorem weightCoeff1_nonneg (p α β : ℝ) (n : ℕ+) : 0 ≤ weightCoeff1 p α β n :=
  tsum_nonneg fun _ ↦ by positivity

/-- Nonnegativity of `Papers.arxiv_2104_04949.weightCoeff2`. -/
theorem weightCoeff2_nonneg (p α β : ℝ) (m : ℕ+) : 0 ≤ weightCoeff2 p α β m :=
  tsum_nonneg fun _ ↦ by positivity

private lemma integral_Ioi_kernel_eq {a u v c : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) :
    ∫ x in Set.Ioi (0 : ℝ), (1 / (x + a) ^ (u + v)) * (a ^ c / x ^ (1 - u)) =
      ProbabilityTheory.beta u v * a ^ (c - v) := by
  let g : ℝ → ℝ := fun x ↦ (1 / (x + a) ^ (u + v)) * (a ^ c / x ^ (1 - u))
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi g 0 ha
  rw [mul_zero, smul_eq_mul] at hcomp
  have hval : ∫ t in Set.Ioi (0 : ℝ), a * g (a * t) =
      ProbabilityTheory.beta u v * a ^ (c - v) := by
    rw [beta_eq_integral_Ioi hu hv, mul_comm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [g]
    have hat : a * t + a = a * (1 + t) := by ring
    rw [hat, Real.mul_rpow ha.le (by linarith : (0 : ℝ) ≤ 1 + t),
      Real.mul_rpow ha.le ht.le]
    have hpow_a : a * a ^ c / (a ^ (u + v) * a ^ (1 - u)) = a ^ (c - v) := by
      calc
        a * a ^ c / (a ^ (u + v) * a ^ (1 - u))
            = a ^ (1 : ℝ) * a ^ c / (a ^ (u + v) * a ^ (1 - u)) := by rw [Real.rpow_one]
        _ = a ^ (1 + c) / a ^ ((u + v) + (1 - u)) := by
          rw [← Real.rpow_add ha, ← Real.rpow_add ha]
        _ = a ^ ((1 + c) - ((u + v) + (1 - u))) := (Real.rpow_sub ha _ _).symm
        _ = a ^ (c - v) := by congr 1; ring
    have hpow_t : (t ^ (1 - u))⁻¹ = t ^ (u - 1) := by
      rw [← Real.rpow_neg ht.le]
      congr 1
      ring
    have h1 : (a ^ (u + v) * (1 + t) ^ (u + v))⁻¹ * (a ^ c / (a ^ (1 - u) * t ^ (1 - u))) =
        (a ^ c / (a ^ (u + v) * a ^ (1 - u))) * ((t ^ (1 - u))⁻¹ / (1 + t) ^ (u + v)) := by
      ring
    rw [one_div, mul_comm a, h1, hpow_t]
    calc
      a ^ c / (a ^ (u + v) * a ^ (1 - u)) * (t ^ (u - 1) / (1 + t) ^ (u + v)) * a
          = (a * a ^ c / (a ^ (u + v) * a ^ (1 - u))) * (t ^ (u - 1) / (1 + t) ^ (u + v)) := by
        ring
      _ = a ^ (c - v) * (t ^ (u - 1) / (1 + t) ^ (u + v)) := by rw [hpow_a]
  calc
    ∫ x in Set.Ioi (0 : ℝ), g x = a * (a⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x) := by
      rw [mul_inv_cancel_left₀ ha.ne']
    _ = a * ∫ t in Set.Ioi (0 : ℝ), g (a * t) := by rw [hcomp]
    _ = ∫ t in Set.Ioi (0 : ℝ), a * g (a * t) := (integral_const_mul a _).symm
    _ = ProbabilityTheory.beta u v * a ^ (c - v) := hval

private lemma summable_and_tsum_pnat_kernel_le {a u v c : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) :
    Summable (fun k : ℕ+ ↦ (1 / ((k : ℝ) + a) ^ (u + v)) * (a ^ c / (k : ℝ) ^ (1 - u))) ∧
      ∑' k : ℕ+, (1 / ((k : ℝ) + a) ^ (u + v)) * (a ^ c / (k : ℝ) ^ (1 - u)) ≤
        ProbabilityTheory.beta u v * a ^ (c - v) := by
  let g : ℝ → ℝ := fun x ↦ (1 / (x + a) ^ (u + v)) * (a ^ c / x ^ (1 - u))
  have hint_val := integral_Ioi_kernel_eq (a := a) (u := u) (v := v) (c := c) ha hu hv
  have hint : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [show ∫ x in Set.Ioi (0 : ℝ), g x = ProbabilityTheory.beta u v * a ^ (c - v) from hint_val]
    exact (mul_pos (beta_pos hu hv) (Real.rpow_pos_of_pos ha _)).ne'
  have hanti : AntitoneOn g (Set.Ioi (0 : ℝ)) := by
    intro x (hx : 0 < x) y (hy : 0 < y) hxy
    dsimp only [g]
    have h1 : 1 / (y + a) ^ (u + v) ≤ 1 / (x + a) ^ (u + v) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
    have h2 : a ^ c / y ^ (1 - u) ≤ a ^ c / x ^ (1 - u) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg ha.le c)
        (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hxy (by linarith))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x := fun x (hx : 0 < x) ↦ by
    dsimp only [g]
    positivity
  obtain ⟨hsum, hle⟩ := summable_and_tsum_pnat_le_integral_Ioi_zero hanti hnonneg hint
  exact ⟨hsum, hle.trans_eq hint_val⟩

/-- Summability of the terms defining `Papers.arxiv_2104_04949.weightCoeff1 p α β n` for `1 < p`,
`α < p - 1`, and `-1 < β < p - 1`. -/
theorem summable_weightCoeff1_term {p α β : ℝ} (hp : 1 < p) (hα1 : α < p - 1)
    (hβ0 : -1 < β) (hβ1 : β < p - 1) (n : ℕ+) :
    Summable fun m : ℕ+ ↦ (1 / ((m : ℝ) + (n : ℝ)) ^ (1 + (β - α) / p)) *
      ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + β) / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu : 0 < (1 + β) / p := div_pos (by linarith) hp0
  have hu1 : (1 + β) / p < 1 := (div_lt_one hp0).mpr (by linarith)
  have hv : 0 < 1 - (1 + α) / p := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
  have huv : (1 + β) / p + (1 - (1 + α) / p) = 1 + (β - α) / p := by field_simp; ring
  have h := (summable_and_tsum_pnat_kernel_le (a := (n : ℝ)) (u := (1 + β) / p)
    (v := 1 - (1 + α) / p) (c := (1 + α) * (1 - 1 / p)) (by positivity) hu hu1 hv).1
  simpa only [huv] using h

/-- Beta-function upper bound for `Papers.arxiv_2104_04949.weightCoeff1 p α β n`:
`weightCoeff1 p α β n ≤ B((1 + β) / p, 1 - (1 + α) / p) * n ^ α`. -/
theorem weightCoeff1_le {p α β : ℝ} (hp : 1 < p) (hα1 : α < p - 1)
    (hβ0 : -1 < β) (hβ1 : β < p - 1) (n : ℕ+) :
    weightCoeff1 p α β n ≤
      ProbabilityTheory.beta ((1 + β) / p) (1 - (1 + α) / p) * (n : ℝ) ^ α := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu : 0 < (1 + β) / p := div_pos (by linarith) hp0
  have hu1 : (1 + β) / p < 1 := (div_lt_one hp0).mpr (by linarith)
  have hv : 0 < 1 - (1 + α) / p := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
  have huv : (1 + β) / p + (1 - (1 + α) / p) = 1 + (β - α) / p := by field_simp; ring
  have hexp : (1 + α) * (1 - 1 / p) - (1 - (1 + α) / p) = α := by field_simp; ring
  have h := (summable_and_tsum_pnat_kernel_le (a := (n : ℝ)) (u := (1 + β) / p)
    (v := 1 - (1 + α) / p) (c := (1 + α) * (1 - 1 / p)) (by positivity) hu hu1 hv).2
  rw [weightCoeff1_def]
  simpa only [huv, hexp] using h

/-- Summability of the terms defining `Papers.arxiv_2104_04949.weightCoeff2 p α β m` for `1 < p`,
`-1 < α < p - 1`, and `-1 < β`. -/
theorem summable_weightCoeff2_term {p α β : ℝ} (hp : 1 < p) (hα0 : -1 < α)
    (hα1 : α < p - 1) (hβ0 : -1 < β) (m : ℕ+) :
    Summable fun n : ℕ+ ↦ (1 / ((m : ℝ) + (n : ℝ)) ^ (1 + (β - α) / p)) *
      ((m : ℝ) ^ ((1 / (p - 1)) * (1 - (1 + β) / p)) / (n : ℝ) ^ ((1 + α) / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu : 0 < 1 - (1 + α) / p := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
  have hu1 : 1 - (1 + α) / p < 1 := sub_lt_self 1 (div_pos (by linarith) hp0)
  have hv : 0 < (1 + β) / p := div_pos (by linarith) hp0
  have huv : 1 - (1 + α) / p + (1 + β) / p = 1 + (β - α) / p := by field_simp; ring
  have h1u : 1 - (1 - (1 + α) / p) = (1 + α) / p := by ring
  have h := (summable_and_tsum_pnat_kernel_le (a := (m : ℝ)) (u := 1 - (1 + α) / p)
    (v := (1 + β) / p) (c := (1 / (p - 1)) * (1 - (1 + β) / p)) (by positivity) hu hu1 hv).1
  refine h.congr fun n ↦ ?_
  rw [huv, h1u, add_comm (m : ℝ) (n : ℝ)]

/-- Beta-function upper bound for `Papers.arxiv_2104_04949.weightCoeff2 p α β m`:
`weightCoeff2 p α β m ≤ B((1 + β) / p, 1 - (1 + α) / p) * m ^ ((1 - p / (p - 1)) * β)`. -/
theorem weightCoeff2_le {p α β : ℝ} (hp : 1 < p) (hα0 : -1 < α)
    (hα1 : α < p - 1) (hβ0 : -1 < β) (m : ℕ+) :
    weightCoeff2 p α β m ≤
      ProbabilityTheory.beta ((1 + β) / p) (1 - (1 + α) / p) *
        (m : ℝ) ^ ((1 - p / (p - 1)) * β) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hu : 0 < 1 - (1 + α) / p := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
  have hu1 : 1 - (1 + α) / p < 1 := sub_lt_self 1 (div_pos (by linarith) hp0)
  have hv : 0 < (1 + β) / p := div_pos (by linarith) hp0
  have huv : 1 - (1 + α) / p + (1 + β) / p = 1 + (β - α) / p := by field_simp; ring
  have h1u : 1 - (1 - (1 + α) / p) = (1 + α) / p := by ring
  have hexp : (1 / (p - 1)) * (1 - (1 + β) / p) - (1 + β) / p = (1 - p / (p - 1)) * β := by
    field_simp [hp0.ne', hp1]
    ring
  have h := (summable_and_tsum_pnat_kernel_le (a := (m : ℝ)) (u := 1 - (1 + α) / p)
    (v := (1 + β) / p) (c := (1 / (p - 1)) * (1 - (1 + β) / p)) (by positivity) hu hu1 hv).2
  rw [ProbabilityTheory.beta_comm, hexp] at h
  rw [weightCoeff2_def]
  refine (le_of_eq ?_).trans h
  refine tsum_congr fun n ↦ ?_
  rw [huv, h1u, add_comm (m : ℝ) (n : ℝ)]

/-! ### Gamma-ratio asymptotics and Beta decay -/

/-- Two-sided polynomial comparability for real Gamma ratios along `ℕ+`: for any `a, b > 0`,
`Γ(n + a - 1) / Γ(n + b - 1) ≍ n ^ (a - b)` uniformly for all `n : ℕ+`. -/
theorem exists_gamma_ratio_asymp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ+,
      c₁ * (n : ℝ) ^ (a - b) ≤ Real.Gamma ((n : ℝ) + a - 1) / Real.Gamma ((n : ℝ) + b - 1) ∧
      Real.Gamma ((n : ℝ) + a - 1) / Real.Gamma ((n : ℝ) + b - 1) ≤ c₂ * (n : ℝ) ^ (a - b) := by
  let q : ℕ → ℝ := fun n ↦
    (Real.Gamma ((n : ℝ) + a - 1) / Real.Gamma ((n : ℝ) + b - 1)) / (n : ℝ) ^ (a - b)
  have hq_pos : ∀ n : ℕ, 1 ≤ n → 0 < q n := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    exact div_pos (div_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.rpow_pos_of_pos hn0 _)
  have hlim : Filter.Tendsto q Filter.atTop (nhds 1) := by
    have heq := (Real.isEquivalent_Gamma_natCast_add_one_add (a - 2)).div
      (Real.isEquivalent_Gamma_natCast_add_one_add (b - 2))
    have hne : ∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) ^ (a - 2) * (n.factorial : ℝ)) /
          ((n : ℝ) ^ (b - 2) * (n.factorial : ℝ)) ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    have ht1 : Filter.Tendsto
        (fun n : ℕ ↦ (Real.Gamma ((n : ℝ) + 1 + (a - 2)) / Real.Gamma ((n : ℝ) + 1 + (b - 2))) /
          (((n : ℝ) ^ (a - 2) * (n.factorial : ℝ)) / ((n : ℝ) ^ (b - 2) * (n.factorial : ℝ))))
        Filter.atTop (nhds 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
    refine ht1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    dsimp only [q]
    rw [show (n : ℝ) + 1 + (a - 2) = (n : ℝ) + a - 1 by ring,
      show (n : ℝ) + 1 + (b - 2) = (n : ℝ) + b - 1 by ring,
      mul_div_mul_right _ _ hfac, ← Real.rpow_sub hn0, show (a - 2) - (b - 2) = a - b by ring]
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤ q n ∧ q n ≤ 3 / 2 := by
    filter_upwards [hlim.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 3 / 2))] with n hn
    exact hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let S : Finset ℕ := Finset.Icc 1 (max N 1)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N 1⟩⟩
  let m₁ : ℝ := S.inf' hS_ne q
  let m₂ : ℝ := S.sup' hS_ne q
  have hm₁_pos : 0 < m₁ := by
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' hS_ne q
    change 0 < S.inf' hS_ne q
    rw [hkeq]
    exact hq_pos k (Finset.mem_Icc.mp hk).1
  refine ⟨min (1 / 2) m₁, max (3 / 2) m₂, lt_min (by norm_num) hm₁_pos,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun n ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hpow_pos : 0 < (n : ℝ) ^ (a - b) := Real.rpow_pos_of_pos hn0 _
  have hq_bounds : min (1 / 2) m₁ ≤ q (n : ℕ) ∧ q (n : ℕ) ≤ max (3 / 2) m₂ := by
    by_cases hle : (n : ℕ) ≤ max N 1
    · have hmem : (n : ℕ) ∈ S := Finset.mem_Icc.mpr ⟨n.pos, hle⟩
      exact ⟨(min_le_right _ _).trans (Finset.inf'_le q hmem),
        (Finset.le_sup' q hmem).trans (le_max_right _ _)⟩
    · have hge : N ≤ (n : ℕ) := (le_max_left N 1).trans (le_of_not_ge hle)
      exact ⟨(min_le_left _ _).trans (hN (n : ℕ) hge).1,
        (hN (n : ℕ) hge).2.trans (le_max_left _ _)⟩
  constructor
  · exact (le_div_iff₀ hpow_pos).mp hq_bounds.1
  · exact (div_le_iff₀ hpow_pos).mp hq_bounds.2

/-- Two-sided decay estimate `(n - 1) * B(n - 1, 1 + s) ≍ n ^ (-s)` for `s > 0` and `n ≥ 2`. -/
theorem exists_mul_beta_nat_asymp {s : ℝ} (hs : 0 < s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n →
      c₁ * (n : ℝ) ^ (-s) ≤ ((n : ℝ) - 1) * ProbabilityTheory.beta ((n : ℝ) - 1) (1 + s) ∧
      ((n : ℝ) - 1) * ProbabilityTheory.beta ((n : ℝ) - 1) (1 + s) ≤ c₂ * (n : ℝ) ^ (-s) := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hbound⟩ :=
    exists_gamma_ratio_asymp (a := 1) (b := 1 + s) zero_lt_one (by linarith)
  have hGs : 0 < Real.Gamma (1 + s) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨Real.Gamma (1 + s) * d₁, Real.Gamma (1 + s) * d₂, mul_pos hGs hd₁, mul_pos hGs hd₂, ?_⟩
  intro n hn
  let np : ℕ+ := ⟨n, by omega⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrew : ((n : ℝ) - 1) * ProbabilityTheory.beta ((n : ℝ) - 1) (1 + s) =
      Real.Gamma (1 + s) *
        (Real.Gamma ((np : ℝ) + 1 - 1) / Real.Gamma ((np : ℝ) + (1 + s) - 1)) := by
    rw [ProbabilityTheory.beta]
    have hG1 : ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) - 1) = Real.Gamma (n : ℝ) := by
      rw [← Real.Gamma_add_one (by linarith : (n : ℝ) - 1 ≠ 0), sub_add_cancel]
    have hsum : (n : ℝ) - 1 + (1 + s) = (n : ℝ) + (1 + s) - 1 := by ring
    have hnp : (np : ℝ) = (n : ℝ) := rfl
    rw [hnp, add_sub_cancel_right, ← hsum, mul_div_assoc', ← mul_assoc, hG1,
      mul_comm (Real.Gamma _), mul_div_assoc]
  obtain ⟨hlow, hup⟩ := hbound np
  have hsub : (1 : ℝ) - (1 + s) = -s := by ring
  rw [hsub] at hlow hup
  rw [hrew]
  exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow hGs.le,
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hup hGs.le⟩

/-- Upper decay bound `(n - 1) * B(n - 1, 1 + s) ≤ C * n ^ (-s)` for `s > 0` and `n ≥ 2`. -/
theorem exists_mul_beta_nat_le {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ((n : ℝ) - 1) * ProbabilityTheory.beta ((n : ℝ) - 1) (1 + s) ≤ C * (n : ℝ) ^ (-s) := by
  obtain ⟨_, c₂, _, hc₂, hbound⟩ := exists_mul_beta_nat_asymp hs
  exact ⟨c₂, hc₂, fun n hn ↦ (hbound n hn).2⟩

/-! ### Zhu's power-series estimate -/

private lemma multichoose_eq_gamma_div {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Ring.multichoose c k =
      Real.Gamma ((k : ℝ) + c) / (Real.Gamma c * Real.Gamma ((k : ℝ) + 1)) := by
  induction k with
  | zero =>
    have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
    simp [hGc]
  | succ k ih =>
    have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer c (k + 1)
    have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer c k
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval,
      ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast] at h1
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h2
    rw [← h2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hrec : Ring.multichoose c (k + 1) =
        ((c + (k : ℝ)) / ((k : ℝ) + 1)) * Ring.multichoose c k := by
      have hmul : ((k : ℝ) + 1) * Ring.multichoose c (k + 1) =
          Ring.multichoose c k * (c + (k : ℝ)) := by
        apply mul_left_cancel₀ hfac
        linear_combination h1
      field_simp [hk1]
      linarith
    have hGkc : Real.Gamma (((k + 1 : ℕ) : ℝ) + c) = ((k : ℝ) + c) * Real.Gamma ((k : ℝ) + c) := by
      rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + c = ((k : ℝ) + c) + 1 by ring,
        Real.Gamma_add_one (by positivity)]
    have hGk1 : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1) = ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one, Real.Gamma_add_one hk1]
    have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
    have hGk : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [hrec, ih, hGkc, hGk1]
    field_simp [hk1, hGc, hGk]
    ring

private lemma exists_multichoose_rpow_bounds {c : ℝ} (hc : 0 < c) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ+,
      c₁ * Ring.multichoose c ((n : ℕ) - 1) ≤ (n : ℝ) ^ (c - 1) ∧
      (n : ℝ) ^ (c - 1) ≤ c₂ * Ring.multichoose c ((n : ℕ) - 1) := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hbound⟩ := exists_gamma_ratio_asymp hc zero_lt_one
  have hGc : 0 < Real.Gamma c := Real.Gamma_pos_of_pos hc
  refine ⟨Real.Gamma c / d₂, Real.Gamma c / d₁, div_pos hGc hd₂, div_pos hGc hd₁, fun n ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hbound n
  have hsub : (((n : ℕ) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub n.pos, Nat.cast_one]
  have hmc : Ring.multichoose c ((n : ℕ) - 1) =
      (Real.Gamma ((n : ℝ) + c - 1) / Real.Gamma ((n : ℝ) + 1 - 1)) / Real.Gamma c := by
    rw [multichoose_eq_gamma_div hc, hsub, show (n : ℝ) - 1 + c = (n : ℝ) + c - 1 by ring,
      show (n : ℝ) - 1 + 1 = (n : ℝ) + 1 - 1 by ring, div_div, mul_comm (Real.Gamma _)]
  rw [hmc]
  constructor
  · rw [div_mul_div_comm, mul_comm (Real.Gamma c), mul_div_mul_right _ _ hGc.ne']
    exact (div_le_iff₀ hd₂).mpr (by linarith)
  · rw [div_mul_div_comm, mul_comm (Real.Gamma c), mul_div_mul_right _ _ hGc.ne']
    exact (le_div_iff₀ hd₁).mpr (by linarith)

/-- Summability of `n ↦ n ^ (c - 1) * x ^ n` over `ℕ+` for any `c : ℝ` and `0 ≤ x < 1`. -/
theorem summable_pnat_rpow_mul_pow {c x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun n : ℕ+ ↦ (n : ℝ) ^ (c - 1) * x ^ (n : ℕ) := by
  set c' : ℝ := max c 1
  have hc' : 0 < c' := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  obtain ⟨_, c₂, _, hc₂, hbound⟩ := exists_multichoose_rpow_bounds hc'
  have hhas := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := c')
    (abs_lt.mpr ⟨by linarith, hx1⟩)
  have hsum_mc : Summable fun n : ℕ+ ↦
      (c₂ * Ring.multichoose c' ((n : ℕ) - 1)) * x ^ (n : ℕ) := by
    refine pnatSuccEquiv.symm.summable_iff.mp ?_
    have h1 := (hhas.summable.mul_left (c₂ * x))
    refine h1.congr fun k ↦ ?_
    simp only [Function.comp_apply, pnatSuccEquiv_symm_coe, Nat.add_sub_cancel, pow_succ]
    ring
  refine hsum_mc.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hle_exp : (n : ℝ) ^ (c - 1) ≤ (n : ℝ) ^ (c' - 1) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (sub_le_sub_right (le_max_left c 1) 1)
  exact mul_le_mul_of_nonneg_right (hle_exp.trans (hbound n).2) (pow_nonneg hx0 _)

/-- Sharp two-sided power-series estimate over `ℕ+`: for `c > 0`, there exist `c₁, c₂ > 0` such
that `c₁ * x * (1 - x) ^ (-c) ≤ ∑' n : ℕ+, n ^ (c - 1) * x ^ n ≤ c₂ * x * (1 - x) ^ (-c)` for all
`0 < x < 1`. -/
theorem exists_tsum_pnat_rpow_mul_pow_bounds {c : ℝ} (hc : 0 < c) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {x : ℝ}, 0 < x → x < 1 →
      c₁ * x * (1 - x) ^ (-c) ≤ (∑' n : ℕ+, (n : ℝ) ^ (c - 1) * x ^ (n : ℕ)) ∧
      (∑' n : ℕ+, (n : ℝ) ^ (c - 1) * x ^ (n : ℕ)) ≤ c₂ * x * (1 - x) ^ (-c) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbound⟩ := exists_multichoose_rpow_bounds hc
  refine ⟨c₁, c₂, hc₁, hc₂, fun {x} hx0 hx1 ↦ ?_⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hbase : HasSum (fun n : ℕ+ ↦ Ring.multichoose c ((n : ℕ) - 1) * x ^ (n : ℕ))
      (x * (1 - x) ^ (-c)) := by
    have hhas := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := c)
      (abs_lt.mpr ⟨by linarith, hx1⟩)).mul_left x
    rw [one_div, ← Real.rpow_neg h1x.le] at hhas
    refine (pnatSuccEquiv.symm.hasSum_iff).mp ?_
    refine hhas.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, pnatSuccEquiv_symm_coe, Nat.add_sub_cancel, pow_succ]
    ring
  have hsum := (summable_pnat_rpow_mul_pow (c := c) hx0.le hx1).hasSum
  constructor
  · have hlow := hbase.mul_left c₁
    rw [← mul_assoc] at hlow
    exact hasSum_le (fun n ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbound n).1 (pow_nonneg hx0.le _)) hlow hsum
  · have hup := hbase.mul_left c₂
    rw [← mul_assoc] at hup
    exact hasSum_le (fun n ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbound n).2 (pow_nonneg hx0.le _)) hsum hup

/-- Zhu's asymptotic power-series estimate on `[a, 1)`: for `c > 0` and `a > 0`, there exist
`c₁, c₂ > 0` such that `c₁ * (1 - x) ^ (-c) ≤ ∑' n : ℕ+, n ^ (c - 1) * x ^ n ≤ c₂ * (1 - x) ^ (-c)`
for all `a ≤ x < 1`. -/
theorem exists_tsum_pnat_rpow_mul_pow_asymp {c a : ℝ} (hc : 0 < c) (ha0 : 0 < a) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {x : ℝ}, a ≤ x → x < 1 →
      c₁ * (1 - x) ^ (-c) ≤ (∑' n : ℕ+, (n : ℝ) ^ (c - 1) * x ^ (n : ℕ)) ∧
      (∑' n : ℕ+, (n : ℝ) ^ (c - 1) * x ^ (n : ℕ)) ≤ c₂ * (1 - x) ^ (-c) := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hbound⟩ := exists_tsum_pnat_rpow_mul_pow_bounds hc
  refine ⟨d₁ * a, d₂, mul_pos hd₁ ha0, hd₂, fun {x} hax hx1 ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hax
  have h1x : 0 ≤ (1 - x) ^ (-c) := Real.rpow_nonneg (sub_nonneg.mpr hx1.le) _
  obtain ⟨hlow, hup⟩ := hbound hx0 hx1
  refine ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hax hd₁.le) h1x).trans hlow,
    hup.trans ?_⟩
  calc
    d₂ * x * (1 - x) ^ (-c) ≤ d₂ * 1 * (1 - x) ^ (-c) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1.le hd₂.le) h1x
    _ = d₂ * (1 - x) ^ (-c) := by rw [mul_one]

/-! ### Bernoulli's inequality -/

/-- Bernoulli's inequality for real exponent `p ≥ 1`: `1 - p * x ≤ (1 - x) ^ p` whenever `x ≤ 1`.
-/
theorem one_sub_mul_le_rpow_one_sub {p x : ℝ} (hp : 1 ≤ p) (hx1 : x ≤ 1) :
    1 - p * x ≤ (1 - x) ^ p := by
  have h := one_add_mul_self_le_rpow_one_add (s := -x) (by linarith) hp
  simpa only [mul_neg, ← sub_eq_add_neg] using h

end Papers.arxiv_2104_04949

end
