module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of Meromorphic
   functions concerning k-th derivatives and difference operators", arXiv:2107.12345,
   https://arxiv.org/abs/2107.12345. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12345.FourValueUniqueness
public import Papers.arxiv_2107_12345.PowerSharing

import PaperLib.Analysis.Meromorphic.WeierstrassFactorization
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.FiniteOrder
import TauCeti.Analysis.Complex.Liouville

/-!
# Power-Sharing Uniqueness Theorems for $k$-th Derivatives and Difference Operators

Completes all remaining main results, literature corollaries, examples, and remarks in Section 1 of
Goutam Haldar, *Uniqueness of Meromorphic functions concerning k-th derivatives and difference
operators* (`arXiv:2107.12345v1`):

1. **Elimination of the reciprocal product branch (`F · G ≡ 1`)**:
   - When `nevanlinnaOrder f = 0`, an entire zero-free normal form of `iteratedDeriv k f` (`1 ≤ k`)
     would have exponential logarithm `H` of growth `O(‖z‖^(1/2))`, forcing `H` to be constant
     (`not_pow_mul_eventuallyEq_one_of_zero_order`).
   - When `IsFiniteNevanlinnaOrder f`, an entire zero-free normal form of `iteratedDeriv k f` equals
     `exp(P(z))` for a polynomial `P` of degree `d ≥ 1`, while `L(z, f₀) = ω exp(-P(z))`; applying
     `iteratedDeriv k` yields `∑ a_j exp(P(z + c_j) + P(z)) = ω Q_k(z)` with `Q_k ≠ 0`, which is
     impossible along the ray where `P.leadingCoeff * u ^ d = -‖P.leadingCoeff‖`
     (`not_linearDiffPoly_pow_mul_iteratedDeriv_pow_eventuallyEq_one`).
2. **Meromorphic linear difference uniqueness (Theorem 1.6) and specializations
   (Theorems 1.2–1.5, Example 1.1, Remark 1.1, Corollary 1.1)**.
3. **Entire linear difference uniqueness (Theorem 1.7)** with lowered thresholds `n ≥ 5` (`l ≥ 1`)
   and `n ≥ 8` (`l = 0`).
4. **Zero-order linear $q$-difference uniqueness (Theorem 1.11) and specializations
   (Theorems 1.8–1.10)**.

## Main declarations

* `Papers.arxiv_2107_12345.iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly` (Theorem 1.6)
* `Papers.arxiv_2107_12345.deriv_eventuallyEq_const_mul_shift_of_sharesCM_nonzero`
  (Theorem 1.2)
* `Papers.arxiv_2107_12345.deriv_eventuallyEq_const_mul_shift_of_weight_two_zero`
  (Theorem 1.3)
* `Papers.arxiv_2107_12345.deriv_eventuallyEq_const_mul_shift_of_weight_two_top`
  (Theorem 1.4)
* `Papers.arxiv_2107_12345.deriv_eventuallyEq_const_mul_shift_of_weight_zero_zero`
  (Theorem 1.5)
* `Papers.arxiv_2107_12345.exampleExpFunc`,
  `Papers.arxiv_2107_12345.deriv_exampleExpFunc_eq_linearDiffPoly`,
  `Papers.arxiv_2107_12345.exampleExpFunc_sharesWithWeight` (Example 1.1)
* `Papers.arxiv_2107_12345.linearDiffPoly_eq_iter_fwdDiff` (Remark 1.1)
* `Papers.arxiv_2107_12345.iteratedDeriv_eventuallyEq_const_mul_iter_fwdDiff` (Corollary 1.1)
* `Papers.arxiv_2107_12345.iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly_of_entire`,
  `Papers.arxiv_2107_12345.iteratedDeriv_eq_const_mul_linearDiffPoly_of_entire` (Theorem 1.7)
* `Papers.arxiv_2107_12345.iteratedDeriv_eventuallyEq_const_mul_linearQDiffPoly_of_zero_order`
  (Theorem 1.11)
* `Papers.arxiv_2107_12345.deriv_eventuallyEq_const_mul_qShift_of_weight_two_zero`
  (Theorem 1.8)
* `Papers.arxiv_2107_12345.deriv_eventuallyEq_const_mul_qShift_of_weight_two_top`
  (Theorem 1.9)
* `Papers.arxiv_2107_12345.deriv_eventuallyEq_const_mul_qShift_of_weight_zero_zero`
  (Theorem 1.10)

## Source correspondence

* `main.tex` (`arXiv:2107.12345v1`):
  - Theorem 1.2 (`main.tex:98-100`):
    `deriv_eventuallyEq_const_mul_shift_of_sharesCM_nonzero`
  - Theorem 1.3 (`main.tex:102-104`):
    `deriv_eventuallyEq_const_mul_shift_of_weight_two_zero`
  - Theorem 1.4 (`main.tex:105-107`):
    `deriv_eventuallyEq_const_mul_shift_of_weight_two_top`
  - Theorem 1.5 (`main.tex:108-110`):
    `deriv_eventuallyEq_const_mul_shift_of_weight_zero_zero`
  - Theorem 1.6 (`main.tex:119-128, 244-284`):
    `iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly`
  - Example 1.1 (`main.tex:130-131`):
    `exampleExpFunc`, `exampleShiftConst`, `isNonConstantEntire_exampleExpFunc`,
    `isFiniteNevanlinnaOrder_exampleExpFunc`, `deriv_exampleExpFunc_eq_linearDiffPoly`,
    `exampleExpFunc_sharesWithWeight`
  - Remark 1.1 (`main.tex:132-134`):
    `fwdDiffIterCoeff`, `fwdDiffIterShift`, `linearDiffPoly_eq_iter_fwdDiff`
  - Corollary 1.1 (`main.tex:135-144`):
    `iteratedDeriv_eventuallyEq_const_mul_iter_fwdDiff`
  - Theorem 1.7 (`main.tex:146-153`):
    `iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly_of_entire`,
    `iteratedDeriv_eq_const_mul_linearDiffPoly_of_entire`
  - Theorem 1.8 (`main.tex:155-157`):
    `deriv_eventuallyEq_const_mul_qShift_of_weight_two_zero`
  - Theorem 1.9 (`main.tex:158-160`):
    `deriv_eventuallyEq_const_mul_qShift_of_weight_two_top`
  - Theorem 1.10 (`main.tex:161-163`):
    `deriv_eventuallyEq_const_mul_qShift_of_weight_zero_zero`
  - Theorem 1.11 (`main.tex:165-174`):
    `iteratedDeriv_eventuallyEq_const_mul_linearQDiffPoly_of_zero_order`
-/

public section

namespace Papers.arxiv_2107_12345

open Asymptotics Bornology Filter MeromorphicOn Metric Polynomial Real Set Topology
  ValueDistribution
open scoped ENNReal Finset fwdDiff NNReal

/-! ### Section 1: Pole Multiplicity, Codiscrete Roots of Unity, and Exponential Normal Forms -/

private lemma meromorphic_iteratedDeriv {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∀ k : ℕ, Meromorphic (iteratedDeriv k f)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (meromorphic_iteratedDeriv hf k).deriv

private lemma differentiable_iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∀ k : ℕ, Differentiable ℂ (iteratedDeriv k f)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    have ih := differentiable_iteratedDeriv hf k
    exact fun z ↦
      (ih.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)).deriv.differentiableAt

private lemma eq_of_continuous_of_eventuallyEq {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfg : f =ᶠ[codiscrete ℂ] g) :
    ∀ z : ℂ, f z = g z :=
  eq_of_continuous_of_eventuallyEq_codiscrete hf hg hfg

/-- Every pole of `iteratedDeriv k f` (`1 ≤ k`) has multiplicity at least `2`, so
`2 * truncatedLogCounting (iteratedDeriv k f) ⊤ r ≤ characteristic (iteratedDeriv k f) ⊤ r`
for `1 ≤ r`. -/
theorem two_mul_truncatedLogCounting_iteratedDeriv_top_le {f : ℂ → ℂ} (hf : Meromorphic f)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr1 : 1 ≤ r) :
    2 * truncatedLogCounting (iteratedDeriv k f) ⊤ r ≤
      characteristic (iteratedDeriv k f) ⊤ r := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  set h := iteratedDeriv (k - 1) f
  have hh : Meromorphic h := meromorphic_iteratedDeriv hf (k - 1)
  have hfk_eq : iteratedDeriv k f = deriv h := by
    dsimp [h]; conv_lhs => rw [hk_eq, iteratedDeriv_succ]
  rw [hfk_eq]
  have hdiv : 2 • (valueDivisor (deriv h) ⊤).truncate₁ ≤ valueDivisor (deriv h) ⊤ := fun z ↦ by
    change 2 * min (valueDivisor (deriv h) ⊤ z) 1 ≤ valueDivisor (deriv h) ⊤ z
    rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
      divisor_apply hh.deriv.meromorphicOn (mem_univ z)]
    rcases lt_or_ge (meromorphicOrderAt h z) 0 with hneg | hnn
    · lift meromorphicOrderAt h z to ℤ using hneg.ne_top with m hm
      have hm_lt : m < 0 := by simpa [← hm] using hneg
      have hdh : meromorphicOrderAt (deriv h) z = ((m - 1 : ℤ) : WithTop ℤ) :=
        meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr (by omega)) hm.symm
      rw [hdh]
      simp only [WithTop.untop₀_coe]
      omega
    · obtain ⟨G, hGa, hGeq⟩ := (hh z).meromorphicOrderAt_nonneg_iff.mp hnn
      have hdh_nn : 0 ≤ meromorphicOrderAt (deriv h) z := by
        rw [meromorphicOrderAt_congr hGeq.nhdsNE_deriv]
        exact hGa.deriv.meromorphicOrderAt_nonneg
      simp [WithTop.untop₀_nonneg.mpr hdh_nn]
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr1
  simp only [map_nsmul, logCounting_truncate_valueDivisor, logCounting_valueDivisor] at hle
  dsimp only [Pi.smul_apply] at hle
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hle
  have hp : 0 ≤ proximity (deriv h) ⊤ r := proximity_nonneg r
  simp only [characteristic, Pi.add_apply]
  linarith

/-- If `g₁, g₂ : ℂ → ℂ` are non-constant meromorphic functions and `g₁ ^ n =ᶠ[codiscrete ℂ] g₂ ^ n`
with `1 ≤ n`, then `g₂ =ᶠ[codiscrete ℂ] fun z ↦ t * g₁ z` for an `n`-th root of unity `t`. -/
theorem exists_root_of_unity_of_pow_eventuallyEq {g₁ g₂ : ℂ → ℂ}
    (hg₁ : IsNonConstantMeromorphic g₁) (hg₂ : IsNonConstantMeromorphic g₂)
    {n : ℕ} (hn : 1 ≤ n)
    (hpow : (fun z ↦ g₁ z ^ n) =ᶠ[codiscrete ℂ] (fun z ↦ g₂ z ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧ g₂ =ᶠ[codiscrete ℂ] fun z ↦ t * g₁ z := by
  set q : ℂ → ℂ := fun z ↦ g₂ z / g₁ z
  have hq : Meromorphic q := hg₂.meromorphic.fun_div hg₁.meromorphic
  have hg₁_nz : ∀ᶠ z in codiscrete ℂ, g₁ z ≠ 0 :=
    hg₁.meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      fun z _ ↦ hg₁.meromorphicOrderAt_ne_top z
  have hq_pow : (fun z ↦ q z ^ n) =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hpow, hg₁_nz] with z hpz hnz
    dsimp [q]
    rw [div_pow, ← hpz, div_self (pow_ne_zero n hnz)]
  have hdq : deriv q =ᶠ[codiscrete ℂ] 0 := by
    have hd_pow := deriv_congr_codiscrete hq_pow
    rw [EventuallyEq, Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
    intro z
    filter_upwards [(hq z).eventually_analyticAt,
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hq_pow z,
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hd_pow z] with w hqw hpw hdw
    have hd_eq : deriv (fun u ↦ q u ^ n) w = (n : ℂ) * q w ^ (n - 1) * deriv q w :=
      deriv_fun_pow hqw.differentiableAt n
    rw [hd_eq, deriv_const] at hdw
    have hqw_nz : q w ≠ 0 := fun h0 ↦
      zero_ne_one ((zero_pow (by omega : n ≠ 0)).symm.trans (h0 ▸ hpw))
    have hcoef_nz : (n : ℂ) * q w ^ (n - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hqw_nz)
    exact (mul_eq_zero.mp hdw).resolve_left hcoef_nz
  obtain ⟨t, hqt⟩ := eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero hq hdq
  have hboth : ∀ᶠ z in 𝓝[≠] (0 : ℂ), q z = t ∧ q z ^ n = 1 :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp (hqt.and hq_pow) 0
  obtain ⟨z₀, hqt₀, hqp₀⟩ := hboth.exists
  have htn : t ^ n = 1 := hqt₀ ▸ hqp₀
  have ht0 : t ≠ 0 := fun h0 ↦
    zero_ne_one ((zero_pow (by omega : n ≠ 0)).symm.trans (h0 ▸ htn))
  refine ⟨t, ht0, htn, ?_⟩
  filter_upwards [hqt, hg₁_nz] with z hqz hnz
  have hdiv : g₂ z / g₁ z = t := hqz
  exact (div_eq_iff hnz).mp hdiv

private lemma meromorphicOrderAt_pow_int_aux {g : ℂ → ℂ} (hg : Meromorphic g) {z : ℂ} {d : ℤ}
    (hd : meromorphicOrderAt g z = (d : ℤ)) :
    ∀ n : ℕ, meromorphicOrderAt (fun w ↦ g w ^ n) z = (((n : ℤ) * d : ℤ) : WithTop ℤ)
  | 0 => by
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [meromorphicOrderAt_eq_int_iff analyticAt_const.meromorphicAt]
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun _ ↦ by simp⟩
  | n + 1 => by
    have heq : (fun w ↦ g w ^ (n + 1)) = (fun w ↦ g w ^ n) * g := by ext w; rw [pow_succ]; rfl
    rw [heq, meromorphicOrderAt_mul ((hg z).fun_pow n) (hg z),
      meromorphicOrderAt_pow_int_aux hg hd n, hd]
    exact (WithTop.coe_add ((n : ℤ) * d) d).symm.trans (by congr 1; push_cast; ring)

private lemma meromorphicOrderAt_eq_zero_of_pow_mul_eventuallyEq_one {g₁ g₂ : ℂ → ℂ}
    (hg₁ : IsNonConstantMeromorphic g₁) (hg₂ : IsNonConstantMeromorphic g₂)
    {n : ℕ} (hn : 1 ≤ n)
    (htop : SharesIM ⊤ (fun z ↦ g₁ z ^ n) (fun z ↦ g₂ z ^ n))
    (hmul : (fun z ↦ g₁ z ^ n * g₂ z ^ n) =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ)) (z : ℂ) :
    meromorphicOrderAt g₁ z = 0 ∧ meromorphicOrderAt g₂ z = 0 := by
  lift meromorphicOrderAt g₁ z to ℤ using hg₁.meromorphicOrderAt_ne_top z with d₁ hd₁
  lift meromorphicOrderAt g₂ z to ℤ using hg₂.meromorphicOrderAt_ne_top z with d₂ hd₂
  have hord1 : meromorphicOrderAt (fun w ↦ g₁ w ^ n) z = (((n : ℤ) * d₁ : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_pow_int_aux hg₁.meromorphic hd₁.symm n
  have hord2 : meromorphicOrderAt (fun w ↦ g₂ w ^ n) z = (((n : ℤ) * d₂ : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_pow_int_aux hg₂.meromorphic hd₂.symm n
  have hprod_ord : meromorphicOrderAt (fun w ↦ g₁ w ^ n * g₂ w ^ n) z = (0 : ℤ) := by
    rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hmul z),
      meromorphicOrderAt_eq_int_iff analyticAt_const.meromorphicAt]
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun _ ↦ by simp⟩
  have hprod_eq : (fun w ↦ g₁ w ^ n * g₂ w ^ n) = (fun w ↦ g₁ w ^ n) * (fun w ↦ g₂ w ^ n) := rfl
  rw [hprod_eq, meromorphicOrderAt_mul ((hg₁.meromorphic z).fun_pow n)
    ((hg₂.meromorphic z).fun_pow n), hord1, hord2, ← WithTop.coe_add] at hprod_ord
  have hsum0 : (n : ℤ) * d₁ + (n : ℤ) * d₂ = 0 := WithTop.coe_inj.mp hprod_ord
  have hd_sum : d₁ + d₂ = 0 := by
    have : (n : ℤ) * (d₁ + d₂) = 0 := by linarith
    rcases mul_eq_zero.mp this with hn0 | hd0
    · omega
    · exact hd0
  have hshare_z := (sharesIM_iff.mp htop).2.2 z
  have hv1 : (valueMultiplicity (fun w ↦ g₁ w ^ n) ⊤ z : ℤ) = max (-((n : ℤ) * d₁)) 0 := by
    rw [natCast_valueMultiplicity, valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
      negPart_def, divisor_apply hg₁.meromorphic.fun_pow.meromorphicOn (mem_univ z), hord1]
    rfl
  have hv2 : (valueMultiplicity (fun w ↦ g₂ w ^ n) ⊤ z : ℤ) = max (-((n : ℤ) * d₂)) 0 := by
    rw [natCast_valueMultiplicity, valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
      negPart_def, divisor_apply hg₂.meromorphic.fun_pow.meromorphicOn (mem_univ z), hord2]
    rfl
  have hpole_iff : d₁ < 0 ↔ d₂ < 0 := by
    have h1 : 0 < valueMultiplicity (fun w ↦ g₁ w ^ n) ⊤ z ↔ d₁ < 0 := by
      rw [← Nat.cast_pos (α := ℤ), hv1]
      exact ⟨fun h ↦ by
        have : 0 < -((n : ℤ) * d₁) := by omega
        exact neg_of_mul_neg_right (by omega : (n : ℤ) * d₁ < 0) (by omega : 0 ≤ (n : ℤ)),
        fun h ↦ by
          have : (n : ℤ) * d₁ < 0 := mul_neg_of_pos_of_neg (by omega) h
          omega⟩
    have h2 : 0 < valueMultiplicity (fun w ↦ g₂ w ^ n) ⊤ z ↔ d₂ < 0 := by
      rw [← Nat.cast_pos (α := ℤ), hv2]
      exact ⟨fun h ↦ by
        have : 0 < -((n : ℤ) * d₂) := by omega
        exact neg_of_mul_neg_right (by omega : (n : ℤ) * d₂ < 0) (by omega : 0 ≤ (n : ℤ)),
        fun h ↦ by
          have : (n : ℤ) * d₂ < 0 := mul_neg_of_pos_of_neg (by omega) h
          omega⟩
    exact h1.symm.trans (hshare_z.trans h2)
  have hd10 : d₁ = 0 := by omega
  have hd20 : d₂ = 0 := by omega
  exact ⟨by simp [hd10], by simp [hd20]⟩

private lemma meromorphicOrderAt_nonneg_of_deriv_nonneg {h : ℂ → ℂ} {z : ℂ}
    (hd : 0 ≤ meromorphicOrderAt (deriv h) z) : 0 ≤ meromorphicOrderAt h z := by
  by_contra hlt
  push Not at hlt
  lift meromorphicOrderAt h z to ℤ using hlt.ne_top with m hm
  have hm_lt : m < 0 := by simpa [← hm] using hlt
  have hdh : meromorphicOrderAt (deriv h) z = ((m - 1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr (by omega)) hm.symm
  rw [hdh] at hd
  exact (by omega : ¬ (0 : ℤ) ≤ m - 1) (by exact_mod_cast hd)

private lemma meromorphicOrderAt_nonneg_of_iteratedDeriv_nonneg {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∀ k : ℕ, (∀ z : ℂ, 0 ≤ meromorphicOrderAt (iteratedDeriv k f) z) →
      ∀ z : ℂ, 0 ≤ meromorphicOrderAt f z
  | 0 => fun h z ↦ by simpa [iteratedDeriv_zero] using h z
  | k + 1 => fun h ↦ meromorphicOrderAt_nonneg_of_iteratedDeriv_nonneg hf k fun z ↦
      meromorphicOrderAt_nonneg_of_deriv_nonneg (by simpa [iteratedDeriv_succ] using h z)

private lemma exists_entire_normalForm_exp_of_iteratedDeriv_ord_zero {f : ℂ → ℂ}
    (hf : Meromorphic f) {k : ℕ} (hord0 : ∀ z : ℂ, meromorphicOrderAt (iteratedDeriv k f) z = 0) :
    ∃ (f₀ H : ℂ → ℂ), Differentiable ℂ f₀ ∧ Differentiable ℂ H ∧
      f =ᶠ[codiscrete ℂ] f₀ ∧ ∀ z : ℂ, iteratedDeriv k f₀ z = Complex.exp (H z) := by
  have hf_nn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt f z :=
    meromorphicOrderAt_nonneg_of_iteratedDeriv_nonneg hf k fun z ↦ by rw [hord0 z]
  set f₀ := toMeromorphicNFOn f univ
  have hf₀_cod : f =ᶠ[codiscrete ℂ] f₀ := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
  have hf₀_an : ∀ z : ℂ, AnalyticAt ℂ f₀ z := fun z ↦ by
    refine ((meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ z)
      ).meromorphicOrderAt_nonneg_iff_analyticAt).mp ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn (mem_univ z)]
    exact hf_nn z
  have hf₀_diff : Differentiable ℂ f₀ := fun z ↦ (hf₀_an z).differentiableAt
  have hfk₀_diff : Differentiable ℂ (iteratedDeriv k f₀) :=
    differentiable_iteratedDeriv hf₀_diff k
  have hfk₀_cod : iteratedDeriv k f =ᶠ[codiscrete ℂ] iteratedDeriv k f₀ :=
    iteratedDeriv_congr_codiscrete hf₀_cod k
  have hfk₀_ord0 : ∀ z : ℂ, meromorphicOrderAt (iteratedDeriv k f₀) z = 0 := fun z ↦ by
    rw [← meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hfk₀_cod z), hord0 z]
  have hfk₀_an : ∀ z : ℂ, AnalyticAt ℂ (iteratedDeriv k f₀) z :=
    fun z ↦ hfk₀_diff.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)
  have hfk₀_nz : ∀ z : ℂ, iteratedDeriv k f₀ z ≠ 0 := fun z hz0 ↦ by
    have hlim : Tendsto (iteratedDeriv k f₀) (𝓝[≠] z) (𝓝 0) :=
      hz0 ▸ ((hfk₀_an z).continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto
    have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos (hfk₀_an z).meromorphicAt).mp hlim
    rw [hfk₀_ord0 z] at hpos
    exact lt_irrefl 0 hpos
  have hdiv_one : divisor (fun _ : ℂ ↦ (1 : ℂ)) univ = 0 := by
    ext z
    have ho : meromorphicOrderAt (fun _ : ℂ ↦ (1 : ℂ)) z = (0 : ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff analyticAt_const.meromorphicAt]
      exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun _ ↦ by simp⟩
    rw [divisor_apply (fun w _ ↦ analyticAt_const.meromorphicAt) (mem_univ z), ho]
    rfl
  have hdiv_fk₀ : divisor (iteratedDeriv k f₀) univ = 0 := by
    ext z
    rw [divisor_apply (fun w _ ↦ (hfk₀_an w).meromorphicAt) (mem_univ z), hfk₀_ord0 z]
    rfl
  obtain ⟨H, hH_diff, hH_eq⟩ :=
    (Complex.differentiable_divisor_eq_iff_exists_exp (differentiable_const (1 : ℂ))
      ⟨0, one_ne_zero⟩ hdiv_one hfk₀_diff).mp ⟨⟨0, hfk₀_nz 0⟩, hdiv_fk₀⟩
  exact ⟨f₀, H, hf₀_diff, hH_diff, hf₀_cod, fun z ↦ by simpa using hH_eq z⟩

/-! ### Section 2: Ruling Out `F · G ≡ 1` in the Zero-Order and Finite-Order Regimes -/

private lemma hasOrderLE_iteratedDeriv {f : ℂ → ℂ} (hf : Meromorphic f) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hord : HasOrderLE f σ) : ∀ k : ℕ, HasOrderLE (iteratedDeriv k f) σ
  | 0 => by simpa [iteratedDeriv_zero] using hord
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact hasOrderLE_deriv (meromorphic_iteratedDeriv hf k) hσ0
      (hasOrderLE_iteratedDeriv hf hσ0 hord k)

private lemma hasOrderLE_congr_codiscrete {g₁ g₂ : ℂ → ℂ} (hfg : g₁ =ᶠ[codiscrete ℂ] g₂)
    {σ : ℝ} (hord : HasOrderLE g₁ σ) : HasOrderLE g₂ σ := by
  rw [hasOrderLE_iff] at hord ⊢
  intro σ' hσ'
  refine (hord σ' hσ').congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  exact characteristic_congr_codiscrete hfg (zero_lt_one.trans_le hr1).ne'

/-- When `nevanlinnaOrder f = 0`, the reciprocal product relation `g₁^n · (f^{(k)})^n ≡ 1` is
impossible for any non-constant meromorphic `g₁` sharing `∞` IM with `(f^{(k)})^n`. -/
theorem not_pow_mul_eventuallyEq_one_of_zero_order {f g₁ : ℂ → ℂ}
    (hf : Meromorphic f) (hord0 : nevanlinnaOrder f = 0)
    (hg₁ : IsNonConstantMeromorphic g₁) {k n : ℕ}
    (hg₂ : IsNonConstantMeromorphic (iteratedDeriv k f)) (hn : 1 ≤ n)
    (htop : SharesIM ⊤ (fun z ↦ g₁ z ^ n) (fun z ↦ iteratedDeriv k f z ^ n)) :
    ¬ ((fun z ↦ g₁ z ^ n * iteratedDeriv k f z ^ n) =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ)) := by
  intro hmul
  have hord_z : ∀ z : ℂ, meromorphicOrderAt (iteratedDeriv k f) z = 0 :=
    fun z ↦ (meromorphicOrderAt_eq_zero_of_pow_mul_eventuallyEq_one hg₁ hg₂ hn htop hmul z).2
  obtain ⟨f₀, H, hf₀_diff, hH_diff, hf₀_cod, hfk₀_exp⟩ :=
    exists_entire_normalForm_exp_of_iteratedDeriv_ord_zero hf hord_z
  have hfk₀_diff : Differentiable ℂ (iteratedDeriv k f₀) :=
    differentiable_iteratedDeriv hf₀_diff k
  have hf_ord0 : HasOrderLE f 0 :=
    (nevanlinnaOrder_le_ofReal_iff (le_rfl : (0 : ℝ) ≤ 0)).mp (by simp [hord0])
  have hfk₀_ord0 : HasOrderLE (iteratedDeriv k f₀) 0 :=
    hasOrderLE_congr_codiscrete (iteratedDeriv_congr_codiscrete hf₀_cod k)
      (hasOrderLE_iteratedDeriv hf le_rfl hf_ord0 k)
  have htau0 : TauCeti.OrderLE (fun z ↦ Complex.exp (H z)) 0 := by
    have hfun : iteratedDeriv k f₀ = fun z ↦ Complex.exp (H z) := funext hfk₀_exp
    rw [← hfun]
    exact (hasOrderLE_iff_orderLE hfk₀_diff le_rfl).mp hfk₀_ord0
  have hH_bigO : H =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ (1 / 2 : ℝ) :=
    hH_diff.isBigO_of_cexp_isBigO (by norm_num) (htau0.isBigO (by norm_num))
  have hH_littleO : H =o[cobounded ℂ] (· ^ (0 + 1)) := by
    have h2 : (fun z : ℂ ↦ ‖z‖ ^ (1 / 2 : ℝ)) =o[cobounded ℂ] fun z : ℂ ↦ ‖z ^ 1‖ := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (max 1 (c⁻¹ ^ 2))]
        with z hz
      have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
      have hz0 : 0 ≤ ‖z‖ := zero_le_one.trans hz1
      have hcinv_sq : c⁻¹ ^ 2 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
      set s : ℝ := ‖z‖ ^ (1 / 2 : ℝ)
      have hs0 : 0 ≤ s := Real.rpow_nonneg hz0 _
      have hs_sq : s * s = ‖z‖ := by
        dsimp [s]
        rw [← Real.rpow_add (zero_lt_one.trans_le hz1),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      have hcs_nn : 0 ≤ c * s := mul_nonneg hc.le hs0
      have hcs_sq : 1 ≤ (c * s) ^ 2 := by
        calc (1 : ℝ) = c ^ 2 * c⁻¹ ^ 2 := by field_simp [hc.ne']
          _ ≤ c ^ 2 * ‖z‖ := by gcongr
          _ = (c * s) ^ 2 := by rw [← hs_sq]; ring
      have h1_le_cs : 1 ≤ c * s := by
        by_contra hlt
        push Not at hlt
        have : (c * s) ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hcs_nn, abs_one])
        linarith
      have hmul : s ≤ c * ‖z‖ := by
        calc s = 1 * s := (one_mul s).symm
          _ ≤ (c * s) * s := by gcongr
          _ = c * (s * s) := by ring
          _ = c * ‖z‖ := by rw [hs_sq]
      rw [pow_one, Real.norm_of_nonneg hs0, Real.norm_of_nonneg hz0]
      exact hmul
    exact (hH_bigO.trans_isLittleO h2).of_norm_right
  obtain ⟨P, hP_deg, hHP⟩ := hH_diff.exists_eq_polynomial_eval_of_isLittleO_pow hH_littleO
  have hP_const : P = Polynomial.C (P.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP_deg)
  have hev : ∀ z : ℂ, P.eval z = P.coeff 0 := fun z ↦ by
    conv_lhs => rw [hP_const]
    exact Polynomial.eval_C
  apply hg₂.not_eventuallyEq_const
  refine ⟨Complex.exp (P.coeff 0), (iteratedDeriv_congr_codiscrete hf₀_cod k).trans ?_⟩
  exact Eventually.of_forall fun z ↦ by
    dsimp only
    rw [hfk₀_exp z, congrFun hHP z, hev z]

private noncomputable def expNegPolyDeriv (P : ℂ[X]) : ℕ → ℂ[X]
  | 0 => 1
  | m + 1 =>
    Polynomial.derivative (expNegPolyDeriv P m) - expNegPolyDeriv P m * Polynomial.derivative P

private lemma iteratedDeriv_cexp_neg_eval (P : ℂ[X]) :
    ∀ (m : ℕ) (z : ℂ),
      iteratedDeriv m (fun w ↦ Complex.exp (-P.eval w)) z =
        (expNegPolyDeriv P m).eval z * Complex.exp (-P.eval z)
  | 0, z => by simp [iteratedDeriv_zero, expNegPolyDeriv]
  | m + 1, z => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun w ↦ Complex.exp (-P.eval w)) =
        fun w ↦ (expNegPolyDeriv P m).eval w * Complex.exp (-P.eval w) :=
      funext (iteratedDeriv_cexp_neg_eval P m)
    rw [hfun]
    set Q := expNegPolyDeriv P m
    have hdQ : HasDerivAt Q.eval ((Polynomial.derivative Q).eval z) z := Q.hasDerivAt z
    have hdE : HasDerivAt (fun w ↦ Complex.exp (-P.eval w))
        (Complex.exp (-P.eval z) * -(Polynomial.derivative P).eval z) z :=
      ((P.hasDerivAt z).neg).cexp
    change deriv (Q.eval * fun w ↦ Complex.exp (-P.eval w)) z = _
    rw [(hdQ.mul hdE).deriv]
    simp only [expNegPolyDeriv, Polynomial.eval_sub, Polynomial.eval_mul]
    ring

private lemma derivative_ne_zero_and_natDegree_of_pos {P : ℂ[X]} (hP : 1 ≤ P.natDegree) :
    Polynomial.derivative P ≠ 0 ∧ (Polynomial.derivative P).natDegree = P.natDegree - 1 := by
  set r := P.natDegree - 1
  have hr_add : r + 1 = P.natDegree := Nat.sub_add_cancel hP
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP
  have hcoeff_r : (Polynomial.derivative P).coeff r ≠ 0 := by
    rw [Polynomial.coeff_derivative, hr_add, Polynomial.coeff_natDegree]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0)
      (by exact_mod_cast (by omega : r + 1 ≠ 0))
  have hdeg_le : (Polynomial.derivative P).natDegree ≤ r := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < N + 1), zero_mul]
  exact ⟨fun h0 ↦ hcoeff_r (by simp [h0]),
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le hcoeff_r⟩

private lemma expNegPolyDeriv_ne_zero_and_natDegree {P : ℂ[X]} (hP : 1 ≤ P.natDegree) :
    ∀ m : ℕ, expNegPolyDeriv P m ≠ 0 ∧ (expNegPolyDeriv P m).natDegree = m * (P.natDegree - 1)
  | 0 => ⟨by simp [expNegPolyDeriv], by simp [expNegPolyDeriv]⟩
  | m + 1 => by
    obtain ⟨hQ0, hQdeg⟩ := expNegPolyDeriv_ne_zero_and_natDegree hP m
    obtain ⟨hdP0, hdPdeg⟩ := derivative_ne_zero_and_natDegree_of_pos hP
    set Q := expNegPolyDeriv P m
    have hmul0 : Q * Polynomial.derivative P ≠ 0 := mul_ne_zero hQ0 hdP0
    have hmul_deg : (Q * Polynomial.derivative P).natDegree = (m + 1) * (P.natDegree - 1) := by
      rw [Polynomial.natDegree_mul hQ0 hdP0, hQdeg, hdPdeg, Nat.succ_mul]
    rcases Nat.eq_zero_or_pos Q.natDegree with hQ_const | hQ_pos
    · have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_const
      have hdQ_zero : Polynomial.derivative Q = 0 := by rw [hQC, Polynomial.derivative_C]
      refine ⟨?_, ?_⟩
      · simp only [expNegPolyDeriv, Q, hdQ_zero, zero_sub, neg_ne_zero]
        exact hmul0
      · simp only [expNegPolyDeriv, Q, hdQ_zero, zero_sub, Polynomial.natDegree_neg]
        exact hmul_deg
    · obtain ⟨_, hdQdeg⟩ := derivative_ne_zero_and_natDegree_of_pos hQ_pos
      have hlt : (Polynomial.derivative Q).natDegree < (Q * Polynomial.derivative P).natDegree := by
        rw [hdQdeg, Polynomial.natDegree_mul hQ0 hdP0, hdPdeg]
        omega
      have hdeg_eq : (expNegPolyDeriv P (m + 1)).natDegree =
          (Q * Polynomial.derivative P).natDegree := by
        simpa [expNegPolyDeriv, Q] using Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt
      refine ⟨?_, hdeg_eq.trans hmul_deg⟩
      intro h0
      have h0deg : (expNegPolyDeriv P (m + 1)).natDegree = 0 := by simp [h0]
      have : (Q * Polynomial.derivative P).natDegree = 0 := hdeg_eq.symm.trans h0deg
      omega

private lemma iteratedDeriv_shift_entire {h : ℂ → ℂ} (hh : Differentiable ℂ h) (c : ℂ) :
    ∀ m : ℕ, iteratedDeriv m (fun z ↦ h (z + c)) = fun z ↦ iteratedDeriv m h (z + c)
  | 0 => rfl
  | m + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_shift_entire hh c m]
    ext z
    rw [iteratedDeriv_succ]
    have hm_diff := differentiable_iteratedDeriv hh m
    have hd : HasDerivAt (fun w ↦ iteratedDeriv m h (w + c))
        (deriv (iteratedDeriv m h) (z + c) * 1) z :=
      (hm_diff.differentiableAt.hasDerivAt).comp z ((hasDerivAt_id z).add_const c)
    simpa using hd.deriv

private lemma iteratedDeriv_linearDiffPoly_entire {p : ℕ} (a_coeff c_shift : Fin (p + 1) → ℂ)
    {f₀ : ℂ → ℂ} (hf₀ : Differentiable ℂ f₀) :
    ∀ m : ℕ, iteratedDeriv m (linearDiffPoly a_coeff c_shift f₀) =
      fun z ↦ ∑ j : Fin (p + 1), a_coeff j * iteratedDeriv m f₀ (z + c_shift j)
  | 0 => by ext z; simp [iteratedDeriv_zero, linearDiffPoly_apply]
  | m + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_linearDiffPoly_entire a_coeff c_shift hf₀ m]
    ext z
    simp_rw [iteratedDeriv_succ]
    have hm_diff := differentiable_iteratedDeriv hf₀ m
    have hd : HasDerivAt
        (fun w ↦ ∑ j : Fin (p + 1), a_coeff j * iteratedDeriv m f₀ (w + c_shift j))
        (∑ j : Fin (p + 1), a_coeff j * deriv (iteratedDeriv m f₀) (z + c_shift j)) z := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hc : HasDerivAt (fun w ↦ iteratedDeriv m f₀ (w + c_shift j))
          (deriv (iteratedDeriv m f₀) (z + c_shift j) * 1) z :=
        (hm_diff.differentiableAt.hasDerivAt).comp z ((hasDerivAt_id z).add_const (c_shift j))
      simpa using hc.const_mul (a_coeff j)
    exact hd.deriv

private lemma tendsto_cexp_eval_shift_add_eval_ray {P : ℂ[X]} (hP : 1 ≤ P.natDegree) (c : ℂ) :
    let d := P.natDegree
    let u := Complex.exp (Complex.ofReal ((Real.pi - Complex.arg P.leadingCoeff) / (d : ℝ)) *
      Complex.I)
    Tendsto (fun t : ℝ ↦ Complex.exp (P.eval ((t : ℂ) * u + c) + P.eval ((t : ℂ) * u)))
      atTop (𝓝 0) := by
  intro d u
  have hd_pos : 0 < d := hP
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP
  have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlead_ne
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    exact Complex.norm_exp_ofReal_mul_I _
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have hlead_u : P.leadingCoeff * u ^ d = -(‖P.leadingCoeff‖ : ℂ) := by
    have hud : u ^ d =
        Complex.exp ((Real.pi : ℂ) * Complex.I - (Complex.arg P.leadingCoeff : ℂ) * Complex.I) := by
      dsimp [u]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hd_ne]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I P.leadingCoeff, hud]
    rw [mul_assoc, ← Complex.exp_add, add_sub_cancel, Complex.exp_pi_mul_I]
    ring
  set γ : ℝ → ℂ := fun t ↦ (t : ℂ) * u
  have hγ_cob : Tendsto γ atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_abs_atTop_atTop.congr fun t ↦ ?_)
    simp [γ, hu_norm]
  have hγc_cob : Tendsto (fun t : ℝ ↦ γ t + c) atTop (cobounded ℂ) :=
    (tendsto_add_const_cobounded c).comp hγ_cob
  have hrem : (fun w : ℂ ↦ P.eval w - P.leadingCoeff * w ^ d) =o[cobounded ℂ] (· ^ d) :=
    P.isEquivalent_cobounded_leading_monomial.isLittleO.trans_isBigO
      (isBigO_const_mul_self P.leadingCoeff (· ^ d) (cobounded ℂ))
  have hrem_γ : (fun t : ℝ ↦ P.eval (γ t) - P.leadingCoeff * γ t ^ d) =o[atTop]
      fun t : ℝ ↦ (t : ℂ) ^ d := by
    refine (hrem.comp_tendsto hγ_cob).trans_isBigO ?_
    refine IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
    simp [γ, hu_norm]
  have hpow_diff : (fun t : ℝ ↦ (γ t + c) ^ d - γ t ^ d) =o[atTop]
      fun t : ℝ ↦ (t : ℂ) ^ d := by
    have hdiv0 : Tendsto (fun t : ℝ ↦ c / γ t) atTop (𝓝 0) := by
      have hinv : Tendsto (fun w : ℂ ↦ w⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
      simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul (hinv.comp hγ_cob))
    have h1_sub : Tendsto (fun t : ℝ ↦ (1 + c / γ t) ^ d - 1) atTop (𝓝 0) := by
      have hp : Tendsto (fun t : ℝ ↦ (1 + c / γ t) ^ d) atTop (𝓝 ((1 + 0 : ℂ) ^ d)) :=
        ((tendsto_const_nhds.add hdiv0).pow d)
      simpa using hp.sub_const (1 : ℂ)
    have hsub_o : (fun t : ℝ ↦ (1 + c / γ t) ^ d - 1) =o[atTop] (fun _ : ℝ ↦ (1 : ℂ)) := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp h1_sub).eventually (gt_mem_nhds hε)]
        with t ht
      simpa using ht.le
    have hγ_O : (fun t : ℝ ↦ γ t ^ d) =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ d :=
      IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by simp [γ, hu_norm])
    refine (hγ_O.mul_isLittleO hsub_o).congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hγt_ne : γ t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hu_ne
    have hbase : γ t * (1 + c / γ t) = γ t + c := by
      rw [mul_add, mul_one, mul_div_cancel₀ c hγt_ne]
    change γ t ^ d * ((1 + c / γ t) ^ d - 1) = (γ t + c) ^ d - γ t ^ d
    rw [mul_sub, mul_one, ← mul_pow, hbase]
  have hγc_O : (fun t : ℝ ↦ (γ t + c) ^ d) =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ d := by
    have hγ_O : (fun t : ℝ ↦ γ t ^ d) =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ d :=
      IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by simp [γ, hu_norm])
    exact (hpow_diff.isBigO.add hγ_O).congr_left fun t ↦ sub_add_cancel _ _
  have hrem_γc : (fun t : ℝ ↦ P.eval (γ t + c) - P.leadingCoeff * (γ t + c) ^ d) =o[atTop]
      fun t : ℝ ↦ (t : ℂ) ^ d :=
    (hrem.comp_tendsto hγc_cob).trans_isBigO hγc_O
  have hsum_o : (fun t : ℝ ↦ (P.eval (γ t + c) + P.eval (γ t)) -
      (-2 * (‖P.leadingCoeff‖ : ℂ) * (t : ℂ) ^ d)) =o[atTop] fun t : ℝ ↦ (t : ℂ) ^ d := by
    have hcomb := (hrem_γc.add (hpow_diff.const_mul_left P.leadingCoeff)).add hrem_γ
    refine hcomb.congr_left fun t ↦ ?_
    have hγpow : P.leadingCoeff * γ t ^ d = -(‖P.leadingCoeff‖ : ℂ) * (t : ℂ) ^ d := by
      dsimp [γ]
      rw [mul_pow, ← mul_assoc, mul_comm P.leadingCoeff, mul_assoc, hlead_u]
      ring
    rw [mul_sub, hγpow]
    ring
  have herr_le := hsum_o.def hlead_pos
  have hexp_decay : Tendsto (fun t : ℝ ↦ Real.exp (-‖P.leadingCoeff‖ * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlead_pos) tendsto_id
  refine squeeze_zero_norm' ?_ hexp_decay
  filter_upwards [eventually_ge_atTop (1 : ℝ), herr_le] with t ht1 hte
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hnorm_td : ‖(t : ℂ) ^ d‖ = t ^ d := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
  rw [hnorm_td] at hte
  set E_t : ℂ := (P.eval (γ t + c) + P.eval (γ t)) -
    (-2 * (‖P.leadingCoeff‖ : ℂ) * (t : ℂ) ^ d)
  have hre_E : E_t.re ≤ ‖P.leadingCoeff‖ * t ^ d :=
    (Complex.re_le_norm E_t).trans hte
  have hre_main : (-2 * (‖P.leadingCoeff‖ : ℂ) * (t : ℂ) ^ d).re =
      -2 * ‖P.leadingCoeff‖ * t ^ d := by
    rw [← Complex.ofReal_pow, show -2 * (‖P.leadingCoeff‖ : ℂ) * ((t ^ d : ℝ) : ℂ) =
      ((-2 * ‖P.leadingCoeff‖ * t ^ d : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hre_sum : (P.eval (γ t + c) + P.eval (γ t)).re ≤ -‖P.leadingCoeff‖ * t ^ d := by
    have heq : P.eval (γ t + c) + P.eval (γ t) =
        E_t + (-2 * (‖P.leadingCoeff‖ : ℂ) * (t : ℂ) ^ d) := by dsimp [E_t]; ring
    rw [heq, Complex.add_re, hre_main]
    linarith
  have hpow_ge_t : t ≤ t ^ d := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    rw [hm, pow_succ']
    exact le_mul_of_one_le_right ht0 (one_le_pow₀ ht1)
  have hre_le : (P.eval (γ t + c) + P.eval (γ t)).re ≤ -‖P.leadingCoeff‖ * t := by
    have := mul_le_mul_of_nonneg_left hpow_ge_t hlead_pos.le
    linarith
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr hre_le

/-- When `IsFiniteNevanlinnaOrder f`, the reciprocal product relation
`(L(z, f))^n · (f^{(k)})^n ≡ 1` is impossible whenever `(L(z, f))^n` and `(f^{(k)})^n` share `∞`
IM. -/
theorem not_linearDiffPoly_pow_mul_iteratedDeriv_pow_eventuallyEq_one {p k n : ℕ}
    {a_coeff c_shift : Fin (p + 1) → ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hord : IsFiniteNevanlinnaOrder f) (hn : 1 ≤ n)
    (hg₁ : IsNonConstantMeromorphic (linearDiffPoly a_coeff c_shift f))
    (hg₂ : IsNonConstantMeromorphic (iteratedDeriv k f))
    (htop : SharesIM ⊤ (fun z ↦ linearDiffPoly a_coeff c_shift f z ^ n)
      (fun z ↦ iteratedDeriv k f z ^ n)) :
    ¬ ((fun z ↦ linearDiffPoly a_coeff c_shift f z ^ n * iteratedDeriv k f z ^ n)
      =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ)) := by
  intro hmul
  have hord_z : ∀ z : ℂ, meromorphicOrderAt (iteratedDeriv k f) z = 0 :=
    fun z ↦ (meromorphicOrderAt_eq_zero_of_pow_mul_eventuallyEq_one hg₁ hg₂ hn htop hmul z).2
  obtain ⟨f₀, H, hf₀_diff, hH_diff, hf₀_cod, hfk₀_exp⟩ :=
    exists_entire_normalForm_exp_of_iteratedDeriv_ord_zero hf hord_z
  have hfk₀_diff : Differentiable ℂ (iteratedDeriv k f₀) :=
    differentiable_iteratedDeriv hf₀_diff k
  have hfk_ord : IsFiniteNevanlinnaOrder (iteratedDeriv k f) :=
    isFiniteNevanlinnaOrder_iteratedDeriv hf hord k
  have hfk₀_ord : IsFiniteNevanlinnaOrder (iteratedDeriv k f₀) := by
    obtain ⟨σ, hσ0, hσ⟩ := (isFiniteNevanlinnaOrder_def _).mp hfk_ord
    exact (isFiniteNevanlinnaOrder_def _).mpr
      ⟨σ, hσ0, hasOrderLE_congr_codiscrete (iteratedDeriv_congr_codiscrete hf₀_cod k) hσ⟩
  have htau_fin : TauCeti.IsFiniteOrder (fun z ↦ Complex.exp (H z)) := by
    have hfun : iteratedDeriv k f₀ = fun z ↦ Complex.exp (H z) := funext hfk₀_exp
    rw [← hfun]
    exact (isFiniteNevanlinnaOrder_iff_isFiniteOrder hfk₀_diff).mp hfk₀_ord
  obtain ⟨A, _, hA⟩ := htau_fin.exists_nonneg
  let d_bound : ℕ := ⌈A⌉₊ + 1
  have hA_lt : A < (d_bound : ℝ) :=
    (Nat.le_ceil A).trans_lt (by dsimp [d_bound]; push_cast; linarith)
  have hH_bigO_rpow : H =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ (d_bound : ℝ) :=
    hH_diff.isBigO_of_cexp_isBigO (Nat.cast_nonneg d_bound) (hA.isBigO hA_lt)
  have hH_bigO_pow : H =O[cobounded ℂ] (· ^ d_bound) := by
    refine (hH_bigO_rpow.congr' EventuallyEq.rfl ?_).of_norm_right
    exact Eventually.of_forall fun z ↦ by dsimp only; rw [Real.rpow_natCast, ← norm_pow]
  obtain ⟨P, _, hHP⟩ := hH_diff.exists_eq_polynomial_eval_of_isBigO_pow hH_bigO_pow
  have hfk₀_P : ∀ z : ℂ, iteratedDeriv k f₀ z = Complex.exp (P.eval z) := fun z ↦ by
    rw [hfk₀_exp z, congrFun hHP z]
  have hd_pos : 1 ≤ P.natDegree := by
    by_contra hlt
    have hP0 : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hev : ∀ z : ℂ, P.eval z = P.coeff 0 := fun z ↦ by
      conv_lhs => rw [hP0]
      exact Polynomial.eval_C
    apply hg₂.not_eventuallyEq_const
    refine ⟨Complex.exp (P.coeff 0), (iteratedDeriv_congr_codiscrete hf₀_cod k).trans ?_⟩
    exact Eventually.of_forall fun z ↦ by dsimp only; rw [hfk₀_P z, hev z]
  -- Pass the reciprocal relation to the entire normal forms `L₀` and `exp(P(z))`
  set L₀ := linearDiffPoly a_coeff c_shift f₀
  have hL₀_diff : Differentiable ℂ L₀ := Differentiable.linearDiffPoly a_coeff c_shift hf₀_diff
  have hL_cod : linearDiffPoly a_coeff c_shift f =ᶠ[codiscrete ℂ] L₀ := by
    have hall : ∀ᶠ z in codiscrete ℂ, ∀ j : Fin (p + 1), f (z + c_shift j) = f₀ (z + c_shift j) :=
      eventually_all.mpr fun j ↦ eventuallyEq_codiscrete_shift hf₀_cod (c_shift j)
    exact hall.mono fun z hz ↦ by
      simp only [L₀, linearDiffPoly_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hz j]
  set u_prod : ℂ → ℂ := fun z ↦ L₀ z * Complex.exp (P.eval z)
  have hu_diff : Differentiable ℂ u_prod :=
    hL₀_diff.mul (Complex.differentiable_exp.comp (fun z ↦ (P.hasDerivAt z).differentiableAt))
  have hu_pow_cod : (fun z ↦ u_prod z ^ n) =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hL_cod.symm, iteratedDeriv_congr_codiscrete hf₀_cod.symm k, hmul]
      with z hLz hfkz hmz
    dsimp [u_prod]
    rw [mul_pow, ← hfk₀_P z, hLz, hfkz]
    exact hmz
  have hu_pow_all : ∀ z : ℂ, u_prod z ^ n = 1 :=
    eq_of_continuous_of_eventuallyEq (hu_diff.continuous.pow n) continuous_const hu_pow_cod
  have hdu_zero : ∀ z : ℂ, deriv u_prod z = 0 := fun z ↦ by
    have hd1 : deriv (fun w ↦ u_prod w ^ n) z =
        (n : ℂ) * u_prod z ^ (n - 1) * deriv u_prod z :=
      deriv_fun_pow hu_diff.differentiableAt n
    have hd0 : deriv (fun w ↦ u_prod w ^ n) z = 0 := by
      rw [show (fun w ↦ u_prod w ^ n) = fun _ ↦ (1 : ℂ) from funext hu_pow_all, deriv_const]
    rw [hd0] at hd1
    have huz_nz : u_prod z ≠ 0 := fun h0 ↦
      zero_ne_one ((zero_pow (by omega : n ≠ 0)).symm.trans (h0 ▸ hu_pow_all z))
    have hcoef_nz : (n : ℂ) * u_prod z ^ (n - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ huz_nz)
    exact (mul_eq_zero.mp hd1.symm).resolve_left hcoef_nz
  have hu_const : ∀ z : ℂ, u_prod z = u_prod 0 := fun z ↦
    is_const_of_deriv_eq_zero hu_diff hdu_zero z 0
  set ω : ℂ := u_prod 0
  have hω_nz : ω ≠ 0 := fun h0 ↦ by
    have hp0 : ω ^ n = 1 := hu_pow_all 0
    rw [h0, zero_pow (by omega)] at hp0
    exact zero_ne_one hp0
  have hL₀_eq : L₀ = fun w ↦ ω * Complex.exp (-P.eval w) := by
    ext w
    have hw : L₀ w * Complex.exp (P.eval w) = ω := hu_const w
    calc L₀ w = (L₀ w * Complex.exp (P.eval w)) * Complex.exp (-P.eval w) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = ω * Complex.exp (-P.eval w) := by rw [hw]
  have hiter_const_mul : ∀ (m : ℕ) (h : ℂ → ℂ),
      iteratedDeriv m (fun w ↦ ω * h w) = fun w ↦ ω * iteratedDeriv m h w := by
    intro m h
    induction m generalizing h with
    | zero => rfl
    | succ m ih =>
      rw [iteratedDeriv_succ, ih h]
      ext z
      rw [iteratedDeriv_succ]
      simp
  have hrel_exp : ∀ z : ℂ,
      ∑ j : Fin (p + 1), a_coeff j * Complex.exp (P.eval (z + c_shift j) + P.eval z) =
        ω * (expNegPolyDeriv P k).eval z := fun z ↦ by
    have hlhs := congrFun (iteratedDeriv_linearDiffPoly_entire a_coeff c_shift hf₀_diff k) z
    change iteratedDeriv k L₀ z = _ at hlhs
    rw [hL₀_eq, hiter_const_mul k] at hlhs
    dsimp only at hlhs
    rw [iteratedDeriv_cexp_neg_eval P k z] at hlhs
    have hmul_exp := congrArg (· * Complex.exp (P.eval z)) hlhs.symm
    rw [Finset.sum_mul] at hmul_exp
    have hlhs' : (∑ j : Fin (p + 1),
        a_coeff j * iteratedDeriv k f₀ (z + c_shift j) * Complex.exp (P.eval z)) =
        ∑ j : Fin (p + 1), a_coeff j * Complex.exp (P.eval (z + c_shift j) + P.eval z) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hfk₀_P (z + c_shift j), mul_assoc, ← Complex.exp_add]
    have hrhs' : ω * ((expNegPolyDeriv P k).eval z * Complex.exp (-P.eval z)) *
        Complex.exp (P.eval z) = ω * (expNegPolyDeriv P k).eval z := by
      calc ω * ((expNegPolyDeriv P k).eval z * Complex.exp (-P.eval z)) * Complex.exp (P.eval z)
          = ω * (expNegPolyDeriv P k).eval z *
              (Complex.exp (-P.eval z) * Complex.exp (P.eval z)) := by ring
        _ = ω * (expNegPolyDeriv P k).eval z := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [hlhs', hrhs'] at hmul_exp
    exact hmul_exp
  -- Evaluate along the decay ray `γ t = (t : ℂ) * u`: LHS → 0 while RHS stays bounded away from 0
  set Q := expNegPolyDeriv P k
  obtain ⟨hQ0, _⟩ := expNegPolyDeriv_ne_zero_and_natDegree hd_pos k
  have hQlead_pos : 0 < ‖Q.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
  let d := P.natDegree
  let u := Complex.exp (Complex.ofReal ((Real.pi - Complex.arg P.leadingCoeff) / (d : ℝ)) *
    Complex.I)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; exact Complex.norm_exp_ofReal_mul_I _
  set γ : ℝ → ℂ := fun t ↦ (t : ℂ) * u
  have hLHS_tendsto : Tendsto (fun t : ℝ ↦
      ∑ j : Fin (p + 1), a_coeff j * Complex.exp (P.eval (γ t + c_shift j) + P.eval (γ t)))
      atTop (𝓝 0) := by
    have hsum : ∀ s : Finset (Fin (p + 1)), Tendsto (fun t : ℝ ↦
        ∑ j ∈ s, a_coeff j * Complex.exp (P.eval (γ t + c_shift j) + P.eval (γ t)))
        atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        have hj0 : Tendsto (fun t : ℝ ↦
            a_coeff j * Complex.exp (P.eval (γ t + c_shift j) + P.eval (γ t))) atTop (𝓝 0) := by
          rw [← mul_zero (a_coeff j)]
          exact (tendsto_const_nhds (x := a_coeff j)).mul
            (tendsto_cexp_eval_shift_add_eval_ray hd_pos (c_shift j))
        rw [← add_zero (0 : ℂ)]
        exact hj0.add ih
    exact hsum Finset.univ
  have hRHS_tendsto : Tendsto (fun t : ℝ ↦ ω * Q.eval (γ t)) atTop (𝓝 0) :=
    hLHS_tendsto.congr fun t ↦ hrel_exp (γ t)
  have hQ_tendsto : Tendsto (fun t : ℝ ↦ Q.eval (γ t)) atTop (𝓝 0) := by
    simpa [inv_mul_cancel_left₀ hω_nz] using (tendsto_const_nhds (x := ω⁻¹)).mul hRHS_tendsto
  have hγ_cob : Tendsto γ atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_abs_atTop_atTop.congr fun t ↦ by simp [γ, hu_norm]
  have hQ_equiv := (Q.isEquivalent_cobounded_leading_monomial.isLittleO.comp_tendsto hγ_cob).def
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hQ_norm0 := (tendsto_zero_iff_norm_tendsto_zero.mp hQ_tendsto).eventually
    (gt_mem_nhds (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hQlead_pos))
  obtain ⟨t, ht1, hteq, htnorm⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hQ_equiv.and hQ_norm0)).exists
  change ‖Q.eval (γ t) - Q.leadingCoeff * γ t ^ Q.natDegree‖ ≤
    1 / 2 * ‖Q.leadingCoeff * γ t ^ Q.natDegree‖ at hteq
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hγt_norm : ‖γ t‖ = t := by
    simp [γ, hu_norm, Real.norm_of_nonneg ht0]
  have hlead_ge : ‖Q.leadingCoeff‖ ≤ ‖Q.leadingCoeff * γ t ^ Q.natDegree‖ := by
    rw [norm_mul, norm_pow, hγt_norm]
    exact le_mul_of_one_le_right hQlead_pos.le (one_le_pow₀ ht1)
  have htri : ‖Q.leadingCoeff * γ t ^ Q.natDegree‖ ≤
      ‖Q.eval (γ t) - Q.leadingCoeff * γ t ^ Q.natDegree‖ + ‖Q.eval (γ t)‖ := by
    calc ‖Q.leadingCoeff * γ t ^ Q.natDegree‖
        = ‖-(Q.eval (γ t) - Q.leadingCoeff * γ t ^ Q.natDegree) + Q.eval (γ t)‖ := by ring_nf
      _ ≤ ‖-(Q.eval (γ t) - Q.leadingCoeff * γ t ^ Q.natDegree)‖ + ‖Q.eval (γ t)‖ := norm_add_le _ _
      _ = ‖Q.eval (γ t) - Q.leadingCoeff * γ t ^ Q.natDegree‖ + ‖Q.eval (γ t)‖ := by rw [norm_neg]
  linarith

/-! ### Section 3: Meromorphic Difference Uniqueness (`\label{t1}`, `\label{t1.6}`–`\label{c1}`) -/

/-- **Uniqueness of $k$-th derivatives and linear difference polynomials under weighted power
sharing (`\label{t1}`)**: let `f` be a non-constant meromorphic function of finite Nevanlinna order,
`1 ≤ k`, `1 ≤ n`, and suppose `(f^{(k)})^n` and `(L(z, f))^n` share `(1, l)` and `(∞, m)` under one
of the four parameter branches of `PowerSharingBranch l m n`:
- (i) `2 ≤ l`, `m = 0`, `8 ≤ n`;
- (ii) `2 ≤ l`, `m = ⊤`, `7 ≤ n`;
- (iii) `l = 1`, `m = 0`, `9 ≤ n`;
- (iv) `l = 0`, `m = 0`, `12 ≤ n`.

Then `iteratedDeriv k f =ᶠ[codiscrete ℂ] fun z ↦ t * linearDiffPoly a_coeff c_shift f z` for a
non-zero constant `t` satisfying `t ^ n = 1`. -/
theorem iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly {p k l n : ℕ} {m : WithTop ℕ}
    {a_coeff c_shift : Fin (p + 1) → ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord : IsFiniteNevanlinnaOrder f)
    (hk : 1 ≤ k) (hbranch : PowerSharingBranch l m n)
    (h1 : SharesWithWeight 1 l (fun z ↦ iteratedDeriv k f z ^ n)
      (fun z ↦ linearDiffPoly a_coeff c_shift f z ^ n))
    (htop : SharesWithWeight ⊤ m (fun z ↦ iteratedDeriv k f z ^ n)
      (fun z ↦ linearDiffPoly a_coeff c_shift f z ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧
      iteratedDeriv k f =ᶠ[codiscrete ℂ] fun z ↦ t * linearDiffPoly a_coeff c_shift f z := by
  have hn1 : 1 ≤ n := by
    rcases (powerSharingBranch_iff l m n).mp hbranch with
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  have hg₂ : IsNonConstantMeromorphic (iteratedDeriv k f) :=
    isNonConstantMeromorphic_of_pow (meromorphic_iteratedDeriv hf.meromorphic k)
      (sharesIM_iff.mp h1.sharesIM).1
  have hg₁ : IsNonConstantMeromorphic (linearDiffPoly a_coeff c_shift f) :=
    isNonConstantMeromorphic_of_pow (Meromorphic.linearDiffPoly a_coeff c_shift hf.meromorphic)
      (sharesIM_iff.mp h1.sharesIM).2.1
  rcases pow_eventuallyEq_or_mul_eventuallyEq_one hg₁ hg₂ hbranch h1.symm htop.symm
      (fun _ _ _ hr1 ↦ two_mul_truncatedLogCounting_iteratedDeriv_top_le hf.meromorphic hk hr1) with
    hpow | hmul
  · exact exists_root_of_unity_of_pow_eventuallyEq hg₁ hg₂ hn1 hpow
  · exact False.elim
      (not_linearDiffPoly_pow_mul_iteratedDeriv_pow_eventuallyEq_one hf.meromorphic hord hn1
        hg₁ hg₂ htop.symm.sharesIM hmul)

/-- **Meng–Liu shift-derivative uniqueness for `(1, 2)` and `(∞, 0)` (`\label{t1.7}`,
Meng–Liu 2019)**: if `f` is a non-constant meromorphic function of finite order, `10 ≤ n`, and
`(f')^n` and `f(· + c)^n` share `(1, 2)` and `(∞, 0)`, then
`deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * f (z + c)` with `t ≠ 0` and `t ^ n = 1`. -/
theorem deriv_eventuallyEq_const_mul_shift_of_weight_two_zero {n : ℕ} {c : ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord : IsFiniteNevanlinnaOrder f) (hn : 10 ≤ n)
    (h1 : SharesWithWeight 1 2 (fun z ↦ deriv f z ^ n) (fun z ↦ f (z + c) ^ n))
    (htop : SharesWithWeight ⊤ 0 (fun z ↦ deriv f z ^ n) (fun z ↦ f (z + c) ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧ deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * f (z + c) := by
  have hlin : linearDiffPoly ![1] ![c] f = fun z ↦ f (z + c) := by
    ext z; simp [linearDiffPoly_apply]
  have hb : PowerSharingBranch 2 0 n :=
    (powerSharingBranch_iff 2 0 n).mpr (Or.inl ⟨le_rfl, rfl, by omega⟩)
  have h1' : SharesWithWeight 1 (2 : ℕ) (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearDiffPoly ![1] ![c] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using h1
  have htop' : SharesWithWeight ⊤ 0 (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearDiffPoly ![1] ![c] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using htop
  simpa [iteratedDeriv_one, hlin] using
    iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly hf hord le_rfl hb h1' htop'

/-- **Meng–Liu shift-derivative uniqueness for `(1, 2)` and `(∞, ∞)` (`\label{t1.8}`,
Meng–Liu 2019)**: if `f` is a non-constant meromorphic function of finite order, `9 ≤ n`, and
`(f')^n` and `f(· + c)^n` share `(1, 2)` and `(∞, ⊤)`, then
`deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * f (z + c)` with `t ≠ 0` and `t ^ n = 1`. -/
theorem deriv_eventuallyEq_const_mul_shift_of_weight_two_top {n : ℕ} {c : ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord : IsFiniteNevanlinnaOrder f) (hn : 9 ≤ n)
    (h1 : SharesWithWeight 1 2 (fun z ↦ deriv f z ^ n) (fun z ↦ f (z + c) ^ n))
    (htop : SharesWithWeight ⊤ ⊤ (fun z ↦ deriv f z ^ n) (fun z ↦ f (z + c) ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧ deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * f (z + c) := by
  have hlin : linearDiffPoly ![1] ![c] f = fun z ↦ f (z + c) := by
    ext z; simp [linearDiffPoly_apply]
  have hb : PowerSharingBranch 2 ⊤ n :=
    (powerSharingBranch_iff 2 ⊤ n).mpr (Or.inr (Or.inl ⟨le_rfl, rfl, by omega⟩))
  have h1' : SharesWithWeight 1 (2 : ℕ) (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearDiffPoly ![1] ![c] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using h1
  have htop' : SharesWithWeight ⊤ ⊤ (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearDiffPoly ![1] ![c] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using htop
  simpa [iteratedDeriv_one, hlin] using
    iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly hf hord le_rfl hb h1' htop'

/-- **Meng–Liu shift-derivative uniqueness for `(1, 0)` and `(∞, 0)` (`\label{t1.9}`,
Meng–Liu 2019)**: if `f` is a non-constant meromorphic function of finite order, `17 ≤ n`, and
`(f')^n` and `f(· + c)^n` share `(1, 0)` and `(∞, 0)`, then
`deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * f (z + c)` with `t ≠ 0` and `t ^ n = 1`. -/
theorem deriv_eventuallyEq_const_mul_shift_of_weight_zero_zero {n : ℕ} {c : ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord : IsFiniteNevanlinnaOrder f) (hn : 17 ≤ n)
    (h1 : SharesWithWeight 1 0 (fun z ↦ deriv f z ^ n) (fun z ↦ f (z + c) ^ n))
    (htop : SharesWithWeight ⊤ 0 (fun z ↦ deriv f z ^ n) (fun z ↦ f (z + c) ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧ deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * f (z + c) := by
  have hlin : linearDiffPoly ![1] ![c] f = fun z ↦ f (z + c) := by
    ext z; simp [linearDiffPoly_apply]
  have hb : PowerSharingBranch 0 0 n :=
    (powerSharingBranch_iff 0 0 n).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)))
  have h1' : SharesWithWeight 1 (0 : ℕ) (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearDiffPoly ![1] ![c] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using h1
  have htop' : SharesWithWeight ⊤ 0 (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearDiffPoly ![1] ![c] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using htop
  simpa [iteratedDeriv_one, hlin] using
    iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly hf hord le_rfl hb h1' htop'

private lemma valueMultiplicity_inv_mul_one {F : ℂ → ℂ} (hF : Meromorphic F) {a : ℂ} (ha : a ≠ 0)
    (z : ℂ) :
    valueMultiplicity (fun w ↦ a⁻¹ * F w) 1 z = valueMultiplicity F (a : WithTop ℂ) z := by
  have h1c : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
  have hc1 := natCast_valueMultiplicity (fun w ↦ a⁻¹ * F w) 1 z
  have hc2 := natCast_valueMultiplicity F (a : WithTop ℂ) z
  rw [h1c, valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def] at hc1
  rw [valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def] at hc2
  have hsub_eq : (fun w ↦ a⁻¹ * F w - 1) = (fun _ ↦ a⁻¹) * (fun w ↦ F w - a) := by
    ext w
    dsimp only [Pi.mul_apply]
    calc a⁻¹ * F w - 1 = a⁻¹ * F w - a⁻¹ * a := by rw [inv_mul_cancel₀ ha]
      _ = a⁻¹ * (F w - a) := by ring
  have hm1 : Meromorphic (fun w ↦ a⁻¹ * F w - 1) :=
    ((Meromorphic.const a⁻¹).fun_mul hF).fun_sub (Meromorphic.const 1)
  have hm2 : Meromorphic (fun w ↦ F w - a) := hF.fun_sub (Meromorphic.const a)
  rw [divisor_apply hm1.meromorphicOn (mem_univ z)] at hc1
  rw [divisor_apply hm2.meromorphicOn (mem_univ z)] at hc2
  have hord_c : meromorphicOrderAt (fun _ : ℂ ↦ a⁻¹) z = (0 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff analyticAt_const.meromorphicAt]
    exact ⟨fun _ ↦ a⁻¹, analyticAt_const, inv_ne_zero ha, Eventually.of_forall fun _ ↦ by simp⟩
  have hord_eq : meromorphicOrderAt (fun w ↦ a⁻¹ * F w - 1) z =
      meromorphicOrderAt (fun w ↦ F w - a) z := by
    rw [hsub_eq, meromorphicOrderAt_mul (Meromorphic.const a⁻¹ z) (hm2 z), hord_c,
      WithTop.coe_zero, zero_add]
  rw [hord_eq] at hc1
  exact Int.ofNat_inj.mp (hc1.trans hc2.symm)

private lemma valueMultiplicity_inv_mul_top {F : ℂ → ℂ} (hF : Meromorphic F) {a : ℂ} (ha : a ≠ 0)
    (z : ℂ) :
    valueMultiplicity (fun w ↦ a⁻¹ * F w) ⊤ z = valueMultiplicity F ⊤ z := by
  have hc1 := natCast_valueMultiplicity (fun w ↦ a⁻¹ * F w) ⊤ z
  have hc2 := natCast_valueMultiplicity F ⊤ z
  rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
    divisor_apply ((Meromorphic.const a⁻¹).fun_mul hF).meromorphicOn (mem_univ z)] at hc1
  rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
    divisor_apply hF.meromorphicOn (mem_univ z)] at hc2
  have hord_c : meromorphicOrderAt (fun _ : ℂ ↦ a⁻¹) z = (0 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff analyticAt_const.meromorphicAt]
    exact ⟨fun _ ↦ a⁻¹, analyticAt_const, inv_ne_zero ha, Eventually.of_forall fun _ ↦ by simp⟩
  have hord_eq : meromorphicOrderAt (fun w ↦ a⁻¹ * F w) z = meromorphicOrderAt F z := by
    change meromorphicOrderAt ((fun _ ↦ a⁻¹) * F) z = _
    rw [meromorphicOrderAt_mul (Meromorphic.const a⁻¹ z) (hF z), hord_c,
      WithTop.coe_zero, zero_add]
  rw [hord_eq] at hc1
  exact Int.ofNat_inj.mp (hc1.trans hc2.symm)

/-- **Qi–Li–Yang shift-derivative uniqueness for sharing `a ≠ 0` and `∞` CM (`\label{t1.6}`,
Qi–Li–Yang 2018)**: if `f` is a non-constant meromorphic function of finite order, `9 ≤ n`,
`a ≠ 0`, and `(f')^n` and `f(· + c)^n` share `a` and `∞` CM, then
`deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * f (z + c)` with `t ≠ 0` and `t ^ n = 1`. -/
theorem deriv_eventuallyEq_const_mul_shift_of_sharesCM_nonzero {n : ℕ} {a c : ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord : IsFiniteNevanlinnaOrder f)
    (hn : 9 ≤ n) (ha : a ≠ 0)
    (ha_CM : SharesCM (a : WithTop ℂ) (fun z ↦ deriv f z ^ n) (fun z ↦ f (z + c) ^ n))
    (htop_CM : SharesCM ⊤ (fun z ↦ deriv f z ^ n) (fun z ↦ f (z + c) ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧ deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * f (z + c) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set w : ℂ := Complex.exp (Complex.log a / (n : ℂ))
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hwn : w ^ n = a := by
    dsimp [w]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn0, Complex.exp_log ha]
  set f₁ : ℂ → ℂ := fun z ↦ w⁻¹ * f z
  have hf₁ : IsNonConstantMeromorphic f₁ :=
    isNonConstantMeromorphic_iff.mpr ⟨(Meromorphic.const w⁻¹).fun_mul hf.meromorphic,
      fun ⟨c₀, hc₀⟩ ↦ hf.not_eventuallyEq_const ⟨w * c₀, hc₀.mono fun z hz ↦ by
        dsimp [f₁] at hz
        calc f z = w * (w⁻¹ * f z) := by rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
          _ = w * c₀ := by rw [hz]⟩⟩
  have hord₁ : IsFiniteNevanlinnaOrder f₁ := by
    obtain ⟨σ, hσ0, hσ⟩ := (isFiniteNevanlinnaOrder_def f).mp hord
    refine (isFiniteNevanlinnaOrder_def f₁).mpr ⟨σ, hσ0, ?_⟩
    rw [hasOrderLE_iff] at hσ ⊢
    intro σ' hσ'
    have hdiff_O := isBigO_characteristic_sub_characteristic_const_mul
      hf.meromorphic (inv_ne_zero hw0)
    have hsmul_eq : (w⁻¹ • f) = f₁ := rfl
    rw [hsmul_eq] at hdiff_O
    have hconst_rpow : (1 : ℝ → ℝ) =O[atTop] fun r : ℝ ↦ r ^ σ' :=
      (isLittleO_const_left.mpr <| .inr <|
        tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (hσ0.trans_lt hσ'))).isBigO
    exact ((hσ σ' hσ').sub (hdiff_O.trans hconst_rpow)).congr_left fun r ↦ by
      dsimp only [Pi.sub_apply]
      ring
  have hdf₁_pow : (fun z ↦ deriv f₁ z ^ n) = fun z ↦ a⁻¹ * deriv f z ^ n := by
    ext z
    have hd : deriv f₁ z = w⁻¹ * deriv f z :=
      deriv_fun_const_smul_field (x := z) w⁻¹ f
    rw [hd, mul_pow, inv_pow, hwn]
  have hsf₁_pow : (fun z ↦ f₁ (z + c) ^ n) = fun z ↦ a⁻¹ * f (z + c) ^ n := by
    ext z; dsimp [f₁]; rw [mul_pow, inv_pow, hwn]
  obtain ⟨hF_nc, hG_nc, ha_mult⟩ := sharesCM_iff.mp ha_CM
  have hF₁_nc : IsNonConstantMeromorphic (fun z ↦ deriv f₁ z ^ n) := by
    rw [hdf₁_pow]
    exact isNonConstantMeromorphic_iff.mpr ⟨(Meromorphic.const a⁻¹).fun_mul hF_nc.meromorphic,
      fun ⟨c₀, hc₀⟩ ↦ hF_nc.not_eventuallyEq_const ⟨a * c₀, hc₀.mono fun z hz ↦ by
        dsimp at hz
        calc deriv f z ^ n = a * (a⁻¹ * deriv f z ^ n) := by
              rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
          _ = a * c₀ := by rw [hz]⟩⟩
  have hG₁_nc : IsNonConstantMeromorphic (fun z ↦ f₁ (z + c) ^ n) := by
    rw [hsf₁_pow]
    exact isNonConstantMeromorphic_iff.mpr ⟨(Meromorphic.const a⁻¹).fun_mul hG_nc.meromorphic,
      fun ⟨c₀, hc₀⟩ ↦ hG_nc.not_eventuallyEq_const ⟨a * c₀, hc₀.mono fun z hz ↦ by
        dsimp at hz
        calc f (z + c) ^ n = a * (a⁻¹ * f (z + c) ^ n) := by
              rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
          _ = a * c₀ := by rw [hz]⟩⟩
  have h1_CM : SharesCM 1 (fun z ↦ deriv f₁ z ^ n) (fun z ↦ f₁ (z + c) ^ n) := by
    refine sharesCM_iff.mpr ⟨hF₁_nc, hG₁_nc, fun z ↦ ?_⟩
    rw [hdf₁_pow, hsf₁_pow, valueMultiplicity_inv_mul_one hF_nc.meromorphic ha z,
      valueMultiplicity_inv_mul_one hG_nc.meromorphic ha z, ha_mult z]
  have htop₁_CM : SharesCM ⊤ (fun z ↦ deriv f₁ z ^ n) (fun z ↦ f₁ (z + c) ^ n) := by
    refine sharesCM_iff.mpr ⟨hF₁_nc, hG₁_nc, fun z ↦ ?_⟩
    rw [hdf₁_pow, hsf₁_pow, valueMultiplicity_inv_mul_top hF_nc.meromorphic ha z,
      valueMultiplicity_inv_mul_top hG_nc.meromorphic ha z, (sharesCM_iff.mp htop_CM).2.2 z]
  obtain ⟨t, ht0, htn, hrel₁⟩ := deriv_eventuallyEq_const_mul_shift_of_weight_two_top hf₁ hord₁ hn
    (h1_CM.sharesWithWeight 2) (sharesCM_iff_sharesWithWeight_top.mp htop₁_CM)
  refine ⟨t, ht0, htn, hrel₁.mono fun z hz ↦ ?_⟩
  have hd : deriv f₁ z = w⁻¹ * deriv f z := deriv_fun_const_smul_field (x := z) w⁻¹ f
  rw [hd] at hz
  dsimp [f₁] at hz
  calc deriv f z = w * (w⁻¹ * deriv f z) := by rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
    _ = w * (t * (w⁻¹ * f (z + c))) := by rw [hz]
    _ = t * ((w * w⁻¹) * f (z + c)) := by ring
    _ = t * f (z + c) := by rw [mul_inv_cancel₀ hw0, one_mul]

/-- The exponential test function $f(z) = e^{z / n}$ (`\label{1.1}`). -/
noncomputable def exampleExpFunc (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z / (n : ℂ))

/-- Definitional unfolding of `exampleExpFunc`. -/
theorem exampleExpFunc_def (n : ℕ) : exampleExpFunc n = fun z ↦ Complex.exp (z / (n : ℂ)) := by
  rfl

/-- Pointwise evaluation of `exampleExpFunc`. -/
@[simp]
theorem exampleExpFunc_apply (n : ℕ) (z : ℂ) : exampleExpFunc n z = Complex.exp (z / (n : ℂ)) := by
  rfl

/-- The shift constant $c = n \log((1 - c_0 n) / n)$ (`\label{1.1}`). -/
noncomputable def exampleShiftConst (n : ℕ) (c₀ : ℂ) : ℂ :=
  (n : ℂ) * Complex.log ((1 - c₀ * (n : ℂ)) / (n : ℂ))

/-- Definitional unfolding of `exampleShiftConst`. -/
theorem exampleShiftConst_def (n : ℕ) (c₀ : ℂ) :
    exampleShiftConst n c₀ = (n : ℂ) * Complex.log ((1 - c₀ * (n : ℂ)) / (n : ℂ)) := by
  rfl

/-- For `1 ≤ n`, `exampleExpFunc n` (`z ↦ e^{z / n}`) is a non-constant entire function
(`\label{1.1}`). -/
theorem isNonConstantEntire_exampleExpFunc {n : ℕ} (hn : 1 ≤ n) :
    IsNonConstantEntire (exampleExpFunc n) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine isNonConstantEntire_iff.mpr ⟨by rw [exampleExpFunc_def]; fun_prop, ?_⟩
  rintro ⟨w, hw⟩
  have h0 := hw 0
  have h1 := hw ((n : ℂ) * ((Real.pi : ℂ) * Complex.I))
  simp only [exampleExpFunc_apply, zero_div, Complex.exp_zero, mul_div_cancel_left₀ _ hn0,
    Complex.exp_pi_mul_I] at h0 h1
  rw [← h0] at h1
  norm_num at h1

/-- `exampleExpFunc n` has finite Nevanlinna order for every `n : ℕ` (`\label{1.1}`). -/
theorem isFiniteNevanlinnaOrder_exampleExpFunc (n : ℕ) :
    IsFiniteNevanlinnaOrder (exampleExpFunc n) := by
  rw [isFiniteNevanlinnaOrder_iff_isFiniteOrder (by rw [exampleExpFunc_def]; fun_prop)]
  simpa [exampleExpFunc_def, div_eq_inv_mul] using
    TauCeti.isFiniteOrder_cexp.comp_mul_add (n : ℂ)⁻¹ 0

/-- **Exponential differential-difference identity (`\label{1.1}`)**: for `1 ≤ n` and
`c₀ ≠ 1 / n`, `f(z) = e^{z / n}` and `L(z, f) = f(z + c) + c₀ f(z)` (`c = exampleShiftConst n c₀`)
satisfy `f'(z) = L(z, f)` (`t = 1`, `1 ^ n = 1`) at every `z : ℂ`. -/
theorem deriv_exampleExpFunc_eq_linearDiffPoly {n : ℕ} (hn : 1 ≤ n) {c₀ : ℂ}
    (hc₀ : c₀ ≠ 1 / (n : ℂ)) (z : ℂ) :
    deriv (exampleExpFunc n) z =
      linearDiffPoly ![1, c₀] ![exampleShiftConst n c₀, 0] (exampleExpFunc n) z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg_ne : (1 - c₀ * (n : ℂ)) / (n : ℂ) ≠ 0 := by
    refine div_ne_zero (fun h0 ↦ hc₀ ?_) hn0
    rw [eq_div_iff hn0]
    linear_combination -h0
  have hd : HasDerivAt (exampleExpFunc n) (Complex.exp (z / (n : ℂ)) * (1 / (n : ℂ))) z := by
    rw [exampleExpFunc_def]
    simpa [div_eq_mul_inv] using ((hasDerivAt_id z).div_const (n : ℂ)).cexp
  have hlin_eval :
      linearDiffPoly ![1, c₀] ![exampleShiftConst n c₀, 0] (exampleExpFunc n) z =
        Complex.exp ((z + (n : ℂ) * Complex.log ((1 - c₀ * (n : ℂ)) / (n : ℂ))) / (n : ℂ)) +
          c₀ * Complex.exp (z / (n : ℂ)) := by
    simp [linearDiffPoly_apply, Fin.sum_univ_two, exampleShiftConst_def]
  have hdiv_add : (z + (n : ℂ) * Complex.log ((1 - c₀ * (n : ℂ)) / (n : ℂ))) / (n : ℂ) =
      z / (n : ℂ) + Complex.log ((1 - c₀ * (n : ℂ)) / (n : ℂ)) := by
    field_simp [hn0]
  rw [hd.deriv, hlin_eval, hdiv_add, Complex.exp_add, Complex.exp_log harg_ne]
  field_simp [hn0]
  ring

/-- **Exponential weighted-sharing verification (`\label{1.1}`)**: for `1 ≤ n`
and `c₀ ≠ 1 / n`, `(f')^n` and `(L(z, f))^n` for `f = exampleExpFunc n` are non-constant
meromorphic functions sharing `(1, l)` and `(∞, m)` for all weights `l, m : WithTop ℕ`. -/
theorem exampleExpFunc_sharesWithWeight {n : ℕ} (hn : 1 ≤ n) {c₀ : ℂ}
    (hc₀ : c₀ ≠ 1 / (n : ℂ)) (l m : WithTop ℕ) :
    SharesWithWeight 1 l (fun z ↦ deriv (exampleExpFunc n) z ^ n)
        (fun z ↦ linearDiffPoly ![1, c₀] ![exampleShiftConst n c₀, 0]
          (exampleExpFunc n) z ^ n) ∧
      SharesWithWeight ⊤ m (fun z ↦ deriv (exampleExpFunc n) z ^ n)
        (fun z ↦ linearDiffPoly ![1, c₀] ![exampleShiftConst n c₀, 0]
          (exampleExpFunc n) z ^ n) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (fun z ↦ linearDiffPoly ![1, c₀] ![exampleShiftConst n c₀, 0] (exampleExpFunc n) z ^ n)
      = (fun z ↦ deriv (exampleExpFunc n) z ^ n) := by
    ext z; rw [deriv_exampleExpFunc_eq_linearDiffPoly hn hc₀ z]
  have hdf_pow_eq : (fun z ↦ deriv (exampleExpFunc n) z ^ n) =
      fun z ↦ (1 / (n : ℂ)) ^ n * Complex.exp z := by
    ext z
    have hd : HasDerivAt (exampleExpFunc n) (Complex.exp (z / (n : ℂ)) * (1 / (n : ℂ))) z := by
      rw [exampleExpFunc_def]
      simpa [div_eq_mul_inv] using ((hasDerivAt_id z).div_const (n : ℂ)).cexp
    rw [hd.deriv, mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn0, mul_comm]
  have hnc : IsNonConstantMeromorphic (fun z ↦ deriv (exampleExpFunc n) z ^ n) := by
    refine (IsNonConstantEntire.isNonConstantMeromorphic ?_)
    rw [hdf_pow_eq]
    refine isNonConstantEntire_iff.mpr ⟨by fun_prop, ?_⟩
    rintro ⟨w, hw⟩
    have h0 := hw 0
    have h1 := hw ((Real.pi : ℂ) * Complex.I)
    simp only [Complex.exp_zero, Complex.exp_pi_mul_I, mul_one, mul_neg] at h0 h1
    have h2 : (2 : ℂ) * (1 / (n : ℂ)) ^ n = 0 := by linear_combination h0 - h1
    exact (mul_ne_zero two_ne_zero (pow_ne_zero n (one_div_ne_zero hn0))) h2
  rw [heq]
  exact ⟨(sharesCM_iff.mpr ⟨hnc, hnc, fun _ ↦ rfl⟩).sharesWithWeight l,
    (sharesCM_iff.mpr ⟨hnc, hnc, fun _ ↦ rfl⟩).sharesWithWeight m⟩

/-- Binomial coefficients $a_j = (-1)^{p - j} \binom{p}{j}$ representing $\Delta_c^p f$ as a
`linearDiffPoly` (`\label{r1}`). -/
def fwdDiffIterCoeff (p : ℕ) (j : Fin (p + 1)) : ℂ :=
  (-1 : ℂ) ^ (p - (j : ℕ)) * (p.choose (j : ℕ) : ℂ)

/-- Shift multiples $c_j = j c$ representing $\Delta_c^p f$ as a `linearDiffPoly`
(`\label{r1}`). -/
def fwdDiffIterShift (p : ℕ) (c : ℂ) (j : Fin (p + 1)) : ℂ :=
  ((j : ℕ) : ℂ) * c

/-- **Iterated forward difference as a linear difference polynomial (`\label{r1}`)**: choosing
`a_j = (-1)^{p - j} p.choose j` and `c_j = j * c` in `linearDiffPoly` (`\label{e1.1}`) recovers the
iterated forward difference `(Δ_[c])^[p] f`. -/
theorem linearDiffPoly_eq_iter_fwdDiff (p : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    linearDiffPoly (fwdDiffIterCoeff p) (fwdDiffIterShift p c) f = (Δ_[c])^[p] f := by
  ext z
  rw [linearDiffPoly_apply, fwdDiff_iter_eq_sum_shift, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [fwdDiffIterCoeff, fwdDiffIterShift, zsmul_eq_mul, nsmul_eq_mul]

/-- **Uniqueness of $k$-th derivatives and iterated forward differences under weighted power
sharing (`\label{c1}`)**: let `f` be a non-constant meromorphic function of finite order, `1 ≤ k`,
`1 ≤ n`, and suppose `(f^{(k)})^n` and `((Δ_[c])^[p] f)^n` share `(1, l)` and `(∞, m)` under
`PowerSharingBranch l m n`. Then `iteratedDeriv k f =ᶠ[codiscrete ℂ] fun z ↦ t * ((Δ_[c])^[p] f) z`
for a non-zero constant `t` with `t ^ n = 1`. -/
theorem iteratedDeriv_eventuallyEq_const_mul_iter_fwdDiff {p k l n : ℕ} {m : WithTop ℕ}
    {c : ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord : IsFiniteNevanlinnaOrder f)
    (hk : 1 ≤ k) (hbranch : PowerSharingBranch l m n)
    (h1 : SharesWithWeight 1 l (fun z ↦ iteratedDeriv k f z ^ n)
      (fun z ↦ ((Δ_[c])^[p] f z) ^ n))
    (htop : SharesWithWeight ⊤ m (fun z ↦ iteratedDeriv k f z ^ n)
      (fun z ↦ ((Δ_[c])^[p] f z) ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧
      iteratedDeriv k f =ᶠ[codiscrete ℂ] fun z ↦ t * ((Δ_[c])^[p] f) z := by
  rw [← linearDiffPoly_eq_iter_fwdDiff p c f] at h1 htop ⊢
  exact iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly hf hord hk hbranch h1 htop

/-! ### Section 4: Entire Linear Difference Uniqueness (`\label{t3}`) -/

/-- **Entire uniqueness of $k$-th derivatives and linear difference polynomials (`\label{t3}`,
codiscrete form)**: let `f` be a non-constant entire function of finite order, `k : ℕ`, and suppose
`(f^{(k)})^n` and `(L(z, f))^n` share `(1, l)` under `(1 ≤ l ∧ 5 ≤ n) ∨ (l = 0 ∧ 8 ≤ n)`. Then
`iteratedDeriv k f =ᶠ[codiscrete ℂ] fun z ↦ t * linearDiffPoly a_coeff c_shift f z` for a non-zero
constant `t` satisfying `t ^ n = 1`. -/
theorem iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly_of_entire {p k l n : ℕ}
    {a_coeff c_shift : Fin (p + 1) → ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantEntire f) (hord : IsFiniteNevanlinnaOrder f)
    (hbranch : (1 ≤ l ∧ 5 ≤ n) ∨ (l = 0 ∧ 8 ≤ n))
    (h1 : SharesWithWeight 1 l (fun z ↦ iteratedDeriv k f z ^ n)
      (fun z ↦ linearDiffPoly a_coeff c_shift f z ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧
      iteratedDeriv k f =ᶠ[codiscrete ℂ] fun z ↦ t * linearDiffPoly a_coeff c_shift f z := by
  have hn1 : 1 ≤ n := by rcases hbranch with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hf_diff : Differentiable ℂ f := (isNonConstantEntire_iff.mp hf).1
  have hg₂_diff : Differentiable ℂ (iteratedDeriv k f) := differentiable_iteratedDeriv hf_diff k
  have hg₁_diff : Differentiable ℂ (linearDiffPoly a_coeff c_shift f) :=
    Differentiable.linearDiffPoly a_coeff c_shift hf_diff
  have hF_nc : IsNonConstantMeromorphic (fun z ↦ linearDiffPoly a_coeff c_shift f z ^ n) :=
    (sharesIM_iff.mp h1.sharesIM).2.1
  have hG_nc : IsNonConstantMeromorphic (fun z ↦ iteratedDeriv k f z ^ n) :=
    (sharesIM_iff.mp h1.sharesIM).1
  have hg₁ : IsNonConstantMeromorphic (linearDiffPoly a_coeff c_shift f) :=
    isNonConstantMeromorphic_of_pow (Meromorphic.linearDiffPoly a_coeff c_shift
      hf.isNonConstantMeromorphic.meromorphic) hF_nc
  have hg₂ : IsNonConstantMeromorphic (iteratedDeriv k f) :=
    isNonConstantMeromorphic_of_pow (meromorphic_iteratedDeriv
      hf.isNonConstantMeromorphic.meromorphic k) hG_nc
  rcases pow_eventuallyEq_or_mul_eventuallyEq_one_entire hg₁_diff hg₂_diff hg₁ hg₂
      hbranch h1.symm with hpow | hmul
  · exact exists_root_of_unity_of_pow_eventuallyEq hg₁ hg₂ hn1 hpow
  · exfalso
    have htop_IM : SharesIM ⊤ (fun z ↦ linearDiffPoly a_coeff c_shift f z ^ n)
        (fun z ↦ iteratedDeriv k f z ^ n) := by
      refine sharesIM_iff.mpr ⟨hF_nc, hG_nc, fun z ↦ ?_⟩
      have hvF : valueMultiplicity (fun w ↦ linearDiffPoly a_coeff c_shift f w ^ n) ⊤ z = 0 := by
        have hc := natCast_valueMultiplicity (fun w ↦ linearDiffPoly a_coeff c_shift f w ^ n) ⊤ z
        rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
          divisor_apply hF_nc.meromorphic.meromorphicOn (mem_univ z)] at hc
        lift meromorphicOrderAt (fun w ↦ linearDiffPoly a_coeff c_shift f w ^ n) z to ℤ
          using hF_nc.meromorphicOrderAt_ne_top z with df hdf
        have hnn := ((hg₁_diff.pow n).analyticAt z).meromorphicOrderAt_nonneg
        change 0 ≤ meromorphicOrderAt (fun w ↦ linearDiffPoly a_coeff c_shift f w ^ n) z at hnn
        rw [← hdf] at hnn
        have hd_nn : 0 ≤ df := by exact_mod_cast hnn
        simp only [WithTop.untop₀_coe] at hc
        omega
      have hvG : valueMultiplicity (fun w ↦ iteratedDeriv k f w ^ n) ⊤ z = 0 := by
        have hc := natCast_valueMultiplicity (fun w ↦ iteratedDeriv k f w ^ n) ⊤ z
        rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
          divisor_apply hG_nc.meromorphic.meromorphicOn (mem_univ z)] at hc
        lift meromorphicOrderAt (fun w ↦ iteratedDeriv k f w ^ n) z to ℤ
          using hG_nc.meromorphicOrderAt_ne_top z with dg hdg
        have hnn := ((hg₂_diff.pow n).analyticAt z).meromorphicOrderAt_nonneg
        change 0 ≤ meromorphicOrderAt (fun w ↦ iteratedDeriv k f w ^ n) z at hnn
        rw [← hdg] at hnn
        have hd_nn : 0 ≤ dg := by exact_mod_cast hnn
        simp only [WithTop.untop₀_coe] at hc
        omega
      rw [hvF, hvG]
    exact not_linearDiffPoly_pow_mul_iteratedDeriv_pow_eventuallyEq_one
      hf.isNonConstantMeromorphic.meromorphic hord hn1 hg₁ hg₂ htop_IM hmul

/-- **Entire uniqueness of $k$-th derivatives and linear difference polynomials (`\label{t3}`,
pointwise form)**: if `f` is a non-constant entire function of finite order, `k : ℕ`, and
`(f^{(k)})^n` and `(L(z, f))^n` share `(1, l)` under `(1 ≤ l ∧ 5 ≤ n) ∨ (l = 0 ∧ 8 ≤ n)`, then
there exists `t ≠ 0` with `t ^ n = 1` such that
`iteratedDeriv k f z = t * linearDiffPoly a_coeff c_shift f z` for every `z : ℂ`. -/
theorem iteratedDeriv_eq_const_mul_linearDiffPoly_of_entire {p k l n : ℕ}
    {a_coeff c_shift : Fin (p + 1) → ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantEntire f) (hord : IsFiniteNevanlinnaOrder f)
    (hbranch : (1 ≤ l ∧ 5 ≤ n) ∨ (l = 0 ∧ 8 ≤ n))
    (h1 : SharesWithWeight 1 l (fun z ↦ iteratedDeriv k f z ^ n)
      (fun z ↦ linearDiffPoly a_coeff c_shift f z ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧
      ∀ z : ℂ, iteratedDeriv k f z = t * linearDiffPoly a_coeff c_shift f z := by
  obtain ⟨t, ht0, htn, hcod⟩ :=
    iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly_of_entire hf hord hbranch h1
  have hf_diff : Differentiable ℂ f := (isNonConstantEntire_iff.mp hf).1
  refine ⟨t, ht0, htn, eq_of_continuous_of_eventuallyEq
    (differentiable_iteratedDeriv hf_diff k).continuous
    (continuous_const.mul (Differentiable.linearDiffPoly a_coeff c_shift hf_diff).continuous) hcod⟩

/-! ### Section 5: Zero-Order $q$-Difference (`\label{t2}`, `\label{t1.14}`–`\label{t1.16}`) -/

/-- **Uniqueness of $k$-th derivatives and linear $q$-difference polynomials for zero-order
meromorphic functions (`\label{t2}`)**: let `f` be a non-constant meromorphic function of zero
Nevanlinna order (`nevanlinnaOrder f = 0`), `1 ≤ k`, `1 ≤ n`, and suppose `(f^{(k)})^n` and
`(L_q(z, f))^n` share `(1, l)` and `(∞, m)` under `PowerSharingBranch l m n`. Then
`iteratedDeriv k f =ᶠ[codiscrete ℂ] fun z ↦ t * linearQDiffPoly b_coeff q_scale d_shift f z` for a
non-zero constant `t` satisfying `t ^ n = 1`. -/
theorem iteratedDeriv_eventuallyEq_const_mul_linearQDiffPoly_of_zero_order {r k l n : ℕ}
    {m : WithTop ℕ} {b_coeff q_scale d_shift : Fin (r + 1) → ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord0 : nevanlinnaOrder f = 0)
    (hk : 1 ≤ k) (hbranch : PowerSharingBranch l m n)
    (h1 : SharesWithWeight 1 l (fun z ↦ iteratedDeriv k f z ^ n)
      (fun z ↦ linearQDiffPoly b_coeff q_scale d_shift f z ^ n))
    (htop : SharesWithWeight ⊤ m (fun z ↦ iteratedDeriv k f z ^ n)
      (fun z ↦ linearQDiffPoly b_coeff q_scale d_shift f z ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧
      iteratedDeriv k f =ᶠ[codiscrete ℂ]
        fun z ↦ t * linearQDiffPoly b_coeff q_scale d_shift f z := by
  have hn1 : 1 ≤ n := by
    rcases (powerSharingBranch_iff l m n).mp hbranch with
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  have hg₂ : IsNonConstantMeromorphic (iteratedDeriv k f) :=
    isNonConstantMeromorphic_of_pow (meromorphic_iteratedDeriv hf.meromorphic k)
      (sharesIM_iff.mp h1.sharesIM).1
  have hg₁ : IsNonConstantMeromorphic (linearQDiffPoly b_coeff q_scale d_shift f) :=
    isNonConstantMeromorphic_of_pow
      (Meromorphic.linearQDiffPoly b_coeff q_scale d_shift hf.meromorphic)
      (sharesIM_iff.mp h1.sharesIM).2.1
  rcases pow_eventuallyEq_or_mul_eventuallyEq_one hg₁ hg₂ hbranch h1.symm htop.symm
      (fun _ _ _ hr1 ↦ two_mul_truncatedLogCounting_iteratedDeriv_top_le hf.meromorphic hk hr1) with
    hpow | hmul
  · exact exists_root_of_unity_of_pow_eventuallyEq hg₁ hg₂ hn1 hpow
  · exact False.elim
      (not_pow_mul_eventuallyEq_one_of_zero_order hf.meromorphic hord0 hg₁ hg₂ hn1
        htop.symm.sharesIM hmul)

/-- **Meng–Liu zero-order $q$-shift uniqueness for `(1, 2)` and `(∞, 0)` (`\label{t1.14}`,
Meng–Liu 2019)**: if `f` is a non-constant meromorphic function of zero order, `10 ≤ n`, and
`(f')^n` and `(qShift q f)^n` share `(1, 2)` and `(∞, 0)`, then
`deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * qShift q f z` with `t ≠ 0` and `t ^ n = 1`. -/
theorem deriv_eventuallyEq_const_mul_qShift_of_weight_two_zero {n : ℕ} {q : ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord0 : nevanlinnaOrder f = 0) (hn : 10 ≤ n)
    (h1 : SharesWithWeight 1 2 (fun z ↦ deriv f z ^ n) (fun z ↦ qShift q f z ^ n))
    (htop : SharesWithWeight ⊤ 0 (fun z ↦ deriv f z ^ n) (fun z ↦ qShift q f z ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧ deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * qShift q f z := by
  have hlin : linearQDiffPoly ![1] ![q] ![0] f = qShift q f := by
    ext z; simp [linearQDiffPoly_apply, qShift_apply]
  have hb : PowerSharingBranch 2 0 n :=
    (powerSharingBranch_iff 2 0 n).mpr (Or.inl ⟨le_rfl, rfl, by omega⟩)
  have h1' : SharesWithWeight 1 (2 : ℕ) (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearQDiffPoly ![1] ![q] ![0] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using h1
  have htop' : SharesWithWeight ⊤ 0 (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearQDiffPoly ![1] ![q] ![0] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using htop
  simpa [iteratedDeriv_one, hlin] using
    iteratedDeriv_eventuallyEq_const_mul_linearQDiffPoly_of_zero_order hf hord0 le_rfl hb h1' htop'

/-- **Meng–Liu zero-order $q$-shift uniqueness for `(1, 2)` and `(∞, ∞)` (`\label{t1.15}`,
Meng–Liu 2019)**: if `f` is a non-constant meromorphic function of zero order, `9 ≤ n`, and
`(f')^n` and `(qShift q f)^n` share `(1, 2)` and `(∞, ⊤)`, then
`deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * qShift q f z` with `t ≠ 0` and `t ^ n = 1`. -/
theorem deriv_eventuallyEq_const_mul_qShift_of_weight_two_top {n : ℕ} {q : ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord0 : nevanlinnaOrder f = 0) (hn : 9 ≤ n)
    (h1 : SharesWithWeight 1 2 (fun z ↦ deriv f z ^ n) (fun z ↦ qShift q f z ^ n))
    (htop : SharesWithWeight ⊤ ⊤ (fun z ↦ deriv f z ^ n) (fun z ↦ qShift q f z ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧ deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * qShift q f z := by
  have hlin : linearQDiffPoly ![1] ![q] ![0] f = qShift q f := by
    ext z; simp [linearQDiffPoly_apply, qShift_apply]
  have hb : PowerSharingBranch 2 ⊤ n :=
    (powerSharingBranch_iff 2 ⊤ n).mpr (Or.inr (Or.inl ⟨le_rfl, rfl, by omega⟩))
  have h1' : SharesWithWeight 1 (2 : ℕ) (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearQDiffPoly ![1] ![q] ![0] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using h1
  have htop' : SharesWithWeight ⊤ ⊤ (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearQDiffPoly ![1] ![q] ![0] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using htop
  simpa [iteratedDeriv_one, hlin] using
    iteratedDeriv_eventuallyEq_const_mul_linearQDiffPoly_of_zero_order hf hord0 le_rfl hb h1' htop'

/-- **Meng–Liu zero-order $q$-shift uniqueness for `(1, 0)` and `(∞, 0)` (`\label{t1.16}`,
Meng–Liu 2019)**: if `f` is a non-constant meromorphic function of zero order, `17 ≤ n`, and
`(f')^n` and `(qShift q f)^n` share `(1, 0)` and `(∞, 0)`, then
`deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * qShift q f z` with `t ≠ 0` and `t ^ n = 1`. -/
theorem deriv_eventuallyEq_const_mul_qShift_of_weight_zero_zero {n : ℕ} {q : ℂ} {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord0 : nevanlinnaOrder f = 0) (hn : 17 ≤ n)
    (h1 : SharesWithWeight 1 0 (fun z ↦ deriv f z ^ n) (fun z ↦ qShift q f z ^ n))
    (htop : SharesWithWeight ⊤ 0 (fun z ↦ deriv f z ^ n) (fun z ↦ qShift q f z ^ n)) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ n = 1 ∧ deriv f =ᶠ[codiscrete ℂ] fun z ↦ t * qShift q f z := by
  have hlin : linearQDiffPoly ![1] ![q] ![0] f = qShift q f := by
    ext z; simp [linearQDiffPoly_apply, qShift_apply]
  have hb : PowerSharingBranch 0 0 n :=
    (powerSharingBranch_iff 0 0 n).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)))
  have h1' : SharesWithWeight 1 (0 : ℕ) (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearQDiffPoly ![1] ![q] ![0] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using h1
  have htop' : SharesWithWeight ⊤ 0 (fun z ↦ iteratedDeriv 1 f z ^ n)
      (fun z ↦ linearQDiffPoly ![1] ![q] ![0] f z ^ n) := by
    simpa [iteratedDeriv_one, hlin] using htop
  simpa [iteratedDeriv_one, hlin] using
    iteratedDeriv_eventuallyEq_const_mul_linearQDiffPoly_of_zero_order hf hord0 le_rfl hb h1' htop'

end Papers.arxiv_2107_12345
