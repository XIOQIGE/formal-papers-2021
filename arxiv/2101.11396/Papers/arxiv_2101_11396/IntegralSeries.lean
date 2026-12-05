module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Wang, "Some estimates of the
   generalized beukers integral with techniques of partial fraction decomposition",
   arXiv:2101.11396, https://arxiv.org/abs/2101.11396. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.OddHarmonic
public import PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.NumberTheory.LcmUpto

/-!
# Generalized Beukers Integrals: Two-Variable Case, Series Engine, and Hurwitz Specialization

This module formalizes under standard Lean axioms the analytic series-expansion engine on the
unit hypercube $(0, 1)^n$, the two-variable generalized Beukers integral $I_m(a, b)$, the
one-variable Hurwitz zeta integral specialization $I_m(a)$, and the rational generalized harmonic
denominator divisibility bounds from Xiaowei Wang, *Some Estimates of the Generalized Beukers
Integral with Techniques of Partial Fraction Decomposition* (`arXiv:2101.11396v1`).

## Main declarations

* **Rational generalized harmonic numbers, LCM denominators, and real Hurwitz zeta**:
  `genHarmonicRat`, `cast_real_genHarmonicRat`, `genHarmonicFloor`, `genHarmonicFloor_natCast`,
  `rat_den_dvd_of_int_mul`, `rat_den_add_dvd_lcm`, `genHarmonicRat_den_dvd`,
  `genHarmonicRat_sub_den_dvd`, `realHurwitzZeta`, `summable_realHurwitzZeta`,
  `cast_complex_realHurwitzZeta`, `realHurwitzZeta_one`, `realHurwitzZeta_nat_add_one`,
  `iteratedDeriv_one_div_add_pow`, `hasSum_one_div_add_pow_sub` (all in
  `Papers.«arxiv-2101.11396»`).
* **General $n$-dimensional unit-cube Beukers integral and Tonelli series expansion**:
  `genBeukersIntegral`, `integrableOn_genBeukersIntegral`, `genBeukersIntegral_perm`,
  `genBeukersShiftedIntegral`, `hasSum_genBeukersShiftedIntegral`,
  `genBeukersShiftedIntegral_eq_tsum`, `hasSum_genBeukersIntegral_multinomial`,
  `genBeukersIntegral_eq_tsum_multinomial`, `hasSum_genBeukersIntegral_iteratedDeriv`,
  `genBeukersIntegral_eq_tsum_iteratedDeriv`.
* **Two-variable generalized Beukers integral**:
  `beukersIntegral2`, `beukersIntegral2_eq_genBeukersIntegral`, `integrableOn_beukersIntegral2`,
  `beukersIntegral2_comm`, `beukersIntegral2_of_lt`, `beukersIntegral2_diag`,
  `beukersIntegral2_eq`.
* **One-variable Hurwitz zeta integral**:
  `beukersIntegral1`, `integrableOn_beukersIntegral1`, `integral_log_pow_mul_one_sub_pow_div`,
  `beukersIntegral1_eq_hurwitzZeta`, `hurwitz_integral_Ioi_eq_tsum`,
  `hurwitz_integral_Ioo_eq_integral_Ioi`, `hurwitz_integral_Ioo_eq_tsum`,
  `complex_beukersIntegral1_eq_hurwitzZetaNat`.

## Source correspondence

* Section 2, Theorem 1 (`\label{attempt}`, lines 212–283): `genHarmonicFloor`, `beukersIntegral2`,
  `integrableOn_beukersIntegral2`, `beukersIntegral2_comm`, `beukersIntegral2_of_lt`,
  `beukersIntegral2_diag`, `beukersIntegral2_eq`.
* Section 3, Theorem 2 setup and proof series expansion (`\label{Beu2}`, lines 289–327):
  `genBeukersIntegral`, `integrableOn_genBeukersIntegral`, `beukersIntegral2_eq_genBeukersIntegral`,
  `genBeukersIntegral_perm`, `genBeukersShiftedIntegral`, `hasSum_genBeukersShiftedIntegral`,
  `genBeukersShiftedIntegral_eq_tsum`, `hasSum_genBeukersIntegral_multinomial`,
  `genBeukersIntegral_eq_tsum_multinomial`, `hasSum_genBeukersIntegral_iteratedDeriv`,
  `genBeukersIntegral_eq_tsum_iteratedDeriv`.
* Section 3, Example 4 (`\label{hurwitz}`, lines 450–486): `beukersIntegral1`,
  `integrableOn_beukersIntegral1`, `integral_log_pow_mul_one_sub_pow_div`,
  `beukersIntegral1_eq_hurwitzZeta`, `hurwitz_integral_Ioi_eq_tsum`,
  `hurwitz_integral_Ioo_eq_integral_Ioi`, `hurwitz_integral_Ioo_eq_tsum`,
  `complex_beukersIntegral1_eq_hurwitzZetaNat`.
* Section 3, Theorem 5 denominator preliminaries and Step 2 (lines 506 & 604–630):
  `genHarmonicRat`, `cast_real_genHarmonicRat`, `rat_den_dvd_of_int_mul`, `rat_den_add_dvd_lcm`,
  `genHarmonicRat_den_dvd`, `genHarmonicRat_sub_eq_sum_Icc`, `genHarmonicRat_sub_den_dvd_lcm_Icc`,
  `genHarmonicRat_sub_den_dvd`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_11396

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

/-! ### Rational Generalized Harmonic Numbers and LCM Denominator Bounds -/

/-- Rational generalized harmonic number $H_m(p) = \sum_{k=1}^p k^{-m} \in \mathbb{Q}$ for
nonnegative integers $m, p \in \mathbb{N}$. -/
def genHarmonicRat (m p : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 p, 1 / (k : ℚ) ^ m

/-- Definitional unfolding of `genHarmonicRat`. -/
theorem genHarmonicRat_def (m p : ℕ) :
    genHarmonicRat m p = ∑ k ∈ Finset.Icc 1 p, 1 / (k : ℚ) ^ m := by rfl

/-- At $p = 0$, the empty rational generalized harmonic sum vanishes. -/
@[simp, grind =]
theorem genHarmonicRat_zero_right (m : ℕ) : genHarmonicRat m 0 = 0 := by
  simp [genHarmonicRat_def]

/-- Coercing `genHarmonicRat m p` to $\mathbb{R}$ recovers `Harmonic.genHarmonic p (m : ℝ)`. -/
@[simp, grind =]
theorem cast_real_genHarmonicRat (m p : ℕ) :
    (genHarmonicRat m p : ℝ) = Harmonic.genHarmonic p (m : ℝ) := by
  rw [genHarmonicRat_def, Harmonic.genHarmonic_natCast]; push_cast; rfl

/-- Generalized harmonic number extended to real arguments via the natural-number floor,
$H_m(x) = \sum_{k=1}^{\lfloor x \rfloor} k^{-m}$. -/
noncomputable def genHarmonicFloor (m : ℕ) (x : ℝ) : ℝ :=
  Harmonic.genHarmonic ⌊x⌋₊ (m : ℝ)

/-- Definitional unfolding of `genHarmonicFloor`. -/
theorem genHarmonicFloor_def (m : ℕ) (x : ℝ) :
    genHarmonicFloor m x = Harmonic.genHarmonic ⌊x⌋₊ (m : ℝ) := by rfl

/-- On natural numbers, `genHarmonicFloor m` agrees with `Harmonic.genHarmonic`. -/
@[simp, grind =]
theorem genHarmonicFloor_natCast (m p : ℕ) :
    genHarmonicFloor m (p : ℝ) = Harmonic.genHarmonic p (m : ℝ) := by
  simp [genHarmonicFloor_def]

/-- Explicit finite-sum formula $H_m(x) = \sum_{k=1}^{\lfloor x \rfloor} \frac{1}{k^m}$. -/
theorem genHarmonicFloor_eq_sum_Icc (m : ℕ) (x : ℝ) :
    genHarmonicFloor m x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (k : ℝ) ^ m := by
  rw [genHarmonicFloor_def, Harmonic.genHarmonic_natCast]

/-- If $a \in \mathbb{Z} \setminus \{0\}$ clears the denominator of $x \in \mathbb{Q}$ so that
$a x \in \mathbb{Z}$, then the reduced denominator of $x$ divides $a$. -/
theorem rat_den_dvd_of_int_mul {x : ℚ} {a : ℤ} (ha : a ≠ 0) (h : ∃ z : ℤ, (a : ℚ) * x = z) :
    (x.den : ℤ) ∣ a := by
  rcases h with ⟨z, hz⟩
  have hx : x = Rat.divInt z a := by
    rw [Rat.divInt_eq_div, eq_div_iff (Int.cast_ne_zero.mpr ha), mul_comm]; exact hz
  rw [hx]
  have hdvd_nat : (Rat.divInt z a).den ∣ a.natAbs := by
    rw [Rat.den_divInt z a]; split_ifs with h0
    · exact absurd h0 ha
    · exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a.natAbs z.natAbs)
  exact Int.natCast_dvd.mpr hdvd_nat

/-- Unconditional integer-clearing denominator divisibility: whenever $(a : \mathbb{Q}) \cdot x = z$
with $a, z \in \mathbb{Z}$, the reduced denominator of $x$ divides $a$. -/
theorem rat_den_dvd_of_mul_eq_int {x : ℚ} {a z : ℤ} (h : (a : ℚ) * x = z) :
    (x.den : ℤ) ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact rat_den_dvd_of_int_mul ha ⟨z, h⟩

/-- The reduced denominator of the sum of two rationals divides the least common multiple of their
reduced denominators. -/
theorem rat_den_add_dvd_lcm (a b : ℚ) : (a + b).den ∣ Nat.lcm a.den b.den :=
  Rat.add_den_dvd_lcm a b

private lemma rat_inv_pow_den_dvd {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (1 / (k : ℚ) ^ m).den ∣ k ^ m := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hmul : (((k ^ m : ℕ) : ℤ) : ℚ) * (1 / (k : ℚ) ^ m) = ((1 : ℤ) : ℚ) := by
    push_cast; exact mul_one_div_cancel (pow_ne_zero m hk_ne)
  exact Int.ofNat_dvd.mp (rat_den_dvd_of_mul_eq_int hmul)

/-- The reduced denominator of $H_m(p) \in \mathbb{Q}$ divides $\mathrm{lcm}(1, \dots, p)^m$. -/
theorem genHarmonicRat_den_dvd (m p : ℕ) :
    (genHarmonicRat m p).den ∣ (Nat.lcmUpto p) ^ m := by
  rw [genHarmonicRat_def]
  refine (Finset.Rat.den_sum_dvd_lcm_den (Finset.Icc 1 p) _).trans (Finset.lcm_dvd fun k hk ↦ ?_)
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkp⟩
  exact (rat_inv_pow_den_dvd hk1 m).trans (pow_dvd_pow_of_dvd (Nat.dvd_lcmUpto hk1 hkp) m)

/-- For $p \le q$, the difference $H_m(q) - H_m(p)$ equals $\sum_{k=p+1}^q k^{-m}$. -/
theorem genHarmonicRat_sub_eq_sum_Icc {m p q : ℕ} (hpq : p ≤ q) :
    genHarmonicRat m q - genHarmonicRat m p =
      ∑ k ∈ Finset.Icc (p + 1) q, 1 / (k : ℚ) ^ m := by
  rw [genHarmonicRat_def, genHarmonicRat_def]
  have hunion : Finset.Icc 1 p ∪ Finset.Icc (p + 1) q = Finset.Icc 1 q := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 p) (Finset.Icc (p + 1) q) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- For $p \le q$, the reduced denominator of $H_m(q) - H_m(p)$ divides
$\mathrm{lcm}(p + 1, \dots, q)^m$. -/
theorem genHarmonicRat_sub_den_dvd_lcm_Icc {m p q : ℕ} (hpq : p ≤ q) :
    (genHarmonicRat m q - genHarmonicRat m p).den ∣ ((Finset.Icc (p + 1) q).lcm id) ^ m := by
  rw [genHarmonicRat_sub_eq_sum_Icc hpq]
  refine (Finset.Rat.den_sum_dvd_lcm_den (Finset.Icc (p + 1) q) _).trans
    (Finset.lcm_dvd fun k hk ↦ ?_)
  have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  exact (rat_inv_pow_den_dvd hk_pos m).trans (pow_dvd_pow_of_dvd (Finset.dvd_lcm hk) m)

/-- For $p \le q$, the reduced denominator of $H_m(q) - H_m(p)$ divides
$\mathrm{lcm}(1, \dots, q)^m$. -/
theorem genHarmonicRat_sub_den_dvd {m p q : ℕ} (hpq : p ≤ q) :
    (genHarmonicRat m q - genHarmonicRat m p).den ∣ (Nat.lcmUpto q) ^ m := by
  refine (genHarmonicRat_sub_den_dvd_lcm_Icc hpq).trans (pow_dvd_pow_of_dvd ?_ m)
  refine Finset.lcm_dvd fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkq⟩
  have hk_pos : 0 < k := by omega
  exact Nat.dvd_lcmUpto hk_pos hkq

/-! ### Real Hurwitz Zeta Function at Integer Exponent -/

/-- Real Hurwitz zeta series $\zeta(s, a) = \sum_{k=0}^\infty (k + a)^{-s}$ for $s \in \mathbb{N}$
and $a \in \mathbb{R}$ (taking the totalized value `0` when not summable at $s \in \{0, 1\}$). -/
noncomputable def realHurwitzZeta (s : ℕ) (a : ℝ) : ℝ :=
  ∑' k : ℕ, 1 / ((k : ℝ) + a) ^ s

/-- Definitional unfolding of `realHurwitzZeta`. -/
theorem realHurwitzZeta_def (s : ℕ) (a : ℝ) :
    realHurwitzZeta s a = ∑' k : ℕ, 1 / ((k : ℝ) + a) ^ s := by rfl

/-- For integer exponent $s \ge 2$ and positive shift $a > 0$, the real Hurwitz series
$\sum_{k=0}^\infty (k + a)^{-s}$ is summable. -/
theorem summable_realHurwitzZeta {s : ℕ} (hs : 2 ≤ s) {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + a) ^ s) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (Harmonic.summable_one_div_nat_add_one_pow hs)
  · have : 0 < ((k + 1 : ℕ) : ℝ) + a := by push_cast; positivity
    positivity
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) s)

/-- For $s \ge 2$ and $a > 0$, $(k + a)^{-s}$ has sum `realHurwitzZeta s a`. -/
theorem hasSum_realHurwitzZeta {s : ℕ} (hs : 2 ≤ s) {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + a) ^ s) (realHurwitzZeta s a) :=
  realHurwitzZeta_def s a ▸ (summable_realHurwitzZeta hs ha).hasSum

/-- Coercing `realHurwitzZeta s a` to $\mathbb{C}$ agrees with `SelbergClass.hurwitzZetaNat s a`. -/
theorem cast_complex_realHurwitzZeta (s : ℕ) (a : ℝ) :
    (realHurwitzZeta s a : ℂ) = SelbergClass.hurwitzZetaNat s (a : ℂ) := by
  rw [realHurwitzZeta_def, SelbergClass.hurwitzZetaNat_def, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by push_cast; rfl

/-- Totalized value of `realHurwitzZeta` at divergent exponent $s = 0$. -/
@[simp, grind =]
theorem realHurwitzZeta_zero (a : ℝ) : realHurwitzZeta 0 a = 0 := by
  apply Complex.ofReal_injective
  rw [cast_complex_realHurwitzZeta, SelbergClass.hurwitzZetaNat_zero, Complex.ofReal_zero]

/-- Totalized value of `realHurwitzZeta` at divergent exponent $s = 1$. -/
@[simp, grind =]
theorem realHurwitzZeta_one_left (a : ℝ) : realHurwitzZeta 1 a = 0 := by
  apply Complex.ofReal_injective
  rw [cast_complex_realHurwitzZeta, SelbergClass.hurwitzZetaNat_one, Complex.ofReal_zero]

/-- At shift $a = 1$ and integer exponent $s \ge 2$, $\zeta(s, 1) = \mathrm{Re}\,\zeta(s)$. -/
theorem realHurwitzZeta_one {s : ℕ} (hs : 2 ≤ s) :
    realHurwitzZeta s 1 = (riemannZeta (s : ℂ)).re := by
  rw [realHurwitzZeta_def, Harmonic.tsum_one_div_nat_add_one_pow hs]

/-- For $s \ge 2$ and $c \in \mathbb{N}$, shifting the Hurwitz parameter by $c$ subtracts the
generalized harmonic sum: $\zeta(s, c + 1) = \mathrm{Re}\,\zeta(s) - H_s(c)$. -/
theorem realHurwitzZeta_nat_add_one {s : ℕ} (hs : 2 ≤ s) (c : ℕ) :
    realHurwitzZeta s ((c : ℝ) + 1) =
      (riemannZeta (s : ℂ)).re - Harmonic.genHarmonic c (s : ℝ) := by
  have hshift := (hasSum_nat_add_iff' c).mpr (Harmonic.hasSum_one_div_nat_add_one_pow hs)
  rw [← Harmonic.genHarmonic_natCast_eq_sum_range c s] at hshift
  refine (hasSum_realHurwitzZeta hs (by positivity)).unique (hshift.congr_fun fun k ↦ ?_)
  push_cast; ring_nf

/-! ### Iterated Derivatives of Shifted Reciprocal Powers and Telescoping Sums -/

/-- Closed-form $m$-th derivative of $u \mapsto (c + u)^{-(r + 1)}$ away from the pole $u = -c$:
$\frac{\mathrm{d}^m}{\mathrm{d}u^m}\big|_{u=t} \frac{1}{(c + u)^{r + 1}} =
\frac{(-1)^m m! \binom{m + r}{m}}{(c + t)^{m + r + 1}}$. -/
theorem iteratedDeriv_one_div_add_pow (m r : ℕ) {c t : ℝ} (hct : c + t ≠ 0) :
    iteratedDeriv m (fun u : ℝ ↦ 1 / (c + u) ^ (r + 1)) t =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * ((m + r).choose m : ℝ) /
        (c + t) ^ (m + r + 1) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {u : ℝ | c + u ≠ 0} :=
      isOpen_compl_singleton.preimage (continuous_const.add continuous_id)
    have hev : (iteratedDeriv m fun u : ℝ ↦ 1 / (c + u) ^ (r + 1)) =ᶠ[𝓝 t]
        fun u : ℝ ↦ (-1 : ℝ) ^ m * (m.factorial : ℝ) * ((m + r).choose m : ℝ) /
          (c + u) ^ (m + r + 1) := by
      filter_upwards [hopen.mem_nhds hct] with u hu using ih hu
    rw [hev.deriv_eq]
    set K : ℝ := (-1 : ℝ) ^ m * (m.factorial : ℝ) * ((m + r).choose m : ℝ)
    have hpow : HasDerivAt (fun u : ℝ ↦ (c + u) ^ (m + r + 1))
        (((m + r + 1 : ℕ) : ℝ) * (c + t) ^ (m + r)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ c + u) 1 t := by
        simpa using (hasDerivAt_id t).const_add c
      simpa [Pi.pow_def, mul_one] using hlin.pow (m + r + 1)
    have hdiv : HasDerivAt (fun u : ℝ ↦ K / (c + u) ^ (m + r + 1))
        (-(K * (((m + r + 1 : ℕ) : ℝ) * (c + t) ^ (m + r))) /
          ((c + t) ^ (m + r + 1)) ^ 2) t := by
      simpa [div_eq_mul_inv, mul_assoc, neg_div] using
        (hpow.inv (pow_ne_zero _ hct)).const_mul K
    rw [hdiv.deriv]
    have hchoose : (m + 1).factorial * (m + 1 + r).choose (m + 1) =
        m.factorial * (m + r).choose m * (m + r + 1) := by
      have h1 : (m + 1 + r).choose (m + 1) * (m + 1) = (m + r + 1) * (m + r).choose m := by
        simpa [Nat.add_right_comm m 1 r] using (Nat.add_one_mul_choose_eq (m + r) m).symm
      calc
        (m + 1).factorial * (m + 1 + r).choose (m + 1)
          = m.factorial * ((m + 1 + r).choose (m + 1) * (m + 1)) := by
            rw [Nat.factorial_succ]; ring
        _ = m.factorial * (m + r).choose m * (m + r + 1) := by rw [h1]; ring
    have hchoose_real : ((m + 1).factorial : ℝ) * ((m + 1 + r).choose (m + 1) : ℝ) =
        (m.factorial : ℝ) * ((m + r).choose m : ℝ) * ((m + r + 1 : ℕ) : ℝ) := by
      exact_mod_cast hchoose
    rw [div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hct)) (pow_ne_zero _ hct)]
    dsimp [K]
    have hexp : (c + t) ^ (m + r) * (c + t) ^ (m + 1 + r + 1) =
        ((c + t) ^ (m + r + 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    calc
      -((-1 : ℝ) ^ m * (m.factorial : ℝ) * ((m + r).choose m : ℝ) *
          (((m + r + 1 : ℕ) : ℝ) * (c + t) ^ (m + r))) * (c + t) ^ (m + 1 + r + 1)
        = (-1 : ℝ) ^ (m + 1) *
            ((m.factorial : ℝ) * ((m + r).choose m : ℝ) * ((m + r + 1 : ℕ) : ℝ)) *
            ((c + t) ^ (m + r) * (c + t) ^ (m + 1 + r + 1)) := by
          rw [pow_succ (-1 : ℝ) m]; ring
      _ = (-1 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) * ((m + 1 + r).choose (m + 1) : ℝ) *
            ((c + t) ^ (m + r + 1)) ^ 2 := by rw [← hchoose_real, hexp]; ring

/-- Telescoping reciprocal-power difference series valid for every integer exponent $s \ge 1$
(including $s = 1$): for $a \le b$,
$\sum_{k=0}^\infty \left(\frac{1}{(a + 1 + k)^s} - \frac{1}{(b + 1 + k)^s}\right) =
H_s(b) - H_s(a)$. -/
theorem hasSum_one_div_add_pow_sub {s : ℕ} (hs : 1 ≤ s) {a b : ℕ} (hab : a ≤ b) :
    HasSum (fun k : ℕ ↦
      1 / ((a : ℝ) + 1 + (k : ℝ)) ^ s - 1 / ((b : ℝ) + 1 + (k : ℝ)) ^ s)
      (Harmonic.genHarmonic b (s : ℝ) - Harmonic.genHarmonic a (s : ℝ)) := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ s
  have hnonneg (k : ℕ) :
      0 ≤ 1 / ((a : ℝ) + 1 + (k : ℝ)) ^ s - 1 / ((b : ℝ) + 1 + (k : ℝ)) ^ s := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by gcongr) s)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  set d : ℕ := b - a
  have hbd : a + d = b := Nat.add_sub_of_le hab
  have hpart (N : ℕ) :
      (∑ k ∈ Finset.range N,
        (1 / ((a : ℝ) + 1 + (k : ℝ)) ^ s - 1 / ((b : ℝ) + 1 + (k : ℝ)) ^ s)) =
        (Harmonic.genHarmonic b (s : ℝ) - Harmonic.genHarmonic a (s : ℝ)) -
          ∑ j ∈ Finset.range d, f (a + N + j) := by
    have hterm : (∑ k ∈ Finset.range N,
        (1 / ((a : ℝ) + 1 + (k : ℝ)) ^ s - 1 / ((b : ℝ) + 1 + (k : ℝ)) ^ s)) =
        (∑ k ∈ Finset.range N, f (a + k)) - ∑ k ∈ Finset.range N, f (b + k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; push_cast; ring_nf
    have h1 : (∑ k ∈ Finset.range N, f (a + k)) + ∑ j ∈ Finset.range d, f (a + N + j) =
        ∑ k ∈ Finset.range (N + d), f (a + k) := by
      simpa [Nat.add_assoc] using (Finset.sum_range_add (fun k ↦ f (a + k)) N d).symm
    have h2 : (∑ k ∈ Finset.range d, f (a + k)) + ∑ k ∈ Finset.range N, f (b + k) =
        ∑ k ∈ Finset.range (N + d), f (a + k) := by
      rw [Nat.add_comm N d, Finset.sum_range_add (fun k ↦ f (a + k)) d N]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [← Nat.add_assoc, hbd]
    have h3 : (∑ k ∈ Finset.range a, f k) + ∑ k ∈ Finset.range d, f (a + k) =
        ∑ k ∈ Finset.range b, f k := by
      rw [← hbd]; exact (Finset.sum_range_add f a d).symm
    rw [hterm, Harmonic.genHarmonic_natCast_eq_sum_range b s,
      Harmonic.genHarmonic_natCast_eq_sum_range a s]
    change _ = (∑ k ∈ Finset.range b, f k - ∑ k ∈ Finset.range a, f k) - _
    linarith
  have hf_zero : Tendsto f atTop (𝓝 0) := by
    have hle (n : ℕ) : ‖f n‖ ≤ 1 / ((n : ℝ) + 1) := by
      have hf_pos : 0 ≤ f n := by
        dsimp [f]; exact one_div_nonneg.mpr (pow_nonneg (by positivity) s)
      rw [Real.norm_of_nonneg hf_pos]; dsimp [f]
      refine one_div_le_one_div_of_le (by positivity) ?_
      simpa using le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        (1 : ℝ) ≤ (n : ℝ) + 1) (by omega : s ≠ 0)
    exact squeeze_zero_norm hle tendsto_one_div_add_atTop_nhds_zero_nat
  have htail : ∀ m : ℕ, Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range m, f (a + N + j)) atTop (𝓝 0) := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      simp_rw [Finset.sum_range_succ]
      have hterm_lim : Tendsto (fun N : ℕ ↦ f (a + N + m)) atTop (𝓝 0) :=
        (hf_zero.comp ((tendsto_add_atTop_nat m).comp (tendsto_add_atTop_nat a))).congr
          fun N ↦ by dsimp [Function.comp_def]; congr 1; omega
      simpa using ihm.add hterm_lim
  simp_rw [hpart]
  simpa using tendsto_const_nhds.sub (htail d)

/-! ### Change-of-Variables Helper Between $(0, 1)$ and $(0, \infty)$ -/

private lemma image_exp_neg_Ioi : (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  refine ⟨?_, fun ⟨hu0, hu1⟩ ↦ ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), by
    rw [neg_neg, Real.exp_log hu0]⟩⟩
  rintro ⟨t, ht, rfl⟩
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩

private lemma injOn_exp_neg_Ioi : Set.InjOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
  fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)

private lemma integrableOn_Ioo_zero_one_iff_comp_exp_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    IntegrableOn f (Set.Ioo 0 1) ↔
      IntegrableOn (fun t : ℝ ↦ Real.exp (-t) • f (Real.exp (-t))) (Set.Ioi 0) := by
  rw [← image_exp_neg_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt) injOn_exp_neg_Ioi]
  refine integrableOn_congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _)]

private lemma setIntegral_Ioo_zero_one_eq_comp_exp_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ u in Set.Ioo (0 : ℝ) 1, f u =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • f (Real.exp (-t)) := by
  rw [← image_exp_neg_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt) injOn_exp_neg_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _)]

private lemma integrableOn_neg_log_pow_mul_pow (q c : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ q * u ^ c) (Set.Ioo 0 1) := by
  rw [integrableOn_Ioo_zero_one_iff_comp_exp_neg]
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (q : ℝ) + 1) (r := (c : ℝ) + 1)
    (by positivity) (by positivity)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, add_sub_cancel_right, Real.rpow_natCast, Real.log_exp, neg_neg,
    ← Real.exp_nat_mul]
  rw [mul_comm (Real.exp (-t)), mul_assoc, ← Real.exp_add]; congr 1; ring_nf

private lemma integral_neg_log_pow_mul_pow (q c : ℕ) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log u) ^ q * u ^ c =
      (q.factorial : ℝ) / ((c : ℝ) + 1) ^ (q + 1) := by
  rw [setIntegral_Ioo_zero_one_eq_comp_exp_neg]
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-t) • ((-Real.log (Real.exp (-t))) ^ q * (Real.exp (-t)) ^ c)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((q : ℝ) + 1 - 1) * Real.exp (-(((c : ℝ) + 1) * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, Real.log_exp, neg_neg, add_sub_cancel_right, Real.rpow_natCast,
      ← Real.exp_nat_mul]
    rw [mul_comm (Real.exp (-t)), mul_assoc, ← Real.exp_add]; congr 1; ring_nf
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity)]
  have h1 : ((q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h1, Real.rpow_natCast, one_div_pow, Nat.cast_add, Nat.cast_one,
    Real.Gamma_nat_eq_factorial, mul_comm, mul_one_div]

/-! ### General $n$-Dimensional Unit-Cube Integral and Series Expansion -/

private def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)

private lemma measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- General $n$-dimensional Beukers integral
$I_m(a_1, \dots, a_n) = \frac{(-1)^m}{m!} \int_{(0,1)^n}
\frac{\log^m(\prod_i x_i) \prod_i x_i^{a_i}}{1 - \prod_i x_i}\,\mathrm{d}x_1 \cdots \mathrm{d}x_n$
for $m \in \mathbb{N}$ and $a : \mathrm{Fin}\,n \to \mathbb{N}$. -/
noncomputable def genBeukersIntegral {n : ℕ} (m : ℕ) (a : Fin n → ℕ) : ℝ :=
  ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
    ∫ x in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1),
      (Real.log (∏ i : Fin n, x i)) ^ m * (∏ i : Fin n, x i ^ a i) / (1 - ∏ i : Fin n, x i)

/-- Definitional unfolding of `genBeukersIntegral`. -/
theorem genBeukersIntegral_def {n : ℕ} (m : ℕ) (a : Fin n → ℕ) :
    genBeukersIntegral m a =
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        ∫ x in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1),
          (Real.log (∏ i : Fin n, x i)) ^ m * (∏ i : Fin n, x i ^ a i) /
            (1 - ∏ i : Fin n, x i) := by rfl

/-- Auxiliary real-shifted unit-cube integral
$A(t, a_1, \dots, a_n) = \int_{(0,1)^n} \frac{\prod_i x_i^{a_i + t}}{1 - \prod_i x_i}\,\mathrm{d}x$
used in the generating-function derivation. -/
noncomputable def genBeukersShiftedIntegral {n : ℕ} (t : ℝ) (a : Fin n → ℕ) : ℝ :=
  ∫ x in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1),
    (∏ i : Fin n, x i ^ ((a i : ℝ) + t)) / (1 - ∏ i : Fin n, x i)

/-- Definitional unfolding of `genBeukersShiftedIntegral`. -/
theorem genBeukersShiftedIntegral_def {n : ℕ} (t : ℝ) (a : Fin n → ℕ) :
    genBeukersShiftedIntegral t a =
      ∫ x in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1),
        (∏ i : Fin n, x i ^ ((a i : ℝ) + t)) / (1 - ∏ i : Fin n, x i) := by rfl

/-- Permutation invariance of $I_m(a_1, \dots, a_n)$ under coordinate permutations
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem genBeukersIntegral_perm {n : ℕ} (m : ℕ) (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    genBeukersIntegral m (a ∘ σ) = genBeukersIntegral m a := by
  rw [genBeukersIntegral_def, genBeukersIntegral_def]; congr 1
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm
  have he_apply (x : Fin n → ℝ) (i : Fin n) : e x i = x (σ i) := by
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hpre : e ⁻¹' (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) =
      Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, he_apply]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding _
    (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1), hpre]
  refine setIntegral_congr_fun (measurableSet_unitCube n) fun x _ ↦ ?_
  simp only [Function.comp_apply, he_apply]
  have h1 : (∏ i : Fin n, x (σ i)) = ∏ i : Fin n, x i := Equiv.prod_comp σ x
  have h2 : (∏ i : Fin n, x (σ i) ^ a (σ i)) = ∏ i : Fin n, x i ^ a i :=
    Equiv.prod_comp σ (fun i ↦ x i ^ a i)
  rw [h1, h2]

/-- Finite set of multi-indices $q : \mathrm{Fin}\,n \to \mathbb{N}$ with $\sum_i q_i = m$. -/
def multiIndices (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter (fun q ↦ ∑ i : Fin n, q i = m)

/-- Membership characterization for `multiIndices n m`. -/
@[simp, grind =]
theorem mem_multiIndices_iff {n m : ℕ} {q : Fin n → ℕ} :
    q ∈ multiIndices n m ↔ ∑ i : Fin n, q i = m := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : q i ≤ ∑ j : Fin n, q j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma contDiffAt_prod_one_div_add {n : ℕ} (m : ℕ) (b : Fin n → ℕ) :
    ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun t : ℝ ↦ ∏ i : Fin n, 1 / (1 + (b i : ℝ) + t)) 0 := by
  induction n with
  | zero => simp [contDiffAt_const]
  | succ n ih =>
    have hf0 : ContDiffAt ℝ (m : WithTop ℕ∞) (fun t : ℝ ↦ 1 / (1 + (b 0 : ℝ) + t)) 0 :=
      contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (by positivity)
    have hprod : (fun t : ℝ ↦ ∏ i : Fin (n + 1), 1 / (1 + (b i : ℝ) + t)) =
        (fun t : ℝ ↦ (1 / (1 + (b 0 : ℝ) + t)) *
          ∏ i : Fin n, 1 / (1 + (b i.succ : ℝ) + t)) := by
      ext t; exact Fin.prod_univ_succ _
    rw [hprod]
    exact hf0.mul (ih (fun i ↦ b i.succ))

private lemma volume_real_unitCube_zero :
    (volume : Measure (Fin 0 → ℝ)).real (unitCube 0) = 1 := by
  have hcube : unitCube 0 = Set.univ := by ext x; simp [unitCube]
  rw [hcube, Measure.real]
  change (Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ).toReal = 1
  rw [Measure.pi_univ]; simp

private lemma unitCube_monomial_log_engine (n : ℕ) :
    ∀ (m : ℕ) (b : Fin n → ℕ),
      IntegrableOn
        (fun x : Fin n → ℝ ↦ (∑ i : Fin n, -Real.log (x i)) ^ m * ∏ i : Fin n, x i ^ b i)
        (unitCube n) volume ∧
      (∫ x in unitCube n, (∑ i : Fin n, -Real.log (x i)) ^ m * ∏ i : Fin n, x i ^ b i) =
        (-1 : ℝ) ^ m *
          iteratedDeriv m (fun t : ℝ ↦ ∏ i : Fin n, 1 / (1 + (b i : ℝ) + t)) 0 ∧
      (∫ x in unitCube n, (∑ i : Fin n, -Real.log (x i)) ^ m * ∏ i : Fin n, x i ^ b i) =
        (m.factorial : ℝ) *
          ∑ q ∈ multiIndices n m, ∏ i : Fin n, 1 / (1 + (b i : ℝ)) ^ (q i + 1) ∧
      (∫ x in unitCube n, (∑ i : Fin n, -Real.log (x i)) ^ m * ∏ i : Fin n, x i ^ b i) ≤
        (m.factorial : ℝ) * (n : ℝ) ^ m * ∏ i : Fin n, 1 / (1 + (b i : ℝ)) := by
  induction n with
  | zero =>
    intro m b
    have hcube : unitCube 0 = Set.univ := by ext x; simp [unitCube]
    rcases m with _ | m
    · have hval : (∫ x in unitCube 0,
          (∑ i : Fin 0, -Real.log (x i)) ^ 0 * ∏ i : Fin 0, x i ^ b i) = 1 := by
        simp [volume_real_unitCube_zero]
      have hmulti : multiIndices 0 0 = {Fin.elim0} := by
        ext q; simp [Subsingleton.elim q Fin.elim0]
      refine ⟨by simp [hcube], ?_, ?_, ?_⟩
      · rw [hval]; simp
      · rw [hval, hmulti]; simp
      · rw [hval]; simp
    · have hval : (∫ x in unitCube 0,
          (∑ i : Fin 0, -Real.log (x i)) ^ (m + 1) * ∏ i : Fin 0, x i ^ b i) = 0 := by simp
      have hderiv : iteratedDeriv (m + 1) (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 := by
        rw [iteratedDeriv_succ', deriv_const', iteratedDeriv_const]; simp
      have hmulti : multiIndices 0 (m + 1) = ∅ := by ext q; simp
      refine ⟨by simp [hcube], ?_, ?_, ?_⟩
      · rw [hval]; simp [hderiv]
      · rw [hval, hmulti]; simp
      · rw [hval]; simp
  | succ n ih =>
    intro m b
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hpre : e.symm ⁻¹' unitCube (n + 1) = Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n := by
      ext ⟨u, y⟩
      simp only [Set.mem_preimage, unitCube, Set.mem_pi, Set.mem_univ, forall_const,
        Set.mem_prod, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.forall_fin_succ
    let g1 : ℕ → ℝ → ℝ := fun j u ↦ (-Real.log u) ^ j * u ^ b 0
    let g2 : ℕ → (Fin n → ℝ) → ℝ := fun j y ↦
      (∑ i : Fin n, -Real.log (y i)) ^ (m - j) * ∏ i : Fin n, y i ^ b i.succ
    let term : ℕ → ℝ × (Fin n → ℝ) → ℝ := fun j p ↦
      ((m.choose j : ℝ) * g1 j p.1) * g2 j p.2
    have hpoint (p : ℝ × (Fin n → ℝ)) :
        (∑ i : Fin (n + 1), -Real.log (e.symm p i)) ^ m *
            (∏ i : Fin (n + 1), (e.symm p i) ^ b i) =
          ∑ j ∈ Finset.range (m + 1), term j p := by
      rcases p with ⟨u, y⟩
      have he : e.symm (u, y) = Fin.cons u y := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [he, Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [add_pow (-Real.log u) (∑ i : Fin n, -Real.log (y i)) m, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [term, g1, g2]; ring
    have hterm_int (j : ℕ) :
        IntegrableOn (term j) (Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n) volume := by
      have h1 : Integrable (fun u : ℝ ↦ (m.choose j : ℝ) * g1 j u)
          (volume.restrict (Set.Ioo 0 1)) :=
        (integrableOn_neg_log_pow_mul_pow j (b 0)).const_mul _
      have h2 : Integrable (g2 j) (volume.restrict (unitCube n)) :=
        (ih (m - j) (fun i ↦ b i.succ)).1
      change Integrable (term j) ((volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n))
      rw [← Measure.prod_restrict]
      exact h1.mul_prod h2
    have hsum_int_prod : IntegrableOn (fun p ↦ ∑ j ∈ Finset.range (m + 1), term j p)
        (Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n) volume :=
      integrable_finsetSum (Finset.range (m + 1)) fun j _ ↦ hterm_int j
    have hint_succ : IntegrableOn
        (fun x : Fin (n + 1) → ℝ ↦
          (∑ i : Fin (n + 1), -Real.log (x i)) ^ m * ∏ i : Fin (n + 1), x i ^ b i)
        (unitCube (n + 1)) volume := by
      have hcomp : IntegrableOn
          ((fun x : Fin (n + 1) → ℝ ↦
            (∑ i : Fin (n + 1), -Real.log (x i)) ^ m * ∏ i : Fin (n + 1), x i ^ b i) ∘ e.symm)
          (e.symm ⁻¹' unitCube (n + 1)) volume := by
        rw [hpre]
        exact hsum_int_prod.congr_fun (fun p _ ↦ (hpoint p).symm)
          (measurableSet_Ioo.prod (measurableSet_unitCube n))
      rwa [hmp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding] at hcomp
    have hint_eq : (∫ x in unitCube (n + 1),
        (∑ i : Fin (n + 1), -Real.log (x i)) ^ m * ∏ i : Fin (n + 1), x i ^ b i) =
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * ((j.factorial : ℝ) / (1 + (b 0 : ℝ)) ^ (j + 1)) *
            ∫ y in unitCube n, g2 j y := by
      rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding _ (unitCube (n + 1)),
        hpre, setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_unitCube n))
          fun p _ ↦ hpoint p,
        integral_finsetSum (Finset.range (m + 1)) fun j _ ↦ hterm_int j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl]
      dsimp [term]
      rw [setIntegral_prod_mul (fun u : ℝ ↦ (m.choose j : ℝ) * g1 j u) (g2 j)
        (Set.Ioo 0 1) (unitCube n), integral_const_mul, integral_neg_log_pow_mul_pow]
      ring_nf
    refine ⟨hint_succ, ?_, ?_, ?_⟩
    · rw [hint_eq]
      let f0 : ℝ → ℝ := fun t ↦ 1 / (1 + (b 0 : ℝ) + t)
      let fn : ℝ → ℝ := fun t ↦ ∏ i : Fin n, 1 / (1 + (b i.succ : ℝ) + t)
      have hprod_fn : (fun t : ℝ ↦ ∏ i : Fin (n + 1), 1 / (1 + (b i : ℝ) + t)) = f0 * fn := by
        ext t; exact Fin.prod_univ_succ _
      have hf0_cd : ContDiffAt ℝ (m : WithTop ℕ∞) f0 0 :=
        contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (by positivity)
      rw [hprod_fn, iteratedDeriv_mul hf0_cd (contDiffAt_prod_one_div_add m (fun i ↦ b i.succ)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [(ih (m - j) (fun i ↦ b i.succ)).2.1]
      have hf0_j : iteratedDeriv j f0 0 =
          (-1 : ℝ) ^ j * (j.factorial : ℝ) / (1 + (b 0 : ℝ)) ^ (j + 1) := by
        simpa [f0] using iteratedDeriv_one_div_add_pow j 0
          (c := 1 + (b 0 : ℝ)) (t := 0) (by positivity)
      have hsign : (-1 : ℝ) ^ m = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (m - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjm]
      have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
      rw [hf0_j, hsign]
      calc
        (m.choose j : ℝ) * ((j.factorial : ℝ) / (1 + (b 0 : ℝ)) ^ (j + 1)) *
            ((-1 : ℝ) ^ (m - j) * iteratedDeriv (m - j) fn 0)
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
              ((m.choose j : ℝ) * ((j.factorial : ℝ) / (1 + (b 0 : ℝ)) ^ (j + 1)) *
                ((-1 : ℝ) ^ (m - j) * iteratedDeriv (m - j) fn 0)) := by rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (m - j) *
              ((m.choose j : ℝ) * ((-1 : ℝ) ^ j * (j.factorial : ℝ) / (1 + (b 0 : ℝ)) ^ (j + 1)) *
                iteratedDeriv (m - j) fn 0) := by ring
    · rw [hint_eq]
      have hsum_lhs :
          (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * ((j.factorial : ℝ) / (1 + (b 0 : ℝ)) ^ (j + 1)) *
              ∫ y in unitCube n, g2 j y) =
          (m.factorial : ℝ) * ∑ j ∈ Finset.range (m + 1),
            ∑ q' ∈ multiIndices n (m - j),
              (1 / (1 + (b 0 : ℝ)) ^ (j + 1)) *
                ∏ i : Fin n, 1 / (1 + (b i.succ : ℝ)) ^ (q' i + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [(ih (m - j) (fun i ↦ b i.succ)).2.2.1, ← Finset.mul_sum]
        have hfac : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
            (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
        rw [← hfac]; ring
      rw [hsum_lhs]; congr 1
      rw [Finset.sum_sigma' (Finset.range (m + 1)) (fun j ↦ multiIndices n (m - j))]
      refine Finset.sum_bij (fun x _ ↦ Fin.cons x.1 x.2) ?_ ?_ ?_ ?_
      · rintro ⟨j, q'⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range, mem_multiIndices_iff] at hx ⊢
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; omega
      · rintro ⟨j1, q1⟩ _ ⟨j2, q2⟩ _ heq
        have hj : j1 = j2 := by simpa using congrFun heq 0
        subst hj; congr 1; ext i; simpa using congrFun heq i.succ
      · intro q hq
        rw [mem_multiIndices_iff] at hq
        refine ⟨⟨q 0, Fin.tail q⟩, ?_, Fin.cons_self_tail q⟩
        simp only [Finset.mem_sigma, Finset.mem_range, mem_multiIndices_iff]
        rw [Fin.sum_univ_succ] at hq
        exact ⟨by omega, by simpa [Fin.tail] using (show ∑ i : Fin n, q i.succ = m - q 0 by omega)⟩
      · rintro ⟨j, q'⟩ _; rw [Fin.prod_univ_succ]; simp
    · rw [hint_eq, Fin.prod_univ_succ, Nat.cast_succ]
      have hterm_le (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
          (m.choose j : ℝ) * ((j.factorial : ℝ) / (1 + (b 0 : ℝ)) ^ (j + 1)) *
              (∫ y in unitCube n, g2 j y) ≤
            (m.factorial : ℝ) * ((m.choose j : ℝ) * (1 : ℝ) ^ j * (n : ℝ) ^ (m - j)) *
              ((1 / (1 + (b 0 : ℝ))) * ∏ i : Fin n, 1 / (1 + (b i.succ : ℝ))) := by
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hih := (ih (m - j) (fun i ↦ b i.succ)).2.2.2
        have hfac : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
            (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
        have hpow_le : 1 / (1 + (b 0 : ℝ)) ^ (j + 1) ≤ 1 / (1 + (b 0 : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          simpa using le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (b 0)] :
            (1 : ℝ) ≤ 1 + (b 0 : ℝ)) (Nat.succ_ne_zero j)
        have hchoose_one : (1 : ℝ) ≤ (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjm
        have hg2_nn : 0 ≤ ∫ y in unitCube n, g2 j y := by
          refine setIntegral_nonneg (measurableSet_unitCube n) fun y hy ↦ ?_
          dsimp [g2]
          have hlog_nn : 0 ≤ ∑ i : Fin n, -Real.log (y i) :=
            Finset.sum_nonneg fun i _ ↦
              neg_nonneg.mpr (Real.log_nonpos (hy i trivial).1.le (hy i trivial).2.le)
          have hprod_nn : 0 ≤ ∏ i : Fin n, y i ^ b i.succ :=
            Finset.prod_nonneg fun i _ ↦ pow_nonneg (hy i trivial).1.le _
          positivity
        calc
          (m.choose j : ℝ) * ((j.factorial : ℝ) / (1 + (b 0 : ℝ)) ^ (j + 1)) *
              (∫ y in unitCube n, g2 j y)
            ≤ (m.choose j : ℝ) * ((j.factorial : ℝ) * (1 / (1 + (b 0 : ℝ)))) *
                (((m - j).factorial : ℝ) * (n : ℝ) ^ (m - j) *
                  ∏ i : Fin n, 1 / (1 + (b i.succ : ℝ))) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity))
                hih hg2_nn (by positivity)
          _ = (m.factorial : ℝ) * (1 * (1 : ℝ) ^ j * (n : ℝ) ^ (m - j)) *
                ((1 / (1 + (b 0 : ℝ))) * ∏ i : Fin n, 1 / (1 + (b i.succ : ℝ))) := by
              rw [← hfac]; ring
          _ ≤ (m.factorial : ℝ) * ((m.choose j : ℝ) * (1 : ℝ) ^ j * (n : ℝ) ^ (m - j)) *
                ((1 / (1 + (b 0 : ℝ))) * ∏ i : Fin n, 1 / (1 + (b i.succ : ℝ))) := by gcongr
      calc
        (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * ((j.factorial : ℝ) / (1 + (b 0 : ℝ)) ^ (j + 1)) *
              ∫ y in unitCube n, g2 j y)
          ≤ ∑ j ∈ Finset.range (m + 1),
              (m.factorial : ℝ) * ((m.choose j : ℝ) * (1 : ℝ) ^ j * (n : ℝ) ^ (m - j)) *
                ((1 / (1 + (b 0 : ℝ))) * ∏ i : Fin n, 1 / (1 + (b i.succ : ℝ))) :=
            Finset.sum_le_sum hterm_le
        _ = (m.factorial : ℝ) *
              (∑ j ∈ Finset.range (m + 1), (1 : ℝ) ^ j * (n : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
              ((1 / (1 + (b 0 : ℝ))) * ∏ i : Fin n, 1 / (1 + (b i.succ : ℝ))) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (m.factorial : ℝ) * ((n : ℝ) + 1) ^ m *
              (1 / (1 + (b 0 : ℝ)) * ∏ i : Fin n, 1 / (1 + (b i.succ : ℝ))) := by
            rw [← add_pow (1 : ℝ) (n : ℝ) m, add_comm (1 : ℝ) (n : ℝ)]

private lemma prod_one_div_le_inv_sq {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℕ) (k : ℕ) :
    (∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ))) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := Fin.ne_of_val_ne (by norm_num [i0, i1])
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i0) _ hi1_mem]
  have hrest : (∏ i ∈ (Finset.univ.erase i0).erase i1, 1 / (1 + (a i : ℝ) + (k : ℝ))) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
    exact div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) (a i), Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hf0 : 1 / (1 + (a i0 : ℝ) + (k : ℝ)) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (a i0)])
  have hf1 : 1 / (1 + (a i1 : ℝ) + (k : ℝ)) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (a i1)])
  calc
    1 / (1 + (a i0 : ℝ) + (k : ℝ)) *
        (1 / (1 + (a i1 : ℝ) + (k : ℝ)) *
          ∏ i ∈ (Finset.univ.erase i0).erase i1, 1 / (1 + (a i : ℝ) + (k : ℝ)))
      ≤ (1 / ((k : ℝ) + 1)) * ((1 / ((k : ℝ) + 1)) * 1) :=
        mul_le_mul hf0 (mul_le_mul hf1 hrest (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (by positivity)) (by positivity) (by positivity)
    _ = 1 / ((k : ℝ) + 1) ^ 2 := by rw [mul_one, one_div_mul_one_div, sq]

private lemma prod_unitCube_pos_lt_one {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ unitCube n) :
    0 < (∏ i : Fin n, x i) ∧ (∏ i : Fin n, x i) < 1 := by
  refine ⟨Finset.prod_pos fun i _ ↦ (hx i trivial).1, ?_⟩
  let i0 : Fin n := ⟨0, hn⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have hrest : (∏ i ∈ Finset.univ.erase i0, x i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ (hx i trivial).1.le) (fun i _ ↦ (hx i trivial).2.le)
  have hmul : x i0 * (∏ i ∈ Finset.univ.erase i0, x i) ≤ x i0 * 1 :=
    mul_le_mul_of_nonneg_left hrest (hx i0 trivial).1.le
  linarith [(hx i0 trivial).2]

private lemma integrableOn_and_hasSum_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {F : ℕ → α → ℝ} {G : α → ℝ}
    (hG_meas : AEStronglyMeasurable G (μ.restrict s))
    (hF_meas : ∀ k, Measurable (fun x ↦ ENNReal.ofReal (F k x)))
    (hF_nn : ∀ k, ∀ x ∈ s, 0 ≤ F k x) (hF_int : ∀ k, IntegrableOn (F k) s μ)
    (hpoint : ∀ x ∈ s, HasSum (fun k ↦ F k x) (G x))
    (hsum : Summable (fun k ↦ ∫ x in s, F k x ∂μ)) :
    IntegrableOn G s μ ∧ HasSum (fun k ↦ ∫ x in s, F k x ∂μ) (∫ x in s, G x ∂μ) := by
  have hG_int : IntegrableOn G s μ := by
    refine ⟨hG_meas, ?_⟩
    have hG_nn : 0 ≤ᵐ[μ.restrict s] G :=
      (ae_restrict_mem hs).mono fun x hx ↦ (hpoint x hx).nonneg fun k ↦ hF_nn k x hx
    rw [hasFiniteIntegral_iff_ofReal hG_nn]
    have hl : (∫⁻ x in s, ENNReal.ofReal (G x) ∂μ) =
        ∑' k : ℕ, ∫⁻ x in s, ENNReal.ofReal (F k x) ∂μ := by
      rw [← lintegral_tsum fun k ↦ (hF_meas k).aemeasurable]
      refine setLIntegral_congr_fun hs fun x hx ↦ ?_
      rw [← (hpoint x hx).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hF_nn k x hx) (hpoint x hx).summable]
    have hterm_l (k : ℕ) :
        (∫⁻ x in s, ENNReal.ofReal (F k x) ∂μ) = ENNReal.ofReal (∫ x in s, F k x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hF_int k)
        ((ae_restrict_mem hs).mono fun x hx ↦ hF_nn k x hx)).symm
    rw [hl]; simp_rw [hterm_l]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ setIntegral_nonneg hs fun x hx ↦ hF_nn k x hx) hsum]
    exact ENNReal.ofReal_lt_top
  have hnorm_eq (k : ℕ) : (∫ x, ‖F k x‖ ∂μ.restrict s) = ∫ x in s, F k x ∂μ :=
    setIntegral_congr_fun hs fun x hx ↦ Real.norm_of_nonneg (hF_nn k x hx)
  have hhasSum := hasSum_integral_of_summable_integral_norm hF_int ((funext hnorm_eq) ▸ hsum)
  rw [setIntegral_congr_fun hs fun x hx ↦ (hpoint x hx).tsum_eq] at hhasSum
  exact ⟨hG_int, hhasSum⟩

private lemma unitCube_tsum_monomial_log {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (a : Fin n → ℕ) :
    IntegrableOn
      (fun x : Fin n → ℝ ↦
        (Real.log (∏ i : Fin n, x i)) ^ m * (∏ i : Fin n, x i ^ a i) / (1 - ∏ i : Fin n, x i))
      (unitCube n) volume ∧
    HasSum
      (fun k : ℕ ↦
        (1 / (m.factorial : ℝ)) *
          ∫ x in unitCube n,
            (∑ i : Fin n, -Real.log (x i)) ^ m * ∏ i : Fin n, x i ^ (a i + k))
      (genBeukersIntegral m a) := by
  let F : ℕ → (Fin n → ℝ) → ℝ := fun k x ↦
    (∑ i : Fin n, -Real.log (x i)) ^ m * ∏ i : Fin n, x i ^ (a i + k)
  let G : (Fin n → ℝ) → ℝ := fun x ↦
    (-Real.log (∏ i : Fin n, x i)) ^ m * (∏ i : Fin n, x i ^ a i) / (1 - ∏ i : Fin n, x i)
  have hF_nn (k : ℕ) (x : Fin n → ℝ) (hx : x ∈ unitCube n) : 0 ≤ F k x := by
    dsimp [F]
    have h1 : 0 ≤ ∑ i : Fin n, -Real.log (x i) :=
      Finset.sum_nonneg fun i _ ↦
        neg_nonneg.mpr (Real.log_nonpos (hx i trivial).1.le (hx i trivial).2.le)
    have h2 : 0 ≤ ∏ i : Fin n, x i ^ (a i + k) :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i trivial).1.le _
    positivity
  have hpoint (x : Fin n → ℝ) (hx : x ∈ unitCube n) : HasSum (fun k : ℕ ↦ F k x) (G x) := by
    obtain ⟨hp0, hp1⟩ := prod_unitCube_pos_lt_one (by omega) hx
    have hlog : -Real.log (∏ i : Fin n, x i) = ∑ i : Fin n, -Real.log (x i) := by
      rw [Real.log_prod (fun i _ ↦ (hx i trivial).1.ne'), Finset.sum_neg_distrib]
    have hgeom := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left
      ((-Real.log (∏ i : Fin n, x i)) ^ m * ∏ i : Fin n, x i ^ a i)
    rw [← div_eq_mul_inv] at hgeom
    refine hgeom.congr_fun fun k ↦ ?_
    dsimp [F]; rw [hlog, mul_assoc]; congr 1
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ pow_add (x i) (a i) k
  have hsum_fk : Summable (fun k : ℕ ↦ ∫ x in unitCube n, F k x) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ setIntegral_nonneg (measurableSet_unitCube n) fun x hx ↦ hF_nn k x hx)
      (fun k ↦ ?_)
      ((Harmonic.summable_one_div_nat_add_one_pow (by decide : 2 ≤ 2)).mul_left
        ((m.factorial : ℝ) * (n : ℝ) ^ m))
    have hbd := (unitCube_monomial_log_engine n m (fun i ↦ a i + k)).2.2.2
    have hcast : (∏ i : Fin n, 1 / (1 + ((a i + k : ℕ) : ℝ))) =
        ∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ)) :=
      Finset.prod_congr rfl fun i _ ↦ by push_cast; ring_nf
    rw [hcast] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (prod_one_div_le_inv_sq hn a k) (by positivity))
  obtain ⟨hG_int, hhasSum⟩ := integrableOn_and_hasSum_of_nonneg (measurableSet_unitCube n)
    (Measurable.aestronglyMeasurable (by fun_prop)) (fun _ ↦ by fun_prop) hF_nn
    (fun k ↦ (unitCube_monomial_log_engine n m (fun i ↦ a i + k)).1) hpoint hsum_fk
  have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hsign_eq (x : Fin n → ℝ) :
      (Real.log (∏ i : Fin n, x i)) ^ m * (∏ i : Fin n, x i ^ a i) / (1 - ∏ i : Fin n, x i) =
        (-1 : ℝ) ^ m * G x := by
    dsimp [G]
    have : (-Real.log (∏ i : Fin n, x i)) ^ m =
        (-1 : ℝ) ^ m * (Real.log (∏ i : Fin n, x i)) ^ m := by rw [← mul_pow, neg_one_mul]
    rw [this]
    calc
      (Real.log (∏ i : Fin n, x i)) ^ m * (∏ i : Fin n, x i ^ a i) / (1 - ∏ i : Fin n, x i)
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            ((Real.log (∏ i : Fin n, x i)) ^ m * (∏ i : Fin n, x i ^ a i) /
              (1 - ∏ i : Fin n, x i)) := by rw [h1, one_mul]
      _ = (-1 : ℝ) ^ m *
            ((-1 : ℝ) ^ m * (Real.log (∏ i : Fin n, x i)) ^ m * (∏ i : Fin n, x i ^ a i) /
              (1 - ∏ i : Fin n, x i)) := by ring
  have hG_mul : IntegrableOn (fun x ↦ (-1 : ℝ) ^ m * G x) (unitCube n) volume :=
    hG_int.const_mul ((-1 : ℝ) ^ m)
  refine ⟨hG_mul.congr_fun (fun x _ ↦ (hsign_eq x).symm) (measurableSet_unitCube n), ?_⟩
  have hgen_eq : genBeukersIntegral m a = (1 / (m.factorial : ℝ)) * ∫ x in unitCube n, G x := by
    rw [genBeukersIntegral_def]
    change ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
      (∫ x in unitCube n,
        (Real.log (∏ i : Fin n, x i)) ^ m * (∏ i : Fin n, x i ^ a i) / (1 - ∏ i : Fin n, x i)) = _
    simp_rw [hsign_eq]; rw [integral_const_mul]
    calc
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) * ((-1 : ℝ) ^ m * ∫ x in unitCube n, G x)
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((1 / (m.factorial : ℝ)) * ∫ x in unitCube n, G x) := by
          ring
      _ = (1 / (m.factorial : ℝ)) * ∫ x in unitCube n, G x := by rw [h1, one_mul]
  rw [hgen_eq]
  exact hhasSum.mul_left (1 / (m.factorial : ℝ))

/-- Integrability of the $n$-dimensional generalized Beukers integrand on $(0, 1)^n$ for every
dimension $n \ge 2$, log exponent $m \in \mathbb{N}$, and $a : \mathrm{Fin}\,n \to \mathbb{N}$. -/
theorem integrableOn_genBeukersIntegral {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (a : Fin n → ℕ) :
    IntegrableOn
      (fun x : Fin n → ℝ ↦
        (Real.log (∏ i : Fin n, x i)) ^ m * (∏ i : Fin n, x i ^ a i) / (1 - ∏ i : Fin n, x i))
      (Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)) MeasureTheory.volume :=
  (unitCube_tsum_monomial_log hn m a).1

/-- Multinomial series expansion of $I_m(a_1, \dots, a_n)$ for $n \ge 2$:
$I_m(a_1, \dots, a_n) = \sum_{k=0}^\infty \sum_{q_1 + \dots + q_n = m}
\prod_{i=1}^n \frac{1}{(1 + a_i + k)^{q_i + 1}}$. -/
theorem hasSum_genBeukersIntegral_multinomial {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (a : Fin n → ℕ) :
    HasSum (fun k : ℕ ↦
      ∑ q ∈ multiIndices n m, ∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ)) ^ (q i + 1))
      (genBeukersIntegral m a) := by
  refine (unitCube_tsum_monomial_log hn m a).2.congr_fun fun k ↦ ?_
  symm
  rw [(unitCube_monomial_log_engine n m (fun i ↦ a i + k)).2.2.1]
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← mul_assoc, one_div_mul_cancel hfac_ne, one_mul]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i _ ↦ by push_cast; ring_nf

/-- Infinite-sum form of `hasSum_genBeukersIntegral_multinomial` for $n \ge 2$. -/
theorem genBeukersIntegral_eq_tsum_multinomial {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (a : Fin n → ℕ) :
    genBeukersIntegral m a =
      ∑' k : ℕ, ∑ q ∈ multiIndices n m,
        ∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ)) ^ (q i + 1) :=
  (hasSum_genBeukersIntegral_multinomial hn m a).tsum_eq.symm

/-- Iterated-derivative series expansion of $I_m(a_1, \dots, a_n)$ for $n \ge 2$:
$I_m(a_1, \dots, a_n) = \sum_{k=0}^\infty \frac{(-1)^m}{m!}
\frac{\mathrm{d}^m}{\mathrm{d}t^m}\big|_{t=0} \prod_{i=1}^n \frac{1}{1 + a_i + k + t}$. -/
theorem hasSum_genBeukersIntegral_iteratedDeriv {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (a : Fin n → ℕ) :
    HasSum (fun k : ℕ ↦
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        iteratedDeriv m (fun t : ℝ ↦ ∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ) + t)) 0)
      (genBeukersIntegral m a) := by
  refine (unitCube_tsum_monomial_log hn m a).2.congr_fun fun k ↦ ?_
  symm
  rw [(unitCube_monomial_log_engine n m (fun i ↦ a i + k)).2.1]
  have hfn : (fun t : ℝ ↦ ∏ i : Fin n, 1 / (1 + ((a i + k : ℕ) : ℝ) + t)) =
      fun t : ℝ ↦ ∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ) + t) := by
    ext t; exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring_nf
  rw [hfn]; ring

/-- Infinite-sum form of `hasSum_genBeukersIntegral_iteratedDeriv` for $n \ge 2$. -/
theorem genBeukersIntegral_eq_tsum_iteratedDeriv {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (a : Fin n → ℕ) :
    genBeukersIntegral m a =
      ∑' k : ℕ, ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        iteratedDeriv m (fun t : ℝ ↦ ∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ) + t)) 0 :=
  (hasSum_genBeukersIntegral_iteratedDeriv hn m a).tsum_eq.symm

/-! ### Generating-Function Shifted Integral $A(t, a_1, \dots, a_n)$ for $t \ge 0$ -/

private lemma integrableOn_rpow_Ioo_zero_one {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun u : ℝ ↦ u ^ r) (Set.Ioo 0 1) := by
  rw [integrableOn_Ioo_zero_one_iff_comp_exp_neg]
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := r + 1)
    one_pos (by linarith)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, sub_self, Real.rpow_zero, one_mul]
  rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring

private lemma integral_rpow_Ioo_zero_one {r : ℝ} (hr : 0 ≤ r) :
    ∫ u in Set.Ioo (0 : ℝ) 1, u ^ r = 1 / (1 + r) := by
  rw [setIntegral_Ioo_zero_one_eq_comp_exp_neg]
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • (Real.exp (-t)) ^ r) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * Real.exp (-((1 + r) * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, sub_self, Real.rpow_zero, one_mul]
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos (by linarith)]; simp

private lemma unitCube_rpow_prod_integral (n : ℕ) {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) :
    IntegrableOn (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ r i) (unitCube n) volume ∧
    (∫ x in unitCube n, ∏ i : Fin n, x i ^ r i) = ∏ i : Fin n, 1 / (1 + r i) := by
  induction n with
  | zero =>
    have hcube : unitCube 0 = Set.univ := by ext x; simp [unitCube]
    exact ⟨by simp [hcube], by simp [volume_real_unitCube_zero]⟩
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hpre : e.symm ⁻¹' unitCube (n + 1) = Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n := by
      ext ⟨u, y⟩
      simp only [Set.mem_preimage, unitCube, Set.mem_pi, Set.mem_univ, forall_const,
        Set.mem_prod, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.forall_fin_succ
    have hih := ih (r := fun i ↦ r i.succ) (fun i ↦ hr i.succ)
    have hprod_int :
        IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ p.1 ^ r 0 * ∏ i : Fin n, p.2 i ^ r i.succ)
          (Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n) volume := by
      change Integrable _ ((volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n))
      rw [← Measure.prod_restrict]
      exact (integrableOn_rpow_Ioo_zero_one (hr 0)).mul_prod hih.1
    have hpoint (p : ℝ × (Fin n → ℝ)) :
        (∏ i : Fin (n + 1), (e.symm p i) ^ r i) = p.1 ^ r 0 * ∏ i : Fin n, p.2 i ^ r i.succ := by
      rcases p with ⟨u, y⟩
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    refine ⟨?_, ?_⟩
    · have hcomp : IntegrableOn ((fun x : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), x i ^ r i) ∘ e.symm)
          (e.symm ⁻¹' unitCube (n + 1)) volume := by
        rw [hpre]
        exact hprod_int.congr_fun (fun p _ ↦ (hpoint p).symm)
          (measurableSet_Ioo.prod (measurableSet_unitCube n))
      rwa [hmp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding] at hcomp
    · rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding _ (unitCube (n + 1)),
        hpre, setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_unitCube n))
          fun p _ ↦ hpoint p,
        show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
        setIntegral_prod_mul (fun u : ℝ ↦ u ^ r 0) (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i ^ r i.succ)
          (Set.Ioo 0 1) (unitCube n),
        integral_rpow_Ioo_zero_one (hr 0), hih.2, Fin.prod_univ_succ]

/-- Series expansion of $A(t, a_1, \dots, a_n)$ for $n \ge 2$ and $t \ge 0$:
$\int_{(0,1)^n} \frac{\prod_i x_i^{a_i + t}}{1 - \prod_i x_i}\,\mathrm{d}x =
\sum_{k=0}^\infty \prod_{i=1}^n \frac{1}{1 + a_i + k + t}$. -/
theorem hasSum_genBeukersShiftedIntegral {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (a : Fin n → ℕ) :
    HasSum (fun k : ℕ ↦ ∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ) + t))
      (genBeukersShiftedIntegral t a) := by
  let F : ℕ → (Fin n → ℝ) → ℝ := fun k x ↦ ∏ i : Fin n, x i ^ ((a i : ℝ) + (k : ℝ) + t)
  have hF_nn (k : ℕ) (x : Fin n → ℝ) (hx : x ∈ unitCube n) : 0 ≤ F k x :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i trivial).1.le _
  have hF_int (k : ℕ) : IntegrableOn (F k) (unitCube n) volume :=
    (unitCube_rpow_prod_integral n (fun i ↦ by positivity : ∀ i, 0 ≤ (a i : ℝ) + (k : ℝ) + t)).1
  have hF_val (k : ℕ) :
      ∫ x in unitCube n, F k x = ∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ) + t) := by
    simpa [F, add_assoc] using (unitCube_rpow_prod_integral n
      (fun i ↦ by positivity : ∀ i, 0 ≤ (a i : ℝ) + (k : ℝ) + t)).2
  have hpoint (x : Fin n → ℝ) (hx : x ∈ unitCube n) :
      HasSum (fun k : ℕ ↦ F k x)
        ((∏ i : Fin n, x i ^ ((a i : ℝ) + t)) / (1 - ∏ i : Fin n, x i)) := by
    obtain ⟨hp0, hp1⟩ := prod_unitCube_pos_lt_one (by omega) hx
    have hgeom := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left
      (∏ i : Fin n, x i ^ ((a i : ℝ) + t))
    rw [← div_eq_mul_inv] at hgeom
    refine hgeom.congr_fun fun k ↦ ?_
    dsimp [F]; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast (x i) k, ← Real.rpow_add (hx i trivial).1]; congr 1; ring
  have hsum : Summable (fun k : ℕ ↦ ∫ x in unitCube n, F k x) := by
    simp_rw [hF_val]
    refine Summable.of_nonneg_of_le (fun k ↦ Finset.prod_nonneg fun i _ ↦ by positivity)
      (fun k ↦ ?_) (Harmonic.summable_one_div_nat_add_one_pow (by decide : 2 ≤ 2))
    refine (Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_).trans
      (prod_one_div_le_inv_sq hn a k)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h := (integrableOn_and_hasSum_of_nonneg (measurableSet_unitCube n)
    (Measurable.aestronglyMeasurable (by fun_prop)) (fun _ ↦ by fun_prop) hF_nn hF_int hpoint
    hsum).2
  simp_rw [hF_val] at h
  exact h

/-- Infinite-sum form of `hasSum_genBeukersShiftedIntegral` for $n \ge 2$ and $t \ge 0$. -/
theorem genBeukersShiftedIntegral_eq_tsum {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (a : Fin n → ℕ) :
    genBeukersShiftedIntegral t a =
      ∑' k : ℕ, ∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ) + t) :=
  (hasSum_genBeukersShiftedIntegral hn ht a).tsum_eq.symm

/-! ### Two-Variable Generalized Beukers Integral ($n = 2$) -/

/-- Two-variable generalized Beukers integral
$I_m(a, b) = \frac{(-1)^m}{m!} \int_{(0,1)^2}
\frac{\log^m(x y)\, x^a y^b}{1 - x y}\,\mathrm{d}x\,\mathrm{d}y$
for nonnegative integers $m, a, b \in \mathbb{N}$. -/
noncomputable def beukersIntegral2 (m a b : ℕ) : ℝ :=
  ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      (Real.log (p.1 * p.2)) ^ m * p.1 ^ a * p.2 ^ b / (1 - p.1 * p.2)

/-- Definitional unfolding of `beukersIntegral2`. -/
theorem beukersIntegral2_def (m a b : ℕ) :
    beukersIntegral2 m a b =
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          (Real.log (p.1 * p.2)) ^ m * p.1 ^ a * p.2 ^ b / (1 - p.1 * p.2) := by rfl

private lemma finTwoArrow_preimage_Ioo_prod :
    MeasurableEquiv.finTwoArrow ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
  ext x; simp [MeasurableEquiv.finTwoArrow, Fin.forall_fin_two]

/-- The two-variable Beukers integral on $(0, 1) \times (0, 1)$ coincides with the $n = 2$
specialization `genBeukersIntegral m ![a, b]` on $(0, 1)^{\mathrm{Fin}\,2}$. -/
theorem beukersIntegral2_eq_genBeukersIntegral (m a b : ℕ) :
    beukersIntegral2 m a b = genBeukersIntegral m ![a, b] := by
  rw [beukersIntegral2_def, genBeukersIntegral_def]; congr 1
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    volume_preserving_finTwoArrow ℝ
  rw [← hmp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding _
    (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1), finTwoArrow_preimage_Ioo_prod]
  refine setIntegral_congr_fun (measurableSet_unitCube 2) fun x _ ↦ ?_
  simp [MeasurableEquiv.finTwoArrow, Fin.prod_univ_two, mul_assoc]

/-- Integrability of the two-variable Beukers integrand on $(0, 1)^2$ for all
$m, a, b \in \mathbb{N}$. -/
theorem integrableOn_beukersIntegral2 (m a b : ℕ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ (Real.log (p.1 * p.2)) ^ m * p.1 ^ a * p.2 ^ b / (1 - p.1 * p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) MeasureTheory.volume := by
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    volume_preserving_finTwoArrow ℝ
  rw [← hmp.integrableOn_comp_preimage MeasurableEquiv.finTwoArrow.measurableEmbedding,
    finTwoArrow_preimage_Ioo_prod]
  refine (integrableOn_genBeukersIntegral (by decide : 2 ≤ 2) m ![a, b]).congr_fun (fun x _ ↦ ?_)
    (measurableSet_unitCube 2)
  simp [MeasurableEquiv.finTwoArrow, Fin.prod_univ_two, mul_assoc]

/-- Symmetry of the two-variable Beukers integral: $I_m(a, b) = I_m(b, a)$. -/
theorem beukersIntegral2_comm (m a b : ℕ) :
    beukersIntegral2 m a b = beukersIntegral2 m b a := by
  rw [beukersIntegral2_eq_genBeukersIntegral, beukersIntegral2_eq_genBeukersIntegral]
  have hswap : (![b, a] : Fin 2 → ℕ) = ![a, b] ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [hswap, genBeukersIntegral_perm]

/-- Off-diagonal evaluation of $I_m(a, b)$: for $a < b$,
$I_m(a, b) = \frac{H_{m+1}(b) - H_{m+1}(a)}{b - a}$. -/
theorem beukersIntegral2_of_lt (m : ℕ) {a b : ℕ} (hab : a < b) :
    beukersIntegral2 m a b =
      (Harmonic.genHarmonic b ((m + 1 : ℕ) : ℝ) -
        Harmonic.genHarmonic a ((m + 1 : ℕ) : ℝ)) / ((b : ℝ) - (a : ℝ)) := by
  rw [beukersIntegral2_eq_genBeukersIntegral]
  have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hseries := hasSum_genBeukersIntegral_iteratedDeriv (by decide : 2 ≤ 2) m ![a, b]
  have hterm (k : ℕ) :
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          iteratedDeriv m (fun t : ℝ ↦ ∏ i : Fin 2, 1 / (1 + (![a, b] i : ℝ) + (k : ℝ) + t)) 0 =
        (1 / ((b : ℝ) - (a : ℝ))) *
          (1 / ((a : ℝ) + 1 + (k : ℝ)) ^ (m + 1) - 1 / ((b : ℝ) + 1 + (k : ℝ)) ^ (m + 1)) := by
    let fa : ℝ → ℝ := fun t ↦ 1 / ((a : ℝ) + 1 + (k : ℝ) + t)
    let fb : ℝ → ℝ := fun t ↦ 1 / ((b : ℝ) + 1 + (k : ℝ) + t)
    have hpfd : (fun t : ℝ ↦ ∏ i : Fin 2, 1 / (1 + (![a, b] i : ℝ) + (k : ℝ) + t)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ (1 / ((b : ℝ) - (a : ℝ))) * (fa t - fb t) := by
      filter_upwards [isOpen_Ioi.mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0)] with t (ht : -1 < t)
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fa, fb]
      have ha_pos : 0 < (a : ℝ) + 1 + (k : ℝ) + t := by
        linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) k]
      have hb_pos : 0 < (b : ℝ) + 1 + (k : ℝ) + t := by
        linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) k]
      have h1a : 1 + (a : ℝ) + (k : ℝ) + t = (a : ℝ) + 1 + (k : ℝ) + t := by ring
      have h1b : 1 + (b : ℝ) + (k : ℝ) + t = (b : ℝ) + 1 + (k : ℝ) + t := by ring
      rw [h1a, h1b]; field_simp [hba_pos.ne', ha_pos.ne', hb_pos.ne']; ring
    have hfa_cd : ContDiffAt ℝ (m : WithTop ℕ∞) fa 0 :=
      contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (by dsimp [fa]; positivity)
    have hfb_cd : ContDiffAt ℝ (m : WithTop ℕ∞) fb 0 :=
      contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (by dsimp [fb]; positivity)
    rw [hpfd.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
      show (fun t ↦ fa t - fb t) = fa - fb from rfl, iteratedDeriv_sub hfa_cd hfb_cd]
    have hda : iteratedDeriv m fa 0 =
        (-1 : ℝ) ^ m * (m.factorial : ℝ) / ((a : ℝ) + 1 + (k : ℝ)) ^ (m + 1) := by
      simpa [fa] using iteratedDeriv_one_div_add_pow m 0
        (c := (a : ℝ) + 1 + (k : ℝ)) (t := 0) (by positivity)
    have hdb : iteratedDeriv m fb 0 =
        (-1 : ℝ) ^ m * (m.factorial : ℝ) / ((b : ℝ) + 1 + (k : ℝ)) ^ (m + 1) := by
      simpa [fb] using iteratedDeriv_one_div_add_pow m 0
        (c := (b : ℝ) + 1 + (k : ℝ)) (t := 0) (by positivity)
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [hda, hdb]
    calc
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ((1 / ((b : ℝ) - (a : ℝ))) *
            ((-1 : ℝ) ^ m * (m.factorial : ℝ) / ((a : ℝ) + 1 + (k : ℝ)) ^ (m + 1) -
              (-1 : ℝ) ^ m * (m.factorial : ℝ) / ((b : ℝ) + 1 + (k : ℝ)) ^ (m + 1)))
        = (((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((m.factorial : ℝ) / (m.factorial : ℝ))) *
            ((1 / ((b : ℝ) - (a : ℝ))) *
              (1 / ((a : ℝ) + 1 + (k : ℝ)) ^ (m + 1) -
                1 / ((b : ℝ) + 1 + (k : ℝ)) ^ (m + 1))) := by ring
      _ = _ := by rw [hsign, div_self hfac_ne, one_mul, one_mul]
  have htel := (hasSum_one_div_add_pow_sub (s := m + 1) (by omega) hab.le).mul_left
    (1 / ((b : ℝ) - (a : ℝ)))
  rw [one_div_mul_eq_div] at htel
  exact hseries.unique (htel.congr_fun hterm)

/-- Diagonal evaluation of $I_m(a, a)$:
$I_m(a, a) = (m + 1)\,\zeta(m + 2, a + 1)$. -/
theorem beukersIntegral2_diag (m a : ℕ) :
    beukersIntegral2 m a a = ((m : ℝ) + 1) * realHurwitzZeta (m + 2) ((a : ℝ) + 1) := by
  rw [beukersIntegral2_eq_genBeukersIntegral]
  have hseries := hasSum_genBeukersIntegral_iteratedDeriv (by decide : 2 ≤ 2) m ![a, a]
  have hterm (k : ℕ) :
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          iteratedDeriv m (fun t : ℝ ↦ ∏ i : Fin 2, 1 / (1 + (![a, a] i : ℝ) + (k : ℝ) + t)) 0 =
        ((m : ℝ) + 1) * (1 / ((k : ℝ) + ((a : ℝ) + 1)) ^ (m + 2)) := by
    have hfn : (fun t : ℝ ↦ ∏ i : Fin 2, 1 / (1 + (![a, a] i : ℝ) + (k : ℝ) + t)) =
        fun t : ℝ ↦ 1 / (((k : ℝ) + ((a : ℝ) + 1)) + t) ^ 2 := by
      ext t; rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [one_div_mul_one_div, ← sq]; congr 2; ring
    rw [hfn, iteratedDeriv_one_div_add_pow m 1 (c := (k : ℝ) + ((a : ℝ) + 1)) (t := 0)
      (by positivity), add_zero, Nat.choose_succ_self_right]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    push_cast
    calc
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ((-1 : ℝ) ^ m * (m.factorial : ℝ) * ((m : ℝ) + 1) /
            ((k : ℝ) + ((a : ℝ) + 1)) ^ (m + 2))
        = (((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((m.factorial : ℝ) / (m.factorial : ℝ))) *
            (((m : ℝ) + 1) * (1 / ((k : ℝ) + ((a : ℝ) + 1)) ^ (m + 2))) := by ring
      _ = ((m : ℝ) + 1) * (1 / ((k : ℝ) + ((a : ℝ) + 1)) ^ (m + 2)) := by
          rw [hsign, div_self hfac_ne, one_mul, one_mul]
  have hz := (hasSum_realHurwitzZeta (s := m + 2) (by omega)
    (by positivity : (0 : ℝ) < (a : ℝ) + 1)).mul_left ((m : ℝ) + 1)
  exact hseries.unique (hz.congr_fun hterm)

/-- Closed-form evaluation of the two-variable Beukers integral $I_m(a, b)$ for $a \le b$:
$\frac{H_{m+1}(b) - H_{m+1}(a)}{b - a}$ when $a < b$, and $(m + 1)\,\zeta(m + 2, a + 1)$ when
$a = b$. -/
theorem beukersIntegral2_eq (m : ℕ) {a b : ℕ} (hab : a ≤ b) :
    beukersIntegral2 m a b =
      if a < b then
        (Harmonic.genHarmonic b ((m + 1 : ℕ) : ℝ) -
          Harmonic.genHarmonic a ((m + 1 : ℕ) : ℝ)) / ((b : ℝ) - (a : ℝ))
      else
        ((m : ℝ) + 1) * realHurwitzZeta (m + 2) ((a : ℝ) + 1) := by
  split_ifs with hlt
  · exact beukersIntegral2_of_lt m hlt
  · obtain rfl : a = b := by omega
    exact beukersIntegral2_diag m a

/-! ### One-Variable Hurwitz Zeta Integral ($n = 1$) -/

/-- One-variable Beukers–Hurwitz integral
$I_m(a) = \frac{(-1)^m}{m!} \int_0^1 \frac{\log^m(x)\,x^a}{1 - x}\,\mathrm{d}x$
for $m, a \in \mathbb{N}$. -/
noncomputable def beukersIntegral1 (m a : ℕ) : ℝ :=
  ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
    ∫ x in Set.Ioo (0 : ℝ) 1, (Real.log x) ^ m * x ^ a / (1 - x)

/-- Definitional unfolding of `beukersIntegral1`. -/
theorem beukersIntegral1_def (m a : ℕ) :
    beukersIntegral1 m a =
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        ∫ x in Set.Ioo (0 : ℝ) 1, (Real.log x) ^ m * x ^ a / (1 - x) := by rfl

/-- Finite geometric partial-sum integral identity on $(0, 1)$:
$\int_0^1 \frac{\log^m(x)\,x^a (1 - x^N)}{1 - x}\,\mathrm{d}x =
\sum_{k=0}^{N-1} \frac{(-1)^m m!}{(a + 1 + k)^{m + 1}}$. -/
theorem integral_log_pow_mul_one_sub_pow_div (m a N : ℕ) :
    (∫ x in Set.Ioo (0 : ℝ) 1, (Real.log x) ^ m * x ^ a * (1 - x ^ N) / (1 - x)) =
      ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ m * (m.factorial : ℝ) / ((a : ℝ) + 1 + (k : ℝ)) ^ (m + 1) := by
  have hpoint : (∫ x in Set.Ioo (0 : ℝ) 1, (Real.log x) ^ m * x ^ a * (1 - x ^ N) / (1 - x)) =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ m * ((-Real.log x) ^ m * x ^ (a + k)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hgeom : (1 - x ^ N) / (1 - x) = ∑ k ∈ Finset.range N, x ^ k := by
      rw [div_eq_iff (sub_ne_zero.mpr hx.2.ne')]
      simpa [sub_eq_neg_add, mul_comm] using (geom_sum_mul_neg x N).symm
    rw [mul_div_assoc, hgeom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlog : (Real.log x) ^ m = (-1 : ℝ) ^ m * (-Real.log x) ^ m := by
      rw [← mul_pow, neg_one_mul, neg_neg]
    rw [hlog, pow_add]; ring
  rw [hpoint, integral_finsetSum (Finset.range N) fun k _ ↦
    (integrableOn_neg_log_pow_mul_pow m (a + k)).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_neg_log_pow_mul_pow]; push_cast; ring_nf

/-- Integrability of $\frac{\log^m(x)\,x^a}{1 - x}$ on $(0, 1)$ for $m \ge 1$ and
$a \in \mathbb{N}$. -/
theorem integrableOn_beukersIntegral1 {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (Real.log x) ^ m * x ^ a / (1 - x)) (Set.Ioo (0 : ℝ) 1) volume := by
  rw [integrableOn_Ioo_zero_one_iff_comp_exp_neg]
  have hbase : IntegrableOn
      (fun t : ℝ ↦ (-1 : ℝ) ^ m * (t ^ m * Real.exp (-((a : ℝ) + 1) * t) / (1 - Real.exp (-t))))
      (Set.Ioi 0) volume :=
    (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hm
      (by positivity : (0 : ℝ) < (a : ℝ) + 1)).const_mul ((-1 : ℝ) ^ m)
  refine hbase.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, Real.log_exp, ← Real.exp_nat_mul]
  have htpow : (-t) ^ m = (-1 : ℝ) ^ m * t ^ m := by rw [← mul_pow, neg_one_mul]
  have hexp : Real.exp (-t) * Real.exp ((a : ℝ) * -t) = Real.exp (-((a : ℝ) + 1) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [htpow, ← hexp]; ring

/-- Complex parameter unit-interval Hurwitz integral identity: for integer $m \ge 1$ and
$a \in \mathbb{C}$ with $\mathrm{Re}(a) > -1$,
$\frac{1}{m!} \int_0^1 \frac{(-\log x)^m x^a}{1 - x}\,\mathrm{d}x = \zeta(m + 1, a + 1)$. -/
theorem complex_beukersIntegral1_eq_hurwitzZetaNat {m : ℕ} (hm : 1 ≤ m) {a : ℂ}
    (ha : -1 < a.re) :
    (1 / (m.factorial : ℂ)) *
        (∫ x in Set.Ioo (0 : ℝ) 1,
          ((-Real.log x : ℝ) : ℂ) ^ m * (x : ℂ) ^ a / (1 - (x : ℂ))) =
      SelbergClass.hurwitzZetaNat (m + 1) (a + 1) := by
  have ha1 : 0 < (a + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  rw [setIntegral_Ioo_zero_one_eq_comp_exp_neg]
  have hcongr :
      (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-t) • (((-Real.log (Real.exp (-t)) : ℝ) : ℂ) ^ m *
          ((Real.exp (-t) : ℝ) : ℂ) ^ a / (1 - ((Real.exp (-t) : ℝ) : ℂ)))) =
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ m * Complex.exp (-(a + 1) * (t : ℂ)) / (1 - Complex.exp (-(t : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hcpow : ((Real.exp (-t) : ℝ) : ℂ) ^ a = Complex.exp (-a * (t : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
        ← Complex.ofReal_log hexp_pos.le, Real.log_exp, Complex.ofReal_neg]
      congr 1; ring
    rw [Real.log_exp, neg_neg, hcpow, Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg]
    have hexp_mul : Complex.exp (-(t : ℂ)) * Complex.exp (-a * (t : ℂ)) =
        Complex.exp (-(a + 1) * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
    rw [← hexp_mul]; ring
  rw [hcongr, SelbergClass.integral_pow_mul_exp_div_one_sub_exp_Ioi hm ha1]
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← mul_assoc, one_div_mul_cancel hfac_ne, one_mul]

/-- Evaluation of the one-variable Beukers integral: for $m \ge 1$ and $a \in \mathbb{N}$,
$I_m(a) = \zeta(m + 1, a + 1)$. -/
theorem beukersIntegral1_eq_hurwitzZeta {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    beukersIntegral1 m a = realHurwitzZeta (m + 1) ((a : ℝ) + 1) := by
  apply Complex.ofReal_injective
  rw [cast_complex_realHurwitzZeta]
  have hc := complex_beukersIntegral1_eq_hurwitzZetaNat hm (a := (a : ℂ))
    (by simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) a])
  have hshift : ((a : ℂ) + 1) = (((a : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hshift] at hc
  rw [← hc, beukersIntegral1_def, Complex.ofReal_mul, ← integral_complex_ofReal]
  have h1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hint :
      (∫ x in Set.Ioo (0 : ℝ) 1, (((Real.log x) ^ m * x ^ a / (1 - x) : ℝ) : ℂ)) =
        (-1 : ℂ) ^ m *
          ∫ x in Set.Ioo (0 : ℝ) 1,
            ((-Real.log x : ℝ) : ℂ) ^ m * (x : ℂ) ^ (a : ℂ) / (1 - (x : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    have hlog : (Real.log x : ℂ) ^ m = (-1 : ℂ) ^ m * ((-Real.log x : ℝ) : ℂ) ^ m := by
      rw [Complex.ofReal_neg, ← mul_pow, neg_one_mul, neg_neg]
    rw [Complex.cpow_natCast, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one, hlog]
    ring
  rw [hint, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_natCast]
  calc
    ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
        ((-1 : ℂ) ^ m *
          ∫ x in Set.Ioo (0 : ℝ) 1,
            ((-Real.log x : ℝ) : ℂ) ^ m * (x : ℂ) ^ (a : ℂ) / (1 - (x : ℂ)))
      = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
          ((1 / (m.factorial : ℂ)) *
            ∫ x in Set.Ioo (0 : ℝ) 1,
              ((-Real.log x : ℝ) : ℂ) ^ m * (x : ℂ) ^ (a : ℂ) / (1 - (x : ℂ))) := by ring
    _ = (1 / (m.factorial : ℂ)) *
          ∫ x in Set.Ioo (0 : ℝ) 1,
            ((-Real.log x : ℝ) : ℂ) ^ m * (x : ℂ) ^ (a : ℂ) / (1 - (x : ℂ)) := by
          rw [h1, one_mul]

/-! ### Continuous Real-Parameter Hurwitz Integrals on $(0, \infty)$ and $(0, 1)$ -/

private lemma summable_one_div_add_rpow {s c : ℝ} (hs : 1 < s) (hc : 0 < c) :
    Summable (fun k : ℕ ↦ 1 / (c + (k : ℝ)) ^ s) := by
  let δ : ℝ := min c 1
  have hδ_pos : 0 < δ := lt_min hc zero_lt_one
  have hp : Summable (fun k : ℕ ↦ (1 / δ ^ s) * (1 / ((k : ℝ) + 1) ^ s)) := by
    have hshift : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ)) ^ s) :=
      ((Real.summable_nat_rpow_inv (p := s)).mpr hs).comp_injective (add_left_injective 1) |>.congr
        fun k ↦ by simp [one_div]
    exact (hshift.mul_left (1 / δ ^ s)).congr fun k ↦ by push_cast; rfl
  refine Summable.of_nonneg_of_le
    (fun k ↦ one_div_nonneg.mpr (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) s))
    (fun k ↦ ?_) hp
  have hle : δ * ((k : ℝ) + 1) ≤ c + (k : ℝ) := by
    have h1 : δ ≤ c := min_le_left c 1
    have h2 : δ * (k : ℝ) ≤ 1 * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right c 1) (Nat.cast_nonneg k)
    linarith
  rw [one_div_mul_one_div, ← Real.mul_rpow hδ_pos.le (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow (by positivity) hle (by linarith))

private lemma hurwitz_bose_einstein_engine {m a : ℝ} (hm : 0 < m) (ha : -1 < a) :
    IntegrableOn
      (fun t : ℝ ↦ t ^ m * Real.exp (-(a + 1) * t) / (1 - Real.exp (-t))) (Set.Ioi 0) volume ∧
    (1 / Real.Gamma (m + 1)) *
        (∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(a + 1) * t) / (1 - Real.exp (-t))) =
      ∑' k : ℕ, 1 / (a + 1 + (k : ℝ)) ^ (m + 1) := by
  let G : ℕ → ℝ → ℝ := fun k t ↦ t ^ m * Real.exp (-((a + 1 + (k : ℝ)) * t))
  have hG_nn (k : ℕ) (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) : 0 ≤ G k t := by
    have ht0 : 0 < t := ht; dsimp [G]; positivity
  have hG_int (k : ℕ) : IntegrableOn (G k) (Set.Ioi 0) volume := by
    have hr : 0 < a + 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := m + 1) (r := a + 1 + (k : ℝ))
      (by linarith) hr).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp [G]; rw [add_sub_cancel_right]
  have hG_val (k : ℕ) :
      ∫ t in Set.Ioi (0 : ℝ), G k t = Real.Gamma (m + 1) / (a + 1 + (k : ℝ)) ^ (m + 1) := by
    have hr : 0 < a + 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc : (∫ t in Set.Ioi (0 : ℝ), G k t) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((m + 1) - 1) * Real.exp (-((a + 1 + (k : ℝ)) * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [G]; rw [add_sub_cancel_right]
    rw [hc, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hr, one_div,
      Real.inv_rpow hr.le, mul_comm, ← div_eq_mul_inv]
  have hpoint (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      HasSum (fun k : ℕ ↦ G k t) (t ^ m * Real.exp (-(a + 1) * t) / (1 - Real.exp (-t))) := by
    have ht0 : 0 < t := ht
    have hg := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))).mul_left (t ^ m * Real.exp (-(a + 1) * t))
    rw [← div_eq_mul_inv] at hg
    refine hg.congr_fun fun k ↦ ?_
    dsimp [G]; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsum : Summable (fun k : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), G k t) := by
    simp_rw [hG_val]
    exact ((summable_one_div_add_rpow (by linarith : 1 < m + 1) (by linarith : 0 < a + 1)).mul_left
      (Real.Gamma (m + 1))).congr fun k ↦ mul_one_div _ _
  obtain ⟨hint_tot, hhasSum⟩ := integrableOn_and_hasSum_of_nonneg measurableSet_Ioi
    (Measurable.aestronglyMeasurable (by fun_prop)) (fun _ ↦ by fun_prop) hG_nn hG_int hpoint hsum
  simp_rw [hG_val] at hhasSum
  have hΓ_ne : Real.Gamma (m + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine ⟨hint_tot,
    (hhasSum.mul_left (1 / Real.Gamma (m + 1))).tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)⟩
  rw [div_eq_mul_one_div (Real.Gamma (m + 1)), ← mul_assoc, one_div_mul_cancel hΓ_ne, one_mul]

/-- Integrability of the real Bose–Einstein Hurwitz integrand
$\frac{t^m e^{-(a + 1) t}}{1 - e^{-t}}$ on $(0, \infty)$ for real $m > 0$ and $a > -1$. -/
theorem integrableOn_rpow_mul_exp_div_one_sub_exp_Ioi {m a : ℝ} (hm : 0 < m) (ha : -1 < a) :
    IntegrableOn
      (fun t : ℝ ↦ t ^ m * Real.exp (-(a + 1) * t) / (1 - Real.exp (-t))) (Set.Ioi 0) volume :=
  (hurwitz_bose_einstein_engine hm ha).1

/-- Continuous real-parameter Bose–Einstein integral representation of the Hurwitz zeta series on
$(0, \infty)$: for $m > 0$ and $a > -1$,
$\frac{1}{\Gamma(m + 1)} \int_0^\infty \frac{t^m e^{-(a + 1) t}}{1 - e^{-t}}\,\mathrm{d}t =
\sum_{k=0}^\infty \frac{1}{(a + 1 + k)^{m + 1}}$. -/
theorem hurwitz_integral_Ioi_eq_tsum {m a : ℝ} (hm : 0 < m) (ha : -1 < a) :
    (1 / Real.Gamma (m + 1)) *
        (∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(a + 1) * t) / (1 - Real.exp (-t))) =
      ∑' k : ℕ, 1 / (a + 1 + (k : ℝ)) ^ (m + 1) :=
  (hurwitz_bose_einstein_engine hm ha).2

/-- Integrability of $\frac{(-\log x)^m x^a}{1 - x}$ on $(0, 1)$ for real $m > 0$ and $a > -1$. -/
theorem integrableOn_neg_log_rpow_mul_rpow_div_one_sub {m a : ℝ} (hm : 0 < m) (ha : -1 < a) :
    IntegrableOn (fun x : ℝ ↦ (-Real.log x) ^ m * x ^ a / (1 - x)) (Set.Ioo 0 1) volume := by
  rw [integrableOn_Ioo_zero_one_iff_comp_exp_neg]
  refine (integrableOn_rpow_mul_exp_div_one_sub_exp_Ioi hm ha).congr_fun (fun t _ ↦ ?_)
    measurableSet_Ioi
  simp only [smul_eq_mul, Real.log_exp, neg_neg, ← Real.exp_mul]
  have hexp : Real.exp (-t) * Real.exp (-t * a) = Real.exp (-(a + 1) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hexp]; ring

/-- Change-of-variables identity $t = -\log x$ equating the unit-interval log-power Hurwitz
integral and the half-line Bose–Einstein Hurwitz integral for all real $m, a \in \mathbb{R}$:
$\frac{1}{\Gamma(m + 1)} \int_0^1 \frac{(-\log x)^m x^a}{1 - x}\,\mathrm{d}x =
\frac{1}{\Gamma(m + 1)} \int_0^\infty \frac{t^m e^{-(a + 1) t}}{1 - e^{-t}}\,\mathrm{d}t$. -/
theorem hurwitz_integral_Ioo_eq_integral_Ioi (m a : ℝ) :
    (1 / Real.Gamma (m + 1)) *
        (∫ x in Set.Ioo (0 : ℝ) 1, (-Real.log x) ^ m * x ^ a / (1 - x)) =
      (1 / Real.Gamma (m + 1)) *
        (∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(a + 1) * t) / (1 - Real.exp (-t))) := by
  congr 1
  rw [setIntegral_Ioo_zero_one_eq_comp_exp_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [smul_eq_mul, Real.log_exp, neg_neg, ← Real.exp_mul]
  have hexp : Real.exp (-t) * Real.exp (-t * a) = Real.exp (-(a + 1) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hexp]; ring

/-- Continuous real-parameter unit-interval integral representation of the Hurwitz zeta series:
for $m > 0$ and $a > -1$,
$\frac{1}{\Gamma(m + 1)} \int_0^1 \frac{(-\log x)^m x^a}{1 - x}\,\mathrm{d}x =
\sum_{k=0}^\infty \frac{1}{(a + 1 + k)^{m + 1}}$. -/
theorem hurwitz_integral_Ioo_eq_tsum {m a : ℝ} (hm : 0 < m) (ha : -1 < a) :
    (1 / Real.Gamma (m + 1)) *
        (∫ x in Set.Ioo (0 : ℝ) 1, (-Real.log x) ^ m * x ^ a / (1 - x)) =
      ∑' k : ℕ, 1 / (a + 1 + (k : ℝ)) ^ (m + 1) := by
  rw [hurwitz_integral_Ioo_eq_integral_Ioi, hurwitz_integral_Ioi_eq_tsum hm ha]

end Papers.arxiv_2101_11396
