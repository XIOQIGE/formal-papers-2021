module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hacène Belbachir, Yahia Djemmada, and Slimane Hadj-Brahim, "Unified Bernoulli-Euler polynomials of
Apostol type", arXiv:2102.00137 (v1), https://arxiv.org/abs/2102.00137. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_00137.Defs

/-!
# Basic Properties and Generating Series for Unified Apostol–Bernoulli–Euler Polynomials

This module establishes the algebraic, functorial, Appell, and complex/real analytic generating
series properties of the unified Apostol–Bernoulli–Euler numbers $\mathfrak{V}_n(\lambda; \mu)$
and polynomials $\mathfrak{V}_n(x; \lambda; \mu)$ from Belbachir, Djemmada, and Hadj-Brahim,
*Unified Bernoulli-Euler polynomials of Apostol type* (`arXiv:2102.00137v1`), using standard Lean
axioms.

## Main declarations

- Number-series identities and specializations: `unifiedApostolNumberSeries_one_two`,
  `unifiedApostolNumberSeries_of_ne`, `unifiedApostolNumberSeries_two_right`,
  `unifiedApostolNumberSeries_zero_right`, `mul_unifiedApostolNumberSeries`,
  `constantCoeff_unifiedApostolNumberSeries`.
- Unified numbers and polynomials: `unifiedApostolNumber_one_two`,
  `unifiedApostolNumber_two_right`, `unifiedApostolNumber_zero_right`,
  `unifiedApostolNumber_zero`, `eval_unifiedApostol`, `eval_unifiedApostol_zero`,
  `unifiedApostol_two_right`, `unifiedApostol_one_two`, `unifiedApostol_zero_right`,
  `unifiedApostol_one_zero`.
- Formal generating series: `unifiedApostolPoly_eq_numberSeries_mul_rescale_exp`,
  `mul_unifiedApostolPoly`, `eq_unifiedApostolPoly_of_mul_eq`, `unifiedApostolPoly_two_right`,
  `unifiedApostolPoly_zero_right`.
- Functoriality and real specializations: `map_unifiedApostolNumberSeries`,
  `map_unifiedApostolNumber`, `map_unifiedApostol`, `unifiedApostolFun_zero_arg`,
  `unifiedApostolFun_two_right`, `unifiedApostolFun_one_two`, `unifiedApostolFun_zero_right`,
  `unifiedApostolFun_one_zero`, `ofReal_unifiedApostolFun`.
- Appell addition, explicit binomial formula, and inversion identity: `unifiedApostol_add`,
  `unifiedApostolFun_add`, `unifiedApostolFun_eq_sum`, `unifiedApostolNumber_eq_sum_eval`,
  `unifiedApostolFun_zero_eq_sum`.
- Analytic generating kernels and convergent generating series:
  `unifiedApostolGenKernel_two_right`, `unifiedApostolGenKernel_zero_right`,
  `hasSum_unifiedApostol_of_poleFree`, `hasSum_unifiedApostolFun_of_pos`,
  `hasSum_unifiedApostolFun_one_zero`, `hasSum_unifiedApostolFun_one_two`,
  `hasSum_unifiedApostolFun_two_right`, `hasSum_unifiedApostolFun_zero_right`.
-/

public section

namespace Papers.arxiv_2102_00137

open Finset Polynomial

/-! ### Private Algebraic Helpers -/

section Helpers

variable {K : Type*} [Field K] [CharZero K]

private lemma choose_eq_fac_div {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : K) = (n.factorial : K) / ((k.factorial : K) * ((n - k).factorial : K)) := by
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hk_ne, hnk_ne]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma coeff_egf_mul_rescale_exp (a : ℕ → K) (x : K) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.mk (fun k ↦ (k.factorial : K)⁻¹ * a k) *
          PowerSeries.rescale x (PowerSeries.exp K)) =
      (n.factorial : K)⁻¹ * ∑ k ∈ range (n + 1), (n.choose k : K) * a k * x ^ (n - k) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    one_div, map_inv₀, map_natCast]
  rw [choose_eq_fac_div (K := K) hk]
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hn_ne, hk_ne, hnk_ne]

private lemma C_mul_exp_add_C_ne_zero {lam mu : K}
    (h : lam ≠ mu - 1 ∨ (lam = 1 ∧ mu = 2)) :
    PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu) ≠ 0 := by
  intro hz
  rcases h with hne | ⟨rfl, rfl⟩
  · have h0 := congr_arg PowerSeries.constantCoeff hz
    simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
      mul_one, map_zero] at h0
    exact hne (by linear_combination h0)
  · have h1 := congr_arg (PowerSeries.coeff 1) hz
    rw [map_one, one_mul, map_add, PowerSeries.coeff_exp, PowerSeries.coeff_C] at h1
    norm_num at h1

private lemma denom_constantCoeff_ne_zero {lam mu : K} (hne : lam ≠ mu - 1) :
    PowerSeries.constantCoeff (PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu)) ≠
      0 := by
  simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp, mul_one]
  intro h0
  exact hne (by linear_combination h0)

end Helpers

/-! ### Number-Series Identities -/

section NumberSeries

variable {K : Type*} [Field K] [CharZero K]

/-- At $\lambda = 1, \mu = 2$, `unifiedApostolNumberSeries` agrees with
`bernoulliPowerSeries K`. -/
@[grind =]
theorem unifiedApostolNumberSeries_one_two :
    unifiedApostolNumberSeries (1 : K) 2 = bernoulliPowerSeries K := by
  rw [unifiedApostolNumberSeries_def]
  split_ifs with h12
  · rfl
  · exact absurd ⟨rfl, rfl⟩ h12

/-- Away from $(\lambda, \mu) = (1, 2)$, `unifiedApostolNumberSeries lam mu` equals
$(2 - \mu + \frac{\mu}{2} X) (\lambda \exp(X) + (1 - \mu))^{-1}$. -/
theorem unifiedApostolNumberSeries_of_ne {lam mu : K} (h : ¬ (lam = 1 ∧ mu = 2)) :
    unifiedApostolNumberSeries lam mu =
      (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) *
        (PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu))⁻¹ := by
  rw [unifiedApostolNumberSeries_def]
  split_ifs
  rfl

/-- At $\mu = 2$, `unifiedApostolNumberSeries lam 2` equals
`PowerSeries.apostolBernoulliNumberSeries lam`. -/
@[simp, grind =]
theorem unifiedApostolNumberSeries_two_right (lam : K) :
    unifiedApostolNumberSeries lam 2 = PowerSeries.apostolBernoulliNumberSeries lam := by
  by_cases hlam : lam = 1
  · subst hlam
    rw [unifiedApostolNumberSeries_one_two, PowerSeries.apostolBernoulliNumberSeries_one]
  · have hne : ¬ (lam = 1 ∧ (2 : K) = 2) := fun h ↦ hlam h.1
    rw [unifiedApostolNumberSeries_of_ne hne,
      PowerSeries.apostolBernoulliNumberSeries_of_ne_one hlam]
    have hnum : PowerSeries.C (2 - (2 : K)) + PowerSeries.C ((2 : K) / 2) * PowerSeries.X =
        PowerSeries.X := by
      rw [sub_self, map_zero, zero_add, div_self two_ne_zero, map_one, one_mul]
    have hden : PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - (2 : K)) =
        PowerSeries.C lam * PowerSeries.exp K - 1 := by
      have h12 : (1 - (2 : K)) = -1 := by norm_num
      rw [h12, map_neg, map_one, ← sub_eq_add_neg]
    rw [hnum, hden]

/-- At $\mu = 0$, `unifiedApostolNumberSeries lam 0` equals
`PowerSeries.apostolEulerNumberSeries lam`. -/
@[simp, grind =]
theorem unifiedApostolNumberSeries_zero_right (lam : K) :
    unifiedApostolNumberSeries lam 0 = PowerSeries.apostolEulerNumberSeries lam := by
  have h02 : (0 : K) ≠ 2 := by norm_num
  have hne : ¬ (lam = 1 ∧ (0 : K) = 2) := fun h ↦ h02 h.2
  rw [unifiedApostolNumberSeries_of_ne hne, PowerSeries.apostolEulerNumberSeries_def]
  simp only [sub_zero, zero_div, map_zero, zero_mul, add_zero, map_ofNat, map_one]

/-- Functional equation of `unifiedApostolNumberSeries`:
$(\lambda \exp(X) + (1 - \mu)) \cdot \mathcal{V}(\lambda; \mu; X) = (2 - \mu) + \frac{\mu}{2} X$
whenever $\lambda \ne \mu - 1$ or $(\lambda, \mu) = (1, 2)$. -/
theorem mul_unifiedApostolNumberSeries {lam mu : K}
    (h : lam ≠ mu - 1 ∨ (lam = 1 ∧ mu = 2)) :
    (PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu)) *
        unifiedApostolNumberSeries lam mu =
      PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X := by
  rcases h with hne | ⟨rfl, rfl⟩
  · by_cases h12 : lam = 1 ∧ mu = 2
    · exact absurd (by rw [h12.1, h12.2]; norm_num : lam = mu - 1) hne
    · rw [unifiedApostolNumberSeries_of_ne h12, mul_left_comm,
        PowerSeries.mul_inv_cancel _ (denom_constantCoeff_ne_zero hne), mul_one]
  · rw [unifiedApostolNumberSeries_one_two, map_one, one_mul,
      show (1 - (2 : K)) = -1 by norm_num, map_neg, map_one, ← sub_eq_add_neg,
      sub_self, map_zero, zero_add, div_self two_ne_zero, map_one, one_mul, mul_comm,
      bernoulliPowerSeries_mul_exp_sub_one]

/-- Constant term of `unifiedApostolNumberSeries lam mu` when $\lambda \ne \mu - 1$ or
$(\lambda, \mu) = (1, 2)$. -/
theorem constantCoeff_unifiedApostolNumberSeries {lam mu : K}
    (h : lam ≠ mu - 1 ∨ (lam = 1 ∧ mu = 2)) :
    PowerSeries.constantCoeff (unifiedApostolNumberSeries lam mu) =
      @ite _ (lam = 1 ∧ mu = 2) (Classical.propDecidable _) 1 ((2 - mu) / (lam + 1 - mu)) := by
  by_cases h12 : lam = 1 ∧ mu = 2
  · rw [h12.1, h12.2, unifiedApostolNumberSeries_one_two]
    split_ifs with h12'
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries,
        PowerSeries.coeff_mk, _root_.bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        map_one]
    · exact absurd ⟨rfl, rfl⟩ h12'
  · have hne : lam ≠ mu - 1 := h.resolve_right h12
    have hmul := congr_arg PowerSeries.constantCoeff
      (mul_unifiedApostolNumberSeries (Or.inl hne))
    simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
      PowerSeries.constantCoeff_X, mul_one, mul_zero, add_zero] at hmul
    split_ifs
    have hden : lam + (1 - mu) ≠ 0 := fun hz ↦ hne (by linear_combination hz)
    rw [add_sub_assoc, eq_div_iff hden]
    linear_combination hmul

end NumberSeries

/-! ### Unified Numbers, Polynomials, and Formal Generating Series -/

section NumbersAndPolys

variable {K : Type*} [Field K] [CharZero K]

/-- At $\lambda = 1, \mu = 2$, `unifiedApostolNumber` recovers the Bernoulli numbers $B_n$. -/
@[grind =]
theorem unifiedApostolNumber_one_two (n : ℕ) :
    unifiedApostolNumber (1 : K) 2 n = algebraMap ℚ K (_root_.bernoulli n) := by
  rw [unifiedApostolNumber_def, unifiedApostolNumberSeries_one_two,
    bernoulliPowerSeries, PowerSeries.coeff_mk, map_div₀, map_natCast]
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_div_cancel₀ _ hfac

/-- At $\mu = 2$, `unifiedApostolNumber lam 2 n` equals `apostolBernoulliNumber lam n`. -/
@[simp, grind =]
theorem unifiedApostolNumber_two_right (lam : K) (n : ℕ) :
    unifiedApostolNumber lam 2 n = apostolBernoulliNumber lam n := by
  rw [unifiedApostolNumber_def, unifiedApostolNumberSeries_two_right,
    apostolBernoulliNumber_def]

/-- At $\mu = 0$, `unifiedApostolNumber lam 0 n` equals `apostolEulerNumber lam n`. -/
@[simp, grind =]
theorem unifiedApostolNumber_zero_right (lam : K) (n : ℕ) :
    unifiedApostolNumber lam 0 n = apostolEulerNumber lam n := by
  rw [unifiedApostolNumber_def, unifiedApostolNumberSeries_zero_right,
    apostolEulerNumber_def]

/-- The $0$-th unified Apostol number for $\lambda \ne \mu - 1$ is
$\frac{2 - \mu}{\lambda + 1 - \mu}$. -/
theorem unifiedApostolNumber_zero {lam mu : K} (hne : lam ≠ mu - 1) :
    unifiedApostolNumber lam mu 0 = (2 - mu) / (lam + 1 - mu) := by
  rw [unifiedApostolNumber_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_unifiedApostolNumberSeries (Or.inl hne)]
  split_ifs with h12
  · exact absurd (by rw [h12.1, h12.2]; norm_num : lam = mu - 1) hne
  · rfl

/-- Evaluating `unifiedApostol lam mu n` at $x \in K$ as a binomial sum. -/
theorem eval_unifiedApostol (lam mu : K) (n : ℕ) (x : K) :
    (unifiedApostol lam mu n).eval x =
      ∑ k ∈ range (n + 1), (n.choose k : K) * unifiedApostolNumber lam mu k * x ^ (n - k) := by
  rw [unifiedApostol_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_monomial]

/-- Evaluating `unifiedApostol lam mu n` at $0$ recovers $\mathfrak{V}_n(\lambda; \mu)$. -/
@[simp, grind =]
theorem eval_unifiedApostol_zero (lam mu : K) (n : ℕ) :
    (unifiedApostol lam mu n).eval 0 = unifiedApostolNumber lam mu n := by
  rw [eval_unifiedApostol, sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, one_mul]
  have hz : ∑ k ∈ range n,
      (n.choose k : K) * unifiedApostolNumber lam mu k * (0 : K) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hk)), mul_zero]
  rw [hz, zero_add]

/-- At $\mu = 2$, `unifiedApostol lam 2 n` equals `Polynomial.apostolBernoulli lam n`. -/
@[simp, grind =]
theorem unifiedApostol_two_right (lam : K) (n : ℕ) :
    unifiedApostol lam 2 n = Polynomial.apostolBernoulli lam n := by
  rw [unifiedApostol_def, Polynomial.apostolBernoulli_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [unifiedApostolNumber_two_right]

/-- At $\lambda = 1, \mu = 2$, `unifiedApostol 1 2 n` equals the mapped Bernoulli polynomial
`Polynomial.bernoulli n`. -/
@[grind =]
theorem unifiedApostol_one_two (n : ℕ) :
    unifiedApostol (1 : K) 2 n = (Polynomial.bernoulli n).map (algebraMap ℚ K) := by
  rw [unifiedApostol_two_right, Polynomial.apostolBernoulli_one]

/-- At $\mu = 0$, `unifiedApostol lam 0 n` equals `Polynomial.apostolEuler lam n`. -/
@[simp, grind =]
theorem unifiedApostol_zero_right (lam : K) (n : ℕ) :
    unifiedApostol lam 0 n = Polynomial.apostolEuler lam n := by
  rw [unifiedApostol_def, Polynomial.apostolEuler_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [unifiedApostolNumber_zero_right]

/-- At $\lambda = 1, \mu = 0$, `unifiedApostol 1 0 n` equals the mapped Euler polynomial
`Polynomial.euler n`. -/
@[grind =]
theorem unifiedApostol_one_zero (n : ℕ) :
    unifiedApostol (1 : K) 0 n = (Polynomial.euler n).map (algebraMap ℚ K) := by
  rw [unifiedApostol_zero_right, Polynomial.apostolEuler_one]

/-- Exponential factorization of `unifiedApostolPoly`:
$\mathcal{V}(x; \lambda; \mu; X) = \mathcal{V}(\lambda; \mu; X) \exp(x X)$. -/
theorem unifiedApostolPoly_eq_numberSeries_mul_rescale_exp (lam mu x : K) :
    unifiedApostolPoly lam mu x =
      unifiedApostolNumberSeries lam mu * PowerSeries.rescale x (PowerSeries.exp K) := by
  have hnum : unifiedApostolNumberSeries lam mu =
      PowerSeries.mk fun k ↦ (k.factorial : K)⁻¹ * unifiedApostolNumber lam mu k := by
    ext k
    rw [PowerSeries.coeff_mk, unifiedApostolNumber_def]
    have hfac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [inv_mul_cancel_left₀ hfac]
  ext n
  rw [coeff_unifiedApostolPoly, hnum, coeff_egf_mul_rescale_exp, eval_unifiedApostol]

/-- Functional equation of `unifiedApostolPoly`:
$(\lambda \exp(X) + (1 - \mu)) \cdot \mathcal{V}(x; \lambda; \mu; X) =
\bigl(2 - \mu + \frac{\mu}{2} X\bigr) \exp(x X)$. -/
theorem mul_unifiedApostolPoly {lam mu : K} (h : lam ≠ mu - 1 ∨ (lam = 1 ∧ mu = 2)) (x : K) :
    (PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu)) *
        unifiedApostolPoly lam mu x =
      (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) *
        PowerSeries.rescale x (PowerSeries.exp K) := by
  rw [unifiedApostolPoly_eq_numberSeries_mul_rescale_exp, ← mul_assoc,
    mul_unifiedApostolNumberSeries h]

/-- Uniqueness characterization of `unifiedApostolPoly` from its functional equation. -/
theorem eq_unifiedApostolPoly_of_mul_eq {lam mu : K} (h : lam ≠ mu - 1 ∨ (lam = 1 ∧ mu = 2))
    {x : K} {F : PowerSeries K}
    (hF : (PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu)) * F =
      (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) *
        PowerSeries.rescale x (PowerSeries.exp K)) :
    F = unifiedApostolPoly lam mu x :=
  mul_left_cancel₀ (C_mul_exp_add_C_ne_zero h) (hF.trans (mul_unifiedApostolPoly h x).symm)

/-- At $\mu = 2$, `unifiedApostolPoly lam 2 x` agrees with `PowerSeries.apostolBernoulliPoly`. -/
@[simp, grind =]
theorem unifiedApostolPoly_two_right (lam x : K) :
    unifiedApostolPoly lam 2 x = PowerSeries.apostolBernoulliPoly lam x := by
  ext n
  simp

/-- At $\mu = 0$, `unifiedApostolPoly lam 0 x` agrees with `PowerSeries.apostolEulerPoly`. -/
@[simp, grind =]
theorem unifiedApostolPoly_zero_right (lam x : K) :
    unifiedApostolPoly lam 0 x = PowerSeries.apostolEulerPoly lam x := by
  ext n
  simp

end NumbersAndPolys

/-! ### Functoriality and Real Evaluation Specializations -/

section FunctorialAndReal

section Functorial

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

private lemma map_bernoulliPS (f : K →+* L) :
    PowerSeries.map f (bernoulliPowerSeries K) = bernoulliPowerSeries L := by
  ext n
  simp only [PowerSeries.coeff_map, bernoulliPowerSeries, PowerSeries.coeff_mk,
    RingHom.map_rat_algebraMap]

/-- Field homomorphisms preserve `unifiedApostolNumberSeries` when
$\lambda \ne \mu - 1$ or $(\lambda, \mu) = (1, 2)$. -/
theorem map_unifiedApostolNumberSeries (f : K →+* L) {lam mu : K}
    (h : lam ≠ mu - 1 ∨ (lam = 1 ∧ mu = 2)) :
    PowerSeries.map f (unifiedApostolNumberSeries lam mu) =
      unifiedApostolNumberSeries (f lam) (f mu) := by
  rcases h with hne | ⟨rfl, rfl⟩
  · have hfne : f lam ≠ f mu - 1 := fun hz ↦ hne <| f.injective <| by
      rw [hz, map_sub, map_one]
    have hmul : (PowerSeries.C (f lam) * PowerSeries.exp L + PowerSeries.C (1 - f mu)) *
        PowerSeries.map f (unifiedApostolNumberSeries lam mu) =
        PowerSeries.C (2 - f mu) + PowerSeries.C (f mu / 2) * PowerSeries.X := by
      have h1 := congr_arg (PowerSeries.map f)
        (mul_unifiedApostolNumberSeries (Or.inl hne))
      simpa only [map_mul, map_add, map_sub, map_div₀, map_one, map_ofNat,
        PowerSeries.map_C, PowerSeries.map_exp, PowerSeries.map_X] using h1
    have hc := denom_constantCoeff_ne_zero hfne
    have hinv : PowerSeries.map f (unifiedApostolNumberSeries lam mu) =
        (PowerSeries.C (2 - f mu) + PowerSeries.C (f mu / 2) * PowerSeries.X) *
          (PowerSeries.C (f lam) * PowerSeries.exp L + PowerSeries.C (1 - f mu))⁻¹ := by
      calc
        PowerSeries.map f (unifiedApostolNumberSeries lam mu)
            = ((PowerSeries.C (f lam) * PowerSeries.exp L + PowerSeries.C (1 - f mu)) *
                (PowerSeries.C (f lam) * PowerSeries.exp L + PowerSeries.C (1 - f mu))⁻¹) *
                PowerSeries.map f (unifiedApostolNumberSeries lam mu) := by
            rw [PowerSeries.mul_inv_cancel _ hc, one_mul]
        _ = ((PowerSeries.C (f lam) * PowerSeries.exp L + PowerSeries.C (1 - f mu)) *
              PowerSeries.map f (unifiedApostolNumberSeries lam mu)) *
              (PowerSeries.C (f lam) * PowerSeries.exp L + PowerSeries.C (1 - f mu))⁻¹ := by
            ring
        _ = (PowerSeries.C (2 - f mu) + PowerSeries.C (f mu / 2) * PowerSeries.X) *
              (PowerSeries.C (f lam) * PowerSeries.exp L + PowerSeries.C (1 - f mu))⁻¹ := by
            rw [hmul]
    by_cases h12 : f lam = 1 ∧ f mu = 2
    · exact absurd (by rw [h12.1, h12.2]; norm_num : f lam = f mu - 1) hfne
    · rw [hinv, unifiedApostolNumberSeries_of_ne h12]
  · simp only [map_one, map_ofNat, unifiedApostolNumberSeries_one_two, map_bernoulliPS]

/-- Field homomorphisms preserve `unifiedApostolNumber` when
$\lambda \ne \mu - 1$ or $(\lambda, \mu) = (1, 2)$. -/
theorem map_unifiedApostolNumber (f : K →+* L) {lam mu : K}
    (h : lam ≠ mu - 1 ∨ (lam = 1 ∧ mu = 2)) (n : ℕ) :
    f (unifiedApostolNumber lam mu n) = unifiedApostolNumber (f lam) (f mu) n := by
  rw [unifiedApostolNumber_def, unifiedApostolNumber_def, map_mul, map_natCast,
    ← PowerSeries.coeff_map, map_unifiedApostolNumberSeries f h]

/-- Field homomorphisms preserve `unifiedApostol` when
$\lambda \ne \mu - 1$ or $(\lambda, \mu) = (1, 2)$. -/
theorem map_unifiedApostol (f : K →+* L) {lam mu : K}
    (h : lam ≠ mu - 1 ∨ (lam = 1 ∧ mu = 2)) (n : ℕ) :
    (unifiedApostol lam mu n).map f = unifiedApostol (f lam) (f mu) n := by
  rw [unifiedApostol_def, unifiedApostol_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, map_mul, map_natCast, map_unifiedApostolNumber f h]

end Functorial

/-- At $x = 0$, `unifiedApostolFun n 0 lam mu` equals $\mathfrak{V}_n(\lambda; \mu)$. -/
@[simp, grind =]
theorem unifiedApostolFun_zero_arg (n : ℕ) (lam mu : ℝ) :
    unifiedApostolFun n 0 lam mu = unifiedApostolNumber lam mu n := by
  rw [unifiedApostolFun_def, eval_unifiedApostol_zero]

/-- At $\mu = 2$, `unifiedApostolFun n x lam 2` equals `apostolBernoulliFun n x lam`. -/
@[simp, grind =]
theorem unifiedApostolFun_two_right (n : ℕ) (x lam : ℝ) :
    unifiedApostolFun n x lam 2 = apostolBernoulliFun n x lam := by
  rw [unifiedApostolFun_def, unifiedApostol_two_right, apostolBernoulliFun_def]

/-- At $\mu = 2, \lambda = 1$, `unifiedApostolFun n x 1 2` equals `bernoulliFun n x`. -/
@[grind =]
theorem unifiedApostolFun_one_two (n : ℕ) (x : ℝ) :
    unifiedApostolFun n x 1 2 = bernoulliFun n x := by
  rw [unifiedApostolFun_two_right, apostolBernoulliFun_one]

/-- At $\mu = 0$, `unifiedApostolFun n x lam 0` equals `apostolEulerFun n x lam`. -/
@[simp, grind =]
theorem unifiedApostolFun_zero_right (n : ℕ) (x lam : ℝ) :
    unifiedApostolFun n x lam 0 = apostolEulerFun n x lam := by
  rw [unifiedApostolFun_def, unifiedApostol_zero_right, apostolEulerFun_def]

/-- At $\mu = 0, \lambda = 1$, `unifiedApostolFun n x 1 0` equals `eulerFun n x`. -/
@[grind =]
theorem unifiedApostolFun_one_zero (n : ℕ) (x : ℝ) :
    unifiedApostolFun n x 1 0 = eulerFun n x := by
  rw [unifiedApostolFun_zero_right, apostolEulerFun_one]

/-- Complex cast of `unifiedApostolFun` agrees with complex evaluation of `unifiedApostol` when
$\lambda \ne \mu - 1$ or $(\lambda, \mu) = (1, 2)$. -/
theorem ofReal_unifiedApostolFun (n : ℕ) (x : ℝ) {lam mu : ℝ}
    (h : lam ≠ mu - 1 ∨ (lam = 1 ∧ mu = 2)) :
    (unifiedApostolFun n x lam mu : ℂ) =
      (unifiedApostol (lam : ℂ) (mu : ℂ) n).eval (x : ℂ) := by
  rw [unifiedApostolFun_def, eval_unifiedApostol, eval_unifiedApostol]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change
    (n.choose k : ℂ) * Complex.ofRealHom (unifiedApostolNumber lam mu k) * (x : ℂ) ^ (n - k) = _
  rw [map_unifiedApostolNumber _ h]
  rfl

end FunctorialAndReal

/-! ### Appell Addition, Explicit Formula, and Inversion Identity -/

section AppellAndExplicit

variable {K : Type*} [Field K] [CharZero K]

private lemma coeff_unified_mul_exp (lam mu x y : K) (n : ℕ) :
    PowerSeries.coeff n
        (unifiedApostolPoly lam mu x * PowerSeries.rescale y (PowerSeries.exp K)) =
      (n.factorial : K)⁻¹ *
        ∑ k ∈ range (n + 1),
          (n.choose k : K) * (unifiedApostol lam mu k).eval x * y ^ (n - k) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  simp only [coeff_unifiedApostolPoly, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]
  rw [choose_eq_fac_div (K := K) hk]
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hn_ne, hk_ne, hnk_ne]

/-- Appell addition theorem for `unifiedApostol`:
$\mathfrak{V}_n(x + y; \lambda; \mu) =
\sum_{k=0}^n \binom{n}{k} \mathfrak{V}_k(x; \lambda; \mu) y^{n - k}$. -/
theorem unifiedApostol_add (lam mu : K) (n : ℕ) (x y : K) :
    (unifiedApostol lam mu n).eval (x + y) =
      ∑ k ∈ range (n + 1),
        (n.choose k : K) * (unifiedApostol lam mu k).eval x * y ^ (n - k) := by
  have hser : unifiedApostolPoly lam mu (x + y) =
      unifiedApostolPoly lam mu x * PowerSeries.rescale y (PowerSeries.exp K) := by
    rw [unifiedApostolPoly_eq_numberSeries_mul_rescale_exp,
      unifiedApostolPoly_eq_numberSeries_mul_rescale_exp, mul_assoc,
      PowerSeries.exp_mul_exp_eq_exp_add]
  have hc := congr_arg (PowerSeries.coeff n) hser
  rw [coeff_unifiedApostolPoly, coeff_unified_mul_exp] at hc
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ (inv_ne_zero hfac) hc

/-- Real Appell addition theorem for `unifiedApostolFun`:
$\mathfrak{V}_n(x + y; \lambda; \mu) =
\sum_{k=0}^n \binom{n}{k} \mathfrak{V}_k(x; \lambda; \mu) y^{n - k}$. -/
theorem unifiedApostolFun_add (n : ℕ) (x y lam mu : ℝ) :
    unifiedApostolFun n (x + y) lam mu =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * unifiedApostolFun k x lam mu * y ^ (n - k) := by
  simp only [unifiedApostolFun_def]
  exact unifiedApostol_add lam mu n x y

/-- Explicit monomial formula for `unifiedApostolFun`:
$\mathfrak{V}_n(x; \lambda; \mu) =
\sum_{k=0}^n \binom{n}{k} \mathfrak{V}_k(\lambda; \mu) x^{n - k}$. -/
theorem unifiedApostolFun_eq_sum (n : ℕ) (x lam mu : ℝ) :
    unifiedApostolFun n x lam mu =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * unifiedApostolNumber lam mu k * x ^ (n - k) := by
  rw [unifiedApostolFun_def, eval_unifiedApostol]

/-- Inversion identity expressing $\mathfrak{V}_n(\lambda; \mu)$ in terms of
$\mathfrak{V}_k(x; \lambda; \mu)$ over any characteristic-zero field $K$:
$\mathfrak{V}_n(\lambda; \mu) =
\sum_{k=0}^n \binom{n}{k} (-1)^{n - k} \mathfrak{V}_k(x; \lambda; \mu) x^{n - k}$. -/
theorem unifiedApostolNumber_eq_sum_eval (lam mu x : K) (n : ℕ) :
    unifiedApostolNumber lam mu n =
      ∑ k ∈ range (n + 1),
        (n.choose k : K) * (-1) ^ (n - k) * (unifiedApostol lam mu k).eval x *
          x ^ (n - k) := by
  have h := unifiedApostol_add lam mu n x (-x)
  rw [add_neg_cancel, eval_unifiedApostol_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

/-- Real specialization of the inversion identity:
$\mathfrak{V}_n(0; \lambda; \mu) =
\sum_{k=0}^n \binom{n}{k} (-1)^{n - k} \mathfrak{V}_k(x; \lambda; \mu) x^{n - k}$. -/
theorem unifiedApostolFun_zero_eq_sum (n : ℕ) (x lam mu : ℝ) :
    unifiedApostolFun n 0 lam mu =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (-1) ^ (n - k) * unifiedApostolFun k x lam mu * x ^ (n - k) := by
  rw [unifiedApostolFun_zero_arg]
  simp only [unifiedApostolFun_def]
  exact unifiedApostolNumber_eq_sum_eval lam mu x n

end AppellAndExplicit

/-! ### Analytic Generating Kernels and Convergent Generating Series -/

section AnalyticUnified

open Complex Topology

/-- At $\mu = 2$, `unifiedApostolGenKernel lam 2 x z` equals
`apostolBernoulliGenKernel lam x z`. -/
@[simp, grind =]
theorem unifiedApostolGenKernel_two_right (lam x z : ℂ) :
    unifiedApostolGenKernel lam 2 x z = apostolBernoulliGenKernel lam x z := by
  have h12 : (1 - (2 : ℂ)) = -1 := by norm_num
  rw [unifiedApostolGenKernel_def, apostolBernoulliGenKernel_def, h12]
  by_cases h1 : lam = 1 <;> by_cases hz : z = 0 <;> simp [h1, hz, sub_eq_add_neg]

/-- At $\mu = 0$, `unifiedApostolGenKernel lam 0 x z` equals
`apostolEulerGenKernel lam x z`. -/
@[simp, grind =]
theorem unifiedApostolGenKernel_zero_right (lam x z : ℂ) :
    unifiedApostolGenKernel lam 0 x z = apostolEulerGenKernel lam x z := by
  rw [unifiedApostolGenKernel_def, apostolEulerGenKernel_def]
  have h02 : (0 : ℂ) ≠ 2 := by norm_num
  simp [h02]

/-- Power-series splitting relating `unifiedApostolNumberSeries` to `apostolEulerNumberSeries`
and `apostolBernoulliNumberSeries` for $\mu \ne 1$ and $\lambda \ne \mu - 1$. -/
private lemma unifiedApostolNumberSeries_eq_split {K : Type*} [Field K] [CharZero K]
    {lam mu : K} (hmu : mu ≠ 1) (hlam : lam ≠ mu - 1) :
    unifiedApostolNumberSeries lam mu =
      PowerSeries.C ((1 - mu)⁻¹ * (1 - mu / 2)) *
          PowerSeries.apostolEulerNumberSeries (lam / (1 - mu)) -
        PowerSeries.C ((1 - mu)⁻¹ * (mu / 2)) *
          PowerSeries.apostolBernoulliNumberSeries (lam / (mu - 1)) := by
  have h1mu : 1 - mu ≠ 0 := sub_ne_zero.mpr hmu.symm
  have hmu1 : mu - 1 ≠ 0 := sub_ne_zero.mpr hmu
  have ha : lam / (1 - mu) ≠ -1 := fun h ↦ hlam <| by
    rw [div_eq_iff h1mu] at h
    linear_combination h
  have hden : PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu) ≠ 0 :=
    C_mul_exp_add_C_ne_zero (Or.inl hlam)
  apply mul_left_cancel₀ hden
  rw [mul_unifiedApostolNumberSeries (Or.inl hlam), mul_sub]
  have hmulE : (1 - mu) * (lam / (1 - mu)) = lam := mul_div_cancel₀ _ h1mu
  have hmulB : (mu - 1) * (lam / (mu - 1)) = lam := mul_div_cancel₀ _ hmu1
  have h1mu_eq : PowerSeries.C (1 - mu) = -PowerSeries.C (mu - 1) := by
    rw [← map_neg]
    congr 1
    ring
  have hfacE : PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu) =
      PowerSeries.C (1 - mu) * (PowerSeries.C (lam / (1 - mu)) * PowerSeries.exp K + 1) := by
    rw [mul_add, ← mul_assoc, ← map_mul, mul_one, hmulE]
  have hfacB : PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu) =
      PowerSeries.C (mu - 1) * (PowerSeries.C (lam / (mu - 1)) * PowerSeries.exp K - 1) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, mul_one, hmulB, h1mu_eq]
    ring
  have hE : (PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu)) *
      (PowerSeries.C ((1 - mu)⁻¹ * (1 - mu / 2)) *
        PowerSeries.apostolEulerNumberSeries (lam / (1 - mu))) =
      PowerSeries.C (2 - mu) := by
    have hce : (1 - mu)⁻¹ * (1 - mu / 2) * (1 - mu) * 2 = 2 - mu := by
      field_simp [h1mu]
    rw [hfacE, mul_left_comm _ (PowerSeries.C ((1 - mu)⁻¹ * (1 - mu / 2))),
      mul_assoc (PowerSeries.C (1 - mu)), PowerSeries.mul_apostolEulerNumberSeries ha,
      ← mul_assoc, ← map_mul, ← map_ofNat PowerSeries.C 2, ← map_mul]
    exact congrArg PowerSeries.C (by simpa only [OfNat.ofNat] using hce)
  have hB : (PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu)) *
      (PowerSeries.C ((1 - mu)⁻¹ * (mu / 2)) *
        PowerSeries.apostolBernoulliNumberSeries (lam / (mu - 1))) =
      -(PowerSeries.C (mu / 2) * PowerSeries.X) := by
    have hcb : (1 - mu)⁻¹ * (mu / 2) * (mu - 1) = -(mu / 2) := by
      field_simp [h1mu]
      ring
    rw [hfacB, mul_left_comm _ (PowerSeries.C ((1 - mu)⁻¹ * (mu / 2))),
      mul_assoc (PowerSeries.C (mu - 1)), PowerSeries.mul_apostolBernoulliNumberSeries,
      ← mul_assoc, ← map_mul, hcb, map_neg, neg_mul]
  rw [hE, hB, sub_neg_eq_add]

private lemma unifiedApostol_eval_eq_split {K : Type*} [Field K] [CharZero K]
    {lam mu : K} (hmu : mu ≠ 1) (hlam : lam ≠ mu - 1) (n : ℕ) (x : K) :
    (unifiedApostol lam mu n).eval x =
      (1 - mu)⁻¹ * (1 - mu / 2) * (Polynomial.apostolEuler (lam / (1 - mu)) n).eval x -
        (1 - mu)⁻¹ * (mu / 2) * (Polynomial.apostolBernoulli (lam / (mu - 1)) n).eval x := by
  have hps : unifiedApostolPoly lam mu x =
      PowerSeries.C ((1 - mu)⁻¹ * (1 - mu / 2)) *
          PowerSeries.apostolEulerPoly (lam / (1 - mu)) x -
        PowerSeries.C ((1 - mu)⁻¹ * (mu / 2)) *
          PowerSeries.apostolBernoulliPoly (lam / (mu - 1)) x := by
    rw [unifiedApostolPoly_eq_numberSeries_mul_rescale_exp,
      PowerSeries.apostolEulerPoly_eq_numberSeries_mul_rescale_exp,
      PowerSeries.apostolBernoulliPoly_eq_numberSeries_mul_rescale_exp,
      unifiedApostolNumberSeries_eq_split hmu hlam]
    ring
  have hc := congr_arg (PowerSeries.coeff n) hps
  simp only [coeff_unifiedApostolPoly, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_apostolEulerPoly, PowerSeries.coeff_apostolBernoulliPoly] at hc
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ (inv_ne_zero hfac)
  rw [hc]
  ring

/-- Convergent complex unified Apostol–Bernoulli–Euler generating series on any pole-free open disk
$\|z\| < R$ around $0$ when $\mu \ne 1$ and $\lambda \ne \mu - 1$. -/
theorem hasSum_unifiedApostol_of_poleFree {lam mu : ℂ} (hmu : mu ≠ 1) (hlam : lam ≠ mu - 1)
    (x : ℂ) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w + (1 - mu) ≠ 0) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum
      (fun n : ℕ ↦ (unifiedApostol lam mu n).eval x * z ^ n / (n.factorial : ℂ))
      (unifiedApostolGenKernel lam mu x z) := by
  have h1mu : (1 - mu) ≠ 0 := sub_ne_zero.mpr hmu.symm
  have hmu1 : (mu - 1) ≠ 0 := sub_ne_zero.mpr hmu
  have ha : lam / (1 - mu) ≠ -1 := fun h ↦ hlam <| by
    rw [div_eq_iff h1mu] at h
    linear_combination h
  have hb : lam / (mu - 1) ≠ 1 := fun h ↦ hlam <| by
    rw [div_eq_iff hmu1, one_mul] at h
    exact h
  have hRa : ∀ w : ℂ, ‖w‖ < R → (lam / (1 - mu)) * Complex.exp w + 1 ≠ 0 := fun w hw hzw ↦ by
    apply hR w hw
    have hmul := congr_arg (fun u : ℂ ↦ (1 - mu) * u) hzw
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ h1mu, mul_one] at hmul
    exact hmul
  have hRb : ∀ w : ℂ, ‖w‖ < R → (lam / (mu - 1)) * Complex.exp w - 1 ≠ 0 := fun w hw hzw ↦ by
    apply hR w hw
    have hmul := congr_arg (fun u : ℂ ↦ (mu - 1) * u) hzw
    rw [mul_zero, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hmu1, mul_one] at hmul
    linear_combination hmul
  have hE := (hasSum_apostolEuler_of_forall_ne_zero ha x hR0 hRa hz).const_smul
    ((1 - mu)⁻¹ * (1 - mu / 2))
  have hB := (hasSum_apostolBernoulli_of_ne_one hb x hR0 hRb hz).const_smul
    ((1 - mu)⁻¹ * (mu / 2))
  have hcomb := hE.sub hB
  have hval : ((1 - mu)⁻¹ * (1 - mu / 2)) • apostolEulerGenKernel (lam / (1 - mu)) x z -
      ((1 - mu)⁻¹ * (mu / 2)) • apostolBernoulliGenKernel (lam / (mu - 1)) x z =
      unifiedApostolGenKernel lam mu x z := by
    have hdenz : lam * Complex.exp z + (1 - mu) ≠ 0 := hR z hz
    have hdena : (lam / (1 - mu)) * Complex.exp z + 1 ≠ 0 := hRa z hz
    have hdenb : (lam / (mu - 1)) * Complex.exp z - 1 ≠ 0 := hRb z hz
    have h12 : ¬ (lam = 1 ∧ mu = 2 ∧ z = 0) := fun h ↦ hlam (by rw [h.1, h.2.1]; norm_num)
    rw [unifiedApostolGenKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h12),
      apostolEulerGenKernel_def, apostolBernoulliGenKernel_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hb), smul_eq_mul, smul_eq_mul]
    refine eq_div_of_mul_eq hdenz ?_
    have hfacE : lam * Complex.exp z + (1 - mu) =
        (1 - mu) * ((lam / (1 - mu)) * Complex.exp z + 1) := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1mu, mul_one]
    have hfacB : lam * Complex.exp z + (1 - mu) =
        (mu - 1) * ((lam / (mu - 1)) * Complex.exp z - 1) := by
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hmu1, mul_one]
      ring
    have ht1 : ((1 - mu)⁻¹ * (1 - mu / 2)) *
        (2 * Complex.exp (x * z) / (lam / (1 - mu) * Complex.exp z + 1)) *
        (lam * Complex.exp z + (1 - mu)) = (2 - mu) * Complex.exp (x * z) := by
      rw [hfacE]
      field_simp [h1mu, hdena]
    have ht2 : ((1 - mu)⁻¹ * (mu / 2)) *
        (z * Complex.exp (x * z) / (lam / (mu - 1) * Complex.exp z - 1)) *
        (lam * Complex.exp z + (1 - mu)) = -(mu / 2 * z * Complex.exp (x * z)) := by
      rw [hfacB]
      have hcancel : (z * Complex.exp (x * z) / (lam / (mu - 1) * Complex.exp z - 1)) *
          ((mu - 1) * (lam / (mu - 1) * Complex.exp z - 1)) =
          (mu - 1) * (z * Complex.exp (x * z)) := by
        rw [mul_left_comm, div_mul_cancel₀ _ hdenb]
      rw [mul_assoc _ (_ / _) _, hcancel]
      have h1m : (1 - mu)⁻¹ * (mu - 1) = -1 := by
        rw [show mu - 1 = -(1 - mu) by ring, mul_neg, inv_mul_cancel₀ h1mu]
      calc
        (1 - mu)⁻¹ * (mu / 2) * ((mu - 1) * (z * Complex.exp (x * z)))
            = ((1 - mu)⁻¹ * (mu - 1)) * (mu / 2 * z * Complex.exp (x * z)) := by ring
        _ = -(mu / 2 * z * Complex.exp (x * z)) := by rw [h1m, neg_one_mul]
    rw [sub_mul, ht1, ht2]
    ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [unifiedApostol_eval_eq_split hmu hlam n x, smul_eq_mul, smul_eq_mul]
  ring

/-- Convergent real unified Apostol–Bernoulli–Euler generating series for $\lambda > 0$,
$\mu \ne 1$, and $\lambda \ne \mu - 1 \lor (\lambda = 1 \land \mu = 2)$: for $\mu < 1$ on
$\lvert t \rvert < \pi$, for $\lambda = 1, \mu = 2$ on $\lvert t \rvert < 2\pi$, and for
$\mu > 1, \lambda \ne \mu - 1$ on $\lvert t \rvert < \lvert \ln(\frac{\lambda}{\mu - 1}) \rvert$. -/
theorem hasSum_unifiedApostolFun_of_pos {lam mu : ℝ} (hlam : 0 < lam)
    (hmu1 : mu ≠ 1) (hreg : lam ≠ mu - 1 ∨ (lam = 1 ∧ mu = 2)) (x t : ℝ)
    (ht : if mu < 1 then |t| < Real.pi
      else if lam = mu - 1 then |t| < 2 * Real.pi
      else |t| < |Real.log (lam / (mu - 1))|) :
    HasSum (fun n : ℕ ↦ unifiedApostolFun n x lam mu * t ^ n / (n.factorial : ℝ))
      (if lam = 1 ∧ mu = 2 ∧ t = 0 then 1
        else (2 - mu + (mu / 2) * t) * Real.exp (x * t) / (lam * Real.exp t + (1 - mu))) := by
  by_cases h12 : lam = 1 ∧ mu = 2
  · rcases h12 with ⟨rfl, rfl⟩
    have ht' : |t| < 2 * Real.pi := by
      rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr (by norm_num)] at ht
      exact ht
    have hB := hasSum_apostolBernoulliFun_of_pos (lam := (1 : ℝ)) zero_lt_one x t
      (by rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact ht')
    have hB' : HasSum (fun n : ℕ ↦ unifiedApostolFun n x 1 2 * t ^ n / (n.factorial : ℝ))
        (if (1 : ℝ) = 1 ∧ t = 0 then 1
          else t * Real.exp (x * t) / (1 * Real.exp t - 1)) :=
      hB.congr_fun fun n ↦ by rw [unifiedApostolFun_one_two, apostolBernoulliFun_one]
    have hlim : (if (1 : ℝ) = 1 ∧ t = 0 then 1 else t * Real.exp (x * t) / (1 * Real.exp t - 1)) =
        (if (1 : ℝ) = 1 ∧ (2 : ℝ) = 2 ∧ t = 0 then 1
          else (2 - 2 + 2 / 2 * t) * Real.exp (x * t) / (1 * Real.exp t + (1 - 2))) := by
      by_cases ht0 : t = 0
      · subst ht0
        simp
      · simp only [ht0, and_false, ↓reduceIte, one_mul, sub_self, zero_add]
        rw [div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul,
          show (1 : ℝ) - 2 = -1 by norm_num, ← sub_eq_add_neg]
    rwa [hlim] at hB'
  · have hne : lam ≠ mu - 1 := hreg.resolve_right h12
    have hmuC : (mu : ℂ) ≠ 1 := fun h ↦ hmu1 (Complex.ofReal_injective (by simpa using h))
    have hlamC : (lam : ℂ) ≠ (mu : ℂ) - 1 := fun h ↦
      hne (Complex.ofReal_injective (by simpa using h))
    have htz : ‖(t : ℂ)‖ = |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
    have hcast_term : ∀ n : ℕ,
        unifiedApostolFun n x lam mu * t ^ n / (n.factorial : ℝ) =
          Complex.reCLM ((unifiedApostol (lam : ℂ) (mu : ℂ) n).eval (x : ℂ) *
            (t : ℂ) ^ n / (n.factorial : ℂ)) := fun n ↦ by
      have hc : (unifiedApostol (lam : ℂ) (mu : ℂ) n).eval (x : ℂ) * (t : ℂ) ^ n /
          (n.factorial : ℂ) =
          ((unifiedApostolFun n x lam mu * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
        rw [← ofReal_unifiedApostolFun n x (Or.inl hne)]
        push_cast
        rfl
      rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
    have hcast_val : Complex.reCLM (unifiedApostolGenKernel (lam : ℂ) (mu : ℂ) (x : ℂ) (t : ℂ)) =
        if lam = 1 ∧ mu = 2 ∧ t = 0 then 1
        else (2 - mu + (mu / 2) * t) * Real.exp (x * t) / (lam * Real.exp t + (1 - mu)) := by
      have hneC : ¬ ((lam : ℂ) = 1 ∧ (mu : ℂ) = 2 ∧ (t : ℂ) = 0) := fun h ↦ h12
        ⟨Complex.ofReal_injective (by simpa using h.1),
          Complex.ofReal_injective (by simpa using h.2.1)⟩
      have hc : unifiedApostolGenKernel (lam : ℂ) (mu : ℂ) (x : ℂ) (t : ℂ) =
          (((2 - mu + (mu / 2) * t) * Real.exp (x * t) / (lam * Real.exp t + (1 - mu)) : ℝ) :
            ℂ) := by
        rw [unifiedApostolGenKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hneC)]
        push_cast
        simp
      rw [hc, Complex.reCLM_apply, Complex.ofReal_re,
        ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1, h.2.1⟩ h12)]
    rcases lt_or_gt_of_ne hmu1 with hmlt | hmgt
    · have htpi : |t| < Real.pi := by simpa [hmlt] using ht
      have hpole : ∀ w : ℂ, ‖w‖ < Real.pi →
          (lam : ℂ) * Complex.exp w + (1 - (mu : ℂ)) ≠ 0 := by
        intro w hw hzw
        have heqw : Complex.exp w = ((-((1 - mu) / lam) : ℝ) : ℂ) := by
          have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
          have hsub : (lam : ℂ) * Complex.exp w = -(1 - (mu : ℂ)) :=
            eq_neg_of_add_eq_zero_left hzw
          have hmul := congr_arg (fun z : ℂ ↦ (lam : ℂ)⁻¹ * z) hsub
          simp only [← mul_assoc, inv_mul_cancel₀ hlc, one_mul] at hmul
          push_cast
          rw [hmul]
          ring
        have him : (Complex.exp w).im = 0 := by rw [heqw, Complex.ofReal_im]
        have hre : (Complex.exp w).re = -((1 - mu) / lam) := by rw [heqw, Complex.ofReal_re]
        rw [Complex.exp_im, mul_eq_zero] at him
        rcases him with hexp0 | hsin0
        · exact (Real.exp_pos w.re).ne' hexp0
        · have hcos_neg : Real.cos w.im < 0 := by
            rw [Complex.exp_re] at hre
            have hmul_neg : Real.exp w.re * Real.cos w.im < 0 := by
              rw [hre]
              exact neg_lt_zero.mpr (div_pos (sub_pos.mpr hmlt) hlam)
            exact (mul_neg_iff.mp hmul_neg).elim (fun h ↦ h.2)
              (fun h ↦ absurd h.1 (Real.exp_pos w.re).not_gt)
          rcases abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt hw) with ⟨hgt, hlt⟩
          rcases lt_trichotomy w.im 0 with hwneg | hw0 | hwpos
          · exact (Real.sin_neg_of_neg_of_neg_pi_lt hwneg hgt).ne hsin0
          · rw [hw0, Real.cos_zero] at hcos_neg
            linarith
          · exact (Real.sin_pos_of_pos_of_lt_pi hwpos hlt).ne' hsin0
      have hC := hasSum_unifiedApostol_of_poleFree hmuC hlamC (x : ℂ) Real.pi_pos hpole
        (by rw [htz]; exact htpi)
      rw [← hcast_val]
      exact (Complex.reCLM.hasSum hC).congr_fun hcast_term
    · have hmu_nlt : ¬ mu < 1 := not_lt.mpr hmgt.le
      have hlog : |t| < |Real.log (lam / (mu - 1))| := by
        simpa only [hmu_nlt, ↓reduceIte, hne] using ht
      have halpha : 0 < lam / (mu - 1) := div_pos hlam (sub_pos.mpr hmgt)
      have halpha1 : lam / (mu - 1) ≠ 1 := fun h ↦
        hne (by rwa [div_eq_one_iff_eq (sub_pos.mpr hmgt).ne'] at h)
      have hlog_pos : 0 < |Real.log (lam / (mu - 1))| :=
        abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one halpha halpha1)
      have hpole : ∀ w : ℂ, ‖w‖ < |Real.log (lam / (mu - 1))| →
          (lam : ℂ) * Complex.exp w + (1 - (mu : ℂ)) ≠ 0 := by
        intro w hw hzw
        have heqw : Complex.exp w = (((lam / (mu - 1))⁻¹ : ℝ) : ℂ) := by
          have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
          have hsub : (lam : ℂ) * Complex.exp w = (mu : ℂ) - 1 := by linear_combination hzw
          have hmul := congr_arg (fun z : ℂ ↦ (lam : ℂ)⁻¹ * z) hsub
          simp only [← mul_assoc, inv_mul_cancel₀ hlc, one_mul] at hmul
          rw [hmul]
          push_cast [inv_div]
          ring
        have hnorm := congr_arg norm heqw
        rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr halpha)] at hnorm
        have hre : w.re = -Real.log (lam / (mu - 1)) := Real.exp_injective (by
          rw [hnorm, Real.exp_neg, Real.exp_log halpha])
        have hle : |Real.log (lam / (mu - 1))| ≤ ‖w‖ := by
          have := Complex.abs_re_le_norm w
          rw [hre, abs_neg] at this
          exact this
        linarith
      have hC := hasSum_unifiedApostol_of_poleFree hmuC hlamC (x : ℂ) hlog_pos hpole
        (by rw [htz]; exact hlog)
      rw [← hcast_val]
      exact (Complex.reCLM.hasSum hC).congr_fun hcast_term

/-- Convergent classical Euler generating series ($\mu = 0, \lambda = 1$) on
$\lvert t \rvert < \pi$. -/
theorem hasSum_unifiedApostolFun_one_zero (x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ unifiedApostolFun n x 1 0 * t ^ n / (n.factorial : ℝ))
      (2 / (Real.exp t + 1) * Real.exp (x * t)) :=
  (hasSum_eulerFun_mul_pow_div_factorial x ht).congr_fun fun n ↦ by
    rw [unifiedApostolFun_one_zero]

/-- Convergent classical Bernoulli generating series ($\mu = 2, \lambda = 1$) on
$\lvert t \rvert < 2\pi$. -/
theorem hasSum_unifiedApostolFun_one_two (x t : ℝ) (ht : |t| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ unifiedApostolFun n x 1 2 * t ^ n / (n.factorial : ℝ))
      (if t = 0 then 1 else t * Real.exp (x * t) / (Real.exp t - 1)) := by
  have hB := hasSum_apostolBernoulliFun_of_pos (lam := (1 : ℝ)) zero_lt_one x t
    (by rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact ht)
  have hB' : HasSum (fun n : ℕ ↦ unifiedApostolFun n x 1 2 * t ^ n / (n.factorial : ℝ))
      (if (1 : ℝ) = 1 ∧ t = 0 then 1 else t * Real.exp (x * t) / (1 * Real.exp t - 1)) :=
    hB.congr_fun fun n ↦ by rw [unifiedApostolFun_one_two, apostolBernoulliFun_one]
  simpa only [one_mul, true_and] using hB'

/-- Convergent Apostol–Bernoulli generating series ($\mu = 2$, $\lambda > 0, \lambda \ne 1$) on
$\lvert t \rvert < \lvert \ln \lambda \rvert$. -/
theorem hasSum_unifiedApostolFun_two_right {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) (x t : ℝ)
    (ht : |t| < |Real.log lam|) :
    HasSum (fun n : ℕ ↦ unifiedApostolFun n x lam 2 * t ^ n / (n.factorial : ℝ))
      (t * Real.exp (x * t) / (lam * Real.exp t - 1)) := by
  have hB := hasSum_apostolBernoulliFun_of_pos hlam x t
    (by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlam1)]; exact ht)
  have hB' : HasSum (fun n : ℕ ↦ unifiedApostolFun n x lam 2 * t ^ n / (n.factorial : ℝ))
      (if lam = 1 ∧ t = 0 then 1 else t * Real.exp (x * t) / (lam * Real.exp t - 1)) :=
    hB.congr_fun fun n ↦ by rw [unifiedApostolFun_two_right]
  rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hlam1)] at hB'

/-- Convergent Apostol–Euler generating series ($\mu = 0, \lambda > 0$) on
$\lvert t \rvert < \pi$. -/
theorem hasSum_unifiedApostolFun_zero_right {lam : ℝ} (hlam : 0 < lam) (x : ℝ) {t : ℝ}
    (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ unifiedApostolFun n x lam 0 * t ^ n / (n.factorial : ℝ))
      (2 / (lam * Real.exp t + 1) * Real.exp (x * t)) :=
  (hasSum_apostolEulerFun_of_pos hlam x ht).congr_fun fun n ↦ by
    rw [unifiedApostolFun_zero_right]

end AnalyticUnified

end Papers.arxiv_2102_00137
