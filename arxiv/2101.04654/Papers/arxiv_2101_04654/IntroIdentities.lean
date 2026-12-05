module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "On the
   growth and zeros of polynomials attached to arithmetic functions", arXiv:2101.04654 (v1),
   https://arxiv.org/abs/2101.04654. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04654.DedekindEta
public import PaperLib.Combinatorics.Young.NekrasovOkounkov
public import PaperLib.NumberTheory.ModularForms.FaberPolynomial
public import TauCeti.Algebra.Module.Rat

import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Introduction Identities: Nekrasov--Okounkov Formula and Faber Polynomials of $j$

Formalization of the two illustrative polynomial examples from Section 1 (Introduction) of Heim and
Neuhauser (`arXiv:2101.04654v1`, lines 194--242):

1. **Nekrasov--Okounkov hook-length formula (`Eq. (ON)`)**: identification of the D'Arcais
   polynomials $P_n^{\sigma}(z)$ with hook-length products over partitions of $n$, together with
   the formal power series identity, the exponential generating identity on the unit disc, the
   analytic Euler-product equality
   $\sum_{\lambda \in \mathcal{P}} q^{|\lambda|} \prod_{h \in \mathcal{H}(\lambda)}
   (1 + \frac{z - 1}{h^2}) = \prod_{m=1}^\infty (1 - q^m)^{-z}$,
   and the Dedekind $\eta$-function specialization at $z = r \in \mathbb{Z}$.
2. **Klein's $j$-invariant and Faber polynomials**: the normalized $q$-coefficients
   $c^*(n) = c(n)/744$, the shifted normalized sequence $c_{\mathrm{shift}}^*(n) = c(n-1)/744$
   ($n \ge 1$), the reciprocal power series identity for $1 / (q \, j(\tau))$, the exact
   evaluation $\varphi_n'(0) / n = Q_{n-1}^{c_{\mathrm{shift}}^*}(-744)$ for $n \ge 1$, and a
   counterexample showing why the index shift is required in the printed Introduction identity.

## Main declarations

* `eulerPowerSeries_eq_exp_subst`: formal exponential representation of
  `PowerSeries.eulerPowerSeries` over any field of characteristic zero.
* `dArcais_eq_sum_hookMultiset`, `nekrasov_okounkov_powerSeries`,
  `nekrasov_okounkov_hookMultiset_hasSum_exp`, `nekrasov_okounkov_eq_tprod_cpow`,
  `nekrasov_okounkov_eta_zpow_neg`: full polynomial, formal-series, unit-disc analytic, and
  Dedekind $\eta$ forms of `Eq. (ON)`.
* `jNormalizedCoeff`, `jShiftedNormalizedCoeff`, `qPolyJ`, `qPolyJ_generating_series`,
  `jFaberPoly_deriv_zero_mul_shiftedJ`, `jFaberPoly_deriv_zero_div_eq_qPoly`,
  `jFaberPoly_intro_unshifted_counterexample`: Klein $j$-invariant and Faber polynomial identities
  together with the verified counterexample to the unshifted Introduction display.

## Source correspondence

* `main.tex` (`arXiv:2101.04654v1`):
  * Introduction `Eq. (ON)` (lines 203--210): `eulerPowerSeries_eq_exp_subst`,
    `dArcais_eq_sum_hookMultiset`, `nekrasov_okounkov_powerSeries`,
    `nekrasov_okounkov_hookMultiset_hasSum_exp`, `nekrasov_okounkov_eq_tprod_cpow`,
    `nekrasov_okounkov_eta_zpow_neg`.
  * Introduction Klein $j$-invariant and Faber polynomials (lines 215--242):
    `jNormalizedCoeff`, `jShiftedNormalizedCoeff`, `qPolyJ`, `qPolyJ_generating_series`,
    `jFaberPoly_deriv_zero_mul_shiftedJ`, `jFaberPoly_deriv_zero_div_eq_qPoly`,
    `jFaberPoly_intro_unshifted_counterexample`.

## Formalization notes

* Line 238 states $\varphi_n'(0)/n = Q_{j,n}(-744)$ with $c^*(n) = c(n)/744$ unshifted. Because
  $1/j(\tau) = q / (1 + 744 q + 196884 q^2 + \dots)$, matching coefficients requires shifting to
  $c_{\mathrm{shift}}^*(k) = c(k - 1)/744$ ($k \ge 1$) and evaluating at index $n - 1$:
  $\varphi_n'(0)/n = Q_{n-1}^{c_{\mathrm{shift}}^*}(-744)$ for $n \ge 1$
  (`jFaberPoly_deriv_zero_div_eq_qPoly`), whereas at $n = 1$ the unshifted formula fails
  (`jFaberPoly_intro_unshifted_counterexample`).
-/

public section

namespace Papers.arxiv_2101_04654

open Polynomial
open scoped PowerSeries

section NekrasovOkounkov

section EulerPowerSeriesExp

attribute [local instance] TauCeti.moduleNNRat

private lemma one_sub_X_pow_mul_oneSubXPowBinom' {R : Type*} [CommRing R] [BinomialRing R]
    {k : ℕ} (hk : 1 ≤ k) (w : R) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ k) * PowerSeries.oneSubXPowBinom k w =
      PowerSeries.oneSubXPowBinom k (w + 1) := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), PowerSeries.coeff_oneSubXPowBinom,
      PowerSeries.coeff_oneSubXPowBinom, PowerSeries.coeff_oneSubXPowBinom]
    by_cases hd : k ∣ n
    · have hdk : k ∣ n - k := Nat.dvd_sub hd (dvd_refl k)
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hk0, hd⟩)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hk0, hdk⟩)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hk0, hd⟩))]
      have hdiv : n / k = (n - k) / k + 1 := by
        rw [Nat.div_eq_sub_div hk hkn, add_comm]
      rw [hdiv, pow_succ, Ring.choose_succ_succ]
      ring
    · have hnd : ¬ k ∣ n - k := fun hdk ↦ hd (by
        have hsum : k ∣ (n - k) + k := dvd_add hdk (dvd_refl k)
        rwa [Nat.sub_add_cancel hkn] at hsum)
      simp [hd, hnd]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn), sub_zero,
      PowerSeries.coeff_oneSubXPowBinom, PowerSeries.coeff_oneSubXPowBinom]
    by_cases hd : k ∣ n
    · have hn0 : n = 0 := by
        rcases hd with ⟨r, rfl⟩
        rcases r with _ | r
        · simp
        · exfalso; exact hkn (Nat.le_mul_of_pos_right k (Nat.succ_pos r))
      subst hn0
      simp [hk0]
    · simp [hd]

private lemma one_sub_X_pow_mul_dvdSeries {K : Type*} [CommRing K] (m : ℕ) :
    (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1)) *
      (PowerSeries.mk fun n ↦ if m + 1 ∣ n then (1 : K) else 0) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
    by_cases hle : m + 1 ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), PowerSeries.coeff_mk]
      have hiff : m + 1 ∣ n ↔ m + 1 ∣ n - (m + 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hle]
        exact Nat.dvd_add_self_right
      by_cases hd : m + 1 ∣ n - (m + 1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hd) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hd h), sub_self]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hd),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hd), sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle), sub_zero]
      have hndvd : ¬ m + 1 ∣ n :=
        Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) (Nat.lt_of_not_le hle)
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd)

private lemma natCast_succ_mul_choose {K : Type*} [Field K] [Algebra ℚ K] (w : K) (r : ℕ) :
    ((r + 1 : ℕ) : K) * Ring.choose w (r + 1) = w * Ring.choose (w - 1) r := by
  simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
    Ring.choose_smul_choose w (Nat.le_add_left 1 r)

private lemma logOf_oneSubXPowBinom {K : Type*} [Field K] [Algebra ℚ K] (m : ℕ) (w : K) :
    PowerSeries.logOf (PowerSeries.oneSubXPowBinom (m + 1) w) =
      PowerSeries.mk fun n ↦
        (n : ℚ)⁻¹ • (if m + 1 ∣ n then -w * ((m + 1 : ℕ) : K) else 0) := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.oneSubXPowBinom (m + 1) w) = 1 :=
    PowerSeries.constantCoeff_oneSubXPowBinom (Nat.succ_pos m) w
  rw [PowerSeries.logOf_eq_mk_iff hconst]
  let G : K⟦X⟧ := PowerSeries.mk fun n ↦ if m + 1 ∣ n then (1 : K) else 0
  have hG_inv : (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1)) * G = 1 :=
    one_sub_X_pow_mul_dvdSeries m
  have hstep :
      (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1)) * PowerSeries.oneSubXPowBinom (m + 1) (w - 1) =
        PowerSeries.oneSubXPowBinom (m + 1) w := by
    simpa [sub_add_cancel] using one_sub_X_pow_mul_oneSubXPowBinom' (Nat.succ_pos m) (w - 1)
  have hG_mul :
      G * PowerSeries.oneSubXPowBinom (m + 1) w =
        PowerSeries.oneSubXPowBinom (m + 1) (w - 1) := by
    calc
      G * PowerSeries.oneSubXPowBinom (m + 1) w
          = G * ((1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1)) *
              PowerSeries.oneSubXPowBinom (m + 1) (w - 1)) := by rw [hstep]
      _ = ((1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1)) * G) *
            PowerSeries.oneSubXPowBinom (m + 1) (w - 1) := by ring
      _ = PowerSeries.oneSubXPowBinom (m + 1) (w - 1) := by rw [hG_inv, one_mul]
  have hseq :
      (PowerSeries.mk fun n ↦ if m + 1 ∣ n + 1 then -w * ((m + 1 : ℕ) : K) else 0) =
        PowerSeries.C (-w * ((m + 1 : ℕ) : K)) * (PowerSeries.X : K⟦X⟧) ^ m * G := by
    ext n
    rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hmn : m ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmn h), PowerSeries.coeff_mk]
      have hiff : m + 1 ∣ n + 1 ↔ m + 1 ∣ n - m := by
        rw [show n + 1 = (n - m) + (m + 1) by omega]
        exact Nat.dvd_add_self_right
      by_cases hd : m + 1 ∣ n - m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hd) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hd h), mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hd),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hd), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), mul_zero]
      have hndvd : ¬ m + 1 ∣ n + 1 :=
        Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) (by omega)
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd)
  rw [hseq, mul_assoc, hG_mul]
  ext n
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_derivative, PowerSeries.coeff_oneSubXPowBinom (m + 1) w (n + 1)]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmn h), PowerSeries.coeff_oneSubXPowBinom]
    have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hiff : m + 1 ∣ n + 1 ↔ m + 1 ∣ n - m := by
      rw [show n + 1 = (n - m) + (m + 1) by omega]
      exact Nat.dvd_add_self_right
    by_cases hd : m + 1 ∣ n - m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm0, hd⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm0, hiff.mpr hd⟩ h)]
      obtain ⟨r, hr⟩ := hd
      have hr1 : n + 1 = (m + 1) * (r + 1) := by
        rw [mul_add, mul_one, ← hr]
        omega
      have hdiv1 : (n - m) / (m + 1) = r := by
        rw [hr, Nat.mul_div_cancel_left r (Nat.succ_pos m)]
      have hdiv2 : (n + 1) / (m + 1) = r + 1 := by
        rw [hr1, Nat.mul_div_cancel_left (r + 1) (Nat.succ_pos m)]
      rw [hdiv1, hdiv2, pow_succ]
      have hcast : ((n : K) + 1) = ((m + 1 : ℕ) : K) * ((r + 1 : ℕ) : K) := by
        rw [← Nat.cast_add_one, hr1, Nat.cast_mul]
      rw [hcast]
      calc
        -w * ((m + 1 : ℕ) : K) * ((-1 : K) ^ r * Ring.choose (w - 1) r)
            = (-1 : K) ^ r * (-1 : K) * ((m + 1 : ℕ) : K) * (w * Ring.choose (w - 1) r) := by
              ring
        _ = (-1 : K) ^ r * (-1 : K) * ((m + 1 : ℕ) : K) *
              (((r + 1 : ℕ) : K) * Ring.choose w (r + 1)) := by
              rw [natCast_succ_mul_choose]
        _ = (-1 : K) ^ r * (-1 : K) * Ring.choose w (r + 1) *
              (((m + 1 : ℕ) : K) * ((r + 1 : ℕ) : K)) := by ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hd),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h.2) hd)]
      ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), mul_zero]
    have hndvd : ¬ m + 1 ∣ n + 1 :=
      Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hndvd), zero_mul]

private lemma constantCoeff_prod_oneSubXPowBinom {K : Type*} [CommRing K] [BinomialRing K]
    (s : Finset ℕ) (w : K) :
    PowerSeries.constantCoeff (∏ m ∈ s, PowerSeries.oneSubXPowBinom (m + 1) w) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun m _ ↦ PowerSeries.constantCoeff_oneSubXPowBinom (Nat.succ_pos m) w

private lemma logOf_prod_oneSubXPowBinom {K : Type*} [Field K] [Algebra ℚ K]
    (s : Finset ℕ) (w : K) :
    PowerSeries.logOf (∏ m ∈ s, PowerSeries.oneSubXPowBinom (m + 1) w) =
      PowerSeries.mk fun n ↦
        (n : ℚ)⁻¹ • ∑ m ∈ s, if m + 1 ∣ n then -w * ((m + 1 : ℕ) : K) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext n
    simp [PowerSeries.logOf_one, Algebra.smul_def]
  | insert a s ha ih =>
    have hconst_a : PowerSeries.constantCoeff (PowerSeries.oneSubXPowBinom (a + 1) w) = 1 :=
      PowerSeries.constantCoeff_oneSubXPowBinom (Nat.succ_pos a) w
    have hconst_s :
        PowerSeries.constantCoeff (∏ m ∈ s, PowerSeries.oneSubXPowBinom (m + 1) w) = 1 :=
      constantCoeff_prod_oneSubXPowBinom s w
    rw [Finset.prod_insert ha, PowerSeries.logOf_mul hconst_a hconst_s, logOf_oneSubXPowBinom a w,
      ih]
    ext n
    simp only [map_add, PowerSeries.coeff_mk, Finset.sum_insert ha, Algebra.smul_def, mul_add]

private lemma sum_ite_dvd_eq_neg_w_mul_sigma {K : Type*} [CommRing K] (w : K) {N n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ N + 1) :
    (∑ m ∈ Finset.range (N + 1), if m + 1 ∣ n then -w * ((m + 1 : ℕ) : K) else 0) =
      -w * (ArithmeticFunction.sigma 1 n : K) := by
  classical
  have hsigma :
      (ArithmeticFunction.sigma 1 n : K) =
        ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n), (d : K) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    congr 1
  rw [hsigma, Finset.mul_sum, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun d _ ↦ d - 1) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hd ⊢
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hd.1.1]
    exact hd.2
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    have hm_le : m + 1 ≤ n := Nat.le_of_dvd hn1 hm.2
    refine ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, hm.2⟩, ?_⟩
    omega
  · intro d hd
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    rw [Nat.sub_add_cancel h1]

private lemma ratCast_inv_smul_neg_w_eq {K : Type*} [Field K] [Algebra ℚ K] (w : K) (n : ℕ) :
    (n : ℚ)⁻¹ • (-w * (ArithmeticFunction.sigma 1 n : K)) =
      -w * (if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : K) / (n : K)) := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), Algebra.smul_def, map_inv₀, map_natCast]
    ring

private lemma logOf_eulerPowerSeries {K : Type*} [Field K] [Algebra ℚ K] (w : K) :
    PowerSeries.logOf (PowerSeries.eulerPowerSeries w) =
      -PowerSeries.C w *
        PowerSeries.mk fun n ↦
          if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : K) / (n : K) := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.eulerPowerSeries w) = 1 :=
    PowerSeries.constantCoeff_eulerPowerSeries w
  have hrhs :
      -PowerSeries.C w *
          (PowerSeries.mk fun n ↦
            if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : K) / (n : K)) =
        PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (-w * (ArithmeticFunction.sigma 1 n : K)) := by
    ext n
    rw [neg_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ← neg_mul, ratCast_inv_smul_neg_w_eq]
  rw [hrhs, PowerSeries.logOf_eq_mk_iff hconst]
  ext N
  let P : K⟦X⟧ := ∏ m ∈ Finset.range (N + 1), PowerSeries.oneSubXPowBinom (m + 1) w
  have hP_eq_Icc : P = ∏ k ∈ Finset.Icc 1 (N + 1), PowerSeries.oneSubXPowBinom k w := by
    refine Finset.prod_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have hP_const : PowerSeries.constantCoeff P = 1 :=
    constantCoeff_prod_oneSubXPowBinom (Finset.range (N + 1)) w
  have hP_log := PowerSeries.logDeriv_mul P hP_const
  have hdvd : (PowerSeries.X : K⟦X⟧) ^ (N + 2) ∣ PowerSeries.eulerPowerSeries w - P := by
    rw [hP_eq_Icc]
    exact PowerSeries.X_pow_dvd_eulerPowerSeries_sub w le_rfl
  have hP_coeff_eq : ∀ k ≤ N + 1, P.coeff k = (PowerSeries.eulerPowerSeries w).coeff k := by
    intro k hk
    have hz := (PowerSeries.X_pow_dvd_iff.mp hdvd) k (by omega)
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  have hlogDeriv_eq : ∀ k ≤ N,
      (PowerSeries.logDeriv P).coeff k = -w * (ArithmeticFunction.sigma 1 (k + 1) : K) := by
    intro k hk
    rw [PowerSeries.coeff_logDeriv, logOf_prod_oneSubXPowBinom (Finset.range (N + 1)) w,
      PowerSeries.coeff_mk, sum_ite_dvd_eq_neg_w_mul_sigma w (Nat.succ_pos k) (by omega),
      smul_mul_assoc, mul_comm (-w * (ArithmeticFunction.sigma 1 (k + 1) : K))]
    have hq_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hmul : ((k + 1 : ℕ) : K) * (-w * (ArithmeticFunction.sigma 1 (k + 1) : K)) =
        ((k + 1 : ℕ) : ℚ) • (-w * (ArithmeticFunction.sigma 1 (k + 1) : K)) := by
      rw [Nat.cast_smul_eq_nsmul ℚ (k + 1) (-w * (ArithmeticFunction.sigma 1 (k + 1) : K)),
        nsmul_eq_mul]
    rw [show ((k : K) + 1) = ((k + 1 : ℕ) : K) by push_cast; rfl, hmul, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (by exact_mod_cast hq_ne), one_smul]
  have hN := congrArg (PowerSeries.coeff N) hP_log
  rw [PowerSeries.coeff_derivative, hP_coeff_eq (N + 1) le_rfl,
    ← PowerSeries.coeff_derivative] at hN
  rw [← hN, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_mem := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hij1 : ij.1 ≤ N := by omega
  have hij2 : ij.2 ≤ N + 1 := by omega
  rw [PowerSeries.coeff_mk, hlogDeriv_eq ij.1 hij1, hP_coeff_eq ij.2 hij2]

/-- Exponential representation of the generalized Euler power series $E(w; X) =
$\prod_{k=1}^\infty (1 - X^k)^w$ over any field $K$ of characteristic zero:
$E(w; X) = \exp\bigl(-w \sum_{n=1}^\infty \sigma(n) \frac{X^n}{n}\bigr)$. -/
theorem eulerPowerSeries_eq_exp_subst {K : Type*} [Field K] [Algebra ℚ K] (w : K) :
    PowerSeries.eulerPowerSeries w =
      (PowerSeries.exp K).subst
        (-PowerSeries.C w *
          PowerSeries.mk fun n ↦
            if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : K) / (n : K)) := by
  rw [← logOf_eulerPowerSeries w,
    PowerSeries.subst_exp_logOf (PowerSeries.constantCoeff_eulerPowerSeries w)]

end EulerPowerSeriesExp

private lemma eulerPowerSeries_eq_exp_subst_of_charZero {K : Type*} [Field K] [CharZero K] (w : K) :
    PowerSeries.eulerPowerSeries w =
      (PowerSeries.exp K).subst
        (-PowerSeries.C w *
          PowerSeries.mk fun n ↦
            if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : K) / (n : K)) := by
  convert eulerPowerSeries_eq_exp_subst w
  exact Subsingleton.elim _ _

/-- Nekrasov--Okounkov hook-length formula at polynomial level (`Eq. (ON)`, lines 204--206):
$P_n^{\sigma}(z) = \sum_{\lambda \vdash n} \prod_{h \in \mathcal{H}(\lambda)}
\left(1 + \frac{z - 1}{h^2}\right)$. -/
theorem dArcais_eq_sum_hookMultiset {K : Type*} [Field K] [CharZero K] (n : ℕ) (z : K) :
    (Polynomial.dArcais K n).eval z =
      ∑ p : n.Partition, (p.hookMultiset.map fun h : ℕ ↦ 1 + (z - 1) / (h : K) ^ 2).prod := by
  have hno := congrArg (PowerSeries.coeff n) (Nat.Partition.nekrasov_okounkov (1 - z))
  rw [PowerSeries.coeff_mk, show (1 - z) - 1 = -z by ring,
    eulerPowerSeries_eq_exp_subst_of_charZero (-z), map_neg, neg_neg] at hno
  have hgen := congrArg (PowerSeries.coeff n) (pPoly_generating_series (sigma1Seq K) z)
  rw [PowerSeries.coeff_mk, pPoly_sigma1Seq_eq_dArcais] at hgen
  have hseq :
      (PowerSeries.mk fun k ↦ if k = 0 then 0 else sigma1Seq K k / (k : K)) =
        PowerSeries.mk fun k ↦
          if k = 0 then 0 else (ArithmeticFunction.sigma 1 k : K) / (k : K) := by
    ext k
    simp [sigma1Seq_apply]
  rw [hseq] at hgen
  rw [← hgen, ← hno]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  exact Multiset.map_congr rfl fun h _ ↦ by ring

/-- Formal power series form of the Nekrasov--Okounkov hook-length identity (`Eq. (ON)`). -/
theorem nekrasov_okounkov_powerSeries {K : Type*} [Field K] [CharZero K] (z : K) :
    (PowerSeries.mk fun n ↦ (Polynomial.dArcais K n).eval z) =
      PowerSeries.mk fun n ↦
        ∑ p : n.Partition, (p.hookMultiset.map fun h : ℕ ↦ 1 + (z - 1) / (h : K) ^ 2).prod := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, dArcais_eq_sum_hookMultiset]

/-- Analytic generating series identity for the Nekrasov--Okounkov hook-length sum on the unit
disc `‖q‖ < 1` (`Eq. (ON)`). -/
theorem nekrasov_okounkov_hookMultiset_hasSum_exp (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        (∑ p : n.Partition,
          (p.hookMultiset.map fun h : ℕ ↦ 1 + (z - 1) / (h : ℂ) ^ 2).prod) * q ^ n)
      (Complex.exp (z * ∑' n : ℕ,
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * q ^ (n + 1))) := by
  simpa only [← dArcais_eq_sum_hookMultiset] using dArcais_hasSum_exp_tsum_sigma z hq

/-- Analytic Nekrasov--Okounkov hook-length formula on the unit disc `‖q‖ < 1` (`Eq. (ON)`):
$\sum_{\lambda \in \mathcal{P}} q^{|\lambda|} \prod_{h \in \mathcal{H}(\lambda)}
(1 + \frac{z - 1}{h^2}) = \prod_{m=1}^\infty (1 - q^m)^{-z}$. -/
theorem nekrasov_okounkov_eq_tprod_cpow (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
      (∑ p : n.Partition,
        (p.hookMultiset.map fun h : ℕ ↦ 1 + (z - 1) / (h : ℂ) ^ 2).prod) * q ^ n) =
      ∏' m : ℕ, (1 - q ^ (m + 1)) ^ (-z) :=
  (nekrasov_okounkov_hookMultiset_hasSum_exp z hq).tsum_eq.trans
    (tprod_one_sub_pow_cpow_hasProd_exp z hq).tprod_eq.symm

/-- Dedekind $\eta$-function specialization of the Nekrasov--Okounkov hook-length formula at
integer exponents $z = r \in \mathbb{Z}$ for `0 < τ.im` (`Eq. (ON)`, lines 206--208). -/
theorem nekrasov_okounkov_eta_zpow_neg (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' n : ℕ,
      (∑ p : n.Partition,
        (p.hookMultiset.map fun h : ℕ ↦ 1 + ((r : ℂ) - 1) / (h : ℂ) ^ 2).prod) *
          (Complex.exp (2 * Real.pi * Complex.I * τ)) ^ n) =
      Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I * τ / 24)) * ModularForm.eta τ ^ (-r) := by
  simpa only [← dArcais_eq_sum_hookMultiset] using (eta_zpow_neg_eq_tsum_dArcais r hτ).symm

end NekrasovOkounkov

section KleinJFaber

/-- The normalized $q^n$-coefficients $c^*(n) = c(n)/744$ of Klein's $j$-invariant (`main.tex`,
line 230). -/
noncomputable def jNormalizedCoeff (K : Type*) [Field K] (n : ℕ) : K :=
  (ModularForm.jLaurentIntCoeff n : K) / 744

/-- Definitional formula for `jNormalizedCoeff`. -/
theorem jNormalizedCoeff_def (K : Type*) [Field K] (n : ℕ) :
    jNormalizedCoeff K n = (ModularForm.jLaurentIntCoeff n : K) / 744 := by
  rfl

/-- Applied definitional simplification for `jNormalizedCoeff`. -/
@[simp]
theorem jNormalizedCoeff_apply (K : Type*) [Field K] (n : ℕ) :
    jNormalizedCoeff K n = (ModularForm.jLaurentIntCoeff n : K) / 744 := by
  rfl

/-- The index-shifted normalized $q$-coefficients $c_{\mathrm{shift}}^*(n) = c(n - 1)/744$ for
$n \ge 1$ (and $0$ at $n = 0$), normalizing $q \, j(\tau) = 1 + 744 \sum_{n=1}^\infty
c_{\mathrm{shift}}^*(n) q^n$. -/
noncomputable def jShiftedNormalizedCoeff (K : Type*) [Field K] (n : ℕ) : K :=
  if n = 0 then 0 else (ModularForm.jLaurentIntCoeff (n - 1) : K) / 744

/-- Definitional formula for `jShiftedNormalizedCoeff`. -/
theorem jShiftedNormalizedCoeff_def (K : Type*) [Field K] (n : ℕ) :
    jShiftedNormalizedCoeff K n =
      if n = 0 then 0 else (ModularForm.jLaurentIntCoeff (n - 1) : K) / 744 := by
  rfl

/-- Value `jShiftedNormalizedCoeff K 0 = 0`. -/
@[simp]
theorem jShiftedNormalizedCoeff_zero (K : Type*) [Field K] :
    jShiftedNormalizedCoeff K 0 = 0 := by
  rfl

/-- Value `jShiftedNormalizedCoeff K (n + 1) = (ModularForm.jLaurentIntCoeff n : K) / 744`. -/
@[simp]
theorem jShiftedNormalizedCoeff_succ (K : Type*) [Field K] (n : ℕ) :
    jShiftedNormalizedCoeff K (n + 1) = (ModularForm.jLaurentIntCoeff n : K) / 744 := by
  rfl

/-- The polynomials $Q_{j,n}(x) = Q_n^{c^*}(x)$ attached to $c^*(n) = c(n)/744$ (`main.tex`,
lines 230--234). -/
noncomputable def qPolyJ (K : Type*) [Field K] (n : ℕ) : K[X] :=
  qPoly (jNormalizedCoeff K) n

/-- Definitional formula for `qPolyJ`. -/
theorem qPolyJ_def (K : Type*) [Field K] (n : ℕ) :
    qPolyJ K n = qPoly (jNormalizedCoeff K) n := by
  rfl

/-- Generating series identity for $Q_{j,n}(x)$ (`main.tex`, lines 231--234):
$\bigl(\sum_{n=0}^\infty Q_{j,n}(x) q^n\bigr)\bigl(1 - x \sum_{n=1}^\infty c^*(n) q^n\bigr) = 1$. -/
theorem qPolyJ_generating_series (K : Type*) [Field K] (x : K) :
    PowerSeries.mk (fun n ↦ (qPolyJ K n).eval x) *
        (1 - PowerSeries.C x * PowerSeries.mk fun n ↦ if n = 0 then 0 else jNormalizedCoeff K n) =
      1 :=
  qPoly_generating_series (jNormalizedCoeff K) x

private lemma jFaberPoly_eval_zero_generating_series (K : Type*) [CommRing K] :
    (PowerSeries.mk fun n ↦ (((ModularForm.jFaberPoly n).eval 0 : ℤ) : K)) *
        (1 + PowerSeries.mk fun n ↦
          if n = 0 then 0 else (ModularForm.jLaurentIntCoeff (n - 1) : K)) =
      1 - PowerSeries.mk fun n ↦
        if n ≤ 1 then 0 else ((n - 1 : ℕ) : K) * (ModularForm.jLaurentIntCoeff (n - 1) : K) := by
  let ev0 : ℤ[X] →+* K := Polynomial.eval₂RingHom (Int.castRingHom K) 0
  have hlhs1 :
      PowerSeries.map ev0 (PowerSeries.mk (Polynomial.faberPoly ModularForm.jLaurentIntCoeff)) =
        PowerSeries.mk fun n ↦ (((ModularForm.jFaberPoly n).eval 0 : ℤ) : K) := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ModularForm.jFaberPoly_def, ← Polynomial.coeff_zero_eq_eval_zero]
    simp [ev0]
  have hlhs2 :
      PowerSeries.map ev0
          (1 + PowerSeries.C (C (ModularForm.jLaurentIntCoeff 0) - X) * PowerSeries.X +
            PowerSeries.mk fun n ↦ match n with
              | 0 | 1 => 0 | k + 2 => C (ModularForm.jLaurentIntCoeff (k + 1))) =
        1 + PowerSeries.mk fun n ↦
          if n = 0 then 0 else (ModularForm.jLaurentIntCoeff (n - 1) : K) := by
    ext n
    rw [PowerSeries.coeff_map]
    rcases n with _ | _ | k
    · simp [ev0]
    · simp [ev0]
    · simp [ev0]
  have hrhs :
      PowerSeries.map ev0
          (1 - PowerSeries.mk fun n ↦ match n with
            | 0 | 1 => 0
            | k + 2 => C (((k + 1 : ℕ) : ℤ) * ModularForm.jLaurentIntCoeff (k + 1))) =
        1 - PowerSeries.mk fun n ↦
          if n ≤ 1 then 0 else ((n - 1 : ℕ) : K) * (ModularForm.jLaurentIntCoeff (n - 1) : K) := by
    ext n
    rw [PowerSeries.coeff_map]
    rcases n with _ | _ | k
    · simp [ev0]
    · simp [ev0]
    · simp [ev0]
  calc
    (PowerSeries.mk fun n ↦ (((ModularForm.jFaberPoly n).eval 0 : ℤ) : K)) *
        (1 + PowerSeries.mk fun n ↦
          if n = 0 then 0 else (ModularForm.jLaurentIntCoeff (n - 1) : K))
      = PowerSeries.map ev0 (PowerSeries.mk (Polynomial.faberPoly ModularForm.jLaurentIntCoeff)) *
          PowerSeries.map ev0
            (1 + PowerSeries.C (C (ModularForm.jLaurentIntCoeff 0) - X) * PowerSeries.X +
              PowerSeries.mk fun n ↦ match n with
                | 0 | 1 => 0 | k + 2 => C (ModularForm.jLaurentIntCoeff (k + 1))) := by
        rw [hlhs1, hlhs2]
    _ = PowerSeries.map ev0
          (1 - PowerSeries.mk fun n ↦ match n with
            | 0 | 1 => 0
            | k + 2 => C (((k + 1 : ℕ) : ℤ) * ModularForm.jLaurentIntCoeff (k + 1))) := by
        rw [← RingHom.map_mul]
        exact congrArg (PowerSeries.map ev0)
          (Polynomial.faberPoly_generating_series ModularForm.jLaurentIntCoeff)
    _ = 1 - PowerSeries.mk fun n ↦
          if n ≤ 1 then 0 else ((n - 1 : ℕ) : K) * (ModularForm.jLaurentIntCoeff (n - 1) : K) :=
        hrhs

private lemma jFaberPoly_deriv_zero_generating_series (K : Type*) [CommRing K] :
    (PowerSeries.mk fun n ↦ (((ModularForm.jFaberPoly n).derivative.eval 0 : ℤ) : K)) *
        (1 + PowerSeries.mk fun n ↦
          if n = 0 then 0 else (ModularForm.jLaurentIntCoeff (n - 1) : K)) =
      PowerSeries.X * PowerSeries.mk fun n ↦ (((ModularForm.jFaberPoly n).eval 0 : ℤ) : K) := by
  let φ : ℤ[X] →+* K[X] := Polynomial.mapRingHom (Int.castRingHom K)
  let B : (K[X])⟦X⟧ :=
    1 + PowerSeries.C (C (ModularForm.jLaurentIntCoeff 0 : K) - X) * PowerSeries.X +
      PowerSeries.mk fun n ↦ match n with
        | 0 | 1 => 0 | k + 2 => C (ModularForm.jLaurentIntCoeff (k + 1) : K)
  let R : (K[X])⟦X⟧ :=
    1 - PowerSeries.mk fun n ↦ match n with
      | 0 | 1 => 0 | k + 2 => C (((k + 1 : ℕ) : K) * (ModularForm.jLaurentIntCoeff (k + 1) : K))
  have hΦ_eq :
      PowerSeries.map φ (PowerSeries.mk (Polynomial.faberPoly ModularForm.jLaurentIntCoeff)) =
        PowerSeries.mk fun n ↦ (ModularForm.jFaberPoly n).map (Int.castRingHom K) := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ModularForm.jFaberPoly_def]
    rfl
  have hB_eq :
      PowerSeries.map φ
          (1 + PowerSeries.C (C (ModularForm.jLaurentIntCoeff 0) - X) * PowerSeries.X +
            PowerSeries.mk fun n ↦ match n with
              | 0 | 1 => 0 | k + 2 => C (ModularForm.jLaurentIntCoeff (k + 1))) = B := by
    ext n
    rw [PowerSeries.coeff_map]
    rcases n with _ | _ | k
    · simp [φ, B]
    · simp [φ, B]
      rfl
    · simp [φ, B]
  have hR_eq :
      PowerSeries.map φ
          (1 - PowerSeries.mk fun n ↦ match n with
            | 0 | 1 => 0
            | k + 2 => C (((k + 1 : ℕ) : ℤ) * ModularForm.jLaurentIntCoeff (k + 1))) = R := by
    ext n
    rw [PowerSeries.coeff_map]
    rcases n with _ | _ | k
    · simp [φ, R]
    · simp [φ, R]
    · simp [φ, R]
  have hmap :
      (PowerSeries.mk fun n ↦ (ModularForm.jFaberPoly n).map (Int.castRingHom K)) * B = R := by
    rw [← hΦ_eq, ← hB_eq, ← hR_eq, ← RingHom.map_mul]
    exact congrArg (PowerSeries.map φ)
      (Polynomial.faberPoly_generating_series ModularForm.jLaurentIntCoeff)
  let J : K⟦X⟧ :=
    1 + PowerSeries.mk fun n ↦ if n = 0 then 0 else (ModularForm.jLaurentIntCoeff (n - 1) : K)
  have hB_eval0 : ∀ k : ℕ, (B.coeff k).eval 0 = J.coeff k := by
    intro k
    rcases k with _ | _ | m
    · simp [B, J]
    · simp [B, J]
    · dsimp [B, J]
      rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero (m + 1)),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero,
        PowerSeries.coeff_mk, zero_add, zero_add, eval_C, map_add, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero (m + 1)), zero_add, PowerSeries.coeff_mk,
        ite_eq_right (Nat.succ_ne_zero (m + 1))]
      rfl
  have hB_deriv0 : ∀ k : ℕ, (B.coeff k).derivative.eval 0 = -(PowerSeries.X : K⟦X⟧).coeff k := by
    intro k
    rcases k with _ | _ | m
    · simp [B]
    · simp [B]
    · dsimp [B]
      simp [PowerSeries.coeff_X]
  have hR_deriv0 : ∀ n : ℕ, (R.coeff n).derivative.eval 0 = 0 := by
    intro n
    rcases n with _ | _ | m
    · simp [R]
    · simp [R]
    · dsimp [R]
      simp
  ext n
  have hn := congrArg (fun P : K[X] ↦ P.derivative.eval 0) (congrArg (PowerSeries.coeff n) hmap)
  rw [PowerSeries.coeff_mul, derivative_sum, eval_finsetSum, hR_deriv0 n] at hn
  simp_rw [PowerSeries.coeff_mk, derivative_mul, eval_add, eval_mul, hB_eval0, hB_deriv0] at hn
  rw [Finset.sum_add_distrib, add_eq_zero_iff_eq_neg] at hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have h1 :
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (PowerSeries.mk fun k ↦
            (((ModularForm.jFaberPoly k).derivative.eval 0 : ℤ) : K)).coeff ij.1 *
            J.coeff ij.2) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((ModularForm.jFaberPoly ij.1).map (Int.castRingHom K)).derivative.eval 0 *
            J.coeff ij.2 := by
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp [PowerSeries.coeff_mk, Polynomial.derivative_map]
  have h2 :
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (PowerSeries.X : K⟦X⟧).coeff ij.1 *
            (PowerSeries.mk fun k ↦ (((ModularForm.jFaberPoly k).eval 0 : ℤ) : K)).coeff ij.2) =
        -(∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((ModularForm.jFaberPoly ij.1).map (Int.castRingHom K)).eval 0 *
            -(PowerSeries.X : K⟦X⟧).coeff ij.2) := by
    rw [← PowerSeries.coeff_mul, mul_comm PowerSeries.X, PowerSeries.coeff_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp [PowerSeries.coeff_mk]
  rw [h1, h2]
  exact hn

/-- Formal generating series identity for $\sum_{n=1}^\infty \varphi_n'(0) \frac{q^n}{n} =
\frac{1}{j(\tau)}$ (`main.tex`, line 227):
$\bigl(\sum_{n=1}^\infty \frac{\varphi_n'(0)}{n} q^n\bigr)
\bigl(1 + \sum_{n=1}^\infty c(n - 1) q^n\bigr) = q$. -/
theorem jFaberPoly_deriv_zero_mul_shiftedJ {K : Type*} [Field K] [CharZero K] :
    (PowerSeries.mk fun n ↦
        if n = 0 then (0 : K)
        else (((ModularForm.jFaberPoly n).derivative.eval 0 : ℤ) : K) / (n : K)) *
      (1 + PowerSeries.mk fun n ↦
        if n = 0 then 0 else (ModularForm.jLaurentIntCoeff (n - 1) : K)) =
    PowerSeries.X := by
  let L : K⟦X⟧ := PowerSeries.mk fun n ↦
    if n = 0 then (0 : K) else (((ModularForm.jFaberPoly n).derivative.eval 0 : ℤ) : K) / (n : K)
  let J : K⟦X⟧ :=
    1 + PowerSeries.mk fun n ↦ if n = 0 then 0 else (ModularForm.jLaurentIntCoeff (n - 1) : K)
  let F0 : K⟦X⟧ := PowerSeries.mk fun n ↦ (((ModularForm.jFaberPoly n).eval 0 : ℤ) : K)
  let F1 : K⟦X⟧ := PowerSeries.mk fun n ↦ (((ModularForm.jFaberPoly n).derivative.eval 0 : ℤ) : K)
  change L * J = PowerSeries.X
  have hXL : PowerSeries.X * PowerSeries.derivative L = F1 := by
    ext n
    cases n with
    | zero =>
      simp [F1]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      have hm_ne : (m : K) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero m
      simp only [L, F1, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      rw [div_mul_cancel₀ _ hm_ne]
  have hF1J : F1 * J = PowerSeries.X * F0 := jFaberPoly_deriv_zero_generating_series K
  have hF0J : F0 * J = J - PowerSeries.X * PowerSeries.derivative J := by
    rw [jFaberPoly_eval_zero_generating_series K]
    ext n
    rcases n with _ | _ | k
    · simp [J]
    · simp [J, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    · rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero (k + 1)), zero_sub,
        PowerSeries.coeff_mk, ite_eq_right (by omega), map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative]
      simp only [J, map_add, PowerSeries.coeff_one, zero_add, PowerSeries.coeff_mk,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      push_cast
      ring
  have hleib :
      PowerSeries.X * PowerSeries.derivative (L * J) =
        (PowerSeries.X * PowerSeries.derivative L) * J +
          L * (PowerSeries.X * PowerSeries.derivative J) := by
    have hd := (PowerSeries.derivative : Derivation K K⟦X⟧ K⟦X⟧).leibniz L J
    simp only [smul_eq_mul] at hd
    rw [hd]
    ring
  have hdiff_eq :
      (PowerSeries.derivative (L * J) - 1) * J =
        (L * J - PowerSeries.X) * PowerSeries.derivative J := by
    ext n
    have hX_mul :
        PowerSeries.coeff (n + 1)
            ((PowerSeries.X * PowerSeries.derivative (L * J) - PowerSeries.X) * J) =
          PowerSeries.coeff (n + 1)
            ((L * J - PowerSeries.X) * (PowerSeries.X * PowerSeries.derivative J)) := by
      congr 1
      calc
        (PowerSeries.X * PowerSeries.derivative (L * J) - PowerSeries.X) * J
            = ((PowerSeries.X * PowerSeries.derivative L) * J) * J +
                (L * J) * (PowerSeries.X * PowerSeries.derivative J) - PowerSeries.X * J := by
              rw [hleib]; ring
        _ = (PowerSeries.X * (F0 * J)) +
              (L * J) * (PowerSeries.X * PowerSeries.derivative J) - PowerSeries.X * J := by
              rw [hXL, hF1J]; ring
        _ = (L * J - PowerSeries.X) * (PowerSeries.X * PowerSeries.derivative J) := by
              rw [hF0J]; ring
    have h1 :
        PowerSeries.coeff (n + 1)
            ((PowerSeries.X * PowerSeries.derivative (L * J) - PowerSeries.X) * J) =
          PowerSeries.coeff n ((PowerSeries.derivative (L * J) - 1) * J) := by
      have hfactor :
          (PowerSeries.X * PowerSeries.derivative (L * J) - PowerSeries.X) * J =
            PowerSeries.X * ((PowerSeries.derivative (L * J) - 1) * J) := by ring
      rw [hfactor, PowerSeries.coeff_succ_X_mul]
    have h2 :
        PowerSeries.coeff (n + 1)
            ((L * J - PowerSeries.X) * (PowerSeries.X * PowerSeries.derivative J)) =
          PowerSeries.coeff n ((L * J - PowerSeries.X) * PowerSeries.derivative J) := by
      have hfactor :
          (L * J - PowerSeries.X) * (PowerSeries.X * PowerSeries.derivative J) =
            PowerSeries.X * ((L * J - PowerSeries.X) * PowerSeries.derivative J) := by ring
      rw [hfactor, PowerSeries.coeff_succ_X_mul]
    rwa [h1, h2] at hX_mul
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp [L, PowerSeries.coeff_mul]
    | succ m =>
      have hm := congrArg (PowerSeries.coeff m) hdiff_eq
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ] at hm
      have hsum_lhs :
          (∑ x ∈ Finset.range m,
              PowerSeries.coeff x (PowerSeries.derivative (L * J) - 1) * J.coeff (m - x)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxm : x < m := Finset.mem_range.mp hx
        have hih := ih (x + 1) (by omega)
        rw [map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_one, hih]
        rcases x with _ | k
        · simp
        · simp [PowerSeries.coeff_X]
      have hsum_rhs :
          PowerSeries.coeff m ((L * J - PowerSeries.X) * PowerSeries.derivative J) = 0 := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ij hij ↦ ?_
        have hij_mem := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        have hi : ij.1 < m + 1 := by omega
        rw [map_sub, ih ij.1 hi, sub_self, zero_mul]
      rw [hsum_lhs, zero_add, Nat.sub_self, hsum_rhs] at hm
      have hJ0 : J.coeff 0 = 1 := by simp [J]
      rw [hJ0, mul_one, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_one,
        sub_eq_zero] at hm
      have hm1_ne : (m : K) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero m
      have hX_coeff : (PowerSeries.X : K⟦X⟧).coeff (m + 1) * ((m : K) + 1) =
          (if m = 0 then (1 : K) else 0) := by
        cases m <;> simp [PowerSeries.coeff_X]
      rw [← hX_coeff] at hm
      exact mul_right_cancel₀ hm1_ne hm

/-- Repaired Introduction identity for the derivatives of the Faber polynomials of $j$ at $0$
(`main.tex`, line 238): for all $n \ge 1$,
$\frac{\varphi_n'(0)}{n} = Q_{n-1}^{c_{\mathrm{shift}}^*}(-744)$. -/
theorem jFaberPoly_deriv_zero_div_eq_qPoly {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (((ModularForm.jFaberPoly n).derivative.eval 0 : ℤ) : K) / (n : K) =
      (qPoly (jShiftedNormalizedCoeff K) (n - 1)).eval (-744) := by
  let L_shift : K⟦X⟧ := PowerSeries.mk fun m ↦
    (((ModularForm.jFaberPoly (m + 1)).derivative.eval 0 : ℤ) : K) / ((m + 1 : ℕ) : K)
  let J : K⟦X⟧ :=
    1 + PowerSeries.mk fun k ↦ if k = 0 then 0 else (ModularForm.jLaurentIntCoeff (k - 1) : K)
  have hmul : (PowerSeries.X * L_shift) * J = PowerSeries.X := by
    have hL :
        (PowerSeries.mk fun k ↦
            if k = 0 then (0 : K)
            else (((ModularForm.jFaberPoly k).derivative.eval 0 : ℤ) : K) / (k : K)) =
          PowerSeries.X * L_shift := by
      ext k
      cases k with
      | zero => simp
      | succ m => simp [L_shift, PowerSeries.coeff_succ_X_mul]
    rw [← hL]
    exact jFaberPoly_deriv_zero_mul_shiftedJ
  have hinv : L_shift * J = 1 := by
    ext m
    have h1 := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X] at h1
    cases m <;> simpa using h1
  have hJ_eq :
      J = 1 - PowerSeries.C (-744 : K) *
        PowerSeries.mk fun k ↦ if k = 0 then 0 else jShiftedNormalizedCoeff K k := by
    ext k
    cases k with
    | zero => simp [J]
    | succ m =>
      have h744 : (744 : K) ≠ 0 := by norm_num
      simp only [J, map_add, PowerSeries.coeff_one, zero_add, PowerSeries.coeff_mk,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_sub, PowerSeries.coeff_C_mul,
        jShiftedNormalizedCoeff_succ]
      field_simp [h744]
      ring
  rw [hJ_eq] at hinv
  have hcoeff := coeff_eq_eval_qPoly_of_mul_eq_one (jShiftedNormalizedCoeff K) (-744) hinv (n - 1)
  rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hn] at hcoeff
  exact hcoeff

/-- Counterexample refuting the unshifted Introduction formula $\varphi_n'(0)/n = Q_{j,n}(-744)$
(`main.tex`, line 238) at $n = 1$, where $\varphi_1'(0)/1 = 1$ whereas
$Q_{j,1}(-744) = -c(1) = -196884$. -/
theorem jFaberPoly_intro_unshifted_counterexample :
    (((ModularForm.jFaberPoly 1).derivative.eval 0 : ℤ) : ℚ) / 1 ≠ (qPolyJ ℚ 1).eval (-744) := by
  rw [ModularForm.jFaberPoly_one, derivative_sub, derivative_X, derivative_ofNat, sub_zero,
    eval_one, Int.cast_one, div_one, qPolyJ_def, eval_qPoly_succ, Finset.Icc_self,
    Finset.sum_singleton, Nat.sub_self, qPoly_zero, eval_one, mul_one, jNormalizedCoeff_apply,
    ModularForm.jLaurentIntCoeff_one]
  norm_num

end KleinJFaber

end Papers.arxiv_2101_04654
