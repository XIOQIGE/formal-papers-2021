module

/- Source paper attribution (adapted work):
   Adapted from: N. Uday Kiran, "An Algebraic Approach to q-Partial Fractions and
   Sylvester Denumerants", arXiv:2104.10989, https://arxiv.org/abs/2104.10989
   (The Ramanujan Journal, DOI: 10.1007/s11139-022-00595-z). Copyright (c) 2021-2022
   N. Uday Kiran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source work; no endorsement by the original author is implied.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2104_10989.DegenerateBernoulli
public import Papers.arxiv_2104_10989.ExtendedCoverUp
public import Papers.arxiv_2104_10989.FiniteFourier

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $q$-Partial Fraction Decomposition

Formalizes Substitution Rule 2 (`\ref{eval_eval}`), the preparation lemmas (`\ref{pf_basic}`,
`\ref{pow_k}`, `\ref{gcd}`, Table 1 entries 4--5 and the two-factor exact $q$-partial fraction
theorem), and the general $q$-partial fraction decomposition (`Theorem \ref{main_qpf}`).

## Main declarations

- **Substitution Rule 2**: `polyEval_eval_of_pow_eq_one`, `polyEval_eval_rootOfUnity`.
- **Preparation lemmas and Table 1**: `polyEval_inv_one_sub_X_pow_psiPoly`,
  `polyEval_inv_one_sub_X_pow_psiPoly_eq_recipDegBernoulliPoly`,
  `polyEval_inv_psiPoly_pow_one_sub_X_pow`, `table1_inv_psiPoly_pow_counterexample`,
  `one_div_one_sub_X_pow_mul_psiPoly`, `polyEval_inv_psiPoly_psiPoly`,
  `two_factor_qpf_of_bezout`, `two_factor_qpf_cases`.
- **General $q$-partial fraction decomposition**: `qpfCoeff`, `qpfPolyPart`, `qpfWavePoly`,
  `qpfWaveSubPoly`, `qpfPolyPart_eq_polyEval`, `degree_qpfWavePoly_lt`,
  `degree_qpfWaveSubPoly_lt`, `qpf_decomposition_first`, `qpf_decomposition_second`,
  `qpfWavePoly_eq_of_r_eq_one`.

## Source correspondence (`main.tex`)

- Lemma 3.1.2 (`\label{eval_eval}`, lines 741--760): `polyEval_eval_of_pow_eq_one`,
  `polyEval_eval_rootOfUnity`.
- Table 1 entries 4--5 (lines 357--359), Eq. `(\ref{pf_basic})`, Lemma `\ref{pow_k}`,
  Lemma `\ref{gcd}`, and the two-factor theorem (lines 871--940):
  `polyEval_inv_one_sub_X_pow_psiPoly`, `polyEval_inv_psiPoly_pow_one_sub_X_pow`,
  `table1_inv_psiPoly_pow_counterexample`, `one_div_one_sub_X_pow_mul_psiPoly`,
  `polyEval_inv_psiPoly_psiPoly`, `two_factor_qpf_of_bezout`, `two_factor_qpf_cases`.
- Theorem `\ref{main_qpf}` (lines 176--197, 944--978): `qpfCoeff`, `qpfPolyPart`, `qpfWavePoly`,
  `qpfWaveSubPoly`, `qpfPolyPart_eq_polyEval`, `degree_qpfWavePoly_lt`,
  `degree_qpfWaveSubPoly_lt`, `qpf_decomposition_first`, `qpf_decomposition_second`,
  `qpfWavePoly_eq_of_r_eq_one`.

## Formalization Notes

- Table 1 entry 5 (line 359) prints the leading factor `\frac{1}{m}` instead of `\frac{1}{m^r}`
  for `\mathrm{eval}(1 / \Psi_m(x)^r; (1 - x)^{k + 1})`, refuted at `m = 2, r = 2, k = 0` by
  `table1_inv_psiPoly_pow_counterexample` and repaired in `polyEval_inv_psiPoly_pow_one_sub_X_pow`.
-/

public section

namespace Papers.arxiv_2104_10989

open scoped Papers.arxiv_2104_10989

/-! ### Section 1: Substitution Rule 2 -/

section SubstitutionRule2

open Polynomial

private lemma map_psiPoly {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (b : ℕ) :
    (psiPoly K b).map φ = psiPoly L b := by simp [psiPoly_def, Polynomial.map_sum]

/-- General **Substitution Rule 2**: if `g` is coprime to `Ψ_b(X)` over a field `K`, `1 ≤ r`,
and `ζ ≠ 1` is a `b`-th root of unity in an extension field `L`, then evaluating
`polyEval f g (Ψ_b(X)^r)` at `ζ` gives `f(ζ) / g(ζ)`. -/
theorem polyEval_eval_of_pow_eq_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f g : K[X]) {b r : ℕ} (hr : 1 ≤ r) (hcop : IsCoprime g (psiPoly K b))
    {ζ : L} (hpow : ζ ^ b = 1) (hne : ζ ≠ 1) :
    ((polyEval f g (psiPoly K b ^ r)).map (algebraMap K L)).eval ζ =
      (f.map (algebraMap K L)).eval ζ / (g.map (algebraMap K L)).eval ζ := by
  obtain ⟨α, β, hbez⟩ := hcop.pow_right (n := r)
  have hpsi : ((psiPoly K b ^ r).map (algebraMap K L)).eval ζ = 0 := by
    rw [Polynomial.map_pow, map_psiPoly, eval_pow,
      psiPoly_eval_eq_zero_of_pow_eq_one hpow hne, zero_pow (by omega)]
  have hαg : (α.map (algebraMap K L)).eval ζ * (g.map (algebraMap K L)).eval ζ = 1 := by
    have h := congrArg (fun p : K[X] ↦ (p.map (algebraMap K L)).eval ζ) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
      eval_one, hpsi, mul_zero, add_zero] at h
    exact h
  have hg0 : (g.map (algebraMap K L)).eval ζ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hαg; exact zero_ne_one hαg
  have hdiv : psiPoly K b ^ r * (α * f / psiPoly K b ^ r) + polyEval f g (psiPoly K b ^ r) =
      α * f := by
    rw [polyEval_eq_of_isCoprime hbez]; exact EuclideanDomain.div_add_mod (α * f) (psiPoly K b ^ r)
  have heval := congrArg (fun p : K[X] ↦ (p.map (algebraMap K L)).eval ζ) hdiv
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hpsi, zero_mul,
    zero_add] at heval
  rw [heval, eq_div_iff hg0]; linear_combination (f.map (algebraMap K L)).eval ζ * hαg

/-- **Substitution Rule 2** at complex `b`-th roots of unity `ξ_b^l` (`1 ≤ l < b`): evaluating
`polyEval f g (Ψ_b(X)^r)` at `rootOfUnity b ^ l` gives `f(ξ_b^l) / g(ξ_b^l)`. -/
theorem polyEval_eval_rootOfUnity (f g : ℚ[X]) {b r l : ℕ} (hr : 1 ≤ r)
    (hcop : IsCoprime g (psiPoly ℚ b)) (hl1 : 1 ≤ l) (hlb : l < b) :
    ((polyEval f g (psiPoly ℚ b ^ r)).map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ l) =
      (f.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ l) /
        (g.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ l) := by
  have hζ := isPrimitiveRoot_rootOfUnity (by omega : 1 ≤ b)
  exact polyEval_eval_of_pow_eq_one f g hr hcop
    (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
    (hζ.pow_ne_one_of_pos_of_lt (by omega) hlb)

end SubstitutionRule2

/-! ### Section 2: Preparation Lemmas, Table 1 Entries 4--5, and Lemma `gcd` -/

section PreparationPoly

open Polynomial

private lemma one_sub_X_ne_zero {K : Type*} [Field K] : (1 - X : K[X]) ≠ 0 := fun h ↦ by
  have hc := congrArg (eval (0 : K)) h; simp at hc

private lemma degree_one_sub_X {K : Type*} [Field K] :
    (1 - X : K[X]).degree = (1 : WithBot ℕ) := by
  rw [sub_eq_add_neg, add_comm, degree_add_eq_left_of_degree_lt (by
    rw [degree_neg, degree_X, degree_one]; exact zero_lt_one), degree_neg, degree_X]

private lemma degree_one_sub_X_pow {K : Type*} [Field K] (k : ℕ) :
    ((1 - X : K[X]) ^ k).degree = (k : WithBot ℕ) := by
  rw [degree_pow, degree_one_sub_X, nsmul_eq_mul, mul_one]

private lemma degree_one_sub_X_pow_poly {K : Type*} [Field K] {b : ℕ} (hb : 1 ≤ b) :
    (1 - X ^ b : K[X]).degree = (b : WithBot ℕ) := by
  rw [sub_eq_add_neg, add_comm, degree_add_eq_left_of_degree_lt (by
    rw [degree_neg, degree_X_pow, degree_one]; exact WithBot.coe_lt_coe.mpr hb),
    degree_neg, degree_X_pow]

private lemma one_sub_X_pow_ne_zero {K : Type*} [Field K] {b : ℕ} (hb : 1 ≤ b) :
    (1 - X ^ b : K[X]) ≠ 0 := fun h ↦ by
  have hd := degree_one_sub_X_pow_poly (K := K) hb
  rw [h, degree_zero] at hd; exact WithBot.bot_ne_coe hd

private lemma coe_ps_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    ((∑ i ∈ s, f i : ℚ[X]) : PowerSeries ℚ) = ∑ i ∈ s, (f i : PowerSeries ℚ) :=
  map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f s

private lemma coe_ps_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    ((∏ i ∈ s, f i : ℚ[X]) : PowerSeries ℚ) = ∏ i ∈ s, (f i : PowerSeries ℚ) :=
  map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f s

private lemma one_sub_X_pow_dvd_X_pow_sub_mod {K : Type*} [Field K] (d k : ℕ) :
    (1 - X ^ d : K[X]) ∣ X ^ k - X ^ (k % d) := by
  have hsub := sub_dvd_pow_sub_pow (X ^ d : K[X]) 1 (k / d)
  rw [one_pow, ← pow_mul] at hsub
  have hneg : (1 - X ^ d : K[X]) ∣ X ^ (d * (k / d)) - 1 :=
    neg_dvd.mp (by simpa [neg_sub] using hsub)
  conv_rhs => lhs; rw [← Nat.div_add_mod k d, add_comm, pow_add]
  simpa [mul_sub, mul_one] using dvd_mul_of_dvd_right hneg (X ^ (k % d))

private lemma psiPoly_dvd_X_pow_sub_mod {K : Type*} [Field K] (d k : ℕ) :
    psiPoly K d ∣ (X ^ k : K[X]) - X ^ (k % d) :=
  dvd_trans ⟨1 - X, (one_sub_X_mul_psiPoly d).symm.trans (mul_comm _ _)⟩
    (one_sub_X_pow_dvd_X_pow_sub_mod d k)

private lemma polyEval_eq_of_dvd_mul_sub {K : Type*} [Field K] {r s a h : K[X]}
    (hcop : IsCoprime s a) (hdvd : a ∣ s * h - r) (hdeg : h.degree < a.degree) :
    polyEval r s a = h := by
  have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  obtain ⟨α, β, hbez⟩ := hcop; obtain ⟨q, hq⟩ := hdvd
  have hsub : a ∣ α * r - h := ⟨-(α * q + β * h), by linear_combination h * hbez - α * hq⟩
  rw [polyEval_eq_of_isCoprime hbez, mod_eq_of_dvd_sub hsub, (mod_eq_self_iff ha0).mpr hdeg]

private lemma comp_one_sub_X_invol (p : ℚ[X]) : (p.comp (1 - X)).comp (1 - X) = p := by
  rw [comp_assoc, sub_comp, one_comp, X_comp, sub_sub_cancel, comp_X]

private lemma one_sub_X_pow_dvd_iff (p : ℚ[X]) (N : ℕ) :
    (1 - X) ^ N ∣ p ↔ ∀ j < N, (p.comp (1 - X)).coeff j = 0 := by
  refine ⟨fun ⟨q, hq⟩ j hj ↦ ?_, fun h ↦ ?_⟩
  · have hcomp : p.comp (1 - X) = X ^ N * q.comp (1 - X) := by
      have hc := congrArg (fun r : ℚ[X] ↦ r.comp (1 - X)) hq
      simpa [mul_comp, pow_comp, sub_comp, one_comp, X_comp] using hc
    exact (X_pow_dvd_iff.mp ⟨q.comp (1 - X), hcomp⟩) j hj
  · obtain ⟨q, hq⟩ := X_pow_dvd_iff.mpr h
    refine ⟨q.comp (1 - X), ?_⟩
    have hc := congrArg (fun r : ℚ[X] ↦ r.comp (1 - X)) hq
    simpa [comp_one_sub_X_invol, mul_comp, pow_comp, X_comp] using hc

private lemma polyEval_one_sub_X_pow_of_series {A P : ℚ[X]} {N : ℕ} {S : PowerSeries ℚ}
    (hcop : IsCoprime A ((1 - X) ^ N))
    (hAS : ((A.comp (1 - X) : ℚ[X]) : PowerSeries ℚ) * S =
      ((P.comp (1 - X) : ℚ[X]) : PowerSeries ℚ)) :
    polyEval P A ((1 - X) ^ N) =
      ∑ j ∈ Finset.range N, C (PowerSeries.coeff j S) * (1 - X) ^ j := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp [polyEval_def]
  let Q : ℚ[X] := ∑ j ∈ Finset.range N, C (PowerSeries.coeff j S) * (1 - X) ^ j
  have hdeg : Q.degree < ((1 - X : ℚ[X]) ^ N).degree := by
    rw [degree_one_sub_X_pow]
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun j hj ↦ ?_)
    have hcmul : (C (PowerSeries.coeff j S) * (1 - X : ℚ[X]) ^ j).degree ≤
        ((1 - X : ℚ[X]) ^ j).degree := by
      by_cases hc : PowerSeries.coeff j S = 0
      · simp [hc]
      · rw [degree_mul, degree_C hc, zero_add]
    exact hcmul.trans_lt
      (by rw [degree_one_sub_X_pow]; exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  have hdvd : (1 - X) ^ N ∣ A * Q - P := by
    rw [one_sub_X_pow_dvd_iff]; intro j hj
    have hQcomp : Q.comp (1 - X) = ∑ t ∈ Finset.range N, C (PowerSeries.coeff t S) * X ^ t := by
      simp [Q, Polynomial.sum_comp]
    have hcoeffQ : ∀ t ≤ j, PowerSeries.coeff t ((Q.comp (1 - X) : ℚ[X]) : PowerSeries ℚ) =
        PowerSeries.coeff t S := fun t ht ↦ by
      rw [Polynomial.coeff_coe, hQcomp, finsetSum_coeff]
      have hterm : ∀ i ∈ Finset.range N,
          (C (PowerSeries.coeff i S) * X ^ i).coeff t =
            if i = t then PowerSeries.coeff t S else 0 := fun i _ ↦ by
        rw [coeff_C_mul_X_pow]
        by_cases h : i = t
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hprod_eq : ((A * Q).comp (1 - X)).coeff j =
        PowerSeries.coeff j (((A.comp (1 - X) : ℚ[X]) : PowerSeries ℚ) * S) := by
      rw [← Polynomial.coeff_coe, mul_comp, Polynomial.coe_mul, PowerSeries.coeff_mul,
        PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
      rw [hcoeffQ xy.2 (by have := Finset.mem_antidiagonal.mp hxy; omega)]
    rw [sub_comp, coeff_sub, hprod_eq, hAS, Polynomial.coeff_coe, sub_self]
  exact polyEval_eq_of_dvd_mul_sub hcop hdvd hdeg

private lemma iterate_deriv_add (a : ℕ) (p q : ℚ[X]) :
    derivative^[a] (p + q) = derivative^[a] p + derivative^[a] q := by
  induction a with | zero => rfl | succ a ih => simp [Function.iterate_succ_apply', ih]

private lemma coeff_comp_one_sub_X_eq_deriv (p : ℚ[X]) (a : ℕ) :
    (p.comp (1 - X)).coeff a = (-1 : ℚ) ^ a * (derivative^[a] p).eval 1 / (a.factorial : ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, iterate_deriv_add, eval_add]; ring
  | monomial d c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, coeff_C_mul,
      iterate_derivative_C_mul, eval_mul, eval_C, iterate_derivative_X_pow_eq_natCast_mul,
      eval_mul, eval_natCast, eval_pow, eval_X, one_pow, mul_one]
    have hcoeff : ((1 - X : ℚ[X]) ^ d).coeff a = (-1 : ℚ) ^ a * (d.choose a : ℚ) := by
      rw [sub_eq_add_neg, add_pow, finsetSum_coeff]
      have hterm : ∀ j ∈ Finset.range (d + 1),
          ((1 : ℚ[X]) ^ j * (-X) ^ (d - j) * ((d.choose j : ℕ) : ℚ[X])).coeff a =
            if d - j = a then (-1 : ℚ) ^ a * (d.choose a : ℚ) else 0 := fun j hj ↦ by
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [one_pow, one_mul, neg_eq_neg_one_mul, mul_pow, show (-1 : ℚ[X]) = C (-1) by simp,
          ← C_pow, ← C_eq_natCast, mul_right_comm, ← C_mul, coeff_C_mul_X_pow]
        by_cases h : d - j = a
        · rw [ite_eq_left h.symm, ite_eq_left h, ← h,
            Nat.choose_symm_of_eq_add (by omega : d = j + (d - j))]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
      rw [Finset.sum_congr rfl hterm]
      by_cases had : a ≤ d
      · rw [Finset.sum_eq_single (d - a) (fun j hj hne ↦ by
          rw [Finset.mem_range] at hj; exact ite_eq_right (by omega))
          (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)]
        simp [Nat.sub_sub_self had]
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; exact ite_eq_right (by omega)]
        simp [Nat.choose_eq_zero_of_lt (by omega : d < a)]
    have hdesc : (d.descFactorial a : ℚ) = (a.factorial : ℚ) * (d.choose a : ℚ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose d a
    rw [hcoeff, hdesc]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)]

/-- **Table 1, Entry 5 (repaired)**: for `1 ≤ m` and any `r, k : ℕ`,
`polyEval 1 (Ψ_m(X)^r) ((1 - X)^(k + 1))` has leading factor `(m : ℚ)⁻¹ ^ r` (rather than `m⁻¹`). -/
theorem polyEval_inv_psiPoly_pow_one_sub_X_pow {m : ℕ} (hm : 1 ≤ m) (r k : ℕ) :
    polyEval 1 (psiPoly ℚ m ^ r) ((1 - X) ^ (k + 1)) =
      C ((m : ℚ)⁻¹ ^ r) * ∑ j ∈ Finset.range (k + 1),
        C ((-1 : ℚ) ^ j * recipDegBernoulliOrder r m j / (j.factorial : ℚ)) * (1 - X) ^ j := by
  let S : PowerSeries ℚ := PowerSeries.C ((m : ℚ)⁻¹ ^ r) *
    PowerSeries.mk fun t ↦ (-1 : ℚ) ^ t * recipDegBernoulliOrder r m t / (t.factorial : ℚ)
  have hAS : (((psiPoly ℚ m ^ r).comp (1 - X) : ℚ[X]) : PowerSeries ℚ) * S =
      (((1 : ℚ[X]).comp (1 - X) : ℚ[X]) : PowerSeries ℚ) := by
    rw [pow_comp, Polynomial.coe_pow, one_comp, Polynomial.coe_one]
    dsimp only [S]
    rw [mul_left_comm, psiPoly_comp_one_sub_X_pow_mul_recipDegBernoulliOrder hm,
      ← map_mul, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_pow, map_one]
  rw [polyEval_one_sub_X_pow_of_series (((isCoprime_one_sub_X_psiPoly hm).symm.pow_left).pow_right)
    hAS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by
    simp only [S, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, map_mul, mul_assoc]

/-- Counterexample refuting the literal `\frac{1}{m}` factor in Table 1 entry 5 (line 359) at
`m = 2, r = 2, k = 0`: `polyEval 1 (Ψ_2(X)^2) (1 - X) = 1 / 4 ≠ 1 / 2`. -/
theorem table1_inv_psiPoly_pow_counterexample :
    polyEval 1 (psiPoly ℚ 2 ^ 2) (1 - X) ≠
      C ((2 : ℚ)⁻¹) * C (recipDegBernoulliOrder 2 2 0) := by
  have h := polyEval_inv_psiPoly_pow_one_sub_X_pow (m := 2) (by omega) 2 0
  rw [zero_add, pow_one, Finset.range_one, Finset.sum_singleton] at h
  simp only [pow_zero, recipDegBernoulliOrder_zero_right, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_one, C_1] at h
  intro heq
  have hv := congrArg (eval 0) (h.symm.trans heq)
  simp only [recipDegBernoulliOrder_zero_right, eval_mul, eval_C] at hv
  norm_num at hv

private lemma one_sub_X_pow_mul_q_bezout {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (-C ((m : ℚ)⁻¹) * (X * (psiPoly ℚ m).derivative)) ^ k * (1 - X) ^ k +
      ((C ((m : ℚ)⁻¹) * X + (1 - X)) *
        ∑ j ∈ Finset.range k, (-C ((m : ℚ)⁻¹) * (X * (psiPoly ℚ m).derivative) * (1 - X)) ^ j) *
      psiPoly ℚ m = 1 := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv := congrArg (fun p : ℚ[X] ↦ X * derivative p) (one_sub_X_mul_psiPoly (R := ℚ) m)
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, zero_sub,
    derivative_X_pow] at hderiv
  rw [show (X : ℚ[X]) * -(C (m : ℚ) * X ^ (m - 1)) = -C (m : ℚ) * X ^ m by
        rw [mul_neg, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm, neg_mul],
      show (X : ℚ[X]) ^ m = 1 - (1 - X) * psiPoly ℚ m by
        rw [one_sub_X_mul_psiPoly]; ring] at hderiv
  have hinv : C (m : ℚ)⁻¹ * C (m : ℚ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hm0, C_1]
  have hid : -C (m : ℚ)⁻¹ * (X * (-1 * psiPoly ℚ m + (1 - X) * (psiPoly ℚ m).derivative) -
      (-C (m : ℚ) * (1 - (1 - X) * psiPoly ℚ m))) = 0 := by rw [hderiv]; simp
  let q : ℚ[X] := -C ((m : ℚ)⁻¹) * (X * (psiPoly ℚ m).derivative)
  let β : ℚ[X] := C ((m : ℚ)⁻¹) * X + (1 - X)
  have h1 : q * (1 - X) + β * psiPoly ℚ m = 1 := by
    dsimp only [q, β]; linear_combination hid + (1 - (1 - X) * psiPoly ℚ m) * hinv
  have hgeom : (1 - q * (1 - X)) * ∑ j ∈ Finset.range k, (q * (1 - X)) ^ j =
      1 - (q * (1 - X)) ^ k := by rw [mul_comm, geom_sum_mul_neg]
  have h1q : 1 - q * (1 - X) = β * psiPoly ℚ m := by linear_combination -h1
  rw [h1q] at hgeom
  change q ^ k * (1 - X) ^ k + (β * ∑ j ∈ Finset.range k, (q * (1 - X)) ^ j) * psiPoly ℚ m = 1
  linear_combination hgeom - mul_pow q (1 - X) k

/-- **Table 1, Entry 4**: for `1 ≤ m` and `1 ≤ k`,
`polyEval 1 ((1 - X)^k) (Ψ_m(X)) = f_k^{(m)}(X)`. -/
theorem polyEval_inv_one_sub_X_pow_psiPoly {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    polyEval 1 ((1 - X) ^ k) (psiPoly ℚ m) = fPoly m k := by
  rw [polyEval_eq_of_isCoprime (one_sub_X_pow_mul_q_bezout hm k), mul_one, fPoly_def,
    ite_eq_right (by omega)]

/-- **Table 1, Entry 4 (Bernoulli polynomial form)**: for `1 ≤ m` and `1 ≤ k`,
`polyEval 1 ((1 - X)^k) (Ψ_m(X)) = ((-1)^k / k!) * \tilde{\beta}_k(m, X)`. -/
theorem polyEval_inv_one_sub_X_pow_psiPoly_eq_recipDegBernoulliPoly {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    polyEval 1 ((1 - X) ^ k) (psiPoly ℚ m) =
      C ((-1 : ℚ) ^ k / (k.factorial : ℚ)) * recipDegBernoulliPoly m k := by
  rw [polyEval_inv_one_sub_X_pow_psiPoly hm hk, recipDegBernoulliPoly_def, ← mul_assoc, ← C_mul]
  have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; simp
  have hc : (-1 : ℚ) ^ k / (k.factorial : ℚ) * ((-1 : ℚ) ^ k * (k.factorial : ℚ)) = 1 := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]; linear_combination hsq
  rw [hc, C_1, one_mul]

/-- **Lemma `gcd` (Section 4)**: for any field `K` and `a * m = b * n + 1`,
`polyEval 1 (Ψ_m(X)) (Ψ_n(X)) = (∑ j < a, X ^ ((j * m) % n)) % Ψ_n(X)`. -/
theorem polyEval_inv_psiPoly_psiPoly {K : Type*} [Field K] {m n a b : ℕ}
    (hab : a * m = b * n + 1) :
    polyEval 1 (psiPoly K m) (psiPoly K n) =
      (∑ j ∈ Finset.range a, (X : K[X]) ^ ((j * m) % n)) % psiPoly K n := by
  let A : K[X] := ∑ j ∈ Finset.range a, (X ^ m) ^ j
  let B : K[X] := ∑ j ∈ Finset.range b, (X ^ n) ^ j
  have hbez : A * psiPoly K m + (-X * B) * psiPoly K n = 1 := by
    refine mul_left_cancel₀ (one_sub_X_ne_zero (K := K)) ?_
    rw [show (1 - X) * (A * psiPoly K m + (-X * B) * psiPoly K n) =
          (1 - X) * psiPoly K m * A - X * ((1 - X) * psiPoly K n * B) by ring,
        show (1 - X) * psiPoly K m * A = 1 - X ^ (a * m) by
          rw [one_sub_X_mul_psiPoly, mul_comm (1 - X ^ m), geom_sum_mul_neg, ← pow_mul, mul_comm],
        show (1 - X) * psiPoly K n * B = 1 - X ^ (b * n) by
          rw [one_sub_X_mul_psiPoly, mul_comm (1 - X ^ n), geom_sum_mul_neg, ← pow_mul, mul_comm],
        hab, pow_add, pow_one]
    ring
  rw [polyEval_eq_of_isCoprime hbez, mul_one]
  refine mod_eq_of_dvd_sub ?_
  rw [show A = ∑ j ∈ Finset.range a, (X : K[X]) ^ (j * m) from
    Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm], ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun j _ ↦ psiPoly_dvd_X_pow_sub_mod n (j * m)

end PreparationPoly

section PreparationRatFunc

open RatFunc
open scoped Polynomial

/-- **Lemma `pow_k` (Eq. `pf_basic` / `pf_k`)**: for `1 ≤ m` and `1 ≤ k`, in `RatFunc ℚ`,
`1 / ((1 - X)^k * Ψ_m(X)) = m⁻¹ * ∑ j < k, f_j^{(m)}(1) / (1 - X)^{k - j} + f_k^{(m)}(X) / Ψ_m(X)`.
-/
theorem one_div_one_sub_X_pow_mul_psiPoly {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (1 : RatFunc ℚ) / ((1 - X) ^ k * algebraMap ℚ[X] (RatFunc ℚ) (psiPoly ℚ m)) =
      C ((m : ℚ)⁻¹) * ∑ j ∈ Finset.range k, C ((fPoly m j).eval 1) / (1 - X) ^ (k - j) +
        algebraMap ℚ[X] (RatFunc ℚ) (fPoly m k) / algebraMap ℚ[X] (RatFunc ℚ) (psiPoly ℚ m) := by
  have h1X_ne : (1 - X : RatFunc ℚ) ≠ 0 := by
    simpa [map_sub, map_one, algebraMap_X] using
      RatFunc.algebraMap_ne_zero (one_sub_X_ne_zero (K := ℚ))
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hfk0 : fPoly 1 k = 0 := by simp [fPoly_def, Nat.ne_of_gt hk]
    have hsum : ∑ j ∈ Finset.range k, C ((fPoly 1 j).eval 1) / (1 - X) ^ (k - j) =
        1 / (1 - X) ^ k := by
      rw [Finset.sum_eq_single 0 (fun j _ hj0 ↦ by simp [fPoly_def, hj0])
        (fun h0 ↦ absurd (Finset.mem_range.mpr hk) h0)]
      simp
    rw [hfk0, hsum]; simp [one_div]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    let p : Bool → ℚ[X] := Bool.rec (psiPoly ℚ m) ((1 - Polynomial.X) ^ (k' + 1))
    have hcop0 : IsCoprime ((1 - Polynomial.X) ^ (k' + 1)) (psiPoly ℚ m) :=
      (isCoprime_one_sub_X_psiPoly hm).pow_left
    have hcop : ((Finset.univ : Finset Bool) : Set Bool).Pairwise
        fun i j ↦ IsCoprime (p i) (p j) := by
      simp [p, Set.pairwise_insert, hcop0, hcop0.symm]
    have hdeg1 : ((1 - Polynomial.X : ℚ[X]) ^ (k' + 1)).degree = ((k' + 1 : ℕ) : WithBot ℕ) :=
      degree_one_sub_X_pow (k' + 1)
    have hdeg2 : (psiPoly ℚ m).degree = ((m - 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (psiPoly_ne_zero hm), natDegree_psiPoly hm]
    have hp_deg : ∀ i ∈ (Finset.univ : Finset Bool), 0 < (p i).degree := fun i _ ↦ by
      cases i
      · exact hdeg2 ▸ Nat.cast_pos.mpr (by omega)
      · exact hdeg1 ▸ Nat.cast_pos.mpr (Nat.succ_pos k')
    have hprod_deg : (1 : ℚ[X]).degree < (∏ i ∈ (Finset.univ : Finset Bool), p i).degree := by
      rw [Fintype.prod_bool, Polynomial.degree_one, Polynomial.degree_mul]
      dsimp [p]; rw [hdeg1, hdeg2, ← Nat.cast_add]
      exact Nat.cast_pos.mpr (by omega)
    have hcov := div_prod_eq_sum_polyEval (K := ℚ) (f := 1) hcop hp_deg hprod_deg
    have heT : (Finset.univ : Finset Bool).erase true = {false} := by decide
    have heF : (Finset.univ : Finset Bool).erase false = {true} := by decide
    rw [Fintype.prod_bool, Fintype.sum_bool, heT, heF] at hcov
    dsimp [p] at hcov
    simp only [Finset.prod_singleton, map_one, map_pow, map_sub, algebraMap_X] at hcov
    rw [hcov, polyEval_inv_one_sub_X_pow_psiPoly hm (Nat.succ_pos k')]
    congr 1
    have hev := polyEval_inv_psiPoly_pow_one_sub_X_pow hm 1 k'
    simp only [pow_one, recipDegBernoulliOrder_one_left] at hev
    rw [hev, map_mul, algebraMap_C, map_sum, mul_div_assoc, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [map_mul, algebraMap_C, map_pow, map_sub, map_one, algebraMap_X, ← fPoly_eval_one hm j]
    rw [show (1 - X : RatFunc ℚ) ^ (k' + 1) = (1 - X) ^ (k' + 1 - j) * (1 - X) ^ j by
      rw [← pow_add, Nat.sub_add_cancel (by omega)], mul_div_mul_right _ _ (pow_ne_zero j h1X_ne)]

private lemma two_factor_poly_identity {m n a b : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hab : a * m = b * n + 1) :
    (∑ j ∈ Finset.range a, (Polynomial.X : ℚ[X]) ^ ((j * m) % n)) * psiPoly ℚ m -
      (∑ j ∈ Finset.range b, (Polynomial.X : ℚ[X]) ^ ((j * n + 1) % m)) * psiPoly ℚ n = 1 := by
  let P : ℚ[X] := ∑ j ∈ Finset.range a, Polynomial.X ^ ((j * m) % n)
  let Q : ℚ[X] := ∑ j ∈ Finset.range b, Polynomial.X ^ ((j * n + 1) % m)
  let E : ℚ[X] := P * psiPoly ℚ m - Q * psiPoly ℚ n - 1
  have h1X_ne : (1 - Polynomial.X : ℚ[X]) ≠ 0 := one_sub_X_ne_zero
  have hdvd_1X : (1 - Polynomial.X : ℚ[X]) ∣ E := by
    have hev1 : E.eval 1 = 0 := by
      simp only [E, P, Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finsetSum,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, eval_one_psiPoly, Polynomial.eval_one]
      have hcast : (a : ℚ) * m = (b : ℚ) * n + 1 := by exact_mod_cast hab
      linarith
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev1
    exact ⟨-q, by rw [hq, Polynomial.C_1]; ring⟩
  have hdvd_n : psiPoly ℚ n ∣ E := by
    let A : ℚ[X] := ∑ j ∈ Finset.range a, (Polynomial.X ^ m) ^ j
    have hA_mul : A * (1 - Polynomial.X ^ m) = 1 - Polynomial.X ^ (a * m) := by
      rw [geom_sum_mul_neg, ← pow_mul, mul_comm m a]
    have hPA : (1 - Polynomial.X ^ n : ℚ[X]) ∣ P - A := by
      dsimp only [P, A]
      rw [show (∑ j ∈ Finset.range a, ((Polynomial.X : ℚ[X]) ^ m) ^ j) =
            ∑ j ∈ Finset.range a, Polynomial.X ^ (j * m) from
          Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm], ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun j _ ↦
        dvd_neg.mp (by simpa [neg_sub] using one_sub_X_pow_dvd_X_pow_sub_mod (K := ℚ) n (j * m))
    have hbn : (1 - Polynomial.X ^ n : ℚ[X]) ∣
        (1 - Polynomial.X ^ (a * m)) - (1 - Polynomial.X) := by
      rw [hab, show (1 - Polynomial.X ^ (b * n + 1) : ℚ[X]) - (1 - Polynomial.X) =
        -(Polynomial.X * (Polynomial.X ^ (b * n) - 1)) by rw [pow_add, pow_one]; ring]
      have hsub := sub_dvd_pow_sub_pow (Polynomial.X ^ n : ℚ[X]) 1 b
      rw [one_pow, ← pow_mul, mul_comm n b] at hsub
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (neg_dvd.mp (by simpa [neg_sub] using hsub)) _)
    have hEeq : (1 - Polynomial.X) * E = (P - A) * (1 - Polynomial.X ^ m) -
        Q * (1 - Polynomial.X ^ n) + ((1 - Polynomial.X ^ (a * m)) - (1 - Polynomial.X)) := by
      have h1 := one_sub_X_mul_psiPoly (R := ℚ) m
      have h2 := one_sub_X_mul_psiPoly (R := ℚ) n
      dsimp only [E]; linear_combination P * h1 - Q * h2 + hA_mul
    have hd1 : (1 - Polynomial.X ^ n : ℚ[X]) ∣ (1 - Polynomial.X) * E :=
      hEeq ▸ dvd_add (dvd_sub (dvd_mul_of_dvd_left hPA _) (dvd_mul_left _ _)) hbn
    rw [← one_sub_X_mul_psiPoly] at hd1; exact (mul_dvd_mul_iff_left h1X_ne).mp hd1
  have hdvd_m : psiPoly ℚ m ∣ E := by
    let B : ℚ[X] := ∑ j ∈ Finset.range b, Polynomial.X * (Polynomial.X ^ n) ^ j
    have hB_mul : B * (1 - Polynomial.X ^ n) = Polynomial.X - Polynomial.X ^ (b * n + 1) := by
      rw [show B = Polynomial.X * ∑ j ∈ Finset.range b, (Polynomial.X ^ n) ^ j from
        (Finset.mul_sum _ _ _).symm, mul_assoc, geom_sum_mul_neg, ← pow_mul, mul_comm n b,
        pow_add, pow_one]; ring
    have hQB : (1 - Polynomial.X ^ m : ℚ[X]) ∣ Q - B := by
      dsimp only [Q, B]
      rw [show (∑ j ∈ Finset.range b, Polynomial.X * ((Polynomial.X : ℚ[X]) ^ n) ^ j) =
            ∑ j ∈ Finset.range b, Polynomial.X ^ (j * n + 1) from
          Finset.sum_congr rfl fun j _ ↦ by
            rw [← pow_mul, mul_comm n j, pow_add, pow_one, mul_comm], ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun j _ ↦
        dvd_neg.mp (by simpa [neg_sub] using one_sub_X_pow_dvd_X_pow_sub_mod (K := ℚ) m (j * n + 1))
    have ham : (1 - Polynomial.X ^ m : ℚ[X]) ∣ Polynomial.X ^ (b * n + 1) - 1 := by
      rw [← hab]
      have hsub := sub_dvd_pow_sub_pow (Polynomial.X ^ m : ℚ[X]) 1 a
      rw [one_pow, ← pow_mul, mul_comm m a] at hsub
      exact neg_dvd.mp (by simpa [neg_sub] using hsub)
    have hEeq : (1 - Polynomial.X) * E = P * (1 - Polynomial.X ^ m) -
        (Q - B) * (1 - Polynomial.X ^ n) + (Polynomial.X ^ (b * n + 1) - 1) := by
      have h1 := one_sub_X_mul_psiPoly (R := ℚ) m
      have h2 := one_sub_X_mul_psiPoly (R := ℚ) n
      dsimp only [E]; linear_combination P * h1 - Q * h2 - hB_mul
    have hd1 : (1 - Polynomial.X ^ m : ℚ[X]) ∣ (1 - Polynomial.X) * E :=
      hEeq ▸ dvd_add (dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left hQB _)) ham
    rw [← one_sub_X_mul_psiPoly] at hd1; exact (mul_dvd_mul_iff_left h1X_ne).mp hd1
  have hcop_mn : Nat.Coprime m n := Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_right m n) b)).mp
      (hab ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left m n) a)))
  have hdvd_prod : (1 - Polynomial.X) * (psiPoly ℚ m * psiPoly ℚ n) ∣ E :=
    ((isCoprime_one_sub_X_psiPoly hm).mul_right (isCoprime_one_sub_X_psiPoly hn)).mul_dvd
      hdvd_1X ((isCoprime_psiPoly hcop_mn hm hn).mul_dvd hdvd_m hdvd_n)
  have hdeg_P : P.degree < (n : WithBot ℕ) := (Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦ by
      rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (Nat.mod_lt _ hn))
  have hdeg_Q : Q.degree < (m : WithBot ℕ) := (Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun j _ ↦ by
      rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (Nat.mod_lt _ hm))
  have hdeg_pm : (psiPoly ℚ m).degree = ((m - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (psiPoly_ne_zero hm), natDegree_psiPoly hm]
  have hdeg_pn : (psiPoly ℚ n).degree = ((n - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (psiPoly_ne_zero hn), natDegree_psiPoly hn]
  have hdeg_prod : ((1 - Polynomial.X) * (psiPoly ℚ m * psiPoly ℚ n)).degree =
      ((m + n - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_mul, Polynomial.degree_mul, degree_one_sub_X, hdeg_pm, hdeg_pn,
      show (1 : WithBot ℕ) = ((1 : ℕ) : WithBot ℕ) from rfl, ← Nat.cast_add, ← Nat.cast_add]
    exact congrArg Nat.cast (by omega)
  have hdeg_E : E.degree < ((1 - Polynomial.X) * (psiPoly ℚ m * psiPoly ℚ n)).degree := by
    rw [hdeg_prod]
    refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ((Polynomial.degree_sub_le _ _).trans_lt
      (max_lt ?_ ?_)) (by rw [Polynomial.degree_one]; exact Nat.cast_pos.mpr (by omega)))
    · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [hdeg_pm]
      have heq : (n : WithBot ℕ) + ((m - 1 : ℕ) : WithBot ℕ) = ((m + n - 1 : ℕ) : WithBot ℕ) := by
        rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
      exact (WithBot.add_lt_add_right WithBot.coe_ne_bot hdeg_P).trans_eq heq
    · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [hdeg_pn]
      have heq : (m : WithBot ℕ) + ((n - 1 : ℕ) : WithBot ℕ) = ((m + n - 1 : ℕ) : WithBot ℕ) := by
        rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
      exact (WithBot.add_lt_add_right WithBot.coe_ne_bot hdeg_Q).trans_eq heq
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_prod hdeg_E)

/-- **Two-factor exact $q$-partial fraction from Bézout identity**: for `1 ≤ m`, `1 ≤ n`, and
`a * m = b * n + 1`, in `RatFunc ℚ`:
`(1 - X) / ((1 - X^m)(1 - X^n)) = (∑ j < a, X^{(j*m)%n}) / (1 - X^n) -
(∑ j < b, X^{(j*n+1)%m}) / (1 - X^m)`. -/
theorem two_factor_qpf_of_bezout {m n a b : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hab : a * m = b * n + 1) :
    ((1 - X) / ((1 - X ^ m) * (1 - X ^ n)) : RatFunc ℚ) =
      (∑ j ∈ Finset.range a, X ^ ((j * m) % n)) / (1 - X ^ n) -
        (∑ j ∈ Finset.range b, X ^ ((j * n + 1) % m)) / (1 - X ^ m) := by
  have hpoly := congrArg (fun p : ℚ[X] ↦ (1 - Polynomial.X) * p)
    (two_factor_poly_identity hm hn hab)
  rw [mul_sub, mul_one, mul_left_comm (1 - Polynomial.X), one_sub_X_mul_psiPoly,
    mul_left_comm (1 - Polynomial.X), one_sub_X_mul_psiPoly] at hpoly
  have hrf := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hpoly
  simp only [map_sub, map_mul, map_sum, map_pow, map_one, algebraMap_X] at hrf
  have hm_ne : (1 - X ^ m : RatFunc ℚ) ≠ 0 := by
    simpa [map_sub, map_one, map_pow, algebraMap_X] using
      RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (K := ℚ) hm)
  have hn_ne : (1 - X ^ n : RatFunc ℚ) ≠ 0 := by
    simpa [map_sub, map_one, map_pow, algebraMap_X] using
      RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (K := ℚ) hn)
  rw [← hrf]; field_simp [hm_ne, hn_ne]

/-- **Two-factor $q$-partial fraction theorem (Section 4, lines 931--940)**: for coprime `m ≥ 2`,
`n ≥ 3` and minimal positive solutions `a * m = b * n + 1`, `α * n = β * m + 1`, one always has
`a ≠ β`, and both branches `a > β` and `a < β` hold. -/
theorem two_factor_qpf_cases {m n a b α β : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hcop : Nat.Coprime m n) (ha : 1 ≤ a) (hβ : 1 ≤ β)
    (hab : a * m = b * n + 1) (hαβ : α * n = β * m + 1)
    (ha_min : ∀ a' b', 1 ≤ a' → a' * m = b' * n + 1 → a ≤ a')
    (hβ_min : ∀ α' β', 1 ≤ β' → α' * n = β' * m + 1 → β ≤ β') :
    a ≠ β ∧
      (β < a → ((1 - X) / ((1 - X ^ m) * (1 - X ^ n)) : RatFunc ℚ) =
        (∑ j ∈ Finset.range α, X ^ ((j * n) % m)) / (1 - X ^ m) -
          (∑ j ∈ Finset.range β, X ^ ((j * m + 1) % n)) / (1 - X ^ n)) ∧
      (a < β → ((1 - X) / ((1 - X ^ m) * (1 - X ^ n)) : RatFunc ℚ) =
        (∑ j ∈ Finset.range a, X ^ ((j * m) % n)) / (1 - X ^ n) -
          (∑ j ∈ Finset.range b, X ^ ((j * n + 1) % m)) / (1 - X ^ m)) := by
  have han : a < n := by
    by_contra hge; push Not at hge
    have hgt : n < a := lt_of_le_of_ne hge fun hne ↦ by
      have h1 : n ∣ 1 := (Nat.dvd_add_right (dvd_mul_left n b)).mp
        (hab ▸ hne ▸ dvd_mul_right n m)
      have := Nat.le_of_dvd zero_lt_one h1; omega
    have hbm : m ≤ b := by nlinarith
    have hle := ha_min (a - n) (b - m) (by omega) (by zify [hge, hbm] at hab ⊢; linarith)
    omega
  have hβn : β < n := by
    by_contra hge; push Not at hge
    have hgt : n < β := lt_of_le_of_ne hge fun hne ↦ by
      have h1 : n ∣ 1 := by
        rw [← Nat.dvd_add_right (show n ∣ β * m by rw [← hne]; exact dvd_mul_right n m), ← hαβ]
        exact dvd_mul_left n α
      have := Nat.le_of_dvd zero_lt_one h1; omega
    have hαm : m ≤ α := by nlinarith
    have hle := hβ_min (α - m) (β - n) (by omega) (by zify [hge, hαm] at hαβ ⊢; linarith)
    omega
  have hsum : a + β = n := by
    have hmul : (a + β) * m = (b + α) * n := by
      have : (a + β) * m + 1 = (b + α) * n + 1 := by linarith
      omega
    obtain ⟨c, hc⟩ : n ∣ a + β := hcop.symm.dvd_of_dvd_mul_right ⟨b + α, by linarith⟩
    have hc1 : c = 1 := by nlinarith
    rw [hc, hc1, mul_one]
  have hne : a ≠ β := fun heq ↦ by
    have h2a : n = 2 * a := by omega
    have ha1 : a ∣ 1 := (Nat.dvd_add_right (⟨b * 2, by rw [h2a]; ring⟩ : a ∣ b * n)).mp
      (hab ▸ dvd_mul_right a m)
    have := Nat.le_of_dvd zero_lt_one ha1; omega
  refine ⟨hne, fun _ ↦ ?_, fun _ ↦ two_factor_qpf_of_bezout (by omega) (by omega) hab⟩
  have hswap := two_factor_qpf_of_bezout (by omega : 1 ≤ n) (by omega : 1 ≤ m) hαβ
  rwa [mul_comm (1 - X ^ n) (1 - X ^ m)] at hswap

end PreparationRatFunc

/-! ### Section 3: General $q$-Partial Fraction Decomposition (`Theorem \ref{main_qpf}`) -/

section QPFDefs

open Polynomial

/-- Polynomial-part coefficient `c_j` in `Theorem \ref{main_qpf}`:
`(∏ n_l^{r_l})⁻¹ * (-1)^j * ∑_{i_0 + ... + i_k = j} (D^{i_0} p(1) / i_0!) *
∏_l \tilde{\beta}^{(r_l)}_{i_l}(n_l) / i_l!`. -/
noncomputable def qpfCoeff {k : ℕ} (n r : Fin k → ℕ) (p : ℚ[X]) (j : ℕ) : ℚ :=
  (∏ l, (n l : ℚ) ^ r l)⁻¹ * (-1 : ℚ) ^ j *
    ∑ i : {f : Fin (k + 1) → ℕ // ∑ l, f l = j},
      ((derivative^[i.1 0] p).eval 1 / ((i.1 0).factorial : ℚ)) *
        ∏ l : Fin k, recipDegBernoulliOrder (r l) (n l) (i.1 l.succ) /
          ((i.1 l.succ).factorial : ℚ)

/-- Unfolding identity for `qpfCoeff`. -/
theorem qpfCoeff_def {k : ℕ} (n r : Fin k → ℕ) (p : ℚ[X]) (j : ℕ) :
    qpfCoeff n r p j = (∏ l, (n l : ℚ) ^ r l)⁻¹ * (-1 : ℚ) ^ j *
      ∑ i : {f : Fin (k + 1) → ℕ // ∑ l, f l = j},
        ((derivative^[i.1 0] p).eval 1 / ((i.1 0).factorial : ℚ)) *
          ∏ l : Fin k, recipDegBernoulliOrder (r l) (n l) (i.1 l.succ) /
            ((i.1 l.succ).factorial : ℚ) := by rfl

/-- The polynomial-part numerator `h_0(X) = ∑ j < m + ∑ r_l, c_j (1 - X)^j`. -/
noncomputable def qpfPolyPart {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (m + ∑ l, r l), C (qpfCoeff n r p j) * (1 - X) ^ j

/-- Unfolding identity for `qpfPolyPart`. -/
theorem qpfPolyPart_def {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) :
    qpfPolyPart n r m p =
      ∑ j ∈ Finset.range (m + ∑ l, r l), C (qpfCoeff n r p j) * (1 - X) ^ j := by rfl

/-- The `j`-th wave numerator polynomial `g_j(X)` in `Theorem \ref{main_qpf}`:
`(1 - X)^{r_j} * polyEval p ((1 - X)^{m + s} * ∏_{i ≠ j} Ψ_{n_i}(X)^{r_i}) (Ψ_{n_j}(X)^{r_j})`. -/
noncomputable def qpfWavePoly {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) (j : Fin k) : ℚ[X] :=
  (1 - X) ^ r j * polyEval p
    ((1 - X) ^ (m + ∑ l, r l) * ∏ i ∈ Finset.univ.erase j, psiPoly ℚ (n i) ^ r i)
    (psiPoly ℚ (n j) ^ r j)

/-- Unfolding identity for `qpfWavePoly`. -/
theorem qpfWavePoly_def {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) (j : Fin k) :
    qpfWavePoly n r m p j = (1 - X) ^ r j * polyEval p
      ((1 - X) ^ (m + ∑ l, r l) * ∏ i ∈ Finset.univ.erase j, psiPoly ℚ (n i) ^ r i)
      (psiPoly ℚ (n j) ^ r j) := by rfl

/-- The `(j, i)`-th sub-wave numerator polynomial `g_{ij}(X)` in `Theorem \ref{main_qpf}`:
`((-1)^i / i!) * ((D_{n_j}^i (qpfWavePoly n r m p j)) % (1 - X^{n_j}))`. -/
noncomputable def qpfWaveSubPoly {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (i : ℕ) : ℚ[X] :=
  C ((-1 : ℚ) ^ i / (i.factorial : ℚ)) *
    (((divDiffOp ℚ (n j) ^ i) (qpfWavePoly n r m p j)) % (1 - X ^ n j))

/-- Unfolding identity for `qpfWaveSubPoly`. -/
theorem qpfWaveSubPoly_def {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (i : ℕ) :
    qpfWaveSubPoly n r m p j i = C ((-1 : ℚ) ^ i / (i.factorial : ℚ)) *
      (((divDiffOp ℚ (n j) ^ i) (qpfWavePoly n r m p j)) % (1 - X ^ n j)) := by rfl

private lemma coeff_prod_qpf_series {k : ℕ} (n r : Fin k → ℕ) (p : ℚ[X]) (j : ℕ) :
    PowerSeries.coeff j (((p.comp (1 - X) : ℚ[X]) : PowerSeries ℚ) *
        ∏ l : Fin k, PowerSeries.C ((n l : ℚ) ^ r l)⁻¹ *
          PowerSeries.mk fun b ↦
            (-1 : ℚ) ^ b * recipDegBernoulliOrder (r l) (n l) b / (b.factorial : ℚ)) =
      qpfCoeff n r p j := by
  let S : Fin k → PowerSeries ℚ := fun l ↦
    PowerSeries.mk fun b ↦ (-1 : ℚ) ^ b * recipDegBernoulliOrder (r l) (n l) b / (b.factorial : ℚ)
  let T : Fin (k + 1) → PowerSeries ℚ := Fin.cons ((p.comp (1 - X) : ℚ[X]) : PowerSeries ℚ) S
  have hfactor : ((p.comp (1 - X) : ℚ[X]) : PowerSeries ℚ) *
      ∏ l : Fin k, PowerSeries.C ((n l : ℚ) ^ r l)⁻¹ * S l =
      PowerSeries.C ((∏ l : Fin k, (n l : ℚ) ^ r l)⁻¹) * ∏ i : Fin (k + 1), T i := by
    rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_inv_distrib, Fin.prod_univ_succ]
    simp only [T, Fin.cons_zero, Fin.cons_succ]; ring
  rw [hfactor, PowerSeries.coeff_C_mul, PowerSeries.coeff_prod, qpfCoeff_def, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_bij (fun g hg ↦ ⟨fun i ↦ g i, by simpa using
    (Finset.mem_finsuppAntidiag.mp hg).1⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by ext i; exact congrArg (fun x ↦ x.1 i) h)
    (fun l _ ↦ ⟨Finsupp.equivFunOnFinite.symm l.1,
      Finset.mem_finsuppAntidiag.mpr ⟨by simpa using l.2, Finset.subset_univ _⟩, by ext i; simp⟩)
    fun g hg ↦ ?_
  have hsum : ∑ i : Fin (k + 1), g i = j := by simpa using (Finset.mem_finsuppAntidiag.mp hg).1
  rw [Fin.prod_univ_succ]
  simp only [T, S, Fin.cons_zero, Fin.cons_succ, Polynomial.coeff_coe,
    coeff_comp_one_sub_X_eq_deriv, PowerSeries.coeff_mk]
  have hprod_neg : ∏ l : Fin k,
      (-1 : ℚ) ^ g l.succ * recipDegBernoulliOrder (r l) (n l) (g l.succ) /
        ((g l.succ).factorial : ℚ) =
      (-1 : ℚ) ^ (∑ l : Fin k, g l.succ) *
        ∏ l : Fin k, recipDegBernoulliOrder (r l) (n l) (g l.succ) /
          ((g l.succ).factorial : ℚ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ ↦ by ring
  rw [hprod_neg, ← hsum, Fin.sum_univ_succ, pow_add]; ring

/-- Identification of the polynomial part `qpfPolyPart` with `polyEval` modulo `(1 - X)^{m + s}`
for all `1 ≤ n j`. -/
theorem qpfPolyPart_eq_polyEval {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (hn : ∀ j, 1 ≤ n j) :
    qpfPolyPart n r m p =
      polyEval p (∏ j, psiPoly ℚ (n j) ^ r j) ((1 - X) ^ (m + ∑ l, r l)) := by
  let S : PowerSeries ℚ := ((p.comp (1 - X) : ℚ[X]) : PowerSeries ℚ) *
    ∏ l : Fin k, PowerSeries.C ((n l : ℚ) ^ r l)⁻¹ *
      PowerSeries.mk fun b ↦
        (-1 : ℚ) ^ b * recipDegBernoulliOrder (r l) (n l) b / (b.factorial : ℚ)
  have hcop : IsCoprime (∏ j, psiPoly ℚ (n j) ^ r j) ((1 - X) ^ (m + ∑ l, r l)) :=
    (IsCoprime.prod_left fun j _ ↦ (isCoprime_one_sub_X_psiPoly (hn j)).symm.pow_left).pow_right
  have hAS : ((((∏ j, psiPoly ℚ (n j) ^ r j).comp (1 - X) : ℚ[X]) : PowerSeries ℚ)) * S =
      ((p.comp (1 - X) : ℚ[X]) : PowerSeries ℚ) := by
    rw [Polynomial.prod_comp, coe_ps_prod]
    dsimp only [S]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin k)),
        (((psiPoly ℚ (n l) ^ r l).comp (1 - X) : ℚ[X]) : PowerSeries ℚ) *
          (PowerSeries.C ((n l : ℚ) ^ r l)⁻¹ * PowerSeries.mk fun b ↦
            (-1 : ℚ) ^ b * recipDegBernoulliOrder (r l) (n l) b / (b.factorial : ℚ)) = 1 :=
      fun l _ ↦ by
        rw [pow_comp, Polynomial.coe_pow, mul_left_comm,
          psiPoly_comp_one_sub_X_pow_mul_recipDegBernoulliOrder (hn l), ← map_mul,
          inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hn l; omega))), map_one]
    rw [Finset.prod_eq_one h1, mul_one]
  rw [polyEval_one_sub_X_pow_of_series hcop hAS, qpfPolyPart_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_prod_qpf_series]

/-- Strict degree bound `deg (qpfWavePoly n r m p j) < n j * r j` for `2 ≤ n j`, `1 ≤ r j`. -/
theorem degree_qpfWavePoly_lt {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) (j : Fin k)
    (hn : 2 ≤ n j) (hr : 1 ≤ r j) :
    (qpfWavePoly n r m p j).degree < ((n j * r j : ℕ) : WithBot ℕ) := by
  have hm1 : 1 ≤ n j := by omega
  have hpsi_deg : (psiPoly ℚ (n j) ^ r j).degree = ((r j * (n j - 1) : ℕ) : WithBot ℕ) := by
    rw [degree_pow, degree_eq_natDegree (psiPoly_ne_zero hm1), natDegree_psiPoly hm1, nsmul_eq_mul]
    rfl
  have hpsi_pos : (0 : WithBot ℕ) < (psiPoly ℚ (n j) ^ r j).degree :=
    hpsi_deg ▸ WithBot.coe_lt_coe.mpr (Nat.mul_pos hr (by omega))
  rw [qpfWavePoly_def]
  have hlt := WithBot.add_lt_add_left (x := (r j : WithBot ℕ)) WithBot.coe_ne_bot
    (hpsi_deg ▸ degree_polyEval_lt p
      ((1 - X) ^ (m + ∑ l, r l) * ∏ i ∈ Finset.univ.erase j, psiPoly ℚ (n i) ^ r i) hpsi_pos)
  refine (degree_mul_le _ _).trans_lt ((degree_one_sub_X_pow (K := ℚ) (r j) ▸ hlt).trans_eq ?_)
  rw [degree_one_sub_X_pow (K := ℚ) (r j), ← Nat.cast_add]
  exact congrArg Nat.cast (by
    rw [Nat.mul_sub_left_distrib, mul_one, mul_comm (n j) (r j)]
    have : r j ≤ r j * n j := Nat.le_mul_of_pos_right _ (by omega)
    omega)

/-- Strict degree bound `deg (qpfWaveSubPoly n r m p j i) < n j` for `2 ≤ n j`. -/
theorem degree_qpfWaveSubPoly_lt {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (i : ℕ) (hn : 2 ≤ n j) :
    (qpfWaveSubPoly n r m p j i).degree < ((n j : ℕ) : WithBot ℕ) := by
  have hb1 : 1 ≤ n j := by omega
  rw [qpfWaveSubPoly_def]
  have hmod := (degree_mod_lt ((divDiffOp ℚ (n j) ^ i) (qpfWavePoly n r m p j))
    (one_sub_X_pow_ne_zero hb1)).trans_eq (degree_one_sub_X_pow_poly hb1)
  have hcmul : (C ((-1 : ℚ) ^ i / (i.factorial : ℚ)) *
      ((divDiffOp ℚ (n j) ^ i) (qpfWavePoly n r m p j) % (1 - X ^ n j))).degree ≤
      ((divDiffOp ℚ (n j) ^ i) (qpfWavePoly n r m p j) % (1 - X ^ n j)).degree := by
    by_cases hc : ((-1 : ℚ) ^ i / (i.factorial : ℚ)) = 0
    · simp [hc]
    · rw [degree_mul, degree_C hc, zero_add]
  exact hcmul.trans_lt hmod

/-- Special case `r = fun _ ↦ 1` of `qpfWavePoly` (lines 194--197 of `main.tex`), expressing
`g_j(X)` via `q_j(X) = -(1 / n_j) X Ψ'_{n_j}(X)` and Bézout numbers `A i * n i = B i * n j + 1`. -/
theorem qpfWavePoly_eq_of_r_eq_one {k : ℕ} (n : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) (j : Fin k)
    (hn : ∀ i, 1 ≤ n i) (A B : Fin k → ℕ) (hAj : A j = 1)
    (hAB : ∀ i, i ≠ j → A i * n i = B i * n j + 1) :
    qpfWavePoly n (fun _ ↦ 1) m p j =
      (1 - X) * ((((-C ((n j : ℚ)⁻¹) * (X * (psiPoly ℚ (n j)).derivative)) ^ (m + k) * p *
        ∑ c ∈ Fintype.piFinset (fun i ↦ Finset.range (A i)),
          X ^ ((∑ i, c i * n i) % n j)) % psiPoly ℚ (n j))) := by
  rw [qpfWavePoly_def, pow_one, pow_one, show (∑ _l : Fin k, (1 : ℕ)) = k by simp]
  congr 1
  have hcop_1X : IsCoprime ((1 - X : ℚ[X]) ^ (m + k)) (psiPoly ℚ (n j)) :=
    (isCoprime_one_sub_X_psiPoly (hn j)).pow_left
  have hcop_i : ∀ i ∈ Finset.univ.erase j, IsCoprime (psiPoly ℚ (n i)) (psiPoly ℚ (n j)) := by
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hcop_nat : Nat.Coprime (n i) (n j) := Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp
      ((Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) (B i))).mp
        (hAB i hij ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) (A i))))
    exact isCoprime_psiPoly hcop_nat (hn i) (hn j)
  have hprod_eval : ∀ (s : Finset (Fin k)), s ⊆ Finset.univ.erase j →
      polyEval 1 (∏ i ∈ s, psiPoly ℚ (n i)) (psiPoly ℚ (n j)) =
        (∏ i ∈ s, ∑ t ∈ Finset.range (A i), (X : ℚ[X]) ^ (t * n i)) % psiPoly ℚ (n j) := by
    intro s hs_sub
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_mem := hs_sub (Finset.mem_insert_self a s)
      have hs_sub' : s ⊆ Finset.univ.erase j := fun x hx ↦ hs_sub (Finset.mem_insert_of_mem hx)
      rw [Finset.prod_insert ha, Finset.prod_insert ha, show (1 : ℚ[X]) = 1 * 1 by ring,
        polyEval_mul (hcop_i a ha_mem) (IsCoprime.prod_left fun i hi ↦ hcop_i i (hs_sub' hi)),
        ih hs_sub', polyEval_inv_psiPoly_psiPoly (hAB a (Finset.mem_erase.mp ha_mem).1),
        ← mul_mod]
      refine mod_eq_of_dvd_sub ?_
      rw [← sub_mul, ← Finset.sum_sub_distrib]
      exact dvd_mul_of_dvd_left (Finset.dvd_sum fun t _ ↦
        dvd_neg.mp (by simpa [neg_sub] using psiPoly_dvd_X_pow_sub_mod (K := ℚ) (n j) (t * n a))) _
  have h1X_eval : polyEval p ((1 - X) ^ (m + k)) (psiPoly ℚ (n j)) =
      ((-C ((n j : ℚ)⁻¹) * (X * (psiPoly ℚ (n j)).derivative)) ^ (m + k) * p) %
        psiPoly ℚ (n j) := polyEval_eq_of_isCoprime (one_sub_X_pow_mul_q_bezout (hn j) (m + k))
  have hstep : polyEval p ((1 - X) ^ (m + k) * ∏ i ∈ Finset.univ.erase j, psiPoly ℚ (n i) ^ 1)
      (psiPoly ℚ (n j)) =
      (((-C ((n j : ℚ)⁻¹) * (X * (psiPoly ℚ (n j)).derivative)) ^ (m + k) * p) *
        ∏ i ∈ Finset.univ.erase j, ∑ t ∈ Finset.range (A i), (X : ℚ[X]) ^ (t * n i)) %
        psiPoly ℚ (n j) := by
    simp only [pow_one]
    conv_lhs => rw [show p = p * 1 by ring]
    rw [polyEval_mul hcop_1X (IsCoprime.prod_left hcop_i), h1X_eval,
      hprod_eval _ (Finset.Subset.refl _), ← mul_mod]
  rw [hstep]
  have hprod_all : (∏ i ∈ Finset.univ.erase j,
        ∑ t ∈ Finset.range (A i), (X : ℚ[X]) ^ (t * n i)) =
      ∑ c ∈ Fintype.piFinset (fun i ↦ Finset.range (A i)),
        (X : ℚ[X]) ^ (∑ i, c i * n i) := by
    have hfull : (∏ i : Fin k, ∑ t ∈ Finset.range (A i), (X : ℚ[X]) ^ (t * n i)) =
        ∏ i ∈ Finset.univ.erase j, ∑ t ∈ Finset.range (A i), (X : ℚ[X]) ^ (t * n i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hAj, Finset.range_one,
        Finset.sum_singleton, zero_mul, pow_zero, one_mul]
    rw [← hfull, Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.prod_pow_eq_pow_sum _ _ _
  rw [hprod_all]
  refine mod_eq_of_dvd_sub ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact dvd_mul_of_dvd_right
    (Finset.dvd_sum fun c _ ↦ psiPoly_dvd_X_pow_sub_mod (K := ℚ) (n j) (∑ i, c i * n i)) _

end QPFDefs

section QPFMain

open RatFunc
open scoped Polynomial

/-- **Theorem `main_qpf` (first form, Eq. `main_qpf_formula`)**: $q$-partial fraction decomposition
splitting the rational function into its `(1 - X)^{-(m + s - j)}` polynomial part and its
`g_j(X) / (1 - X^{n_j})^{r_j}` wave parts. -/
theorem qpf_decomposition_first {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (hn : ∀ j, 2 ≤ n j) (hr : ∀ j, 1 ≤ r j)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    (hdeg : p.degree < ((m + ∑ j, r j * n j : ℕ) : WithBot ℕ)) :
    algebraMap ℚ[X] (RatFunc ℚ) p / ((1 - X) ^ m * ∏ j, (1 - X ^ n j) ^ r j) =
      ∑ j ∈ Finset.range (m + ∑ l, r l),
        C (qpfCoeff n r p j) / (1 - X) ^ (m + ∑ l, r l - j) +
      ∑ j, algebraMap ℚ[X] (RatFunc ℚ) (qpfWavePoly n r m p j) / (1 - X ^ n j) ^ r j := by
  set s := ∑ l, r l
  have h1X_ne : (1 - X : RatFunc ℚ) ≠ 0 := by
    simpa [map_sub, map_one, algebraMap_X] using
      RatFunc.algebraMap_ne_zero (one_sub_X_ne_zero (K := ℚ))
  rcases Nat.eq_zero_or_pos (m + s) with hms0 | hms_pos
  · have hm0 : m = 0 := by omega
    have hs0 : s = 0 := by omega
    have hk0 : IsEmpty (Fin k) := ⟨fun j ↦ by
      have hle := Finset.single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have := hr j; omega⟩
    have hp0 : p = 0 := by
      have hsum0 : ∑ j : Fin k, r j * n j = 0 := Finset.sum_eq_zero fun j _ ↦ (hk0.false j).elim
      rw [hm0, hsum0, add_zero] at hdeg
      by_contra hne; exact not_le_of_gt hdeg (Polynomial.zero_le_degree_iff.mpr hne)
    simp [hp0, hms0, Finset.sum_eq_zero fun j _ ↦ (hk0.false j).elim]
  · let P : Option (Fin k) → ℚ[X]
      | none => (1 - Polynomial.X) ^ (m + s)
      | some j => psiPoly ℚ (n j) ^ r j
    have hcop_P : ((Finset.univ : Finset (Option (Fin k))) : Set (Option (Fin k))).Pairwise
        fun i j ↦ IsCoprime (P i) (P j) := by
      intro x _ y _ hxy
      cases x with
      | none => cases y with
        | none => exact absurd rfl hxy
        | some j =>
          exact ((isCoprime_one_sub_X_psiPoly (by have := hn j; omega)).pow_left).pow_right
      | some i => cases y with
        | none =>
          exact ((isCoprime_one_sub_X_psiPoly (by have := hn i; omega)).symm.pow_left).pow_right
        | some j =>
          exact ((isCoprime_psiPoly (hcop fun h ↦ hxy (congrArg some h))
            (by have := hn i; omega) (by have := hn j; omega)).pow_left).pow_right
    have hp_deg : ∀ x ∈ (Finset.univ : Finset (Option (Fin k))), 0 < (P x).degree := by
      intro x _; cases x with
      | none => rw [degree_one_sub_X_pow]; exact WithBot.coe_lt_coe.mpr hms_pos
      | some j =>
        have h1 : 1 ≤ n j := by have := hn j; omega
        rw [Polynomial.degree_pow, Polynomial.degree_eq_natDegree (psiPoly_ne_zero h1),
          natDegree_psiPoly h1, nsmul_eq_mul]
        change (0 : WithBot ℕ) < ((r j * (n j - 1) : ℕ) : WithBot ℕ)
        exact WithBot.coe_lt_coe.mpr (Nat.mul_pos (hr j) (by have := hn j; omega))
    have hprod_deg : (∏ x : Option (Fin k), P x).degree =
        ((m + ∑ j, r j * n j : ℕ) : WithBot ℕ) := by
      rw [Fintype.prod_option, Polynomial.degree_mul, degree_one_sub_X_pow, Polynomial.degree_prod]
      have hsum_deg : ∑ j : Fin k, (psiPoly ℚ (n j) ^ r j).degree =
          ((∑ j : Fin k, r j * (n j - 1) : ℕ) : WithBot ℕ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : 1 ≤ n j := by have := hn j; omega
        rw [Polynomial.degree_pow, Polynomial.degree_eq_natDegree (psiPoly_ne_zero h1),
          natDegree_psiPoly h1, nsmul_eq_mul]; rfl
      rw [hsum_deg, ← Nat.cast_add]
      refine congrArg Nat.cast ?_
      have htot : s + ∑ j : Fin k, r j * (n j - 1) = ∑ j : Fin k, r j * n j := by
        dsimp only [s]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnj := hn j; rw [Nat.mul_sub_left_distrib, mul_one]
        have : r j ≤ r j * n j := Nat.le_mul_of_pos_right _ (by omega)
        omega
      omega
    have hfac : ∀ j : Fin k, (1 - X ^ n j : RatFunc ℚ) ^ r j =
        (1 - X) ^ r j * algebraMap ℚ[X] (RatFunc ℚ) (psiPoly ℚ (n j) ^ r j) := fun j ↦ by
      have h := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) (one_sub_X_mul_psiPoly (R := ℚ) (n j))
      simp only [map_mul, map_sub, map_one, map_pow, algebraMap_X] at h
      rw [← h, mul_pow, map_pow]
    have hdenom_eq : (1 - X : RatFunc ℚ) ^ m * ∏ j : Fin k, (1 - X ^ n j) ^ r j =
        ∏ x : Option (Fin k), algebraMap ℚ[X] (RatFunc ℚ) (P x) := by
      rw [Fintype.prod_option]; simp_rw [hfac]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add]
      simp [P, s, map_pow, map_sub, map_one, algebraMap_X]
    have hcov := div_prod_eq_sum_polyEval (K := ℚ) (f := p) hcop_P hp_deg (hprod_deg.symm ▸ hdeg)
    rw [hdenom_eq, hcov, Fintype.sum_option]
    have hnone_prod : ∏ i ∈ (Finset.univ : Finset (Option (Fin k))).erase none, P i =
        ∏ j : Fin k, psiPoly ℚ (n j) ^ r j := by
      rw [show (Finset.univ : Finset (Option (Fin k))).erase none = Finset.univ.image some by
        ext x; cases x <;> simp, Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    congr 1
    · rw [hnone_prod]; dsimp only [P]
      rw [← qpfPolyPart_eq_polyEval n r m p (fun j ↦ by have := hn j; omega),
        qpfPolyPart_def, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp only [map_mul, algebraMap_C, map_pow, map_sub, map_one, algebraMap_X]
      rw [show (1 - X : RatFunc ℚ) ^ (m + s) = (1 - X) ^ (m + s - j) * (1 - X) ^ j by
        rw [← pow_add, Nat.sub_add_cancel (by omega)], mul_div_mul_right _ _ (pow_ne_zero j h1X_ne)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsome_prod : ∏ i ∈ (Finset.univ : Finset (Option (Fin k))).erase (some j), P i =
          (1 - Polynomial.X) ^ (m + s) * ∏ i ∈ Finset.univ.erase j, psiPoly ℚ (n i) ^ r i := by
        rw [show (Finset.univ : Finset (Option (Fin k))).erase (some j) =
              insert none ((Finset.univ.erase j).image some) by ext x; cases x <;> simp [eq_comm],
            Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      rw [hsome_prod]; dsimp only [P]
      conv_rhs =>
        rw [qpfWavePoly_def, map_mul, map_pow, map_sub, map_one, algebraMap_X, hfac j]
      rw [mul_div_mul_left _ _ (pow_ne_zero (r j) h1X_ne)]

/-- **Theorem `main_qpf` (second form, Eq. `main_qpf_formula`)**: expanding each wave numerator
`g_j(X)` in powers of `1 - X^{n_j}` via `taylor_divDiffOp` yields sub-wave numerators
`g_{ij}(X)` of degree strictly less than `n_j`. -/
theorem qpf_decomposition_second {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (hn : ∀ j, 2 ≤ n j) (hr : ∀ j, 1 ≤ r j)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    (hdeg : p.degree < ((m + ∑ j, r j * n j : ℕ) : WithBot ℕ)) :
    algebraMap ℚ[X] (RatFunc ℚ) p / ((1 - X) ^ m * ∏ j, (1 - X ^ n j) ^ r j) =
      ∑ j ∈ Finset.range (m + ∑ l, r l),
        C (qpfCoeff n r p j) / (1 - X) ^ (m + ∑ l, r l - j) +
      ∑ j, ∑ i ∈ Finset.range (r j),
        algebraMap ℚ[X] (RatFunc ℚ) (qpfWaveSubPoly n r m p j i) /
          (1 - X ^ n j) ^ (r j - i) := by
  rw [qpf_decomposition_first n r m p hn hr hcop hdeg]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : 1 ≤ n j := by have := hn j; omega
  have htay := taylor_divDiffOp (K := ℚ) hb (hr j) (qpfWavePoly n r m p j)
    (by rw [mul_comm]; exact degree_qpfWavePoly_lt n r m p j (hn j) (hr j))
  have hne : (1 - X ^ n j : RatFunc ℚ) ≠ 0 := by
    simpa [map_sub, map_one, map_pow, algebraMap_X] using
      RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (K := ℚ) hb)
  conv_lhs => rw [htay]
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [qpfWaveSubPoly_def, map_mul, map_pow, map_sub, map_one, map_pow, algebraMap_X]
  rw [show (1 - X ^ n j : RatFunc ℚ) ^ r j =
      (1 - X ^ n j) ^ (r j - i) * (1 - X ^ n j) ^ i by
        rw [← pow_add, Nat.sub_add_cancel (by omega)],
    mul_div_mul_right _ _ (pow_ne_zero i hne)]

end QPFMain

end Papers.arxiv_2104_10989
