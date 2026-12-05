/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sankar Sitaraman, "Note on Artin's
   Conjecture on Primitive Roots", arXiv:2105.14012, https://arxiv.org/abs/2105.14012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14012.Bounds

import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Period Estimates and Implications for Artin's Conjecture (`arXiv:2105.14012`, Sections 2c--2d)

Formalizes Sections 2c (*Estimates for Bounds A and B*) and 2d (*Implications for Artin's
Conjecture*) of Sankar Sitaraman, *Note on Artin's Conjecture on Primitive Roots*
(`main.tex`, `arXiv:2105.14012`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). In Section 2d, `isArtinPrimitiveRoot_of_sumOmegaPowSubOne` and
`isArtinPrimitiveRoot_of_one_lt_and_sumOmegaPowSubOne` deduce infinitely many primitive roots
conditionally from the published Murty--Srinivasan criterion (`MurtySrinivasanCriterion`):

1. **Section 2c estimates for Bound A**: pointwise period bound $|\eta_{r,p}| \le \sqrt{p}$,
   Cauchy--Schwarz $L^1$ bound (Equation (4))
   $$\frac{1}{p} \sum_{i=1}^{e_p} |\eta_{i,p}|
     \le \sqrt{\frac{p-1}{f_p}} \frac{\sqrt{p-f_p}}{p}
     \le \sqrt{\frac{1}{f_p} - \frac{1}{p}},$$
   and propagation of uniform period upper bounds $\max_i |\eta_{i,p}| \le M_p$ into Bound A.
2. **Section 2c trigonometric estimate for Bound B**: geometric-series evaluation
   $$\left|\sum_{m=1}^k \eta_{h_m, p}\right|
     \le \sum_{j=1}^{f_p} \left|\frac{\sin(\pi a^j f_p k / p)}{\sin(\pi a^j f_p / p)}\right|$$
   and substitution into Bound B.
3. **Section 2d implications for Artin's conjecture**:
   - Abel summation by parts proving that $D(u) = O(u x^{1/4} / \log x)$ uniformly for
     $1 \le u \le x$ implies $W(x) = O(x^{1/4})$, $S(x) = O(x^{1/4})$, and hence
     `Int.IsArtinPrimitiveRoot a` via `MurtySrinivasanCriterion`.
   - Chebyshev upper bound proof that primes with large multiplicative order $f_p > p^{3/4}$
     satisfy $\sum_{p < x, p \nmid a, f_p > p^{3/4}} 1 / f_p = O(x^{1/4} / \log x)$.
4. **Concrete numerical witnesses and proof-step counterexamples**: verifies Theorem 1 Bounds A
   and B at $a = 2, x = 5, u = 3$ and records counterexamples to $h_2 - h_1 = f_5$ (`main.tex`,
   line 231) and the Equation (4) rewrite (`main.tex`, line 261) at $p = 5, a = 2$.

## Main declarations

- `norm_cyclotomicPeriod_le_sqrt`, `inv_prime_mul_sum_norm_cyclotomicPeriod_le`,
  `inv_prime_mul_sum_norm_cyclotomicPeriod_le_sqrt_sub`, `theorem1_boundA_of_norm_le_mertens`.
- `norm_sum_permMulOrder_cyclotomicPeriod_le_sin`, `theorem1_boundB_sin_le_mertens`.
- `sumOmegaPowSubOneDiv_eq_abel`, `sumOmegaPowSubOneDiv_isBigO_quarter_of_sumOmegaPowSubOne`,
  `artinOrderRecipSum_isBigO_quarter_of_sumOmegaPowSubOne`, `MurtySrinivasanCriterion`,
  `isArtinPrimitiveRoot_of_sumOmegaPowSubOne`,
  `isArtinPrimitiveRoot_of_one_lt_and_sumOmegaPowSubOne`,
  `artinOrderRecipSum_largeOrder_isBigO`.
- `theorem1_witness_two_five_three`, `theorem1_boundA_witness_two_five_three`,
  `permMulOrder_step_counterexample_five_two`,
  `inv_prime_mul_sum_norm_cyclotomicPeriod_counterexample_five_two`.

## Source correspondence

- `main.tex`, Sections 2c--2d (lines 245--316).

## Formalization notes

- `permMulOrder_step_counterexample_five_two` demonstrates that at $p = 5$, $a = 2$, $k = 1$,
  $h_2 - h_1 = 3 - 4 = -1 \ne f_5 = 4$ (`main.tex`, line 231).
- `inv_prime_mul_sum_norm_cyclotomicPeriod_counterexample_five_two` demonstrates that at $p = 5$,
  $a = 2$, the Equation (4) rewrite $\sqrt{1/f_p - 1/p}\sqrt{1 - f_p/p} = 1/10$ is strictly
  smaller than $\frac{1}{5} \sum_{i=1}^1 |\eta_{g^i, 5}| = 1/5$ (`main.tex`, line 261).
-/

@[expose] public section

namespace Papers.arxiv_2105_14012

open Asymptotics Filter Finset

/-! ### 1. Section 2c: Cauchy--Schwarz and Maximum-Period Estimates for Bound A -/

private lemma sq_sum_le_card_mul_sum_sq_local {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, Finset.sum_insert has,
      Nat.cast_add, Nat.cast_one]
    have hcross : 2 * f a * ∑ i ∈ s, f i ≤
        (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
      have hterm : ∑ i ∈ s, 2 * f a * f i ≤ ∑ i ∈ s, ((f a) ^ 2 + (f i) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (f a - f i)]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hterm
      exact hterm
    nlinarith

/-- Pointwise upper bound `‖η_{r, p}‖ ≤ Real.sqrt p` for every nonzero residue `(r : ZMod p) ≠ 0`
(`main.tex`, line 259). -/
theorem norm_cyclotomicPeriod_le_sqrt {p : ℕ} (hp : p.Prime) {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a)
    {r : ℕ} (hr : (r : ZMod p) ≠ 0) :
    ‖cyclotomicPeriod p a r‖ ≤ Real.sqrt (p : ℝ) := by
  have hFact : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg, hga⟩ := exists_primitiveRoot_pow_eq hp hpa
  set f := orderOf (a : ZMod p)
  set e := (p - 1) / f
  have hf_pos : 0 < f := orderOf_pos_of_not_dvd hp hpa
  have hf_dvd : f ∣ p - 1 := orderOf_dvd_prime_sub_one hp hpa
  have hn_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd hn_pos hf_dvd) hf_pos
  let u : (ZMod p)ˣ := (isUnit_iff_ne_zero.mpr hr).unit
  have hu_spec : (u : ZMod p) = (r : ZMod p) := IsUnit.unit_spec _
  have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _
    (by rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp])
  obtain ⟨m_int, hm_int⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top u)
  have hm_nn : 0 ≤ m_int % ((p - 1 : ℕ) : ℤ) :=
    Int.emod_nonneg m_int (Nat.cast_ne_zero.mpr hn_pos.ne')
  set m₀ := (m_int % ((p - 1 : ℕ) : ℤ)).toNat
  set m := if m₀ = 0 then p - 1 else m₀
  have hm_pos : 1 ≤ m := by
    have hm_lt : m₀ < p - 1 := by
      have hlt := Int.emod_lt_of_pos m_int (Nat.cast_pos.mpr hn_pos); omega
    dsimp [m]; split_ifs <;> omega
  have hm_eq : g ^ m = u := by
    have hm₀_eq : g ^ m₀ = u := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hm_nn, ← hg, zpow_mod_orderOf, hm_int]
    dsimp [m]; split_ifs with h0
    · rw [h0, pow_zero] at hm₀_eq; rw [← hg, pow_orderOf_eq_one, hm₀_eq]
    · exact hm₀_eq
  set i := (m - 1) % e + 1
  set q := (m - 1) / e
  have hi_mem : i ∈ Finset.Icc 1 e :=
    Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Nat.mod_lt _ he_pos)⟩
  have hm_split : e * q + i = m := by
    have hdiv := Nat.div_add_mod (m - 1) e; dsimp [q, i]; omega
  have hmem_sub : u * (g ^ i)⁻¹ ∈ unitOrderSubgroup p a := by
    have heq : u * (g ^ i)⁻¹ = (isUnit_intCast_of_not_dvd hp hpa).unit ^ q := by
      rw [← hm_eq, ← hm_split, pow_add, mul_inv_cancel_right, ← hga, ← pow_mul]
    rw [heq, unitOrderSubgroup_eq_zpowers (isUnit_intCast_of_not_dvd hp hpa)]
    exact Subgroup.mem_zpowers_iff.mpr ⟨(q : ℤ), zpow_natCast _ _⟩
  have hper_eq :
      cyclotomicPeriod p a r = cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val := by
    have hr_eq : (r : ZMod p) = (((u : ZMod p).val : ℕ) : ZMod p) := by
      rw [ZMod.natCast_zmod_val, hu_spec]
    rw [cyclotomicPeriod_congr hp.ne_zero a hr_eq]
    exact (cyclotomicPeriod_coset_invariance hp hpa hmem_sub).symm
  have hsq : ‖cyclotomicPeriod p a r‖ ^ 2 ≤ (p : ℝ) := by
    rw [hper_eq]
    calc
      ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖ ^ 2
          ≤ ∑ i' ∈ Finset.Icc 1 e,
              ‖cyclotomicPeriod p a ((g ^ i' : (ZMod p)ˣ) : ZMod p).val‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun i' ↦ ‖cyclotomicPeriod p a ((g ^ i' : (ZMod p)ˣ) : ZMod p).val‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) hi_mem
      _ = (p : ℝ) - (f : ℝ) := sum_Icc_normSq_cyclotomicPeriod_eq hp hpa hg
      _ ≤ (p : ℝ) := sub_le_self _ (Nat.cast_nonneg _)
  calc
    ‖cyclotomicPeriod p a r‖ = Real.sqrt (‖cyclotomicPeriod p a r‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hsq

/-- **Section 2c Cauchy--Schwarz $L^1$ bound for cyclotomic periods** (`main.tex`, Equation (4)):
$$\frac{1}{p} \sum_{i=1}^{e_p} |\eta_{i,p}|
  \le \sqrt{\frac{p-1}{f_p}} \frac{\sqrt{p - f_p}}{p}.$$ -/
theorem inv_prime_mul_sum_norm_cyclotomicPeriod_le {p : ℕ} (hp : p.Prime) {a : ℤ}
    (hpa : ¬ (p : ℤ) ∣ a) {g : (ZMod p)ˣ} (hg : orderOf g = p - 1) :
    (1 / (p : ℝ)) *
        ∑ i ∈ Finset.Icc 1 ((p - 1) / orderOf (a : ZMod p)),
          ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖ ≤
      Real.sqrt (((p : ℝ) - 1) / (orderOf (a : ZMod p) : ℝ)) *
        (Real.sqrt ((p : ℝ) - (orderOf (a : ZMod p) : ℝ)) / (p : ℝ)) := by
  set f := orderOf (a : ZMod p); set e := (p - 1) / f
  have hf_pos : 0 < f := orderOf_pos_of_not_dvd hp hpa
  have hf_dvd := orderOf_dvd_prime_sub_one hp hpa
  have hef : e * f = p - 1 := Nat.div_mul_cancel hf_dvd
  have hf_le_pred : f ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hf_dvd
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hf_rpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
  have hf_le_p1 : (f : ℝ) ≤ (p : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.pos]
    exact Nat.cast_le.mpr hf_le_pred
  have hcs : (∑ i ∈ Finset.Icc 1 e,
      ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖) ^ 2 ≤
      (e : ℝ) * ∑ i ∈ Finset.Icc 1 e,
        ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq_local (Finset.Icc 1 e)
      (fun i ↦ ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖)
    simpa [Nat.card_Icc, Nat.add_sub_cancel] using h
  rw [sum_Icc_normSq_cyclotomicPeriod_eq hp hpa hg] at hcs
  have he_eq : (e : ℝ) = ((p : ℝ) - 1) / (f : ℝ) := by
    have hef_r : (e : ℝ) * (f : ℝ) = (p : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub hp.pos]
      exact_mod_cast hef
    exact eq_div_of_mul_eq hf_rpos.ne' hef_r
  have hsq_le : ((1 / (p : ℝ)) *
      ∑ i ∈ Finset.Icc 1 e, ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖) ^ 2 ≤
      (((p : ℝ) - 1) / (f : ℝ)) * (((p : ℝ) - (f : ℝ)) / ((p : ℝ) ^ 2)) := by
    calc
      ((1 / (p : ℝ)) *
          ∑ i ∈ Finset.Icc 1 e, ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖) ^ 2
          = (1 / ((p : ℝ) ^ 2)) *
              (∑ i ∈ Finset.Icc 1 e,
                ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖) ^ 2 := by
            ring
      _ ≤ (1 / ((p : ℝ) ^ 2)) * (((p : ℝ) - 1) / (f : ℝ) * ((p : ℝ) - (f : ℝ))) := by
            rw [← he_eq]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (((p : ℝ) - 1) / (f : ℝ)) * (((p : ℝ) - (f : ℝ)) / ((p : ℝ) ^ 2)) := by
            ring
  have hlhs_nn : 0 ≤ (1 / (p : ℝ)) *
      ∑ i ∈ Finset.Icc 1 e, ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have ha_nn : 0 ≤ ((p : ℝ) - 1) / (f : ℝ) := div_nonneg (by linarith) hf_rpos.le
  have hb_nn : 0 ≤ ((p : ℝ) - (f : ℝ)) / ((p : ℝ) ^ 2) :=
    div_nonneg (by linarith) (sq_nonneg _)
  calc
    (1 / (p : ℝ)) *
        ∑ i ∈ Finset.Icc 1 e, ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖
        = Real.sqrt (((1 / (p : ℝ)) *
            ∑ i ∈ Finset.Icc 1 e, ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖) ^ 2) :=
          (Real.sqrt_sq hlhs_nn).symm
    _ ≤ Real.sqrt ((((p : ℝ) - 1) / (f : ℝ)) * (((p : ℝ) - (f : ℝ)) / ((p : ℝ) ^ 2))) :=
          Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (((p : ℝ) - 1) / (f : ℝ)) *
          Real.sqrt (((p : ℝ) - (f : ℝ)) / ((p : ℝ) ^ 2)) :=
          Real.sqrt_mul' _ hb_nn
    _ = Real.sqrt (((p : ℝ) - 1) / (f : ℝ)) * (Real.sqrt ((p : ℝ) - (f : ℝ)) / (p : ℝ)) := by
          conv_lhs => enter [2]; rw [Real.sqrt_div (by linarith), Real.sqrt_sq hp_pos.le]

/-- Simplified corollary of Equation (4):
$\frac{1}{p} \sum_{i=1}^{e_p} |\eta_{i,p}| \le \sqrt{\frac{1}{f_p} - \frac{1}{p}}$. -/
theorem inv_prime_mul_sum_norm_cyclotomicPeriod_le_sqrt_sub {p : ℕ} (hp : p.Prime) {a : ℤ}
    (hpa : ¬ (p : ℤ) ∣ a) {g : (ZMod p)ˣ} (hg : orderOf g = p - 1) :
    (1 / (p : ℝ)) *
        ∑ i ∈ Finset.Icc 1 ((p - 1) / orderOf (a : ZMod p)),
          ‖cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val‖ ≤
      Real.sqrt (1 / (orderOf (a : ZMod p) : ℝ) - 1 / (p : ℝ)) := by
  refine (inv_prime_mul_sum_norm_cyclotomicPeriod_le hp hpa hg).trans ?_
  set f := orderOf (a : ZMod p)
  have hf_pos : 0 < f := orderOf_pos_of_not_dvd hp hpa
  have hf_le_pred : f ≤ p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (orderOf_dvd_prime_sub_one hp hpa)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hf_rpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
  have hf_le_p1 : (f : ℝ) ≤ (p : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.pos]
    exact Nat.cast_le.mpr hf_le_pred
  have hrhs_nn : 0 ≤ Real.sqrt (((p : ℝ) - 1) / (f : ℝ)) *
      (Real.sqrt ((p : ℝ) - (f : ℝ)) / (p : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hp_pos.le)
  calc
    Real.sqrt (((p : ℝ) - 1) / (f : ℝ)) * (Real.sqrt ((p : ℝ) - (f : ℝ)) / (p : ℝ))
        = Real.sqrt ((Real.sqrt (((p : ℝ) - 1) / (f : ℝ)) *
            (Real.sqrt ((p : ℝ) - (f : ℝ)) / (p : ℝ))) ^ 2) := (Real.sqrt_sq hrhs_nn).symm
    _ ≤ Real.sqrt (1 / (f : ℝ) - 1 / (p : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [mul_pow, div_pow, Real.sq_sqrt (div_nonneg (by linarith) hf_rpos.le),
            Real.sq_sqrt (by linarith)]
          have hsub_le : (p : ℝ) - 1 ≤ (p : ℝ) := by linarith
          have hfrac_nn : 0 ≤ ((p : ℝ) - (f : ℝ)) / (p : ℝ) ^ 2 :=
            div_nonneg (by linarith) (sq_nonneg _)
          calc
            ((p : ℝ) - 1) / (f : ℝ) * (((p : ℝ) - (f : ℝ)) / (p : ℝ) ^ 2)
                ≤ (p : ℝ) / (f : ℝ) * (((p : ℝ) - (f : ℝ)) / (p : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right hsub_le hf_rpos.le) hfrac_nn
            _ = 1 / (f : ℝ) - 1 / (p : ℝ) := by field_simp

/-- Propagation of period upper bounds `‖η_{i,p}‖ ≤ M p` into Bound A (`main.tex`, line 272). -/
theorem theorem1_boundA_of_norm_le_mertens (a : ℤ) (x : ℝ) (u : ℕ)
    (g : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ a → (ZMod p)ˣ)
    (hg : ∀ (p : ℕ) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ a), orderOf (g p hp hpa) = p - 1)
    (M : ℕ → ℝ) (hM_nn : ∀ p, 0 ≤ M p)
    (hM : ∀ (p : ℕ) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ a),
      ∀ i ∈ Finset.Icc 1 ((p - 1) / orderOf (a : ZMod p)),
        ‖cyclotomicPeriod p a ((g p hp hpa ^ i : (ZMod p)ˣ) : ZMod p).val‖ ≤ M p) :
    (sumOmegaPowSubOne a x u : ℝ) ≤
      (u : ℝ) * EulerProduct.mertensSecondSum x +
        (u : ℝ) * ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
          M p / (orderOf (a : ZMod p) : ℝ) := by
  refine (theorem1_boundA_le_mertens a x u g hg).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_attach ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (Nat.cast_nonneg u)
  have hp := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1
  have hpa := (Finset.mem_filter.mp p.2).2
  set f := orderOf (a : ZMod p.1); set e := (p.1 - 1) / f
  have hf_pos : 0 < f := orderOf_pos_of_not_dvd hp hpa
  have hef : e * f = p.1 - 1 := Nat.div_mul_cancel (orderOf_dvd_prime_sub_one hp hpa)
  have hsum_le : ∑ i ∈ Finset.Icc 1 e,
      ‖cyclotomicPeriod p.1 a ((g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖ ≤
      (e : ℝ) * M p.1 := by
    calc
      ∑ i ∈ Finset.Icc 1 e,
          ‖cyclotomicPeriod p.1 a ((g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖
          ≤ ∑ _i ∈ Finset.Icc 1 e, M p.1 := Finset.sum_le_sum fun i hi ↦ hM p.1 hp hpa i hi
      _ = (e : ℝ) * M p.1 := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have he_le : (e : ℝ) / (p.1 : ℝ) ≤ 1 / (f : ℝ) := by
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hp.pos
    have hf_rpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
    rw [div_le_div_iff₀ hp_pos hf_rpos, one_mul]
    have hef_r : (e : ℝ) * (f : ℝ) ≤ (p.1 : ℝ) := by
      exact_mod_cast hef.le.trans (Nat.sub_le p.1 1)
    linarith
  calc
    (∑ i ∈ Finset.Icc 1 e,
        ‖cyclotomicPeriod p.1 a ((g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖) / (p.1 : ℝ)
        ≤ ((e : ℝ) * M p.1) / (p.1 : ℝ) := div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = ((e : ℝ) / (p.1 : ℝ)) * M p.1 := by ring
    _ ≤ (1 / (f : ℝ)) * M p.1 := mul_le_mul_of_nonneg_right he_le (hM_nn p.1)
    _ = M p.1 / (f : ℝ) := by ring

/-! ### 2. Section 2c: Trigonometric Sine-Ratio Estimate for Bound B -/

private lemma norm_zetaPrime_zpow_sub_one (p : ℕ) (r : ℤ) :
    ‖zetaPrime p ^ r - 1‖ = 2 * |Real.sin (Real.pi * (r : ℝ) / (p : ℝ))| := by
  set θ : ℝ := Real.pi * (r : ℝ) / (p : ℝ)
  have hexp_eq : zetaPrime p ^ r - 1 =
      2 * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) * (Real.sin θ : ℂ) := by
    rw [zetaPrime_zpow_eq_exp,
      show (2 : ℂ) * Real.pi * Complex.I * (r : ℤ) / p = ((2 * θ : ℝ) : ℂ) * Complex.I by
        dsimp [θ]; push_cast; ring,
      show ((2 * θ : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_add, Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    ring_nf
    rw [Complex.I_sq]
    linear_combination h1
  rw [hexp_eq, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Trigonometric sine-ratio bound for partial sums of cyclotomic periods (`main.tex`, line 289):
$$\left|\sum_{m=1}^k \eta_{h_m, p}\right|
  \le \sum_{j=1}^{f_p} \left|\frac{\sin(\pi a^j f_p k / p)}{\sin(\pi a^j f_p / p)}\right|.$$ -/
theorem norm_sum_permMulOrder_cyclotomicPeriod_le_sin {p : ℕ} (hp : p.Prime) {a : ℤ}
    (hpa : ¬ (p : ℤ) ∣ a) (k : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p a (permMulOrder p a m)‖ ≤
      ∑ j ∈ Finset.Icc 1 (orderOf (a : ZMod p)),
        |Real.sin (Real.pi * (a ^ j : ℝ) * (orderOf (a : ZMod p) : ℝ) * (k : ℝ) / (p : ℝ)) /
          Real.sin (Real.pi * (a ^ j : ℝ) * (orderOf (a : ZMod p) : ℝ) / (p : ℝ))| := by
  have hFact : Fact p.Prime := ⟨hp⟩
  set f := orderOf (a : ZMod p)
  have hrew : ∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p a (permMulOrder p a m) =
      ∑ j ∈ Finset.Icc 1 f,
        ∑ m ∈ Finset.Icc 1 k, (zetaPrime p ^ ((f : ℤ) * a ^ j)) ^ m := by
    have hm : ∀ m ∈ Finset.Icc 1 k,
        cyclotomicPeriod p a (permMulOrder p a m) =
        ∑ j ∈ Finset.Icc 1 f, (zetaPrime p ^ ((f : ℤ) * a ^ j)) ^ m := fun m _ ↦ by
      have hcong : ((permMulOrder p a m : ℕ) : ZMod p) = ((m * f : ℕ) : ZMod p) := by
        simpa [f] using permMulOrder_natCast_eq p a m
      rw [cyclotomicPeriod_congr hp.ne_zero a hcong, cyclotomicPeriod_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hm, Finset.sum_comm]
  rw [hrew]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  set r : ℤ := (f : ℤ) * a ^ j
  set z : ℂ := zetaPrime p ^ r
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnotdvd_r : ¬ (p : ℤ) ∣ r := by
    intro hdvd
    rcases hp_int.dvd_mul.mp hdvd with hpf | hpaj
    · have hf_lt : f < p :=
        Nat.lt_of_le_of_lt
          (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (orderOf_dvd_prime_sub_one hp hpa))
          (Nat.sub_lt hp.pos zero_lt_one)
      have hf_pos : 0 < f := orderOf_pos_of_not_dvd hp hpa
      exact Nat.not_dvd_of_pos_of_lt hf_pos hf_lt (Int.ofNat_dvd.mp hpf)
    · exact hpa (hp_int.dvd_of_dvd_pow hpaj)
  have hz_ne1 : z ≠ 1 := fun h1 ↦
    hnotdvd_r ((isPrimitiveRoot_zetaPrime hp.ne_zero).zpow_eq_one_iff_dvd r |>.mp h1)
  have hgeom : (z - 1) * ∑ m ∈ Finset.Icc 1 k, z ^ m = z * (z ^ k - 1) := by
    have hbij : ∑ m ∈ Finset.Icc 1 k, z ^ m = ∑ m ∈ Finset.range k, z ^ (m + 1) :=
      Finset.sum_bij (fun m _ ↦ m - 1)
        (fun _ hm ↦ Finset.mem_range.mpr (by
          rcases Finset.mem_Icc.mp hm with ⟨_, h2⟩; omega))
        (fun _ hm₁ _ hm₂ h ↦ by
          rcases Finset.mem_Icc.mp hm₁ with ⟨_, h1⟩
          rcases Finset.mem_Icc.mp hm₂ with ⟨_, h2⟩; omega)
        (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hm; omega⟩, Nat.add_sub_cancel m 1⟩)
        (fun _ hm ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1])
    have hpow_succ : ∑ m ∈ Finset.range k, z ^ (m + 1) = z * ∑ m ∈ Finset.range k, z ^ m := by
      simp_rw [pow_succ', Finset.mul_sum]
    rw [hbij, hpow_succ, ← mul_assoc, mul_comm (z - 1) z, mul_assoc, mul_geom_sum]
  have hnorm_mul : ‖z - 1‖ * ‖∑ m ∈ Finset.Icc 1 k, z ^ m‖ = ‖z ^ k - 1‖ := by
    have h := congrArg norm hgeom
    rw [norm_mul, norm_mul] at h
    have hznorm : ‖z‖ = 1 := by dsimp [z]; rw [norm_zpow, norm_zetaPrime, one_zpow]
    rwa [hznorm, one_mul] at h
  have hzk : z ^ k = zetaPrime p ^ (r * (k : ℤ)) := by
    dsimp [z]; rw [← zpow_natCast, ← zpow_mul]
  rw [norm_zetaPrime_zpow_sub_one, hzk, norm_zetaPrime_zpow_sub_one] at hnorm_mul
  have hsin_ne : Real.sin (Real.pi * (r : ℝ) / (p : ℝ)) ≠ 0 := by
    intro h0
    have h1 : ‖z - 1‖ = 0 := by rw [norm_zetaPrime_zpow_sub_one, h0, abs_zero, mul_zero]
    exact hz_ne1 (sub_eq_zero.mp (norm_eq_zero.mp h1))
  have hdiv : ‖∑ m ∈ Finset.Icc 1 k, z ^ m‖ =
      |Real.sin (Real.pi * (a ^ j : ℝ) * (f : ℝ) * (k : ℝ) / (p : ℝ)) /
        Real.sin (Real.pi * (a ^ j : ℝ) * (f : ℝ) / (p : ℝ))| := by
    have heq1 : Real.pi * ((r * (k : ℤ) : ℤ) : ℝ) / (p : ℝ) =
        Real.pi * (a ^ j : ℝ) * (f : ℝ) * (k : ℝ) / (p : ℝ) := by
      dsimp [r]; push_cast; ring
    have heq2 : Real.pi * (r : ℝ) / (p : ℝ) =
        Real.pi * (a ^ j : ℝ) * (f : ℝ) / (p : ℝ) := by
      dsimp [r]; push_cast; ring
    rw [heq1, heq2] at hnorm_mul
    rw [abs_div, eq_div_iff (abs_ne_zero.mpr (heq2 ▸ hsin_ne))]
    linarith
  exact hdiv.le

/-- **Section 2c trigonometric Bound B estimate** (`main.tex`, line 293):
$$D(u) \le 2 u \sum_{p \le x} \frac{1}{p}
  + 2 \pi u \sum_{\substack{p \le x \\ p \nmid a}} \frac{1}{p^2}
      \sum_{k=1}^{p-2} \sum_{j=1}^{f_p}
        \left|\frac{\sin(\pi a^j f_p k / p)}{\sin(\pi a^j f_p / p)}\right|.$$ -/
theorem theorem1_boundB_sin_le_mertens (a : ℤ) (x : ℝ) (u : ℕ) :
    (sumOmegaPowSubOne a x u : ℝ) ≤
      2 * (u : ℝ) * EulerProduct.mertensSecondSum x +
        2 * Real.pi * (u : ℝ) *
          ∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
            (∑ k ∈ Finset.Icc 1 (p.1 - 2),
              ∑ j ∈ Finset.Icc 1 (orderOf (a : ZMod p.1)),
                |Real.sin (Real.pi * (a ^ j : ℝ) * (orderOf (a : ZMod p.1) : ℝ) * (k : ℝ) /
                    (p.1 : ℝ)) /
                  Real.sin (Real.pi * (a ^ j : ℝ) * (orderOf (a : ZMod p.1) : ℝ) /
                    (p.1 : ℝ))|) /
              ((p.1 : ℝ) ^ 2) := by
  refine (theorem1_boundB_le_mertens a x u).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_attach ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (by positivity)
  have hp := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1
  have hpa := (Finset.mem_filter.mp p.2).2
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ ↦ norm_sum_permMulOrder_cyclotomicPeriod_le_sin hp hpa k)
    (by positivity)

/-! ### 3. Section 2d: Abel Summation to `W(x) = O(x^{1/4})` and Large-Order Prime Bound -/

/-- Finite Abel summation by parts relating $W(x)$ and $D(u)$ (`main.tex`, line 303): for
`N = ⌈x⌉₊ - 1` with `1 ≤ N`,
$$W(x) = \frac{D(N)}{N} + \sum_{u=1}^{N-1} \frac{D(u)}{u(u+1)}.$$ -/
theorem sumOmegaPowSubOneDiv_eq_abel (a : ℤ) (x : ℝ) (hN : 1 ≤ ⌈x⌉₊ - 1) :
    sumOmegaPowSubOneDiv a x =
      (sumOmegaPowSubOne a x (⌈x⌉₊ - 1) : ℝ) / ((⌈x⌉₊ - 1 : ℕ) : ℝ) +
        ∑ u ∈ Finset.Icc 1 (⌈x⌉₊ - 1 - 1),
          (sumOmegaPowSubOne a x u : ℝ) / ((u : ℝ) * ((u : ℝ) + 1)) := by
  set N := ⌈x⌉₊ - 1
  have hIco : Finset.Ico 1 ⌈x⌉₊ = Finset.Icc 1 N := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [sumOmegaPowSubOneDiv_def, hIco]
  have hmain : ∀ M : ℕ, 1 ≤ M →
      ∑ j ∈ Finset.Icc 1 M, (omegaLe (a ^ j - 1) x : ℝ) / (j : ℝ) =
        (sumOmegaPowSubOne a x M : ℝ) / (M : ℝ) +
          ∑ u ∈ Finset.Icc 1 (M - 1),
            (sumOmegaPowSubOne a x u : ℝ) / ((u : ℝ) * ((u : ℝ) + 1)) := fun M hM ↦ by
    induction M, hM using Nat.le_induction with
    | base =>
      simp [sumOmegaPowSubOne_def]
    | succ d hd ih =>
      have hIcc1 : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm1 : d + 1 ∉ Finset.Icc 1 d := by simp only [Finset.mem_Icc]; omega
      have hIcc2 : Finset.Icc 1 (d + 1 - 1) = insert d (Finset.Icc 1 (d - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm2 : d ∉ Finset.Icc 1 (d - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc1, Finset.sum_insert hnm1, ih, hIcc2, Finset.sum_insert hnm2]
      have hD_succ : (sumOmegaPowSubOne a x (d + 1) : ℝ) =
          (omegaLe (a ^ (d + 1) - 1) x : ℝ) + (sumOmegaPowSubOne a x d : ℝ) := by
        rw [sumOmegaPowSubOne_def, hIcc1, Finset.sum_insert hnm1, Nat.cast_add]; rfl
      rw [hD_succ]
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      push_cast
      field_simp
      ring
  exact hmain N hN

private lemma sum_Icc_inv_succ_le_log (m : ℕ) :
    ∑ u ∈ Finset.Icc 1 m, 1 / ((u : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ d ih =>
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : d + 1 ∉ Finset.Icc 1 d := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnm]
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hd2 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
    have hstep : 1 / (((d + 1 : ℕ) : ℝ) + 1) ≤
        Real.log (((d + 1 : ℕ) : ℝ) + 1) - Real.log ((d : ℝ) + 1) := by
      have hlog := Real.one_sub_inv_le_log_of_pos
        (div_pos hd2 hd1 : 0 < (((d + 1 : ℕ) : ℝ) + 1) / ((d : ℝ) + 1))
      rw [Real.log_div hd2.ne' hd1.ne', inv_div] at hlog
      have hident : 1 - ((d : ℝ) + 1) / (((d + 1 : ℕ) : ℝ) + 1) =
          1 / (((d + 1 : ℕ) : ℝ) + 1) := by push_cast; field_simp; ring
      linarith
    linarith

/-- **Section 2d Abel-summation transfer** (`main.tex`, line 303): if $D(u) = O(u x^{1/4} / \log x)$
uniformly for $1 \le u \le x$, then $W(x) = O(x^{1/4})$. -/
theorem sumOmegaPowSubOneDiv_isBigO_quarter_of_sumOmegaPowSubOne (a : ℤ)
    (hD : ∃ C : ℝ, ∀ᶠ x in Filter.atTop, ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ x →
      (sumOmegaPowSubOne a x u : ℝ) ≤ C * (u : ℝ) * (x ^ ((1 : ℝ) / 4)) / Real.log x) :
    (fun x : ℝ ↦ sumOmegaPowSubOneDiv a x) =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) := by
  obtain ⟨C, hC⟩ := hD
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0 * (1 / Real.log 2 + 1), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hC] with x hx2 hCx
  set C₀ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right C 0
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx2
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
  have hceil_ge2 : 2 ≤ ⌈x⌉₊ := by
    have h2 : ((2 : ℕ) : ℝ) ≤ (⌈x⌉₊ : ℝ) := by
      have : ((2 : ℕ) : ℝ) ≤ x := by norm_num1; exact hx2
      exact this.trans (Nat.le_ceil x)
    exact Nat.cast_le.mp h2
  set N := ⌈x⌉₊ - 1
  have hN1 : 1 ≤ N := by omega
  have hNx : (N : ℝ) ≤ x := by
    refine le_of_not_gt fun hlt ↦ ?_
    have hle : ⌈x⌉₊ ≤ N := Nat.ceil_le.mpr hlt.le
    omega
  rw [Real.norm_of_nonneg (sumOmegaPowSubOneDiv_nonneg a x),
    Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), sumOmegaPowSubOneDiv_eq_abel a x hN1]
  have htermN : (sumOmegaPowSubOne a x N : ℝ) / (N : ℝ) ≤
      C₀ * (x ^ ((1 : ℝ) / 4)) / Real.log x := by
    have hDN := (hCx N hN1 hNx).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0)
          (Nat.cast_nonneg N)) (Real.rpow_nonneg hx_pos.le _)) hlogx_pos.le)
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN1)]
    calc
      (sumOmegaPowSubOne a x N : ℝ) ≤ C₀ * (N : ℝ) * (x ^ ((1 : ℝ) / 4)) / Real.log x := hDN
      _ = C₀ * (x ^ ((1 : ℝ) / 4)) / Real.log x * (N : ℝ) := by ring
  have hsum_u : ∑ u ∈ Finset.Icc 1 (N - 1),
      (sumOmegaPowSubOne a x u : ℝ) / ((u : ℝ) * ((u : ℝ) + 1)) ≤
      C₀ * (x ^ ((1 : ℝ) / 4)) / Real.log x * Real.log x := by
    calc
      ∑ u ∈ Finset.Icc 1 (N - 1),
          (sumOmegaPowSubOne a x u : ℝ) / ((u : ℝ) * ((u : ℝ) + 1))
          ≤ ∑ u ∈ Finset.Icc 1 (N - 1),
              (C₀ * (x ^ ((1 : ℝ) / 4)) / Real.log x) * (1 / ((u : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            rcases Finset.mem_Icc.mp hu with ⟨hu1, huN⟩
            have hux : (u : ℝ) ≤ x := (Nat.cast_le.mpr (by omega : u ≤ N)).trans hNx
            have hDu := (hCx u hu1 hux).trans
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0)
                  (Nat.cast_nonneg u)) (Real.rpow_nonneg hx_pos.le _)) hlogx_pos.le)
            have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
            calc
              (sumOmegaPowSubOne a x u : ℝ) / ((u : ℝ) * ((u : ℝ) + 1))
                  ≤ (C₀ * (u : ℝ) * (x ^ ((1 : ℝ) / 4)) / Real.log x) /
                      ((u : ℝ) * ((u : ℝ) + 1)) :=
                    div_le_div_of_nonneg_right hDu (by positivity)
              _ = (C₀ * (x ^ ((1 : ℝ) / 4)) / Real.log x) * (1 / ((u : ℝ) + 1)) := by
                    field_simp
      _ = (C₀ * (x ^ ((1 : ℝ) / 4)) / Real.log x) *
            ∑ u ∈ Finset.Icc 1 (N - 1), 1 / ((u : ℝ) + 1) := by
            rw [← Finset.mul_sum]
      _ ≤ (C₀ * (x ^ ((1 : ℝ) / 4)) / Real.log x) * Real.log (((N - 1 : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_succ_le_log (N - 1)) (by positivity)
      _ ≤ (C₀ * (x ^ ((1 : ℝ) / 4)) / Real.log x) * Real.log x := by
            refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
            have hcast : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by
              have : (N - 1) + 1 = N := Nat.sub_add_cancel hN1
              exact_mod_cast this
            linarith
  have hlog_inv : 1 / Real.log x ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hlog2 hlogx
  calc
    (sumOmegaPowSubOne a x N : ℝ) / (N : ℝ) +
        ∑ u ∈ Finset.Icc 1 (N - 1),
          (sumOmegaPowSubOne a x u : ℝ) / ((u : ℝ) * ((u : ℝ) + 1))
        ≤ C₀ * (x ^ ((1 : ℝ) / 4)) / Real.log x +
            C₀ * (x ^ ((1 : ℝ) / 4)) / Real.log x * Real.log x := add_le_add htermN hsum_u
    _ = C₀ * (x ^ ((1 : ℝ) / 4)) * (1 / Real.log x + 1) := by field_simp
    _ ≤ C₀ * (x ^ ((1 : ℝ) / 4)) * (1 / Real.log 2 + 1) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hlog_inv le_rfl) (by positivity)
    _ = C₀ * (1 / Real.log 2 + 1) * (x ^ ((1 : ℝ) / 4)) := by ring

/-- **Section 2d transfer to $S(x) = O(x^{1/4})$** (`main.tex`, line 303). -/
theorem artinOrderRecipSum_isBigO_quarter_of_sumOmegaPowSubOne (a : ℤ)
    (hD : ∃ C : ℝ, ∀ᶠ x in Filter.atTop, ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ x →
      (sumOmegaPowSubOne a x u : ℝ) ≤ C * (u : ℝ) * (x ^ ((1 : ℝ) / 4)) / Real.log x) :
    (fun x : ℝ ↦ Int.artinOrderRecipSum a x) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) := by
  refine Asymptotics.IsBigO.trans ?_ (sumOmegaPowSubOneDiv_isBigO_quarter_of_sumOmegaPowSubOne a hD)
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (Int.artinOrderRecipSum_nonneg a x),
    Real.norm_of_nonneg (sumOmegaPowSubOneDiv_nonneg a x), one_mul]
  exact artinOrderRecipSum_le_sumOmegaPowSubOneDiv a x

/-- Statement of the Murty--Srinivasan criterion (M. R. Murty & S. Srinivasan, *Some remarks on
Artin's conjecture*, Canad. Math. Bull. **30** (1987), no. 1, 80--85): if `a ≠ -1` is not a
perfect square and `S(x) = O(x ^ (1 / 4))`, then `a` is a primitive root modulo infinitely many
primes. -/
def MurtySrinivasanCriterion : Prop :=
  ∀ {a : ℤ}, a ≠ -1 → ¬ IsSquare a →
    (fun x : ℝ ↦ Int.artinOrderRecipSum a x) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) →
    Int.IsArtinPrimitiveRoot a

/-- Definitional equality for `MurtySrinivasanCriterion`. -/
lemma murtySrinivasanCriterion_def :
    MurtySrinivasanCriterion =
      (∀ {a : ℤ}, a ≠ -1 → ¬ IsSquare a →
        (fun x : ℝ ↦ Int.artinOrderRecipSum a x) =O[Filter.atTop]
          (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) →
        Int.IsArtinPrimitiveRoot a) :=
  rfl

/-- Deduction of infinitely many primitive roots from $D(u) = O(u x^{1/4} / \log x)$ via the
Murty--Srinivasan criterion `MurtySrinivasanCriterion` (`main.tex`, line 303). -/
theorem isArtinPrimitiveRoot_of_sumOmegaPowSubOne (hMS : MurtySrinivasanCriterion)
    {a : ℤ} (ha₁ : a ≠ -1) (ha₂ : ¬ IsSquare a)
    (hD : ∃ C : ℝ, ∀ᶠ x in Filter.atTop, ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ x →
      (sumOmegaPowSubOne a x u : ℝ) ≤ C * (u : ℝ) * (x ^ ((1 : ℝ) / 4)) / Real.log x) :
    Int.IsArtinPrimitiveRoot a :=
  hMS ha₁ ha₂ (artinOrderRecipSum_isBigO_quarter_of_sumOmegaPowSubOne a hD)

/-- Specialization of `isArtinPrimitiveRoot_of_sumOmegaPowSubOne` to positive non-square integers
`1 < a` (`main.tex`, lines 58, 303). -/
theorem isArtinPrimitiveRoot_of_one_lt_and_sumOmegaPowSubOne (hMS : MurtySrinivasanCriterion)
    {a : ℤ} (ha : 1 < a) (ha₂ : ¬ IsSquare a)
    (hD : ∃ C : ℝ, ∀ᶠ x in Filter.atTop, ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ x →
      (sumOmegaPowSubOne a x u : ℝ) ≤ C * (u : ℝ) * (x ^ ((1 : ℝ) / 4)) / Real.log x) :
    Int.IsArtinPrimitiveRoot a :=
  isArtinPrimitiveRoot_of_sumOmegaPowSubOne hMS (by omega) ha₂ hD

/-- **Section 2d large-order prime estimate** (`main.tex`, line 305):
$$\sum_{\substack{p < x, \, p \nmid a \\ f_p > p^{3/4}}} \frac{1}{f_p}
  = O\!\left(\frac{x^{1/4}}{\log x}\right).$$ -/
theorem artinOrderRecipSum_largeOrder_isBigO (a : ℤ) :
    (fun x : ℝ ↦
      ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦
          ¬ (p : ℤ) ∣ a ∧ (p : ℝ) ^ ((3 : ℝ) / 4) < (orderOf (a : ZMod p) : ℝ)),
        1 / (orderOf (a : ZMod p) : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4) / Real.log x) := by
  have hlog_asympt :
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 5)) =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4) / Real.log x) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 20 by norm_num)
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), h1.bound zero_lt_one] with x hx2 hlog
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _),
      one_mul] at hlog
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _),
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx_pos.le _) hlog_pos.le), one_mul,
      le_div_iff₀ hlog_pos]
    have hrpow_split : x ^ ((1 : ℝ) / 4) = x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 20) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [hrpow_split]
    exact mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx_pos.le _)
  refine Asymptotics.IsBigO.trans ?_
    ((Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4) / Real.log x) Filter.atTop).add
      hlog_asympt)
  refine Asymptotics.isBigO_iff.mpr ⟨640, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ((4 : ℝ) ^ (5 : ℝ))] with x hx45
  have hx_ge4 : 4 ≤ x := by
    have : (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
    have : (4 : ℝ) ^ (1 : ℝ) ≤ (4 : ℝ) ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set S := (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦
    ¬ (p : ℤ) ∣ a ∧ (p : ℝ) ^ ((3 : ℝ) / 4) < (orderOf (a : ZMod p) : ℝ))
  have hS_nn : 0 ≤ ∑ p ∈ S, 1 / (orderOf (a : ZMod p) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.norm_of_nonneg hS_nn,
    Real.norm_of_nonneg (add_nonneg (div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx_pos.le)
      (Real.rpow_nonneg hx_pos.le _))]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 5))
    (fun p : ℕ ↦ 1 / (orderOf (a : ZMod p) : ℝ))
  have hsmall : ∑ p ∈ S.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 5)),
      1 / (orderOf (a : ZMod p) : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
    have hsub : S.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 5)) ⊆
        Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 5)⌋₊ := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpS, hple⟩
      have hp_prime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hpS).1
      exact Finset.mem_Icc.mpr ⟨hp_prime.pos, Nat.le_floor hple⟩
    calc
      ∑ p ∈ S.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 5)),
          1 / (orderOf (a : ZMod p) : ℝ)
          ≤ ∑ _p ∈ S.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 5)), (1 : ℝ) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hpS := (Finset.mem_filter.mp hp).1
            rcases Finset.mem_filter.mp hpS with ⟨hp_below, hpa, _⟩
            have hord1 : (1 : ℝ) ≤ (orderOf (a : ZMod p) : ℝ) := by
              exact_mod_cast orderOf_pos_of_not_dvd (Nat.prime_of_mem_primesBelow hp_below) hpa
            exact (one_div_le_one_div_of_le zero_lt_one hord1).trans_eq one_div_one
      _ = ((S.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 5))).card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 5)⌋₊).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (⌊x ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by simp
      _ ≤ x ^ ((1 : ℝ) / 5) := Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
  set L := S.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ x ^ ((1 : ℝ) / 5))
  have hlarge : ∑ p ∈ L, 1 / (orderOf (a : ZMod p) : ℝ) ≤
      640 * (x ^ ((1 : ℝ) / 4) / Real.log x) := by
    set K := ⌈Real.log x / Real.log 2⌉₊ + 1
    have hcover : L ⊆ (Finset.range K).biUnion fun k ↦
        (Nat.primesLE ⌊x / (2 : ℝ) ^ k⌋₊).filter (fun p : ℕ ↦
          ¬ (p : ℤ) ∣ a ∧ (p : ℝ) ^ ((3 : ℝ) / 4) < (orderOf (a : ZMod p) : ℝ) ∧
          x ^ ((1 : ℝ) / 5) < (p : ℝ) ∧ x / (2 : ℝ) ^ (k + 1) < (p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hgt⟩
      rw [not_le] at hgt
      rcases Finset.mem_filter.mp hpS with ⟨hp_below, hpa, hord_gt⟩
      have hp_prime := Nat.prime_of_mem_primesBelow hp_below
      have hp_lt_x : (p : ℝ) ≤ x := (Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow hp_below)).le
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hratio : 1 ≤ x / (p : ℝ) := (one_le_div hp_pos).mpr hp_lt_x
      set k := ⌊Real.log (x / (p : ℝ)) / Real.log 2⌋₊
      have hk_nn : 0 ≤ Real.log (x / (p : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg hratio) (Real.log_pos one_lt_two).le
      have hk_lt_K : k < K := by
        have hle_log : Real.log (x / (p : ℝ)) ≤ Real.log x :=
          Real.log_le_log (div_pos hx_pos hp_pos)
            (div_le_self hx_pos.le (by exact_mod_cast hp_prime.one_lt.le))
        have hk_le : (k : ℝ) ≤ Real.log x / Real.log 2 :=
          (Nat.floor_le hk_nn).trans
            (div_le_div_of_nonneg_right hle_log (Real.log_pos one_lt_two).le)
        have hceil_le : (k : ℝ) ≤ (⌈Real.log x / Real.log 2⌉₊ : ℝ) := hk_le.trans (Nat.le_ceil _)
        have hk_nat : k ≤ ⌈Real.log x / Real.log 2⌉₊ := by exact_mod_cast hceil_le
        omega
      have hk_le_log : (k : ℝ) * Real.log 2 ≤ Real.log (x / (p : ℝ)) :=
        (le_div_iff₀ (Real.log_pos one_lt_two)).mp (Nat.floor_le hk_nn)
      have hlog_lt_k1 : Real.log (x / (p : ℝ)) < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        have h1 := Nat.lt_floor_add_one (Real.log (x / (p : ℝ)) / Real.log 2)
        have h2 := (div_lt_iff₀ (Real.log_pos one_lt_two)).mp h1
        push_cast at h2 ⊢; exact h2
      have hpow_le : (2 : ℝ) ^ k ≤ x / (p : ℝ) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
        exact (Real.le_log_iff_exp_le (div_pos hx_pos hp_pos)).mp hk_le_log
      have hlt_pow : x / (p : ℝ) < (2 : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
        exact (Real.log_lt_iff_lt_exp (div_pos hx_pos hp_pos)).mp hlog_lt_k1
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_K,
        Finset.mem_filter.mpr
          ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hp_prime⟩, hpa, hord_gt, hgt, ?_⟩⟩
      · exact (le_div_iff₀ (by positivity)).mpr (by
          have := (le_div_iff₀ hp_pos).mp hpow_le; linarith)
      · rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hp_pos).mp hlt_pow; linarith
    have hblock : ∀ k ∈ Finset.range K,
        ∑ p ∈ (Nat.primesLE ⌊x / (2 : ℝ) ^ k⌋₊).filter (fun p : ℕ ↦
            ¬ (p : ℤ) ∣ a ∧ (p : ℝ) ^ ((3 : ℝ) / 4) < (orderOf (a : ZMod p) : ℝ) ∧
            x ^ ((1 : ℝ) / 5) < (p : ℝ) ∧ x / (2 : ℝ) ^ (k + 1) < (p : ℝ)),
          1 / (orderOf (a : ZMod p) : ℝ) ≤
        80 * (x ^ ((1 : ℝ) / 4) / Real.log x) * ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ k := fun k _ ↦ by
      set Bk := (Nat.primesLE ⌊x / (2 : ℝ) ^ k⌋₊).filter (fun p : ℕ ↦
        ¬ (p : ℤ) ∣ a ∧ (p : ℝ) ^ ((3 : ℝ) / 4) < (orderOf (a : ZMod p) : ℝ) ∧
        x ^ ((1 : ℝ) / 5) < (p : ℝ) ∧ x / (2 : ℝ) ^ (k + 1) < (p : ℝ))
      by_cases hBk : Bk.Nonempty
      · rcases hBk with ⟨p₀, hp₀⟩
        rcases Finset.mem_filter.mp hp₀ with ⟨hp₀_le, _, _, hp₀_gt5, _⟩
        have hp₀_x : (p₀ : ℝ) ≤ x / (2 : ℝ) ^ k :=
          (Nat.le_floor_iff (by positivity)).mp (Nat.mem_primesLE.mp hp₀_le).1
        set y := x / (2 : ℝ) ^ k
        have hy_gt5 : x ^ ((1 : ℝ) / 5) < y := lt_of_lt_of_le hp₀_gt5 hp₀_x
        have hy_ge4 : 4 ≤ y := by
          have h4_le_x5 : 4 ≤ x ^ ((1 : ℝ) / 5) := by
            calc
              (4 : ℝ) = ((4 : ℝ) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ x ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) hx45 (by norm_num)
          linarith
        have hlogy : Real.log x / 5 ≤ Real.log y := by
          have hlog5 : Real.log (x ^ ((1 : ℝ) / 5)) ≤ Real.log y :=
            Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy_gt5.le
          rw [Real.log_rpow hx_pos] at hlog5
          linarith
        have hcheb : (Bk.card : ℝ) ≤ 40 * y / Real.log x := by
          have hcard1 : Bk.card ≤ Nat.primeCounting ⌊y⌋₊ := by
            rw [← Nat.primesLE_card_eq_primeCounting]
            exact Finset.card_le_card (Finset.filter_subset _ _)
          have hcb := Nat.primeCounting_floor_le_mul_div_log hy_ge4
          have h1 : (Bk.card : ℝ) ≤ 8 * y / Real.log y := (Nat.cast_le.mpr hcard1).trans hcb
          have hlogy_pos : 0 < Real.log y := by linarith
          calc
            (Bk.card : ℝ) ≤ 8 * y / Real.log y := h1
            _ ≤ 8 * y / (Real.log x / 5) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hlogy
            _ = 40 * y / Real.log x := by ring
        have hterm_le : ∀ p ∈ Bk, 1 / (orderOf (a : ZMod p) : ℝ) ≤ 2 * (y ^ (-((3 : ℝ) / 4))) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_le, hpa, hord_gt, _, hp_gt_half⟩
          have hp_prime := Nat.prime_of_mem_primesLE hp_le
          have hord_pos : (0 : ℝ) < (orderOf (a : ZMod p) : ℝ) :=
            Nat.cast_pos.mpr (orderOf_pos_of_not_dvd hp_prime hpa)
          have hy2_le_p : y / 2 ≤ (p : ℝ) := by
            have : x / (2 : ℝ) ^ (k + 1) = y / 2 := by dsimp [y]; rw [pow_succ]; ring
            linarith
          have hp34_le : (y / 2) ^ ((3 : ℝ) / 4) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hy2_le_p (by norm_num)
          have h2_34 : (y / 2) ^ ((3 : ℝ) / 4) = y ^ ((3 : ℝ) / 4) / (2 : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.div_rpow (by positivity) (by norm_num) ((3 : ℝ) / 4)
          have h2_le2 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
              (Real.rpow_one 2)
          have hy34_pos : 0 < y ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
          have hy34_div_le : y ^ ((3 : ℝ) / 4) / 2 ≤ (orderOf (a : ZMod p) : ℝ) := by
            have h1 : y ^ ((3 : ℝ) / 4) / 2 ≤ y ^ ((3 : ℝ) / 4) / (2 : ℝ) ^ ((3 : ℝ) / 4) :=
              div_le_div_of_nonneg_left hy34_pos.le (by positivity) h2_le2
            linarith
          calc
            1 / (orderOf (a : ZMod p) : ℝ) ≤ 1 / (y ^ ((3 : ℝ) / 4) / 2) :=
              one_div_le_one_div_of_le (by positivity) hy34_div_le
            _ = 2 * (y ^ ((3 : ℝ) / 4))⁻¹ := by ring
            _ = 2 * (y ^ (-((3 : ℝ) / 4))) := by rw [Real.rpow_neg (by positivity)]
        calc
          ∑ p ∈ Bk, 1 / (orderOf (a : ZMod p) : ℝ)
              ≤ ∑ _p ∈ Bk, 2 * (y ^ (-((3 : ℝ) / 4))) := Finset.sum_le_sum hterm_le
          _ = (Bk.card : ℝ) * (2 * (y ^ (-((3 : ℝ) / 4)))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (40 * y / Real.log x) * (2 * (y ^ (-((3 : ℝ) / 4)))) :=
                mul_le_mul_of_nonneg_right hcheb (by positivity)
          _ = 80 * (y * y ^ (-((3 : ℝ) / 4))) / Real.log x := by ring
          _ = 80 * (y ^ ((1 : ℝ) / 4)) / Real.log x := by
                congr 2
                conv_lhs => arg 1; rw [← Real.rpow_one y]
                rw [← Real.rpow_add (by positivity)]
                norm_num
          _ = 80 * (x ^ ((1 : ℝ) / 4) / Real.log x) * ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ k := by
                have hy_rpow : y ^ ((1 : ℝ) / 4) =
                    x ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ k := by
                  dsimp [y]
                  rw [Real.div_rpow hx_pos.le (by positivity) ((1 : ℝ) / 4),
                    ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
                    Real.rpow_neg (by norm_num), inv_pow,
                    ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) k,
                    ← Real.rpow_mul (by positivity), div_eq_mul_inv]
                  ring_nf
                rw [hy_rpow]; ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hBk, Finset.sum_empty]
        positivity
    have hbiUnion_le : ∑ p ∈ (Finset.range K).biUnion (fun k ↦
          (Nat.primesLE ⌊x / (2 : ℝ) ^ k⌋₊).filter (fun p : ℕ ↦
            ¬ (p : ℤ) ∣ a ∧ (p : ℝ) ^ ((3 : ℝ) / 4) < (orderOf (a : ZMod p) : ℝ) ∧
            x ^ ((1 : ℝ) / 5) < (p : ℝ) ∧ x / (2 : ℝ) ^ (k + 1) < (p : ℝ))),
          1 / (orderOf (a : ZMod p) : ℝ) ≤
        ∑ k ∈ Finset.range K,
          ∑ p ∈ (Nat.primesLE ⌊x / (2 : ℝ) ^ k⌋₊).filter (fun p : ℕ ↦
              ¬ (p : ℤ) ∣ a ∧ (p : ℝ) ^ ((3 : ℝ) / 4) < (orderOf (a : ZMod p) : ℝ) ∧
              x ^ ((1 : ℝ) / 5) < (p : ℝ) ∧ x / (2 : ℝ) ^ (k + 1) < (p : ℝ)),
            1 / (orderOf (a : ZMod p) : ℝ) := by
      induction (Finset.range K) using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hks]
        set B₁ : Finset ℕ := (Nat.primesLE ⌊x / (2 : ℝ) ^ k⌋₊).filter (fun p : ℕ ↦
          ¬ (p : ℤ) ∣ a ∧ (p : ℝ) ^ ((3 : ℝ) / 4) < (orderOf (a : ZMod p) : ℝ) ∧
          x ^ ((1 : ℝ) / 5) < (p : ℝ) ∧ x / (2 : ℝ) ^ (k + 1) < (p : ℝ))
        set B₂ : Finset ℕ := s.biUnion fun j ↦ (Nat.primesLE ⌊x / (2 : ℝ) ^ j⌋₊).filter (fun p : ℕ ↦
          ¬ (p : ℤ) ∣ a ∧ (p : ℝ) ^ ((3 : ℝ) / 4) < (orderOf (a : ZMod p) : ℝ) ∧
          x ^ ((1 : ℝ) / 5) < (p : ℝ) ∧ x / (2 : ℝ) ^ (j + 1) < (p : ℝ))
        have hunion := Finset.sum_union_inter (s₁ := B₁) (s₂ := B₂)
          (f := fun p : ℕ ↦ 1 / (orderOf (a : ZMod p) : ℝ))
        have hinter : 0 ≤ ∑ p ∈ B₁ ∩ B₂, 1 / (orderOf (a : ZMod p) : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
    calc
      ∑ p ∈ L, 1 / (orderOf (a : ZMod p) : ℝ)
          ≤ ∑ p ∈ (Finset.range K).biUnion (fun k ↦
              (Nat.primesLE ⌊x / (2 : ℝ) ^ k⌋₊).filter (fun p : ℕ ↦
                ¬ (p : ℤ) ∣ a ∧ (p : ℝ) ^ ((3 : ℝ) / 4) < (orderOf (a : ZMod p) : ℝ) ∧
                x ^ ((1 : ℝ) / 5) < (p : ℝ) ∧ x / (2 : ℝ) ^ (k + 1) < (p : ℝ))),
              1 / (orderOf (a : ZMod p) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity
      _ ≤ ∑ k ∈ Finset.range K,
            ∑ p ∈ (Nat.primesLE ⌊x / (2 : ℝ) ^ k⌋₊).filter (fun p : ℕ ↦
                ¬ (p : ℤ) ∣ a ∧ (p : ℝ) ^ ((3 : ℝ) / 4) < (orderOf (a : ZMod p) : ℝ) ∧
                x ^ ((1 : ℝ) / 5) < (p : ℝ) ∧ x / (2 : ℝ) ^ (k + 1) < (p : ℝ)),
              1 / (orderOf (a : ZMod p) : ℝ) := hbiUnion_le
      _ ≤ ∑ k ∈ Finset.range K,
            80 * (x ^ ((1 : ℝ) / 4) / Real.log x) * ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ k :=
            Finset.sum_le_sum hblock
      _ = 80 * (x ^ ((1 : ℝ) / 4) / Real.log x) *
            ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ k := by
            rw [← Finset.mul_sum]
      _ ≤ 80 * (x ^ ((1 : ℝ) / 4) / Real.log x) * 8 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            set r : ℝ := (2 : ℝ) ^ (-((1 : ℝ) / 4))
            have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
            have hr_lt1 : r < 1 := by
              rw [← Real.rpow_zero (2 : ℝ)]
              exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
            have hr4 : r ^ 4 = 1 / 2 := by
              dsimp [r]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
            have h1_sub_r : 1 / 8 ≤ 1 - r := by
              have hid : (1 - r) * (1 + r + r ^ 2 + r ^ 3) = 1 - r ^ 4 := by ring
              have hsum4 : 1 + r + r ^ 2 + r ^ 3 ≤ 4 := by nlinarith
              nlinarith
            calc
              ∑ k ∈ Finset.range K, r ^ k ≤ ∑' k : ℕ, r ^ k :=
                (summable_geometric_of_lt_one hr_pos.le hr_lt1).sum_le_tsum
                  (Finset.range K) fun _ _ ↦ by positivity
              _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr_pos.le hr_lt1
              _ ≤ 8 := by
                rw [inv_le_comm₀ (by linarith) (by norm_num)]
                linarith
      _ = 640 * (x ^ ((1 : ℝ) / 4) / Real.log x) := by ring
  have hx5_pos : 0 < x ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hx_pos _
  linarith

/-! ### 4. Concrete Numerical Witness and Proof-Step Counterexamples -/

private lemma not_prime_dvd_one_local {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := fun hd ↦ by
  have h1 : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  have hp2 := hp.two_le; omega

/-- Concrete numerical evaluation $D(3) = \sum_{j=1}^3 \omega_5(2^j - 1) = 1$ at $a = 2$,
$x = 5$, $u = 3$, certifying non-vacuous joint satisfaction of Theorem 1 Bound B. -/
theorem theorem1_witness_two_five_three :
    sumOmegaPowSubOne 2 5 3 = 1 ∧
      (sumOmegaPowSubOne 2 5 3 : ℝ) ≤
        2 * (3 : ℝ) * EulerProduct.mertensSecondSum 5 +
          2 * Real.pi * (3 : ℝ) *
            ∑ p ∈ (Nat.primesLE ⌊(5 : ℝ)⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ (2 : ℤ)),
              (∑ k ∈ Finset.Icc 1 (p - 2),
                ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p 2 (permMulOrder p 2 m)‖) /
                ((p : ℝ) ^ 2) := by
  refine ⟨?_, theorem1_boundB_le_mertens 2 5 3⟩
  have hfloor : ⌊(5 : ℝ)⌋₊ = 5 := Nat.floor_natCast 5
  rw [sumOmegaPowSubOne_def]
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have h1 : omegaLe ((2 : ℤ) ^ 1 - 1) 5 = 0 := by
    rw [omegaLe_eq_sum_primesLE, hfloor]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    exact omegaPrime_of_not_dvd (not_prime_dvd_one_local (Nat.prime_of_mem_primesLE hp))
  have h2 : omegaLe ((2 : ℤ) ^ 2 - 1) 5 = 1 := by
    rw [omegaLe_eq_sum_primesLE, hfloor]
    have h3 : (3 : ℕ) ∈ Nat.primesLE 5 := Nat.mem_primesLE.mpr ⟨by norm_num, Nat.prime_three⟩
    rw [← Finset.add_sum_erase _ _ h3]
    have hp3 : omegaPrime 3 ((2 : ℤ) ^ 2 - 1) = 1 := by
      simp [omegaPrime_def, Nat.prime_three]
    have hrest : ∑ p ∈ (Nat.primesLE 5).erase 3, omegaPrime p ((2 : ℤ) ^ 2 - 1) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ omegaPrime_of_not_dvd fun hdvd ↦ ?_
      rcases Finset.mem_erase.mp hp with ⟨hne3, hp_le⟩
      have hp_prime := Nat.prime_of_mem_primesLE hp_le
      have hp_le5 := (Nat.mem_primesLE.mp hp_le).1
      have hp_ge2 := hp_prime.two_le
      interval_cases p
      · norm_num at hdvd
      · exact hne3 rfl
      · norm_num at hdvd
      · norm_num at hdvd
    omega
  have h3 : omegaLe ((2 : ℤ) ^ 3 - 1) 5 = 0 := by
    rw [omegaLe_eq_sum_primesLE, hfloor]
    refine Finset.sum_eq_zero fun p hp ↦ omegaPrime_of_not_dvd fun hdvd ↦ ?_
    have hp_prime := Nat.prime_of_mem_primesLE hp
    have hp_le5 := (Nat.mem_primesLE.mp hp).1
    have hp_ge2 := hp_prime.two_le
    interval_cases p <;> norm_num at hdvd
  omega

/-- Concrete non-vacuous specialization of Theorem 1 Bound A at $a = 2$, $x = 5$, $u = 3$,
exhibiting adapted primitive generators `g p hp hpa` with `orderOf (g p hp hpa) = p - 1` and
`g p hp hpa ^ ((p - 1) / orderOf ((2 : ℤ) : ZMod p)) = (isUnit_intCast_of_not_dvd hp hpa).unit`
alongside `D(3) = 1`. -/
theorem theorem1_boundA_witness_two_five_three :
    ∃ g : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (2 : ℤ) → (ZMod p)ˣ,
      (∀ (p : ℕ) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ (2 : ℤ)),
        orderOf (g p hp hpa) = p - 1 ∧
          g p hp hpa ^ ((p - 1) / orderOf ((2 : ℤ) : ZMod p)) =
            (isUnit_intCast_of_not_dvd hp hpa).unit) ∧
      sumOmegaPowSubOne 2 5 3 = 1 ∧
      (sumOmegaPowSubOne 2 5 3 : ℝ) ≤
        (3 : ℝ) * EulerProduct.mertensSecondSum 5 +
          (3 : ℝ) *
            ∑ p ∈ ((Nat.primesLE ⌊(5 : ℝ)⌋₊).filter
                (fun p : ℕ ↦ ¬ (p : ℤ) ∣ (2 : ℤ))).attach,
              (∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf ((2 : ℤ) : ZMod p.1)),
                ‖cyclotomicPeriod p.1 2
                  ((g p.1 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
                    (Finset.mem_filter.mp p.2).2 ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖) /
                (p.1 : ℝ) := by
  let g : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (2 : ℤ) → (ZMod p)ˣ :=
    fun p hp hpa ↦ Classical.choose (exists_primitiveRoot_pow_eq hp hpa)
  have hg : ∀ (p : ℕ) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ (2 : ℤ)),
      orderOf (g p hp hpa) = p - 1 ∧
        g p hp hpa ^ ((p - 1) / orderOf ((2 : ℤ) : ZMod p)) =
          (isUnit_intCast_of_not_dvd hp hpa).unit :=
    fun p hp hpa ↦ Classical.choose_spec (exists_primitiveRoot_pow_eq hp hpa)
  exact ⟨g, hg, theorem1_witness_two_five_three.1,
    theorem1_boundA_le_mertens 2 5 3 g (fun p hp hpa ↦ (hg p hp hpa).1)⟩

/-- Concrete counterexample to the integer equality $h_{k+1} - h_k = f_p$ stated in
`main.tex` (line 231): for $p = 5$, $a = 2$, and $k = 1$,
all standing and local hypotheses hold while $f_5 = \mathrm{ord}_5(2) = 4$, $h_1 = 4$, and
$h_2 = 3$, so $h_2 - h_1 = -1 \ne 4$ (whereas $h_2 - h_1 \equiv 4 \pmod 5$ holds). -/
theorem permMulOrder_step_counterexample_five_two :
    IsArtinBase 2 ∧ 1 < (2 : ℤ) ∧ Nat.Prime 5 ∧ ¬ (5 : ℤ) ∣ (2 : ℤ) ∧
      1 ∈ Finset.Icc 1 (5 - 2) ∧
      orderOf ((2 : ℤ) : ZMod 5) = 4 ∧
      permMulOrder 5 2 1 = 4 ∧
      permMulOrder 5 2 2 = 3 ∧
      (permMulOrder 5 2 2 : ℤ) - (permMulOrder 5 2 1 : ℤ) ≠
        (orderOf ((2 : ℤ) : ZMod 5) : ℤ) := by
  have hp5 : Nat.Prime 5 := by decide
  have hord : orderOf ((2 : ℤ) : ZMod 5) = 4 := by
    have h4 : ((2 : ℤ) : ZMod 5) ^ 4 = 1 := by decide
    refine orderOf_eq_of_pow_and_pow_div_prime h4 fun q hq hdvd ↦ ?_
    have hq2 := hq.two_le
    have hq_le : q ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases q <;> decide
  refine ⟨isArtinBase_two, by omega, hp5, by decide, by decide, hord, ?_, ?_, ?_⟩
  · simp only [permMulOrder_def, hord]; decide
  · simp only [permMulOrder_def, hord]; decide
  · simp only [permMulOrder_def, hord]; decide

/-- Concrete counterexample to the algebraic rewrite $\sqrt{1/f_p - 1/p}\sqrt{1 - f_p/p}$ in
`main.tex` (Equation (4), line 261): for $p = 5$, $a = 2$,
all standing and local hypotheses hold with $f_5 = 4$ and $e_5 = 1$, and the single period is
$\eta_{2,5} = -1$, so $\frac{1}{5} \sum_{i=1}^1 |\eta_{g^i,5}| = \frac{1}{5} > \frac{1}{10}
  = \sqrt{\frac{1}{4} - \frac{1}{5}} \sqrt{1 - \frac{4}{5}}$. -/
theorem inv_prime_mul_sum_norm_cyclotomicPeriod_counterexample_five_two :
    IsArtinBase 2 ∧ 1 < (2 : ℤ) ∧ Nat.Prime 5 ∧ ¬ (5 : ℤ) ∣ (2 : ℤ) ∧
      ∃ g : (ZMod 5)ˣ, orderOf g = 5 - 1 ∧
        Real.sqrt (1 / (orderOf ((2 : ℤ) : ZMod 5) : ℝ) - 1 / (5 : ℝ)) *
          Real.sqrt (1 - (orderOf ((2 : ℤ) : ZMod 5) : ℝ) / (5 : ℝ)) <
        (1 / (5 : ℝ)) *
          ∑ i ∈ Finset.Icc 1 ((5 - 1) / orderOf ((2 : ℤ) : ZMod 5)),
            ‖cyclotomicPeriod 5 2 ((g ^ i : (ZMod 5)ˣ) : ZMod 5).val‖ := by
  have hp5 : Nat.Prime 5 := by decide
  have hord : orderOf ((2 : ℤ) : ZMod 5) = 4 :=
    permMulOrder_step_counterexample_five_two.2.2.2.2.2.1
  let g : (ZMod 5)ˣ := Units.mkOfMulEqOne 2 3 (by decide)
  have hg : orderOf g = 5 - 1 := by
    have h4 : g ^ 4 = 1 := by decide
    refine orderOf_eq_of_pow_and_pow_div_prime h4 fun q hq hdvd ↦ ?_
    have hq2 := hq.two_le
    have hq_le : q ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases q <;> decide
  refine ⟨isArtinBase_two, by omega, hp5, by decide, g, hg, ?_⟩
  rw [hord]
  simp only [Nat.div_self (by norm_num : 0 < 4), Finset.Icc_self, Finset.sum_singleton]
  have hval : ((g ^ 1 : (ZMod 5)ˣ) : ZMod 5).val = 2 := by decide
  rw [hval, cyclotomicPeriod_eq_sum_pow_val (by norm_num : 5 ≠ 0) 2 2, hord]
  have hIcc4 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hgeom5 := (isPrimitiveRoot_zetaPrime (by norm_num : 5 ≠ 0)).geom_sum_eq_zero
    (by norm_num : 1 < 5)
  have hrange5 : Finset.range 5 = ({0, 1, 2, 3, 4} : Finset ℕ) := by decide
  rw [hrange5] at hgeom5
  simp only [hIcc4, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, zero_ne_one, OfNat.zero_ne_ofNat, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, pow_zero] at hgeom5 ⊢
  have hv1 : (((2 : ℕ) : ZMod 5) * ((2 : ℤ) : ZMod 5) ^ 1).val = 4 := by decide
  have hv2 : (((2 : ℕ) : ZMod 5) * ((2 : ℤ) : ZMod 5) ^ 2).val = 3 := by decide
  have hv3 : (((2 : ℕ) : ZMod 5) * ((2 : ℤ) : ZMod 5) ^ 3).val = 1 := by decide
  have hv4 : (((2 : ℕ) : ZMod 5) * ((2 : ℤ) : ZMod 5) ^ 4).val = 2 := by decide
  rw [hv1, hv2, hv3, hv4]
  have hper : zetaPrime 5 ^ 4 +
      (zetaPrime 5 ^ 3 + (zetaPrime 5 ^ 1 + zetaPrime 5 ^ 2)) = -1 := by
    linear_combination hgeom5
  rw [hper, norm_neg, norm_one, mul_one]
  have hrhs : Real.sqrt (1 / (4 : ℝ) - 1 / (5 : ℝ)) *
      Real.sqrt (1 - (4 : ℝ) / (5 : ℝ)) = 1 / 10 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have h100 : (1 / (4 : ℝ) - 1 / (5 : ℝ)) * (1 - (4 : ℝ) / (5 : ℝ)) =
        (1 / 10 : ℝ) ^ 2 := by norm_num
    rw [h100, Real.sqrt_sq (by norm_num)]
  push_cast
  rw [hrhs]
  norm_num

end Papers.arxiv_2105_14012
