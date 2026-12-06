module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Niu, Rong Ma, Haodong Wang, "On the
   difference between a D. H. Lehmer number and its inverse over short interval",
   arXiv:2104.00216, https://arxiv.org/abs/2104.00216. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00216.Defs

public import Papers.arxiv_2104_00216.PowerMomentFourier

import Papers.arxiv_2104_00216.TrigLemmas
import Papers.arxiv_2104_00216.KloostermanLemmas
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Asymptotic Formulas for Mixed and Alternating Short-Interval Inverse Power Moments

This module proves Lemmas 7 and 8 of Yana Niu, Rong Ma, and Haodong Wang (`arXiv:2104.00216v1`),
evaluating the mixed inverse power moment `inversePowerMoment x q r s` and bounding the alternating
mixed inverse power moment `altInversePowerMoment x q r s` via incomplete Kloosterman sums and
polynomial exponential sums.

## Main declarations

- `Papers.arxiv_2104_00216.abs_inversePowerMoment_sub_le`,
  `Papers.arxiv_2104_00216.exists_abs_inversePowerMoment_sub_le`: repaired Lemma 7 giving the
  explicit and `O_{r,s,ε}(q^{r+s+1/2+ε})` asymptotic formula with main term
  `x^{s+1} φ(q) q^{r+s} / ((r + 1)(s + 1))`.
- `Papers.arxiv_2104_00216.abs_altInversePowerMoment_le`,
  `Papers.arxiv_2104_00216.exists_abs_altInversePowerMoment_le`: Lemma 8 explicit and
  `O_{r,s,ε}(q^{r+s+1/2+ε})` upper bounds for odd `q ≥ 3`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.00216v1`):

- Section 2 Lemma 7 (lines 306–394): `abs_inversePowerMoment_sub_le`,
  `exists_abs_inversePowerMoment_sub_le`.
- Section 2 Lemma 8 (lines 396–430): `abs_altInversePowerMoment_le`,
  `exists_abs_altInversePowerMoment_le`.

## Formalization notes

In `main.tex` (`arXiv:2104.00216v1`, lines 306–313, proof lines 340–386), Lemma 7 writes
`x φ(q) q^{r+s} / ((r + 1)(s + 1))` as the main term because the boundary sum `m = q,
1 ≤ n ≤ q - 1` in line 341 was estimated using the unguarded Lemma 6 bound rather than
evaluated directly; that boundary sum contributes `(x^{s+1} - x) φ(q) q^{r+s} / ((r + 1)(s + 1))`,
yielding `x^{s+1}` in place of `x`. Moreover, Lemma 8 (line 396) omits the `Odd q` and
`0 ≤ x ≤ 1` hypotheses used in its proof (line 430), and both Lemmas 7 and 8 omit `+ ε` and
divisor factors from their `O(q^{r+s+1/2} ln^2 q)` remainders. Compiling counterexamples are
proved in `Papers/arxiv_2104_00216/Errata.lean`.
-/

public section

namespace Papers.arxiv_2104_00216

open Finset


private lemma norm_powerExpSum_neg_le_div_min {q m : ℕ} (hm1 : 1 ≤ m) (hmq : m < q) (r : ℕ) :
    ‖powerExpSum q (-(m : ℤ)) r‖ ≤
      (q : ℝ) ^ (r + 1) / (2 * ((min m (q - m) : ℕ) : ℝ)) := by
  have hq : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < q := by positivity
  have hmin_pos : 0 < min m (q - m) := lt_min hm1 (Nat.sub_pos_of_lt hmq)
  have hndvd : ¬ (q : ℤ) ∣ -(m : ℤ) := by
    rw [dvd_neg, Int.ofNat_dvd]
    exact Nat.not_dvd_of_pos_of_lt hm1 hmq
  have hsin_eq : |Real.sin (Real.pi * ((-(m : ℤ) : ℤ) : ℝ) / q)| =
      |Real.sin (Real.pi * (m : ℝ) / q)| := by
    push_cast
    rw [show Real.pi * -(m : ℝ) / q = -(Real.pi * (m : ℝ) / q) by ring,
      Real.sin_neg, abs_neg]
  have hsin_lo := two_mul_min_div_le_abs_sin hm1 hmq
  have hsin_pos := abs_sin_pos_of_mem_Ico hm1 hmq
  calc ‖powerExpSum q (-(m : ℤ)) r‖
      ≤ (q : ℝ) ^ r / |Real.sin (Real.pi * ((-(m : ℤ) : ℤ) : ℝ) / q)| :=
        norm_powerExpSum_le_of_not_dvd hq hndvd r
    _ = (q : ℝ) ^ r / |Real.sin (Real.pi * (m : ℝ) / q)| := by rw [hsin_eq]
    _ ≤ (q : ℝ) ^ r / (2 * ((min m (q - m) : ℕ) : ℝ) / q) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsin_lo
    _ = (q : ℝ) ^ (r + 1) / (2 * ((min m (q - m) : ℕ) : ℝ)) := by
        rw [pow_succ']
        field_simp [hq_pos.ne', (by positivity : (0 : ℝ) < 2 * ((min m (q - m) : ℕ) : ℝ)).ne']

private lemma norm_powerExpSum_neg_self_le {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    ‖powerExpSum q (-(q : ℤ)) r‖ ≤ 2 * (q : ℝ) ^ (r + 1) := by
  have hdvd : (q : ℤ) ∣ -(q : ℤ) := dvd_neg.mpr dvd_rfl
  have h1 := norm_powerExpSum_sub_div_le hq hdvd r
  have hsub : ‖powerExpSum q (-(q : ℤ)) r‖ - ‖(q : ℂ) ^ (r + 1) / ((r : ℂ) + 1)‖ ≤
      ‖powerExpSum q (-(q : ℤ)) r - (q : ℂ) ^ (r + 1) / ((r : ℂ) + 1)‖ :=
    norm_sub_norm_le _ _
  have hnorm_main : ‖(q : ℂ) ^ (r + 1) / ((r : ℂ) + 1)‖ ≤ (q : ℝ) ^ (r + 1) := by
    have hcast : (q : ℂ) ^ (r + 1) / ((r : ℂ) + 1) =
        (((q : ℝ) ^ (r + 1) / ((r : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hqr_le : (q : ℝ) ^ r ≤ (q : ℝ) ^ (r + 1) :=
    pow_le_pow_right₀ (by exact_mod_cast hq) (Nat.le_succ r)
  linarith

private lemma boundary_m_eq_q_eval {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) (r s : ℕ) :
    |((q : ℂ)⁻¹ ^ 2 * ∑ n ∈ Finset.Icc 1 q,
        incompleteKloostermanSum x q n q *
          powerExpSum q (-q) r * powerExpSum q (-n) s).re -
      x ^ (s + 1) * (q.totient : ℝ) * (q : ℝ) ^ (r + s) / (((r : ℝ) + 1) * ((s : ℝ) + 1))| ≤
      4 * (q.divisors.card : ℝ) * (q : ℝ) ^ (r + s) := by
  classical
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfl_le : ⌊x * q⌋₊ ≤ q := Nat.floor_le_of_le (by nlinarith)
  have hsum_n : ∑ n ∈ Finset.Icc 1 q,
        incompleteKloostermanSum x q n q * powerExpSum q (-n) s =
      (q : ℂ) * ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if b.Coprime q then (b : ℂ) ^ s else 0 := by
    have hS : ∀ n : ℤ, incompleteKloostermanSum x q n q =
        ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
          if b.Coprime q then CircleMethod.stdExp ((b : ℝ) * n / q) else 0 := by
      intro n
      rw [incompleteKloostermanSum_def, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hbc : b.Coprime q
      · rw [ite_eq_left hbc]
        have h1 : ∑ a ∈ Finset.Icc 1 q,
            (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then
              CircleMethod.stdExp (((a : ℝ) * (q : ℤ) + (b : ℝ) * n) / q) else 0) =
            ∑ a ∈ Finset.Icc 1 q,
              (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then (1 : ℂ) else 0) *
                CircleMethod.stdExp ((b : ℝ) * n / q) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs with hcond
          · have hexp : ((a : ℝ) * (q : ℤ) + (b : ℝ) * n) / q =
                (b : ℝ) * n / q + (a : ℤ) := by push_cast; field_simp [hqR]; ring
            rw [hexp, CircleMethod.stdExp_add_intCast, one_mul]
          · ring
        rw [h1, ← Finset.sum_mul]
        suffices ∑ a ∈ Finset.Icc 1 q,
            (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then (1 : ℂ) else 0) = 1 by
          rw [this, one_mul]
        rcases eq_or_lt_of_le hq with rfl | hq2
        · rw [Finset.Icc_self, Finset.sum_singleton,
            ite_eq_left ⟨Nat.coprime_one_right 1, hbc, Nat.modEq_one⟩]
        · have : NeZero q := ⟨by omega⟩
          have huniq : ∀ a ∈ Finset.Icc 1 q,
              (a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q]) ↔ a = Nat.modInvNat b q := by
            intro a ha
            have h0 : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
            have hmul : b * Nat.modInvNat b q ≡ 1 [MOD q] := Nat.mul_modInvNat_modEq_one hbc
            constructor
            · rintro ⟨_, _, hab⟩
              rw [Finset.mem_Icc] at ha
              have ha_lt : a < q := by
                rcases ha.2.lt_or_eq with h | rfl
                · exact h
                · rw [Nat.coprime_self] at *; omega
              have hza : (a : ZMod q) * (b : ZMod q) = 1 := by
                simpa using (ZMod.natCast_eq_natCast_iff (a * b) 1 q).mpr hab
              have hzinv : (a : ZMod q) = (b : ZMod q)⁻¹ := by
                calc (a : ZMod q) = (a : ZMod q) * ((b : ZMod q) * (b : ZMod q)⁻¹) := by
                      rw [ZMod.coe_mul_inv_eq_one b hbc, mul_one]
                  _ = ((a : ZMod q) * (b : ZMod q)) * (b : ZMod q)⁻¹ := by ring
                  _ = (b : ZMod q)⁻¹ := by rw [hza, one_mul]
              have hval := congrArg ZMod.val hzinv
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, ← Nat.modInvNat_def] at hval
              exact hval
            · rintro rfl
              have hcop_inv : (Nat.modInvNat b q).Coprime q := by
                rw [← ZMod.isUnit_iff_coprime, Nat.natCast_modInvNat]
                exact isUnit_iff_exists_inv.mpr
                  ⟨(b : ZMod q), by rw [mul_comm, ZMod.coe_mul_inv_eq_one b hbc]⟩
              exact ⟨hcop_inv, hbc, by simpa [mul_comm] using hmul⟩
          have hmem_inv : Nat.modInvNat b q ∈ Finset.Icc 1 q := by
            refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, (Nat.modInvNat_lt b).le⟩
            have hmul := Nat.mul_modInvNat_modEq_one hbc
            rw [h0, mul_zero] at hmul
            have := Nat.le_of_dvd one_pos (Nat.modEq_zero_iff_dvd.mp hmul.symm)
            omega
          have hcongr : ∑ a ∈ Finset.Icc 1 q,
              (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then (1 : ℂ) else 0) =
              ∑ a ∈ Finset.Icc 1 q, if a = Nat.modInvNat b q then (1 : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            simp only [huniq a ha]
          rw [hcongr, Finset.sum_ite_eq' (Finset.Icc 1 q) (Nat.modInvNat b q),
            ite_eq_left hmem_inv]
      · rw [ite_eq_right hbc]
        refine Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ hbc h.2.1
    simp_rw [hS, powerExpSum_def, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    have hinner : ∀ b ∈ Finset.Icc 1 ⌊x * q⌋₊, ∀ d ∈ Finset.Icc 1 q,
        ∑ n ∈ Finset.Icc 1 q,
          (if b.Coprime q then CircleMethod.stdExp ((b : ℝ) * (n : ℤ) / q) else 0) *
            ((d : ℂ) ^ s * CircleMethod.stdExp ((d : ℝ) * (-(n : ℤ) : ℤ) / q)) =
          if d = b then (q : ℂ) * (if b.Coprime q then (b : ℂ) ^ s else 0) else 0 := by
      intro b hb d hd
      have hb_q : b ∈ Finset.Icc 1 q := Finset.Icc_subset_Icc_right hfl_le hb
      have hterm : ∀ n ∈ Finset.Icc 1 q,
          (if b.Coprime q then CircleMethod.stdExp ((b : ℝ) * (n : ℤ) / q) else 0) *
            ((d : ℂ) ^ s * CircleMethod.stdExp ((d : ℝ) * (-(n : ℤ) : ℤ) / q)) =
          (if b.Coprime q then (d : ℂ) ^ s else 0) *
            CircleMethod.stdExp ((n : ℝ) * ((b : ℤ) - d) / q) := by
        intro n _
        by_cases hbc : b.Coprime q
        · rw [ite_eq_left hbc, ite_eq_left hbc]
          have hexp : CircleMethod.stdExp ((b : ℝ) * (n : ℤ) / q) *
              CircleMethod.stdExp ((d : ℝ) * (-(n : ℤ) : ℤ) / q) =
              CircleMethod.stdExp ((n : ℝ) * ((b : ℤ) - d) / q) := by
            rw [← CircleMethod.stdExp_add]
            congr 1
            push_cast
            ring
          calc CircleMethod.stdExp ((b : ℝ) * (n : ℤ) / q) *
                ((d : ℂ) ^ s * CircleMethod.stdExp ((d : ℝ) * (-(n : ℤ) : ℤ) / q))
              = (d : ℂ) ^ s * (CircleMethod.stdExp ((b : ℝ) * (n : ℤ) / q) *
                  CircleMethod.stdExp ((d : ℝ) * (-(n : ℤ) : ℤ) / q)) := by ring
            _ = (d : ℂ) ^ s * CircleMethod.stdExp ((n : ℝ) * ((b : ℤ) - d) / q) := by rw [hexp]
        · rw [ite_eq_right hbc, ite_eq_right hbc]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_stdExp_sub_div_eq hq hb_q hd]
      by_cases hbd : b = d
      · subst hbd
        rw [ite_eq_left rfl, ite_eq_left rfl]
        ring
      · rw [ite_eq_right hbd, ite_eq_right (Ne.symm hbd), mul_zero]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
      Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun d hd ↦ hinner b hb d hd]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb_q : b ∈ Finset.Icc 1 q := Finset.Icc_subset_Icc_right hfl_le hb
    rw [Finset.sum_ite_eq' (Finset.Icc 1 q) b, ite_eq_left hb_q]
  have hprod_eq : (q : ℂ)⁻¹ ^ 2 * ∑ n ∈ Finset.Icc 1 q,
        incompleteKloostermanSum x q n q *
          powerExpSum q (-q) r * powerExpSum q (-n) s =
      (powerExpSum q (-q) r / (q : ℂ)) *
        ((∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, if b.Coprime q then (b : ℝ) ^ s else 0 : ℝ) : ℂ) := by
    have hpull : ∑ n ∈ Finset.Icc 1 q,
          incompleteKloostermanSum x q n q *
            powerExpSum q (-q) r * powerExpSum q (-n) s =
        powerExpSum q (-q) r * ∑ n ∈ Finset.Icc 1 q,
          incompleteKloostermanSum x q n q * powerExpSum q (-n) s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hcastB : ((∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, if b.Coprime q then (b : ℝ) ^ s else 0 : ℝ) : ℂ) =
        ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, if b.Coprime q then (b : ℂ) ^ s else 0 := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> simp
    rw [hpull, hsum_n, hcastB]
    calc (q : ℂ)⁻¹ ^ 2 * (powerExpSum q (-q) r * ((q : ℂ) *
            ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, if b.Coprime q then (b : ℂ) ^ s else 0))
        = (powerExpSum q (-q) r * ((q : ℂ)⁻¹ ^ 2 * (q : ℂ))) *
            ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, if b.Coprime q then (b : ℂ) ^ s else 0 := by ring
      _ = (powerExpSum q (-q) r / (q : ℂ)) *
            ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, if b.Coprime q then (b : ℂ) ^ s else 0 := by
          congr 1
          rw [inv_pow, div_eq_mul_inv]
          field_simp [hqC]
  set A : ℝ := (powerExpSum q (-q) r / (q : ℂ)).re
  set B : ℝ := ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, if b.Coprime q then (b : ℝ) ^ s else 0
  set A₀ : ℝ := (q : ℝ) ^ r / ((r : ℝ) + 1)
  set B₀ : ℝ := x ^ (s + 1) * (q.totient : ℝ) * (q : ℝ) ^ s / ((s : ℝ) + 1)
  have hre : ((q : ℂ)⁻¹ ^ 2 * ∑ n ∈ Finset.Icc 1 q,
        incompleteKloostermanSum x q n q *
          powerExpSum q (-q) r * powerExpSum q (-n) s).re = A * B := by
    rw [hprod_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hA_err : |A - A₀| ≤ (q : ℝ) ^ r / (q : ℝ) := by
    have hdvd : (q : ℤ) ∣ -(q : ℤ) := dvd_neg.mpr dvd_rfl
    have hK := norm_powerExpSum_sub_div_le hq hdvd r
    have hrC : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : ((r : ℝ) + 1) ≠ 0)
    have hdiv : powerExpSum q (-q) r / (q : ℂ) - ((A₀ : ℝ) : ℂ) =
        (powerExpSum q (-q) r - (q : ℂ) ^ (r + 1) / ((r : ℂ) + 1)) / (q : ℂ) := by
      dsimp [A₀]
      push_cast
      rw [pow_succ']
      field_simp [hqC, hrC]
    have hre_sub : |A - A₀| ≤ ‖powerExpSum q (-q) r / (q : ℂ) - ((A₀ : ℝ) : ℂ)‖ := by
      have : A - A₀ = (powerExpSum q (-q) r / (q : ℂ) - ((A₀ : ℝ) : ℂ)).re := by
        simp [A]
      rw [this]
      exact Complex.abs_re_le_norm _
    rw [hdiv, norm_div, Complex.norm_natCast] at hre_sub
    exact hre_sub.trans (div_le_div_of_nonneg_right hK (by positivity))
  have hA₀_le : |A₀| ≤ (q : ℝ) ^ r := by
    dsimp [A₀]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hB_err : |B - B₀| ≤ 2 * (q.divisors.card : ℝ) * (q : ℝ) ^ s :=
    abs_sum_Icc_coprime_natCast_pow_sub_le hx0 hx1 hq s
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hB_le : B ≤ (q : ℝ) ^ (s + 1) := by
    calc B ≤ ∑ _b ∈ Finset.Icc 1 ⌊x * q⌋₊, (q : ℝ) ^ s := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          split_ifs
          · have hb_le : (b : ℝ) ≤ q := by
              exact_mod_cast (Finset.mem_Icc.mp hb).2.trans hfl_le
            exact pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le s
          · positivity
      _ = (⌊x * q⌋₊ : ℝ) * (q : ℝ) ^ s := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (q : ℝ) ^ s := by gcongr
      _ = (q : ℝ) ^ (s + 1) := by rw [pow_succ']
  have hmain_eq : B₀ * A₀ =
      x ^ (s + 1) * (q.totient : ℝ) * (q : ℝ) ^ (r + s) / (((r : ℝ) + 1) * ((s : ℝ) + 1)) := by
    dsimp [A₀, B₀]
    rw [pow_add (q : ℝ) r s]
    field_simp [(by positivity : ((s : ℝ) + 1) ≠ 0), (by positivity : ((r : ℝ) + 1) ≠ 0)]
  rw [hre, ← hmain_eq]
  have hdecomp : A * B - B₀ * A₀ = (A - A₀) * B + A₀ * (B - B₀) := by ring
  rw [hdecomp]
  have htau1 : (1 : ℝ) ≤ q.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hqr1 : ((q : ℝ) ^ r / (q : ℝ)) * (q : ℝ) ^ (s + 1) = (q : ℝ) ^ (r + s) := by
    rw [pow_succ', pow_add]
    field_simp [hqR]
  calc |(A - A₀) * B + A₀ * (B - B₀)|
      ≤ |(A - A₀) * B| + |A₀ * (B - B₀)| := abs_add_le _ _
    _ = |A - A₀| * B + |A₀| * |B - B₀| := by rw [abs_mul, abs_mul, abs_of_nonneg hB_nn]
    _ ≤ ((q : ℝ) ^ r / (q : ℝ)) * (q : ℝ) ^ (s + 1) +
          (q : ℝ) ^ r * (2 * (q.divisors.card : ℝ) * (q : ℝ) ^ s) := by gcongr
    _ = 1 * (q : ℝ) ^ (r + s) + 2 * (q.divisors.card : ℝ) * (q : ℝ) ^ (r + s) := by
        rw [hqr1, pow_add]
        ring
    _ ≤ 4 * (q.divisors.card : ℝ) * (q : ℝ) ^ (r + s) := by
        have hnn : (0 : ℝ) ≤ (q : ℝ) ^ (r + s) := by positivity
        nlinarith

/-- Repaired Lemma 7 (explicit bound): for `0 ≤ x ≤ 1`, `q ≥ 3`, and `r, s : ℕ`,
`|inversePowerMoment x q r s - x^{s+1} φ(q) q^{r+s} / ((r + 1)(s + 1))| ≤
8 τ(q)^2 q^{r + s + 1/2} (log q + 2)^3`. -/
theorem abs_inversePowerMoment_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {q : ℕ} (hq : 3 ≤ q) (r s : ℕ) :
    |inversePowerMoment x q r s -
      x ^ (s + 1) * (q.totient : ℝ) * (q : ℝ) ^ (r + s) / (((r : ℝ) + 1) * ((s : ℝ) + 1))| ≤
      8 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
        (Real.log q + 2) ^ 3 := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq_pos : (0 : ℝ) < q := by positivity
  have hsplit : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : q ∉ Finset.Icc 1 (q - 1) := by simp; omega
  have hfourier := inversePowerMoment_eq_sum_incompleteKloostermanSum hx1 hq1 r s
  have hfour_re : inversePowerMoment x q r s =
      ((q : ℂ)⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
        incompleteKloostermanSum x m n q *
          powerExpSum q (-m) r * powerExpSum q (-n) s).re := by
    rw [← hfourier, Complex.ofReal_re]
  rw [hfour_re, hsplit, Finset.sum_insert hnotmem, mul_add, Complex.add_re]
  set T_q := ((q : ℂ)⁻¹ ^ 2 * ∑ n ∈ insert q (Finset.Icc 1 (q - 1)),
    incompleteKloostermanSum x q n q * powerExpSum q (-q) r * powerExpSum q (-n) s).re
  set T_rest := ((q : ℂ)⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 (q - 1), ∑ n ∈ insert q (Finset.Icc 1 (q - 1)),
    incompleteKloostermanSum x m n q * powerExpSum q (-m) r * powerExpSum q (-n) s).re
  have hT_q : |T_q - x ^ (s + 1) * (q.totient : ℝ) * (q : ℝ) ^ (r + s) /
      (((r : ℝ) + 1) * ((s : ℝ) + 1))| ≤
      4 * (q.divisors.card : ℝ) * (q : ℝ) ^ (r + s) := by
    dsimp [T_q]
    rw [← hsplit]
    exact boundary_m_eq_q_eval hx0 hx1 hq1 r s
  have hT_rest_bound : |T_rest| ≤
      4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
        (Real.log q + 2) ^ 3 := by
    have hre_le : |T_rest| ≤ ‖(q : ℂ)⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 (q - 1),
        ∑ n ∈ insert q (Finset.Icc 1 (q - 1)),
          incompleteKloostermanSum x m n q * powerExpSum q (-m) r * powerExpSum q (-n) s‖ :=
      Complex.abs_re_le_norm _
    have hnorm_pref : ‖(q : ℂ)⁻¹ ^ 2‖ = (q : ℝ)⁻¹ ^ 2 := by
      rw [norm_pow, norm_inv, Complex.norm_natCast]
    have hsum_split : ∑ m ∈ Finset.Icc 1 (q - 1), ∑ n ∈ insert q (Finset.Icc 1 (q - 1)),
          incompleteKloostermanSum x m n q * powerExpSum q (-m) r * powerExpSum q (-n) s =
        (∑ m ∈ Finset.Icc 1 (q - 1),
          incompleteKloostermanSum x m q q * powerExpSum q (-m) r * powerExpSum q (-q) s) +
        (∑ m ∈ Finset.Icc 1 (q - 1), ∑ n ∈ Finset.Icc 1 (q - 1),
          incompleteKloostermanSum x m n q * powerExpSum q (-m) r * powerExpSum q (-n) s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_insert hnotmem]
    have hm_sum : ∑ m ∈ Finset.Icc 1 (q - 1),
          ‖incompleteKloostermanSum x m q q * powerExpSum q (-m) r * powerExpSum q (-q) s‖ ≤
        2 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
          (Real.log q + 2) ^ 2 := by
      calc ∑ m ∈ Finset.Icc 1 (q - 1),
            ‖incompleteKloostermanSum x m q q * powerExpSum q (-m) r * powerExpSum q (-q) s‖
          ≤ ∑ m ∈ Finset.Icc 1 (q - 1),
              ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd m q) * Real.sqrt q * (Real.log q + 2)) *
              ((q : ℝ) ^ (r + 1) / (2 * ((min m (q - m) : ℕ) : ℝ))) *
              (2 * (q : ℝ) ^ (s + 1)) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [Finset.mem_Icc] at hm
            rw [norm_mul, norm_mul]
            have hS := norm_incompleteKloostermanSum_le hx0 hx1 (m : ℤ) (q : ℤ) hq1
            rw [Int.gcd_natCast_natCast] at hS
            gcongr
            · exact norm_powerExpSum_neg_le_div_min hm.1 (by omega) r
            · exact norm_powerExpSum_neg_self_le hq1 s
        _ = 2 * (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
              Real.sqrt q * (Real.log q + 2) *
              ∑ m ∈ Finset.Icc 1 (q - 1),
                Real.sqrt (Nat.gcd m q) / (2 * ((min m (q - m) : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ ≤ 2 * (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
              Real.sqrt q * (Real.log q + 2) *
              ((q.divisors.card : ℝ) * (Real.log q + 1)) := by
            gcongr
            exact sum_Icc_sqrt_gcd_div_min_le hq1
        _ ≤ 2 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
              (Real.log q + 2) ^ 2 := by
            have hlog_le : Real.log q + 1 ≤ Real.log q + 2 := by linarith
            have hrpow : (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) * Real.sqrt q =
                (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
              congr 1
              push_cast
              ring
            calc 2 * (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
                  Real.sqrt q * (Real.log q + 2) * ((q.divisors.card : ℝ) * (Real.log q + 1))
                ≤ 2 * (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
                    Real.sqrt q * (Real.log q + 2) *
                    ((q.divisors.card : ℝ) * (Real.log q + 2)) := by
                  gcongr
              _ = 2 * (q.divisors.card : ℝ) ^ 2 *
                    ((q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) * Real.sqrt q) *
                    (Real.log q + 2) ^ 2 := by ring
              _ = 2 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
                    (Real.log q + 2) ^ 2 := by rw [hrpow]
    have hmn_sum : ∑ m ∈ Finset.Icc 1 (q - 1), ∑ n ∈ Finset.Icc 1 (q - 1),
          ‖incompleteKloostermanSum x m n q * powerExpSum q (-m) r * powerExpSum q (-n) s‖ ≤
        (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
          (Real.log q + 2) ^ 3 := by
      calc ∑ m ∈ Finset.Icc 1 (q - 1), ∑ n ∈ Finset.Icc 1 (q - 1),
            ‖incompleteKloostermanSum x m n q * powerExpSum q (-m) r * powerExpSum q (-n) s‖
          ≤ ∑ m ∈ Finset.Icc 1 (q - 1), ∑ n ∈ Finset.Icc 1 (q - 1),
              ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd m q) * Real.sqrt q * (Real.log q + 2)) *
              ((q : ℝ) ^ (r + 1) / (2 * ((min m (q - m) : ℕ) : ℝ))) *
              ((q : ℝ) ^ (s + 1) / (2 * ((min n (q - n) : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ ?_
            rw [Finset.mem_Icc] at hm hn
            rw [norm_mul, norm_mul]
            have hS := norm_incompleteKloostermanSum_le hx0 hx1 (m : ℤ) (n : ℤ) hq1
            rw [Int.gcd_natCast_natCast] at hS
            gcongr
            · exact norm_powerExpSum_neg_le_div_min hm.1 (by omega) r
            · exact norm_powerExpSum_neg_le_div_min hn.1 (by omega) s
        _ = (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
              Real.sqrt q * (Real.log q + 2) *
              (∑ m ∈ Finset.Icc 1 (q - 1),
                Real.sqrt (Nat.gcd m q) / (2 * ((min m (q - m) : ℕ) : ℝ))) *
              (∑ n ∈ Finset.Icc 1 (q - 1),
                (1 : ℝ) / (2 * ((min n (q - n) : ℕ) : ℝ))) := by
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ by ring
        _ ≤ (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
              Real.sqrt q * (Real.log q + 2) *
              ((q.divisors.card : ℝ) * (Real.log q + 1)) * (Real.log q + 1) := by
            gcongr
            · exact sum_Icc_sqrt_gcd_div_min_le hq1
            · exact sum_Icc_one_div_two_min_le hq1
        _ ≤ (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
              (Real.log q + 2) ^ 3 := by
            have hlog_le : Real.log q + 1 ≤ Real.log q + 2 := by linarith
            have hlog_nn : 0 ≤ Real.log q + 1 := by linarith [Real.log_nonneg hqR]
            have hrpow : (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) * Real.sqrt q =
                (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
              congr 1
              push_cast
              ring
            calc (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
                  Real.sqrt q * (Real.log q + 2) *
                  ((q.divisors.card : ℝ) * (Real.log q + 1)) * (Real.log q + 1)
                ≤ (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
                    Real.sqrt q * (Real.log q + 2) *
                    ((q.divisors.card : ℝ) * (Real.log q + 2)) * (Real.log q + 2) := by
                  gcongr
              _ = (q.divisors.card : ℝ) ^ 2 *
                    ((q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) * Real.sqrt q) *
                    (Real.log q + 2) ^ 3 := by ring
              _ = (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
                    (Real.log q + 2) ^ 3 := by rw [hrpow]
    have hlog2_ge : (1 : ℝ) ≤ Real.log q + 2 := by linarith [Real.log_nonneg hqR]
    have hsq_le_cube : (Real.log q + 2) ^ 2 ≤ (Real.log q + 2) ^ 3 := by
      nlinarith [sq_nonneg (Real.log q + 2)]
    have htot : ‖∑ m ∈ Finset.Icc 1 (q - 1), ∑ n ∈ insert q (Finset.Icc 1 (q - 1)),
          incompleteKloostermanSum x m n q * powerExpSum q (-m) r * powerExpSum q (-n) s‖ ≤
        4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
          (Real.log q + 2) ^ 3 := by
      rw [hsum_split]
      have h1 := (norm_sum_le _ _).trans hm_sum
      have h2 := ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun m _ ↦ norm_sum_le _ _)).trans hmn_sum
      have hnn : (0 : ℝ) ≤ (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) := by
        positivity
      exact (norm_add_le _ _).trans (by nlinarith)
    have hrpow_div : (q : ℝ)⁻¹ ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) =
        (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) := by
      rw [inv_pow, inv_mul_eq_div, ← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_sub hq_pos]
      congr 1
      push_cast
      ring
    calc |T_rest|
        ≤ (q : ℝ)⁻¹ ^ 2 *
            (4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
              (Real.log q + 2) ^ 3) := by
          rw [norm_mul, hnorm_pref] at hre_le
          exact hre_le.trans (mul_le_mul_of_nonneg_left htot (by positivity))
      _ = 4 * (q.divisors.card : ℝ) ^ 2 *
            ((q : ℝ)⁻¹ ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2)) *
            (Real.log q + 2) ^ 3 := by ring
      _ = 4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
            (Real.log q + 2) ^ 3 := by rw [hrpow_div]
  have htau1 : (1 : ℝ) ≤ q.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have htau_le : (q.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) ^ 2 := by nlinarith
  have hlog2_ge : (1 : ℝ) ≤ Real.log q + 2 := by linarith [Real.log_nonneg hqR]
  have hcube_ge : (1 : ℝ) ≤ (Real.log q + 2) ^ 3 := by
    nlinarith [sq_nonneg (Real.log q + 2)]
  have hqr_le : (q : ℝ) ^ (r + s) ≤ (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hqR ?_
    push_cast
    linarith
  have hT_q_up : 4 * (q.divisors.card : ℝ) * (q : ℝ) ^ (r + s) ≤
      4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
        (Real.log q + 2) ^ 3 := by
    calc 4 * (q.divisors.card : ℝ) * (q : ℝ) ^ (r + s)
        ≤ 4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) * 1 := by
          nlinarith [show (0 : ℝ) ≤ (q : ℝ) ^ (r + s) by positivity]
      _ ≤ 4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
            (Real.log q + 2) ^ 3 := by gcongr
  set M₀ := x ^ (s + 1) * (q.totient : ℝ) * (q : ℝ) ^ (r + s) / (((r : ℝ) + 1) * ((s : ℝ) + 1))
  calc |T_q + T_rest - M₀|
      = |(T_q - M₀) + T_rest| := by ring_nf
    _ ≤ |T_q - M₀| + |T_rest| := abs_add_le _ _
    _ ≤ 8 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
          (Real.log q + 2) ^ 3 := by linarith

/-- Repaired Lemma 7 (asymptotic `O_{r,s,ε}(q^{r+s+1/2+ε})` form): for every `ε > 0` and
`r, s : ℕ`, there exists `C > 0` such that for all `q ≥ 3` and `0 ≤ x ≤ 1`,
`|inversePowerMoment x q r s - x^{s+1} φ(q) q^{r+s} / ((r + 1)(s + 1))| ≤
C q^{r + s + 1/2 + ε}`. -/
theorem exists_abs_inversePowerMoment_sub_le {ε : ℝ} (hε : 0 < ε) (r s : ℕ) :
    ∃ C > 0, ∀ q : ℕ, 3 ≤ q → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |inversePowerMoment x q r s -
        x ^ (s + 1) * (q.totient : ℝ) * (q : ℝ) ^ (r + s) / (((r : ℝ) + 1) * ((s : ℝ) + 1))| ≤
        C * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2 + ε) := by
  let δ := ε / 5
  have hδ : 0 < δ := by positivity
  let C₁ := Nat.divisorRpowBoundConst δ
  have hC₁ : 0 < C₁ := Nat.divisorRpowBoundConst_pos hδ
  refine ⟨8 * C₁ ^ 2 * (δ⁻¹ + 2) ^ 3, by positivity, fun q hq x hx0 hx1 ↦ ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq_pos : (0 : ℝ) < q := by positivity
  have hbase := abs_inversePowerMoment_sub_le hx0 hx1 hq r s
  have htau : (q.divisors.card : ℝ) ≤ C₁ * (q : ℝ) ^ δ :=
    Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ q
  have hlog : Real.log q ≤ δ⁻¹ * (q : ℝ) ^ δ := log_le_inv_mul_rpow hqR hδ
  have hq_rpow_ge : (1 : ℝ) ≤ (q : ℝ) ^ δ := Real.one_le_rpow hqR hδ.le
  have hlog2 : Real.log q + 2 ≤ (δ⁻¹ + 2) * (q : ℝ) ^ δ := by
    have : 2 ≤ 2 * (q : ℝ) ^ δ := by linarith
    linarith
  have hmul : 8 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
        (Real.log q + 2) ^ 3 ≤
      8 * (C₁ * (q : ℝ) ^ δ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
        ((δ⁻¹ + 2) * (q : ℝ) ^ δ) ^ 3 := by gcongr
  have hrpow : ((q : ℝ) ^ δ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
        ((q : ℝ) ^ δ) ^ 3 = (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2 + ε) := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ δ) 2, ← Real.rpow_natCast ((q : ℝ) ^ δ) 3,
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
    push_cast
    rw [mul_comm ((q : ℝ) ^ (δ * 2)), mul_assoc,
      ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1
    dsimp [δ]
    ring
  refine hbase.trans (hmul.trans_eq ?_)
  calc 8 * (C₁ * (q : ℝ) ^ δ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
          ((δ⁻¹ + 2) * (q : ℝ) ^ δ) ^ 3
      = 8 * C₁ ^ 2 * (δ⁻¹ + 2) ^ 3 *
          (((q : ℝ) ^ δ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) * ((q : ℝ) ^ δ) ^ 3) := by
        ring
    _ = 8 * C₁ ^ 2 * (δ⁻¹ + 2) ^ 3 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2 + ε) := by
        rw [hrpow]

/-! ### Lemma 8: Upper bound for alternating mixed inverse power moments -/

private lemma norm_altPowerExpSum_neg_le_div_abs {q : ℕ} (hodd : Odd q) {m : ℕ}
    (hm1 : 1 ≤ m) (hmq : m ≤ q) (r : ℕ) :
    ‖altPowerExpSum q (-(m : ℤ)) r‖ ≤ (q : ℝ) ^ (r + 1) / |(q : ℝ) - 2 * m| := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hodd.pos
  have hcos_eq : |Real.cos (Real.pi * ((-(m : ℤ) : ℤ) : ℝ) / q)| =
      |Real.cos (Real.pi * (m : ℝ) / q)| := by
    push_cast
    rw [show Real.pi * -(m : ℝ) / q = -(Real.pi * (m : ℝ) / q) by ring,
      Real.cos_neg]
  have hcos_lo := abs_sub_two_mul_div_le_abs_cos hodd hm1 hmq
  have hcos_pos := abs_cos_pos_of_odd hodd hm1 hmq
  have habs_pos := abs_sub_two_mul_pos_of_odd hodd m
  calc ‖altPowerExpSum q (-(m : ℤ)) r‖
      ≤ (q : ℝ) ^ r / |Real.cos (Real.pi * ((-(m : ℤ) : ℤ) : ℝ) / q)| :=
        norm_altPowerExpSum_le hodd (-(m : ℤ)) r
    _ = (q : ℝ) ^ r / |Real.cos (Real.pi * (m : ℝ) / q)| := by rw [hcos_eq]
    _ ≤ (q : ℝ) ^ r / (|(q : ℝ) - 2 * m| / q) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcos_lo
    _ = (q : ℝ) ^ (r + 1) / |(q : ℝ) - 2 * m| := by
        rw [pow_succ']
        field_simp [hq_pos.ne', habs_pos.ne']

/-- Lemma 8 (explicit bound): for `Odd q`, `q ≥ 3`, `0 ≤ x ≤ 1`, and `r, s : ℕ`,
`|altInversePowerMoment x q r s| ≤ 4 τ(q)^2 q^{r + s + 1/2} (log q + 2)^3`. -/
theorem abs_altInversePowerMoment_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q) (r s : ℕ) :
    |altInversePowerMoment x q r s| ≤
      4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
        (Real.log q + 2) ^ 3 := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq_pos : (0 : ℝ) < q := by positivity
  have hfourier := altInversePowerMoment_eq_sum_incompleteKloostermanSum hx1 hq1 r s
  have hfour_re : altInversePowerMoment x q r s =
      ((q : ℂ)⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
        incompleteKloostermanSum x m n q *
          altPowerExpSum q (-m) r * altPowerExpSum q (-n) s).re := by
    rw [← hfourier, Complex.ofReal_re]
  rw [hfour_re]
  have hre_le : |((q : ℂ)⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
      incompleteKloostermanSum x m n q *
        altPowerExpSum q (-m) r * altPowerExpSum q (-n) s).re| ≤
      (q : ℝ)⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
        ‖incompleteKloostermanSum x m n q *
          altPowerExpSum q (-m) r * altPowerExpSum q (-n) s‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ norm_sum_le _ _)) (by positivity)
  have hsum_unweighted_tau1 : ∑ n ∈ Finset.Icc 1 q, (1 : ℝ) / |(q : ℝ) - 2 * n| ≤
      2 * (Real.log q + 1) := by
    have hsplit : Finset.Icc 1 q =
        Finset.Icc 1 (q / 2) ∪ Finset.Icc (q / 2 + 1) q := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (q / 2)) (Finset.Icc (q / 2 + 1) q) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2; simp only [Finset.mem_Icc] at hn1 hn2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hl : ∑ m ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / |(q : ℝ) - 2 * m| ≤
        ∑ k ∈ Finset.Icc 1 q, (k : ℝ)⁻¹ := by
      have heq : ∑ m ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / |(q : ℝ) - 2 * m| =
          ∑ m ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / ((q - 2 * m : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hnonneg : (0 : ℝ) ≤ (q : ℝ) - 2 * m := by
          have : 2 * m ≤ q := by omega
          exact sub_nonneg.mpr (by exact_mod_cast this)
        have habs : |(q : ℝ) - 2 * m| = ((q - 2 * m : ℕ) : ℝ) := by
          rw [abs_of_nonneg hnonneg, Nat.cast_sub (by omega)]
          push_cast; ring
        rw [habs]
      have hinj : Set.InjOn (fun m ↦ q - 2 * m) (↑(Finset.Icc 1 (q / 2)) : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
        dsimp only at h
        rcases hodd with ⟨k, rfl⟩
        omega
      have himg : ∑ x ∈ (Finset.Icc 1 (q / 2)).image (fun m ↦ q - 2 * m), (1 : ℝ) / (x : ℝ) =
          ∑ m ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / ((q - 2 * m : ℕ) : ℝ) := Finset.sum_image hinj
      calc ∑ m ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / |(q : ℝ) - 2 * m|
          = ∑ m ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / ((q - 2 * m : ℕ) : ℝ) := heq
        _ = ∑ x ∈ (Finset.Icc 1 (q / 2)).image (fun m ↦ q - 2 * m), (1 : ℝ) / (x : ℝ) :=
            himg.symm
        _ ≤ ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) ?_ (fun _ _ _ ↦ by positivity)
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
            rw [Finset.mem_Icc] at hm ⊢
            rcases hodd with ⟨k, rfl⟩
            omega
        _ = ∑ k ∈ Finset.Icc 1 q, (k : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun k _ ↦ one_div (k : ℝ)
    have hr : ∑ m ∈ Finset.Icc (q / 2 + 1) q, (1 : ℝ) / |(q : ℝ) - 2 * m| ≤
        ∑ k ∈ Finset.Icc 1 q, (k : ℝ)⁻¹ := by
      have heq : ∑ m ∈ Finset.Icc (q / 2 + 1) q, (1 : ℝ) / |(q : ℝ) - 2 * m| =
          ∑ m ∈ Finset.Icc (q / 2 + 1) q, (1 : ℝ) / ((2 * m - q : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hnonneg : (0 : ℝ) ≤ 2 * (m : ℝ) - (q : ℝ) := by
          have : q ≤ 2 * m := by omega
          exact sub_nonneg.mpr (by exact_mod_cast this)
        have habs : |(q : ℝ) - 2 * m| = ((2 * m - q : ℕ) : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg hnonneg, Nat.cast_sub (by omega)]
          push_cast; ring
        rw [habs]
      have hinj : Set.InjOn (fun m ↦ 2 * m - q) (↑(Finset.Icc (q / 2 + 1) q) : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
        dsimp only at h
        rcases hodd with ⟨k, rfl⟩
        omega
      have himg : ∑ x ∈ (Finset.Icc (q / 2 + 1) q).image (fun m ↦ 2 * m - q), (1 : ℝ) / (x : ℝ) =
          ∑ m ∈ Finset.Icc (q / 2 + 1) q, (1 : ℝ) / ((2 * m - q : ℕ) : ℝ) := Finset.sum_image hinj
      calc ∑ m ∈ Finset.Icc (q / 2 + 1) q, (1 : ℝ) / |(q : ℝ) - 2 * m|
          = ∑ m ∈ Finset.Icc (q / 2 + 1) q, (1 : ℝ) / ((2 * m - q : ℕ) : ℝ) := heq
        _ = ∑ x ∈ (Finset.Icc (q / 2 + 1) q).image (fun m ↦ 2 * m - q), (1 : ℝ) / (x : ℝ) :=
            himg.symm
        _ ≤ ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) ?_ (fun _ _ _ ↦ by positivity)
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
            rw [Finset.mem_Icc] at hm ⊢
            rcases hodd with ⟨k, rfl⟩
            omega
        _ = ∑ k ∈ Finset.Icc 1 q, (k : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun k _ ↦ one_div (k : ℝ)
    linarith [Nat.sum_Icc_inv_le_log_add_one hq1]
  have hdbl' : ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
        ‖incompleteKloostermanSum x m n q *
          altPowerExpSum q (-m) r * altPowerExpSum q (-n) s‖ ≤
      4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
        (Real.log q + 2) ^ 3 := by
    calc ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
          ‖incompleteKloostermanSum x m n q *
            altPowerExpSum q (-m) r * altPowerExpSum q (-n) s‖
        ≤ (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
            Real.sqrt q * (Real.log q + 2) *
            (∑ m ∈ Finset.Icc 1 q, Real.sqrt (Nat.gcd m q) / |(q : ℝ) - 2 * m|) *
            (∑ n ∈ Finset.Icc 1 q, (1 : ℝ) / |(q : ℝ) - 2 * n|) := by
          calc ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
                ‖incompleteKloostermanSum x m n q *
                  altPowerExpSum q (-m) r * altPowerExpSum q (-n) s‖
              ≤ ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
                  ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd m q) * Real.sqrt q *
                    (Real.log q + 2)) *
                  ((q : ℝ) ^ (r + 1) / |(q : ℝ) - 2 * m|) *
                  ((q : ℝ) ^ (s + 1) / |(q : ℝ) - 2 * n|) := by
                refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ ?_
                rw [Finset.mem_Icc] at hm hn
                rw [norm_mul, norm_mul]
                have hS := norm_incompleteKloostermanSum_le hx0 hx1 (m : ℤ) (n : ℤ) hq1
                rw [Int.gcd_natCast_natCast] at hS
                gcongr
                · exact norm_altPowerExpSum_neg_le_div_abs hodd hm.1 hm.2 r
                · exact norm_altPowerExpSum_neg_le_div_abs hodd hn.1 hn.2 s
            _ = _ := by
                rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
            Real.sqrt q * (Real.log q + 2) *
            (2 * (q.divisors.card : ℝ) * (Real.log q + 1)) *
            (2 * (Real.log q + 1)) := by
          gcongr
          exact sum_Icc_sqrt_gcd_div_abs_sub_le hodd
      _ ≤ 4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
            (Real.log q + 2) ^ 3 := by
          have hlog_le : Real.log q + 1 ≤ Real.log q + 2 := by linarith
          have hlog_nn : 0 ≤ Real.log q + 1 := by linarith [Real.log_nonneg hqR]
          have hrpow : (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) * Real.sqrt q =
              (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
            congr 1
            push_cast
            ring
          calc (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
                Real.sqrt q * (Real.log q + 2) *
                (2 * (q.divisors.card : ℝ) * (Real.log q + 1)) *
                (2 * (Real.log q + 1))
              ≤ (q.divisors.card : ℝ) * (q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) *
                  Real.sqrt q * (Real.log q + 2) *
                  (2 * (q.divisors.card : ℝ) * (Real.log q + 2)) *
                  (2 * (Real.log q + 2)) := by gcongr
            _ = 4 * (q.divisors.card : ℝ) ^ 2 *
                  ((q : ℝ) ^ (r + 1) * (q : ℝ) ^ (s + 1) * Real.sqrt q) *
                  (Real.log q + 2) ^ 3 := by ring
            _ = 4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
                  (Real.log q + 2) ^ 3 := by rw [hrpow]
  have hrpow_div : (q : ℝ)⁻¹ ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) =
      (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) := by
    rw [inv_pow, inv_mul_eq_div, ← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_sub hq_pos]
    congr 1
    push_cast
    ring
  calc |((q : ℂ)⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
          incompleteKloostermanSum x m n q *
            altPowerExpSum q (-m) r * altPowerExpSum q (-n) s).re|
      ≤ (q : ℝ)⁻¹ ^ 2 *
          (4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2) *
            (Real.log q + 2) ^ 3) :=
        hre_le.trans (mul_le_mul_of_nonneg_left hdbl' (by positivity))
    _ = 4 * (q.divisors.card : ℝ) ^ 2 *
          ((q : ℝ)⁻¹ ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 5 / 2)) *
          (Real.log q + 2) ^ 3 := by ring
    _ = 4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
          (Real.log q + 2) ^ 3 := by rw [hrpow_div]

/-- Lemma 8 (asymptotic `O_{r,s,ε}(q^{r+s+1/2+ε})` form): for every `ε > 0` and `r, s : ℕ`,
there exists `C > 0` such that for all `Odd q` with `q ≥ 3` and `0 ≤ x ≤ 1`,
`|altInversePowerMoment x q r s| ≤ C q^{r + s + 1/2 + ε}`. -/
theorem exists_abs_altInversePowerMoment_le {ε : ℝ} (hε : 0 < ε) (r s : ℕ) :
    ∃ C > 0, ∀ q : ℕ, Odd q → 3 ≤ q → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |altInversePowerMoment x q r s| ≤ C * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2 + ε) := by
  let δ := ε / 5
  have hδ : 0 < δ := by positivity
  let C₁ := Nat.divisorRpowBoundConst δ
  have hC₁ : 0 < C₁ := Nat.divisorRpowBoundConst_pos hδ
  refine ⟨4 * C₁ ^ 2 * (δ⁻¹ + 2) ^ 3, by positivity, fun q hodd hq x hx0 hx1 ↦ ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq_pos : (0 : ℝ) < q := by positivity
  have hbase := abs_altInversePowerMoment_le hx0 hx1 hodd hq r s
  have htau : (q.divisors.card : ℝ) ≤ C₁ * (q : ℝ) ^ δ :=
    Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ q
  have hlog : Real.log q ≤ δ⁻¹ * (q : ℝ) ^ δ := log_le_inv_mul_rpow hqR hδ
  have hq_rpow_ge : (1 : ℝ) ≤ (q : ℝ) ^ δ := Real.one_le_rpow hqR hδ.le
  have hlog2 : Real.log q + 2 ≤ (δ⁻¹ + 2) * (q : ℝ) ^ δ := by
    have : 2 ≤ 2 * (q : ℝ) ^ δ := by linarith
    linarith
  have hmul : 4 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
        (Real.log q + 2) ^ 3 ≤
      4 * (C₁ * (q : ℝ) ^ δ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
        ((δ⁻¹ + 2) * (q : ℝ) ^ δ) ^ 3 := by gcongr
  have hrpow : ((q : ℝ) ^ δ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
        ((q : ℝ) ^ δ) ^ 3 = (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2 + ε) := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ δ) 2, ← Real.rpow_natCast ((q : ℝ) ^ δ) 3,
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
    push_cast
    rw [mul_comm ((q : ℝ) ^ (δ * 2)), mul_assoc,
      ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1
    dsimp [δ]
    ring
  refine hbase.trans (hmul.trans_eq ?_)
  calc 4 * (C₁ * (q : ℝ) ^ δ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) *
          ((δ⁻¹ + 2) * (q : ℝ) ^ δ) ^ 3
      = 4 * C₁ ^ 2 * (δ⁻¹ + 2) ^ 3 *
          (((q : ℝ) ^ δ) ^ 2 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2) * ((q : ℝ) ^ δ) ^ 3) := by
        ring
    _ = 4 * C₁ ^ 2 * (δ⁻¹ + 2) ^ 3 * (q : ℝ) ^ ((r : ℝ) + (s : ℝ) + 1 / 2 + ε) := by
        rw [hrpow]

end Papers.arxiv_2104_00216
