module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SelbergSieve
import TauCeti.NumberTheory.SelbergSieve

/-!
# Elementary Two-Dimensional Selberg Upper-Bound Sieve

This module develops elementary harmonic and reciprocal-square estimates together with a
two-dimensional Selberg upper-bound sieve (via `TauCeti.NumberTheory.SelbergSieve`) bounding
the number of primes $r \le X$ for which $m r + 1$ is also prime (for even $m \ge 2$), under
standard Lean axioms.

## Main results

* `log_two_gt_two_thirds`, `log_le_rpow_div'`, `sum_inv_Icc_le_log_add_one`,
  `sum_inv_sq_Icc_two_le_one`: elementary harmonic, reciprocal-square, and logarithm bounds.
* `card_bad_primes_for_m_le`: two-dimensional Selberg upper-bound sieve estimate on
  $\#\{r \in [1, X] : r 	ext{ prime} \land (m r + 1) 	ext{ prime}\}$ for even $m \ge 2$.
-/

public section

namespace Papers.arxiv_2103_05631

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators

section ElementaryBounds

theorem log_two_gt_two_thirds : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
    have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 < 8 := by
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos 1]
    have h3 : (Real.exp (2 / 3 : ℝ)) ^ 3 < 2 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num; exact h2
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  rw [← Real.log_exp (2 / 3 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) hexp

theorem log_le_rpow_div' {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    Real.log u ≤ u ^ α / α := by
  rw [le_div_iff₀ hα, mul_comm, ← Real.log_rpow hu]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu α)]

theorem sum_inv_Icc_le_log_add_one (n : ℕ) :
    ∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ Real.log (max n 1 : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hm1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      rw [show Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) by
        ext x; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp)]
      have hmax1 : (max ((k + 1 : ℕ) : ℝ) 1) = ((k + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast hm1)
      have hmax2 : (max ((k + 2 : ℕ) : ℝ) 1) = ((k + 2 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ k + 2))
      rw [hmax1] at ih
      rw [hmax2]
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk2.ne' hk1.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
        have hneg : Real.log (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) =
            -Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        have hsub : 1 - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) =
            (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          field_simp [hk2.ne']
          push_cast
          ring
        linarith
      linarith

private lemma log_succ_le_sum_inv_Icc (n : ℕ) :
    Real.log ((n + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hm2.ne' hm1.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
      have hsub : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 =
          (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        field_simp [hm1.ne']
        push_cast
        ring
      linarith
    linarith

theorem sum_inv_sq_Icc_two_le_one (n : ℕ) :
    ∑ k ∈ Icc 2 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 := by
  have hle : ∑ k ∈ Icc 2 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤
      ∑ k ∈ Icc 2 n, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
    refine sum_le_sum fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsub : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) =
        1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
      field_simp [hkm1_pos.ne', hk_pos.ne']
      rw [hcast]; ring
    rw [hsub, sq]
    exact one_div_le_one_div_of_le (mul_pos hkm1_pos hk_pos)
      (mul_le_mul_of_nonneg_right (by linarith) hk_pos.le)
  refine hle.trans ?_
  clear hle
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < 1
    · have : m = 0 := by omega
      subst this; simp
    · by_cases hm1 : m = 1
      · subst hm1
        have hIcc : Icc 2 2 = {2} := by decide
        rw [hIcc, sum_singleton]
        norm_num
      · have hm2 : 2 ≤ m := by omega
        have htele : ∀ k : ℕ, 2 ≤ k →
            ∑ j ∈ Icc 2 k, ((1 : ℝ) / ((j - 1 : ℕ) : ℝ) - (1 : ℝ) / (j : ℝ)) =
              1 - (1 : ℝ) / (k : ℝ) := by
          intro k hk
          induction k with
          | zero => omega
          | succ r ihr =>
            by_cases hr : r = 1
            · subst hr
              have hIcc : Icc 2 2 = {2} := by decide
              rw [hIcc, sum_singleton]; norm_num
            · have hr2 : 2 ≤ r := by omega
              rw [show Icc 2 (r + 1) = insert (r + 1) (Icc 2 r) by
                ext x; simp only [mem_Icc, mem_insert]; omega]
              rw [sum_insert (by simp), ihr hr2]
              simp only [Nat.add_sub_cancel]
              ring
        rw [htele (m + 1) (by omega)]
        have : (0 : ℝ) ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith

private lemma sum_inv_sq_Icc_one_le_two (n : ℕ) :
    ∑ k ∈ Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [show Icc 1 n = insert 1 (Icc 2 n) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    have h2 := sum_inv_sq_Icc_two_le_one n
    norm_num at h2 ⊢
    linarith

private lemma exists_sq_mul_squarefree_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ a s : ℕ, n = a * s ^ 2 ∧ Squarefree a ∧ 0 < a ∧ 0 < s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hsq : Squarefree n
    · exact ⟨n, 1, by ring, hsq, hn, Nat.one_pos⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp, hp2⟩ := hsq
      obtain ⟨m, rfl⟩ := hp2
      have hm_pos : 0 < m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this; simp at hn
      have hm_lt : m < p * p * m := by
        have hp2_gt : 1 < p * p := by nlinarith [hp.two_le]
        nlinarith
      obtain ⟨a, s, hm_eq, ha_sq, ha_pos, hs_pos⟩ := ih m hm_lt hm_pos
      refine ⟨a, p * s, ?_, ha_sq, ha_pos, Nat.mul_pos hp.pos hs_pos⟩
      rw [hm_eq]; ring

end ElementaryBounds

/-! ### 2. Chebyshev lower bound for primes in `(d / 4, d]` -/


section Selberg2D

/-- Number of residue solutions `r ∈ ZMod e` to `e ∣ r * (m * r + 1)` for squarefree `e`:
`2 ^ #{p ∈ e.primeFactors | ¬ p ∣ m}`. -/
private def badRho (m e : ℕ) : ℕ :=
  2 ^ (e.primeFactors.filter fun p ↦ ¬ p ∣ m).card

private lemma badRho_one (m : ℕ) : badRho m 1 = 1 := by
  simp [badRho]

private lemma badRho_prime (m p : ℕ) (hp : p.Prime) :
    badRho m p = if p ∣ m then 1 else 2 := by
  unfold badRho
  rw [hp.primeFactors, Finset.filter_singleton]
  by_cases hpm : p ∣ m <;> simp [hpm]

private lemma badRho_mul_of_coprime (m : ℕ) {a b : ℕ} (hab : Nat.Coprime a b) :
    badRho m (a * b) = badRho m a * badRho m b := by
  unfold badRho
  rw [hab.primeFactors_mul, Finset.filter_union, Finset.card_union_of_disjoint, pow_add]
  refine Finset.disjoint_filter_filter ?_
  exact hab.disjoint_primeFactors

private lemma badRho_lcm_le_mul (m : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    badRho m (Nat.lcm a b) ≤ badRho m a * badRho m b := by
  unfold badRho
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hsub : ((Nat.lcm a b).primeFactors.filter fun p ↦ ¬ p ∣ m) ⊆
      (a.primeFactors.filter fun p ↦ ¬ p ∣ m) ∪ (b.primeFactors.filter fun p ↦ ¬ p ∣ m) := by
    intro p hp
    simp only [mem_filter, Nat.mem_primeFactors, mem_union] at hp ⊢
    obtain ⟨⟨hpr, hpdvd, _⟩, hnm⟩ := hp
    have hlcm_dvd : Nat.lcm a b ∣ a * b := Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)
    rcases hpr.dvd_mul.mp (hpdvd.trans hlcm_dvd) with hpa | hpb
    · exact Or.inl ⟨⟨hpr, hpa, ha⟩, hnm⟩
    · exact Or.inr ⟨⟨hpr, hpb, hb⟩, hnm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma badRho_le_card_divisors (m : ℕ) {d : ℕ} (hd : Squarefree d) :
    badRho m d ≤ d.divisors.card := by
  unfold badRho
  have hle : (d.primeFactors.filter fun p ↦ ¬ p ∣ m).card ≤ d.primeFactors.card :=
    Finset.card_filter_le _ _
  have hpow : 2 ^ d.primeFactors.card ≤ d.divisors.card := by
    have hmap : ∀ S ∈ d.primeFactors.powerset, (∏ p ∈ S, p) ∈ d.divisors := by
      intro S hS
      rw [Nat.mem_divisors]
      refine ⟨?_, hd.ne_zero⟩
      calc ∏ p ∈ S, p ∣ ∏ p ∈ d.primeFactors, p :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hS)
        _ = d := Nat.prod_primeFactors_of_squarefree hd
    have hinj : Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) (d.primeFactors.powerset : Set _) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have hp1 : ∀ p ∈ S₁, p.Prime := fun p hp ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hp)
      have hp2 : ∀ p ∈ S₂, p.Prime := fun p hp ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hp)
      have hpf1 : (∏ p ∈ S₁, p).primeFactors = S₁ := Nat.primeFactors_prod hp1
      have hpf2 : (∏ p ∈ S₂, p).primeFactors = S₂ := Nat.primeFactors_prod hp2
      dsimp only at heq
      rw [← hpf1, heq, hpf2]
    calc 2 ^ d.primeFactors.card = d.primeFactors.powerset.card := (Finset.card_powerset _).symm
      _ = (d.primeFactors.powerset.image fun S ↦ ∏ p ∈ S, p).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ d.divisors.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
  exact (Nat.pow_le_pow_right (by norm_num) hle).trans hpow

private noncomputable def badNu (m : ℕ) : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else (badRho m d : ℝ) / (d : ℝ)
  map_zero' := by simp

private lemma badNu_apply_of_ne_zero (m : ℕ) {d : ℕ} (hd : d ≠ 0) :
    badNu m d = (badRho m d : ℝ) / (d : ℝ) := by
  simp [badNu, hd]

private lemma badNu_isMultiplicative (m : ℕ) : (badNu m).IsMultiplicative := by
  refine ⟨by simp [badNu, badRho_one], fun {a b} hab ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [badNu]
  by_cases hb : b = 0
  · subst hb; simp [badNu]
  have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  rw [badNu_apply_of_ne_zero m hab0, badNu_apply_of_ne_zero m ha, badNu_apply_of_ne_zero m hb,
    badRho_mul_of_coprime m hab]
  push_cast
  ring

/-- The number of residue classes `r ∈ {0, ..., e - 1}` solving `e ∣ r * (m * r + 1)` equals
`badRho m e` for every squarefree `e`. -/
private lemma card_roots_badPoly_eq_badRho (m : ℕ) {e : ℕ} (he : Squarefree e) :
    ((Finset.range e).filter fun r ↦ e ∣ r * (m * r + 1)).card = badRho m e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have he_pos : 0 < e := Nat.pos_of_ne_zero he.ne_zero
    by_cases he1 : e = 1
    · subst he1
      simp [badRho_one]
    · have hp_prime : e.minFac.Prime := Nat.minFac_prime he1
      set p := e.minFac
      have hp_dvd : p ∣ e := Nat.minFac_dvd e
      obtain ⟨b, hb_eq⟩ := hp_dvd
      have hb_pos : 0 < b := by
        by_contra hb0
        have : b = 0 := by omega
        subst this; simp only [mul_zero] at hb_eq; exact he.ne_zero hb_eq
      have hb_sq : Squarefree b := he.squarefree_of_dvd ⟨p, by rw [hb_eq, mul_comm]⟩
      have hcop : Nat.Coprime p b := by
        rw [hp_prime.coprime_iff_not_dvd]
        intro hpb
        have hp2 : p * p ∣ e := by
          obtain ⟨c, rfl⟩ := hpb
          exact ⟨c, by rw [hb_eq]; ring⟩
        exact hp_prime.ne_one (Nat.isUnit_iff.mp (he p hp2))
      have hb_lt : b < e := by
        rw [hb_eq]
        exact lt_mul_of_one_lt_left hb_pos hp_prime.one_lt
      have hcard_p : ((Finset.range p).filter fun r ↦ p ∣ r * (m * r + 1)).card = badRho m p := by
        rw [badRho_prime m p hp_prime]
        have : Fact p.Prime := ⟨hp_prime⟩
        have hbij : ((Finset.range p).filter fun r ↦ p ∣ r * (m * r + 1)).card =
            (Finset.univ.filter fun x : ZMod p ↦ x * ((m : ZMod p) * x + 1) = 0).card := by
          refine Finset.card_bij (fun r _ ↦ (r : ZMod p)) ?_ ?_ ?_
          · intro r hr
            simp only [mem_filter, mem_range, mem_univ, true_and] at hr ⊢
            have h0 : ((r * (m * r + 1) : ℕ) : ZMod p) = 0 :=
              (ZMod.natCast_eq_zero_iff _ _).mpr hr.2
            simpa using h0
          · intro r₁ hr₁ r₂ hr₂ h
            have h1 := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast,
              Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr₁).1),
              Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr₂).1)] at h1
            exact h1
          · intro x hx
            refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr x.val_lt, ?_⟩, ZMod.natCast_zmod_val x⟩
            rw [← ZMod.natCast_eq_zero_iff]
            simpa [ZMod.natCast_zmod_val] using (mem_filter.mp hx).2
        rw [hbij]
        by_cases hpm : p ∣ m
        · have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hpm
          rw [ite_eq_left hpm]
          have hset : (Finset.univ.filter fun x : ZMod p ↦ x * ((m : ZMod p) * x + 1) = 0) =
            {0} := by
            ext x; simp [hm0]
          rw [hset, card_singleton]
        · have hm0 : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m p).mp hpm
          rw [ite_eq_right hpm]
          set x₁ : ZMod p := -(m : ZMod p)⁻¹
          have hx₁_ne : x₁ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hm0)
          have hset : (Finset.univ.filter fun x : ZMod p ↦ x * ((m : ZMod p) * x + 1) = 0) =
              {0, x₁} := by
            ext x
            simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
              _root_.mul_eq_zero]
            constructor
            · rintro (rfl | h)
              · exact Or.inl rfl
              · right
                have hmx : (m : ZMod p) * x = -1 := eq_neg_of_add_eq_zero_left h
                calc x = (m : ZMod p)⁻¹ * ((m : ZMod p) * x) := by
                      rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
                  _ = x₁ := by rw [hmx]; simp [x₁]
            · rintro (rfl | rfl)
              · exact Or.inl rfl
              · right; simp [x₁, mul_inv_cancel₀ hm0]
          rw [hset, card_pair hx₁_ne.symm]
      have hcrt : ((Finset.range (p * b)).filter fun r ↦ p * b ∣ r * (m * r + 1)).card =
          ((Finset.range p).filter fun r ↦ p ∣ r * (m * r + 1)).card *
            ((Finset.range b).filter fun r ↦ b ∣ r * (m * r + 1)).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun r _ ↦ (r % p, r % b)) ?_ ?_ ?_
        · intro r hr
          simp only [mem_filter, mem_range, mem_product] at hr ⊢
          refine ⟨⟨Nat.mod_lt r hp_prime.pos, ?_⟩, ⟨Nat.mod_lt r hb_pos, ?_⟩⟩
          · have h1 : p ∣ r * (m * r + 1) := (dvd_mul_right p b).trans hr.2
            have hmod : r * (m * r + 1) ≡ (r % p) * (m * (r % p) + 1) [MOD p] := by
              have hrm : r ≡ r % p [MOD p] := (Nat.mod_modEq r p).symm
              exact hrm.mul ((Nat.ModEq.refl m |>.mul hrm).add_right 1)
            exact (Nat.ModEq.dvd_iff hmod dvd_rfl).mp h1
          · have h1 : b ∣ r * (m * r + 1) := (dvd_mul_left b p).trans hr.2
            have hmod : r * (m * r + 1) ≡ (r % b) * (m * (r % b) + 1) [MOD b] := by
              have hrm : r ≡ r % b [MOD b] := (Nat.mod_modEq r b).symm
              exact hrm.mul ((Nat.ModEq.refl m |>.mul hrm).add_right 1)
            exact (Nat.ModEq.dvd_iff hmod dvd_rfl).mp h1
        · intro r₁ hr₁ r₂ hr₂ h
          have hp_eq : r₁ % p = r₂ % p := (Prod.mk.inj h).1
          have hb_eq' : r₁ % b = r₂ % b := (Prod.mk.inj h).2
          have hmeq : r₁ ≡ r₂ [MOD p * b] :=
            (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_eq, hb_eq'⟩
          have hr₁_lt : r₁ < p * b := mem_range.mp (mem_filter.mp hr₁).1
          have hr₂_lt : r₂ < p * b := mem_range.mp (mem_filter.mp hr₂).1
          rw [Nat.ModEq, Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hmeq
          exact hmeq
        · rintro ⟨rp, rb⟩ hpr
          simp only [mem_product, mem_filter, mem_range] at hpr
          obtain ⟨⟨hrp_lt, hrp_dvd⟩, ⟨hrb_lt, hrb_dvd⟩⟩ := hpr
          let c := Nat.chineseRemainder hcop rp rb
          refine ⟨c.val % (p * b),
            mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp_prime.pos hb_pos)), ?_⟩, ?_⟩
          · have hcp : c.val % (p * b) ≡ rp [MOD p] :=
              (Nat.ModEq.of_mul_right b (Nat.mod_modEq c.val (p * b))).trans c.property.1
            have hcb : c.val % (p * b) ≡ rb [MOD b] :=
              (Nat.ModEq.of_mul_left p (Nat.mod_modEq c.val (p * b))).trans c.property.2
            refine hcop.mul_dvd_of_dvd_of_dvd ?_ ?_
            · have hpoly : (c.val % (p * b)) * (m * (c.val % (p * b)) + 1) ≡
                  rp * (m * rp + 1) [MOD p] :=
                hcp.mul ((Nat.ModEq.refl m |>.mul hcp).add_right 1)
              exact (Nat.ModEq.dvd_iff hpoly dvd_rfl).mpr hrp_dvd
            · have hpoly : (c.val % (p * b)) * (m * (c.val % (p * b)) + 1) ≡
                  rb * (m * rb + 1) [MOD b] :=
                hcb.mul ((Nat.ModEq.refl m |>.mul hcb).add_right 1)
              exact (Nat.ModEq.dvd_iff hpoly dvd_rfl).mpr hrb_dvd
          · have hcp : c.val % (p * b) ≡ rp [MOD p] :=
              (Nat.ModEq.of_mul_right b (Nat.mod_modEq c.val (p * b))).trans c.property.1
            have hcb : c.val % (p * b) ≡ rb [MOD b] :=
              (Nat.ModEq.of_mul_left p (Nat.mod_modEq c.val (p * b))).trans c.property.2
            exact Prod.ext (Eq.trans hcp (Nat.mod_eq_of_lt hrp_lt))
              (Eq.trans hcb (Nat.mod_eq_of_lt hrb_lt))
      rw [hb_eq, hcrt, hcard_p, ih b hb_lt hb_sq,
        badRho_mul_of_coprime m hcop]

/-- Count of `n ∈ Icc 1 X` in a fixed residue class `r mod e` lies within `1` of `X / e`. -/
private lemma abs_card_Icc_mod_sub_div_le_one (X : ℕ) {e : ℕ} (he : 0 < e) (r : ℕ) (hr : r < e) :
    |(((Icc 1 X).filter fun n ↦ n % e = r).card : ℝ) - (X : ℝ) / (e : ℝ)| ≤ 1 := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  set q := X / e
  set t := X % e
  have hdiv : X = q * e + t := by
    have h1 : e * q + t = X := Nat.div_add_mod X e
    linarith [mul_comm q e]
  have ht_lt : t < e := Nat.mod_lt X he
  have hcard : ((Icc 1 X).filter fun n ↦ n % e = r).card =
      if r = 0 then q else if r ≤ t then q + 1 else q := by
    by_cases hr0 : r = 0
    · subst hr0
      rw [ite_eq_left rfl]
      have hbij : ((Icc 1 X).filter fun n ↦ n % e = 0).card = (Icc 1 q).card := by
        refine Finset.card_bij (fun n _ ↦ n / e) ?_ ?_ ?_
        · intro n hn
          simp only [mem_filter, mem_Icc] at hn ⊢
          refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
          have hdvd : e ∣ n := Nat.dvd_of_mod_eq_zero hn.2
          have hge : e ≤ n := Nat.le_of_dvd (by omega) hdvd
          exact Nat.div_pos hge he
        · intro n₁ hn₁ n₂ hn₂ h
          have h1 : n₁ = e * (n₁ / e) := by
            have := Nat.div_add_mod n₁ e
            rw [(mem_filter.mp hn₁).2, add_zero] at this; linarith
          have h2 : n₂ = e * (n₂ / e) := by
            have := Nat.div_add_mod n₂ e
            rw [(mem_filter.mp hn₂).2, add_zero] at this; linarith
          rw [h1, h2, h]
        · intro k hk
          simp only [mem_Icc] at hk
          refine ⟨k * e, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩,
            Nat.mul_mod_left k e⟩,
            Nat.mul_div_cancel k he⟩
      rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
    · rw [ite_eq_right hr0]
      split_ifs with hrt
      · have hbij : ((Icc 1 X).filter fun n ↦ n % e = r).card = (range (q + 1)).card := by
          refine Finset.card_bij (fun n _ ↦ n / e) ?_ ?_ ?_
          · intro n hn
            simp only [mem_filter, mem_Icc, mem_range] at hn ⊢
            have : n / e ≤ q := Nat.div_le_div_right hn.1.2
            omega
          · intro n₁ hn₁ n₂ hn₂ h
            have h1 := Nat.div_add_mod n₁ e
            have h2 := Nat.div_add_mod n₂ e
            rw [(mem_filter.mp hn₁).2] at h1
            rw [(mem_filter.mp hn₂).2] at h2
            nlinarith
          · intro k hk
            rw [mem_range] at hk
            refine ⟨k * e + r, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩, ?_⟩
            · have : k ≤ q := by omega
              nlinarith
            · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
            · rw [mul_comm k e, Nat.mul_add_div he, Nat.div_eq_of_lt hr, add_zero]
        rw [hbij, card_range]
      · have hbij : ((Icc 1 X).filter fun n ↦ n % e = r).card = (range q).card := by
          refine Finset.card_bij (fun n _ ↦ n / e) ?_ ?_ ?_
          · intro n hn
            simp only [mem_filter, mem_Icc, mem_range] at hn ⊢
            have h1 := Nat.div_add_mod n e
            rw [hn.2] at h1
            by_contra hge
            have hkq : q ≤ n / e := by omega
            have : q * e + r ≤ n := by nlinarith
            omega
          · intro n₁ hn₁ n₂ hn₂ h
            have h1 := Nat.div_add_mod n₁ e
            have h2 := Nat.div_add_mod n₂ e
            rw [(mem_filter.mp hn₁).2] at h1
            rw [(mem_filter.mp hn₂).2] at h2
            nlinarith
          · intro k hk
            rw [mem_range] at hk
            refine ⟨k * e + r, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩, ?_⟩
            · have : k + 1 ≤ q := by omega
              nlinarith
            · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
            · rw [mul_comm k e, Nat.mul_add_div he, Nat.div_eq_of_lt hr, add_zero]
        rw [hbij, card_range]
  have hq_le : (q : ℝ) ≤ (X : ℝ) / (e : ℝ) := by
    rw [le_div_iff₀ he_pos]
    exact_mod_cast (by linarith : q * e ≤ X)
  have hdiv_lt : (X : ℝ) / (e : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ he_pos]
    have hXlt : X < (q + 1) * e := by nlinarith
    exact_mod_cast hXlt
  rw [hcard]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

/-- Bounding sieve for the shifted-prime sequence `n * (m * n + 1)` (`1 ≤ n ≤ X`) with even `m`. -/
private noncomputable def badPolySieve (m X : ℕ) (hm_even : 2 ∣ m) (z : ℝ) : BoundingSieve where
  support := (Icc 1 X).image fun n ↦ n * (m * n + 1)
  prodPrimes := primorial ⌊z⌋₊
  prodPrimes_squarefree := squarefree_primorial ⌊z⌋₊
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := (X : ℝ)
  nu := badNu m
  nu_mult := badNu_isMultiplicative m
  nu_pos_of_prime := fun p hp _ ↦ by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [badNu_apply_of_ne_zero m hp.ne_zero, badRho_prime m p hp]
    split_ifs <;> positivity
  nu_lt_one_of_prime := fun p hp _ ↦ by
    rw [badNu_apply_of_ne_zero m hp.ne_zero, badRho_prime m p hp]
    split_ifs with hpm
    · rw [Nat.cast_one, div_lt_one (by exact_mod_cast hp.pos)]
      exact_mod_cast hp.one_lt
    · have hp_ne2 : p ≠ 2 := fun h2 ↦ hpm (h2 ▸ hm_even)
      have hp3 : 3 ≤ p := by
        have := hp.two_le; omega
      rw [Nat.cast_ofNat, div_lt_one (by exact_mod_cast hp.pos)]
      exact_mod_cast (by omega : 2 < p)

private lemma badPoly_strictMono (m : ℕ) :
    StrictMonoOn (fun n : ℕ ↦ n * (m * n + 1)) (Set.Ici 1) := by
  intro a ha b hb hab
  have h1 : m * a + 1 ≤ m * b + 1 := by nlinarith
  have h2 : 0 < m * b + 1 := by omega
  nlinarith

private lemma badPolySieve_rem_abs_le (m X : ℕ) (hm_even : 2 ∣ m) (z : ℝ)
    {e : ℕ} (he : e ∣ (badPolySieve m X hm_even z).prodPrimes) :
    |(badPolySieve m X hm_even z).rem e| ≤ (badRho m e : ℝ) := by
  have he_sq : Squarefree e := (badPolySieve m X hm_even z).squarefree_of_dvd_prodPrimes he
  have he_pos : 0 < e := Nat.pos_of_ne_zero he_sq.ne_zero
  have hinj : Set.InjOn (fun n : ℕ ↦ n * (m * n + 1)) (Icc 1 X : Set ℕ) := by
    intro a ha b hb h
    exact (badPoly_strictMono m).injOn (mem_Icc.mp ha).1 (mem_Icc.mp hb).1 h
  have hmult : (badPolySieve m X hm_even z).multSum e =
      (((Icc 1 X).filter fun n ↦ e ∣ n * (m * n + 1)).card : ℝ) := by
    simp only [BoundingSieve.multSum, badPolySieve, ← sum_filter]
    rw [sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Finset.filter_image]
    exact Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))
  set R := (Finset.range e).filter fun r ↦ e ∣ r * (m * r + 1)
  have hR_card : R.card = badRho m e := card_roots_badPoly_eq_badRho m he_sq
  have hfib : ((Icc 1 X).filter fun n ↦ e ∣ n * (m * n + 1)).card =
      ∑ r ∈ R, ((Icc 1 X).filter fun n ↦ n % e = r).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun n ↦ n % e) (t := R)]
    · refine sum_congr rfl fun r hr ↦ ?_
      congr 1; ext n
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hn, _⟩, hnr⟩; exact ⟨hn, hnr⟩
      · rintro ⟨hn, hnr⟩
        refine ⟨⟨hn, ?_⟩, hnr⟩
        have hmod : n * (m * n + 1) ≡ r * (m * r + 1) [MOD e] := by
          have hnm : n ≡ r [MOD e] := by
            rw [Nat.ModEq, hnr, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)]
          exact hnm.mul ((Nat.ModEq.refl m |>.mul hnm).add_right 1)
        exact (Nat.ModEq.dvd_iff hmod dvd_rfl).mpr (mem_filter.mp hr).2
    · intro n hn
      rw [mem_coe, mem_filter] at hn
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n he_pos), ?_⟩)
      have hmod : n * (m * n + 1) ≡ (n % e) * (m * (n % e) + 1) [MOD e] := by
        have hnm : n ≡ n % e [MOD e] := (Nat.mod_modEq n e).symm
        exact hnm.mul ((Nat.ModEq.refl m |>.mul hnm).add_right 1)
      exact (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hn.2
  rw [BoundingSieve.rem, hmult, hfib, Nat.cast_sum]
  have hmain : (badPolySieve m X hm_even z).nu e * (badPolySieve m X hm_even z).totalMass =
      ∑ _r ∈ R, (X : ℝ) / (e : ℝ) := by
    simp only [badPolySieve, badNu_apply_of_ne_zero m he_sq.ne_zero, sum_const, nsmul_eq_mul,
      hR_card]
    ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ R, ((((Icc 1 X).filter fun n ↦ n % e = r).card : ℝ) - (X : ℝ) / (e : ℝ))|
      ≤ ∑ r ∈ R, |(((Icc 1 X).filter fun n ↦ n % e = r).card : ℝ) - (X : ℝ) / (e : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) :=
        Finset.sum_le_sum fun r hr ↦ abs_card_Icc_mod_sub_div_le_one X he_pos r
          (mem_range.mp (mem_filter.mp hr).1)
    _ = (badRho m e : ℝ) := by simp [hR_card]

/-- Classical bound `|s.selbergWeights z d| ≤ 1` for every `BoundingSieve` and `1 ≤ z`. -/
private lemma abs_selbergWeights_le_one (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) (d : ℕ) :
    |s.selbergWeights z d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  · by_cases hdz : (d : ℝ) ≤ z
    · have hG_pos : 0 < s.truncatedSelbergSum z := s.truncatedSelbergSum_pos hz
      have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
      have hmu_abs : |(μ d : ℝ)| ≤ 1 := by
        have hsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
        have h1 : (μ d : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
        nlinarith [sq_abs (μ d : ℝ)]
      have hd_pos : 0 < d := Nat.pos_of_ne_zero (s.squarefree_of_dvd_prodPrimes hdP).ne_zero
      have hsum_nn : 0 ≤ ∑ l ∈ s.prodPrimes.divisors,
          if d ∣ l ∧ (l : ℝ) ≤ z then s.selbergTerms l else 0 := by
        refine sum_nonneg fun l hl ↦ ?_
        split_ifs
        · exact (s.selbergTerms_pos (dvd_of_mem_divisors hl)).le
        · exact le_rfl
      rw [s.selbergWeights_def, ite_eq_left hdP, abs_mul, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hnu_pos), abs_of_pos (inv_pos.mpr hG_pos),
        abs_of_nonneg hsum_nn]
      have h1 : (s.nu d)⁻¹ * |(μ d : ℝ)| * (s.truncatedSelbergSum z)⁻¹ *
          (∑ l ∈ s.prodPrimes.divisors, if d ∣ l ∧ (l : ℝ) ≤ z then s.selbergTerms l else 0) ≤
          (s.truncatedSelbergSum z)⁻¹ *
            ((s.nu d)⁻¹ *
              ∑ l ∈ s.prodPrimes.divisors, if d ∣ l ∧
                (l : ℝ) ≤ z then s.selbergTerms l else 0) := by
        have hstep : (s.nu d)⁻¹ * |(μ d : ℝ)| ≤ (s.nu d)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hmu_abs (inv_pos.mpr hnu_pos).le
        have hstep2 := mul_le_mul_of_nonneg_right hstep
          (mul_nonneg (inv_pos.mpr hG_pos).le hsum_nn)
        linarith
      refine h1.trans ?_
      rw [inv_mul_le_iff₀ hG_pos, mul_one]
      have ⟨Q, hQ⟩ := hdP
      have hcop_dQ : Nat.Coprime d Q := by
        have hsq := s.prodPrimes_squarefree
        rw [hQ, Nat.squarefree_mul_iff] at hsq
        exact hsq.1
      have hQ_ne : Q ≠ 0 := fun h0 ↦ s.prodPrimes_ne_zero (by rw [hQ, h0, mul_zero])
      have hsum_k : (∑ l ∈ s.prodPrimes.divisors,
            if d ∣ l ∧ (l : ℝ) ≤ z then s.selbergTerms l else 0) =
          s.selbergTerms d * ∑ k ∈ Q.divisors.filter (fun k ↦ ((d * k : ℕ) : ℝ) ≤ z),
            s.selbergTerms k := by
        rw [← sum_filter, mul_sum]
        refine Finset.sum_bij (fun l _ ↦ l / d) ?_ ?_ ?_ ?_
        · intro l hl
          simp only [mem_filter, Nat.mem_divisors] at hl ⊢
          obtain ⟨⟨hlP, _⟩, hdl, hlz⟩ := hl
          have hmul : d * (l / d) = l := Nat.mul_div_cancel' hdl
          refine ⟨⟨?_, hQ_ne⟩, by rwa [hmul]⟩
          rw [hQ] at hlP
          exact (Nat.mul_dvd_mul_iff_left hd_pos).mp (hmul.symm ▸ hlP)
        · intro l₁ hl₁ l₂ hl₂ h
          have h1 : d * (l₁ / d) = l₁ := Nat.mul_div_cancel' (mem_filter.mp hl₁).2.1
          have h2 : d * (l₂ / d) = l₂ := Nat.mul_div_cancel' (mem_filter.mp hl₂).2.1
          rw [← h1, ← h2, h]
        · intro k hk
          simp only [mem_filter, Nat.mem_divisors] at hk
          refine ⟨d * k, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, s.prodPrimes_ne_zero⟩,
            dvd_mul_right d k, hk.2⟩, Nat.mul_div_cancel_left k hd_pos⟩
          rw [hQ]; exact Nat.mul_dvd_mul_left d hk.1.1
        · intro l hl
          have hdl : d ∣ l := (mem_filter.mp hl).2.1
          have hlP : l ∣ s.prodPrimes := dvd_of_mem_divisors (mem_filter.mp hl).1
          have hmul : d * (l / d) = l := Nat.mul_div_cancel' hdl
          have hkdvd : l / d ∣ Q := (Nat.mul_dvd_mul_iff_left hd_pos).mp (hmul.symm ▸ hQ ▸ hlP)
          have hcop : Nat.Coprime d (l / d) := hcop_dQ.coprime_dvd_right hkdvd
          rw [← s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop, hmul]
      have hdiv_d : (s.nu d)⁻¹ * s.selbergTerms d = ∑ u ∈ d.divisors, s.selbergTerms u := by
        have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP
        rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hdP] at h
        linarith
      rw [hsum_k, ← mul_assoc, hdiv_d, Finset.sum_mul_sum, s.truncatedSelbergSum_def, ← sum_filter]
      let f : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
      have hmaps : ∀ p ∈ d.divisors ×ˢ (Q.divisors.filter fun k : ℕ ↦ ((d * k : ℕ) : ℝ) ≤ z),
          f p ∈ s.prodPrimes.divisors.filter (fun t : ℕ ↦ (t : ℝ) ≤ z) := by
        rintro ⟨u, k⟩ hp
        simp only [mem_product, mem_filter, Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨hud, _⟩, ⟨hkQ, _⟩, hdkz⟩ := hp
        refine ⟨⟨?_, s.prodPrimes_ne_zero⟩, ?_⟩
        · rw [hQ]; exact Nat.mul_dvd_mul hud hkQ
        · have hu_le : u ≤ d := Nat.le_of_dvd hd_pos hud
          have : ((u * k : ℕ) : ℝ) ≤ ((d * k : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right k hu_le
          exact this.trans hdkz
      have hinj : Set.InjOn f
          ((d.divisors ×ˢ (Q.divisors.filter fun k : ℕ ↦ ((d * k : ℕ) : ℝ) ≤ z) : Finset _) :
            Set (ℕ × ℕ)) := by
        rintro ⟨u₁, k₁⟩ hp₁ ⟨u₂, k₂⟩ hp₂ heq
        simp only [mem_coe, mem_product, mem_filter, Nat.mem_divisors] at hp₁ hp₂
        have hc1 : Nat.Coprime d k₁ := hcop_dQ.coprime_dvd_right hp₁.2.1.1
        have hc2 : Nat.Coprime d k₂ := hcop_dQ.coprime_dvd_right hp₂.2.1.1
        have hu1_eq : Nat.gcd (u₁ * k₁) d = u₁ := by
          rw [Nat.gcd_comm, mul_comm, hc1.symm.gcd_mul_left_cancel_right u₁, Nat.gcd_comm,
            Nat.gcd_eq_left hp₁.1.1]
        have hu2_eq : Nat.gcd (u₂ * k₂) d = u₂ := by
          rw [Nat.gcd_comm, mul_comm, hc2.symm.gcd_mul_left_cancel_right u₂, Nat.gcd_comm,
            Nat.gcd_eq_left hp₂.1.1]
        have hu : u₁ = u₂ := by rw [← hu1_eq, ← hu2_eq]; exact congrArg (fun t ↦ Nat.gcd t d) heq
        have hu_pos : 0 < u₁ := Nat.pos_of_dvd_of_pos hp₁.1.1 hd_pos
        have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left hu_pos (by simpa [f, hu] using heq)
        exact Prod.ext hu hk
      rw [← Finset.sum_product']
      calc ∑ x ∈ d.divisors ×ˢ (Q.divisors.filter fun k : ℕ ↦ ((d * k : ℕ) : ℝ) ≤ z),
              s.selbergTerms x.1 * s.selbergTerms x.2
          = ∑ x ∈ d.divisors ×ˢ (Q.divisors.filter fun k : ℕ ↦ ((d * k : ℕ) : ℝ) ≤ z),
              s.selbergTerms (f x) := by
            refine sum_congr rfl fun ⟨u, k⟩ hp ↦ ?_
            simp only [mem_product, mem_filter, Nat.mem_divisors] at hp
            have hcop : Nat.Coprime u k :=
              (hcop_dQ.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1.1
            exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
        _ = ∑ t ∈ (d.divisors ×ˢ (Q.divisors.filter fun k : ℕ ↦ ((d * k : ℕ) : ℝ) ≤ z)).image f,
              s.selbergTerms t := (Finset.sum_image hinj).symm
        _ ≤ ∑ t ∈ s.prodPrimes.divisors.filter (fun t : ℕ ↦ (t : ℝ) ≤ z), s.selbergTerms t := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) ?_
            intro t ht _
            exact (s.selbergTerms_pos (dvd_of_mem_divisors (mem_filter.mp ht).1)).le
    · rw [s.selbergWeights_eq_zero_of_lt z d (lt_of_not_ge hdz), abs_zero]; norm_num
  · rw [s.selbergWeights_eq_zero_of_not_dvd z hdP, abs_zero]; norm_num

/-- Sum of divisor counts `∑ d ∈ Icc 1 Z, d.divisors.card ≤ Z * (log Z + 1)`. -/
private lemma sum_card_divisors_le (Z : ℕ) (hZ : 1 ≤ Z) :
    ∑ d ∈ Icc 1 Z, (d.divisors.card : ℝ) ≤ (Z : ℝ) * (Real.log (Z : ℝ) + 1) := by
  have hswap : ∑ d ∈ Icc 1 Z, d.divisors.card =
      ∑ a ∈ Icc 1 Z, ((Icc 1 Z).filter fun d ↦ a ∣ d).card := by
    have h1 : ∀ d ∈ Icc 1 Z, d.divisors.card = ∑ a ∈ Icc 1 Z, if a ∣ d then 1 else 0 := by
      intro d hd
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1; ext a
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      have hd_pos : 0 < d := by have := (mem_Icc.mp hd).1; omega
      have hd_le : d ≤ Z := (mem_Icc.mp hd).2
      constructor
      · rintro ⟨had, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos had hd_pos, (Nat.le_of_dvd hd_pos had).trans hd_le⟩, had⟩
      · rintro ⟨_, had⟩
        exact ⟨had, hd_pos.ne'⟩
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hcast : (∑ d ∈ Icc 1 Z, (d.divisors.card : ℝ)) =
      ∑ a ∈ Icc 1 Z, (((Icc 1 Z).filter fun d ↦ a ∣ d).card : ℝ) := by
    rw [← Nat.cast_sum, hswap, Nat.cast_sum]
  rw [hcast]
  calc ∑ a ∈ Icc 1 Z, (((Icc 1 Z).filter fun d ↦ a ∣ d).card : ℝ)
      ≤ ∑ a ∈ Icc 1 Z, (Z : ℝ) / (a : ℝ) := by
        refine sum_le_sum fun a ha ↦ ?_
        have ha_pos : 0 < a := (mem_Icc.mp ha).1
        have hcard_le : ((Icc 1 Z).filter fun d ↦ a ∣ d).card ≤ Z / a := by
          have hbij : ((Icc 1 Z).filter fun d ↦ a ∣ d).card ≤ (Icc 1 (Z / a)).card := by
            refine Finset.card_le_card_of_injOn (fun d ↦ d / a) ?_ ?_
            · intro d hd
              simp only [mem_coe, mem_filter, mem_Icc] at hd ⊢
              exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd.2) ha_pos,
                Nat.div_le_div_right hd.1.2⟩
            · intro d₁ hd₁ d₂ hd₂ h
              dsimp only at h
              have h1 : a * (d₁ / a) = d₁ := Nat.mul_div_cancel' (mem_filter.mp hd₁).2
              have h2 : a * (d₂ / a) = d₂ := Nat.mul_div_cancel' (mem_filter.mp hd₂).2
              rw [← h1, ← h2, h]
          exact hbij.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
        have hq : ((Z / a : ℕ) : ℝ) ≤ (Z : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast ha_pos)]
          exact_mod_cast Nat.div_mul_le_self Z a
        exact (Nat.cast_le.mpr hcard_le).trans hq
    _ = (Z : ℝ) * ∑ a ∈ Icc 1 Z, (1 : ℝ) / (a : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun a _ ↦ by ring
    _ ≤ (Z : ℝ) * (Real.log (Z : ℝ) + 1) := by
        have h := sum_inv_Icc_le_log_add_one Z
        rw [max_eq_left (by exact_mod_cast hZ)] at h
        exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Upper bound on the Selberg error term `errSum` for `badPolySieve`. -/
private lemma badPolySieve_errSum_le (m X : ℕ) (hm_even : 2 ∣ m) {z : ℝ} (hz : 1 ≤ z) :
    (badPolySieve m X hm_even z).errSum
        (BoundingSieve.lambdaSquared ((badPolySieve m X hm_even z).selbergWeights z)) ≤
      (z * (Real.log z + 1)) ^ 2 := by
  set s := badPolySieve m X hm_even z
  set w := s.selbergWeights z
  set D : Finset ℕ := s.prodPrimes.divisors.filter fun d : ℕ ↦ (d : ℝ) ≤ z
  have hw_le : ∀ d, |w d| ≤ 1 := abs_selbergWeights_le_one s hz
  have herr_le : s.errSum (BoundingSieve.lambdaSquared w) ≤
      (∑ d ∈ D, (badRho m d : ℝ)) ^ 2 := by
    rw [BoundingSieve.errSum]
    have hterm : ∀ e ∈ s.prodPrimes.divisors,
        |BoundingSieve.lambdaSquared w e| * |s.rem e| ≤
          ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            if e = Nat.lcm d₁ d₂ then (badRho m d₁ : ℝ) * (badRho m d₂ : ℝ) else 0 := by
      intro e he
      have heP : e ∣ s.prodPrimes := dvd_of_mem_divisors he
      have hrem : |s.rem e| ≤ (badRho m e : ℝ) := badPolySieve_rem_abs_le m X hm_even z heP
      have hlam : |BoundingSieve.lambdaSquared w e| ≤
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, if e = Nat.lcm d₁ d₂ then (1 : ℝ) else 0 := by
        rw [BoundingSieve.lambdaSquared]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hinner : ∀ d₁ ∈ e.divisors,
            |∑ d₂ ∈ e.divisors, if e = Nat.lcm d₁ d₂ then w d₁ * w d₂ else 0| ≤
              ∑ d₂ ∈ D, if (d₁ : ℝ) ≤ z ∧ e = Nat.lcm d₁ d₂ then (1 : ℝ) else 0 := by
          intro d₁ hd₁
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hsub : e.divisors ⊆ s.prodPrimes.divisors :=
            Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero heP
          calc ∑ d₂ ∈ e.divisors, |if e = Nat.lcm d₁ d₂ then w d₁ * w d₂ else 0|
              ≤ ∑ d₂ ∈ s.prodPrimes.divisors,
                  if (d₂ : ℝ) ≤ z then (if (d₁ : ℝ) ≤ z ∧ e = Nat.lcm d₁ d₂ then (1 : ℝ) else 0)
                  else 0 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_ |> le_trans ?_
                · refine sum_le_sum fun d₂ _ ↦ ?_
                  by_cases h1 : (d₁ : ℝ) ≤ z
                  · by_cases h2 : (d₂ : ℝ) ≤ z
                    · by_cases heq : e = Nat.lcm d₁ d₂
                      · simp only [heq, ite_true, h1, h2, and_self, abs_mul]
                        nlinarith [hw_le d₁, hw_le d₂, abs_nonneg (w d₁), abs_nonneg (w d₂)]
                      · simp [heq, h2]
                    · have hw2 : w d₂ = 0 := s.selbergWeights_eq_zero_of_lt z d₂ (lt_of_not_ge h2)
                      simp [hw2, h2]
                  · have hw1 : w d₁ = 0 := s.selbergWeights_eq_zero_of_lt z d₁ (lt_of_not_ge h1)
                    simp [hw1]
                    split_ifs <;> norm_num
                · intro d₂ _ _
                  split_ifs <;> norm_num
            _ = ∑ d₂ ∈ D, if (d₁ : ℝ) ≤ z ∧ e = Nat.lcm d₁ d₂ then (1 : ℝ) else 0 := by
                rw [← sum_filter]
        refine (sum_le_sum hinner).trans ?_
        have hsub : e.divisors ⊆ s.prodPrimes.divisors :=
          Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero heP
        calc ∑ d₁ ∈ e.divisors, ∑ d₂ ∈ D,
              (if (d₁ : ℝ) ≤ z ∧ e = Nat.lcm d₁ d₂ then (1 : ℝ) else 0)
            ≤ ∑ d₁ ∈ s.prodPrimes.divisors,
                if (d₁ : ℝ) ≤ z then (∑ d₂ ∈ D, if e = Nat.lcm d₁ d₂ then (1 : ℝ) else 0)
                else 0 := by
              refine (sum_le_sum fun d₁ _ ↦ ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
                  split_ifs
                  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
                  · exact le_rfl)
              by_cases h1 : (d₁ : ℝ) ≤ z <;> simp [h1]
          _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, if e = Nat.lcm d₁ d₂ then (1 : ℝ) else 0 := by
              rw [← sum_filter]
      calc |BoundingSieve.lambdaSquared w e| * |s.rem e|
          ≤ (∑ d₁ ∈ D, ∑ d₂ ∈ D, if e = Nat.lcm d₁ d₂ then (1 : ℝ) else 0) * (badRho m e : ℝ) :=
            mul_le_mul hlam hrem (abs_nonneg _) (sum_nonneg fun _ _ ↦
              sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
        _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D,
              if e = Nat.lcm d₁ d₂ then (badRho m e : ℝ) else 0 := by
            rw [sum_mul]; refine sum_congr rfl fun d₁ _ ↦ ?_
            rw [sum_mul]; refine sum_congr rfl fun d₂ _ ↦ by split_ifs <;> simp
        _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D,
              if e = Nat.lcm d₁ d₂ then (badRho m d₁ : ℝ) * (badRho m d₂ : ℝ) else 0 := by
            refine sum_le_sum fun d₁ hd₁ ↦ sum_le_sum fun d₂ hd₂ ↦ ?_
            split_ifs with heq
            · subst heq
              have h1 : d₁ ≠ 0 :=
                (s.squarefree_of_mem_divisors_prodPrimes (mem_filter.mp hd₁).1).ne_zero
              have h2 : d₂ ≠ 0 :=
                (s.squarefree_of_mem_divisors_prodPrimes (mem_filter.mp hd₂).1).ne_zero
              exact_mod_cast badRho_lcm_le_mul m h1 h2
            · exact le_rfl
    refine (sum_le_sum hterm).trans ?_
    rw [sum_comm]
    have hswap : (∑ d₁ ∈ D, ∑ e ∈ s.prodPrimes.divisors, ∑ d₂ ∈ D,
          if e = Nat.lcm d₁ d₂ then (badRho m d₁ : ℝ) * (badRho m d₂ : ℝ) else 0) =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ e ∈ s.prodPrimes.divisors,
          if e = Nat.lcm d₁ d₂ then (badRho m d₁ : ℝ) * (badRho m d₂ : ℝ) else 0 :=
      sum_congr rfl fun _ _ ↦ sum_comm
    rw [hswap, sq, Finset.sum_mul_sum]
    refine sum_le_sum fun d₁ hd₁ ↦ sum_le_sum fun d₂ hd₂ ↦ ?_
    have hlcm_dvd : Nat.lcm d₁ d₂ ∣ s.prodPrimes :=
      Nat.lcm_dvd (dvd_of_mem_divisors (mem_filter.mp hd₁).1)
        (dvd_of_mem_divisors (mem_filter.mp hd₂).1)
    rw [Finset.sum_ite_eq' s.prodPrimes.divisors (Nat.lcm d₁ d₂)]
    simp [Nat.mem_divisors.mpr ⟨hlcm_dvd, s.prodPrimes_ne_zero⟩]
  refine herr_le.trans ?_
  set Z := ⌊z⌋₊
  have hZ1 : 1 ≤ Z := Nat.floor_pos.mpr hz
  have hZ_le : (Z : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hD_sub : D ⊆ Icc 1 Z := by
    intro d hd
    simp only [D, mem_filter, Nat.mem_divisors, mem_Icc] at hd ⊢
    exact ⟨Nat.pos_of_ne_zero (s.squarefree_of_dvd_prodPrimes hd.1.1).ne_zero,
      Nat.le_floor hd.2⟩
  have hsum_le : ∑ d ∈ D, (badRho m d : ℝ) ≤ z * (Real.log z + 1) := by
    calc ∑ d ∈ D, (badRho m d : ℝ)
        ≤ ∑ d ∈ D, (d.divisors.card : ℝ) := by
          refine sum_le_sum fun d hd ↦ ?_
          exact_mod_cast badRho_le_card_divisors m
            (s.squarefree_of_mem_divisors_prodPrimes (mem_filter.mp hd).1)
      _ ≤ ∑ d ∈ Icc 1 Z, (d.divisors.card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hD_sub fun _ _ _ ↦ by positivity
      _ ≤ (Z : ℝ) * (Real.log (Z : ℝ) + 1) := sum_card_divisors_le Z hZ1
      _ ≤ z * (Real.log z + 1) := by
          have hlog : Real.log (Z : ℝ) ≤ Real.log z :=
            Real.log_le_log (by exact_mod_cast hZ1) hZ_le
          have hlog_nn : 0 ≤ Real.log (Z : ℝ) + 1 := by
            linarith [Real.log_nonneg (by exact_mod_cast hZ1 : (1 : ℝ) ≤ (Z : ℝ))]
          exact mul_le_mul hZ_le (by linarith) hlog_nn (by linarith)
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hsum_le 2

/-- Identity `∑_{a, b | lcm a b = t} 1 / (a * b) = ∏_{p ∈ t.primeFactors} (2 / p + 1 / p^2)`
for squarefree `t`. -/
private lemma sum_lcm_eq_inv_mul_eq_prod {t : ℕ} (ht : Squarefree t) :
    (∑ a ∈ t.divisors, ∑ b ∈ t.divisors,
        if Nat.lcm a b = t then (1 : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) =
      ∏ p ∈ t.primeFactors, ((2 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) ^ 2)) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht1 : t = 1
    · subst ht1; simp
    · have hp_prime : t.minFac.Prime := Nat.minFac_prime ht1
      set p := t.minFac
      obtain ⟨r, hr_eq⟩ := Nat.minFac_dvd t
      have hr_pos : 0 < r := by
        by_contra h0; have : r = 0 := by omega
        subst this; simp only [mul_zero] at hr_eq; exact ht.ne_zero hr_eq
      have hr_sq : Squarefree r := ht.squarefree_of_dvd ⟨p, by rw [hr_eq, mul_comm]⟩
      have hcop : Nat.Coprime p r := by
        rw [hp_prime.coprime_iff_not_dvd]
        intro hpr
        obtain ⟨c, rfl⟩ := hpr
        exact hp_prime.ne_one (Nat.isUnit_iff.mp (ht p ⟨c, by rw [hr_eq]; ring⟩))
      have hr_lt : r < t := by rw [hr_eq]; exact lt_mul_of_one_lt_left hr_pos hp_prime.one_lt
      have hpf : t.primeFactors = insert p r.primeFactors := by
        rw [hr_eq, hcop.primeFactors_mul, hp_prime.primeFactors, Finset.singleton_union]
      have hp_not_mem : p ∉ r.primeFactors := by
        intro hmem
        exact hp_prime.coprime_iff_not_dvd.mp hcop (Nat.dvd_of_mem_primeFactors hmem)
      rw [hpf, Finset.prod_insert hp_not_mem, ← ih r hr_lt hr_sq]
      -- Split divisors of p * r as {1, p} × r.divisors via `d = u * v`
      have hdiv_eq : (p * r).divisors =
        (({1, p} : Finset ℕ) ×ˢ r.divisors).image (fun x ↦ x.1 * x.2) := by
        ext d
        simp only [Nat.mem_divisors, mem_image, mem_product, mem_insert, mem_singleton, Prod.exists]
        constructor
        · rintro ⟨hd, _⟩
          by_cases hpd : p ∣ d
          · obtain ⟨v, rfl⟩ := hpd
            exact ⟨p, v, ⟨Or.inr rfl, (Nat.mul_dvd_mul_iff_left hp_prime.pos).mp hd, hr_pos.ne'⟩,
              rfl⟩
          · have hcop_dp : Nat.Coprime d p := (hp_prime.coprime_iff_not_dvd.mpr hpd).symm
            exact ⟨1, d, ⟨Or.inl rfl,
              hcop_dp.dvd_of_dvd_mul_left (by simpa [mul_comm] using hd), hr_pos.ne'⟩, one_mul d⟩
        · rintro ⟨u, v, ⟨(rfl | rfl), hvr, _⟩, rfl⟩
          · exact ⟨(one_mul v).symm ▸ hvr.trans (dvd_mul_left r p),
            Nat.mul_ne_zero hp_prime.ne_zero hr_pos.ne'⟩
          · exact ⟨Nat.mul_dvd_mul_left p hvr, Nat.mul_ne_zero hp_prime.ne_zero hr_pos.ne'⟩
      have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2)
          ((({1, p} : Finset ℕ) ×ˢ r.divisors : Finset _) : Set (ℕ × ℕ)) := by
        rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
        simp only [mem_coe, mem_product, mem_insert, mem_singleton, Nat.mem_divisors] at h₁ h₂
        have hp_n1 : ¬ p ∣ v₁ := fun h ↦ hp_prime.coprime_iff_not_dvd.mp hcop (h.trans h₁.2.1)
        have hp_n2 : ¬ p ∣ v₂ := fun h ↦ hp_prime.coprime_iff_not_dvd.mp hcop (h.trans h₂.2.1)
        rcases h₁.1 with rfl | rfl <;> rcases h₂.1 with rfl | rfl
        · exact Prod.ext rfl (by simpa using heq)
        · exfalso; apply hp_n1; rw [show v₁ = p * v₂ by simpa using heq]; exact dvd_mul_right p v₂
        · exfalso; apply hp_n2; rw [show v₂ =
          p * v₁ by simpa using heq.symm]; exact dvd_mul_right p v₁
        · exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp_prime.pos heq)
      have h1p_ne : (1 : ℕ) ≠ p := hp_prime.ne_one.symm
      rw [hr_eq, hdiv_eq, Finset.sum_image hinj]
      simp_rw [Finset.sum_image hinj, Finset.sum_product, Finset.sum_pair h1p_ne]
      have hlcm_split : ∀ (u₁ u₂ : ℕ), u₁ ∈ ({1, p} : Finset ℕ) → u₂ ∈ ({1, p} : Finset ℕ) →
          ∀ v₁ ∈ r.divisors, ∀ v₂ ∈ r.divisors,
            (Nat.lcm (u₁ * v₁) (u₂ * v₂) = p * r) ↔
              (Nat.lcm u₁ u₂ = p ∧ Nat.lcm v₁ v₂ = r) := by
        intro u₁ u₂ hu₁ hu₂ v₁ hv₁ v₂ hv₂
        have hcop_u_v : Nat.Coprime (Nat.lcm u₁ u₂) (Nat.lcm v₁ v₂) := by
          have hu1_dvd : u₁ ∣ p := by
            rcases mem_insert.mp hu₁ with rfl | h; · exact one_dvd p
            · rw [mem_singleton.mp h]
          have hu2_dvd : u₂ ∣ p := by
            rcases mem_insert.mp hu₂ with rfl | h; · exact one_dvd p
            · rw [mem_singleton.mp h]
          have hu : Nat.lcm u₁ u₂ ∣ p := Nat.lcm_dvd hu1_dvd hu2_dvd
          have hv : Nat.lcm v₁ v₂ ∣ r :=
            Nat.lcm_dvd (dvd_of_mem_divisors hv₁) (dvd_of_mem_divisors hv₂)
          exact (hcop.coprime_dvd_left hu).coprime_dvd_right hv
        have hlcm_eq : Nat.lcm (u₁ * v₁) (u₂ * v₂) = Nat.lcm u₁ u₂ * Nat.lcm v₁ v₂ := by
          have hu1_dvd : u₁ ∣ p := by
            rcases mem_insert.mp hu₁ with rfl | h; · exact one_dvd p
            · rw [mem_singleton.mp h]
          have hu2_dvd : u₂ ∣ p := by
            rcases mem_insert.mp hu₂ with rfl | h; · exact one_dvd p
            · rw [mem_singleton.mp h]
          have hu1_r : Nat.Coprime u₁ r := hcop.coprime_dvd_left hu1_dvd
          have hu2_r : Nat.Coprime u₂ r := hcop.coprime_dvd_left hu2_dvd
          have h12 : Nat.Coprime u₁ v₂ := hu1_r.coprime_dvd_right (dvd_of_mem_divisors hv₂)
          have h21 : Nat.Coprime u₂ v₁ := hu2_r.coprime_dvd_right (dvd_of_mem_divisors hv₁)
          have h11 : Nat.Coprime u₁ v₁ := hu1_r.coprime_dvd_right (dvd_of_mem_divisors hv₁)
          have h22 : Nat.Coprime u₂ v₂ := hu2_r.coprime_dvd_right (dvd_of_mem_divisors hv₂)
          refine Nat.dvd_antisymm ?_ ?_
          · exact Nat.lcm_dvd (Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
              (Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
          · refine hcop_u_v.mul_dvd_of_dvd_of_dvd ?_ ?_
            · exact Nat.lcm_dvd ((dvd_mul_right _ _).trans (Nat.dvd_lcm_left _ _))
                ((dvd_mul_right _ _).trans (Nat.dvd_lcm_right _ _))
            · exact Nat.lcm_dvd ((dvd_mul_left _ _).trans (Nat.dvd_lcm_left _ _))
                ((dvd_mul_left _ _).trans (Nat.dvd_lcm_right _ _))
        rw [hlcm_eq]
        constructor
        · intro heq
          have hu1_dvd : u₁ ∣ p := by
            rcases mem_insert.mp hu₁ with rfl | h; · exact one_dvd p
            · rw [mem_singleton.mp h]
          have hu2_dvd : u₂ ∣ p := by
            rcases mem_insert.mp hu₂ with rfl | h; · exact one_dvd p
            · rw [mem_singleton.mp h]
          have hu_dvd : Nat.lcm u₁ u₂ ∣ p := Nat.lcm_dvd hu1_dvd hu2_dvd
          have hv_dvd : Nat.lcm v₁ v₂ ∣ r := Nat.lcm_dvd
            (dvd_of_mem_divisors hv₁) (dvd_of_mem_divisors hv₂)
          have hpu : p ∣ Nat.lcm u₁ u₂ := by
            have h1 : p ∣ Nat.lcm u₁ u₂ * Nat.lcm v₁ v₂ := heq ▸ dvd_mul_right p r
            exact (hcop.coprime_dvd_right hv_dvd).dvd_of_dvd_mul_right h1
          have hrv : r ∣ Nat.lcm v₁ v₂ := by
            have h1 : r ∣ Nat.lcm u₁ u₂ * Nat.lcm v₁ v₂ := heq ▸ dvd_mul_left r p
            exact (hcop.symm.coprime_dvd_right hu_dvd).dvd_of_dvd_mul_left h1
          exact ⟨Nat.dvd_antisymm hu_dvd hpu, Nat.dvd_antisymm hv_dvd hrv⟩
        · rintro ⟨hu, hv⟩; rw [hu, hv]
      have hterm1 : ∀ v₁ ∈ r.divisors, ∀ v₂ ∈ r.divisors,
          (if Nat.lcm (1 * v₁) (1 * v₂) =
            p * r then (1 : ℝ) / (((1 * v₁ : ℕ) : ℝ) * ((1 * v₂ : ℕ) : ℝ)) else 0) = 0 := by
        intro v₁ hv₁ v₂ hv₂
        simp only [hlcm_split 1 1 (by simp) (by simp) v₁ hv₁ v₂ hv₂, Nat.lcm_one_left,
          hp_prime.ne_one.symm, false_and, ite_false]
      have hterm2 : ∀ v₁ ∈ r.divisors, ∀ v₂ ∈ r.divisors,
          (if Nat.lcm (1 * v₁) (p * v₂) =
            p * r then (1 : ℝ) / (((1 * v₁ : ℕ) : ℝ) * ((p * v₂ : ℕ) : ℝ)) else 0) =
            (1 / (p : ℝ)) * (if Nat.lcm v₁ v₂ = r then (1 : ℝ) / ((v₁ : ℝ) * (v₂ : ℝ)) else 0) := by
        intro v₁ hv₁ v₂ hv₂
        simp only [hlcm_split 1 p (by simp) (by simp) v₁ hv₁ v₂ hv₂, Nat.lcm_one_left, true_and]
        split_ifs
        · push_cast; ring
        · ring
      have hterm3 : ∀ v₁ ∈ r.divisors, ∀ v₂ ∈ r.divisors,
          (if Nat.lcm (p * v₁) (1 * v₂) =
            p * r then (1 : ℝ) / (((p * v₁ : ℕ) : ℝ) * ((1 * v₂ : ℕ) : ℝ)) else 0) =
            (1 / (p : ℝ)) * (if Nat.lcm v₁ v₂ = r then (1 : ℝ) / ((v₁ : ℝ) * (v₂ : ℝ)) else 0) := by
        intro v₁ hv₁ v₂ hv₂
        simp only [hlcm_split p 1 (by simp) (by simp) v₁ hv₁ v₂ hv₂, Nat.lcm_one_right, true_and]
        split_ifs
        · push_cast; ring
        · ring
      have hterm4 : ∀ v₁ ∈ r.divisors, ∀ v₂ ∈ r.divisors,
          (if Nat.lcm (p * v₁) (p * v₂) =
            p * r then (1 : ℝ) / (((p * v₁ : ℕ) : ℝ) * ((p * v₂ : ℕ) : ℝ)) else 0) =
            (1 / ((p : ℝ) ^ 2)) * (if Nat.lcm v₁ v₂ =
              r then (1 : ℝ) / ((v₁ : ℝ) * (v₂ : ℝ)) else 0) := by
        intro v₁ hv₁ v₂ hv₂
        simp only [hlcm_split p p (by simp) (by simp) v₁ hv₁ v₂ hv₂, Nat.lcm_self, true_and]
        split_ifs
        · push_cast; ring
        · ring
      simp_rw [Finset.sum_add_distrib]
      have hs1 : (∑ v₁ ∈ r.divisors, ∑ v₂ ∈ r.divisors,
          if Nat.lcm (1 * v₁) (1 * v₂) =
            p * r then (1 : ℝ) / (((1 * v₁ : ℕ) : ℝ) * ((1 * v₂ : ℕ) : ℝ)) else 0) = 0 :=
        sum_eq_zero fun v₁ hv₁ ↦ sum_eq_zero fun v₂ hv₂ ↦ hterm1 v₁ hv₁ v₂ hv₂
      have hs2 : (∑ v₁ ∈ r.divisors, ∑ v₂ ∈ r.divisors,
          if Nat.lcm (1 * v₁) (p * v₂) =
            p * r then (1 : ℝ) / (((1 * v₁ : ℕ) : ℝ) * ((p * v₂ : ℕ) : ℝ)) else 0) =
          (1 / (p : ℝ)) * (∑ v₁ ∈ r.divisors, ∑ v₂ ∈ r.divisors,
            if Nat.lcm v₁ v₂ = r then (1 : ℝ) / ((v₁ : ℝ) * (v₂ : ℝ)) else 0) := by
        rw [mul_sum]; refine sum_congr rfl fun v₁ hv₁ ↦ ?_
        rw [mul_sum]; exact sum_congr rfl fun v₂ hv₂ ↦ hterm2 v₁ hv₁ v₂ hv₂
      have hs3 : (∑ v₁ ∈ r.divisors, ∑ v₂ ∈ r.divisors,
          if Nat.lcm (p * v₁) (1 * v₂) =
            p * r then (1 : ℝ) / (((p * v₁ : ℕ) : ℝ) * ((1 * v₂ : ℕ) : ℝ)) else 0) =
          (1 / (p : ℝ)) * (∑ v₁ ∈ r.divisors, ∑ v₂ ∈ r.divisors,
            if Nat.lcm v₁ v₂ = r then (1 : ℝ) / ((v₁ : ℝ) * (v₂ : ℝ)) else 0) := by
        rw [mul_sum]; refine sum_congr rfl fun v₁ hv₁ ↦ ?_
        rw [mul_sum]; exact sum_congr rfl fun v₂ hv₂ ↦ hterm3 v₁ hv₁ v₂ hv₂
      have hs4 : (∑ v₁ ∈ r.divisors, ∑ v₂ ∈ r.divisors,
          if Nat.lcm (p * v₁) (p * v₂) =
            p * r then (1 : ℝ) / (((p * v₁ : ℕ) : ℝ) * ((p * v₂ : ℕ) : ℝ)) else 0) =
          (1 / ((p : ℝ) ^ 2)) * (∑ v₁ ∈ r.divisors, ∑ v₂ ∈ r.divisors,
            if Nat.lcm v₁ v₂ = r then (1 : ℝ) / ((v₁ : ℝ) * (v₂ : ℝ)) else 0) := by
        rw [mul_sum]; refine sum_congr rfl fun v₁ hv₁ ↦ ?_
        rw [mul_sum]; exact sum_congr rfl fun v₂ hv₂ ↦ hterm4 v₁ hv₁ v₂ hv₂
      rw [hs1, hs2, hs3, hs4]
      ring

/-- Lower bound on `∑_{1 ≤ n ≤ U, Coprime n m} 1 / n` via blocks of length `m`. -/
private lemma sum_inv_coprime_ge {m U : ℕ} (hm : 1 ≤ m) (hmU : 2 * m ≤ U) :
    ((Nat.totient m : ℝ) / (m : ℝ)) * Real.log ((U : ℝ) / (m : ℝ)) ≤
      ∑ n ∈ (Icc 1 U).filter (fun n ↦ Nat.Coprime n m), (1 : ℝ) / (n : ℝ) := by
  set K := U / m
  have hK1 : 1 ≤ K := by
    have : 2 ≤ U / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hlog : Real.log ((U : ℝ) / (m : ℝ)) ≤ Real.log ((K + 1 : ℕ) : ℝ) := by
    refine Real.log_le_log (div_pos hU_pos hm_pos) ?_
    rw [div_le_iff₀ hm_pos]
    have hlt : U < (K + 1) * m := by
      have h1 : m * K + U % m = U := Nat.div_add_mod U m
      have h2 : U % m < m := Nat.mod_lt U (by omega : 0 < m)
      nlinarith
    exact_mod_cast hlt.le
  have hharm := log_succ_le_sum_inv_Icc K
  have hcop_mod : ∀ a : ℕ, (a % m).Coprime m ↔ a.Coprime m := fun a ↦ by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm a m, Nat.gcd_rec m a]
  have hstep : ((Nat.totient m : ℝ) / (m : ℝ)) * ∑ k ∈ Icc 1 K, (1 : ℝ) / (k : ℝ) ≤
      ∑ n ∈ (Icc 1 U).filter (fun n ↦ Nat.Coprime n m), (1 : ℝ) / (n : ℝ) := by
    have hblocks : (∑ k ∈ Icc 1 K,
        ∑ n ∈ (Icc ((k - 1) * m + 1) (k * m)).filter (fun n ↦ Nat.Coprime n m),
          (1 : ℝ) / (n : ℝ)) ≤
        ∑ n ∈ (Icc 1 U).filter (fun n ↦ Nat.Coprime n m), (1 : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro n hn
        obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
        simp only [mem_Icc, mem_filter] at hk hnk ⊢
        have hkm : k * m ≤ U := (Nat.mul_le_mul_right m hk.2).trans (Nat.div_mul_le_self U m)
        exact ⟨⟨by omega, hnk.1.2.trans hkm⟩, hnk.2⟩
      · intro k₁ _ k₂ _ hne
        refine Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
        simp only [mem_filter, mem_Icc] at hn₁ hn₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : k₁ * m ≤ (k₂ - 1) * m := Nat.mul_le_mul_right m (by omega)
          omega
        · have : k₂ * m ≤ (k₁ - 1) * m := Nat.mul_le_mul_right m (by omega)
          omega
    refine le_trans ?_ hblocks
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkm_eq : (k - 1) * m + m = k * m := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
    have hcard : ((Icc ((k - 1) * m + 1) (k * m)).filter fun n ↦ Nat.Coprime n m).card =
        Nat.totient m := by
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun n _ ↦ n % m) ?_ ?_ ?_
      · intro n hn
        simp only [mem_filter, mem_Icc, mem_range] at hn ⊢
        exact ⟨Nat.mod_lt n (by omega), ((hcop_mod n).mpr hn.2).symm⟩
      · intro n₁ hn₁ n₂ hn₂ h
        simp only [mem_filter, mem_Icc] at hn₁ hn₂
        have heq : n₁ ≡ n₂ [MOD m] := h
        have hlt1 : n₁ < (k - 1) * m + 1 + m := by omega
        have hlt2 : n₂ < (k - 1) * m + 1 + m := by omega
        rcases le_total n₂ n₁ with h21 | h12
        · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h21).mp heq.symm
          rcases Nat.eq_zero_or_pos c with rfl | hcpos
          · simp only [mul_zero] at hc; omega
          · have : m ≤ n₁ - n₂ := by nlinarith
            omega
        · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h12).mp heq
          rcases Nat.eq_zero_or_pos c with rfl | hcpos
          · simp only [mul_zero] at hc; omega
          · have : m ≤ n₂ - n₁ := by nlinarith
            omega
      · intro r hr
        simp only [mem_filter, mem_range] at hr
        let n := if r = 0 then k * m else (k - 1) * m + r
        refine ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · dsimp only [n]
          split_ifs with hr0 <;> omega
        · dsimp only [n]
          split_ifs with hr0 <;> omega
        · dsimp only [n]
          split_ifs with hr0
          · subst hr0
            have hm1 : m = 1 := by simpa using hr.2
            simp [hm1]
          · rw [← hcop_mod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
            exact hr.2.symm
        · dsimp only [n]
          split_ifs with hr0
          · subst hr0; exact Nat.mul_mod_left k m
          · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
    calc ((Nat.totient m : ℝ) / (m : ℝ)) * ((1 : ℝ) / (k : ℝ))
        = (Nat.totient m : ℝ) * ((1 : ℝ) / ((k * m : ℕ) : ℝ)) := by push_cast; ring
      _ = ∑ _n ∈ (Icc ((k - 1) * m + 1) (k * m)).filter (fun n ↦ Nat.Coprime n m),
            (1 : ℝ) / ((k * m : ℕ) : ℝ) := by rw [sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ n ∈ (Icc ((k - 1) * m + 1) (k * m)).filter (fun n ↦ Nat.Coprime n m),
            (1 : ℝ) / (n : ℝ) := by
          refine sum_le_sum fun n hn ↦ ?_
          have hn_mem := mem_Icc.mp (mem_filter.mp hn).1
          exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < n))
            (by exact_mod_cast hn_mem.2)
  exact (mul_le_mul_of_nonneg_left (hlog.trans hharm) (by positivity)).trans hstep

/-- Lower bound on `truncatedSelbergSum` for `badPolySieve`. -/
private lemma badPolySieve_truncatedSelbergSum_ge (m X : ℕ) (hm_even : 2 ∣ m)
    (hm_pos : 1 ≤ m) {z : ℝ} (hz : 1 ≤ z) (hUm : 2 * m ≤ ⌊Real.sqrt z⌋₊) :
    ((Nat.totient m : ℝ) / (2 * (m : ℝ)) * Real.log ((⌊Real.sqrt z⌋₊ : ℝ) / (m : ℝ))) ^ 2 ≤
      (badPolySieve m X hm_even z).truncatedSelbergSum z := by
  set s := badPolySieve m X hm_even z
  set U := ⌊Real.sqrt z⌋₊
  have hU_pos : 0 < U := by omega
  have hU_le_sqrt : (U : ℝ) ≤ Real.sqrt z := Nat.floor_le (Real.sqrt_nonneg z)
  have hU2_le : ((U * U : ℕ) : ℝ) ≤ z := by
    have h1 : (U : ℝ) ^ 2 ≤ (Real.sqrt z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hU_le_sqrt 2
    rw [Real.sq_sqrt (by linarith)] at h1
    simpa [sq] using h1
  set A := (Icc 1 U).filter fun a ↦ Squarefree a ∧ Nat.Coprime a m
  have hS1_ge : (Nat.totient m : ℝ) / (2 * (m : ℝ)) * Real.log ((U : ℝ) / (m : ℝ)) ≤
      ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
    have hcop_ge := sum_inv_coprime_ge hm_pos hUm
    have hcomp : ∑ n ∈ (Icc 1 U).filter (fun n ↦ Nat.Coprime n m), (1 : ℝ) / (n : ℝ) ≤
        (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * ∑ k ∈ Icc 1 U, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let f : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2 ^ 2
      have hsub : ((Icc 1 U).filter fun n ↦ Nat.Coprime n m) ⊆ (A ×ˢ Icc 1 U).image f := by
        intro n hn
        simp only [mem_filter, mem_Icc, mem_image, mem_product, Prod.exists] at hn ⊢
        obtain ⟨a, k, hnak, ha_sq, ha_pos, hk_pos⟩ :=
          exists_sq_mul_squarefree_of_pos (by omega : 0 < n)
        have ha_le : a ≤ U := by
          have hk1 : 1 ≤ k ^ 2 := by nlinarith
          have : a ≤ n := by rw [hnak]; nlinarith
          omega
        have hk_le : k ≤ U := by
          have : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
          have : k ≤ n := by rw [hnak]; nlinarith
          omega
        have ha_cop : Nat.Coprime a m := by
          rw [hnak] at hn; exact (Nat.coprime_mul_iff_left.mp hn.2).1
        exact ⟨a, k, ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_sq, ha_cop⟩,
          hk_pos, hk_le⟩, hnak.symm⟩
      calc ∑ n ∈ (Icc 1 U).filter (fun n ↦ Nat.Coprime n m), (1 : ℝ) / (n : ℝ)
          ≤ ∑ n ∈ (A ×ˢ Icc 1 U).image f, (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ ∑ p ∈ A ×ˢ Icc 1 U, (1 : ℝ) / (f p : ℝ) :=
            Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
        _ = ∑ p ∈ A ×ˢ Icc 1 U, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / ((p.2 : ℝ) ^ 2)) := by
            refine sum_congr rfl fun p _ ↦ ?_
            simp only [f]; push_cast; ring
    have hsq2 := sum_inv_sq_Icc_one_le_two U
    have hA_nn : 0 ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := sum_nonneg fun _ _ ↦ by positivity
    have h2 : ∑ n ∈ (Icc 1 U).filter (fun n ↦ Nat.Coprime n m), (1 : ℝ) / (n : ℝ) ≤
        2 * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) :=
      hcomp.trans (by nlinarith)
    have hhalf : (Nat.totient m : ℝ) / (2 * (m : ℝ)) * Real.log ((U : ℝ) / (m : ℝ)) =
        ((Nat.totient m : ℝ) / (m : ℝ) * Real.log ((U : ℝ) / (m : ℝ))) / 2 := by ring
    linarith
  have hG_ge : (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 ≤ s.truncatedSelbergSum z := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', s.truncatedSelbergSum_def, ← sum_filter]
    set T : Finset ℕ := s.prodPrimes.divisors.filter fun t : ℕ ↦ (t : ℝ) ≤ z
    have hmaps : ∀ p ∈ A ×ˢ A, Nat.lcm p.1 p.2 ∈ T := by
      rintro ⟨a, b⟩ hp
      simp only [A, T, mem_product, mem_filter, mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨⟨ha1, haU⟩, ha_sq, _⟩, ⟨⟨hb1, hbU⟩, hb_sq, _⟩⟩ := hp
      have hlcm_le : Nat.lcm a b ≤ U * U :=
        (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
          (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))).trans (Nat.mul_le_mul haU hbU)
      have hlcm_lez : ((Nat.lcm a b : ℕ) : ℝ) ≤ z :=
        (Nat.cast_le.mpr hlcm_le).trans hU2_le
      have hlcm_sq : Squarefree (Nat.lcm a b) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro q hq hq2
        have hlcm_pos : 0 < Nat.lcm a b := Nat.lcm_pos (by omega) (by omega)
        have hq2' : q ^ 2 ∣ Nat.lcm a b := by simpa [sq] using hq2
        have hv : 2 ≤ (Nat.lcm a b).factorization q :=
          (hq.pow_dvd_iff_le_factorization hlcm_pos.ne').mp hq2'
        rw [Nat.factorization_lcm (by omega) (by omega), Finsupp.sup_apply] at hv
        rcases le_max_iff.mp hv with hqa | hqb
        · have hdvd : q * q ∣ a := by
            simpa [sq] using (hq.pow_dvd_iff_le_factorization (by omega)).mpr hqa
          exact hq.ne_one (Nat.isUnit_iff.mp (ha_sq q hdvd))
        · have hdvd : q * q ∣ b := by
            simpa [sq] using (hq.pow_dvd_iff_le_factorization (by omega)).mpr hqb
          exact hq.ne_one (Nat.isUnit_iff.mp (hb_sq q hdvd))
      refine ⟨⟨?_, s.prodPrimes_ne_zero⟩, hlcm_lez⟩
      exact hlcm_sq.dvd_primorial.trans (primorial_dvd_primorial (Nat.le_floor hlcm_lez))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun t ht ↦ ?_
    have ht_sq : Squarefree t := s.squarefree_of_mem_divisors_prodPrimes (mem_filter.mp ht).1
    by_cases ht_cop : Nat.Coprime t m
    · have hfib_le : (∑ p ∈ (A ×ˢ A).filter (fun p ↦ Nat.lcm p.1 p.2 = t),
            (1 : ℝ) / (p.1 : ℝ) * ((1 : ℝ) / (p.2 : ℝ))) ≤
          ∑ a ∈ t.divisors, ∑ b ∈ t.divisors,
            if Nat.lcm a b = t then (1 : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
        rw [← Finset.sum_product']
        have hsub : (A ×ˢ A).filter (fun p ↦ Nat.lcm p.1 p.2 = t) ⊆
            (t.divisors ×ˢ t.divisors).filter (fun p ↦ Nat.lcm p.1 p.2 = t) := by
          rintro ⟨a, b⟩ hp
          simp only [mem_filter, mem_product, Nat.mem_divisors] at hp ⊢
          exact ⟨⟨⟨hp.2 ▸ Nat.dvd_lcm_left a b, ht_sq.ne_zero⟩,
            ⟨hp.2 ▸ Nat.dvd_lcm_right a b, ht_sq.ne_zero⟩⟩, hp.2⟩
        rw [← sum_filter]
        calc ∑ p ∈ (A ×ˢ A).filter (fun p ↦ Nat.lcm p.1 p.2 = t),
                (1 : ℝ) / (p.1 : ℝ) * ((1 : ℝ) / (p.2 : ℝ))
            = ∑ p ∈ (A ×ˢ A).filter (fun p ↦ Nat.lcm p.1 p.2 = t),
                (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) :=
              sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ p ∈ (t.divisors ×ˢ t.divisors).filter (fun p ↦ Nat.lcm p.1 p.2 = t),
                (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      refine hfib_le.trans ?_
      rw [sum_lcm_eq_inv_mul_eq_prod ht_sq, s.selbergTerms_apply,
        ← s.prod_primeFactors_nu (dvd_of_mem_divisors (mem_filter.mp ht).1),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_ndvd : ¬ p ∣ m := fun hpm ↦ by
        have hpd : p ∣ t := Nat.dvd_of_mem_primeFactors hp
        exact hp_prime.ne_one (Nat.dvd_one.mp (ht_cop ▸ Nat.dvd_gcd hpd hpm))
      have hp3 : 3 ≤ p := by
        have hne2 : p ≠ 2 := fun h2 ↦ hp_ndvd (h2 ▸ hm_even)
        have := hp_prime.two_le; omega
      have hnu_p : s.nu p = 2 / (p : ℝ) := by
        simp [s, badPolySieve, badNu_apply_of_ne_zero m hp_prime.ne_zero,
          badRho_prime m p hp_prime, hp_ndvd]
      rw [hnu_p]
      have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have h1 : (2 : ℝ) / (p : ℝ) * (1 - 2 / (p : ℝ))⁻¹ = 2 / ((p : ℝ) - 2) := by
        field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 2 ≠ 0)]
      rw [h1]
      have h2 : (2 : ℝ) / (p : ℝ) + 1 / (p : ℝ) ^ 2 = (2 * (p : ℝ) + 1) / (p : ℝ) ^ 2 := by
        field_simp [(by linarith : (p : ℝ) ≠ 0)]
      rw [h2, div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    · have hempty : (A ×ˢ A).filter (fun p ↦ Nat.lcm p.1 p.2 = t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨a, b⟩ hp heq
        simp only [A, mem_product, mem_filter] at hp
        have hcop_ab : Nat.Coprime (Nat.lcm a b) m :=
          (hp.1.2.2.mul_left hp.2.2.2).coprime_dvd_left
            (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
        exact ht_cop (heq ▸ hcop_ab)
      rw [hempty, sum_empty]
      exact (s.selbergTerms_pos (dvd_of_mem_divisors (mem_filter.mp ht).1)).le
  have hlog_nn : 0 ≤ Real.log ((U : ℝ) / (m : ℝ)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by exact_mod_cast hm_pos)]
    exact_mod_cast (by omega : m ≤ U)
  exact (pow_le_pow_left₀ (by positivity) hS1_ge 2).trans hG_ge

/-- **2D Selberg upper-bound sieve** for primes `r ≤ X` such that `m * r + 1` is also prime
(for even `m ≥ 2`). -/
theorem card_bad_primes_for_m_le {m X : ℕ} (hm_even : 2 ∣ m) (hm_pos : 1 ≤ m)
    {z : ℝ} (hz : 1 ≤ z) (hUm : 2 * m ≤ ⌊Real.sqrt z⌋₊) :
    (((Icc 1 X).filter fun r ↦ r.Prime ∧ (m * r + 1).Prime).card : ℝ) ≤
      z + (X : ℝ) /
        ((Nat.totient m : ℝ) / (2 * (m : ℝ)) * Real.log ((⌊Real.sqrt z⌋₊ : ℝ) / (m : ℝ))) ^ 2 +
      (z * (Real.log z + 1)) ^ 2 := by
  set s := badPolySieve m X hm_even z
  set S_all := (Icc 1 X).filter fun r ↦ r.Prime ∧ (m * r + 1).Prime
  set S_lo := S_all.filter fun r ↦ r ≤ ⌊z⌋₊
  set S_hi := S_all.filter fun r ↦ ⌊z⌋₊ < r
  have hsplit : S_all.card = S_lo.card + S_hi.card := by
    have hdisj : Disjoint S_lo S_hi := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hun : S_all = S_lo ∪ S_hi := by
      ext r
      simp only [S_lo, S_hi, mem_union, mem_filter]
      by_cases hr : r ≤ ⌊z⌋₊
      · simp [hr]
      · simp [hr, Nat.lt_of_not_ge hr]
    rw [hun, card_union_of_disjoint hdisj]
  have hlo_le : (S_lo.card : ℝ) ≤ z := by
    have hsub : S_lo ⊆ Icc 1 ⌊z⌋₊ := by
      intro r hr
      simp only [S_lo, S_all, mem_filter, mem_Icc] at hr ⊢
      exact ⟨hr.1.1.1, hr.2⟩
    have h1 : S_lo.card ≤ ⌊z⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
  have hhi_le : (S_hi.card : ℝ) ≤ s.siftedSum := by
    have hinj : Set.InjOn (fun r : ℕ ↦ r * (m * r + 1)) (S_hi : Set ℕ) := by
      intro a ha b hb h
      exact (badPoly_strictMono m).injOn (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
        (mem_Icc.mp (mem_filter.mp (mem_filter.mp hb).1).1).1 h
    have hsub : S_hi.image (fun r ↦ r * (m * r + 1)) ⊆
        s.support.filter fun a ↦ Nat.Coprime s.prodPrimes a := by
      intro a ha
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
      simp only [S_hi, S_all, mem_filter, mem_Icc] at hr
      obtain ⟨⟨⟨hr1, hrX⟩, hrp, hmrp⟩, hrz⟩ := hr
      refine mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, mem_Icc.mpr ⟨hr1, hrX⟩, rfl⟩, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      set q := (Nat.gcd s.prodPrimes (r * (m * r + 1))).minFac
      have hq_prime : q.Prime := Nat.minFac_prime hne1
      have hq_dvd_P : q ∣ s.prodPrimes := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hq_dvd_a : q ∣ r * (m * r + 1) := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hq_le : q ≤ ⌊z⌋₊ := (hq_prime.dvd_primorial_iff).mp hq_dvd_P
      rcases hq_prime.dvd_mul.mp hq_dvd_a with hqr | hqmr
      · have : q = r := (Nat.prime_dvd_prime_iff_eq hq_prime hrp).mp hqr
        omega
      · have : q = m * r + 1 := (Nat.prime_dvd_prime_iff_eq hq_prime hmrp).mp hqmr
        have : r < m * r + 1 := by nlinarith
        omega
    rw [BoundingSieve.siftedSum, ← sum_filter]
    have hsum_eq : (∑ a ∈ s.support.filter (fun a ↦ Nat.Coprime s.prodPrimes a), s.weights a) =
        ((s.support.filter fun a ↦ Nat.Coprime s.prodPrimes a).card : ℝ) := by
      simp [s, badPolySieve]
    rw [hsum_eq]
    exact_mod_cast (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  have hsieve := s.siftedSum_le_totalMass_div_truncatedSelbergSum_add_errSum hz
  have hG_ge := badPolySieve_truncatedSelbergSum_ge m X hm_even hm_pos hz hUm
  have herr_le := badPolySieve_errSum_le m X hm_even hz
  have hlog_pos : 0 < Real.log ((⌊Real.sqrt z⌋₊ : ℝ) / (m : ℝ)) := by
    refine Real.log_pos ?_
    rw [one_lt_div (by exact_mod_cast hm_pos)]
    have hmlt : m < ⌊Real.sqrt z⌋₊ := by
      have h1 : 1 ≤ m := hm_pos
      have h2 : 2 * m ≤ ⌊Real.sqrt z⌋₊ := hUm
      omega
    exact_mod_cast hmlt
  have htot_pos : 0 < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hdenom_pos : 0 < ((Nat.totient m : ℝ) / (2 * (m : ℝ)) *
      Real.log ((⌊Real.sqrt z⌋₊ : ℝ) / (m : ℝ))) ^ 2 := by positivity
  have hmain_le : s.totalMass / s.truncatedSelbergSum z ≤
      (X : ℝ) / ((Nat.totient m : ℝ) / (2 * (m : ℝ)) *
        Real.log ((⌊Real.sqrt z⌋₊ : ℝ) / (m : ℝ))) ^ 2 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg X) hdenom_pos hG_ge
  have hcast : (S_all.card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by exact_mod_cast hsplit
  linarith

end Selberg2D

/-! ### 4. Totient-square reciprocal sum and smooth shifted primes count -/


end Papers.arxiv_2103_05631
