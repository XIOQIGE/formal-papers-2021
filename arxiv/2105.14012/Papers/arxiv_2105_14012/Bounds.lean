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

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Papers.arxiv_2105_14012.Periods

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Decomposition and Theorem 1 Bounds A and B (`arXiv:2105.14012`, Section 2b)

Formalizes Section 2b (*Proof of bounds A and B of Theorem 1*) and Theorem 1 (Bounds A and B) of
Sankar Sitaraman, *Note on Artin's Conjecture on Primitive Roots*
(`main.tex`, `arXiv:2105.14012`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Exponential-sum representation (Equation (1)) and single-prime floor count**: expresses
   $\omega_p(m)$ via orthogonality of $p$-th roots of unity, establishes
   $\sum_{j=1}^u \omega_p(a^j - 1) = \lfloor u / f_p \rfloor$, and proves Equation (1):
   $$D(u) = \sum_{j=1}^u \omega_x(a^j - 1)
     = \sum_{\substack{p \le x \\ p \nmid a}} \frac{1}{p} \sum_{j=1}^u \sum_{k=1}^p
         \zeta_p^{k(a^j - 1)}.$$
2. **Coset period decomposition (Equation (2)) and Theorem 1, Bound A**: splits $k = p$ and
   $u = \lfloor u / f_p \rfloor f_p + u_f$, evaluates the $1 \le j \le u_f$ character sum to
   $-u_f / p$, and establishes both the explicit Mertens-sum Bound A and its $O(u \log \log x)$
   asymptotic form.
3. **Abel summation by parts (Equation (3)) and Theorem 1, Bound B**: reindexes the Fourier sum
   via `permMulOrder` ($h_m$), proves Abel summation by parts and the chord bound
   $\|\zeta_p^{-h_k} - \zeta_p^{-h_{k+1}}\| \le 2\pi f_p / p$, and establishes both the explicit
   Mertens-sum Bound B and its $O(u \log \log x)$ asymptotic form.

## Main declarations

- `sum_Icc_zetaPrime_pow_mul_eq`, `omegaPrime_eq_inv_prime_mul_sum_zetaPrime`,
  `sumOmegaPowSubOne_eq_sum_zetaPrime`, `sumOmegaPowSubOne_eq_sum_zetaPrime_primesLE`,
  `sum_Icc_omegaPrime_pow_sub_one_eq_natDiv`.
- `sum_Icc_zetaPrime_pow_sub_one_eq_neg_one_of_lt_orderOf`, `sumOmegaPowSubOne_eq_split_periods`.
- `theorem1_boundA_le_mertens`, `theorem1_boundA_isBigO`, `theorem1_boundA_uniform`.
- `abel_summation_permMulOrder`, `norm_zetaPrime_neg_permMulOrder_sub_le`,
  `theorem1_boundB_le_mertens`, `theorem1_boundB_isBigO`, `theorem1_boundB_uniform`.

## Source correspondence

- `main.tex`, Section 1 Theorem 1 (lines 88--96) and Section 2b
  (lines 155--196, 214--238).

## Formalization notes

- In `main.tex` (line 231), the chord bound
  $|\zeta_p^{-h_k} - \zeta_p^{-h_{k+1}}| \le 2\pi f_p / p$ is justified by writing
  $h_{k+1} - h_k = f_p$, whereas as integers $h_{k+1} - h_k \in \{f_p, f_p - p\}$; the chord
  bound itself holds unconditionally via $h_{k+1} - h_k \equiv f_p \pmod p$
  (`norm_zetaPrime_neg_permMulOrder_sub_le`).
-/

@[expose] public section

namespace Papers.arxiv_2105_14012

open Asymptotics Filter Finset

/-! ### 1. Orthogonality of `p`-th Roots of Unity and Equation (1) -/

/-- Orthogonality of `zetaPrime p`: `∑ k ∈ Icc 1 p, ζ_p ^ (k * m)` equals `p` if `p ∣ m` and `0`
otherwise. -/
theorem sum_Icc_zetaPrime_pow_mul_eq {p : ℕ} (hp : p.Prime) (m : ℤ) :
    ∑ k ∈ Finset.Icc 1 p, zetaPrime p ^ ((k : ℤ) * m) =
      if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  have hFact : Fact p.Prime := ⟨hp⟩
  have hprim := isPrimitiveRoot_zetaPrime hp.ne_zero
  split_ifs with hdvd
  · have hterm : ∀ k ∈ Finset.Icc 1 p, zetaPrime p ^ ((k : ℤ) * m) = 1 := fun k _ ↦ by
      rw [← zpow_zero (zetaPrime p)]
      apply zetaPrime_zpow_congr
      push_cast
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hdvd, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one]
  · have hne1 : zetaPrime p ^ m ≠ 1 := by
      intro h1
      exact hdvd (hprim.zpow_eq_one_iff_dvd m |>.mp h1)
    have hpowp : (zetaPrime p ^ m) ^ p = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zetaPrime_pow, one_zpow]
    have hbij : ∑ k ∈ Finset.Icc 1 p, zetaPrime p ^ ((k : ℤ) * m) =
        ∑ r ∈ Finset.range p, (zetaPrime p ^ m) ^ r := by
      refine Finset.sum_bij (fun k _ ↦ k % p)
        (fun k _ ↦ Finset.mem_range.mpr (Nat.mod_lt k hp.pos))
        (fun k₁ hk₁ k₂ hk₂ hmod ↦ by
          rcases Finset.mem_Icc.mp hk₁ with ⟨hk₁1, hk₁2⟩
          rcases Finset.mem_Icc.mp hk₂ with ⟨hk₂1, hk₂2⟩
          rcases eq_or_lt_of_le hk₁2 with rfl | hlt1 <;>
            rcases eq_or_lt_of_le hk₂2 with rfl | hlt2
          · rfl
          · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hmod; omega
          · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hmod; omega
          · rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod)
        (fun r hr ↦ by
          have hrlt := Finset.mem_range.mp hr
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · exact ⟨p, Finset.mem_Icc.mpr ⟨hp.pos, le_rfl⟩, Nat.mod_self p⟩
          · exact ⟨r, Finset.mem_Icc.mpr ⟨hrpos, by omega⟩, Nat.mod_eq_of_lt hrlt⟩)
        (fun k _ ↦ by
          rw [← zpow_natCast, ← zpow_mul]
          apply zetaPrime_zpow_congr
          push_cast
          ring)
    rw [hbij, geom_sum_eq hne1, hpowp, sub_self, zero_div]

/-- Character representation of `omegaPrime p m` for prime `p`. -/
theorem omegaPrime_eq_inv_prime_mul_sum_zetaPrime {p : ℕ} (hp : p.Prime) (m : ℤ) :
    (omegaPrime p m : ℂ) = (1 / (p : ℂ)) * ∑ k ∈ Finset.Icc 1 p, zetaPrime p ^ ((k : ℤ) * m) := by
  rw [sum_Icc_zetaPrime_pow_mul_eq hp m, omegaPrime_eq_ite_of_prime hp m]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  split_ifs <;> simp [hp_ne]

private lemma not_prime_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := fun hd ↦ by
  have h1 : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  have hp2 := hp.two_le; omega

/-- If `p` is prime and `p ∣ a`, then `omegaPrime p (a ^ j - 1) = 0` for all `1 ≤ j`. -/
theorem omegaPrime_pow_sub_one_eq_zero_of_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} (hpa : (p : ℤ) ∣ a)
    {j : ℕ} (hj : 1 ≤ j) : omegaPrime p (a ^ j - 1) = 0 := by
  refine omegaPrime_of_not_dvd fun hdvd ↦ not_prime_dvd_one hp ?_
  have hpaj : (p : ℤ) ∣ a ^ j := dvd_pow hpa (by omega)
  have h1 : (p : ℤ) ∣ a ^ j - (a ^ j - 1) := dvd_sub hpaj hdvd
  simpa using h1

/-- **Equation (1)** (`main.tex`, line 160):
$$D(u) = \sum_{j=1}^u \omega_x(a^j - 1)
  = \sum_{\substack{p \le x \\ p \nmid a}} \frac{1}{p} \sum_{j=1}^u \sum_{k=1}^p
      \zeta_p^{k(a^j - 1)}.$$ -/
theorem sumOmegaPowSubOne_eq_sum_zetaPrime (a : ℤ) (x : ℝ) (u : ℕ) :
    (sumOmegaPowSubOne a x u : ℂ) =
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
        (1 / (p : ℂ)) *
          ∑ j ∈ Finset.Icc 1 u, ∑ k ∈ Finset.Icc 1 p, zetaPrime p ^ ((k : ℤ) * (a ^ j - 1)) := by
  rw [sumOmegaPowSubOne_eq_sum_primesLE, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not
    (Nat.primesLE ⌊x⌋₊) (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)]
  have hzero : ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ ¬ (p : ℤ) ∣ a),
      ((∑ j ∈ Finset.Icc 1 u, omegaPrime p (a ^ j - 1) : ℕ) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Nat.cast_eq_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_le, hpa⟩
    rw [not_not] at hpa
    exact omegaPrime_pow_sub_one_eq_zero_of_dvd (Nat.prime_of_mem_primesLE hp_le) hpa
      (Finset.mem_Icc.mp hj).1
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ omegaPrime_eq_inv_prime_mul_sum_zetaPrime hp_prime _

/-- **Equation (1)** (`main.tex`, line 160) summed over all primes `p ≤ x` before filtering out
`p ∣ a` (since `p ∣ a` implies `p ∤ a^j - 1` for `j ≥ 1`, contributing `0`). -/
theorem sumOmegaPowSubOne_eq_sum_zetaPrime_primesLE (a : ℤ) (x : ℝ) (u : ℕ) :
    (sumOmegaPowSubOne a x u : ℂ) =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊,
        (1 / (p : ℂ)) *
          ∑ j ∈ Finset.Icc 1 u, ∑ k ∈ Finset.Icc 1 p, zetaPrime p ^ ((k : ℤ) * (a ^ j - 1)) := by
  rw [sumOmegaPowSubOne_eq_sum_zetaPrime, ← Finset.sum_filter_add_sum_filter_not
    (Nat.primesLE ⌊x⌋₊) (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)]
  have hzero : ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ ¬ (p : ℤ) ∣ a),
      (1 / (p : ℂ)) *
        ∑ j ∈ Finset.Icc 1 u, ∑ k ∈ Finset.Icc 1 p, zetaPrime p ^ ((k : ℤ) * (a ^ j - 1)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_le, hpa⟩
    rw [not_not] at hpa
    have hp_prime := Nat.prime_of_mem_primesLE hp_le
    have hsum_j : ∑ j ∈ Finset.Icc 1 u,
        ∑ k ∈ Finset.Icc 1 p, zetaPrime p ^ ((k : ℤ) * (a ^ j - 1)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [sum_Icc_zetaPrime_pow_mul_eq hp_prime]
      refine ite_eq_right fun hdvd ↦ False.elim (not_prime_dvd_one hp_prime ?_)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      simpa using dvd_sub (dvd_pow hpa (by omega : j ≠ 0)) hdvd
    rw [hsum_j, mul_zero]
  rw [hzero, add_zero]

/-- Single-prime floor formula (`main.tex`, line 167): for prime `p ∤ a`,
$\sum_{j=1}^u \omega_p(a^j - 1) = \lfloor u / f_p \rfloor$. -/
theorem sum_Icc_omegaPrime_pow_sub_one_eq_natDiv {p : ℕ} (hp : p.Prime) {a : ℤ}
    (hpa : ¬ (p : ℤ) ∣ a) (u : ℕ) :
    ∑ j ∈ Finset.Icc 1 u, omegaPrime p (a ^ j - 1) = u / orderOf (a : ZMod p) := by
  have hFact : Fact p.Prime := ⟨hp⟩
  set f := orderOf (a : ZMod p)
  have hf_pos : 0 < f := orderOf_pos_of_not_dvd hp hpa
  have hcard : ∑ j ∈ Finset.Icc 1 u, omegaPrime p (a ^ j - 1) =
      ((Finset.Icc 1 u).filter (fun j : ℕ ↦ f ∣ j)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [omegaPrime_eq_ite_of_prime hp]
    congr 1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_one,
      sub_eq_zero, orderOf_dvd_iff_pow_eq_one]
  rw [hcard]
  have hbij : ((Finset.Icc 1 u).filter (fun j : ℕ ↦ f ∣ j)).card = (Finset.Icc 1 (u / f)).card := by
    refine Finset.card_bij (fun j _ ↦ j / f)
      (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ hdiv ↦ ?_)
      (fun q hq ↦ ?_)
    · rcases Finset.mem_filter.mp hj with ⟨hjIcc, hdvd⟩
      rcases Finset.mem_Icc.mp hjIcc with ⟨hj1, hju⟩
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hf_pos,
        Nat.div_le_div_right hju⟩
    · have hd1 := (Finset.mem_filter.mp hj₁).2
      have hd2 := (Finset.mem_filter.mp hj₂).2
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hdiv]
    · rcases Finset.mem_Icc.mp hq with ⟨hq1, hqu⟩
      have hqf : q * f ≤ u := (Nat.le_div_iff_mul_le hf_pos).mp hqu
      refine ⟨f * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by linarith⟩,
        dvd_mul_right f q⟩, Nat.mul_div_cancel_left q hf_pos⟩
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

/-! ### 2. Coset Decomposition (Equation (2)) and Theorem 1, Bound A -/

/-- For prime `p ∤ a` and `1 ≤ j < f_p`, $\sum_{k=1}^{p-1} \zeta_p^{(a^j - 1)k} = -1$
(`main.tex`, line 188). -/
theorem sum_Icc_zetaPrime_pow_sub_one_eq_neg_one_of_lt_orderOf {p : ℕ} (hp : p.Prime)
    {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < orderOf (a : ZMod p)) :
    ∑ k ∈ Finset.Icc 1 (p - 1), zetaPrime p ^ ((k : ℤ) * (a ^ j - 1)) = -1 := by
  have hFact : Fact p.Prime := ⟨hp⟩
  have hf_pos : 0 < orderOf (a : ZMod p) := orderOf_pos_of_not_dvd hp hpa
  have hnotdvd : ¬ (p : ℤ) ∣ a ^ j - 1 := by
    intro hdvd
    have hpow1 : (a : ZMod p) ^ j = 1 := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ j - 1) p).mpr hdvd
      push_cast at h0; exact sub_eq_zero.mp h0
    exact pow_ne_one_of_lt_orderOf (by omega) (by omega) hpow1
  have hfull := sum_Icc_zetaPrime_pow_mul_eq hp (a ^ j - 1)
  rw [ite_eq_right (fun h ↦ False.elim (hnotdvd h))] at hfull
  have hp_split : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hp.two_le; omega
  have hp_notmem : p ∉ Finset.Icc 1 (p - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hp_split, Finset.sum_insert hp_notmem] at hfull
  have hp_term : zetaPrime p ^ ((p : ℤ) * (a ^ j - 1)) = 1 := by
    rw [zpow_mul, zetaPrime_zpow_p, one_zpow]
  rw [hp_term] at hfull
  linear_combination hfull

private lemma sum_Icc_zetaPrime_shift_period {p : ℕ} (hp : p.Prime) {a : ℤ}
    (hpa : ¬ (p : ℤ) ∣ a) (r₀ : ℕ) :
    ∑ r ∈ Finset.Icc 1 (orderOf (a : ZMod p)),
        ∑ k ∈ Finset.Icc 1 (p - 1), zetaPrime p ^ ((k : ℤ) * (a ^ (r₀ + r) - 1)) =
      ∑ k ∈ Finset.Icc 1 (p - 1),
        zetaPrime p ^ (-(k : ℤ)) * cyclotomicPeriod p a k := by
  have hFact : Fact p.Prime := ⟨hp⟩
  set f := orderOf (a : ZMod p)
  have hf_pos : 0 < f := orderOf_pos_of_not_dvd hp hpa
  have hnz_f : NeZero f := ⟨hf_pos.ne'⟩
  have hshift : ∑ r ∈ Finset.Icc 1 f,
      ∑ k ∈ Finset.Icc 1 (p - 1), zetaPrime p ^ ((k : ℤ) * (a ^ (r₀ + r) - 1)) =
      ∑ j ∈ Finset.Icc 1 f,
      ∑ k ∈ Finset.Icc 1 (p - 1), zetaPrime p ^ ((k : ℤ) * (a ^ j - 1)) := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hIcc_zmod : ∀ G : ℕ → ℂ, (∀ j₁ j₂, (a : ZMod p) ^ j₁ = (a : ZMod p) ^ j₂ → G j₁ = G j₂) →
        ∑ j ∈ Finset.Icc 1 f, G j = ∑ z : ZMod f, G z.val := fun G hG ↦ by
      have hbij : ∑ j ∈ Finset.Icc 1 f, G j = ∑ z : ZMod f, G (if z.val = 0 then f else z.val) :=
        (Finset.sum_bij (fun (z : ZMod f) _ ↦ if z.val = 0 then f else z.val)
          (fun z _ ↦ by
            have hlt := ZMod.val_lt z
            split_ifs with h0 <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun z₁ _ z₂ _ h ↦ by
            have h1 := ZMod.val_lt z₁; have h2 := ZMod.val_lt z₂
            split_ifs at h with h01 h02 h02
            · exact ZMod.val_injective f (h01.trans h02.symm)
            · omega
            · omega
            · exact ZMod.val_injective f h)
          (fun j hj ↦ by
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
            refine ⟨(j : ZMod f), Finset.mem_univ _, ?_⟩
            rcases eq_or_lt_of_le hj2 with rfl | hlt
            · simp
            · rw [ZMod.val_natCast_of_lt hlt, ite_eq_right]; omega)
          (fun _ _ ↦ rfl)).symm
      rw [hbij]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with h0
      · exact hG f z.val (by rw [h0, pow_zero, pow_orderOf_eq_one])
      · rfl
    have hinv : ∀ s : ℕ, ∀ j₁ j₂ : ℕ, (a : ZMod p) ^ j₁ = (a : ZMod p) ^ j₂ →
        zetaPrime p ^ ((k : ℤ) * (a ^ (s + j₁) - 1)) =
        zetaPrime p ^ ((k : ℤ) * (a ^ (s + j₂) - 1)) := fun s j₁ j₂ hj ↦ by
      apply zetaPrime_zpow_congr; push_cast; rw [pow_add, pow_add, hj]
    rw [hIcc_zmod _ (hinv r₀), hIcc_zmod _ (by simpa using hinv 0)]
    refine (Fintype.sum_equiv (Equiv.addLeft (-(r₀ : ZMod f))) _ _ fun z ↦ ?_).symm
    apply zetaPrime_zpow_congr
    push_cast
    have hcast_eq : (((r₀ + (-(r₀ : ZMod f) + z).val : ℕ) : ZMod f)) = (z.val : ZMod f) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    have hmod_eq : (r₀ + (-(r₀ : ZMod f) + z).val) % f = z.val % f :=
      (ZMod.natCast_eq_natCast_iff' _ _ f).mp hcast_eq
    have hpow_eq : (a : ZMod p) ^ (r₀ + (-(r₀ : ZMod f) + z).val) = (a : ZMod p) ^ z.val := by
      rw [← pow_mod_orderOf (a : ZMod p) (r₀ + (-(r₀ : ZMod f) + z).val),
        ← pow_mod_orderOf (a : ZMod p) z.val, hmod_eq]
    simp only [Equiv.coe_addLeft]
    rw [hpow_eq]
  rw [hshift, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cyclotomicPeriod_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← zpow_add' (Or.inl (zetaPrime_ne_zero p))]
  congr 1
  ring

/-- Inner double character sum decomposition for a prime `p ∤ a` (`main.tex`, lines 178--192). -/
theorem sum_Icc_sum_Icc_zetaPrime_eq_split {p : ℕ} (hp : p.Prime) {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a)
    {g : (ZMod p)ˣ} (hg : orderOf g = p - 1) (u : ℕ) :
    ∑ j ∈ Finset.Icc 1 u, ∑ k ∈ Finset.Icc 1 p, zetaPrime p ^ ((k : ℤ) * (a ^ j - 1)) =
      (u : ℂ) - ((u % orderOf (a : ZMod p) : ℕ) : ℂ) +
        ((u / orderOf (a : ZMod p) : ℕ) : ℂ) *
          ∑ i ∈ Finset.Icc 1 ((p - 1) / orderOf (a : ZMod p)),
            ∑ k : unitOrderSubgroup p a,
              zetaPrime p ^ (-((((k : (ZMod p)ˣ) * g ^ i : (ZMod p)ˣ) : ZMod p).val : ℤ)) *
                cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val := by
  have hnz : NeZero p := ⟨hp.ne_zero⟩
  set f := orderOf (a : ZMod p)
  have hf_pos : 0 < f := orderOf_pos_of_not_dvd hp hpa
  have hp_split : ∀ j : ℕ, ∑ k ∈ Finset.Icc 1 p, zetaPrime p ^ ((k : ℤ) * (a ^ j - 1)) =
      1 + ∑ k ∈ Finset.Icc 1 (p - 1), zetaPrime p ^ ((k : ℤ) * (a ^ j - 1)) := fun j ↦ by
    have hs : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hp.two_le; omega
    have hnm : p ∉ Finset.Icc 1 (p - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hs, Finset.sum_insert hnm]
    have hp1 : zetaPrime p ^ ((p : ℤ) * (a ^ j - 1)) = 1 := by
      rw [zpow_mul, zetaPrime_zpow_p, one_zpow]
    rw [hp1]
  simp_rw [hp_split, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one]
  set q := u / f; set r₀ := u % f
  have hdiv_mod : r₀ + q * f = u := by
    rw [mul_comm]
    exact Nat.mod_add_div u f
  have hu_split : Finset.Icc 1 u =
      Finset.Icc 1 r₀ ∪
        (Finset.range q ×ˢ Finset.Icc 1 f).image (fun br ↦ r₀ + br.1 * f + br.2) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨hj1, hju⟩
      by_cases hjr : j ≤ r₀
      · exact Or.inl ⟨hj1, hjr⟩
      · right
        have hdm := Nat.mod_add_div (j - r₀ - 1) f
        rw [mul_comm] at hdm
        refine ⟨((j - r₀ - 1) / f, (j - r₀ - 1) % f + 1), ⟨⟨?_, by omega,
          Nat.succ_le_of_lt (Nat.mod_lt _ hf_pos)⟩, by dsimp only; omega⟩⟩
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    · rintro (⟨hj1, hjr⟩ | ⟨⟨b, r⟩, ⟨⟨hb, hr1, hr2⟩, rfl⟩⟩)
      · exact ⟨hj1, by omega⟩
      · refine ⟨by omega, ?_⟩
        have hb1 : b + 1 ≤ q := hb
        have hmul : (b + 1) * f ≤ q * f := Nat.mul_le_mul_right f hb1
        nlinarith
  have hdisj : Disjoint (Finset.Icc 1 r₀)
      ((Finset.range q ×ˢ Finset.Icc 1 f).image (fun br ↦ r₀ + br.1 * f + br.2)) := by
    rw [Finset.disjoint_left]
    rintro j hj1 hj2
    rcases Finset.mem_Icc.mp hj1 with ⟨_, hjr⟩
    rcases Finset.mem_image.mp hj2 with ⟨⟨b, r⟩, hbr, rfl⟩
    have hr1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hbr).2).1
    omega
  have hinj : ∀ x ∈ Finset.range q ×ˢ Finset.Icc 1 f, ∀ y ∈ Finset.range q ×ˢ Finset.Icc 1 f,
      r₀ + x.1 * f + x.2 = r₀ + y.1 * f + y.2 → x = y := by
    rintro ⟨b₁, r₁⟩ hx ⟨b₂, r₂⟩ hy heq
    dsimp only at heq
    rcases Finset.mem_Icc.mp (Finset.mem_product.mp hx).2 with ⟨hr₁1, hr₁2⟩
    rcases Finset.mem_Icc.mp (Finset.mem_product.mp hy).2 with ⟨hr₂1, hr₂2⟩
    have hb_eq : b₁ = b₂ := by nlinarith
    subst hb_eq; exact Prod.ext rfl (by omega)
  rw [hu_split, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.sum_product]
  have hrem : ∑ j ∈ Finset.Icc 1 r₀,
      ∑ k ∈ Finset.Icc 1 (p - 1), zetaPrime p ^ ((k : ℤ) * (a ^ j - 1)) = -(r₀ : ℂ) := by
    have hlt : r₀ < f := Nat.mod_lt u hf_pos
    have hterm : ∀ j ∈ Finset.Icc 1 r₀,
        ∑ k ∈ Finset.Icc 1 (p - 1), zetaPrime p ^ ((k : ℤ) * (a ^ j - 1)) = -1 := fun j hj ↦ by
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      exact sum_Icc_zetaPrime_pow_sub_one_eq_neg_one_of_lt_orderOf hp hpa hj1 (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_neg_one]
  have hblocks : ∑ b ∈ Finset.range q, ∑ r ∈ Finset.Icc 1 f,
      ∑ k ∈ Finset.Icc 1 (p - 1), zetaPrime p ^ ((k : ℤ) * (a ^ (r₀ + b * f + r) - 1)) =
      (q : ℂ) * ∑ i ∈ Finset.Icc 1 ((p - 1) / orderOf (a : ZMod p)),
        ∑ k : unitOrderSubgroup p a,
          zetaPrime p ^ (-((((k : (ZMod p)ˣ) * g ^ i : (ZMod p)ˣ) : ZMod p).val : ℤ)) *
            cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val := by
    have hb_term : ∀ b ∈ Finset.range q, ∑ r ∈ Finset.Icc 1 f,
        ∑ k ∈ Finset.Icc 1 (p - 1), zetaPrime p ^ ((k : ℤ) * (a ^ (r₀ + b * f + r) - 1)) =
        ∑ i ∈ Finset.Icc 1 ((p - 1) / orderOf (a : ZMod p)),
          ∑ k : unitOrderSubgroup p a,
            zetaPrime p ^ (-((((k : (ZMod p)ˣ) * g ^ i : (ZMod p)ˣ) : ZMod p).val : ℤ)) *
              cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val := fun b _ ↦ by
      have hrew : ∀ r ∈ Finset.Icc 1 f,
          ∑ k ∈ Finset.Icc 1 (p - 1), zetaPrime p ^ ((k : ℤ) * (a ^ (r₀ + b * f + r) - 1)) =
          ∑ k ∈ Finset.Icc 1 (p - 1), zetaPrime p ^ ((k : ℤ) * (a ^ (r₀ + r) - 1)) := fun r _ ↦
        Finset.sum_congr rfl fun k _ ↦ by
          apply zetaPrime_zpow_congr; push_cast
          have hbf : (a : ZMod p) ^ (b * f) = 1 := by
            rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
          rw [show r₀ + b * f + r = b * f + (r₀ + r) by omega, pow_add, hbf, one_mul]
      rw [Finset.sum_congr rfl hrew, sum_Icc_zetaPrime_shift_period hp hpa r₀,
        ← cyclotomicPeriod_sum_units_eq_sum_Icc hp a,
        ← cyclotomicPeriod_coset_sum_eq_sum_units hp hpa hg]
    rw [Finset.sum_congr rfl hb_term, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrem, hblocks]
  ring

private noncomputable def splitPeriodTerm (a : ℤ) (u : ℕ) (p : ℕ) (g : (ZMod p)ˣ) : ℂ :=
  ((u / orderOf (a : ZMod p) : ℕ) : ℂ) / (p : ℂ) *
    ∑ i ∈ Finset.Icc 1 ((p - 1) / orderOf (a : ZMod p)),
      ∑ k : unitOrderSubgroup p a,
        zetaPrime p ^ (-((((k : (ZMod p)ˣ) * g ^ i : (ZMod p)ˣ) : ZMod p).val : ℤ)) *
          cyclotomicPeriod p a ((g ^ i : (ZMod p)ˣ) : ZMod p).val

/-- **Equation (2)** (`main.tex`, line 190): exact decomposition of $D(u)$ into the $k = p$ term,
the $1 \le j \le u_f$ remainder sum, and the $\lfloor u / f_p \rfloor$ coset period sums. -/
theorem sumOmegaPowSubOne_eq_split_periods (a : ℤ) (x : ℝ) (u : ℕ)
    (g : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ a → (ZMod p)ˣ)
    (hg : ∀ (p : ℕ) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ a), orderOf (g p hp hpa) = p - 1) :
    (sumOmegaPowSubOne a x u : ℂ) =
      (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a), (u : ℂ) / (p : ℂ)) -
      (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
        ((u % orderOf (a : ZMod p) : ℕ) : ℂ) / (p : ℂ)) +
      (∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
        ((u / orderOf (a : ZMod p.1) : ℕ) : ℂ) / (p.1 : ℂ) *
          ∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
            ∑ k : unitOrderSubgroup p.1 a,
              zetaPrime p.1 ^
                (-((((k : (ZMod p.1)ˣ) * g p.1
                  (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
                  (Finset.mem_filter.mp p.2).2 ^ i : (ZMod p.1)ˣ) : ZMod p.1).val : ℤ)) *
                cyclotomicPeriod p.1 a
                  ((g p.1 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
                    (Finset.mem_filter.mp p.2).2 ^ i : (ZMod p.1)ˣ) : ZMod p.1).val) := by
  change (sumOmegaPowSubOne a x u : ℂ) = _ - _ +
    ∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
      splitPeriodTerm a u p.1 (g p.1
        (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
        (Finset.mem_filter.mp p.2).2)
  rw [sumOmegaPowSubOne_eq_sum_zetaPrime, ← Finset.sum_attach
    ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a))]
  have hterm : ∀ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
      (1 / (p.1 : ℂ)) *
        ∑ j ∈ Finset.Icc 1 u, ∑ k ∈ Finset.Icc 1 p.1, zetaPrime p.1 ^ ((k : ℤ) * (a ^ j - 1)) =
      ((u : ℂ) / (p.1 : ℂ) - ((u % orderOf (a : ZMod p.1) : ℕ) : ℂ) / (p.1 : ℂ)) +
        splitPeriodTerm a u p.1 (g p.1
          (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
          (Finset.mem_filter.mp p.2).2) := fun p _ ↦ by
    have hp := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1
    have hpa := (Finset.mem_filter.mp p.2).2
    dsimp only [splitPeriodTerm]
    rw [sum_Icc_sum_Icc_zetaPrime_eq_split hp hpa (hg p.1 hp hpa) u]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_attach ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)),
    ← Finset.sum_attach ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a))]

private lemma mertensSecondSum_isBigO_log_log :
    EulerProduct.mertensSecondSum =O[Filter.atTop] (fun x : ℝ ↦ Real.log (Real.log x)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨|EulerProduct.meisselMertensConstant| + 16, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hx2 : 2 ≤ x := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    have h2 : Real.exp 1 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr he1.le
    linarith
  have hlogx : 1 ≤ Real.log x := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp (Real.exp 1)) := Real.log_le_log (Real.exp_pos 1)
          (Real.exp_le_exp.mpr he1.le)
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx
  have hloglog : 1 ≤ Real.log (Real.log x) := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log x) := Real.log_le_log (Real.exp_pos 1)
          (by calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
              _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx)
  have hbound := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx2
  rw [abs_le] at hbound
  have h15 : 15 / Real.log x ≤ 15 := div_le_self (by norm_num) hlogx
  have hnn : 0 ≤ EulerProduct.mertensSecondSum x := EulerProduct.mertensSecondSum_nonneg x
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by linarith)]
  have hle1 : EulerProduct.mertensSecondSum x ≤
      Real.log (Real.log x) + EulerProduct.meisselMertensConstant + 15 := by linarith [hbound.2]
  have hle2 : EulerProduct.meisselMertensConstant ≤ |EulerProduct.meisselMertensConstant| :=
    le_abs_self _
  have habs_nn : 0 ≤ |EulerProduct.meisselMertensConstant| := abs_nonneg _
  nlinarith

private lemma sumOmegaPowSubOne_le_mertens_add_re (a : ℤ) (x : ℝ) (u : ℕ)
    (g : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ a → (ZMod p)ˣ)
    (hg : ∀ (p : ℕ) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ a), orderOf (g p hp hpa) = p - 1) :
    (sumOmegaPowSubOne a x u : ℝ) ≤
      (u : ℝ) * EulerProduct.mertensSecondSum x +
        (∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
          splitPeriodTerm a u p.1 (g p.1
            (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
            (Finset.mem_filter.mp p.2).2)).re := by
  have hsplit := congrArg Complex.re (sumOmegaPowSubOne_eq_split_periods a x u g hg)
  rw [Complex.natCast_re, Complex.add_re, Complex.sub_re] at hsplit
  have h1 : (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
      (u : ℂ) / (p : ℂ)).re ≤ (u : ℝ) * EulerProduct.mertensSecondSum x := by
    rw [Complex.re_sum, EulerProduct.mertensSecondSum_eq, Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦ by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
      simp [Complex.natCast_re, div_nonneg]).trans_eq ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hre : ((u : ℂ) / (p : ℂ)).re = (u : ℝ) / (p : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [hre, mul_one_div]
  have h2 : 0 ≤ (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
      ((u % orderOf (a : ZMod p) : ℕ) : ℂ) / (p : ℂ)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    have hre : (((u % orderOf (a : ZMod p) : ℕ) : ℂ) / (p : ℂ)).re =
        ((u % orderOf (a : ZMod p) : ℕ) : ℝ) / (p : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [hre]; positivity
  change _ = _ - _ + (∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
    splitPeriodTerm a u p.1 (g p.1
      (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
      (Finset.mem_filter.mp p.2).2)).re at hsplit
  linarith

/-- **Theorem 1, Bound A (explicit finite-`x` form)** (`main.tex`, lines 90, 195):
$$D(u) \le u \sum_{p \le x} \frac{1}{p}
  + u \sum_{\substack{p \le x \\ p \nmid a}} \frac{\sum_{i=1}^{e_p} |\eta_{i,p}|}{p}.$$ -/
theorem theorem1_boundA_le_mertens (a : ℤ) (x : ℝ) (u : ℕ)
    (g : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ a → (ZMod p)ˣ)
    (hg : ∀ (p : ℕ) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ a), orderOf (g p hp hpa) = p - 1) :
    (sumOmegaPowSubOne a x u : ℝ) ≤
      (u : ℝ) * EulerProduct.mertensSecondSum x +
        (u : ℝ) * ∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
          (∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
            ‖cyclotomicPeriod p.1 a
              ((g p.1 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
                (Finset.mem_filter.mp p.2).2 ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖) /
            (p.1 : ℝ) := by
  refine (sumOmegaPowSubOne_le_mertens_add_re a x u g hg).trans (add_le_add le_rfl ?_)
  have h3 : (∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
      splitPeriodTerm a u p.1 (g p.1
        (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
        (Finset.mem_filter.mp p.2).2)).re ≤
      (u : ℝ) * ∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
        (∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
          ‖cyclotomicPeriod p.1 a
            ((g p.1 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
              (Finset.mem_filter.mp p.2).2 ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖) /
          (p.1 : ℝ) := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hp := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1
    have hpa := (Finset.mem_filter.mp p.2).2
    dsimp only [splitPeriodTerm]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hinner : ‖∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
        ∑ k : unitOrderSubgroup p.1 a,
          zetaPrime p.1 ^
            (-((((k : (ZMod p.1)ˣ) * g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val : ℤ)) *
            cyclotomicPeriod p.1 a
              ((g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖ ≤
        (orderOf (a : ZMod p.1) : ℝ) *
          ∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
            ‖cyclotomicPeriod p.1 a ((g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_
      have hterm : ∀ k : unitOrderSubgroup p.1 a,
          ‖zetaPrime p.1 ^
              (-((((k : (ZMod p.1)ˣ) * g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val : ℤ)) *
            cyclotomicPeriod p.1 a ((g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖ =
          ‖cyclotomicPeriod p.1 a ((g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖ := fun k ↦ by
        rw [norm_mul, norm_zpow, norm_zetaPrime, one_zpow, one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        natCard_unitOrderSubgroup hp hpa, nsmul_eq_mul]
      exact le_rfl
    have hdiv_le : ((u / orderOf (a : ZMod p.1) : ℕ) : ℝ) * (orderOf (a : ZMod p.1) : ℝ) ≤
        (u : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self u (orderOf (a : ZMod p.1))
    calc
      ((u / orderOf (a : ZMod p.1) : ℕ) : ℝ) / (p.1 : ℝ) *
          ‖∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
            ∑ k : unitOrderSubgroup p.1 a,
              zetaPrime p.1 ^
                (-((((k : (ZMod p.1)ˣ) * g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val : ℤ)) *
                cyclotomicPeriod p.1 a ((g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖
          ≤ ((u / orderOf (a : ZMod p.1) : ℕ) : ℝ) / (p.1 : ℝ) *
              ((orderOf (a : ZMod p.1) : ℝ) *
                ∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
                  ‖cyclotomicPeriod p.1 a ((g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (((u / orderOf (a : ZMod p.1) : ℕ) : ℝ) * (orderOf (a : ZMod p.1) : ℝ)) *
            ((∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
              ‖cyclotomicPeriod p.1 a ((g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖) /
              (p.1 : ℝ)) := by ring
      _ ≤ (u : ℝ) * ((∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
              ‖cyclotomicPeriod p.1 a ((g p.1 hp hpa ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖) /
              (p.1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
  linarith

/-- **Theorem 1, Bound A (asymptotic $O(u \log \log x)$ form)** (`main.tex`, line 90):
for any family $u : \mathbb{R} \to \mathbb{N}$ (in particular $1 \le u(x) \le x$), the excess of
$D(u(x))$ over $u(x) \sum_{p \le x, p \nmid a} \frac{1}{p} \sum_{i=1}^{e_p} |\eta_{i,p}|$ has
positive part bounded by $O(u(x) \log \log x)$ as $x \to \infty$. -/
theorem theorem1_boundA_isBigO (a : ℤ) (u : ℝ → ℕ)
    (g : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ a → (ZMod p)ˣ)
    (hg : ∀ (p : ℕ) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ a), orderOf (g p hp hpa) = p - 1) :
    (fun x : ℝ ↦ max 0 ((sumOmegaPowSubOne a x (u x) : ℝ) -
      (u x : ℝ) * ∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
        (∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
          ‖cyclotomicPeriod p.1 a
            ((g p.1 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
              (Finset.mem_filter.mp p.2).2 ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖) /
          (p.1 : ℝ))) =O[Filter.atTop]
      (fun x : ℝ ↦ (u x : ℝ) * Real.log (Real.log x)) := by
  have hle : (fun x : ℝ ↦ max 0 ((sumOmegaPowSubOne a x (u x) : ℝ) -
      (u x : ℝ) * ∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
        (∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
          ‖cyclotomicPeriod p.1 a
            ((g p.1 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
              (Finset.mem_filter.mp p.2).2 ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖) /
          (p.1 : ℝ))) =O[Filter.atTop]
      (fun x : ℝ ↦ (u x : ℝ) * EulerProduct.mertensSecondSum x) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun x ↦ ?_⟩
    rw [Real.norm_of_nonneg (le_max_left _ _),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (EulerProduct.mertensSecondSum_nonneg x)),
      one_mul, max_le_iff]
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (EulerProduct.mertensSecondSum_nonneg x), ?_⟩
    linarith [theorem1_boundA_le_mertens a x (u x) g hg]
  refine hle.trans ?_
  have hid : (fun x : ℝ ↦ (u x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ (u x : ℝ)) :=
    Asymptotics.isBigO_refl _ _
  exact hid.mul mertensSecondSum_isBigO_log_log

/-- **Theorem 1, Bound A (uniform-in-`u` form)** (`main.tex`, lines 88--90): there is an
absolute constant `C > 0` such that for all sufficiently large `x` and every `u : ℕ`,
$D(u) \le C u \log \log x + u \sum_{p \le x, p \nmid a} \frac{1}{p} \sum_{i=1}^{e_p}
|\eta_{i,p}|$. -/
theorem theorem1_boundA_uniform (a : ℤ)
    (g : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ a → (ZMod p)ˣ)
    (hg : ∀ (p : ℕ) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ a), orderOf (g p hp hpa) = p - 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in Filter.atTop, ∀ u : ℕ,
      (sumOmegaPowSubOne a x u : ℝ) ≤
        C * (u : ℝ) * Real.log (Real.log x) +
          (u : ℝ) * ∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
            (∑ i ∈ Finset.Icc 1 ((p.1 - 1) / orderOf (a : ZMod p.1)),
              ‖cyclotomicPeriod p.1 a
                ((g p.1 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
                  (Finset.mem_filter.mp p.2).2 ^ i : (ZMod p.1)ˣ) : ZMod p.1).val‖) /
              (p.1 : ℝ) := by
  obtain ⟨c, hc_ev⟩ := mertensSecondSum_isBigO_log_log.bound
  set C := max c 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hc_ev, Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx hx_exp
  intro u
  have hloglog_nn : 0 ≤ Real.log (Real.log x) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).le
    have hlog1 : Real.exp 1 ≤ Real.log x := by
      calc
        Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx_exp
    exact Real.log_nonneg (he1.trans hlog1)
  rw [Real.norm_of_nonneg (EulerProduct.mertensSecondSum_nonneg x),
    Real.norm_of_nonneg hloglog_nn] at hx
  have hxC : EulerProduct.mertensSecondSum x ≤ C * Real.log (Real.log x) :=
    hx.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) hloglog_nn)
  have hle := theorem1_boundA_le_mertens a x u g hg
  have hmul : (u : ℝ) * EulerProduct.mertensSecondSum x ≤
      C * (u : ℝ) * Real.log (Real.log x) := by
    calc
      (u : ℝ) * EulerProduct.mertensSecondSum x
          ≤ (u : ℝ) * (C * Real.log (Real.log x)) :=
            mul_le_mul_of_nonneg_left hxC (Nat.cast_nonneg u)
      _ = C * (u : ℝ) * Real.log (Real.log x) := by ring
  linarith

/-! ### 3. Abel Summation by Parts (Equation (3)), Chord Bound, and Theorem 1, Bound B -/

private lemma abel_summation_Icc {M : Type*} [Ring M] (b c : ℕ → M) :
    ∀ n : ℕ, 1 ≤ n →
      ∑ m ∈ Finset.Icc 1 n, b m * c m =
        (∑ m ∈ Finset.Icc 1 n, b m) * c n +
          ∑ k ∈ Finset.Icc 1 (n - 1), (∑ m ∈ Finset.Icc 1 k, b m) * (c k - c (k + 1)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have hIcc1 : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm1 : d + 1 ∉ Finset.Icc 1 d := by simp only [Finset.mem_Icc]; omega
    have hIcc2 : Finset.Icc 1 (d + 1 - 1) = insert d (Finset.Icc 1 (d - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm2 : d ∉ Finset.Icc 1 (d - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc1, Finset.sum_insert hnm1, Finset.sum_insert hnm1, hIcc2, Finset.sum_insert hnm2, ih]
    noncomm_ring

/-- **Equation (3)** (`main.tex`, line 228): Abel summation by parts along `permMulOrder p a`. -/
theorem abel_summation_permMulOrder {p : ℕ} (hp : p.Prime) (a : ℤ) :
    ∑ m ∈ Finset.Icc 1 (p - 1),
        zetaPrime p ^ (-(permMulOrder p a m : ℤ)) * cyclotomicPeriod p a (permMulOrder p a m) =
      (∑ m ∈ Finset.Icc 1 (p - 1), cyclotomicPeriod p a (permMulOrder p a m)) *
          zetaPrime p ^ (-(permMulOrder p a (p - 1) : ℤ)) +
        ∑ k ∈ Finset.Icc 1 (p - 2),
          (∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p a (permMulOrder p a m)) *
            (zetaPrime p ^ (-(permMulOrder p a k : ℤ)) -
              zetaPrime p ^ (-(permMulOrder p a (k + 1) : ℤ))) := by
  have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hcomm : ∑ m ∈ Finset.Icc 1 (p - 1),
      zetaPrime p ^ (-(permMulOrder p a m : ℤ)) * cyclotomicPeriod p a (permMulOrder p a m) =
      ∑ m ∈ Finset.Icc 1 (p - 1),
        cyclotomicPeriod p a (permMulOrder p a m) * zetaPrime p ^ (-(permMulOrder p a m : ℤ)) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, abel_summation_Icc (fun m ↦ cyclotomicPeriod p a (permMulOrder p a m))
    (fun m ↦ zetaPrime p ^ (-(permMulOrder p a m : ℤ))) (p - 1) hp1]
  congr 2

/-- Unit-circle chord bound (`main.tex`, line 231): for prime `p` and any `k : ℕ`,
$\|\zeta_p^{-h_k} - \zeta_p^{-h_{k+1}}\| \le 2 \pi f_p / p$. -/
theorem norm_zetaPrime_neg_permMulOrder_sub_le {p : ℕ} (hp : p.Prime) (a : ℤ) (k : ℕ) :
    ‖zetaPrime p ^ (-(permMulOrder p a k : ℤ)) -
        zetaPrime p ^ (-(permMulOrder p a (k + 1) : ℤ))‖ ≤
      2 * Real.pi * (orderOf (a : ZMod p) : ℝ) / (p : ℝ) := by
  have hnz : NeZero p := ⟨hp.ne_zero⟩
  have hne0 := zetaPrime_ne_zero p
  have hdiff : zetaPrime p ^ (-(permMulOrder p a k : ℤ)) -
      zetaPrime p ^ (-(permMulOrder p a (k + 1) : ℤ)) =
      zetaPrime p ^ (-(permMulOrder p a (k + 1) : ℤ)) *
        (zetaPrime p ^ (orderOf (a : ZMod p) : ℤ) - 1) := by
    rw [mul_sub, mul_one, ← zpow_add' (Or.inl hne0)]
    congr 1
    apply zetaPrime_zpow_congr
    push_cast
    rw [permMulOrder_natCast_eq, permMulOrder_natCast_eq]
    push_cast
    ring
  rw [hdiff, norm_mul, norm_zpow, norm_zetaPrime, one_zpow, one_mul]
  set θ : ℝ := Real.pi * (orderOf (a : ZMod p) : ℝ) / (p : ℝ)
  have hexp_eq : zetaPrime p ^ (orderOf (a : ZMod p) : ℤ) - 1 =
      2 * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) * (Real.sin θ : ℂ) := by
    rw [zetaPrime_zpow_eq_exp,
      show (2 : ℂ) * Real.pi * Complex.I * (orderOf (a : ZMod p) : ℤ) / p =
        ((2 * θ : ℝ) : ℂ) * Complex.I by dsimp [θ]; push_cast; ring,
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
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  calc
    2 * |Real.sin θ| ≤ 2 * |θ| := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by norm_num)
    _ = 2 * θ := by rw [abs_of_nonneg hθ_nn]
    _ = 2 * Real.pi * (orderOf (a : ZMod p) : ℝ) / (p : ℝ) := by dsimp [θ]; ring

/-- **Theorem 1, Bound B (explicit finite-`x` form)** (`main.tex`, lines 93, 237):
$$D(u) \le 2 u \sum_{p \le x} \frac{1}{p}
  + 2 \pi u \sum_{\substack{p \le x \\ p \nmid a}}
      \frac{\sum_{k=1}^{p-2} \left|\sum_{m=1}^k \eta_{h_m, p}\right|}{p^2}.$$ -/
theorem theorem1_boundB_le_mertens (a : ℤ) (x : ℝ) (u : ℕ) :
    (sumOmegaPowSubOne a x u : ℝ) ≤
      2 * (u : ℝ) * EulerProduct.mertensSecondSum x +
        2 * Real.pi * (u : ℝ) *
          ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
            (∑ k ∈ Finset.Icc 1 (p - 2),
              ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p a (permMulOrder p a m)‖) /
              ((p : ℝ) ^ 2) := by
  let g : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ a → (ZMod p)ˣ :=
    fun p hp hpa ↦ Classical.choose (exists_primitiveRoot_pow_eq hp hpa)
  have hg : ∀ (p : ℕ) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ a), orderOf (g p hp hpa) = p - 1 :=
    fun p hp hpa ↦ (Classical.choose_spec (exists_primitiveRoot_pow_eq hp hpa)).1
  refine (sumOmegaPowSubOne_le_mertens_add_re a x u g hg).trans ?_
  have hmert_sub : ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
      (u : ℝ) / (p : ℝ) ≤ (u : ℝ) * EulerProduct.mertensSecondSum x := by
    rw [EulerProduct.mertensSecondSum_eq, Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦ by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
      positivity).trans_eq ?_
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_one_div _ _).symm
  have h3 : (∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
      splitPeriodTerm a u p.1 (g p.1
        (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
        (Finset.mem_filter.mp p.2).2)).re ≤
      (u : ℝ) * EulerProduct.mertensSecondSum x +
        2 * Real.pi * (u : ℝ) *
          ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
            (∑ k ∈ Finset.Icc 1 (p - 2),
              ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p a (permMulOrder p a m)‖) /
              ((p : ℝ) ^ 2) := by
    rw [Complex.re_sum, ← Finset.sum_attach
      ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a))]
    calc
      ∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
          (splitPeriodTerm a u p.1 (g p.1
            (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)
            (Finset.mem_filter.mp p.2).2)).re
          ≤ ∑ p ∈ ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).attach,
              ((u : ℝ) / (p.1 : ℝ) +
                2 * Real.pi * (u : ℝ) *
                  ((∑ k ∈ Finset.Icc 1 (p.1 - 2),
                    ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p.1 a (permMulOrder p.1 a m)‖) /
                    ((p.1 : ℝ) ^ 2))) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hp := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1
            have hpa := (Finset.mem_filter.mp p.2).2
            have hnz : NeZero p.1 := ⟨hp.ne_zero⟩
            dsimp only [splitPeriodTerm]
            refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
              cyclotomicPeriod_coset_sum_eq_sum_units hp hpa (hg p.1 hp hpa),
              cyclotomicPeriod_sum_units_eq_sum_Icc hp a,
              cyclotomicPeriod_sum_Icc_eq_permMulOrder hp hpa,
              abel_summation_permMulOrder hp a]
            have hsum_all : ∑ m ∈ Finset.Icc 1 (p.1 - 1),
                cyclotomicPeriod p.1 a (permMulOrder p.1 a m) = -(orderOf (a : ZMod p.1) : ℂ) := by
              have hbij := permMulOrder_bijOn hp hpa
              have hre : ∑ m ∈ Finset.Icc 1 (p.1 - 1),
                  cyclotomicPeriod p.1 a (permMulOrder p.1 a m) =
                  ∑ m ∈ Finset.Icc 1 (p.1 - 1), cyclotomicPeriod p.1 a m :=
                Finset.sum_bij (fun m _ ↦ permMulOrder p.1 a m)
                  (fun _ hm ↦ hbij.mapsTo hm) (fun _ hm₁ _ hm₂ h ↦ hbij.injOn hm₁ hm₂ h)
                  (fun _ hy ↦ by obtain ⟨m, hm, rfl⟩ := hbij.surjOn hy; exact ⟨m, hm, rfl⟩)
                  (fun _ _ ↦ rfl)
              rw [hre, sum_Icc_pred_cyclotomicPeriod_eq hp hpa]
            rw [hsum_all]
            have habs : ‖-(orderOf (a : ZMod p.1) : ℂ) *
                  zetaPrime p.1 ^ (-(permMulOrder p.1 a (p.1 - 1) : ℤ)) +
                ∑ k ∈ Finset.Icc 1 (p.1 - 2),
                  (∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p.1 a (permMulOrder p.1 a m)) *
                    (zetaPrime p.1 ^ (-(permMulOrder p.1 a k : ℤ)) -
                      zetaPrime p.1 ^ (-(permMulOrder p.1 a (k + 1) : ℤ)))‖ ≤
                (orderOf (a : ZMod p.1) : ℝ) +
                  (∑ k ∈ Finset.Icc 1 (p.1 - 2),
                    ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p.1 a (permMulOrder p.1 a m)‖) *
                    (2 * Real.pi * (orderOf (a : ZMod p.1) : ℝ) / (p.1 : ℝ)) := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul, norm_neg, Complex.norm_natCast, norm_zpow, norm_zetaPrime, one_zpow,
                  mul_one]
              · refine (norm_sum_le _ _).trans ?_
                rw [Finset.sum_mul]
                refine Finset.sum_le_sum fun k _ ↦ ?_
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (norm_zetaPrime_neg_permMulOrder_sub_le hp a k)
                  (norm_nonneg _)
            have hdiv_le : ((u / orderOf (a : ZMod p.1) : ℕ) : ℝ) * (orderOf (a : ZMod p.1) : ℝ) ≤
                (u : ℝ) := by
              exact_mod_cast Nat.div_mul_le_self u (orderOf (a : ZMod p.1))
            calc
              ((u / orderOf (a : ZMod p.1) : ℕ) : ℝ) / (p.1 : ℝ) *
                  ‖-(orderOf (a : ZMod p.1) : ℂ) *
                    zetaPrime p.1 ^ (-(permMulOrder p.1 a (p.1 - 1) : ℤ)) +
                  ∑ k ∈ Finset.Icc 1 (p.1 - 2),
                    (∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p.1 a (permMulOrder p.1 a m)) *
                      (zetaPrime p.1 ^ (-(permMulOrder p.1 a k : ℤ)) -
                        zetaPrime p.1 ^ (-(permMulOrder p.1 a (k + 1) : ℤ)))‖
                  ≤ ((u / orderOf (a : ZMod p.1) : ℕ) : ℝ) / (p.1 : ℝ) *
                      ((orderOf (a : ZMod p.1) : ℝ) +
                        (∑ k ∈ Finset.Icc 1 (p.1 - 2),
                          ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p.1 a (permMulOrder p.1 a m)‖) *
                          (2 * Real.pi * (orderOf (a : ZMod p.1) : ℝ) / (p.1 : ℝ))) :=
                    mul_le_mul_of_nonneg_left habs (by positivity)
              _ = (((u / orderOf (a : ZMod p.1) : ℕ) : ℝ) * (orderOf (a : ZMod p.1) : ℝ)) /
                    (p.1 : ℝ) +
                    2 * Real.pi *
                      (((u / orderOf (a : ZMod p.1) : ℕ) : ℝ) * (orderOf (a : ZMod p.1) : ℝ)) *
                      ((∑ k ∈ Finset.Icc 1 (p.1 - 2),
                        ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p.1 a (permMulOrder p.1 a m)‖) /
                        ((p.1 : ℝ) ^ 2)) := by ring
              _ ≤ (u : ℝ) / (p.1 : ℝ) +
                    2 * Real.pi * (u : ℝ) *
                      ((∑ k ∈ Finset.Icc 1 (p.1 - 2),
                        ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p.1 a (permMulOrder p.1 a m)‖) /
                        ((p.1 : ℝ) ^ 2)) := by
                    refine add_le_add (div_le_div_of_nonneg_right hdiv_le (by positivity)) ?_
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) (by positivity)
      _ ≤ (u : ℝ) * EulerProduct.mertensSecondSum x +
            2 * Real.pi * (u : ℝ) *
              ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
                (∑ k ∈ Finset.Icc 1 (p - 2),
                  ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p a (permMulOrder p a m)‖) /
                  ((p : ℝ) ^ 2) := by
            rw [Finset.sum_attach ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a))
              (fun p ↦ (u : ℝ) / (p : ℝ) + 2 * Real.pi * (u : ℝ) *
                ((∑ k ∈ Finset.Icc 1 (p - 2),
                  ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p a (permMulOrder p a m)‖) /
                  ((p : ℝ) ^ 2))),
              Finset.sum_add_distrib, ← Finset.mul_sum]
            exact add_le_add hmert_sub le_rfl
    rw [Finset.sum_attach ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a))
      (fun p ↦ (∑ k ∈ Finset.Icc 1 (p - 2),
        ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p a (permMulOrder p a m)‖) / ((p : ℝ) ^ 2))]
  linarith

/-- **Theorem 1, Bound B (asymptotic $O(u \log \log x)$ form)** (`main.tex`, line 93):
for any family $u : \mathbb{R} \to \mathbb{N}$ (in particular $1 \le u(x) \le x$), the excess of
$D(u(x))$ over $2 \pi u(x) \sum_{p \le x, p \nmid a} \frac{1}{p^2} \sum_{k=1}^{p-2}
\left|\sum_{m=1}^k \eta_{h_m, p}\right|$ has positive part bounded by $O(u(x) \log \log x)$ as
$x \to \infty$. -/
theorem theorem1_boundB_isBigO (a : ℤ) (u : ℝ → ℕ) :
    (fun x : ℝ ↦ max 0 ((sumOmegaPowSubOne a x (u x) : ℝ) -
      2 * Real.pi * (u x : ℝ) *
        ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
          (∑ k ∈ Finset.Icc 1 (p - 2),
            ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p a (permMulOrder p a m)‖) /
            ((p : ℝ) ^ 2))) =O[Filter.atTop]
      (fun x : ℝ ↦ (u x : ℝ) * Real.log (Real.log x)) := by
  have hle : (fun x : ℝ ↦ max 0 ((sumOmegaPowSubOne a x (u x) : ℝ) -
      2 * Real.pi * (u x : ℝ) *
        ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
          (∑ k ∈ Finset.Icc 1 (p - 2),
            ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p a (permMulOrder p a m)‖) /
            ((p : ℝ) ^ 2))) =O[Filter.atTop]
      (fun x : ℝ ↦ 2 * ((u x : ℝ) * EulerProduct.mertensSecondSum x)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun x ↦ ?_⟩
    rw [Real.norm_of_nonneg (le_max_left _ _),
      Real.norm_of_nonneg (by have := EulerProduct.mertensSecondSum_nonneg x; positivity),
      one_mul, max_le_iff]
    refine ⟨by have := EulerProduct.mertensSecondSum_nonneg x; positivity, ?_⟩
    linarith [theorem1_boundB_le_mertens a x (u x)]
  refine hle.trans (Asymptotics.IsBigO.const_mul_left ?_ 2)
  exact (Asymptotics.isBigO_refl (fun x : ℝ ↦ (u x : ℝ)) Filter.atTop).mul
    mertensSecondSum_isBigO_log_log

/-- **Theorem 1, Bound B (uniform-in-`u` form)** (`main.tex`, lines 88, 93): there is an
absolute constant `C > 0` such that for all sufficiently large `x` and every `u : ℕ`,
$D(u) \le C u \log \log x + 2\pi u \sum_{p \le x, p \nmid a} \frac{1}{p^2} \sum_{k=1}^{p-2}
\left|\sum_{m=1}^k \eta_{h_m, p}\right|$. -/
theorem theorem1_boundB_uniform (a : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in Filter.atTop, ∀ u : ℕ,
      (sumOmegaPowSubOne a x u : ℝ) ≤
        C * (u : ℝ) * Real.log (Real.log x) +
          2 * Real.pi * (u : ℝ) *
            ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
              (∑ k ∈ Finset.Icc 1 (p - 2),
                ‖∑ m ∈ Finset.Icc 1 k, cyclotomicPeriod p a (permMulOrder p a m)‖) /
                ((p : ℝ) ^ 2) := by
  obtain ⟨c, hc_ev⟩ := mertensSecondSum_isBigO_log_log.bound
  set C := max c 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hc_ev, Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx hx_exp
  intro u
  have hloglog_nn : 0 ≤ Real.log (Real.log x) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).le
    have hlog1 : Real.exp 1 ≤ Real.log x := by
      calc
        Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx_exp
    exact Real.log_nonneg (he1.trans hlog1)
  rw [Real.norm_of_nonneg (EulerProduct.mertensSecondSum_nonneg x),
    Real.norm_of_nonneg hloglog_nn] at hx
  have hxC : EulerProduct.mertensSecondSum x ≤ C * Real.log (Real.log x) :=
    hx.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) hloglog_nn)
  have hle := theorem1_boundB_le_mertens a x u
  have hmul : 2 * (u : ℝ) * EulerProduct.mertensSecondSum x ≤
      2 * C * (u : ℝ) * Real.log (Real.log x) := by
    calc
      2 * (u : ℝ) * EulerProduct.mertensSecondSum x
          ≤ 2 * (u : ℝ) * (C * Real.log (Real.log x)) :=
            mul_le_mul_of_nonneg_left hxC (by positivity)
      _ = 2 * C * (u : ℝ) * Real.log (Real.log x) := by ring
  linarith

end Papers.arxiv_2105_14012
