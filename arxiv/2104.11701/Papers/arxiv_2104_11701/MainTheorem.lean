module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marc Deshouillers, Mehdi Hassani,
   Mohammad Nasiri-Zare, "On a question of Luca and Schinzel over Segal-Piatetski-Shapiro
   sequences", arXiv:2104.11701, https://arxiv.org/abs/2104.11701, DOI:
   https://doi.org/10.1007/s11139-022-00684-z. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2104_11701.LinearApprox
import Papers.arxiv_2104_11701.PolynomialDensity
import Papers.arxiv_2104_11701.TaylorFloor

/-!
# Modulo-$1$ Density of Partial Sums of $\varphi(\lfloor m^c \rfloor) / \lfloor m^c \rfloor$

This module formalizes Section 4, Equation (13),
Equation (14), and Theorem 2 of Deshouillers, Hassani, and
Nasiri-Zare (`main.tex`) under standard Lean axioms, proving that
for every real number $c > 1$, the sequence of partial sums
$$\left(\sum_{m \le n} \frac{\varphi(\lfloor m^c \rfloor)}{\lfloor m^c \rfloor}\right)_{n \ge 1}$$
is dense modulo $1$.

For non-integer $c > 1$ (Segal--Piatetski-Shapiro sequences), the proof constructs for every
$H \ge 21$ pairwise disjoint finite sets of primes $\mathcal{P}_1, \dots, \mathcal{P}_H$ exceeding
$H$ with $2 / H \le (\varphi(h) / h)(\varphi(P_h) / P_h) \le 3 / H$, solves a Chinese Remainder
Theorem congruence system modulo $R = H! \prod_{H < p \le L} p$ for a sufficiently large prime $L$,
applies local linear approximation (`exists_le_rpow_forall_Icc_floor_add_rpow_modEq`) to locate
$m \le R^{\beta(c)}$ with $\lfloor (m + h)^c \rfloor \equiv r + h \pmod{R}$, and bounds the
remaining large prime factors $p > L$ via Chebyshev's $\vartheta(L)$ upper bound and Mertens'
product estimate (`exists_prod_primeFactors_ge_log_rpow_ge`). For integer $c = k \ge 2$, the
result specializes Theorem 1 (`dense_addCircle_sum_totient_div_eval_poly`) to $G(X) = X^k$.

## Main declarations

- `Papers.arxiv_2104_11701.exists_block_totient_div_floor_rpow`: fundamental block estimate
  (Equation (13)) producing $m \ge 1$ with
  $1 / H \le \varphi(\lfloor (m + h)^c \rfloor) / \lfloor (m + h)^c \rfloor \le 3 / H$ for all
  $1 \le h \le H$.
- `Papers.arxiv_2104_11701.dense_addCircle_sum_totient_div_floor_rpow`: **Theorem 2**:
  density of $\bigl(\sum_{m=1}^n \varphi(\lfloor m^c \rfloor) /
  \lfloor m^c \rfloor \bmod 1\bigr)_{n \ge 1}$ in `UnitAddCircle` for every real $c > 1$.
- `Papers.arxiv_2104_11701.subset_closure_fract_sum_totient_div_floor_rpow`: fractional-part
  closure formulation $[0, 1) \subseteq \overline{\{\{\sum_{m=1}^n \varphi(\lfloor m^c \rfloor) /
  \lfloor m^c \rfloor\} : n \ge 1\}}$.
- `Papers.arxiv_2104_11701.exists_ge_one_abs_fract_sum_totient_div_floor_rpow_sub_lt`:
  quantitative $\varepsilon$-approximation formulation in $[0, 1)$.
- `Papers.arxiv_2104_11701.dense_addCircle_sum_totient_div_floor_rpow_three_halves`,
  `Papers.arxiv_2104_11701.dense_addCircle_sum_totient_div_sq`: concrete instantiations at
  $c = 3 / 2$ and $c = 2$.

## Source correspondence

`main.tex`:
- Section 1 and Section 4, Theorem 2:
  `Papers.arxiv_2104_11701.dense_addCircle_sum_totient_div_floor_rpow`,
  `Papers.arxiv_2104_11701.subset_closure_fract_sum_totient_div_floor_rpow`,
  `Papers.arxiv_2104_11701.exists_ge_one_abs_fract_sum_totient_div_floor_rpow_sub_lt`,
  `Papers.arxiv_2104_11701.dense_addCircle_sum_totient_div_floor_rpow_three_halves`,
  `Papers.arxiv_2104_11701.dense_addCircle_sum_totient_div_sq`.
- Section 4, Equations (13) and (14):
  `Papers.arxiv_2104_11701.exists_block_totient_div_floor_rpow`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2104_11701

/-! ### Totient Lower Bound on $[1, H]$ and Disjoint Prime-Set Construction -/

section PrimeSets

private lemma eq_two_pow_mul_three_pow_of_primeFactors_le_three :
    ∀ n : ℕ, 1 ≤ n → (∀ p ∈ n.primeFactors, p ≤ 3) → ∃ a b : ℕ, n = 2 ^ a * 3 ^ b
  | 0, hn, _ => by omega
  | 1, _, _ => ⟨0, 0, by norm_num⟩
  | n + 2, _, hpr => by
    set m : ℕ := n + 2
    set p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp_le : p ≤ 3 := hpr p (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩)
    obtain ⟨k, hk_eq⟩ := hp_dvd
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk_eq
      omega
    have hk_lt : k < m := by
      have hp_ge2 : 2 ≤ p := hp.two_le
      nlinarith
    have hk_pr : ∀ q ∈ k.primeFactors, q ≤ 3 := fun q hq ↦ by
      rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hq_dvd, _⟩
      exact hpr q (Nat.mem_primeFactors.mpr
        ⟨hq_pr, hq_dvd.trans ⟨p, by rw [hk_eq, mul_comm]⟩, by omega⟩)
    obtain ⟨a, b, hk_form⟩ :=
      eq_two_pow_mul_three_pow_of_primeFactors_le_three k hk_pos hk_pr
    have hp_two_or_three : p = 2 ∨ p = 3 := by
      have := hp.two_le; have := hp.ne_one; omega
    rcases hp_two_or_three with hp2 | hp3
    · refine ⟨a + 1, b, ?_⟩
      rw [hk_eq, hp2, hk_form, pow_succ']; ring
    · refine ⟨a, b + 1, ?_⟩
      rw [hk_eq, hp3, hk_form, pow_succ']; ring

private lemma four_le_totient_of_seven_le {h : ℕ} (hh : 7 ≤ h) : 4 ≤ Nat.totient h := by
  have htot_pos : 1 ≤ Nat.totient h := Nat.totient_pos.mpr (by omega)
  by_cases hex : ∃ p ∈ h.primeFactors, 5 ≤ p
  · obtain ⟨p, hp_mem, hp_ge5⟩ := hex
    rcases Nat.mem_primeFactors.mp hp_mem with ⟨hp_pr, hp_dvd, _⟩
    have hdvd_tot : Nat.totient p ∣ Nat.totient h := Nat.totient_dvd_of_dvd hp_dvd
    rw [Nat.totient_prime hp_pr] at hdvd_tot
    exact (by omega : 4 ≤ p - 1).trans (Nat.le_of_dvd htot_pos hdvd_tot)
  · push Not at hex
    have hle3 : ∀ p ∈ h.primeFactors, p ≤ 3 := fun p hp ↦ by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hlt5 : p < 5 := hex p hp
      have hne4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hpr) (by decide)
      omega
    obtain ⟨a, b, rfl⟩ := eq_two_pow_mul_three_pow_of_primeFactors_le_three h (by omega) hle3
    by_cases hb2 : 2 ≤ b
    · have hdvd9 : 9 ∣ 2 ^ a * 3 ^ b := by
        refine dvd_mul_of_dvd_right ?_ _
        have hpow : 3 ^ 2 ∣ 3 ^ b := Nat.pow_dvd_pow 3 hb2
        simpa using hpow
      have hdvd_tot : Nat.totient 9 ∣ Nat.totient (2 ^ a * 3 ^ b) :=
        Nat.totient_dvd_of_dvd hdvd9
      have htot9 : Nat.totient 9 = 6 := by decide
      rw [htot9] at hdvd_tot
      exact (by omega : 4 ≤ 6).trans (Nat.le_of_dvd htot_pos hdvd_tot)
    · by_cases hb1 : b = 1
      · subst hb1
        have ha2 : 2 ≤ a := by
          by_contra ha_lt
          have ha_le1 : a ≤ 1 := by omega
          have hpow_le : 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) ha_le1
          omega
        have hdvd12 : 12 ∣ 2 ^ a * 3 ^ 1 := by
          have hpow : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha2
          obtain ⟨c, hc⟩ := hpow
          refine ⟨c, ?_⟩
          rw [hc]; ring
        have hdvd_tot : Nat.totient 12 ∣ Nat.totient (2 ^ a * 3 ^ 1) :=
          Nat.totient_dvd_of_dvd hdvd12
        have htot12 : Nat.totient 12 = 4 := by decide
        rw [htot12] at hdvd_tot
        exact Nat.le_of_dvd htot_pos hdvd_tot
      · have hb0 : b = 0 := by omega
        subst hb0
        have ha3 : 3 ≤ a := by
          by_contra ha_lt
          have ha_le2 : a ≤ 2 := by omega
          have hpow_le : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) ha_le2
          omega
        have hdvd8 : 8 ∣ 2 ^ a * 3 ^ 0 := by
          have hpow : 2 ^ 3 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha3
          simpa using hpow
        have hdvd_tot : Nat.totient 8 ∣ Nat.totient (2 ^ a * 3 ^ 0) :=
          Nat.totient_dvd_of_dvd hdvd8
        have htot8 : Nat.totient 8 = 4 := by decide
        rw [htot8] at hdvd_tot
        exact Nat.le_of_dvd htot_pos hdvd_tot

private lemma three_div_lt_totient_div_of_twentyone_le {H h : ℕ} (hH : 21 ≤ H)
    (hh1 : 1 ≤ h) (hhH : h ≤ H) :
    3 / (H : ℝ) < (Nat.totient h : ℝ) / (h : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  have hh_le_H : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hhH
  by_cases hh7 : h < 7
  · have h3h_lt_H : 3 * (h : ℝ) < (H : ℝ) := by
      have : h ≤ 6 := by omega
      have : (h : ℝ) ≤ 6 := by exact_mod_cast this
      have : (21 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      linarith
    have htot1 : (1 : ℝ) ≤ (Nat.totient h : ℝ) :=
      Nat.one_le_cast.mpr (Nat.totient_pos.mpr hh1)
    calc 3 / (H : ℝ) < 1 / (h : ℝ) := by
          rw [div_lt_div_iff₀ hH_pos hh_pos]; linarith
      _ ≤ (Nat.totient h : ℝ) / (h : ℝ) :=
          div_le_div_of_nonneg_right htot1 hh_pos.le
  · have htot4 : (4 : ℝ) ≤ (Nat.totient h : ℝ) :=
      Nat.cast_le.mpr (four_le_totient_of_seven_le (by omega))
    calc 3 / (H : ℝ) < 4 / (H : ℝ) :=
          div_lt_div_of_pos_right (by norm_num) hH_pos
      _ ≤ 4 / (h : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hh_pos hh_le_H
      _ ≤ (Nat.totient h : ℝ) / (h : ℝ) :=
          div_le_div_of_nonneg_right htot4 hh_pos.le

private lemma exists_finset_primes_sandwich (B : ℕ) {y₀ ε₀ : ℝ}
    (hy₀_gt : ε₀ < y₀) (hy₀_le : y₀ ≤ 1) (hε₀_pos : 0 < ε₀) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ B < p) ∧
      (2 / 3 : ℝ) * ε₀ ≤ y₀ * (∏ p ∈ P, (1 - 1 / (p : ℝ))) ∧
      y₀ * (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ ε₀ := by
  classical
  have hdegX : 1 ≤ (Polynomial.X : Polynomial ℤ).natDegree := by simp
  obtain ⟨P₀, hP₀_mem, hP₀_lt⟩ :=
    exists_finset_polyRootPrimes_prod_lt hdegX (max B 2) hε₀_pos
  have hP₀_pr : ∀ p ∈ P₀, p.Prime ∧ max B 2 < p := fun p hp ↦
    ⟨(mem_polyRootPrimes_iff.mp (hP₀_mem p hp).1).1, (hP₀_mem p hp).2⟩
  set good : Finset (Finset ℕ) :=
    P₀.powerset.filter fun S ↦ y₀ * (∏ p ∈ S, (1 - 1 / (p : ℝ))) ≤ ε₀
  have hP₀_good : P₀ ∈ good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, ?_⟩
    have hnn : 0 ≤ ∏ p ∈ P₀, (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp ↦ by
      have hp_pr := (hP₀_pr p hp).1
      have hdiv : 1 / (p : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast hp_pr.one_le) (Nat.cast_pos.mpr hp_pr.pos).le
      linarith
    exact (mul_le_mul_of_nonneg_right hy₀_le hnn).trans (by linarith)
  obtain ⟨P, hP_in, hP_min⟩ := Finset.exists_min_image good Finset.card ⟨P₀, hP₀_good⟩
  rcases Finset.mem_filter.mp hP_in with ⟨hP_sub_pow, hP_prod_le⟩
  have hP_sub : P ⊆ P₀ := Finset.mem_powerset.mp hP_sub_pow
  have hP_ne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Finset.prod_empty, mul_one] at hP_prod_le
    linarith
  obtain ⟨q, hq⟩ := hP_ne
  have herase_gt : ε₀ < y₀ * (∏ p ∈ P.erase q, (1 - 1 / (p : ℝ))) := by
    by_contra! hle
    have hmin := hP_min (P.erase q) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset q P).trans hP_sub), hle⟩)
    exact (Finset.card_erase_lt_of_mem hq).not_ge hmin
  have hq_gt2 : 2 < q := (le_max_right B 2).trans_lt (hP₀_pr q (hP_sub hq)).2
  have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
  have hq_fac : (2 / 3 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hq_ge3]
  have hyP_ge : (2 / 3 : ℝ) * ε₀ ≤ y₀ * (∏ p ∈ P, (1 - 1 / (p : ℝ))) := by
    rw [← Finset.mul_prod_erase P _ hq]
    calc (2 / 3 : ℝ) * ε₀
        ≤ (1 - 1 / (q : ℝ)) * (y₀ * (∏ p ∈ P.erase q, (1 - 1 / (p : ℝ)))) :=
            mul_le_mul hq_fac herase_gt.le hε₀_pos.le (by positivity)
      _ = y₀ * ((1 - 1 / (q : ℝ)) * (∏ p ∈ P.erase q, (1 - 1 / (p : ℝ)))) := by ring
  exact ⟨P, fun p hp ↦ ⟨(hP₀_pr p (hP_sub hp)).1,
    (le_max_left B 2).trans_lt (hP₀_pr p (hP_sub hp)).2⟩, hyP_ge, hP_prod_le⟩

private lemma exists_disjoint_prime_sets_totient_sandwich {H : ℕ} (hH : 21 ≤ H) :
    ∀ K : ℕ, K ≤ H → ∃ P : ℕ → Finset ℕ,
      (∀ h ∈ Finset.Icc 1 K,
        (∀ p ∈ P h, p.Prime ∧ H < p) ∧
        2 / (H : ℝ) ≤ ((Nat.totient h : ℝ) / (h : ℝ)) * (∏ p ∈ P h, (1 - 1 / (p : ℝ))) ∧
        ((Nat.totient h : ℝ) / (h : ℝ)) * (∏ p ∈ P h, (1 - 1 / (p : ℝ))) ≤ 3 / (H : ℝ)) ∧
      (∀ h₁ ∈ Finset.Icc 1 K, ∀ h₂ ∈ Finset.Icc 1 K, h₁ ≠ h₂ → Disjoint (P h₁) (P h₂))
  | 0, _ => ⟨fun _ ↦ ∅, by simp, by simp⟩
  | K + 1, hKH => by
    classical
    obtain ⟨P, hP_props, hP_disj⟩ :=
      exists_disjoint_prime_sets_totient_sandwich hH K (by omega)
    set B_prev : ℕ := max H (((Finset.Icc 1 K).biUnion P).sup id)
    have hy₀_gt : 3 / (H : ℝ) < (Nat.totient (K + 1) : ℝ) / ((K + 1 : ℕ) : ℝ) :=
      three_div_lt_totient_div_of_twentyone_le hH (by omega) hKH
    have hy₀_le : (Nat.totient (K + 1) : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast Nat.totient_le (K + 1)
    have hε₀_pos : 0 < 3 / (H : ℝ) := div_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
    obtain ⟨P_next, hnext_mem, hnext_lb, hnext_ub⟩ :=
      exists_finset_primes_sandwich B_prev hy₀_gt hy₀_le hε₀_pos
    have hnext_lb' :
        2 / (H : ℝ) ≤ ((Nat.totient (K + 1) : ℝ) / ((K + 1 : ℕ) : ℝ)) *
          (∏ p ∈ P_next, (1 - 1 / (p : ℝ))) := by
      have heq : (2 / 3 : ℝ) * (3 / (H : ℝ)) = 2 / (H : ℝ) := by ring
      rwa [heq] at hnext_lb
    let P' : ℕ → Finset ℕ := fun h ↦ if h = K + 1 then P_next else P h
    have hdisj_next : ∀ h ∈ Finset.Icc 1 K, Disjoint (P h) P_next := fun h hh ↦
      Finset.disjoint_left.mpr fun p hp_h hp_next ↦ by
        have hp_le : p ≤ B_prev :=
          (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨h, hh, hp_h⟩)).trans
            (le_max_right H _)
        exact absurd (hnext_mem p hp_next).2 (by omega)
    refine ⟨P', fun h hh ↦ ?_, fun h₁ hh₁ h₂ hh₂ hne ↦ ?_⟩
    · have hh_split : h ∈ Finset.Icc 1 K ∨ h = K + 1 := by rw [Finset.mem_Icc] at hh ⊢; omega
      rcases hh_split with hh_old | rfl
      · have hh_ne : h ≠ K + 1 := by rw [Finset.mem_Icc] at hh_old; omega
        dsimp only [P']; rw [ite_eq_right hh_ne]; exact hP_props h hh_old
      · dsimp only [P']; rw [ite_eq_left rfl]
        exact ⟨fun p hp ↦ ⟨(hnext_mem p hp).1, (le_max_left H _).trans_lt (hnext_mem p hp).2⟩,
          hnext_lb', hnext_ub⟩
    · have hs₁ : h₁ ∈ Finset.Icc 1 K ∨ h₁ = K + 1 := by rw [Finset.mem_Icc] at hh₁ ⊢; omega
      have hs₂ : h₂ ∈ Finset.Icc 1 K ∨ h₂ = K + 1 := by rw [Finset.mem_Icc] at hh₂ ⊢; omega
      dsimp only [P']
      rcases hs₁ with h₁_old | rfl <;> rcases hs₂ with h₂_old | rfl
      · have h1ne : h₁ ≠ K + 1 := by rw [Finset.mem_Icc] at h₁_old; omega
        have h2ne : h₂ ≠ K + 1 := by rw [Finset.mem_Icc] at h₂_old; omega
        rw [ite_eq_right h1ne, ite_eq_right h2ne]
        exact hP_disj h₁ h₁_old h₂ h₂_old hne
      · rw [ite_eq_right hne, ite_eq_left rfl]; exact hdisj_next h₁ h₁_old
      · rw [ite_eq_left rfl, ite_eq_right hne.symm]; exact (hdisj_next h₂ h₂_old).symm
      · exact (hne rfl).elim

end PrimeSets

/-! ### Chinese Remainder Theorem Congruence Construction and Prime Factorization -/

section ModulusConstruction

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hs_pos : ∏ q ∈ s, q ≠ 0 :=
      (Finset.prod_pos fun q hq ↦ (hs_pr q hq).pos).ne'
    rw [Finset.prod_insert hp_not, Nat.primeFactors_mul hp.ne_zero hs_pos,
      hp.primeFactors, ih hs_pr, Finset.insert_eq]

private lemma totient_div_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (Nat.totient (∏ p ∈ S, p) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
      ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  have hpos : 1 ≤ ∏ p ∈ S, p := Finset.one_le_prod fun p hp ↦ (hS p hp).one_le
  rw [totient_div_self_eq_prod_primeFactors hpos, primeFactors_prod_primes hS]

private lemma prime_dvd_factorial_le {p n : ℕ} (hp : p.Prime) (hdvd : p ∣ n.factorial) :
    p ≤ n := by
  induction n with
  | zero => exact absurd hdvd hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos n) h1
    · exact Nat.le_succ_of_le (ih h2)

private lemma exists_crt_residue_blocks {H L : ℕ} (hH : 21 ≤ H)
    {P : ℕ → Finset ℕ}
    (hP_mem : ∀ h ∈ Finset.Icc 1 H, ∀ p ∈ P h, p.Prime ∧ H < p)
    (hP_disj : ∀ h₁ ∈ Finset.Icc 1 H, ∀ h₂ ∈ Finset.Icc 1 H, h₁ ≠ h₂ → Disjoint (P h₁) (P h₂))
    (hP_le_L : ∀ h ∈ Finset.Icc 1 H, ∀ p ∈ P h, p ≤ L)
    (hP1_ne : (P 1).Nonempty) :
    let Q_mid : ℕ := ∏ p ∈ Nat.primesLE L \ Nat.primesLE H, p
    let R : ℕ := H.factorial * Q_mid
    let P_prod : ℕ → ℕ := fun h ↦ ∏ p ∈ P h, p
    let P_all : ℕ := ∏ h ∈ Finset.Icc 1 H, P_prod h
    ∃ r : ℕ, r < R ∧ R / P_all ≤ r ∧
      (∀ h ∈ Finset.Icc 1 H, (r : ℤ) ≡ -(h : ℤ) [ZMOD (P_prod h : ℤ)]) ∧
      (R / P_all) ∣ r := by
  classical
  intro Q_mid R P_prod P_all
  set U : Finset ℕ := (Finset.Icc 1 H).biUnion P
  have hU_sub : U ⊆ Nat.primesLE L \ Nat.primesLE H := by
    intro p hp
    obtain ⟨h, hh, hp_h⟩ := Finset.mem_biUnion.mp hp
    rcases hP_mem h hh p hp_h with ⟨hp_pr, hp_gt_H⟩
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hP_le_L h hh p hp_h, hp_pr⟩, ?_⟩
    intro hp_le_H
    have := (Nat.mem_primesLE.mp hp_le_H).1
    omega
  have hP_all_eq : P_all = ∏ p ∈ U, p := by
    dsimp only [P_all, P_prod, U]
    exact (Finset.prod_biUnion hP_disj).symm
  set W : Finset ℕ := (Nat.primesLE L \ Nat.primesLE H) \ U
  have hQ_mid_eq : Q_mid = P_all * ∏ p ∈ W, p := by
    dsimp only [Q_mid, W]
    rw [hP_all_eq, mul_comm, Finset.prod_sdiff hU_sub]
  set M₀ : ℕ := H.factorial * ∏ p ∈ W, p
  have hR_eq : R = M₀ * P_all := by
    dsimp only [R, M₀]
    rw [hQ_mid_eq]; ring
  have hP_all_pos : 0 < P_all := Finset.prod_pos fun h hh ↦
    Finset.prod_pos fun p hp ↦ (hP_mem h hh p hp).1.pos
  have hM₀_eq_div : R / P_all = M₀ := by
    rw [hR_eq, Nat.mul_div_cancel _ hP_all_pos]
  have hM₀_coprime_Ph : ∀ h ∈ Finset.Icc 1 H, Nat.Coprime M₀ (P_prod h) := by
    intro h hh
    dsimp only [M₀, P_prod]
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.Coprime.prod_right fun p hp ↦ ?_
      rcases hP_mem h hh p hp with ⟨hp_pr, hp_gt_H⟩
      exact (hp_pr.coprime_iff_not_dvd.mpr fun hdvd ↦
        absurd (prime_dvd_factorial_le (n := H) hp_pr hdvd) (by omega)).symm
    · refine Nat.Coprime.prod_left fun q hq ↦ Nat.Coprime.prod_right fun p hp ↦ ?_
      have hq_mem : q ∈ Nat.primesLE L \ Nat.primesLE H := (Finset.mem_sdiff.mp hq).1
      have hq_not_U : q ∉ U := (Finset.mem_sdiff.mp hq).2
      have hq_pr : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq_mem).1).2
      have hp_pr : p.Prime := (hP_mem h hh p hp).1
      refine (Nat.coprime_primes hq_pr hp_pr).mpr fun heq ↦ hq_not_U ?_
      exact Finset.mem_biUnion.mpr ⟨h, hh, heq ▸ hp⟩
  have hPh_coprime : ∀ h₁ ∈ Finset.Icc 1 H, ∀ h₂ ∈ Finset.Icc 1 H, h₁ ≠ h₂ →
      Nat.Coprime (P_prod h₁) (P_prod h₂) := by
    intro h₁ hh₁ h₂ hh₂ hne
    dsimp only [P_prod]
    refine Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ ?_
    have hp_pr := (hP_mem h₁ hh₁ p hp).1
    have hq_pr := (hP_mem h₂ hh₂ q hq).1
    refine (Nat.coprime_primes hp_pr hq_pr).mpr fun heq ↦ ?_
    exact Finset.disjoint_left.mp (hP_disj h₁ hh₁ h₂ hh₂ hne) hp (heq ▸ hq)
  have hcrt_blocks : ∀ K : ℕ, K ≤ H → ∃ r_K : ℕ,
      ∀ h ∈ Finset.Icc 1 K, (r_K : ℤ) ≡ -(h : ℤ) [ZMOD (P_prod h : ℤ)] := by
    intro K
    induction K with
    | zero => intro _; exact ⟨0, by simp⟩
    | succ K ih =>
      intro hKH
      obtain ⟨r_K, hr_K⟩ := ih (by omega)
      set M_K : ℕ := ∏ h ∈ Finset.Icc 1 K, P_prod h
      have hcop_K : Nat.Coprime (P_prod (K + 1)) M_K :=
        Nat.Coprime.prod_right fun h hh ↦ by
          rcases Finset.mem_Icc.mp hh with ⟨hh1, hhK⟩
          exact hPh_coprime (K + 1) (Finset.mem_Icc.mpr ⟨by omega, hKH⟩)
            h (Finset.mem_Icc.mpr ⟨hh1, by omega⟩) (by omega)
      set P_next : ℕ := P_prod (K + 1)
      have hP_next_pos : 0 < P_next :=
        Finset.prod_pos fun p hp ↦ (hP_mem (K + 1) (Finset.mem_Icc.mpr ⟨by omega, hKH⟩) p hp).1.pos
      set t_next : ℕ := (-((K + 1 : ℕ) : ℤ) % (P_next : ℤ)).toNat
      have ht_next_eq : (t_next : ℤ) = -((K + 1 : ℕ) : ℤ) % (P_next : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hP_next_pos.ne'))
      set crt := Nat.chineseRemainder hcop_K t_next r_K
      refine ⟨crt.1, fun h hh ↦ ?_⟩
      rcases Finset.mem_Icc.mp hh with ⟨hh1, hhK1⟩
      by_cases heq : h = K + 1
      · subst heq
        exact (Int.natCast_modEq_iff.mpr crt.2.1).trans
          (ht_next_eq ▸ Int.mod_modEq _ _)
      · have hh_old : h ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hh1, by omega⟩
        have hdvd_M : P_prod h ∣ M_K := Finset.dvd_prod_of_mem P_prod hh_old
        exact (Int.natCast_modEq_iff.mpr (crt.2.2.of_dvd hdvd_M)).trans (hr_K h hh_old)
  obtain ⟨r_blocks, hr_blocks⟩ := hcrt_blocks H le_rfl
  have hM₀_coprime_Pall : Nat.Coprime M₀ P_all :=
    Nat.Coprime.prod_right fun h hh ↦ hM₀_coprime_Ph h hh
  set crt_full := Nat.chineseRemainder hM₀_coprime_Pall 0 r_blocks
  have hR_pos : 0 < R := by
    rw [hR_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos H)
      (Finset.prod_pos fun p hp ↦
        (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2.pos))
      hP_all_pos
  set r : ℕ := crt_full.1 % R
  have hr_lt : r < R := Nat.mod_lt crt_full.1 hR_pos
  have hr_modEq_R : (r : ℤ) ≡ (crt_full.1 : ℤ) [ZMOD (R : ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq crt_full.1 R)
  have hM₀_dvd_r : M₀ ∣ r := by
    have hdvd_full : M₀ ∣ crt_full.1 := Nat.dvd_of_mod_eq_zero crt_full.2.1
    have hdvd_R : M₀ ∣ R := ⟨P_all, hR_eq⟩
    exact (Nat.dvd_mod_iff hdvd_R).mpr hdvd_full
  have hr_cong_Ph : ∀ h ∈ Finset.Icc 1 H, (r : ℤ) ≡ -(h : ℤ) [ZMOD (P_prod h : ℤ)] := by
    intro h hh
    have hPh_dvd_Pall : P_prod h ∣ P_all := Finset.dvd_prod_of_mem P_prod hh
    have hPh_dvd_R : P_prod h ∣ R := hPh_dvd_Pall.trans ⟨M₀, by rw [hR_eq, mul_comm]⟩
    have hr_mod_Ph : (r : ℤ) ≡ (crt_full.1 : ℤ) [ZMOD (P_prod h : ℤ)] :=
      hr_modEq_R.of_dvd (Int.ofNat_dvd.mpr hPh_dvd_R)
    have hcrt_mod_Ph : (crt_full.1 : ℤ) ≡ (r_blocks : ℤ) [ZMOD (P_prod h : ℤ)] :=
      Int.natCast_modEq_iff.mpr (crt_full.2.2.of_dvd hPh_dvd_Pall)
    exact (hr_mod_Ph.trans hcrt_mod_Ph).trans (hr_blocks h hh)
  have hr_ne_zero : r ≠ 0 := by
    intro hr0
    have h1_mem : 1 ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hcong1 := hr_cong_Ph 1 h1_mem
    rw [hr0, Nat.cast_zero] at hcong1
    have hdvd1 : (P_prod 1 : ℤ) ∣ 1 := by
      have hd := Int.modEq_iff_dvd.mp hcong1
      simpa using hd
    have hP1_eq1 : P_prod 1 = 1 := Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd1)
    obtain ⟨p₀, hp₀⟩ := hP1_ne
    have hp₀_dvd : p₀ ∣ P_prod 1 := Finset.dvd_prod_of_mem id hp₀
    have hp₀_gt : H < p₀ := (hP_mem 1 h1_mem p₀ hp₀).2
    rw [hP1_eq1, Nat.dvd_one] at hp₀_dvd
    omega
  have hM₀_le_r : M₀ ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne_zero) hM₀_dvd_r
  exact ⟨r, hr_lt, hM₀_eq_div ▸ hM₀_le_r, hr_cong_Ph, hM₀_eq_div ▸ hM₀_dvd_r⟩

private lemma totient_div_eq_of_modEq_R {H L r N_h h : ℕ} (hH : 21 ≤ H) (hH_lt_L : H < L)
    {P : ℕ → Finset ℕ}
    (hP_mem : ∀ k ∈ Finset.Icc 1 H, ∀ p ∈ P k, p.Prime ∧ H < p)
    (hP_disj : ∀ k₁ ∈ Finset.Icc 1 H, ∀ k₂ ∈ Finset.Icc 1 H, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂))
    (hP_le_L : ∀ k ∈ Finset.Icc 1 H, ∀ p ∈ P k, p ≤ L)
    (hr_lt : r < H.factorial * ∏ p ∈ Nat.primesLE L \ Nat.primesLE H, p)
    (hr_ge : (H.factorial * ∏ p ∈ Nat.primesLE L \ Nat.primesLE H, p) /
      (∏ k ∈ Finset.Icc 1 H, ∏ p ∈ P k, p) ≤ r)
    (hr_cong : ∀ k ∈ Finset.Icc 1 H, (r : ℤ) ≡ -(k : ℤ) [ZMOD ((∏ p ∈ P k, p : ℕ) : ℤ)])
    (hr_dvd_M₀ : ((H.factorial * ∏ p ∈ Nat.primesLE L \ Nat.primesLE H, p) /
      (∏ k ∈ Finset.Icc 1 H, ∏ p ∈ P k, p)) ∣ r)
    (hh : h ∈ Finset.Icc 1 H) (hNh_pos : 1 ≤ N_h)
    (hNh_cong : (N_h : ℤ) ≡ (r : ℤ) + (h : ℤ)
      [ZMOD ((H.factorial * ∏ p ∈ Nat.primesLE L \ Nat.primesLE H, p : ℕ) : ℤ)]) :
    let Q_mid : ℕ := ∏ p ∈ Nat.primesLE L \ Nat.primesLE H, p
    let R : ℕ := H.factorial * Q_mid
    let P_all : ℕ := ∏ k ∈ Finset.Icc 1 H, ∏ p ∈ P k, p
    R / P_all ≤ N_h ∧
      (Nat.totient N_h : ℝ) / (N_h : ℝ) =
        ((Nat.totient h : ℝ) / (h : ℝ)) * (∏ p ∈ P h, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ N_h.primeFactors.filter (L < ·), (1 - 1 / (p : ℝ))) := by
  classical
  intro Q_mid R P_all
  rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
  set P_prod : ℕ → ℕ := fun k ↦ ∏ p ∈ P k, p
  set U : Finset ℕ := (Finset.Icc 1 H).biUnion P
  have hU_sub : U ⊆ Nat.primesLE L \ Nat.primesLE H := by
    intro p hp
    obtain ⟨k, hk, hp_k⟩ := Finset.mem_biUnion.mp hp
    rcases hP_mem k hk p hp_k with ⟨hp_pr, hp_gt_H⟩
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hP_le_L k hk p hp_k, hp_pr⟩, ?_⟩
    intro hp_le_H
    have := (Nat.mem_primesLE.mp hp_le_H).1
    omega
  have hP_all_eq : P_all = ∏ p ∈ U, p := (Finset.prod_biUnion hP_disj).symm
  set W : Finset ℕ := (Nat.primesLE L \ Nat.primesLE H) \ U
  have hQ_mid_eq : Q_mid = P_all * ∏ p ∈ W, p := by
    dsimp only [Q_mid, W]
    rw [hP_all_eq, mul_comm, Finset.prod_sdiff hU_sub]
  set M₀ : ℕ := H.factorial * ∏ p ∈ W, p
  have hR_eq : R = M₀ * P_all := by
    dsimp only [R, M₀]
    rw [hQ_mid_eq]; ring
  have hP_all_pos : 0 < P_all := Finset.prod_pos fun k hk ↦
    Finset.prod_pos fun p hp ↦ (hP_mem k hk p hp).1.pos
  have hM₀_eq_div : R / P_all = M₀ := by
    rw [hR_eq, Nat.mul_div_cancel _ hP_all_pos]
  rw [hM₀_eq_div] at hr_ge hr_dvd_M₀
  -- Step 1: Show $r + h < R$ so $N_h \ge r + h \ge M_0 = R / P_{\mathrm{all}}$.
  have hH_lt_fac : H < H.factorial := by
    have hHm1 : 20 ≤ H - 1 := by omega
    have hHm1_succ : (H - 1) + 1 = H := by omega
    calc H < H * (H - 1) := by nlinarith
      _ ≤ H * (H - 1).factorial :=
          Nat.mul_le_mul_left H (Nat.self_le_factorial (H - 1))
      _ = ((H - 1) + 1) * (H - 1).factorial := by rw [hHm1_succ]
      _ = ((H - 1) + 1).factorial := (Nat.factorial_succ (H - 1)).symm
      _ = H.factorial := by rw [hHm1_succ]
  have hM₀_pos : 0 < M₀ :=
    Nat.mul_pos (Nat.factorial_pos H)
      (Finset.prod_pos fun p hp ↦
        (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2.pos)
  have hR_pos : 0 < R := by rw [hR_eq]; exact Nat.mul_pos hM₀_pos hP_all_pos
  have hH_lt_M₀ : H < M₀ :=
    lt_of_lt_of_le hH_lt_fac (Nat.le_mul_of_pos_right _
      (Finset.prod_pos fun p hp ↦
        (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2.pos))
  have hM₀_dvd_R : M₀ ∣ R := ⟨P_all, hR_eq⟩
  have hM₀_dvd_sub : M₀ ∣ R - r := Nat.dvd_sub hM₀_dvd_R hr_dvd_M₀
  have hM₀_le_sub : M₀ ≤ R - r := Nat.le_of_dvd (Nat.sub_pos_of_lt hr_lt) hM₀_dvd_sub
  have hrh_lt_R : r + h < R := by
    have h1 : M₀ + r ≤ R := Nat.add_le_of_le_sub hr_lt.le hM₀_le_sub
    omega
  have hM₀_le_Nh : M₀ ≤ N_h := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hNh_cong.symm
    have hq_nonneg : 0 ≤ q := by
      by_contra hq_neg
      have hq_le : q ≤ -1 := by omega
      have hR_pos_int : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hR_pos
      have hmul_le : (R : ℤ) * q ≤ -(R : ℤ) := by nlinarith
      have hNh_int : (1 : ℤ) ≤ (N_h : ℤ) := by exact_mod_cast hNh_pos
      have hrh_int : (r : ℤ) + (h : ℤ) < (R : ℤ) := by exact_mod_cast hrh_lt_R
      linarith
    have hR_nn : (0 : ℤ) ≤ (R : ℤ) := Nat.cast_nonneg R
    have hmul_nn : 0 ≤ (R : ℤ) * q := mul_nonneg hR_nn hq_nonneg
    have hM₀_le_r : (M₀ : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr_ge
    have hNh_int : (M₀ : ℤ) ≤ (N_h : ℤ) := by linarith
    exact Int.ofNat_le.mp hNh_int
  -- Step 2: Establish $h P_h \mid N_h$ and identify prime factors $\le L$ with
  -- $(h P_h).\mathrm{primeFactors}$.
  have hfac_dvd_M₀ : H.factorial ∣ M₀ := ⟨∏ p ∈ W, p, rfl⟩
  have hfac_dvd_r : H.factorial ∣ r := hfac_dvd_M₀.trans hr_dvd_M₀
  have hh_dvd_r : h ∣ r := (Nat.dvd_factorial hh1 hhH).trans hfac_dvd_r
  have hPh_dvd_rh : (P_prod h : ℤ) ∣ (r : ℤ) + (h : ℤ) := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hr_cong h hh).symm
    refine ⟨q, ?_⟩
    linarith
  have hh_dvd_rh : (h : ℤ) ∣ (r : ℤ) + (h : ℤ) :=
    dvd_add (Int.ofNat_dvd.mpr hh_dvd_r) dvd_rfl
  have hcop_h_Ph : Nat.Coprime h (P_prod h) := by
    dsimp only [P_prod]
    refine Nat.Coprime.prod_right fun p hp ↦ ?_
    rcases hP_mem h hh p hp with ⟨hp_pr, hp_gt_H⟩
    exact (hp_pr.coprime_iff_not_dvd.mpr fun hdvd ↦
      absurd (Nat.le_of_dvd hh1 hdvd) (by omega)).symm
  have hhPh_dvd_rh : ((h * P_prod h : ℕ) : ℤ) ∣ (r : ℤ) + (h : ℤ) := by
    rw [Nat.cast_mul]
    have hcop_int : IsCoprime (h : ℤ) (P_prod h : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_h_Ph)
    exact hcop_int.mul_dvd hh_dvd_rh hPh_dvd_rh
  have hhPh_dvd_R : h * P_prod h ∣ R := by
    have hh_dvd_fac : h ∣ H.factorial := Nat.dvd_factorial hh1 hhH
    have hPh_dvd_Q : P_prod h ∣ Q_mid :=
      (Finset.dvd_prod_of_mem P_prod hh).trans ⟨∏ p ∈ W, p, hQ_mid_eq⟩
    exact Nat.mul_dvd_mul hh_dvd_fac hPh_dvd_Q
  have hhPh_dvd_Nh : h * P_prod h ∣ N_h := by
    have hdvd_diff : ((h * P_prod h : ℕ) : ℤ) ∣ (N_h : ℤ) - ((r : ℤ) + (h : ℤ)) :=
      (Int.ofNat_dvd.mpr hhPh_dvd_R).trans (Int.modEq_iff_dvd.mp hNh_cong.symm)
    have hdvd_int : ((h * P_prod h : ℕ) : ℤ) ∣ (N_h : ℤ) := by
      simpa using dvd_add hdvd_diff hhPh_dvd_rh
    exact Int.ofNat_dvd.mp hdvd_int
  have hpf_le_eq : N_h.primeFactors.filter (· ≤ L) = (h * P_prod h).primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨⟨hp_pr, hp_dvd_Nh, _⟩, hp_le_L⟩
      have hPh_pos : 0 < P_prod h := Finset.prod_pos fun q hq ↦ (hP_mem h hh q hq).1.pos
      refine ⟨hp_pr, ?_, by positivity⟩
      by_cases hp_le_H : p ≤ H
      · have hp_dvd_R : p ∣ R := (Nat.dvd_factorial hp_pr.pos hp_le_H).trans ⟨Q_mid, rfl⟩
        have hp_dvd_rh : (p : ℤ) ∣ (r : ℤ) + (h : ℤ) := by
          have hd := (Int.ofNat_dvd.mpr hp_dvd_R).trans (Int.modEq_iff_dvd.mp hNh_cong.symm)
          simpa using dvd_sub (Int.ofNat_dvd.mpr hp_dvd_Nh) hd
        have hp_dvd_r : (p : ℤ) ∣ (r : ℤ) :=
          Int.ofNat_dvd.mpr ((Nat.dvd_factorial hp_pr.pos hp_le_H).trans hfac_dvd_r)
        have hp_dvd_h : p ∣ h := Int.ofNat_dvd.mp (by simpa using dvd_sub hp_dvd_rh hp_dvd_r)
        exact hp_dvd_h.trans (dvd_mul_right h _)
      · have hp_mem_mid : p ∈ Nat.primesLE L \ Nat.primesLE H := by
          refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le_L, hp_pr⟩, ?_⟩
          intro hp_in_H
          have := (Nat.mem_primesLE.mp hp_in_H).1
          omega
        have hp_dvd_R : p ∣ R :=
          (Finset.dvd_prod_of_mem id hp_mem_mid).trans ⟨H.factorial, by dsimp [R]; ring⟩
        have hp_dvd_rh : (p : ℤ) ∣ (r : ℤ) + (h : ℤ) := by
          have hd := (Int.ofNat_dvd.mpr hp_dvd_R).trans (Int.modEq_iff_dvd.mp hNh_cong.symm)
          simpa using dvd_sub (Int.ofNat_dvd.mpr hp_dvd_Nh) hd
        have hp_not_M₀ : ¬ (p ∣ M₀) := by
          intro hp_M₀
          have hp_dvd_r : (p : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr (hp_M₀.trans hr_dvd_M₀)
          have hp_dvd_h : p ∣ h := Int.ofNat_dvd.mp (by simpa using dvd_sub hp_dvd_rh hp_dvd_r)
          exact absurd (Nat.le_of_dvd hh1 hp_dvd_h) (by omega)
        have hp_dvd_Pall : p ∣ P_all := by
          rw [hR_eq] at hp_dvd_R
          exact (hp_pr.dvd_mul.mp hp_dvd_R).resolve_left hp_not_M₀
        have hex_k : ∃ k ∈ Finset.Icc 1 H, p ∣ P_prod k := by
          have hS : p ∣ ∏ k ∈ Finset.Icc 1 H, P_prod k := hp_dvd_Pall
          generalize Finset.Icc 1 H = S at hS ⊢
          induction S using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty] at hS
            exact absurd hS hp_pr.not_dvd_one
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha] at hS
            rcases hp_pr.dvd_mul.mp hS with h1 | h2
            · exact ⟨a, Finset.mem_insert_self a s, h1⟩
            · obtain ⟨k, hk, hpk⟩ := ih h2
              exact ⟨k, Finset.mem_insert_of_mem hk, hpk⟩
        obtain ⟨k, hk, hp_dvd_Pk⟩ := hex_k
        by_cases hkh : k = h
        · subst hkh
          exact hp_dvd_Pk.trans (dvd_mul_left _ _)
        · exfalso
          have hp_dvd_rk : (p : ℤ) ∣ (r : ℤ) + (k : ℤ) := by
            obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hr_cong k hk).symm
            refine (Int.ofNat_dvd.mpr hp_dvd_Pk).trans ⟨q, ?_⟩
            linarith
          have hp_dvd_diff : (p : ℤ) ∣ (h : ℤ) - (k : ℤ) := by
            simpa using dvd_sub hp_dvd_rh hp_dvd_rk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hkH⟩
          have habs_le : |(h : ℤ) - (k : ℤ)| ≤ (H : ℤ) := by
            rw [abs_le]; constructor <;> omega
          have hne_zero : (h : ℤ) - (k : ℤ) ≠ 0 := by omega
          have hp_dvd_abs : (p : ℤ) ∣ |(h : ℤ) - (k : ℤ)| := by
            rcases le_total 0 ((h : ℤ) - (k : ℤ)) with hnn | hnp
            · rwa [abs_of_nonneg hnn]
            · rw [abs_of_nonpos hnp]; exact dvd_neg.mpr hp_dvd_diff
          have hp_le_abs : (p : ℤ) ≤ |(h : ℤ) - (k : ℤ)| :=
            Int.le_of_dvd (abs_pos.mpr hne_zero) hp_dvd_abs
          omega
    · rintro ⟨hp_pr, hp_dvd_hPh, _⟩
      refine ⟨⟨hp_pr, hp_dvd_hPh.trans hhPh_dvd_Nh, by omega⟩, ?_⟩
      rcases hp_pr.dvd_mul.mp hp_dvd_hPh with hp_h | hp_Ph
      · exact (Nat.le_of_dvd hh1 hp_h).trans (hhH.trans hH_lt_L.le)
      · have hp_mem_Ph : p ∈ P h := by
          rw [← primeFactors_prod_primes (fun q hq ↦ (hP_mem h hh q hq).1)]
          exact Nat.mem_primeFactors.mpr ⟨hp_pr, hp_Ph,
            (Finset.prod_pos fun q hq ↦ (hP_mem h hh q hq).1.pos).ne'⟩
        exact hP_le_L h hh p hp_mem_Ph
  have hPh_pos : 1 ≤ P_prod h := Finset.one_le_prod fun p hp ↦ (hP_mem h hh p hp).1.one_le
  have htot_eq : (Nat.totient N_h : ℝ) / (N_h : ℝ) =
      ((Nat.totient h : ℝ) / (h : ℝ)) * (∏ p ∈ P h, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ N_h.primeFactors.filter (L < ·), (1 - 1 / (p : ℝ))) := by
    rw [totient_div_self_eq_prod_primeFactors hNh_pos,
      ← Finset.prod_filter_mul_prod_filter_not N_h.primeFactors (· ≤ L)]
    have hnot_le : N_h.primeFactors.filter (fun p ↦ ¬ p ≤ L) =
        N_h.primeFactors.filter (L < ·) := by
      ext p; simp [not_le]
    rw [hnot_le, hpf_le_eq, ← totient_div_self_eq_prod_primeFactors (Nat.mul_pos hh1 hPh_pos),
      Nat.totient_mul hcop_h_Ph, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
      totient_div_prod_primes (fun p hp ↦ (hP_mem h hh p hp).1)]
  exact ⟨hM₀_eq_div ▸ hM₀_le_Nh, htot_eq⟩

end ModulusConstruction

/-! ### Section 4: Fundamental Block Estimate and Theorem 2 -/

section MainTheorem

/-- **Fundamental block inequality (Equation (13))**: for every non-integer real $c > 1$ and
every integer $H \ge 21$, there exists a positive integer $m \ge 1$ such that for all
$h \in [1, H]$,
$$\frac{1}{H} \le \frac{\varphi(\lfloor (m + h)^c \rfloor)}{\lfloor (m + h)^c \rfloor} \le
  \frac{3}{H}.$$ -/
theorem exists_block_totient_div_floor_rpow {c : ℝ} (hc : 1 < c)
    (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) {H : ℕ} (hH : 21 ≤ H) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ h ∈ Finset.Icc 1 H,
      1 / (H : ℝ) ≤ (Nat.totient ⌊((m + h : ℕ) : ℝ) ^ c⌋₊ : ℝ) /
        (⌊((m + h : ℕ) : ℝ) ^ c⌋₊ : ℝ) ∧
      (Nat.totient ⌊((m + h : ℕ) : ℝ) ^ c⌋₊ : ℝ) /
        (⌊((m + h : ℕ) : ℝ) ^ c⌋₊ : ℝ) ≤ 3 / (H : ℝ) := by
  classical
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨P, hP_props, hP_disj⟩ := exists_disjoint_prime_sets_totient_sandwich hH H le_rfl
  set P_prod : ℕ → ℕ := fun h ↦ ∏ p ∈ P h, p
  set P_all : ℕ := ∏ h ∈ Finset.Icc 1 H, P_prod h
  have hP_all_pos : 1 ≤ P_all := Finset.one_le_prod fun h hh ↦
    Finset.one_le_prod fun p hp ↦ ((hP_props h hh).1 p hp).1.one_le
  have hP1_ne : (P 1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hP1_empty
    have h1_mem : 1 ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hub := (hP_props 1 h1_mem).2.2
    rw [hP1_empty] at hub
    simp only [Nat.totient_one, Nat.cast_one, div_one, Finset.prod_empty, mul_one] at hub
    rw [le_div_iff₀ hH_pos] at hub
    have : (21 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  obtain ⟨R₀, hR₀⟩ := exists_le_rpow_forall_Icc_floor_add_rpow_modEq hc hc_nat (by omega : 1 ≤ H)
  obtain ⟨N_mert, hN_mert⟩ := exists_prod_primeFactors_ge_log_rpow_ge
    (α := 3 / 4) (C := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hβ_pos : 0 < linApproxExp c := linApproxExp_pos hc hc_nat
  have hβ_gt1 : 1 < linApproxExp c := one_lt_linApproxExp hc hc_nat
  set K_c : ℝ := max 1 ((linApproxExp c * c + 1) * (2 + Real.log (H.factorial : ℝ)))
  have hKc_pos : 0 < K_c := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  set P_max : ℕ := ((Finset.Icc 1 H).biUnion P).sup id
  set L₀ : ℕ := max (max (H + 1) (P_max + 1))
    (max (max R₀ (⌈(2 : ℝ) ^ c⌉₊ + 1))
      (max (P_all * (N_mert + 1)) (⌈K_c ^ 4⌉₊ + 2)))
  obtain ⟨L, hL_ge, hL_prime⟩ := Nat.exists_infinite_primes L₀
  have hH_lt_L : H < L :=
    lt_of_lt_of_le (Nat.lt_succ_self H) (((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge)
  have hPmax_lt_L : P_max < L :=
    lt_of_lt_of_le (Nat.lt_succ_self P_max)
      (((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge)
  have hR₀_le_L : R₀ ≤ L :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge
  have h2c_lt_L : (2 : ℝ) ^ c < (L : ℝ) := by
    have hceil_lt : ⌈(2 : ℝ) ^ c⌉₊ + 1 ≤ L :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge
    exact (Nat.le_ceil ((2 : ℝ) ^ c)).trans_lt (by exact_mod_cast (by omega : ⌈(2 : ℝ) ^ c⌉₊ < L))
  have hNmert_le : P_all * (N_mert + 1) ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
  have hKc4_le_L : K_c ^ 4 ≤ (L : ℝ) := by
    have hceil_le : ⌈K_c ^ 4⌉₊ + 2 ≤ L :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
    exact (Nat.le_ceil (K_c ^ 4)).trans (by exact_mod_cast (by omega : ⌈K_c ^ 4⌉₊ ≤ L))
  set Q_mid : ℕ := ∏ p ∈ Nat.primesLE L \ Nat.primesLE H, p
  set R : ℕ := H.factorial * Q_mid
  have hL_mem_mid : L ∈ Nat.primesLE L \ Nat.primesLE H := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl, hL_prime⟩, ?_⟩
    intro hL_in_H
    have := (Nat.mem_primesLE.mp hL_in_H).1
    omega
  have hQ_mid_pos : 0 < Q_mid := Finset.prod_pos fun p hp ↦
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.pos
  have hL_dvd_R : L ∣ R :=
    (Finset.dvd_prod_of_mem id hL_mem_mid).trans ⟨H.factorial, by dsimp [R]; ring⟩
  have hR_pos : 0 < R := Nat.mul_pos (Nat.factorial_pos H) hQ_mid_pos
  have hL_le_R : L ≤ R := Nat.le_of_dvd hR_pos hL_dvd_R
  have hP_le_L : ∀ h ∈ Finset.Icc 1 H, ∀ p ∈ P h, p ≤ L := fun h hh p hp ↦
    (Finset.le_sup (s := (Finset.Icc 1 H).biUnion P) (f := id)
      (Finset.mem_biUnion.mpr ⟨h, hh, hp⟩)).trans hPmax_lt_L.le
  obtain ⟨r, hr_lt, hr_ge, hr_cong, hr_dvd_M₀⟩ := exists_crt_residue_blocks hH
    (fun h hh ↦ (hP_props h hh).1) hP_disj hP_le_L hP1_ne
  obtain ⟨m, hm1, hm_le_Rβ, hm_mod⟩ := hR₀ R (hR₀_le_L.trans hL_le_R) r hr_lt
  refine ⟨m, hm1, fun h hh ↦ ?_⟩
  rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
  set x_h : ℝ := ((m + h : ℕ) : ℝ) ^ c
  set N_h : ℕ := ⌊x_h⌋₊
  have hmh_ge2 : (2 : ℝ) ≤ ((m + h : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + h)
  have hxh_ge1 : (1 : ℝ) ≤ x_h := Real.one_le_rpow (by linarith) hc_pos.le
  have hNh_pos : 1 ≤ N_h := Nat.floor_pos.mpr hxh_ge1
  have hNh_int_cast : (⌊x_h⌋ : ℤ) = (N_h : ℤ) := Int.natCast_floor_eq_floor (by positivity) |>.symm
  have hNh_cong : (N_h : ℤ) ≡ (r : ℤ) + (h : ℤ) [ZMOD (R : ℤ)] := by
    rw [← hNh_int_cast]
    exact hm_mod h hh
  obtain ⟨hNh_ge_div, htot_eq⟩ := totient_div_eq_of_modEq_R hH hH_lt_L
    (fun k hk ↦ (hP_props k hk).1) hP_disj hP_le_L hr_lt hr_ge hr_cong hr_dvd_M₀ hh hNh_pos hNh_cong
  -- Bound the tail product over primes $p > L$ by $1 / 2$ via Lemma 4.
  have hNh_ge_Nmert : N_mert ≤ N_h := by
    have hL_le_mul : P_all * (N_mert + 1) ≤ R := hNmert_le.trans hL_le_R
    have hNmert_le_div : N_mert ≤ R / P_all := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < P_all)]
      nlinarith
    exact hNmert_le_div.trans hNh_ge_div
  have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by
    have : 2 ≤ L := hL_prime.two_le
    exact_mod_cast (by omega : 2 ≤ R)
  have hR_pos_real : (0 : ℝ) < (R : ℝ) := by linarith
  have hmh_le_2Rβ : ((m + h : ℕ) : ℝ) ≤ 2 * (R : ℝ) ^ linApproxExp c := by
    have hR_le_Rβ : (R : ℝ) ≤ (R : ℝ) ^ linApproxExp c := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (R : ℝ)) hβ_gt1.le
    have hh_le_Rβ : (h : ℝ) ≤ (R : ℝ) ^ linApproxExp c := by
      have hh_lt_R : (h : ℝ) < (R : ℝ) := by
        exact_mod_cast (hhH.trans_lt (hH_lt_L.trans_le hL_le_R))
      linarith
    push_cast
    linarith
  have hNh_le_Rpow : (N_h : ℝ) ≤ (R : ℝ) ^ (linApproxExp c * c + 1) := by
    have hNh_le_xh : (N_h : ℝ) ≤ x_h := Nat.floor_le (by positivity)
    have hxh_le : x_h ≤ (2 : ℝ) ^ c * (R : ℝ) ^ (linApproxExp c * c) := by
      dsimp only [x_h]
      calc ((m + h : ℕ) : ℝ) ^ c
          ≤ (2 * (R : ℝ) ^ linApproxExp c) ^ c :=
            Real.rpow_le_rpow (by positivity) hmh_le_2Rβ hc_pos.le
        _ = (2 : ℝ) ^ c * ((R : ℝ) ^ linApproxExp c) ^ c :=
            Real.mul_rpow zero_le_two (by positivity)
        _ = (2 : ℝ) ^ c * (R : ℝ) ^ (linApproxExp c * c) := by
            rw [← Real.rpow_mul hR_pos_real.le]
    have h2c_le_R : (2 : ℝ) ^ c ≤ (R : ℝ) :=
      h2c_lt_L.le.trans (Nat.cast_le.mpr hL_le_R)
    have hsplit : (R : ℝ) ^ (linApproxExp c * c + 1) =
        (R : ℝ) * (R : ℝ) ^ (linApproxExp c * c) := by
      rw [Real.rpow_add hR_pos_real, Real.rpow_one, mul_comm]
    calc (N_h : ℝ) ≤ x_h := hNh_le_xh
      _ ≤ (2 : ℝ) ^ c * (R : ℝ) ^ (linApproxExp c * c) := hxh_le
      _ ≤ (R : ℝ) * (R : ℝ) ^ (linApproxExp c * c) :=
          mul_le_mul_of_nonneg_right h2c_le_R (by positivity)
      _ = (R : ℝ) ^ (linApproxExp c * c + 1) := hsplit.symm
  have hlog_R_le : Real.log (R : ℝ) ≤ (2 + Real.log (H.factorial : ℝ)) * (L : ℝ) := by
    have hQ_le_all : Q_mid ≤ ∏ p ∈ Nat.primesLE L, p :=
      Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset fun p hp _ ↦
        (Nat.prime_of_mem_primesLE hp).one_le
    have hR_le_prod : (R : ℝ) ≤ (H.factorial : ℝ) * ∏ p ∈ Nat.primesLE L, (p : ℝ) := by
      have hnat : R ≤ H.factorial * ∏ p ∈ Nat.primesLE L, p :=
        Nat.mul_le_mul_left H.factorial hQ_le_all
      have hcast : ((H.factorial * ∏ p ∈ Nat.primesLE L, p : ℕ) : ℝ) =
          (H.factorial : ℝ) * ∏ p ∈ Nat.primesLE L, (p : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_prod]
      exact (Nat.cast_le.mpr hnat).trans_eq hcast
    have htheta : Real.log (∏ p ∈ Nat.primesLE L, (p : ℝ)) ≤ Real.log 4 * (L : ℝ) := by
      rw [Real.log_prod (fun p hp ↦
        Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero),
        ← Chebyshev.theta_eq_sum_primesLE_log]
      exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg L)
    have hlog4_le2 : Real.log 4 ≤ 2 := by
      have h4_eq : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4_eq, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
      push_cast; linarith
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_prime.one_le
    have hfac_ge1 : (1 : ℝ) ≤ (H.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos H)
    have hlog_fac_nn : 0 ≤ Real.log (H.factorial : ℝ) := Real.log_nonneg hfac_ge1
    have hlog1 := Real.log_le_log hR_pos_real hR_le_prod
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun p hp ↦
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero)] at hlog1
    have hmul_log4 : Real.log 4 * (L : ℝ) ≤ 2 * (L : ℝ) :=
      mul_le_mul_of_nonneg_right hlog4_le2 (Nat.cast_nonneg L)
    have hmul_fac : Real.log (H.factorial : ℝ) ≤ Real.log (H.factorial : ℝ) * (L : ℝ) :=
      le_mul_of_one_le_right hlog_fac_nn hL_ge1
    linarith
  have hlog_Nh_le : Real.log (N_h : ℝ) ≤ K_c * (L : ℝ) := by
    have hlog_Nh := Real.log_le_log (by exact_mod_cast hNh_pos) hNh_le_Rpow
    rw [Real.log_rpow hR_pos_real] at hlog_Nh
    have hexp_pos : 0 < linApproxExp c * c + 1 := by positivity
    have hprod_le : (linApproxExp c * c + 1) * (2 + Real.log (H.factorial : ℝ)) ≤ K_c :=
      le_max_right 1 _
    calc Real.log (N_h : ℝ)
        ≤ (linApproxExp c * c + 1) * Real.log (R : ℝ) := hlog_Nh
      _ ≤ (linApproxExp c * c + 1) * ((2 + Real.log (H.factorial : ℝ)) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_R_le hexp_pos.le
      _ = ((linApproxExp c * c + 1) * (2 + Real.log (H.factorial : ℝ))) * (L : ℝ) := by ring
      _ ≤ K_c * (L : ℝ) := mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg L)
  have hlog_Nh_rpow_le_L : (Real.log (N_h : ℝ)) ^ (3 / 4 : ℝ) ≤ (L : ℝ) := by
    have hL_pos_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_prime.pos
    have hKL_pos : 0 < K_c * (L : ℝ) := mul_pos hKc_pos hL_pos_real
    have hrpow_KL_le_L : (K_c * (L : ℝ)) ^ (3 / 4 : ℝ) ≤ (L : ℝ) := by
      rw [← pow_le_pow_iff_left₀ (by positivity) hL_pos_real.le (by decide : 4 ≠ 0),
        ← Real.rpow_natCast ((K_c * (L : ℝ)) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hKL_pos.le]
      have hexp : (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = (3 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast, mul_pow]
      have hKc_ge1 : (1 : ℝ) ≤ K_c := le_max_left 1 _
      have hKc3_le_L : K_c ^ (3 : ℕ) ≤ (L : ℝ) :=
        (pow_le_pow_right₀ hKc_ge1 (by decide : 3 ≤ 4)).trans hKc4_le_L
      have hL3 : (L : ℝ) ^ (3 : ℕ) ≤ (L : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by exact_mod_cast hL_prime.one_le) (by decide)
      have : K_c ^ (3 : ℕ) * (L : ℝ) ^ (3 : ℕ) ≤ (L : ℝ) * (L : ℝ) ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_right hKc3_le_L (by positivity)
      linarith [show (L : ℝ) * (L : ℝ) ^ (3 : ℕ) = (L : ℝ) ^ 4 by ring]
    exact (Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hNh_pos)) hlog_Nh_le
      (by norm_num)).trans hrpow_KL_le_L
  have htail_ge : (1 / 2 : ℝ) ≤
      ∏ p ∈ N_h.primeFactors.filter (L < ·), (1 - 1 / (p : ℝ)) := by
    refine (hN_mert N_h hNh_ge_Nmert).trans ?_
    have hsub : N_h.primeFactors.filter (L < ·) ⊆
        N_h.primeFactors.filter (fun p : ℕ ↦ (Real.log (N_h : ℝ)) ^ (3 / 4 : ℝ) ≤ (p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp_gt_L⟩
      have hp_gt_real : (L : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt_L
      exact Finset.mem_filter.mpr ⟨hp_pf, hlog_Nh_rpow_le_L.trans hp_gt_real.le⟩
    rw [← Finset.prod_sdiff hsub]
    have hs_nn : 0 ≤ ∏ p ∈ N_h.primeFactors.filter (L < ·), (1 - 1 / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp ↦ by
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        linarith [div_le_one_of_le₀ (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ p)
          (Nat.cast_pos.mpr hpr.pos).le]
    have hdiff_le : ∏ p ∈ N_h.primeFactors.filter
        (fun p : ℕ ↦ (Real.log (N_h : ℝ)) ^ (3 / 4 : ℝ) ≤ (p : ℝ)) \
        N_h.primeFactors.filter (L < ·), (1 - 1 / (p : ℝ)) ≤ 1 :=
      Finset.prod_le_one₀ (fun p hp ↦ by
        have hpr := Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp (Finset.sdiff_subset hp)).1
        linarith [div_le_one_of_le₀ (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ p)
          (Nat.cast_pos.mpr hpr.pos).le])
        (fun _ _ ↦ sub_le_self _ (by positivity))
    exact (mul_le_mul_of_nonneg_right hdiff_le hs_nn).trans_eq (one_mul _)
  have htail_le1 : ∏ p ∈ N_h.primeFactors.filter (L < ·), (1 - 1 / (p : ℝ)) ≤ 1 :=
    Finset.prod_le_one₀ (fun p hp ↦ by
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      linarith [div_le_one_of_le₀ (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ p)
        (Nat.cast_pos.mpr hpr.pos).le])
      (fun _ _ ↦ sub_le_self _ (by positivity))
  -- Combine with $2 / H \le (\varphi(h) / h)(\varphi(P_h) / P_h) \le 3 / H$.
  have hmid_lb := (hP_props h hh).2.1
  have hmid_ub := (hP_props h hh).2.2
  have hmid_nn : 0 ≤ ((Nat.totient h : ℝ) / (h : ℝ)) * (∏ p ∈ P h, (1 - 1 / (p : ℝ))) :=
    le_trans (by positivity) hmid_lb
  rw [htot_eq]
  refine ⟨?_, ?_⟩
  · calc 1 / (H : ℝ) = (2 / (H : ℝ)) * (1 / 2 : ℝ) := by ring
      _ ≤ (((Nat.totient h : ℝ) / (h : ℝ)) * (∏ p ∈ P h, (1 - 1 / (p : ℝ)))) *
            (∏ p ∈ N_h.primeFactors.filter (L < ·), (1 - 1 / (p : ℝ))) :=
          mul_le_mul hmid_lb htail_ge (by norm_num) hmid_nn
  · calc (((Nat.totient h : ℝ) / (h : ℝ)) * (∏ p ∈ P h, (1 - 1 / (p : ℝ)))) *
          (∏ p ∈ N_h.primeFactors.filter (L < ·), (1 - 1 / (p : ℝ)))
        ≤ (3 / (H : ℝ)) * 1 :=
          mul_le_mul hmid_ub htail_le1 (le_trans (by norm_num) htail_ge) (by positivity)
      _ = 3 / (H : ℝ) := mul_one _

private lemma dense_addCircle_sum_totient_div_floor_rpow_of_non_nat {c : ℝ} (hc : 1 < c)
    (hc_nat : ∀ k : ℕ, c ≠ (k : ℝ)) :
    Dense ((fun n : ℕ ↦
      ((∑ m ∈ Finset.Icc 1 n,
        (Nat.totient ⌊(m : ℝ) ^ c⌋₊ : ℝ) / (⌊(m : ℝ) ^ c⌋₊ : ℝ)) : UnitAddCircle)) ''
      Set.Ici 1) := by
  refine dense_addCircle_partialSum_of_forall_pos_exists_block fun ε hε ↦ ?_
  set H : ℕ := max 21 (⌈3 / ε⌉₊ + 1)
  have hH21 : 21 ≤ H := le_max_left 21 _
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3_div_lt : 3 / (H : ℝ) < ε := by
    have hceil_lt : 3 / ε < (H : ℝ) :=
      (Nat.le_ceil (3 / ε)).trans_lt (by exact_mod_cast (by omega : ⌈3 / ε⌉₊ < H))
    rw [div_lt_iff₀ hε] at hceil_lt
    rw [div_lt_iff₀ hH_pos]
    linarith [mul_comm ε (H : ℝ)]
  obtain ⟨m, hm1, hblock⟩ := exists_block_totient_div_floor_rpow hc hc_nat hH21
  refine ⟨m, H, hm1, by omega, fun h hh ↦ ?_, ?_⟩
  · refine ⟨?_, (hblock h hh).2.trans_lt h3_div_lt⟩
    exact le_trans (by positivity) (hblock h hh).1
  · calc (1 : ℝ) = (H : ℝ) * (1 / (H : ℝ)) := (mul_one_div_cancel hH_pos.ne').symm
      _ = ∑ _h ∈ Finset.Icc 1 H, (1 / (H : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul]
      _ ≤ ∑ h ∈ Finset.Icc 1 H,
            (Nat.totient ⌊((m + h : ℕ) : ℝ) ^ c⌋₊ : ℝ) / (⌊((m + h : ℕ) : ℝ) ^ c⌋₊ : ℝ) :=
          Finset.sum_le_sum fun h hh ↦ (hblock h hh).1

private lemma dense_addCircle_sum_totient_div_floor_rpow_of_nat {k : ℕ} (hk : 2 ≤ k) :
    Dense ((fun n : ℕ ↦
      ((∑ m ∈ Finset.Icc 1 n,
        (Nat.totient ⌊(m : ℝ) ^ (k : ℝ)⌋₊ : ℝ) / (⌊(m : ℝ) ^ (k : ℝ)⌋₊ : ℝ)) : UnitAddCircle)) ''
      Set.Ici 1) := by
  set G : Polynomial ℤ := Polynomial.X ^ k
  have hdeg : 1 ≤ G.natDegree := by
    rw [Polynomial.natDegree_X_pow]
    omega
  have hpos : ∀ m : ℕ, 1 ≤ m → 0 < G.eval (m : ℤ) := fun m hm ↦ by
    simp only [G, Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_pos (by exact_mod_cast hm) k
  have hpoly := dense_addCircle_sum_totient_div_eval_poly hdeg hpos
  have hcongr : (fun n : ℕ ↦
      ((∑ m ∈ Finset.Icc 1 n,
        (Nat.totient (G.eval (m : ℤ)).toNat : ℝ) /
          ((G.eval (m : ℤ) : ℤ) : ℝ)) : UnitAddCircle)) =
      fun n : ℕ ↦
        ((∑ m ∈ Finset.Icc 1 n,
          (Nat.totient ⌊(m : ℝ) ^ (k : ℝ)⌋₊ : ℝ) /
            (⌊(m : ℝ) ^ (k : ℝ)⌋₊ : ℝ)) : UnitAddCircle) := by
    ext n
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (fun x : ℝ ↦ (x : UnitAddCircle)) ?_
    have heval : G.eval (m : ℤ) = ((m ^ k : ℕ) : ℤ) := by
      simp [G]
    have hfl : ⌊(m : ℝ) ^ (k : ℝ)⌋₊ = m ^ k := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.floor_natCast (m ^ k)
    rw [heval, Int.toNat_natCast (m ^ k), hfl, Int.cast_natCast (m ^ k), Nat.cast_pow]
  rwa [hcongr] at hpoly

/-- **Theorem 2**: for every real number $c > 1$, the sequence of partial sums
$$\left(\sum_{m \le n} \frac{\varphi(\lfloor m^c \rfloor)}{\lfloor m^c \rfloor}\right)_{n \ge 1}$$
is dense modulo $1$ in `UnitAddCircle`. -/
theorem dense_addCircle_sum_totient_div_floor_rpow {c : ℝ} (hc : 1 < c) :
    Dense ((fun n : ℕ ↦
      ((∑ m ∈ Finset.Icc 1 n,
        (Nat.totient ⌊(m : ℝ) ^ c⌋₊ : ℝ) / (⌊(m : ℝ) ^ c⌋₊ : ℝ)) : UnitAddCircle)) ''
      Set.Ici 1) := by
  by_cases hnat : ∃ k : ℕ, c = (k : ℝ)
  · obtain ⟨k, rfl⟩ := hnat
    have hk2 : 2 ≤ k := by
      have hk1 : (1 : ℝ) < (k : ℝ) := hc
      exact_mod_cast hk1
    exact dense_addCircle_sum_totient_div_floor_rpow_of_nat hk2
  · push Not at hnat
    exact dense_addCircle_sum_totient_div_floor_rpow_of_non_nat hc hnat

private lemma dense_addCircle_coe_sum_totient_div_floor_rpow {c : ℝ} (hc : 1 < c) :
    Dense ((fun n : ℕ ↦
      (((∑ m ∈ Finset.Icc 1 n,
        (Nat.totient ⌊(m : ℝ) ^ c⌋₊ : ℝ) / (⌊(m : ℝ) ^ c⌋₊ : ℝ)) : ℝ) : UnitAddCircle)) ''
      Set.Ici 1) := by
  have h := dense_addCircle_sum_totient_div_floor_rpow hc
  have heq : (fun n : ℕ ↦
      (((∑ m ∈ Finset.Icc 1 n,
        (Nat.totient ⌊(m : ℝ) ^ c⌋₊ : ℝ) / (⌊(m : ℝ) ^ c⌋₊ : ℝ)) : ℝ) : UnitAddCircle)) =
      fun n : ℕ ↦
        ((∑ m ∈ Finset.Icc 1 n,
          (Nat.totient ⌊(m : ℝ) ^ c⌋₊ : ℝ) / (⌊(m : ℝ) ^ c⌋₊ : ℝ)) : UnitAddCircle) := by
    ext n; simp
  rwa [heq]

/-- Fractional-part closure formulation of Theorem 2: for every real $c > 1$,
$[0, 1)$ is contained in the closure of
$\bigl\{\bigl\{\sum_{m=1}^n \varphi(\lfloor m^c \rfloor) / \lfloor m^c \rfloor\bigr\} :
n \ge 1\bigr\}$ in $\mathbb{R}$. -/
theorem subset_closure_fract_sum_totient_div_floor_rpow {c : ℝ} (hc : 1 < c) :
    Set.Ico (0 : ℝ) 1 ⊆
      closure ((fun n : ℕ ↦
        Int.fract (∑ m ∈ Finset.Icc 1 n,
          (Nat.totient ⌊(m : ℝ) ^ c⌋₊ : ℝ) / (⌊(m : ℝ) ^ c⌋₊ : ℝ))) '' Set.Ici 1) :=
  (subset_closure_fract_image_Ici_iff_dense_addCircle _).mpr
    (dense_addCircle_coe_sum_totient_div_floor_rpow hc)

/-- Quantitative $\varepsilon$-approximation formulation of Theorem 2: for every
real $c > 1$, every $\alpha \in [0, 1)$, and every $\varepsilon > 0$, there exists $n \ge 1$ with
$\bigl|\bigl\{\sum_{m=1}^n \varphi(\lfloor m^c \rfloor) / \lfloor m^c \rfloor\bigr\} - \alpha\bigr|
< \varepsilon$. -/
theorem exists_ge_one_abs_fract_sum_totient_div_floor_rpow_sub_lt {c : ℝ} (hc : 1 < c)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      |Int.fract (∑ m ∈ Finset.Icc 1 n,
          (Nat.totient ⌊(m : ℝ) ^ c⌋₊ : ℝ) / (⌊(m : ℝ) ^ c⌋₊ : ℝ)) - α| < ε :=
  (dense_addCircle_image_Ici_iff_forall_Ico _).mp
    (dense_addCircle_coe_sum_totient_div_floor_rpow hc) α hα ε hε

/-- Concrete non-degenerate Segal--Piatetski-Shapiro instantiation at $c = 3 / 2$: the sequence
$\bigl(\sum_{m=1}^n \varphi(\lfloor m^{3/2} \rfloor) / \lfloor m^{3/2} \rfloor \bmod 1\bigr)$
for $n \ge 1$ is dense in `UnitAddCircle`. -/
theorem dense_addCircle_sum_totient_div_floor_rpow_three_halves :
    Dense ((fun n : ℕ ↦
      ((∑ m ∈ Finset.Icc 1 n,
        (Nat.totient ⌊(m : ℝ) ^ (3 / 2 : ℝ)⌋₊ : ℝ) /
          (⌊(m : ℝ) ^ (3 / 2 : ℝ)⌋₊ : ℝ)) : UnitAddCircle)) ''
      Set.Ici 1) :=
  dense_addCircle_sum_totient_div_floor_rpow (by norm_num)

/-- Concrete integer instantiation at $c = 2$: the sequence
$\bigl(\sum_{m=1}^n \varphi(m^2) / m^2 \bmod 1\bigr)_{n \ge 1}$ is dense in `UnitAddCircle`. -/
theorem dense_addCircle_sum_totient_div_sq :
    Dense ((fun n : ℕ ↦
      ((∑ m ∈ Finset.Icc 1 n,
        (Nat.totient ⌊(m : ℝ) ^ (2 : ℝ)⌋₊ : ℝ) /
          (⌊(m : ℝ) ^ (2 : ℝ)⌋₊ : ℝ)) : UnitAddCircle)) ''
      Set.Ici 1) :=
  dense_addCircle_sum_totient_div_floor_rpow (by norm_num)

end MainTheorem

end Papers.arxiv_2104_11701
