module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Computations regarding
   certain graphs associated to finite polar spaces", arXiv:2105.12616,
   https://arxiv.org/abs/2105.12616. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12616.CardinalityComparison
public import Papers.arxiv_2105_12616.DegreeFormulas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special-Case Rank Comparison for Finite Polar Spaces

This module formalizes Section 2.3 of Antonio Pasini, *"Computations regarding certain graphs
associated to finite polar spaces"*, `arXiv:2105.12616v1`:

- The index bounds `\eqref{com spec 1}` when $|\Delta_i| = |\Delta_{n-2}|$ and the narrowed
  range $n - 2 \le 2 i \le n$ when $(n - 2)/2 \le i < n - 2$ and $|\Delta_i| \le |\Delta_{n-2}|$.
- The even-rank inductive argument (`\eqref{1 bis}`–`\eqref{5 bis}`) for $n = 2m$ ($m \ge 6$),
  the odd-rank bound for $n = 2m + 1$ ($m \ge 6$), and all small-rank comparison tables
  ($2 \le m \le 5$).
- Proposition `res com 2`: for $(n - 2)/2 \le i < n - 2$, $|\Delta_i| = |\Delta_{n-2}|$ if and
  only if $n = 5$, $i = 2$, and $t = s$, together with the polar-space version on
  `Nat.card (RankSubspace P L _)`.
- The special-case degree formulas and strict inequalities $\kappa_3 < \kappa_2$,
  $\chi_3 < \chi_2$ (with the repaired formula for $\chi_2$), and $\xi_3 < \xi_2$ at
  $(n, t) = (5, s)$.
-/

public section

namespace Papers.arxiv_2105_12616

open PolarSpace

section ComSpecOne

/-- Cleared integer form of `\eqref{com spec 1}`: if `delta n s t i = delta n s t (n - 2)` with
`i < n - 2` and `3 ≤ n`, then `n + logHalfIndex s t ≤ 3 * i + 2` and
`3 * i ≤ n + logHalfIndex s t + 2`. -/
theorem com_spec_1_int {n s t i : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) (hi : i < n - 2)
    (heq : delta n s t i = delta n s t (n - 2)) :
    n + logHalfIndex s t ≤ 3 * i + 2 ∧ 3 * i ≤ n + logHalfIndex s t + 2 := by
  have h1 := res_com_1_int hs h hi (by omega) heq; omega

/-- Equation `\eqref{com spec 1}`: if `delta n s t i = delta n s t (n - 2)` with `i < n - 2`
and `3 ≤ n`, then `n + 2 * log_s t - 2 ≤ 3 * i ≤ n + 2 * log_s t + 2`. -/
theorem com_spec_1 {n s t i : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) (hi : i < n - 2)
    (heq : delta n s t i = delta n s t (n - 2)) :
    (n : ℝ) + 2 * Real.logb (s : ℝ) (t : ℝ) - 2 ≤ 3 * (i : ℝ) ∧
      3 * (i : ℝ) ≤ (n : ℝ) + 2 * Real.logb (s : ℝ) (t : ℝ) + 2 := by
  obtain ⟨hlo, hhi⟩ := com_spec_1_int hn hs h hi heq
  have hlo' : ((n + logHalfIndex s t : ℕ) : ℝ) ≤ ((3 * i + 2 : ℕ) : ℝ) := by exact_mod_cast hlo
  have hhi' : ((3 * i : ℕ) : ℝ) ≤ ((n + logHalfIndex s t + 2 : ℕ) : ℝ) := by exact_mod_cast hhi
  rw [two_mul_logb_eq_logHalfIndex hs h]; push_cast at hlo' hhi'
  exact ⟨by linarith, by linarith⟩

/-- Narrowed index bounds for Proposition `\ref{res com 2}`: when `n ≤ 2 * i + 2`, `i < n - 2`,
and `delta n s t i ≤ delta n s t (n - 2)`, necessarily `n - 2 ≤ 2 * i ∧ 2 * i ≤ n`. -/
theorem res_com_2_index_bounds {n s t i : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) (hni : n ≤ 2 * i + 2) (hi : i < n - 2)
    (hle : delta n s t i ≤ delta n s t (n - 2)) :
    n - 2 ≤ 2 * i ∧ 2 * i ≤ n := by
  have h3 := lemma_com_3_int hs h hi (by omega) hle
  have h4 := logHalfIndex_le_four s t; omega

end ComSpecOne

section EvenInduction

private lemma int_pow_sub_one_pos {s : ℕ} (hs : 2 ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℤ) < (s : ℤ) ^ k - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (by omega : 1 < s)) (by omega))

private lemma delta_lt_rev_iff_prod_gt {n s t i j : ℕ} (hs : 2 ≤ s) (hij : i ≤ j)
    (hj : j < n) :
    delta n s t i < delta n s t j ↔
      ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) <
        ∏ u ∈ Finset.Icc (i + 1) j, ((s ^ (n - u - 1) * t + 1) * (s ^ (n - u) - 1)) := by
  rw [← not_le, delta_ge_iff_prod_le hs hij hj, not_le]

private lemma prod_Icc_le_of_le {n s t₁ t₂ a b : ℕ} (ht : t₁ ≤ t₂) :
    ∏ u ∈ Finset.Icc a b, ((s ^ (n - u - 1) * t₁ + 1) * (s ^ (n - u) - 1)) ≤
      ∏ u ∈ Finset.Icc a b, ((s ^ (n - u - 1) * t₂ + 1) * (s ^ (n - u) - 1)) :=
  Finset.prod_le_prod fun _ _ ↦ Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_left _ ht))

private lemma prod_Icc_two (f : ℕ → ℕ) (a : ℕ) :
    ∏ u ∈ Finset.Icc a (a + 1), f u = f a * f (a + 1) := by
  rw [show Finset.Icc a (a + 1) = {a, a + 1} by ext x; simp; omega, Finset.prod_pair (by omega)]

private lemma prod_Icc_three (f : ℕ → ℕ) (a : ℕ) :
    ∏ u ∈ Finset.Icc a (a + 2), f u = f a * (f (a + 1) * f (a + 2)) := by
  rw [show Finset.Icc a (a + 2) = insert a (Finset.Icc (a + 1) (a + 2)) by ext x; simp; omega,
    Finset.prod_insert (by simp), prod_Icc_two]

private lemma prod_Icc_four (f : ℕ → ℕ) (a : ℕ) :
    ∏ u ∈ Finset.Icc a (a + 3), f u = f a * (f (a + 1) * (f (a + 2) * f (a + 3))) := by
  rw [show Finset.Icc a (a + 3) = insert a (Finset.Icc (a + 1) (a + 3)) by ext x; simp; omega,
    Finset.prod_insert (by simp), prod_Icc_three]

private lemma even_m6_base {s : ℕ} (hs : 2 ≤ s) :
    ((s ^ 5 + 1) * (s ^ 4 - 1)) *
        (((s ^ 4 + 1) * (s ^ 3 - 1)) * ((s ^ 6 + 1) * (s ^ 5 - 1))) *
        (((s ^ 3 + 1) * (s ^ 2 - 1)) * ((s ^ 7 + 1) * (s ^ 6 - 1))) <
      (s ^ 9 - 1) * ((s ^ 8 - 1) * (s ^ 10 - 1)) * ((s ^ 7 - 1) * (s ^ 11 - 1)) := by
  have hp (k : ℕ) : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  have hp1 : (s ^ 5 + 1) * (s ^ 4 - 1) < s ^ 9 - 1 := by
    zify [hp 4, hp 9]
    rw [← sub_pos, show ((s : ℤ) ^ 9 - 1) - ((s : ℤ) ^ 5 + 1) * ((s : ℤ) ^ 4 - 1) =
      (s : ℤ) ^ 4 * (s - 1) by ring]
    exact mul_pos (by positivity) (by omega)
  have hp2 :
      (s ^ 4 + 1) * (s ^ 3 - 1) * ((s ^ 6 + 1) * (s ^ 5 - 1)) < (s ^ 8 - 1) * (s ^ 10 - 1) := by
    zify [hp 3, hp 5, hp 8, hp 10]
    rw [← sub_pos, show ((s : ℤ) ^ 8 - 1) * ((s : ℤ) ^ 10 - 1) -
        ((s : ℤ) ^ 4 + 1) * ((s : ℤ) ^ 3 - 1) * (((s : ℤ) ^ 6 + 1) * ((s : ℤ) ^ 5 - 1)) =
        ((s : ℤ) ^ 4 + 1) * ((s : ℤ) ^ 5 - 1) *
          ((s : ℤ) ^ 3 * ((s : ℤ) ^ 2 + 1) * (s - 1)) by ring]
    exact mul_pos (mul_pos (by positivity) (int_pow_sub_one_pos hs (by omega)))
      (mul_pos (mul_pos (by positivity) (by positivity)) (by omega))
  have hp3 :
      (s ^ 3 + 1) * (s ^ 2 - 1) * ((s ^ 7 + 1) * (s ^ 6 - 1)) < (s ^ 7 - 1) * (s ^ 11 - 1) := by
    zify [hp 2, hp 6, hp 7, hp 11]
    rw [← sub_pos, show ((s : ℤ) ^ 7 - 1) * ((s : ℤ) ^ 11 - 1) -
        ((s : ℤ) ^ 3 + 1) * ((s : ℤ) ^ 2 - 1) * (((s : ℤ) ^ 7 + 1) * ((s : ℤ) ^ 6 - 1)) =
        (s : ℤ) ^ 15 * (s - 1) + (s : ℤ) ^ 10 * (((s : ℤ) ^ 2 - 2) * (s + 1) + 1) +
          (s : ℤ) ^ 7 * (s * (2 * s - 1) - 2) + (s : ℤ) ^ 3 * ((s : ℤ) ^ 3 - 1) +
          (s : ℤ) ^ 5 + (s : ℤ) ^ 2 by ring]
    have h2 : (0 : ℤ) ≤ (s : ℤ) ^ 10 * (((s : ℤ) ^ 2 - 2) * (s + 1) + 1) :=
      mul_nonneg (by positivity) (by nlinarith)
    have h3 : (0 : ℤ) ≤ (s : ℤ) ^ 7 * (s * (2 * s - 1) - 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith [mul_nonneg (by positivity : (0 : ℤ) ≤ (s : ℤ) ^ 15) (by omega : 0 ≤ (s : ℤ) - 1),
      mul_nonneg (by positivity : (0 : ℤ) ≤ (s : ℤ) ^ 3)
        (int_pow_sub_one_pos hs (by omega : 1 ≤ 3)).le,
      show (0 : ℤ) < (s : ℤ) ^ 5 + (s : ℤ) ^ 2 by positivity]
  exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hp1 hp2) hp3

private lemma even_step_factor_lt {s m : ℕ} (hm : 6 ≤ m) (hs : 2 ≤ s) :
    (s ^ (m + 2) + 1) * (s ^ (m + 1) - 1) ^ 2 < (s ^ (2 * m) - 1) * (s ^ (2 * m + 1) - 1) := by
  have h1 : s ^ (m + 2) + 1 < s ^ (m + 3) := by
    have hp : 1 < s ^ (m + 2) := one_lt_pow₀ (by omega) (by omega)
    have hmul : 2 * s ^ (m + 2) ≤ s ^ (m + 3) := by
      rw [show m + 3 = (m + 2) + 1 by omega, pow_succ s (m + 2)]; nlinarith
    omega
  have h2 : (s ^ (m + 1) - 1) ^ 2 < s ^ (2 * m + 2) := by
    have hsq := Nat.pow_lt_pow_left
      (Nat.sub_lt (pow_pos (by omega) _) Nat.one_pos : s ^ (m + 1) - 1 < s ^ (m + 1))
      (by omega : 2 ≠ 0)
    rwa [← pow_mul, show (m + 1) * 2 = 2 * m + 2 by omega] at hsq
  have hL : (s ^ (m + 2) + 1) * (s ^ (m + 1) - 1) ^ 2 < s ^ (3 * m + 5) := by
    calc (s ^ (m + 2) + 1) * (s ^ (m + 1) - 1) ^ 2 < s ^ (m + 3) * s ^ (2 * m + 2) :=
          Nat.mul_lt_mul'' h1 h2
      _ = s ^ (3 * m + 5) := by rw [← pow_add, show m + 3 + (2 * m + 2) = 3 * m + 5 by omega]
  have hsub (k : ℕ) : s ^ k ≤ s ^ (k + 1) - 1 := by
    have hp : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
    have h2k : 2 * s ^ k ≤ s ^ (k + 1) := by rw [pow_succ]; nlinarith
    omega
  have h2m1 := hsub (2 * m - 1); rw [show 2 * m - 1 + 1 = 2 * m by omega] at h2m1
  have hR : s ^ (4 * m - 1) ≤ (s ^ (2 * m) - 1) * (s ^ (2 * m + 1) - 1) :=
    le_trans (by rw [← pow_add, show 2 * m - 1 + 2 * m = 4 * m - 1 by omega])
      (Nat.mul_le_mul h2m1 (hsub (2 * m)))
  exact lt_of_lt_of_le hL (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hR)

private lemma prod_even_upper_lt {s m : ℕ} (hm : 6 ≤ m) (hs : 2 ≤ s) :
    ∏ v ∈ Finset.Icc 2 m, ((s ^ (v + 1) + 1) * (s ^ v - 1)) <
      ∏ v ∈ Finset.Icc 2 m, (s ^ (v + m - 1) - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show Finset.Icc 2 6 = insert 2 (Finset.Icc 3 6) by decide,
      Finset.prod_insert (by decide), prod_Icc_four,
      Finset.prod_insert (by decide), prod_Icc_four]
    simp only [Nat.reduceAdd, Nat.reduceSub]
    exact lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq (even_m6_base hs) (by ring))
  | succ k hk ih =>
    have hL_split : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hR_mul :
        (∏ v ∈ Finset.Icc 2 (k + 1), (s ^ (v + (k + 1) - 1) - 1)) * (s ^ (k + 1) - 1) =
          (∏ v ∈ Finset.Icc 2 k, (s ^ (v + k - 1) - 1)) *
            ((s ^ (2 * k) - 1) * (s ^ (2 * k + 1) - 1)) := by
      have hsh : ∏ v ∈ Finset.Icc 2 (k + 1), (s ^ (v + (k + 1) - 1) - 1) =
          ∏ v ∈ Finset.Icc 3 (k + 2), (s ^ (v + k - 1) - 1) :=
        Finset.prod_bij (fun v _ ↦ v + 1)
          (fun v hv ↦ by simp only [Finset.mem_Icc] at hv ⊢; omega) (fun _ _ _ _ h ↦ by omega)
          (fun w hw ↦ by simp only [Finset.mem_Icc] at hw; exact ⟨w - 1, by simp; omega, by omega⟩)
          (fun v _ ↦ by congr 2; omega)
      have h2 : Finset.Icc 2 (k + 2) = insert 2 (Finset.Icc 3 (k + 2)) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have htop : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2_prod : (s ^ (k + 1) - 1) * ∏ v ∈ Finset.Icc 3 (k + 2), (s ^ (v + k - 1) - 1) =
          ∏ v ∈ Finset.Icc 2 (k + 2), (s ^ (v + k - 1) - 1) := by
        rw [h2, Finset.prod_insert (by simp), show 2 + k - 1 = k + 1 by omega]
      rw [hsh, mul_comm, h2_prod, htop, Finset.prod_insert (by simp), hL_split,
        Finset.prod_insert (by simp), show k + 1 + k - 1 = 2 * k by omega,
        show k + 2 + k - 1 = 2 * k + 1 by omega]; ring
    have hmul :
        (∏ v ∈ Finset.Icc 2 (k + 1), ((s ^ (v + 1) + 1) * (s ^ v - 1))) * (s ^ (k + 1) - 1) <
          (∏ v ∈ Finset.Icc 2 (k + 1), (s ^ (v + (k + 1) - 1) - 1)) * (s ^ (k + 1) - 1) := by
      nth_rw 1 [hL_split]; rw [Finset.prod_insert (by simp), hR_mul]
      rw [show (((s ^ (k + 1 + 1) + 1) * (s ^ (k + 1) - 1)) *
          ∏ v ∈ Finset.Icc 2 k, ((s ^ (v + 1) + 1) * (s ^ v - 1))) * (s ^ (k + 1) - 1) =
        (∏ v ∈ Finset.Icc 2 k, ((s ^ (v + 1) + 1) * (s ^ v - 1))) *
          ((s ^ (k + 2) + 1) * (s ^ (k + 1) - 1) ^ 2) by ring]
      exact Nat.mul_lt_mul'' ih (even_step_factor_lt hk hs)
    exact Nat.lt_of_mul_lt_mul_right hmul

private lemma prod_Icc_reflect_sq {n s i j : ℕ} (hnj : j < n) :
    ∏ u ∈ Finset.Icc (i + 1) j, ((s ^ (n - u - 1) * s ^ 2 + 1) * (s ^ (n - u) - 1)) =
      ∏ v ∈ Finset.Icc (n - j) (n - i - 1), ((s ^ (v + 1) + 1) * (s ^ v - 1)) := by
  rw [prod_Icc_reflect_eq (t := s ^ 2) hnj]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  simp only [Finset.mem_Icc] at hv
  rw [← pow_add, show v - 1 + 2 = v + 1 by omega]

private lemma prod_Icc_shift_sub_one (s m k : ℕ) (hm : 2 ≤ m) :
    ∏ u ∈ Finset.Icc (m + k) (2 * m + k - 2), (s ^ (u + 1) - 1) =
      ∏ v ∈ Finset.Icc 2 m, (s ^ (v + m + k - 1) - 1) :=
  Finset.prod_bij (fun u _ ↦ u - (m + k) + 2)
    (fun u hu ↦ by simp only [Finset.mem_Icc] at hu ⊢; omega)
    (fun u₁ hu₁ u₂ hu₂ _ ↦ by simp only [Finset.mem_Icc] at hu₁ hu₂; omega)
    (fun v hv ↦ by
      simp only [Finset.mem_Icc] at hv; exact ⟨v + m + k - 2, by simp; omega, by omega⟩)
    (fun u hu ↦ by simp only [Finset.mem_Icc] at hu; congr 2; omega)

/-- Even-case inductive bound `\eqref{1 bis}`–`\eqref{5 bis}`: for `6 ≤ m`, `2 ≤ s`,
`t ≤ s ^ 2`, `delta (2 * m) s t (2 * m - 2) < delta (2 * m) s t (m - 1)`. -/
theorem delta_even_pred_gt_of_six_le {m s t : ℕ} (hm : 6 ≤ m) (hs : 2 ≤ s)
    (ht2 : t ≤ s ^ 2) :
    delta (2 * m) s t (2 * m - 2) < delta (2 * m) s t (m - 1) := by
  rw [delta_lt_iff_prod_lt hs (by omega : m - 1 ≤ 2 * m - 2) (by omega : 2 * m - 2 < 2 * m)]
  refine lt_of_le_of_lt (prod_Icc_le_of_le ht2) ?_
  rw [prod_Icc_reflect_sq (by omega : 2 * m - 2 < 2 * m),
    show 2 * m - (2 * m - 2) = 2 by omega, show 2 * m - (m - 1) - 1 = m by omega,
    show m - 1 + 1 = m + 0 by omega, show 2 * m - 2 = 2 * m + 0 - 2 by omega,
    prod_Icc_shift_sub_one s m 0 (by omega)]
  simpa using prod_even_upper_lt hm hs

/-- Even-case midpoint bound for `6 ≤ m`: `delta (2 * m) s t (2 * m - 2) < delta (2 * m) s t m`. -/
theorem delta_even_mid_gt_of_six_le {m s t : ℕ} (hm : 6 ≤ m) (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) :
    delta (2 * m) s t (2 * m - 2) < delta (2 * m) s t m := by
  have himax : m + 1 ≤ iMax (2 * m) s t := by
    rw [iMax_eq_div (by omega) hs h]; split_ifs <;> omega
  have hstep : delta (2 * m) s t (m - 1) < delta (2 * m) s t m := by
    by_cases htwin : t = s ∧ (2 * (2 * m)) % 3 = 1
    · rw [htwin.1]
      have hm_lt := (delta_lt_succ_iff_twin hs htwin.2 (by omega : (m - 1) + 1 < 2 * m)).mpr
        (by rw [htwin.1] at himax; omega)
      rwa [show m - 1 + 1 = m by omega] at hm_lt
    · have hne : s ≠ t ∨ (2 * (2 * m)) % 3 ≠ 1 := by
        by_contra hc; push Not at hc; exact htwin ⟨hc.1.symm, hc.2⟩
      have hm_lt := (delta_lt_succ_iff hs h (by omega : (m - 1) + 1 < 2 * m) hne).mpr (by omega)
      rwa [show m - 1 + 1 = m by omega] at hm_lt
  exact lt_trans (delta_even_pred_gt_of_six_le hm hs (le_sq_of_hasClassicalOrderRatio hs h)) hstep

end EvenInduction

section SmallRankAndOddCases

/-- Odd-case midpoint bound for `6 ≤ m` (in particular `m = 6, 7`):
`delta (2 * m + 1) s t (2 * m - 1) < delta (2 * m + 1) s t m`. -/
theorem delta_odd_mid_gt_of_six_le {m s t : ℕ} (hm : 6 ≤ m) (hs : 2 ≤ s)
    (ht2 : t ≤ s ^ 2) :
    delta (2 * m + 1) s t (2 * m - 1) < delta (2 * m + 1) s t m := by
  rw [delta_lt_iff_prod_lt hs (by omega : m ≤ 2 * m - 1) (by omega : 2 * m - 1 < 2 * m + 1)]
  refine lt_of_le_of_lt (prod_Icc_le_of_le ht2) ?_
  rw [prod_Icc_reflect_sq (by omega : 2 * m - 1 < 2 * m + 1),
    show 2 * m + 1 - (2 * m - 1) = 2 by omega, show 2 * m + 1 - m - 1 = m by omega,
    show 2 * m - 1 = 2 * m + 1 - 2 by omega,
    prod_Icc_shift_sub_one s m 1 (by omega)]
  have hR_le : ∏ v ∈ Finset.Icc 2 m, (s ^ (v + m - 1) - 1) ≤
      ∏ v ∈ Finset.Icc 2 m, (s ^ (v + m + 1 - 1) - 1) := Finset.prod_le_prod fun v _ ↦ by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ s) (by omega : v + m - 1 ≤ v + m + 1 - 1); omega
  exact lt_of_lt_of_le (prod_even_upper_lt hm hs) hR_le

private lemma exists_sq_eq_of_sq_eq_cube {s t : ℕ} (hs : 2 ≤ s) (h : t ^ 2 = s ^ 3) :
    ∃ u, 2 ≤ u ∧ s = u ^ 2 ∧ t = u ^ 3 := by
  have ht_pos : 0 < t := by nlinarith [pow_pos (by omega : 0 < s) 3]
  have hdvd2 : t ^ 2 ∣ (s ^ 2) ^ 2 := ⟨s, by rw [← pow_mul, h]; ring⟩
  obtain ⟨u, hu⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp hdvd2
  have hu2 : t ^ 2 * u ^ 2 = t ^ 2 * s := by
    calc t ^ 2 * u ^ 2 = (t * u) ^ 2 := by ring
      _ = (s ^ 2) ^ 2 := by rw [← hu]
      _ = t ^ 2 * s := by rw [h]; ring
  have hs_eq : s = u ^ 2 := (Nat.mul_left_cancel (pow_pos ht_pos 2) hu2).symm
  have hsq : t ^ 2 = (u ^ 3) ^ 2 := by rw [h, hs_eq, ← pow_mul, ← pow_mul]
  have ht_eq : t = u ^ 3 := Nat.pow_left_injective (by omega : 2 ≠ 0) hsq
  have hu2_le : 2 ≤ u := by
    by_contra hlt; have : u ≤ 1 := by omega
    rw [hs_eq] at hs; nlinarith
  exact ⟨u, hu2_le, hs_eq, ht_eq⟩

/-- Small-rank even table (`m = 2`, all columns `1 ≤ t`): `delta 4 s t 1 < delta 4 s t 2`. -/
theorem delta_even_pred_four {s t : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) :
    delta 4 s t 1 < delta 4 s t 2 := by
  rw [delta_lt_rev_iff_prod_gt hs (by omega : 1 ≤ 2) (by omega : 2 < 4)]
  refine lt_of_lt_of_le ?_ (prod_Icc_le_of_le ht)
  rw [Finset.Icc_self, Finset.prod_singleton, Finset.prod_singleton]
  simp only [Nat.reduceSub, Nat.reduceAdd, mul_one, pow_one]
  zify [Nat.one_le_pow 2 s (by omega), Nat.one_le_pow 3 s (by omega)]
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  rw [← sub_pos, show ((s : ℤ) + 1) * ((s : ℤ) ^ 2 - 1) - ((s : ℤ) ^ 3 - 1) = s * (s - 1) by ring]
  exact mul_pos (by omega) (by omega)

/-- Small-rank even table (`m = 3`, column `t = 1`): `delta 6 s 1 4 < delta 6 s 1 2`. -/
theorem delta_even_pred_six_one {s : ℕ} (hs : 2 ≤ s) :
    delta 6 s 1 4 < delta 6 s 1 2 := by
  rw [delta_lt_iff_prod_lt hs (by omega : 2 ≤ 4) (by omega : 4 < 6), prod_Icc_two, prod_Icc_two]
  simp only [Nat.reduceSub, Nat.reduceAdd, mul_one, pow_one]
  have hp (k : ℕ) : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
  zify [hp 2, hp 3, hp 4, hp 5]
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  rw [← sub_pos, show ((s : ℤ) ^ 4 - 1) * ((s : ℤ) ^ 5 - 1) -
      (((s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 3 - 1) * (((s : ℤ) + 1) * ((s : ℤ) ^ 2 - 1))) =
      ((s : ℤ) ^ 4 - 1) * ((s : ℤ) ^ 3 * (s * (s - 1) - 1) + s) by ring]
  exact mul_pos (int_pow_sub_one_pos hs (by omega))
    (add_pos (mul_pos (by positivity) (by nlinarith)) (by omega))

/-- Small-rank even table (`m = 3`, columns `t = s^{1/2}, s, s^{3/2}, s^2`):
`delta 6 s t 2 < delta 6 s t 4`. -/
theorem delta_even_pred_six_lt {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (ht1 : t ≠ 1) :
    delta 6 s t 2 < delta 6 s t 4 := by
  rw [delta_lt_rev_iff_prod_gt hs (by omega : 2 ≤ 4) (by omega : 4 < 6)]
  have hlo : 1 ≤ logHalfIndex s t := by
    by_contra h0; exact ht1 ((logHalfIndex_eq_zero_iff hs h).mp (by omega))
  rcases eq_or_lt_of_le hlo with h1 | h2
  · have htsq := (logHalfIndex_eq_one_iff hs h).mp h1.symm
    have ht2 : 2 ≤ t := by
      by_contra hlt; rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp at htsq; omega
      · exact ht1 rfl
    rw [prod_Icc_two, prod_Icc_two]; simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
    rw [← htsq]; simp only [← pow_mul, Nat.reduceMul]
    have hp (k : ℕ) : 1 ≤ t ^ k := Nat.one_le_pow k t (by omega)
    zify [hp 4, hp 6, hp 8, hp 10]
    have ht_z : (2 : ℤ) ≤ t := by exact_mod_cast ht2
    rw [← sub_pos, show (((t : ℤ) ^ 4 * t + 1) * ((t : ℤ) ^ 6 - 1) *
        (((t : ℤ) ^ 2 * t + 1) * ((t : ℤ) ^ 4 - 1))) - ((t : ℤ) ^ 8 - 1) * ((t : ℤ) ^ 10 - 1) =
        ((t : ℤ) ^ 4 - 1) * ((t : ℤ) ^ 3 * (t - 1) *
          ((t : ℤ) ^ 7 + (t : ℤ) ^ 5 + (t : ℤ) ^ 2 + 1)) by ring]
    exact mul_pos (int_pow_sub_one_pos ht2 (by omega))
      (mul_pos (mul_pos (by positivity) (by omega)) (by positivity))
  · have hst : s ≤ t := by
      by_contra hlt; have := (t_le_s_iff_logHalfIndex hs h).mp (by omega)
      have := (logHalfIndex_eq_two_iff hs h).mp (by omega); omega
    refine lt_of_lt_of_le ?_ (prod_Icc_le_of_le hst)
    rw [prod_Icc_two, prod_Icc_two]; simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
    have hp (k : ℕ) : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
    zify [hp 2, hp 3, hp 4, hp 5]
    have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
    rw [← sub_pos, show ((s : ℤ) ^ 2 * s + 1) * ((s : ℤ) ^ 3 - 1) *
        (((s : ℤ) * s + 1) * ((s : ℤ) ^ 2 - 1)) - ((s : ℤ) ^ 4 - 1) * ((s : ℤ) ^ 5 - 1) =
        ((s : ℤ) ^ 4 - 1) * ((s : ℤ) ^ 5 * (s - 1)) by ring]
    exact mul_pos (int_pow_sub_one_pos hs (by omega)) (mul_pos (by positivity) (by omega))

/-- Small-rank even table (`m = 4`, columns `t = 1, s^{1/2}, s`, i.e. `t ≤ s`):
`delta 8 s t 6 < delta 8 s t 3`. -/
theorem delta_even_pred_eight_gt {s t : ℕ} (hs : 2 ≤ s) (hts : t ≤ s) :
    delta 8 s t 6 < delta 8 s t 3 := by
  rw [delta_lt_iff_prod_lt hs (by omega : 3 ≤ 6) (by omega : 6 < 8)]
  refine lt_of_le_of_lt (prod_Icc_le_of_le hts) ?_
  rw [prod_Icc_three, prod_Icc_three]; simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
  have hp (k : ℕ) : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
  zify [hp 2, hp 3, hp 4, hp 5, hp 6, hp 7]
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  rw [← sub_pos, show ((s : ℤ) ^ 5 - 1) * (((s : ℤ) ^ 6 - 1) * ((s : ℤ) ^ 7 - 1)) -
      ((s : ℤ) ^ 3 * s + 1) * ((s : ℤ) ^ 4 - 1) *
        (((s : ℤ) ^ 2 * s + 1) * ((s : ℤ) ^ 3 - 1) * (((s : ℤ) * s + 1) * ((s : ℤ) ^ 2 - 1))) =
      ((s : ℤ) ^ 6 - 1) * ((s : ℤ) ^ 4 * ((s : ℤ) ^ 3 - 1) * (s - 1)) by ring]
  exact mul_pos (int_pow_sub_one_pos hs (by omega))
    (mul_pos (mul_pos (by positivity) (int_pow_sub_one_pos hs (by omega))) (by omega))

/-- Small-rank even table (`m = 4`, columns `t = s^{3/2}, s^2`):
`delta 8 s t 3 < delta 8 s t 6`. -/
theorem delta_even_pred_eight_lt {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hst : s < t) :
    delta 8 s t 3 < delta 8 s t 6 := by
  have h2s : 2 * s ≤ t := by
    have hgt := (s_lt_t_iff_logHalfIndex hs h).mp hst
    have hle := logHalfIndex_le_four s t
    rcases (by omega : logHalfIndex s t = 3 ∨ logHalfIndex s t = 4) with h3 | h4
    · have htsq := (logHalfIndex_eq_three_iff hs h).mp h3
      have hs4 := four_le_s_of_sq_eq_cube hs htsq
      have hsq : (2 * s) ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith
    · rw [(logHalfIndex_eq_four_iff hs h).mp h4]; nlinarith
  rw [delta_lt_rev_iff_prod_gt hs (by omega : 3 ≤ 6) (by omega : 6 < 8)]
  refine lt_of_lt_of_le ?_ (prod_Icc_le_of_le h2s)
  rw [prod_Icc_three, prod_Icc_three]; simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
  have hstep (k : ℕ) (hk : 2 ≤ k) : s ^ (2 * k) < (2 * s ^ k + 1) * (s ^ k - 1) := by
    zify [Nat.one_le_pow k s (by omega)]
    have hk_pow : (4 : ℤ) ≤ (s : ℤ) ^ k := by
      exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2)
        (le_trans (Nat.pow_le_pow_left hs 2) (Nat.pow_le_pow_right (by omega) hk))
    rw [← sub_pos, show (2 * (s : ℤ) ^ k + 1) * ((s : ℤ) ^ k - 1) - (s : ℤ) ^ (2 * k) =
        (s : ℤ) ^ k * ((s : ℤ) ^ k - 1) - 1 by rw [show 2 * k = k + k by omega, pow_add]; ring]
    nlinarith
  have hL : (s ^ 5 - 1) * ((s ^ 6 - 1) * (s ^ 7 - 1)) < s ^ 8 * (s ^ 6 * s ^ 4) := by
    have hsub (k : ℕ) : s ^ k - 1 < s ^ k := Nat.sub_lt (pow_pos (by omega) _) Nat.one_pos
    calc (s ^ 5 - 1) * ((s ^ 6 - 1) * (s ^ 7 - 1))
        < s ^ 5 * (s ^ 6 * s ^ 7) := Nat.mul_lt_mul'' (hsub 5) (Nat.mul_lt_mul'' (hsub 6) (hsub 7))
      _ = s ^ 8 * (s ^ 6 * s ^ 4) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have hR : s ^ 8 * (s ^ 6 * s ^ 4) <
      (s ^ 3 * (2 * s) + 1) * (s ^ 4 - 1) *
        (((s ^ 2 * (2 * s) + 1) * (s ^ 3 - 1)) * ((s * (2 * s) + 1) * (s ^ 2 - 1))) := by
    rw [show s ^ 3 * (2 * s) + 1 = 2 * s ^ 4 + 1 by ring,
      show s ^ 2 * (2 * s) + 1 = 2 * s ^ 3 + 1 by ring,
      show s * (2 * s) + 1 = 2 * s ^ 2 + 1 by ring]
    exact Nat.mul_lt_mul'' (hstep 4 (by omega))
      (Nat.mul_lt_mul'' (hstep 3 (by omega)) (hstep 2 (by omega)))
  exact lt_trans hL hR

/-- Small-rank even table (`m = 5`, columns `t = 1, s^{1/2}, s, s^{3/2}`):
`delta 10 s t 8 < delta 10 s t 4`. -/
theorem delta_even_pred_ten_gt {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (ht : t ^ 2 ≤ s ^ 3) :
    delta 10 s t 8 < delta 10 s t 4 := by
  rw [delta_lt_iff_prod_lt hs (by omega : 4 ≤ 8) (by omega : 8 < 10)]
  have hle : logHalfIndex s t ≤ 3 := by
    by_contra hgt
    have hsq := (logHalfIndex_eq_four_iff hs h).mp (by have := logHalfIndex_le_four s t; omega)
    have hlt : s ^ 3 < s ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hsq, show (s ^ 2) ^ 2 = s ^ 4 by ring] at ht; omega
  rcases eq_or_lt_of_le hle with h3 | hlt3
  · obtain ⟨u, hu, rfl, rfl⟩ :=
      exists_sq_eq_of_sq_eq_cube hs ((logHalfIndex_eq_three_iff hs h).mp h3)
    rw [prod_Icc_four, prod_Icc_four]
    simp only [Nat.reduceSub, Nat.reduceAdd, pow_one, ← pow_mul, Nat.reduceMul]
    have upow (k : ℕ) : 1 ≤ u ^ k := Nat.one_le_pow k u (by omega)
    have hpn (a b : ℕ) (hab : a ≤ b) : u ^ a ≤ u ^ b := Nat.pow_le_pow_right (by omega) hab
    have hu_z : (2 : ℤ) ≤ u := by exact_mod_cast hu
    have hp (a b : ℕ) (hab : a ≤ b) : (u : ℤ) ^ a ≤ (u : ℤ) ^ b := by exact_mod_cast hpn a b hab
    have h214 : 2 * (u : ℤ) ^ 14 ≤ (u : ℤ) ^ 15 := by
      rw [show (15 : ℕ) = 14 + 1 by decide, pow_succ (u : ℤ) 14]; nlinarith [hp 0 14 (by omega)]
    have hb (b : ℕ) : (u ^ (b + 1) + 1) * (u ^ b - 1) < u ^ (2 * b + 1) - u ^ b := by
      zify [upow b, hpn b (2 * b + 1) (by omega)]
      rw [← sub_pos, show (u : ℤ) ^ (2 * b + 1) - (u : ℤ) ^ b -
          (((u : ℤ) ^ (b + 1) + 1) * ((u : ℤ) ^ b - 1)) = (u : ℤ) ^ b * (u - 2) + 1 by
        rw [show 2 * b + 1 = b + 1 + b by omega, pow_add]; ring]
      linarith [mul_nonneg (by positivity : (0 : ℤ) ≤ (u : ℤ) ^ b) (by omega : 0 ≤ (u : ℤ) - 2)]
    have h1 : (u ^ 21 - u ^ 10) * (u ^ 9 - u ^ 4) < (u ^ 18 - 1) * (u ^ 12 - 1) := by
      zify [upow 4, upow 10, upow 12, upow 18, hpn 10 21 (by omega), hpn 4 9 (by omega)]
      rw [← sub_pos, show ((u : ℤ) ^ 18 - 1) * ((u : ℤ) ^ 12 - 1) -
          ((u : ℤ) ^ 21 - (u : ℤ) ^ 10) * ((u : ℤ) ^ 9 - (u : ℤ) ^ 4) =
          ((u : ℤ) ^ 25 - (u : ℤ) ^ 18) + ((u : ℤ) ^ 19 - (u : ℤ) ^ 14 - (u : ℤ) ^ 12) + 1 by
        ring]
      linarith [hp 18 25 (by omega), hp 12 14 (by omega), hp 15 19 (by omega)]
    have h2 : (u ^ 17 - u ^ 8) * (u ^ 13 - u ^ 6) < (u ^ 16 - 1) * (u ^ 14 - 1) := by
      zify [upow 6, upow 8, upow 14, upow 16, hpn 8 17 (by omega), hpn 6 13 (by omega)]
      rw [← sub_pos, show ((u : ℤ) ^ 16 - 1) * ((u : ℤ) ^ 14 - 1) -
          ((u : ℤ) ^ 17 - (u : ℤ) ^ 8) * ((u : ℤ) ^ 13 - (u : ℤ) ^ 6) =
          ((u : ℤ) ^ 23 - (u : ℤ) ^ 16) + ((u : ℤ) ^ 21 - 2 * (u : ℤ) ^ 14) + 1 by ring]
      linarith [hp 16 23 (by omega), hp 15 21 (by omega)]
    calc (u ^ 8 * u ^ 3 + 1) * (u ^ 10 - 1) * ((u ^ 6 * u ^ 3 + 1) * (u ^ 8 - 1) *
          ((u ^ 4 * u ^ 3 + 1) * (u ^ 6 - 1) * ((u ^ 2 * u ^ 3 + 1) * (u ^ 4 - 1))))
        = ((u ^ 11 + 1) * (u ^ 10 - 1) * ((u ^ 5 + 1) * (u ^ 4 - 1))) *
            ((u ^ 9 + 1) * (u ^ 8 - 1) * ((u ^ 7 + 1) * (u ^ 6 - 1))) := by
          simp only [← pow_add]; ring
      _ < (u ^ 18 - 1) * (u ^ 12 - 1) * ((u ^ 16 - 1) * (u ^ 14 - 1)) := Nat.mul_lt_mul''
          (lt_trans (Nat.mul_lt_mul'' (hb 10) (hb 4)) h1)
          (lt_trans (Nat.mul_lt_mul'' (hb 8) (hb 6)) h2)
      _ = (u ^ 12 - 1) * ((u ^ 14 - 1) * ((u ^ 16 - 1) * (u ^ 18 - 1))) := by ring
  · refine lt_of_le_of_lt (prod_Icc_le_of_le ((t_le_s_iff_logHalfIndex hs h).mpr (by omega))) ?_
    rw [prod_Icc_four, prod_Icc_four]; simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
    have hp (k : ℕ) : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
    zify [hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9]
    have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
    have h7 : (0 : ℤ) < (s : ℤ) ^ 7 * ((s : ℤ) ^ 2 - 1) - (s : ℤ) ^ 2 - 1 := by
      have hs7 : (128 : ℤ) ≤ (s : ℤ) ^ 7 := by
        exact_mod_cast le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_left hs 7)
      have hs2 : (4 : ℤ) ≤ (s : ℤ) ^ 2 := by nlinarith
      nlinarith
    rw [← sub_pos, show ((s : ℤ) ^ 6 - 1) * (((s : ℤ) ^ 7 - 1) *
          (((s : ℤ) ^ 8 - 1) * ((s : ℤ) ^ 9 - 1))) -
        ((s : ℤ) ^ 4 * s + 1) * ((s : ℤ) ^ 5 - 1) *
          (((s : ℤ) ^ 3 * s + 1) * ((s : ℤ) ^ 4 - 1) *
          (((s : ℤ) ^ 2 * s + 1) * ((s : ℤ) ^ 3 - 1) * (((s : ℤ) * s + 1) * ((s : ℤ) ^ 2 - 1)))) =
        ((s : ℤ) ^ 6 - 1) * ((s : ℤ) ^ 8 - 1) *
          ((s : ℤ) ^ 7 * ((s : ℤ) ^ 7 * ((s : ℤ) ^ 2 - 1) - (s : ℤ) ^ 2 - 1) +
            (s : ℤ) ^ 10 + (s : ℤ) ^ 4) by ring]
    exact mul_pos (mul_pos (int_pow_sub_one_pos hs (by omega)) (int_pow_sub_one_pos hs (by omega)))
      (add_pos (add_pos (mul_pos (by positivity) h7) (by positivity)) (by positivity))

/-- Small-rank even table (`m = 5`, column `t = s ^ 2`):
`delta 10 s (s ^ 2) 4 < delta 10 s (s ^ 2) 8`. -/
theorem delta_even_pred_ten_lt {s : ℕ} (hs : 2 ≤ s) :
    delta 10 s (s ^ 2) 4 < delta 10 s (s ^ 2) 8 := by
  rw [delta_lt_rev_iff_prod_gt hs (by omega : 4 ≤ 8) (by omega : 8 < 10),
    prod_Icc_four, prod_Icc_four]
  simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
  have hp (k : ℕ) : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
  zify [hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9]
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  have hq : (0 : ℤ) ≤ (s : ℤ) ^ 6 * (s ^ 2 - s - 1) := mul_nonneg (by positivity) (by nlinarith)
  rw [← sub_pos, show ((s : ℤ) ^ 4 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 5 - 1) *
      (((s : ℤ) ^ 3 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 4 - 1) *
      (((s : ℤ) ^ 2 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 3 - 1) *
      (((s : ℤ) * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 2 - 1)))) -
      ((s : ℤ) ^ 6 - 1) * (((s : ℤ) ^ 7 - 1) * (((s : ℤ) ^ 8 - 1) * ((s : ℤ) ^ 9 - 1))) =
      ((s : ℤ) ^ 8 - 1) * ((s : ℤ) ^ 6 - 1) *
        (((s : ℤ) ^ 10 - 1) * ((s : ℤ) ^ 6 * (s ^ 2 - s - 1) + (s : ℤ) ^ 2) +
          ((s : ℤ) ^ 7 - 1) * ((s : ℤ) ^ 9 * (s - 1))) by ring]
  exact mul_pos (mul_pos (int_pow_sub_one_pos hs (by omega)) (int_pow_sub_one_pos hs (by omega)))
    (add_pos (mul_pos (int_pow_sub_one_pos hs (by omega))
        (add_pos_of_nonneg_of_pos hq (by positivity)))
      (mul_pos (int_pow_sub_one_pos hs (by omega)) (mul_pos (by positivity) (by omega))))

/-- Even case `(n, i) = (2m, m)` with `3 ≤ m` and `t < s ^ 2`:
`delta (2 * m) s t (2 * m - 2) < delta (2 * m) s t m`. -/
theorem delta_even_mid_gt_of_lt_sq {m s t : ℕ} (hm : 3 ≤ m) (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) (ht : t < s ^ 2) :
    delta (2 * m) s t (2 * m - 2) < delta (2 * m) s t m := by
  by_contra hle; rw [not_lt] at hle
  have h3 := lemma_com_3_int hs h (by omega : m < 2 * m - 2) (by omega : 2 * m - 2 < 2 * m) hle
  have h4 := logHalfIndex_le_four s t
  have htsq := (logHalfIndex_eq_four_iff hs h).mp (by omega : logHalfIndex s t = 4)
  omega

/-- Even case `(n, i) = (2m, m)` with `t = s ^ 2` and `3 ≤ m ≤ 5`:
`delta (2 * m) s (s ^ 2) (2 * m - 2) < delta (2 * m) s (s ^ 2) m`. -/
theorem delta_even_mid_sq_gt_three_four_five {m s : ℕ} (hm1 : 3 ≤ m) (hm2 : m ≤ 5)
    (hs : 2 ≤ s) :
    delta (2 * m) s (s ^ 2) (2 * m - 2) < delta (2 * m) s (s ^ 2) m := by
  have hp (k : ℕ) : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  interval_cases m
  · rw [delta_lt_iff_prod_lt hs (by omega : 3 ≤ 4) (by omega : 4 < 6),
      Finset.Icc_self, Finset.prod_singleton, Finset.prod_singleton]
    simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]; zify [hp 2, hp 5]
    rw [← sub_pos, show ((s : ℤ) ^ 5 - 1) - ((s : ℤ) * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 2 - 1) =
      (s : ℤ) ^ 2 * (s - 1) by ring]
    exact mul_pos (by positivity) (by omega)
  · rw [delta_lt_iff_prod_lt hs (by omega : 4 ≤ 6) (by omega : 6 < 8), prod_Icc_two, prod_Icc_two]
    simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]; zify [hp 2, hp 3, hp 6, hp 7]
    rw [← sub_pos, show ((s : ℤ) ^ 6 - 1) * ((s : ℤ) ^ 7 - 1) -
        ((s : ℤ) ^ 2 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 3 - 1) *
          (((s : ℤ) * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 2 - 1)) =
        ((s : ℤ) ^ 6 - 1) * ((s : ℤ) ^ 6 * (s - 1) + (s : ℤ) ^ 2 * ((s : ℤ) ^ 2 - 1)) by ring]
    exact mul_pos (int_pow_sub_one_pos hs (by omega))
      (add_pos (mul_pos (by positivity) (by omega))
        (mul_pos (by positivity) (int_pow_sub_one_pos hs (by omega))))
  · rw [delta_lt_iff_prod_lt hs (by omega : 5 ≤ 8) (by omega : 8 < 10),
      prod_Icc_three, prod_Icc_three]
    simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]; zify [hp 2, hp 3, hp 4, hp 7, hp 8, hp 9]
    rw [← sub_pos, show ((s : ℤ) ^ 7 - 1) * (((s : ℤ) ^ 8 - 1) * ((s : ℤ) ^ 9 - 1)) -
        ((s : ℤ) ^ 3 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 4 - 1) *
          (((s : ℤ) ^ 2 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 3 - 1) *
          (((s : ℤ) * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 2 - 1))) =
        ((s : ℤ) ^ 8 - 1) * (((s : ℤ) ^ 6 - 1) * ((s : ℤ) ^ 2 * ((s : ℤ) ^ 3 - 1)) +
          ((s : ℤ) ^ 9 - (s : ℤ) ^ 6) * ((s : ℤ) ^ 7 - 1)) by ring]
    exact mul_pos (int_pow_sub_one_pos hs (by omega)) (add_pos_of_pos_of_nonneg
      (mul_pos (int_pow_sub_one_pos hs (by omega))
        (mul_pos (by positivity) (int_pow_sub_one_pos hs (by omega))))
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ s)
        (by omega : 6 ≤ 9)))) (int_pow_sub_one_pos hs (by omega)).le))

/-- Small-rank odd table (`m = 2`, columns `t = 1, s^{1/2}`, i.e. `t < s`):
`delta 5 s t 3 < delta 5 s t 2`. -/
theorem delta_odd_mid_five_gt {s t : ℕ} (hs : 2 ≤ s) (hts : t < s) :
    delta 5 s t 3 < delta 5 s t 2 := by
  rw [delta_lt_iff_prod_lt hs (by omega : 2 ≤ 3) (by omega : 3 < 5),
    Finset.Icc_self, Finset.prod_singleton, Finset.prod_singleton]
  simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
  zify [Nat.one_le_pow 2 s (by omega), Nat.one_le_pow 4 s (by omega)]
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  have hts_z : (t : ℤ) < s := by exact_mod_cast hts
  rw [← sub_pos, show ((s : ℤ) ^ 4 - 1) - ((s : ℤ) * t + 1) * ((s : ℤ) ^ 2 - 1) =
    s * (s - t) * ((s : ℤ) ^ 2 - 1) by ring]
  exact mul_pos (mul_pos (by omega) (by omega)) (int_pow_sub_one_pos hs (by omega))

/-- Small-rank odd table (`m = 2`, column `t = s`): `delta 5 s s 2 = delta 5 s s 3`. -/
theorem delta_odd_mid_five_eq {s : ℕ} (hs : 2 ≤ s) : delta 5 s s 2 = delta 5 s s 3 :=
  quest_affirmative_five hs

/-- Small-rank odd table (`m = 2`, columns `t = s^{3/2}, s^2`): `delta 5 s t 2 < delta 5 s t 3`. -/
theorem delta_odd_mid_five_lt {s t : ℕ} (hs : 2 ≤ s) (hst : s < t) :
    delta 5 s t 2 < delta 5 s t 3 := by
  rw [delta_lt_rev_iff_prod_gt hs (by omega : 2 ≤ 3) (by omega : 3 < 5),
    Finset.Icc_self, Finset.prod_singleton, Finset.prod_singleton]
  simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
  zify [Nat.one_le_pow 2 s (by omega), Nat.one_le_pow 4 s (by omega)]
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  have hst_z : (s : ℤ) < t := by exact_mod_cast hst
  rw [← sub_pos, show ((s : ℤ) * t + 1) * ((s : ℤ) ^ 2 - 1) - ((s : ℤ) ^ 4 - 1) =
    s * (t - s) * ((s : ℤ) ^ 2 - 1) by ring]
  exact mul_pos (mul_pos (by omega) (by omega)) (int_pow_sub_one_pos hs (by omega))

/-- Small-rank odd table (`m = 3`, columns `t = 1, s^{1/2}, s, s^{3/2}`):
`delta 7 s t 5 < delta 7 s t 3`. -/
theorem delta_odd_mid_seven_gt {s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (ht : t ^ 2 ≤ s ^ 3) :
    delta 7 s t 5 < delta 7 s t 3 := by
  rw [delta_lt_iff_prod_lt hs (by omega : 3 ≤ 5) (by omega : 5 < 7)]
  have hle : logHalfIndex s t ≤ 3 := by
    by_contra hgt
    have hsq := (logHalfIndex_eq_four_iff hs h).mp (by have := logHalfIndex_le_four s t; omega)
    have hlt : s ^ 3 < s ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hsq, show (s ^ 2) ^ 2 = s ^ 4 by ring] at ht; omega
  rcases eq_or_lt_of_le hle with h3 | hlt3
  · obtain ⟨u, hu, rfl, rfl⟩ :=
      exists_sq_eq_of_sq_eq_cube hs ((logHalfIndex_eq_three_iff hs h).mp h3)
    rw [prod_Icc_two, prod_Icc_two]
    simp only [Nat.reduceSub, Nat.reduceAdd, pow_one, ← pow_mul, Nat.reduceMul]
    have upow (k : ℕ) : 1 ≤ u ^ k := Nat.one_le_pow k u (by omega)
    zify [upow 4, upow 6, upow 10, upow 12]
    have hu_z : (2 : ℤ) ≤ u := by exact_mod_cast hu
    rw [← sub_pos, show ((u : ℤ) ^ 10 - 1) * ((u : ℤ) ^ 12 - 1) -
        ((u : ℤ) ^ 4 * (u : ℤ) ^ 3 + 1) * ((u : ℤ) ^ 6 - 1) *
          (((u : ℤ) ^ 2 * (u : ℤ) ^ 3 + 1) * ((u : ℤ) ^ 4 - 1)) =
        ((u : ℤ) ^ 6 - 1) * ((u : ℤ) ^ 4 * (u - 1) *
          ((u : ℤ) ^ 7 + (u : ℤ) ^ 5 + (u : ℤ) ^ 2 + 1)) by ring]
    exact mul_pos (int_pow_sub_one_pos hu (by omega))
      (mul_pos (mul_pos (by positivity) (by omega)) (by positivity))
  · refine lt_of_le_of_lt (prod_Icc_le_of_le ((t_le_s_iff_logHalfIndex hs h).mpr (by omega))) ?_
    rw [prod_Icc_two, prod_Icc_two]; simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
    have hp (k : ℕ) : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
    zify [hp 2, hp 3, hp 5, hp 6]
    have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
    rw [← sub_pos, show ((s : ℤ) ^ 5 - 1) * ((s : ℤ) ^ 6 - 1) -
        ((s : ℤ) ^ 2 * s + 1) * ((s : ℤ) ^ 3 - 1) * (((s : ℤ) * s + 1) * ((s : ℤ) ^ 2 - 1)) =
        ((s : ℤ) ^ 6 - 1) * ((s : ℤ) ^ 4 * (s - 1)) by ring]
    exact mul_pos (int_pow_sub_one_pos hs (by omega)) (mul_pos (by positivity) (by omega))

/-- Small-rank odd table (`m = 3`, column `t = s ^ 2`):
`delta 7 s (s ^ 2) 3 < delta 7 s (s ^ 2) 5`. -/
theorem delta_odd_mid_seven_lt {s : ℕ} (hs : 2 ≤ s) :
    delta 7 s (s ^ 2) 3 < delta 7 s (s ^ 2) 5 := by
  rw [delta_lt_rev_iff_prod_gt hs (by omega : 3 ≤ 5) (by omega : 5 < 7), prod_Icc_two, prod_Icc_two]
  simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
  have hp (k : ℕ) : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
  zify [hp 2, hp 3, hp 5, hp 6]
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  have hq : (0 : ℤ) ≤ (s : ℤ) ^ 4 * (s ^ 2 - s - 1) := mul_nonneg (by positivity) (by nlinarith)
  rw [← sub_pos, show ((s : ℤ) ^ 2 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 3 - 1) *
      (((s : ℤ) * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 2 - 1)) - ((s : ℤ) ^ 5 - 1) * ((s : ℤ) ^ 6 - 1) =
      ((s : ℤ) ^ 6 - 1) * ((s : ℤ) ^ 4 * (s ^ 2 - s - 1) + (s : ℤ) ^ 2) by ring]
  exact mul_pos (int_pow_sub_one_pos hs (by omega)) (add_pos_of_nonneg_of_pos hq (by positivity))

/-- Small-rank odd table (`m = 4`, all columns, `t ≤ s ^ 2`):
`delta 9 s t 7 < delta 9 s t 4`. -/
theorem delta_odd_mid_nine_gt {s t : ℕ} (hs : 2 ≤ s) (ht2 : t ≤ s ^ 2) :
    delta 9 s t 7 < delta 9 s t 4 := by
  rw [delta_lt_iff_prod_lt hs (by omega : 4 ≤ 7) (by omega : 7 < 9)]
  refine lt_of_le_of_lt (prod_Icc_le_of_le ht2) ?_
  rw [prod_Icc_three, prod_Icc_three]; simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
  have hp (k : ℕ) : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
  zify [hp 2, hp 3, hp 4, hp 6, hp 7, hp 8]
  rw [← sub_pos, show ((s : ℤ) ^ 6 - 1) * (((s : ℤ) ^ 7 - 1) * ((s : ℤ) ^ 8 - 1)) -
      ((s : ℤ) ^ 3 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 4 - 1) *
        (((s : ℤ) ^ 2 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 3 - 1) *
        (((s : ℤ) * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 2 - 1))) =
      ((s : ℤ) ^ 8 - 1) * ((s : ℤ) ^ 6 - 1) * ((s : ℤ) ^ 2 * ((s : ℤ) ^ 3 - 1)) by ring]
  exact mul_pos (mul_pos (int_pow_sub_one_pos hs (by omega)) (int_pow_sub_one_pos hs (by omega)))
    (mul_pos (by positivity) (int_pow_sub_one_pos hs (by omega)))

/-- Small-rank odd table (`m = 5`, all columns, `t ≤ s ^ 2`):
`delta 11 s t 9 < delta 11 s t 5`. -/
theorem delta_odd_mid_eleven_gt {s t : ℕ} (hs : 2 ≤ s) (ht2 : t ≤ s ^ 2) :
    delta 11 s t 9 < delta 11 s t 5 := by
  rw [delta_lt_iff_prod_lt hs (by omega : 5 ≤ 9) (by omega : 9 < 11)]
  refine lt_of_le_of_lt (prod_Icc_le_of_le ht2) ?_
  rw [prod_Icc_four, prod_Icc_four]; simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
  have hp (k : ℕ) : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
  zify [hp 2, hp 3, hp 4, hp 5, hp 7, hp 8, hp 9, hp 10]
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  have h52 : (0 : ℤ) < (s : ℤ) ^ 5 - (s : ℤ) ^ 2 - 1 := by
    have h3 : (8 : ℤ) ≤ (s : ℤ) ^ 3 := by
      exact_mod_cast le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hs 3)
    nlinarith [show (s : ℤ) ^ 5 = (s : ℤ) ^ 2 * (s : ℤ) ^ 3 by ring]
  rw [← sub_pos, show ((s : ℤ) ^ 7 - 1) *
        (((s : ℤ) ^ 8 - 1) * (((s : ℤ) ^ 9 - 1) * ((s : ℤ) ^ 10 - 1))) -
      ((s : ℤ) ^ 4 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 5 - 1) *
        (((s : ℤ) ^ 3 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 4 - 1) *
        (((s : ℤ) ^ 2 * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 3 - 1) *
        (((s : ℤ) * (s : ℤ) ^ 2 + 1) * ((s : ℤ) ^ 2 - 1)))) =
      ((s : ℤ) ^ 10 - 1) * ((s : ℤ) ^ 8 - 1) *
        ((s : ℤ) ^ 14 * ((s : ℤ) ^ 2 - 1) + (s : ℤ) ^ 7 * ((s : ℤ) ^ 5 - (s : ℤ) ^ 2 - 1) +
          (s : ℤ) ^ 2) by ring]
  exact mul_pos (mul_pos (int_pow_sub_one_pos hs (by omega)) (int_pow_sub_one_pos hs (by omega)))
    (add_pos (add_pos (mul_pos (by positivity) (int_pow_sub_one_pos hs (by omega)))
        (mul_pos (by positivity) h52)) (by positivity))

end SmallRankAndOddCases

section PropositionResCom2

/-- Proposition `\ref{res com 2}`: for `(n - 2)/2 ≤ i < n - 2`,
`delta n s t i = delta n s t (n - 2)` if and only if `n = 5`, `i = 2`, and `t = s`. -/
theorem delta_eq_sub_two_iff {n s t i : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) (hni : n ≤ 2 * i + 2) (hi : i < n - 2) :
    delta n s t i = delta n s t (n - 2) ↔ n = 5 ∧ i = 2 ∧ t = s := by
  constructor
  · intro heq
    have ht1 : 1 ≤ t := one_le_of_hasClassicalOrderRatio hs h
    have ht2 : t ≤ s ^ 2 := le_sq_of_hasClassicalOrderRatio hs h
    obtain ⟨hlo, hhi⟩ := res_com_2_index_bounds hn hs h hni hi heq.le
    have hfour_of_gt : s ^ 3 < t ^ 2 → logHalfIndex s t = 4 := fun hgt ↦ by
      have := logHalfIndex_le_four s t
      by_contra hne
      rcases Nat.lt_or_ge (logHalfIndex s t) 3 with h012 | h3
      · have : t ≤ s := (t_le_s_iff_logHalfIndex hs h).mpr (by omega); nlinarith
      · have := (logHalfIndex_eq_three_iff hs h).mp (by omega); omega
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm2 : 2 ≤ m := by omega
      have him : i = m - 1 ∨ i = m := by omega
      rcases him with hi_eq | hi_eq
      · subst i
        by_cases hm6 : 6 ≤ m
        · exact absurd heq (delta_even_pred_gt_of_six_le hm6 hs ht2).ne'
        · interval_cases m
          · exact absurd heq (delta_even_pred_four hs ht1).ne
          · by_cases hts1 : t = 1
            · subst hts1; exact absurd heq (delta_even_pred_six_one hs).ne'
            · exact absurd heq (delta_even_pred_six_lt hs h hts1).ne
          · by_cases hts : t ≤ s
            · exact absurd heq (delta_even_pred_eight_gt hs hts).ne'
            · exact absurd heq (delta_even_pred_eight_lt hs h (by omega)).ne
          · by_cases ht3 : t ^ 2 ≤ s ^ 3
            · exact absurd heq (delta_even_pred_ten_gt hs h ht3).ne'
            · rw [(logHalfIndex_eq_four_iff hs h).mp (hfour_of_gt (by omega))] at heq
              exact absurd heq (delta_even_pred_ten_lt hs).ne
      · subst i; have hm3 : 3 ≤ m := by omega
        by_cases hm6 : 6 ≤ m
        · exact absurd heq (delta_even_mid_gt_of_six_le hm6 hs h).ne'
        · by_cases htsq : t < s ^ 2
          · exact absurd heq (delta_even_mid_gt_of_lt_sq hm3 hs h htsq).ne'
          · rw [show t = s ^ 2 by omega] at heq
            exact absurd heq (delta_even_mid_sq_gt_three_four_five hm3 (by omega) hs).ne'
    · have hm2 : 2 ≤ m := by omega
      have him : i = m := by omega
      subst i
      by_cases hm6 : 6 ≤ m
      · exact absurd heq (delta_odd_mid_gt_of_six_le hm6 hs ht2).ne'
      · interval_cases m
        · rcases lt_trichotomy t s with hts | rfl | hst
          · exact absurd heq (delta_odd_mid_five_gt hs hts).ne'
          · exact ⟨rfl, rfl, rfl⟩
          · exact absurd heq (delta_odd_mid_five_lt hs hst).ne
        · by_cases ht3 : t ^ 2 ≤ s ^ 3
          · exact absurd heq (delta_odd_mid_seven_gt hs h ht3).ne'
          · rw [(logHalfIndex_eq_four_iff hs h).mp (hfour_of_gt (by omega))] at heq
            exact absurd heq (delta_odd_mid_seven_lt hs).ne
        · exact absurd heq (delta_odd_mid_nine_gt hs ht2).ne'
        · exact absurd heq (delta_odd_mid_eleven_gt hs ht2).ne'
  · rintro ⟨rfl, rfl, rfl⟩; exact delta_odd_mid_five_eq hs

/-- Polar-space version of Proposition `\ref{res com 2}` on `Nat.card (RankSubspace P L _)`. -/
theorem natCard_rankSubspace_eq_sub_two_iff {P L : Type*} [Membership P L] {n s t i : ℕ}
    [IsFinitePolarSpace P L n s t] (hn : 3 ≤ n) (h : HasClassicalOrderRatio s t)
    (hni : n ≤ 2 * i + 2) (hi : i < n - 2) :
    Nat.card (RankSubspace P L i) = Nat.card (RankSubspace P L (n - 2)) ↔
      n = 5 ∧ i = 2 ∧ t = s := by
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega),
    delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega)]
  exact delta_eq_sub_two_iff hn (IsFinitePolarSpace.two_le_s (P := P) (L := L)) h hni hi

end PropositionResCom2

section SpecialCaseFiveDegrees

private lemma qBinom_two_one (s : ℕ) : qBinom s 2 1 = s + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]; ring

private lemma qBinom_three_one (s : ℕ) : qBinom s 3 1 = s ^ 2 + s + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring

private lemma qBinom_three_two (s : ℕ) : qBinom s 3 2 = s ^ 2 + s + 1 := by
  have h := qBinom_symm s (by omega : 1 ≤ 3)
  simp only [Nat.reduceSub] at h; rw [h, qBinom_three_one]

private lemma qBinom_four_one (s : ℕ) : qBinom s 4 1 = (s + 1) * (s ^ 2 + 1) := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]; ring

private lemma qBinom_four_three (s : ℕ) : qBinom s 4 3 = (s + 1) * (s ^ 2 + 1) := by
  have h := qBinom_symm s (by omega : 1 ≤ 4)
  simp only [Nat.reduceSub] at h; rw [h, qBinom_four_one]

/-- Special-case maximizer remark: for `n = 5`, `t = s`, and `2 ≤ s`, `iMax 5 s s = 3`,
`delta 5 s s 2 = delta 5 s s 3`, and `delta 5 s s i ≤ delta 5 s s 2` for all `i < 5`. -/
theorem delta_five_special_max {s : ℕ} (hs : 2 ≤ s) :
    iMax 5 s s = 3 ∧ delta 5 s s 2 = delta 5 s s 3 ∧ ∀ i < 5, delta 5 s s i ≤ delta 5 s s 2 := by
  have himax : iMax 5 s s = 3 := by
    rw [iMax_eq_div (by omega) hs (hasClassicalOrderRatio_self s),
      (logHalfIndex_eq_two_iff hs (hasClassicalOrderRatio_self s)).mpr rfl]
    simp only [Nat.reduceEqDiff, ite_false]
  refine ⟨himax, quest_affirmative_five hs, fun i hi ↦ ?_⟩
  have hle := delta_le_iMax (by omega : 1 ≤ 5) hs (hasClassicalOrderRatio_self s) hi
  rwa [himax, ← quest_affirmative_five hs] at hle

/-- Closed form for `kappaFormula 5 s s 2`:
`s * (s + 1) * (s ^ 2 + 1) * (s ^ 3 + 1) * (s ^ 2 + s + 1)`. -/
theorem kappaFormula_five_two (s : ℕ) :
    kappaFormula 5 s s 2 = s * (s + 1) * (s ^ 2 + 1) * (s ^ 3 + 1) * (s ^ 2 + s + 1) := by
  rw [kappaFormula_def, rkMin_def]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, kappaTerm_def, kappaFactorF_def,
    kappaFactorG_def]
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by omega),
    show Finset.Ico 0 2 = {0, 1} by decide, Finset.prod_pair (by omega),
    show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton,
    qBinom_three_one, qBinom_self, qBinom_three_two, qBinom_two_one]; ring

/-- Closed form for `kappaFormula 5 s s 3`: `s * (s + 1) ^ 2 * (s ^ 2 + 1)`. -/
theorem kappaFormula_five_three (s : ℕ) :
    kappaFormula 5 s s 3 = s * (s + 1) ^ 2 * (s ^ 2 + 1) := by
  rw [kappaFormula_def, rkMin_def]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Finset.Icc_self,
    Finset.sum_singleton, kappaTerm_def, kappaFactorF_def, kappaFactorG_def]
  rw [show Finset.Ico 0 1 = {0} by decide, Finset.prod_singleton, qBinom_four_three,
    qBinom_self]; ring

/-- Repaired closed form for `chiFormula 5 s s 2`:
`kappaFormula 5 s s 2 + s ^ 5 * (s ^ 2 + s + 1)`. -/
theorem chiFormula_five_two_repaired (s : ℕ) :
    chiFormula 5 s s 2 = kappaFormula 5 s s 2 + s ^ 5 * (s ^ 2 + s + 1) := by
  rw [chiFormula_def, lambdaFormula_def]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul]; rw [qBinom_three_one]; ring

/-- Closed form for `chiFormula 5 s s 3`:
`kappaFormula 5 s s 3 + s ^ 3 * (s ^ 2 + 1) * (s + 1)`. -/
theorem chiFormula_five_three (s : ℕ) :
    chiFormula 5 s s 3 = kappaFormula 5 s s 3 + s ^ 3 * (s ^ 2 + 1) * (s + 1) := by
  rw [chiFormula_def, lambdaFormula_def]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul]; rw [qBinom_four_one]; ring

/-- Closed form for `xiFormula 5 s s 2`:
`s ^ 4 * (s + 1) * (s ^ 2 + 1) * (s ^ 2 + s + 1)`. -/
theorem xiFormula_five_two (s : ℕ) :
    xiFormula 5 s s 2 = s ^ 4 * (s + 1) * (s ^ 2 + 1) * (s ^ 2 + s + 1) := by
  rw [xiFormula_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Finset.prod_range_succ,
    Finset.prod_range_zero]; rw [qBinom_three_one]; ring

/-- Closed form for `xiFormula 5 s s 3`: `s * (s + 1) ^ 2 * (s ^ 2 + 1)`. -/
theorem xiFormula_five_three (s : ℕ) :
    xiFormula 5 s s 3 = s * (s + 1) ^ 2 * (s ^ 2 + 1) := by
  rw [xiFormula_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Finset.prod_range_one]
  rw [qBinom_four_three]; ring

/-- Equality `xiFormula 5 s s 3 = kappaFormula 5 s s 3`. -/
theorem xiFormula_five_three_eq_kappaFormula (s : ℕ) :
    xiFormula 5 s s 3 = kappaFormula 5 s s 3 := by
  rw [xiFormula_five_three, kappaFormula_five_three]

/-- Strict inequality `kappaFormula 5 s s 3 < kappaFormula 5 s s 2` for `2 ≤ s`. -/
theorem kappaFormula_five_three_lt_two {s : ℕ} (hs : 2 ≤ s) :
    kappaFormula 5 s s 3 < kappaFormula 5 s s 2 := by
  rw [kappaFormula_five_three, kappaFormula_five_two]; zify
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  rw [← sub_pos, show (s : ℤ) * (s + 1) * (s ^ 2 + 1) * (s ^ 3 + 1) * (s ^ 2 + s + 1) -
      s * (s + 1) ^ 2 * (s ^ 2 + 1) =
      s * (s + 1) * (s ^ 2 + 1) * (s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2) by ring]; positivity

/-- Strict inequality `chiFormula 5 s s 3 < chiFormula 5 s s 2` for `2 ≤ s`. -/
theorem chiFormula_five_three_lt_two {s : ℕ} (hs : 2 ≤ s) :
    chiFormula 5 s s 3 < chiFormula 5 s s 2 := by
  rw [chiFormula_five_three, chiFormula_five_two_repaired]
  have hl : s ^ 3 * (s ^ 2 + 1) * (s + 1) < s ^ 5 * (s ^ 2 + s + 1) := by
    zify; have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
    have hs2 : (4 : ℤ) ≤ (s : ℤ) ^ 2 := by nlinarith
    rw [← sub_pos, show (s : ℤ) ^ 5 * (s ^ 2 + s + 1) - s ^ 3 * (s ^ 2 + 1) * (s + 1) =
      s ^ 3 * (s ^ 4 - s - 1) by ring]
    exact mul_pos (by positivity) (by nlinarith [show (s : ℤ) ^ 4 = ((s : ℤ) ^ 2) ^ 2 by ring])
  linarith [kappaFormula_five_three_lt_two hs]

/-- Strict inequality `xiFormula 5 s s 3 < xiFormula 5 s s 2` for `2 ≤ s`. -/
theorem xiFormula_five_three_lt_two {s : ℕ} (hs : 2 ≤ s) :
    xiFormula 5 s s 3 < xiFormula 5 s s 2 := by
  rw [xiFormula_five_three, xiFormula_five_two]; zify
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  rw [← sub_pos, show (s : ℤ) ^ 4 * (s + 1) * (s ^ 2 + 1) * (s ^ 2 + s + 1) -
      s * (s + 1) ^ 2 * (s ^ 2 + 1) =
      s * (s + 1) * (s ^ 2 + 1) * (s ^ 5 + s ^ 4 + s ^ 3 - s - 1) by ring]
  exact mul_pos (by positivity) (by nlinarith [show (s : ℤ) ^ 5 = s * (s * s) * (s * s) by ring,
    show (s : ℤ) ^ 4 = (s * s) * (s * s) by ring, show (s : ℤ) ^ 3 = s * (s * s) by ring])

end SpecialCaseFiveDegrees

end Papers.arxiv_2105_12616
