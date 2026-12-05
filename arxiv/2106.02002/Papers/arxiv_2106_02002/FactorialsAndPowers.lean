module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result", arXiv:2106.02002, https://arxiv.org/abs/2106.02002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2106_02002.FactorialPowerBasics
public import Papers.arxiv_2106_02002.GammaRoot
public import Papers.arxiv_2106_02002.SigmaSequence
public import Papers.arxiv_2106_02002.SigmaSpecializations

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Main Minimality Theorem for Factorials and Powers

This module proves the main minimality classification for the least positive integer $n_a$
satisfying $a^n \le n!$ in terms of the interval $(n / e, (n + 1) / e]$ containing $a$ and the
offset segment $\sigma_{n - m}, \dots, \sigma_n$ attached to $T_k = e \sqrt[k]{k!}$, under
standard Lean axioms.

It also constructs explicit witnesses realizing every branch of the classification
($n = 4, 5, 6, 10, 55$) and proves the closing interval-covering property relating the intervals
$(n / e, (n + 1) / e]$ to the factorial-root intervals $(t_k, t_{k + 1}]$.

## Main declarations

* `Papers.arxiv_2106_02002.intCast_eq_sigmaSeq_scaledFactorialRoot`:
  integer characterization of $m = \sigma_n$ from $n + m - 1 \le e \sqrt[n]{n!} < n + m$.
* `Papers.arxiv_2106_02002.minFactGePow_main_part_a`,
  `Papers.arxiv_2106_02002.minFactGePow_of_card_eq_one`,
  `Papers.arxiv_2106_02002.minFactGePow_of_card_eq_two_jump_eq_sub`,
  `Papers.arxiv_2106_02002.minFactGePow_of_card_eq_two_jump_eq_sub_add_one`,
  `Papers.arxiv_2106_02002.minFactGePow_of_card_eq_two_jump_ge_sub_add_two`,
  `Papers.arxiv_2106_02002.minFactGePow_classification`,
  `Papers.arxiv_2106_02002.minFactGePow_mem_three_possibilities`:
  the main minimality theorem and its four-part branch decomposition.
* `Papers.arxiv_2106_02002.branch_witness_const_ten`,
  `Papers.arxiv_2106_02002.branch_witness_two_val_jump_eq_sub_six`,
  `Papers.arxiv_2106_02002.branch_witness_two_val_jump_eq_sub_add_one_five`,
  `Papers.arxiv_2106_02002.branch_witness_two_val_jump_eq_sub_add_two_four`,
  `Papers.arxiv_2106_02002.branch_witness_two_val_jump_ge_sub_add_three_fiftyfive`:
  concrete non-vacuity witnesses realizing every single branch and subcase of the main theorem.
* `Papers.arxiv_2106_02002.Ioc_div_exp_subset_factorialRoot_Ioc`:
  every interval $(n / e, (n + 1) / e]$ ($n \ge 3$) lies inside one interval $(t_k, t_{k + 1}]$
  or the union of two consecutive intervals $(t_k, t_{k + 1}] \cup (t_{k + 1}, t_{k + 2}]$.

## Source correspondence

* `main.tex` (`arXiv:2106.02002`), Section 0
  (``, line 47) and Section 6 (``,
  lines 579–607 & 625):
  - `` (lines 579–606): `intCast_eq_sigmaSeq_scaledFactorialRoot`,
    `minFactGePow_main_part_a`, `minFactGePow_of_card_eq_one`,
    `minFactGePow_of_card_eq_two_jump_eq_sub`,
    `minFactGePow_of_card_eq_two_jump_eq_sub_add_one`,
    `minFactGePow_of_card_eq_two_jump_ge_sub_add_two`, `minFactGePow_classification`,
    `minFactGePow_mem_three_possibilities`.
  - Closing interval-covering remark (line 625): `Ioc_div_exp_subset_factorialRoot_Ioc`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2106_02002

/-! ### Helper bridges between `scaledFactorialRoot` and `minFactGePow` -/

private theorem one_lt_of_three_le_of_div_exp_lt {n : ℕ} {a : ℝ} (hn : 3 ≤ n)
    (ha_lo : (n : ℝ) / Real.exp 1 < a) : 1 < a := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 < (n : ℝ) / Real.exp 1 :=
    (one_lt_div (Real.exp_pos 1)).mpr (Real.exp_one_lt_three.trans_le h3)
  exact h1.trans ha_lo

private theorem factorialRoot_lt_of_scaled_lt {k n : ℕ} {a : ℝ}
    (hT : scaledFactorialRoot k < (n : ℝ)) (ha_lo : (n : ℝ) / Real.exp 1 < a) :
    factorialRoot k < a := by
  have he := Real.exp_pos 1
  rw [scaledFactorialRoot_def] at hT
  have h1 : factorialRoot k < (n : ℝ) / Real.exp 1 := (lt_div_iff₀ he).mpr (by linarith)
  exact h1.trans ha_lo

private theorem le_factorialRoot_of_le_scaled {k n : ℕ} {a : ℝ}
    (hT : (n : ℝ) + 1 ≤ scaledFactorialRoot k) (ha_hi : a ≤ ((n : ℝ) + 1) / Real.exp 1) :
    a ≤ factorialRoot k := by
  have he := Real.exp_pos 1
  rw [scaledFactorialRoot_def] at hT
  have h1 : ((n : ℝ) + 1) / Real.exp 1 ≤ factorialRoot k := (div_le_iff₀ he).mpr (by linarith)
  exact ha_hi.trans h1

private theorem minFactGePow_eq_succ_of_Ioc {a : ℝ} {k : ℕ} (ha : 1 < a) (hk : 1 ≤ k)
    (hlo : factorialRoot k < a) (hhi : a ≤ factorialRoot (k + 1)) :
    minFactGePow a = k + 1 :=
  (minFactGePow_eq_iff ha).mpr ⟨by omega, by simpa using hlo, hhi⟩

private theorem minFactGePow_eq_add_one_or_add_two {a : ℝ} {k : ℕ} (ha : 1 < a) (hk : 1 ≤ k)
    (hlo : factorialRoot k < a) (hhi : a ≤ factorialRoot (k + 2)) :
    minFactGePow a = k + 1 ∨ minFactGePow a = k + 2 := by
  rcases le_or_gt a (factorialRoot (k + 1)) with hmid | hmid
  · exact Or.inl (minFactGePow_eq_succ_of_Ioc ha hk hlo hmid)
  · exact Or.inr (minFactGePow_eq_succ_of_Ioc ha (by omega) hmid hhi)

/-! ### Integer characterization of $m = \sigma_n$ -/

/-- For every $n \ge 1$, an integer $m \in \mathbb{Z}$ satisfies
$n + m - 1 \le e \sqrt[n]{n!} < n + m$ if and only if $m = \sigma_n$. -/
theorem intCast_eq_sigmaSeq_scaledFactorialRoot {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    ((n : ℝ) + (m : ℝ) - 1 ≤ scaledFactorialRoot n ∧
        scaledFactorialRoot n < (n : ℝ) + (m : ℝ)) ↔
      m = (sigmaSeq scaledFactorialRoot n : ℤ) := by
  have hge : (n : ℝ) ≤ scaledFactorialRoot n :=
    natCast_le_of_step_bounds one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) hn
  rw [← intCast_sigmaSeq_eq_iff hge, eq_comm]

private theorem eq_sigmaSeq_scaledFactorialRoot_of_bounds {n m : ℕ} (hn : 1 ≤ n)
    (hm_lo : (n : ℝ) + (m : ℝ) - 1 ≤ scaledFactorialRoot n)
    (hm_hi : scaledFactorialRoot n < (n : ℝ) + (m : ℝ)) :
    m = sigmaSeq scaledFactorialRoot n := by
  have hge : (n : ℝ) ≤ scaledFactorialRoot n :=
    natCast_le_of_step_bounds one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) hn
  have hm1 : 1 ≤ m := by
    have hlt : (n : ℝ) < (n : ℝ) + (m : ℝ) := lt_of_le_of_lt hge hm_hi
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm_nat : 0 < m := by exact_mod_cast hm_pos
    omega
  exact ((sigmaSeq_eq_iff hge).mpr ⟨hm1, hm_lo, hm_hi⟩).symm

/-! ### Main minimality theorem (`TheoremMain`) -/

/-- Part (a) of the main theorem: for $n \ge 3$ and $m$ determined by
$n + m - 1 \le e \sqrt[n]{n!} < n + m$, one has $2 \le m = \sigma_n < n$ and the segment
$\sigma_{n - m}, \dots, \sigma_n$ takes one or two values. -/
theorem minFactGePow_main_part_a {n m : ℕ} (hn : 3 ≤ n)
    (hm_lo : (n : ℝ) + (m : ℝ) - 1 ≤ scaledFactorialRoot n)
    (hm_hi : scaledFactorialRoot n < (n : ℝ) + (m : ℝ)) :
    2 ≤ m ∧ m = sigmaSeq scaledFactorialRoot n ∧ m < n ∧
      (((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card = 1 ∨
        ((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card = 2) := by
  have hm : m = sigmaSeq scaledFactorialRoot n :=
    eq_sigmaSeq_scaledFactorialRoot_of_bounds (by omega) hm_lo hm_hi
  have hbd := sigmaSeq_scaledFactorialRoot_bounds_of_three_le hn
  have hcard := card_image_sigmaSeq_scaledFactorialRoot_eq_one_or_two hn
  rw [← hm] at hbd hcard
  exact ⟨hbd.1, hm, hbd.2, hcard⟩

/-- Part (b), one-value case: if $n \ge 3$, $n / e < a \le (n + 1) / e$, $m = \sigma_n$, and
$\sigma_{n - m}, \dots, \sigma_n$ takes one value, then $n_a = n - m + 1$ or $n_a = n - m + 2$. -/
theorem minFactGePow_of_card_eq_one {n m : ℕ} {a : ℝ} (hn : 3 ≤ n)
    (ha_lo : (n : ℝ) / Real.exp 1 < a) (ha_hi : a ≤ ((n : ℝ) + 1) / Real.exp 1)
    (hm_lo : (n : ℝ) + (m : ℝ) - 1 ≤ scaledFactorialRoot n)
    (hm_hi : scaledFactorialRoot n < (n : ℝ) + (m : ℝ))
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card = 1) :
    minFactGePow a = n - m + 1 ∨ minFactGePow a = n - m + 2 := by
  obtain ⟨hm2, hm, hmn, _⟩ := minFactGePow_main_part_a hn hm_lo hm_hi
  have ha1 : 1 < a := one_lt_of_three_le_of_div_exp_lt hn ha_lo
  have hseg := bounds_of_card_image_sigmaSeq_eq_one one_le_scaledFactorialRoot_one
    (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) hm2 hm hmn hcard
  exact minFactGePow_eq_add_one_or_add_two ha1 (by omega)
    (factorialRoot_lt_of_scaled_lt hseg.2.1 ha_lo)
    (le_factorialRoot_of_le_scaled hseg.2.2.2.2.1 ha_hi)

/-- Part (b), two-value case with $\ell = n - m$: if $n \ge 3$, $n / e < a \le (n + 1) / e$,
$m = \sigma_n$, the segment takes two values, and the jump occurs at $\ell = n - m$, then
$n_a = n - m + 1$ or $n_a = n - m + 2$. -/
theorem minFactGePow_of_card_eq_two_jump_eq_sub {n m ℓ : ℕ} {a : ℝ} (hn : 3 ≤ n)
    (ha_lo : (n : ℝ) / Real.exp 1 < a) (ha_hi : a ≤ ((n : ℝ) + 1) / Real.exp 1)
    (hm_lo : (n : ℝ) + (m : ℝ) - 1 ≤ scaledFactorialRoot n)
    (hm_hi : scaledFactorialRoot n < (n : ℝ) + (m : ℝ))
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card = 2)
    (hl1 : n - m ≤ ℓ) (hl2 : ℓ < n)
    (hjump : sigmaSeq scaledFactorialRoot (ℓ + 1) = sigmaSeq scaledFactorialRoot ℓ + 1)
    (hle : ℓ = n - m) :
    minFactGePow a = n - m + 1 ∨ minFactGePow a = n - m + 2 := by
  obtain ⟨hm2, hm, hmn, _⟩ := minFactGePow_main_part_a hn hm_lo hm_hi
  have ha1 : 1 < a := one_lt_of_three_le_of_div_exp_lt hn ha_lo
  have hloT := lower_bound_of_card_image_sigmaSeq_eq_two one_le_scaledFactorialRoot_one
    (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) hm2 hm hmn hcard
  have hhiT := bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub one_le_scaledFactorialRoot_one
    (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) hm2 hm hmn hcard hl1 hl2 hjump hle
  exact minFactGePow_eq_add_one_or_add_two ha1 (by omega)
    (factorialRoot_lt_of_scaled_lt (by linarith [hloT.2]) ha_lo)
    (le_factorialRoot_of_le_scaled hhiT.2.2.1 ha_hi)

/-- Part (c) of the main theorem: if $n \ge 3$, $n / e < a \le (n + 1) / e$, $m = \sigma_n$, the
segment takes two values, and the jump occurs at $\ell = n - m + 1$, then $n_a = n - m + 2$
uniquely. -/
theorem minFactGePow_of_card_eq_two_jump_eq_sub_add_one {n m ℓ : ℕ} {a : ℝ} (hn : 3 ≤ n)
    (ha_lo : (n : ℝ) / Real.exp 1 < a) (ha_hi : a ≤ ((n : ℝ) + 1) / Real.exp 1)
    (hm_lo : (n : ℝ) + (m : ℝ) - 1 ≤ scaledFactorialRoot n)
    (hm_hi : scaledFactorialRoot n < (n : ℝ) + (m : ℝ))
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card = 2)
    (hl1 : n - m ≤ ℓ) (hl2 : ℓ < n)
    (hjump : sigmaSeq scaledFactorialRoot (ℓ + 1) = sigmaSeq scaledFactorialRoot ℓ + 1)
    (hle : ℓ = n - m + 1) :
    minFactGePow a = n - m + 2 := by
  obtain ⟨hm2, hm, hmn, _⟩ := minFactGePow_main_part_a hn hm_lo hm_hi
  have ha1 : 1 < a := one_lt_of_three_le_of_div_exp_lt hn ha_lo
  have hseg := bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub_add_one
    one_le_scaledFactorialRoot_one (fun _ hk ↦ scaledFactorialRoot_step_bounds hk)
    hm2 hm hmn hcard hl1 hl2 hjump hle
  exact minFactGePow_eq_succ_of_Ioc ha1 (by omega)
    (factorialRoot_lt_of_scaled_lt hseg.1.2 ha_lo)
    (le_factorialRoot_of_le_scaled hseg.2.1 ha_hi)

/-- Part (d) of the main theorem: if $n \ge 3$, $n / e < a \le (n + 1) / e$, $m = \sigma_n$, the
segment takes two values, and the jump satisfies $\ell \ge n - m + 2$, then $n_a = n - m + 2$ or
$n_a = n - m + 3$. -/
theorem minFactGePow_of_card_eq_two_jump_ge_sub_add_two {n m ℓ : ℕ} {a : ℝ} (hn : 3 ≤ n)
    (ha_lo : (n : ℝ) / Real.exp 1 < a) (ha_hi : a ≤ ((n : ℝ) + 1) / Real.exp 1)
    (hm_lo : (n : ℝ) + (m : ℝ) - 1 ≤ scaledFactorialRoot n)
    (hm_hi : scaledFactorialRoot n < (n : ℝ) + (m : ℝ))
    (hcard : ((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card = 2)
    (hl1 : n - m ≤ ℓ) (hl2 : ℓ < n)
    (hjump : sigmaSeq scaledFactorialRoot (ℓ + 1) = sigmaSeq scaledFactorialRoot ℓ + 1)
    (hle : n - m + 2 ≤ ℓ) :
    minFactGePow a = n - m + 2 ∨ minFactGePow a = n - m + 3 := by
  obtain ⟨hm2, hm, hmn, _⟩ := minFactGePow_main_part_a hn hm_lo hm_hi
  have ha1 : 1 < a := one_lt_of_three_le_of_div_exp_lt hn ha_lo
  rcases eq_or_lt_of_le hle with rfl | hge3
  · have hseg := bounds_of_card_image_sigmaSeq_eq_two_of_jump_eq_sub_add_two
      one_le_scaledFactorialRoot_one (fun _ hk ↦ scaledFactorialRoot_step_bounds hk)
      hm2 hm hmn hcard hl1 hl2 hjump rfl
    have h2 := minFactGePow_eq_add_one_or_add_two (k := n - m + 1) ha1 (by omega)
      (factorialRoot_lt_of_scaled_lt hseg.1.2.1 ha_lo)
      (le_factorialRoot_of_le_scaled (by linarith [hseg.2.1]) ha_hi)
    simpa [Nat.add_assoc] using h2
  · have hseg := bounds_of_card_image_sigmaSeq_eq_two_of_sub_add_three_le_jump
      one_le_scaledFactorialRoot_one (fun _ hk ↦ scaledFactorialRoot_step_bounds hk)
      hm2 hm hmn hcard hl1 hl2 hjump (by omega)
    have h2 := minFactGePow_eq_add_one_or_add_two (k := n - m + 1) ha1 (by omega)
      (factorialRoot_lt_of_scaled_lt hseg.2.1 ha_lo)
      (le_factorialRoot_of_le_scaled hseg.2.2.2.2.1 ha_hi)
    simpa [Nat.add_assoc] using h2

/-- Main minimality theorem: suppose $n \ge 3$, $n / e < a \le (n + 1) / e$, and $m$ is
determined by $n + m - 1 \le e \sqrt[n]{n!} < n + m$. Then:
(a) $2 \le m = \sigma_n < n$ and $\sigma_{n - m}, \dots, \sigma_n$ takes one or two values;
(b) if the segment takes one value, or takes two values with jump $\ell = n - m$, then
$n_a = n - m + 1$ or $n_a = n - m + 2$;
(c) if the segment takes two values with jump $\ell = n - m + 1$, then $n_a = n - m + 2$;
(d) if the segment takes two values with jump $\ell \ge n - m + 2$, then
$n_a = n - m + 2$ or $n_a = n - m + 3$. -/
theorem minFactGePow_classification {n m : ℕ} {a : ℝ} (hn : 3 ≤ n)
    (ha_lo : (n : ℝ) / Real.exp 1 < a) (ha_hi : a ≤ ((n : ℝ) + 1) / Real.exp 1)
    (hm_lo : (n : ℝ) + (m : ℝ) - 1 ≤ scaledFactorialRoot n)
    (hm_hi : scaledFactorialRoot n < (n : ℝ) + (m : ℝ)) :
    (2 ≤ m ∧ m = sigmaSeq scaledFactorialRoot n ∧ m < n ∧
      (((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card = 1 ∨
        ((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card = 2)) ∧
    (((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card = 2 →
      ∃! ℓ : ℕ, n - m ≤ ℓ ∧ ℓ < n ∧
        sigmaSeq scaledFactorialRoot (ℓ + 1) = sigmaSeq scaledFactorialRoot ℓ + 1) ∧
    (((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card = 1 →
      minFactGePow a = n - m + 1 ∨ minFactGePow a = n - m + 2) ∧
    (∀ ℓ, ((Finset.Icc (n - m) n).image (sigmaSeq scaledFactorialRoot)).card = 2 →
      n - m ≤ ℓ → ℓ < n →
      sigmaSeq scaledFactorialRoot (ℓ + 1) = sigmaSeq scaledFactorialRoot ℓ + 1 →
      (ℓ = n - m → minFactGePow a = n - m + 1 ∨ minFactGePow a = n - m + 2) ∧
      (ℓ = n - m + 1 → minFactGePow a = n - m + 2) ∧
      (n - m + 2 ≤ ℓ → minFactGePow a = n - m + 2 ∨ minFactGePow a = n - m + 3)) := by
  have hpartA := minFactGePow_main_part_a hn hm_lo hm_hi
  have ⟨hm2, hm, hmn, _⟩ := hpartA
  refine ⟨hpartA, ?_, ?_, ?_⟩
  · intro hcard
    obtain ⟨ℓ, ⟨hl1, hl2, hL, hR⟩, huniq⟩ := existsUnique_jump_of_card_image_sigmaSeq_eq_two
      one_le_scaledFactorialRoot_one (fun _ hk ↦ scaledFactorialRoot_step_bounds hk)
      hm2 hm hmn hcard
    have hjump : sigmaSeq scaledFactorialRoot (ℓ + 1) = sigmaSeq scaledFactorialRoot ℓ + 1 :=
      (jump_mem_segment_iff one_le_scaledFactorialRoot_one
        (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) hm2 hm hmn hcard hl1 hl2).mp ⟨hL, hR⟩
    refine ⟨ℓ, ⟨hl1, hl2, hjump⟩, ?_⟩
    rintro ℓ' ⟨hl1', hl2', hjump'⟩
    have hLR' := (jump_mem_segment_iff one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) hm2 hm hmn hcard hl1' hl2').mpr hjump'
    exact huniq ℓ' ⟨hl1', hl2', hLR'.1, hLR'.2⟩
  · exact minFactGePow_of_card_eq_one hn ha_lo ha_hi hm_lo hm_hi
  · intro ℓ hcard hl1 hl2 hjump
    exact ⟨minFactGePow_of_card_eq_two_jump_eq_sub hn ha_lo ha_hi hm_lo hm_hi
        hcard hl1 hl2 hjump,
      minFactGePow_of_card_eq_two_jump_eq_sub_add_one hn ha_lo ha_hi hm_lo hm_hi
        hcard hl1 hl2 hjump,
      minFactGePow_of_card_eq_two_jump_ge_sub_add_two hn ha_lo ha_hi hm_lo hm_hi
        hcard hl1 hl2 hjump⟩

/-- Unconditional three-possibility summary: for $n \ge 3$, $n / e < a \le (n + 1) / e$, and
$m = \sigma_n$, the minimal integer $n_a$ equals $n - m + 1$, $n - m + 2$, or $n - m + 3$. -/
theorem minFactGePow_mem_three_possibilities {n m : ℕ} {a : ℝ} (hn : 3 ≤ n)
    (ha_lo : (n : ℝ) / Real.exp 1 < a) (ha_hi : a ≤ ((n : ℝ) + 1) / Real.exp 1)
    (hm_lo : (n : ℝ) + (m : ℝ) - 1 ≤ scaledFactorialRoot n)
    (hm_hi : scaledFactorialRoot n < (n : ℝ) + (m : ℝ)) :
    minFactGePow a = n - m + 1 ∨ minFactGePow a = n - m + 2 ∨ minFactGePow a = n - m + 3 := by
  obtain ⟨⟨_, _, _, hcard⟩, huniq, hone, htwo⟩ :=
    minFactGePow_classification hn ha_lo ha_hi hm_lo hm_hi
  rcases hcard with h1 | h2
  · rcases hone h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨ℓ, ⟨hl1, hl2, hjump⟩, _⟩ := huniq h2
    obtain ⟨hb, hc, hd⟩ := htwo ℓ h2 hl1 hl2 hjump
    rcases lt_or_ge ℓ (n - m + 2) with hlt | hge
    · rcases (show ℓ = n - m ∨ ℓ = n - m + 1 by omega) with rfl | rfl
      · rcases hb rfl with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inl (hc rfl))
    · exact Or.inr (hd hge)

/-! ### Concrete intended-domain witnesses for all five classification branches -/

private theorem card_image_pair_eq_two {s : Finset ℕ} {f : ℕ → ℕ} {u v : ℕ}
    (huv : u ≠ v) (hu : u ∈ s.image f) (hv : v ∈ s.image f)
    (hsub : s.image f ⊆ {u, v}) : (s.image f).card = 2 := by
  have heq : s.image f = {u, v} := Finset.Subset.antisymm hsub (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption)
  rw [heq, Finset.card_pair huv]

/-- Branch (b), one-value witness at $n = 10$: $m = \sigma_{10} = 3$, the segment
$\sigma_7, \dots, \sigma_{10}$ is constant ($= 3$), and $n_a \in \{8, 9\}$ for every
$a \in (10 / e, 11 / e]$. -/
theorem branch_witness_const_ten :
    sigmaSeq scaledFactorialRoot 10 = 3 ∧
      ((Finset.Icc 7 10).image (sigmaSeq scaledFactorialRoot)).card = 1 ∧
      ∀ a : ℝ, (10 : ℝ) / Real.exp 1 < a → a ≤ (11 : ℝ) / Real.exp 1 →
        minFactGePow a = 8 ∨ minFactGePow a = 9 := by
  have hs10 : sigmaSeq scaledFactorialRoot 10 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour (by decide) (by decide)
  have hconst : ∀ k ∈ Finset.Icc (10 - 3) 10,
      sigmaSeq scaledFactorialRoot k = sigmaSeq scaledFactorialRoot 10 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [hs10]
    exact sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour (by omega) (by omega)
  have hcard : ((Finset.Icc 7 10).image (sigmaSeq scaledFactorialRoot)).card = 1 :=
    (card_image_sigmaSeq_eq_one_iff scaledFactorialRoot 10 3).mpr hconst
  refine ⟨hs10, hcard, fun a ha_lo ha_hi ↦ ?_⟩
  have hge10 : (10 : ℝ) ≤ scaledFactorialRoot 10 :=
    natCast_le_of_step_bounds one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) (by decide)
  obtain ⟨_, hm_lo, hm_hi⟩ := (sigmaSeq_eq_iff hge10).mp hs10
  have hres := minFactGePow_of_card_eq_one (n := 10) (m := 3) (by decide) ha_lo
    (by norm_num at ha_hi ⊢; exact ha_hi) hm_lo hm_hi hcard
  simpa using hres

private theorem card_image_Icc_eq_two_of_jump_at_three {a b : ℕ}
    (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (hb4 : 4 ≤ b) (hb54 : b ≤ 54) :
    ((Finset.Icc a b).image (sigmaSeq scaledFactorialRoot)).card = 2 := by
  have hs3 : sigmaSeq scaledFactorialRoot 3 = 2 :=
    sigmaSeq_scaledFactorialRoot_of_one_le_le_three (by decide) le_rfl
  have hs4 : sigmaSeq scaledFactorialRoot 4 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour le_rfl (by decide)
  refine card_image_pair_eq_two (u := 2) (v := 3) (by decide)
    (Finset.mem_image.mpr ⟨3, Finset.mem_Icc.mpr ⟨ha3, by omega⟩, hs3⟩)
    (Finset.mem_image.mpr ⟨4, Finset.mem_Icc.mpr ⟨by omega, hb4⟩, hs4⟩) ?_
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
  rw [Finset.mem_Icc] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases le_or_gt k 3 with hk3 | hk4
  · exact Or.inl (sigmaSeq_scaledFactorialRoot_of_one_le_le_three (by omega) hk3)
  · exact Or.inr (sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour (by omega) (by omega))

/-- Branch (b), two-value $\ell = n - m$ witness at $n = 6$: $m = \sigma_6 = 3$, the segment
$\sigma_3, \dots, \sigma_6$ takes values $\{2, 3\}$ with jump at $\ell = 3 = 6 - 3$, and
$n_a \in \{4, 5\}$ for every $a \in (6 / e, 7 / e]$. -/
theorem branch_witness_two_val_jump_eq_sub_six :
    sigmaSeq scaledFactorialRoot 6 = 3 ∧
      ((Finset.Icc 3 6).image (sigmaSeq scaledFactorialRoot)).card = 2 ∧
      sigmaSeq scaledFactorialRoot 4 = sigmaSeq scaledFactorialRoot 3 + 1 ∧
      ∀ a : ℝ, (6 : ℝ) / Real.exp 1 < a → a ≤ (7 : ℝ) / Real.exp 1 →
        minFactGePow a = 4 ∨ minFactGePow a = 5 := by
  have hs3 : sigmaSeq scaledFactorialRoot 3 = 2 :=
    sigmaSeq_scaledFactorialRoot_of_one_le_le_three (by decide) le_rfl
  have hs4 : sigmaSeq scaledFactorialRoot 4 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour le_rfl (by decide)
  have hs6 : sigmaSeq scaledFactorialRoot 6 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour (by decide) (by decide)
  have hcard : ((Finset.Icc 3 6).image (sigmaSeq scaledFactorialRoot)).card = 2 :=
    card_image_Icc_eq_two_of_jump_at_three (by decide) le_rfl (by decide) (by decide)
  have hjump : sigmaSeq scaledFactorialRoot 4 = sigmaSeq scaledFactorialRoot 3 + 1 := by omega
  refine ⟨hs6, hcard, hjump, fun a ha_lo ha_hi ↦ ?_⟩
  have hge6 : (6 : ℝ) ≤ scaledFactorialRoot 6 :=
    natCast_le_of_step_bounds one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) (by decide)
  obtain ⟨_, hm_lo, hm_hi⟩ := (sigmaSeq_eq_iff hge6).mp hs6
  have hres := minFactGePow_of_card_eq_two_jump_eq_sub (n := 6) (m := 3) (ℓ := 3) (by decide)
    ha_lo (by norm_num at ha_hi ⊢; exact ha_hi) hm_lo hm_hi hcard (by decide) (by decide)
    hjump rfl
  simpa using hres

/-- Branch (c), unique-value witness at $n = 5$: $m = \sigma_5 = 3$, the segment
$\sigma_2, \dots, \sigma_5$ takes values $\{2, 3\}$ with jump at $\ell = 3 = 5 - 3 + 1$, and
$n_a = 4$ uniquely for every $a \in (5 / e, 6 / e]$. -/
theorem branch_witness_two_val_jump_eq_sub_add_one_five :
    sigmaSeq scaledFactorialRoot 5 = 3 ∧
      ((Finset.Icc 2 5).image (sigmaSeq scaledFactorialRoot)).card = 2 ∧
      sigmaSeq scaledFactorialRoot 4 = sigmaSeq scaledFactorialRoot 3 + 1 ∧
      ∀ a : ℝ, (5 : ℝ) / Real.exp 1 < a → a ≤ (6 : ℝ) / Real.exp 1 →
        minFactGePow a = 4 := by
  have hs3 : sigmaSeq scaledFactorialRoot 3 = 2 :=
    sigmaSeq_scaledFactorialRoot_of_one_le_le_three (by decide) le_rfl
  have hs4 : sigmaSeq scaledFactorialRoot 4 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour le_rfl (by decide)
  have hs5 : sigmaSeq scaledFactorialRoot 5 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour (by decide) (by decide)
  have hcard : ((Finset.Icc 2 5).image (sigmaSeq scaledFactorialRoot)).card = 2 :=
    card_image_Icc_eq_two_of_jump_at_three (by decide) (by decide) (by decide) (by decide)
  have hjump : sigmaSeq scaledFactorialRoot 4 = sigmaSeq scaledFactorialRoot 3 + 1 := by omega
  refine ⟨hs5, hcard, hjump, fun a ha_lo ha_hi ↦ ?_⟩
  have hge5 : (5 : ℝ) ≤ scaledFactorialRoot 5 :=
    natCast_le_of_step_bounds one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) (by decide)
  obtain ⟨_, hm_lo, hm_hi⟩ := (sigmaSeq_eq_iff hge5).mp hs5
  have hres := minFactGePow_of_card_eq_two_jump_eq_sub_add_one (n := 5) (m := 3) (ℓ := 3)
    (by decide) ha_lo (by norm_num at ha_hi ⊢; exact ha_hi) hm_lo hm_hi hcard
    (by decide) (by decide) hjump rfl
  simpa using hres

/-- Branch (d), $\ell = n - m + 2$ witness at $n = 4$: $m = \sigma_4 = 3$, the segment
$\sigma_1, \dots, \sigma_4$ takes values $\{2, 3\}$ with jump at $\ell = 3 = 4 - 3 + 2$, and
$n_a \in \{3, 4\}$ for every $a \in (4 / e, 5 / e]$. -/
theorem branch_witness_two_val_jump_eq_sub_add_two_four :
    sigmaSeq scaledFactorialRoot 4 = 3 ∧
      ((Finset.Icc 1 4).image (sigmaSeq scaledFactorialRoot)).card = 2 ∧
      sigmaSeq scaledFactorialRoot 4 = sigmaSeq scaledFactorialRoot 3 + 1 ∧
      ∀ a : ℝ, (4 : ℝ) / Real.exp 1 < a → a ≤ (5 : ℝ) / Real.exp 1 →
        minFactGePow a = 3 ∨ minFactGePow a = 4 := by
  have hs3 : sigmaSeq scaledFactorialRoot 3 = 2 :=
    sigmaSeq_scaledFactorialRoot_of_one_le_le_three (by decide) le_rfl
  have hs4 : sigmaSeq scaledFactorialRoot 4 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour le_rfl (by decide)
  have hcard : ((Finset.Icc 1 4).image (sigmaSeq scaledFactorialRoot)).card = 2 :=
    card_image_Icc_eq_two_of_jump_at_three le_rfl (by decide) le_rfl (by decide)
  have hjump : sigmaSeq scaledFactorialRoot 4 = sigmaSeq scaledFactorialRoot 3 + 1 := by omega
  refine ⟨hs4, hcard, hjump, fun a ha_lo ha_hi ↦ ?_⟩
  have hge4 : (4 : ℝ) ≤ scaledFactorialRoot 4 :=
    natCast_le_of_step_bounds one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) (by decide)
  obtain ⟨_, hm_lo, hm_hi⟩ := (sigmaSeq_eq_iff hge4).mp hs4
  have hres := minFactGePow_of_card_eq_two_jump_ge_sub_add_two (n := 4) (m := 3) (ℓ := 3)
    (by decide) ha_lo (by norm_num at ha_hi ⊢; exact ha_hi) hm_lo hm_hi hcard
    (by decide) (by decide) hjump (by decide)
  simpa using hres

/-- Branch (d), $\ell \ge n - m + 3$ witness at $n = 55$: $m = \sigma_{55} = 4$, the segment
$\sigma_{51}, \dots, \sigma_{55}$ takes values $\{3, 4\}$ with jump at
$\ell = 54 = 55 - 4 + 3$, and $n_a \in \{53, 54\}$ for every $a \in (55 / e, 56 / e]$. -/
theorem branch_witness_two_val_jump_ge_sub_add_three_fiftyfive :
    sigmaSeq scaledFactorialRoot 55 = 4 ∧
      ((Finset.Icc 51 55).image (sigmaSeq scaledFactorialRoot)).card = 2 ∧
      sigmaSeq scaledFactorialRoot 55 = sigmaSeq scaledFactorialRoot 54 + 1 ∧
      ∀ a : ℝ, (55 : ℝ) / Real.exp 1 < a → a ≤ (56 : ℝ) / Real.exp 1 →
        minFactGePow a = 53 ∨ minFactGePow a = 54 := by
  have hs54 : sigmaSeq scaledFactorialRoot 54 = 3 :=
    sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour (by decide) le_rfl
  have hs55 : sigmaSeq scaledFactorialRoot 55 = 4 := sigmaSeq_scaledFactorialRoot_fiftyfive
  have hcard : ((Finset.Icc 51 55).image (sigmaSeq scaledFactorialRoot)).card = 2 := by
    refine card_image_pair_eq_two (u := 3) (v := 4) (by decide)
      (Finset.mem_image.mpr ⟨54, by decide, hs54⟩)
      (Finset.mem_image.mpr ⟨55, by decide, hs55⟩) ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases le_or_gt k 54 with hk54 | hk55
    · exact Or.inl (sigmaSeq_scaledFactorialRoot_of_four_le_le_fiftyfour (by omega) hk54)
    · have hk_eq : k = 55 := by omega
      exact Or.inr (hk_eq ▸ hs55)
  have hjump : sigmaSeq scaledFactorialRoot 55 = sigmaSeq scaledFactorialRoot 54 + 1 := by omega
  refine ⟨hs55, hcard, hjump, fun a ha_lo ha_hi ↦ ?_⟩
  have hge55 : (55 : ℝ) ≤ scaledFactorialRoot 55 :=
    natCast_le_of_step_bounds one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) (by decide)
  obtain ⟨_, hm_lo, hm_hi⟩ := (sigmaSeq_eq_iff hge55).mp hs55
  have hres := minFactGePow_of_card_eq_two_jump_ge_sub_add_two (n := 55) (m := 4) (ℓ := 54)
    (by decide) ha_lo (by norm_num at ha_hi ⊢; exact ha_hi) hm_lo hm_hi hcard
    (by decide) (by decide) hjump (by decide)
  simpa using hres

/-! ### Closing interval-covering property -/

/-- Every half-open interval $(n / e, (n + 1) / e]$ ($n \ge 3$) is contained in either a single
factorial-root interval $(t_k, t_{k + 1}]$ or the union of two consecutive intervals
$(t_k, t_{k + 1}] \cup (t_{k + 1}, t_{k + 2}]$. -/
theorem Ioc_div_exp_subset_factorialRoot_Ioc {n : ℕ} (hn : 3 ≤ n) :
    (∃ k : ℕ, 1 ≤ k ∧
      Ioc ((n : ℝ) / Real.exp 1) (((n : ℝ) + 1) / Real.exp 1) ⊆
        Ioc (factorialRoot k) (factorialRoot (k + 1))) ∨
    (∃ k : ℕ, 1 ≤ k ∧
      Ioc ((n : ℝ) / Real.exp 1) (((n : ℝ) + 1) / Real.exp 1) ⊆
        Ioc (factorialRoot k) (factorialRoot (k + 1)) ∪
          Ioc (factorialRoot (k + 1)) (factorialRoot (k + 2))) := by
  set m := sigmaSeq scaledFactorialRoot n with hm_def
  have hge : (n : ℝ) ≤ scaledFactorialRoot n :=
    natCast_le_of_step_bounds one_le_scaledFactorialRoot_one
      (fun _ hk ↦ scaledFactorialRoot_step_bounds hk) (by omega)
  obtain ⟨_, hm_lo, hm_hi⟩ := (sigmaSeq_eq_iff hge).mp hm_def.symm
  obtain ⟨⟨hm2, _, hmn, hcard⟩, huniq, _, _⟩ :=
    minFactGePow_classification hn (a := ((n : ℝ) + 1) / Real.exp 1)
      (div_lt_div_of_pos_right (by linarith) (Real.exp_pos 1)) le_rfl hm_lo hm_hi
  have hcover2 : ∀ k ≥ 1,
      (∀ a ∈ Ioc ((n : ℝ) / Real.exp 1) (((n : ℝ) + 1) / Real.exp 1),
        minFactGePow a = k + 1 ∨ minFactGePow a = k + 2) →
      Ioc ((n : ℝ) / Real.exp 1) (((n : ℝ) + 1) / Real.exp 1) ⊆
        Ioc (factorialRoot k) (factorialRoot (k + 1)) ∪
          Ioc (factorialRoot (k + 1)) (factorialRoot (k + 2)) := by
    intro k _ hmem a ha
    have ha1 : 1 < a := one_lt_of_three_le_of_div_exp_lt hn ha.1
    rcases hmem a ha with heq | heq
    · have hbd := (minFactGePow_eq_iff ha1).mp heq
      exact Or.inl ⟨by simpa using hbd.2.1, hbd.2.2⟩
    · have hbd := (minFactGePow_eq_iff ha1).mp heq
      exact Or.inr ⟨by simpa using hbd.2.1, hbd.2.2⟩
  rcases hcard with h1 | h2
  · refine Or.inr ⟨n - m, by omega, hcover2 (n - m) (by omega) fun a ha ↦ ?_⟩
    exact minFactGePow_of_card_eq_one hn ha.1 ha.2 hm_lo hm_hi h1
  · obtain ⟨ℓ, ⟨hl1, hl2, hjump⟩, _⟩ := huniq h2
    rcases lt_or_ge ℓ (n - m + 2) with hlt | hge2
    · rcases (show ℓ = n - m ∨ ℓ = n - m + 1 by omega) with rfl | rfl
      · refine Or.inr ⟨n - m, by omega, hcover2 (n - m) (by omega) fun a ha ↦ ?_⟩
        exact minFactGePow_of_card_eq_two_jump_eq_sub hn ha.1 ha.2 hm_lo hm_hi h2
          hl1 hl2 hjump rfl
      · refine Or.inl ⟨n - m + 1, by omega, fun a ha ↦ ?_⟩
        have ha1 : 1 < a := one_lt_of_three_le_of_div_exp_lt hn ha.1
        have heq := minFactGePow_of_card_eq_two_jump_eq_sub_add_one hn ha.1 ha.2 hm_lo hm_hi h2
          hl1 hl2 hjump rfl
        have hbd := (minFactGePow_eq_iff ha1).mp heq
        exact ⟨by simpa using hbd.2.1, hbd.2.2⟩
    · refine Or.inr ⟨n - m + 1, by omega, hcover2 (n - m + 1) (by omega) fun a ha ↦ ?_⟩
      simpa [Nat.add_assoc] using
        minFactGePow_of_card_eq_two_jump_ge_sub_add_two hn ha.1 ha.2 hm_lo hm_hi h2
          hl1 hl2 hjump hge2

end Papers.arxiv_2106_02002
