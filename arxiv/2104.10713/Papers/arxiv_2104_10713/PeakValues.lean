module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Schwob, Peter Shiue, Rama
   Venkat, "Novel Theorems and Algorithms Relating to the Collatz Conjecture", arXiv:2104.10713,
   https://arxiv.org/abs/2104.10713. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10713.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Collatz Peak Values, Odd Predecessors, Descent, and First Divisibility Family

Formalization of the first half of Subsection 2.2 (Peak Values) of Schwob, Shiue, and Venkat,
*Novel Theorems and Algorithms Relating to the Collatz Conjecture* (`arXiv:2104.10713`): the
$4$-divisibility of peak values, congruence $u \equiv 1 \pmod 4$ of odd predecessors, strict
odd-part descent $v < u$ (with boundary counterexamples at $n \in \{1, 4\}$), and the odd-$k$
divisibility family $u = 2 \cdot 4^t k + (4^{t+1} - 1)/3$.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry`s and no custom axioms.

## Main declarations

- `oddPartAfterPeak`, `oddPartAfterPeak_def`, `oddPartAfterPeak_eq_collatz_iter`,
  `odd_oddPartAfterPeak`, `oddPartAfterPeak_of_eq_two_pow_mul_odd`: odd iterate immediately
  following a peak value and its $2$-adic API.
- `theorem_2_10`, `theorem_2_10_of_conjecture`: $4$-divisibility of bounded peak values.
- `theorem_2_11`, `theorem_2_11_of_one_lt`, `theorem_2_11_exists`: existence of odd peak
  predecessors and congruence `u % 4 = 1`.
- `theorem_2_12_counterexample_at_one`, `theorem_2_12_counterexample_at_four`, `theorem_2_12`,
  `theorem_2_12_of_three_le`, `theorem_2_12_of_odd_three_le`, `theorem_2_12_of_five_le`:
  boundary witnesses at `n ∈ {1, 4}` and strict descent `oddPartAfterPeak (collatzPeak n) < u`.
- `theorem_2_13`, `theorem_2_13_peak`, `special_case_2_14`, `special_case_2_15`,
  `special_case_2_16`, `example_2_17`, `example_2_18`: family
  `u = 2 * 4 ^ t * k + (4 ^ (t + 1) - 1) / 3` (`Odd k`).

## Source correspondence

- `paper.tex` (`arXiv:2104.10713`, Subsection 2.2, lines 401–487,
  excluding the uncompiled `\begin{comment}...\end{comment}` block at lines 433–455):
  - Theorem 2.10 (lines 405–414): `theorem_2_10`, `theorem_2_10_of_conjecture`.
  - Theorem 2.11 (lines 416–422): `theorem_2_11`, `theorem_2_11_of_one_lt`, `theorem_2_11_exists`.
  - Theorem 2.12 (lines 424–430; proof at line 429 writes "By Theorem 2" referring to Theorem
    2.11): `theorem_2_12_counterexample_at_one`, `theorem_2_12_counterexample_at_four`,
    `theorem_2_12`, `theorem_2_12_of_three_le`, `theorem_2_12_of_odd_three_le`,
    `theorem_2_12_of_five_le`.
  - Theorem 2.13, Special Cases 2.14–2.16, Examples 2.17–2.18 (lines 459–487):
    `theorem_2_13`, `theorem_2_13_peak`, `special_case_2_14`–`special_case_2_16`,
    `example_2_17`, `example_2_18`.

## Formalization Notes

- **Boundary case at $n \in \{1, 2, 4\}$ (Theorems 2.11 and 2.12, `paper.tex:416-430`)**: With
  $\mathbb{N} = \{1, 2, \dots\}$ (`paper.tex:137`), at $n \in \{1, 2, 4\}$ the peak value is
  `p = 4` with unique odd predecessor `u = 1` and following odd iterate `v = 1`. Thus
  `u = 4 * 0 + 1` admits no positive `l ≥ 1` (Theorem 2.11's parenthetical `u = 4l + 1` for
  `l ∈ ℕ`) and `¬ (v < u)` (Theorem 2.12), witnessed in `theorem_2_12_counterexample_at_one` and
  `theorem_2_12_counterexample_at_four`. Requiring `1 < u` (equivalently `3 ≤ n` with `n ≠ 4`,
  `3 ≤ n` with `Odd n`, or `5 ≤ n`) restores both `1 ≤ l` (`theorem_2_11_of_one_lt`) and strict
  descent `v < u` (`theorem_2_12`).
-/

public section

open PaperLib

namespace Papers.arxiv_2104_10713

/-! ### 1. Odd Iterate After a Peak and Fundamental Peak Properties -/

/-- The odd natural number obtained after dividing out the highest power of `2` from `p`. -/
def oddPartAfterPeak (p : ℕ) : ℕ :=
  p / 2 ^ p.factorization 2

/-- Definitional unfolding of `oddPartAfterPeak`. -/
theorem oddPartAfterPeak_def (p : ℕ) :
    oddPartAfterPeak p = p / 2 ^ p.factorization 2 := by
  rfl

/-- Iterated Collatz characterization: `oddPartAfterPeak p` equals `p.factorization 2` steps of
`Nat.collatzClassicStep` starting from `p`. -/
theorem oddPartAfterPeak_eq_collatz_iter (p : ℕ) :
    oddPartAfterPeak p = Nat.collatzClassicStep^[p.factorization 2] p :=
  (collatzClassicStep_iter_factorization_two p).symm

/-- For every nonzero natural number `p`, `oddPartAfterPeak p` is odd. -/
theorem odd_oddPartAfterPeak {p : ℕ} (hp : p ≠ 0) : Odd (oddPartAfterPeak p) :=
  odd_ordCompl_two hp

/-- Evaluation of `oddPartAfterPeak` from an explicit $2$-adic decomposition `p = 2 ^ e * v`
with `v` odd. -/
theorem oddPartAfterPeak_of_eq_two_pow_mul_odd {p e v : ℕ} (hv : Odd v)
    (hp : p = 2 ^ e * v) : oddPartAfterPeak p = v := by
  rw [oddPartAfterPeak_eq_collatz_iter, collatzClassicStep_iter_eq_of_eq_two_pow_mul_odd hv hp]

/-- For every `n > 0` with a bounded classical Collatz orbit, `4` divides `collatzPeak n`. -/
theorem theorem_2_10 {n : ℕ} (hn : 0 < n)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n)) :
    4 ∣ collatzPeak n ∧ collatzPeak n % 4 = 0 := by
  obtain ⟨k, hk⟩ := collatzPeak_mem_range hbdd
  dsimp only at hk
  have hp_pos : 0 < collatzPeak n := collatzPeak_pos hn hbdd
  have hp_even : collatzPeak n % 2 = 0 := by
    by_contra hodd
    have hk1 : Nat.collatzClassicStep^[k + 1] n = 3 * collatzPeak n + 1 := by
      rw [Function.iterate_succ_apply', hk, collatzClassicStep_mod_two_eq_one (by omega)]
    have hle := collatzClassicStep_iter_le_collatzPeak hbdd (k + 1)
    omega
  have hm_even : (collatzPeak n / 2) % 2 = 0 := by
    by_contra hodd
    have hk1 : Nat.collatzClassicStep^[k + 1] n = collatzPeak n / 2 := by
      rw [Function.iterate_succ_apply', hk, collatzClassicStep_mod_two_eq_zero hp_even]
    have hk2 : Nat.collatzClassicStep^[k + 2] n = 3 * (collatzPeak n / 2) + 1 := by
      rw [Function.iterate_succ_apply', hk1, collatzClassicStep_mod_two_eq_one (by omega)]
    have hle := collatzClassicStep_iter_le_collatzPeak hbdd (k + 2)
    omega
  have hdvd : 4 ∣ collatzPeak n := by omega
  exact ⟨hdvd, Nat.dvd_iff_mod_eq_zero.mp hdvd⟩

/-- Assuming `Nat.CollatzConjecture`, `4` divides `collatzPeak n` for every `n > 0`. -/
theorem theorem_2_10_of_conjecture (hC : Nat.CollatzConjecture) {n : ℕ} (hn : 0 < n) :
    4 ∣ collatzPeak n ∧ collatzPeak n % 4 = 0 :=
  theorem_2_10 hn (collatzConjecture_bddAbove_classic hC hn)

private lemma lt_collatzPeak_of_odd {n : ℕ} (hn : Odd n)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n)) :
    n < collatzPeak n := by
  have h1 : Nat.collatzClassicStep^[1] n = 3 * n + 1 := by
    rw [Function.iterate_one, Nat.collatzClassicStep_of_odd hn]
  have hle := collatzClassicStep_iter_le_collatzPeak hbdd 1
  omega

private lemma exists_odd_predecessor_collatzPeak {n : ℕ} (hlt : n < collatzPeak n)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n)) :
    ∃ u : ℕ, Odd u ∧ u ∈ Set.range (fun k : ℕ ↦ Nat.collatzClassicStep^[k] n) ∧
      Nat.collatzClassicStep u = collatzPeak n := by
  obtain ⟨k₀, hk₀⟩ := collatzPeak_mem_range hbdd
  dsimp only at hk₀
  rcases Nat.eq_zero_or_pos k₀ with rfl | hk0pos
  · simp only [Function.iterate_zero, id_eq] at hk₀
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0pos.ne'
    have hstep : Nat.collatzClassicStep (Nat.collatzClassicStep^[k] n) = collatzPeak n := by
      simpa [Function.iterate_succ_apply'] using hk₀
    have hodd : Odd (Nat.collatzClassicStep^[k] n) := by
      by_contra hnot
      have heven : Even (Nat.collatzClassicStep^[k] n) := Nat.not_odd_iff_even.mp hnot
      rw [Nat.collatzClassicStep_of_even heven] at hstep
      have hle := collatzClassicStep_iter_le_collatzPeak hbdd k
      omega
    exact ⟨Nat.collatzClassicStep^[k] n, hodd, ⟨k, rfl⟩, hstep⟩

/-- Any odd predecessor `u` of `collatzPeak n` (`0 < n` with bounded orbit) satisfies
`u % 4 = 1` and `u = 4 * l + 1` for some `l : ℕ`. -/
theorem theorem_2_11 {n u : ℕ} (hn : 0 < n)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n))
    (hu : Odd u) (hpu : Nat.collatzClassicStep u = collatzPeak n) :
    u % 4 = 1 ∧ ∃ l : ℕ, u = 4 * l + 1 := by
  have hdvd : 4 ∣ collatzPeak n := (theorem_2_10 hn hbdd).1
  rw [← hpu, Nat.collatzClassicStep_of_odd hu] at hdvd
  have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu
  have hmod : u % 4 = 1 := by omega
  exact ⟨hmod, u / 4, by omega⟩

/-- When `1 < u` is an odd predecessor of `collatzPeak n`, `u = 4 * l + 1` with `1 ≤ l`. -/
theorem theorem_2_11_of_one_lt {n u : ℕ} (hn : 0 < n)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n))
    (hu : Odd u) (hpu : Nat.collatzClassicStep u = collatzPeak n) (hu1 : 1 < u) :
    u % 4 = 1 ∧ ∃ l : ℕ, 1 ≤ l ∧ u = 4 * l + 1 := by
  obtain ⟨hmod, l, hl⟩ := theorem_2_11 hn hbdd hu hpu
  exact ⟨hmod, l, by omega, hl⟩

/-- Whenever `0 < n` has a bounded classical Collatz orbit and either `n < collatzPeak n` or
`Odd n`, there exists an odd orbit iterate `u` with `Nat.collatzClassicStep u = collatzPeak n` and
`u ≡ 1 (mod 4)`. -/
theorem theorem_2_11_exists {n : ℕ} (hn : 0 < n)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n))
    (h : n < collatzPeak n ∨ Odd n) :
    ∃ u : ℕ, Odd u ∧ u ∈ Set.range (fun k : ℕ ↦ Nat.collatzClassicStep^[k] n) ∧
      Nat.collatzClassicStep u = collatzPeak n ∧ u % 4 = 1 ∧ ∃ l : ℕ, u = 4 * l + 1 := by
  obtain ⟨u, hu, hmem, hpu⟩ := h.elim
    (fun hlt ↦ exists_odd_predecessor_collatzPeak hlt hbdd)
    (fun hodd ↦ exists_odd_predecessor_collatzPeak (lt_collatzPeak_of_odd hodd hbdd) hbdd)
  obtain ⟨hmod, l, hl⟩ := theorem_2_11 hn hbdd hu hpu
  exact ⟨u, hu, hmem, hpu, hmod, l, hl⟩

/-- Boundary witness at `n = 1`: `p = 4`, `u = 1`, and `v = oddPartAfterPeak p = 1`, so
`u` has no representation `4 * l + 1` with `1 ≤ l` and `¬ (v < u)`. -/
theorem theorem_2_12_counterexample_at_one :
    let p := collatzPeak 1
    let u := 1
    let v := oddPartAfterPeak p
    0 < (1 : ℕ) ∧ Nat.CollatzTerminates 1 ∧ p = 4 ∧ Odd u ∧ Nat.collatzClassicStep u = p ∧
      (∀ l : ℕ, 1 ≤ l → u ≠ 4 * l + 1) ∧ v = 1 ∧ ¬ (v < u) := by
  dsimp only
  have hp : collatzPeak 1 = 4 := collatzPeak_one
  have hv : oddPartAfterPeak (collatzPeak 1) = 1 := by
    rw [hp]
    exact oddPartAfterPeak_of_eq_two_pow_mul_odd odd_one (by decide : 4 = 2 ^ 2 * 1)
  exact ⟨Nat.zero_lt_one, Nat.collatzTerminates_one, hp, odd_one,
    by rw [hp]; decide, fun l hl ↦ by omega, hv, by omega⟩

/-- Boundary witness at `n = 4`: `3 ≤ 4`, `Nat.CollatzTerminates 4`, `Odd 1`, and
`Nat.collatzClassicStep 1 = collatzPeak 4`, while `1` has no representation `4 * l + 1` with
`1 ≤ l` and `oddPartAfterPeak (collatzPeak 4) = 1`. -/
theorem theorem_2_12_counterexample_at_four :
    3 ≤ 4 ∧ Nat.CollatzTerminates 4 ∧ Odd 1 ∧ Nat.collatzClassicStep 1 = collatzPeak 4 ∧
      (∀ l : ℕ, 1 ≤ l → (1 : ℕ) ≠ 4 * l + 1) ∧ ¬ (oddPartAfterPeak (collatzPeak 4) < 1) := by
  have hp : collatzPeak 4 = 4 := collatzPeak_four
  have hv : oddPartAfterPeak (collatzPeak 4) = 1 := by
    rw [hp]
    exact oddPartAfterPeak_of_eq_two_pow_mul_odd odd_one (by decide : 4 = 2 ^ 2 * 1)
  have h4term : Nat.CollatzTerminates 4 :=
    collatzTerminates_iff_classic_all.mpr ⟨2, by decide⟩
  exact ⟨by decide, h4term, odd_one, by rw [hp]; decide, fun l hl ↦ by omega, by omega⟩

/-- Strict odd-part descent across a bounded peak when `1 < u`. -/
theorem theorem_2_12 {n u : ℕ} (hn : 0 < n)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ Nat.collatzClassicStep^[k] n))
    (hu : Odd u) (hpu : Nat.collatzClassicStep u = collatzPeak n) (hu1 : 1 < u) :
    oddPartAfterPeak (collatzPeak n) < u := by
  rw [oddPartAfterPeak_def]
  have hp_pos : 0 < collatzPeak n := collatzPeak_pos hn hbdd
  have hdvd4 : 2 ^ 2 ∣ collatzPeak n := by
    simpa using (theorem_2_10 hn hbdd).1
  have h2le : 2 ≤ (collatzPeak n).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp_pos.ne').mp hdvd4
  have h4le : 4 ≤ 2 ^ (collatzPeak n).factorization 2 := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (collatzPeak n).factorization 2 := Nat.pow_le_pow_right (by decide) h2le
  have hmul : 4 * (collatzPeak n / 2 ^ (collatzPeak n).factorization 2) ≤ collatzPeak n := by
    calc
      4 * (collatzPeak n / 2 ^ (collatzPeak n).factorization 2)
          ≤ 2 ^ (collatzPeak n).factorization 2 *
              (collatzPeak n / 2 ^ (collatzPeak n).factorization 2) :=
            Nat.mul_le_mul_right _ h4le
      _ = collatzPeak n := Nat.ordProj_mul_ordCompl_eq_self (collatzPeak n) 2
  have hp_eq : collatzPeak n = 3 * u + 1 := by
    rw [← hpu, Nat.collatzClassicStep_of_odd hu]
  omega

/-- Strict odd-part descent across peaks for seeds `n ≥ 3` (`n ≠ 4`) that terminate. -/
theorem theorem_2_12_of_three_le {n u : ℕ} (hn3 : 3 ≤ n) (hn4 : n ≠ 4)
    (h1 : Nat.CollatzTerminates n) (hu : Odd u) (hpu : Nat.collatzClassicStep u = collatzPeak n) :
    oddPartAfterPeak (collatzPeak n) < u := by
  have hbdd := collatzTerminates_bddAbove_classic h1
  have hu1 : 1 < u := by
    by_contra hle
    have hu0 : u ≠ 0 := hu.pos.ne'
    have hu_eq : u = 1 := by omega
    have hp4 : collatzPeak n = 4 := by rw [← hpu, hu_eq]; decide
    rcases eq_or_lt_of_le hn3 with rfl | hn3_lt
    · have h10 := collatzClassicStep_iter_le_collatzPeak hbdd 1
      have hc1 : Nat.collatzClassicStep^[1] 3 = 10 := by decide
      omega
    · have hself := self_le_collatzPeak hbdd
      omega
  exact theorem_2_12 (by omega) hbdd hu hpu hu1

/-- Strict odd-part descent across peaks for all odd integers `n ≥ 3` that terminate. -/
theorem theorem_2_12_of_odd_three_le {n u : ℕ} (hn3 : 3 ≤ n) (hn_odd : Odd n)
    (h1 : Nat.CollatzTerminates n) (hu : Odd u) (hpu : Nat.collatzClassicStep u = collatzPeak n) :
    oddPartAfterPeak (collatzPeak n) < u := by
  have hn4 : n ≠ 4 := by rcases hn_odd with ⟨m, rfl⟩; omega
  exact theorem_2_12_of_three_le hn3 hn4 h1 hu hpu

/-- Strict odd-part descent across peaks for all integers `n ≥ 5` that terminate. -/
theorem theorem_2_12_of_five_le {n u : ℕ} (hn5 : 5 ≤ n)
    (h1 : Nat.CollatzTerminates n) (hu : Odd u) (hpu : Nat.collatzClassicStep u = collatzPeak n) :
    oddPartAfterPeak (collatzPeak n) < u :=
  theorem_2_12_of_three_le (by omega) (by omega) h1 hu hpu

/-! ### 2. Shared $2$-Adic Divisibility Helpers -/

/-- Exact divisibility identity `3 * ((4 ^ m - 1) / 3) + 1 = 4 ^ m`. -/
theorem three_mul_four_pow_sub_one_div_three (m : ℕ) :
    3 * ((4 ^ m - 1) / 3) + 1 = 4 ^ m := by
  have hdvd : 3 ∣ 4 ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
      have hid : 4 ^ (m + 1) - 1 = 4 * (4 ^ m - 1) + 3 := by omega
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)
  have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  have hmul := Nat.mul_div_cancel' hdvd
  omega

private lemma four_pow_eq_two_pow (t : ℕ) : (4 : ℕ) ^ t = 2 ^ (2 * t) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

private lemma two_mul_four_pow_eq_two_pow (t : ℕ) : 2 * 4 ^ t = 2 ^ (2 * t + 1) := by
  rw [four_pow_eq_two_pow, pow_succ']

/-- Evaluation of `Nat.collatzClassicStep` along `2 * 4 ^ t * k + (4 ^ (t + 1) - 1) / 3`. -/
theorem collatzClassicStep_two_mul_four_pow_add (t k : ℕ) :
    Nat.collatzClassicStep (2 * 4 ^ t * k + (4 ^ (t + 1) - 1) / 3) =
      2 * 4 ^ t * (3 * k + 2) := by
  have hc := three_mul_four_pow_sub_one_div_three (t + 1)
  have h4_even : 4 ^ (t + 1) % 2 = 0 := by rw [pow_succ']; omega
  have hev : (2 * 4 ^ t * k) % 2 = 0 := by rw [mul_assoc]; omega
  have hu_odd : (2 * 4 ^ t * k + (4 ^ (t + 1) - 1) / 3) % 2 = 1 := by omega
  rw [collatzClassicStep_mod_two_eq_one hu_odd]
  calc
    3 * (2 * 4 ^ t * k + (4 ^ (t + 1) - 1) / 3) + 1
        = 6 * 4 ^ t * k + (3 * ((4 ^ (t + 1) - 1) / 3) + 1) := by ring
    _ = 6 * 4 ^ t * k + 4 ^ (t + 1) := by rw [hc]
    _ = 2 * 4 ^ t * (3 * k + 2) := by rw [pow_succ']; ring

/-- Divisibility and odd-part evaluation from a decomposition `p = 2 ^ E * v` with `v` odd. -/
theorem dvd_and_oddPartAfterPeak_of_eq_two_pow_mul_odd {p E v : ℕ}
    (hv : Odd v) (hp : p = 2 ^ E * v) :
    2 ^ E ∣ p ∧ oddPartAfterPeak p = v :=
  ⟨⟨v, hp⟩, oddPartAfterPeak_of_eq_two_pow_mul_odd hv hp⟩

/-- Finite-step computation of `collatzPeak n` from a reaching-`1` witness. -/
theorem collatzPeak_of_steps {n K p : ℕ} (hK : Nat.collatzClassicStep^[K] n = 1)
    (hmax : max 4 ((Finset.range (K + 1)).sup fun k ↦ Nat.collatzClassicStep^[k] n) = p) :
    collatzPeak n = p := by
  rw [collatzPeak_eq_max_of_iter_eq_one hK, hmax]

/-! ### 3. Family $u = 2 \cdot 4^t k + (4^{t+1} - 1) / 3$ with $k$ Odd -/

/-- For `1 ≤ t`, `Odd k`, `u = 2 * 4 ^ t * k + (4 ^ (t + 1) - 1) / 3`, and
`p = Nat.collatzClassicStep u`, `2 * 4 ^ t ∣ p` and `oddPartAfterPeak p = 3 * k + 2`. -/
theorem theorem_2_13 {t k u p : ℕ} (ht : 1 ≤ t) (hk : Odd k)
    (hu : u = 2 * 4 ^ t * k + (4 ^ (t + 1) - 1) / 3) (hp : p = Nat.collatzClassicStep u) :
    2 * 4 ^ t ∣ p ∧ oddPartAfterPeak p = 3 * k + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hp_eq : p = 2 ^ (2 * (m + 1) + 1) * (3 * k + 2) := by
    rw [hp, hu, collatzClassicStep_two_mul_four_pow_add, two_mul_four_pow_eq_two_pow]
  have hodd : Odd (3 * k + 2) := by rcases hk with ⟨j, rfl⟩; exact ⟨3 * j + 2, by ring⟩
  obtain ⟨hdvd, hv⟩ := dvd_and_oddPartAfterPeak_of_eq_two_pow_mul_odd hodd hp_eq
  exact ⟨by rwa [two_mul_four_pow_eq_two_pow], hv⟩

/-- Peak-value specialization of `theorem_2_13` when `Nat.collatzClassicStep u = collatzPeak n`. -/
theorem theorem_2_13_peak {n t k u : ℕ} (ht : 1 ≤ t) (hk : Odd k)
    (hu : u = 2 * 4 ^ t * k + (4 ^ (t + 1) - 1) / 3)
    (hpu : Nat.collatzClassicStep u = collatzPeak n) :
    2 * 4 ^ t ∣ collatzPeak n ∧ oddPartAfterPeak (collatzPeak n) = 3 * k + 2 :=
  theorem_2_13 ht hk hu hpu.symm

/-- Specialization `t = 1`: for `Odd k` and `u = 8 * k + 5`, `8 ∣ p` and
`oddPartAfterPeak p = 3 * k + 2`. -/
theorem special_case_2_14 {k u p : ℕ} (hk : Odd k) (hu : u = 8 * k + 5)
    (hp : p = Nat.collatzClassicStep u) :
    8 ∣ p ∧ oddPartAfterPeak p = 3 * k + 2 :=
  theorem_2_13 (t := 1) (by decide) hk (by omega) hp

/-- Specialization `t = 2`: for `Odd k` and `u = 32 * k + 21`, `32 ∣ p` and
`oddPartAfterPeak p = 3 * k + 2`. -/
theorem special_case_2_15 {k u p : ℕ} (hk : Odd k) (hu : u = 32 * k + 21)
    (hp : p = Nat.collatzClassicStep u) :
    32 ∣ p ∧ oddPartAfterPeak p = 3 * k + 2 :=
  theorem_2_13 (t := 2) (by decide) hk (by omega) hp

/-- Specialization `t = 3`: for `Odd k` and `u = 2 * 4 ^ 3 * k + 85`, `128 ∣ p` and
`oddPartAfterPeak p = 3 * k + 2`. -/
theorem special_case_2_16 {k u p : ℕ} (hk : Odd k) (hu : u = 2 * 4 ^ 3 * k + 85)
    (hp : p = Nat.collatzClassicStep u) :
    128 ∣ p ∧ oddPartAfterPeak p = 3 * k + 2 :=
  theorem_2_13 (t := 3) (by decide) hk (by omega) hp

/-- Worked witness at `t = 1, k = 1`: `u = 13`, `Nat.collatzClassicStep 13 = 40`, `8 ∣ 40`, and
`oddPartAfterPeak 40 = 5`. -/
theorem example_2_17 :
    let u := 13
    let p := Nat.collatzClassicStep u
    p = 40 ∧ 8 ∣ p ∧ oddPartAfterPeak p = 5 ∧ collatzPeak 13 = 40 := by
  dsimp only
  obtain ⟨hdvd, hv⟩ := special_case_2_14 (k := 1) (u := 13) odd_one (by decide) rfl
  exact ⟨by decide, hdvd, hv,
    collatzPeak_of_steps (by decide : Nat.collatzClassicStep^[9] 13 = 1) (by decide)⟩

/-- Worked witness at `t = 2, k = 1`: `u = 53`, `Nat.collatzClassicStep 53 = 160`, `32 ∣ 160`, and
`oddPartAfterPeak 160 = 5`. -/
theorem example_2_18 :
    let u := 53
    let p := Nat.collatzClassicStep u
    p = 160 ∧ 32 ∣ p ∧ oddPartAfterPeak p = 5 ∧ collatzPeak 53 = 160 := by
  dsimp only
  obtain ⟨hdvd, hv⟩ := special_case_2_15 (k := 1) (u := 53) odd_one (by decide) rfl
  exact ⟨by decide, hdvd, hv,
    collatzPeak_of_steps (by decide : Nat.collatzClassicStep^[11] 53 = 1) (by decide)⟩

end Papers.arxiv_2104_10713
