module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriele Fici and Jeffrey Shallit,
"Properties of a Class of Toeplitz Words", arXiv:2112.12125 (v1),
https://arxiv.org/abs/2112.12125.
Original paper copyright (c) 2021 Gabriele Fici and Jeffrey Shallit, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Papers.arxiv_2112_12125.CriticalExponent

import Mathlib.Order.Interval.Finset.Nat

/-!
# Pattern Avoidance: `xxyyxx` and $5$-Term Arithmetic Progressions

This module formalizes **Section 7** (*The pattern $xxyyxx$*, lines 491–515, `Walnut` `xxyyxx`) and
**Section 13** (*Arithmetic progressions*, lines 803–834, `Walnut` `arithprog`) of Gabriele Fici
and Jeffrey Shallit, *Properties of a Class of Toeplitz Words* (`arXiv:2112.12125v1`,
`fici-arxiv.tex`) under standard Lean axioms:

1. **Absence of monochromatic runs of length $3$ and alternating $5$-term arithmetic progressions
   (Section 13)**:
   no finite Toeplitz word `stewartGet (g :: t)` contains three equal consecutive symbols
   (`not_stewartGet_cons_eq_three`), no infinite Stewart word `infiniteStewartWord fill t` or
   infinite Toeplitz limit `infiniteToeplitzLimit t` contains three equal consecutive symbols
   (`not_infiniteStewartWord_eq_three`, `not_infiniteToeplitzLimit_eq_three`), no finite Toeplitz
   word `stewartGet t` contains an alternating $5$-term arithmetic progression
   `i, i + m, i + 2 * m, i + 3 * m, i + 4 * m` with `m ≥ 1`
   (`not_exists_alternating_ap5_stewartGet`), and consequently no infinite Toeplitz limit or
   infinite Stewart word contains an alternating $5$-term arithmetic progression or `01010`/`10101`
   in arithmetic progression (`not_exists_alternating_ap5_infiniteToeplitzLimit`,
   `not_exists_alternating_ap5_infiniteStewartWord`,
   `not_exists_bool_alternating_ap5_infiniteStewartWord`).
2. **Avoidance of the pattern `xxyyxx` (Section 7)**:
   no finite Toeplitz word `stewartGet t` contains an occurrence of $xxyyxx$ with $|x| = m \ge 1$
   and $|y| = n \ge 0$ (`not_exists_xxyyxx_stewartGet`), no finite Toeplitz word `stewartWord t`
   contains `x ++ x ++ y ++ y ++ x ++ x` as a factor with `x ≠ []`
   (`not_exists_xxyyxx_infix_stewartWord`), and consequently no infinite Stewart word
   `infiniteStewartWord fill t` or infinite Toeplitz limit `infiniteToeplitzLimit t` contains a
   factor of the form `x ++ x ++ y ++ y ++ x ++ x` with `x ≠ []`
   (`not_exists_xxyyxx_factor_infiniteStewartWord`,
   `not_exists_xxyyxx_factor_infiniteToeplitzLimit`).
-/

@[expose] public section

namespace Papers.arxiv_2112_12125

private theorem nat_lt_three_pow_succ (n : ℕ) : n < 3 ^ (n + 1) := by
  induction n with | zero => decide | succ _ ih => rw [pow_succ']; omega

/-! ### 1. Monochromatic Runs of Length 3 and Alternating 5-Term Arithmetic Progressions -/

/-- For any nonempty pattern sequence `g :: t` and starting index `i : ℕ`, the finite Toeplitz
word `stewartGet (g :: t)` cannot take three equal values at consecutive indices
`i, i + 1, i + 2`. -/
theorem not_stewartGet_cons_eq_three (g : StewartPattern) (t : List StewartPattern) (i : ℕ) :
    ¬ (stewartGet (g :: t) i = stewartGet (g :: t) (i + 1) ∧
      stewartGet (g :: t) (i + 1) = stewartGet (g :: t) (i + 2)) :=
  fun ⟨h01, h12⟩ ↦ not_stewartGet_cons_eq_three_adj h01 h12

/-- No infinite Toeplitz limit word `infiniteToeplitzLimit t` contains three equal consecutive
symbols at indices `i, i + 1, i + 2`. -/
theorem not_infiniteToeplitzLimit_eq_three (t : ℕ → StewartPattern) (i : ℕ) :
    ¬ (infiniteToeplitzLimit t i = infiniteToeplitzLimit t (i + 1) ∧
      infiniteToeplitzLimit t (i + 1) = infiniteToeplitzLimit t (i + 2)) := by
  rintro ⟨h01, h12⟩
  let r := i + 3
  rcases exists_pattern_prefix_stewartWord_eq_infiniteToeplitzLimit t r with ⟨h, hpre⟩
  have hlt2 : i + 2 < 3 ^ r := nat_lt_three_pow_succ (i + 2)
  have hu : prefixPatterns t r ++ [h] =
      t 0 :: (prefixPatterns (fun k ↦ t (k + 1)) (i + 2) ++ [h]) := by
    rw [prefixPatterns_succ', List.cons_append]
  have heq0 := hpre i (by omega)
  have heq1 := hpre (i + 1) (by omega)
  have heq2 := hpre (i + 2) hlt2
  rw [hu] at heq0 heq1 heq2
  apply not_stewartGet_cons_eq_three (t 0)
    (prefixPatterns (fun k ↦ t (k + 1)) (i + 2) ++ [h]) i
  rw [heq0, heq1, heq2, h01, h12]
  exact ⟨rfl, rfl⟩

/-- No infinite Stewart word `infiniteStewartWord fill t` contains three equal consecutive boolean
values at indices `i, i + 1, i + 2`. -/
theorem not_infiniteStewartWord_eq_three (fill : Bool) (t : ℕ → StewartPattern) (i : ℕ) :
    ¬ (infiniteStewartWord fill t i = infiniteStewartWord fill t (i + 1) ∧
      infiniteStewartWord fill t (i + 1) = infiniteStewartWord fill t (i + 2)) := by
  rintro ⟨h01, h12⟩
  let r := i + 3
  rcases exists_pattern_prefix_stewartWord_eq_infiniteStewartWord fill t r with ⟨h, _, hpre⟩
  have hlt2 : i + 2 < 3 ^ r := nat_lt_three_pow_succ (i + 2)
  have hu : prefixPatterns t r ++ [h] =
      t 0 :: (prefixPatterns (fun k ↦ t (k + 1)) (i + 2) ++ [h]) := by
    rw [prefixPatterns_succ', List.cons_append]
  have heq0 := hpre i (by omega)
  have heq1 := hpre (i + 1) (by omega)
  have heq2 := hpre (i + 2) hlt2
  rw [hu] at heq0 heq1 heq2
  apply not_stewartGet_cons_eq_three (t 0)
    (prefixPatterns (fun k ↦ t (k + 1)) (i + 2) ++ [h]) i
  rw [heq0, heq1, heq2, infiniteStewartSymbolWord_def, infiniteStewartSymbolWord_def,
    infiniteStewartSymbolWord_def, h01, h12]
  exact ⟨rfl, rfl⟩

private theorem mod_three_eq_holePos_of_stewartGet_cons_ne
    {g : StewartPattern} {t : List StewartPattern} {a b : ℕ}
    (hmod : a % 3 = b % 3) (hne : stewartGet (g :: t) a ≠ stewartGet (g :: t) b) :
    a % 3 = (g.holePos : ℕ) := by
  by_contra h
  have hb : b % 3 ≠ (g.holePos : ℕ) := hmod ▸ h
  rw [stewartGet_cons, stewartGet_cons] at hne
  simp only [h, hb, ↓reduceIte] at hne
  exact hne (congrArg g.patternGet (Fin.ext hmod))

private theorem stewartGet_cons_add_mul_of_mod_eq
    (g : StewartPattern) (t : List StewartPattern) {i m : ℕ}
    (hi : i % 3 = (g.holePos : ℕ)) (hm : m % 3 = 0) (c : ℕ) :
    stewartGet (g :: t) (i + c * m) = stewartGet t (i / 3 + c * (m / 3)) := by
  have hcm : (c * m) % 3 = 0 := by rw [Nat.mul_mod, hm, Nat.mul_zero, Nat.zero_mod]
  have hmod : (i + c * m) % 3 = (g.holePos : ℕ) := by omega
  have hdiv : (i + c * m) / 3 = i / 3 + c * (m / 3) := by
    obtain ⟨m', rfl⟩ : 3 ∣ m := Nat.dvd_of_mod_eq_zero hm
    have hEq : i + c * (3 * m') = i + 3 * (c * m') := by
      rw [← Nat.mul_assoc, Nat.mul_comm c 3, Nat.mul_assoc]
    rw [hEq, Nat.add_mul_div_left _ _ (by decide), Nat.mul_div_right _ (by decide)]
  simp [stewartGet_cons, hmod, hdiv]

/-- **Walnut `arithprog` evaluation**: for any finite pattern sequence `t : List StewartPattern`,
starting index `i : ℕ`, and step `m ≥ 1`, `stewartGet t` cannot alternate across the $5$-term
arithmetic progression `i, i + m, i + 2 * m, i + 3 * m, i + 4 * m`. -/
theorem not_exists_alternating_ap5_stewartGet (t : List StewartPattern) {i m : ℕ} (hm : 1 ≤ m) :
    ¬ (stewartGet t i = stewartGet t (i + 2 * m) ∧
      stewartGet t i = stewartGet t (i + 4 * m) ∧
      stewartGet t (i + m) = stewartGet t (i + 3 * m) ∧
      stewartGet t i ≠ stewartGet t (i + m)) := by
  induction t generalizing i m with
  | nil =>
    rintro ⟨_, _, _, hne⟩
    simp at hne
  | cons g t ih =>
    rintro ⟨h02, h04, h13, hne⟩
    have h03_ne : stewartGet (g :: t) i ≠ stewartGet (g :: t) (i + 3 * m) := h13 ▸ hne
    have h14_ne : stewartGet (g :: t) (i + m) ≠ stewartGet (g :: t) (i + 4 * m) :=
      h04 ▸ hne.symm
    have hi : i % 3 = (g.holePos : ℕ) :=
      mod_three_eq_holePos_of_stewartGet_cons_ne (by omega) h03_ne
    have him : (i + m) % 3 = (g.holePos : ℕ) :=
      mod_three_eq_holePos_of_stewartGet_cons_ne (by omega) h14_ne
    have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
    have hm3 : m % 3 = 0 := by omega
    have hm_div : 1 ≤ m / 3 := by omega
    have hc0 := by simpa using stewartGet_cons_add_mul_of_mod_eq g t hi hm3 0
    have hc1 := by simpa using stewartGet_cons_add_mul_of_mod_eq g t hi hm3 1
    have hc2 := by simpa using stewartGet_cons_add_mul_of_mod_eq g t hi hm3 2
    have hc3 := by simpa using stewartGet_cons_add_mul_of_mod_eq g t hi hm3 3
    have hc4 := by simpa using stewartGet_cons_add_mul_of_mod_eq g t hi hm3 4
    rw [hc0, hc2] at h02
    rw [hc0, hc4] at h04
    rw [hc1, hc3] at h13
    rw [hc0, hc1] at hne
    exact ih hm_div ⟨h02, h04, h13, hne⟩

/-- No infinite Toeplitz limit word `infiniteToeplitzLimit t` contains an alternating $5$-term
arithmetic progression `i, i + m, i + 2 * m, i + 3 * m, i + 4 * m` with `m ≥ 1`. -/
theorem not_exists_alternating_ap5_infiniteToeplitzLimit (t : ℕ → StewartPattern)
    {i m : ℕ} (hm : 1 ≤ m) :
    ¬ (infiniteToeplitzLimit t i = infiniteToeplitzLimit t (i + 2 * m) ∧
      infiniteToeplitzLimit t i = infiniteToeplitzLimit t (i + 4 * m) ∧
      infiniteToeplitzLimit t (i + m) = infiniteToeplitzLimit t (i + 3 * m) ∧
      infiniteToeplitzLimit t i ≠ infiniteToeplitzLimit t (i + m)) := by
  rintro ⟨h02, h04, h13, hne⟩
  let r := i + 4 * m + 1
  rcases exists_pattern_prefix_stewartWord_eq_infiniteToeplitzLimit t r with ⟨h, hpre⟩
  have hlt4 : i + 4 * m < 3 ^ r := nat_lt_three_pow_succ (i + 4 * m)
  have heq0 := hpre i (by omega)
  have heq1 := hpre (i + m) (by omega)
  have heq2 := hpre (i + 2 * m) (by omega)
  have heq3 := hpre (i + 3 * m) (by omega)
  have heq4 := hpre (i + 4 * m) hlt4
  exact not_exists_alternating_ap5_stewartGet (prefixPatterns t r ++ [h]) hm
    ⟨by rw [heq0, heq2, h02], by rw [heq0, heq4, h04], by rw [heq1, heq3, h13],
      by rw [heq0, heq1]; exact hne⟩

/-- **Absence of alternating $5$-term arithmetic progressions in infinite Stewart words**: for
every hole fill `fill : Bool`, pattern sequence `t : ℕ → StewartPattern`, starting index `i : ℕ`,
and step `m ≥ 1`, `infiniteStewartWord fill t` cannot alternate across
`i, i + m, i + 2 * m, i + 3 * m, i + 4 * m`. -/
theorem not_exists_alternating_ap5_infiniteStewartWord (fill : Bool) (t : ℕ → StewartPattern)
    {i m : ℕ} (hm : 1 ≤ m) :
    ¬ (infiniteStewartWord fill t i = infiniteStewartWord fill t (i + 2 * m) ∧
      infiniteStewartWord fill t i = infiniteStewartWord fill t (i + 4 * m) ∧
      infiniteStewartWord fill t (i + m) = infiniteStewartWord fill t (i + 3 * m) ∧
      infiniteStewartWord fill t i ≠ infiniteStewartWord fill t (i + m)) := by
  rintro ⟨h02, h04, h13, hne⟩
  let r := i + 4 * m + 1
  rcases exists_pattern_prefix_stewartWord_eq_infiniteStewartWord fill t r with ⟨h, _, hpre⟩
  have hlt4 : i + 4 * m < 3 ^ r := nat_lt_three_pow_succ (i + 4 * m)
  have heq0 := hpre i (by omega)
  have heq1 := hpre (i + m) (by omega)
  have heq2 := hpre (i + 2 * m) (by omega)
  have heq3 := hpre (i + 3 * m) (by omega)
  have heq4 := hpre (i + 4 * m) hlt4
  apply not_exists_alternating_ap5_stewartGet (prefixPatterns t r ++ [h]) hm
  rw [heq0, heq1, heq2, heq3, heq4]
  simp only [infiniteStewartSymbolWord_def, StewartSymbol.ofBool_inj, ne_eq]
  exact ⟨h02, h04, h13, hne⟩

/-- No infinite Stewart word `infiniteStewartWord fill t` contains `01010` or `10101` in arithmetic
progression `i, i + m, i + 2 * m, i + 3 * m, i + 4 * m` with `m ≥ 1`. -/
theorem not_exists_bool_alternating_ap5_infiniteStewartWord (fill : Bool) (t : ℕ → StewartPattern)
    {i m : ℕ} (hm : 1 ≤ m) (a : Bool) :
    ¬ (infiniteStewartWord fill t i = a ∧
      infiniteStewartWord fill t (i + m) = !a ∧
      infiniteStewartWord fill t (i + 2 * m) = a ∧
      infiniteStewartWord fill t (i + 3 * m) = !a ∧
      infiniteStewartWord fill t (i + 4 * m) = a) := by
  rintro ⟨h0, h1, h2, h3, h4⟩
  apply not_exists_alternating_ap5_infiniteStewartWord fill t hm
  refine ⟨h0.trans h2.symm, h0.trans h4.symm, h1.trans h3.symm, ?_⟩
  rw [h0, h1]; cases a <;> decide

/-! ### 2. Avoidance of the Pattern `xxyyxx` (Section 7) -/

private theorem not_stewartGet_cons_xxyyxx_one_two (g : StewartPattern) (t : List StewartPattern)
    (i : ℕ) (hx : stewartGet (g :: t) i = stewartGet (g :: t) (i + 1))
    (hy0 : stewartGet (g :: t) (i + 2) = stewartGet (g :: t) (i + 4))
    (hy1 : stewartGet (g :: t) (i + 3) = stewartGet (g :: t) (i + 5)) :
    False := by
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  have hcases :
      (i % 3 ≠ (g.holePos : ℕ) ∧ (i + 1) % 3 ≠ (g.holePos : ℕ)) ∨
      ((i + 2) % 3 ≠ (g.holePos : ℕ) ∧ (i + 4) % 3 ≠ (g.holePos : ℕ)) ∨
      ((i + 3) % 3 ≠ (g.holePos : ℕ) ∧ (i + 5) % 3 ≠ (g.holePos : ℕ)) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h1 h2 hx
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h1 h2 hy0
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h1 h2 hy1

private theorem not_stewartGet_cons_xxyyxx_two_one (g : StewartPattern) (t : List StewartPattern)
    (i : ℕ) (hx0 : stewartGet (g :: t) i = stewartGet (g :: t) (i + 2))
    (hx1 : stewartGet (g :: t) (i + 1) = stewartGet (g :: t) (i + 3))
    (hy : stewartGet (g :: t) (i + 4) = stewartGet (g :: t) (i + 5)) :
    False := by
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  have hcases :
      (i % 3 ≠ (g.holePos : ℕ) ∧ (i + 2) % 3 ≠ (g.holePos : ℕ)) ∨
      ((i + 1) % 3 ≠ (g.holePos : ℕ) ∧ (i + 3) % 3 ≠ (g.holePos : ℕ)) ∨
      ((i + 4) % 3 ≠ (g.holePos : ℕ) ∧ (i + 5) % 3 ≠ (g.holePos : ℕ)) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h1 h2 hx0
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h1 h2 hx1
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h1 h2 hy

/-- **Walnut `xxyyxx` evaluation**: no finite Toeplitz word `stewartGet t` contains an occurrence of
the pattern $xxyyxx$ with $|x| = m \ge 1$, $|y| = n \ge 0$, and $i + 4m + 2n \le 3^{|t|}$. -/
theorem not_exists_xxyyxx_stewartGet (t : List StewartPattern) {i m n : ℕ}
    (hm : 1 ≤ m) (hi : i + 4 * m + 2 * n ≤ 3 ^ t.length) :
    ¬ ((∀ j < m, stewartGet t (i + j) = stewartGet t (i + j + m)) ∧
      (∀ j < 2 * m, stewartGet t (i + j) = stewartGet t (i + j + 2 * m + 2 * n)) ∧
      (∀ j < n, stewartGet t (i + j + 2 * m) = stewartGet t (i + j + 2 * m + n))) := by
  induction m using Nat.strongRecOn generalizing t i n with
  | ind m ih =>
    rintro ⟨hxx, hxxyy, hyy⟩
    by_cases hn0 : n = 0
    · subst hn0
      refine not_exists_cube_stewartGet t (i := i) (p := m) hm (by omega) fun j hj ↦ ?_
      by_cases hjm : j < m
      · simpa only [Nat.add_assoc, Nat.add_comm m j] using hxx j hjm
      · have hj_sub : j - m < m := by omega
        have h1 := hxx (j - m) hj_sub
        have h2 := hxxyy (j - m) (by omega)
        have hidx1 : i + (j - m) + m = i + j := by omega
        have hidx2 : i + (j - m) + 2 * m + 2 * 0 = i + m + j := by omega
        rw [hidx1] at h1; rw [hidx2] at h2
        exact h1.symm.trans h2
    · cases t with
      | nil => simp at hi; omega
      | cons g t' =>
        rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm3
        · have h0 := hxx 0 (by decide)
          have h20 := hxxyy 0 (by decide)
          have h21 := hxxyy 1 (by decide)
          simp only [Nat.add_zero] at h0 h20
          have hadj2 : stewartGet (g :: t') (i + 2 + 2 * n) =
              stewartGet (g :: t') (i + 2 + 2 * n + 1) := by
            have hidx : i + 1 + 2 * 1 + 2 * n = i + 2 + 2 * n + 1 := by omega
            rw [hidx] at h21
            exact h20.symm.trans (h0.trans h21)
          have hmod_n : i % 3 = (i + 2 + 2 * n) % 3 :=
            mod_three_eq_of_stewartGet_cons_adj_eq h0 hadj2 h20
          by_cases hn3 : 3 ≤ n
          · have hmod_y : (i + 2) % 3 = (i + 2 + n) % 3 :=
              mod_three_eq_of_stewartGet_cons_eq_three fun k hk ↦ by
                have hstep := hyy k (by omega)
                rw [show i + k + 2 * 1 = i + 2 + k by omega,
                  show i + 2 + k + n = i + 2 + n + k by omega] at hstep
                exact hstep
            omega
          · have hn2 : n = 2 := by omega
            subst hn2
            have hy0 : stewartGet (g :: t') (i + 2) = stewartGet (g :: t') (i + 4) := by
              simpa using hyy 0 (by decide)
            have hy1 : stewartGet (g :: t') (i + 3) = stewartGet (g :: t') (i + 5) := by
              simpa [show i + 1 + 2 * 1 = i + 3 by omega] using hyy 1 (by decide)
            exact not_stewartGet_cons_xxyyxx_one_two g t' i h0 hy0 hy1
        · have hmod_n : i % 3 = (i + 4 + 2 * n) % 3 :=
            mod_three_eq_of_stewartGet_cons_eq_three fun k hk ↦ by
              have hstep := hxxyy k (by omega)
              rw [show i + k + 2 * 2 + 2 * n = i + 4 + 2 * n + k by omega] at hstep
              exact hstep
          by_cases hn3 : 3 ≤ n
          · have hmod_y : (i + 4) % 3 = (i + 4 + n) % 3 :=
              mod_three_eq_of_stewartGet_cons_eq_three fun k hk ↦ by
                have hstep := hyy k (by omega)
                rw [show i + k + 2 * 2 = i + 4 + k by omega,
                  show i + 4 + k + n = i + 4 + n + k by omega] at hstep
                exact hstep
            omega
          · have hn1 : n = 1 := by omega
            subst hn1
            have hx0 : stewartGet (g :: t') i = stewartGet (g :: t') (i + 2) := by
              simpa using hxx 0 (by decide)
            have hx1 : stewartGet (g :: t') (i + 1) = stewartGet (g :: t') (i + 3) := by
              simpa using hxx 1 (by decide)
            have hy0 : stewartGet (g :: t') (i + 4) = stewartGet (g :: t') (i + 5) := by
              simpa using hyy 0 (by decide)
            exact not_stewartGet_cons_xxyyxx_two_one g t' i hx0 hx1 hy0
        · have hmod_m : i % 3 = (i + m) % 3 :=
            mod_three_eq_of_stewartGet_cons_eq_three fun k hk ↦ by
              simpa only [Nat.add_assoc, Nat.add_comm k m] using hxx k (by omega)
          have hmod_mn : i % 3 = (i + 2 * m + 2 * n) % 3 :=
            mod_three_eq_of_stewartGet_cons_eq_three fun k hk ↦ by
              have hstep := hxxyy k (by omega)
              rw [show i + k + 2 * m + 2 * n = i + 2 * m + 2 * n + k by omega] at hstep
              exact hstep
          let m' := m / 3
          let n' := n / 3
          have hm_eq : m = 3 * m' := by omega
          have hn_eq : n = 3 * n' := by omega
          have hm'1 : 1 ≤ m' := by omega
          have hm'_lt : m' < m := by omega
          have hi' : holeStart g i + 4 * m' + 2 * n' ≤ 3 ^ t'.length := by
            rw [Nat.add_assoc]
            exact holeStart_add_le (g := g) (t := t') (i := i) (L := 4 * m' + 2 * n') (by omega)
          refine ih m' hm'_lt t' hm'1 hi' ⟨?_, ?_, ?_⟩
          · intro j' hj'
            have hj : holeOffset g i + 3 * j' < m := by
              rw [hm_eq]; exact holeOffset_add_three_mul_lt hj'
            have hstep := hxx (holeOffset g i + 3 * j') hj
            have hidx : i + (holeOffset g i + 3 * j') + m =
                i + (holeOffset g i + 3 * (j' + m')) := by omega
            rw [stewartGet_cons_add_holeOffset, hidx, stewartGet_cons_add_holeOffset,
              ← Nat.add_assoc] at hstep
            exact hstep
          · intro j' hj'
            have hj : holeOffset g i + 3 * j' < 2 * m := by
              rw [show 2 * m = 3 * (2 * m') by omega]
              exact holeOffset_add_three_mul_lt hj'
            have hstep := hxxyy (holeOffset g i + 3 * j') hj
            have hidx : i + (holeOffset g i + 3 * j') + 2 * m + 2 * n =
                i + (holeOffset g i + 3 * (j' + 2 * m' + 2 * n')) := by omega
            rw [stewartGet_cons_add_holeOffset, hidx, stewartGet_cons_add_holeOffset] at hstep
            simpa only [Nat.add_assoc] using hstep
          · intro j' hj'
            have hj : holeOffset g i + 3 * j' < n := by
              rw [hn_eq]; exact holeOffset_add_three_mul_lt hj'
            have hstep := hyy (holeOffset g i + 3 * j') hj
            have hidx1 : i + (holeOffset g i + 3 * j') + 2 * m =
                i + (holeOffset g i + 3 * (j' + 2 * m')) := by omega
            have hidx2 : i + (holeOffset g i + 3 * (j' + 2 * m')) + n =
                i + (holeOffset g i + 3 * (j' + 2 * m' + n')) := by omega
            rw [hidx1, hidx2, stewartGet_cons_add_holeOffset,
              stewartGet_cons_add_holeOffset] at hstep
            simpa only [Nat.add_assoc] using hstep

private theorem getElem_xxyyxx_first {α : Type*} (x y : List α) {j : ℕ}
    (hj : j < x.length) :
    (x ++ x ++ y ++ y ++ x ++ x)[j]'(by simp; omega) =
      (x ++ x ++ y ++ y ++ x ++ x)[j + x.length]'(by simp; omega) := by
  rw [List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_left hj,
    List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by omega)]
  congr 1; omega

private theorem getElem_xxyyxx_second {α : Type*} (x y : List α) {j : ℕ}
    (hj : j < 2 * x.length) :
    (x ++ x ++ y ++ y ++ x ++ x)[j]'(by simp; omega) =
      (x ++ x ++ y ++ y ++ x ++ x)[j + 2 * x.length + 2 * y.length]'(by simp; omega) := by
  rw [List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega)]
  by_cases hjp : j < x.length
  · rw [List.getElem_append_left hjp,
      List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega
  · rw [List.getElem_append_right (by omega),
      List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega

private theorem getElem_xxyyxx_third {α : Type*} (x y : List α) {j : ℕ}
    (hj : j < y.length) :
    (x ++ x ++ y ++ y ++ x ++ x)[j + 2 * x.length]'(by simp; omega) =
      (x ++ x ++ y ++ y ++ x ++ x)[j + 2 * x.length + y.length]'(by simp; omega) := by
  rw [List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

/-- **Avoidance of `xxyyxx` in finite Toeplitz words**: for every finite pattern sequence
`t : List StewartPattern` and words `x y : List StewartSymbol` with `x ≠ []`,
`x ++ x ++ y ++ y ++ x ++ x` does not occur as a contiguous factor (`List.IsInfix`) of
`stewartWord t`. -/
theorem not_exists_xxyyxx_infix_stewartWord (t : List StewartPattern)
    {x y : List StewartSymbol} (hx : x ≠ []) :
    ¬ (x ++ x ++ y ++ y ++ x ++ x <:+: stewartWord t) := by
  intro hinfix
  have hm : 1 ≤ x.length := List.length_pos_of_ne_nil hx
  have hwlen : (x ++ x ++ y ++ y ++ x ++ x).length = 4 * x.length + 2 * y.length := by
    simp only [List.length_append]; omega
  rw [infix_stewartWord_iff] at hinfix
  rcases hinfix with ⟨i, hi, hget⟩
  rw [hwlen] at hi
  refine not_exists_xxyyxx_stewartGet t (i := i) (m := x.length) (n := y.length) hm
    (by omega) ⟨?_, ?_, ?_⟩
  · intro j hj
    have hj1 : j < (x ++ x ++ y ++ y ++ x ++ x).length := by rw [hwlen]; omega
    have hj2 : j + x.length < (x ++ x ++ y ++ y ++ x ++ x).length := by rw [hwlen]; omega
    rw [hget j hj1, Nat.add_assoc, hget (j + x.length) hj2]
    exact getElem_xxyyxx_first x y hj
  · intro j hj
    have hj1 : j < (x ++ x ++ y ++ y ++ x ++ x).length := by rw [hwlen]; omega
    have hj2 : j + 2 * x.length + 2 * y.length < (x ++ x ++ y ++ y ++ x ++ x).length := by
      rw [hwlen]; omega
    rw [hget j hj1,
      show i + j + 2 * x.length + 2 * y.length =
        i + (j + 2 * x.length + 2 * y.length) by omega,
      hget (j + 2 * x.length + 2 * y.length) hj2]
    exact getElem_xxyyxx_second x y hj
  · intro j hj
    have hj1 : j + 2 * x.length < (x ++ x ++ y ++ y ++ x ++ x).length := by
      rw [hwlen]; omega
    have hj2 : j + 2 * x.length + y.length < (x ++ x ++ y ++ y ++ x ++ x).length := by
      rw [hwlen]; omega
    rw [show i + j + 2 * x.length = i + (j + 2 * x.length) by omega,
      hget (j + 2 * x.length) hj1,
      show i + (j + 2 * x.length) + y.length =
        i + (j + 2 * x.length + y.length) by omega,
      hget (j + 2 * x.length + y.length) hj2]
    exact getElem_xxyyxx_third x y hj

/-- **Avoidance of `xxyyxx` in infinite Stewart words**: for every `fill : Bool`,
`t : ℕ → StewartPattern`, and `x y : List Bool` with `x ≠ []`,
`x ++ x ++ y ++ y ++ x ++ x` does not occur as a factor of `infiniteStewartWord fill t`. -/
theorem not_exists_xxyyxx_factor_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) {x y : List Bool} (hx : x ≠ []) :
    x ++ x ++ y ++ y ++ x ++ x ∉
      InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t) := by
  intro hmem
  have hwlen : (x ++ x ++ y ++ y ++ x ++ x).length = 4 * x.length + 2 * y.length := by
    simp only [List.length_append]; omega
  let ℓ := (4 * x.length + 2 * y.length) + 3
  have hℓ2 : 2 ≤ ℓ := by omega
  have hw_bound : (x ++ x ++ y ++ y ++ x ++ x).length ≤ 3 ^ (ℓ - 2) := by
    rw [hwlen]; exact le_of_lt (nat_lt_three_pow_succ (4 * x.length + 2 * y.length))
  have hinfix :=
    (mem_oneSidedWordFactors_infiniteStewartWord_iff fill t hℓ2
      (x ++ x ++ y ++ y ++ x ++ x) hw_bound).mp hmem
  have hinfix' :
      (x.map StewartSymbol.ofBool ++ x.map StewartSymbol.ofBool ++
        y.map StewartSymbol.ofBool ++ y.map StewartSymbol.ofBool ++
        x.map StewartSymbol.ofBool ++ x.map StewartSymbol.ofBool) <:+:
        stewartWord (prefixPatterns t ℓ) := by
    simpa only [List.map_append] using hinfix
  exact not_exists_xxyyxx_infix_stewartWord (prefixPatterns t ℓ) (by simp [hx]) hinfix'

/-- **Avoidance of `xxyyxx` in infinite Toeplitz limits**: for every `t : ℕ → StewartPattern` and
`x y : List StewartSymbol` with `x ≠ []`, `x ++ x ++ y ++ y ++ x ++ x` does not occur as a factor
of `infiniteToeplitzLimit t`. -/
theorem not_exists_xxyyxx_factor_infiniteToeplitzLimit
    (t : ℕ → StewartPattern) {x y : List StewartSymbol} (hx : x ≠ []) :
    x ++ x ++ y ++ y ++ x ++ x ∉
      InfiniteWord.oneSidedWordFactors (infiniteToeplitzLimit t) := by
  rintro ⟨i, hi⟩
  have hwlen : (x ++ x ++ y ++ y ++ x ++ x).length = 4 * x.length + 2 * y.length := by
    simp only [List.length_append]; omega
  let r := i + (4 * x.length + 2 * y.length) + 1
  have hir : i + (4 * x.length + 2 * y.length) < 3 ^ r :=
    nat_lt_three_pow_succ (i + (4 * x.length + 2 * y.length))
  rcases exists_pattern_prefix_stewartWord_eq_infiniteToeplitzLimit t r with ⟨h, hpre⟩
  let uPat := prefixPatterns t r ++ [h]
  refine not_exists_xxyyxx_infix_stewartWord uPat (y := y) hx ?_
  rw [infix_stewartWord_iff]
  refine ⟨i, ?_, fun k hk ↦ ?_⟩
  · simp only [uPat, List.length_append, length_prefixPatterns, List.length_singleton, pow_succ']
    omega
  · have hik : i + k < 3 ^ r := by omega
    rw [hpre (i + k) hik]
    have harg := congrArg (fun l : List StewartSymbol ↦ l[k]?) hi
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hk,
      InfiniteWord.getElem_infSlice, Option.some.injEq] at harg
    exact harg

end Papers.arxiv_2112_12125
