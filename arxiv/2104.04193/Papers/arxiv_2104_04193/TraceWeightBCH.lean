module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinmei Huang, Qin Yue, Yansheng Wu,
   Xiaoping Shi, "Ternary primitive LCD BCH codes", arXiv:2104.04193 (v1),
   https://arxiv.org/abs/2104.04193. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04193.BCHCodes
public import Papers.arxiv_2104_04193.ThirdCosetLeaderModTwo

/-!
# One-Weight and Two-Weight Ternary Trace BCH Codes

This module formalizes the first two classes of ternary cyclic/BCH codes and their weight
distributions in Section 4.1 (`\subsection{Three classes of BCH Codes and their weight
distributions}`, Theorems 4.1–4.2 and Examples 1–2) of Huang, Yue, Wu, and Shi, *Ternary primitive
LCD BCH codes* (`arXiv:2104.04193v1`), under standard Lean axioms. (Theorem 4.3 and Example 3 are
formalized in `Papers.arxiv_2104_04193.AugmentedTraceWeightBCH`.)

## Main declarations

- `Papers.arxiv_2104_04193.exists_coprime_two_mul_eq_delta3ModFourTwo`,
  `Papers.arxiv_2104_04193.isSquare_algebraMap_zmod_three_of_even`,
  `Papers.arxiv_2104_04193.card_isSquare_units_eq_half`,
  `Papers.arxiv_2104_04193.card_not_isSquare_units_eq_half`,
  `Papers.arxiv_2104_04193.sum_traceAddChar_mul_sq_units`:
  shared arithmetic, quadratic-character, and exponential-sum lemmas over $\mathbb{F}_{3^m}$.
- `Papers.arxiv_2104_04193.theorem_4_1_literal_bchDefiningSet_eq_univ`,
  `Papers.arxiv_2104_04193.theorem_4_1_literal_bchCode_eq_bot`,
  `Papers.arxiv_2104_04193.theorem_4_1_literal_counterexample_m5`,
  `Papers.arxiv_2104_04193.definingSet4_1`,
  `Papers.arxiv_2104_04193.theorem_4_1`,
  `Papers.arxiv_2104_04193.example_1`,
  `Papers.arxiv_2104_04193.exists_example_1`:
  the $[3^m - 1, m, 2 \cdot 3^{m - 1}]$ one-weight ternary trace code for odd $m \ge 3$, its
  $m = 5$ specialization $1 + 242 z^{162}$, and the degeneration of the literal BCH defining set.
- `Papers.arxiv_2104_04193.theorem_4_2_literal_bchDefiningSet_eq_univ`,
  `Papers.arxiv_2104_04193.theorem_4_2_literal_bchCode_eq_bot`,
  `Papers.arxiv_2104_04193.theorem_4_2_literal_counterexample_m6`,
  `Papers.arxiv_2104_04193.definingSet4_2`,
  `Papers.arxiv_2104_04193.theorem_4_2`,
  `Papers.arxiv_2104_04193.example_2`,
  `Papers.arxiv_2104_04193.exists_example_2`:
  the $[3^m - 1, m, \frac{2}{3}(3^m - 3^{m/2})]$ two-weight ternary trace code for $m \ge 6$ with
  $m \equiv 2 \pmod 4$, its $m = 6$ specialization $1 + 364 z^{468} + 364 z^{504}$, and the
  degeneration of the literal BCH defining set.

## Source correspondence

- `Ternary_LCD_AMC.tex`:
  - Section 4.1, Theorem 4.1 (``, lines 486–504): `definingSet4_1`, `theorem_4_1`,
    `theorem_4_1_literal_bchDefiningSet_eq_univ`, `theorem_4_1_literal_bchCode_eq_bot`,
    `theorem_4_1_literal_counterexample_m5`.
  - Section 4.1, Example 1 (lines 506–509): `example_1`, `exists_example_1`.
  - Section 4.1, Theorem 4.2 (``, lines 511–544): `definingSet4_2`, `theorem_4_2`,
    `theorem_4_2_literal_bchDefiningSet_eq_univ`, `theorem_4_2_literal_bchCode_eq_bot`,
    `theorem_4_2_literal_counterexample_m6`,
    `three_pow_sub_nineteen_div_five_mem_cyclotomicCoset_delta3ModFourTwo`,
    `three_pow_sub_nineteen_div_five_notMem_neg_delta3ModFourTwo`.
  - Section 4.1, Example 2 (lines 546–551): `example_2`, `exists_example_2`.

## Formalization Notes

- In Theorem 4.1 (``, lines 486–490) and Example 1 (lines 506–509), for odd $m \ge 3$,
  $(3^m + 1)/4 \in C_{-\delta_2} \cap (0, \delta_1]$, so the literal BCH defining set
  $Z = \bigcup_{-\delta_2 < s \le \delta_1} C_s$ equals $\mathbb{Z}/(3^m - 1)\mathbb{Z}$ and yields
  the zero code `⊥` of dimension $0 \neq m$ (`theorem_4_1_literal_bchDefiningSet_eq_univ`,
  `theorem_4_1_literal_bchCode_eq_bot`, `theorem_4_1_literal_counterexample_m5`). Using the
  parity-check polynomial $h(x) = \prod_{i \in C_{n - \delta_2}} (x - \alpha^i)$ of line 494, i.e.,
  defining set $\mathbb{Z}/(3^m - 1)\mathbb{Z} \setminus C_{-\delta_2}$, gives the stated trace code
  and $[3^m - 1, m, 2 \cdot 3^{m - 1}]$ parameters (`theorem_4_1`, `example_1`).
- In Theorem 4.2 (``, lines 511–530) and Example 2 (lines 546–551), for $m \ge 6$ with
  $m \equiv 2 \pmod 4$, $(3^m + 1)/5 \in C_{-\delta_3} \cap (0, \delta_1)$, so the literal BCH
  defining set $Z = \bigcup_{-\delta_3 < s \le \delta_1} C_s$ equals
  $\mathbb{Z}/(3^m - 1)\mathbb{Z}$ and yields `⊥` (`theorem_4_2_literal_bchDefiningSet_eq_univ`,
  `theorem_4_2_literal_bchCode_eq_bot`, `theorem_4_2_literal_counterexample_m6`). In addition, line
  536 of the proof writes $(3^m - 19)/5 \in C_{n - \delta_3}$, whereas $(3^m - 19)/5 \in
  C_{\delta_3}$ and $-(3^m - 19)/5 \in C_{n - \delta_3}$
  (`three_pow_sub_nineteen_div_five_mem_cyclotomicCoset_delta3ModFourTwo`). Using the parity-check
  defining set $\mathbb{Z}/(3^m - 1)\mathbb{Z} \setminus C_{-\delta_3}$ of line 534 yields the
  stated two-weight trace code (`theorem_4_2`, `example_2`).
-/

public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2104_04193

/-! ### Shared Arithmetic, Quadratic Character, and Defining-Set Helpers -/

section SharedHelpers

private lemma three_pow_mod_twenty_of_mod_four_eq_two {m : ℕ} (hmod : m % 4 = 2) :
    3 ^ m % 20 = 9 := by
  have hm_eq : m = 4 * (m / 4) + 2 := by omega
  have h81 : ∀ k : ℕ, (3 ^ 4) ^ k % 20 = 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; decide
  rw [hm_eq, pow_add, pow_mul, show (3 : ℕ) ^ 2 = 9 from rfl, Nat.mul_mod, h81]

/-- For $m \equiv 2 \pmod 4$, $5 \cdot \frac{3^m + 1}{5} = (3^m - 1) + 2$. -/
theorem five_mul_three_pow_add_one_div_five {m : ℕ} (hmod : m % 4 = 2) :
    5 * ((3 ^ m + 1) / 5) = ternaryLen m + 2 := by
  have h20 := three_pow_mod_twenty_of_mod_four_eq_two hmod
  have hpow : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  rw [ternaryLen_def]
  omega

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$,
$3^4 \delta_3 + \frac{3^m + 1}{5} = 16 (3^m - 1)$. -/
theorem eighty_one_mul_delta3ModFourTwo_add {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    3 ^ 4 * delta3ModFourTwo m + (3 ^ m + 1) / 5 = 16 * ternaryLen m := by
  have h5d := five_mul_delta3ModFourTwo hm6 hmod
  have h5k := five_mul_three_pow_add_one_div_five hmod
  have hm_pow : 729 * 3 ^ (m - 6) = ternaryLen m + 1 := by
    rw [ternaryLen_add_one]
    calc 729 * 3 ^ (m - 6) = 3 ^ (m - 6) * 3 ^ 6 := by ring
      _ = 3 ^ ((m - 6) + 6) := (pow_add 3 (m - 6) 6).symm
      _ = 3 ^ m := by rw [show (m - 6) + 6 = m by omega]
  have h34 : (3 : ℕ) ^ 4 = 81 := rfl
  rw [h34]
  omega

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, $1 \le \frac{3^m + 1}{5} < \delta_1$. -/
theorem one_le_three_pow_add_one_div_five_lt_delta1 {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    1 ≤ (3 ^ m + 1) / 5 ∧ (3 ^ m + 1) / 5 < delta1 m := by
  have h5 := five_mul_three_pow_add_one_div_five hmod
  have h2 := two_mul_delta1 m
  have hpow : 3 ^ 6 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm6
  rw [ternaryLen_def] at h5 h2
  omega

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, $\frac{3^m + 1}{5} \in C_{-\delta_3}$ modulo
$n = 3^m - 1$. -/
theorem three_pow_add_one_div_five_mem_cyclotomicCoset_neg_delta3ModFourTwo {m : ℕ}
    (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    (((3 ^ m + 1) / 5 : ℕ) : ZMod (ternaryLen m)) ∈
      ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m))) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [ZMod.mem_cyclotomicCoset]
  refine ⟨4, ?_⟩
  have hsum : ((((3 ^ m + 1) / 5 : ℕ) : ZMod (ternaryLen m)) +
      (delta3ModFourTwo m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ 4) = 0 := by
    calc ((((3 ^ m + 1) / 5 : ℕ) : ZMod (ternaryLen m)) +
          (delta3ModFourTwo m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ 4)
        = ((3 ^ 4 * delta3ModFourTwo m + (3 ^ m + 1) / 5 : ℕ) : ZMod (ternaryLen m)) := by
          push_cast; ring
      _ = ((16 * ternaryLen m : ℕ) : ZMod (ternaryLen m)) := by
          rw [eighty_one_mul_delta3ModFourTwo_add hm6 hmod]
      _ = 0 := by push_cast; simp
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left hsum

private lemma five_mul_three_pow_sub_nineteen_div_five {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    5 * ((3 ^ m - 19) / 5) + 18 = ternaryLen m := by
  have h20 := three_pow_mod_twenty_of_mod_four_eq_two hmod
  have hpow : 3 ^ 6 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm6
  rw [ternaryLen_def]
  omega

private lemma ten_mul_three_pow_sub_nineteen_div_ten {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    10 * ((3 ^ m - 19) / 10) + 18 = ternaryLen m := by
  have h20 := three_pow_mod_twenty_of_mod_four_eq_two hmod
  have hpow : 3 ^ 6 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm6
  rw [ternaryLen_def]
  omega

private lemma odd_three_pow_sub_nineteen_div_ten {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    Odd ((3 ^ m - 19) / 10) := by
  have h20 := three_pow_mod_twenty_of_mod_four_eq_two hmod
  have hpow : 3 ^ 6 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm6
  rw [Nat.odd_iff]
  omega

private lemma three_pow_six_mul_delta3ModFourTwo {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    3 ^ 6 * delta3ModFourTwo m = 142 * ternaryLen m + (3 ^ m - 19) / 5 := by
  have h5d := five_mul_delta3ModFourTwo hm6 hmod
  have h5k := five_mul_three_pow_sub_nineteen_div_five hm6 hmod
  have hm_pow : 729 * 3 ^ (m - 6) = ternaryLen m + 1 := by
    rw [ternaryLen_add_one]
    calc 729 * 3 ^ (m - 6) = 3 ^ (m - 6) * 3 ^ 6 := by ring
      _ = 3 ^ ((m - 6) + 6) := (pow_add 3 (m - 6) 6).symm
      _ = 3 ^ m := by rw [show (m - 6) + 6 = m by omega]
  have h36 : (3 : ℕ) ^ 6 = 729 := rfl
  rw [h36]
  omega

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, $3^6 \delta_3 \equiv \frac{3^m - 19}{5} \pmod n$, so
$\frac{3^m - 19}{5} \in C_{\delta_3}$. -/
theorem three_pow_sub_nineteen_div_five_mem_cyclotomicCoset_delta3ModFourTwo {m : ℕ}
    (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    (((3 ^ m - 19) / 5 : ℕ) : ZMod (ternaryLen m)) ∈
      ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [ZMod.mem_cyclotomicCoset]
  refine ⟨6, ?_⟩
  calc (((3 ^ m - 19) / 5 : ℕ) : ZMod (ternaryLen m))
      = ((142 * ternaryLen m + (3 ^ m - 19) / 5 : ℕ) : ZMod (ternaryLen m)) := by
        push_cast; simp
    _ = ((3 ^ 6 * delta3ModFourTwo m : ℕ) : ZMod (ternaryLen m)) := by
        rw [three_pow_six_mul_delta3ModFourTwo hm6 hmod]
    _ = (delta3ModFourTwo m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ 6 := by
        push_cast; ring

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, $\frac{3^m - 19}{5} \notin C_{-\delta_3}$
(since $\frac{3^m - 19}{5} \in C_{\delta_3}$ and $C_{\delta_3} \cap C_{-\delta_3} = \emptyset$). -/
theorem three_pow_sub_nineteen_div_five_notMem_neg_delta3ModFourTwo {m : ℕ}
    (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    (((3 ^ m - 19) / 5 : ℕ) : ZMod (ternaryLen m)) ∉
      ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m))) :=
  Finset.disjoint_left.mp (disjoint_cyclotomicCoset_delta3ModFourTwo hm6 hmod)
    (three_pow_sub_nineteen_div_five_mem_cyclotomicCoset_delta3ModFourTwo hm6 hmod)

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, $\gcd\left(\frac{3^m - 19}{10}, 3^m - 1\right) = 1$. -/
theorem coprime_three_pow_sub_nineteen_div_ten_ternaryLen {m : ℕ}
    (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    Nat.Coprime ((3 ^ m - 19) / 10) (ternaryLen m) := by
  have hm : 0 < m := by omega
  have h10 := ten_mul_three_pow_sub_nineteen_div_ten hm6 hmod
  have hodd := odd_three_pow_sub_nineteen_div_ten hm6 hmod
  have hcop3 := coprime_three_ternaryLen hm
  refine Nat.coprime_of_dvd' fun p hp hpr hpn ↦ ?_
  have hdvd18 : p ∣ 18 := by
    have hsub : ternaryLen m - 10 * ((3 ^ m - 19) / 10) = 18 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hpn (dvd_mul_of_dvd_right hpr 10)
  have h18 : (18 : ℕ) = 2 * 3 ^ 2 := rfl
  rw [h18] at hdvd18
  rcases hp.dvd_mul.mp hdvd18 with hp2 | hp9
  · have heq2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
    subst heq2
    exact absurd (even_iff_two_dvd.mpr hpr) (Nat.not_even_iff_odd.mpr hodd)
  · have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow hp9
    rw [← hcop3.gcd_eq_one]
    exact Nat.dvd_gcd hp3 hpn

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, there exists an odd $s \in \mathbb{N}$ coprime to
$n = 3^m - 1$ such that $\delta_3 \equiv 2 s \pmod n$ (namely $s = 3^{m - 6} (3^m - 19)/10$). -/
theorem exists_coprime_two_mul_eq_delta3ModFourTwo {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    ∃ s : ℕ, Odd s ∧ Nat.Coprime s (ternaryLen m) ∧
      (delta3ModFourTwo m : ZMod (ternaryLen m)) = ((2 * s : ℕ) : ZMod (ternaryLen m)) := by
  have hm : 0 < m := by omega
  let r := (3 ^ m - 19) / 10
  let s := 3 ^ (m - 6) * r
  refine ⟨s, Odd.mul (Odd.pow (by decide : Odd 3)) (odd_three_pow_sub_nineteen_div_ten hm6 hmod),
    ((coprime_three_ternaryLen hm).pow_left (m - 6)).mul_left
      (coprime_three_pow_sub_nineteen_div_ten_ternaryLen hm6 hmod), ?_⟩
  have h5 := five_mul_three_pow_sub_nineteen_div_five hm6 hmod
  have h10 := ten_mul_three_pow_sub_nineteen_div_ten hm6 hmod
  have h2r : 2 * r = (3 ^ m - 19) / 5 := by dsimp [r]; omega
  have h2s : 2 * s = 3 ^ (m - 6) * ((3 ^ m - 19) / 5) := by
    calc 2 * s = 3 ^ (m - 6) * (2 * r) := by dsimp [s]; ring
      _ = 3 ^ (m - 6) * ((3 ^ m - 19) / 5) := by rw [h2r]
  have hd6 : (((3 ^ m - 19) / 5 : ℕ) : ZMod (ternaryLen m)) =
      (delta3ModFourTwo m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ 6 := by
    calc (((3 ^ m - 19) / 5 : ℕ) : ZMod (ternaryLen m))
        = ((142 * ternaryLen m + (3 ^ m - 19) / 5 : ℕ) : ZMod (ternaryLen m)) := by
          push_cast; simp
      _ = ((3 ^ 6 * delta3ModFourTwo m : ℕ) : ZMod (ternaryLen m)) := by
          rw [three_pow_six_mul_delta3ModFourTwo hm6 hmod]
      _ = (delta3ModFourTwo m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ 6 := by
          push_cast; ring
  rw [h2s, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hd6]
  calc (delta3ModFourTwo m : ZMod (ternaryLen m))
      = (delta3ModFourTwo m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ m := by
        rw [three_pow_eq_one_zmod_ternaryLen, mul_one]
    _ = (delta3ModFourTwo m : ZMod (ternaryLen m)) *
          (3 : ZMod (ternaryLen m)) ^ ((m - 6) + 6) := by
        rw [show (m - 6) + 6 = m by omega]
    _ = (3 : ZMod (ternaryLen m)) ^ (m - 6) *
          ((delta3ModFourTwo m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ 6) := by
        rw [pow_add]; ring

private lemma charP_three_of_algebra_zmod_three (E : Type*) [Field E] [Algebra (ZMod 3) E] :
    CharP E 3 :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 3) E)) 3

private lemma zmod_three_eq_zero_or_one_or_neg_one (y : ZMod 3) :
    y = 0 ∨ y = 1 ∨ y = -1 := by
  decide +revert

private lemma zmod_three_ne_zero_of_mem_pair {y : ZMod 3}
    (hy : y ∈ ({1, 2} : Finset (ZMod 3))) : y ≠ 0 := by
  decide +revert

private lemma card_pair_one_two_zmod_three : #({1, 2} : Finset (ZMod 3)) = 2 := by
  decide

/-- Over a finite field $E$ of cardinality $3^m$ with $m$ even, every element of the prime subfield
$\mathbb{F}_3$ is a square in $E$. -/
theorem isSquare_algebraMap_zmod_three_of_even {m : ℕ} (hme : Even m) {E : Type*} [Field E]
    [Fintype E] [Algebra (ZMod 3) E] (hcard : Fintype.card E = 3 ^ m) (y : ZMod 3) :
    IsSquare (algebraMap (ZMod 3) E y) := by
  have hmod4 : Fintype.card E % 4 ≠ 3 := by
    rw [hcard]
    rcases hme with ⟨k, rfl⟩
    have h9 : ∀ r : ℕ, 9 ^ r % 4 = 1 := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [show k + k = 2 * k by omega, pow_mul, show (3 : ℕ) ^ 2 = 9 from rfl, h9]
    decide
  have hneg1 : IsSquare (-1 : E) := FiniteField.isSquare_neg_one_iff.mpr hmod4
  rcases zmod_three_eq_zero_or_one_or_neg_one y with rfl | rfl | rfl
  · rw [map_zero]; exact IsSquare.zero
  · rw [map_one]; exact IsSquare.one
  · rw [map_neg, map_one]; exact hneg1

private lemma quadraticCharC_algebraMap_zmod_three_of_even {m : ℕ} (hme : Even m) {E : Type*}
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 3) E] (hcard : Fintype.card E = 3 ^ m)
    {y : ZMod 3} (hy : y ≠ 0) :
    quadraticCharC E (algebraMap (ZMod 3) E y) = 1 := by
  have hyE : algebraMap (ZMod 3) E y ≠ 0 := (map_ne_zero (algebraMap (ZMod 3) E)).mpr hy
  rw [quadraticCharC_apply,
    (quadraticChar_one_iff_isSquare hyE).mpr (isSquare_algebraMap_zmod_three_of_even hme hcard y),
    Int.cast_one]

/-- In a finite field $E$ of cardinality $3^m$, exactly $(3^m - 1)/2$ units are squares. -/
theorem card_isSquare_units_eq_half {m : ℕ} {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (hcard : Fintype.card E = 3 ^ m) :
    #{u : Eˣ | IsSquare (u : E)} = (3 ^ m - 1) / 2 := by
  have hodd : Odd (Fintype.card E) := hcard ▸ Odd.pow (by decide : Odd 3)
  have hchar : ringChar E ≠ 2 := fun h2 ↦
    Nat.not_even_iff_odd.mpr hodd (Nat.even_iff.mpr (FiniteField.even_card_of_char_two h2))
  have hpart := Finset.card_filter_add_card_filter_not
    (fun u : Eˣ ↦ IsSquare (u : E)) (s := Finset.univ)
  rw [Finset.card_univ, Fintype.card_units, hcard] at hpart
  have hsum0 : ∑ u : Eˣ, quadraticChar E (u : E) = 0 := by
    have hfull : ∑ x : E, quadraticChar E x = 0 :=
      MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one hchar)
    rw [← Finset.add_sum_erase (Finset.univ : Finset E) (fun x ↦ quadraticChar E x)
      (Finset.mem_univ 0), MulChar.map_zero, zero_add] at hfull
    rw [← hfull]
    exact Finset.sum_bij (fun u _ ↦ (u : E))
      (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hval : ∀ u : Eˣ, quadraticChar E (u : E) = if IsSquare (u : E) then (1 : ℤ) else -1 := by
    intro u
    by_cases hsq : IsSquare (u : E)
    · rw [ite_eq_left hsq, (quadraticChar_one_iff_isSquare u.ne_zero).mpr hsq]
    · rw [ite_eq_right hsq, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
  simp_rw [hval] at hsum0
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one] at hsum0
  omega

/-- In a finite field $E$ of cardinality $3^m$, exactly $(3^m - 1)/2$ units are non-squares. -/
theorem card_not_isSquare_units_eq_half {m : ℕ} {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (hcard : Fintype.card E = 3 ^ m) :
    #{u : Eˣ | ¬ IsSquare (u : E)} = (3 ^ m - 1) / 2 := by
  have hpart := Finset.card_filter_add_card_filter_not
    (fun u : Eˣ ↦ IsSquare (u : E)) (s := Finset.univ)
  rw [Finset.card_univ, Fintype.card_units, hcard, card_isSquare_units_eq_half hcard] at hpart
  have hmod2 : ∀ r : ℕ, 3 ^ r % 2 = 1 := fun r ↦ by
    induction r with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hm2 := hmod2 m
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  omega

/-- For $m \equiv 2 \pmod 4$, $|E| = 3^m$, and $a \in E^\times$,
$\sum_{u \in E^\times} \chi(a u^2) = \eta(a)\,3^{m / 2} - 1$. -/
theorem sum_traceAddChar_mul_sq_units {m : ℕ} (hmod : m % 4 = 2) {E : Type*} [Field E]
    [Fintype E] [DecidableEq E] [CharP E 3] (hcard : Fintype.card E = 3 ^ m) {a : E}
    (ha : a ≠ 0) :
    ∑ u : Eˣ, FiniteField.traceAddChar 3 E (a * (u : E) ^ 2) =
      quadraticCharC E a * (3 ^ (m / 2) : ℂ) - 1 := by
  have hodd : Odd (Fintype.card E) := hcard ▸ Odd.pow (by decide : Odd 3)
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [sum_units_eq_sum_sub_zero (fun x : E ↦ FiniteField.traceAddChar 3 E (a * x ^ 2))]
  have h0 : FiniteField.traceAddChar 3 E (a * (0 : E) ^ 2) = 1 := by
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero, AddChar.map_zero_eq_one]
  have hsq : ∑ x : E, FiniteField.traceAddChar 3 E (a * x ^ 2) =
      quadraticCharC E a * gaussSum (quadraticCharC E) (FiniteField.traceAddChar 3 E) := by
    have h := sum_addChar_mul_sq_add hodd (FiniteField.traceAddChar_ne_one 3 E) ha 0
    simpa only [add_zero, AddChar.map_zero_eq_one, one_mul] using h
  rw [h0, hsq, gaussSum_quadraticCharC_traceAddChar_char_three_mod_four_eq_two hmod E hcard]

/-- Symmetric BCH defining-set characterization: for $m \ge 1$ and $\delta \le \delta_1$,
$x \in \mathrm{bchDefiningSet}(3^m - 1, 3, 2\delta, -\delta)$ iff
$\mathrm{absCosetLeader}(3^m - 1, 3, x) < \delta$. -/
theorem mem_bchDefiningSet_two_mul_neg_iff {m δ : ℕ} (hm : 0 < m) (hδ : δ ≤ delta1 m)
    {x : ZMod (ternaryLen m)} :
    x ∈ bchDefiningSet (ternaryLen m) 3 (2 * δ) (-(δ : ℤ)) ↔
      absCosetLeader (ternaryLen m) 3 x < δ := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have hcop := coprime_three_ternaryLen hm
  have hd1_lt := delta1_lt_ternaryLen hm
  rw [mem_bchDefiningSet]
  constructor
  · rintro ⟨i, hi1, hi2, hx⟩
    rw [absCosetLeader_eq_of_mem hcop hx]
    by_cases hi0 : 0 ≤ i
    · let k := i.toNat
      have hik : i = (k : ℤ) := (Int.toNat_of_nonneg hi0).symm
      have hk_lt_d : k < δ := by omega
      have hk_lt_n : k < ternaryLen m := by omega
      rw [hik, Int.cast_natCast]
      exact (absCosetLeader_le_val (ZMod.self_mem_cyclotomicCoset _ 3 _)).trans_lt
        (by rw [ZMod.val_natCast_of_lt hk_lt_n]; exact hk_lt_d)
    · let k := (-i).toNat
      have hik : i = -(k : ℤ) := by omega
      have hk_lt_d : k < δ := by omega
      have hk_lt_n : k < ternaryLen m := by omega
      rw [hik, Int.cast_neg, Int.cast_natCast, absCosetLeader_neg]
      exact (absCosetLeader_le_val (ZMod.self_mem_cyclotomicCoset _ 3 _)).trans_lt
        (by rw [ZMod.val_natCast_of_lt hk_lt_n]; exact hk_lt_d)
  · intro hlt
    set a := absCosetLeader (ternaryLen m) 3 x
    rcases natCast_absCosetLeader_mem_or_neg_mem (ternaryLen m) 3 x with hmem | hmem
    · refine ⟨(a : ℤ), by omega, by omega, ?_⟩
      rw [Int.cast_natCast]
      exact (ZMod.mem_cyclotomicCoset_comm hcop).mp hmem
    · refine ⟨-(a : ℤ), by omega, by omega, ?_⟩
      rw [Int.cast_neg, Int.cast_natCast]
      exact (ZMod.mem_cyclotomicCoset_comm hcop).mp hmem

/-- Weight distribution of a finite code parameterized injectively by `f : α → Fin n → ZMod 3`. -/
theorem weightDistribution_eq_card_filter_of_range {α : Type*} [Fintype α] {n : ℕ}
    {C : Set (Fin n → ZMod 3)} {f : α → Fin n → ZMod 3}
    (hf_inj : Function.Injective f) (hf_range : Set.range f = C) (w : ℕ) :
    C.weightDistribution w = #{a : α | hammingNorm (f a) = w} := by
  classical
  have hfin : C.Finite := Set.toFinite C
  rw [Set.weightDistribution_eq_card_filter hfin]
  have himg : hfin.toFinset.filter (fun x ↦ hammingNorm x = w) =
      (Finset.univ.filter (fun a : α ↦ hammingNorm (f a) = w)).image f := by
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, ← hf_range, Set.mem_range,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨a, ha⟩, hw⟩ ↦ ⟨a, by rw [ha, hw], ha⟩,
      fun ⟨a, hw, ha⟩ ↦ ⟨⟨a, ha⟩, by rw [← ha, hw]⟩⟩
  rw [himg, Finset.card_image_of_injective _ hf_inj]

/-- Weight polynomial expressed over a finite superset `S` of nonzero weight frequencies. -/
theorem weightPolynomial_eq_sum_of_support {n : ℕ} (C : Set (Fin n → ZMod 3))
    (S : Finset ℕ) (hS_le : ∀ w ∈ S, w ≤ n)
    (hS_zero : ∀ w : ℕ, w ∉ S → C.weightDistribution w = 0) :
    C.weightPolynomial = ∑ w ∈ S, Polynomial.monomial w (C.weightDistribution w : ℤ) := by
  rw [Set.weightPolynomial_def, Fintype.card_fin]
  refine (Finset.sum_subset (fun w hw ↦ Finset.mem_range.mpr (by have := hS_le w hw; omega))
    fun w _ hwS ↦ ?_).symm
  rw [hS_zero w hwS, Nat.cast_zero, Polynomial.monomial_zero_right]

end SharedHelpers

/-! ### One-Weight Ternary Trace Code (Odd $m \ge 3$) -/

section Theorem41

/-- For odd $m \ge 3$, the literal BCH defining set $\bigcup_{-\delta_2 < s \le \delta_1} C_s$
equals $\mathbb{Z}/(3^m - 1)\mathbb{Z}$ because $\frac{3^m + 1}{4} \in C_{-\delta_2} \cap
(0, \delta_1]$. -/
theorem theorem_4_1_literal_bchDefiningSet_eq_univ {m : ℕ} [NeZero m] (hm3 : 3 ≤ m)
    (hmo : Odd m) :
    bchDefiningSet (ternaryLen m) 3 (delta1 m + delta2Odd m + 1) (-(delta2Odd m : ℤ)) =
      Finset.univ := by
  have hm : 0 < m := NeZero.pos m
  have hcop := coprime_three_ternaryLen hm
  have hd2_lt := delta2Odd_lt_delta1 hm3 hmo
  have hd2_pos : 0 < delta2Odd m := by
    have h4d := four_mul_delta2Odd_add hm3 hmo
    have hpow2 : 3 ^ 1 ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow3 : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm3
    rw [delta2Odd_def]
    omega
  ext x
  simp only [Finset.mem_univ, iff_true]
  by_cases hx1 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))
  · exact (cyclotomicCoset_subset_bchDefiningSet (s := (delta1 m : ℤ)) (by omega) (by omega))
      (by simpa using hx1)
  · by_cases hx2 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m))
    · exact (cyclotomicCoset_subset_bchDefiningSet (s := (delta2Odd m : ℤ)) (by omega) (by omega))
        (by simpa using hx2)
    · by_cases hx2n :
        x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m)))
      · have hk := one_le_three_pow_add_one_div_four_le_delta1 hm3 hmo
        have hk_mem := three_pow_add_one_div_four_mem_cyclotomicCoset_neg_delta2Odd hm3 hmo
        have hx_k : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3
            (((3 ^ m + 1) / 4 : ℕ) : ZMod (ternaryLen m)) := by
          rwa [ZMod.cyclotomicCoset_eq_of_mem hcop hk_mem]
        exact (cyclotomicCoset_subset_bchDefiningSet (s := (((3 ^ m + 1) / 4 : ℕ) : ℤ))
          (by omega) (by omega)) (by rw [Int.cast_natCast]; exact hx_k)
      · have hlt := absCosetLeader_lt_delta2Odd hm3 hmo hx1 hx2 hx2n
        have hmem := (mem_bchDefiningSet_two_mul_neg_iff hm hd2_lt.le).mpr hlt
        rcases mem_bchDefiningSet.mp hmem with ⟨i, hi1, hi2, hxi⟩
        exact mem_bchDefiningSet.mpr ⟨i, hi1, by omega, hxi⟩

/-- For odd $m \ge 3$, the literal BCH code $\mathcal{C}_{(3, 3^m - 1, \delta_1 + \delta_2 + 1,
-\delta_2)}$ is the zero code `⊥`. -/
theorem theorem_4_1_literal_bchCode_eq_bot {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) {E : Type*}
    [Field E] [Algebra (ZMod 3) E] [Algebra.IsAlgebraic (ZMod 3) E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    bchCode (ZMod 3) (ternaryLen m) α (delta1 m + delta2Odd m + 1) (-(delta2Odd m : ℤ)) = ⊥ := by
  have _ : NeZero m := ⟨by omega⟩
  rw [bchCode_eq_cyclicCodeOfGenPoly (ZMod 3) (ternaryLen m) hα, ZMod.card 3,
    theorem_4_1_literal_bchDefiningSet_eq_univ hm3 hmo,
    genPolyOfDefiningSet_univ (ZMod 3) hα, TauCeti.cyclicCodeOfGenPoly_X_pow_sub_one]

/-- Concrete $m = 5$ counterexample ($n = 242$) showing that the literal BCH code
$\mathcal{C}_{(3, 242, \delta_1 + \delta_2 + 1, -\delta_2)}$ equals `⊥` and has dimension
$0 \neq 5$. -/
theorem theorem_4_1_literal_counterexample_m5 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (α : E),
      Fintype.card E = 3 ^ 5 ∧ IsPrimitiveRoot α (ternaryLen 5) ∧
      bchCode (ZMod 3) (ternaryLen 5) α
        (delta1 5 + delta2Odd 5 + 1) (-(delta2Odd 5 : ℤ)) = ⊥ ∧
      Module.finrank (ZMod 3)
        (bchCode (ZMod 3) (ternaryLen 5) α
          (delta1 5 + delta2Odd 5 + 1) (-(delta2Odd 5 : ℤ))) ≠ 5 := by
  obtain ⟨E, _, _, _, _, _, hcard, α, hα⟩ :=
    exists_field_card_three_pow_and_primitiveRoot 5 (by decide)
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  refine ⟨E, inferInstance, inferInstance, inferInstance, α, hcard, hα, ?_, ?_⟩
  · exact theorem_4_1_literal_bchCode_eq_bot (by decide) (by decide) hα
  · rw [theorem_4_1_literal_bchCode_eq_bot (by decide) (by decide) hα, finrank_bot]
    decide

/-- Complement defining set $\mathbb{Z}/(3^m - 1)\mathbb{Z} \setminus C_{-\delta_2}$ for odd $m$,
corresponding to the parity-check polynomial $h(x) = \prod_{i \in C_{-\delta_2}} (x - \alpha^i)$. -/
def definingSet4_1 (m : ℕ) : Finset (ZMod (ternaryLen m)) :=
  if h : 0 < m then
    let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos h).ne'⟩
    Finset.univ \ ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m)))
  else ∅

/-- Definitional unfolding of `definingSet4_1` for nonzero $m$. -/
lemma definingSet4_1_def (m : ℕ) [NeZero m] :
    definingSet4_1 m =
      Finset.univ \
        ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m))) := by
  have hm : 0 < m := NeZero.pos m
  dsimp [definingSet4_1]
  rw [dite_eq_left hm]

/-- Decomposition of `definingSet4_1 m` as the symmetric BCH defining set
`bchDefiningSet n 3 (2 * δ₂) (-δ₂)` together with $C_{\delta_1}$ and $C_{\delta_2}$. -/
theorem definingSet4_1_eq_union {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    definingSet4_1 m =
      bchDefiningSet (ternaryLen m) 3 (2 * delta2Odd m) (-(delta2Odd m : ℤ)) ∪
        ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) ∪
        ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)) := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have hcop := coprime_three_ternaryLen hm
  have hd2_lt := delta2Odd_lt_delta1 hm3 hmo
  ext x
  simp only [definingSet4_1_def, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    mem_bchDefiningSet_two_mul_neg_iff hm hd2_lt.le]
  constructor
  · intro hnot
    by_cases hx1 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))
    · exact Or.inl (Or.inr hx1)
    · by_cases hx2 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m))
      · exact Or.inr hx2
      · exact Or.inl (Or.inl (absCosetLeader_lt_delta2Odd hm3 hmo hx1 hx2 hnot))
  · rintro ((hlt | hx1) | hx2) hx2n
    · rw [absCosetLeader_eq_of_mem hcop hx2n, absCosetLeader_neg_delta2Odd hm3 hmo] at hlt
      exact lt_irrefl _ hlt
    · have h1 : absCosetLeader (ternaryLen m) 3 x = delta1 m := by
        rw [absCosetLeader_eq_of_mem hcop hx1, absCosetLeader_delta1 hm]
      have h2 : absCosetLeader (ternaryLen m) 3 x = delta2Odd m := by
        rw [absCosetLeader_eq_of_mem hcop hx2n, absCosetLeader_neg_delta2Odd hm3 hmo]
      omega
    · exact Finset.disjoint_left.mp (disjoint_cyclotomicCoset_delta2Odd hm3 hmo) hx2 hx2n

/-- For odd $m \ge 3$, $|E| = 3^m$, and a primitive $(3^m - 1)$-th root of unity $\alpha \in E$,
the cyclic code $C$ with defining set `definingSet4_1 m` equals the trace evaluation code
$\{(\mathrm{Tr}_{E/\mathbb{F}_3}(a \alpha^{\delta_2 i}))_{i=0}^{n-1} : a \in E\}$ and is a
one-weight $[3^m - 1, m, 2 \cdot 3^{m-1}]$ ternary code with weight enumerator
$1 + (3^m - 1) z^{2 \cdot 3^{m-1}}$. -/
theorem theorem_4_1 {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 3) E] (hcard : Fintype.card E = 3 ^ m) {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    let C := TauCeti.cyclicCodeOfGenPoly (ternaryLen m)
      (genPolyOfDefiningSet (ZMod 3) α (definingSet4_1 m))
    C = TauCeti.cyclicEvalCode (ternaryLen m) (α ^ delta2Odd m) (Algebra.trace (ZMod 3) E) ∧
      Module.finrank (ZMod 3) C = m ∧
      (∀ a : E, a ≠ 0 →
        hammingNorm (TauCeti.cyclicEvalMap (ternaryLen m) (α ^ delta2Odd m)
          (Algebra.trace (ZMod 3) E) a) = 2 * 3 ^ (m - 1)) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist = 2 * 3 ^ (m - 1) ∧
      (∀ w : ℕ, (C : Set (Fin (ternaryLen m) → ZMod 3)).weightDistribution w =
        if w = 0 then 1 else if w = 2 * 3 ^ (m - 1) then 3 ^ m - 1 else 0) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial (2 * 3 ^ (m - 1)) ((3 ^ m - 1 : ℕ) : ℤ) := by
  classical
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : CharP E 3 := charP_three_of_algebra_zmod_three E
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  have hcop : (Fintype.card (ZMod 3)).Coprime (ternaryLen m) := by
    rw [ZMod.card 3]; exact coprime_three_ternaryLen hm
  have hd2_lt_n : delta2Odd m < ternaryLen m :=
    (delta2Odd_lt_delta1 hm3 hmo).trans (delta1_lt_ternaryLen hm)
  let C := TauCeti.cyclicCodeOfGenPoly (ternaryLen m)
    (genPolyOfDefiningSet (ZMod 3) α (definingSet4_1 m))
  have hC_eq : C = TauCeti.cyclicEvalCode (ternaryLen m) (α ^ delta2Odd m)
      (Algebra.trace (ZMod 3) E) := by
    have htr := cyclicEvalCode_trace_eq_genPolyOfDefiningSet_compl (ZMod 3) hcop hα
      (delta2Odd m : ZMod (ternaryLen m))
    rw [ZMod.val_natCast_of_lt hd2_lt_n, ZMod.card 3, ← definingSet4_1_def m] at htr
    exact htr.symm
  have hclosed : IsCosetClosed (ternaryLen m) (Fintype.card (ZMod 3)) (definingSet4_1 m) := by
    rw [definingSet4_1_def, ZMod.card 3]
    exact (isCosetClosed_univ _ _).sdiff (coprime_three_ternaryLen hm)
      (isCosetClosed_cyclotomicCoset _)
  have hm_le_n : m ≤ ternaryLen m := by
    have hlt : m < 3 ^ m := m.lt_pow_self (by decide : 1 < 3)
    rw [ternaryLen_def]; omega
  have hdim : Module.finrank (ZMod 3) C = m := by
    dsimp [C]
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfDefiningSet (ZMod 3) hcop hα hclosed,
      definingSet4_1_def, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      card_cyclotomicCoset_neg_delta2Odd hm3 hmo]
    omega
  have hcard_n1 : Fintype.card E = ternaryLen m + 1 := by
    rw [hcard, ← ternaryLen_add_one m]
  have hwt : ∀ a : E, a ≠ 0 →
      hammingNorm (TauCeti.cyclicEvalMap (ternaryLen m) (α ^ delta2Odd m)
        (Algebra.trace (ZMod 3) E) a) = 2 * 3 ^ (m - 1) := by
    intro a ha
    let v := TauCeti.cyclicEvalMap (ternaryLen m) (α ^ delta2Odd m) (Algebra.trace (ZMod 3) E) a
    have h3 := three_mul_hammingNorm_ternary v
    have hinner : ∀ y ∈ ({1, 2} : Finset (ZMod 3)),
        ∑ i : Fin (ternaryLen m), ZMod.stdAddChar (y * v i) = -1 := by
      intro y hy
      have hy0 : y ≠ 0 := zmod_three_ne_zero_of_mem_pair hy
      have hya : algebraMap (ZMod 3) E y * a ≠ 0 :=
        mul_ne_zero ((map_ne_zero (algebraMap (ZMod 3) E)).mpr hy0) ha
      have hstep : ∑ i : Fin (ternaryLen m), ZMod.stdAddChar (y * v i) =
          ∑ i : Fin (ternaryLen m), FiniteField.traceAddChar 3 E
            ((algebraMap (ZMod 3) E y * a) * (α ^ delta2Odd m) ^ i.val) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hv : v i = Algebra.trace (ZMod 3) E (a * (α ^ delta2Odd m) ^ i.val) :=
          TauCeti.cyclicEvalMap_apply _ _ _ _ _
        rw [hv, stdAddChar_mul_trace_eq_traceAddChar E y, mul_assoc]
      rw [hstep, sum_fin_pow_mul_eq_sum_units hcard_n1 hα
        (coprime_delta2Odd_ternaryLen hm3 hmo)
        (fun x ↦ FiniteField.traceAddChar 3 E ((algebraMap (ZMod 3) E y * a) * x)),
        sum_units_eq_sum_sub_zero
          (fun x : E ↦ FiniteField.traceAddChar 3 E ((algebraMap (ZMod 3) E y * a) * x)),
        sum_traceAddChar_mul_eq_ite 3 (algebraMap (ZMod 3) E y * a), ite_eq_right hya,
        mul_zero, AddChar.map_zero_eq_one, zero_sub]
    have hsum_y : ∑ y ∈ ({1, 2} : Finset (ZMod 3)),
        ∑ i : Fin (ternaryLen m), ZMod.stdAddChar (y * v i) = -2 := by
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_pair_one_two_zmod_three]
      norm_num
    rw [hsum_y] at h3
    have hn_eq : (2 : ℂ) * (ternaryLen m : ℂ) - (-2 : ℂ) =
        (3 : ℂ) * ((2 * 3 ^ (m - 1) : ℕ) : ℂ) := by
      have hn1 : ternaryLen m + 1 = 3 * 3 ^ (m - 1) := by
        rw [ternaryLen_add_one, ← pow_succ', show m - 1 + 1 = m by omega]
      calc (2 : ℂ) * (ternaryLen m : ℂ) - (-2 : ℂ)
          = 2 * ((ternaryLen m + 1 : ℕ) : ℂ) := by push_cast; ring
        _ = 2 * ((3 * 3 ^ (m - 1) : ℕ) : ℂ) := by rw [hn1]
        _ = (3 : ℂ) * ((2 * 3 ^ (m - 1) : ℕ) : ℂ) := by push_cast; ring
    rw [hn_eq] at h3
    exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h3)
  let f := TauCeti.cyclicEvalMap (ternaryLen m) (α ^ delta2Odd m) (Algebra.trace (ZMod 3) E)
  have hd_pos : 0 < 2 * 3 ^ (m - 1) := by positivity
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha0
    by_contra hne
    have hw := hwt a hne
    change hammingNorm (f a) = 2 * 3 ^ (m - 1) at hw
    rw [ha0, hammingNorm_zero] at hw
    omega
  have hf_range : Set.range f = (C : Set (Fin (ternaryLen m) → ZMod 3)) := by
    rw [hC_eq, TauCeti.cyclicEvalCode_def]
    rfl
  have hC_ne_bot : C.toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hbot' : C = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [hbot', finrank_bot] at hdim
    omega
  have hmin : (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist = 2 * 3 ^ (m - 1) := by
    obtain ⟨x, hxC, hx0, hxeq⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC_ne_bot
    have hmem : x ∈ Set.range f := by rw [hf_range]; exact hxC
    rcases hmem with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
    rw [Submodule.coe_toAddSubgroup] at hxeq
    rw [← hxeq]
    exact hwt a ha0
  have hdist : ∀ w : ℕ, (C : Set (Fin (ternaryLen m) → ZMod 3)).weightDistribution w =
      if w = 0 then 1 else if w = 2 * 3 ^ (m - 1) then 3 ^ m - 1 else 0 := by
    intro w
    rw [weightDistribution_eq_card_filter_of_range hf_inj hf_range w]
    by_cases hw0 : w = 0
    · subst hw0
      have hflt : Finset.univ.filter (fun a : E ↦ hammingNorm (f a) = 0) = {0} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          hammingNorm_eq_zero]
        exact ⟨fun h ↦ hf_inj (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩
      rw [ite_eq_left rfl, hflt, Finset.card_singleton]
    · rw [ite_eq_right hw0]
      by_cases hwd : w = 2 * 3 ^ (m - 1)
      · subst hwd
        rw [ite_eq_left rfl]
        have hflt : Finset.univ.filter (fun a : E ↦ hammingNorm (f a) = 2 * 3 ^ (m - 1)) =
            Finset.univ.erase 0 := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          refine ⟨fun h ha0 ↦ ?_, fun ha ↦ hwt a ha⟩
          rw [ha0, map_zero, hammingNorm_zero] at h
          omega
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
      · rw [ite_eq_right hwd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _
        by_cases ha0 : a = 0
        · rw [ha0, map_zero, hammingNorm_zero]
          exact Ne.symm hw0
        · rw [hwt a ha0]
          exact Ne.symm hwd
  have hd_le_n : 2 * 3 ^ (m - 1) ≤ ternaryLen m := by
    have h1 : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow (m - 1) 3 (by decide)
    have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    rw [ternaryLen_def]; omega
  have hpoly : (C : Set (Fin (ternaryLen m) → ZMod 3)).weightPolynomial =
      1 + Polynomial.monomial (2 * 3 ^ (m - 1)) ((3 ^ m - 1 : ℕ) : ℤ) := by
    rw [weightPolynomial_eq_sum_of_support (C : Set (Fin (ternaryLen m) → ZMod 3))
      ({0, 2 * 3 ^ (m - 1)} : Finset ℕ)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> omega)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [hdist w, ite_eq_right hw.1, ite_eq_right hw.2])]
    rw [Finset.sum_pair hd_pos.ne, hdist 0, ite_eq_left rfl, hdist (2 * 3 ^ (m - 1)),
      ite_eq_right hd_pos.ne', ite_eq_left rfl, Nat.cast_one, Polynomial.monomial_zero_left, C_1]
  exact ⟨hC_eq, hdim, hwt, hmin, hdist, hpoly⟩

/-- At $m = 5$ ($n = 3^5 - 1 = 242$), the cyclic code with defining set `definingSet4_1 5` has
parameters $[242, 5, 162]$ and weight enumerator $1 + 242 z^{162}$. -/
theorem example_1 {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 3) E]
    (hcard : Fintype.card E = 3 ^ 5) {α : E} (hα : IsPrimitiveRoot α (ternaryLen 5)) :
    let C := TauCeti.cyclicCodeOfGenPoly (ternaryLen 5)
      (genPolyOfDefiningSet (ZMod 3) α (definingSet4_1 5))
    ternaryLen 5 = 242 ∧
      Module.finrank (ZMod 3) C = 5 ∧
      (C : Set (Fin (ternaryLen 5) → ZMod 3)).hammingMinDist = 162 ∧
      (C : Set (Fin (ternaryLen 5) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial 162 242 := by
  obtain ⟨_, hdim, _, hmin, _, hpoly⟩ :=
    theorem_4_1 (m := 5) (by decide) (by decide) hcard hα
  refine ⟨by rw [ternaryLen_def]; decide, hdim, ?_, ?_⟩
  · simpa using hmin
  · simpa using hpoly

/-- Non-vacuous finite-field witness at $m = 5$ ($n = 242$) for `definingSet4_1 5`. -/
theorem exists_example_1 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (α : E),
      Fintype.card E = 3 ^ 5 ∧ IsPrimitiveRoot α (ternaryLen 5) ∧
      ternaryLen 5 = 242 ∧
      (TauCeti.cyclicCodeOfGenPoly (ternaryLen 5)
        (genPolyOfDefiningSet (ZMod 3) α (definingSet4_1 5)) :
          Set (Fin (ternaryLen 5) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial 162 242 := by
  obtain ⟨E, _, _, _, _, _, hcard, α, hα⟩ :=
    exists_field_card_three_pow_and_primitiveRoot 5 (by decide)
  obtain ⟨hlen, _, _, hpoly⟩ := example_1 hcard hα
  exact ⟨E, inferInstance, inferInstance, inferInstance, α, hcard, hα, hlen, hpoly⟩

end Theorem41

/-! ### Two-Weight Ternary Trace Code ($m \ge 6$, $m \equiv 2 \pmod 4$) -/

section Theorem42

private lemma three_dvd_three_pow_sub_half {m : ℕ} (hm6 : 6 ≤ m) :
    3 ∣ 3 ^ m - 3 ^ (m / 2) ∧ 3 ∣ 3 ^ m + 3 ^ (m / 2) := by
  have h1 : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
  have h2 : 3 ∣ 3 ^ (m / 2) := dvd_pow_self 3 (by omega)
  exact ⟨Nat.dvd_sub h1 h2, dvd_add h1 h2⟩

private lemma three_pow_half_lt_three_pow {m : ℕ} (hm6 : 6 ≤ m) :
    3 ^ (m / 2) < 3 ^ m :=
  Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega)

/-- Rewrites $\alpha^{\delta_3}$ as $\alpha^{2 s}$ whenever $\delta_3 \equiv 2 s \pmod{3^m - 1}$. -/
theorem pow_alpha_delta3ModFourTwo_eq_pow_two_mul {m s : ℕ} (hm : 0 < m)
    {E : Type*} [Field E] {α : E} (hα : IsPrimitiveRoot α (ternaryLen m))
    (hmod_eq : (delta3ModFourTwo m : ZMod (ternaryLen m)) = ((2 * s : ℕ) : ZMod (ternaryLen m))) :
    α ^ delta3ModFourTwo m = α ^ (2 * s) := by
  have hα0 : α ≠ 0 := hα.ne_zero (ternaryLen_pos hm).ne'
  have hdiv : ((delta3ModFourTwo m : ℤ) : ZMod (ternaryLen m)) =
      (((2 * s : ℕ) : ℤ) : ZMod (ternaryLen m)) := by
    simpa only [Int.cast_natCast] using hmod_eq
  have hdvd : (ternaryLen m : ℤ) ∣ (delta3ModFourTwo m : ℤ) - ((2 * s : ℕ) : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hdiv.symm
  rcases hdvd with ⟨k, hk⟩
  have hz : (delta3ModFourTwo m : ℤ) = ((2 * s : ℕ) : ℤ) + (ternaryLen m : ℤ) * k := by omega
  rw [← zpow_natCast α (delta3ModFourTwo m), hz, zpow_add₀ hα0, zpow_mul,
    zpow_natCast, zpow_natCast, hα.pow_eq_one, one_zpow, mul_one]

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, the literal BCH defining set
$\bigcup_{-\delta_3 < s \le \delta_1} C_s$ equals $\mathbb{Z}/(3^m - 1)\mathbb{Z}$ because
$\frac{3^m + 1}{5} \in C_{-\delta_3} \cap (0, \delta_1)$. -/
theorem theorem_4_2_literal_bchDefiningSet_eq_univ {m : ℕ} [NeZero m] (hm6 : 6 ≤ m)
    (hmod : m % 4 = 2) :
    bchDefiningSet (ternaryLen m) 3 (delta1 m + delta3ModFourTwo m + 1)
        (-(delta3ModFourTwo m : ℤ)) = Finset.univ := by
  have hm : 0 < m := NeZero.pos m
  have hme : Even m := Nat.even_iff.mpr (by omega)
  have hcop := coprime_three_ternaryLen hm
  have hd3_pos := delta3ModFourTwo_pos hm6
  have hd3_lt2 := delta3ModFourTwo_lt_delta2Even hm6 hmod
  have hd2_lt1 := delta2Even_lt_delta1 (by omega) hme
  ext x
  simp only [Finset.mem_univ, iff_true]
  by_cases hx1 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))
  · exact (cyclotomicCoset_subset_bchDefiningSet (s := (delta1 m : ℤ)) (by omega) (by omega))
      (by rw [Int.cast_natCast]; exact hx1)
  · by_cases hx2 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))
    · exact (cyclotomicCoset_subset_bchDefiningSet (s := (delta2Even m : ℤ)) (by omega) (by omega))
        (by rw [Int.cast_natCast]; exact hx2)
    · by_cases hx3 :
        x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m))
      · exact (cyclotomicCoset_subset_bchDefiningSet (s := (delta3ModFourTwo m : ℤ))
          (by omega) (by omega)) (by rw [Int.cast_natCast]; exact hx3)
      · by_cases hx3n :
          x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m)))
        · have hk := one_le_three_pow_add_one_div_five_lt_delta1 hm6 hmod
          have hk_mem := three_pow_add_one_div_five_mem_cyclotomicCoset_neg_delta3ModFourTwo
            hm6 hmod
          have hx_k : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3
              (((3 ^ m + 1) / 5 : ℕ) : ZMod (ternaryLen m)) := by
            rwa [ZMod.cyclotomicCoset_eq_of_mem hcop hk_mem]
          exact (cyclotomicCoset_subset_bchDefiningSet (s := (((3 ^ m + 1) / 5 : ℕ) : ℤ))
            (by omega) (by omega)) (by rw [Int.cast_natCast]; exact hx_k)
        · have hlt := absCosetLeader_lt_delta3ModFourTwo hm6 hmod hx1 hx2 hx3 hx3n
          have hmem := (mem_bchDefiningSet_two_mul_neg_iff hm (hd3_lt2.trans hd2_lt1).le).mpr hlt
          rcases mem_bchDefiningSet.mp hmem with ⟨i, hi1, hi2, hxi⟩
          exact mem_bchDefiningSet.mpr ⟨i, hi1, by omega, hxi⟩

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, the literal BCH code
$\mathcal{C}_{(3, 3^m - 1, \delta_1 + \delta_3 + 1, -\delta_3)}$ is the zero code `⊥`. -/
theorem theorem_4_2_literal_bchCode_eq_bot {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) {E : Type*}
    [Field E] [Algebra (ZMod 3) E] [Algebra.IsAlgebraic (ZMod 3) E] {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    bchCode (ZMod 3) (ternaryLen m) α (delta1 m + delta3ModFourTwo m + 1)
      (-(delta3ModFourTwo m : ℤ)) = ⊥ := by
  have _ : NeZero m := ⟨by omega⟩
  rw [bchCode_eq_cyclicCodeOfGenPoly (ZMod 3) (ternaryLen m) hα, ZMod.card 3,
    theorem_4_2_literal_bchDefiningSet_eq_univ hm6 hmod,
    genPolyOfDefiningSet_univ (ZMod 3) hα, TauCeti.cyclicCodeOfGenPoly_X_pow_sub_one]

/-- Concrete $m = 6$ counterexample ($n = 728$) showing that the literal BCH code
$\mathcal{C}_{(3, 728, \delta_1 + \delta_3 + 1, -\delta_3)}$ equals `⊥` and has dimension
$0 \neq 6$. -/
theorem theorem_4_2_literal_counterexample_m6 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (α : E),
      Fintype.card E = 3 ^ 6 ∧ IsPrimitiveRoot α (ternaryLen 6) ∧
      bchCode (ZMod 3) (ternaryLen 6) α
        (delta1 6 + delta3ModFourTwo 6 + 1) (-(delta3ModFourTwo 6 : ℤ)) = ⊥ ∧
      Module.finrank (ZMod 3)
        (bchCode (ZMod 3) (ternaryLen 6) α
          (delta1 6 + delta3ModFourTwo 6 + 1) (-(delta3ModFourTwo 6 : ℤ))) ≠ 6 := by
  obtain ⟨E, _, _, _, _, _, hcard, α, hα⟩ :=
    exists_field_card_three_pow_and_primitiveRoot 6 (by decide)
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  refine ⟨E, inferInstance, inferInstance, inferInstance, α, hcard, hα, ?_, ?_⟩
  · exact theorem_4_2_literal_bchCode_eq_bot (by decide) (by decide) hα
  · rw [theorem_4_2_literal_bchCode_eq_bot (by decide) (by decide) hα, finrank_bot]
    decide

/-- Complement defining set $\mathbb{Z}/(3^m - 1)\mathbb{Z} \setminus C_{-\delta_3}$ for
$m \equiv 2 \pmod 4$, corresponding to the parity-check polynomial
$h(x) = \prod_{i \in C_{-\delta_3}} (x - \alpha^i)$. -/
def definingSet4_2 (m : ℕ) : Finset (ZMod (ternaryLen m)) :=
  if h : 0 < m then
    let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos h).ne'⟩
    Finset.univ \
      ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m)))
  else ∅

/-- Definitional unfolding of `definingSet4_2` for nonzero $m$. -/
lemma definingSet4_2_def (m : ℕ) [NeZero m] :
    definingSet4_2 m =
      Finset.univ \
        ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m))) := by
  have hm : 0 < m := NeZero.pos m
  dsimp [definingSet4_2]
  rw [dite_eq_left hm]

/-- Decomposition of `definingSet4_2 m` as `bchDefiningSet n 3 (2 * δ₃) (-δ₃) ∪ C_{δ₁} ∪ C_{δ₂}
∪ C_{δ₃}`. -/
theorem definingSet4_2_eq_union {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    definingSet4_2 m =
      bchDefiningSet (ternaryLen m) 3 (2 * delta3ModFourTwo m) (-(delta3ModFourTwo m : ℤ)) ∪
        ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) ∪
        ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) ∪
        ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)) := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have hme : Even m := Nat.even_iff.mpr (by omega)
  have hcop := coprime_three_ternaryLen hm
  have hd3_lt2 := delta3ModFourTwo_lt_delta2Even hm6 hmod
  have hd2_lt1 := delta2Even_lt_delta1 (by omega) hme
  ext x
  simp only [definingSet4_2_def, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    mem_bchDefiningSet_two_mul_neg_iff hm (hd3_lt2.trans hd2_lt1).le]
  constructor
  · intro hnot
    by_cases hx1 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))
    · exact Or.inl (Or.inl (Or.inr hx1))
    · by_cases hx2 : x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))
      · exact Or.inl (Or.inr hx2)
      · by_cases hx3 :
          x ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m))
        · exact Or.inr hx3
        · exact Or.inl (Or.inl (Or.inl (absCosetLeader_lt_delta3ModFourTwo hm6 hmod
            hx1 hx2 hx3 hnot)))
  · rintro (((hlt | hx1) | hx2) | hx3) hx3n
    · rw [absCosetLeader_eq_of_mem hcop hx3n, absCosetLeader_neg_delta3ModFourTwo hm6 hmod] at hlt
      exact lt_irrefl _ hlt
    · have h1 : absCosetLeader (ternaryLen m) 3 x = delta1 m := by
        rw [absCosetLeader_eq_of_mem hcop hx1, absCosetLeader_delta1 hm]
      have h3 : absCosetLeader (ternaryLen m) 3 x = delta3ModFourTwo m := by
        rw [absCosetLeader_eq_of_mem hcop hx3n, absCosetLeader_neg_delta3ModFourTwo hm6 hmod]
      omega
    · have h2 : absCosetLeader (ternaryLen m) 3 x = delta2Even m := by
        rw [absCosetLeader_eq_of_mem hcop hx2, absCosetLeader_delta2Even (by omega) hme]
      have h3 : absCosetLeader (ternaryLen m) 3 x = delta3ModFourTwo m := by
        rw [absCosetLeader_eq_of_mem hcop hx3n, absCosetLeader_neg_delta3ModFourTwo hm6 hmod]
      omega
    · exact Finset.disjoint_left.mp (disjoint_cyclotomicCoset_delta3ModFourTwo hm6 hmod) hx3 hx3n

/-- Weight formula for the trace codewords `cyclicEvalMap n (α ^ δ₃) Tr a` ($a \neq 0$) when
$m \ge 6$ and $m \equiv 2 \pmod 4$. -/
theorem hammingNorm_cyclicEvalMap_delta3ModFourTwo {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 3) E]
    (hcard : Fintype.card E = 3 ^ m) {α : E} (hα : IsPrimitiveRoot α (ternaryLen m))
    {a : E} (ha : a ≠ 0) :
    hammingNorm (TauCeti.cyclicEvalMap (ternaryLen m) (α ^ delta3ModFourTwo m)
        (Algebra.trace (ZMod 3) E) a) =
      if IsSquare a then 2 * (3 ^ m - 3 ^ (m / 2)) / 3
      else 2 * (3 ^ m + 3 ^ (m / 2)) / 3 := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have hme : Even m := Nat.even_iff.mpr (by omega)
  have _ : CharP E 3 := charP_three_of_algebra_zmod_three E
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard_n1 : Fintype.card E = ternaryLen m + 1 := by rw [hcard, ← ternaryLen_add_one m]
  obtain ⟨s, _, hs_cop, hs_eq⟩ := exists_coprime_two_mul_eq_delta3ModFourTwo hm6 hmod
  have hα_d3 : α ^ delta3ModFourTwo m = α ^ (2 * s) :=
    pow_alpha_delta3ModFourTwo_eq_pow_two_mul hm hα hs_eq
  let v := TauCeti.cyclicEvalMap (ternaryLen m) (α ^ delta3ModFourTwo m)
    (Algebra.trace (ZMod 3) E) a
  have h3 := three_mul_hammingNorm_ternary v
  have hinner : ∀ y ∈ ({1, 2} : Finset (ZMod 3)),
      ∑ i : Fin (ternaryLen m), ZMod.stdAddChar (y * v i) =
        quadraticCharC E a * (3 ^ (m / 2) : ℂ) - 1 := by
    intro y hy
    have hy0 : y ≠ 0 := zmod_three_ne_zero_of_mem_pair hy
    have hya : algebraMap (ZMod 3) E y * a ≠ 0 :=
      mul_ne_zero ((map_ne_zero (algebraMap (ZMod 3) E)).mpr hy0) ha
    have hstep : ∑ i : Fin (ternaryLen m), ZMod.stdAddChar (y * v i) =
        ∑ i : Fin (ternaryLen m), FiniteField.traceAddChar 3 E
          ((algebraMap (ZMod 3) E y * a) * (α ^ (2 * s)) ^ i.val) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv : v i = Algebra.trace (ZMod 3) E (a * (α ^ delta3ModFourTwo m) ^ i.val) :=
        TauCeti.cyclicEvalMap_apply _ _ _ _ _
      rw [hv, hα_d3, stdAddChar_mul_trace_eq_traceAddChar E y, mul_assoc]
    rw [hstep, sum_fin_pow_two_mul_eq_sum_units_sq hcard_n1 hα hs_cop
      (fun x ↦ FiniteField.traceAddChar 3 E ((algebraMap (ZMod 3) E y * a) * x)),
      sum_traceAddChar_mul_sq_units hmod hcard hya, map_mul,
      quadraticCharC_algebraMap_zmod_three_of_even hme hcard hy0, one_mul]
  have hsum_y : ∑ y ∈ ({1, 2} : Finset (ZMod 3)),
      ∑ i : Fin (ternaryLen m), ZMod.stdAddChar (y * v i) =
      2 * (quadraticCharC E a * (3 ^ (m / 2) : ℂ) - 1) := by
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_pair_one_two_zmod_three]
    norm_num
  rw [hsum_y] at h3
  have hdvd := three_dvd_three_pow_sub_half hm6
  have hlt := three_pow_half_lt_three_pow hm6
  have hn_cast : (ternaryLen m : ℂ) + 1 = (3 : ℂ) ^ m := by
    have := congrArg (Nat.cast (R := ℂ)) (ternaryLen_add_one m)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using this
  by_cases hsq : IsSquare a
  · rw [ite_eq_left hsq]
    have hη : quadraticCharC E a = 1 := by
      rw [quadraticCharC_apply, (quadraticChar_one_iff_isSquare ha).mpr hsq, Int.cast_one]
    rw [hη, one_mul] at h3
    have hmul3 : 3 * (2 * (3 ^ m - 3 ^ (m / 2)) / 3) = 2 * (3 ^ m - 3 ^ (m / 2)) :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right hdvd.1 2)
    have hcast : (3 : ℂ) * ((2 * (3 ^ m - 3 ^ (m / 2)) / 3 : ℕ) : ℂ) =
        2 * (ternaryLen m : ℂ) - 2 * ((3 ^ (m / 2) : ℂ) - 1) := by
      have hm_c : ((3 * (2 * (3 ^ m - 3 ^ (m / 2)) / 3) : ℕ) : ℂ) =
          ((2 * (3 ^ m - 3 ^ (m / 2)) : ℕ) : ℂ) := by rw [hmul3]
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hm_c
      rw [hm_c, ← hn_cast]; ring
    rw [← hcast] at h3
    exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h3)
  · rw [ite_eq_right hsq]
    have hη : quadraticCharC E a = -1 := by
      rw [quadraticCharC_apply, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      norm_num
    rw [hη] at h3
    have hmul3 : 3 * (2 * (3 ^ m + 3 ^ (m / 2)) / 3) = 2 * (3 ^ m + 3 ^ (m / 2)) :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right hdvd.2 2)
    have hcast : (3 : ℂ) * ((2 * (3 ^ m + 3 ^ (m / 2)) / 3 : ℕ) : ℂ) =
        2 * (ternaryLen m : ℂ) - 2 * (-1 * (3 ^ (m / 2) : ℂ) - 1) := by
      have hm_c : ((3 * (2 * (3 ^ m + 3 ^ (m / 2)) / 3) : ℕ) : ℂ) =
          ((2 * (3 ^ m + 3 ^ (m / 2)) : ℕ) : ℂ) := by rw [hmul3]
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hm_c
      rw [hm_c, ← hn_cast]; ring
    rw [← hcast] at h3
    exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h3)

/-- For $m \ge 6$ with $m \equiv 2 \pmod 4$, $|E| = 3^m$, and a primitive $(3^m - 1)$-th root of
unity $\alpha \in E$, the cyclic code $C$ with defining set `definingSet4_2 m` equals the trace
evaluation code $\{(\mathrm{Tr}_{E/\mathbb{F}_3}(a \alpha^{\delta_3 i}))_{i=0}^{n-1} : a \in E\}$
and is a two-weight $[3^m - 1, m, \frac{2}{3}(3^m - 3^{m/2})]$ ternary code with nonzero weights
$\frac{2}{3}(3^m \mp 3^{m/2})$, each of frequency $(3^m - 1)/2$. -/
theorem theorem_4_2 {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod 3) E] (hcard : Fintype.card E = 3 ^ m) {α : E}
    (hα : IsPrimitiveRoot α (ternaryLen m)) :
    let C := TauCeti.cyclicCodeOfGenPoly (ternaryLen m)
      (genPolyOfDefiningSet (ZMod 3) α (definingSet4_2 m))
    let w₁ := 2 * (3 ^ m - 3 ^ (m / 2)) / 3
    let w₂ := 2 * (3 ^ m + 3 ^ (m / 2)) / 3
    C = TauCeti.cyclicEvalCode (ternaryLen m) (α ^ delta3ModFourTwo m)
        (Algebra.trace (ZMod 3) E) ∧
      Module.finrank (ZMod 3) C = m ∧
      (∀ a : E, a ≠ 0 →
        hammingNorm (TauCeti.cyclicEvalMap (ternaryLen m) (α ^ delta3ModFourTwo m)
          (Algebra.trace (ZMod 3) E) a) = if IsSquare a then w₁ else w₂) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist = w₁ ∧
      (∀ w : ℕ, (C : Set (Fin (ternaryLen m) → ZMod 3)).weightDistribution w =
        if w = 0 then 1 else if w = w₁ then (3 ^ m - 1) / 2
        else if w = w₂ then (3 ^ m - 1) / 2 else 0) ∧
      (C : Set (Fin (ternaryLen m) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial w₁ (((3 ^ m - 1) / 2 : ℕ) : ℤ) +
          Polynomial.monomial w₂ (((3 ^ m - 1) / 2 : ℕ) : ℤ) := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have hme : Even m := Nat.even_iff.mpr (by omega)
  have _ : CharP E 3 := charP_three_of_algebra_zmod_three E
  have _ : FiniteDimensional (ZMod 3) E := Module.Finite.of_finite
  have hcop : (Fintype.card (ZMod 3)).Coprime (ternaryLen m) := by
    rw [ZMod.card 3]; exact coprime_three_ternaryLen hm
  have hd3_lt_n : delta3ModFourTwo m < ternaryLen m :=
    (delta3ModFourTwo_lt_delta2Even hm6 hmod).trans
      ((delta2Even_lt_delta1 (by omega) hme).trans (delta1_lt_ternaryLen hm))
  let C := TauCeti.cyclicCodeOfGenPoly (ternaryLen m)
    (genPolyOfDefiningSet (ZMod 3) α (definingSet4_2 m))
  let w₁ := 2 * (3 ^ m - 3 ^ (m / 2)) / 3
  let w₂ := 2 * (3 ^ m + 3 ^ (m / 2)) / 3
  have hC_eq : C = TauCeti.cyclicEvalCode (ternaryLen m) (α ^ delta3ModFourTwo m)
      (Algebra.trace (ZMod 3) E) := by
    have htr := cyclicEvalCode_trace_eq_genPolyOfDefiningSet_compl (ZMod 3) hcop hα
      (delta3ModFourTwo m : ZMod (ternaryLen m))
    rw [ZMod.val_natCast_of_lt hd3_lt_n, ZMod.card 3, ← definingSet4_2_def m] at htr
    exact htr.symm
  have hclosed : IsCosetClosed (ternaryLen m) (Fintype.card (ZMod 3)) (definingSet4_2 m) := by
    rw [definingSet4_2_def, ZMod.card 3]
    exact (isCosetClosed_univ _ _).sdiff (coprime_three_ternaryLen hm)
      (isCosetClosed_cyclotomicCoset _)
  have hm_le_n : m ≤ ternaryLen m := by
    have hlt : m < 3 ^ m := m.lt_pow_self (by decide : 1 < 3)
    rw [ternaryLen_def]; omega
  have hdim : Module.finrank (ZMod 3) C = m := by
    dsimp [C]
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfDefiningSet (ZMod 3) hcop hα hclosed,
      definingSet4_2_def, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      card_cyclotomicCoset_neg_delta3ModFourTwo hm6 hmod]
    omega
  have hwt : ∀ a : E, a ≠ 0 →
      hammingNorm (TauCeti.cyclicEvalMap (ternaryLen m) (α ^ delta3ModFourTwo m)
        (Algebra.trace (ZMod 3) E) a) = if IsSquare a then w₁ else w₂ :=
    fun a ha ↦ hammingNorm_cyclicEvalMap_delta3ModFourTwo hm6 hmod hcard hα ha
  have hdvd := three_dvd_three_pow_sub_half hm6
  have h3w1 : 3 * w₁ = 2 * (3 ^ m - 3 ^ (m / 2)) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right hdvd.1 2)
  have h3w2 : 3 * w₂ = 2 * (3 ^ m + 3 ^ (m / 2)) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right hdvd.2 2)
  have h3h_pos : 3 ^ 3 ≤ 3 ^ (m / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3m_eq : 3 ^ m = 3 ^ (m / 2) * 3 ^ (m / 2) := by
    rw [← pow_add, show m / 2 + m / 2 = m by omega]
  have hw1_pos : 0 < w₁ := by
    have : 27 * 3 ^ (m / 2) ≤ 3 ^ (m / 2) * 3 ^ (m / 2) :=
      Nat.mul_le_mul_right (3 ^ (m / 2)) h3h_pos
    omega
  have hw1_lt_w2 : w₁ < w₂ := by omega
  have hw2_le_n : w₂ ≤ ternaryLen m := by
    have : 27 * 3 ^ (m / 2) ≤ 3 ^ (m / 2) * 3 ^ (m / 2) :=
      Nat.mul_le_mul_right (3 ^ (m / 2)) h3h_pos
    rw [ternaryLen_def]; omega
  let f := TauCeti.cyclicEvalMap (ternaryLen m) (α ^ delta3ModFourTwo m) (Algebra.trace (ZMod 3) E)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha0
    by_contra hne
    have hw := hwt a hne
    change hammingNorm (f a) = _ at hw
    rw [ha0, hammingNorm_zero] at hw
    split_ifs at hw <;> omega
  have hf_range : Set.range f = (C : Set (Fin (ternaryLen m) → ZMod 3)) := by
    rw [hC_eq, TauCeti.cyclicEvalCode_def]
    rfl
  have hC_ne_bot : C.toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hbot' : C = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [hbot', finrank_bot] at hdim
    omega
  have hmin : (C : Set (Fin (ternaryLen m) → ZMod 3)).hammingMinDist = w₁ := by
    apply le_antisymm
    · have h1_mem : f 1 ∈ (C : Set (Fin (ternaryLen m) → ZMod 3)) := by
        rw [← hf_range]; exact ⟨1, rfl⟩
      have h1_ne : f 1 ≠ 0 := fun h0 ↦ one_ne_zero (hf_inj (by rw [h0, map_zero]))
      have hle := Set.hammingMinDist_le_hammingNorm (C := (C : Set (Fin (ternaryLen m) → ZMod 3)))
        C.zero_mem h1_mem h1_ne
      have hw1_eq : hammingNorm (f 1) = w₁ := by
        simpa [IsSquare.one] using hwt 1 one_ne_zero
      rwa [hw1_eq] at hle
    · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_ne_bot]
      intro x hxC hx0
      have hmem : x ∈ Set.range f := by rw [hf_range]; exact hxC
      rcases hmem with ⟨a, rfl⟩
      have ha0 : a ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
      have hwa := hwt a ha0
      change hammingNorm (f a) = _ at hwa
      rw [hwa]
      split_ifs <;> omega
  have hcard_sq : #{a : E | a ≠ 0 ∧ IsSquare a} = (3 ^ m - 1) / 2 := by
    rw [← card_isSquare_units_eq_half hcard]
    refine Finset.card_bij (fun a ha ↦ Units.mk0 a (Finset.mem_filter.mp ha).2.1)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun u hu ↦ ⟨(u : E), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero,
        (Finset.mem_filter.mp hu).2⟩, Units.ext rfl⟩)
  have hcard_nsq : #{a : E | a ≠ 0 ∧ ¬ IsSquare a} = (3 ^ m - 1) / 2 := by
    rw [← card_not_isSquare_units_eq_half hcard]
    refine Finset.card_bij (fun a ha ↦ Units.mk0 a (Finset.mem_filter.mp ha).2.1)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun u hu ↦ ⟨(u : E), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero,
        (Finset.mem_filter.mp hu).2⟩, Units.ext rfl⟩)
  have hdist : ∀ w : ℕ, (C : Set (Fin (ternaryLen m) → ZMod 3)).weightDistribution w =
      if w = 0 then 1 else if w = w₁ then (3 ^ m - 1) / 2
      else if w = w₂ then (3 ^ m - 1) / 2 else 0 := by
    intro w
    rw [weightDistribution_eq_card_filter_of_range hf_inj hf_range w]
    by_cases hw0 : w = 0
    · subst hw0
      rw [ite_eq_left rfl]
      have hflt : Finset.univ.filter (fun a : E ↦ hammingNorm (f a) = 0) = {0} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          hammingNorm_eq_zero]
        exact ⟨fun h ↦ hf_inj (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩
      rw [hflt, Finset.card_singleton]
    · rw [ite_eq_right hw0]
      by_cases hww1 : w = w₁
      · subst hww1
        rw [ite_eq_left rfl]
        have hflt : Finset.univ.filter (fun a : E ↦ hammingNorm (f a) = w₁) =
            Finset.univ.filter (fun a : E ↦ a ≠ 0 ∧ IsSquare a) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            have ha0 : a ≠ 0 := by
              rintro rfl; rw [map_zero, hammingNorm_zero] at h; omega
            refine ⟨ha0, ?_⟩
            have hwa := hwt a ha0
            change hammingNorm (f a) = _ at hwa
            rw [h] at hwa
            by_contra hnsq
            rw [ite_eq_right hnsq] at hwa; omega
          · rintro ⟨ha0, hsq⟩
            have hwa := hwt a ha0
            change hammingNorm (f a) = _ at hwa
            rwa [ite_eq_left hsq] at hwa
        rw [hflt, hcard_sq]
      · rw [ite_eq_right hww1]
        by_cases hww2 : w = w₂
        · subst hww2
          rw [ite_eq_left rfl]
          have hflt : Finset.univ.filter (fun a : E ↦ hammingNorm (f a) = w₂) =
              Finset.univ.filter (fun a : E ↦ a ≠ 0 ∧ ¬ IsSquare a) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h
              have ha0 : a ≠ 0 := by
                rintro rfl; rw [map_zero, hammingNorm_zero] at h; omega
              refine ⟨ha0, ?_⟩
              have hwa := hwt a ha0
              change hammingNorm (f a) = _ at hwa
              rw [h] at hwa
              intro hsq
              rw [ite_eq_left hsq] at hwa; omega
            · rintro ⟨ha0, hnsq⟩
              have hwa := hwt a ha0
              change hammingNorm (f a) = _ at hwa
              rwa [ite_eq_right hnsq] at hwa
          rw [hflt, hcard_nsq]
        · rw [ite_eq_right hww2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a _
          by_cases ha0 : a = 0
          · rw [ha0, map_zero, hammingNorm_zero]; exact Ne.symm hw0
          · have hwa := hwt a ha0
            change hammingNorm (f a) = _ at hwa
            rw [hwa]
            split_ifs
            · exact Ne.symm hww1
            · exact Ne.symm hww2
  have hpoly : (C : Set (Fin (ternaryLen m) → ZMod 3)).weightPolynomial =
      1 + Polynomial.monomial w₁ (((3 ^ m - 1) / 2 : ℕ) : ℤ) +
        Polynomial.monomial w₂ (((3 ^ m - 1) / 2 : ℕ) : ℤ) := by
    rw [weightPolynomial_eq_sum_of_support (C : Set (Fin (ternaryLen m) → ZMod 3))
      ({0, w₁, w₂} : Finset ℕ)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> omega)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [hdist w, ite_eq_right hw.1, ite_eq_right hw.2.1, ite_eq_right hw.2.2])]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair hw1_lt_w2.ne,
      hdist 0, ite_eq_left rfl,
      hdist w₁, ite_eq_right hw1_pos.ne', ite_eq_left rfl,
      hdist w₂, ite_eq_right (by omega : w₂ ≠ 0), ite_eq_right hw1_lt_w2.ne', ite_eq_left rfl,
      Nat.cast_one, Polynomial.monomial_zero_left, C_1, add_assoc]
  exact ⟨hC_eq, hdim, hwt, hmin, hdist, hpoly⟩

/-- At $m = 6$ ($n = 3^6 - 1 = 728$), the cyclic code with defining set `definingSet4_2 6` has
parameters $[728, 6, 468]$ and weight enumerator $1 + 364 z^{468} + 364 z^{504}$. -/
theorem example_2 {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 3) E]
    (hcard : Fintype.card E = 3 ^ 6) {α : E} (hα : IsPrimitiveRoot α (ternaryLen 6)) :
    let C := TauCeti.cyclicCodeOfGenPoly (ternaryLen 6)
      (genPolyOfDefiningSet (ZMod 3) α (definingSet4_2 6))
    ternaryLen 6 = 728 ∧
      Module.finrank (ZMod 3) C = 6 ∧
      (C : Set (Fin (ternaryLen 6) → ZMod 3)).hammingMinDist = 468 ∧
      (C : Set (Fin (ternaryLen 6) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial 468 364 + Polynomial.monomial 504 364 := by
  classical
  obtain ⟨_, hdim, _, hmin, _, hpoly⟩ :=
    theorem_4_2 (m := 6) (by decide) (by decide) hcard hα
  refine ⟨by rw [ternaryLen_def]; decide, hdim, ?_, ?_⟩
  · simpa using hmin
  · simpa using hpoly

/-- Non-vacuous finite-field witness at $m = 6$ ($n = 728$) for `definingSet4_2 6`. -/
theorem exists_example_2 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (α : E),
      Fintype.card E = 3 ^ 6 ∧ IsPrimitiveRoot α (ternaryLen 6) ∧
      ternaryLen 6 = 728 ∧
      (TauCeti.cyclicCodeOfGenPoly (ternaryLen 6)
        (genPolyOfDefiningSet (ZMod 3) α (definingSet4_2 6)) :
          Set (Fin (ternaryLen 6) → ZMod 3)).weightPolynomial =
        1 + Polynomial.monomial 468 364 + Polynomial.monomial 504 364 := by
  obtain ⟨E, _, _, _, _, _, hcard, α, hα⟩ :=
    exists_field_card_three_pow_and_primitiveRoot 6 (by decide)
  obtain ⟨hlen, _, _, hpoly⟩ := example_2 hcard hα
  exact ⟨E, inferInstance, inferInstance, inferInstance, α, hcard, hα, hlen, hpoly⟩

end Theorem42

end Papers.arxiv_2104_04193

