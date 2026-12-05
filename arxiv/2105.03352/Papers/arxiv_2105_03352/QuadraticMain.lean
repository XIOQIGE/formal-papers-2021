module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Maila Brucal-Hallare, Eva G. Goedhart,
Ryan Max Riley, Vaishavi Sharma, and Bianca Thompson, "Solving Quadratic and Cubic Diophantine
Equations using 2-adic Valuation Trees", arXiv:2105.03352 (v1), https://arxiv.org/abs/2105.03352.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumberTheory.Padics.PolynomialValuationTree
public import Papers.arxiv_2105_03352.Defs

import Mathlib.Tactic.Positivity

/-!
# Quadratic Diophantine Classification via $2$-adic Valuation Trees

Complete unconditional formalization of the dyadic quadratic valuation-tree classification and
the main quadratic Diophantine theorem from Maila Brucal-Hallare, Eva G. Goedhart, Ryan Max Riley,
Vaishavi Sharma, and Bianca Thompson, *Solving Quadratic and Cubic Diophantine Equations using
2-adic Valuation Trees* (`arXiv:2105.03352v1`).

For a fixed positive integer $D > 0$, we establish the exact $2$-adic valuation behavior of
$x \mapsto x^2 + D$ across all four parameter families in $\mathbb{Z}^+$, prove unconditionally
the cited characterization of infinite versus finite $2$-adic valuation trees (`Almodovar et al.`
and `Boultinghouse--Long--Kozhushkina--Trulen`), and deduce all parts of the main quadratic
theorem on $x^2 + D = 2^c y$ with $2 \nmid y$.

## Main declarations

- **Dyadic Hensel lifting and exact solvability for $D = 2^{2k}(8j + 7)$**:
  - `Papers.arxiv_2105_03352.exists_odd_pos_padicValInt_sq_add_eight_mul_add_seven`: for every
    $j \in \mathbb{N}$ and $r \ge 3$, there exists a positive odd $z \in \mathbb{Z}$ with
    $\nu_2(z^2 + (8j + 7)) = r$.
  - `Papers.arxiv_2105_03352.exists_isQuadTwoPowSol_two_pow_even_mul_eight_add_seven_iff`:
    exact solvability criterion for $x^2 + 2^{2k}(8j + 7) = 2^c y$ ($2 \nmid y$), namely
    $c = 2\ell$ with $\ell \le k$ or $c \ge 2k + 3$.
  - `Papers.arxiv_2105_03352.not_exists_isQuadTwoPowSol_one_of_isInfiniteQuadParam`:
    unsolvability at $c = 1$ for every $D = 2^{2k}(8j + 7)$.
- **Uniformly bounded valuations for the complementary positive families**:
  - `Papers.arxiv_2105_03352.padicValInt_sq_add_two_pow_odd_mul_odd_le`:
    $\nu_2(x^2 + 2^{2k + 1}(2j + 1)) \le 2k + 1$.
  - `Papers.arxiv_2105_03352.padicValInt_sq_add_two_pow_even_mul_four_add_one_le`:
    $\nu_2(x^2 + 2^{2k}(4j + 1)) \le 2k + 1$.
  - `Papers.arxiv_2105_03352.padicValInt_sq_add_two_pow_even_mul_eight_add_three_le`:
    $\nu_2(x^2 + 2^{2k}(8j + 3)) \le 2k + 2$.
  - `Papers.arxiv_2105_03352.exists_padicValInt_sq_add_le_of_not_isInfiniteQuadParam`: uniform
    upper bound on $\nu_2(x^2 + D)$ whenever $D > 0$ is not of the form $2^{2k}(8j + 7)$.
- **Quadratic $2$-adic valuation-tree classification**:
  - `Papers.arxiv_2105_03352.infinite_quadValuationTree_iff_isInfiniteQuadParam`: for $D > 0$,
    `Padic.totalIntTreeVertices (fun x ↦ x ^ 2 + D) 2` is infinite if and only if
    `IsInfiniteQuadParam D`.
  - `Papers.arxiv_2105_03352.finite_quadValuationTree_iff_not_isInfiniteQuadParam`:
    dual finiteness characterization of `Padic.totalIntTreeVertices (fun x ↦ x ^ 2 + D) 2`
    for $D > 0$.
- **Main quadratic Diophantine classification**:
  - `Papers.arxiv_2105_03352.finite_quadSolExponents_of_not_isInfiniteQuadParam`,
    `Papers.arxiv_2105_03352.quadMain_part_a`, `Papers.arxiv_2105_03352.quadMain_part_a_pos`,
    `Papers.arxiv_2105_03352.quadMain_part_a_int`: finiteness of solvable exponents and
    infinitude of unsolvable exponents (over $\mathbb{N}$, positive integers $x, y > 0$, and
    $c \in \mathbb{Z}$) when $D \ne 2^{2k}(8j + 7)$.
  - `Papers.arxiv_2105_03352.quadMain_part_b`, `Papers.arxiv_2105_03352.quadMain_part_b_pos`,
    `Papers.arxiv_2105_03352.quadMain_part_b_ne_zero`,
    `Papers.arxiv_2105_03352.quadMain_part_b_eight_mul_add_seven`: cofinite solvability (in
    general integers, positive integers, and nontrivial $x \ne 0$ integers) when
    $D = 2^{2k}(8j + 7)$ and the exact excluded set $\{1, 2\}$ when $D = 8j + 7$.
- **Intended-domain witnesses and Appendix Table 2**:
  - `Papers.arxiv_2105_03352.quadMain_witness_twenty_eight`,
    `Papers.arxiv_2105_03352.quadMain_witness_fifteen`,
    `Papers.arxiv_2105_03352.quadMain_witness_twelve`: concrete verifications at $D = 28$
    ($k = 1, j = 0$), $D = 15$ ($k = 0, j = 1$), and $D = 12$ ($2^{2 \cdot 1}(8 \cdot 0 + 3)$).
  - `Papers.arxiv_2105_03352.table_deg2_sample_solutions`: verification of all $28$ rows of
    Appendix Table 2.

## Source correspondence

- Section 1 (`arXiv:2105.03352v1`), Theorem 1.1 (``):
  - Part (a): `Papers.arxiv_2105_03352.finite_quadSolExponents_of_not_isInfiniteQuadParam`,
    `Papers.arxiv_2105_03352.quadMain_part_a`, `Papers.arxiv_2105_03352.quadMain_part_a_pos`,
    `Papers.arxiv_2105_03352.quadMain_part_a_int`.
  - Part (b): `Papers.arxiv_2105_03352.quadMain_part_b`,
    `Papers.arxiv_2105_03352.quadMain_part_b_pos`,
    `Papers.arxiv_2105_03352.quadMain_part_b_ne_zero`,
    `Papers.arxiv_2105_03352.quadMain_part_b_eight_mul_add_seven`.
- Section 3 (`arXiv:2105.03352v1`, ``):
  - Unconditional proof of the dyadic valuation-tree dichotomy and valuation range for $x^2 + D$:
    `Papers.arxiv_2105_03352.exists_odd_pos_padicValInt_sq_add_eight_mul_add_seven`,
    `Papers.arxiv_2105_03352.exists_isQuadTwoPowSol_two_pow_even_mul_eight_add_seven_iff`,
    `Papers.arxiv_2105_03352.not_exists_isQuadTwoPowSol_one_of_isInfiniteQuadParam`,
    `Papers.arxiv_2105_03352.padicValInt_sq_add_two_pow_odd_mul_odd_le`,
    `Papers.arxiv_2105_03352.padicValInt_sq_add_two_pow_even_mul_four_add_one_le`,
    `Papers.arxiv_2105_03352.padicValInt_sq_add_two_pow_even_mul_eight_add_three_le`,
    `Papers.arxiv_2105_03352.exists_padicValInt_sq_add_le_of_not_isInfiniteQuadParam`,
    `Papers.arxiv_2105_03352.infinite_quadValuationTree_iff_isInfiniteQuadParam`,
    `Papers.arxiv_2105_03352.finite_quadValuationTree_iff_not_isInfiniteQuadParam`.
- Appendix A (`arXiv:2105.03352v1`, ``, Table 2 ``):
  - Concrete $D = 12$, infinite-family $D = 15, 28$ witnesses, and all $28$ rows of Table 2:
    `Papers.arxiv_2105_03352.quadMain_witness_twenty_eight`,
    `Papers.arxiv_2105_03352.quadMain_witness_fifteen`,
    `Papers.arxiv_2105_03352.quadMain_witness_twelve`,
    `Papers.arxiv_2105_03352.table_deg2_sample_solutions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_03352

/-! ### Hensel lifting and exact solvability for $D = 2^{2k}(8j + 7)$ -/

private lemma exists_odd_pos_two_pow_dvd_sq_add_eight_mul_add_seven (j : ℕ) {r : ℕ}
    (hr : 3 ≤ r) :
    ∃ w : ℤ, 0 < w ∧ Odd w ∧ (2 : ℤ) ^ r ∣ w ^ 2 + (8 * (j : ℤ) + 7) := by
  induction r, hr using Nat.le_induction with
  | base =>
    exact ⟨1, by decide, ⟨0, by decide⟩, ⟨(j : ℤ) + 1, by ring⟩⟩
  | succ r hr ih =>
    rcases ih with ⟨w, hw_pos, ⟨n, hn⟩, q, hq⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨w, hw_pos, ⟨n, hn⟩, k, by rw [hq, pow_succ]; ring⟩
    · refine ⟨w + (2 : ℤ) ^ (m + 2), ?_, ?_, k + n + 1 + (2 : ℤ) ^ m, ?_⟩
      · have hpow : 0 < (2 : ℤ) ^ (m + 2) := by positivity
        linarith
      · refine ⟨n + 2 * (2 : ℤ) ^ m, ?_⟩
        have hp2 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        rw [hn, hp2]
        ring
      · have hp2 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        have hp3 : (2 : ℤ) ^ (m + 3) = 8 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        have hp4 : (2 : ℤ) ^ (m + 3 + 1) = 16 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        calc
          (w + (2 : ℤ) ^ (m + 2)) ^ 2 + (8 * (j : ℤ) + 7)
              = (w ^ 2 + (8 * (j : ℤ) + 7)) + 2 * w * (2 : ℤ) ^ (m + 2) +
                  ((2 : ℤ) ^ (m + 2)) ^ 2 := by ring
          _ = 8 * (2 : ℤ) ^ m * (2 * k + 1) + 2 * (2 * n + 1) * (4 * (2 : ℤ) ^ m) +
                (4 * (2 : ℤ) ^ m) ^ 2 := by
              rw [hq, hp2, hp3]
              nth_rw 1 [hn]
          _ = (2 : ℤ) ^ (m + 3 + 1) * (k + n + 1 + (2 : ℤ) ^ m) := by
              rw [hp4]
              ring

/-- For every $j \in \mathbb{N}$ and every integer exponent $r \ge 3$, there exists a strictly
positive odd integer $z$ such that $\nu_2(z^2 + (8j + 7)) = r$. -/
theorem exists_odd_pos_padicValInt_sq_add_eight_mul_add_seven (j : ℕ) {r : ℕ} (hr : 3 ≤ r) :
    ∃ z : ℤ, 0 < z ∧ Odd z ∧ padicValInt 2 (z ^ 2 + (8 * (j : ℤ) + 7)) = r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨w, hw_pos, ⟨n, hn⟩, q, hq⟩ :=
    exists_odd_pos_two_pow_dvd_sq_add_eight_mul_add_seven j (show 3 ≤ m + 3 + 1 by omega)
  let z : ℤ := w + (2 : ℤ) ^ (m + 2)
  let y : ℤ := 2 * q + w + 2 * (2 : ℤ) ^ m
  have hp2 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; ring
  have hp3 : (2 : ℤ) ^ (m + 3) = 8 * (2 : ℤ) ^ m := by rw [pow_add]; ring
  have hp4 : (2 : ℤ) ^ (m + 3 + 1) = 16 * (2 : ℤ) ^ m := by rw [pow_add]; ring
  have hz_pos : 0 < z := by
    have hpow : 0 < (2 : ℤ) ^ (m + 2) := by positivity
    dsimp only [z]
    linarith
  have hz_odd : Odd z := ⟨n + 2 * (2 : ℤ) ^ m, by dsimp only [z]; rw [hn, hp2]; ring⟩
  have hy_not_dvd : ¬ ((2 : ℤ) ∣ y) := by
    have hy_eq : y = 2 * (q + n + (2 : ℤ) ^ m) + 1 := by dsimp only [y]; rw [hn]; ring
    omega
  have heq : z ^ 2 + (8 * (j : ℤ) + 7) = (2 : ℤ) ^ (m + 3) * y := by
    calc
      z ^ 2 + (8 * (j : ℤ) + 7)
          = (w ^ 2 + (8 * (j : ℤ) + 7)) + 2 * w * (2 : ℤ) ^ (m + 2) +
              ((2 : ℤ) ^ (m + 2)) ^ 2 := by dsimp only [z]; ring
      _ = 16 * (2 : ℤ) ^ m * q + 2 * w * (4 * (2 : ℤ) ^ m) + (4 * (2 : ℤ) ^ m) ^ 2 := by
          rw [hq, hp2, hp4]
      _ = (2 : ℤ) ^ (m + 3) * y := by
          dsimp only [y]
          rw [hp3]
          ring
  have hsol : IsQuadTwoPowSol (8 * (j : ℤ) + 7) z y (m + 3) :=
    isQuadTwoPowSol_iff.mpr ⟨hy_not_dvd, heq⟩
  exact ⟨z, hz_pos, hz_odd, (isQuadTwoPowSol_iff_padicValInt.mp hsol).2.1⟩

private lemma mem_solExponents_of_isQuadTwoPowSol_two_pow_even_mul_eight_add_seven :
    ∀ (k j c : ℕ) {x y : ℤ},
      IsQuadTwoPowSol ((2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)) x y c →
        (∃ ℓ ≤ k, c = 2 * ℓ) ∨ 2 * k + 3 ≤ c
  | 0, j, c, x, y, hsol => by
    rcases isQuadTwoPowSol_iff.mp hsol with ⟨hy, heq⟩
    simp only [Nat.mul_zero, pow_zero, one_mul] at heq
    rcases Int.even_or_odd x with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rcases c with _ | c'
      · exact Or.inl ⟨0, le_rfl, rfl⟩
      · exfalso
        have hpow : (2 : ℤ) ^ (c' + 1) * y = 2 * ((2 : ℤ) ^ c' * y) := by rw [pow_succ]; ring
        have hlhs : (n + n) ^ 2 + (8 * (j : ℤ) + 7) = 2 * (2 * n ^ 2 + 4 * (j : ℤ) + 3) + 1 := by
          ring
        rw [hlhs, hpow] at heq
        omega
    · have hdvd8 : (8 : ℤ) ∣ (2 * n + 1) ^ 2 + (8 * (j : ℤ) + 7) := by
        rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨2 * m ^ 2 + m + (j : ℤ) + 1, by ring⟩
        · exact ⟨2 * m ^ 2 + 3 * m + (j : ℤ) + 2, by ring⟩
      obtain ⟨q, hq⟩ := hdvd8
      rw [hq] at heq
      rcases c with _ | _ | _ | c'
      · norm_num at heq
        exact False.elim (hy ⟨4 * q, by linarith⟩)
      · norm_num at heq
        exact False.elim (hy ⟨2 * q, by linarith⟩)
      · norm_num at heq
        exact False.elim (hy ⟨q, by linarith⟩)
      · exact Or.inr (by omega)
  | k + 1, j, c, x, y, hsol => by
    rcases isQuadTwoPowSol_iff.mp hsol with ⟨hy, heq⟩
    have hD : (2 : ℤ) ^ (2 * (k + 1)) * (8 * (j : ℤ) + 7) =
        4 * ((2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)) := by
      rw [Nat.mul_succ, pow_add]; ring
    rw [hD] at heq
    rcases Int.even_or_odd x with ⟨x', rfl⟩ | ⟨n, rfl⟩
    · have hlhs : (x' + x') ^ 2 + 4 * ((2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)) =
          4 * (x' ^ 2 + (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)) := by ring
      rw [hlhs] at heq
      rcases c with _ | _ | c'
      · norm_num at heq
        exact False.elim (hy ⟨2 * (x' ^ 2 + (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)), by linarith⟩)
      · norm_num at heq
        exact False.elim (hy ⟨x' ^ 2 + (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7), by linarith⟩)
      · have heq' : x' ^ 2 + (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7) = (2 : ℤ) ^ c' * y := by
          have hrhs : (2 : ℤ) ^ (c' + 2) * y = 4 * ((2 : ℤ) ^ c' * y) := by rw [pow_add]; ring
          rw [hrhs] at heq
          linarith
        rcases mem_solExponents_of_isQuadTwoPowSol_two_pow_even_mul_eight_add_seven k j c'
            (isQuadTwoPowSol_iff.mpr ⟨hy, heq'⟩) with ⟨ℓ, hℓ, rfl⟩ | hge
        · exact Or.inl ⟨ℓ + 1, Nat.succ_le_succ hℓ, by omega⟩
        · exact Or.inr (by omega)
    · rcases c with _ | c'
      · exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
      · exfalso
        have hlhs : (2 * n + 1) ^ 2 + 4 * ((2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)) =
            2 * (2 * n ^ 2 + 2 * n + 2 * ((2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7))) + 1 := by ring
        have hrhs : (2 : ℤ) ^ (c' + 1) * y = 2 * ((2 : ℤ) ^ c' * y) := by rw [pow_succ]; ring
        rw [hlhs, hrhs] at heq
        omega

/-- For any $k, j, c \in \mathbb{N}$, the equation $x^2 + 2^{2k}(8j + 7) = 2^c y$ has an integer
solution $(x, y)$ with $2 \nmid y$ if and only if either $c = 2\ell$ for some $\ell \le k$ or
$c \ge 2k + 3$. -/
theorem exists_isQuadTwoPowSol_two_pow_even_mul_eight_add_seven_iff (k j c : ℕ) :
    (∃ x y : ℤ, IsQuadTwoPowSol ((2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)) x y c) ↔
      (∃ ℓ ≤ k, c = 2 * ℓ) ∨ 2 * k + 3 ≤ c := by
  constructor
  · rintro ⟨x, y, hsol⟩
    exact mem_solExponents_of_isQuadTwoPowSol_two_pow_even_mul_eight_add_seven k j c hsol
  · rintro (⟨ℓ, hℓ, rfl⟩ | hge)
    · rcases eq_or_lt_of_le hℓ with rfl | hlt
      · refine ⟨0, 8 * (j : ℤ) + 7, isQuadTwoPowSol_iff.mpr ⟨by omega, by ring⟩⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        let y : ℤ := 1 + (2 : ℤ) ^ (2 * d + 2) * (8 * (j : ℤ) + 7)
        have hy : ¬ ((2 : ℤ) ∣ y) := by
          have hp : (2 : ℤ) ^ (2 * d + 2) = 4 * (2 : ℤ) ^ (2 * d) := by rw [pow_add]; ring
          have hy_eq : y = 2 * (2 * (2 : ℤ) ^ (2 * d) * (8 * (j : ℤ) + 7)) + 1 := by
            dsimp only [y]
            rw [hp]
            ring
          omega
        refine ⟨(2 : ℤ) ^ ℓ, y, isQuadTwoPowSol_iff.mpr ⟨hy, ?_⟩⟩
        have hexp : 2 * (ℓ + d + 1) = 2 * ℓ + (2 * d + 2) := by omega
        dsimp only [y]
        rw [hexp, pow_add, ← pow_mul, mul_comm ℓ 2]
        ring
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
      obtain ⟨z, _, _, hval⟩ :=
        exists_odd_pos_padicValInt_sq_add_eight_mul_add_seven j (show 3 ≤ 3 + r by omega)
      have hpos : 0 < 8 * (j : ℤ) + 7 := by positivity
      obtain ⟨z', y, hsol⟩ :=
        (exists_isQuadTwoPowSol_iff_padicValInt hpos (3 + r)).mpr ⟨z, hval⟩
      rcases isQuadTwoPowSol_iff.mp hsol with ⟨hy, heq⟩
      refine ⟨(2 : ℤ) ^ k * z', y, isQuadTwoPowSol_iff.mpr ⟨hy, ?_⟩⟩
      have hexp : 2 * k + 3 + r = 2 * k + (3 + r) := by omega
      calc
        ((2 : ℤ) ^ k * z') ^ 2 + (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)
            = (2 : ℤ) ^ (2 * k) * (z' ^ 2 + (8 * (j : ℤ) + 7)) := by
              rw [mul_pow, ← pow_mul, mul_comm k 2]
              ring
        _ = (2 : ℤ) ^ (2 * k) * ((2 : ℤ) ^ (3 + r) * y) := by rw [heq]
        _ = (2 : ℤ) ^ (2 * k + 3 + r) * y := by rw [hexp, pow_add]; ring

/-- For every parameter $D$ of the form $2^{2k}(8j + 7)$ ($k, j \in \mathbb{N}$), the equation
$x^2 + D = 2 y$ has no integer solution $(x, y)$ with $2 \nmid y$. -/
theorem not_exists_isQuadTwoPowSol_one_of_isInfiniteQuadParam {D : ℤ}
    (hD : IsInfiniteQuadParam D) : ¬ ∃ x y : ℤ, IsQuadTwoPowSol D x y 1 := by
  obtain ⟨k, j, rfl⟩ := isInfiniteQuadParam_iff.mp hD
  rw [exists_isQuadTwoPowSol_two_pow_even_mul_eight_add_seven_iff]
  rintro (⟨ℓ, _, h⟩ | h) <;> omega

/-! ### Bounded $2$-adic valuations for complementary positive parameter families -/

private lemma two_pow_dvd_of_two_pow_two_mul_dvd_sq :
    ∀ (k : ℕ) {x : ℤ}, (2 : ℤ) ^ (2 * k) ∣ x ^ 2 → (2 : ℤ) ^ k ∣ x
  | 0, _, _ => by simp
  | k + 1, x, hdvd => by
    have heven : Even x := by
      rcases Int.even_or_odd x with h | ⟨n, rfl⟩
      · exact h
      · exfalso
        obtain ⟨q, hq⟩ := hdvd
        let a : ℤ := 2 * n ^ 2 + 2 * n
        let b : ℤ := 2 * (2 : ℤ) ^ (2 * k) * q
        have hab : 2 * a + 1 = 2 * b := by
          have hp : (2 : ℤ) ^ (2 * (k + 1)) = 4 * (2 : ℤ) ^ (2 * k) := by
            rw [Nat.mul_succ, pow_add]; ring
          have hlhs : (2 * n + 1) ^ 2 = 2 * a + 1 := by dsimp only [a]; ring
          have hrhs : (2 : ℤ) ^ (2 * (k + 1)) * q = 2 * b := by dsimp only [b]; rw [hp]; ring
          linarith
        omega
    obtain ⟨x', rfl⟩ := heven
    have hdvd' : (2 : ℤ) ^ (2 * k) ∣ x' ^ 2 := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have hp : (2 : ℤ) ^ (2 * (k + 1)) = 4 * (2 : ℤ) ^ (2 * k) := by
        rw [Nat.mul_succ, pow_add]; ring
      have hlhs : (x' + x') ^ 2 = 4 * x' ^ 2 := by ring
      rw [hp, hlhs] at hq
      linarith
    obtain ⟨z, rfl⟩ := two_pow_dvd_of_two_pow_two_mul_dvd_sq k hdvd'
    exact ⟨z, by rw [pow_succ]; ring⟩

private lemma padicValInt_two_le_of_not_pow_succ_dvd {a : ℤ} {B : ℕ}
    (hndvd : ¬ ((2 : ℤ) ^ (B + 1) ∣ a)) : padicValInt 2 a ≤ B := by
  by_contra! hlt
  exact hndvd ((padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) (B + 1) a).mpr
    (Or.inr hlt))

private lemma exists_sq_add_dvd_of_two_pow_add_dvd {k r : ℕ} {m x : ℤ}
    (hdvd : (2 : ℤ) ^ (2 * k + r) ∣ x ^ 2 + (2 : ℤ) ^ (2 * k) * m) :
    ∃ z : ℤ, (2 : ℤ) ^ r ∣ z ^ 2 + m := by
  have hdvd_base : (2 : ℤ) ^ (2 * k) ∣ x ^ 2 + (2 : ℤ) ^ (2 * k) * m :=
    dvd_trans (pow_dvd_pow 2 (Nat.le_add_right (2 * k) r)) hdvd
  have hdvd_sq : (2 : ℤ) ^ (2 * k) ∣ x ^ 2 := by
    obtain ⟨q, hq⟩ := hdvd_base
    exact ⟨q - m, by linarith⟩
  obtain ⟨z, rfl⟩ := two_pow_dvd_of_two_pow_two_mul_dvd_sq k hdvd_sq
  obtain ⟨q, hq⟩ := hdvd
  have hlhs : ((2 : ℤ) ^ k * z) ^ 2 + (2 : ℤ) ^ (2 * k) * m =
      (2 : ℤ) ^ (2 * k) * (z ^ 2 + m) := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]; ring
  have hrhs : (2 : ℤ) ^ (2 * k + r) * q = (2 : ℤ) ^ (2 * k) * ((2 : ℤ) ^ r * q) := by
    rw [pow_add]; ring
  rw [hlhs, hrhs] at hq
  exact ⟨z, q, mul_left_cancel₀ (pow_ne_zero (2 * k) (by decide)) hq⟩

/-- For all $k, j \in \mathbb{N}$ and $x \in \mathbb{Z}$, the $2$-adic valuation of
$x^2 + 2^{2k + 1}(2j + 1)$ satisfies $\nu_2(x^2 + 2^{2k + 1}(2j + 1)) \le 2k + 1$. -/
theorem padicValInt_sq_add_two_pow_odd_mul_odd_le (k j : ℕ) (x : ℤ) :
    padicValInt 2 (x ^ 2 + (2 : ℤ) ^ (2 * k + 1) * (2 * (j : ℤ) + 1)) ≤ 2 * k + 1 := by
  apply padicValInt_two_le_of_not_pow_succ_dvd
  intro hdvd
  have hD : (2 : ℤ) ^ (2 * k + 1) * (2 * (j : ℤ) + 1) =
      (2 : ℤ) ^ (2 * k) * (4 * (j : ℤ) + 2) := by rw [pow_succ]; ring
  rw [hD] at hdvd
  obtain ⟨z, q, hq⟩ := exists_sq_add_dvd_of_two_pow_add_dvd (r := 2) hdvd
  rcases Int.even_or_odd z with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have h : (n + n) ^ 2 + (4 * (j : ℤ) + 2) = 4 * (n ^ 2 + (j : ℤ)) + 2 := by ring
    rw [h] at hq; norm_num at hq; omega
  · have h : (2 * n + 1) ^ 2 + (4 * (j : ℤ) + 2) = 4 * (n ^ 2 + n + (j : ℤ)) + 3 := by ring
    rw [h] at hq; norm_num at hq; omega

/-- For all $k, j \in \mathbb{N}$ and $x \in \mathbb{Z}$, the $2$-adic valuation of
$x^2 + 2^{2k}(4j + 1)$ satisfies $\nu_2(x^2 + 2^{2k}(4j + 1)) \le 2k + 1$. -/
theorem padicValInt_sq_add_two_pow_even_mul_four_add_one_le (k j : ℕ) (x : ℤ) :
    padicValInt 2 (x ^ 2 + (2 : ℤ) ^ (2 * k) * (4 * (j : ℤ) + 1)) ≤ 2 * k + 1 := by
  apply padicValInt_two_le_of_not_pow_succ_dvd
  intro hdvd
  obtain ⟨z, q, hq⟩ := exists_sq_add_dvd_of_two_pow_add_dvd (r := 2) hdvd
  rcases Int.even_or_odd z with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have h : (n + n) ^ 2 + (4 * (j : ℤ) + 1) = 4 * (n ^ 2 + (j : ℤ)) + 1 := by ring
    rw [h] at hq; norm_num at hq; omega
  · have h : (2 * n + 1) ^ 2 + (4 * (j : ℤ) + 1) = 4 * (n ^ 2 + n + (j : ℤ)) + 2 := by ring
    rw [h] at hq; norm_num at hq; omega

/-- For all $k, j \in \mathbb{N}$ and $x \in \mathbb{Z}$, the $2$-adic valuation of
$x^2 + 2^{2k}(8j + 3)$ satisfies $\nu_2(x^2 + 2^{2k}(8j + 3)) \le 2k + 2$. -/
theorem padicValInt_sq_add_two_pow_even_mul_eight_add_three_le (k j : ℕ) (x : ℤ) :
    padicValInt 2 (x ^ 2 + (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 3)) ≤ 2 * k + 2 := by
  apply padicValInt_two_le_of_not_pow_succ_dvd
  intro hdvd
  obtain ⟨z, q, hq⟩ := exists_sq_add_dvd_of_two_pow_add_dvd (r := 3) hdvd
  rcases Int.even_or_odd z with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have h : (n + n) ^ 2 + (8 * (j : ℤ) + 3) = 4 * (n ^ 2 + 2 * (j : ℤ)) + 3 := by ring
    rw [h] at hq; norm_num at hq; omega
  · rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h : (2 * (m + m) + 1) ^ 2 + (8 * (j : ℤ) + 3) =
          8 * (2 * m ^ 2 + m + (j : ℤ)) + 4 := by ring
      rw [h] at hq; norm_num at hq; omega
    · have h : (2 * (2 * m + 1) + 1) ^ 2 + (8 * (j : ℤ) + 3) =
          8 * (2 * m ^ 2 + 3 * m + (j : ℤ) + 1) + 4 := by ring
      rw [h] at hq; norm_num at hq; omega

/-- For every positive integer $D > 0$ outside the family $2^{2k}(8j + 7)$, the $2$-adic valuation
$\nu_2(x^2 + D)$ is uniformly bounded across all $x \in \mathbb{Z}$. -/
theorem exists_padicValInt_sq_add_le_of_not_isInfiniteQuadParam {D : ℤ} (hD : 0 < D)
    (hnot : ¬ IsInfiniteQuadParam D) :
    ∃ B : ℕ, ∀ x : ℤ, padicValInt 2 (x ^ 2 + D) ≤ B := by
  rcases (not_isInfiniteQuadParam_iff hD).mp hnot with
      ⟨k, j, rfl⟩ | ⟨k, j, rfl⟩ | ⟨k, j, rfl⟩
  · exact ⟨2 * k + 1, padicValInt_sq_add_two_pow_odd_mul_odd_le k j⟩
  · exact ⟨2 * k + 1, padicValInt_sq_add_two_pow_even_mul_four_add_one_le k j⟩
  · exact ⟨2 * k + 2, padicValInt_sq_add_two_pow_even_mul_eight_add_three_le k j⟩

/-! ### Quadratic $2$-adic valuation-tree classification -/

/-- For $D > 0$, the total vertex set of the $2$-adic valuation tree of $x \mapsto x^2 + D$ is
infinite if and only if $D = 2^{2k}(8j + 7)$ for some $k, j \in \mathbb{N}$. -/
theorem infinite_quadValuationTree_iff_isInfiniteQuadParam {D : ℤ} (hD : 0 < D) :
    (Padic.totalIntTreeVertices (fun x ↦ x ^ 2 + D) 2).Infinite ↔ IsInfiniteQuadParam D := by
  let Q : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.C D
  have hfun : (fun x : ℤ ↦ x ^ 2 + D) = fun x : ℤ ↦ Q.eval x := by
    ext x
    simp [Q]
  rw [hfun, Polynomial.infinite_totalIntTreeVertices_iff_forall_exists_pow_dvd]
  constructor
  · contrapose!
    intro hnot
    obtain ⟨B, hB⟩ := exists_padicValInt_sq_add_le_of_not_isInfiniteQuadParam hD hnot
    refine ⟨B + 1, fun x hdvd ↦ ?_⟩
    simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hdvd
    have hpos : 0 < x ^ 2 + D := by positivity
    have hge : B + 1 ≤ padicValInt 2 (x ^ 2 + D) :=
      ((padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) (B + 1) (x ^ 2 + D)).mp
        hdvd).resolve_left hpos.ne'
    exact absurd hge (not_le_of_gt (Nat.lt_succ_of_le (hB x)))
  · intro hinf N
    obtain ⟨k, j, rfl⟩ := isInfiniteQuadParam_iff.mp hinf
    let c : ℕ := max N (2 * k + 3)
    obtain ⟨x, y, hsol⟩ :=
      (exists_isQuadTwoPowSol_two_pow_even_mul_eight_add_seven_iff k j c).mpr
        (Or.inr (le_max_right N (2 * k + 3)))
    rcases isQuadTwoPowSol_iff.mp hsol with ⟨_, heq⟩
    refine ⟨x, ?_⟩
    simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact dvd_trans (pow_dvd_pow 2 (le_max_left N (2 * k + 3))) ⟨y, heq⟩

/-- For $D > 0$, the total vertex set of the $2$-adic valuation tree of $x \mapsto x^2 + D$ is
finite if and only if $D$ is not of the form $2^{2k}(8j + 7)$ for $k, j \in \mathbb{N}$. -/
theorem finite_quadValuationTree_iff_not_isInfiniteQuadParam {D : ℤ} (hD : 0 < D) :
    (Padic.totalIntTreeVertices (fun x ↦ x ^ 2 + D) 2).Finite ↔ ¬ IsInfiniteQuadParam D := by
  rw [← Set.not_infinite, infinite_quadValuationTree_iff_isInfiniteQuadParam hD]

/-! ### Main quadratic Diophantine theorem -/

/-- For $D > 0$ with $D \ne 2^{2k}(8j + 7)$ for all $k, j \in \mathbb{N}$, there are only finitely
many natural exponents $c \in \mathbb{N}$ for which $x^2 + D = 2^c y$ admits an integer solution
$(x, y)$ with $2 \nmid y$. -/
theorem finite_quadSolExponents_of_not_isInfiniteQuadParam {D : ℤ} (hD : 0 < D)
    (hnot : ∀ k j : ℕ, D ≠ (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)) :
    {c : ℕ | ∃ x y : ℤ, IsQuadTwoPowSol D x y c}.Finite := by
  have hnot_inf : ¬ IsInfiniteQuadParam D := by
    rw [isInfiniteQuadParam_iff]
    push Not
    exact hnot
  obtain ⟨B, hB⟩ := exists_padicValInt_sq_add_le_of_not_isInfiniteQuadParam hD hnot_inf
  refine (Set.finite_le_nat B).subset ?_
  rintro c ⟨x, y, hsol⟩
  have hval := (isQuadTwoPowSol_iff_padicValInt.mp hsol).2.1
  exact hval ▸ hB x

/-- For $D > 0$ with $D \ne 2^{2k}(8j + 7)$ for all $k, j \in \mathbb{N}$, there exist infinitely
many natural exponents $c \in \mathbb{N}$ such that $x^2 + D = 2^c y$ has no integer solution
$(x, y)$ with $2 \nmid y$. -/
theorem quadMain_part_a {D : ℤ} (hD : 0 < D)
    (hnot : ∀ k j : ℕ, D ≠ (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)) :
    {c : ℕ | ¬ ∃ x y : ℤ, IsQuadTwoPowSol D x y c}.Infinite := by
  intro hfin
  refine Set.infinite_univ ((hfin.union
    (finite_quadSolExponents_of_not_isInfiniteQuadParam hD hnot)).subset fun c _ ↦ ?_)
  by_cases h : ∃ x y : ℤ, IsQuadTwoPowSol D x y c
  · exact Or.inr h
  · exact Or.inl h

/-- For $D > 0$ with $D \ne 2^{2k}(8j + 7)$ for all $k, j \in \mathbb{N}$, there exist infinitely
many natural exponents $c \in \mathbb{N}$ such that $x^2 + D = 2^c y$ has no solution in positive
integers $x > 0$, $y > 0$ with $2 \nmid y$. -/
theorem quadMain_part_a_pos {D : ℤ} (hD : 0 < D)
    (hnot : ∀ k j : ℕ, D ≠ (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)) :
    {c : ℕ | ¬ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ IsQuadTwoPowSol D x y c}.Infinite := by
  simp_rw [← exists_isQuadTwoPowSol_iff_exists_pos hD]
  exact quadMain_part_a hD hnot

/-- For $D > 0$ with $D \ne 2^{2k}(8j + 7)$ for all $k, j \in \mathbb{N}$, there exist infinitely
many integer exponents $c \in \mathbb{Z}$ such that $x^2 + D = 2^c y$ has no integer solution
$(x, y)$ with $2 \nmid y$ in $\mathbb{Q}$. -/
theorem quadMain_part_a_int {D : ℤ} (hD : 0 < D)
    (hnot : ∀ k j : ℕ, D ≠ (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)) :
    {c : ℤ | ¬ ∃ x y : ℤ, IsIntQuadTwoPowSol D x y c}.Infinite := by
  refine ((quadMain_part_a hD hnot).image Nat.cast_injective.injOn).mono ?_
  rintro _ ⟨c, hc, rfl⟩ ⟨x, y, hsol⟩
  obtain ⟨n, hn, hsol_nat⟩ := isIntQuadTwoPowSol_iff_nat.mp hsol
  have hnc : n = c := Nat.cast_injective hn.symm
  exact hc ⟨x, y, hnc ▸ hsol_nat⟩

/-- For any $k, j \in \mathbb{N}$ and $D = 2^{2k}(8j + 7)$, the equation $x^2 + D = 2^c y$ with
$2 \nmid y$ admits an integer solution for all but finitely many natural exponents
$c \in \mathbb{N}$. -/
theorem quadMain_part_b (k j : ℕ) :
    let D : ℤ := (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)
    {c : ℕ | ¬ ∃ x y : ℤ, IsQuadTwoPowSol D x y c}.Finite := by
  intro D
  refine (Set.finite_lt_nat (2 * k + 3)).subset ?_
  intro c hc
  rw [Set.mem_ofPred_eq]
  by_contra! hge
  exact hc ((exists_isQuadTwoPowSol_two_pow_even_mul_eight_add_seven_iff k j c).mpr (Or.inr hge))

/-- For any $k, j \in \mathbb{N}$ and $D = 2^{2k}(8j + 7)$, the equation $x^2 + D = 2^c y$ with
$2 \nmid y$ admits a positive integer solution $x > 0$, $y > 0$ for all but finitely many natural
exponents $c \in \mathbb{N}$. -/
theorem quadMain_part_b_pos (k j : ℕ) :
    let D : ℤ := (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)
    {c : ℕ | ¬ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ IsQuadTwoPowSol D x y c}.Finite := by
  intro D
  have hD : 0 < D := by positivity
  simp_rw [← exists_isQuadTwoPowSol_iff_exists_pos hD]
  exact quadMain_part_b k j

/-- For any $k, j \in \mathbb{N}$ and $D = 2^{2k}(8j + 7)$, the equation $x^2 + D = 2^c y$ with
$2 \nmid y$ admits a nontrivial integer solution $(x, y)$ with $x \ne 0$ for all but finitely many
natural exponents $c \in \mathbb{N}$. -/
theorem quadMain_part_b_ne_zero (k j : ℕ) :
    let D : ℤ := (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)
    {c : ℕ | ¬ ∃ x y : ℤ, x ≠ 0 ∧ IsQuadTwoPowSol D x y c}.Finite := by
  intro D
  have hD : 0 < D := by positivity
  simp_rw [← exists_isQuadTwoPowSol_iff_exists_ne_zero hD]
  exact quadMain_part_b k j

/-- For any $j \in \mathbb{N}$ and $D = 8j + 7$, the equation $x^2 + D = 2^c y$ with $2 \nmid y$
has no integer solutions for $c = 1$ or $c = 2$, and is solvable in integers for $c \in \mathbb{N}$
if and only if $c = 0$ or $c \ge 3$. -/
theorem quadMain_part_b_eight_mul_add_seven (j : ℕ) :
    let D : ℤ := 8 * (j : ℤ) + 7
    (¬ ∃ x y : ℤ, IsQuadTwoPowSol D x y 1) ∧
      (¬ ∃ x y : ℤ, IsQuadTwoPowSol D x y 2) ∧
      (∀ c : ℕ, (∃ x y : ℤ, IsQuadTwoPowSol D x y c) ↔ c = 0 ∨ 3 ≤ c) := by
  intro D
  have hiff : ∀ c : ℕ, (∃ x y : ℤ, IsQuadTwoPowSol D x y c) ↔ c = 0 ∨ 3 ≤ c := by
    intro c
    have hD_eq : D = (2 : ℤ) ^ (2 * 0) * (8 * (j : ℤ) + 7) := by simp [D]
    rw [hD_eq, exists_isQuadTwoPowSol_two_pow_even_mul_eight_add_seven_iff]
    constructor
    · rintro (⟨ℓ, hℓ, rfl⟩ | hge)
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · rintro (rfl | hge)
      · exact Or.inl ⟨0, le_rfl, rfl⟩
      · exact Or.inr (by omega)
  refine ⟨?_, ?_, hiff⟩
  · rw [hiff]; omega
  · rw [hiff]; omega

/-! ### Concrete intended-domain witnesses -/

/-- Concrete infinite-tree witness at $D = 28 = 2^{2 \cdot 1}(8 \cdot 0 + 7)$ ($k = 1, j = 0$):
the $2$-adic valuation tree of $x^2 + 28$ is infinite, the solvable exponents are
$\{0, 2\} \cup \{c \in \mathbb{N} : c \ge 5\}$, and the set of exponents without positive-integer
solutions is finite. -/
theorem quadMain_witness_twenty_eight :
    IsInfiniteQuadParam 28 ∧
      (Padic.totalIntTreeVertices (fun x : ℤ ↦ x ^ 2 + 28) 2).Infinite ∧
      (∀ c : ℕ, (∃ x y : ℤ, IsQuadTwoPowSol 28 x y c) ↔ c = 0 ∨ c = 2 ∨ 5 ≤ c) ∧
      {c : ℕ | ¬ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ IsQuadTwoPowSol 28 x y c}.Finite := by
  have hparam : IsInfiniteQuadParam 28 := isInfiniteQuadParam_iff.mpr ⟨1, 0, by norm_num⟩
  refine ⟨hparam, (infinite_quadValuationTree_iff_isInfiniteQuadParam (by decide)).mpr hparam,
    ?_, ?_⟩
  · intro c
    have h28 : (28 : ℤ) = (2 : ℤ) ^ (2 * 1) * (8 * ((0 : ℕ) : ℤ) + 7) := by norm_num
    rw [h28, exists_isQuadTwoPowSol_two_pow_even_mul_eight_add_seven_iff]
    constructor
    · rintro (⟨ℓ, hℓ, rfl⟩ | hge) <;> omega
    · rintro (rfl | rfl | hge)
      · exact Or.inl ⟨0, by decide, rfl⟩
      · exact Or.inl ⟨1, by decide, rfl⟩
      · exact Or.inr (by omega)
  · simpa using quadMain_part_b_pos 1 0

/-- Concrete infinite-tree witness at $D = 15 = 8 \cdot 1 + 7$ ($k = 0, j = 1$): the $2$-adic
valuation tree of $x^2 + 15$ is infinite, the solvable exponents are
$\{0\} \cup \{c \in \mathbb{N} : c \ge 3\}$, and the set of exponents without positive-integer
solutions is finite. -/
theorem quadMain_witness_fifteen :
    IsInfiniteQuadParam 15 ∧
      (Padic.totalIntTreeVertices (fun x : ℤ ↦ x ^ 2 + 15) 2).Infinite ∧
      (∀ c : ℕ, (∃ x y : ℤ, IsQuadTwoPowSol 15 x y c) ↔ c = 0 ∨ 3 ≤ c) ∧
      {c : ℕ | ¬ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ IsQuadTwoPowSol 15 x y c}.Finite := by
  have hparam : IsInfiniteQuadParam 15 := isInfiniteQuadParam_iff.mpr ⟨0, 1, by norm_num⟩
  refine ⟨hparam, (infinite_quadValuationTree_iff_isInfiniteQuadParam (by decide)).mpr hparam,
    ?_, ?_⟩
  · simpa using (quadMain_part_b_eight_mul_add_seven 1).2.2
  · simpa using quadMain_part_b_pos 0 1

/-- Concrete finite-tree witness at $D = 12 = 2^{2 \cdot 1}(8 \cdot 0 + 3)$: the $2$-adic
valuation tree of $x^2 + 12$ is finite, the solvable exponents are $\{0, 2, 4\}$ (realized by
$(1, 13)$, $(4, 7)$, and $(2, 1)$), and infinitely many exponents admit no positive-integer
solutions. -/
theorem quadMain_witness_twelve :
    ¬ IsInfiniteQuadParam 12 ∧
      (Padic.totalIntTreeVertices (fun x : ℤ ↦ x ^ 2 + 12) 2).Finite ∧
      (∀ c : ℕ, (∃ x y : ℤ, IsQuadTwoPowSol 12 x y c) ↔ c = 0 ∨ c = 2 ∨ c = 4) ∧
      {c : ℕ | ¬ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ IsQuadTwoPowSol 12 x y c}.Infinite := by
  have hnot : ¬ IsInfiniteQuadParam 12 :=
    (not_isInfiniteQuadParam_iff (by decide)).mpr (Or.inr (Or.inr ⟨1, 0, by norm_num⟩))
  have hnot_forall : ∀ k j : ℕ, (12 : ℤ) ≠ (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7) := by
    intro k j h
    exact hnot (isInfiniteQuadParam_iff.mpr ⟨k, j, h⟩)
  refine ⟨hnot, (finite_quadValuationTree_iff_not_isInfiniteQuadParam (by decide)).mpr hnot,
    ?_, quadMain_part_a_pos (by decide) hnot_forall⟩
  intro c
  constructor
  · rintro ⟨x, y, hsol⟩
    have hval := (isQuadTwoPowSol_iff_padicValInt.mp hsol).2.1
    have hle : c ≤ 4 := by
      have h12 : (12 : ℤ) = (2 : ℤ) ^ (2 * 1) * (8 * ((0 : ℕ) : ℤ) + 3) := by norm_num
      have hb := padicValInt_sq_add_two_pow_even_mul_eight_add_three_le 1 0 x
      rw [← h12, hval] at hb
      omega
    rcases isQuadTwoPowSol_iff.mp hsol with ⟨hy, heq⟩
    interval_cases c
    · exact Or.inl rfl
    · exfalso
      norm_num at heq
      rcases Int.even_or_odd x with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact hy ⟨n ^ 2 + 3, by linarith [show (n + n) ^ 2 + 12 = 4 * n ^ 2 + 12 by ring]⟩
      · have h : (2 * n + 1) ^ 2 + 12 = 2 * (2 * n ^ 2 + 2 * n + 6) + 1 := by ring
        rw [h] at heq
        omega
    · exact Or.inr (Or.inl rfl)
    · exfalso
      rcases Int.even_or_odd x with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have h1 : (n + n) ^ 2 + 12 = 4 * (n ^ 2 + 3) := by ring
        have h2 : (2 : ℤ) ^ 3 * y = 4 * (2 * y) := by ring
        rw [h1, h2] at heq
        have h3 : n ^ 2 + 3 = 2 * y := by linarith
        rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have h4 : (m + m) ^ 2 + 3 = 2 * (2 * m ^ 2 + 1) + 1 := by ring
          rw [h4] at h3
          omega
        · exact hy ⟨m ^ 2 + m + 1,
            by linarith [show (2 * m + 1) ^ 2 + 3 = 4 * (m ^ 2 + m + 1) by ring]⟩
      · have h : (2 * n + 1) ^ 2 + 12 = 2 * (2 * n ^ 2 + 2 * n + 6) + 1 := by ring
        have h2 : (2 : ℤ) ^ 3 * y = 2 * (4 * y) := by ring
        rw [h, h2] at heq
        omega
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 13, isQuadTwoPowSol_iff.mpr ⟨by decide, by norm_num⟩⟩
    · exact ⟨4, 7, isQuadTwoPowSol_iff.mpr ⟨by decide, by norm_num⟩⟩
    · exact ⟨2, 1, isQuadTwoPowSol_iff.mpr ⟨by decide, by norm_num⟩⟩

/-- Verification of all $28$ rows ($65$ sample solutions $(x, y, c)$) in Appendix Table 2
(``) for $x^2 + D = 2^c y$ with $y$ odd. -/
theorem table_deg2_sample_solutions :
    (IsQuadTwoPowSol 8 1 9 0 ∧ IsQuadTwoPowSol 8 2 3 2 ∧ IsQuadTwoPowSol 8 4 3 3) ∧
      (IsQuadTwoPowSol 9 2 13 0 ∧ IsQuadTwoPowSol 9 1 5 1) ∧
      (IsQuadTwoPowSol 10 1 11 0 ∧ IsQuadTwoPowSol 10 2 7 1) ∧
      (IsQuadTwoPowSol 11 2 15 0 ∧ IsQuadTwoPowSol 11 1 3 2) ∧
      (IsQuadTwoPowSol 12 1 13 0 ∧ IsQuadTwoPowSol 12 4 7 2 ∧ IsQuadTwoPowSol 12 2 1 4) ∧
      (IsQuadTwoPowSol 13 2 17 0 ∧ IsQuadTwoPowSol 13 1 7 1) ∧
      (IsQuadTwoPowSol 14 1 15 0 ∧ IsQuadTwoPowSol 14 2 9 1) ∧
      (IsQuadTwoPowSol 16 1 17 0 ∧ IsQuadTwoPowSol 16 2 5 2 ∧
        IsQuadTwoPowSol 16 8 5 4 ∧ IsQuadTwoPowSol 16 4 1 5) ∧
      (IsQuadTwoPowSol 17 2 21 0 ∧ IsQuadTwoPowSol 17 1 9 1) ∧
      (IsQuadTwoPowSol 18 1 19 0 ∧ IsQuadTwoPowSol 18 2 11 1) ∧
      (IsQuadTwoPowSol 19 2 23 0 ∧ IsQuadTwoPowSol 19 1 5 2) ∧
      (IsQuadTwoPowSol 20 1 21 0 ∧ IsQuadTwoPowSol 20 4 9 2 ∧ IsQuadTwoPowSol 20 2 3 3) ∧
      (IsQuadTwoPowSol 21 2 25 0 ∧ IsQuadTwoPowSol 21 1 11 1) ∧
      (IsQuadTwoPowSol 22 1 23 0 ∧ IsQuadTwoPowSol 22 2 13 1) ∧
      (IsQuadTwoPowSol 24 1 25 0 ∧ IsQuadTwoPowSol 24 2 7 2 ∧ IsQuadTwoPowSol 24 4 5 3) ∧
      (IsQuadTwoPowSol 25 2 29 0 ∧ IsQuadTwoPowSol 25 1 13 1) ∧
      (IsQuadTwoPowSol 26 1 27 0 ∧ IsQuadTwoPowSol 26 2 15 1) ∧
      (IsQuadTwoPowSol 27 2 31 0 ∧ IsQuadTwoPowSol 27 1 7 2) ∧
      (IsQuadTwoPowSol 29 2 33 0 ∧ IsQuadTwoPowSol 29 1 15 1) ∧
      (IsQuadTwoPowSol 30 1 31 0 ∧ IsQuadTwoPowSol 30 2 17 1) ∧
      (IsQuadTwoPowSol 32 1 33 0 ∧ IsQuadTwoPowSol 32 2 9 2 ∧
        IsQuadTwoPowSol 32 4 3 4 ∧ IsQuadTwoPowSol 32 8 3 5) ∧
      (IsQuadTwoPowSol 33 2 37 0 ∧ IsQuadTwoPowSol 33 1 17 1) ∧
      (IsQuadTwoPowSol 34 1 35 0 ∧ IsQuadTwoPowSol 34 2 19 1) ∧
      (IsQuadTwoPowSol 35 2 39 0 ∧ IsQuadTwoPowSol 35 1 9 2) ∧
      (IsQuadTwoPowSol 36 1 37 0 ∧ IsQuadTwoPowSol 36 4 13 2 ∧ IsQuadTwoPowSol 36 2 5 3) ∧
      (IsQuadTwoPowSol 37 2 41 0 ∧ IsQuadTwoPowSol 37 1 19 1) ∧
      (IsQuadTwoPowSol 38 1 39 0 ∧ IsQuadTwoPowSol 38 2 21 1) ∧
      (IsQuadTwoPowSol 40 1 41 0 ∧ IsQuadTwoPowSol 40 2 11 2 ∧ IsQuadTwoPowSol 40 4 7 3) := by
  simp only [isQuadTwoPowSol_iff]
  norm_num

end Papers.arxiv_2105_03352

end
