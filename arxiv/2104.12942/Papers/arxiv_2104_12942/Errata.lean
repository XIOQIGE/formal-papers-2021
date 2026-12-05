module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqiang Wang, Dabin Zheng, "Several
   classes of PcN power functions over finite fields", arXiv:2104.12942 (v1),
   https://arxiv.org/abs/2104.12942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12942.OddCharPcN

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Formalization Notes Verification for `arXiv:2104.12942v1`

This module formalizes the counterexamples and repaired statements for the three source
discrepancies recorded in `README.md#formalization-notes`:

1. **Section 2, Lemma 3 (`\label{lem:pk+1div2}`, `arXiv:2104.12942v1`, `main.tex:268-270`)**:
   The paper states that for an odd prime $p$, integers $1 \le k < m$ with $m \ge 3$, and
   $c = -1$, $F(x) = x^{(p^k + 1)/2}$ is $\mathrm{PcN}$ over $\mathbb{F}_{p^m}$ if and only if
   $v_2(m) \le v_2(k) + 1$ (instead of the true criterion $v_2(m) < v_2(k)$). For
   $(p, k, m) = (3, 1, 3)$, all hypotheses hold with $v_2(3) = 0 \le 1 = v_2(1) + 1$, yet
   $(3^1 + 1)/2 = 2$ and $(0 + 1)^2 + 0^2 = 1 = (2 + 1)^2 + 2^2$ in characteristic $3$, so
   `¬ IsPcN K (-1) (fun x ↦ x ^ ((3 ^ 1 + 1) / 2))` (`erratum_section2_lemma3_counterexample`).
2. **Section 4, Example 19 after Theorem 18 (`\label{Theorem2}`, `arXiv:2104.12942v1`,
   `main.tex:793-797`)**:
   The paper states that for $c = -1$, $k = 1$, and $(p, m, d) = (17, 3, 111)$, the monomial
   $F(x) = x^{111}$ is $(-1)$-$\mathrm{PcN}$ over $\mathbb{F}_{17^3}$. In fact,
   $111 \cdot \frac{17^1 + 1}{2} = 999 \not\equiv 2457 = \frac{17^3 + 1}{2} \pmod{17^3 - 1}$, and
   $(3 + 1)^{111} + 3^{111} = 2 = (14 + 1)^{111} + 14^{111}$ in characteristic $17$
   (`erratum_section4_example19_counterexample`). Replacing $d = 111$ with the intended congruence
   solution $d = 273 = 2457 / 9$ yields `IsPcN K (-1) (fun x ↦ x ^ 273)`
   (`erratum_section4_example19_repaired`).
3. **Section 4, Theorem 22 Part 2 (`arXiv:2104.12942v1`,
   `main.tex:818-823`)**:
   For $c \notin \mathbb{F}_{p^{\gcd(m, k)}}$, even $m > 0$, and $k = m / 2$, the paper states
   that $F(x) = x^{p^k + 1}$ is $c$-$\mathrm{APcN}$ (i.e. ${}_c\Delta_F = 2$). While the
   non-trivial $c$-differential uniformity $\max_{b \in K} {}_c\Delta_F(1, b)$ equals $2$, at
   $a = 0$ and $b = 1 - c$ the equation $(0 + x)^{p^{m/2} + 1} - c x^{p^{m/2} + 1} = 1 - c$
   reduces to $x^{p^{m/2} + 1} = 1$, which has $\gcd(p^{m/2} + 1, p^m - 1) = p^{m/2} + 1 \ge 4 > 2$
   solutions in $\mathbb{F}_{p^m}$ (`erratum_section4_theorem22_part2_counterexample`).

## Main declarations

- `erratum_section2_lemma3_counterexample`
- `erratum_section4_example19_counterexample`
- `erratum_section4_example19_repaired`
- `erratum_section4_theorem22_part2_counterexample`

## Source correspondence

- `main.tex`:
  - Section 2, Lemma 3 (`\label{lem:pk+1div2}`, lines 268–270).
  - Section 4, Example 19 after Theorem 18 (`\label{Theorem2}`, lines 793–797).
  - Section 4, Theorem 22 (`\label{theorem2}`, Part 2, lines 818–823).
-/

@[expose] public section

namespace Papers.arxiv_2104_12942

/-- **Counterexample to Section 2, Lemma 3 (`\label{lem:pk+1div2}`, `arXiv:2104.12942v1`)**:
For $(p, k, m) = (3, 1, 3)$, we have $1 \le k < m$, $m \ge 3$, and $v_2(3) = 0 \le 1 = v_2(1) + 1$,
yet $(3^1 + 1)/2 = 2$ and in any finite field $K$ of cardinality $3^3$ the distinct elements
$0$ and $2$ satisfy $(0 + 1)^2 + 0^2 = 1 = (2 + 1)^2 + 2^2$, so $F(x) = x^{(3^1 + 1)/2}$ is not
$(-1)$-$\mathrm{PcN}$. -/
theorem erratum_section2_lemma3_counterexample {K : Type*} [Field K] [Finite K]
    (hK : Nat.card K = 3 ^ 3) :
    ¬ IsPcN K (-1) (fun x ↦ x ^ ((3 ^ 1 + 1) / 2)) := by
  have hrc : ringChar K = 3 := ringChar_eq_of_natCard_eq_pow (by decide) (by decide) hK
  have : CharP K 3 := by
    have hcp : CharP K (ringChar K) := inferInstance
    rwa [hrc] at hcp
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h02 : (0 : K) ≠ 2 := by
    intro h0
    apply (one_ne_zero : (1 : K) ≠ 0)
    linear_combination -2 * h0 - h3
  have hc1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd_prime (by decide) (by decide) (by decide) hK
  intro hpcn
  rw [isPcN_iff_forall_existsUnique hc1] at hpcn
  obtain ⟨_, _, huniq⟩ := hpcn 1 1
  have hd0 : cDeriv K (-1) (fun x ↦ x ^ ((3 ^ 1 + 1) / 2)) 1 0 = 1 := by
    simp only [cDeriv_apply]
    norm_num
  have hd2 : cDeriv K (-1) (fun x ↦ x ^ ((3 ^ 1 + 1) / 2)) 1 2 = 1 := by
    simp only [cDeriv_apply]
    calc (2 + 1 : K) ^ ((3 ^ 1 + 1) / 2) - (-1) * (2 : K) ^ ((3 ^ 1 + 1) / 2)
        = 1 + 4 * 3 := by norm_num
      _ = 1 := by rw [h3]; ring
  exact h02 ((huniq 0 hd0).trans (huniq 2 hd2).symm)

/-- **Counterexample to Section 4, Example 19 after Theorem 18 (`arXiv:2104.12942v1`)**:
Over any finite field $K$ of cardinality $17^3$, the elements $3$ and $14$ are distinct and
have equal $(-1)$-differential outputs $(3 + 1)^{111} + 3^{111} = 2 = (14 + 1)^{111} + 14^{111}$,
so $F(x) = x^{111}$ is not $(-1)$-$\mathrm{PcN}$. -/
theorem erratum_section4_example19_counterexample {K : Type*} [Field K] [Finite K]
    (hK : Nat.card K = 17 ^ 3) :
    ¬ IsPcN K (-1) (fun x ↦ x ^ 111) := by
  have hrc : ringChar K = 17 := ringChar_eq_of_natCard_eq_pow (by decide) (by decide) hK
  have : CharP K 17 := by
    have hcp : CharP K (ringChar K) := inferInstance
    rwa [hrc] at hcp
  have h17 : (17 : K) = 0 := CharP.cast_eq_zero K 17
  have h1_ne0 : (1 : K) ≠ 0 := one_ne_zero
  have hne : (3 : K) ≠ 14 := by
    intro heq
    apply h1_ne0
    have h11 : (11 : K) = 0 := by linear_combination -heq
    linear_combination 2 * h17 - 3 * h11
  have h3_pow : (3 : K) ^ 111 = 6 := by
    have h3_2 : (3 : K) ^ 2 = 9 := by norm_num
    have h3_4 : (3 : K) ^ 4 = -4 := by
      calc (3 : K) ^ 4 = ((3 : K) ^ 2) ^ 2 := by ring
        _ = 9 ^ 2 := by rw [h3_2]
        _ = -4 + 5 * 17 := by norm_num
        _ = -4 := by rw [h17]; ring
    have h3_8 : (3 : K) ^ 8 = -1 := by
      calc (3 : K) ^ 8 = ((3 : K) ^ 4) ^ 2 := by ring
        _ = (-4) ^ 2 := by rw [h3_4]
        _ = -1 + 17 := by norm_num
        _ = -1 := by rw [h17]; ring
    have h3_16 : (3 : K) ^ 16 = 1 := by
      calc (3 : K) ^ 16 = ((3 : K) ^ 8) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h3_8]
        _ = 1 := by ring
    calc (3 : K) ^ 111 =
          ((3 : K) ^ 16) ^ 6 * ((3 : K) ^ 8 * ((3 : K) ^ 4 * ((3 : K) ^ 2 * 3))) := by
          ring
      _ = 1 ^ 6 * ((-1) * ((-4) * (9 * 3))) := by rw [h3_16, h3_8, h3_4, h3_2]
      _ = 6 + 6 * 17 := by norm_num
      _ = 6 := by rw [h17]; ring
  have h4_pow : (4 : K) ^ 111 = -4 := by
    have h4_2 : (4 : K) ^ 2 = -1 := by
      calc (4 : K) ^ 2 = -1 + 17 := by norm_num
        _ = -1 := by rw [h17]; ring
    have h4_4 : (4 : K) ^ 4 = 1 := by
      calc (4 : K) ^ 4 = ((4 : K) ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h4_2]
        _ = 1 := by ring
    calc (4 : K) ^ 111 = ((4 : K) ^ 4) ^ 27 * ((4 : K) ^ 2 * 4) := by ring
      _ = 1 ^ 27 * ((-1) * 4) := by rw [h4_4, h4_2]
      _ = -4 := by ring
  have h14_pow : (14 : K) ^ 111 = -6 := by
    have h14_eq : (14 : K) = -3 := by linear_combination h17
    rw [h14_eq, neg_pow, (by decide : Odd 111).neg_one_pow, neg_one_mul, h3_pow]
  have h15_pow : (15 : K) ^ 111 = 8 := by
    have h15_eq : (15 : K) = -2 := by linear_combination h17
    rw [h15_eq, neg_pow, (by decide : Odd 111).neg_one_pow, neg_one_mul]
    have h2_4 : (2 : K) ^ 4 = -1 := by
      calc (2 : K) ^ 4 = -1 + 17 := by norm_num
        _ = -1 := by rw [h17]; ring
    have h2_8 : (2 : K) ^ 8 = 1 := by
      calc (2 : K) ^ 8 = ((2 : K) ^ 4) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h2_4]
        _ = 1 := by ring
    calc -((2 : K) ^ 111) = -(((2 : K) ^ 8) ^ 13 * ((2 : K) ^ 4 * 8)) := by ring
      _ = -(1 ^ 13 * ((-1) * 8)) := by rw [h2_8, h2_4]
      _ = 8 := by ring
  have hc1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd_prime (by decide) (by decide) (by decide) hK
  intro hpcn
  rw [isPcN_iff_forall_existsUnique hc1] at hpcn
  obtain ⟨_, _, huniq⟩ := hpcn 1 2
  have hd3 : cDeriv K (-1) (fun x ↦ x ^ 111) 1 3 = 2 := by
    simp only [cDeriv_apply, show (3 : K) + 1 = 4 by norm_num, h4_pow, h3_pow]
    ring
  have hd14 : cDeriv K (-1) (fun x ↦ x ^ 111) 1 14 = 2 := by
    simp only [cDeriv_apply, show (14 : K) + 1 = 15 by norm_num, h15_pow, h14_pow]
    ring
  exact hne ((huniq 3 hd3).trans (huniq 14 hd14).symm)

/-- **Repaired Section 4, Example 19 after Theorem 18 (`arXiv:2104.12942v1`)**:
With the intended exponent $d = 273$ satisfying $273 \cdot \frac{17^1 + 1}{2} = 2457 =
\frac{17^3 + 1}{2}$, the power function $F(x) = x^{273}$ is $(-1)$-$\mathrm{PcN}$ over any
finite field $K$ of cardinality $17^3$. -/
theorem erratum_section4_example19_repaired {K : Type*} [Field K] [Finite K]
    (hK : Nat.card K = 17 ^ 3) :
    IsPcN K (-1) (fun x ↦ x ^ 273) :=
  (oddChar_one_mod_four_examples.{0, 0, _}).2.2 hK

/-- **Counterexample to Section 4, Theorem 22 Part 2
(`arXiv:2104.12942v1`)**:
For an odd prime $p$, an even positive integer $m$, $k = m / 2$, a finite field $K$ of
cardinality $p^m$, and $c \notin \mathbb{F}_{p^{\gcd(m, m / 2)}}$, at $a = 0$ and $b = 1 - c$
the $c$-differential count of $F(x) = x^{p^{m/2} + 1}$ equals $p^{m/2} + 1 \ge 4 > 2$, so $F$ is
not globally $c$-$\mathrm{APcN}$. -/
theorem erratum_section4_theorem22_part2_counterexample
    {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) (heven : Even m)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (c : K) (hc_sub : c ^ (p ^ Nat.gcd m (m / 2)) ≠ c) :
    cDiffCount K c (fun x ↦ x ^ (p ^ (m / 2) + 1)) 0 (1 - c) = p ^ (m / 2) + 1 ∧
      ¬ IsAPcN K c (fun x ↦ x ^ (p ^ (m / 2) + 1)) := by
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hc_sub (one_pow _)
  have hd_pos : 0 < p ^ (m / 2) + 1 := Nat.succ_pos _
  obtain ⟨t, ht⟩ := heven
  have hm2 : m / 2 = t := by omega
  have hdvd : p ^ (m / 2) + 1 ∣ p ^ m - 1 := by
    rw [hm2, ht, ← two_mul, mul_comm 2 t, pow_mul]
    have h1 : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
    refine ⟨p ^ t - 1, ?_⟩
    have hsq : (p ^ t) ^ 2 = (p ^ t + 1) * (p ^ t - 1) + 1 := by
      zify [h1]
      ring
    rw [hsq, Nat.add_sub_cancel]
  have hcnt : cDiffCount K c (fun x ↦ x ^ (p ^ (m / 2) + 1)) 0 (1 - c) = p ^ (m / 2) + 1 :=
    (cDiffCount_pow_zero_one_sub hc1 hd_pos).trans (by rw [hK, Nat.gcd_eq_left hdvd])
  refine ⟨hcnt, fun hapcn ↦ ?_⟩
  rw [isAPcN_def] at hapcn
  have hle : cDiffCount K c (fun x ↦ x ^ (p ^ (m / 2) + 1)) 0 (1 - c) ≤
      cDiffUniformity K c (fun x ↦ x ^ (p ^ (m / 2) + 1)) :=
    cDiffCount_le_cDiffUniformity c _ fun h1 ↦ absurd h1 hc1
  rw [hcnt, hapcn] at hle
  have hp3 : 3 ≤ p := Nat.lt_of_le_of_ne hp.two_le hp2.symm
  have hm2_pos : 0 < m / 2 := by omega
  have hpow3 : 3 ≤ p ^ (m / 2) := le_trans hp3 (Nat.le_self_pow hm2_pos.ne' p)
  omega

end Papers.arxiv_2104_12942
