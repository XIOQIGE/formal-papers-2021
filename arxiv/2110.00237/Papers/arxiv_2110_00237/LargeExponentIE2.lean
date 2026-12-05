module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prapanpong Pongsriiam,
   "Sums of divisors on arithmetic progressions", arXiv:2110.00237v1 (main.tex, 2021-10-01),
   https://arxiv.org/abs/2110.00237v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   or copyright holders is implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.SigmaReal

/-!
# Large-Exponent Single-Sign-Change Criteria (IE2) for Divisor Sums on Progressions

This module formalizes Section 2.4 ("The second case for $|s| > 1$", IE2) of Prapanpong Pongsriiam,
*Sums of divisors on arithmetic progressions* (`arXiv:2110.00237v1`,
`main.tex`, lines 396–477).

We establish both regimes of the single-sign-change behavior for $\sigma_s(an + b)$ versus
$\sigma_s(cn + d)$ with $s > 1$:
1. Uniform-$s_0$ initial domination on $1 \le n \le M$ followed by eventual reversal for $n \ge N$;
2. Exact switching at $M + 1$ when $(d - b) / (a - c) = M + q_1 / q_2 \in (M, M + 1)$ and $s_0$
   is taken sufficiently large, together with an explicit-$\zeta(s_0)$ interface for concrete
   applications;
3. The reversed-direction existential corollaries with $0 < a < c$ and $ad - bc < 0$.

## Main declarations

* `Papers.arxiv_2110_00237.sigmaReal_ie2_uniform_s0`: for a prescribed $s_0 > 1$ and $M \ge 1$,
  under $c \ge 1$, $a > c\,\mathrm{Re}\,\zeta(s_0)$, and
  $d \ge b\,\mathrm{Re}\,\zeta(s_0) + (M + 1)(a\,\mathrm{Re}\,\zeta(s_0) - c)$, proves
  $c < a$, $bc < ad$, $\sigma_s(an + b) < \sigma_s(cn + d)$ for all $s \ge s_0$ and
  $1 \le n \le M$, and $\sigma_s(an + b) > \sigma_s(cn + d)$ for all $s \ge s_0$ and $n \ge N$
  for some $N \ge 1$.
* `Papers.arxiv_2110_00237.sigmaReal_ie2_exact_switch_of_zeta_bounds`: explicit-$\zeta(s_0)$
  criterion yielding exact switching at $M + 1$ for all $s \ge s_0$ from $bc < ad$,
  $\mathrm{Re}\,\zeta(s_0)(aM + b) < cM + d$, and
  $\mathrm{Re}\,\zeta(s_0)(c(M + 1) + d) < a(M + 1) + b$.
* `Papers.arxiv_2110_00237.sigmaReal_ie2_exact_switch`: existence of $s_0 > 1$ giving exact
  switching at $M + 1$ when $1 \le b < c$, $2c < a$, and $d = (M + q_1 / q_2)(a - c) + b$ with
  $0 < q_1 < q_2$, $\gcd(q_1, q_2) = 1$, and $q_2 \mid a - c$.
* `Papers.arxiv_2110_00237.exists_ap_ie2_gt_then_lt`: reversed-direction existence for every
  $s_0 > 1$ and $M \ge 1$ with $0 < a < c$, $ad < bc$, and $N \ge M + 1$.
* `Papers.arxiv_2110_00237.exists_ap_ie2_gt_then_lt_exact`: reversed-direction existence with
  exact switching at $M + 1$ for every $M \ge 1$.

## Source correspondence

* Theorem 2.15(i) (lines 399–403):
  `Papers.arxiv_2110_00237.sigmaReal_ie2_uniform_s0`.
* Theorem 2.15(ii) (lines 404–405):
  `Papers.arxiv_2110_00237.sigmaReal_ie2_exact_switch`, factored through
  `Papers.arxiv_2110_00237.sigmaReal_ie2_exact_switch_of_zeta_bounds`.
* Corollary 2.17 (lines 470–477):
  `Papers.arxiv_2110_00237.exists_ap_ie2_gt_then_lt`,
  `Papers.arxiv_2110_00237.exists_ap_ie2_gt_then_lt_exact`.

## Formalization notes

In the proof of Theorem 2.15(i) (line 440 of `main.tex`), the intermediate lower bound writes
`\zeta(s_0)^s / \zeta(s)` where `\zeta(s_0)^{s_0} / \zeta(s)` follows from the preceding step
(or `(an+b)/(cn+d) > \zeta(s_0)` directly yields `\zeta(s_0)^s / \zeta(s)`).
-/

public section

namespace Papers.arxiv_2110_00237

open ArithmeticFunction

section IE2

private lemma sigmaReal_lt_of_re_riemannZeta_mul_lt
    {s : ℝ} (hs : 1 < s) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hzeta : (riemannZeta (s : ℂ)).re * m < k) :
    sigmaReal s m < sigmaReal s k := by
  set z : ℝ := (riemannZeta (s : ℂ)).re
  have hz_gt_one : 1 < z := Real.one_lt_re_riemannZeta hs
  have hz_pos : 0 < z := zero_lt_one.trans hz_gt_one
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_lt_k : (m : ℝ) < k := by nlinarith
  have hratio_pos : 0 < (m : ℝ) / k := div_pos hm_pos hk_pos
  have hratio_le_one : (m : ℝ) / k ≤ 1 := (div_le_one hk_pos).mpr hm_lt_k.le
  have hrpow_le : ((m : ℝ) / k) ^ s ≤ (m : ℝ) / k := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le_one hs.le
  rw [Real.div_rpow hm_pos.le hk_pos.le] at hrpow_le
  have hks_pos : (0 : ℝ) < (k : ℝ) ^ s := Real.rpow_pos_of_pos hk_pos s
  have hms_pos : (0 : ℝ) < (m : ℝ) ^ s := Real.rpow_pos_of_pos hm_pos s
  have hmul_lt : z * (m : ℝ) ^ s < (k : ℝ) ^ s := by
    have h1 : z * ((m : ℝ) ^ s / (k : ℝ) ^ s) ≤ z * ((m : ℝ) / k) :=
      mul_le_mul_of_nonneg_left hrpow_le hz_pos.le
    have h2 : z * ((m : ℝ) / k) < 1 := by
      rw [mul_div_assoc', div_lt_one hk_pos]
      exact hzeta
    have h3 : z * ((m : ℝ) ^ s / (k : ℝ) ^ s) < 1 := h1.trans_lt h2
    rw [mul_div_assoc', div_lt_one hks_pos] at h3
    exact h3
  have hleft : sigmaReal s m ≤ z * (m : ℝ) ^ s := by
    have hdiv := sigmaReal_div_rpow_le_re_riemannZeta hs hm.ne'
    exact (div_le_iff₀ hms_pos).mp hdiv
  have hright : (k : ℝ) ^ s ≤ sigmaReal s k := by
    have hdiv := one_le_sigmaReal_div_rpow s hk.ne'
    exact (one_le_div hks_pos).mp hdiv
  exact hleft.trans_lt (hmul_lt.trans_le hright)

private lemma mul_cross_le_of_det_lt {a b c d n₁ n₂ : ℕ}
    (hdet : b * c < a * d) (hn : n₁ ≤ n₂) :
    (a * n₁ + b) * (c * n₂ + d) ≤ (a * n₂ + b) * (c * n₁ + d) := by
  have hsub : b * c + 1 ≤ a * d := hdet
  nlinarith

private lemma re_riemannZeta_le_of_le {s₀ s : ℝ} (hs₀ : 1 < s₀) (hs : s₀ ≤ s) :
    (riemannZeta (s : ℂ)).re ≤ (riemannZeta (s₀ : ℂ)).re := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact le_rfl
  · exact (Real.strictAntiOn_re_riemannZeta hs₀ (hs₀.trans hlt) hlt).le

private lemma sigmaReal_lt_of_cross_le_of_zeta_mul_lt
    {s₀ s : ℝ} (hs₀ : 1 < s₀) (hs : s₀ ≤ s) {x₁ y₁ x₂ y₂ : ℕ}
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hcross : x₁ * y₂ ≤ x₂ * y₁)
    (hzeta : (riemannZeta (s₀ : ℂ)).re * x₂ < y₂) :
    sigmaReal s x₁ < sigmaReal s y₁ := by
  set z₀ : ℝ := (riemannZeta (s₀ : ℂ)).re
  have hz₀ : 1 < z₀ := Real.one_lt_re_riemannZeta hs₀
  have hcross_r : (x₁ : ℝ) * y₂ ≤ (x₂ : ℝ) * y₁ := by exact_mod_cast hcross
  have hy₁_r : (0 : ℝ) < y₁ := Nat.cast_pos.mpr hy₁
  have hy₂_r : (0 : ℝ) < y₂ := Nat.cast_pos.mpr hy₂
  have hz₁ : z₀ * x₁ < y₁ := by
    have h1 : (z₀ * x₁) * y₂ < (y₁ : ℝ) * y₂ := by
      calc (z₀ * x₁) * y₂ = z₀ * ((x₁ : ℝ) * y₂) := by ring
        _ ≤ z₀ * ((x₂ : ℝ) * y₁) := mul_le_mul_of_nonneg_left hcross_r (zero_lt_one.trans hz₀).le
        _ = (z₀ * x₂) * y₁ := by ring
        _ < (y₂ : ℝ) * y₁ := mul_lt_mul_of_pos_right hzeta hy₁_r
        _ = (y₁ : ℝ) * y₂ := mul_comm (y₂ : ℝ) y₁
    exact lt_of_mul_lt_mul_right h1 hy₂_r.le
  have hz_le : (riemannZeta (s : ℂ)).re ≤ z₀ := re_riemannZeta_le_of_le hs₀ hs
  have hzs : (riemannZeta (s : ℂ)).re * x₁ < y₁ :=
    (mul_le_mul_of_nonneg_right hz_le (Nat.cast_nonneg x₁)).trans_lt hz₁
  exact sigmaReal_lt_of_re_riemannZeta_mul_lt (hs₀.trans_le hs) hx₁ hy₁ hzs

/-- Uniform-`s₀` single-sign-change theorem: for `s₀ > 1`, `M ≥ 1`, and naturals `a, b, c, d`
satisfying `1 ≤ c`, `c * Re ζ(s₀) < a`, and
`Re ζ(s₀) * b + (M + 1) * (a * Re ζ(s₀) - c) ≤ d`, we have `c < a`, `0 < c`, `b * c < a * d`,
`sigmaReal s (a * n + b) < sigmaReal s (c * n + d)` for all `s ≥ s₀` and `1 ≤ n ≤ M`, and
`sigmaReal s (a * n + b) > sigmaReal s (c * n + d)` for all `s ≥ s₀` and `n ≥ N` for some
uniform `N ≥ 1`. -/
theorem sigmaReal_ie2_uniform_s0
    {s₀ : ℝ} (hs₀ : 1 < s₀) {M : ℕ} (hM : 1 ≤ M) {a b c d : ℕ} (hc : 1 ≤ c)
    (ha_gt : (c : ℝ) * (riemannZeta (s₀ : ℂ)).re < a)
    (hd_ge : (riemannZeta (s₀ : ℂ)).re * b +
      ((M : ℝ) + 1) * ((a : ℝ) * (riemannZeta (s₀ : ℂ)).re - c) ≤ d) :
    c < a ∧ 0 < c ∧ b * c < a * d ∧
      (∀ s, s₀ ≤ s → ∀ n, 1 ≤ n → n ≤ M →
        sigmaReal s (a * n + b) < sigmaReal s (c * n + d)) ∧
      (∃ N : ℕ, 1 ≤ N ∧ ∀ s, s₀ ≤ s → ∀ n, N ≤ n →
        sigmaReal s (a * n + b) > sigmaReal s (c * n + d)) := by
  set z₀ : ℝ := (riemannZeta (s₀ : ℂ)).re
  have hz₀ : 1 < z₀ := Real.one_lt_re_riemannZeta hs₀
  have hc_pos : 0 < c := hc
  have hca : c < a := by
    have hcr : (c : ℝ) < a := by
      have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.mpr hc
      nlinarith
    exact Nat.cast_lt.mp hcr
  have hbd : b < d := by
    have haz_sub : 0 < (a : ℝ) * z₀ - c := by
      have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.mpr hc
      nlinarith
    have hM_ge : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
    have hbr : (b : ℝ) < d := by
      have hmul : 0 < ((M : ℝ) + 1) * ((a : ℝ) * z₀ - c) :=
        mul_pos (by linarith) haz_sub
      have hbz : (b : ℝ) ≤ z₀ * b := by
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        nlinarith
      linarith
    exact Nat.cast_lt.mp hbr
  have hdet : b * c < a * d := by
    calc b * c < d * c := (Nat.mul_lt_mul_right hc_pos).mpr hbd
      _ ≤ d * a := Nat.mul_le_mul_left d hca.le
      _ = a * d := mul_comm d a
  have hleft_M : z₀ * ↑(a * M + b) < ↑(c * M + d) := by
    have haz_sub : 0 < (a : ℝ) * z₀ - c := by
      have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.mpr hc
      nlinarith
    push_cast
    linarith
  have hsmall : ∀ s, s₀ ≤ s → ∀ n, 1 ≤ n → n ≤ M →
      sigmaReal s (a * n + b) < sigmaReal s (c * n + d) := by
    intro s hs n hn1 hnM
    exact sigmaReal_lt_of_cross_le_of_zeta_mul_lt hs₀ hs (by nlinarith) (by nlinarith)
      (by nlinarith) (mul_cross_le_of_det_lt hdet hnM) hleft_M
  have hlarge : ∃ N : ℕ, 1 ≤ N ∧ ∀ s, s₀ ≤ s → ∀ n, N ≤ n →
      sigmaReal s (a * n + b) > sigmaReal s (c * n + d) := by
    have hslope_pos : 0 < (a : ℝ) - (c : ℝ) * z₀ := sub_pos.mpr ha_gt
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((d : ℝ) * z₀ - b) / ((a : ℝ) - (c : ℝ) * z₀))
    refine ⟨max N₀ 1, le_max_right N₀ 1, fun s hs n hn ↦ ?_⟩
    have hs1 : 1 < s := hs₀.trans_le hs
    have hn_N₀ : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn)
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hdiv : ((d : ℝ) * z₀ - b) / ((a : ℝ) - (c : ℝ) * z₀) < n := hN₀.trans_le hn_N₀
    have hmul := (div_lt_iff₀ hslope_pos).mp hdiv
    have hzn : z₀ * ↑(c * n + d) < ↑(a * n + b) := by
      push_cast
      linarith
    have hz_le : (riemannZeta (s : ℂ)).re ≤ z₀ := re_riemannZeta_le_of_le hs₀ hs
    have hcn_pos : 0 < c * n + d := by nlinarith
    have han_pos : 0 < a * n + b := by nlinarith
    have hzs : (riemannZeta (s : ℂ)).re * ↑(c * n + d) < ↑(a * n + b) := by
      have hcn_r : (0 : ℝ) ≤ ↑(c * n + d) := Nat.cast_nonneg _
      exact (mul_le_mul_of_nonneg_right hz_le hcn_r).trans_lt hzn
    exact sigmaReal_lt_of_re_riemannZeta_mul_lt hs1 hcn_pos han_pos hzs
  exact ⟨hca, hc_pos, hdet, hsmall, hlarge⟩

/-- Exact-switch criterion from explicit `Re ζ(s₀)` bounds: if `s₀ > 1`, `b * c < a * d`,
`Re ζ(s₀) * (a * M + b) < c * M + d`, and `Re ζ(s₀) * (c * (M + 1) + d) < a * (M + 1) + b`,
then for every `s ≥ s₀`, `sigmaReal s (a * n + b) < sigmaReal s (c * n + d)` for all
`1 ≤ n ≤ M` and `sigmaReal s (a * n + b) > sigmaReal s (c * n + d)` for all `n ≥ M + 1`. -/
theorem sigmaReal_ie2_exact_switch_of_zeta_bounds
    {s₀ : ℝ} (hs₀ : 1 < s₀) {M a b c d : ℕ} (hdet : b * c < a * d)
    (hleft : (riemannZeta (s₀ : ℂ)).re * (a * M + b) < c * M + d)
    (hright : (riemannZeta (s₀ : ℂ)).re * (c * (M + 1) + d) < a * (M + 1) + b) :
    ∀ s, s₀ ≤ s →
      (∀ n, 1 ≤ n → n ≤ M → sigmaReal s (a * n + b) < sigmaReal s (c * n + d)) ∧
      (∀ n, M + 1 ≤ n → sigmaReal s (a * n + b) > sigmaReal s (c * n + d)) := by
  have had_pos : 0 < a * d := Nat.zero_lt_of_lt hdet
  have ha_pos : 0 < a := Nat.pos_of_mul_pos_right had_pos
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_left had_pos
  have hleft' : (riemannZeta (s₀ : ℂ)).re * ↑(a * M + b) < ↑(c * M + d) := by
    push_cast
    exact hleft
  have hright' : (riemannZeta (s₀ : ℂ)).re * ↑(c * (M + 1) + d) < ↑(a * (M + 1) + b) := by
    push_cast
    exact hright
  intro s hs
  refine ⟨fun n hn1 hnM ↦ ?_, fun n hn_ge ↦ ?_⟩
  · exact sigmaReal_lt_of_cross_le_of_zeta_mul_lt hs₀ hs (by nlinarith) (by nlinarith)
      (by nlinarith) (mul_cross_le_of_det_lt hdet hnM) hleft'
  · have hcross : (c * n + d) * (a * (M + 1) + b) ≤ (c * (M + 1) + d) * (a * n + b) := by
      have h := mul_cross_le_of_det_lt hdet hn_ge
      nlinarith
    exact sigmaReal_lt_of_cross_le_of_zeta_mul_lt hs₀ hs (by nlinarith) (by nlinarith)
      (by nlinarith) hcross hright'

/-- Exact-switching single-sign-change theorem: for `M ≥ 1` and naturals `a, b, c, d, q₁, q₂`
with `1 ≤ b < c`, `2 * c < a`, `0 < q₁ < q₂`, `Nat.Coprime q₁ q₂`, `q₂ ∣ a - c`, and
`(d : ℝ) = ((M : ℝ) + (q₁ : ℝ) / q₂) * ((a : ℝ) - c) + b`, we have `c < a`, `0 < c`,
`b * c < a * d`, and there exists `s₀ > 1` such that for every `s ≥ s₀`,
`sigmaReal s (a * n + b) < sigmaReal s (c * n + d)` for all `1 ≤ n ≤ M` and
`sigmaReal s (a * n + b) > sigmaReal s (c * n + d)` for all `n ≥ M + 1`. -/
theorem sigmaReal_ie2_exact_switch
    {M : ℕ} (hM : 1 ≤ M) {a b c d q₁ q₂ : ℕ} (hb : 1 ≤ b) (hbc : b < c) (h2ca : 2 * c < a)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) (hq_cop : Nat.Coprime q₁ q₂) (hq₂_dvd : q₂ ∣ a - c)
    (hd_eq : (d : ℝ) = ((M : ℝ) + (q₁ : ℝ) / q₂) * ((a : ℝ) - c) + b) :
    c < a ∧ 0 < c ∧ b * c < a * d ∧
      ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s, s₀ ≤ s →
        (∀ n, 1 ≤ n → n ≤ M → sigmaReal s (a * n + b) < sigmaReal s (c * n + d)) ∧
        (∀ n, M + 1 ≤ n → sigmaReal s (a * n + b) > sigmaReal s (c * n + d)) := by
  have hc_pos : 0 < c := by omega
  have hca : c < a := by omega
  have hq₂_pos : 0 < q₂ := hq₁.trans hq₁₂
  let q : ℚ := ⟨(q₁ : ℤ), q₂, hq₂_pos.ne', by simpa using hq_cop⟩
  have hq_real : (q : ℝ) = (q₁ : ℝ) / q₂ := by
    rw [Rat.cast_def]
    simp [q]
  have hq_pos : (0 : ℝ) < q := by
    rw [hq_real]
    exact div_pos (Nat.cast_pos.mpr hq₁) (Nat.cast_pos.mpr hq₂_pos)
  have hq_lt_one : (q : ℝ) < 1 := by
    rw [hq_real]
    exact (div_lt_one (Nat.cast_pos.mpr hq₂_pos)).mpr (Nat.cast_lt.mpr hq₁₂)
  have hac_pos : (0 : ℝ) < (a : ℝ) - c := sub_pos.mpr (Nat.cast_lt.mpr hca)
  have hk_mul : q₂ * ((a - c) / q₂) = a - c := Nat.mul_div_cancel' hq₂_dvd
  have hac_real : (a : ℝ) - c = (q₂ : ℝ) * ((a - c) / q₂ : ℕ) := by
    have hcast : ((a - c : ℕ) : ℝ) = ((q₂ * ((a - c) / q₂) : ℕ) : ℝ) := by rw [hk_mul]
    rw [Nat.cast_sub hca.le, Nat.cast_mul] at hcast
    exact hcast
  have hd_nat_real : (d : ℝ) = ((M * (a - c) + q₁ * ((a - c) / q₂) + b : ℕ) : ℝ) := by
    have hq₂_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂_pos.ne'
    calc (d : ℝ) = ((M : ℝ) + q) * ((a : ℝ) - c) + b := by rw [hd_eq, hq_real]
      _ = (M : ℝ) * ((a : ℝ) - c) + (q : ℝ) * ((a : ℝ) - c) + b := by ring
      _ = (M : ℝ) * ((a - c : ℕ) : ℝ) +
          ((q₁ : ℝ) / q₂) * ((q₂ : ℝ) * ((a - c) / q₂ : ℕ)) + b := by
          rw [Nat.cast_sub hca.le, hq_real, ← hac_real]
      _ = ((M * (a - c) + q₁ * ((a - c) / q₂) + b : ℕ) : ℝ) := by
          push_cast
          field_simp [hq₂_ne]
  have hd_nat : d = M * (a - c) + q₁ * ((a - c) / q₂) + b := Nat.cast_injective hd_nat_real
  have hMa : 0 < M * (a - c) := Nat.mul_pos hM (Nat.sub_pos_of_lt hca)
  have hbd : b < d := by omega
  have hdet : b * c < a * d := by
    calc b * c < d * c := (Nat.mul_lt_mul_right hc_pos).mpr hbd
      _ ≤ d * a := Nat.mul_le_mul_left d hca.le
      _ = a * d := mul_comm d a
  let f : ℝ → ℝ := fun x ↦ ((d : ℝ) - (b : ℝ) * x) / ((a : ℝ) * x - (c : ℝ))
  let g : ℝ → ℝ := fun x ↦ ((d : ℝ) * x - (b : ℝ)) / ((a : ℝ) - (c : ℝ) * x)
  have hf1_eq : f 1 = (M : ℝ) + q := by
    simp only [f, mul_one]
    have hsub : (d : ℝ) - b = ((M : ℝ) + q) * ((a : ℝ) - c) := by
      rw [hd_eq, hq_real]
      ring
    rw [hsub, mul_div_cancel_right₀ _ hac_pos.ne']
  have hg1_eq : g 1 = (M : ℝ) + q := by
    simp only [g, mul_one]
    have hsub : (d : ℝ) - b = ((M : ℝ) + q) * ((a : ℝ) - c) := by
      rw [hd_eq, hq_real]
      ring
    rw [hsub, mul_div_cancel_right₀ _ hac_pos.ne']
  have hf1_gt : (M : ℝ) < f 1 := by linarith
  have hg1_lt : g 1 < (M : ℝ) + 1 := by linarith
  have hf_cont : ContinuousAt f 1 := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    · exact (continuousAt_const.mul continuousAt_id).sub continuousAt_const
    · simpa using hac_pos.ne'
  have hg_cont : ContinuousAt g 1 := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_const.mul continuousAt_id).sub continuousAt_const
    · exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    · simpa using hac_pos.ne'
  have hf_tend :
      Filter.Tendsto (fun s : ℝ ↦ f (riemannZeta (s : ℂ)).re) Filter.atTop (nhds (f 1)) :=
    hf_cont.tendsto.comp Real.tendsto_re_riemannZeta_atTop
  have hg_tend :
      Filter.Tendsto (fun s : ℝ ↦ g (riemannZeta (s : ℂ)).re) Filter.atTop (nhds (g 1)) :=
    hg_cont.tendsto.comp Real.tendsto_re_riemannZeta_atTop
  have hev_s : ∀ᶠ s : ℝ in Filter.atTop, 1 < s := Filter.eventually_gt_atTop 1
  have hev_z2 : ∀ᶠ s : ℝ in Filter.atTop, (riemannZeta (s : ℂ)).re < 2 :=
    Real.tendsto_re_riemannZeta_atTop.eventually (Iio_mem_nhds (by norm_num))
  have hev_f : ∀ᶠ s : ℝ in Filter.atTop, (M : ℝ) < f (riemannZeta (s : ℂ)).re :=
    hf_tend.eventually (Ioi_mem_nhds hf1_gt)
  have hev_g : ∀ᶠ s : ℝ in Filter.atTop, g (riemannZeta (s : ℂ)).re < (M : ℝ) + 1 :=
    hg_tend.eventually (Iio_mem_nhds hg1_lt)
  obtain ⟨s₀, hs₀, hz₀_lt2, hf_z₀, hg_z₀⟩ :=
    (hev_s.and (hev_z2.and (hev_f.and hev_g))).exists
  have hz₀_gt1 : 1 < (riemannZeta (s₀ : ℂ)).re := Real.one_lt_re_riemannZeta hs₀
  have hden_f : 0 < (a : ℝ) * (riemannZeta (s₀ : ℂ)).re - c := by
    have hcr : (c : ℝ) < a := Nat.cast_lt.mpr hca
    nlinarith
  have hden_g : 0 < (a : ℝ) - (c : ℝ) * (riemannZeta (s₀ : ℂ)).re := by
    have h2cr : 2 * (c : ℝ) < a := by exact_mod_cast h2ca
    nlinarith
  have hleft : (riemannZeta (s₀ : ℂ)).re * (a * M + b) < c * M + d := by
    have h1 := (lt_div_iff₀ hden_f).mp hf_z₀
    linarith
  have hright : (riemannZeta (s₀ : ℂ)).re * (c * (M + 1) + d) < a * (M + 1) + b := by
    have h1 := (div_lt_iff₀ hden_g).mp hg_z₀
    linarith
  exact ⟨hca, hc_pos, hdet, s₀, hs₀,
    sigmaReal_ie2_exact_switch_of_zeta_bounds hs₀ hdet hleft hright⟩

/-- Reversed-direction single-sign-change existence for any given `s₀ > 1` and `M ≥ 1`: there
exist `a, b, c, d, N` with `0 < a < c`, `a * d < b * c`, and `M + 1 ≤ N` such that for all
`s ≥ s₀`, `sigmaReal s (a * n + b) > sigmaReal s (c * n + d)` for `1 ≤ n ≤ M` and
`sigmaReal s (a * n + b) < sigmaReal s (c * n + d)` for `n ≥ N`. -/
theorem exists_ap_ie2_gt_then_lt (s₀ : ℝ) (hs₀ : 1 < s₀) (M : ℕ) (hM : 1 ≤ M) :
    ∃ a b c d N : ℕ, 0 < a ∧ a < c ∧ a * d < b * c ∧ M + 1 ≤ N ∧
      (∀ s, s₀ ≤ s → ∀ n, 1 ≤ n → n ≤ M →
        sigmaReal s (a * n + b) > sigmaReal s (c * n + d)) ∧
      (∀ s, s₀ ≤ s → ∀ n, N ≤ n →
        sigmaReal s (a * n + b) < sigmaReal s (c * n + d)) := by
  obtain ⟨c', hc'⟩ := exists_nat_gt ((riemannZeta (s₀ : ℂ)).re)
  obtain ⟨d', hd'⟩ :=
    exists_nat_ge (((M : ℝ) + 1) * ((c' : ℝ) * (riemannZeta (s₀ : ℂ)).re - 1))
  have ha_gt : (1 : ℕ) * (riemannZeta (s₀ : ℂ)).re < c' := by simpa using hc'
  have hd_ge : (riemannZeta (s₀ : ℂ)).re * (0 : ℕ) +
      ((M : ℝ) + 1) * ((c' : ℝ) * (riemannZeta (s₀ : ℂ)).re - (1 : ℕ)) ≤ d' := by
    simpa using hd'
  obtain ⟨h1c', _, hdet, hsmall, ⟨N₀, hN₀, hlarge⟩⟩ :=
    sigmaReal_ie2_uniform_s0 hs₀ hM (a := c') (b := 0) (c := 1) (d := d') (le_refl 1) ha_gt hd_ge
  refine ⟨1, d', c', 0, max N₀ (M + 1), zero_lt_one, h1c', by nlinarith,
    le_max_right N₀ (M + 1), hsmall,
    fun s hs n hn ↦ hlarge s hs n ((le_max_left N₀ (M + 1)).trans hn)⟩

/-- Reversed-direction exact-switching existence for any given `M ≥ 1`: there exist `a, b, c, d`
and `s₀ > 1` with `0 < a < c` and `a * d < b * c` such that for all `s ≥ s₀`,
`sigmaReal s (a * n + b) > sigmaReal s (c * n + d)` for `1 ≤ n ≤ M` and
`sigmaReal s (a * n + b) < sigmaReal s (c * n + d)` for `n ≥ M + 1`. -/
theorem exists_ap_ie2_gt_then_lt_exact (M : ℕ) (hM : 1 ≤ M) :
    ∃ a b c d : ℕ, ∃ s₀ : ℝ, 1 < s₀ ∧ 0 < a ∧ a < c ∧ a * d < b * c ∧
      (∀ s, s₀ ≤ s →
        (∀ n, 1 ≤ n → n ≤ M → sigmaReal s (a * n + b) > sigmaReal s (c * n + d)) ∧
        (∀ n, M + 1 ≤ n → sigmaReal s (a * n + b) < sigmaReal s (c * n + d))) := by
  have hd_eq : ((4 * M + 3 : ℕ) : ℝ) =
      ((M : ℝ) + ((1 : ℕ) : ℝ) / (2 : ℕ)) * (((6 : ℕ) : ℝ) - (2 : ℕ)) + (1 : ℕ) := by
    push_cast
    ring
  obtain ⟨h26, h02, hdet, s₀, hs₀, hswitch⟩ :=
    sigmaReal_ie2_exact_switch hM (a := 6) (b := 1) (c := 2) (d := 4 * M + 3) (q₁ := 1) (q₂ := 2)
      (le_refl 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd_eq
  exact ⟨2, 4 * M + 3, 6, 1, s₀, hs₀, h02, h26, by omega, hswitch⟩

end IE2

end Papers.arxiv_2110_00237
