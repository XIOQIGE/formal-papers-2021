module

/- Source paper attribution (adapted work):
Title: $L^p$ maximal estimates for quadratic Weyl sums
Authors: Roger Baker
Source: arXiv:2103.05555 (v1), https://arxiv.org/abs/2103.05555
Copyright: Copyright (c) 2021 Roger Baker
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2103_05555.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2103_05555.DiophantineAndMajorArc
import Papers.arxiv_2103_05555.GaussSumBounds
import Papers.arxiv_2103_05555.OddTotientSums
import Papers.arxiv_2103_05555.OscillatoryIntegrals
import Papers.arxiv_2103_05555.UpperBound

/-!
# Sharp Lower Bound and Main Two-Sided Estimate for Quadratic Weyl Sums (`arXiv:2103.05555v1`)

This module formalizes the lower bounds in Section 1 ($p > 4$) and Section 4 ($1 \le p \le 4$,
`main.tex:366-431`) and combines them with `UpperBound` to prove the main theorem
(unnumbered Theorem, Eq. (1.2)) of Roger Baker, *$L^p$ maximal estimates for quadratic Weyl sums*
(`arXiv:2103.05555v1`):

- `Papers.arxiv_2103_05555.lowerArcInterval`: the major-arc interval
  $J(q, a_1) = [a_1/q + 15/N, a_1/q + 16/N]$.
- `Papers.arxiv_2103_05555.lowerPhaseTime`: the rational phase shift
  $v(x) = 1/q - (x - a_1/q)/N$ on $J(q, a_1)$.
- `Papers.arxiv_2103_05555.norm_quadWeylSum_lowerPhaseTime_ge`: pointwise lower bound
  $|S(x, v(x))| \ge \frac{1}{22} N q^{-1/2}$ on $J(q, a_1)$.
- `Papers.arxiv_2103_05555.quadWeylMaxMoment_ge_lower`: unified lower bound
  $M_p(N) \ge C N^{a(p)} (\log N)^{b(p)}$ for every real $p \ge 1$.
- `Papers.arxiv_2103_05555.quadWeylMaxMoment_order_of_magnitude`: the main two-sided theorem
  $c_1 N^{a(p)} (\log N)^{b(p)} \le M_p(N) \le c_2 N^{a(p)} (\log N)^{b(p)}$ for all $p \ge 1$.

## Main declarations

- `Papers.arxiv_2103_05555.lowerArcInterval`, `Papers.arxiv_2103_05555.lowerPhaseTime`
- `Papers.arxiv_2103_05555.lowerArcInterval_subset_Ioc`,
  `Papers.arxiv_2103_05555.pairwiseDisjoint_lowerArcInterval`
- `Papers.arxiv_2103_05555.norm_quadWeylSum_lowerPhaseTime_ge`
- `Papers.arxiv_2103_05555.quadWeylMaxMoment_ge_lower`
- `Papers.arxiv_2103_05555.quadWeylMaxMoment_order_of_magnitude`

## Source correspondence

- `main.tex` (`arXiv:2103.05555v1`):
  - Section 1 ($p > 4$ lower bound on $[0, 10^{-6} N^{-1}]$, line 142):
    `Papers.arxiv_2103_05555.quadWeylMaxMoment_ge_lower`.
  - Section 4 (`J(q, a_1)`, `v(x)`, Eq. (1.4), Eqs. (4.1)--(4.5),
    lines 368--431): `Papers.arxiv_2103_05555.lowerArcInterval`,
    `Papers.arxiv_2103_05555.lowerPhaseTime`,
    `Papers.arxiv_2103_05555.lowerArcInterval_subset_Ioc`,
    `Papers.arxiv_2103_05555.pairwiseDisjoint_lowerArcInterval`,
    `Papers.arxiv_2103_05555.norm_quadWeylSum_lowerPhaseTime_ge`,
    `Papers.arxiv_2103_05555.quadWeylMaxMoment_ge_lower`.
  - Section 1 Main Theorem (unnumbered Theorem, Eq. (1.2), lines 124--140):
    `Papers.arxiv_2103_05555.quadWeylMaxMoment_order_of_magnitude`.

## Formalization Notes

- In Eq. (1.6) / Section 4, the lower bound $|I(\beta_1, -\beta_1/N)| \ge N / 11$ holds
  via `Papers.arxiv_2103_05555.norm_quadOscIntegral_sub_sq_ge` using the repaired Fresnel
  asymptotic `Papers.arxiv_2103_05555.integral_stdExp_mul_sq_eq`.
- `Papers.arxiv_2103_05555.quadWeylMaxMoment_ge_lower` and
  `Papers.arxiv_2103_05555.quadWeylMaxMoment_order_of_magnitude` state `2 ≤ N` explicitly:
  because $\log 1 = 0$, at $N = 1$ and $p = 4$ we have $M_4(1) = 1 > 0 = 1^{a(4)} (\log 1)^{b(4)}$,
  so $N \ge 2$ is required for the unified bound in Eq. (1.2).
-/

public section

namespace Papers.arxiv_2103_05555

/-! ### Major-arc intervals $J(q, a_1)$ and phase choice $v(x)$ for $1 \le p \le 4$ -/

/-- Major-arc interval $J(q, a_1) = [a_1/q + 15/N, a_1/q + 16/N]$ used in the lower bound
construction for $1 \le p \le 4$. -/
noncomputable def lowerArcInterval (N q : ℕ) (a₁ : ℤ) : Set ℝ :=
  Set.Icc ((a₁ : ℝ) / q + 15 / (N : ℝ)) ((a₁ : ℝ) / q + 16 / (N : ℝ))

/-- Definitional formula for `Papers.arxiv_2103_05555.lowerArcInterval`. -/
theorem lowerArcInterval_def (N q : ℕ) (a₁ : ℤ) :
    lowerArcInterval N q a₁ =
      Set.Icc ((a₁ : ℝ) / q + 15 / (N : ℝ)) ((a₁ : ℝ) / q + 16 / (N : ℝ)) := by
  rfl

/-- Rational phase shift $v(x) = 1/q - (x - a_1/q)/N$ on $J(q, a_1)$. -/
noncomputable def lowerPhaseTime (N q : ℕ) (a₁ : ℤ) (x : ℝ) : ℝ :=
  1 / (q : ℝ) - (x - (a₁ : ℝ) / q) / (N : ℝ)

/-- Definitional formula for `Papers.arxiv_2103_05555.lowerPhaseTime`. -/
theorem lowerPhaseTime_def (N q : ℕ) (a₁ : ℤ) (x : ℝ) :
    lowerPhaseTime N q a₁ x = 1 / (q : ℝ) - (x - (a₁ : ℝ) / q) / (N : ℝ) := by
  rfl

/-- Each major-arc interval $J(q, a_1)$ lies inside $(0, 1]$ when $N \ge 256$,
$3 \le q \le N^{1/2}/6$, $1 \le a_1 \le q$, and $\gcd(a_1, q) = 1$. -/
theorem lowerArcInterval_subset_Ioc {N q a₁ : ℕ} (hN : 256 ≤ N) (hq3 : 3 ≤ q)
    (hq_hi : (q : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / 6) (ha₁_lo : 1 ≤ a₁) (ha₁_hi : a₁ ≤ q)
    (hcop : Nat.Coprime a₁ q) :
    lowerArcInterval N q (a₁ : ℤ) ⊆ Set.Ioc (0 : ℝ) 1 := by
  have hNp : (0 : ℝ) < N := by positivity
  have hqp : (0 : ℝ) < q := by positivity
  have ha₁_lt : a₁ < q := by
    refine lt_of_le_of_ne ha₁_hi fun heq ↦ ?_
    subst heq
    rw [Nat.coprime_self] at hcop
    omega
  have ha₁_le_qm1 : (a₁ : ℝ) ≤ (q : ℝ) - 1 := by
    have h1 : (a₁ : ℝ) + 1 ≤ q := by exact_mod_cast (ha₁_lt : a₁ + 1 ≤ q)
    linarith
  have hsqrtN_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / 16 := by
    have h16 : (16 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hNp.le]
      exact_mod_cast (by omega : 256 ≤ N)
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNp.le
    rw [← Real.sqrt_eq_rpow]
    nlinarith
  have h16N_le_invq : 16 / (N : ℝ) ≤ 1 / (q : ℝ) := by
    have hq_le : 16 * (q : ℝ) ≤ (N : ℝ) := by linarith
    rw [div_le_div_iff₀ hNp hqp]
    linarith
  intro x hx
  rw [lowerArcInterval_def, Set.mem_Icc] at hx
  rw [Set.mem_Ioc]
  refine ⟨?_, ?_⟩
  · have h1 : (0 : ℝ) < ((a₁ : ℤ) : ℝ) / q := by positivity
    have h2 : (0 : ℝ) < 15 / (N : ℝ) := by positivity
    linarith [hx.1]
  · have h1 : ((a₁ : ℤ) : ℝ) / q ≤ ((q : ℝ) - 1) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by simpa using ha₁_le_qm1) hqp.le
    have h2 : ((q : ℝ) - 1) / (q : ℝ) + 1 / (q : ℝ) = 1 := by
      field_simp [hqp.ne']
      ring
    linarith [hx.2, h16N_le_invq]

/-- Distinct reduced fractions $a_1 / q_1 \ne a_2 / q_2$ with $1 \le q_1, q_2 \le N^{1/2}/6$
produce pairwise disjoint intervals $J(q_1, a_1)$ and $J(q_2, a_2)$. -/
theorem pairwiseDisjoint_lowerArcInterval {N : ℕ} (hN : 1 ≤ N)
    {p₁ p₂ : Σ _ : ℕ, ℕ}
    (hq₁_lo : 1 ≤ p₁.1) (hq₁_hi : (p₁.1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / 6)
    (hcop₁ : Nat.Coprime p₁.2 p₁.1)
    (hq₂_lo : 1 ≤ p₂.1) (hq₂_hi : (p₂.1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / 6)
    (hcop₂ : Nat.Coprime p₂.2 p₂.1)
    (hne : p₁ ≠ p₂) :
    Disjoint (lowerArcInterval N p₁.1 (p₁.2 : ℤ)) (lowerArcInterval N p₂.1 (p₂.2 : ℤ)) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq₁p : (0 : ℝ) < p₁.1 := Nat.cast_pos.mpr hq₁_lo
  have hq₂p : (0 : ℝ) < p₂.1 := Nat.cast_pos.mpr hq₂_lo
  have hcross_ne : (p₁.2 : ℤ) * (p₂.1 : ℤ) ≠ (p₂.2 : ℤ) * (p₁.1 : ℤ) := by
    intro heq
    have hdvd1 : p₁.1 ∣ p₁.2 * p₂.1 := Int.ofNat_dvd.mp (by
      rw [Int.natCast_mul, heq]
      exact dvd_mul_left _ _)
    have hdvd2 : p₂.1 ∣ p₂.2 * p₁.1 := Int.ofNat_dvd.mp (by
      rw [Int.natCast_mul, ← heq]
      exact dvd_mul_left _ _)
    have hq12 : p₁.1 ∣ p₂.1 := hcop₁.symm.dvd_of_dvd_mul_left hdvd1
    have hq21 : p₂.1 ∣ p₁.1 := hcop₂.symm.dvd_of_dvd_mul_left hdvd2
    have hq_eq : p₁.1 = p₂.1 := Nat.dvd_antisymm hq12 hq21
    have ha_eq : p₁.2 = p₂.2 := by
      have hmul : p₁.2 * p₁.1 = p₂.2 * p₁.1 := by
        exact_mod_cast (by simpa [hq_eq] using heq)
      exact Nat.eq_of_mul_eq_mul_right hq₁_lo hmul
    rcases p₁ with ⟨q₁, a₁⟩
    rcases p₂ with ⟨q₂, a₂⟩
    dsimp at hq_eq ha_eq
    subst hq_eq ha_eq
    exact hne rfl
  have hcross_ge1 : (1 : ℝ) ≤ |((p₁.2 : ℤ) : ℝ) * (p₂.1 : ℝ) - ((p₂.2 : ℤ) : ℝ) * (p₁.1 : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hcross_ne)
    exact_mod_cast h1
  have hq_prod : (p₁.1 : ℝ) * (p₂.1 : ℝ) ≤ (N : ℝ) / 36 := by
    have hsq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hNp.le]
      norm_num
    nlinarith
  have hsep : 36 / (N : ℝ) ≤ |((p₁.2 : ℤ) : ℝ) / p₁.1 - ((p₂.2 : ℤ) : ℝ) / p₂.1| := by
    have hrew : ((p₁.2 : ℤ) : ℝ) / p₁.1 - ((p₂.2 : ℤ) : ℝ) / p₂.1 =
        (((p₁.2 : ℤ) : ℝ) * (p₂.1 : ℝ) - ((p₂.2 : ℤ) : ℝ) * (p₁.1 : ℝ)) /
          ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
      field_simp [hq₁p.ne', hq₂p.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hq₁p hq₂p)]
    calc 36 / (N : ℝ) = 1 / ((N : ℝ) / 36) := by field_simp [hNp.ne']
      _ ≤ 1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hq₁p hq₂p) hq_prod
      _ ≤ |((p₁.2 : ℤ) : ℝ) * (p₂.1 : ℝ) - ((p₂.2 : ℤ) : ℝ) * (p₁.1 : ℝ)| /
            ((p₁.1 : ℝ) * (p₂.1 : ℝ)) :=
          div_le_div_of_nonneg_right hcross_ge1 (by positivity)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [lowerArcInterval_def, Set.mem_Icc] at hx₁ hx₂
  have hdiff_lt : |((p₁.2 : ℤ) : ℝ) / p₁.1 - ((p₂.2 : ℤ) : ℝ) / p₂.1| ≤ 1 / (N : ℝ) := by
    have hsub1 : (16 : ℝ) / N - 15 / N = 1 / N := by ring
    rw [abs_le]
    constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2, hsub1]
  have hsub2 : (36 : ℝ) / N - 1 / N = 35 / N := by ring
  linarith [show (0 : ℝ) < 35 / (N : ℝ) by positivity, hsep, hdiff_lt, hsub2]

/-- Pointwise lower bound on $J(q, a_1)$ (Eq. (4.3)): for $N \ge 10^{12}$, odd $q$ with
$3 \le q \le N^{1/2}/6$, $1 \le a_1 \le q$, and $x \in J(q, a_1)$, we have
$v(x) \in [0, 1]$ and $|S(x, v(x))| \ge \frac{1}{22} N q^{-1/2}$. -/
theorem norm_quadWeylSum_lowerPhaseTime_ge {N q : ℕ} (hN : 10 ^ 12 ≤ N) (hq3 : 3 ≤ q)
    (hq_odd : Odd q) (hq_hi : (q : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / 6) (a₁ : ℤ)
    {x : ℝ} (hx : x ∈ lowerArcInterval N q a₁) :
    lowerPhaseTime N q a₁ x ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 / 22 : ℝ) * (N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ‖quadWeylSum N x (lowerPhaseTime N q a₁ x)‖ := by
  have hN_ge1 : 1 ≤ N := by omega
  have hq_ge1 : 1 ≤ q := by omega
  have hNp : (0 : ℝ) < N := by positivity
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge1
  have hqp : (0 : ℝ) < q := by positivity
  have h3q : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  rw [lowerArcInterval_def, Set.mem_Icc] at hx
  let β₁ : ℝ := x - (a₁ : ℝ) / q
  let β₂ : ℝ := -β₁ / (N : ℝ)
  have hβ₁_lo : 15 / (N : ℝ) ≤ β₁ := by dsimp [β₁]; linarith [hx.1]
  have hβ₁_hi : β₁ ≤ 16 / (N : ℝ) := by dsimp [β₁]; linarith [hx.2]
  have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le (by positivity) hβ₁_lo
  have hv_mem : lowerPhaseTime N q a₁ x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [lowerPhaseTime_def, Set.mem_Icc]
    have hβ₁N_hi : β₁ / (N : ℝ) ≤ 16 / (N : ℝ) ^ 2 := by
      calc β₁ / (N : ℝ) ≤ (16 / (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hβ₁_hi hNp.le
        _ = 16 / (N : ℝ) ^ 2 := by rw [div_div, sq]
    have h16N2_le_invq : 16 / (N : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
      have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by
        have hsqrt : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le h1N (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one _)
        linarith
      have h16_le_N : (16 : ℝ) ≤ N := by exact_mod_cast (by omega : 16 ≤ N)
      rw [div_le_div_iff₀ (by positivity) hqp]
      nlinarith only [hq_le_N, h16_le_N, hNp]
    refine ⟨?_, ?_⟩
    · dsimp [β₁] at hβ₁N_hi
      linarith
    · have hinvq_le1 : 1 / (q : ℝ) ≤ 1 := (div_le_one hqp).mpr (by linarith)
      have hnn : 0 ≤ (x - (a₁ : ℝ) / q) / (N : ℝ) := by dsimp [β₁] at hβ₁_pos; positivity
      linarith
  have hx_eq : x = (a₁ : ℝ) / q + β₁ := by dsimp [β₁]; ring
  have hv_eq : lowerPhaseTime N q a₁ x = ((1 : ℤ) : ℝ) / q + β₂ := by
    rw [lowerPhaseTime_def]
    dsimp [β₁, β₂]
    push_cast
    ring
  have hmaj := norm_quadWeylSum_sub_major_approx_le N hq_ge1 a₁ 1 hx_eq hv_eq
  have herr_le :
      13 * (q : ℝ) * (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) ≤
        (143 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : |β₁| * (N : ℝ) ≤ 16 := by
      rw [abs_of_pos hβ₁_pos]
      exact (le_div_iff₀ hNp).mp hβ₁_hi
    have h2 : |β₂| * (N : ℝ) ^ 2 ≤ 16 := by
      dsimp [β₂]
      rw [abs_div, abs_neg, abs_of_pos hβ₁_pos, abs_of_pos hNp]
      have hrew : β₁ / (N : ℝ) * (N : ℝ) ^ 2 = β₁ * (N : ℝ) := by
        field_simp [hNp.ne']
      rw [hrew]
      rw [abs_of_pos hβ₁_pos] at h1
      exact h1
    calc 13 * (q : ℝ) * (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2)
        ≤ 13 * ((N : ℝ) ^ (1 / 2 : ℝ) / 6) * (1 + 16 + 16) := by gcongr
      _ = (143 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
  have hq12_le : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / 2 := by
    have h1 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / 4 := by
      linarith [show (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) by positivity]
    have h2 := Real.rpow_le_rpow hqp.le h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have hrhs : ((N : ℝ) ^ (1 / 2 : ℝ) / 4) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) / 2 := by
      rw [Real.div_rpow (by positivity) (by norm_num),
        ← Real.rpow_mul hNp.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
        show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact h2.trans_eq hrhs
  have hN14_ge : 1000 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((10 ^ 12 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2 : (1000 : ℝ) ^ (4 : ℝ) ≤ (N : ℝ) := by
      have h1000 : (1000 : ℝ) ^ (4 : ℝ) = ((10 ^ 12 : ℕ) : ℝ) := by norm_num
      linarith
    have h3 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h3
  have herr_main :
      (143 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤
        (1 / 22 : ℝ) * (N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hq12_pos : 0 < (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hqp _
    rw [Real.rpow_neg hqp.le, ← div_eq_mul_inv, le_div_iff₀ hq12_pos]
    have hN_split : (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hNp, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
    have hN34_split : (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hNp, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
    have hprod_le : (143 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤
        (143 / 4 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hq12_le
        (by positivity : 0 ≤ (143 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ))
      linarith [show (143 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / 2) =
        (143 / 4 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) by ring]
    have hcoeff : (143 / 4 : ℝ) ≤ (1 / 22 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hstep : (143 / 4 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) ≤
        ((1 / 22 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) *
          ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hrhs_eq : ((1 / 22 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) *
          ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) = (1 / 22 : ℝ) * (N : ℝ) := by
      conv_rhs => rw [hN_split, hN34_split]
      ring
    exact hprod_le.trans (hstep.trans_eq hrhs_eq)
  have hmain_ge :
      (1 / 11 : ℝ) * (N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ‖(q : ℂ)⁻¹ * quadModSum q a₁ 1 * quadOscIntegral N β₁ β₂‖ := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
      norm_quadModSum_one_of_odd_eq_rpow hq_odd a₁]
    have hosc := norm_quadOscIntegral_sub_sq_ge hN_ge1 hβ₁_lo hβ₁_hi
    have hq_exp : (q : ℝ)⁻¹ * (q : ℝ) ^ (1 / 2 : ℝ) = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => rw [← Real.rpow_neg_one (q : ℝ)]
      rw [← Real.rpow_add hqp, show -(1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by norm_num]
    calc (1 / 11 : ℝ) * (N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ))
        = ((q : ℝ)⁻¹ * (q : ℝ) ^ (1 / 2 : ℝ)) * ((1 / 11 : ℝ) * (N : ℝ)) := by
            rw [hq_exp]; ring
      _ ≤ ((q : ℝ)⁻¹ * (q : ℝ) ^ (1 / 2 : ℝ)) * ‖quadOscIntegral N β₁ β₂‖ :=
            mul_le_mul_of_nonneg_left hosc (by positivity)
  set M : ℂ := (q : ℂ)⁻¹ * quadModSum q a₁ 1 * quadOscIntegral N β₁ β₂
  have htri := norm_add_le (quadWeylSum N x (lowerPhaseTime N q a₁ x))
    (M - quadWeylSum N x (lowerPhaseTime N q a₁ x))
  rw [add_sub_cancel, norm_sub_rev] at htri
  refine ⟨hv_mem, ?_⟩
  linarith [hmaj.trans (herr_le.trans herr_main), hmain_ge, htri]

/-! ### Lower bounds for $1 \le p \le 4$ and $p > 4$, and main theorem Eq. (1.2) -/

private lemma card_coprime_Icc_eq_totient {q : ℕ} (hq : 2 ≤ q) :
    ((Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  refine ⟨fun ⟨⟨ha1, haq⟩, hcop⟩ ↦ ⟨?_, hcop.symm⟩, fun ⟨haq, hcop⟩ ↦ ⟨⟨?_, haq.le⟩, hcop.symm⟩⟩
  · refine lt_of_le_of_ne haq fun heq ↦ ?_
    subst heq
    rw [Nat.coprime_self] at hcop
    omega
  · refine Nat.pos_of_ne_zero fun heq ↦ ?_
    subst heq
    rw [Nat.coprime_zero_right] at hcop
    omega

private lemma quadWeylMaxMoment_ge_lower_of_gt_four {p : ℝ} (hp : 4 < p) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      C * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p ≤
        quadWeylMaxMoment p N := by
  have hp_pos : 0 < p := by linarith
  refine ⟨(10 : ℝ) ^ (-6 : ℤ) * (1 / 2 : ℝ) ^ p, by positivity, 2, le_rfl, fun {N} hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := by omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge1
  let δ : ℝ := (10 : ℝ) ^ (-6 : ℤ) * (N : ℝ)⁻¹
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_one : δ ≤ 1 := by
    dsimp [δ]
    have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1N
    nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ (-6 : ℤ) by positivity,
      show (10 : ℝ) ^ (-6 : ℤ) ≤ (1 : ℝ) by norm_num]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_quadWeylMax_rpow hp_pos.le N 0 δ)
    (intervalIntegrable_quadWeylMax_rpow hp_pos.le N δ 1)).symm
  have htail_nn : 0 ≤ ∫ x in δ..1, quadWeylMax N x ^ p :=
    intervalIntegral.integral_nonneg hδ_le_one fun x _ ↦
      Real.rpow_nonneg (quadWeylMax_nonneg N x) p
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) δ,
      (1 / 2 : ℝ) ^ p * (N : ℝ) ^ p ≤ quadWeylMax N x ^ p := by
    intro x hx
    have hlip := norm_quadWeylSum_sub_le N x 0 0
    rw [quadWeylSum_zero_right, sub_zero, abs_of_nonneg hx.1] at hlip
    have hpi : 2 * Real.pi * (N : ℝ) ^ 2 * x ≤ (1 / 2 : ℝ) * (N : ℝ) := by
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hx0 : 0 ≤ x := hx.1
      have hx_le : x ≤ (10 : ℝ) ^ (-6 : ℤ) * (N : ℝ)⁻¹ := hx.2
      have h1 : 2 * Real.pi * (N : ℝ) ^ 2 * x ≤
          2 * 3.15 * (N : ℝ) ^ 2 * ((10 : ℝ) ^ (-6 : ℤ) * (N : ℝ)⁻¹) := by
        gcongr
      have h2 : 2 * 3.15 * (N : ℝ) ^ 2 * ((10 : ℝ) ^ (-6 : ℤ) * (N : ℝ)⁻¹) =
          (6.3 * (10 : ℝ) ^ (-6 : ℤ)) * (N : ℝ) := by
        field_simp [hNp.ne']
        ring
      nlinarith [show (6.3 * (10 : ℝ) ^ (-6 : ℤ) : ℝ) ≤ 1 / 2 by norm_num]
    have hsum_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ‖quadWeylSum N x 0‖ := by
      have htri := norm_add_le (quadWeylSum N x 0 - (N : ℂ)) (quadWeylSum N x 0)
      have hnormN : ‖(N : ℂ)‖ = (N : ℝ) := Complex.norm_natCast N
      have hsub : ‖(N : ℂ) - quadWeylSum N x 0‖ = ‖quadWeylSum N x 0 - (N : ℂ)‖ :=
        norm_sub_rev _ _
      have htri' := norm_add_le ((N : ℂ) - quadWeylSum N x 0) (quadWeylSum N x 0)
      simp only [sub_add_cancel, hnormN, hsub] at htri'
      linarith
    have hmax_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ quadWeylMax N x :=
      hsum_ge.trans (norm_quadWeylSum_le_quadWeylMax ⟨le_rfl, zero_le_one⟩)
    have hpow := Real.rpow_le_rpow (by positivity) hmax_ge hp_pos.le
    rwa [Real.mul_rpow (by positivity) hNp.le] at hpow
  have hint_ge := intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
    (intervalIntegrable_quadWeylMax_rpow hp_pos.le N 0 δ) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_ge
  rw [quadWeylMaxMoment_def, hsplit, upperExponent_of_gt hp, logExponent_of_ne hp.ne',
    pow_zero, mul_one]
  have hprod_eq : δ * ((1 / 2 : ℝ) ^ p * (N : ℝ) ^ p) =
      (10 : ℝ) ^ (-6 : ℤ) * (1 / 2 : ℝ) ^ p * (N : ℝ) ^ (p - 1) := by
    dsimp [δ]
    have hN_pow : (N : ℝ)⁻¹ * (N : ℝ) ^ p = (N : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNp]
      congr 1
      ring
    calc (10 : ℝ) ^ (-6 : ℤ) * (N : ℝ)⁻¹ * ((1 / 2 : ℝ) ^ p * (N : ℝ) ^ p)
        = (10 : ℝ) ^ (-6 : ℤ) * (1 / 2 : ℝ) ^ p * ((N : ℝ)⁻¹ * (N : ℝ) ^ p) := by ring
      _ = (10 : ℝ) ^ (-6 : ℤ) * (1 / 2 : ℝ) ^ p * (N : ℝ) ^ (p - 1) := by rw [hN_pow]
  linarith

private lemma quadWeylMaxMoment_ge_lower_of_le_four {p : ℝ} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      C * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p ≤
        quadWeylMaxMoment p N := by
  have hp_pos : 0 < p := by linarith
  obtain ⟨C_dyad, hC_dyad_pos, Y₁, hY₁_ge2, hdyad⟩ := sum_odd_totient_div_rpow_ge (p / 2)
  obtain ⟨C_log, hC_log_pos, Y₂, hY₂_ge2, hlog_sum⟩ := sum_odd_totient_div_sq_ge
  let Y₀ : ℝ := max (max Y₁ Y₂) (max 12 (Real.exp (4 / C_log + 2)))
  let N₀ : ℕ := max (10 ^ 12) (⌈(6 * Y₀) ^ 2⌉₊ + 1)
  let C_final : ℝ := if p < 4 then (1 / 22 : ℝ) ^ p * (C_dyad * (1 / 6 : ℝ) ^ (2 - p / 2))
    else (1 / 22 : ℝ) ^ (4 : ℝ) * (C_log / 8)
  have hC_final_pos : 0 < C_final := by
    dsimp [C_final]
    split_ifs <;> positivity
  refine ⟨C_final, hC_final_pos, N₀, le_trans (by norm_num) (le_max_left _ _), fun {N} hN ↦ ?_⟩
  have hN_1012 : 10 ^ 12 ≤ N := (le_max_left _ _).trans hN
  have hN_256 : 256 ≤ N := by omega
  have hN_ge1 : 1 ≤ N := by omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge1
  let Y : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / 6
  have hY_ge_Y₀ : Y₀ ≤ Y := by
    have h1 : ⌈(6 * Y₀) ^ 2⌉₊ ≤ N := by
      have : ⌈(6 * Y₀) ^ 2⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
      omega
    have h2 : (6 * Y₀) ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le (by norm_num)
      ((le_max_left _ _).trans (le_max_right _ _))
    have h3 : 6 * Y₀ ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le h2
    rw [Real.sqrt_eq_rpow] at h3
    dsimp [Y]
    linarith
  have hY_ge_Y₁ : Y₁ ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY_ge_Y₀
  have hY_ge_Y₂ : Y₂ ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hY_ge_Y₀
  have hY_ge12 : 12 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY_ge_Y₀
  have hY_pos : 0 < Y := by linarith
  let Q : ℕ := ⌊Y⌋₊
  have hQ_ge12 : 12 ≤ Q := Nat.le_floor (by exact_mod_cast hY_ge12)
  let S_q : Finset ℕ := (Finset.Icc 3 Q).filter Odd
  let S_idx : Finset (Σ q : ℕ, ℕ) :=
    S_q.sigma fun q ↦ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q)
  have hmeas_arc : ∀ idx ∈ S_idx, MeasurableSet (lowerArcInterval N idx.1 (idx.2 : ℤ)) :=
    fun _ _ ↦ measurableSet_Icc
  have hsub_Ioc : ∀ idx ∈ S_idx, lowerArcInterval N idx.1 (idx.2 : ℤ) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro idx hidx
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc]
      at hidx
    have hq_hi : (idx.1 : ℝ) ≤ Y := (Nat.le_floor_iff hY_pos.le).mp hidx.1.1.2
    exact lowerArcInterval_subset_Ioc hN_256 hidx.1.1.1 hq_hi hidx.2.1.1 hidx.2.1.2 hidx.2.2
  have hdisj : Set.Pairwise (S_idx : Set (Σ q : ℕ, ℕ))
      (Function.onFun Disjoint
        fun idx : Σ q : ℕ, ℕ ↦ lowerArcInterval N idx.1 (idx.2 : ℤ)) := by
    intro idx₁ hidx₁ idx₂ hidx₂ hne
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter]
      at hidx₁ hidx₂
    have hq₁_hi : (idx₁.1 : ℝ) ≤ Y := (Nat.le_floor_iff hY_pos.le).mp hidx₁.1.1.2
    have hq₂_hi : (idx₂.1 : ℝ) ≤ Y := (Nat.le_floor_iff hY_pos.le).mp hidx₂.1.1.2
    exact pairwiseDisjoint_lowerArcInterval hN_ge1 (by omega) hq₁_hi hidx₁.2.2
      (by omega) hq₂_hi hidx₂.2.2 hne
  let E : Set ℝ := ⋃ idx ∈ S_idx, lowerArcInterval N idx.1 (idx.2 : ℤ)
  have hE_sub : E ⊆ Set.Ioc (0 : ℝ) 1 := Set.iUnion₂_subset hsub_Ioc
  have hf_int_Ioc : MeasureTheory.IntegrableOn (fun x ↦ quadWeylMax N x ^ p) (Set.Ioc (0 : ℝ) 1) :=
    ((continuous_quadWeylMax_rpow hp_pos.le N).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hmono_E : ∫ x in E, quadWeylMax N x ^ p ≤ quadWeylMaxMoment p N := by
    rw [quadWeylMaxMoment_def, intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_mono_set hf_int_Ioc
      (MeasureTheory.ae_of_all _ fun x ↦ Real.rpow_nonneg (quadWeylMax_nonneg N x) p)
      (MeasureTheory.ae_of_all _ fun x hx ↦ hE_sub hx)
  have hbiUnion :=
    MeasureTheory.integral_biUnion_finset (μ := MeasureTheory.volume)
      S_idx hmeas_arc hdisj fun idx hidx ↦ hf_int_Ioc.mono_set (hsub_Ioc idx hidx)
  have hterm_ge : ∀ idx ∈ S_idx,
      (1 / 22 : ℝ) ^ p * (N : ℝ) ^ (p - 1) * ((idx.1 : ℝ) ^ (-(p / 2))) ≤
        ∫ x in lowerArcInterval N idx.1 (idx.2 : ℤ), quadWeylMax N x ^ p := by
    intro idx hidx
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc]
      at hidx
    have hq3 : 3 ≤ idx.1 := hidx.1.1.1
    have hqp : (0 : ℝ) < idx.1 := by positivity
    have hq_hi : (idx.1 : ℝ) ≤ Y := (Nat.le_floor_iff hY_pos.le).mp hidx.1.1.2
    have hlen_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hpt : ∀ x ∈ lowerArcInterval N idx.1 (idx.2 : ℤ),
        (1 / 22 : ℝ) ^ p * (N : ℝ) ^ p * (idx.1 : ℝ) ^ (-(p / 2)) ≤ quadWeylMax N x ^ p := by
      intro x hx
      obtain ⟨hv_mem, hsum_ge⟩ :=
        norm_quadWeylSum_lowerPhaseTime_ge hN_1012 hq3 hidx.1.2 hq_hi (idx.2 : ℤ) hx
      have hmax_ge : (1 / 22 : ℝ) * (N : ℝ) * (idx.1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ quadWeylMax N x :=
        hsum_ge.trans (norm_quadWeylSum_le_quadWeylMax hv_mem)
      have hpow := Real.rpow_le_rpow (by positivity) hmax_ge hp_pos.le
      refine hpow.trans_eq' ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hNp.le,
        ← Real.rpow_mul hqp.le,
        show -(1 / 2 : ℝ) * p = -(p / 2) by ring]
    have harc_eq : lowerArcInterval N idx.1 (idx.2 : ℤ) =
        Set.Icc (((idx.2 : ℤ) : ℝ) / idx.1 + 15 / (N : ℝ))
          (((idx.2 : ℤ) : ℝ) / idx.1 + 16 / (N : ℝ)) := rfl
    have h15_16 : (15 : ℝ) / (N : ℝ) ≤ 16 / (N : ℝ) := by gcongr; norm_num
    have hab : ((idx.2 : ℤ) : ℝ) / idx.1 + 15 / (N : ℝ) ≤
        ((idx.2 : ℤ) : ℝ) / idx.1 + 16 / (N : ℝ) := by linarith
    rw [harc_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (intervalIntegrable_quadWeylMax_rpow hp_pos.le N _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : (((idx.2 : ℤ) : ℝ) / idx.1 + 16 / (N : ℝ)) -
        (((idx.2 : ℤ) : ℝ) / idx.1 + 15 / (N : ℝ)) = (N : ℝ)⁻¹ := by ring
    rw [hlen] at hmono
    refine le_of_eq_of_le ?_ hmono
    have hN_comb : (N : ℝ)⁻¹ * (N : ℝ) ^ p = (N : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNp]
      congr 1
      ring
    calc (1 / 22 : ℝ) ^ p * (N : ℝ) ^ (p - 1) * (idx.1 : ℝ) ^ (-(p / 2))
        = (1 / 22 : ℝ) ^ p * ((N : ℝ)⁻¹ * (N : ℝ) ^ p) * (idx.1 : ℝ) ^ (-(p / 2)) := by
            rw [hN_comb]
      _ = (N : ℝ)⁻¹ * ((1 / 22 : ℝ) ^ p * (N : ℝ) ^ p * (idx.1 : ℝ) ^ (-(p / 2))) := by ring
  have hsum_idx :
      (∑ idx ∈ S_idx, (1 / 22 : ℝ) ^ p * (N : ℝ) ^ (p - 1) * ((idx.1 : ℝ) ^ (-(p / 2)))) =
        (1 / 22 : ℝ) ^ p * (N : ℝ) ^ (p - 1) *
          ∑ q ∈ S_q, (q.totient : ℝ) / (q : ℝ) ^ (p / 2) := by
    dsimp [S_idx]
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqp : (0 : ℝ) < q := by positivity
    dsimp only
    rw [Finset.sum_const, card_coprime_Icc_eq_totient (by omega), nsmul_eq_mul,
      Real.rpow_neg hqp.le, div_eq_mul_inv]
    ring
  have hmoment_ge_sum :
      (1 / 22 : ℝ) ^ p * (N : ℝ) ^ (p - 1) *
        ∑ q ∈ S_q, (q.totient : ℝ) / (q : ℝ) ^ (p / 2) ≤ quadWeylMaxMoment p N := by
    rw [← hsum_idx]
    exact (Finset.sum_le_sum hterm_ge).trans (hbiUnion.symm.trans_le hmono_E)
  rcases lt_or_eq_of_le hp4 with hp_lt4 | rfl
  · have hC_eq : C_final = (1 / 22 : ℝ) ^ p * (C_dyad * (1 / 6 : ℝ) ^ (2 - p / 2)) := by
      dsimp [C_final]; rw [ite_eq_left hp_lt4]
    have hdyad_Y := hdyad hY_ge_Y₁
    have hsub_dyad : (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd ⊆ S_q := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hioc := Finset.mem_Ioc.mp hq'.1
      have h6 : 6 ≤ ⌊Y / 2⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (6 : ℝ) ≤ Y / 2))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hioc.2⟩, hq'.2⟩
    have hsum_ge_dyad : C_dyad * Y ^ (2 - p / 2) ≤
        ∑ q ∈ S_q, (q.totient : ℝ) / (q : ℝ) ^ (p / 2) :=
      hdyad_Y.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_dyad fun _ _ _ ↦ by positivity)
    have hY_pow : Y ^ (2 - p / 2) = (1 / 6 : ℝ) ^ (2 - p / 2) * (N : ℝ) ^ (1 - p / 4) := by
      dsimp [Y]
      rw [div_eq_mul_inv, mul_comm _ ((6 : ℝ)⁻¹), Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul hNp.le]
      congr 2
      · norm_num
      · ring
    rw [hC_eq, upperExponent_of_le hp4, logExponent_of_ne hp_lt4.ne, pow_zero, mul_one]
    have hN_comb : (N : ℝ) ^ (p - 1) * (N : ℝ) ^ (1 - p / 4) = (N : ℝ) ^ (3 * p / 4) := by
      rw [← Real.rpow_add hNp]
      congr 1
      ring
    calc (1 / 22 : ℝ) ^ p * (C_dyad * (1 / 6 : ℝ) ^ (2 - p / 2)) * (N : ℝ) ^ (3 * p / 4)
        = (1 / 22 : ℝ) ^ p * (N : ℝ) ^ (p - 1) *
            (C_dyad * ((1 / 6 : ℝ) ^ (2 - p / 2) * (N : ℝ) ^ (1 - p / 4))) := by
            rw [← hN_comb]; ring
      _ = (1 / 22 : ℝ) ^ p * (N : ℝ) ^ (p - 1) * (C_dyad * Y ^ (2 - p / 2)) := by rw [← hY_pow]
      _ ≤ (1 / 22 : ℝ) ^ p * (N : ℝ) ^ (p - 1) *
            ∑ q ∈ S_q, (q.totient : ℝ) / (q : ℝ) ^ (p / 2) :=
            mul_le_mul_of_nonneg_left hsum_ge_dyad (by positivity)
      _ ≤ quadWeylMaxMoment p N := hmoment_ge_sum
  · have hC_eq : C_final = (1 / 22 : ℝ) ^ (4 : ℝ) * (C_log / 8) := by
      dsimp [C_final]; norm_num
    have hlog_Y := hlog_sum hY_ge_Y₂
    have hsplit_one : (Finset.Icc 1 Q).filter Odd = insert 1 S_q := by
      ext q
      simp only [S_q, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      refine ⟨fun ⟨⟨hq1, hqQ⟩, hodd⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_lt_of_le hq1 with rfl | hgt1
        · exact Or.inl rfl
        · obtain ⟨k, rfl⟩ := hodd
          exact Or.inr ⟨⟨by omega, hqQ⟩, ⟨k, rfl⟩⟩
      · rcases h with rfl | ⟨⟨hq3, hqQ⟩, hodd⟩
        · exact ⟨⟨le_rfl, by omega⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨by omega, hqQ⟩, hodd⟩
    have h1_notin : (1 : ℕ) ∉ S_q := by
      simp [S_q]
    have hsum_sq : C_log * Real.log Y - 1 ≤
        ∑ q ∈ S_q, (q.totient : ℝ) / (q : ℝ) ^ ((4 : ℝ) / 2) := by
      have hpow2 : ∀ q : ℕ, (q : ℝ) ^ ((4 : ℝ) / 2) = (q : ℝ) ^ 2 := fun q ↦ by
        rw [show (4 : ℝ) / 2 = (2 : ℝ) by norm_num, Real.rpow_two]
      simp_rw [hpow2]
      have htot_sum : (∑ q ∈ (Finset.Icc 1 Q).filter Odd, (q.totient : ℝ) / (q : ℝ) ^ 2) =
          1 + ∑ q ∈ S_q, (q.totient : ℝ) / (q : ℝ) ^ 2 := by
        rw [hsplit_one, Finset.sum_insert h1_notin]
        simp
      linarith
    have hlog_Y_ge : 4 / C_log + 2 ≤ Real.log Y := by
      have h1 : Real.exp (4 / C_log + 2) ≤ Y₀ :=
        (le_max_right _ _).trans (le_max_right _ _)
      calc 4 / C_log + 2 = Real.log (Real.exp (4 / C_log + 2)) := (Real.log_exp _).symm
        _ ≤ Real.log Y := Real.log_le_log (Real.exp_pos _) (h1.trans hY_ge_Y₀)
    have hlog_N_bd : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log Y := by
      have h1 : Real.log Y = (1 / 2 : ℝ) * Real.log (N : ℝ) - Real.log 6 := by
        dsimp [Y]
        rw [Real.log_div (Real.rpow_pos_of_pos hNp _).ne' (by norm_num), Real.log_rpow hNp]
      have hlog6 : Real.log 6 ≤ 2 := by
        have h6_le : (6 : ℝ) ≤ (Real.exp 1) ^ 2 := by
          have he : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          nlinarith
        calc Real.log 6 ≤ Real.log ((Real.exp 1) ^ 2) := Real.log_le_log (by norm_num) h6_le
          _ = 2 := by rw [Real.log_pow, Real.log_exp]; norm_num
      have hlogN_ge8 : 8 ≤ Real.log (N : ℝ) := by
        have h8 : Real.exp 8 ≤ (N : ℝ) := by
          have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h38 : Real.exp 8 ≤ (3 : ℝ) ^ 8 := by
            rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (Real.exp_pos 1).le he 8
          have hN_cast : ((10 ^ 12 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_1012
          linarith [show (3 : ℝ) ^ 8 ≤ ((10 ^ 12 : ℕ) : ℝ) by norm_num]
        calc (8 : ℝ) = Real.log (Real.exp 8) := (Real.log_exp 8).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 8) h8
      linarith
    have hClog_sub : (C_log / 8) * Real.log (N : ℝ) ≤ C_log * Real.log Y - 1 := by
      have h1 : 1 ≤ (C_log / 2) * Real.log Y := by
        have hmul := mul_le_mul_of_nonneg_left hlog_Y_ge (by positivity : 0 ≤ C_log / 2)
        have hcancel : (C_log / 2) * (4 / C_log + 2) = 2 + C_log := by
          field_simp [hC_log_pos.ne']
          ring
        linarith
      have h2 : (C_log / 2) * ((1 / 4 : ℝ) * Real.log (N : ℝ)) ≤ (C_log / 2) * Real.log Y :=
        mul_le_mul_of_nonneg_left hlog_N_bd (by positivity)
      linarith
    rw [hC_eq, upperExponent_of_le le_rfl, logExponent_four, pow_one]
    have h41 : (4 : ℝ) - 1 = 3 * 4 / 4 := by norm_num
    rw [h41] at hmoment_ge_sum
    calc (1 / 22 : ℝ) ^ (4 : ℝ) * (C_log / 8) *
          (N : ℝ) ^ (3 * (4 : ℝ) / 4) * Real.log (N : ℝ)
        = (1 / 22 : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (3 * (4 : ℝ) / 4) *
            ((C_log / 8) * Real.log (N : ℝ)) := by ring
      _ ≤ (1 / 22 : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (3 * (4 : ℝ) / 4) *
            ∑ q ∈ S_q, (q.totient : ℝ) / (q : ℝ) ^ ((4 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (hClog_sub.trans hsum_sq) (by positivity)
      _ ≤ quadWeylMaxMoment 4 N := hmoment_ge_sum

private lemma exists_lower_const_lt {N₀ : ℕ} (f : ℕ → ℝ) (hf : ∀ k, 2 ≤ k → 0 < f k) :
    ∃ m > 0, ∀ k, 2 ≤ k → k < N₀ → m ≤ f k := by
  induction N₀ with
  | zero => exact ⟨1, zero_lt_one, fun _ _ hk ↦ by omega⟩
  | succ n ih =>
    obtain ⟨m, hm, hbd⟩ := ih
    by_cases hn2 : 2 ≤ n
    · refine ⟨min m (f n), lt_min hm (hf n hn2), fun k hk2 hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (min_le_left _ _).trans (hbd k hk2 hlt)
      · exact min_le_right _ _
    · exact ⟨m, hm, fun k hk2 hk ↦ hbd k hk2 (by omega)⟩

private lemma quadWeylMaxMoment_ge_lower_large {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      C * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p ≤
        quadWeylMaxMoment p N := by
  rcases le_or_gt p 4 with hp4 | hp4
  · exact quadWeylMaxMoment_ge_lower_of_le_four hp hp4
  · exact quadWeylMaxMoment_ge_lower_of_gt_four hp4

/-- Sharp lower bound for the $L^p$ maximal moment of quadratic Weyl sums (Eq. (1.2),
Sections 1 and 4): for every real $p \ge 1$, there exists $C > 0$ depending only on $p$ such that
for all $N \ge 2$, $C N^{a(p)} (\log N)^{b(p)} \le M_p(N)$. -/
theorem quadWeylMaxMoment_ge_lower {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N →
      C * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p ≤
        quadWeylMaxMoment p N := by
  have hp_nonneg : 0 ≤ p := by linarith
  obtain ⟨c₀, hc₀_pos, N₀, _, hlarge⟩ := quadWeylMaxMoment_ge_lower_large hp
  let r : ℕ → ℝ := fun k ↦
    quadWeylMaxMoment p k / ((k : ℝ) ^ upperExponent p * (Real.log (k : ℝ)) ^ logExponent p)
  have hr_pos : ∀ k, 2 ≤ k → 0 < r k := by
    intro k hk
    have hkp : (0 : ℝ) < k := by positivity
    have h1k : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos h1k
    have hden : 0 < (k : ℝ) ^ upperExponent p * (Real.log (k : ℝ)) ^ logExponent p := by
      positivity
    have hnum : 0 < quadWeylMaxMoment p k := quadWeylMaxMoment_pos hp_nonneg (by omega)
    exact div_pos hnum hden
  obtain ⟨m, hm_pos, hm_bd⟩ := exists_lower_const_lt (N₀ := N₀) r hr_pos
  refine ⟨min c₀ m, lt_min hc₀_pos hm_pos, fun {N} hN ↦ ?_⟩
  have hNp : (0 : ℝ) < N := by positivity
  have h1N : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos h1N
  have hden_pos : 0 < (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
    positivity
  rcases le_or_gt N₀ N with hge | hlt
  · calc min c₀ m * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p
        ≤ c₀ * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
            gcongr
            exact min_le_left _ _
      _ ≤ quadWeylMaxMoment p N := hlarge hge
  · have hle_r : m ≤ r N := hm_bd N hN hlt
    have hmul : m * ((N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p) ≤
        quadWeylMaxMoment p N := (le_div_iff₀ hden_pos).mp hle_r
    calc min c₀ m * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p
        ≤ m * ((N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le
      _ ≤ quadWeylMaxMoment p N := hmul

/-- Main theorem (unnumbered Theorem, Eq. (1.2)): for every real $p \ge 1$, there exist
positive constants $c_1, c_2 > 0$ depending only on $p$ such that for all $N \ge 2$,
$c_1 N^{a(p)} (\log N)^{b(p)} \le M_p(N) \le c_2 N^{a(p)} (\log N)^{b(p)}$. -/
theorem quadWeylMaxMoment_order_of_magnitude {p : ℝ} (hp : 1 ≤ p) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {N : ℕ}, 2 ≤ N →
      c₁ * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p ≤
        quadWeylMaxMoment p N ∧
      quadWeylMaxMoment p N ≤
        c₂ * (N : ℝ) ^ upperExponent p * (Real.log (N : ℝ)) ^ logExponent p := by
  obtain ⟨c₁, hc₁, hlo⟩ := quadWeylMaxMoment_ge_lower hp
  obtain ⟨c₂, hc₂, hhi⟩ := quadWeylMaxMoment_le_upper hp
  exact ⟨c₁, hc₁, c₂, hc₂, fun hN ↦ ⟨hlo hN, hhi hN⟩⟩

end Papers.arxiv_2103_05555
