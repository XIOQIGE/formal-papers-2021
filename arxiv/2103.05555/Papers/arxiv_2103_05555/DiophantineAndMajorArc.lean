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

import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import PaperLib.NumberTheory.ExponentialSum.WeylDifferencing
import PaperLib.NumberTheory.ExponentialSum.WeylInequality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2103_05555.GaussSumBounds

/-!
# Diophantine Approximation and Major-Arc Factorization (`arXiv:2103.05555v1`)

This module formalizes the two foundational analytic-Diophantine lemmas for the quadratic Weyl
sum `Papers.arxiv_2103_05555.quadWeylSum`:

1. **Major-arc local factorization**: for any rational approximation $x = a_1/q + \beta_1$ and
   $t = a_2/q + \beta_2$ with $q \ge 1$, the quadratic Weyl sum $S(x, t)$ is approximated by
   $q^{-1} S(q, a_1, a_2) I(\beta_1, \beta_2)$ with error at most
   $13 q (1 + |\beta_1| N + |\beta_2| N^2)$.
2. **Simultaneous Diophantine approximation from large Weyl sums**: for every $\varepsilon > 0$,
   there exists $C > 0$ such that whenever $N \ge 1$ and
   $|S(x, t)| \ge P \ge N^{1/2 + \varepsilon}$,
   there exist $q \ge 1$ and $a_1, a_2 \in \mathbb{Z}$ with $\gcd(q, a_1, a_2) = 1$,
   $q \le C (N / P)^2 N^\varepsilon$, $|q x - a_1| \le C (N / P)^2 N^{\varepsilon - 1}$, and
   $|q t - a_2| \le C (N / P)^2 N^{\varepsilon - 2}$.

## Main declarations

- `Papers.arxiv_2103_05555.norm_quadWeylSum_sub_major_approx_le`: major-arc factorization error
  bound for
  `Papers.arxiv_2103_05555.quadWeylSum`.
- `Papers.arxiv_2103_05555.exists_rat_approx_of_norm_quadWeylSum_ge`: simultaneous rational
  approximation
  extracted from a large quadratic Weyl sum via Weyl differencing and discrete Kusmin--Landau.

## Source correspondence

- `main.tex` (`arXiv:2103.05555v1`):
  - Lemma 1 (`main.tex:185-197`):
    `Papers.arxiv_2103_05555.exists_rat_approx_of_norm_quadWeylSum_ge`.
  - Lemma 2 (`main.tex:199-208`, and major-arc approximation Eq. (1.3)):
    `Papers.arxiv_2103_05555.norm_quadWeylSum_sub_major_approx_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_05555

/-! ### Major-arc local approximation -/

private lemma quad_intervalIntegral_blocks (q L : ℕ) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ γ in (0 : ℝ)..((L * q : ℕ) : ℝ), f γ =
      ∑ u ∈ Finset.Icc 1 L,
        ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ), f γ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : L + 1 ∉ Finset.Icc 1 L := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, ← ih, Nat.add_sub_cancel, add_comm (∫ γ in _.._, f γ)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

private lemma quad_sum_Icc_mul_blocks (q L : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 (L * q), f m =
      ∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q, f ((u - 1) * q + r) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit : Finset.Icc 1 ((L + 1) * q) =
        Finset.Icc 1 (L * q) ∪ Finset.Ioc (L * q) ((L + 1) * q) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hle : L * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    have hdisj : Disjoint (Finset.Icc 1 (L * q)) (Finset.Ioc (L * q) ((L + 1) * q)) :=
      Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
        rw [Finset.mem_Icc] at hm₁
        rw [Finset.mem_Ioc] at hm₂
        omega
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : L + 1 ∉ Finset.Icc 1 L := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union hdisj, ih, hIcc, Finset.sum_insert hnotmem, add_comm]
    congr 1
    simp only [Nat.add_sub_cancel]
    refine (Finset.sum_nbij (fun r ↦ L * q + r) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_Ioc]
      exact ⟨by omega, by nlinarith⟩
    · intro r₁ _ r₂ _ heq
      dsimp only at heq
      omega
    · intro m hm
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Ioc] at hm
      have hhi : m ≤ L * q + q := hm.2.trans_eq (by ring)
      exact ⟨m - L * q, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by omega⟩

private lemma stdExp_quad_block_term (q u r : ℕ) (hq : 1 ≤ q) (a₁ a₂ : ℤ) (β₁ β₂ : ℝ) :
    CircleMethod.stdExp
        (((((u - 1) * q + r : ℕ) : ℝ)) * ((a₁ : ℝ) / q + β₁) +
          ((((u - 1) * q + r : ℕ) : ℝ)) ^ 2 * ((a₂ : ℝ) / q + β₂)) =
      CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
        CircleMethod.stdExp
          (β₁ * ((((u - 1) * q + r : ℕ) : ℝ)) + β₂ * ((((u - 1) * q + r : ℕ) : ℝ)) ^ 2) := by
  set m : ℕ := (u - 1) * q + r
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let k : ℤ := ((u - 1 : ℕ) : ℤ) * a₁ +
    (((u - 1 : ℕ) : ℤ) ^ 2 * (q : ℤ) + 2 * ((u - 1 : ℕ) : ℤ) * (r : ℤ)) * a₂
  have harg : (m : ℝ) * ((a₁ : ℝ) / q + β₁) + (m : ℝ) ^ 2 * ((a₂ : ℝ) / q + β₂) =
      (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q +
        (β₁ * (m : ℝ) + β₂ * (m : ℝ) ^ 2)) + (k : ℝ) := by
    have hm_cast : (m : ℝ) = ((u - 1 : ℕ) : ℝ) * (q : ℝ) + (r : ℝ) := by
      dsimp [m]
      push_cast
      ring
    rw [hm_cast]
    dsimp [k]
    push_cast
    field_simp [hq_ne]
    ring
  rw [harg, CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_add]

private lemma norm_quad_major_approx_cell_le {N q u r : ℕ} (hq : 1 ≤ q) (hu1 : 1 ≤ u)
    (huN : u * q ≤ N) (hrq : r ≤ q) (a₁ a₂ : ℤ) (β₁ β₂ : ℝ) :
    ‖CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
          CircleMethod.stdExp
            (β₁ * ((((u - 1) * q + r : ℕ) : ℝ)) + β₂ * ((((u - 1) * q + r : ℕ) : ℝ)) ^ 2) -
        (q : ℂ)⁻¹ * CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
          ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ),
            CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)‖ ≤
      2 * Real.pi * (|β₁| + 2 * |β₂| * (N : ℝ)) * (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hosc_cont : Continuous fun γ : ℝ ↦ CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2) := by
    fun_prop
  set a₀ : ℝ := (((u - 1) * q : ℕ) : ℝ)
  set b₀ : ℝ := ((u * q : ℕ) : ℝ)
  set m : ℕ := (u - 1) * q + r
  have hlen : b₀ - a₀ = q := by
    have hnat : u * q = (u - 1) * q + q := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hu1]
    dsimp [a₀, b₀]
    rw [hnat]
    push_cast
    ring
  have hconst_int : CircleMethod.stdExp (β₁ * (m : ℝ) + β₂ * (m : ℝ) ^ 2) =
      (q : ℂ)⁻¹ * ∫ _γ in a₀..b₀, CircleMethod.stdExp (β₁ * (m : ℝ) + β₂ * (m : ℝ) ^ 2) := by
    rw [intervalIntegral.integral_const, hlen, Complex.real_smul, Complex.ofReal_natCast,
      ← mul_assoc, inv_mul_cancel₀ hqC_ne, one_mul]
  have hrew : CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
          CircleMethod.stdExp (β₁ * (m : ℝ) + β₂ * (m : ℝ) ^ 2) -
        (q : ℂ)⁻¹ * CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
          ∫ γ in a₀..b₀, CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2) =
      (q : ℂ)⁻¹ * CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
        ∫ γ in a₀..b₀, (CircleMethod.stdExp (β₁ * (m : ℝ) + β₂ * (m : ℝ) ^ 2) -
          CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)) := by
    nth_rw 1 [hconst_int]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hosc_cont.intervalIntegrable _ _)]
    ring
  rw [hrew, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, CircleMethod.norm_stdExp, mul_one]
  have ha₀_le_b₀ : a₀ ≤ b₀ := by linarith
  have hm_lo : a₀ ≤ m := by dsimp [a₀, m]; exact_mod_cast Nat.le_add_right ((u - 1) * q) r
  have hm_hi : (m : ℝ) ≤ b₀ := by
    have hnat : (u - 1) * q + r ≤ u * q :=
      (Nat.add_le_add_left hrq _).trans_eq
        (by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hu1])
    dsimp [m, b₀]
    exact_mod_cast hnat
  have hb₀_le_N : b₀ ≤ N := by dsimp [b₀]; exact_mod_cast huN
  have hpt_le : ∀ γ ∈ Set.uIoc a₀ b₀,
      ‖CircleMethod.stdExp (β₁ * (m : ℝ) + β₂ * (m : ℝ) ^ 2) -
        CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)‖ ≤
      2 * Real.pi * (|β₁| + 2 * |β₂| * (N : ℝ)) * (q : ℝ) := by
    intro γ hγ
    rw [Set.uIoc_of_le ha₀_le_b₀] at hγ
    have hγ0 : 0 ≤ γ := (Nat.cast_nonneg _).trans hγ.1.le
    have hγN : γ ≤ N := hγ.2.trans hb₀_le_N
    have hmN : (m : ℝ) ≤ N := hm_hi.trans hb₀_le_N
    have hdiff_q : |(m : ℝ) - γ| ≤ q := abs_le.mpr ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
    have hsum_N : |(m : ℝ) + γ| ≤ 2 * (N : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    have hphase : |(β₁ * (m : ℝ) + β₂ * (m : ℝ) ^ 2) - (β₁ * γ + β₂ * γ ^ 2)| ≤
        (|β₁| + 2 * |β₂| * (N : ℝ)) * (q : ℝ) := by
      calc |(β₁ * (m : ℝ) + β₂ * (m : ℝ) ^ 2) - (β₁ * γ + β₂ * γ ^ 2)|
          = |β₁ * ((m : ℝ) - γ) + β₂ * ((m : ℝ) + γ) * ((m : ℝ) - γ)| := by
              congr 1; ring
        _ ≤ |β₁ * ((m : ℝ) - γ)| + |β₂ * ((m : ℝ) + γ) * ((m : ℝ) - γ)| := abs_add_le _ _
        _ = (|β₁| + |β₂| * |(m : ℝ) + γ|) * |(m : ℝ) - γ| := by
              simp only [abs_mul]; ring
        _ ≤ (|β₁| + |β₂| * (2 * (N : ℝ))) * (q : ℝ) :=
              mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_N (abs_nonneg _)))
                hdiff_q (abs_nonneg _) (by positivity)
        _ = (|β₁| + 2 * |β₂| * (N : ℝ)) * (q : ℝ) := by ring
    exact (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hphase (by positivity)).trans_eq (by ring))
  have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
  rw [abs_of_nonneg (sub_nonneg.mpr ha₀_le_b₀), hlen] at hint_bound
  exact (mul_le_mul_of_nonneg_left hint_bound (by positivity)).trans_eq
    (by field_simp [hq_pos.ne'])

/-- Major-arc local factorization of `Papers.arxiv_2103_05555.quadWeylSum`: when $x = a_1/q +
\beta_1$
and $t = a_2/q + \beta_2$ with $q \ge 1$,
$\|S(x, t) - q^{-1} S(q, a_1, a_2) I(\beta_1, \beta_2)\| \le
13 q (1 + |\beta_1| N + |\beta_2| N^2)$. -/
theorem norm_quadWeylSum_sub_major_approx_le (N : ℕ) {q : ℕ} (hq : 1 ≤ q) (a₁ a₂ : ℤ)
    {x t β₁ β₂ : ℝ} (hx : x = (a₁ : ℝ) / q + β₁) (ht : t = (a₂ : ℝ) / q + β₂) :
    ‖quadWeylSum N x t - (q : ℂ)⁻¹ * quadModSum q a₁ a₂ * quadOscIntegral N β₁ β₂‖ ≤
      13 * (q : ℝ) * (1 + |β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set L : ℕ := N / q
  have hLq_le : L * q ≤ N := Nat.div_mul_le_self N q
  have hrem_lt : N - L * q < q := by
    have hmod : N % q < q := Nat.mod_lt N hq
    have hdiv : q * (N / q) + N % q = N := Nat.div_add_mod N q
    have hcomm : q * (N / q) = L * q := Nat.mul_comm q L
    omega
  have hweyl_split : quadWeylSum N x t =
      (∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q,
        CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
          CircleMethod.stdExp
            (β₁ * ((((u - 1) * q + r : ℕ) : ℝ)) + β₂ * ((((u - 1) * q + r : ℕ) : ℝ)) ^ 2)) +
      ∑ m ∈ Finset.Ioc (L * q) N, CircleMethod.stdExp ((m : ℝ) * x + (m : ℝ) ^ 2 * t) := by
    rw [quadWeylSum_def]
    have hunion : Finset.Icc 1 N = Finset.Icc 1 (L * q) ∪ Finset.Ioc (L * q) N := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (L * q)) (Finset.Ioc (L * q) N) :=
      Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
        rw [Finset.mem_Icc] at hm₁
        rw [Finset.mem_Ioc] at hm₂
        omega
    rw [hunion, Finset.sum_union hdisj, quad_sum_Icc_mul_blocks q L]
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      rw [hx, ht]
      exact stdExp_quad_block_term q u r hq a₁ a₂ β₁ β₂
  have hosc_cont : Continuous fun γ : ℝ ↦ CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2) := by
    fun_prop
  have hosc_split : (q : ℂ)⁻¹ * quadModSum q a₁ a₂ * quadOscIntegral N β₁ β₂ =
      (∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q, (q : ℂ)⁻¹ *
          CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
          ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ),
            CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)) +
      (q : ℂ)⁻¹ * quadModSum q a₁ a₂ *
        ∫ γ in ((L * q : ℕ) : ℝ)..(N : ℝ), CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2) := by
    rw [quadOscIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals
      (b := ((L * q : ℕ) : ℝ)) (hosc_cont.intervalIntegrable _ _)
      (hosc_cont.intervalIntegrable _ _), mul_add, quad_intervalIntegral_blocks q L hosc_cont,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [quadModSum_def, Finset.mul_sum, Finset.sum_mul]
  set M_err : ℂ := ∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q,
    (CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
        CircleMethod.stdExp
          (β₁ * ((((u - 1) * q + r : ℕ) : ℝ)) + β₂ * ((((u - 1) * q + r : ℕ) : ℝ)) ^ 2) -
      (q : ℂ)⁻¹ * CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
        ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ),
          CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2))
  set R₁ : ℂ := ∑ m ∈ Finset.Ioc (L * q) N,
    CircleMethod.stdExp ((m : ℝ) * x + (m : ℝ) ^ 2 * t)
  set R₂ : ℂ := (q : ℂ)⁻¹ * quadModSum q a₁ a₂ *
    ∫ γ in ((L * q : ℕ) : ℝ)..(N : ℝ), CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)
  have hdiff_eq : quadWeylSum N x t - (q : ℂ)⁻¹ * quadModSum q a₁ a₂ * quadOscIntegral N β₁ β₂ =
      M_err + R₁ - R₂ := by
    rw [hweyl_split, hosc_split]
    dsimp [M_err, R₁, R₂]
    simp only [Finset.sum_sub_distrib]
    ring
  have hR₁_le : ‖R₁‖ ≤ q := by
    dsimp [R₁]
    exact (norm_sum_le _ _).trans ((by simp : _ ≤ ((N - L * q : ℕ) : ℝ)).trans
      (by exact_mod_cast hrem_lt.le))
  have hR₂_le : ‖R₂‖ ≤ q := by
    dsimp [R₂]
    have hmod_le : ‖(q : ℂ)⁻¹ * quadModSum q a₁ a₂‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (norm_quadModSum_le_nat q a₁ a₂) (by positivity)).trans_eq
        (inv_mul_cancel₀ hq_pos.ne')
    have hint_le : ‖∫ γ in ((L * q : ℕ) : ℝ)..(N : ℝ),
        CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)‖ ≤ q := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := ((L * q : ℕ) : ℝ)) (b := (N : ℝ))
        (f := fun γ ↦ CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2))
        fun γ _ ↦ (CircleMethod.norm_stdExp _).le
      have hleR : ((L * q : ℕ) : ℝ) ≤ N := by exact_mod_cast hLq_le
      have hsubR : (N : ℝ) - ((L * q : ℕ) : ℝ) ≤ q := by
        rw [← Nat.cast_sub hLq_le]
        exact_mod_cast hrem_lt.le
      rw [abs_of_nonneg (sub_nonneg.mpr hleR)] at h1
      linarith
    rw [norm_mul]
    exact (mul_le_mul hmod_le hint_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hM_le : ‖M_err‖ ≤ 4 * Real.pi * (q : ℝ) * (|β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) := by
    dsimp [M_err]
    have hcell : (∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q,
        ‖CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
            CircleMethod.stdExp
              (β₁ * ((((u - 1) * q + r : ℕ) : ℝ)) + β₂ * ((((u - 1) * q + r : ℕ) : ℝ)) ^ 2) -
          (q : ℂ)⁻¹ * CircleMethod.stdExp (((r : ℝ) * (a₁ : ℝ) + (r : ℝ) ^ 2 * (a₂ : ℝ)) / q) *
            ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ),
              CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)‖) ≤
        ((L * q : ℕ) : ℝ) * (2 * Real.pi * (|β₁| + 2 * |β₂| * (N : ℝ)) * (q : ℝ)) := by
      refine (Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun r hr ↦
        norm_quad_major_approx_cell_le hq (Finset.mem_Icc.mp hu).1
          ((Nat.mul_le_mul_right q (Finset.mem_Icc.mp hu).2).trans hLq_le)
          (Finset.mem_Icc.mp hr).2 a₁ a₂ β₁ β₂).trans_eq ?_
      simp [mul_assoc]
    have hsum_norm : ‖M_err‖ ≤ (N : ℝ) * (2 * Real.pi * (|β₁| + 2 * |β₂| * (N : ℝ)) * (q : ℝ)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _).trans
        (hcell.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLq_le) (by positivity))))
    refine hsum_norm.trans ?_
    have hstep : (N : ℝ) * (2 * Real.pi * (|β₁| + 2 * |β₂| * (N : ℝ)) * (q : ℝ)) =
        2 * Real.pi * (q : ℝ) * (|β₁| * (N : ℝ) + 2 * |β₂| * (N : ℝ) ^ 2) := by ring
    rw [hstep]
    nlinarith [Real.pi_pos, show 0 ≤ (q : ℝ) * (|β₁| * (N : ℝ)) by positivity,
      show 0 ≤ (q : ℝ) * (|β₂| * (N : ℝ) ^ 2) by positivity]
  have hpi : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
  have hM_13 : ‖M_err‖ ≤ 13 * (q : ℝ) * (|β₁| * (N : ℝ) + |β₂| * (N : ℝ) ^ 2) :=
    hM_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hq_pos.le)
      (by positivity))
  rw [hdiff_eq]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith [hq_pos]

/-! ### Simultaneous Diophantine approximation from large quadratic Weyl sums -/

private lemma one_add_two_mul_log_le_of_large {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hN₀ : ⌈(10000 * (1 + 8 / ε)) ^ (4 / ε)⌉₊ + 2 ≤ N) :
    1 + 2 * Real.log (N : ℝ) ≤ (1 / 10000 : ℝ) * (N : ℝ) ^ (ε / 2) ∧
      (10000 : ℝ) < (N : ℝ) ^ (ε / 4) := by
  have hN_ge2 : 2 ≤ N := by omega
  have hNp : (0 : ℝ) < N := by positivity
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let A : ℝ := 10000 * (1 + 8 / ε)
  have hA_gt : 10000 < A := by
    dsimp [A]
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 8) hε]
  have hA_pos : 0 < A := by linarith
  have hN_ge_ceil : A ^ (4 / ε) ≤ (N : ℝ) := by
    have h1 : (⌈(10000 * (1 + 8 / ε)) ^ (4 / ε)⌉₊ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : ⌈(10000 * (1 + 8 / ε)) ^ (4 / ε)⌉₊ ≤ N)
    exact (Nat.le_ceil _).trans h1
  have hpow_ge : A ≤ (N : ℝ) ^ (ε / 4) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hN_ge_ceil
      (by positivity : 0 ≤ ε / 4)
    rwa [← Real.rpow_mul hA_pos.le,
      show (4 / ε) * (ε / 4) = 1 by field_simp [hε.ne'], Real.rpow_one] at h1
  have hgt_10000 : (10000 : ℝ) < (N : ℝ) ^ (ε / 4) := lt_of_lt_of_le hA_gt hpow_ge
  have hlog_bd : Real.log (N : ℝ) ≤ (4 / ε) * (N : ℝ) ^ (ε / 4) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNp (ε / 4))
    rw [Real.log_rpow hNp] at h1
    have h2 : (ε / 4) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (ε / 4) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 / ε)
    rwa [← mul_assoc, show (4 / ε) * (ε / 4) = 1 by field_simp [hε.ne'], one_mul] at h3
  have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (ε / 4) := Real.one_le_rpow h1N (by positivity)
  have hsum : 1 + 2 * Real.log (N : ℝ) ≤ (1 + 8 / ε) * (N : ℝ) ^ (ε / 4) := by
    calc 1 + 2 * Real.log (N : ℝ)
        ≤ 1 * (N : ℝ) ^ (ε / 4) + 2 * ((4 / ε) * (N : ℝ) ^ (ε / 4)) := by
          gcongr
          linarith
      _ = (1 + 8 / ε) * (N : ℝ) ^ (ε / 4) := by ring
  have hcoef : 1 + 8 / ε ≤ (1 / 10000 : ℝ) * (N : ℝ) ^ (ε / 4) := by
    dsimp [A] at hpow_ge
    linarith
  have hprod : (1 + 8 / ε) * (N : ℝ) ^ (ε / 4) ≤
      ((1 / 10000 : ℝ) * (N : ℝ) ^ (ε / 4)) * (N : ℝ) ^ (ε / 4) :=
    mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hadd : (N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 4) = (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hNp]
    congr 1
    ring
  refine ⟨?_, hgt_10000⟩
  calc 1 + 2 * Real.log (N : ℝ) ≤ (1 + 8 / ε) * (N : ℝ) ^ (ε / 4) := hsum
    _ ≤ (1 / 10000 : ℝ) * ((N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 4)) := by linarith
    _ = (1 / 10000 : ℝ) * (N : ℝ) ^ (ε / 2) := by rw [hadd]

private lemma norm_quadWeylSum_sq_le_weyl_diff {N : ℕ} (hN : 1 ≤ N) (x t : ℝ) :
    ‖quadWeylSum N x t‖ ^ 2 ≤
      (N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (N - 1), Real.linearExpBound N ((h : ℝ) * (2 * t)) := by
  let f : ℤ → ℝ := fun j ↦ (j : ℝ) * x + (j : ℝ) ^ 2 * t
  have hsum_eq : quadWeylSum N x t =
      ∑ j ∈ Finset.Ico (1 : ℤ) ((N : ℤ) + 1), CircleMethod.stdExp (f j) := by
    rw [quadWeylSum_def]
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ fun _ _ ↦ by dsimp [f]; push_cast; ring
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_Ico]
      omega
    · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
    · intro j hj
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Ico] at hj
      exact ⟨j.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
  have hdiff := CircleMethod.norm_sum_stdExp_sq_le_add_two_mul
    (a := (1 : ℤ)) (b := (N : ℤ) + 1) (N := N) (by omega) f
  rw [← hsum_eq] at hdiff
  refine hdiff.trans ?_
  have hIco_eq : Finset.Ico 1 N = Finset.Icc 1 (N - 1) := by
    ext h
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco_eq]
  gcongr with h _
  have hlin : (fun j : ℤ ↦ CircleMethod.stdExp (fwdDiff (h : ℤ) f j)) =
      fun j : ℤ ↦ CircleMethod.stdExp
        (((h : ℝ) * (2 * t)) * (j : ℝ) + ((h : ℝ) * x + (h : ℝ) ^ 2 * t)) := by
    ext j
    congr 1
    dsimp [fwdDiff, f]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ congrFun hlin j]
  exact CircleMethod.norm_sum_Ico_stdExp_linear_le_linearExpBound (by omega)
    ((h : ℝ) * (2 * t)) ((h : ℝ) * x + (h : ℝ) ^ 2 * t)

private lemma exists_rat_approx_quad_coeff {N : ℕ} {ε P t : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    (hP_lo : (N : ℝ) ^ (1 / 2 + ε) ≤ P) (hP_hi : P ≤ (N : ℝ))
    (hlog : 1 + 2 * Real.log (N : ℝ) ≤ (1 / 10000 : ℝ) * (N : ℝ) ^ (ε / 2))
    (hpow : (10000 : ℝ) < (N : ℝ) ^ (ε / 4))
    (hweyl : P ^ 2 ≤ (N : ℝ) +
      2 * ∑ h ∈ Finset.Icc 1 (N - 1), Real.linearExpBound N ((h : ℝ) * (2 * t))) :
    ∃ (q : ℕ) (a₂ : ℤ), 1 ≤ q ∧ Nat.Coprime q a₂.natAbs ∧
      (q : ℝ) ≤ 24 * ((N : ℝ) / P) ^ 2 ∧ q ≤ N ^ 2 ∧
      |(q : ℝ) * t - (a₂ : ℝ)| ≤ 32 * (1 + 2 * Real.log (N : ℝ)) / P ^ 2 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h1N
  have h1log_ge1 : 1 ≤ 1 + 2 * Real.log (N : ℝ) := by linarith
  have hP_ge1 : 1 ≤ P := (Real.one_le_rpow h1N (by positivity)).trans hP_lo
  have hP_pos : 0 < P := by positivity
  have hN_eps2_ge : (N : ℝ) ^ (ε / 4) ≤ (N : ℝ) ^ (ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
  have hN_2eps_ge : (N : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ (2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
  have hP2_ge : (N : ℝ) * (N : ℝ) ^ (2 * ε) ≤ P ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hP_lo 2
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 + ε)) 2, ← Real.rpow_mul hNp.le,
      show (1 / 2 + ε) * (2 : ℕ) = 1 + 2 * ε by norm_num; ring,
      Real.rpow_add hNp, Real.rpow_one] at h1
    exact h1
  set D : ℝ := 32 * (1 + 2 * Real.log (N : ℝ))
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hD_le : D ≤ P ^ 2 := by
    have h1 : (N : ℝ) ^ (ε / 2) ≤ (N : ℝ) * (N : ℝ) ^ (2 * ε) :=
      (le_mul_of_one_le_left (by positivity) h1N).trans
        (mul_le_mul_of_nonneg_left hN_2eps_ge hNp.le)
    dsimp [D]
    linarith
  set Q₀ : ℕ := ⌊P ^ 2 / D⌋₊
  have hQ₀_pos : 0 < Q₀ := Nat.floor_pos.mpr ((one_le_div hD_pos).mpr hD_le)
  have hQ₀_le_real : (Q₀ : ℝ) ≤ P ^ 2 / D := Nat.floor_le (by positivity)
  have h2Q₀_le_N2 : 2 * Q₀ ≤ N ^ 2 := by
    have h1 : 2 * (P ^ 2 / D) ≤ (N : ℝ) ^ 2 := by
      have hP2_le_N2 : P ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hP_pos.le hP_hi 2
      have hD_ge32 : 32 ≤ D := by dsimp [D]; linarith
      have hdiv : P ^ 2 / D ≤ (N : ℝ) ^ 2 / 32 :=
        div_le_div₀ (by positivity) hP2_le_N2 (by norm_num) hD_ge32
      linarith
    exact_mod_cast (by linarith : 2 * (Q₀ : ℝ) ≤ (N : ℝ) ^ 2)
  have hQ₀_le_N2 : Q₀ ≤ N ^ 2 := by omega
  have hQ₀_inv : 1 / ((Q₀ : ℝ) + 1) ≤ D / P ^ 2 := by
    have hlt : P ^ 2 / D < (Q₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv := one_div_le_one_div_of_le (div_pos (pow_pos hP_pos 2) hD_pos) hlt.le
    rwa [one_div_div] at hdiv
  obtain ⟨k, hk_pos, hk_le_Q₀, hk_bd⟩ := Real.exists_nat_abs_mul_sub_round_le (2 * t) hQ₀_pos
  let j : ℤ := round ((k : ℝ) * (2 * t))
  let d : ℕ := Nat.gcd k j.natAbs
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left j.natAbs hk_pos
  let q₀ : ℕ := k / d
  let p : ℤ := j / (d : ℤ)
  have hq₀_pos : 1 ≤ q₀ := Nat.div_pos (Nat.gcd_le_left j.natAbs hk_pos) hd_pos
  have hq₀_le_Q₀ : q₀ ≤ Q₀ := (Nat.div_le_self k d).trans hk_le_Q₀
  have hdvd_j : (d : ℤ) ∣ j := Int.natCast_dvd.mpr (Nat.gcd_dvd_right k j.natAbs)
  have hj_eq : j = (d : ℤ) * p := (Int.mul_ediv_cancel' hdvd_j).symm
  have hk_eq : k = d * q₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k j.natAbs)).symm
  have hp_natAbs : p.natAbs = j.natAbs / d := by
    have h1 : j.natAbs = d * p.natAbs := by rw [hj_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.eq_div_of_mul_eq_right hd_pos.ne' h1.symm
  have hcop₀ : Nat.Coprime p.natAbs q₀ := by
    rw [hp_natAbs]
    exact (Nat.coprime_div_gcd_div_gcd hd_pos).symm
  have hq₀_bd : |(q₀ : ℝ) * (2 * t) - (p : ℝ)| ≤ 1 / ((Q₀ : ℝ) + 1) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hmul : (d : ℝ) * |(q₀ : ℝ) * (2 * t) - (p : ℝ)| = |(k : ℝ) * (2 * t) - (j : ℝ)| := by
      calc (d : ℝ) * |(q₀ : ℝ) * (2 * t) - (p : ℝ)|
          = |((d : ℝ))| * |(q₀ : ℝ) * (2 * t) - (p : ℝ)| := by
              rw [abs_of_pos (by positivity : (0 : ℝ) < d)]
        _ = |(d : ℝ) * ((q₀ : ℝ) * (2 * t) - (p : ℝ))| := (abs_mul _ _).symm
        _ = |(k : ℝ) * (2 * t) - (j : ℝ)| := by
              congr 1; rw [hk_eq, hj_eq]; push_cast; ring
    have hle : |(q₀ : ℝ) * (2 * t) - (p : ℝ)| ≤ |(k : ℝ) * (2 * t) - (j : ℝ)| := by
      rw [← hmul]
      exact le_mul_of_one_le_left (abs_nonneg _) hd1
    exact hle.trans hk_bd
  have hq₀_sq_bd : |(2 * t) - (p : ℝ) / (q₀ : ℝ)| ≤ 1 / (q₀ : ℝ) ^ 2 := by
    have hq₀p : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀_pos
    have hrew : |(2 * t) - (p : ℝ) / (q₀ : ℝ)| = |(q₀ : ℝ) * (2 * t) - (p : ℝ)| / (q₀ : ℝ) := by
      calc |(2 * t) - (p : ℝ) / (q₀ : ℝ)|
          = |((q₀ : ℝ) * (2 * t) - (p : ℝ)) / (q₀ : ℝ)| := by
              congr 1; field_simp [hq₀p.ne']
        _ = |(q₀ : ℝ) * (2 * t) - (p : ℝ)| / (q₀ : ℝ) := by
              rw [abs_div, abs_of_pos hq₀p]
    rw [hrew]
    refine ((div_le_div_of_nonneg_right hq₀_bd hq₀p.le).trans ?_)
    rw [div_div, sq]
    refine one_div_le_one_div_of_le (mul_pos hq₀p hq₀p) ?_
    have hle_R : (q₀ : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hq₀_le_Q₀
    nlinarith
  have hsum_lin := PaperLib.Real.sum_Icc_linearExpBound_le (α := 2 * t) (p := p) (q := q₀)
    (M := N - 1) (N := N) hq₀_pos hcop₀ hq₀_sq_bd
  have hlog_q₀ : 1 + Real.log (q₀ : ℝ) ≤ 1 + 2 * Real.log (N : ℝ) := by
    have hq₀_le_N2_R : (q₀ : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hq₀_le_Q₀.trans hQ₀_le_N2
    have hq₀p : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀_pos
    have h1 := Real.log_le_log hq₀p hq₀_le_N2_R
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hNM : ((N - 1 : ℕ) : ℝ) / (q₀ : ℝ) + 1 ≤ (N : ℝ) / (q₀ : ℝ) + 1 := by
    have hq₀p : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀_pos
    have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    gcongr
  have hsum_bound :
      (∑ h ∈ Finset.Icc 1 (N - 1), Real.linearExpBound N ((h : ℝ) * (2 * t))) ≤
        ((N : ℝ) / (q₀ : ℝ) + 1) * (3 * (N : ℝ) + (q₀ : ℝ) * (1 + 2 * Real.log (N : ℝ))) := by
    refine hsum_lin.trans (mul_le_mul hNM ?_ (by positivity) (by positivity))
    gcongr
  have hP2_expanded : P ^ 2 ≤ 6 * (N : ℝ) ^ 2 / (q₀ : ℝ) +
      ((N : ℝ) + 6 * (N : ℝ) + 2 * (N : ℝ) * (1 + 2 * Real.log (N : ℝ)) +
        2 * (q₀ : ℝ) * (1 + 2 * Real.log (N : ℝ))) := by
    have hq₀p : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀_pos
    have hexpand :
        2 * (((N : ℝ) / (q₀ : ℝ) + 1) * (3 * (N : ℝ) + (q₀ : ℝ) * (1 + 2 * Real.log (N : ℝ)))) =
          6 * (N : ℝ) ^ 2 / (q₀ : ℝ) + 2 * (N : ℝ) * (1 + 2 * Real.log (N : ℝ)) + 6 * (N : ℝ) +
            2 * (q₀ : ℝ) * (1 + 2 * Real.log (N : ℝ)) := by
      field_simp [hq₀p.ne']
      ring
    linarith
  have hN_le_tail : (N : ℝ) ≤ (1 / 10000 : ℝ) * P ^ 2 := by
    have h1 : (10000 : ℝ) * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ (2 * ε) := by
      have h2 : (10000 : ℝ) ≤ (N : ℝ) ^ (2 * ε) := hpow.le.trans (hN_eps2_ge.trans hN_2eps_ge)
      nlinarith
    linarith
  have hNlog_le_tail : (N : ℝ) * (1 + 2 * Real.log (N : ℝ)) ≤ (1 / 10000 : ℝ) * P ^ 2 := by
    have h1 : (N : ℝ) * (1 + 2 * Real.log (N : ℝ)) ≤
        (N : ℝ) * ((1 / 10000 : ℝ) * (N : ℝ) ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_left hlog hNp.le
    have h2 : (N : ℝ) * ((1 / 10000 : ℝ) * (N : ℝ) ^ (ε / 2)) ≤
        (1 / 10000 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (2 * ε)) := by
      nlinarith
    linarith
  have hqlog_le_tail : (q₀ : ℝ) * (1 + 2 * Real.log (N : ℝ)) ≤ (1 / 32 : ℝ) * P ^ 2 := by
    have h1 : (q₀ : ℝ) ≤ P ^ 2 / D :=
      (by exact_mod_cast hq₀_le_Q₀ : (q₀ : ℝ) ≤ (Q₀ : ℝ)).trans hQ₀_le_real
    have h2 : (q₀ : ℝ) * D ≤ P ^ 2 := (le_div_iff₀ hD_pos).mp h1
    dsimp [D] at h2
    linarith
  have hq₀_upper : (q₀ : ℝ) ≤ 12 * ((N : ℝ) / P) ^ 2 := by
    have hhalf : (1 / 2 : ℝ) * P ^ 2 ≤ 6 * (N : ℝ) ^ 2 / (q₀ : ℝ) := by linarith
    have hq₀p : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀_pos
    have hmul : ((1 / 2 : ℝ) * P ^ 2) * (q₀ : ℝ) ≤ 6 * (N : ℝ) ^ 2 :=
      (le_div_iff₀ hq₀p).mp hhalf
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hP_pos 2)]
    linarith
  let g : ℕ := Nat.gcd (2 * q₀) p.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.natAbs (by omega)
  let q : ℕ := (2 * q₀) / g
  let a₂ : ℤ := p / (g : ℤ)
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.gcd_le_left p.natAbs (by omega)) hg_pos
  have hdvd_p : (g : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_right (2 * q₀) p.natAbs)
  have hp_eq : p = (g : ℤ) * a₂ := (Int.mul_ediv_cancel' hdvd_p).symm
  have h2q₀_eq : 2 * q₀ = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left (2 * q₀) p.natAbs)).symm
  have ha₂_natAbs : a₂.natAbs = p.natAbs / g := by
    have h1 : p.natAbs = g * a₂.natAbs := by rw [hp_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.eq_div_of_mul_eq_right hg_pos.ne' h1.symm
  have hcop : Nat.Coprime q a₂.natAbs := by
    rw [ha₂_natAbs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hq_le : (q : ℝ) ≤ 24 * ((N : ℝ) / P) ^ 2 := by
    have h1 : (q : ℝ) ≤ 2 * (q₀ : ℝ) := by exact_mod_cast Nat.div_le_self (2 * q₀) g
    linarith
  have hqt_bd : |(q : ℝ) * t - (a₂ : ℝ)| ≤ D / P ^ 2 := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hmul : (g : ℝ) * |(q : ℝ) * t - (a₂ : ℝ)| = |(q₀ : ℝ) * (2 * t) - (p : ℝ)| := by
      calc (g : ℝ) * |(q : ℝ) * t - (a₂ : ℝ)|
          = |(g : ℝ)| * |(q : ℝ) * t - (a₂ : ℝ)| := by
              rw [abs_of_pos (by positivity : (0 : ℝ) < g)]
        _ = |(g : ℝ) * ((q : ℝ) * t - (a₂ : ℝ))| := (abs_mul _ _).symm
        _ = |(q₀ : ℝ) * (2 * t) - (p : ℝ)| := by
              congr 1
              have h2q₀R : (2 : ℝ) * (q₀ : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast h2q₀_eq
              have hpR : (p : ℝ) = (g : ℝ) * (a₂ : ℝ) := by exact_mod_cast hp_eq
              calc (g : ℝ) * ((q : ℝ) * t - (a₂ : ℝ))
                  = ((g : ℝ) * (q : ℝ)) * t - (g : ℝ) * (a₂ : ℝ) := by ring
                _ = (2 * (q₀ : ℝ)) * t - (p : ℝ) := by rw [← h2q₀R, ← hpR]
                _ = (q₀ : ℝ) * (2 * t) - (p : ℝ) := by ring
    have hle : |(q : ℝ) * t - (a₂ : ℝ)| ≤ |(q₀ : ℝ) * (2 * t) - (p : ℝ)| := by
      rw [← hmul]
      exact le_mul_of_one_le_left (abs_nonneg _) hg1
    exact hle.trans (hq₀_bd.trans hQ₀_inv)
  have hq_le_N2 : q ≤ N ^ 2 := by
    have h1 : q ≤ 2 * q₀ := Nat.div_le_self (2 * q₀) g
    omega
  exact ⟨q, a₂, hq_pos, hcop, hq_le, hq_le_N2, hqt_bd⟩

private lemma quadPhaseCoeff_sub_natCast (p₁ pᵢ : ℤ) {q : ℕ} (hq : 1 ≤ q) (l : ℤ) :
    GaussSum.quadPhaseCoeff p₁ pᵢ q (l - (q : ℤ)) = GaussSum.quadPhaseCoeff p₁ pᵢ q l := by
  have : NeZero q := ⟨by omega⟩
  rw [GaussSum.quadPhaseCoeff_eq_div_linQuadGaussSum,
    GaussSum.quadPhaseCoeff_eq_div_linQuadGaussSum,
    GaussSum.linQuadGaussSum_eq_sum_stdAddChar,
    GaussSum.linQuadGaussSum_eq_sum_stdAddChar]
  congr 1
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  have hcast : ((pᵢ - (l - (q : ℤ)) : ℤ) : ZMod q) = ((pᵢ - l : ℤ) : ZMod q) := by
    simp [sub_eq_add_neg]
  rw [hcast]

private lemma quadWeylSum_eq_sum_centered_quadPhaseCoeff (N : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (a₁ a₂ : ℤ) (β₁ β₂ : ℝ) :
    quadWeylSum N ((a₁ : ℝ) / q + β₁) ((a₂ : ℝ) / q + β₂) =
      ∑ m ∈ Finset.Icc (-(((q - 1) / 2 : ℕ) : ℤ)) ((q / 2 : ℕ) : ℤ),
        GaussSum.quadPhaseCoeff a₂ a₁ q m *
          ∑ n ∈ Finset.Ioc 0 N,
            CircleMethod.stdExp ((n : ℝ) * ((m : ℝ) / q + β₁) + (n : ℝ) ^ 2 * β₂) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_pos : 0 < q := by omega
  have hIcc_Ioc : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [quadWeylSum_def, hIcc_Ioc]
  have hterm : ∀ n ∈ Finset.Ioc 0 N,
      CircleMethod.stdExp ((n : ℝ) * ((a₁ : ℝ) / q + β₁) + (n : ℝ) ^ 2 * ((a₂ : ℝ) / q + β₂)) =
        ∑ l ∈ Finset.range q, GaussSum.quadPhaseCoeff a₂ a₁ q (l : ℤ) *
          CircleMethod.stdExp ((n : ℝ) * ((l : ℝ) / q + β₁) + (n : ℝ) ^ 2 * β₂) := by
    intro n _
    have hsplit : (n : ℝ) * ((a₁ : ℝ) / q + β₁) + (n : ℝ) ^ 2 * ((a₂ : ℝ) / q + β₂) =
        ((n : ℝ) * (a₁ : ℝ) + (n : ℝ) ^ 2 * (a₂ : ℝ)) / q +
          ((n : ℝ) * β₁ + (n : ℝ) ^ 2 * β₂) := by
      field_simp [hq_ne]
      ring
    have hqph : CircleMethod.stdExp (((n : ℝ) * (a₁ : ℝ) + (n : ℝ) ^ 2 * (a₂ : ℝ)) / q) =
        GaussSum.quadPhase a₂ a₁ q (n : ℤ) := by
      rw [CircleMethod.stdExp_def, GaussSum.quadPhase_def]
      congr 1
      push_cast
      ring
    rw [hsplit, CircleMethod.stdExp_add, hqph,
      ← GaussSum.sum_quadPhaseCoeff_mul_exp a₂ a₁ hq_pos (n : ℤ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc]
    congr 1
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * ((n : ℤ) : ℂ) / (q : ℂ)) =
        CircleMethod.stdExp ((l : ℝ) * (n : ℝ) / q) := by
      rw [CircleMethod.stdExp_def]
      congr 1
      push_cast
      ring
    rw [hexp, ← CircleMethod.stdExp_add]
    congr 1
    field_simp [hq_ne]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  let L_lo : ℤ := -(((q - 1) / 2 : ℕ) : ℤ)
  let L_hi : ℤ := ((q / 2 : ℕ) : ℤ)
  let φ : ℕ → ℤ := fun l ↦ if l ≤ q / 2 then (l : ℤ) else (l : ℤ) - (q : ℤ)
  let ψ : ℤ → ℕ := fun m ↦ (m % (q : ℤ)).toNat
  have hhalf_sum : q / 2 + (q - 1) / 2 + 1 = q := by omega
  refine Finset.sum_bij' (fun l _ ↦ φ l) (fun m _ ↦ ψ m) (fun l hl ↦ ?_) (fun m hm ↦ ?_)
    (fun l hl ↦ ?_) (fun m hm ↦ ?_) (fun l hl ↦ ?_)
  · rw [Finset.mem_range] at hl
    rw [Finset.mem_Icc]
    dsimp [φ]
    split_ifs <;> omega
  · rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    dsimp [ψ]
    have hqZ : (0 : ℤ) < q := by omega
    exact (Int.toNat_lt (Int.emod_nonneg m hqZ.ne')).mpr (Int.emod_lt_of_pos m hqZ)
  · rw [Finset.mem_range] at hl
    dsimp [φ, ψ]
    have hqZ : (0 : ℤ) < q := by omega
    split_ifs with hle
    · have hmod : ((l : ℤ) % (q : ℤ)) = (l : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod, Int.toNat_natCast]
    · have hmod : (((l : ℤ) - (q : ℤ)) % (q : ℤ)) = (l : ℤ) := by
        rw [Int.sub_emod_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod, Int.toNat_natCast]
  · rw [Finset.mem_Icc] at hm
    dsimp [φ, ψ]
    have hqZ : (0 : ℤ) < q := by omega
    rcases le_or_gt 0 m with hm0 | hm0
    · have hmod : m % (q : ℤ) = m := Int.emod_eq_of_lt hm0 (by omega)
      have hle : m.toNat ≤ q / 2 := by omega
      rw [hmod]
      simp only [hle, ↓reduceIte, Int.toNat_of_nonneg hm0]
    · have hmod : m % (q : ℤ) = m + (q : ℤ) := by
        have h1 := Int.add_emod_right m (q : ℤ)
        rw [← h1]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hgt : ¬ (m + (q : ℤ)).toNat ≤ q / 2 := by omega
      rw [hmod]
      simp only [hgt, ↓reduceIte]
      have hnn : 0 ≤ m + (q : ℤ) := by omega
      omega
  · dsimp [φ]
    split_ifs with hle
    · rfl
    · rw [quadPhaseCoeff_sub_natCast a₂ a₁ hq (l : ℤ)]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hshift : (n : ℝ) * (((l : ℤ) - (q : ℤ) : ℝ) / (q : ℝ) + β₁) + (n : ℝ) ^ 2 * β₂ =
          ((n : ℝ) * ((l : ℝ) / (q : ℝ) + β₁) + (n : ℝ) ^ 2 * β₂) - (n : ℤ) := by
        push_cast
        field_simp [hq_ne]
        ring
      rw [show (((((l : ℤ) - (q : ℤ) : ℤ) : ℝ) / (q : ℝ) + β₁)) =
          ((l : ℤ) - (q : ℤ) : ℝ) / (q : ℝ) + β₁ by push_cast; rfl,
        hshift, CircleMethod.stdExp_sub_intCast]

private lemma norm_quadPhaseCoeff_le_sqrt_two_div {q : ℕ} (hq : 1 ≤ q) {a₁ a₂ : ℤ}
    (hcop : Nat.Coprime q a₂.natAbs) (m : ℤ) :
    ‖GaussSum.quadPhaseCoeff a₂ a₁ q m‖ ≤ Real.sqrt (2 / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [GaussSum.quadPhaseCoeff_eq_div_linQuadGaussSum, ← quadModSum_eq_linQuadGaussSum,
    norm_div, Complex.norm_natCast]
  have hcop' : Nat.Coprime q (Nat.gcd (a₁ - m).natAbs a₂.natAbs) :=
    hcop.coprime_dvd_right (Nat.gcd_dvd_right _ _)
  have hbd := div_le_div_of_nonneg_right (norm_quadModSum_le_sqrt_two_mul hq hcop') hq_pos.le
  refine hbd.trans_eq ?_
  calc Real.sqrt (2 * (q : ℝ)) / (q : ℝ)
      = Real.sqrt (2 * (q : ℝ)) / Real.sqrt ((q : ℝ) ^ 2) := by rw [Real.sqrt_sq hq_pos.le]
    _ = Real.sqrt (2 * (q : ℝ) / (q : ℝ) ^ 2) := (Real.sqrt_div (by positivity) _).symm
    _ = Real.sqrt (2 / (q : ℝ)) := by congr 1; field_simp [hq_pos.ne']

private lemma norm_sum_Ioc_quad_phase_zero_le {N q : ℕ} (hq : 1 ≤ q) {β₁ β₂ : ℝ}
    (hβ₁_pos : 0 < |β₁|) (hβ₁_bd : |β₁| ≤ 1 / (2 * (q : ℝ)))
    (hβ₂_bd : 2 * (2 * (N : ℝ) + 1) * |β₂| < |β₁|) :
    ‖∑ n ∈ Finset.Ioc 0 N, CircleMethod.stdExp ((n : ℝ) * β₁ + (n : ℝ) ^ 2 * β₂)‖ ≤
      1 + 2 / |β₁| := by
  let φ : ℕ → ℝ := fun n ↦ (n : ℝ) * β₁ + (n : ℝ) ^ 2 * β₂
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hβ₁_half : |β₁| ≤ 1 / 2 := hβ₁_bd.trans (by
    rw [one_div_le_one_div (by positivity) two_pos]
    linarith)
  let θ : ℝ := |β₁| / 2
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_half : θ ≤ 1 / 2 := by dsimp [θ]; linarith
  have hmono : (∀ n₁ ∈ Finset.Ico 1 N, ∀ n₂ ∈ Finset.Ico 1 N,
        n₁ ≤ n₂ → φ (n₁ + 1) - φ n₁ ≤ φ (n₂ + 1) - φ n₂) ∨
      (∀ n₁ ∈ Finset.Ico 1 N, ∀ n₂ ∈ Finset.Ico 1 N,
        n₁ ≤ n₂ → φ (n₂ + 1) - φ n₂ ≤ φ (n₁ + 1) - φ n₁) := by
    have hdiff : ∀ n : ℕ, φ (n + 1) - φ n = β₁ + (2 * (n : ℝ) + 1) * β₂ := fun n ↦ by
      dsimp [φ]; push_cast; ring
    rcases le_or_gt 0 β₂ with hβ₂ | hβ₂
    · refine Or.inl fun n₁ _ n₂ _ hle ↦ ?_
      rw [hdiff, hdiff]
      have hleR : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast hle
      nlinarith
    · refine Or.inr fun n₁ _ n₂ _ hle ↦ ?_
      rw [hdiff, hdiff]
      have hleR : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast hle
      nlinarith
  have hΔ_bd : ∀ n ∈ Finset.Ico 1 N, |(2 * (n : ℝ) + 1) * β₂| ≤ |β₁| / 2 := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2.le
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h1 : (2 * (n : ℝ) + 1) * |β₂| ≤ (2 * (N : ℝ) + 1) * |β₂| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hΔ_eq : ∀ n : ℕ, φ (n + 1) - φ n = β₁ + (2 * (n : ℝ) + 1) * β₂ := fun n ↦ by
    dsimp [φ]; push_cast; ring
  have hkus : ‖∑ n ∈ Finset.Ioc 0 N, CircleMethod.stdExp (φ n)‖ ≤ 1 + 1 / θ := by
    rcases lt_or_gt_of_ne (abs_pos.mp hβ₁_pos) with hneg | hpos
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hθ_pos hθ_half ?_ hmono
      intro n hn
      have h1 := abs_le.mp (hΔ_bd n hn)
      have habs : |β₁| = -β₁ := abs_of_neg hneg
      rw [hΔ_eq]
      dsimp [θ]
      push_cast
      constructor <;> linarith
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hθ_pos hθ_half ?_ hmono
      intro n hn
      have h1 := abs_le.mp (hΔ_bd n hn)
      have habs : |β₁| = β₁ := abs_of_pos hpos
      rw [hΔ_eq]
      dsimp [θ]
      push_cast
      constructor <;> linarith
  refine hkus.trans_eq ?_
  dsimp [θ]
  field_simp [hβ₁_pos.ne']

private lemma norm_sum_Ioc_quad_phase_ne_zero_le {N q : ℕ} (hq : 1 ≤ q) {m : ℤ}
    (hm_mem : m ∈ Finset.Icc (-(((q - 1) / 2 : ℕ) : ℤ)) ((q / 2 : ℕ) : ℤ)) (hm0 : m ≠ 0)
    {β₁ β₂ : ℝ} (hβ₁_bd : |β₁| ≤ 1 / (2 * (q : ℝ)))
    (hβ₂_bd : (2 * (N : ℝ) + 1) * |β₂| ≤ 1 / (16 * (q : ℝ))) :
    ‖∑ n ∈ Finset.Ioc 0 N,
        CircleMethod.stdExp ((n : ℝ) * ((m : ℝ) / q + β₁) + (n : ℝ) ^ 2 * β₂)‖ ≤
      1 + 4 * (q : ℝ) / |(m : ℝ)| := by
  rw [Finset.mem_Icc] at hm_mem
  have hq_ge2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let φ : ℕ → ℝ := fun n ↦ (n : ℝ) * ((m : ℝ) / q + β₁) + (n : ℝ) ^ 2 * β₂
  have hΔ_eq : ∀ n : ℕ, φ (n + 1) - φ n = (m : ℝ) / q + β₁ + (2 * (n : ℝ) + 1) * β₂ := fun n ↦ by
    dsimp [φ]; push_cast; ring
  have hm_abs_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm0)
  have hm_abs_le : |(m : ℝ)| ≤ (q : ℝ) / 2 := by
    have hnat : m.natAbs ≤ q / 2 := by omega
    have h1 : (m.natAbs : ℝ) ≤ (q / 2 : ℕ) := by exact_mod_cast hnat
    have h2 : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
      have : 2 * (q / 2) ≤ q := Nat.mul_div_le q 2
      exact_mod_cast
        (by linarith [show (2 : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) by exact_mod_cast this])
    rw [← Int.cast_abs, show |m| = (m.natAbs : ℤ) from Int.abs_eq_natAbs m, Int.cast_natCast]
    exact h1.trans h2
  let θ : ℝ := |(m : ℝ)| / (4 * (q : ℝ))
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_eighth : θ ≤ 1 / 8 := by
    dsimp [θ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hθ_half : θ ≤ 1 / 2 := hθ_eighth.trans (by norm_num)
  have hmono : (∀ n₁ ∈ Finset.Ico 1 N, ∀ n₂ ∈ Finset.Ico 1 N,
        n₁ ≤ n₂ → φ (n₁ + 1) - φ n₁ ≤ φ (n₂ + 1) - φ n₂) ∨
      (∀ n₁ ∈ Finset.Ico 1 N, ∀ n₂ ∈ Finset.Ico 1 N,
        n₁ ≤ n₂ → φ (n₂ + 1) - φ n₂ ≤ φ (n₁ + 1) - φ n₁) := by
    rcases le_or_gt 0 β₂ with hβ₂ | hβ₂
    · refine Or.inl fun n₁ _ n₂ _ hle ↦ ?_
      rw [hΔ_eq, hΔ_eq]
      have hleR : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast hle
      nlinarith
    · refine Or.inr fun n₁ _ n₂ _ hle ↦ ?_
      rw [hΔ_eq, hΔ_eq]
      have hleR : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast hle
      nlinarith
  have herr_bd : ∀ n ∈ Finset.Ico 1 N, |β₁ + (2 * (n : ℝ) + 1) * β₂| ≤ 9 / (16 * (q : ℝ)) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2.le
    have h2 : |(2 * (n : ℝ) + 1) * β₂| ≤ 1 / (16 * (q : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans hβ₂_bd
    have hsum_916 : 1 / (2 * (q : ℝ)) + 1 / (16 * (q : ℝ)) = 9 / (16 * (q : ℝ)) := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hkus : ‖∑ n ∈ Finset.Ioc 0 N, CircleMethod.stdExp (φ n)‖ ≤ 1 + 1 / θ := by
    rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hθ_pos hθ_half ?_ hmono
      intro n hn
      have h1 := abs_le.mp (herr_bd n hn)
      have hm_le_m1 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      have habs : |(m : ℝ)| = -(m : ℝ) := abs_of_neg (by exact_mod_cast hm_neg)
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq_ge2
      have hlo_q : -((q : ℝ) / 2) / (q : ℝ) = -(1 / 2) := by field_simp [hq_pos.ne']
      have hlo : -1 + θ ≤ (m : ℝ) / q - 9 / (16 * (q : ℝ)) := by
        have hmq : -((q : ℝ) / 2) / (q : ℝ) ≤ (m : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hq_pos.le
        have h9q : 9 / (16 * (q : ℝ)) ≤ 9 / 32 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        linarith
      have hhi : (m : ℝ) / q + 9 / (16 * (q : ℝ)) ≤ -θ := by
        dsimp [θ]
        rw [habs]
        have h9 : 9 / (16 * (q : ℝ)) ≤ 9 * (-(m : ℝ)) / (16 * (q : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hdiv : (m : ℝ) / (q : ℝ) + 9 * (-(m : ℝ)) / (16 * (q : ℝ)) =
            -(7 * (-(m : ℝ)) / (16 * (q : ℝ))) := by field_simp [hq_pos.ne']; ring
        have h4 : 4 * (-(m : ℝ)) / (16 * (q : ℝ)) = (-(m : ℝ)) / (4 * (q : ℝ)) := by
          field_simp [hq_pos.ne']; ring
        have h47 : 4 * (-(m : ℝ)) / (16 * (q : ℝ)) ≤ 7 * (-(m : ℝ)) / (16 * (q : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      rw [hΔ_eq]
      push_cast
      exact ⟨by linarith, by linarith⟩
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hθ_pos hθ_half ?_ hmono
      intro n hn
      have h1 := abs_le.mp (herr_bd n hn)
      have hm_ge_1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have habs : |(m : ℝ)| = (m : ℝ) := abs_of_pos (by exact_mod_cast hm_pos)
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq_ge2
      have hhi_q : ((q : ℝ) / 2) / (q : ℝ) = 1 / 2 := by field_simp [hq_pos.ne']
      have hlo : θ ≤ (m : ℝ) / q - 9 / (16 * (q : ℝ)) := by
        dsimp [θ]
        rw [habs]
        have h9 : 9 / (16 * (q : ℝ)) ≤ 9 * (m : ℝ) / (16 * (q : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hdiv : (m : ℝ) / (q : ℝ) - 9 * (m : ℝ) / (16 * (q : ℝ)) =
            7 * (m : ℝ) / (16 * (q : ℝ)) := by field_simp [hq_pos.ne']; ring
        have h4 : 4 * (m : ℝ) / (16 * (q : ℝ)) = (m : ℝ) / (4 * (q : ℝ)) := by
          field_simp [hq_pos.ne']; ring
        have h47 : 4 * (m : ℝ) / (16 * (q : ℝ)) ≤ 7 * (m : ℝ) / (16 * (q : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hhi : (m : ℝ) / q + 9 / (16 * (q : ℝ)) ≤ 1 - θ := by
        have hmq : (m : ℝ) / (q : ℝ) ≤ ((q : ℝ) / 2) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hq_pos.le
        have h9q : 9 / (16 * (q : ℝ)) ≤ 9 / 32 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        linarith
      rw [hΔ_eq]
      push_cast
      exact ⟨by linarith, by linarith⟩
  refine hkus.trans_eq ?_
  dsimp [θ]
  field_simp [hm_abs_pos.ne', hq_pos.ne']

private lemma sum_Icc_erase_zero_inv_abs_le {q : ℕ} (hq : 1 ≤ q) :
    (∑ m ∈ (Finset.Icc (-(((q - 1) / 2 : ℕ) : ℤ)) ((q / 2 : ℕ) : ℤ)).erase 0,
        (1 : ℝ) / |(m : ℝ)|) ≤
      2 * (1 + Real.log (q : ℝ)) := by
  let S := (Finset.Icc (-(((q - 1) / 2 : ℕ) : ℤ)) ((q / 2 : ℕ) : ℤ)).erase 0
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun m : ℤ ↦ 0 < m)
    (fun m ↦ (1 : ℝ) / |(m : ℝ)|)).symm
  have hpos_le : (∑ m ∈ S.filter (fun m : ℤ ↦ 0 < m), (1 : ℝ) / |(m : ℝ)|) ≤
      ∑ k ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (k : ℝ) := by
    have hbij : (∑ m ∈ S.filter (fun m : ℤ ↦ 0 < m), (1 : ℝ) / |(m : ℝ)|) =
        ∑ k ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_nbij (fun m ↦ m.toNat) ?_ ?_ ?_ fun m hm ↦ ?_
      · intro m hm
        simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hm
        rw [Finset.mem_Icc]
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [S, Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        dsimp only at heq
        omega
      · intro k hk
        rw [Set.mem_image]
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨(k : ℤ), Finset.mem_coe.mpr (by
          simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]; omega), by simp⟩
      · simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hm
        have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.2
        rw [abs_of_pos hpos, show ((m.toNat : ℕ) : ℝ) = ((m.toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
    exact hbij.le
  have hneg_le : (∑ m ∈ S.filter (fun m : ℤ ↦ ¬ 0 < m), (1 : ℝ) / |(m : ℝ)|) ≤
      ∑ k ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (k : ℝ) := by
    have hbij : (∑ m ∈ S.filter (fun m : ℤ ↦ ¬ 0 < m), (1 : ℝ) / |(m : ℝ)|) =
        ∑ k ∈ Finset.Icc 1 ((q - 1) / 2), (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_nbij (fun m ↦ (-m).toNat) ?_ ?_ ?_ fun m hm ↦ ?_
      · intro m hm
        simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hm
        rw [Finset.mem_Icc]
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
          at hm₁ hm₂
        dsimp only at heq
        omega
      · intro k hk
        rw [Set.mem_image]
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨-(k : ℤ), Finset.mem_coe.mpr (by
          simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]; omega), by simp⟩
      · simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hm
        have hneg : (m : ℝ) < 0 := by exact_mod_cast (by omega : m < 0)
        rw [abs_of_neg hneg, show (((-m).toNat : ℕ) : ℝ) = (((-m).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg (by omega), Int.cast_neg]
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.div_le_div_right (Nat.sub_le q 1)))
      fun _ _ _ ↦ by positivity
  have hharm : (∑ k ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (q : ℝ) := by
    rcases Nat.lt_or_ge q 2 with hq1 | hq2
    · have : q = 1 := by omega
      subst this
      simp
    · have hharm_eq : (∑ k ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (k : ℝ)) = (harmonic (q / 2) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        simp only [one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      have hlog : Real.log ((q / 2 : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.div_le_self q 2)
      exact (hharm_eq.trans_le (harmonic_le_one_add_log (q / 2))).trans (by linarith)
  linarith

private lemma exists_rat_approx_of_norm_quadWeylSum_ge_large {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : 1 ≤ N) (hN_ge : ⌈(10000 * (1 + 8 / ε)) ^ (4 / ε)⌉₊ + 2 ≤ N)
    {x t P : ℝ} (hP_lo : (N : ℝ) ^ (1 / 2 + ε) ≤ P) (hP_norm : P ≤ ‖quadWeylSum N x t‖) :
    ∃ (q : ℕ) (a₁ a₂ : ℤ), 1 ≤ q ∧ Nat.Coprime q (Nat.gcd a₁.natAbs a₂.natAbs) ∧
      (q : ℝ) ≤ 120 * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ ε ∧
      |(q : ℝ) * x - a₁| ≤ 120 * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1) ∧
      |(q : ℝ) * t - a₂| ≤ 120 * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 2) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP_hi : P ≤ (N : ℝ) := hP_norm.trans (norm_quadWeylSum_le N x t)
  have hP_ge1 : 1 ≤ P := (Real.one_le_rpow h1N (by positivity)).trans hP_lo
  have hP_pos : 0 < P := by positivity
  have hNeps_ge1 : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow h1N hε.le
  obtain ⟨hlog, hpow⟩ := one_add_two_mul_log_le_of_large hε hN_ge
  have hweyl : P ^ 2 ≤ (N : ℝ) +
      2 * ∑ h ∈ Finset.Icc 1 (N - 1), Real.linearExpBound N ((h : ℝ) * (2 * t)) :=
    (pow_le_pow_left₀ hP_pos.le hP_norm 2).trans (norm_quadWeylSum_sq_le_weyl_diff hN x t)
  obtain ⟨q, a₂, hq_pos, hcop_a₂, hq_le, hq_le_N2, hqt_bd⟩ :=
    exists_rat_approx_quad_coeff hε hN hP_lo hP_hi hlog hpow hweyl
  have hq_cast_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  let a₁ : ℤ := round ((q : ℝ) * x)
  let β₁ : ℝ := x - (a₁ : ℝ) / q
  let β₂ : ℝ := t - (a₂ : ℝ) / q
  have hx_eq : x = (a₁ : ℝ) / q + β₁ := by dsimp [β₁]; ring
  have ht_eq : t = (a₂ : ℝ) / q + β₂ := by dsimp [β₂]; ring
  have hqx_bd : |(q : ℝ) * x - (a₁ : ℝ)| ≤ 1 / 2 := abs_sub_round ((q : ℝ) * x)
  have hβ₁_bd : |β₁| ≤ 1 / (2 * (q : ℝ)) := by
    have hrew : |β₁| = |(q : ℝ) * x - (a₁ : ℝ)| / (q : ℝ) := by
      calc |β₁| = |((q : ℝ) * x - (a₁ : ℝ)) / (q : ℝ)| := by
            congr 1; dsimp [β₁]; field_simp [hq_cast_pos.ne']
        _ = |(q : ℝ) * x - (a₁ : ℝ)| / (q : ℝ) := by
            rw [abs_div, abs_of_pos hq_cast_pos]
    rw [hrew]
    exact (div_le_div_of_nonneg_right hqx_bd hq_cast_pos.le).trans_eq (by ring)
  have hN_eps2_le_eps : (N : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
  have h32log_le : 32 * (1 + 2 * Real.log (N : ℝ)) ≤ (32 / 10000 : ℝ) * (N : ℝ) ^ (ε / 2) := by
    linarith
  have hqt_rpow : |(q : ℝ) * t - (a₂ : ℝ)| ≤ ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 2) := by
    have h1 : 32 * (1 + 2 * Real.log (N : ℝ)) ≤ (N : ℝ) ^ ε := by
      linarith [hNeps_ge1, hN_eps2_le_eps]
    have h2 : ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 2) = (N : ℝ) ^ ε / P ^ 2 := by
      calc ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 2)
          = ((N : ℝ) ^ (2 : ℕ) * (N : ℝ) ^ (ε - 2)) / P ^ 2 := by rw [div_pow]; ring
        _ = ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (ε - 2)) / P ^ 2 := by
            rw [show (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (2 : ℝ) by norm_cast]
        _ = (N : ℝ) ^ (2 + (ε - 2)) / P ^ 2 := by rw [← Real.rpow_add hNp]
        _ = (N : ℝ) ^ ε / P ^ 2 := by congr 2; ring
    rw [h2]
    exact hqt_bd.trans (div_le_div_of_nonneg_right h1 (by positivity))
  have hN2β₂_bd : (2 * (N : ℝ) + 1) * |β₂| ≤ 1 / (16 * (q : ℝ)) := by
    have hβ₂_eq : |β₂| = |(q : ℝ) * t - (a₂ : ℝ)| / (q : ℝ) := by
      calc |β₂| = |((q : ℝ) * t - (a₂ : ℝ)) / (q : ℝ)| := by
            congr 1; dsimp [β₂]; field_simp [hq_cast_pos.ne']
        _ = |(q : ℝ) * t - (a₂ : ℝ)| / (q : ℝ) := by
            rw [abs_div, abs_of_pos hq_cast_pos]
    have h2N1 : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith
    have hN_2eps_ge : (N : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ (2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
    have hP2_ge : (N : ℝ) * (N : ℝ) ^ (2 * ε) ≤ P ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hP_lo 2
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 + ε)) 2, ← Real.rpow_mul hNp.le,
        show (1 / 2 + ε) * (2 : ℕ) = 1 + 2 * ε by norm_num; ring,
        Real.rpow_add hNp, Real.rpow_one] at h1
      exact h1
    have hnum : (2 * (N : ℝ) + 1) * (32 * (1 + 2 * Real.log (N : ℝ))) ≤
        (1 / 16 : ℝ) * P ^ 2 := by
      have h1 : (2 * (N : ℝ) + 1) * (32 * (1 + 2 * Real.log (N : ℝ))) ≤
          (3 * (N : ℝ)) * ((32 / 10000 : ℝ) * (N : ℝ) ^ (ε / 2)) :=
        mul_le_mul h2N1 h32log_le (by positivity) (by positivity)
      have h2 : (3 * (N : ℝ)) * ((32 / 10000 : ℝ) * (N : ℝ) ^ (ε / 2)) ≤
          (96 / 10000 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (2 * ε)) := by
        have : 0 ≤ (N : ℝ) := hNp.le
        nlinarith
      linarith [show (0 : ℝ) ≤ P ^ 2 by positivity]
    have hdiv : (2 * (N : ℝ) + 1) * |(q : ℝ) * t - (a₂ : ℝ)| ≤ 1 / 16 := by
      have h1 : (2 * (N : ℝ) + 1) * |(q : ℝ) * t - (a₂ : ℝ)| ≤
          (2 * (N : ℝ) + 1) * (32 * (1 + 2 * Real.log (N : ℝ))) / P ^ 2 := by
        calc (2 * (N : ℝ) + 1) * |(q : ℝ) * t - (a₂ : ℝ)|
            ≤ (2 * (N : ℝ) + 1) * (32 * (1 + 2 * Real.log (N : ℝ)) / P ^ 2) :=
              mul_le_mul_of_nonneg_left hqt_bd (by positivity)
          _ = (2 * (N : ℝ) + 1) * (32 * (1 + 2 * Real.log (N : ℝ))) / P ^ 2 := by ring
      exact h1.trans ((div_le_iff₀ (pow_pos hP_pos 2)).mpr (by linarith))
    rw [hβ₂_eq, mul_div_assoc', div_le_div_iff₀ hq_cast_pos (by positivity)]
    nlinarith
  have hcop_all : Nat.Coprime q (Nat.gcd a₁.natAbs a₂.natAbs) :=
    hcop_a₂.coprime_dvd_right (Nat.gcd_dvd_right _ _)
  have hq_final : (q : ℝ) ≤ 120 * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ ε := by
    calc (q : ℝ) ≤ 24 * ((N : ℝ) / P) ^ 2 := hq_le
      _ ≤ 120 * ((N : ℝ) / P) ^ 2 * 1 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ 120 * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hNeps_ge1 (by positivity)
  have hqt_final : |(q : ℝ) * t - (a₂ : ℝ)| ≤ 120 * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 2) := by
    calc |(q : ℝ) * t - (a₂ : ℝ)|
        ≤ 1 * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 2) := by simpa using hqt_rpow
      _ ≤ 120 * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  refine ⟨q, a₁, a₂, hq_pos, hcop_all, hq_final, ?_, hqt_final⟩
  have hqx_eq : |(q : ℝ) * x - (a₁ : ℝ)| = (q : ℝ) * |β₁| := by
    calc |(q : ℝ) * x - (a₁ : ℝ)|
        = |(q : ℝ) * β₁| := by congr 1; dsimp [β₁]; field_simp [hq_cast_pos.ne']
      _ = (q : ℝ) * |β₁| := by rw [abs_mul, abs_of_pos hq_cast_pos]
  rcases le_or_gt |β₁| (2 * (2 * (N : ℝ) + 1) * |β₂|) with hsmall | hlarge
  · have hqβ₂ : (q : ℝ) * |β₂| = |(q : ℝ) * t - (a₂ : ℝ)| := by
      calc (q : ℝ) * |β₂|
          = |(q : ℝ) * β₂| := by rw [abs_mul, abs_of_pos hq_cast_pos]
        _ = |(q : ℝ) * t - (a₂ : ℝ)| := by congr 1; dsimp [β₂]; field_simp [hq_cast_pos.ne']
    have hqx_le : |(q : ℝ) * x - (a₁ : ℝ)| ≤
        2 * (2 * (N : ℝ) + 1) * |(q : ℝ) * t - (a₂ : ℝ)| := by
      rw [hqx_eq, ← hqβ₂]
      nlinarith [mul_le_mul_of_nonneg_left hsmall hq_cast_pos.le]
    have h2N1 : 2 * (2 * (N : ℝ) + 1) ≤ 6 * (N : ℝ) := by linarith
    have h32_eps : 32 * (1 + 2 * Real.log (N : ℝ)) ≤ (32 / 10000 : ℝ) * (N : ℝ) ^ ε := by
      linarith [show (0 : ℝ) ≤ (32 / 10000 : ℝ) by norm_num]
    have hbd1 : |(q : ℝ) * x - (a₁ : ℝ)| ≤
        (6 * (N : ℝ)) * ((32 / 10000 : ℝ) * (N : ℝ) ^ ε / P ^ 2) := by
      refine hqx_le.trans (mul_le_mul h2N1 ?_ (abs_nonneg _) (by positivity))
      exact hqt_bd.trans (div_le_div_of_nonneg_right h32_eps (by positivity))
    have hbd2 : (6 * (N : ℝ)) * ((32 / 10000 : ℝ) * (N : ℝ) ^ ε / P ^ 2) ≤
        ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1) := by
      have heq : ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1) = (N : ℝ) * (N : ℝ) ^ ε / P ^ 2 := by
        calc ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1)
            = ((N : ℝ) ^ (2 : ℕ) * (N : ℝ) ^ (ε - 1)) / P ^ 2 := by rw [div_pow]; ring
          _ = ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (ε - 1)) / P ^ 2 := by
              rw [show (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (2 : ℝ) by norm_cast]
          _ = (N : ℝ) ^ (2 + (ε - 1)) / P ^ 2 := by rw [← Real.rpow_add hNp]
          _ = (N : ℝ) ^ (1 + ε) / P ^ 2 := by congr 2; ring
          _ = ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ε) / P ^ 2 := by rw [Real.rpow_add hNp]
          _ = (N : ℝ) * (N : ℝ) ^ ε / P ^ 2 := by rw [Real.rpow_one]
      rw [heq]
      have h1 : (6 * (N : ℝ)) * ((32 / 10000 : ℝ) * (N : ℝ) ^ ε) ≤ (N : ℝ) * (N : ℝ) ^ ε := by
        have hnn : 0 ≤ (N : ℝ) * (N : ℝ) ^ ε := by positivity
        calc (6 * (N : ℝ)) * ((32 / 10000 : ℝ) * (N : ℝ) ^ ε)
            = (192 / 10000 : ℝ) * ((N : ℝ) * (N : ℝ) ^ ε) := by ring
          _ ≤ 1 * ((N : ℝ) * (N : ℝ) ^ ε) := mul_le_mul_of_nonneg_right (by norm_num) hnn
          _ = (N : ℝ) * (N : ℝ) ^ ε := one_mul _
      calc (6 * (N : ℝ)) * ((32 / 10000 : ℝ) * (N : ℝ) ^ ε / P ^ 2)
          = ((6 * (N : ℝ)) * ((32 / 10000 : ℝ) * (N : ℝ) ^ ε)) / P ^ 2 := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ ε / P ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
    calc |(q : ℝ) * x - (a₁ : ℝ)|
        ≤ 1 * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1) := by simpa using hbd1.trans hbd2
      _ ≤ 120 * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  · have hβ₁_pos : 0 < |β₁| := lt_of_le_of_lt (by positivity) hlarge
    have hdecomp := quadWeylSum_eq_sum_centered_quadPhaseCoeff N hq_pos a₁ a₂ β₁ β₂
    rw [← hx_eq, ← ht_eq] at hdecomp
    let L_lo : ℤ := -(((q - 1) / 2 : ℕ) : ℤ)
    let L_hi : ℤ := ((q / 2 : ℕ) : ℤ)
    let S := Finset.Icc L_lo L_hi
    have h0_mem : (0 : ℤ) ∈ S :=
      Finset.mem_Icc.mpr ⟨by dsimp [L_lo]; omega, by dsimp [L_hi]; omega⟩
    have hS_split : ∀ g : ℤ → ℝ,
        ∑ m ∈ S, g m = g 0 + ∑ m ∈ S.erase 0, g m := fun g ↦
      (Finset.add_sum_erase S g h0_mem).symm
    have hsum_norm : P ≤
        ∑ m ∈ S, Real.sqrt (2 / (q : ℝ)) *
          ‖∑ n ∈ Finset.Ioc 0 N,
            CircleMethod.stdExp ((n : ℝ) * ((m : ℝ) / q + β₁) + (n : ℝ) ^ 2 * β₂)‖ := by
      refine hP_norm.trans ?_
      rw [hdecomp]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_quadPhaseCoeff_le_sqrt_two_div hq_pos hcop_a₂ m) (norm_nonneg _)
    have h0_bd : Real.sqrt (2 / (q : ℝ)) *
        ‖∑ n ∈ Finset.Ioc 0 N,
          CircleMethod.stdExp ((n : ℝ) * (((0 : ℤ) : ℝ) / q + β₁) + (n : ℝ) ^ 2 * β₂)‖ ≤
        Real.sqrt (2 / (q : ℝ)) * (1 + 2 / |β₁|) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      simpa using norm_sum_Ioc_quad_phase_zero_le hq_pos hβ₁_pos hβ₁_bd hlarge
    have hm_bd : ∀ m ∈ S.erase 0, Real.sqrt (2 / (q : ℝ)) *
        ‖∑ n ∈ Finset.Ioc 0 N,
          CircleMethod.stdExp ((n : ℝ) * ((m : ℝ) / q + β₁) + (n : ℝ) ^ 2 * β₂)‖ ≤
        Real.sqrt (2 / (q : ℝ)) * (1 + 4 * (q : ℝ) / |(m : ℝ)|) := fun m hm ↦ by
      rw [Finset.mem_erase] at hm
      exact mul_le_mul_of_nonneg_left
        (norm_sum_Ioc_quad_phase_ne_zero_le hq_pos hm.2 hm.1 hβ₁_bd hN2β₂_bd)
        (Real.sqrt_nonneg _)
    have hS_card : (S.card : ℝ) = (q : ℝ) := by
      dsimp [S, L_lo, L_hi]
      rw [Int.card_Icc]
      have h1 : (((q / 2 : ℕ) : ℤ) + 1 - -(((q - 1) / 2 : ℕ) : ℤ)) = (q : ℤ) := by omega
      exact_mod_cast (by rw [h1, Int.toNat_natCast] :
        ((((q / 2 : ℕ) : ℤ) + 1 - -(((q - 1) / 2 : ℕ) : ℤ)).toNat : ℤ) = q)
    have hS_erase_card : ((S.erase 0).card : ℝ) = (q : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem h0_mem, Nat.cast_sub (Finset.card_pos.mpr ⟨0, h0_mem⟩),
        hS_card, Nat.cast_one]
    have hsqrt_mul_q : Real.sqrt (2 / (q : ℝ)) * (q : ℝ) = Real.sqrt (2 * (q : ℝ)) := by
      calc Real.sqrt (2 / (q : ℝ)) * (q : ℝ)
          = Real.sqrt (2 / (q : ℝ)) * Real.sqrt ((q : ℝ) ^ 2) := by
              rw [Real.sqrt_sq hq_cast_pos.le]
        _ = Real.sqrt (2 / (q : ℝ) * (q : ℝ) ^ 2) :=
              (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (2 * (q : ℝ)) := by
              congr 1; field_simp [hq_cast_pos.ne']
    have hlog_q : 1 + Real.log (q : ℝ) ≤ 1 + 2 * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log hq_cast_pos (by exact_mod_cast hq_le_N2 : (q : ℝ) ≤ (N : ℝ) ^ 2)
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith only [h1]
    have hinv_sum :
        (∑ m ∈ S.erase 0, (1 : ℝ) / |(m : ℝ)|) ≤ 2 * (1 + 2 * Real.log (N : ℝ)) :=
      (sum_Icc_erase_zero_inv_abs_le hq_pos).trans (by linarith only [hlog_q])
    have htail_sum :
        Real.sqrt (2 / (q : ℝ)) * (1 + 2 / |β₁|) +
          ∑ m ∈ S.erase 0, Real.sqrt (2 / (q : ℝ)) * (1 + 4 * (q : ℝ) / |(m : ℝ)|) ≤
        Real.sqrt (2 * (q : ℝ)) * (9 * (1 + 2 * Real.log (N : ℝ))) +
          2 * Real.sqrt (2 / (q : ℝ)) / |β₁| := by
      have hsum_er :
          (∑ m ∈ S.erase 0, Real.sqrt (2 / (q : ℝ)) * (1 + 4 * (q : ℝ) / |(m : ℝ)|)) =
            Real.sqrt (2 / (q : ℝ)) *
              (((S.erase 0).card : ℝ) + 4 * (q : ℝ) * ∑ m ∈ S.erase 0, (1 : ℝ) / |(m : ℝ)|) := by
        have hdiv_sum : (∑ m ∈ S.erase 0, 4 * (q : ℝ) / |(m : ℝ)|) =
            4 * (q : ℝ) * ∑ m ∈ S.erase 0, (1 : ℝ) / |(m : ℝ)| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hdiv_sum]
      rw [hsum_er, hS_erase_card]
      have h1 : Real.sqrt (2 / (q : ℝ)) * (1 + 2 / |β₁|) +
          Real.sqrt (2 / (q : ℝ)) *
            ((q : ℝ) - 1 + 4 * (q : ℝ) * ∑ m ∈ S.erase 0, (1 : ℝ) / |(m : ℝ)|) =
          Real.sqrt (2 * (q : ℝ)) * (1 + 4 * ∑ m ∈ S.erase 0, (1 : ℝ) / |(m : ℝ)|) +
            2 * Real.sqrt (2 / (q : ℝ)) / |β₁| := by
        rw [← hsqrt_mul_q]
        ring
      rw [h1]
      have hlog_ge1 : 1 ≤ 1 + 2 * Real.log (N : ℝ) := by
        linarith only [Real.log_nonneg h1N]
      have hfac : 1 + 4 * ∑ m ∈ S.erase 0, (1 : ℝ) / |(m : ℝ)| ≤
          9 * (1 + 2 * Real.log (N : ℝ)) := by linarith only [hlog_ge1, hinv_sum]
      have hmul := mul_le_mul_of_nonneg_left hfac (Real.sqrt_nonneg (2 * (q : ℝ)))
      linarith only [hmul]
    have hP_split : P ≤
        Real.sqrt (2 * (q : ℝ)) * (9 * (1 + 2 * Real.log (N : ℝ))) +
          2 * Real.sqrt (2 / (q : ℝ)) / |β₁| := by
      calc P ≤ ∑ m ∈ S, Real.sqrt (2 / (q : ℝ)) *
            ‖∑ n ∈ Finset.Ioc 0 N,
              CircleMethod.stdExp ((n : ℝ) * ((m : ℝ) / q + β₁) + (n : ℝ) ^ 2 * β₂)‖ :=
          hsum_norm
        _ = Real.sqrt (2 / (q : ℝ)) *
            ‖∑ n ∈ Finset.Ioc 0 N,
              CircleMethod.stdExp ((n : ℝ) * (((0 : ℤ) : ℝ) / q + β₁) + (n : ℝ) ^ 2 * β₂)‖ +
            ∑ m ∈ S.erase 0, Real.sqrt (2 / (q : ℝ)) *
              ‖∑ n ∈ Finset.Ioc 0 N,
                CircleMethod.stdExp ((n : ℝ) * ((m : ℝ) / q + β₁) + (n : ℝ) ^ 2 * β₂)‖ :=
          hS_split _
        _ ≤ Real.sqrt (2 / (q : ℝ)) * (1 + 2 / |β₁|) +
            ∑ m ∈ S.erase 0, Real.sqrt (2 / (q : ℝ)) * (1 + 4 * (q : ℝ) / |(m : ℝ)|) :=
          add_le_add h0_bd (Finset.sum_le_sum hm_bd)
        _ ≤ Real.sqrt (2 * (q : ℝ)) * (9 * (1 + 2 * Real.log (N : ℝ))) +
            2 * Real.sqrt (2 / (q : ℝ)) / |β₁| := htail_sum
    have hsqrt_2q_le : Real.sqrt (2 * (q : ℝ)) ≤ 7 * ((N : ℝ) / P) := by
      have h2q_le : 2 * (q : ℝ) ≤ (7 * ((N : ℝ) / P)) ^ 2 := by
        have h1 : 2 * (q : ℝ) ≤ 48 * ((N : ℝ) / P) ^ 2 := by linarith only [hq_le]
        nlinarith only [h1, show 0 ≤ ((N : ℝ) / P) ^ 2 by positivity]
      exact (Real.sqrt_le_sqrt h2q_le).trans_eq (Real.sqrt_sq (by positivity))
    have htail_le_halfP :
        Real.sqrt (2 * (q : ℝ)) * (9 * (1 + 2 * Real.log (N : ℝ))) ≤ P / 2 := by
      have hN_2eps_ge : (N : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ (2 * ε) :=
        Real.rpow_le_rpow_of_exponent_le h1N (by linarith only [hε])
      have hP2_ge : (N : ℝ) * (N : ℝ) ^ (2 * ε) ≤ P ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hP_lo 2
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 + ε)) 2, ← Real.rpow_mul hNp.le,
          show (1 / 2 + ε) * (2 : ℕ) = 1 + 2 * ε by norm_num; ring,
          Real.rpow_add hNp, Real.rpow_one] at h1
        exact h1
      have hmulP : Real.sqrt (2 * (q : ℝ)) * (9 * (1 + 2 * Real.log (N : ℝ))) * P ≤
          (P / 2) * P := by
        have h1 : Real.sqrt (2 * (q : ℝ)) * (9 * (1 + 2 * Real.log (N : ℝ))) * P ≤
            (7 * ((N : ℝ) / P)) * (9 * ((1 / 10000 : ℝ) * (N : ℝ) ^ (ε / 2))) * P := by
          gcongr
        have h2 : (7 * ((N : ℝ) / P)) * (9 * ((1 / 10000 : ℝ) * (N : ℝ) ^ (ε / 2))) * P =
            (63 / 10000 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (ε / 2)) := by
          field_simp [hP_pos.ne']
          ring
        have h3 : (63 / 10000 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (ε / 2)) ≤ (1 / 2 : ℝ) * P ^ 2 := by
          have h4 : (N : ℝ) * (N : ℝ) ^ (ε / 2) ≤ P ^ 2 :=
            (mul_le_mul_of_nonneg_left hN_2eps_ge hNp.le).trans hP2_ge
          nlinarith only [h4]
        linarith only [h1, h2, h3, show (P / 2) * P = (1 / 2 : ℝ) * P ^ 2 by ring]
      exact le_of_mul_le_mul_right hmulP hP_pos
    have hP_half_le : P / 2 ≤ 2 * Real.sqrt (2 / (q : ℝ)) / |β₁| := by
      linarith only [hP_split, htail_le_halfP]
    have hβ₁_upper : |β₁| ≤ 4 * Real.sqrt (2 / (q : ℝ)) / P := by
      have h1 : (P / 2) * |β₁| ≤ 2 * Real.sqrt (2 / (q : ℝ)) :=
        (le_div_iff₀ hβ₁_pos).mp hP_half_le
      rw [le_div_iff₀ hP_pos]
      linarith only [h1]
    have hqx_upper : |(q : ℝ) * x - (a₁ : ℝ)| ≤ 28 * ((N : ℝ) / P ^ 2) := by
      calc |(q : ℝ) * x - (a₁ : ℝ)|
          = (q : ℝ) * |β₁| := hqx_eq
        _ ≤ (q : ℝ) * (4 * Real.sqrt (2 / (q : ℝ)) / P) :=
            mul_le_mul_of_nonneg_left hβ₁_upper hq_cast_pos.le
        _ = 4 * (Real.sqrt (2 / (q : ℝ)) * (q : ℝ)) / P := by ring
        _ = 4 * Real.sqrt (2 * (q : ℝ)) / P := by rw [hsqrt_mul_q]
        _ ≤ 4 * (7 * ((N : ℝ) / P)) / P := by gcongr
        _ = 28 * ((N : ℝ) / P ^ 2) := by ring
    have hrhs_eq : (N : ℝ) / P ^ 2 = ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (-1 : ℝ) := by
      calc (N : ℝ) / P ^ 2
          = ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-1 : ℝ)) / P ^ 2 := by
              have h1 : (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-1 : ℝ) = (N : ℝ) := by
                rw [← Real.rpow_add hNp]
                norm_num
              rw [h1]
        _ = ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (-1 : ℝ) := by
              rw [div_pow, show (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (2 : ℝ) by norm_cast]
              ring
    have hrpow_le : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (ε - 1) :=
      Real.rpow_le_rpow_of_exponent_le h1N (by linarith only [hε])
    calc |(q : ℝ) * x - (a₁ : ℝ)|
        ≤ 28 * ((N : ℝ) / P ^ 2) := hqx_upper
      _ = 28 * (((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (-1 : ℝ)) := by rw [hrhs_eq]
      _ ≤ 28 * (((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
            (by norm_num)
      _ ≤ 120 * (((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 120 * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1) := by ring

/-- Simultaneous Diophantine approximation from large quadratic Weyl sums: for every
$\varepsilon > 0$, there exists $C > 0$ such that for all $N \ge 1$ and $x, t, P \in \mathbb{R}$
with $N^{1/2 + \varepsilon} \le P \le |S(x, t)|$, there exist $q \ge 1$ and
$a_1, a_2 \in \mathbb{Z}$ with $\gcd(q, a_1, a_2) = 1$, $q \le C (N/P)^2 N^\varepsilon$,
$|q x - a_1| \le C (N/P)^2 N^{\varepsilon - 1}$, and
$|q t - a_2| \le C (N/P)^2 N^{\varepsilon - 2}$. -/
theorem exists_rat_approx_of_norm_quadWeylSum_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {x t P : ℝ},
      (N : ℝ) ^ (1 / 2 + ε) ≤ P → P ≤ ‖quadWeylSum N x t‖ →
      ∃ (q : ℕ) (a₁ a₂ : ℤ), 1 ≤ q ∧ Nat.Coprime q (Nat.gcd a₁.natAbs a₂.natAbs) ∧
        (q : ℝ) ≤ C * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ ε ∧
        |(q : ℝ) * x - a₁| ≤ C * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1) ∧
        |(q : ℝ) * t - a₂| ≤ C * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 2) := by
  let N₀ : ℕ := ⌈(10000 * (1 + 8 / ε)) ^ (4 / ε)⌉₊ + 2
  let C : ℝ := max 120 ((N₀ : ℝ) ^ 2)
  have hC_ge120 : 120 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun {N} hN {x t P} hP_lo hP_norm ↦ ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP_hi : P ≤ (N : ℝ) := hP_norm.trans (norm_quadWeylSum_le N x t)
  have hP_ge1 : 1 ≤ P := (Real.one_le_rpow h1N (by positivity)).trans hP_lo
  have hP_pos : 0 < P := by positivity
  have hNP_ge1 : 1 ≤ (N : ℝ) / P := (one_le_div hP_pos).mpr hP_hi
  have hNP_sq_ge1 : 1 ≤ ((N : ℝ) / P) ^ 2 := one_le_pow₀ hNP_ge1
  have hNeps_ge1 : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow h1N hε.le
  rcases lt_or_ge N N₀ with hN_lt | hN_ge
  · refine ⟨1, round x, round t, le_rfl, Nat.coprime_one_left _, ?_, ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ C := by linarith
      have h2 : (1 : ℝ) ≤ C * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ ε :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hNP_sq_ge1) hNeps_ge1
      simpa using h2
    · have hrx : |(1 : ℕ) * x - (round x : ℝ)| ≤ 1 / 2 := by simpa using abs_sub_round x
      have hCN : (N : ℝ) ≤ C := by
        have h1 : (N : ℝ) ≤ N₀ := by exact_mod_cast hN_lt.le
        have h2 : (N₀ : ℝ) ≤ (N₀ : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ N₀ := by exact_mod_cast (by omega : 1 ≤ N₀)
          nlinarith
        exact h1.trans (h2.trans (le_max_right _ _))
      have hNeps_eq : (N : ℝ) * (N : ℝ) ^ (ε - 1) = (N : ℝ) ^ ε := by
        calc (N : ℝ) * (N : ℝ) ^ (ε - 1)
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (ε - 1) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (1 + (ε - 1)) := (Real.rpow_add hNp _ _).symm
          _ = (N : ℝ) ^ ε := by congr 1; ring
      have hrhs : 1 ≤ C * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1) := by
        calc (1 : ℝ) ≤ (N : ℝ) ^ ε := hNeps_ge1
          _ = (N : ℝ) * (N : ℝ) ^ (ε - 1) := hNeps_eq.symm
          _ ≤ C * (N : ℝ) ^ (ε - 1) := mul_le_mul_of_nonneg_right hCN (by positivity)
          _ = C * 1 * (N : ℝ) ^ (ε - 1) := by ring
          _ ≤ C * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 1) := by gcongr
      exact hrx.trans (by linarith)
    · have hrt : |(1 : ℕ) * t - (round t : ℝ)| ≤ 1 / 2 := by simpa using abs_sub_round t
      have hCN2 : (N : ℝ) ^ 2 ≤ C := by
        have h1 : (N : ℝ) ≤ N₀ := by exact_mod_cast hN_lt.le
        exact (pow_le_pow_left₀ hNp.le h1 2).trans (le_max_right _ _)
      have hNeps_eq : (N : ℝ) ^ 2 * (N : ℝ) ^ (ε - 2) = (N : ℝ) ^ ε := by
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNp]
        congr 1
        norm_num
      have hrhs : 1 ≤ C * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 2) := by
        calc (1 : ℝ) ≤ (N : ℝ) ^ ε := hNeps_ge1
          _ = (N : ℝ) ^ 2 * (N : ℝ) ^ (ε - 2) := hNeps_eq.symm
          _ ≤ C * (N : ℝ) ^ (ε - 2) := mul_le_mul_of_nonneg_right hCN2 (by positivity)
          _ = C * 1 * (N : ℝ) ^ (ε - 2) := by ring
          _ ≤ C * ((N : ℝ) / P) ^ 2 * (N : ℝ) ^ (ε - 2) := by gcongr
      exact hrt.trans (by linarith)
  · obtain ⟨q, a₁, a₂, hq_pos, hcop, hq_bd, hqx_bd, hqt_bd⟩ :=
      exists_rat_approx_of_norm_quadWeylSum_ge_large hε hN hN_ge hP_lo hP_norm
    refine ⟨q, a₁, a₂, hq_pos, hcop, ?_, ?_, ?_⟩
    · exact hq_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_ge120 (by positivity)) (by positivity))
    · exact hqx_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_ge120 (by positivity)) (by positivity))
    · exact hqt_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_ge120 (by positivity)) (by positivity))

end Papers.arxiv_2103_05555
