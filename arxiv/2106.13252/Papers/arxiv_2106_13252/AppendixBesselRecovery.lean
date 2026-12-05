module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert F. Penna, "Einstein–Rosen waves and
   the Geroch group", arXiv:2106.13252 (arXiv:2106.13252v1), https://arxiv.org/abs/2106.13252,
   DOI: https://doi.org/10.1063/5.0061929. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13252.MonodromyDerivation

import PaperLib.Analysis.SpecialFunctions.JacobiAnger
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Appendix A Bessel Identities and Complete Einstein–Rosen Metric Recovery

This module formalizes Appendix A (`\eqref{eq:piece1}`–`\eqref{eq:drhs}`) and the closing metric
recovery theorems of Section 3 (`\eqref{eq:bessel1}`–`\eqref{eq:bessel2}`, line 240) of Robert F.
Penna's *Einstein–Rosen waves and the Geroch group* (`arXiv:2106.13252v1`). All results hold
under standard Lean axioms.

1. **Appendix A quadratic Bessel identities**: proves `bessel_quad_alt_appendix`
   (`∑_{n=1}^∞ n (-1)^n J_n(z)² = -(z / 2) J_0(z) J_1(z)`) via its series-splitting and
   index-shifting steps (`bessel_quad_alt_piece1`, `bessel_quad_alt_piece2`), and proves
   `bessel_quad_unsigned_appendix` via direct termwise radial differentiation
   (`hasDerivAt_bessel_quad_unsigned_lhs`, `deriv_bessel_quad_unsigned_lhs`).
2. **Closed-form Einstein–Rosen `γ`-recovery**: evaluates `2 Res_{ζ = 0}(m_- ∂_ζ m_+) =
   einsteinRosenGamma k t ρ` (`two_mul_annularResidue_er_eq_gamma`) and matches
   `spectralRecoveredPsi` and `spectralRecoveredGamma` on `einsteinRosenMonodromy k`.
3. **End-to-end Geroch-group recovery and round-trip**: constructs
   `einsteinRosenRecoveredMetric k` purely from `einsteinRosenMonodromy k`, proves
   `einsteinRosenRecoveredMetric k = einsteinRosenMetric k`, verifies round-trip extraction
   `diagonalMonodromy (einsteinRosenRecoveredMetric k) = einsteinRosenMonodromy k`, and proves
   the joint recovery theorems `einsteinRosen_monodromy_recovery` and
   `einsteinRosen_monodromy_recovery_one`.

## Main declarations

In `namespace Papers.arxiv_2106_13252`:

* `bessel_quad_alt_term_telescope`, `bessel_quad_alt_piece1`, `bessel_quad_alt_piece2`,
  `bessel_quad_alt_appendix`, `hasDerivAt_bessel_quad_unsigned_lhs`,
  `deriv_bessel_quad_unsigned_lhs`, `deriv_bessel_quad_unsigned_appendix`,
  `bessel_quad_unsigned_appendix`.
* `two_mul_annularResidue_er_eq_gamma`, `spectralRecoveredPsi_einsteinRosenMonodromy`,
  `spectralRecoveredPsi_einsteinRosenMonodromy_re`,
  `spectralRecoveredGamma_einsteinRosenMonodromy`,
  `spectralRecoveredGamma_einsteinRosenMonodromy_re`, `contDiffOn_spectralRecoveredPsi_re`,
  `contDiffOn_spectralRecoveredGamma_re`, `einsteinRosenRecoveredMetric`,
  `einsteinRosenRecoveredMetric_def`, `einsteinRosenRecoveredMetric_eq`,
  `diagonalMonodromy_einsteinRosenRecoveredMetric`, `einsteinRosen_monodromy_recovery`,
  `einsteinRosen_monodromy_recovery_one`.

## Source correspondence

* `einsteinrosen.tex` (`arXiv:2106.13252v1`):
  - Section 3 (`\eqref{eq:bessel1}`–`\eqref{eq:bessel2}`, lines 227–241) and Appendix A
    (`\eqref{eq:piece1}`–`\eqref{eq:drhs}`, lines 248–296): all declarations above.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13252

open Lorentzian Manifold TauCeti TauCeti.Manifold VectorField
open scoped ContDiff

/-! ### 1. Appendix A Quadratic Bessel Identities -/

/-- Recurrence-telescoping step for the alternating quadratic Bessel sum:
`(n + 1)(-1)^{n+1} J_{n+1}(ρ)²` equals
`(ρ / 2)((-1)^{n+1} J_{n+1}(ρ) J_{n+2}(ρ) - (-1)^n J_n(ρ) J_{n+1}(ρ))`. -/
theorem bessel_quad_alt_term_telescope (n : ℕ) (ρ : ℝ) :
    ((n : ℝ) + 1) * (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ ^ 2 =
      (ρ / 2) * ((-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ * Real.besselJ ((n : ℝ) + 2) ρ -
        (-1 : ℝ) ^ n * Real.besselJ n ρ * Real.besselJ (n + 1) ρ) := by
  have hrec := Real.two_mul_self_mul_besselJ ((n : ℝ) + 1) ρ
  rw [add_sub_cancel_right, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hrec
  have hsign : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ]; ring
  calc ((n : ℝ) + 1) * (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ ^ 2
      = (1 / 2 : ℝ) * (-1 : ℝ) ^ (n + 1) *
          (2 * ((n : ℝ) + 1) * Real.besselJ ((n : ℝ) + 1) ρ) * Real.besselJ (n + 1) ρ := by ring
    _ = (1 / 2 : ℝ) * (-1 : ℝ) ^ (n + 1) *
          (ρ * Real.besselJ n ρ + ρ * Real.besselJ ((n : ℝ) + 2) ρ) * Real.besselJ (n + 1) ρ := by
        rw [hrec]
    _ = _ := by rw [hsign]; ring

private lemma summable_neg_one_pow_besselJ_mul_succ (ρ : ℝ) :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * Real.besselJ n ρ * Real.besselJ (n + 1) ρ := by
  refine .of_norm ((Real.summable_abs_besselJ_natCast ρ).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h1 : |Real.besselJ (((n + 1 : ℕ) : ℤ) : ℝ) ρ| ≤ 1 :=
    Real.abs_besselJ_int_le_one ((n + 1 : ℕ) : ℤ) ρ
  rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one] at h1
  exact mul_le_of_le_one_right (abs_nonneg _) h1

/-- Series-splitting identity (`\eqref{eq:piece1}`):
`∑_{n=1}^∞ n (-1)^n J_n(ρ)² = (ρ/2) ∑_{n=1}^∞ (-1)^n J_{n-1}(ρ) J_n(ρ) +
(ρ/2) ∑_{n=1}^∞ (-1)^n J_n(ρ) J_{n+1}(ρ)`. -/
theorem bessel_quad_alt_piece1 (ρ : ℝ) :
    ∑' n : ℕ, ((n : ℝ) + 1) * (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ ^ 2 =
      (ρ / 2) * (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.besselJ n ρ * Real.besselJ (n + 1) ρ) +
        (ρ / 2) * (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ *
          Real.besselJ ((n : ℝ) + 2) ρ) := by
  have h1 := summable_neg_one_pow_besselJ_mul_succ ρ
  have h2 : Summable fun n : ℕ ↦
      (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ * Real.besselJ ((n : ℝ) + 2) ρ := by
    refine (((summable_nat_add_iff 1).2 h1).neg).congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, pow_succ]; ring
  rw [← tsum_mul_left, ← tsum_mul_left, ← (h1.mul_left (ρ / 2)).tsum_add (h2.mul_left (ρ / 2))]
  refine tsum_congr fun n ↦ ?_
  have hrec := Real.two_mul_self_mul_besselJ ((n : ℝ) + 1) ρ
  rw [add_sub_cancel_right, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hrec
  calc ((n : ℝ) + 1) * (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ ^ 2
      = (1 / 2 : ℝ) * (-1 : ℝ) ^ (n + 1) *
          (2 * ((n : ℝ) + 1) * Real.besselJ ((n : ℝ) + 1) ρ) * Real.besselJ (n + 1) ρ := by ring
    _ = (1 / 2 : ℝ) * (-1 : ℝ) ^ (n + 1) *
          (ρ * Real.besselJ n ρ + ρ * Real.besselJ ((n : ℝ) + 2) ρ) *
          Real.besselJ (n + 1) ρ := by rw [hrec]
    _ = _ := by ring

/-- Index-shifting identity (`\eqref{eq:piece2}`):
`(ρ/2) ∑_{n=1}^∞ (-1)^n J_{n-1}(ρ) J_n(ρ) = -(ρ/2) J_0(ρ) J_1(ρ) -
(ρ/2) ∑_{n=1}^∞ (-1)^n J_n(ρ) J_{n+1}(ρ)`. -/
theorem bessel_quad_alt_piece2 (ρ : ℝ) :
    (ρ / 2) * (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.besselJ n ρ * Real.besselJ (n + 1) ρ) =
      -(ρ / 2) * Real.besselJ 0 ρ * Real.besselJ 1 ρ -
        (ρ / 2) * (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ *
          Real.besselJ ((n : ℝ) + 2) ρ) := by
  have h1 := summable_neg_one_pow_besselJ_mul_succ ρ
  have hshift := h1.tsum_eq_zero_add
  have hcongr : (∑' n : ℕ, (-1 : ℝ) ^ (n + 1 + 1) * Real.besselJ ((n + 1 : ℕ) : ℝ) ρ *
        Real.besselJ ((n + 1 : ℕ) + 1) ρ) =
      -(∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ *
        Real.besselJ ((n : ℝ) + 2) ρ) := by
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, pow_succ]; ring
  rw [hshift, Nat.cast_zero, zero_add, zero_add, pow_one, hcongr]
  ring

/-- Alternating quadratic Bessel identity
(`∑_{n=1}^∞ n (-1)^n J_n(z)² = -(1/2) z J_0(z) J_1(z)`) in both `HasSum` and `tsum` forms over
`ℝ` and `ℂ`, indexed via `n + 1 ≥ 1` and `n ≥ 0`. -/
theorem bessel_quad_alt_appendix :
    (∀ ρ : ℝ,
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ ^ 2)
          (-(1 / 2 : ℝ) * ρ * Real.besselJ 0 ρ * Real.besselJ 1 ρ) ∧
        ∑' n : ℕ, ((n : ℝ) + 1) * (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ ^ 2 =
          -(1 / 2 : ℝ) * ρ * Real.besselJ 0 ρ * Real.besselJ 1 ρ ∧
        ∑' n : ℕ, ((n : ℝ) + 1) * (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ ^ 2 =
          ∑' n : ℕ, (n : ℝ) * (-1 : ℝ) ^ n * Real.besselJ n ρ ^ 2) ∧
    (∀ z : ℂ,
      HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.besselJ (n + 1) z ^ 2)
          (-(1 / 2 : ℂ) * z * Complex.besselJ 0 z * Complex.besselJ 1 z) ∧
        ∑' n : ℕ, ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.besselJ (n + 1) z ^ 2 =
          -(1 / 2 : ℂ) * z * Complex.besselJ 0 z * Complex.besselJ 1 z ∧
        ∑' n : ℕ, ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.besselJ (n + 1) z ^ 2 =
          ∑' n : ℕ, (n : ℂ) * (-1 : ℂ) ^ n * Complex.besselJ n z ^ 2) := by
  refine ⟨fun ρ ↦ ?_, fun z ↦ ⟨Complex.hasSum_succ_mul_neg_one_pow_besselJ_sq z,
      Complex.tsum_succ_mul_neg_one_pow_besselJ_sq z,
      (Complex.tsum_succ_mul_neg_one_pow_besselJ_sq z).trans
        (Complex.tsum_nat_mul_neg_one_pow_besselJ_sq z).symm⟩⟩
  have htsum : ∑' n : ℕ, ((n : ℝ) + 1) * (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ ^ 2 =
      -(1 / 2 : ℝ) * ρ * Real.besselJ 0 ρ * Real.besselJ 1 ρ :=
    (bessel_quad_alt_piece1 ρ).trans (by rw [bessel_quad_alt_piece2]; ring)
  have hsum_nat := Real.summable_nat_mul_neg_one_pow_besselJ_sq ρ
  have hsum_succ : Summable fun n : ℕ ↦
      ((n : ℝ) + 1) * (-1 : ℝ) ^ (n + 1) * Real.besselJ (n + 1) ρ ^ 2 :=
    ((summable_nat_add_iff 1).2 hsum_nat).congr fun n ↦ by simp [Nat.cast_add, Nat.cast_one]
  refine ⟨htsum ▸ hsum_succ.hasSum, htsum, ?_⟩
  have h0 := hsum_nat.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_mul, zero_add] at h0
  rw [h0]
  exact tsum_congr fun n ↦ by simp [Nat.cast_add, Nat.cast_one]

/-- Direct termwise radial differentiation (`HasDerivAt`) of the unsigned quadratic Bessel series:
`HasDerivAt (fun r ↦ ∑' n, (n + 1) J_{n+1}(r)²) ((ρ / 2)(J_0(ρ)² + J_1(ρ)²)) ρ`,
proved directly on `Metric.ball ρ 1` by termwise differentiation and telescoping
`(J_n(ρ)² - J_{n+2}(ρ)²)`. -/
theorem hasDerivAt_bessel_quad_unsigned_lhs (ρ : ℝ) :
    HasDerivAt (fun r ↦ ∑' n : ℕ, ((n : ℝ) + 1) * Real.besselJ (n + 1) r ^ 2)
      ((ρ / 2) * Real.besselJ 0 ρ ^ 2 + (ρ / 2) * Real.besselJ 1 ρ ^ 2) ρ := by
  set R : ℝ := |ρ| + 1
  set C : ℝ := Real.exp ((R / 2) ^ 2)
  let g : ℕ → ℝ → ℝ := fun n r ↦ ((n : ℝ) + 1) * Real.besselJ (n + 1) r ^ 2
  let g' : ℕ → ℝ → ℝ := fun n r ↦
    (r / 2) * (Real.besselJ n r ^ 2 - Real.besselJ ((n : ℝ) + 2) r ^ 2)
  let u : ℕ → ℝ := fun n ↦
    (R / 2) * (C * (R / 2) ^ n / n.factorial + C * (R / 2) ^ (n + 2) / (n + 2).factorial)
  have hu : Summable u := by
    have hpow := Real.summable_pow_div_factorial (R / 2)
    refine (((hpow.mul_left C).add
      (((summable_nat_add_iff 2).2 hpow).mul_left C)).mul_left (R / 2)).congr fun n ↦ ?_
    dsimp [u]
    ring
  have hg : ∀ (n : ℕ) (r : ℝ), r ∈ Metric.ball ρ 1 → HasDerivAt (g n) (g' n r) r := by
    intro n r _
    have hd : HasDerivAt (Real.besselJ ((n : ℝ) + 1))
        ((Real.besselJ n r - Real.besselJ ((n : ℝ) + 2) r) / 2) r := by
      have h := Real.hasDerivAt_besselJ_int ((n + 1 : ℕ) : ℤ) r
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at h
      exact h
    have hpow : HasDerivAt (g n)
        (((n : ℝ) + 1) * (2 * Real.besselJ ((n : ℝ) + 1) r ^ (2 - 1) *
          ((Real.besselJ n r - Real.besselJ ((n : ℝ) + 2) r) / 2))) r :=
      (hd.pow 2).const_mul ((n : ℝ) + 1)
    have hrec := Real.two_mul_self_mul_besselJ ((n : ℝ) + 1) r
    rw [add_sub_cancel_right, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hrec
    refine hpow.congr_deriv ?_
    have hmul : ((n : ℝ) + 1) * (2 * Real.besselJ ((n : ℝ) + 1) r ^ (2 - 1) *
          ((Real.besselJ n r - Real.besselJ ((n : ℝ) + 2) r) / 2)) =
        (2 * ((n : ℝ) + 1) * Real.besselJ ((n : ℝ) + 1) r) *
          ((Real.besselJ n r - Real.besselJ ((n : ℝ) + 2) r) / 2) := by ring
    rw [hmul, hrec]
    ring
  have hg' : ∀ (n : ℕ) (r : ℝ), r ∈ Metric.ball ρ 1 → ‖g' n r‖ ≤ u n := by
    intro n r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hrR : |r| ≤ R := by have := abs_sub_abs_le_abs_sub r ρ; linarith
    have hsq_le : ∀ m : ℕ, Real.besselJ m r ^ 2 ≤ C * (R / 2) ^ m / m.factorial := by
      intro m
      have h1 : |Real.besselJ m r| ≤ 1 := by simpa using Real.abs_besselJ_int_le_one m r
      have hb := Real.abs_besselJ_natCast_le m r
      have hexp : Real.exp ((|r| / 2) ^ 2) ≤ C := by
        dsimp [C]
        exact Real.exp_le_exp.mpr (by gcongr)
      have hrpow : (|r| / 2) ^ m ≤ (R / 2) ^ m := by gcongr
      have hbd : |Real.besselJ m r| ≤ C * (R / 2) ^ m / m.factorial := by
        rw [mul_div_assoc]
        exact hb.trans (mul_le_mul hexp
          (div_le_div_of_nonneg_right hrpow (by positivity)) (by positivity) (by positivity))
      calc Real.besselJ m r ^ 2 = |Real.besselJ m r| * |Real.besselJ m r| := by rw [← sq_abs, sq]
        _ ≤ 1 * |Real.besselJ m r| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |Real.besselJ m r| := one_mul _
        _ ≤ C * (R / 2) ^ m / m.factorial := hbd
    have hdiff : |Real.besselJ n r ^ 2 - Real.besselJ ((n : ℝ) + 2) r ^ 2| ≤
        C * (R / 2) ^ n / n.factorial + C * (R / 2) ^ (n + 2) / (n + 2).factorial := by
      have hn2 := hsq_le (n + 2)
      rw [Nat.cast_add, Nat.cast_ofNat] at hn2
      calc |Real.besselJ n r ^ 2 - Real.besselJ ((n : ℝ) + 2) r ^ 2|
          ≤ |Real.besselJ n r ^ 2| + |Real.besselJ ((n : ℝ) + 2) r ^ 2| := abs_sub _ _
        _ = Real.besselJ n r ^ 2 + Real.besselJ ((n : ℝ) + 2) r ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        _ ≤ C * (R / 2) ^ n / n.factorial + C * (R / 2) ^ (n + 2) / (n + 2).factorial :=
            add_le_add (hsq_le n) hn2
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_two]
    exact mul_le_mul (div_le_div_of_nonneg_right hrR zero_le_two) hdiff (abs_nonneg _)
      (by positivity)
  have hg0 : Summable fun n : ℕ ↦ g n ρ := by
    refine ((summable_nat_add_iff 1).2 (Real.summable_nat_mul_besselJ_sq ρ)).congr fun n ↦ ?_
    simp [g, Nat.cast_add, Nat.cast_one]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball ρ 1).isPreconnected hg hg' (Metric.mem_ball_self zero_lt_one) hg0
    (Metric.mem_ball_self zero_lt_one)
  have hsum_sq := Real.summable_besselJ_sq_natCast ρ
  have hsum_sq2 : Summable fun n : ℕ ↦ Real.besselJ ((n : ℝ) + 2) ρ ^ 2 := by
    refine ((summable_nat_add_iff 2).2 hsum_sq).congr fun n ↦ ?_
    simp [Nat.cast_add, Nat.cast_ofNat]
  have hteles : (∑' n : ℕ, g' n ρ) =
      (ρ / 2) * Real.besselJ 0 ρ ^ 2 + (ρ / 2) * Real.besselJ 1 ρ ^ 2 := by
    dsimp [g']
    rw [tsum_mul_left, hsum_sq.tsum_sub hsum_sq2, hsum_sq.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).2 hsum_sq).tsum_eq_zero_add]
    have hshift : (∑' n : ℕ, Real.besselJ ((n + 1 + 1 : ℕ) : ℝ) ρ ^ 2) =
        ∑' n : ℕ, Real.besselJ ((n : ℝ) + 2) ρ ^ 2 :=
      tsum_congr fun n ↦ by simp [Nat.cast_add, add_assoc, one_add_one_eq_two]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one]
    rw [hshift]
    ring
  simpa [g, hteles] using hderiv

/-- Direct termwise radial derivative of the unsigned quadratic Bessel series (`\eqref{eq:drhs}`):
`d/dρ (∑_{n=0}^∞ (n + 1) J_{n+1}(ρ)²) = (ρ / 2) J_0(ρ)² + (ρ / 2) J_1(ρ)²`. -/
theorem deriv_bessel_quad_unsigned_lhs (ρ : ℝ) :
    deriv (fun r ↦ ∑' n : ℕ, ((n : ℝ) + 1) * Real.besselJ (n + 1) r ^ 2) ρ =
      (ρ / 2) * Real.besselJ 0 ρ ^ 2 + (ρ / 2) * Real.besselJ 1 ρ ^ 2 :=
  (hasDerivAt_bessel_quad_unsigned_lhs ρ).deriv

/-- Radial-derivative step for the unsigned quadratic Bessel sum (`\eqref{eq:drhs}`):
`d/dρ (∑_{n=0}^∞ (n + 1) J_{n+1}(ρ)²) = (ρ / 2) J_0(ρ)² + (ρ / 2) J_1(ρ)²`. -/
theorem deriv_bessel_quad_unsigned_appendix (ρ : ℝ) :
    deriv (fun r ↦ ∑' n : ℕ, ((n : ℝ) + 1) * Real.besselJ (n + 1) r ^ 2) ρ =
      (ρ / 2) * Real.besselJ 0 ρ ^ 2 + (ρ / 2) * Real.besselJ 1 ρ ^ 2 :=
  deriv_bessel_quad_unsigned_lhs ρ

/-- Unsigned quadratic Bessel identity
(`∑_{n=1}^∞ n J_n(z)² = (1/2) z² J_0(z)² + (1/2) z² J_1(z)² - (1/2) z J_0(z) J_1(z)`) in both
`HasSum` and `tsum` forms over `ℝ` and `ℂ`, indexed via `n + 1 ≥ 1` and `n ≥ 0`. -/
theorem bessel_quad_unsigned_appendix :
    (∀ ρ : ℝ,
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.besselJ (n + 1) ρ ^ 2)
          ((1 / 2 : ℝ) * ρ ^ 2 * Real.besselJ 0 ρ ^ 2 +
            (1 / 2 : ℝ) * ρ ^ 2 * Real.besselJ 1 ρ ^ 2 -
            (1 / 2 : ℝ) * ρ * Real.besselJ 0 ρ * Real.besselJ 1 ρ) ∧
        ∑' n : ℕ, ((n : ℝ) + 1) * Real.besselJ (n + 1) ρ ^ 2 =
          (1 / 2 : ℝ) * ρ ^ 2 * Real.besselJ 0 ρ ^ 2 +
            (1 / 2 : ℝ) * ρ ^ 2 * Real.besselJ 1 ρ ^ 2 -
            (1 / 2 : ℝ) * ρ * Real.besselJ 0 ρ * Real.besselJ 1 ρ ∧
        ∑' n : ℕ, ((n : ℝ) + 1) * Real.besselJ (n + 1) ρ ^ 2 =
          ∑' n : ℕ, (n : ℝ) * Real.besselJ n ρ ^ 2) ∧
    (∀ z : ℂ,
      HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * Complex.besselJ (n + 1) z ^ 2)
          ((1 / 2 : ℂ) * z ^ 2 * Complex.besselJ 0 z ^ 2 +
            (1 / 2 : ℂ) * z ^ 2 * Complex.besselJ 1 z ^ 2 -
            (1 / 2 : ℂ) * z * Complex.besselJ 0 z * Complex.besselJ 1 z) ∧
        ∑' n : ℕ, ((n : ℂ) + 1) * Complex.besselJ (n + 1) z ^ 2 =
          (1 / 2 : ℂ) * z ^ 2 * Complex.besselJ 0 z ^ 2 +
            (1 / 2 : ℂ) * z ^ 2 * Complex.besselJ 1 z ^ 2 -
            (1 / 2 : ℂ) * z * Complex.besselJ 0 z * Complex.besselJ 1 z ∧
        ∑' n : ℕ, ((n : ℂ) + 1) * Complex.besselJ (n + 1) z ^ 2 =
          ∑' n : ℕ, (n : ℂ) * Complex.besselJ n z ^ 2) := by
  refine ⟨fun ρ ↦ ?_, fun z ↦ ⟨Complex.hasSum_succ_mul_besselJ_sq z,
      Complex.tsum_succ_mul_besselJ_sq z,
      (Complex.tsum_succ_mul_besselJ_sq z).trans (Complex.tsum_nat_mul_besselJ_sq z).symm⟩⟩
  let Rhs : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y ^ 2 * Real.besselJ 0 y ^ 2 +
    (1 / 2 : ℝ) * y ^ 2 * Real.besselJ 1 y ^ 2 -
    (1 / 2 : ℝ) * y * Real.besselJ 0 y * Real.besselJ 1 y
  let F : ℝ → ℝ := fun y ↦ (∑' n : ℕ, ((n : ℝ) + 1) * Real.besselJ (n + 1) y ^ 2) - Rhs y
  have hRhs : ∀ y : ℝ,
      HasDerivAt Rhs ((y / 2) * Real.besselJ 0 y ^ 2 + (y / 2) * Real.besselJ 1 y ^ 2) y :=
    fun y ↦ by
      have h1 := Real.hasDerivAt_half_sq_besselJ_zero_add_one y
      have h2 := (Real.hasDerivAt_id_mul_besselJ_zero_mul_one y).const_mul (1 / 2 : ℝ)
      refine ((h1.sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by dsimp [Rhs]; ring)).congr_deriv ?_
      ring
  have hF : ∀ y : ℝ, HasDerivAt F 0 y := fun y ↦
    (((hasDerivAt_bessel_quad_unsigned_lhs y).sub (hRhs y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (fun y ↦ (hF y).differentiableAt)
    (fun y ↦ (hF y).deriv) ρ 0
  have hzero_term : ∀ n : ℕ, ((n : ℝ) + 1) * Real.besselJ (n + 1) 0 ^ 2 = 0 := fun n ↦ by
    have hb := Real.besselJ_zero (n + 1 : ℕ)
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hb
    rw [Nat.cast_add, Nat.cast_one] at hb
    simp [hb]
  have hF0 : F 0 = 0 := by
    simp only [F, Rhs, tsum_congr (fun n ↦ hzero_term n), tsum_zero]
    norm_num
  have htsum : ∑' n : ℕ, ((n : ℝ) + 1) * Real.besselJ (n + 1) ρ ^ 2 = Rhs ρ :=
    sub_eq_zero.mp (hconst.trans hF0)
  have hsum_nat := Real.summable_nat_mul_besselJ_sq ρ
  have hsum_succ : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * Real.besselJ (n + 1) ρ ^ 2 :=
    ((summable_nat_add_iff 1).2 hsum_nat).congr fun n ↦ by simp [Nat.cast_add, Nat.cast_one]
  dsimp [Rhs] at htsum
  refine ⟨htsum ▸ hsum_succ.hasSum, htsum, ?_⟩
  have h0 := hsum_nat.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_mul, zero_add] at h0
  rw [h0]
  exact tsum_congr fun n ↦ by simp [Nat.cast_add, Nat.cast_one]

/-! ### 2. Closed-Form `γ` Residue and Complete Einstein–Rosen Metric Recovery -/

/-- Breitenlohner–Maison residue evaluation for the Einstein–Rosen wave: for every `r > 0`,
`2 * Res_{ζ = 0}(m_- ∂_ζ m_+) = einsteinRosenGamma k t ρ`. -/
theorem two_mul_annularResidue_er_eq_gamma (k t ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    2 * Complex.annularResidue (fun ζ ↦ erMinus k t ρ ζ * deriv (erPlus k t ρ) ζ) 0 r =
      (einsteinRosenGamma k t ρ : ℂ) := by
  rw [two_mul_annularResidue_er_eq_gseries k t ρ hr,
    Complex.tsum_succ_mul_neg_one_pow_besselJ_sq, Complex.tsum_succ_mul_besselJ_sq]
  have hb0 : Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) = (Real.besselJ 0 (k * ρ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    simpa using (Real.ofReal_besselJ_intCast 0 (k * ρ)).symm
  have hb1 : Complex.besselJ 1 ((k : ℂ) * (ρ : ℂ)) = (Real.besselJ 1 (k * ρ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    simpa using (Real.ofReal_besselJ_intCast 1 (k * ρ)).symm
  have hcos : ((Real.cos (k * t) : ℝ) : ℂ) =
      (Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) +
        Complex.exp (-Complex.I * ((k : ℂ) * (t : ℂ)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.ofReal_mul, Complex.cos,
      show (k : ℂ) * (t : ℂ) * Complex.I = Complex.I * ((k : ℂ) * (t : ℂ)) by ring,
      show -((k : ℂ) * (t : ℂ)) * Complex.I = -Complex.I * ((k : ℂ) * (t : ℂ)) by ring]
  have hexp_pos : Complex.exp (2 * Complex.I * ((k : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hexp_neg : Complex.exp (-2 * Complex.I * ((k : ℂ) * (t : ℂ))) =
      Complex.exp (-Complex.I * ((k : ℂ) * (t : ℂ))) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hexp_mul : Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) *
      Complex.exp (-Complex.I * ((k : ℂ) * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hγ : (einsteinRosenGamma k t ρ : ℂ) =
      (1 / 2 : ℂ) * ((k : ℂ) * (ρ : ℂ)) ^ 2 * (Real.besselJ 0 (k * ρ) : ℂ) ^ 2 +
        (1 / 2 : ℂ) * ((k : ℂ) * (ρ : ℂ)) ^ 2 * (Real.besselJ 1 (k * ρ) : ℂ) ^ 2 -
        ((k : ℂ) * (ρ : ℂ)) * (Real.besselJ 0 (k * ρ) : ℂ) *
          (Real.besselJ 1 (k * ρ) : ℂ) * ((Real.cos (k * t) : ℝ) : ℂ) ^ 2 := by
    rw [einsteinRosenGamma_def]; push_cast; rfl
  rw [hb0, hb1, hγ, hcos, hexp_pos, hexp_neg]
  linear_combination
    (1 / 2 : ℂ) * ((k : ℂ) * (ρ : ℂ)) * (Real.besselJ 0 (k * ρ) : ℂ) *
      (Real.besselJ 1 (k * ρ) : ℂ) * hexp_mul

/-- Exact complex recovery `spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ = ψ_k(t, ρ)`. -/
@[simp] theorem spectralRecoveredPsi_einsteinRosenMonodromy (k t ρ : ℝ) :
    spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ =
      (einsteinRosenPsi k t ρ : ℂ) :=
  (erZero_eq_spectralRecoveredPsi k t ρ).symm.trans (erZero_eq_psi k t ρ)

/-- Exact real-part recovery `(spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ).re = ψ_k(t, ρ)`.
-/
theorem spectralRecoveredPsi_einsteinRosenMonodromy_re (k t ρ : ℝ) :
    (spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ).re =
      einsteinRosenPsi k t ρ := by
  rw [spectralRecoveredPsi_einsteinRosenMonodromy, Complex.ofReal_re]

/-- Exact complex recovery `spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ = γ_k(t, ρ)`. -/
@[simp] theorem spectralRecoveredGamma_einsteinRosenMonodromy (k t ρ : ℝ) :
    spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ =
      (einsteinRosenGamma k t ρ : ℂ) :=
  (two_mul_annularResidue_er_eq_spectralRecoveredGamma k t ρ one_pos).symm.trans
    (two_mul_annularResidue_er_eq_gamma k t ρ one_pos)

/-- Exact real-part recovery
`(spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ).re = γ_k(t, ρ)`. -/
theorem spectralRecoveredGamma_einsteinRosenMonodromy_re (k t ρ : ℝ) :
    (spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ).re =
      einsteinRosenGamma k t ρ := by
  rw [spectralRecoveredGamma_einsteinRosenMonodromy, Complex.ofReal_re]

/-- Smoothness on `ℝ × (0, ∞)` of the real potential recovered directly from
`einsteinRosenMonodromy k` via `spectralRecoveredPsi`. -/
theorem contDiffOn_spectralRecoveredPsi_re (k : ℝ) :
    ContDiffOn ℝ ∞
      (Function.uncurry fun t ρ ↦
        (spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ).re)
      (Set.univ ×ˢ Set.Ioi 0) :=
  (spectralRecovery_real_pde (differentiable_einsteinRosenMonodromy k)
    (einsteinRosenMonodromy_im_eq_zero k)).1.contDiffOn

/-- Smoothness on `ℝ × (0, ∞)` of the real loop-cocycle potential recovered directly from
`einsteinRosenMonodromy k` via `spectralRecoveredGamma`. -/
theorem contDiffOn_spectralRecoveredGamma_re (k : ℝ) :
    ContDiffOn ℝ ∞
      (Function.uncurry fun t ρ ↦
        (spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ).re)
      (Set.univ ×ˢ Set.Ioi 0) :=
  (spectralRecovery_real_pde (differentiable_einsteinRosenMonodromy k)
    (einsteinRosenMonodromy_im_eq_zero k)).2.1.contDiffOn

/-- Four-dimensional Weyl cylindrical metric constructed purely from `einsteinRosenMonodromy k` via
`spectralRecoveredPsi` and `spectralRecoveredGamma`. -/
def einsteinRosenRecoveredMetric (k : ℝ) :
    ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace) :=
  weylCylindricalMetric
    (fun t ρ ↦ (spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ).re)
    (fun t ρ ↦ (spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ).re)
    (contDiffOn_spectralRecoveredPsi_re k)
    (contDiffOn_spectralRecoveredGamma_re k)

/-- Unfolding equation for `einsteinRosenRecoveredMetric`. -/
theorem einsteinRosenRecoveredMetric_def (k : ℝ) :
    einsteinRosenRecoveredMetric k =
      weylCylindricalMetric
        (fun t ρ ↦ (spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ).re)
        (fun t ρ ↦ (spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ).re)
        (contDiffOn_spectralRecoveredPsi_re k)
        (contDiffOn_spectralRecoveredGamma_re k) := by
  rfl

/-- Exact equality `einsteinRosenRecoveredMetric k = einsteinRosenMetric k` of manifold metric
tensors on `WeylCylindricalSpace`. -/
theorem einsteinRosenRecoveredMetric_eq (k : ℝ) :
    einsteinRosenRecoveredMetric k = einsteinRosenMetric k := by
  rw [einsteinRosenRecoveredMetric_def, einsteinRosenMetric_def]
  have hψ : (fun t ρ ↦ (spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ).re) =
      einsteinRosenPsi k :=
    funext fun t ↦ funext (spectralRecoveredPsi_einsteinRosenMonodromy_re k t)
  have hγ : (fun t ρ ↦ (spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ).re) =
      einsteinRosenGamma k :=
    funext fun t ↦ funext (spectralRecoveredGamma_einsteinRosenMonodromy_re k t)
  congr! 1

/-- Round-trip diagonal monodromy extraction from `einsteinRosenRecoveredMetric k` recovers
`einsteinRosenMonodromy k` identically on `ℂ`. -/
theorem diagonalMonodromy_einsteinRosenRecoveredMetric (k : ℝ) (τ : ℂ) :
    diagonalMonodromy (einsteinRosenRecoveredMetric k) τ = einsteinRosenMonodromy k τ := by
  rw [einsteinRosenRecoveredMetric_eq, diagonalMonodromy_einsteinRosenMetric]

/-- **End-to-end algebraic Geroch-group recovery of the Einstein–Rosen metric (general `k : ℝ`)**:
starting purely from `einsteinRosenMonodromy k`, `spectralRecoveredPsi` and
`spectralRecoveredGamma` recover `(einsteinRosenPsi k, einsteinRosenGamma k)` and build a
genuine `(3, 1)` Lorentzian Ricci-flat metric
`einsteinRosenRecoveredMetric k = einsteinRosenMetric k` with commuting spacelike Killing fields
`∂_φ, ∂_z`, non-stationary and curved for every `k ≠ 0`. -/
theorem einsteinRosen_monodromy_recovery (k : ℝ) :
    (∀ τ : ℂ,
      gerochDiagShift (einsteinRosenMonodromy k)
          (fun w ↦ diagSL2C (minkowskiMonodromy w)) τ =
        diagSL2C (einsteinRosenMonodromy k τ)) ∧
    (∀ t ρ : ℝ,
      spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ =
          (einsteinRosenPsi k t ρ : ℂ) ∧
        spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ =
          (einsteinRosenGamma k t ρ : ℂ) ∧
        (spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ).re =
          einsteinRosenPsi k t ρ ∧
        (spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ).re =
          einsteinRosenGamma k t ρ) ∧
    einsteinRosenRecoveredMetric k = einsteinRosenMetric k ∧
    IsLorentzianMetric 3 (einsteinRosenRecoveredMetric k) ∧
    (∀ x : WeylCylindricalSpace, (einsteinRosenRecoveredMetric k).signature x = (3, 1)) ∧
    (∀ x : WeylCylindricalSpace,
      (einsteinRosenRecoveredMetric k).leviCivitaConnection.ricciTensor x = 0) ∧
    (einsteinRosenRecoveredMetric k).IsKillingField
      (einsteinRosenRecoveredMetric k).leviCivitaConnection weylDphi ∧
    (einsteinRosenRecoveredMetric k).IsKillingField
      (einsteinRosenRecoveredMetric k).leviCivitaConnection weylDz ∧
    (∀ x : WeylCylindricalSpace, mlieBracket weylModel weylDphi weylDz x = 0) ∧
    (∀ x : WeylCylindricalSpace,
      IsSpacelikeVector (einsteinRosenRecoveredMetric k) x (weylDphi x) ∧
        IsSpacelikeVector (einsteinRosenRecoveredMetric k) x (weylDz x) ∧
        IsTimelikeVector (einsteinRosenRecoveredMetric k) x (weylDt x)) ∧
    (k ≠ 0 →
      ¬ (einsteinRosenRecoveredMetric k).IsKillingField
          (einsteinRosenRecoveredMetric k).leviCivitaConnection weylDt ∧
        ∃ x : WeylCylindricalSpace,
          (einsteinRosenRecoveredMetric k).leviCivitaConnection.curvatureTensor x ≠ 0) := by
  have hmetric := einsteinRosenRecoveredMetric_eq k
  refine ⟨gerochDiagShift_minkowski_eq_einsteinRosen k,
    fun t ρ ↦ ⟨spectralRecoveredPsi_einsteinRosenMonodromy k t ρ,
      spectralRecoveredGamma_einsteinRosenMonodromy k t ρ,
      spectralRecoveredPsi_einsteinRosenMonodromy_re k t ρ,
      spectralRecoveredGamma_einsteinRosenMonodromy_re k t ρ⟩,
    hmetric, ?_⟩
  rw [hmetric]
  exact ⟨isLorentzianMetric_einsteinRosenMetric k,
    signature_einsteinRosenMetric k,
    ricciTensor_einsteinRosenMetric_eq_zero k,
    isKillingField_einsteinRosenMetric_weylDphi k,
    isKillingField_einsteinRosenMetric_weylDz k,
    mlieBracket_weylDphi_weylDz,
    fun x ↦ ⟨isSpacelikeVector_weylDphi_einsteinRosenMetric k x,
      isSpacelikeVector_weylDz_einsteinRosenMetric k x,
      isTimelikeVector_weylDt_einsteinRosenMetric k x⟩,
    fun hk ↦ ⟨not_isKillingField_weylDt_einsteinRosenMetric hk,
      curvatureTensor_einsteinRosenMetric_ne_zero hk⟩⟩

/-- **Canonical `k = 1` algebraic monodromy recovery (`m(τ) = cos τ`)**: starting purely from
`Complex.cos`, `spectralRecoveredPsi` and `spectralRecoveredGamma` recover
`(einsteinRosenPsi 1, einsteinRosenGamma 1)` and build the `(3, 1)` Lorentzian Ricci-flat
non-stationary curved gravitational wave metric `einsteinRosenRecoveredMetric 1`. -/
theorem einsteinRosen_monodromy_recovery_one :
    (∀ τ : ℂ, einsteinRosenMonodromy 1 τ = Complex.cos τ) ∧
    (∀ τ : ℂ,
      gerochDiagShift (einsteinRosenMonodromy 1)
          (fun w ↦ diagSL2C (minkowskiMonodromy w)) τ =
        diagSL2C (Complex.cos τ)) ∧
    (∀ t ρ : ℝ,
      spectralRecoveredPsi Complex.cos t ρ = (einsteinRosenPsi 1 t ρ : ℂ) ∧
        spectralRecoveredGamma Complex.cos t ρ = (einsteinRosenGamma 1 t ρ : ℂ)) ∧
    einsteinRosenRecoveredMetric 1 = einsteinRosenMetric 1 ∧
    IsLorentzianMetric 3 (einsteinRosenRecoveredMetric 1) ∧
    (∀ x : WeylCylindricalSpace,
      (einsteinRosenRecoveredMetric 1).leviCivitaConnection.ricciTensor x = 0) ∧
    (einsteinRosenRecoveredMetric 1).IsKillingField
      (einsteinRosenRecoveredMetric 1).leviCivitaConnection weylDphi ∧
    (einsteinRosenRecoveredMetric 1).IsKillingField
      (einsteinRosenRecoveredMetric 1).leviCivitaConnection weylDz ∧
    (∀ x : WeylCylindricalSpace, mlieBracket weylModel weylDphi weylDz x = 0) ∧
    (∀ x : WeylCylindricalSpace,
      IsSpacelikeVector (einsteinRosenRecoveredMetric 1) x (weylDphi x) ∧
        IsSpacelikeVector (einsteinRosenRecoveredMetric 1) x (weylDz x) ∧
        IsTimelikeVector (einsteinRosenRecoveredMetric 1) x (weylDt x)) ∧
    ¬ (einsteinRosenRecoveredMetric 1).IsKillingField
        (einsteinRosenRecoveredMetric 1).leviCivitaConnection weylDt ∧
    (∃ x : WeylCylindricalSpace,
      (einsteinRosenRecoveredMetric 1).leviCivitaConnection.curvatureTensor x ≠ 0) := by
  have hm1 : einsteinRosenMonodromy 1 = Complex.cos := funext einsteinRosenMonodromy_one
  have hrec := einsteinRosen_monodromy_recovery 1
  rcases hrec with ⟨hgeroch, hpot, hmet, hlor, _, hric, hkphi, hkz, hbr, hcaus, hnonstat⟩
  refine ⟨einsteinRosenMonodromy_one,
    fun τ ↦ by rw [hgeroch τ, einsteinRosenMonodromy_one],
    fun t ρ ↦ by rw [← hm1]; exact ⟨(hpot t ρ).1, (hpot t ρ).2.1⟩,
    hmet, hlor, hric, hkphi, hkz, hbr, hcaus, (hnonstat one_ne_zero).1, (hnonstat one_ne_zero).2⟩

end Papers.arxiv_2106_13252

end
