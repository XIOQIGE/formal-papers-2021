module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik M. Bollt, Shane D. Ross, "Is the
   Finite-Time Lyapunov Exponent Field a Koopman Eigenfunction?", arXiv:2109.12163 (v1),
   https://arxiv.org/abs/2109.12163, DOI: https://doi.org/10.3390/math9212731. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2109_12163.Defs
public import Papers.arxiv_2109_12163.NonlinearSaddle
public import Papers.arxiv_2109_12163.NonlinearSaddleAppendixB

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Nonlinear Saddle Koopman Eigenfunction Series (Section 5)

Formalization of the Koopman eigenfunction series expansions in Section 5 (Eqs. (34)--(41),
`main.tex` lines 541--615) of Bollt and Ross (*Is the Finite-Time Lyapunov Exponent Field a
Koopman Eigenfunction?*, `arXiv:2109.12163v1`), on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms (re-exporting Appendix B from
`Papers.arxiv_2109_12163.NonlinearSaddleAppendixB`):
- Geometric series and `O(y^8)` / `O(y^{10})` Taylor expansions for `(1 - y^2)⁻¹`, general
  `(1 - y^2)^{λ/2}` and `(3 y^2 / (1 - y^2))^{-λ/2}` (Eq. (35), plus refutation of the missing
  factor of `2` in the line 572 `y^6` cross term), `φ_{-2}`, `φ_{-4}`, corrected `φ_{-6}` (fixing
  the `(3 y^2)^6` exponent typo to `(3 y^2)^3`), and their partial cancellation to
  `3 y^2 + 3 y^8 + O(y^{10})`.
- Corrected infinite Koopman eigenfunction series `saddleSeriesTerm` converging to `3 y^2`,
  `-1 + 3 y^2`, and `attractionRate saddleField` on `|y| < 1 / √2`, divergence on
  `1 / √2 ≤ |y| < 1` (witnessed at `(0, 4/5)` inside `y^2 < 2/3`), and explicit refutation of the
  literal Eq. (40) (`main.tex` line 608) typos.
-/

public section

open Filter Set Topology
open scoped Asymptotics ContDiff

namespace Papers.arxiv_2109_12163

/-! ### 1. Geometric Series and Section 5 Taylor Expansions -/

section Section5Taylor

private lemma sq_lt_one_of_abs_lt_one {y : ℝ} (hy : |y| < 1) : y ^ 2 < 1 := by
  have h := abs_lt.mp hy
  nlinarith [sq_abs y]

private lemma abs_lt_one_of_sq_lt_one {y : ℝ} (hy : y ^ 2 < 1) : |y| < 1 := by
  rw [← sq_abs] at hy
  nlinarith [abs_nonneg y]

/-- Geometric series `1 / (1 - y^2) = ∑_{n=0}^∞ y^{2n}` for `|y| < 1` (Eq. (34), line 543). -/
theorem hasSum_pow_two_mul_one_div_one_sub_sq {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ y ^ (2 * n)) (1 / (1 - y ^ 2)) := by
  have hy2 : |y ^ 2| < 1 := by
    rw [abs_pow, sq_abs]
    exact sq_lt_one_of_abs_lt_one hy
  have hsum := hasSum_geometric_of_abs_lt_one hy2
  rw [← one_div] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [← pow_mul]

private lemma one_sub_sq_ge_three_fourths {y : ℝ} (hy : y ∈ Metric.ball (0 : ℝ) (1 / 2)) :
    (3 / 4 : ℝ) ≤ 1 - y ^ 2 := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
  nlinarith [sq_abs y, (abs_lt.mp hy).1, (abs_lt.mp hy).2]

private lemma isBigO_div_pow_one_sub_sq {f : ℝ → ℝ} (num : ℝ → ℝ) {k m : ℕ} {M : ℝ}
    (hM : 0 ≤ M)
    (heq : ∀ y ∈ Metric.ball (0 : ℝ) (1 / 2), f y = y ^ k * (num y / (1 - y ^ 2) ^ m))
    (hnum : ∀ y ∈ Metric.ball (0 : ℝ) (1 / 2), |num y| ≤ M) :
    f =O[𝓝 (0 : ℝ)] (fun y : ℝ ↦ y ^ k) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨M / (3 / 4 : ℝ) ^ m, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  have h34 : (3 / 4 : ℝ) ≤ 1 - y ^ 2 := one_sub_sq_ge_three_fourths hy
  have hden : (3 / 4 : ℝ) ^ m ≤ (1 - y ^ 2) ^ m := pow_le_pow_left₀ (by norm_num) h34 m
  have hden_pos : 0 < (1 - y ^ 2) ^ m := lt_of_lt_of_le (by positivity) hden
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq y hy, abs_mul, abs_div, abs_of_pos hden_pos]
  calc |y ^ k| * (|num y| / (1 - y ^ 2) ^ m)
      ≤ |y ^ k| * (M / (3 / 4 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ hM (hnum y hy) (by positivity) hden) (abs_nonneg _)
    _ = M / (3 / 4 : ℝ) ^ m * |y ^ k| := by ring

private lemma isBigO_const_mul_pow_le {a b : ℕ} (hab : b ≤ a) (c : ℝ) :
    (fun y : ℝ ↦ c * y ^ a) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ b) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|c|, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
    show |y| ^ a = |y| ^ b * |y| ^ (a - b) by rw [← pow_add, Nat.add_sub_cancel' hab]]
  have hle : |y| ^ (a - b) ≤ 1 := pow_le_one₀ (abs_nonneg y) hy.le
  calc |c| * (|y| ^ b * |y| ^ (a - b)) = |c| * |y| ^ b * |y| ^ (a - b) := by ring
    _ ≤ |c| * |y| ^ b * 1 :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg c) (pow_nonneg (abs_nonneg y) b))
    _ = |c| * |y| ^ b := mul_one _

private lemma isBigO_pow_le {a b : ℕ} (hab : b ≤ a) :
    (fun y : ℝ ↦ y ^ a) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ b) := by
  simpa only [one_mul] using isBigO_const_mul_pow_le hab 1

private lemma not_isBigO_const_mul_pow_nhdsWithin {m n : ℕ} (hmn : m < n) {c : ℝ} (hc : c ≠ 0) :
    ¬ ((fun y : ℝ ↦ c * y ^ m) =O[𝓝[≠] (0 : ℝ)] (fun y ↦ y ^ n)) := by
  intro h
  rw [Asymptotics.isBigO_iff] at h
  rcases h with ⟨C, hC⟩
  have hdiff : n - m ≠ 0 := Nat.sub_ne_zero_of_lt hmn
  have h1 : ∀ᶠ y : ℝ in 𝓝[≠] (0 : ℝ), |c| ≤ C * |y| ^ (n - m) := by
    filter_upwards [hC, self_mem_nhdsWithin] with y hy (hy0 : y ≠ 0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow] at hy
    have hym : 0 < |y| ^ m := pow_pos (abs_pos.mpr hy0) m
    have hpow : |y| ^ n = |y| ^ (n - m) * |y| ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn.le]
    rw [hpow, ← mul_assoc] at hy
    exact le_of_mul_le_mul_right hy hym
  have htend : Tendsto (fun y : ℝ ↦ C * |y| ^ (n - m)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ C * |y| ^ (n - m)) :=
      continuous_const.mul (continuous_abs.pow (n - m))
    have h0 : C * |(0 : ℝ)| ^ (n - m) = 0 := by
      rw [abs_zero, zero_pow hdiff, mul_zero]
    simpa only [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hc (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend h1))

private lemma not_isBigO_const_mul_pow {m n : ℕ} (hmn : m < n) {c : ℝ} (hc : c ≠ 0) :
    ¬ ((fun y : ℝ ↦ c * y ^ m) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ n)) :=
  fun h ↦ not_isBigO_const_mul_pow_nhdsWithin hmn hc (h.mono nhdsWithin_le_nhds)

private lemma not_isLittleO_const_mul_pow_nhdsWithin (m : ℕ) {c : ℝ} (hc : c ≠ 0) :
    ¬ ((fun y : ℝ ↦ c * y ^ m) =o[𝓝[≠] (0 : ℝ)] (fun y ↦ y ^ m)) := by
  intro h
  rw [Asymptotics.isLittleO_iff] at h
  have hC := h (half_pos (abs_pos.mpr hc))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨δ, hδ, hball⟩
  set y : ℝ := δ / 2
  have hy_dist : dist y 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have hy_ne : y ≠ 0 := (half_pos hδ).ne'
  have hy_le := hball hy_dist hy_ne
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul] at hy_le
  have hym : 0 < |y ^ m| := abs_pos.mpr (pow_ne_zero m hy_ne)
  have hle : |c| ≤ |c| / 2 := le_of_mul_le_mul_right hy_le hym
  linarith [abs_pos.mpr hc]

private lemma not_isLittleO_const_mul_pow (m : ℕ) {c : ℝ} (hc : c ≠ 0) :
    ¬ ((fun y : ℝ ↦ c * y ^ m) =o[𝓝 (0 : ℝ)] (fun y ↦ y ^ m)) :=
  fun h ↦ not_isLittleO_const_mul_pow_nhdsWithin m hc (h.mono nhdsWithin_le_nhds)

private lemma isLittleO_pow_eight_six :
    (fun y : ℝ ↦ y ^ 8) =o[𝓝 (0 : ℝ)] (fun y ↦ y ^ 6) := by
  have h2 : (fun y : ℝ ↦ y ^ 2) =o[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have hm := h2.mul_isBigO (Asymptotics.isBigO_refl (fun y : ℝ ↦ y ^ 6) (𝓝 0))
  refine hm.congr' (Eventually.of_forall fun y ↦ by ring) (Eventually.of_forall fun y ↦ by ring)

private lemma rpow_neg_two_mul_nat_eq (r : ℝ) (k : ℕ) :
    r ^ (-(-2 * (k : ℝ)) / 2) = r ^ k := by
  have h : -(-2 * (k : ℝ)) / 2 = (k : ℝ) := by ring
  rw [h, Real.rpow_natCast]

/-- Eq. (34) (`main.tex` line 543): `(1 - y^2)⁻¹ - (1 + y^2 + y^4 + y^6) = O(y^8)` as `y → 0`. -/
theorem isBigO_inv_one_sub_sq_sub_poly :
    (fun y : ℝ ↦ (1 - y ^ 2)⁻¹ - (1 + y ^ 2 + y ^ 4 + y ^ 6)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 8) := by
  refine isBigO_div_pow_one_sub_sq (fun _ ↦ 1) (k := 8) (m := 1) zero_le_one ?_
    (fun _ _ ↦ by norm_num)
  intro y hy
  have hne : 1 - y ^ 2 ≠ 0 := by linarith [one_sub_sq_ge_three_fourths hy]
  rw [pow_one]
  field_simp [hne]
  ring

private lemma binomialSeries_apply_const_real (a u : ℝ) (m : ℕ) :
    binomialSeries ℝ a m (fun _ ↦ u) = Ring.choose a m * u ^ m := by
  rw [binomialSeries_apply, smul_eq_mul]
  congr 1
  simp [List.ofFn_const, List.prod_replicate]

private lemma ring_choose_two_real (a : ℝ) :
    Ring.choose a 2 = a * (a - 1) / 2 := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer]
  simp only [ascPochhammer_succ_right, ascPochhammer_zero, Polynomial.smeval_mul,
    Polynomial.smeval_one, Polynomial.smeval_add, Polynomial.smeval_X,
    Polynomial.smeval_natCast, smul_eq_mul, Nat.factorial_two, Nat.cast_ofNat]
  ring

private lemma ring_choose_three_real (a : ℝ) :
    Ring.choose a 3 = a * (a - 1) * (a - 2) / 6 := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer]
  simp only [ascPochhammer_succ_right, ascPochhammer_zero, Polynomial.smeval_mul,
    Polynomial.smeval_one, Polynomial.smeval_add, Polynomial.smeval_X,
    Polynomial.smeval_natCast, smul_eq_mul]
  norm_num
  ring

private lemma binomialSeries_partialSum_four (a u : ℝ) :
    (binomialSeries ℝ a).partialSum 4 u =
      1 + a * u + (a * (a - 1) / 2) * u ^ 2 + (a * (a - 1) * (a - 2) / 6) * u ^ 3 := by
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, binomialSeries_apply_const_real, Ring.choose_zero_right,
    Ring.choose_one_right, ring_choose_two_real, ring_choose_three_real]
  ring

/-- Eq. (35) (`main.tex` lines 549--576), inner binomial expansion:
`(1 - y^2)^{λ/2} = 1 - (λ/2) y^2 + (λ(λ-2)/8) y^4 - (λ(λ-2)(λ-4)/48) y^6 + O(y^8)` as `y → 0`. -/
theorem isBigO_one_sub_sq_rpow_half_general (lam : ℝ) :
    (fun y : ℝ ↦ (1 - y ^ 2) ^ (lam / 2) -
        (1 - (lam / 2) * y ^ 2 + (lam * (lam - 2) / 8) * y ^ 4 -
          (lam * (lam - 2) * (lam - 4) / 48) * y ^ 6)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 8) := by
  have hser : HasFPowerSeriesAt (fun u : ℝ ↦ (1 + u) ^ (lam / 2))
      (binomialSeries ℝ (lam / 2)) 0 :=
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := lam / 2)).hasFPowerSeriesAt
  have hbig_u := hser.isBigO_sub_partialSum_pow 4
  have hg : Tendsto (fun y : ℝ ↦ -y ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : Continuous (fun y : ℝ ↦ -y ^ 2) := continuous_neg.comp (continuous_pow 2)
    simpa only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      hcont.tendsto 0
  refine (hbig_u.comp_tendsto hg).congr' (Eventually.of_forall fun y ↦ ?_)
    (Eventually.of_forall fun y ↦ ?_)
  · dsimp only [Function.comp_apply]
    rw [zero_add, binomialSeries_partialSum_four]
    have h1 : 1 + -y ^ 2 = 1 - y ^ 2 := by ring
    have h2 : 1 + (lam / 2) * (-y ^ 2) + ((lam / 2) * ((lam / 2) - 1) / 2) * (-y ^ 2) ^ 2 +
        ((lam / 2) * ((lam / 2) - 1) * ((lam / 2) - 2) / 6) * (-y ^ 2) ^ 3 =
        1 - (lam / 2) * y ^ 2 + (lam * (lam - 2) / 8) * y ^ 4 -
          (lam * (lam - 2) * (lam - 4) / 48) * y ^ 6 := by ring
    rw [h1, h2]
  · dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg y)]
    ring

private lemma saddleRatio_rpow_neg_half_eq_of_abs_lt_one (lam : ℝ) {y : ℝ} (hy : |y| < 1) :
    (saddleRatio y) ^ (-lam / 2) = (3 * y ^ 2) ^ (-lam / 2) * (1 - y ^ 2) ^ (lam / 2) := by
  have h1y : 0 < 1 - y ^ 2 := sub_pos.mpr (sq_lt_one_of_abs_lt_one hy)
  rw [saddleRatio_apply, Real.div_rpow (by positivity) h1y.le, div_eq_mul_inv,
    ← Real.rpow_neg h1y.le, show -(-lam / 2) = lam / 2 by ring]

private lemma mul_saddleRatio_rpow_neg_half_eq_of_ne (lam : ℝ) {y : ℝ} (hy : |y| < 1)
    (hy0 : y ≠ 0) :
    (3 * y ^ 2) ^ (lam / 2) * (saddleRatio y) ^ (-lam / 2) = (1 - y ^ 2) ^ (lam / 2) := by
  have h3y : 0 < 3 * y ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hy0)
  rw [saddleRatio_rpow_neg_half_eq_of_abs_lt_one lam hy, ← mul_assoc,
    ← Real.rpow_add h3y, show lam / 2 + -lam / 2 = 0 by ring, Real.rpow_zero, one_mul]

/-- Eq. (35) (`main.tex` lines 549--576) for `φ_λ(x, y) = (3 y^2 / (1 - y^2))^{-λ/2}`:
after factoring out `(3 y^2)^{-λ/2}`, the ratio agrees with the `O(y^8)` Taylor polynomial on
`𝓝[≠] 0`. -/
theorem isBigO_saddleRatio_rpow_neg_half (lam x : ℝ) :
    (fun y : ℝ ↦ (3 * y ^ 2) ^ (lam / 2) *
        saddleKEIGReal (fun _ ↦ 1) lam (planarVec2 x y) -
        (1 - (lam / 2) * y ^ 2 + (lam * (lam - 2) / 8) * y ^ 4 -
          (lam * (lam - 2) * (lam - 4) / 48) * y ^ 6)) =O[𝓝[≠] (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 8) := by
  refine ((isBigO_one_sub_sq_rpow_half_general lam).mono nhdsWithin_le_nhds).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
    self_mem_nhdsWithin] with y hy (hy0 : y ≠ 0)
  have hy1 : |y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
  rw [saddleKEIGReal_apply, planarVec2_one, one_mul,
    mul_saddleRatio_rpow_neg_half_eq_of_ne lam hy1 hy0]

/-- Eq. (35) (`main.tex` lines 549--576) in multiplicative form on `𝓝 0`:
`(3 y^2 / (1 - y^2))^{-λ/2} - (3 y^2)^{-λ/2} P_6(y) = O((3 y^2)^{-λ/2} y^8)`. -/
theorem isBigO_saddleRatio_rpow_neg_half_eq35 (lam x : ℝ) :
    (fun y : ℝ ↦ saddleKEIGReal (fun _ ↦ 1) lam (planarVec2 x y) -
        (3 * y ^ 2) ^ (-lam / 2) *
          (1 - (lam / 2) * y ^ 2 + (lam * (lam - 2) / 8) * y ^ 4 -
            (lam * (lam - 2) * (lam - 4) / 48) * y ^ 6)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ (3 * y ^ 2) ^ (-lam / 2) * y ^ 8) := by
  have hm := (Asymptotics.isBigO_refl (fun y : ℝ ↦ (3 * y ^ 2) ^ (-lam / 2)) (𝓝 0)).mul
    (isBigO_one_sub_sq_rpow_half_general lam)
  refine hm.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
  have hy1 : |y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
  rw [saddleKEIGReal_apply, planarVec2_one, one_mul,
    saddleRatio_rpow_neg_half_eq_of_abs_lt_one lam hy1]
  ring

/-- For `λ ≤ 0` (covering all negative even eigenvalues `λ = -2k` in Section 5),
`(3 y^2)^{-λ/2}` is bounded near `0`, so Eq. (35) holds with `O(y^8)` error on `𝓝 0`. -/
theorem isBigO_saddleRatio_rpow_neg_half_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (x : ℝ) :
    (fun y : ℝ ↦ saddleKEIGReal (fun _ ↦ 1) lam (planarVec2 x y) -
        (3 * y ^ 2) ^ (-lam / 2) *
          (1 - (lam / 2) * y ^ 2 + (lam * (lam - 2) / 8) * y ^ 4 -
            (lam * (lam - 2) * (lam - 4) / 48) * y ^ 6)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 8) := by
  have hbd : (fun y : ℝ ↦ (3 * y ^ 2) ^ (-lam / 2)) =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3 ^ (-lam / 2), ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
    have hy1 : |y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hy2 : y ^ 2 ≤ 1 := (sq_lt_one_of_abs_lt_one hy1).le
    have hnonneg : 0 ≤ (3 * y ^ 2) ^ (-lam / 2) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_of_nonneg hnonneg]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith : 0 ≤ -lam / 2)
  have hm := hbd.mul (isBigO_one_sub_sq_rpow_half_general lam)
  refine hm.congr' ?_ (Eventually.of_forall fun y ↦ by ring)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
  have hy1 : |y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
  rw [saddleKEIGReal_apply, planarVec2_one, one_mul,
    saddleRatio_rpow_neg_half_eq_of_abs_lt_one lam hy1]
  ring

/-- Exposure of the Eq. (35) (`main.tex` line 572) missing cross-term factor `2`: in expanding
`(y^2 + y^4 + O(y^6))^2 = y^4 + 2 y^6 + O(y^8)`, line 572 omits the factor of `2` on `y^6`,
giving `c572` instead of `cTrue` with discrepancy `c572 - cTrue = -lam * (lam + 2) / 8 ≠ 0`
whenever `lam ≠ 0` and `lam ≠ -2`. Consequently, the line 572 truncation fails both the claimed
`O(y^8)` remainder (`main.tex` line 573) and `o(y^6)` accuracy as `y → 0`. -/
theorem eq572_cross_term_erratum (lam : ℝ) (hlam0 : lam ≠ 0) (hlam2 : lam ≠ -2) :
    let c572 : ℝ :=
      -lam / 2 + (lam / 4) * (lam / 2 + 1) - (lam / 12) * (lam / 2 + 1) * (lam / 2 + 2)
    let cTrue : ℝ := -(lam * (lam - 2) * (lam - 4)) / 48
    c572 - cTrue = -(lam * (lam + 2)) / 8 ∧
      c572 - cTrue ≠ 0 ∧
      ¬ ((fun y : ℝ ↦ (1 - y ^ 2) ^ (lam / 2) -
          (1 + (-lam / 2) * y ^ 2 + (-lam / 2 + (lam / 4) * (lam / 2 + 1)) * y ^ 4 +
            c572 * y ^ 6)) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ 8)) ∧
      ¬ ((fun y : ℝ ↦ (1 - y ^ 2) ^ (lam / 2) -
          (1 + (-lam / 2) * y ^ 2 + (-lam / 2 + (lam / 4) * (lam / 2 + 1)) * y ^ 4 +
            c572 * y ^ 6)) =o[𝓝 (0 : ℝ)] (fun y ↦ y ^ 6)) := by
  dsimp only
  set c572 : ℝ :=
    -lam / 2 + (lam / 4) * (lam / 2 + 1) - (lam / 12) * (lam / 2 + 1) * (lam / 2 + 2)
  set cTrue : ℝ := -(lam * (lam - 2) * (lam - 4)) / 48
  have hdiff_eq : c572 - cTrue = -(lam * (lam + 2)) / 8 := by
    dsimp only [c572, cTrue]; ring
  have hlam2' : lam + 2 ≠ 0 := fun h ↦ hlam2 (by linarith)
  have hdiff_ne : c572 - cTrue ≠ 0 := by
    rw [hdiff_eq]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hlam0 hlam2')) (by norm_num)
  have hc_ne : cTrue - c572 ≠ 0 := fun h ↦ hdiff_ne (by linarith)
  have hsplit : (fun y : ℝ ↦ (1 - y ^ 2) ^ (lam / 2) -
        (1 + (-lam / 2) * y ^ 2 + (-lam / 2 + (lam / 4) * (lam / 2 + 1)) * y ^ 4 +
          c572 * y ^ 6)) =
      fun y : ℝ ↦ ((1 - y ^ 2) ^ (lam / 2) -
        (1 - (lam / 2) * y ^ 2 + (lam * (lam - 2) / 8) * y ^ 4 -
          (lam * (lam - 2) * (lam - 4) / 48) * y ^ 6)) + (cTrue - c572) * y ^ 6 := by
    ext y; dsimp only [cTrue]; ring
  refine ⟨hdiff_eq, hdiff_ne, ?_, ?_⟩
  · intro hbad
    rw [hsplit] at hbad
    have hlead : (fun y : ℝ ↦ (cTrue - c572) * y ^ 6) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ 8) :=
      (hbad.sub (isBigO_one_sub_sq_rpow_half_general lam)).congr'
        (Eventually.of_forall fun y ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
    exact not_isBigO_const_mul_pow (by norm_num : 6 < 8) hc_ne hlead
  · intro hbad
    rw [hsplit] at hbad
    have hrem : (fun y : ℝ ↦ (1 - y ^ 2) ^ (lam / 2) -
          (1 - (lam / 2) * y ^ 2 + (lam * (lam - 2) / 8) * y ^ 4 -
            (lam * (lam - 2) * (lam - 4) / 48) * y ^ 6)) =o[𝓝 (0 : ℝ)] (fun y ↦ y ^ 6) :=
      (isBigO_one_sub_sq_rpow_half_general lam).trans_isLittleO isLittleO_pow_eight_six
    have hlead : (fun y : ℝ ↦ (cTrue - c572) * y ^ 6) =o[𝓝 (0 : ℝ)] (fun y ↦ y ^ 6) :=
      (hbad.sub hrem).congr' (Eventually.of_forall fun y ↦ by ring)
        (Eventually.of_forall fun _ ↦ rfl)
    exact not_isLittleO_const_mul_pow 6 hc_ne hlead

/-- Eq. (36) (`main.tex` line 580):
`φ_{-2}(x, y) = 3 y^2 + 3 y^4 + 3 y^6 + 3 y^8 + O(y^{10})` as `y → 0`. -/
theorem isBigO_phi_neg_two (x : ℝ) :
    (fun y : ℝ ↦ saddleKEIGReal (fun _ ↦ 1) (-2) (planarVec2 x y) -
        (3 * y ^ 2 + 3 * y ^ 4 + 3 * y ^ 6 + 3 * y ^ 8)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 10) := by
  refine isBigO_div_pow_one_sub_sq (fun _ ↦ 3) (k := 10) (m := 1) (M := 3) (by norm_num) ?_
    (fun _ _ ↦ by norm_num)
  intro y hy
  have hne : 1 - y ^ 2 ≠ 0 := by linarith [one_sub_sq_ge_three_fourths hy]
  rw [saddleKEIGReal_apply, planarVec2_one, saddleRatio_apply]
  have hr : -(-2 : ℝ) / 2 = ((1 : ℕ) : ℝ) := by norm_num
  rw [hr, Real.rpow_natCast, one_mul, pow_one, pow_one]
  field_simp [hne]
  ring

/-- Eq. (37) (`main.tex` line 588):
`φ_{-4}(x, y) = -3 y^4 - 6 y^6 - 9 y^8 + O(y^{10})` as `y → 0`. -/
theorem isBigO_phi_neg_four (x : ℝ) :
    (fun y : ℝ ↦ saddleKEIGReal (fun _ ↦ -1 / 3) (-4) (planarVec2 x y) -
        (-3 * y ^ 4 - 6 * y ^ 6 - 9 * y ^ 8)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 10) := by
  refine isBigO_div_pow_one_sub_sq (fun y ↦ -12 + 9 * y ^ 2)
    (k := 10) (m := 2) (M := 21) (by norm_num) ?_ ?_
  · intro y hy
    have hne : 1 - y ^ 2 ≠ 0 := by linarith [one_sub_sq_ge_three_fourths hy]
    rw [saddleKEIGReal_apply, planarVec2_one, saddleRatio_apply]
    have hr : -(-4 : ℝ) / 2 = ((2 : ℕ) : ℝ) := by norm_num
    rw [hr, Real.rpow_natCast]
    field_simp [hne]
    ring
  · intro y hy
    have hy2 : y ^ 2 ≤ 1 := by linarith [one_sub_sq_ge_three_fourths hy]
    rw [abs_le]
    constructor <;> linarith [sq_nonneg y]

/-- Corrected Eq. (38) (`main.tex` lines 594--597): for constant `c = h(s)`,
`φ_{-6}(x, y) = c (27 y^6 + 81 y^8) + O(y^{10})` as `y → 0`. -/
theorem isBigO_phi_neg_six_const (c x : ℝ) :
    (fun y : ℝ ↦ saddleKEIGReal (fun _ ↦ c) (-6) (planarVec2 x y) -
        c * (27 * y ^ 6 + 81 * y ^ 8)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 10) := by
  refine isBigO_div_pow_one_sub_sq (fun y ↦ c * (162 - 216 * y ^ 2 + 81 * y ^ 4))
    (k := 10) (m := 3) (M := |c| * 459) (by positivity) ?_ ?_
  · intro y hy
    have hne : 1 - y ^ 2 ≠ 0 := by linarith [one_sub_sq_ge_three_fourths hy]
    rw [saddleKEIGReal_apply, planarVec2_one, saddleRatio_apply]
    have hr : -(-6 : ℝ) / 2 = ((3 : ℕ) : ℝ) := by norm_num
    rw [hr, Real.rpow_natCast]
    field_simp [hne]
    ring
  · intro y hy
    have hy2 : y ^ 2 ≤ 1 := by linarith [one_sub_sq_ge_three_fourths hy]
    have hy4 : y ^ 4 ≤ 1 := by nlinarith [sq_nonneg y]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    rw [abs_le]
    constructor <;> linarith [sq_nonneg y, sq_nonneg (y ^ 2)]

/-- Corrected Section 5 (Eq. (38), `main.tex` line 600): `φ_{-6}(x, y)` with `h = 1/9` satisfies
`φ_{-6}(x, y) = 3 y^6 + 9 y^8 + O(y^{10})` as `y → 0`. -/
theorem isBigO_phi_neg_six (x : ℝ) :
    (fun y : ℝ ↦ saddleKEIGReal (fun _ ↦ 1 / 9) (-6) (planarVec2 x y) -
        (3 * y ^ 6 + 9 * y ^ 8)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 10) := by
  have h := isBigO_phi_neg_six_const (1 / 9) x
  refine h.congr' (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  ring

/-- Exposure of the Eq. (38) (`main.tex` line 595) typographical error `(3 y^2)^6` vs
`(3 y^2)^3 = 27 y^6`. -/
theorem phi_neg_six_eq595_typo {y : ℝ} (hy : y ≠ 0) (hy3 : 3 * y ^ 2 ≠ 1) :
    (3 * y ^ 2) ^ 3 = 27 * y ^ 6 ∧
    (1 / 9 : ℝ) * (3 * y ^ 2) ^ 3 * (1 + 3 * y ^ 2) = 3 * y ^ 6 + 9 * y ^ 8 ∧
    (3 * y ^ 2) ^ 6 = 729 * y ^ 12 ∧
    (3 * y ^ 2) ^ 6 ≠ 27 * y ^ 6 ∧
    ¬ ((fun z : ℝ ↦ (1 / 9 : ℝ) * (3 * z ^ 2) ^ 6 * (1 + 3 * z ^ 2) - (3 * z ^ 6 + 9 * z ^ 8))
      =O[𝓝 (0 : ℝ)] (fun z ↦ z ^ 8)) := by
  refine ⟨by ring, by ring, by ring, fun h ↦ ?_, fun hbig ↦ ?_⟩
  · have hpos : 0 < (3 * y ^ 2) ^ 2 + 3 * y ^ 2 + 1 := by positivity
    have hprod : 27 * y ^ 6 * (3 * y ^ 2 - 1) * ((3 * y ^ 2) ^ 2 + 3 * y ^ 2 + 1) = 0 := by
      linear_combination h
    have hne : 27 * y ^ 6 * (3 * y ^ 2 - 1) * ((3 * y ^ 2) ^ 2 + 3 * y ^ 2 + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hy))
        (sub_ne_zero.mpr hy3)) hpos.ne'
    exact hne hprod
  · have hrem : (fun z : ℝ ↦ 9 * z ^ 8 - 81 * z ^ 12 - 243 * z ^ 14) =O[𝓝 (0 : ℝ)]
        (fun z ↦ z ^ 8) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨333, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
      have hz2 : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 1 := ⟨sq_nonneg z, (sq_lt_one_of_abs_lt_one hz).le⟩
      have hz4 : 0 ≤ z ^ 4 ∧ z ^ 4 ≤ 1 := ⟨by positivity, by nlinarith⟩
      have hz6 : 0 ≤ z ^ 6 ∧ z ^ 6 ≤ 1 := ⟨by positivity, by nlinarith⟩
      have heq : 9 * z ^ 8 - 81 * z ^ 12 - 243 * z ^ 14 =
          z ^ 8 * (9 - 81 * z ^ 4 - 243 * z ^ 6) := by ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, abs_mul]
      have hbd : |9 - 81 * z ^ 4 - 243 * z ^ 6| ≤ 333 := by
        rw [abs_le]; constructor <;> linarith
      calc |z ^ 8| * |9 - 81 * z ^ 4 - 243 * z ^ 6| ≤ |z ^ 8| * 333 :=
            mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = 333 * |z ^ 8| := by ring
    have hlead : (fun z : ℝ ↦ (-3 : ℝ) * z ^ 6) =O[𝓝 (0 : ℝ)] (fun z ↦ z ^ 8) :=
      (hbig.add hrem).congr' (Eventually.of_forall fun z ↦ by ring)
        (Eventually.of_forall fun _ ↦ rfl)
    exact not_isBigO_const_mul_pow (by norm_num : 6 < 8) (by norm_num : (-3 : ℝ) ≠ 0) hlead

/-- Partial cancellation (`main.tex` line 601):
`φ_{-2} + φ_{-4} + φ_{-6} = 3 y^2 + 3 y^8 + O(y^{10})`. -/
theorem isBigO_phi_partial_sum_ten (x : ℝ) :
    (fun y : ℝ ↦ saddleKEIGReal (fun _ ↦ 1) (-2) (planarVec2 x y) +
        saddleKEIGReal (fun _ ↦ -1 / 3) (-4) (planarVec2 x y) +
        saddleKEIGReal (fun _ ↦ 1 / 9) (-6) (planarVec2 x y) -
        (3 * y ^ 2 + 3 * y ^ 8)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 10) := by
  have hsum := ((isBigO_phi_neg_two x).add (isBigO_phi_neg_four x)).add (isBigO_phi_neg_six x)
  refine hsum.congr' (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  ring

/-- Partial cancellation (`main.tex` line 601):
`φ_{-2} + φ_{-4} + φ_{-6} - 3 y^2 = O(y^8)` as `y → 0`. -/
theorem isBigO_phi_partial_sum_eight (x : ℝ) :
    (fun y : ℝ ↦ saddleKEIGReal (fun _ ↦ 1) (-2) (planarVec2 x y) +
        saddleKEIGReal (fun _ ↦ -1 / 3) (-4) (planarVec2 x y) +
        saddleKEIGReal (fun _ ↦ 1 / 9) (-6) (planarVec2 x y) -
        3 * y ^ 2) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 8) := by
  have h8 := (isBigO_phi_partial_sum_ten x).trans (isBigO_pow_le (by norm_num : 8 ≤ 10))
  have hadd := h8.add (Asymptotics.isBigO_const_mul_self 3 _ _)
  refine hadd.congr' (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  ring

end Section5Taylor

/-! ### 2. Infinite KEIG Series for `3 y^2` and `s₁` (Eqs. (39)--(41), Erratum #3) -/

section InfiniteKEIGSeries

/-- Corrected `k`-th Koopman eigenfunction term `φ_{-2k}` in Eqs. (39)--(41) (`main.tex`
lines 604--613): `0 ↦ -1`, `k + 1 ↦ (-1/3)^k (3 y^2 / (1 - y^2))^{k+1}`. -/
noncomputable def saddleSeriesTerm (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match k with
  | 0 => -1
  | k + 1 => (-1 / 3 : ℝ) ^ k * (saddleRatio (p 1)) ^ (k + 1)

theorem saddleSeriesTerm_def :
    saddleSeriesTerm = fun k p ↦ match k with
      | 0 => -1
      | k + 1 => (-1 / 3 : ℝ) ^ k * (saddleRatio (p 1)) ^ (k + 1) := by rfl

@[simp]
theorem saddleSeriesTerm_zero (p : EuclideanSpace ℝ (Fin 2)) :
    saddleSeriesTerm 0 p = -1 := by rfl

theorem saddleSeriesTerm_succ (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    saddleSeriesTerm (k + 1) p = (-1 / 3 : ℝ) ^ k * (saddleRatio (p 1)) ^ (k + 1) := by rfl

/-- On `saddleDomain` (and `saddlePuncturedDomain`), `saddleSeriesTerm k` agrees with
`saddleKEIGReal` at eigenvalue `-2 * k`. -/
theorem saddleSeriesTerm_eq_saddleKEIGReal (k : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (_hp : p ∈ saddleDomain) :
    saddleSeriesTerm k p =
      match k with
      | 0 => saddleKEIGReal (fun _ ↦ -1) 0 p
      | j + 1 => saddleKEIGReal (fun _ ↦ (-1 / 3 : ℝ) ^ j) (-2 * ((j + 1 : ℕ) : ℝ)) p := by
  cases k with
  | zero => simp
  | succ j =>
    dsimp only
    rw [saddleSeriesTerm_succ, saddleKEIGReal_apply, rpow_neg_two_mul_nat_eq]

theorem saddleSeriesTerm_eq_saddleKEIGReal_punctured (k : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) :
    saddleSeriesTerm k p =
      match k with
      | 0 => saddleKEIGReal (fun _ ↦ -1) 0 p
      | j + 1 => saddleKEIGReal (fun _ ↦ (-1 / 3 : ℝ) ^ j) (-2 * ((j + 1 : ℕ) : ℝ)) p :=
  saddleSeriesTerm_eq_saddleKEIGReal k
    (mem_saddleDomain_iff.mpr (mem_saddlePuncturedDomain_iff.mp hp).1)

/-- Partial cancellation of the first three positive terms of `saddleSeriesTerm` to
`3 y^2 + O(y^8)`. -/
theorem isBigO_saddleSeriesTerm_partial_sum (x : ℝ) :
    (fun y : ℝ ↦ saddleSeriesTerm 1 (planarVec2 x y) +
        saddleSeriesTerm 2 (planarVec2 x y) +
        saddleSeriesTerm 3 (planarVec2 x y) - 3 * y ^ 2) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 8) := by
  have heq : (fun y : ℝ ↦ saddleSeriesTerm 1 (planarVec2 x y) +
        saddleSeriesTerm 2 (planarVec2 x y) +
        saddleSeriesTerm 3 (planarVec2 x y) - 3 * y ^ 2) =ᶠ[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ saddleKEIGReal (fun _ ↦ 1) (-2) (planarVec2 x y) +
        saddleKEIGReal (fun _ ↦ -1 / 3) (-4) (planarVec2 x y) +
        saddleKEIGReal (fun _ ↦ 1 / 9) (-6) (planarVec2 x y) - 3 * y ^ 2) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
    have hdom : planarVec2 x y ∈ saddleDomain := by
      rw [mem_saddleDomain_iff, planarVec2_one]
      simpa [Metric.mem_ball, Real.dist_eq] using hy
    have h1 := saddleSeriesTerm_eq_saddleKEIGReal 1 hdom
    have h2 := saddleSeriesTerm_eq_saddleKEIGReal 2 hdom
    have h3 := saddleSeriesTerm_eq_saddleKEIGReal 3 hdom
    dsimp only at h1 h2 h3
    rw [h1, h2, h3]
    norm_num
  exact (isBigO_phi_partial_sum_eight x).congr' heq.symm (Eventually.of_forall fun _ ↦ rfl)

private lemma contDiff_coord (i : Fin 2) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiffOn_one_sub_sq_saddleDomain :
    ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 - p 1 ^ 2) saddleDomain :=
  (contDiff_const.sub ((contDiff_coord 1).pow 2)).contDiffOn

private lemma contDiffOn_saddleRatio :
    ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ saddleRatio (p 1)) saddleDomain := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin 2) ↦ saddleRatio (p 1)) =
      fun p ↦ (3 * p 1 ^ 2) / (1 - p 1 ^ 2) := by
    ext p; exact saddleRatio_apply (p 1)
  rw [hfun]
  exact ((contDiff_const.mul ((contDiff_coord 1).pow 2)).contDiffOn).div
    contDiffOn_one_sub_sq_saddleDomain
    (fun p hp ↦ (one_sub_sq_pos_of_mem_saddleDomain hp).ne')

/-- Each term `saddleSeriesTerm k` is real-analytic (`ContDiff ℝ ⊤`) on `saddleDomain`. -/
theorem contDiffOn_saddleSeriesTerm (k : ℕ) :
    ContDiffOn ℝ ⊤ (saddleSeriesTerm k) saddleDomain := by
  cases k with
  | zero => exact contDiff_const.contDiffOn
  | succ j =>
    have hfun : saddleSeriesTerm (j + 1) =
        fun p : EuclideanSpace ℝ (Fin 2) ↦ (-1 / 3 : ℝ) ^ j * (saddleRatio (p 1)) ^ (j + 1) := by
      ext p; exact saddleSeriesTerm_succ j p
    rw [hfun]
    exact contDiff_const.contDiffOn.mul (contDiffOn_saddleRatio.pow (j + 1))

theorem differentiableAt_saddleSeriesTerm (k : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) :
    DifferentiableAt ℝ (saddleSeriesTerm k) p :=
  ((contDiffOn_saddleSeriesTerm k).differentiableOn (by simp)).differentiableAt
    (isOpen_saddleDomain.mem_nhds hp)

/-- Exact flow equivariance of `saddleSeriesTerm k` along `saddleFlow` on `saddleDomain`. -/
theorem saddleSeriesTerm_saddleFlow (k : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) (t : ℝ) :
    saddleSeriesTerm k (saddleFlow t p) = Real.exp (-2 * (k : ℝ) * t) * saddleSeriesTerm k p := by
  cases k with
  | zero => simp
  | succ j =>
    rw [saddleSeriesTerm_succ, saddleSeriesTerm_succ, saddleRatio_saddleFlow hp t, mul_pow,
      ← Real.exp_nat_mul]
    have hexp : ((j + 1 : ℕ) : ℝ) * (-2 * t) = -2 * ((j + 1 : ℕ) : ℝ) * t := by ring
    rw [hexp]
    ring

/-- Each `saddleSeriesTerm k` satisfies the Koopman PDE on `saddleDomain` with eigenvalue
`-2k`. -/
theorem isKoopmanPDE_saddleSeriesTerm (k : ℕ) :
    IsKoopmanPDE saddleField saddleDomain (-2 * (k : ℝ)) (saddleSeriesTerm k) := by
  rw [isKoopmanPDE_iff]
  intro p hp
  refine isKoopmanPDE_at_of_orbit_realExp (γ := fun t ↦ saddleFlow t p)
    (saddleFlow_zero p) ?_ (differentiableAt_saddleSeriesTerm k hp)
    (Eventually.of_forall fun t ↦ saddleSeriesTerm_saddleFlow k hp t)
  simpa only [saddleFlow_zero] using hasDerivAt_saddleFlow hp 0

private lemma sq_lt_half_of_abs_lt_inv_sqrt_two {y : ℝ} (hy : |y| < 1 / Real.sqrt 2) :
    y ^ 2 < 1 / 2 := by
  have h1 : |y| ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
    sq_lt_sq' ((neg_lt_zero.mpr (by positivity)).trans_le (abs_nonneg y)) hy
  rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
  exact h1

private lemma abs_lt_one_of_abs_lt_inv_sqrt_two {y : ℝ} (hy : |y| < 1 / Real.sqrt 2) :
    |y| < 1 :=
  abs_lt_one_of_sq_lt_one (lt_trans (sq_lt_half_of_abs_lt_inv_sqrt_two hy) (by norm_num))

private lemma abs_saddleRatio_div_three_lt_one {y : ℝ} (hy : |y| < 1 / Real.sqrt 2) :
    |-y ^ 2 / (1 - y ^ 2)| < 1 := by
  have hy2 : y ^ 2 < 1 / 2 := sq_lt_half_of_abs_lt_inv_sqrt_two hy
  have h1y : 0 < 1 - y ^ 2 := by linarith
  rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg y), abs_of_pos h1y, div_lt_one h1y]
  linarith

/-- On `|p 1| < 1 / √2`, the `k ≥ 1` series `∑_{k=0}^∞ φ_{-2(k+1)}` sums to `3 y^2`. -/
theorem hasSum_saddleSeriesTerm_succ {p : EuclideanSpace ℝ (Fin 2)}
    (hp : |p 1| < 1 / Real.sqrt 2) :
    HasSum (fun k : ℕ ↦ saddleSeriesTerm (k + 1) p) (3 * p 1 ^ 2) := by
  set y : ℝ := p 1
  have hy2 : y ^ 2 < 1 / 2 := sq_lt_half_of_abs_lt_inv_sqrt_two hp
  have h1y : 0 < 1 - y ^ 2 := by linarith
  have hgeom := (hasSum_geometric_of_abs_lt_one (abs_saddleRatio_div_three_lt_one hp)).mul_left
    (saddleRatio y)
  have hsum_val : saddleRatio y * (1 - (-y ^ 2 / (1 - y ^ 2)))⁻¹ = 3 * y ^ 2 := by
    rw [saddleRatio_apply]
    field_simp [h1y.ne']
    ring
  rw [hsum_val] at hgeom
  refine hgeom.congr_fun fun k ↦ ?_
  rw [saddleSeriesTerm_succ, saddleRatio_apply, pow_succ]
  dsimp only [y]
  rw [← mul_assoc, ← mul_pow]
  have hin : (-1 / 3 : ℝ) * (3 * p 1 ^ 2 / (1 - p 1 ^ 2)) = -p 1 ^ 2 / (1 - p 1 ^ 2) := by ring
  rw [hin]
  ring

/-- On `|p 1| < 1 / √2`, the full series `∑_{k=0}^∞ φ_{-2k}` sums to `-1 + 3 y^2`. -/
theorem hasSum_saddleSeriesTerm {p : EuclideanSpace ℝ (Fin 2)} (hp : |p 1| < 1 / Real.sqrt 2) :
    HasSum (fun k : ℕ ↦ saddleSeriesTerm k p) (-1 + 3 * p 1 ^ 2) :=
  (hasSum_saddleSeriesTerm_succ hp).zero_add

/-- On `|p 1| < 1 / √2`, the full series `∑_{k=0}^∞ φ_{-2k}` sums to
`attractionRate saddleField p` (Eq. (41), `main.tex` line 613; sharp domain `|y| < 1 / √2`). -/
theorem hasSum_saddleSeriesTerm_attractionRate {p : EuclideanSpace ℝ (Fin 2)}
    (hp : |p 1| < 1 / Real.sqrt 2) :
    HasSum (fun k : ℕ ↦ saddleSeriesTerm k p) (attractionRate saddleField p) := by
  have hy2 : p 1 ^ 2 ≤ 2 / 3 :=
    le_trans (sq_lt_half_of_abs_lt_inv_sqrt_two hp).le (by norm_num)
  rw [attractionRate_saddleField_eq_of_sq_le hy2]
  exact hasSum_saddleSeriesTerm hp

/-- Non-expansion of `|y|` along forward trajectories (`0 ≤ t`) in `saddleDomain`. -/
theorem abs_saddleFlow_one_le_of_nonneg {t : ℝ} (ht : 0 ≤ t)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain) :
    |saddleFlow t p 1| ≤ |p 1| := by
  have h1y : 0 < 1 - p 1 ^ 2 := one_sub_sq_pos_of_mem_saddleDomain hp
  have hexp : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hD_ge : 1 ≤ (1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2 := by
    have hmul : 1 - p 1 ^ 2 ≤ (1 - p 1 ^ 2) * Real.exp (2 * t) :=
      le_mul_of_one_le_right h1y.le hexp
    linarith
  have hsqrt_ge : 1 ≤ Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) :=
    Real.one_le_sqrt.mpr hD_ge
  rw [saddleFlow_apply_one, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_self (abs_nonneg _) hsqrt_ge

/-- Forward-time (`0 ≤ t`) Koopman operator evolution of `attractionRate saddleField` via the
infinite eigenfunction series (Eqs. (15)--(16) and Eq. (41) on `{|y| < 1 / √2}`). -/
theorem koopmanOp_saddleFlow_attractionRate_hasSum {t : ℝ} (ht : 0 ≤ t)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : |p 1| < 1 / Real.sqrt 2) :
    HasSum (fun k : ℕ ↦ Real.exp (-2 * (k : ℝ) * t) * saddleSeriesTerm k p)
      (Dynamics.Semigroup.koopmanOp saddleFlow t (attractionRate saddleField) p) := by
  have hdom : p ∈ saddleDomain := mem_saddleDomain_iff.mpr (abs_lt_one_of_abs_lt_inv_sqrt_two hp)
  have hFt_abs : |saddleFlow t p 1| < 1 / Real.sqrt 2 :=
    (abs_saddleFlow_one_le_of_nonneg ht hdom).trans_lt hp
  exact koopmanOp_hasSum_scalar_real (M := {q : EuclideanSpace ℝ (Fin 2) | |q 1| < 1 / Real.sqrt 2})
    hFt_abs (fun _ hq ↦ hasSum_saddleSeriesTerm_attractionRate hq)
    (fun k ↦ saddleSeriesTerm_saddleFlow k hdom t)

/-- Divergence on the annulus `1 / √2 ≤ |y| < 1`: `saddleSeriesTerm · p` is not summable. -/
theorem not_summable_saddleSeriesTerm {p : EuclideanSpace ℝ (Fin 2)}
    (hlo : 1 / Real.sqrt 2 ≤ |p 1|) (hhi : |p 1| < 1) :
    ¬ Summable (fun k : ℕ ↦ saddleSeriesTerm k p) := by
  intro hsum
  have hsucc : Summable (fun k : ℕ ↦ saddleSeriesTerm (k + 1) p) :=
    hsum.comp_injective Nat.succ_injective
  have htend : Tendsto (fun k : ℕ ↦ |saddleSeriesTerm (k + 1) p|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hsucc.tendsto_atTop_zero.abs
  set y : ℝ := p 1
  have hy2_ge : (1 / 2 : ℝ) ≤ y ^ 2 := by
    have hsq : (1 / Real.sqrt 2) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), sq_abs] at hsq
    exact hsq
  have hy2_lt : y ^ 2 < 1 := sq_lt_one_of_abs_lt_one hhi
  have h1y : 0 < 1 - y ^ 2 := sub_pos.mpr hy2_lt
  have hr_ge : (1 : ℝ) ≤ y ^ 2 / (1 - y ^ 2) := (one_le_div h1y).mpr (by linarith)
  have hR_pos : 0 < saddleRatio y := by
    rw [saddleRatio_apply]
    exact div_pos (by linarith) h1y
  have hge : ∀ k : ℕ, saddleRatio y ≤ |saddleSeriesTerm (k + 1) p| := by
    intro k
    rw [saddleSeriesTerm_succ, abs_mul, abs_pow, abs_pow, abs_of_pos hR_pos, pow_succ]
    have hpow : (1 : ℝ) ≤ (|(-1 / 3 : ℝ)| * saddleRatio y) ^ k := by
      refine one_le_pow₀ ?_
      rw [abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 3), saddleRatio_apply]
      have heq : (1 / 3 : ℝ) * (3 * y ^ 2 / (1 - y ^ 2)) = y ^ 2 / (1 - y ^ 2) := by ring
      rwa [heq]
    calc saddleRatio y = 1 * saddleRatio y := (one_mul _).symm
      _ ≤ (|(-1 / 3 : ℝ)| * saddleRatio y) ^ k * saddleRatio y :=
        mul_le_mul_of_nonneg_right hpow hR_pos.le
      _ = |(-1 / 3 : ℝ)| ^ k * (saddleRatio y ^ k * saddleRatio y) := by rw [mul_pow]; ring
  have hle0 : saddleRatio y ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hge)
  linarith

/-- Explicit Erratum #3 witness `(0, 4/5)` inside `y^2 < 2/3` where `s₁ = -1 + 3 y^2` holds
but the series `saddleSeriesTerm` diverges. -/
theorem not_summable_saddleSeriesTerm_four_fifths :
    let p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 0 (4 / 5)
    p₀ ∈ saddleDomain ∧ p₀ 1 ^ 2 < 2 / 3 ∧
      attractionRate saddleField p₀ = -1 + 3 * p₀ 1 ^ 2 ∧
      1 / Real.sqrt 2 ≤ |p₀ 1| ∧
      ¬ Summable (fun k : ℕ ↦ saddleSeriesTerm k p₀) := by
  dsimp only
  set p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 0 (4 / 5)
  have hp₀ : p₀ ∈ saddleDomain := by rw [mem_saddleDomain_iff, planarVec2_one]; norm_num
  have hsq : p₀ 1 ^ 2 < 2 / 3 := by rw [planarVec2_one]; norm_num
  have hs1 : attractionRate saddleField p₀ = -1 + 3 * p₀ 1 ^ 2 :=
    attractionRate_saddleField_eq_of_sq_le hsq.le
  have hlo : 1 / Real.sqrt 2 ≤ |p₀ 1| := by
    rw [planarVec2_one, abs_of_pos (by norm_num)]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have hsq2 : (1 : ℝ) ^ 2 ≤ ((4 / 5 : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨hp₀, hsq, hs1, hlo, not_summable_saddleSeriesTerm hlo (mem_saddleDomain_iff.mp hp₀)⟩

/-- Exposure of Erratum #3 (Eq. (40), `main.tex` line 608 literal formula
`(-1/3)^{2(k-1)} (3 y^2 / (1 - y^2))^{-k/2}`): wrong coefficient sign/magnitude at `k = 2`,
wrong Koopman eigenvalue `+k` instead of `-2k` on `saddlePuncturedDomain`, and blow-up as
`y → 0`. -/
theorem saddleSeries_eq608_erratum :
    let phi608 : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun k p ↦ (-1 / 3 : ℝ) ^ (2 * (k - 1)) * (saddleRatio (p 1)) ^ (-(k : ℝ) / 2)
    phi608 2 saddleBasePoint = 1 / 9 ∧
      saddleSeriesTerm 2 saddleBasePoint = -1 / 3 ∧
      phi608 2 saddleBasePoint ≠ saddleSeriesTerm 2 saddleBasePoint ∧
      ∀ k : ℕ, 1 ≤ k →
        IsKoopmanPDE saddleField saddlePuncturedDomain (k : ℝ) (phi608 k) ∧
        ¬ IsKoopmanPDE saddleField saddlePuncturedDomain (-2 * (k : ℝ)) (phi608 k) ∧
        Tendsto (fun y : ℝ ↦ phi608 k (planarVec2 0 y)) (𝓝[≠] (0 : ℝ)) atTop := by
  dsimp only
  set phi608 : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k p ↦ (-1 / 3 : ℝ) ^ (2 * (k - 1)) * (saddleRatio (p 1)) ^ (-(k : ℝ) / 2)
  have hbase608 : phi608 2 saddleBasePoint = 1 / 9 := by
    simp [phi608, saddleBasePoint_apply_one]; norm_num
  have hbase_corr : saddleSeriesTerm 2 saddleBasePoint = -1 / 3 := by
    rw [saddleSeriesTerm_succ, saddleBasePoint_apply_one, saddleRatio_half]; norm_num
  have hneq : phi608 2 saddleBasePoint ≠ saddleSeriesTerm 2 saddleBasePoint := by
    rw [hbase608, hbase_corr]
    norm_num
  refine ⟨hbase608, hbase_corr, hneq, ?_⟩
  intro k hk
  have hfn : phi608 k = saddleKEIGReal (fun _ ↦ (-1 / 3 : ℝ) ^ (2 * (k - 1))) (k : ℝ) := by
    ext p; simp [phi608, saddleKEIGReal_apply]
  have hpde : IsKoopmanPDE saddleField saddlePuncturedDomain (k : ℝ) (phi608 k) := by
    rw [hfn]
    exact isKoopmanPDE_saddleKEIGReal (k : ℝ) fun _ _ ↦ differentiableAt_const _
  refine ⟨hpde, ?_, ?_⟩
  · intro hpde_neg
    have hb := saddleBasePoint_mem_saddlePuncturedDomain
    have h1 := (isKoopmanPDE_iff.mp hpde) saddleBasePoint hb
    have h2 := (isKoopmanPDE_iff.mp hpde_neg) saddleBasePoint hb
    have hval : phi608 k saddleBasePoint = (-1 / 3 : ℝ) ^ (2 * (k - 1)) := by
      dsimp only [phi608]
      rw [saddleBasePoint_apply_one, saddleRatio_half, Real.one_rpow, mul_one]
    have hne0 : phi608 k saddleBasePoint ≠ 0 := by rw [hval]; positivity
    have hlam : (k : ℝ) = -2 * (k : ℝ) := mul_right_cancel₀ hne0 (h1.symm.trans h2)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    linarith
  · have hc_pos : 0 < (-1 / 3 : ℝ) ^ (2 * (k - 1)) := by
      rw [pow_mul]
      exact pow_pos (by norm_num : (0 : ℝ) < (-1 / 3 : ℝ) ^ 2) _
    have htR : Tendsto (fun y : ℝ ↦ saddleRatio y) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun y : ℝ ↦ 3 * y ^ 2 / (1 - y ^ 2)) 0 :=
          (continuousAt_const.mul (continuous_pow 2).continuousAt).div
            (continuousAt_const.sub (continuous_pow 2).continuousAt) (by norm_num)
        have ht0 : Tendsto (fun y : ℝ ↦ 3 * y ^ 2 / (1 - y ^ 2)) (𝓝 (0 : ℝ)) (𝓝 0) := by
          have h0 : (3 * (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2) : ℝ) = 0 := by norm_num
          simpa only [h0] using hcont.tendsto
        refine (ht0.mono_left nhdsWithin_le_nhds).congr fun y ↦ ?_
        exact (saddleRatio_apply y).symm
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
          self_mem_nhdsWithin] with y hy hy0
        exact saddleRatio_pos (by simpa [Real.dist_eq] using hy) hy0
    have hdiv_top : Tendsto (fun x : ℝ ↦ x ^ (-(k : ℝ) / 2)) (𝓝[>] 0) atTop := by
      have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hk) (by norm_num)
      have ht := (tendsto_rpow_atTop hk_pos).comp tendsto_inv_nhdsGT_zero
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp only [Function.comp_apply, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
      congr 1; ring
    have hprod := (hdiv_top.comp htR).const_mul_atTop hc_pos
    refine hprod.congr' (Eventually.of_forall fun y ↦ ?_)
    simp [planarVec2_one]

end InfiniteKEIGSeries

end Papers.arxiv_2109_12163

