module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyue Han, "A Gladyshev theorem for
   trifractional Brownian motion and $n$-th order fractional Brownian motion", arXiv:2105.02385,
   https://arxiv.org/abs/2105.02385, DOI: https://doi.org/10.1214/21-ecp422. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02385.TrifractionalCovarianceBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Trifractional Brownian Motion: Boundary Increment Bounds and Case-1 Repair (Lemma 3.1(c)-(d))

Formalization of Lemma 3.1(c) (`\eqref{eq_upper_Bound_1d>}`), Lemma 3.1(d)
(`\eqref{eq_upper_Bound_1d2}` under the sharp hypothesis `H * K ≤ 1 / 2` and the repaired bound
for `1 / 2 ≤ H * K`), and the explicit counterexample at
`H = 15 / 16, K = 4 / 5, m = 0, n = 12, k = 2` for Han (`arXiv:2105.02385`).

## Main declarations

* `Papers.arxiv_2105_02385.lemma_upper_bound_1c`:
  Lemma 3.1(c) (`\eqref{eq_upper_Bound_1d>}`).
* `Papers.arxiv_2105_02385.lemma_upper_bound_1d_of_le_half`,
  `Papers.arxiv_2105_02385.lemma_upper_bound_1d_of_half_le`:
  Lemma 3.1(d) (`\eqref{eq_upper_Bound_1d2}`) for `H * K ≤ 1 / 2` and the Case-1 repair for
  `1 / 2 ≤ H * K`.
* `Papers.arxiv_2105_02385.lemma_upper_bound_1d_counterexample`,
  `Papers.arxiv_2105_02385.lemma_upper_bound_1d_counterexample_exists`:
  refutation of unguarded `\eqref{eq_upper_Bound_1d2}` when `H * K > 1 / 2` plus non-vacuity
  witness on the canonical continuous trifractional Brownian motion realization.

## Source correspondence

* `TriGladysehv_210504.tex` (`arXiv:2105.02385`):
  * ``: `Papers.arxiv_2105_02385.lemma_upper_bound_1c`.
  * ``: `Papers.arxiv_2105_02385.lemma_upper_bound_1d_of_le_half`,
    `Papers.arxiv_2105_02385.lemma_upper_bound_1d_of_half_le`.

## Formalization Notes

* Case 1 repair (`TriGladysehv_210504.tex`, Lemma 3.1(d), `\eqref{eq_upper_Bound_1d2}`): the source
  inequality `φ^{(m,n)}_{1,k} ≤ 2 H K (k - 1)^{2 H K - 1} 2^{-2 H K n}` holds for `H * K ≤ 1 / 2`
  (`lemma_upper_bound_1d_of_le_half`), but fails when `H * K > 1 / 2`, where `t ↦ t^{2 H K - 1}`
  is increasing rather than decreasing; the universal bound replaces `(k - 1)^{2 H K - 1}` by
  `k^{2 H K - 1}` (`lemma_upper_bound_1d_of_half_le`). Counterexample at
  `H = 15 / 16, K = 4 / 5, m = 0, n = 12, k = 2` (`lemma_upper_bound_1d_counterexample_exists`).
-/

namespace Papers.arxiv_2105_02385

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Real

section Lemma31Boundary

private lemma one_add_rpow_ge_of_le_one {K u : ℝ} (hK1 : K ≤ 1) (hu : 0 ≤ u) :
    1 + (K - 1) * u ≤ (1 + u) ^ (K - 1) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ (1 + x) ^ (K - 1))
      (fun x : ℝ ↦ (K - 1) * (1 + x) ^ (K - 2)) hu_pos
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun x (hx : x ∈ Icc 0 u) ↦
        Or.inl (by linarith [hx.1]))
      (fun x (hx : x ∈ Ioo 0 u) ↦
        (((hasDerivAt_id x).const_add 1).rpow_const (p := K - 1)
          (Or.inl (by dsimp; linarith [hx.1]))).congr_deriv
          (by dsimp; rw [one_mul, show K - 1 - 1 = K - 2 by ring]))
    obtain ⟨ξ, hξ, hslope⟩ := hmvt
    rw [add_zero, Real.one_rpow, sub_zero] at hslope
    have hpow_le : (1 + ξ) ^ (K - 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hξ.1]) (by linarith)
    have hderiv_ge : K - 1 ≤ (K - 1) * (1 + ξ) ^ (K - 2) := by nlinarith [sub_nonpos.mpr hK1]
    have h1 : (1 + u) ^ (K - 1) - 1 = (K - 1) * (1 + ξ) ^ (K - 2) * u :=
      ((eq_div_iff hu_pos.ne').mp hslope).symm
    nlinarith [hu_pos]

private lemma hasDerivAt_trifbmCov_right {H K a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ trifbmCov H K (Real.toNNReal a) (Real.toNNReal x))
      (2 * H * K * t ^ (2 * H * K - 1) *
        (1 - (1 + (a / t) ^ (2 * H)) ^ (K - 1))) t := by
  have hev : (fun x : ℝ ↦ trifbmCov H K (Real.toNNReal a) (Real.toNNReal x)) =ᶠ[𝓝 t]
      fun x : ℝ ↦ x ^ (2 * H * K) + a ^ (2 * H * K) - (x ^ (2 * H) + a ^ (2 * H)) ^ K := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    rw [trifbmCov_apply, Real.coe_toNNReal x hx.le, Real.coe_toNNReal a ha.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * H * K) + a ^ (2 * H * K))
      (2 * H * K * t ^ (2 * H * K - 1)) t :=
    (Real.hasDerivAt_rpow_const (p := 2 * H * K) (Or.inl ht.ne')).add_const _
  have hsum_pos : 0 < t ^ (2 * H) + a ^ (2 * H) :=
    add_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos ha _)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (x ^ (2 * H) + a ^ (2 * H)) ^ K)
      (K * (t ^ (2 * H) + a ^ (2 * H)) ^ (K - 1) * (2 * H * t ^ (2 * H - 1))) t :=
    (((Real.hasDerivAt_rpow_const (p := 2 * H) (Or.inl ht.ne')).add_const
      (a ^ (2 * H))).rpow_const (p := K) (Or.inl hsum_pos.ne')).congr_deriv (by ring)
  refine (hd1.sub hd2).congr_deriv ?_
  have h1u : t ^ (2 * H) + a ^ (2 * H) = t ^ (2 * H) * (1 + (a / t) ^ (2 * H)) := by
    rw [Real.div_rpow ha.le ht.le, mul_add, mul_one,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']
  have hrpow1 : (t ^ (2 * H) * (1 + (a / t) ^ (2 * H))) ^ (K - 1) =
      t ^ (2 * H * (K - 1)) * (1 + (a / t) ^ (2 * H)) ^ (K - 1) := by
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (by positivity), ← Real.rpow_mul ht.le]
  have htpow : t ^ (2 * H * (K - 1)) * t ^ (2 * H - 1) = t ^ (2 * H * K - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [h1u, hrpow1]
  calc 2 * H * K * t ^ (2 * H * K - 1) -
        K * (t ^ (2 * H * (K - 1)) * (1 + (a / t) ^ (2 * H)) ^ (K - 1)) *
          (2 * H * t ^ (2 * H - 1))
      = 2 * H * K * t ^ (2 * H * K - 1) -
          2 * H * K * (t ^ (2 * H * (K - 1)) * t ^ (2 * H - 1)) *
            (1 + (a / t) ^ (2 * H)) ^ (K - 1) := by ring
    _ = 2 * H * K * t ^ (2 * H * K - 1) * (1 - (1 + (a / t) ^ (2 * H)) ^ (K - 1)) := by
        rw [htpow]; ring

private lemma incrCov_one_left_mvt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH : 0 < H) (hK0 : 0 < K) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsTrifractionalBrownianMotion H K Z P) {m n k : ℕ} (hk : 1 < k) :
    ∃ τ ∈ Ioo (((k - 1 : ℕ) : ℝ) / 2 ^ n) ((k : ℝ) / 2 ^ n),
      incrCov Z P m n 1 k =
        (2 * H * K * τ ^ (2 * H * K - 1) *
          (1 - (1 + ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H)) ^ (K - 1))) *
            (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [incrCov_trifbm_one_left hH hK0 hZ m n k]
  set a : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  set b' : ℝ := ((k - 1 : ℕ) : ℝ) / 2 ^ n
  set b : ℝ := (k : ℝ) / 2 ^ n
  have ha_pos : 0 < a := by positivity
  have hb'_pos : 0 < b' := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
    positivity
  have hb'_lt : b' < b := by dsimp only [b', b]; gcongr; exact Nat.sub_lt (by omega) zero_lt_one
  have hdiff : b - b' = (2 : ℝ) ^ (-(n : ℝ)) := by
    dsimp only [b, b']
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_div, sub_sub_cancel,
      ← Real.rpow_natCast, one_div, Real.rpow_neg zero_le_two]
  let g (x : ℝ) : ℝ := trifbmCov H K (Real.toNNReal a) (Real.toNNReal x)
  have hcont : ContinuousOn g (Icc b' b) := fun x hx ↦
    ((hasDerivAt_trifbmCov_right (H := H) (K := K) ha_pos (hb'_pos.trans_le hx.1)).continuousAt
      ).continuousWithinAt
  obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope g _ hb'_lt hcont
    fun x hx ↦ hasDerivAt_trifbmCov_right (H := H) (K := K) ha_pos (hb'_pos.trans hx.1)
  refine ⟨τ, hτ, ?_⟩
  have hcoe_a : (1 / (2 : ℝ≥0) ^ m : ℝ≥0) = Real.toNNReal a := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal a ha_pos.le]; push_cast
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  have hcoe_b : ((k : ℝ≥0) / 2 ^ n : ℝ≥0) = Real.toNNReal b := by
    apply NNReal.coe_injective; rw [Real.coe_toNNReal b (hb'_pos.le.trans hb'_lt.le)]; rfl
  have hcoe_b' : (((k - 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) = Real.toNNReal b' := by
    apply NNReal.coe_injective; rw [Real.coe_toNNReal b' hb'_pos.le]; rfl
  rw [hcoe_a, hcoe_b, hcoe_b']
  change g b - g b' = _
  have hmul := (eq_div_iff (sub_pos.mpr hb'_lt).ne').mp hslope
  rw [hdiff] at hmul
  exact hmul.symm

/-- **Lemma 3.1(c)** (`\eqref{eq_upper_Bound_1d>}`): for `0 < H`, `0 < K < 1`, and `1 < k`,
`0 ≤ φ^{(m,n)}_{1,k} ≤ L₃ (k - 1)^{2 H K - 1 - 2 H} 2^{-2 H m + (2 H - 2 H K) n}`. -/
theorem lemma_upper_bound_1c {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K < 1) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsTrifractionalBrownianMotion H K Z P) (m n : ℕ) {k : ℕ} (hk : 1 < k) :
    0 ≤ incrCov Z P m n 1 k ∧
      incrCov Z P m n 1 k ≤
        trifbmBoundConst₃ H K * ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 1 - 2 * H) *
          (2 : ℝ) ^ (-2 * H * (m : ℝ) + (2 * H - 2 * H * K) * (n : ℝ)) := by
  obtain ⟨τ, hτ, heq⟩ := incrCov_one_left_mvt hH0 hK0 hZ hk
  set b' : ℝ := ((k - 1 : ℕ) : ℝ) / 2 ^ n
  have hb'_pos : 0 < b' := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
    positivity
  have hτ_pos : 0 < τ := hb'_pos.trans hτ.1
  have hu_nn : 0 ≤ ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H) := by positivity
  have hpow1 : (1 + ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H)) ^ (K - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hnn : 0 ≤ incrCov Z P m n 1 k := by
    rw [heq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hτ_pos.le _))
      (sub_nonneg.mpr hpow1)) (by positivity)
  refine ⟨hnn, ?_⟩
  have hbr : 1 - (1 + ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H)) ^ (K - 1) ≤
      (1 - K) * ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H) := by
    calc 1 - (1 + ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H)) ^ (K - 1)
        ≤ 1 - (1 + (K - 1) * ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H)) :=
          sub_le_sub_left (one_add_rpow_ge_of_le_one hK1.le hu_nn) 1
      _ = (1 - K) * ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H) := by ring
  have hτ_le : τ ^ (2 * H * K - 1 - 2 * H) ≤ b' ^ (2 * H * K - 1 - 2 * H) :=
    Real.rpow_le_rpow_of_nonpos hb'_pos hτ.1.le (by nlinarith)
  have hrew :
      (2 * H * K * τ ^ (2 * H * K - 1) * ((1 - K) * ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H))) *
          (2 : ℝ) ^ (-(n : ℝ)) =
        trifbmBoundConst₃ H K * τ ^ (2 * H * K - 1 - 2 * H) *
          (2 : ℝ) ^ (-2 * H * (m : ℝ) - (n : ℝ)) := by
    rw [Real.div_rpow (by positivity) hτ_pos.le, ← Real.rpow_mul two_pos.le,
      trifbmBoundConst₃_apply, div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le]
    have hτ_mul : τ ^ (2 * H * K - 1) * τ ^ (-(2 * H)) = τ ^ (2 * H * K - 1 - 2 * H) := by
      rw [← Real.rpow_add hτ_pos, ← sub_eq_add_neg]
    have h2_mul : (2 : ℝ) ^ (-(m : ℝ) * (2 * H)) * (2 : ℝ) ^ (-(n : ℝ)) =
        (2 : ℝ) ^ (-2 * H * (m : ℝ) - (n : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc (2 * H * K * τ ^ (2 * H * K - 1) *
            ((1 - K) * ((2 : ℝ) ^ (-(m : ℝ) * (2 * H)) * τ ^ (-(2 * H))))) *
          (2 : ℝ) ^ (-(n : ℝ))
        = 2 * H * K * (1 - K) * (τ ^ (2 * H * K - 1) * τ ^ (-(2 * H))) *
            ((2 : ℝ) ^ (-(m : ℝ) * (2 * H)) * (2 : ℝ) ^ (-(n : ℝ))) := by ring
      _ = _ := by rw [hτ_mul, h2_mul]
  have hbound :
      incrCov Z P m n 1 k ≤
        trifbmBoundConst₃ H K * b' ^ (2 * H * K - 1 - 2 * H) *
          (2 : ℝ) ^ (-2 * H * (m : ℝ) - (n : ℝ)) := by
    rw [heq]
    calc (2 * H * K * τ ^ (2 * H * K - 1) *
            (1 - (1 + ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H)) ^ (K - 1))) *
          (2 : ℝ) ^ (-(n : ℝ))
        ≤ (2 * H * K * τ ^ (2 * H * K - 1) *
            ((1 - K) * ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H))) * (2 : ℝ) ^ (-(n : ℝ)) := by
          gcongr
      _ = trifbmBoundConst₃ H K * τ ^ (2 * H * K - 1 - 2 * H) *
            (2 : ℝ) ^ (-2 * H * (m : ℝ) - (n : ℝ)) := hrew
      _ ≤ trifbmBoundConst₃ H K * b' ^ (2 * H * K - 1 - 2 * H) *
            (2 : ℝ) ^ (-2 * H * (m : ℝ) - (n : ℝ)) := by
          gcongr; exact (trifbmBoundConst₃_pos hH0 hK0 hK1).le
  refine hbound.trans_eq ?_
  have hb'_rew : b' = ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
    dsimp only [b']; rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  rw [hb'_rew, Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_mul two_pos.le]
  have h2_end : (2 : ℝ) ^ (-(n : ℝ) * (2 * H * K - 1 - 2 * H)) * (2 : ℝ) ^ (-2 * H * (m : ℝ) - n) =
      (2 : ℝ) ^ (-2 * H * (m : ℝ) + (2 * H - 2 * H * K) * (n : ℝ)) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  calc trifbmBoundConst₃ H K *
          (((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 1 - 2 * H) *
            (2 : ℝ) ^ (-(n : ℝ) * (2 * H * K - 1 - 2 * H))) *
          (2 : ℝ) ^ (-2 * H * (m : ℝ) - (n : ℝ))
      = trifbmBoundConst₃ H K * ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 1 - 2 * H) *
          ((2 : ℝ) ^ (-(n : ℝ) * (2 * H * K - 1 - 2 * H)) *
            (2 : ℝ) ^ (-2 * H * (m : ℝ) - (n : ℝ))) := by ring
    _ = _ := by rw [h2_end]

/-- **Lemma 3.1(d) under `H * K ≤ 1 / 2`** (exact `\eqref{eq_upper_Bound_1d2}`):
`φ^{(m,n)}_{1,k} ≤ 2 H K (k - 1)^{2 H K - 1} 2^{-2 H K n}`. -/
theorem lemma_upper_bound_1d_of_le_half {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K) (_hK1 : K < 1) (hHK : H * K ≤ 1 / 2)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsTrifractionalBrownianMotion H K Z P)
    (m n : ℕ) {k : ℕ} (hk : 1 < k) :
    incrCov Z P m n 1 k ≤
      2 * H * K * ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 1) *
        (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) := by
  obtain ⟨τ, hτ, heq⟩ := incrCov_one_left_mvt hH0 hK0 hZ hk
  set b' : ℝ := ((k - 1 : ℕ) : ℝ) / 2 ^ n
  have hb'_pos : 0 < b' := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
    positivity
  have hτ_pos : 0 < τ := hb'_pos.trans hτ.1
  have hbr : 1 - (1 + ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H)) ^ (K - 1) ≤ 1 :=
    sub_le_self 1 (Real.rpow_nonneg (by positivity) _)
  have hτ_le : τ ^ (2 * H * K - 1) ≤ b' ^ (2 * H * K - 1) :=
    Real.rpow_le_rpow_of_nonpos hb'_pos hτ.1.le (by linarith)
  have hbound : incrCov Z P m n 1 k ≤ 2 * H * K * b' ^ (2 * H * K - 1) * (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [heq]
    calc (2 * H * K * τ ^ (2 * H * K - 1) *
            (1 - (1 + ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H)) ^ (K - 1))) * (2 : ℝ) ^ (-(n : ℝ))
        ≤ (2 * H * K * τ ^ (2 * H * K - 1) * 1) * (2 : ℝ) ^ (-(n : ℝ)) := by gcongr
      _ = 2 * H * K * τ ^ (2 * H * K - 1) * (2 : ℝ) ^ (-(n : ℝ)) := by ring
      _ ≤ 2 * H * K * b' ^ (2 * H * K - 1) * (2 : ℝ) ^ (-(n : ℝ)) := by gcongr
  refine hbound.trans_eq ?_
  have hb'_rew : b' = ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
    dsimp only [b']; rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  rw [hb'_rew, Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_mul two_pos.le]
  have h2_end : (2 : ℝ) ^ (-(n : ℝ) * (2 * H * K - 1)) * (2 : ℝ) ^ (-(n : ℝ)) =
      (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  calc 2 * H * K * (((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 1) *
          (2 : ℝ) ^ (-(n : ℝ) * (2 * H * K - 1))) * (2 : ℝ) ^ (-(n : ℝ))
      = 2 * H * K * ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 1) *
          ((2 : ℝ) ^ (-(n : ℝ) * (2 * H * K - 1)) * (2 : ℝ) ^ (-(n : ℝ))) := by ring
    _ = _ := by rw [h2_end]

/-- **Lemma 3.1(d) under `1 / 2 ≤ H * K`** (Case-1 repair of `\eqref{eq_upper_Bound_1d2}`):
`φ^{(m,n)}_{1,k} ≤ 2 H K k^{2 H K - 1} 2^{-2 H K n}`. -/
theorem lemma_upper_bound_1d_of_half_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K) (_hK1 : K < 1) (hHK : 1 / 2 ≤ H * K)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsTrifractionalBrownianMotion H K Z P)
    (m n : ℕ) {k : ℕ} (hk : 1 < k) :
    incrCov Z P m n 1 k ≤
      2 * H * K * (k : ℝ) ^ (2 * H * K - 1) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) := by
  obtain ⟨τ, hτ, heq⟩ := incrCov_one_left_mvt hH0 hK0 hZ hk
  set b' : ℝ := ((k - 1 : ℕ) : ℝ) / 2 ^ n
  set b : ℝ := (k : ℝ) / 2 ^ n
  have hb'_pos : 0 < b' := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
    positivity
  have hτ_pos : 0 < τ := hb'_pos.trans hτ.1
  have hbr : 1 - (1 + ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H)) ^ (K - 1) ≤ 1 :=
    sub_le_self 1 (Real.rpow_nonneg (by positivity) _)
  have hτ_le : τ ^ (2 * H * K - 1) ≤ b ^ (2 * H * K - 1) :=
    Real.rpow_le_rpow hτ_pos.le hτ.2.le (by linarith)
  have hbound : incrCov Z P m n 1 k ≤ 2 * H * K * b ^ (2 * H * K - 1) * (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [heq]
    calc (2 * H * K * τ ^ (2 * H * K - 1) *
            (1 - (1 + ((2 : ℝ) ^ (-(m : ℝ)) / τ) ^ (2 * H)) ^ (K - 1))) * (2 : ℝ) ^ (-(n : ℝ))
        ≤ (2 * H * K * τ ^ (2 * H * K - 1) * 1) * (2 : ℝ) ^ (-(n : ℝ)) := by gcongr
      _ = 2 * H * K * τ ^ (2 * H * K - 1) * (2 : ℝ) ^ (-(n : ℝ)) := by ring
      _ ≤ 2 * H * K * b ^ (2 * H * K - 1) * (2 : ℝ) ^ (-(n : ℝ)) := by gcongr
  refine hbound.trans_eq ?_
  have hb_rew : b = (k : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
    dsimp only [b]; rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  rw [hb_rew, Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_mul two_pos.le]
  have h2_end : (2 : ℝ) ^ (-(n : ℝ) * (2 * H * K - 1)) * (2 : ℝ) ^ (-(n : ℝ)) =
      (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  calc 2 * H * K * ((k : ℝ) ^ (2 * H * K - 1) * (2 : ℝ) ^ (-(n : ℝ) * (2 * H * K - 1))) *
          (2 : ℝ) ^ (-(n : ℝ))
      = 2 * H * K * (k : ℝ) ^ (2 * H * K - 1) *
          ((2 : ℝ) ^ (-(n : ℝ) * (2 * H * K - 1)) * (2 : ℝ) ^ (-(n : ℝ))) := by ring
    _ = _ := by rw [h2_end]

private lemma one_add_rpow_le_of_le_one {K u : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hu : 0 ≤ u) :
    (1 + u) ^ K ≤ 1 + K * u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ (1 + x) ^ K)
      (fun x : ℝ ↦ K * (1 + x) ^ (K - 1)) hu_pos
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun x (hx : x ∈ Icc 0 u) ↦
        Or.inl (by linarith [hx.1]))
      (fun x (hx : x ∈ Ioo 0 u) ↦
        (((hasDerivAt_id x).const_add 1).rpow_const (p := K)
          (Or.inl (by dsimp; linarith [hx.1]))).congr_deriv (by dsimp; ring))
    obtain ⟨ξ, hξ, hslope⟩ := hmvt
    rw [add_zero, Real.one_rpow, sub_zero] at hslope
    have hpow_le : (1 + ξ) ^ (K - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hξ.1]) (by linarith)
    have hderiv_le : K * (1 + ξ) ^ (K - 1) ≤ K := mul_le_of_le_one_right hK0 hpow_le
    have h1 : (1 + u) ^ K - 1 = K * (1 + ξ) ^ (K - 1) * u :=
      ((eq_div_iff hu_pos.ne').mp hslope).symm
    nlinarith [hu_pos]

/-- **Case-1 counterexample to unguarded `\eqref{eq_upper_Bound_1d2}`**: for any trifractional
Brownian motion `Z` with `H = 15 / 16` and `K = 4 / 5` (`H * K = 3 / 4 > 1 / 2`), at `m = 0`,
`n = 12`, `k = 2`, the claimed bound `2 H K (k - 1)^{2 H K - 1} 2^{-2 H K n}` is strictly smaller
than `φ^{(0, 12)}_{1, 2}`. -/
theorem lemma_upper_bound_1d_counterexample {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsTrifractionalBrownianMotion (15 / 16) (4 / 5) Z P) :
    2 * (15 / 16 : ℝ) * (4 / 5) * ((2 - 1 : ℕ) : ℝ) ^ (2 * (15 / 16 : ℝ) * (4 / 5) - 1) *
        (2 : ℝ) ^ (-(2 * (15 / 16 : ℝ) * (4 / 5) * (12 : ℝ))) <
      incrCov Z P 0 12 1 2 := by
  rw [incrCov_trifbm_one_left (by norm_num) (by norm_num) hZ 0 12 2]
  simp only [trifbmCov_apply, pow_zero, div_one, NNReal.coe_one, Real.one_rpow,
    show (2 - 1 : ℕ) = 1 by rfl, Nat.cast_one, Nat.cast_ofNat, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat]
  have hRHS :
      2 * (15 / 16 : ℝ) * (4 / 5) * 1 * (2 : ℝ) ^ (-(2 * (15 / 16 : ℝ) * (4 / 5) * (12 : ℝ))) =
        (3 / 2 : ℝ) * (2 : ℝ) ^ (-18 : ℝ) := by norm_num
  rw [hRHS]
  have h2pow11 : (2 : ℝ) / 2 ^ 12 = (2 : ℝ) ^ (-11 : ℝ) := by norm_num
  have h2pow12 : (1 : ℝ) / 2 ^ 12 = (2 : ℝ) ^ (-12 : ℝ) := by norm_num
  rw [h2pow11, h2pow12]
  have h12 : ((2 : ℝ) ^ (-12 : ℝ)) ^ (2 * (15 / 16 : ℝ) * (4 / 5)) = (2 : ℝ) ^ (-18 : ℝ) := by
    rw [← Real.rpow_mul two_pos.le]; congr 1; norm_num
  have h11 : ((2 : ℝ) ^ (-11 : ℝ)) ^ (2 * (15 / 16 : ℝ) * (4 / 5)) =
      2 * √2 * (2 : ℝ) ^ (-18 : ℝ) := by
    rw [← Real.rpow_mul two_pos.le,
      show (-11 : ℝ) * (2 * (15 / 16 : ℝ) * (4 / 5)) = (1 : ℝ) + (1 / 2 : ℝ) + (-18 : ℝ) by
        norm_num,
      Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hpow11_le : ((2 : ℝ) ^ (-11 : ℝ)) ^ (2 * (15 / 16 : ℝ)) ≤ (2 : ℝ) ^ (-20 : ℝ) := by
    rw [← Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hdiff2_le :
      (((2 : ℝ) ^ (-11 : ℝ)) ^ (2 * (15 / 16 : ℝ)) + 1) ^ (4 / 5 : ℝ) -
        (((2 : ℝ) ^ (-12 : ℝ)) ^ (2 * (15 / 16 : ℝ)) + 1) ^ (4 / 5 : ℝ) ≤
      (1 / 5 : ℝ) * (2 : ℝ) ^ (-18 : ℝ) := by
    have hlo : (1 : ℝ) ≤ (((2 : ℝ) ^ (-12 : ℝ)) ^ (2 * (15 / 16 : ℝ)) + 1) ^ (4 / 5 : ℝ) :=
      Real.one_le_rpow (le_add_of_nonneg_left (by positivity)) (by norm_num)
    have hhi : (((2 : ℝ) ^ (-11 : ℝ)) ^ (2 * (15 / 16 : ℝ)) + 1) ^ (4 / 5 : ℝ) ≤
        1 + (4 / 5 : ℝ) * (2 : ℝ) ^ (-20 : ℝ) := by
      rw [add_comm _ (1 : ℝ)]
      calc (1 + ((2 : ℝ) ^ (-11 : ℝ)) ^ (2 * (15 / 16 : ℝ))) ^ (4 / 5 : ℝ)
          ≤ (1 + (2 : ℝ) ^ (-20 : ℝ)) ^ (4 / 5 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (add_le_add le_rfl hpow11_le) (by norm_num)
        _ ≤ 1 + (4 / 5 : ℝ) * (2 : ℝ) ^ (-20 : ℝ) :=
            one_add_rpow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
    have h20 : (4 / 5 : ℝ) * (2 : ℝ) ^ (-20 : ℝ) = (1 / 5 : ℝ) * (2 : ℝ) ^ (-18 : ℝ) := by
      rw [show (-20 : ℝ) = (-2 : ℝ) + (-18 : ℝ) by norm_num, Real.rpow_add two_pos]
      norm_num
    linarith
  have hsqrt : (141 / 100 : ℝ) < √2 := by
    have hsq : (141 / 100 : ℝ) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h2_18_pos : (0 : ℝ) < (2 : ℝ) ^ (-18 : ℝ) := by positivity
  rw [h11, h12]
  have hsub1 : (2 * √2 * (2 : ℝ) ^ (-18 : ℝ) + 1 -
      (((2 : ℝ) ^ (-11 : ℝ)) ^ (2 * (15 / 16 : ℝ)) + 1) ^ (4 / 5 : ℝ)) -
      ((2 : ℝ) ^ (-18 : ℝ) + 1 -
        (((2 : ℝ) ^ (-12 : ℝ)) ^ (2 * (15 / 16 : ℝ)) + 1) ^ (4 / 5 : ℝ)) =
      (2 * √2 - 1) * (2 : ℝ) ^ (-18 : ℝ) -
        ((((2 : ℝ) ^ (-11 : ℝ)) ^ (2 * (15 / 16 : ℝ)) + 1) ^ (4 / 5 : ℝ) -
          (((2 : ℝ) ^ (-12 : ℝ)) ^ (2 * (15 / 16 : ℝ)) + 1) ^ (4 / 5 : ℝ)) := by ring
  rw [hsub1]
  nlinarith [hsqrt, h2_18_pos, hdiff2_le]

/-- Joint non-vacuity existence witness for the Case-1 counterexample to
`\eqref{eq_upper_Bound_1d2}` on the canonical continuous trifractional Brownian motion
realization. -/
theorem lemma_upper_bound_1d_counterexample_exists :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (Z : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsTrifractionalBrownianMotion (15 / 16) (4 / 5) Z P ∧
      2 * (15 / 16 : ℝ) * (4 / 5) * ((2 - 1 : ℕ) : ℝ) ^ (2 * (15 / 16 : ℝ) * (4 / 5) - 1) *
          (2 : ℝ) ^ (-(2 * (15 / 16 : ℝ) * (4 / 5) * (12 : ℝ))) <
        incrCov Z P 0 12 1 2 := by
  obtain ⟨P, hP, Z, hZ, _, _, _⟩ := exists_continuous_isTrifractionalBrownianMotion
    (H := 15 / 16) (K := 4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨P, hP, Z, hZ, lemma_upper_bound_1d_counterexample hZ⟩

end Lemma31Boundary

end

end

end Papers.arxiv_2105_02385
